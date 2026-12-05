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

public import Papers.arxiv_2206_13695.FrogExploration

import Mathlib.Probability.Independence.InfinitePi

/-!
# Proof of the Lower Bound of Theorem 1

This module completes Section 2 (`\section{Proof of the lower bound}`) and
proves the lower bound inequality of Theorem 1 of Sandro Gallo and
Caio Pena, *Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime*
(`arXiv:2206.13695`):

1. **Measure-preserving horizon coupling (`coupleHorizon`, `map_coupleHorizon_eq`)**:
   sequentially updates the active frog's next coordinate in `FrogSample d` using the uniform
   sequence `(U_{n+1})` and the Type 2-first neighbor permutation `neighborOrder`, proving that
   each finite horizon `coupleHorizon d p n` pushes `unifSeqMeasure.prod (frogMeasure d p)`
   forward to `frogMeasure d p` while identifying `exploreTraj` with `uExploreTraj`.
2. **Subcritical and critical extinction
   (`measureReal_frogSurvives_eq_zero_of_le_theoremLowerBound`)**:
   transfers almost-sure finite termination of `uExploreTraj` to `frogMeasure d p` via continuity
   of measure from above, establishing `(frogMeasure d p).real (FrogSurvives d) = 0` for all
   $d \ge 2$ and $0 \le p \le \mathrm{theoremLowerBound}\,d$.
3. **Theorem 1 lower bound (`theoremLowerBound_le_pCrit`)**:
   concludes $\frac{2(d+1)}{\sqrt{4d^2+4d-3}+2d+1} \le p_c(d)$ for every $d \ge 2$.

## Main declarations

- `Papers.arxiv_2206_13695.activeHeadCoord`, `Papers.arxiv_2206_13695.activeHeadPerm`,
  `Papers.arxiv_2206_13695.applyOutcomeAt`, `Papers.arxiv_2206_13695.coupleHorizon`:
  finite-horizon sequential coupling map on `unifSeqMeasure.prod (frogMeasure d p)`.
- `Papers.arxiv_2206_13695.measureReal_frogSurvives_eq_zero_of_le_theoremLowerBound`:
  almost-sure extinction `(frogMeasure d p).real (FrogSurvives d) = 0` for
  $0 \le p \le \mathrm{theoremLowerBound}\,d$ ($d \ge 2$).
- `theoremLowerBound_le_pCrit`: lower bound inequality of Theorem 1, `theoremLowerBound d ≤
  pCrit d` for all $d \ge 2$.

## Source correspondence

`arxiv.tex`:
- Section 2 (`\section{Proof of the lower bound}`) and Theorem 1:
  `Papers.arxiv_2206_13695.coupleHorizon`,
  `Papers.arxiv_2206_13695.measureReal_frogSurvives_eq_zero_of_le_theoremLowerBound`,
  `Papers.arxiv_2206_13695.theoremLowerBound_le_pCrit`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_13695

/-! ### Horizon coupling, extinction, and Theorem 1 lower bound -/

section ExplorationAndLowerBound

/-- Next `(frogOrigin, stepIndex)` coordinate inspected at step `n` of `exploreTraj d φ`. -/
def activeHeadCoord (d : ℕ) (φ : FrogSample d) (n : ℕ) :
    Option (RegularTreeBranch d × ℕ) :=
  let st := exploreTraj d φ n
  match popNextActive d st with
  | none => none
  | some (pr, _) => some (pr.1, st.used pr.1)

/-- Definitional unfolding of `activeHeadCoord`. -/
theorem activeHeadCoord_def (d : ℕ) (φ : FrogSample d) (n : ℕ) :
    activeHeadCoord d φ n =
      let st := exploreTraj d φ n
      match popNextActive d st with
      | none => none
      | some (pr, _) => some (pr.1, st.used pr.1) :=
  rfl

/-- Type 2-first neighbor permutation at step `n` of `exploreTraj d φ`. -/
def activeHeadPerm (d : ℕ) (φ : FrogSample d) (n : ℕ) : Equiv.Perm (Fin (d + 1)) :=
  let st := exploreTraj d φ n
  match popNextActive d st with
  | none => Equiv.refl _
  | some (pr, _) => neighborOrder d st.visited pr.2

/-- Definitional unfolding of `activeHeadPerm`. -/
theorem activeHeadPerm_def (d : ℕ) (φ : FrogSample d) (n : ℕ) :
    activeHeadPerm d φ n =
      let st := exploreTraj d φ n
      match popNextActive d st with
      | none => Equiv.refl _
      | some (pr, _) => neighborOrder d st.visited pr.2 :=
  rfl

/-- Overwrite the coordinate `activeHeadCoord d φ n` of `φ` with `out` (leaving `φ` unchanged
if exploration has terminated). -/
def applyOutcomeAt (d : ℕ) (n : ℕ) (φ : FrogSample d) (out : StepOutcome d) :
    FrogSample d :=
  match activeHeadCoord d φ n with
  | none => φ
  | some (u, k) => Function.update φ u (Function.update (φ u) k out)

/-- Definitional unfolding of `applyOutcomeAt`. -/
theorem applyOutcomeAt_def (d : ℕ) (n : ℕ) (φ : FrogSample d) (out : StepOutcome d) :
    applyOutcomeAt d n φ out =
      match activeHeadCoord d φ n with
      | none => φ
      | some (u, k) => Function.update φ u (Function.update (φ u) k out) :=
  rfl

/-- Finite-horizon coupling map sending `(U, ω)` to a `FrogSample d` whose first `n`
exploration steps are driven by `U 1, ..., U n`. -/
def coupleHorizon (d : ℕ) (p : ℝ) : ℕ → (ℕ → ℝ) × FrogSample d → FrogSample d
  | 0, (_, ω) => ω
  | n + 1, (U, ω) =>
    let φ := coupleHorizon d p n (U, ω)
    applyOutcomeAt d n φ (decodeStep d p (activeHeadPerm d φ n) (U (n + 1)))

/-- Initial value of `coupleHorizon`. -/
@[simp]
theorem coupleHorizon_zero (d : ℕ) (p : ℝ) (q : (ℕ → ℝ) × FrogSample d) :
    coupleHorizon d p 0 q = q.2 := rfl

/-- Step recurrence of `coupleHorizon`. -/
@[simp]
theorem coupleHorizon_succ (d : ℕ) (p : ℝ) (n : ℕ) (q : (ℕ → ℝ) × FrogSample d) :
    coupleHorizon d p (n + 1) q =
      let φ := coupleHorizon d p n q
      applyOutcomeAt d n φ (decodeStep d p (activeHeadPerm d φ n) (q.1 (n + 1))) := rfl

private lemma exploreTraj_applyOutcomeAt {d : ℕ} (φ : FrogSample d) (n : ℕ) (out : StepOutcome d) :
    exploreTraj d (applyOutcomeAt d n φ out) n = exploreTraj d φ n := by
  have hcongr : ∀ {φ₁ φ₂ : FrogSample d} {m : ℕ},
      (∀ u, ∀ j < (exploreTraj d φ₁ m).used u, φ₁ u j = φ₂ u j) →
      exploreTraj d φ₁ m = exploreTraj d φ₂ m := by
    intro φ₁ φ₂ m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      have hused_le : ∀ u, (exploreTraj d φ₁ m).used u ≤ (exploreTraj d φ₁ (m + 1)).used u := by
        intro u
        rw [exploreTraj_succ]
        dsimp only
        cases popNextActive d (exploreTraj d φ₁ m) with
        | none => exact le_refl _
        | some pr_rest =>
          dsimp only
          rw [exploreStepWith_def]; dsimp only
          by_cases hu : u = pr_rest.1.1
          · subst hu; split_ifs <;> simp [ExploreState.used_def]
          · split_ifs <;> simp [ExploreState.used_def, Ne.symm hu]
      have heq_m := ih fun u j hj ↦ h u j (lt_of_lt_of_le hj (hused_le u))
      rw [exploreTraj_succ d φ₁ m] at h ⊢
      rw [exploreTraj_succ d φ₂ m, ← heq_m]
      dsimp only at h ⊢
      cases hpop : popNextActive d (exploreTraj d φ₁ m) with
      | none => rfl
      | some pr_rest =>
        rw [hpop] at h
        dsimp only at h ⊢
        have hlt_used : (exploreTraj d φ₁ m).used pr_rest.1.1 <
            (exploreStepWith d (exploreTraj d φ₁ m) pr_rest.1 pr_rest.2
              (φ₁ pr_rest.1.1 ((exploreTraj d φ₁ m).used pr_rest.1.1))).used pr_rest.1.1 := by
          rw [exploreStepWith_def]; dsimp only; split_ifs <;> simp [ExploreState.used_def]
        congr 1; exact h pr_rest.1.1 _ hlt_used
  refine (hcongr fun u j hj ↦ ?_).symm
  unfold applyOutcomeAt activeHeadCoord; dsimp only
  cases popNextActive d (exploreTraj d φ n) with
  | none => rfl
  | some pr_rest =>
    dsimp only; by_cases hu : u = pr_rest.1.1
    · subst hu; rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hj)]
    · rw [Function.update_of_ne hu]

private lemma exploreTraj_coupleHorizon_eq {d : ℕ} (p : ℝ) (U : ℕ → ℝ) (ω : FrogSample d) (n : ℕ) :
    exploreTraj d (coupleHorizon d p n (U, ω)) n = uExploreTraj d p U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let φ := coupleHorizon d p n (U, ω)
    have hcongr := exploreTraj_applyOutcomeAt φ n
      (decodeStep d p (activeHeadPerm d φ n) (U (n + 1)))
    rw [coupleHorizon_succ, exploreTraj_succ, uExploreTraj_succ]
    dsimp only
    rw [hcongr, ih]
    cases hpop : popNextActive d (uExploreTraj d p U n) with
    | none => rfl
    | some pr_rest =>
      have hperm : activeHeadPerm d (coupleHorizon d p n (U, ω)) n =
          neighborOrder d (uExploreTraj d p U n).visited pr_rest.1.2 := by
        simp only [activeHeadPerm, ih, hpop]
      have hcoord : activeHeadCoord d (coupleHorizon d p n (U, ω)) n =
          some (pr_rest.1.1, (uExploreTraj d p U n).used pr_rest.1.1) := by
        simp only [activeHeadCoord, ih, hpop]
      dsimp only
      simp only [applyOutcomeAt, hcoord, Function.update_self, hperm]

private lemma measurable_exploreTraj (d : ℕ) (n : ℕ) :
    Measurable (fun φ : FrogSample d ↦ exploreTraj d φ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let stepFn : ExploreState d × FrogSample d → ExploreState d := fun q ↦
      match popNextActive d q.1 with
      | none => q.1
      | some pr_rest =>
          exploreStepWith d q.1 pr_rest.1 pr_rest.2 (q.2 pr_rest.1.1 (q.1.used pr_rest.1.1))
    have hm_step : Measurable stepFn := by
      refine measurable_to_countable fun q₀ ↦ ?_
      have hunion : stepFn ⁻¹' Singleton.singleton (stepFn q₀) =
          ⋃ st : ExploreState d,
            ((Prod.fst : ExploreState d × FrogSample d → ExploreState d) ⁻¹'
              Singleton.singleton st) ∩
              ((Prod.snd : ExploreState d × FrogSample d → FrogSample d) ⁻¹'
                ((fun φ ↦ stepFn (st, φ)) ⁻¹' Singleton.singleton (stepFn q₀))) := by
        ext ⟨st, φ⟩; simp
      rw [hunion]
      refine MeasurableSet.iUnion fun st ↦
        ((measurableSet_singleton st).preimage measurable_fst).inter ?_
      have hm_st : Measurable (fun φ : FrogSample d ↦ stepFn (st, φ)) := by
        simp only [stepFn]
        cases popNextActive d st with
        | none => exact measurable_const
        | some pr_rest =>
          have hm_out : Measurable (exploreStepWith d st pr_rest.1 pr_rest.2) :=
            measurable_to_countable fun _ ↦ (Set.toFinite _).measurableSet
          exact hm_out.comp
            ((measurable_pi_apply (st.used pr_rest.1.1)).comp (measurable_pi_apply pr_rest.1.1))
      exact (hm_st (measurableSet_singleton (stepFn q₀))).preimage measurable_snd
    convert hm_step.comp (ih.prodMk measurable_id) using 1
    funext φ; simp only [exploreTraj_succ, Function.comp_apply, id_eq, stepFn]
    cases popNextActive d (exploreTraj d φ n) <;> rfl

private lemma measurable_applyDecoded {α : Type*} [MeasurableSpace α]
    (d : ℕ) (p : ℝ) (n : ℕ) {f : α → FrogSample d} (hf : Measurable f)
    {g : α → ℝ} (hg : Measurable g) :
    Measurable (fun a ↦
      applyOutcomeAt d n (f a) (decodeStep d p (activeHeadPerm d (f a) n) (g a))) := by
  have hm_traj : Measurable (fun a ↦ exploreTraj d (f a) n) :=
    (measurable_exploreTraj d n).comp hf
  refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun k ↦ ?_
  have hm_base : Measurable (fun a ↦ f a u k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply u).comp hf)
  have hm_dec_s : ∀ s : Finset (Equiv.Perm (Fin (d + 1))),
      Measurable (fun a ↦
        if activeHeadPerm d (f a) n ∈ s then
          decodeStep d p (activeHeadPerm d (f a) n) (g a)
        else f a u k) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using hm_base
    | @insert perm s' _ ihs =>
      have hcongr : (fun a ↦
          if activeHeadPerm d (f a) n ∈ insert perm s' then
            decodeStep d p (activeHeadPerm d (f a) n) (g a)
          else f a u k) =
          fun a ↦ if activeHeadPerm d (f a) n = perm then
            decodeStep d p perm (g a)
          else if activeHeadPerm d (f a) n ∈ s' then
            decodeStep d p (activeHeadPerm d (f a) n) (g a)
          else f a u k := by
        funext a; simp only [Finset.mem_insert]
        by_cases h1 : activeHeadPerm d (f a) n = perm
        · simp only [h1, true_or, ↓reduceIte]
        · simp only [h1, false_or, ↓reduceIte]
      rw [hcongr]
      have hset_perm : MeasurableSet ((fun a ↦ exploreTraj d (f a) n) ⁻¹'
          {st | (match popNextActive d st with
            | none => Equiv.refl _
            | some (pr, _) => neighborOrder d st.visited pr.2) = perm}) :=
        hm_traj trivial
      exact Measurable.ite hset_perm ((measurable_decodeStep d p perm).comp hg) ihs
  have huniv_eq : (fun a ↦
      applyOutcomeAt d n (f a) (decodeStep d p (activeHeadPerm d (f a) n) (g a)) u k) = fun a ↦
      if activeHeadCoord d (f a) n = some (u, k) then
        decodeStep d p (activeHeadPerm d (f a) n) (g a)
      else f a u k := by
    funext a; dsimp only [applyOutcomeAt]
    cases activeHeadCoord d (f a) n with
    | none => simp only [↓reduceIte, reduceCtorEq]
    | some p₀ =>
      rcases p₀ with ⟨u₀, k₀⟩; dsimp only
      by_cases hu : u = u₀
      · subst hu; by_cases hk : k = k₀
        · subst hk; simp only [Function.update_self, ↓reduceIte]
        · simp only [Function.update_self, Function.update_of_ne hk, Option.some.injEq,
            Prod.mk.injEq, true_and, Eq.comm (a := k₀), hk, ↓reduceIte]
      · simp only [Function.update_of_ne hu, Option.some.injEq, Prod.mk.injEq,
          Eq.comm (a := u₀), hu, false_and, ↓reduceIte]
  rw [huniv_eq]
  have hset_coord : MeasurableSet ((fun a ↦ exploreTraj d (f a) n) ⁻¹'
      {st | (match popNextActive d st with
        | none => none
        | some (pr, _) => some (pr.1, st.used pr.1)) = some (u, k)}) :=
    hm_traj trivial
  exact Measurable.ite hset_coord (by simpa using hm_dec_s Finset.univ) hm_base

private lemma measurable_coupleHorizon (d : ℕ) (p : ℝ) (n : ℕ) :
    Measurable (coupleHorizon d p n) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    exact measurable_applyDecoded d p n ih ((measurable_pi_apply (n + 1)).comp measurable_fst)

private lemma map_update_infinitePi {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) :
    ((Measure.infinitePi μ).prod (μ i₀)).map
      (fun q : (∀ i, α i) × α i₀ ↦ Function.update q.1 i₀ q.2) = Measure.infinitePi μ := by
  let Z : ∀ i, (∀ j, α j) × α i₀ → α i := fun i q ↦ Function.update q.1 i₀ q.2 i
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; have hfn : Z i = Prod.snd := by funext q; simp [Z]
      rw [hfn]; exact measurable_snd
    · have hfn : Z i = (fun s : ∀ j, α j ↦ s i) ∘ Prod.fst := by
        funext q; simp [Z, Function.update_of_ne hi]
      rw [hfn]; exact (measurable_pi_apply i).comp measurable_fst
  have hZ_map : ∀ i, ((Measure.infinitePi μ).prod (μ i₀)).map (Z i) = μ i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; have hfn : Z i = Prod.snd := by funext q; simp [Z]
      simp [hfn, Measure.map_snd_prod]
    · have hfn : Z i = (fun s : ∀ j, α j ↦ s i) ∘ Prod.fst := by
        funext q; simp [Z, Function.update_of_ne hi]
      rw [hfn, ← Measure.map_map (measurable_pi_apply i) measurable_fst]
      simp [Measure.map_fst_prod, (measurePreserving_eval_infinitePi μ i).map_eq]
  have hZ_ind : iIndepFun Z ((Measure.infinitePi μ).prod (μ i₀)) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    by_cases hi₀ : i₀ ∈ S
    · let S' := S.erase i₀
      have hinter_eq : (⋂ i ∈ S, Z i ⁻¹' sets i) =
          (⋂ i ∈ S', (fun s : ∀ j, α j ↦ s i) ⁻¹' sets i) ×ˢ sets i₀ := by
        ext q; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Z]
        refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, by simpa using h i₀ hi₀⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
        · simpa [Function.update_of_ne (Finset.ne_of_mem_erase hi)] using
            h i (Finset.mem_of_mem_erase hi)
        · by_cases hi_eq : i = i₀
          · subst hi_eq; simpa using h2
          · simpa [Function.update_of_ne hi_eq] using h1 i (Finset.mem_erase.mpr ⟨hi_eq, hi⟩)
      have hind_pi := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)))
        S' (fun i hi ↦ hsets i (Finset.mem_of_mem_erase hi))
      rw [hinter_eq, Measure.prod_prod, hind_pi, ← Finset.insert_erase hi₀,
        Finset.prod_insert (Finset.notMem_erase i₀ S),
        mul_comm ((Measure.infinitePi μ).prod (μ i₀) (Z i₀ ⁻¹' sets i₀))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hfn : Z i = (fun s : ∀ j, α j ↦ s i) ∘ Prod.fst := by
          funext q; simp [Z, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hfn, Set.preimage_comp, ← Measure.map_apply measurable_fst
          (measurable_pi_apply i (hsets i (Finset.mem_of_mem_erase hi)))]
        simp [Measure.map_fst_prod]
      · have hmap_i₀ :
            ((Measure.infinitePi μ).prod (μ i₀)) (Z i₀ ⁻¹' sets i₀) = μ i₀ (sets i₀) := by
          rw [← Measure.map_apply (hZ_meas i₀) (hsets i₀ hi₀), hZ_map i₀]
        exact hmap_i₀.symm
    · have hinter_eq : (⋂ i ∈ S, Z i ⁻¹' sets i) =
          (⋂ i ∈ S, (fun s : ∀ j, α j ↦ s i) ⁻¹' sets i) ×ˢ Set.univ := by
        ext q; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Set.mem_univ, Z]
        refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, trivial⟩, fun ⟨h1, _⟩ i hi ↦ ?_⟩
        · simpa [Function.update_of_ne (fun h' : i = i₀ ↦ hi₀ (h' ▸ hi))] using h i hi
        · simpa [Function.update_of_ne (fun h' : i = i₀ ↦ hi₀ (h' ▸ hi))] using h1 i hi
      have hind_pi := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id))) S hsets
      rw [hinter_eq, Measure.prod_prod, measure_univ, mul_one, hind_pi]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hfn : Z i = (fun s : ∀ j, α j ↦ s i) ∘ Prod.fst := by
        funext q; simp [Z, Function.update_of_ne (fun h : i = i₀ ↦ hi₀ (h ▸ hi))]
      rw [hfn, Set.preimage_comp, ← Measure.map_apply measurable_fst
        (measurable_pi_apply i (hsets i hi))]
      simp [Measure.map_fst_prod]
  have hmap_pi := hZ_ind.map_fun_eq_infinitePi_map hZ_meas
  change ((Measure.infinitePi μ).prod (μ i₀)).map (fun q ↦ fun i ↦ Z i q) = _
  rw [hmap_pi]; congrm Measure.infinitePi fun i ↦ ?_; exact hZ_map i

private lemma measurable_updateFrogSample (d : ℕ) (u : RegularTreeBranch d) (k : ℕ) :
    Measurable (fun q : FrogSample d × StepOutcome d ↦
      Function.update q.1 u (Function.update (q.1 u) k q.2)) := by
  refine measurable_pi_iff.mpr fun v ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hv : v = u
  · subst hv; by_cases hj : j = k
    · subst hj
      have hfn : (fun q : FrogSample d × StepOutcome d ↦
            Function.update q.1 v (Function.update (q.1 v) j q.2) v j) = Prod.snd := by
        funext q; simp only [Function.update_self]
      rw [hfn]; exact measurable_snd
    · have hfn : (fun q : FrogSample d × StepOutcome d ↦
          Function.update q.1 v (Function.update (q.1 v) k q.2) v j) =
          (fun φ : FrogSample d ↦ φ v j) ∘ Prod.fst := by
        funext q; simp only [Function.update_self, Function.update_of_ne hj, Function.comp_apply]
      rw [hfn]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_fst)
  · have hfn : (fun q : FrogSample d × StepOutcome d ↦
        Function.update q.1 u (Function.update (q.1 u) k q.2) v j) =
        (fun φ : FrogSample d ↦ φ v j) ∘ Prod.fst := by
      funext q; simp only [Function.update_of_ne hv, Function.comp_apply]
    rw [hfn]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_fst)

private lemma measurable_applyOutcomeAt (d : ℕ) (n : ℕ) :
    Measurable (fun q : FrogSample d × StepOutcome d ↦ applyOutcomeAt d n q.1 q.2) := by
  refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun k ↦ ?_
  have huniv_eq : (fun q : FrogSample d × StepOutcome d ↦ applyOutcomeAt d n q.1 q.2 u k) =
      fun q ↦ if activeHeadCoord d q.1 n = some (u, k) then q.2 else q.1 u k := by
    funext ⟨φ, out⟩; dsimp only [applyOutcomeAt]
    cases activeHeadCoord d φ n with
    | none => simp only [↓reduceIte, reduceCtorEq]
    | some p₀ =>
      rcases p₀ with ⟨u₀, k₀⟩; dsimp only
      by_cases hu : u = u₀
      · subst hu; by_cases hk : k = k₀
        · subst hk; simp only [Function.update_self, ↓reduceIte]
        · simp only [Function.update_self, Function.update_of_ne hk, Option.some.injEq,
            Prod.mk.injEq, true_and, Eq.comm (a := k₀), hk, ↓reduceIte]
      · simp only [Function.update_of_ne hu, Option.some.injEq, Prod.mk.injEq,
          Eq.comm (a := u₀), hu, false_and, ↓reduceIte]
  rw [huniv_eq]
  have hset : MeasurableSet ((fun q : FrogSample d × StepOutcome d ↦ exploreTraj d q.1 n) ⁻¹'
      {st | (match popNextActive d st with
        | none => none
        | some (pr, _) => some (pr.1, st.used pr.1)) = some (u, k)}) :=
    ((measurable_exploreTraj d n).comp measurable_fst) trivial
  exact Measurable.ite hset measurable_snd
    ((measurable_pi_apply k).comp ((measurable_pi_apply u).comp measurable_fst))

private lemma map_update_frogMeasure (d : ℕ) (p : ℝ) (u : RegularTreeBranch d) (k : ℕ) :
    ((frogMeasure d p).prod (stepMeasure d p)).map
      (fun q : FrogSample d × StepOutcome d ↦
        Function.update q.1 u (Function.update (q.1 u) k q.2)) = frogMeasure d p := by
  let μ₁ := Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p)
  let updK : (ℕ → StepOutcome d) × StepOutcome d → ℕ → StepOutcome d :=
    fun q ↦ Function.update q.1 k q.2
  let updU : FrogSample d × (ℕ → StepOutcome d) → FrogSample d :=
    fun q ↦ Function.update q.1 u q.2
  have hm_updK : Measurable updK := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j = k
    · subst hj; have hfn : (fun q : (ℕ → StepOutcome d) × StepOutcome d ↦ updK q j) = Prod.snd := by
        funext q; simp only [updK, Function.update_self]
      rw [hfn]; exact measurable_snd
    · have hfn : (fun q : (ℕ → StepOutcome d) × StepOutcome d ↦ updK q j) =
          (fun s : ℕ → StepOutcome d ↦ s j) ∘ Prod.fst := by
        funext q; simp only [updK, Function.update_of_ne hj, Function.comp_apply]
      rw [hfn]; exact (measurable_pi_apply j).comp measurable_fst
  have hm_updU : Measurable updU := by
    refine measurable_pi_iff.mpr fun v ↦ ?_
    by_cases hv : v = u
    · subst hv; have hfn : (fun q : FrogSample d × (ℕ → StepOutcome d) ↦ updU q v) = Prod.snd := by
        funext q; simp only [updU, Function.update_self]
      rw [hfn]; exact measurable_snd
    · have hfn : (fun q : FrogSample d × (ℕ → StepOutcome d) ↦ updU q v) =
          (fun φ : FrogSample d ↦ φ v) ∘ Prod.fst := by
        funext q; simp only [updU, Function.update_of_ne hv, Function.comp_apply]
      rw [hfn]; exact (measurable_pi_apply v).comp measurable_fst
  have hinner : (μ₁.prod (stepMeasure d p)).map updK = μ₁ :=
    map_update_infinitePi (fun _ : ℕ ↦ stepMeasure d p) k
  have houter : ((frogMeasure d p).prod μ₁).map updU = frogMeasure d p :=
    map_update_infinitePi (fun _ : RegularTreeBranch d ↦ μ₁) u
  have hstep1 : ((frogMeasure d p).prod (stepMeasure d p)).map
      (fun q : FrogSample d × StepOutcome d ↦
        Function.update q.1 u (Function.update (q.1 u) k q.2)) =
      (((frogMeasure d p).prod μ₁).prod (stepMeasure d p)).map
        (fun q : (FrogSample d × (ℕ → StepOutcome d)) × StepOutcome d ↦
          Function.update q.1.1 u (Function.update q.1.2 k q.2)) := by
    conv_lhs => rw [← houter, ← Measure.map_id (μ := stepMeasure d p)]
    rw [Measure.map_prod_map _ _ hm_updU measurable_id,
      Measure.map_map (measurable_updateFrogSample d u k) (hm_updU.prodMap measurable_id)]
    congr 1; funext ⟨⟨φ, s⟩, r⟩ v j
    simp only [Function.comp_apply, Prod.map_apply, id_eq, updU, Function.update_self,
      Function.update_idem]
  have hassoc : (((frogMeasure d p).prod μ₁).prod (stepMeasure d p)).map
      (fun q : (FrogSample d × (ℕ → StepOutcome d)) × StepOutcome d ↦
        Function.update q.1.1 u (Function.update q.1.2 k q.2)) =
      ((frogMeasure d p).prod (μ₁.prod (stepMeasure d p))).map
        (updU ∘ Prod.map id updK) := by
    rw [← (MeasureTheory.measurePreserving_prodAssoc (frogMeasure d p) μ₁
        (stepMeasure d p)).map_eq,
      Measure.map_map (hm_updU.comp (measurable_id.prodMap hm_updK))
        MeasurableEquiv.prodAssoc.measurable]
    rfl
  rw [hstep1, hassoc, ← Measure.map_map hm_updU (measurable_id.prodMap hm_updK),
    ← Measure.map_prod_map _ _ measurable_id hm_updK, Measure.map_id, hinner, houter]

private lemma map_applyOutcomeAt_eq (d : ℕ) (p : ℝ) (n : ℕ) :
    ((frogMeasure d p).prod (stepMeasure d p)).map
      (fun q : FrogSample d × StepOutcome d ↦ applyOutcomeAt d n q.1 q.2) = frogMeasure d p := by
  have hm_app := measurable_applyOutcomeAt d n
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hm_app hS]
  let A : Option (RegularTreeBranch d × ℕ) → Set (FrogSample d) :=
    fun idx ↦ (exploreTraj d · n) ⁻¹' {st | (match popNextActive d st with
      | none => none
      | some (pr, _) => some (pr.1, st.used pr.1)) = idx}
  have hA_meas : ∀ idx, MeasurableSet (A idx) := fun idx ↦ (measurable_exploreTraj d n) trivial
  have hpre_split : (fun q : FrogSample d × StepOutcome d ↦ applyOutcomeAt d n q.1 q.2) ⁻¹' S =
      ⋃ idx, ((Prod.fst : FrogSample d × StepOutcome d → FrogSample d) ⁻¹' A idx ∩
        ((fun q ↦ applyOutcomeAt d n q.1 q.2) ⁻¹' S)) := by ext ⟨φ, out⟩; simp [A]
  have hS_split : S = ⋃ idx, (A idx ∩ S) := by ext φ; simp [A]
  conv_lhs => rw [hpre_split]
  conv_rhs => rw [hS_split]
  rw [measure_iUnion
    (f := fun idx ↦ (Prod.fst : FrogSample d × StepOutcome d → FrogSample d) ⁻¹' A idx ∩
      ((fun q ↦ applyOutcomeAt d n q.1 q.2) ⁻¹' S))
    (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.1.symm.trans h2.1))
    (fun idx ↦ ((hA_meas idx).preimage measurable_fst).inter (hm_app hS)),
    measure_iUnion
    (f := fun idx ↦ A idx ∩ S)
    (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.1.symm.trans h2.1))
    (fun idx ↦ (hA_meas idx).inter hS)]
  refine tsum_congr fun idx ↦ ?_
  cases idx with
  | none =>
    have heq_none : ((Prod.fst : FrogSample d × StepOutcome d → FrogSample d) ⁻¹' A none ∩
        ((fun q ↦ applyOutcomeAt d n q.1 q.2) ⁻¹' S)) = (A none ∩ S) ×ˢ Set.univ := by
      ext ⟨φ, out⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by
          simp only [A, Set.mem_preimage, Set.mem_ofPred_eq] at h1
          simpa [applyOutcomeAt, activeHeadCoord, h1] using h2⟩, trivial⟩,
        fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, by
          simp only [A, Set.mem_preimage, Set.mem_ofPred_eq] at h1
          simpa [applyOutcomeAt, activeHeadCoord, h1] using h2⟩⟩
    rw [heq_none, Measure.prod_prod, measure_univ, mul_one]
  | some p₀ =>
    rcases p₀ with ⟨u, k⟩
    let updUK : FrogSample d × StepOutcome d → FrogSample d :=
      fun q ↦ Function.update q.1 u (Function.update (q.1 u) k q.2)
    have heq_some :
        ((Prod.fst : FrogSample d × StepOutcome d → FrogSample d) ⁻¹' A (some (u, k)) ∩
        ((fun q ↦ applyOutcomeAt d n q.1 q.2) ⁻¹' S)) =
        updUK ⁻¹' (A (some (u, k)) ∩ S) := by
      ext ⟨φ, out⟩; simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hcoord, happ⟩
        simp only [A, Set.mem_preimage, Set.mem_ofPred_eq] at hcoord
        have hupd_eq : updUK (φ, out) = applyOutcomeAt d n φ out := by
          simp [updUK, applyOutcomeAt, activeHeadCoord, hcoord]
        exact ⟨by
            change (match popNextActive d (exploreTraj d (updUK (φ, out)) n) with
              | none => none
              | some (pr, _) => some (pr.1, (exploreTraj d (updUK (φ, out)) n).used pr.1)) =
              some (u, k)
            rw [hupd_eq, exploreTraj_applyOutcomeAt]; exact hcoord,
          hupd_eq ▸ happ⟩
      · rintro ⟨hcoord', hS'⟩
        simp only [A, Set.mem_preimage, Set.mem_ofPred_eq] at hcoord'
        let ψ := updUK (φ, out)
        have hφ_eq : applyOutcomeAt d n ψ (φ u k) = φ := by
          rw [show applyOutcomeAt d n ψ (φ u k) =
            Function.update ψ u (Function.update (ψ u) k (φ u k)) by
            simp [applyOutcomeAt, activeHeadCoord, ψ, hcoord']]
          funext v j; by_cases hv : v = u
          · subst hv; by_cases hj : j = k
            · subst hj; simp only [ψ, updUK, Function.update_self]
            · simp only [ψ, updUK, Function.update_self, Function.update_of_ne hj]
          · simp only [ψ, updUK, Function.update_of_ne hv]
        have hcoord : (match popNextActive d (exploreTraj d φ n) with
            | none => none
            | some (pr, _) => some (pr.1, (exploreTraj d φ n).used pr.1)) = some (u, k) := by
          rw [← hφ_eq, exploreTraj_applyOutcomeAt]; exact hcoord'
        exact ⟨hcoord, (show applyOutcomeAt d n φ out = updUK (φ, out) by
          simp [updUK, applyOutcomeAt, activeHeadCoord, hcoord]) ▸ hS'⟩
    rw [heq_some, ← Measure.map_apply (measurable_updateFrogSample d u k)
      ((hA_meas (some (u, k))).inter hS), map_update_frogMeasure d p u k]

private lemma map_coupleHorizon_eq {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (unifSeqMeasure.prod (frogMeasure d p)).map (coupleHorizon d p n) = frogMeasure d p := by
  induction n with
  | zero =>
    rw [show coupleHorizon d p 0 = Prod.snd from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  | succ n ih =>
    let μ := unifSeqMeasure.prod (frogMeasure d p)
    let X : (ℕ → ℝ) × FrogSample d → FrogSample d := coupleHorizon d p n
    let Y : (ℕ → ℝ) × FrogSample d → ℝ := fun q ↦ q.1 (n + 1)
    let updFn : FrogSample d × ℝ → FrogSample d := fun q ↦
      applyOutcomeAt d n q.1 (decodeStep d p (activeHeadPerm d q.1 n) q.2)
    have hm_X : Measurable X := measurable_coupleHorizon d p n
    have hm_Y : Measurable Y := (measurable_pi_apply (n + 1)).comp measurable_fst
    let updCoord : (ℕ → ℝ) × ℝ → ℕ → ℝ := fun q ↦ Function.update q.1 (n + 1) q.2
    have hm_updCoord : Measurable updCoord := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      by_cases hi : i = n + 1
      · subst hi
        have hfn : (fun q : (ℕ → ℝ) × ℝ ↦ updCoord q (n + 1)) = Prod.snd := by
          ext q; simp only [updCoord, Function.update_self]
        rw [hfn]; exact measurable_snd
      · have hfn : (fun q : (ℕ → ℝ) × ℝ ↦ updCoord q i) =
            (fun U : ℕ → ℝ ↦ U i) ∘ Prod.fst := by
          ext q; simp only [updCoord, Function.update_of_ne hi, Function.comp_apply]
        rw [hfn]; exact (measurable_pi_apply i).comp measurable_fst
    let recomb : ((ℕ → ℝ) × FrogSample d) × ℝ → (ℕ → ℝ) × FrogSample d :=
      fun q ↦ (Function.update q.1.1 (n + 1) q.2, q.1.2)
    have hm_recomb : Measurable recomb := by
      refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_snd.comp measurable_fst)
      by_cases hi : i = n + 1
      · subst hi
        have hfn : (fun q : ((ℕ → ℝ) × FrogSample d) × ℝ ↦ (recomb q).1 (n + 1)) = Prod.snd := by
          ext q; simp only [recomb, Function.update_self]
        rw [hfn]; exact measurable_snd
      · have hfn : (fun q : ((ℕ → ℝ) × FrogSample d) × ℝ ↦ (recomb q).1 i) =
            (fun U : ℕ → ℝ ↦ U i) ∘ (Prod.fst ∘ Prod.fst) := by
          ext q; simp only [recomb, Function.update_of_ne hi, Function.comp_apply]
        rw [hfn]; exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hrecomb_map : (μ.prod unif01Measure).map recomb = μ := by
      let reord : ((ℕ → ℝ) × FrogSample d) × ℝ → ((ℕ → ℝ) × ℝ) × FrogSample d :=
        fun q ↦ ((q.1.1, q.2), q.1.2)
      have hswap_mp : MeasurePreserving (Prod.swap : FrogSample d × ℝ → ℝ × FrogSample d)
          ((frogMeasure d p).prod unif01Measure) (unif01Measure.prod (frogMeasure d p)) :=
        ⟨measurable_swap, Measure.prod_swap⟩
      have hreord_mp : MeasurePreserving reord (μ.prod unif01Measure)
          ((unifSeqMeasure.prod unif01Measure).prod (frogMeasure d p)) :=
        (MeasureTheory.measurePreserving_prodAssoc unifSeqMeasure unif01Measure
          (frogMeasure d p)).symm.comp
          (((MeasurePreserving.id unifSeqMeasure).prod hswap_mp).comp
            (MeasureTheory.measurePreserving_prodAssoc unifSeqMeasure (frogMeasure d p)
              unif01Measure))
      have hcomm : (μ.prod unif01Measure).map recomb =
          ((unifSeqMeasure.prod unif01Measure).prod (frogMeasure d p)).map
            (Prod.map updCoord id) := by
        rw [← hreord_mp.map_eq, Measure.map_map (hm_updCoord.prodMap measurable_id)
          hreord_mp.measurable]
        rfl
      have hupd_eq : (unifSeqMeasure.prod unif01Measure).map updCoord = unifSeqMeasure := by
        rw [unifSeqMeasure_def]
        exact map_update_infinitePi (fun _ : ℕ ↦ unif01Measure) (n + 1)
      rw [hcomm, ← Measure.map_prod_map _ _ hm_updCoord measurable_id, Measure.map_id, hupd_eq]
    have hcongr_n : ∀ {k : ℕ} {U₁ U₂ : ℕ → ℝ}, (∀ i ≤ k, U₁ i = U₂ i) → ∀ ω,
        coupleHorizon d p k (U₁, ω) = coupleHorizon d p k (U₂, ω) := by
      intro k U₁ U₂ h ω; induction k with
      | zero => rfl
      | succ m ihm =>
        simp only [coupleHorizon]
        rw [ihm (fun i hi ↦ h i (Nat.le_succ_of_le hi)), h (m + 1) le_rfl]
    have hXY_map : μ.map (fun q ↦ (X q, Y q)) = (frogMeasure d p).prod unif01Measure := by
      rw [← hrecomb_map, Measure.map_map (hm_X.prodMk hm_Y) hm_recomb]
      have hcomp_eq : ((fun q ↦ (X q, Y q)) ∘ recomb) = Prod.map X id := by
        funext ⟨⟨U, ω⟩, r⟩
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq, X, Y, recomb]
        refine Prod.ext
          (hcongr_n (k := n) (fun i hi ↦ Function.update_of_ne (by omega : i ≠ n + 1) r U) ω)
          (Function.update_self (f := U) (a := n + 1) (v := r))
      rw [hcomp_eq, ← Measure.map_prod_map _ _ hm_X measurable_id, Measure.map_id, ih]
    have hm_upd : Measurable updFn := measurable_applyDecoded d p n measurable_fst measurable_snd
    change μ.map (updFn ∘ (fun q ↦ (X q, Y q))) = frogMeasure d p
    rw [← Measure.map_map hm_upd (hm_X.prodMk hm_Y), hXY_map]
    suffices hstep_eq : ((frogMeasure d p).prod unif01Measure).map updFn =
        ((frogMeasure d p).prod (stepMeasure d p)).map
          (fun q : FrogSample d × StepOutcome d ↦ applyOutcomeAt d n q.1 q.2) by
      rw [hstep_eq, map_applyOutcomeAt_eq d p n]
    have hm_app := measurable_applyOutcomeAt d n
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hm_upd hS, Measure.map_apply hm_app hS,
      Measure.prod_apply (hm_upd hS), Measure.prod_apply (hm_app hS)]
    refine lintegral_congr fun φ ↦ ?_
    let slice : Set (StepOutcome d) :=
      (Prod.mk φ) ⁻¹' ((fun q : FrogSample d × StepOutcome d ↦ applyOutcomeAt d n q.1 q.2) ⁻¹' S)
    have hslice_m : MeasurableSet slice :=
      (hm_app hS).preimage (measurable_const.prodMk measurable_id)
    have hpre_eq : Prod.mk φ ⁻¹' (updFn ⁻¹' S) =
        (decodeStep d p (activeHeadPerm d φ n)) ⁻¹' slice := rfl
    rw [hpre_eq, ← Measure.map_apply (measurable_decodeStep d p _) hslice_m, map_decodeStep_eq hp]

private lemma measurable_uExploreTraj (d : ℕ) (p : ℝ) (n : ℕ) :
    Measurable (fun U : ℕ → ℝ ↦ uExploreTraj d p U n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let stepFn : ExploreState d × ℝ → ExploreState d := fun q ↦
      match popNextActive d q.1 with
      | none => q.1
      | some pr_rest =>
          exploreStepWith d q.1 pr_rest.1 pr_rest.2
            (decodeStep d p (neighborOrder d q.1.visited pr_rest.1.2) q.2)
    have hm_step : Measurable stepFn := by
      refine measurable_to_countable fun q₀ ↦ ?_
      have hunion : stepFn ⁻¹' Singleton.singleton (stepFn q₀) =
          ⋃ st : ExploreState d,
            ((Prod.fst : ExploreState d × ℝ → ExploreState d) ⁻¹'
              Singleton.singleton st) ∩
              ((Prod.snd : ExploreState d × ℝ → ℝ) ⁻¹'
                ((fun r ↦ stepFn (st, r)) ⁻¹' Singleton.singleton (stepFn q₀))) := by
        ext ⟨st, r⟩; simp
      rw [hunion]
      refine MeasurableSet.iUnion fun st ↦
        ((measurableSet_singleton st).preimage measurable_fst).inter ?_
      have hm_st : Measurable (fun r : ℝ ↦ stepFn (st, r)) := by
        simp only [stepFn]
        cases popNextActive d st with
        | none => exact measurable_const
        | some pr_rest =>
          have hm_out : Measurable (exploreStepWith d st pr_rest.1 pr_rest.2) :=
            measurable_to_countable fun _ ↦ (Set.toFinite _).measurableSet
          exact hm_out.comp
            (measurable_decodeStep d p (neighborOrder d st.visited pr_rest.1.2))
      exact (hm_st (measurableSet_singleton (stepFn q₀))).preimage measurable_snd
    convert hm_step.comp (ih.prodMk (measurable_pi_apply (n + 1))) using 1
    funext U; simp only [uExploreTraj_succ, Function.comp_apply, stepFn]
    cases popNextActive d (uExploreTraj d p U n) <;> rfl

/-- **Subcritical and critical extinction of the frog model (Section 2)**: for $d \ge 2$ and
$0 \le p \le \mathrm{theoremLowerBound}\,d$, the frog model on $\mathbb{T}_d$ dies out almost
surely. -/
theorem measureReal_frogSurvives_eq_zero_of_le_theoremLowerBound {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 ≤ p) (hple : p ≤ theoremLowerBound d) :
    (frogMeasure d p).real (FrogSurvives d) = 0 := by
  have hp1 : p ≤ 1 := hple.trans (theoremLowerBound_lt_one hd).le
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  let B : ℕ → Set (FrogSample d) := fun n ↦ {φ | (exploreTraj d φ n).active ≠ []}
  let C : ℕ → Set (ℕ → ℝ) := fun n ↦ {U | (uExploreTraj d p U n).active ≠ []}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ by
    change MeasurableSet
      ((fun φ ↦ exploreTraj d φ n) ⁻¹' {st : ExploreState d | st.active ≠ []})
    exact (measurable_exploreTraj d n) trivial
  have hC_meas : ∀ n, MeasurableSet (C n) := fun n ↦ by
    change MeasurableSet
      ((fun U ↦ uExploreTraj d p U n) ⁻¹' {st : ExploreState d | st.active ≠ []})
    exact (measurable_uExploreTraj d p n) trivial
  have hB_anti : Antitone B := antitone_nat_of_succ_le fun n φ hsucc hnil ↦
    hsucc (by simp [exploreTraj_succ, (popNextActive_eq_none_iff _).mpr hnil, hnil])
  have hC_anti : Antitone C := antitone_nat_of_succ_le fun n U hsucc hnil ↦
    hsucc (by simp [uExploreTraj_succ, (popNextActive_eq_none_iff _).mpr hnil, hnil])
  have hmeas_eq : ∀ n, (frogMeasure d p) (B n) = unifSeqMeasure (C n) := fun n ↦ by
    rw [← map_coupleHorizon_eq hp n, Measure.map_apply (measurable_coupleHorizon d p n) (hB_meas n)]
    have hpre : coupleHorizon d p n ⁻¹' B n = C n ×ˢ Set.univ := by
      ext ⟨U, ω⟩; simp [B, C, exploreTraj_coupleHorizon_eq]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hlim_B := tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
    ⟨0, measure_ne_top (frogMeasure d p) (B 0)⟩
  have hlim_C := tendsto_measure_iInter_atTop (fun n ↦ (hC_meas n).nullMeasurableSet) hC_anti
    ⟨0, measure_ne_top unifSeqMeasure (C 0)⟩
  have hlim_B' : Tendsto (fun n ↦ unifSeqMeasure (C n)) atTop
      (𝓝 ((frogMeasure d p) (⋂ n, B n))) := by
    have h1 : Tendsto (fun n ↦ (frogMeasure d p) (B n)) atTop
        (𝓝 ((frogMeasure d p) (⋂ n, B n))) := hlim_B
    simpa only [hmeas_eq] using h1
  have hC_inter_zero : unifSeqMeasure (⋂ n, C n) = 0 := by
    have hae := uExploreTraj_ae_eventually_empty hd hp0 hple
    rw [ae_iff] at hae; convert hae using 2; ext U; simp [C]
  have hB_inter_zero : (frogMeasure d p) (⋂ n, B n) = 0 := by
    rw [tendsto_nhds_unique hlim_B' hlim_C, hC_inter_zero]
  have hsub : FrogSurvives d ⊆ ⋂ n, B n := fun φ hsurv ↦
    Set.mem_iInter.mpr fun n hnil ↦ not_mem_frogSurvives_of_active_eq_nil hnil hsurv
  rw [measureReal_def, measure_mono_null hsub hB_inter_zero, ENNReal.toReal_zero]

/-- **Lower bound of Theorem 1**: for every $d \ge 2$, the critical
parameter $p_c(d)$ of the frog model on $\mathbb{T}_d$ with geometric lifetime satisfies
$\frac{2(d+1)}{\sqrt{4d^2+4d-3}+2d+1} \le p_c(d)$. -/
theorem theoremLowerBound_le_pCrit {d : ℕ} (hd : 2 ≤ d) :
    theoremLowerBound d ≤ pCrit d := by
  let S := {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (FrogSurvives d)}
  have hne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, measureReal_frogSurvives_one_pos (by omega)⟩
  refine le_csInf hne fun p hp ↦ ?_
  by_contra hlt; push Not at hlt
  have hzero := measureReal_frogSurvives_eq_zero_of_le_theoremLowerBound hd hp.1.1 hlt.le
  linarith [hp.2]

end ExplorationAndLowerBound

end Papers.arxiv_2206_13695
