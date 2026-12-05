module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.SeparatorExistence
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 4 (`learn-separator`) and Lemmas `lem:learn-separator`, `lem:learn-separator-complexity`

This module formalizes **Algorithm 4 (`alg:learn-separator`, `main.tex:1063-1123`)** together with
**Lemma `lem:learn-separator`** (`main.tex:774-781, 1235-1265`) and
**Lemma `lem:learn-separator-complexity`** (`main.tex:783-797`) of Afshar and Goodrich
(`arXiv:2208.04216`).

## Main definitions

- `queryEstimates`: 1-round parallel descendant-count estimation for a list of vertices.
- `SepTape`, `sepTapePMF`: pre-sampled random tape for Phases 1 and 2 of Algorithm 4.
- `learnSeparatorPhase2`, `learnSeparatorDet`, `learnSeparatorAlg`: **Algorithm 4
  (`alg:learn-separator`)**.
- `sepThreshold`: explicit size threshold `N_sep(c, d)`.

## Main results

- `learnSeparator_spec`: non-asymptotic correctness (`≥ 1 - 1 / |V|`) and deterministic query/round
  bounds (`≤ (2 c + 38) |V|` queries in `≤ 4` rounds).
- `lemma_learn_separator`: **Lemma `lem:learn-separator`** (`main.tex:774-781, 1235-1265`).
- `lemma_learn_separator_complexity`: **Lemma `lem:learn-separator-complexity`**
  (`main.tex:783-797`).
-/

public section

namespace Papers.arxiv_2208_04216

section LearnSeparator

variable {V : Type}

/-- Query `path(s, X s i)` for all `s ∈ L` and `i : Fin K` in 1 parallel round (`L.length * K`
queries), returning a map `s ↦ count(s, X s)` on `L`. -/
def queryEstimates [DecidableEq V] (L : List V) {K : ℕ} (X : V → Fin K → V) :
    ParQueryAlg (V × V) (V → ℕ) :=
  let qs : List (V × Fin K) := L.flatMap fun s => (List.finRange K).map fun i => (s, i)
  (ParQueryAlg.queryBatch (qs.map fun p => (p.1, X p.1 p.2))).map fun ans =>
    let hits := ((qs.zip ans).filterMap fun p => if p.2 then some p.1 else none).toFinset
    fun s => (Finset.univ.filter fun i : Fin K => (s, i) ∈ hits).card

theorem numQueries_queryEstimates [DecidableEq V] (oracle : V × V → Bool) (L : List V)
    {K : ℕ} (X : V → Fin K → V) :
    ParQueryAlg.numQueries oracle (queryEstimates L X) = L.length * K := by
  simp only [queryEstimates, ParQueryAlg.numQueries_map, ParQueryAlg.numQueries_queryBatch,
    List.length_map, List.length_flatMap, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul]

theorem numRounds_queryEstimates [DecidableEq V] (oracle : V × V → Bool) (L : List V)
    {K : ℕ} (X : V → Fin K → V) :
    ParQueryAlg.numRounds oracle (queryEstimates L X) = 1 := by
  simp [queryEstimates]

theorem eval_queryEstimates [DecidableEq V] (G : Digraph V) (L : List V) {K : ℕ}
    (X : V → Fin K → V) {s : V} (hs : s ∈ L) :
    ParQueryAlg.eval (pairPathOracle G) (queryEstimates L X) s = sampleCount G s (X s) := by
  simp only [queryEstimates, ParQueryAlg.eval_map, ParQueryAlg.eval_queryBatch, List.map_map]
  set qs : List (V × Fin K) := L.flatMap fun s => (List.finRange K).map fun i => (s, i)
  have hmem : ∀ i : Fin K,
      (s, i) ∈ ((qs.zip (qs.map ((pairPathOracle G) ∘ fun p => (p.1, X p.1 p.2)))).filterMap
        fun p => if p.2 then some p.1 else none).toFinset ↔
      pathQuery G s (X s i) = true := by
    intro i
    rw [List.mem_toFinset, mem_filterMap_zip_map_iff]
    simp only [qs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_finRange, true_and,
      Function.comp_apply, pairPathOracle_eq_pathQuery]
    exact ⟨fun h => h.2, fun h => ⟨⟨s, hs, i, rfl, rfl⟩, h⟩⟩
  rw [sampleCount_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem i]

/-- Pre-sampled random tape for Algorithm 4 (`alg:learn-separator`): Phase 1 sample `S₀` from `Y`,
Phase 1 degree-estimate samples `X₁`, and Phase 2 degree-estimate samples `X₂`. -/
abbrev SepTape (V : Type) (m K : ℕ) :=
  (Fin m → V) × (V → Fin K → V) × (V → Fin K → V)

/-- Product distribution on `SepTape V m K`. -/
noncomputable def sepTapePMF (V : Type) [Fintype V] [Nonempty V] (Y : Finset V) (m K : ℕ) :
    PMF (SepTape V m K) :=
  let μS : PMF (Fin m → V) :=
    if hY : Y.Nonempty then sampleFinset Y hY m
    else PMF.pure (fun _ => Classical.arbitrary V)
  let μX : PMF (V → Fin K → V) :=
    Cslib.Probability.PMF.pi fun _ : V =>
      sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K
  μS.bind fun S₀ => μX.bind fun X₁ => μX.map fun X₂ => (S₀, X₁, X₂)

/-- Projecting a universal `StepTape V m` at coordinate `⟨Y, hY⟩` pushes the universal separator
product tape onto `sepTapePMF V Y m K`. -/
theorem map_eval_stepTape_eq_sepTapePMF [Fintype V] [Nonempty V] {Y : Finset V} (hY : Y.Nonempty)
    (m K : ℕ) :
    let μX : PMF (V → Fin K → V) :=
      Cslib.Probability.PMF.pi fun _ : V =>
        sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K
    ((stepTapePMF V m).bind fun S_all => μX.bind fun X₁ => μX.map fun X₂ => (S_all, X₁, X₂)).map
      (fun ω => (ω.1 ⟨Y, hY⟩, ω.2.1, ω.2.2)) = sepTapePMF V Y m K := by
  intro μX
  unfold sepTapePMF
  rw [dite_eq_left hY, ← stepTapePMF_map_eval V m ⟨Y, hY⟩]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rfl

/-- Phase 2 of Algorithm 4 (`alg:learn-separator`, `main.tex:1108-1120`): if `|Y'| * K ≤ |V|`,
estimate `|D(s)|` for every `s ∈ Y'` in 1 parallel round (`≤ |V|` queries) and return the first
`s ∈ Y'` whose estimate lies in `[K / (d + 1), K d / (d + 1)]`. -/
noncomputable def learnSeparatorPhase2 [Fintype V] [DecidableEq V] (d K : ℕ) (Y' : Finset V)
    (X₂ : V → Fin K → V) : ParQueryAlg (V × V) (Option V) :=
  if Y'.card * K ≤ Fintype.card V then
    let L := Y'.toList
    (queryEstimates L X₂).map fun est =>
      L.find? fun s => decide (K ≤ est s * (d + 1) ∧ est s * (d + 1) ≤ K * d)
  else .ret none

/-- Full deterministic body of **Algorithm 4 (`alg:learn-separator`, `main.tex:1063-1123`)** on
a pre-sampled tape `ω = (S₀, X₁, X₂)`. -/
noncomputable def learnSeparatorDet [Fintype V] [DecidableEq V] (d c m K : ℕ) (r v : V)
    (Y : Finset V) (ω : SepTape V m K) : ParQueryAlg (V × V) (Option V) :=
  if Y.card * K ≤ Fintype.card V then
    learnSeparatorPhase2 d K Y ω.2.2
  else
    let S := (r :: v :: (List.finRange m).map ω.1).dedup
    (queryEstimates S ω.2.1).bind fun est₁ =>
      if S.all fun s => decide (est₁ s * (d + 1) < K) then .ret none
      else if S.all fun s => decide (K * d < est₁ s * (d + 1)) then .ret none
      else
        match S.find? fun s => decide (K ≤ est₁ s * (d + 1) ∧ est₁ s * (d + 1) ≤ K * d) with
        | some s => .ret (some s)
        | none =>
            let isSmall : V → Bool := fun s => decide (est₁ s * (d + 1) < K)
            let isLarge : V → Bool := fun s => decide (K * d < est₁ s * (d + 1))
            (filterSeparatorAlg S Y c isSmall isLarge).bind fun Y' =>
              learnSeparatorPhase2 d K Y' ω.2.2

/-- Randomized parallel **Algorithm 4 (`alg:learn-separator`, `main.tex:1063-1123`)**. -/
noncomputable def learnSeparatorAlg [Fintype V] [DecidableEq V] [Nonempty V]
    (d c m K : ℕ) (r v : V) (Y : Finset V) : RandParAlg (V × V) (Option V) :=
  (sepTapePMF V Y m K).map (learnSeparatorDet d c m K r v Y)

theorem learnSeparatorAlg_eq [Fintype V] [DecidableEq V] [Nonempty V]
    (d c m K : ℕ) (r v : V) (Y : Finset V) :
    learnSeparatorAlg d c m K r v Y =
      (sepTapePMF V Y m K).map (learnSeparatorDet d c m K r v Y) := by rfl

theorem numQueries_learnSeparatorPhase2_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (d K : ℕ) (Y' : Finset V) (X₂ : V → Fin K → V) :
    ParQueryAlg.numQueries oracle (learnSeparatorPhase2 d K Y' X₂) ≤ Fintype.card V := by
  unfold learnSeparatorPhase2
  split_ifs with hle
  · simp only [ParQueryAlg.numQueries_map, numQueries_queryEstimates, Finset.length_toList]
    exact hle
  · simp

theorem numRounds_learnSeparatorPhase2_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (d K : ℕ) (Y' : Finset V) (X₂ : V → Fin K → V) :
    ParQueryAlg.numRounds oracle (learnSeparatorPhase2 d K Y' X₂) ≤ 1 := by
  unfold learnSeparatorPhase2
  split_ifs
  · simp [numRounds_queryEstimates]
  · simp

theorem numQueries_learnSeparatorDet_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (d c m K : ℕ) (r v : V) (Y : Finset V) (ω : SepTape V m K) :
    ParQueryAlg.numQueries oracle (learnSeparatorDet d c m K r v Y ω) ≤
      (m + 2) * K + (m + 2) * (m + 2) + 2 * c * Fintype.card V + Fintype.card V := by
  unfold learnSeparatorDet
  split_ifs with hle
  · exact (numQueries_learnSeparatorPhase2_le oracle d K Y ω.2.2).trans (by omega)
  · simp only [ParQueryAlg.numQueries_bind, numQueries_queryEstimates]
    set S := (r :: v :: (List.finRange m).map ω.1).dedup
    have hSlen : S.length ≤ m + 2 := by
      calc S.length ≤ (r :: v :: (List.finRange m).map ω.1).length :=
            List.Sublist.length_le (List.dedup_sublist _)
        _ = m + 2 := by simp
    have hSK : S.length * K ≤ (m + 2) * K := Nat.mul_le_mul_right K hSlen
    split_ifs
    · simp; omega
    · simp; omega
    · split
      · simp; omega
      · simp only [ParQueryAlg.numQueries_bind]
        set est₁ := ParQueryAlg.eval oracle (queryEstimates S ω.2.1)
        set isSmall : V → Bool := fun s => decide (est₁ s * (d + 1) < K)
        set isLarge : V → Bool := fun s => decide (K * d < est₁ s * (d + 1))
        set Y' := ParQueryAlg.eval oracle (filterSeparatorAlg S Y c isSmall isLarge)
        have h1 := numQueries_filterSeparatorAlg_le oracle S Y c isSmall isLarge
        have h2 := numQueries_learnSeparatorPhase2_le oracle d K Y' ω.2.2
        have hSsq : S.length * S.length ≤ (m + 2) * (m + 2) := Nat.mul_le_mul hSlen hSlen
        have hYle : Y.card ≤ Fintype.card V := Finset.card_le_univ Y
        have h2c : 2 * c * Y.card ≤ 2 * c * Fintype.card V := Nat.mul_le_mul_left _ hYle
        omega

theorem numRounds_learnSeparatorDet_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (d c m K : ℕ) (r v : V) (Y : Finset V) (ω : SepTape V m K) :
    ParQueryAlg.numRounds oracle (learnSeparatorDet d c m K r v Y ω) ≤ 4 := by
  unfold learnSeparatorDet
  split_ifs
  · exact (numRounds_learnSeparatorPhase2_le oracle d K Y ω.2.2).trans (by omega)
  · simp only [ParQueryAlg.numRounds_bind, numRounds_queryEstimates]
    split_ifs
    · simp
    · simp
    · split
      · simp
      · simp only [ParQueryAlg.numRounds_bind, numRounds_filterSeparatorAlg]
        set S := (r :: v :: (List.finRange m).map ω.1).dedup
        set est₁ := ParQueryAlg.eval oracle (queryEstimates S ω.2.1)
        set Y' := ParQueryAlg.eval oracle (filterSeparatorAlg S Y c
          (fun s => decide (est₁ s * (d + 1) < K)) (fun s => decide (K * d < est₁ s * (d + 1))))
        have h2 := numRounds_learnSeparatorPhase2_le oracle d K Y' ω.2.2
        omega

/-- Phase 2 failure bound: for any fixed `Y'` containing a repaired even-separator `e` with
`|Y'| * K ≤ |V|`, Phase 2 fails to return a near-separator with probability at most
`(Y'.card + 2) / (2 * |V|²)`. -/
private theorem learnSeparatorPhase2_fail_le [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {d K : ℕ}
    (hd : 1 ≤ d) (hn : 2 * (d + 1) ≤ Fintype.card V)
    (hK : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ))
    {Y' : Finset V} (hYK : Y'.card * K ≤ Fintype.card V)
    {e : V} (heY' : e ∈ Y') (heSep : IsRepairedEvenSeparator G d e) :
    let μX : PMF (V → Fin K → V) :=
      Cslib.Probability.PMF.pi fun _ : V =>
        sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K
    (μX.toOuterMeasure {X₂ |
      match ParQueryAlg.eval (pairPathOracle G) (learnSeparatorPhase2 d K Y' X₂) with
      | some w => ¬IsNearSeparator G d w
      | none => True}).toReal ≤
      ((Y'.card : ℝ) + 2) / (2 * (Fintype.card V : ℝ) ^ 2) := by
  classical
  intro μX
  have hn2 : 2 ≤ Fintype.card V := by omega
  let badE : Set (V → Fin K → V) :=
    {X₂ | sampleCount G e (X₂ e) * (d + 1) < K ∨ K * d < sampleCount G e (X₂ e) * (d + 1)}
  let badS : V → Set (V → Fin K → V) := fun s =>
    {X₂ | ¬IsNearSeparator G d s ∧
      K ≤ sampleCount G s (X₂ s) * (d + 1) ∧ sampleCount G s (X₂ s) * (d + 1) ≤ K * d}
  have hsub : {X₂ : V → Fin K → V |
      match ParQueryAlg.eval (pairPathOracle G) (learnSeparatorPhase2 d K Y' X₂) with
      | some w => ¬IsNearSeparator G d w
      | none => True} ⊆ badE ∪ ⋃ s ∈ Y', badS s := by
    intro X₂ hfail
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨hgoodE, hgoodS⟩
    simp only [Set.mem_ofPred_eq, learnSeparatorPhase2, ite_eq_left hYK,
      ParQueryAlg.eval_map] at hfail
    set est := ParQueryAlg.eval (pairPathOracle G) (queryEstimates Y'.toList X₂)
    set pred : V → Bool := fun s => decide (K ≤ est s * (d + 1) ∧ est s * (d + 1) ≤ K * d)
    cases hfind : Y'.toList.find? pred with
    | some w =>
      rw [hfind] at hfail
      have hwL : w ∈ Y'.toList := List.mem_of_find?_eq_some hfind
      have hwY' : w ∈ Y' := Finset.mem_toList.mp hwL
      have hwp_bool : pred w = true := List.find?_some hfind
      have hwp : K ≤ est w * (d + 1) ∧ est w * (d + 1) ≤ K * d :=
        of_decide_eq_true hwp_bool
      have hest_w : est w = sampleCount G w (X₂ w) := eval_queryEstimates G Y'.toList X₂ hwL
      rw [hest_w] at hwp
      exact hgoodS w hwY' ⟨hfail, hwp⟩
    | none =>
      have heL : e ∈ Y'.toList := Finset.mem_toList.mpr heY'
      have hest_e : est e = sampleCount G e (X₂ e) := eval_queryEstimates G Y'.toList X₂ heL
      have hgoodE' : K ≤ sampleCount G e (X₂ e) * (d + 1) ∧
          sampleCount G e (X₂ e) * (d + 1) ≤ K * d := by
        simp only [badE, Set.mem_ofPred_eq, not_or, not_lt] at hgoodE
        exact hgoodE
      have hpe : pred e = true := decide_eq_true (by rwa [hest_e])
      exact List.find?_eq_none.mp hfind e heL hpe
  have hbadE_le : (μX.toOuterMeasure badE).toReal ≤ 2 / (2 * (Fintype.card V : ℝ) ^ 2) := by
    let E₁ : Set (V → Fin K → V) := {X₂ | sampleCount G e (X₂ e) * (d + 1) < K}
    let E₂ : Set (V → Fin K → V) := {X₂ | K * d < sampleCount G e (X₂ e) * (d + 1)}
    have hE₁ : (μX.toOuterMeasure E₁).toReal ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
      have hpre : E₁ = (fun X₂ : V → Fin K → V => X₂ e) ⁻¹'
          {X : Fin K → V | (sampleCount G e X : ℝ) < (K : ℝ) / ((d : ℝ) + 1)} := by
        ext X₂; simp only [E₁, Set.mem_ofPred_eq, Set.mem_preimage, count_lt_div_iff]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
      exact eq1a_hoeffding G e hd hn2 hK (repairedEvenSeparator_ge_eq1a hd hn heSep)
    have hE₂ : (μX.toOuterMeasure E₂).toReal ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
      have hpre : E₂ = (fun X₂ : V → Fin K → V => X₂ e) ⁻¹'
          {X : Fin K → V | (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) < (sampleCount G e X : ℝ)} := by
        ext X₂; simp only [E₂, Set.mem_ofPred_eq, Set.mem_preimage, div_lt_count_iff]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
      exact eq1b_hoeffding G e hd hn2 hK heSep.2
    have hunion : (μX.toOuterMeasure (E₁ ∪ E₂)).toReal ≤
        (μX.toOuterMeasure E₁).toReal + (μX.toOuterMeasure E₂).toReal := by
      rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
        (MeasureTheory.measure_union_le E₁ E₂)
    have hsum2 : 1 / (2 * (Fintype.card V : ℝ) ^ 2) + 1 / (2 * (Fintype.card V : ℝ) ^ 2) =
        2 / (2 * (Fintype.card V : ℝ) ^ 2) := by ring
    change (μX.toOuterMeasure (E₁ ∪ E₂)).toReal ≤ _
    linarith
  have hbadS_le : ∀ s ∈ Y', (μX.toOuterMeasure (badS s)).toReal ≤
      1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
    intro s _
    by_cases hns : IsNearSeparator G d s
    · have hemp : badS s = ∅ := by ext X₂; simp [badS, hns]
      rw [hemp]
      simp
    · rw [isNearSeparator_iff_bounds] at hns
      push Not at hns
      by_cases hlt : (pathCount G s Finset.univ : ℝ) < (Fintype.card V : ℝ) / ((d : ℝ) + 2)
      · have hsub1 : badS s ⊆ (fun X₂ : V → Fin K → V => X₂ s) ⁻¹'
            {X : Fin K → V | (K : ℝ) / ((d : ℝ) + 1) ≤ (sampleCount G s X : ℝ)} := by
          intro X₂ hX₂
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          have h1 := hX₂.2.1
          have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          rw [div_le_iff₀ hd1]
          exact_mod_cast h1
        have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono (μ := μX.toOuterMeasure) hsub1)
        rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval] at hmono
        exact hmono.trans (eq2a_hoeffding G s hn2 hK hlt)
      · have hgt : (Fintype.card V : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) + 2) <
            (pathCount G s Finset.univ : ℝ) := hns (not_lt.mp hlt)
        have hsub2 : badS s ⊆ (fun X₂ : V → Fin K → V => X₂ s) ⁻¹'
            {X : Fin K → V | (sampleCount G s X : ℝ) ≤ (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1)} := by
          intro X₂ hX₂
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          have h2 := hX₂.2.2
          have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          rw [le_div_iff₀ hd1]
          exact_mod_cast h2
        have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono (μ := μX.toOuterMeasure) hsub2)
        rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval] at hmono
        exact hmono.trans (eq2b_hoeffding G s hn2 hK hgt)
  have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := μX.toOuterMeasure) hsub)
  have h2 : (μX.toOuterMeasure (badE ∪ ⋃ s ∈ Y', badS s)).toReal ≤
      (μX.toOuterMeasure badE).toReal + (μX.toOuterMeasure (⋃ s ∈ Y', badS s)).toReal := by
    rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
      (MeasureTheory.measure_union_le _ _)
  have h3 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μX Y' badS
  have h4 : ∑ s ∈ Y', (μX.toOuterMeasure (badS s)).toReal ≤
      (Y'.card : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2) := by
    calc ∑ s ∈ Y', (μX.toOuterMeasure (badS s)).toReal
        ≤ ∑ _s ∈ Y', (1 / (2 * (Fintype.card V : ℝ) ^ 2)) := Finset.sum_le_sum hbadS_le
      _ = (Y'.card : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsum_eq : 2 / (2 * (Fintype.card V : ℝ) ^ 2) +
      (Y'.card : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2) =
      ((Y'.card : ℝ) + 2) / (2 * (Fintype.card V : ℝ) ^ 2) := by ring
  linarith

/-- Analytic threshold `N_sep(c, d)` above which `m = ⌈4 √n⌉₊` and `K = ⌈24 (d + 2)^4 log n⌉₊`
satisfy all non-asymptotic conditions for Algorithm 4 (`alg:learn-separator`):
`(m + 2) * K ≤ n`, `c * (2 s + 1) * K ≤ n`, and failure probability `≤ 1 / n`. -/
noncomputable def sepThreshold (c d : ℕ) : ℕ :=
  let B : ℝ := 2000 * ((c : ℝ) + 1) * ((d : ℝ) + 2) ^ 4
  max (max 64 (max (2 * (d + 1)) c)) ⌈B ^ (16 : ℕ)⌉₊

/-- Helper: for any `B ≥ 2000` and `x ≥ B ^ 16`, we have `B * (log x)^2 ≤ √x` and `24^2 ≤ x`. -/
private theorem rpow_blog2_le_sqrt {B x : ℝ} (hB : 2000 ≤ B) (h16 : B ^ (16 : ℕ) ≤ x) :
    B * (Real.log x) ^ 2 ≤ Real.sqrt x ∧ (24 : ℝ) ^ 2 ≤ x := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB_le16 : B ≤ B ^ (16 : ℕ) := le_self_pow₀ hB1 (by norm_num)
  have hx_ge : (2000 : ℝ) ≤ x := hB.trans (hB_le16.trans h16)
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
    have h := log_le_rpow_div hx_pos (show (0 : ℝ) < 1 / 16 by norm_num)
    linarith
  have hB_le : B ≤ x ^ ((1 : ℝ) / 16) := by
    have h1 : (B ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) ≤ x ^ ((1 : ℝ) / 16) :=
      Real.rpow_le_rpow (by positivity) h16 (by norm_num)
    rw [← Real.rpow_natCast B 16, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have hrpow_3_16 : x ^ ((3 : ℝ) / 16) * x ^ ((5 : ℝ) / 16) = Real.sqrt x := by
    rw [← Real.rpow_add hx_pos, show (3 : ℝ) / 16 + (5 : ℝ) / 16 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have hx_5_16 : (256 : ℝ) ≤ x ^ ((5 : ℝ) / 16) := by
    have h1 : B ^ (5 : ℕ) ≤ x ^ ((5 : ℝ) / 16) := by
      have hpow : (B ^ (16 : ℕ)) ^ ((5 : ℝ) / 16) ≤ x ^ ((5 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) h16 (by norm_num)
      rw [← Real.rpow_natCast B 16, ← Real.rpow_mul (by positivity),
        show ((16 : ℕ) : ℝ) * ((5 : ℝ) / 16) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] at hpow
      exact hpow
    have h2 : (256 : ℝ) ≤ B ^ (5 : ℕ) :=
      (show (256 : ℝ) ≤ 2000 by norm_num).trans (hB.trans (le_self_pow₀ hB1 (by norm_num)))
    exact h2.trans h1
  refine ⟨?_, by linarith⟩
  have h1 : B * (Real.log x) ^ 2 ≤ x ^ ((1 : ℝ) / 16) * (16 * x ^ ((1 : ℝ) / 16)) ^ 2 := by
    have hsq : (Real.log x) ^ 2 ≤ (16 * x ^ ((1 : ℝ) / 16)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    exact mul_le_mul hB_le hsq (by positivity) (by positivity)
  have h2 : x ^ ((1 : ℝ) / 16) * (16 * x ^ ((1 : ℝ) / 16)) ^ 2 = 256 * x ^ ((3 : ℝ) / 16) := by
    have hsq : (x ^ ((1 : ℝ) / 16)) ^ 2 = x ^ ((2 : ℝ) / 16) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have h3 : x ^ ((1 : ℝ) / 16) * x ^ ((2 : ℝ) / 16) = x ^ ((3 : ℝ) / 16) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    calc x ^ ((1 : ℝ) / 16) * (16 * x ^ ((1 : ℝ) / 16)) ^ 2
        = 256 * (x ^ ((1 : ℝ) / 16) * (x ^ ((1 : ℝ) / 16)) ^ 2) := by ring
      _ = 256 * (x ^ ((1 : ℝ) / 16) * x ^ ((2 : ℝ) / 16)) := by rw [hsq]
      _ = 256 * x ^ ((3 : ℝ) / 16) := by rw [h3]
  have h3 : 256 * x ^ ((3 : ℝ) / 16) ≤ x ^ ((5 : ℝ) / 16) * x ^ ((3 : ℝ) / 16) :=
    mul_le_mul_of_nonneg_right hx_5_16 (by positivity)
  linarith [mul_comm (x ^ ((3 : ℝ) / 16)) (x ^ ((5 : ℝ) / 16))]

/-- Analytic properties of `sepThreshold c d` for all `n ≥ sepThreshold c d`. -/
theorem sepThreshold_spec {c d n : ℕ} (hn : sepThreshold c d ≤ n) :
    let m := ⌈4 * Real.sqrt (n : ℝ)⌉₊
    let K := ⌈24 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)⌉₊
    64 ≤ n ∧ 2 * (d + 1) ≤ n ∧ c ≤ n ∧ 1 ≤ K ∧
    (m + 2) * K ≤ n ∧
    (m + 2) * (m + 2) ≤ 36 * n ∧
    ∀ ycard : ℕ, ycard ≤ n →
      let s := max 1 ⌈(ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)⌉₊
      c * (2 * s + 1) * K ≤ n ∧
      (4 * ((m + 2 : ℕ) : ℝ) + 6 + (n : ℝ) / (K : ℝ)) / (2 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
  intro m K
  have h64 : 64 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2d : 2 * (d + 1) ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hcn : c ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hd2_ge1 : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ 4 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hc1_ge1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hBlog2_24 : (2000 * ((c : ℝ) + 1) * ((d : ℝ) + 2) ^ 4) * (Real.log (n : ℝ)) ^ 2 ≤
      Real.sqrt (n : ℝ) ∧ (24 : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hB_ge : (2000 : ℝ) ≤ 2000 * ((c : ℝ) + 1) * ((d : ℝ) + 2) ^ 4 := by
      have h1 : (1 : ℝ) * 1 ≤ ((c : ℝ) + 1) * ((d : ℝ) + 2) ^ 4 :=
        mul_le_mul hc1_ge1 hd2_ge1 (by norm_num) (by positivity)
      linarith
    have hB16_nat : ⌈(2000 * ((c : ℝ) + 1) * ((d : ℝ) + 2) ^ 4) ^ (16 : ℕ)⌉₊ ≤ n :=
      le_trans (le_max_right _ _) hn
    exact rpow_blog2_le_sqrt hB_ge ((Nat.le_ceil _).trans (by exact_mod_cast hB16_nat))
  clear hn
  obtain ⟨hBlog2, h24sq⟩ := hBlog2_24
  set B : ℝ := 2000 * ((c : ℝ) + 1) * ((d : ℝ) + 2) ^ 4
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le (by omega)
  have hK_ge_R : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge12 : (12 : ℝ) ≤ (K : ℝ) := by
    have := mul_le_mul hd2_ge1 hlog_ge (by norm_num) (by positivity)
    linarith
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hsqrt8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h8 : (8 : ℝ) = Real.sqrt 64 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h8]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h64)
  have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ 6 * Real.sqrt (n : ℝ) := by
    have hm_lt : (m : ℝ) < 4 * Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  have hK_le : (K : ℝ) ≤ 26 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ) := by
    have hK_lt : (K : ℝ) < 24 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hprod : (1 : ℝ) * (1 / 2) ≤ ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ) :=
      mul_le_mul hd2_ge1 hlog_ge (by norm_num) (by positivity)
    linarith
  have hm2K_le : (m + 2) * K ≤ n := by
    have hR : (((m + 2) * K : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hm2_le' : (m : ℝ) + 2 ≤ 6 * Real.sqrt (n : ℝ) := by push_cast at hm2_le; exact hm2_le
      have h1 : ((m : ℝ) + 2) * (K : ℝ) ≤
          (6 * Real.sqrt (n : ℝ)) * (26 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) :=
        mul_le_mul hm2_le' hK_le (by positivity) (by positivity)
      have h2 : 156 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ) ≤ B * (Real.log (n : ℝ)) ^ 2 := by
        have hB1 : 2000 * ((d : ℝ) + 2) ^ 4 ≤ B := by
          have := mul_le_mul_of_nonneg_right hc1_ge1 (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 2) ^ 4)
          linarith [show 2000 * (((c : ℝ) + 1) * ((d : ℝ) + 2) ^ 4) = B by dsimp only [B]; ring]
        have hmul1 : 2000 * ((d : ℝ) + 2) ^ 4 * (1 / 2) ≤ B * Real.log (n : ℝ) :=
          mul_le_mul hB1 hlog_ge (by norm_num) (by positivity)
        have hmul2 : (156 * ((d : ℝ) + 2) ^ 4) * Real.log (n : ℝ) ≤
            (B * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith [show (B * Real.log (n : ℝ)) * Real.log (n : ℝ) =
          B * (Real.log (n : ℝ)) ^ 2 by ring]
      have h3 : (6 * Real.sqrt (n : ℝ)) * (26 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) =
          Real.sqrt (n : ℝ) * (156 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) := by ring
      have h4 : Real.sqrt (n : ℝ) * (B * (Real.log (n : ℝ)) ^ 2) ≤
          Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hBlog2 hsqrt_pos.le
      rw [Real.mul_self_sqrt hn_pos.le] at h4
      have h5 : Real.sqrt (n : ℝ) * (156 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) ≤
          Real.sqrt (n : ℝ) * (B * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hsqrt_pos.le
      linarith
    exact_mod_cast hR
  have hm2sq_le : (m + 2) * (m + 2) ≤ 36 * n := by
    have hR : (((m + 2) * (m + 2) : ℕ) : ℝ) ≤ ((36 * n : ℕ) : ℝ) := by
      push_cast
      have hm2_le' : (m : ℝ) + 2 ≤ 6 * Real.sqrt (n : ℝ) := by push_cast at hm2_le; exact hm2_le
      have h1 : ((m : ℝ) + 2) * ((m : ℝ) + 2) ≤
          (6 * Real.sqrt (n : ℝ)) * (6 * Real.sqrt (n : ℝ)) :=
        mul_le_mul hm2_le' hm2_le' (by positivity) (by positivity)
      have h2 : (6 * Real.sqrt (n : ℝ)) * (6 * Real.sqrt (n : ℝ)) =
          36 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      rw [Real.mul_self_sqrt hn_pos.le] at h2
      linarith
    exact_mod_cast hR
  refine ⟨h64, h2d, hcn, hK_pos, hm2K_le, hm2sq_le, fun ycard hycard => ?_⟩
  intro s
  constructor
  · have hs_le : (s : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      have hval_le : (ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤
          Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hsqrt_pos]
        have : Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.sqrt (n : ℝ) =
            (n : ℝ) * Real.log (n : ℝ) := by
          calc Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.sqrt (n : ℝ)
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := by ring
            _ = (n : ℝ) * Real.log (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
        rw [this]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hycard) (by linarith)
      have hceil_lt : (⌈(ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)⌉₊ : ℝ) <
          (ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
        have := mul_le_mul hsqrt8 hlog_ge (by norm_num) (by positivity)
        linarith
      have hmax : (s : ℝ) ≤ max (1 : ℝ)
          (⌈(ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)⌉₊ : ℝ) := by
        simp only [s, Nat.cast_max, Nat.cast_one, le_rfl]
      exact hmax.trans (max_le (by linarith) (by linarith))
    have hR : ((c * (2 * s + 1) * K : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h2s1 : 2 * (s : ℝ) + 1 ≤ 5 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
          have := mul_le_mul hsqrt8 hlog_ge (by norm_num) (by positivity)
          linarith
        linarith
      have hprod : (c : ℝ) * (2 * (s : ℝ) + 1) * (K : ℝ) ≤
          (c : ℝ) * (5 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) *
            (26 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) := by
        have h1 : (c : ℝ) * (2 * (s : ℝ) + 1) ≤
            (c : ℝ) * (5 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
        exact mul_le_mul h1 hK_le (by positivity) (by positivity)
      have hcoeff : (c : ℝ) * (5 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) *
            (26 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) ≤
          Real.sqrt (n : ℝ) * (B * (Real.log (n : ℝ)) ^ 2) := by
        have h1 : 130 * (c : ℝ) * ((d : ℝ) + 2) ^ 4 ≤ B := by
          have hc_le : 130 * (c : ℝ) ≤ 2000 * ((c : ℝ) + 1) := by
            linarith [Nat.cast_nonneg (α := ℝ) c]
          exact mul_le_mul_of_nonneg_right hc_le (by positivity)
        have h2 : (c : ℝ) * (5 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) *
            (26 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) =
            Real.sqrt (n : ℝ) * (130 * (c : ℝ) * ((d : ℝ) + 2) ^ 4 * (Real.log (n : ℝ)) ^ 2) := by
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hsqrt_pos.le
      have h4 : Real.sqrt (n : ℝ) * (B * (Real.log (n : ℝ)) ^ 2) ≤
          Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hBlog2 hsqrt_pos.le
      rw [Real.mul_self_sqrt hn_pos.le] at h4
      linarith
    exact_mod_cast hR
  · rw [div_le_div_iff₀ (by positivity) hn_pos]
    have hdivK : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) / 12 :=
      div_le_div_of_nonneg_left hn_pos.le (by norm_num) hK_ge12
    have h24 : (24 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24)]
      exact Real.sqrt_le_sqrt h24sq
    have hsqrt_le : 24 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h24 hsqrt_pos.le
      rwa [Real.mul_self_sqrt hn_pos.le] at this
    have h6_le : (6 : ℝ) ≤ (n : ℝ) / 10 := by
      have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h64
      linarith
    have hnum_le : 4 * ((m + 2 : ℕ) : ℝ) + 6 + (n : ℝ) / (K : ℝ) ≤ 2 * (n : ℝ) := by
      linarith
    have := mul_le_mul_of_nonneg_right hnum_le hn_pos.le
    linarith [show 2 * (n : ℝ) * (n : ℝ) = 2 * (n : ℝ) ^ 2 by ring]

/-- **Explicit non-asymptotic specification of Algorithm 4 (`alg:learn-separator`)**:
for any rooted DAG `G` with `|V| ≥ sepThreshold c d`, `v ∈ V` with at most `c` root-to-`v` paths,
and `Y = ancestors G v` containing a repaired even-separator `e`:
1. `learnSeparatorAlg d c m K r v Y` returns `some w` with `IsNearSeparator G d w` with
   probability at least `1 - 1 / |V|`.
2. Deterministically on every tape in its support, it makes at most `(2 c + 38) |V|` queries in at
   most `4` parallel rounds. -/
theorem learnSeparator_spec [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V} {r v : V}
    (hG : IsRootedDAG G r) {c d : ℕ} (hd : 1 ≤ d) (hn : sepThreshold c d ≤ Fintype.card V)
    (hbp : HasBoundedRootPaths G v c)
    {e : V} (heY : e ∈ ancestors G v) (heSep : IsRepairedEvenSeparator G d e) :
    let m := ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊
    let K := ⌈24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ)⌉₊
    let alg := learnSeparatorAlg d c m K r v (ancestors G v)
    (1 - 1 / (Fintype.card V : ℝ) ≤
      (alg.toOuterMeasure {a | ∃ w, ParQueryAlg.eval (pairPathOracle G) a = some w ∧
        IsNearSeparator G d w}).toReal) ∧
    (∀ a ∈ alg.support,
      ParQueryAlg.numQueries (pairPathOracle G) a ≤ (2 * c + 38) * Fintype.card V ∧
      ParQueryAlg.numRounds (pairPathOracle G) a ≤ 4) := by
  classical
  intro m K alg
  obtain ⟨h64, h2d, hcn, hK_pos, hm2K, hm2sq, hybound⟩ := sepThreshold_spec hn
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hm_ge : 4 * Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hK_ge : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  set Y := ancestors G v
  have hYne : Y.Nonempty := ⟨v, mem_ancestors.mpr .refl⟩
  have hYcard : Y.card ≤ Fintype.card V := Finset.card_le_univ Y
  obtain ⟨hfiltK, hfail_bound⟩ := hybound Y.card hYcard
  set s := max 1 ⌈(Y.card : ℝ) * Real.log (Fintype.card V : ℝ) /
    Real.sqrt (Fintype.card V : ℝ)⌉₊
  refine ⟨?_, ?_⟩
  · let goodAlg : Set (ParQueryAlg (V × V) (Option V)) :=
      {a | ∃ w, ParQueryAlg.eval (pairPathOracle G) a = some w ∧ IsNearSeparator G d w}
    let badTape : Set (SepTape V m K) := (learnSeparatorDet d c m K r v Y) ⁻¹' goodAlgᶜ
    have hbad_le : ((sepTapePMF V Y m K).toOuterMeasure badTape).toReal ≤
        1 / (Fintype.card V : ℝ) := by
      let μX : PMF (V → Fin K → V) :=
        Cslib.Probability.PMF.pi fun _ : V =>
          sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K
      by_cases hYK : Y.card * K ≤ Fintype.card V
      · have hY_le_div : (Y.card : ℝ) ≤ (Fintype.card V : ℝ) / (K : ℝ) := by
          have hK_posR : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
          rw [le_div_iff₀ hK_posR]
          exact_mod_cast hYK
        have hbad_eq : badTape = (fun ω : SepTape V m K => ω.2.2) ⁻¹'
            {X₂ | match ParQueryAlg.eval (pairPathOracle G) (learnSeparatorPhase2 d K Y X₂) with
              | some w => ¬IsNearSeparator G d w
              | none => True} := by
          ext ⟨S₀, X₁, X₂⟩
          simp only [badTape, goodAlg, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
            learnSeparatorDet, ite_eq_left hYK]
          cases ParQueryAlg.eval (pairPathOracle G) (learnSeparatorPhase2 d K Y X₂) with
          | none => simp
          | some w => simp
        have hmarg : (sepTapePMF V Y m K).map (fun ω : SepTape V m K => ω.2.2) = μX := by
          unfold sepTapePMF
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
          exact PMF.map_id μX
        rw [hbad_eq, ← PMF.toOuterMeasure_map_apply, hmarg]
        have hp2 := learnSeparatorPhase2_fail_le hd h2d hK_ge hYK heY heSep
        have hle_num : ((Y.card : ℝ) + 2) / (2 * (Fintype.card V : ℝ) ^ 2) ≤
            (4 * ((m + 2 : ℕ) : ℝ) + 6 + (Fintype.card V : ℝ) / (K : ℝ)) /
              (2 * (Fintype.card V : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        exact hp2.trans (hle_num.trans hfail_bound)
      · obtain ⟨P, hPcard, hP, hPcov⟩ := exists_dipath_cover_of_boundedRootPaths hG.isDAG hbp
        have hPord : ∀ p ∈ P, p.Nodup ∧ p.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ p, x ∈ Y :=
          fun p hp => ⟨(hP p hp).1, pairwise_transGen_of_isChain (hP p hp).2.1, (hP p hp).2.2⟩
        let badS : Set (Fin m → V) :=
          {S₀ : Fin m → V | ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
            (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S₀ j ≠ p[i]) →
            b - a < 2 * s}ᶜ
        have hbadS_enn : (sampleFinset Y hYne m).toOuterMeasure badS ≤
            ENNReal.ofReal (1 / ((Fintype.card V : ℝ) ^ 2)) := by
          have hscat := lemma_elements_scattered hYne hn2 hPcard hcn
            (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩) hm_ge
          have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
            (sampleFinset Y hYne m) badSᶜ
          rw [compl_compl] at hadd
          rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hsep_eq : sepTapePMF V Y m K =
            (sampleFinset Y hYne m).bind fun S₀ =>
              μX.bind fun X₁ => μX.map fun X₂ => (S₀, X₁, X₂) := by
          unfold sepTapePMF
          rw [dite_eq_left hYne]
        rw [hsep_eq]
        have hstepS : ∀ S₀ ∈ (sampleFinset Y hYne m).support, S₀ ∉ badS →
            (μX.bind fun X₁ => μX.map fun X₂ => (S₀, X₁, X₂)).toOuterMeasure badTape ≤
              ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ) + 4 + (Fintype.card V : ℝ) / (K : ℝ)) /
                (2 * (Fintype.card V : ℝ) ^ 2)) := by
          intro S₀ hS₀_supp hS₀_good
          have hS₀_Y : ∀ j : Fin m, S₀ j ∈ Y := (mem_support_sampleFinset_iff hYne S₀).mp hS₀_supp
          have hscat_S₀ : ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
              (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S₀ j ≠ p[i]) →
              b - a < 2 * s := by simpa [badS] using hS₀_good
          set S := (r :: v :: (List.finRange m).map S₀).dedup
          have hSY : ∀ x ∈ S, x ∈ Y := by
            intro x hx
            rw [List.mem_dedup, List.mem_cons, List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | rfl | ⟨j, -, rfl⟩
            · exact mem_ancestors.mpr (hG.reachable_from_root v)
            · exact mem_ancestors.mpr .refl
            · exact hS₀_Y j
          have hS₀_in_S : ∀ j : Fin m, S₀ j ∈ S := fun j =>
            List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map_of_mem (List.mem_finRange j))))
          have hrS : r ∈ S := List.mem_dedup.mpr (List.mem_cons_self ..)
          have hvS : v ∈ S := List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hS_card : S.toFinset.card ≤ m + 2 := by
            calc S.toFinset.card ≤ S.length := List.toFinset_card_le S
              _ ≤ (r :: v :: (List.finRange m).map S₀).length :=
                List.Sublist.length_le (List.dedup_sublist _)
              _ = m + 2 := by simp
          let badX₁_v : V → Set (V → Fin K → V) := fun x =>
            {X₁ | (Relation.ReflTransGen G.Adj x e ∧ sampleCount G x (X₁ x) * (d + 1) < K) ∨
              (Relation.ReflTransGen G.Adj e x ∧ K * d < sampleCount G x (X₁ x) * (d + 1)) ∨
              (¬IsNearSeparator G d x ∧ K ≤ sampleCount G x (X₁ x) * (d + 1) ∧
                sampleCount G x (X₁ x) * (d + 1) ≤ K * d)}
          let badX₁ : Set (V → Fin K → V) := ⋃ x ∈ S.toFinset, badX₁_v x
          have hbadX₁_enn : μX.toOuterMeasure badX₁ ≤
              ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ)) / (2 * (Fintype.card V : ℝ) ^ 2)) := by
            have hper : ∀ x ∈ S.toFinset, (μX.toOuterMeasure (badX₁_v x)).toReal ≤
                4 / (2 * (Fintype.card V : ℝ) ^ 2) := by
              intro x _
              let A₁ : Set (V → Fin K → V) :=
                {X₁ | Relation.ReflTransGen G.Adj x e ∧ sampleCount G x (X₁ x) * (d + 1) < K}
              let A₂ : Set (V → Fin K → V) :=
                {X₁ | Relation.ReflTransGen G.Adj e x ∧ K * d < sampleCount G x (X₁ x) * (d + 1)}
              let A₃ : Set (V → Fin K → V) :=
                {X₁ | ¬IsNearSeparator G d x ∧ K ≤ sampleCount G x (X₁ x) * (d + 1) ∧
                  sampleCount G x (X₁ x) * (d + 1) ≤ K * d}
              have hA₁ : (μX.toOuterMeasure A₁).toReal ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
                by_cases hxe : Relation.ReflTransGen G.Adj x e
                · have hpre : A₁ = (fun X₁ : V → Fin K → V => X₁ x) ⁻¹'
                      {X : Fin K → V | (sampleCount G x X : ℝ) < (K : ℝ) / ((d : ℝ) + 1)} := by
                    ext X₁; simp only [A₁, Set.mem_ofPred_eq, Set.mem_preimage, hxe, true_and,
                      count_lt_div_iff]
                  rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
                  have hxe_R : (pathCount G e Finset.univ : ℝ) ≤
                      (pathCount G x Finset.univ : ℝ) := by
                    exact_mod_cast pathCount_univ_anti_of_reach hxe
                  exact eq1a_hoeffding G x hd hn2 hK_ge
                    ((repairedEvenSeparator_ge_eq1a hd h2d heSep).trans hxe_R)
                · have hemp : A₁ = ∅ := by ext X₁; simp [A₁, hxe]
                  rw [hemp]; simp
              have hA₂ : (μX.toOuterMeasure A₂).toReal ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
                by_cases hex : Relation.ReflTransGen G.Adj e x
                · have hpre : A₂ = (fun X₁ : V → Fin K → V => X₁ x) ⁻¹'
                      {X : Fin K → V |
                        (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) < (sampleCount G x X : ℝ)} := by
                    ext X₁; simp only [A₂, Set.mem_ofPred_eq, Set.mem_preimage, hex, true_and,
                      div_lt_count_iff]
                  rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
                  have hex_R : (pathCount G x Finset.univ : ℝ) ≤
                      (pathCount G e Finset.univ : ℝ) := by
                    exact_mod_cast pathCount_univ_anti_of_reach hex
                  exact eq1b_hoeffding G x hd hn2 hK_ge (hex_R.trans heSep.2)
                · have hemp : A₂ = ∅ := by ext X₁; simp [A₂, hex]
                  rw [hemp]; simp
              have hA₃ : (μX.toOuterMeasure A₃).toReal ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
                by_cases hns : IsNearSeparator G d x
                · have hemp : A₃ = ∅ := by ext X₁; simp [A₃, hns]
                  rw [hemp]; simp
                · rw [isNearSeparator_iff_bounds] at hns
                  push Not at hns
                  by_cases hlt : (pathCount G x Finset.univ : ℝ) <
                      (Fintype.card V : ℝ) / ((d : ℝ) + 2)
                  · have hsub1 : A₃ ⊆ (fun X₁ : V → Fin K → V => X₁ x) ⁻¹'
                        {X : Fin K → V | (K : ℝ) / ((d : ℝ) + 1) ≤ (sampleCount G x X : ℝ)} := by
                      intro X₁ hX₁
                      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
                      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
                      rw [div_le_iff₀ hd1]; exact_mod_cast hX₁.2.1
                    have hmono := ENNReal.toReal_mono
                      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                      (MeasureTheory.measure_mono (μ := μX.toOuterMeasure) hsub1)
                    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval] at hmono
                    exact hmono.trans (eq2a_hoeffding G x hn2 hK_ge hlt)
                  · have hgt : (Fintype.card V : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) + 2) <
                        (pathCount G x Finset.univ : ℝ) := hns (not_lt.mp hlt)
                    have hsub2 : A₃ ⊆ (fun X₁ : V → Fin K → V => X₁ x) ⁻¹'
                        {X : Fin K → V | (sampleCount G x X : ℝ) ≤
                          (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1)} := by
                      intro X₁ hX₁
                      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
                      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
                      rw [le_div_iff₀ hd1]; exact_mod_cast hX₁.2.2
                    have hmono := ENNReal.toReal_mono
                      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                      (MeasureTheory.measure_mono (μ := μX.toOuterMeasure) hsub2)
                    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval] at hmono
                    exact hmono.trans (eq2b_hoeffding G x hn2 hK_ge hgt)
              have hA23 : (μX.toOuterMeasure (A₂ ∪ A₃)).toReal ≤
                  (μX.toOuterMeasure A₂).toReal + (μX.toOuterMeasure A₃).toReal := by
                rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                  (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
                exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
                  ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
                    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
                  (MeasureTheory.measure_union_le A₂ A₃)
              have hA1_23 : (μX.toOuterMeasure (A₁ ∪ (A₂ ∪ A₃))).toReal ≤
                  (μX.toOuterMeasure A₁).toReal + (μX.toOuterMeasure (A₂ ∪ A₃)).toReal := by
                rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                  (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
                exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
                  ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
                    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
                  (MeasureTheory.measure_union_le A₁ (A₂ ∪ A₃))
              have hsum4 : 1 / (2 * (Fintype.card V : ℝ) ^ 2) +
                  1 / (2 * (Fintype.card V : ℝ) ^ 2) + 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤
                  4 / (2 * (Fintype.card V : ℝ) ^ 2) := by
                have : (0 : ℝ) ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) := by positivity
                have h34 : 1 / (2 * (Fintype.card V : ℝ) ^ 2) +
                    1 / (2 * (Fintype.card V : ℝ) ^ 2) + 1 / (2 * (Fintype.card V : ℝ) ^ 2) =
                    3 / (2 * (Fintype.card V : ℝ) ^ 2) := by ring
                rw [h34]
                exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
              change (μX.toOuterMeasure (A₁ ∪ (A₂ ∪ A₃))).toReal ≤ _
              linarith
            have htot_real : (μX.toOuterMeasure badX₁).toReal ≤
                4 * ((m + 2 : ℕ) : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2) := by
              have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μX
                S.toFinset badX₁_v
              have h2 : ∑ x ∈ S.toFinset, (μX.toOuterMeasure (badX₁_v x)).toReal ≤
                  ∑ _x ∈ S.toFinset, (4 / (2 * (Fintype.card V : ℝ) ^ 2)) :=
                Finset.sum_le_sum hper
              rw [Finset.sum_const, nsmul_eq_mul] at h2
              have h3 : (S.toFinset.card : ℝ) * (4 / (2 * (Fintype.card V : ℝ) ^ 2)) ≤
                  4 * ((m + 2 : ℕ) : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2) := by
                have hSc : (S.toFinset.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hS_card
                have hEq1 : (S.toFinset.card : ℝ) * (4 / (2 * (Fintype.card V : ℝ) ^ 2)) =
                    4 * (S.toFinset.card : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2) := by ring
                rw [hEq1]
                exact div_le_div_of_nonneg_right (by linarith) (by positivity)
              exact h1.trans (h2.trans h3)
            rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal htot_real
          have hstepX₁ : ∀ X₁ ∈ μX.support, X₁ ∉ badX₁ →
              (μX.map fun X₂ => (S₀, X₁, X₂)).toOuterMeasure badTape ≤
                ENNReal.ofReal ((4 + (Fintype.card V : ℝ) / (K : ℝ)) /
                  (2 * (Fintype.card V : ℝ) ^ 2)) := by
            intro X₁ _ hX₁_good
            have hgoodX₁ : ∀ x ∈ S,
                (Relation.ReflTransGen G.Adj x e → K ≤ sampleCount G x (X₁ x) * (d + 1)) ∧
                (Relation.ReflTransGen G.Adj e x → sampleCount G x (X₁ x) * (d + 1) ≤ K * d) ∧
                (K ≤ sampleCount G x (X₁ x) * (d + 1) → sampleCount G x (X₁ x) * (d + 1) ≤ K * d →
                  IsNearSeparator G d x) := by
              intro x hxS
              have hnot : X₁ ∉ badX₁_v x := fun h =>
                hX₁_good (Set.mem_iUnion₂.mpr ⟨x, List.mem_toFinset.mpr hxS, h⟩)
              simp only [badX₁_v, Set.mem_ofPred_eq, not_or, not_and, not_lt] at hnot
              exact ⟨hnot.1, hnot.2.1, fun h1 h2 => by
                by_contra hns; exact hnot.2.2 hns h1 h2⟩
            set est₁ := ParQueryAlg.eval (pairPathOracle G) (queryEstimates S X₁)
            have hest₁_eq : ∀ x ∈ S, est₁ x = sampleCount G x (X₁ x) :=
              fun x hx => eval_queryEstimates G S X₁ hx
            have hnot_all_small : ¬(S.all fun x => decide (est₁ x * (d + 1) < K)) = true := by
              rw [List.all_eq_true]; push Not
              refine ⟨r, hrS, ?_⟩
              rw [hest₁_eq r hrS, ne_eq, decide_eq_true_eq, not_lt]
              exact (hgoodX₁ r hrS).1 (hG.reachable_from_root e)
            have hnot_all_large : ¬(S.all fun x => decide (K * d < est₁ x * (d + 1))) = true := by
              rw [List.all_eq_true]; push Not
              refine ⟨v, hvS, ?_⟩
              rw [hest₁_eq v hvS, ne_eq, decide_eq_true_eq, not_lt]
              exact (hgoodX₁ v hvS).2.1 (mem_ancestors.mp heY)
            set pred1 : V → Bool :=
              fun x => decide (K ≤ est₁ x * (d + 1) ∧ est₁ x * (d + 1) ≤ K * d)
            cases hfind1 : S.find? pred1 with
            | some w =>
              have hwS : w ∈ S := List.mem_of_find?_eq_some hfind1
              have hwp_b : pred1 w = true := List.find?_some hfind1
              have hwp : K ≤ sampleCount G w (X₁ w) * (d + 1) ∧
                  sampleCount G w (X₁ w) * (d + 1) ≤ K * d := by
                have h := of_decide_eq_true hwp_b
                rwa [hest₁_eq w hwS] at h
              have hw_near : IsNearSeparator G d w := (hgoodX₁ w hwS).2.2 hwp.1 hwp.2
              have hemp : ((fun X₂ => (S₀, X₁, X₂)) ⁻¹' badTape) = ∅ := by
                ext X₂
                simp only [Set.mem_preimage, badTape, goodAlg, Set.mem_compl_iff, Set.mem_ofPred_eq,
                  Set.mem_empty_iff_false, iff_false, not_not, learnSeparatorDet,
                  ite_eq_right hYK, ParQueryAlg.eval_bind]
                rw [ite_eq_right hnot_all_small, ite_eq_right hnot_all_large, hfind1]
                simp only [ParQueryAlg.eval_ret]
                exact ⟨w, rfl, hw_near⟩
              rw [PMF.toOuterMeasure_map_apply, hemp]
              simp
            | none =>
              let isSmall : V → Bool := fun x => decide (est₁ x * (d + 1) < K)
              let isLarge : V → Bool := fun x => decide (K * d < est₁ x * (d + 1))
              have hdich : ∀ x ∈ S, isSmall x = true ∨ isLarge x = true := by
                intro x hxS
                have hnotmid : ¬(K ≤ est₁ x * (d + 1) ∧ est₁ x * (d + 1) ≤ K * d) := fun h =>
                  List.find?_eq_none.mp hfind1 x hxS (decide_eq_true h)
                simp only [isSmall, isLarge, decide_eq_true_eq]
                omega
              set Y' :=
                ParQueryAlg.eval (pairPathOracle G) (filterSeparatorAlg S Y c isSmall isLarge)
              have hY'_card : Y'.card ≤ c * (2 * s + 1) :=
                filterSeparator_card_le hG.isDAG hPcard hPord hPcov hSY hS₀_in_S hscat_S₀ hdich
              have hY'K : Y'.card * K ≤ Fintype.card V :=
                (Nat.mul_le_mul_right K hY'_card).trans hfiltK
              have heY' : e ∈ Y' := by
                obtain ⟨-, -, hmem⟩ := eval_filterSeparatorAlg_spec hG.isDAG hPcard hPord hPcov hSY
                  isSmall isLarge
                refine hmem e heY (fun g hgS hlg heg => ?_) (fun l hlS hsm hle => ?_)
                · have h1 : K * d < sampleCount G g (X₁ g) * (d + 1) := by
                    have h := of_decide_eq_true hlg; rwa [hest₁_eq g hgS] at h
                  have h2 := (hgoodX₁ g hgS).2.1 heg
                  omega
                · have h1 : sampleCount G l (X₁ l) * (d + 1) < K := by
                    have h := of_decide_eq_true hsm; rwa [hest₁_eq l hlS] at h
                  have h2 := (hgoodX₁ l hlS).1 hle
                  omega
              have hpre : ((fun X₂ => (S₀, X₁, X₂)) ⁻¹' badTape) =
                  {X₂ | match ParQueryAlg.eval (pairPathOracle G)
                          (learnSeparatorPhase2 d K Y' X₂) with
                    | some w => ¬IsNearSeparator G d w
                    | none => True} := by
                ext X₂
                simp only [Set.mem_preimage, badTape, goodAlg, Set.mem_compl_iff, Set.mem_ofPred_eq,
                  learnSeparatorDet, ite_eq_right hYK, ParQueryAlg.eval_bind]
                rw [ite_eq_right hnot_all_small, ite_eq_right hnot_all_large, hfind1]
                simp only [ParQueryAlg.eval_bind]
                cases ParQueryAlg.eval (pairPathOracle G) (learnSeparatorPhase2 d K Y' X₂) with
                | none => simp
                | some w => simp
              rw [PMF.toOuterMeasure_map_apply, hpre]
              have hp2 := learnSeparatorPhase2_fail_le hd h2d hK_ge hY'K heY' heSep
              have hY'_div : (Y'.card : ℝ) ≤ (Fintype.card V : ℝ) / (K : ℝ) := by
                have hK_posR : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
                rw [le_div_iff₀ hK_posR]
                exact_mod_cast hY'K
              have hreal_le : ((Y'.card : ℝ) + 2) / (2 * (Fintype.card V : ℝ) ^ 2) ≤
                  (4 + (Fintype.card V : ℝ) / (K : ℝ)) / (2 * (Fintype.card V : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
              rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal (hp2.trans hreal_le)
          have hbind1 := Cslib.Probability.PMF.toOuterMeasure_bind_le_add μX
            (fun X₁ => μX.map fun X₂ => (S₀, X₁, X₂)) badX₁ badTape
            (ENNReal.ofReal ((4 + (Fintype.card V : ℝ) / (K : ℝ)) /
              (2 * (Fintype.card V : ℝ) ^ 2))) hstepX₁
          calc (μX.bind fun X₁ => μX.map fun X₂ => (S₀, X₁, X₂)).toOuterMeasure badTape
              ≤ μX.toOuterMeasure badX₁ +
                  ENNReal.ofReal ((4 + (Fintype.card V : ℝ) / (K : ℝ)) /
                    (2 * (Fintype.card V : ℝ) ^ 2)) := hbind1
            _ ≤ ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ)) / (2 * (Fintype.card V : ℝ) ^ 2)) +
                  ENNReal.ofReal ((4 + (Fintype.card V : ℝ) / (K : ℝ)) /
                    (2 * (Fintype.card V : ℝ) ^ 2)) := by gcongr
            _ = ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ) + 4 + (Fintype.card V : ℝ) / (K : ℝ)) /
                  (2 * (Fintype.card V : ℝ) ^ 2)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        have hbind0 := Cslib.Probability.PMF.toOuterMeasure_bind_le_add (sampleFinset Y hYne m)
          (fun S₀ => μX.bind fun X₁ => μX.map fun X₂ => (S₀, X₁, X₂)) badS badTape
          (ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ) + 4 + (Fintype.card V : ℝ) / (K : ℝ)) /
            (2 * (Fintype.card V : ℝ) ^ 2))) hstepS
        have henn : ((sampleFinset Y hYne m).bind fun S₀ =>
              μX.bind fun X₁ => μX.map fun X₂ => (S₀, X₁, X₂)).toOuterMeasure badTape ≤
            ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ) + 6 + (Fintype.card V : ℝ) / (K : ℝ)) /
              (2 * (Fintype.card V : ℝ) ^ 2)) := by
          calc _ ≤ (sampleFinset Y hYne m).toOuterMeasure badS +
                ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ) + 4 + (Fintype.card V : ℝ) / (K : ℝ)) /
                  (2 * (Fintype.card V : ℝ) ^ 2)) := hbind0
            _ ≤ ENNReal.ofReal (1 / ((Fintype.card V : ℝ) ^ 2)) +
                ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ) + 4 + (Fintype.card V : ℝ) / (K : ℝ)) /
                  (2 * (Fintype.card V : ℝ) ^ 2)) := by gcongr
            _ = ENNReal.ofReal ((4 * ((m + 2 : ℕ) : ℝ) + 6 + (Fintype.card V : ℝ) / (K : ℝ)) /
                  (2 * (Fintype.card V : ℝ) ^ 2)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans
          (by rw [ENNReal.toReal_ofReal (by positivity)]; exact hfail_bound)
    have hcompl : (alg.toOuterMeasure goodAlgᶜ).toReal ≤ 1 / (Fintype.card V : ℝ) := by
      rw [show alg = (sepTapePMF V Y m K).map (learnSeparatorDet d c m K r v Y) from rfl,
        PMF.toOuterMeasure_map_apply]
      exact hbad_le
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl alg goodAlg
    linarith
  · intro a ha
    rw [show alg = (sepTapePMF V Y m K).map (learnSeparatorDet d c m K r v Y) from rfl,
      PMF.mem_support_map_iff] at ha
    obtain ⟨ω, -, rfl⟩ := ha
    refine ⟨?_, numRounds_learnSeparatorDet_le (pairPathOracle G) d c m K r v Y ω⟩
    have hq := numQueries_learnSeparatorDet_le (pairPathOracle G) d c m K r v Y ω
    have hm2K' : (m + 2) * K ≤ Fintype.card V := hm2K
    have hm2sq' : (m + 2) * (m + 2) ≤ 36 * Fintype.card V := hm2sq
    calc ParQueryAlg.numQueries (pairPathOracle G) (learnSeparatorDet d c m K r v Y ω)
        ≤ (m + 2) * K + (m + 2) * (m + 2) + 2 * c * Fintype.card V + Fintype.card V := hq
      _ ≤ Fintype.card V + 36 * Fintype.card V + 2 * c * Fintype.card V + Fintype.card V := by
          omega
      _ = (2 * c + 38) * Fintype.card V := by ring

/-- **Lemma `lem:learn-separator` (`main.tex:774-781, 1235-1265`)**:
for any constants `c, d` (`1 ≤ d`), for all finite rooted DAGs `G = (V, E)` of size
`|V| ≥ sepThreshold c d` and any vertex `v ∈ V` with at most `c` directed paths from `r` to `v`,
if `ancestors G v` contains a repaired (or literal) even-separator, Algorithm 4
(`alg:learn-separator`) returns a near-separator with probability at least `1 - 1 / |V|`. -/
theorem lemma_learn_separator (c d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V} {r v : V},
      IsRootedDAG G r →
      N₀ ≤ Fintype.card V →
      HasBoundedRootPaths G v c →
      (∃ e ∈ ancestors G v, IsRepairedEvenSeparator G d e) →
      let m := ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊
      let K := ⌈24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ)⌉₊
      1 - 1 / (Fintype.card V : ℝ) ≤
        ((learnSeparatorAlg d c m K r v (ancestors G v)).toOuterMeasure
          {a | ∃ w, ParQueryAlg.eval (pairPathOracle G) a = some w ∧
            IsNearSeparator G d w}).toReal := by
  refine ⟨sepThreshold c d, fun hG hn hbp ⟨e, heY, heSep⟩ => ?_⟩
  exact (learnSeparator_spec hG hd hn hbp heY heSep).1

/-- **Lemma `lem:learn-separator-complexity` (`main.tex:783-797`)**:
for any `c, d` (`1 ≤ d`), Algorithm 4 (`alg:learn-separator`) runs in at most `(2 c + 38) |V|`
(`O(c |V|)`) path queries and at most `4` (`O(1)`) parallel rounds whenever
`|V| ≥ sepThreshold c d` (and unconditionally via `(m + 2) K + (m + 2)² + (2 c + 1) |V|`). -/
theorem lemma_learn_separator_complexity (c d : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V) (r v : V)
      (Y : Finset V),
      N₀ ≤ Fintype.card V →
      let m := ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊
      let K := ⌈24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ)⌉₊
      ∀ a ∈ (learnSeparatorAlg d c m K r v Y).support,
        ParQueryAlg.numQueries (pairPathOracle G) a ≤ (2 * c + 38) * Fintype.card V ∧
        ParQueryAlg.numRounds (pairPathOracle G) a ≤ 4 := by
  refine ⟨sepThreshold c d, fun {V} _ _ _ G r v Y hn => ?_⟩
  obtain ⟨-, -, -, -, hm2K, hm2sq, -⟩ := sepThreshold_spec hn
  intro m K a ha
  rw [learnSeparatorAlg, PMF.mem_support_map_iff] at ha
  obtain ⟨ω, -, rfl⟩ := ha
  refine ⟨?_, numRounds_learnSeparatorDet_le (pairPathOracle G) d c m K r v Y ω⟩
  have hq := numQueries_learnSeparatorDet_le (pairPathOracle G) d c m K r v Y ω
  have hm2K' : (m + 2) * K ≤ Fintype.card V := hm2K
  have hm2sq' : (m + 2) * (m + 2) ≤ 36 * Fintype.card V := hm2sq
  calc ParQueryAlg.numQueries (pairPathOracle G) (learnSeparatorDet d c m K r v Y ω)
      ≤ (m + 2) * K + (m + 2) * (m + 2) + 2 * c * Fintype.card V + Fintype.card V := hq
    _ ≤ Fintype.card V + 36 * Fintype.card V + 2 * c * Fintype.card V + Fintype.card V := by omega
    _ = (2 * c + 38) * Fintype.card V := by ring

end LearnSeparator

end Papers.arxiv_2208_04216
