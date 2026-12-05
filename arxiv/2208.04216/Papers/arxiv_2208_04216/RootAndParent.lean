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

public import Papers.arxiv_2208_04216.ParallelPrimitives
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Parallel Root and Parent Learning Algorithms (Algorithms 2 and 7)

This module formalizes:
- **Algorithm 2 (`alg:learn-root`, `main.tex:493-536`)** and **Lemma `lem:root_complexity`**
  (`main.tex:556-582`).
- **Algorithm 7 (`alg:learn-parent`, `main.tex:1128-1172`)** and **Lemma `lem:parent_complexity`**
  (`main.tex:1175-1191`).

## Main definitions

- `learnRootAlg`, `learnRootByEps`: randomized parallel algorithms for `learn-root`.
- `learnParentAlg`, `learnParentByEps`: randomized parallel algorithms for `learn-parent`.

## Main results

- `learnRootAlg_spec`: explicit non-asymptotic failure probability `≤ T / |V|²` and deterministic
  worst-case query/round bounds.
- `lemma_root_complexity`: **Lemma `lem:root_complexity`** (`main.tex:556-582`).
- `learnParentAlg_spec`: explicit non-asymptotic failure probability `≤ T / |V|²` and deterministic
  worst-case query/round bounds.
- `lemma_parent_complexity`: **Lemma `lem:parent_complexity`** (`main.tex:1175-1191`).
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

/-! ## Algorithm 2 (`learn-root`) and Lemma `lem:root_complexity` -/

section LearnRoot

variable {V : Type}

/-- Downward-closure invariant for candidate ancestor sets in `learn-root`. -/
def IsRootCandidateSet (G : Digraph V) (Y : Finset V) : Prop :=
  Y.Nonempty ∧ ∀ a b : V, b ∈ Y → Relation.ReflTransGen G.Adj a b → a ∈ Y

/-- Every minimal element of a downward-closed nonempty set `Y` is a root of `G`. -/
theorem isRoot_of_minimal_candidate {G : Digraph V} {Y : Finset V}
    (hY : IsRootCandidateSet G Y) {y : V} (hy : y ∈ Y)
    (hmin : ∀ a ∈ Y, a ≠ y → ¬Relation.ReflTransGen G.Adj a y) (hDAG : IsDAG G) :
    IsRoot G y := by
  intro a hay
  have haY : a ∈ Y := hY.2 a y hy (.single hay)
  have hne : a ≠ y := fun h => hDAG.not_adj_self y (h ▸ hay)
  exact hmin a haY hne (.single hay)

/-- `T` deterministic shrink iterations of Algorithm 2 (`alg:learn-root`) on a pre-sampled tape. -/
noncomputable def learnRootLoop [DecidableEq V] (v₀ : V) (m : ℕ) :
    (T : ℕ) → ShrinkTape V m T → Finset V → ParQueryAlg (V × V) (Finset V)
  | 0, _, Y => .ret Y
  | T + 1, (ω₀, ωs), Y =>
      if _hle : Y.card ≤ m then .ret Y
      else if hne : Y.Nonempty then
        let S := ω₀ ⟨Y, hne⟩
        (queryMinimalIn ((List.finRange m).map S) v₀).bind fun y =>
          (queryAncestorsIn Y y).bind fun Y' =>
            learnRootLoop v₀ m T ωs Y'
      else .ret Y

/-- Full deterministic body of Algorithm 2 (`alg:learn-root`) on a pre-sampled tape `ω`. -/
noncomputable def learnRootDet [Fintype V] [DecidableEq V] (v₀ : V) (m T : ℕ)
    (ω : ShrinkTape V m T) : ParQueryAlg (V × V) V :=
  (queryAncestorsIn Finset.univ v₀).bind fun Y₀ =>
    (learnRootLoop v₀ m T ω Y₀).bind fun Yf =>
      if Yf.card ≤ m then queryMinimalIn Yf.toList v₀ else .ret v₀

/-- Randomized parallel algorithm **Algorithm 2 (`alg:learn-root`, `main.tex:493-536`)**. -/
noncomputable def learnRootAlg [Fintype V] [DecidableEq V] (v₀ : V) (m T : ℕ) :
    RandParAlg (V × V) V :=
  (shrinkTapePMF V m T).map (learnRootDet v₀ m T)

theorem numQueries_learnRootLoop_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (v₀ : V) (m : ℕ) :
    ∀ (T : ℕ) (ω : ShrinkTape V m T) (Y : Finset V),
      ParQueryAlg.numQueries oracle (learnRootLoop v₀ m T ω Y) ≤
        T * (m * m + Fintype.card V) := by
  intro T
  induction T with
  | zero => intro _ _; simp [learnRootLoop]
  | succ T ih =>
    rintro ⟨ω₀, ωs⟩ Y
    simp only [learnRootLoop]
    split_ifs with hle hne
    · simp
    · simp only [ParQueryAlg.numQueries_bind, numQueries_queryMinimalIn,
        numQueries_queryAncestorsIn, List.length_map, List.length_finRange]
      set y := ParQueryAlg.eval oracle (queryMinimalIn ((List.finRange m).map (ω₀ ⟨Y, hne⟩)) v₀)
      set Y' := ParQueryAlg.eval oracle (queryAncestorsIn Y y)
      have hcard : Y.card ≤ Fintype.card V := Finset.card_le_univ Y
      have hrec := ih ωs Y'
      calc m * m + (Y.card + ParQueryAlg.numQueries oracle (learnRootLoop v₀ m T ωs Y'))
          ≤ m * m + (Fintype.card V + T * (m * m + Fintype.card V)) :=
            Nat.add_le_add_left (Nat.add_le_add hcard hrec) _
        _ = (T + 1) * (m * m + Fintype.card V) := by ring
    · simp

theorem numRounds_learnRootLoop_le [DecidableEq V] (oracle : V × V → Bool)
    (v₀ : V) (m : ℕ) :
    ∀ (T : ℕ) (ω : ShrinkTape V m T) (Y : Finset V),
      ParQueryAlg.numRounds oracle (learnRootLoop v₀ m T ω Y) ≤ 2 * T := by
  intro T
  induction T with
  | zero => intro _ _; simp [learnRootLoop]
  | succ T ih =>
    rintro ⟨ω₀, ωs⟩ Y
    simp only [learnRootLoop]
    split_ifs with hle hne
    · simp
    · simp only [ParQueryAlg.numRounds_bind, numRounds_queryMinimalIn, numRounds_queryAncestorsIn]
      set y := ParQueryAlg.eval oracle (queryMinimalIn ((List.finRange m).map (ω₀ ⟨Y, hne⟩)) v₀)
      set Y' := ParQueryAlg.eval oracle (queryAncestorsIn Y y)
      have hrec := ih ωs Y'
      omega
    · simp

theorem numQueries_learnRootDet_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (v₀ : V) (m T : ℕ) (ω : ShrinkTape V m T) :
    ParQueryAlg.numQueries oracle (learnRootDet v₀ m T ω) ≤
      (T + 1) * (Fintype.card V + m * m) := by
  simp only [learnRootDet, ParQueryAlg.numQueries_bind, numQueries_queryAncestorsIn,
    Finset.card_univ]
  set Y₀ := ParQueryAlg.eval oracle (queryAncestorsIn Finset.univ v₀)
  set Yf := ParQueryAlg.eval oracle (learnRootLoop v₀ m T ω Y₀)
  have hloop := numQueries_learnRootLoop_le oracle v₀ m T ω Y₀
  have hfin : ParQueryAlg.numQueries oracle
      (if Yf.card ≤ m then queryMinimalIn Yf.toList v₀ else .ret v₀) ≤ m * m := by
    split_ifs with hle
    · simp only [numQueries_queryMinimalIn, Finset.length_toList]
      exact Nat.mul_le_mul hle hle
    · simp
  calc Fintype.card V + (ParQueryAlg.numQueries oracle (learnRootLoop v₀ m T ω Y₀) +
        ParQueryAlg.numQueries oracle
          (if Yf.card ≤ m then queryMinimalIn Yf.toList v₀ else .ret v₀))
      ≤ Fintype.card V + (T * (m * m + Fintype.card V) + m * m) :=
        Nat.add_le_add_left (Nat.add_le_add hloop hfin) _
    _ = (T + 1) * (Fintype.card V + m * m) := by ring

theorem numRounds_learnRootDet_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (v₀ : V) (m T : ℕ) (ω : ShrinkTape V m T) :
    ParQueryAlg.numRounds oracle (learnRootDet v₀ m T ω) ≤ 2 * T + 2 := by
  simp only [learnRootDet, ParQueryAlg.numRounds_bind, numRounds_queryAncestorsIn]
  set Y₀ := ParQueryAlg.eval oracle (queryAncestorsIn Finset.univ v₀)
  set Yf := ParQueryAlg.eval oracle (learnRootLoop v₀ m T ω Y₀)
  have hloop := numRounds_learnRootLoop_le oracle v₀ m T ω Y₀
  have hfin : ParQueryAlg.numRounds oracle
      (if Yf.card ≤ m then queryMinimalIn Yf.toList v₀ else .ret v₀) ≤ 1 := by
    split_ifs
    · simp [numRounds_queryMinimalIn]
    · simp
  omega

/-- Inductive failure bound for `learnRootLoop`. -/
private theorem learnRootLoop_fail_le [Fintype V] [DecidableEq V] {G : Digraph V}
    (hDAG : IsDAG G) {v₀ : V} {c m : ℕ}
    (hn : 2 ≤ Fintype.card V) (hc : c ≤ Fintype.card V)
    (hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ))
    (hbp : HasBoundedRootPaths G v₀ c) :
    let ρ : ℝ := 4 * (c : ℝ) * Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)
    ∀ (T : ℕ) (Y : Finset V) (B : ℝ),
      IsRootCandidateSet G Y → Y ⊆ ancestors G v₀ → (Y.card : ℝ) ≤ B →
      ((shrinkTapePMF V m T).toOuterMeasure
        {ω : ShrinkTape V m T |
          let Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m T ω Y)
          ¬(IsRootCandidateSet G Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ T * B))}) ≤
        ENNReal.ofReal ((T : ℝ) / ((Fintype.card V : ℝ) ^ 2)) := by
  intro ρ
  obtain ⟨P, hPcard, hP, hPcov⟩ := exists_dipath_cover_of_boundedRootPaths hDAG hbp
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hm_pos : 1 ≤ m := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hm1
  have hρ_nn : 0 ≤ ρ := by
    have hlog := half_le_log_of_two_le hn
    positivity
  intro T
  induction T with
  | zero =>
    intro Y B hY _ hYB
    have hempty : {ω : ShrinkTape V m 0 |
        let Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m 0 ω Y)
        ¬(IsRootCandidateSet G Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ 0 * B))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, pow_zero, one_mul,
        learnRootLoop, ParQueryAlg.eval_ret]
      exact ⟨hY, le_max_of_le_right hYB⟩
    rw [hempty]
    simp
  | succ T ih =>
    intro Y B hY hYsub hYB
    by_cases hle : Y.card ≤ m
    · have hempty : {ω : ShrinkTape V m (T + 1) |
          let Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m (T + 1) ω Y)
          ¬(IsRootCandidateSet G Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ (T + 1) * B))} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        rcases ω with ⟨ω₀, ωs⟩
        simp only [learnRootLoop, dite_eq_left hle, ParQueryAlg.eval_ret]
        exact ⟨hY, le_max_of_le_left (by exact_mod_cast hle)⟩
      rw [hempty]
      simp
    · have hlt : m < Y.card := Nat.lt_of_not_ge hle
      have hne : Y.Nonempty := hY.1
      obtain ⟨Q, hQcard, hQ, hQcov⟩ := restrict_dipath_cover hPcard hP hPcov hYsub
      let s := max 1 ⌈(Y.card : ℝ) * Real.log (Fintype.card V : ℝ) /
        Real.sqrt (Fintype.card V : ℝ)⌉₊
      let badS : Set (Fin m → V) :=
        {S : Fin m → V | ∀ p ∈ Q, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
          (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
          b - a < 2 * s}ᶜ
      let bad0 : Set (StepTape V m) := (fun ω₀ : StepTape V m => ω₀ ⟨Y, hne⟩) ⁻¹' badS
      have hbad0_le : (stepTapePMF V m).toOuterMeasure bad0 ≤
          ENNReal.ofReal (1 / ((Fintype.card V : ℝ) ^ 2)) := by
        have hmap : (stepTapePMF V m).toOuterMeasure bad0 =
            (sampleFinset Y hne m).toOuterMeasure badS := by
          rw [← PMF.toOuterMeasure_map_apply, stepTapePMF_map_eval]
        rw [hmap]
        have hscat := lemma_elements_scattered hne hn hQcard hc
          (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.2⟩) hm
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (sampleFinset Y hne m) badSᶜ
        rw [compl_compl] at hadd
        have hfail_real : ((sampleFinset Y hne m).toOuterMeasure badS).toReal ≤
            1 / ((Fintype.card V : ℝ) ^ 2) := by
          linarith
        rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hfail_real
      have hstep : ∀ ω₀ ∈ (stepTapePMF V m).support, ω₀ ∉ bad0 →
          ((shrinkTapePMF V m T).map fun ωs => (ω₀, ωs)).toOuterMeasure
            {ω : ShrinkTape V m (T + 1) |
              let Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m (T + 1) ω Y)
              ¬(IsRootCandidateSet G Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ (T + 1) * B))} ≤
            ENNReal.ofReal ((T : ℝ) / ((Fintype.card V : ℝ) ^ 2)) := by
        intro ω₀ hsupp hgood
        set S := ω₀ ⟨Y, hne⟩
        have hSY : ∀ i : Fin m, S i ∈ Y := (mem_support_stepTapePMF_iff ω₀).mp hsupp ⟨Y, hne⟩
        have hSlist_ne : (List.finRange m).map S ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp at this
          omega
        obtain ⟨hy_in_S, hy_min_list⟩ :=
          eval_queryMinimalIn_of_isDAG hDAG hSlist_ne v₀
        set y := ParQueryAlg.eval (pairPathOracle G) (queryMinimalIn ((List.finRange m).map S) v₀)
        have hy_mem_Y : y ∈ Y := by
          obtain ⟨j, -, hj⟩ := List.mem_map.mp hy_in_S
          exact hj ▸ hSY j
        have hy_min : ∀ j : Fin m, S j ≠ y → ¬Relation.ReflTransGen G.Adj (S j) y := by
          intro j hne_j
          exact hy_min_list (S j) (List.mem_map_of_mem (List.mem_finRange j)) hne_j
        set Y' := ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Y y)
        have hY'_eq : Y' = Y.filter fun a => pathQuery G a y = true := eval_queryAncestorsIn G Y y
        have hY'_cand : IsRootCandidateSet G Y' := by
          rw [hY'_eq]
          refine ⟨⟨y, Finset.mem_filter.mpr ⟨hy_mem_Y, pathQuery_eq_true.mpr .refl⟩⟩,
            fun a b hb hab => ?_⟩
          obtain ⟨hbY, hby⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr
            ⟨hY.2 a b hbY hab, pathQuery_eq_true.mpr (hab.trans (pathQuery_eq_true.mp hby))⟩
        have hY'_sub : Y' ⊆ ancestors G v₀ := by
          rw [hY'_eq]
          exact (Finset.filter_subset _ Y).trans hYsub
        have hscat_S : ∀ p ∈ Q, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
            (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
            b - a < 2 * s := by
          simpa [bad0, badS] using hgood
        have hY'_card_nat : Y'.card ≤ 2 * c * s := by
          rw [hY'_eq]
          exact shrink_ancestors_card_le hDAG hQcard hQ hQcov hscat_S hy_min
        have hY'_card_R : (Y'.card : ℝ) ≤ ρ * B := by
          have h1 : (Y'.card : ℝ) ≤ ((2 * c * s : ℕ) : ℝ) := by exact_mod_cast hY'_card_nat
          have h2 : ((2 * c * s : ℕ) : ℝ) ≤ ρ * (Y.card : ℝ) :=
            two_mul_c_mul_s_le hn hm hlt
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hYB hρ_nn))
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : ((fun ωs => (ω₀, ωs)) ⁻¹' {ω : ShrinkTape V m (T + 1) |
              let Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m (T + 1) ω Y)
              ¬(IsRootCandidateSet G Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ (T + 1) * B))}) =
            {ωs : ShrinkTape V m T |
              let Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m T ωs Y')
              ¬(IsRootCandidateSet G Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ T * (ρ * B)))} := by
          ext ωs
          change (¬(IsRootCandidateSet G
              (ParQueryAlg.eval (pairPathOracle G)
                (learnRootLoop v₀ m (T + 1) (ω₀, ωs) Y)) ∧ _)) ↔ _
          simp only [learnRootLoop, dite_eq_right hle, dite_eq_left hne, ParQueryAlg.eval_bind]
          rw [pow_succ, mul_assoc]
          rfl
        rw [hpre]
        exact ih Y' (ρ * B) hY'_cand hY'_sub hY'_card_R
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le_add (stepTapePMF V m)
        (fun ω₀ => (shrinkTapePMF V m T).map fun ωs => (ω₀, ωs)) bad0 _ _ hstep
      rw [shrinkTapePMF_succ]
      refine hbind.trans ?_
      calc (stepTapePMF V m).toOuterMeasure bad0 +
            ENNReal.ofReal ((T : ℝ) / (Fintype.card V : ℝ) ^ 2)
          ≤ ENNReal.ofReal (1 / (Fintype.card V : ℝ) ^ 2) +
              ENNReal.ofReal ((T : ℝ) / (Fintype.card V : ℝ) ^ 2) := by gcongr
        _ = ENNReal.ofReal (1 / (Fintype.card V : ℝ) ^ 2 + (T : ℝ) / (Fintype.card V : ℝ) ^ 2) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ = ENNReal.ofReal (((T + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2) := by
            congr 1; push_cast; ring

private theorem toList_ne_nil_of_nonempty {S : Finset V} (hS : S.Nonempty) : S.toList ≠ [] := by
  intro hnil
  obtain ⟨x, hx⟩ := hS
  have := Finset.mem_toList.mpr hx
  rw [hnil] at this
  simp at this

/-- **Explicit non-asymptotic specification of Algorithm 2 (`alg:learn-root`)**:
whenever `(4 c log n / √n) ^ T * n ≤ m` (with `4 √n ≤ m`, `c ≤ n`, `n ≥ 2`), `learnRootAlg v₀ m T`
returns a root of `G` with probability at least `1 - T / n²`, using deterministically at most
`(T + 1) * (n + m²)` path queries in at most `2 T + 2` parallel rounds. -/
theorem learnRootAlg_spec [Fintype V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {v₀ : V} {c m T : ℕ} (hn : 2 ≤ Fintype.card V) (hc : c ≤ Fintype.card V)
    (hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ))
    (hbp : HasBoundedRootPaths G v₀ c)
    (hshrink : (4 * (c : ℝ) * Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)) ^ T *
      (Fintype.card V : ℝ) ≤ (m : ℝ)) :
    (1 - (T : ℝ) / ((Fintype.card V : ℝ) ^ 2) ≤
      ((learnRootAlg v₀ m T).toOuterMeasure
        {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)}).toReal) ∧
    (∀ alg ∈ (learnRootAlg v₀ m T).support,
      ParQueryAlg.numQueries (pairPathOracle G) alg ≤ (T + 1) * (Fintype.card V + m * m) ∧
      ParQueryAlg.numRounds (pairPathOracle G) alg ≤ 2 * T + 2) := by
  refine ⟨?_, ?_⟩
  · set Y₀ := ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Finset.univ v₀)
    have hY₀_eq : Y₀ = ancestors G v₀ := by
      change ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Finset.univ v₀) = ancestors G v₀
      rw [eval_queryAncestorsIn]
      ext u
      simp [mem_ancestors, pathQuery_eq_true]
    have hY₀_cand : IsRootCandidateSet G Y₀ := by
      rw [hY₀_eq]
      exact ⟨⟨v₀, mem_ancestors.mpr .refl⟩, fun a b hb hab =>
        mem_ancestors.mpr (hab.trans (mem_ancestors.mp hb))⟩
    have hY₀_sub : Y₀ ⊆ ancestors G v₀ := hY₀_eq.le
    have hY₀_card : (Y₀.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ Y₀
    let ρ : ℝ := 4 * (c : ℝ) * Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)
    let goodTape : Set (ShrinkTape V m T) :=
      {ω | let Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m T ω Y₀)
           IsRootCandidateSet G Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ T * (Fintype.card V : ℝ))}
    have hfail := learnRootLoop_fail_le hDAG hn hc hm hbp T Y₀ (Fintype.card V : ℝ)
      hY₀_cand hY₀_sub hY₀_card
    have hgood_imp : goodTape ⊆
        (learnRootDet v₀ m T) ⁻¹' {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, learnRootDet, ParQueryAlg.eval_bind]
      obtain ⟨hYf_cand, hYf_le⟩ := hω
      set Yf := ParQueryAlg.eval (pairPathOracle G) (learnRootLoop v₀ m T ω Y₀)
      have hYf_m : Yf.card ≤ m := by
        have h1 : (Yf.card : ℝ) ≤ (m : ℝ) := by rwa [max_eq_left hshrink] at hYf_le
        exact_mod_cast h1
      rw [ite_eq_left hYf_m]
      have hYf_ne : Yf.toList ≠ [] := toList_ne_nil_of_nonempty hYf_cand.1
      obtain ⟨hy_in, hy_min⟩ := eval_queryMinimalIn_of_isDAG hDAG hYf_ne v₀
      exact isRoot_of_minimal_candidate hYf_cand (Finset.mem_toList.mp hy_in)
        (fun a ha => hy_min a (Finset.mem_toList.mpr ha)) hDAG
    have hcompl_le : ((learnRootAlg v₀ m T).toOuterMeasure
        {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)}ᶜ).toReal ≤
        (T : ℝ) / ((Fintype.card V : ℝ) ^ 2) := by
      rw [learnRootAlg, PMF.toOuterMeasure_map_apply]
      have hsub : ((learnRootDet v₀ m T) ⁻¹'
          {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)}ᶜ) ⊆ goodTapeᶜ := by
        intro ω hω hgood
        exact hω (hgood_imp hgood)
      have h1 : (shrinkTapePMF V m T).toOuterMeasure
          ((learnRootDet v₀ m T) ⁻¹'
            {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)}ᶜ) ≤
          ENNReal.ofReal ((T : ℝ) / ((Fintype.card V : ℝ) ^ 2)) :=
        (MeasureTheory.measure_mono hsub).trans hfail
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (learnRootAlg v₀ m T)
      {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)}
    linarith
  · intro alg halg
    rw [learnRootAlg, PMF.mem_support_map_iff] at halg
    obtain ⟨ω, -, rfl⟩ := halg
    exact ⟨numQueries_learnRootDet_le _ v₀ m T ω, numRounds_learnRootDet_le _ v₀ m T ω⟩

/-- Brute-force 1-round root finder (used for bounded small `|V| ≤ N₀`). -/
noncomputable def bruteForceRoot [Fintype V] [DecidableEq V] (v₀ : V) : ParQueryAlg (V × V) V :=
  queryMinimalIn (Finset.univ : Finset V).toList v₀

theorem eval_bruteForceRoot [Fintype V] [DecidableEq V] {G : Digraph V}
    (hDAG : IsDAG G) (v₀ : V) :
    IsRoot G (ParQueryAlg.eval (pairPathOracle G) (bruteForceRoot v₀)) := by
  have hne : (Finset.univ : Finset V).toList ≠ [] := by
    intro hnil
    have := Finset.mem_toList.mpr (Finset.mem_univ v₀)
    rw [hnil] at this
    simp at this
  obtain ⟨-, hmin⟩ := eval_queryMinimalIn_of_isDAG hDAG hne v₀
  exact isRoot_of_minimal_candidate ⟨⟨v₀, Finset.mem_univ v₀⟩, fun _ _ _ _ => Finset.mem_univ _⟩
    (Finset.mem_univ _) (fun a _ => hmin a (Finset.mem_toList.mpr (Finset.mem_univ a))) hDAG

/-- Randomized parallel algorithm realizing **Lemma `lem:root_complexity`** for constants `C > 0`
and `0 < ε < 1 / 2`. -/
noncomputable def learnRootByEps [Fintype V] [DecidableEq V] (C ε : ℝ) (v₀ : V) :
    RandParAlg (V × V) V :=
  if Fintype.card V ≤ rootEpsThreshold C ε then
    PMF.pure (bruteForceRoot v₀)
  else
    learnRootAlg v₀ ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊ (⌈1 / ε⌉₊ + 1)

/-- **Lemma `lem:root_complexity` (`main.tex:556-582`)**:
For any constants `C > 0` and `0 < ε < 1 / 2`, there exist explicit constants `Q_const, R_const`
such that on every finite nonempty DAG `G = (V, E)` and starting vertex `v₀ ∈ V` with at most
`c ≤ C |V|^(1/2 - ε)` directed paths from roots to `v₀`, `learnRootByEps C ε v₀` outputs a root of
`G` with probability at least `1 - 1 / |V|`, using at most `Q_const * |V|` (`O(n)`) path queries in
at most `R_const` (`O(1)`) parallel rounds. -/
theorem lemma_root_complexity {C ε : ℝ} (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (Q_const R_const : ℕ),
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V}, IsDAG G →
        ∀ {v₀ : V} {c : ℕ},
        HasBoundedRootPaths G v₀ c →
        (c : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 / 2 - ε) →
        (1 - 1 / (Fintype.card V : ℝ) ≤
          ((learnRootByEps C ε v₀).toOuterMeasure
            {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)}).toReal) ∧
        (∀ alg ∈ (learnRootByEps C ε v₀).support,
          ParQueryAlg.numQueries (pairPathOracle G) alg ≤ Q_const * Fintype.card V ∧
          ParQueryAlg.numRounds (pairPathOracle G) alg ≤ R_const) := by
  let T := ⌈1 / ε⌉₊ + 1
  let N₀ := rootEpsThreshold C ε
  refine ⟨max N₀ (26 * (T + 1)), 2 * T + 2, ?_⟩
  intro V _ _ _ G hDAG v₀ c hbp hc
  unfold learnRootByEps
  by_cases hsmall : Fintype.card V ≤ N₀
  · rw [ite_eq_left hsmall]
    refine ⟨?_, ?_⟩
    · have hmem : bruteForceRoot v₀ ∈
          {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)} :=
        eval_bruteForceRoot hDAG v₀
      have hprob : ((PMF.pure (bruteForceRoot v₀)).toOuterMeasure
          {alg | IsRoot G (ParQueryAlg.eval (pairPathOracle G) alg)}).toReal = 1 := by
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_left hmem]
        simp
      rw [hprob]
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
      linarith
    · intro alg halg
      rw [PMF.mem_support_pure_iff] at halg
      subst halg
      refine ⟨?_, ?_⟩
      · simp only [bruteForceRoot, numQueries_queryMinimalIn, Finset.length_toList,
          Finset.card_univ]
        calc Fintype.card V * Fintype.card V ≤ N₀ * Fintype.card V :=
              Nat.mul_le_mul_right _ hsmall
          _ ≤ max N₀ (26 * (T + 1)) * Fintype.card V :=
              Nat.mul_le_mul_right _ (le_max_left _ _)
      · simp only [bruteForceRoot, numRounds_queryMinimalIn]; omega
  · rw [ite_eq_right hsmall]
    have hgt : N₀ < Fintype.card V := Nat.lt_of_not_ge hsmall
    obtain ⟨hn2, hc_le, hTdiv, hshrink⟩ := rootEpsThreshold_spec hC hε0 hε1 hgt hc
    have hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤
        (⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    obtain ⟨hprob, hsupp⟩ := learnRootAlg_spec hDAG hn2 hc_le hm hbp hshrink
    refine ⟨by linarith, fun alg halg => ?_⟩
    obtain ⟨hq, hr⟩ := hsupp alg halg
    refine ⟨?_, hr⟩
    have hsq := ceil_four_sqrt_sq_le (by omega : 1 ≤ Fintype.card V)
    calc ParQueryAlg.numQueries (pairPathOracle G) alg
        ≤ (T + 1) * (Fintype.card V +
            ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊ * ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊) := hq
      _ ≤ (T + 1) * (Fintype.card V + 25 * Fintype.card V) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hsq _)
      _ = 26 * (T + 1) * Fintype.card V := by ring
      _ ≤ max N₀ (26 * (T + 1)) * Fintype.card V :=
          Nat.mul_le_mul_right _ (le_max_right _ _)

end LearnRoot

/-! ## Algorithm 7 (`learn-parent`) and Lemma `lem:parent_complexity` -/

section LearnParent

variable {V : Type}

/-- Upward-closure invariant inside `strictAncestors G v` for candidate parent sets in
`learn-parent`. -/
def IsParentCandidateSet [Fintype V] (G : Digraph V) (v : V) (Y : Finset V) : Prop :=
  Y.Nonempty ∧ Y ⊆ strictAncestors G v ∧
    ∀ x w : V, x ∈ Y → w ∈ strictAncestors G v → Relation.ReflTransGen G.Adj x w → w ∈ Y

/-- Every maximal element of a parent-candidate set `Y` is an actual parent of `v` in `G`. -/
theorem adj_of_maximal_parent_candidate [Fintype V] {G : Digraph V} (hDAG : IsDAG G)
    {v : V} {Y : Finset V} (hY : IsParentCandidateSet G v Y) {u : V} (hu : u ∈ Y)
    (hmax : ∀ b ∈ Y, b ≠ u → ¬Relation.ReflTransGen G.Adj u b) :
    G.Adj u v := by
  have huv : Relation.TransGen G.Adj u v := mem_strictAncestors.mp (hY.2.1 hu)
  obtain ⟨w, huw, hwv⟩ := Relation.TransGen.head'_iff.mp huv
  by_cases hw : w = v
  · exact hw ▸ huw
  · exfalso
    have hwv_tr : Relation.TransGen G.Adj w v :=
      (hDAG.transGen_iff_reflTransGen_ne).mpr ⟨hwv, hw⟩
    have hwY : w ∈ Y := hY.2.2 u w hu (mem_strictAncestors.mpr hwv_tr) (.single huw)
    have hwu : w ≠ u := fun h => hDAG.not_adj_self u (h ▸ huw)
    exact hmax w hwY hwu (.single huw)

/-- `T` deterministic shrink iterations of Algorithm 7 (`alg:learn-parent`) on a pre-sampled tape.
-/
noncomputable def learnParentLoop [DecidableEq V] (v : V) (m : ℕ) :
    (T : ℕ) → ShrinkTape V m T → Finset V → ParQueryAlg (V × V) (Finset V)
  | 0, _, Y => .ret Y
  | T + 1, (ω₀, ωs), Y =>
      if _hle : Y.card ≤ m then .ret Y
      else if hne : Y.Nonempty then
        let S := ω₀ ⟨Y, hne⟩
        (queryMaximalIn ((List.finRange m).map S) v).bind fun y =>
          (queryDescendantsIn Y y).bind fun Y' =>
            learnParentLoop v m T ωs Y'
      else .ret Y

/-- Full deterministic body of Algorithm 7 (`alg:learn-parent`) on a pre-sampled tape `ω`. -/
noncomputable def learnParentDet [Fintype V] [DecidableEq V] (v : V) (m T : ℕ)
    (ω : ShrinkTape V m T) : ParQueryAlg (V × V) V :=
  (queryAncestorsIn Finset.univ v).bind fun Y₀ =>
    (learnParentLoop v m T ω (Y₀.erase v)).bind fun Yf =>
      if Yf.card ≤ m then queryMaximalIn Yf.toList v else .ret v

/-- Randomized parallel algorithm **Algorithm 7 (`alg:learn-parent`, `main.tex:1128-1172`)**. -/
noncomputable def learnParentAlg [Fintype V] [DecidableEq V] (v : V) (m T : ℕ) :
    RandParAlg (V × V) V :=
  (shrinkTapePMF V m T).map (learnParentDet v m T)

theorem learnParentAlg_eq [Fintype V] [DecidableEq V] (v : V) (m T : ℕ) :
    learnParentAlg v m T = (shrinkTapePMF V m T).map (learnParentDet v m T) := by rfl

theorem numQueries_learnParentLoop_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (v : V) (m : ℕ) :
    ∀ (T : ℕ) (ω : ShrinkTape V m T) (Y : Finset V),
      ParQueryAlg.numQueries oracle (learnParentLoop v m T ω Y) ≤
        T * (m * m + Fintype.card V) := by
  intro T
  induction T with
  | zero => intro _ _; simp [learnParentLoop]
  | succ T ih =>
    rintro ⟨ω₀, ωs⟩ Y
    simp only [learnParentLoop]
    split_ifs with hle hne
    · simp
    · simp only [ParQueryAlg.numQueries_bind, numQueries_queryMaximalIn,
        numQueries_queryDescendantsIn, List.length_map, List.length_finRange]
      set y := ParQueryAlg.eval oracle (queryMaximalIn ((List.finRange m).map (ω₀ ⟨Y, hne⟩)) v)
      set Y' := ParQueryAlg.eval oracle (queryDescendantsIn Y y)
      have hcard : Y.card ≤ Fintype.card V := Finset.card_le_univ Y
      have hrec := ih ωs Y'
      calc m * m + (Y.card + ParQueryAlg.numQueries oracle (learnParentLoop v m T ωs Y'))
          ≤ m * m + (Fintype.card V + T * (m * m + Fintype.card V)) :=
            Nat.add_le_add_left (Nat.add_le_add hcard hrec) _
        _ = (T + 1) * (m * m + Fintype.card V) := by ring
    · simp

theorem numRounds_learnParentLoop_le [DecidableEq V] (oracle : V × V → Bool)
    (v : V) (m : ℕ) :
    ∀ (T : ℕ) (ω : ShrinkTape V m T) (Y : Finset V),
      ParQueryAlg.numRounds oracle (learnParentLoop v m T ω Y) ≤ 2 * T := by
  intro T
  induction T with
  | zero => intro _ _; simp [learnParentLoop]
  | succ T ih =>
    rintro ⟨ω₀, ωs⟩ Y
    simp only [learnParentLoop]
    split_ifs with hle hne
    · simp
    · simp only [ParQueryAlg.numRounds_bind, numRounds_queryMaximalIn, numRounds_queryDescendantsIn]
      set y := ParQueryAlg.eval oracle (queryMaximalIn ((List.finRange m).map (ω₀ ⟨Y, hne⟩)) v)
      set Y' := ParQueryAlg.eval oracle (queryDescendantsIn Y y)
      have hrec := ih ωs Y'
      omega
    · simp

theorem numQueries_learnParentDet_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (v : V) (m T : ℕ) (ω : ShrinkTape V m T) :
    ParQueryAlg.numQueries oracle (learnParentDet v m T ω) ≤
      (T + 1) * (Fintype.card V + m * m) := by
  simp only [learnParentDet, ParQueryAlg.numQueries_bind, numQueries_queryAncestorsIn,
    Finset.card_univ]
  set Y₀ := ParQueryAlg.eval oracle (queryAncestorsIn Finset.univ v)
  set Yf := ParQueryAlg.eval oracle (learnParentLoop v m T ω (Y₀.erase v))
  have hloop := numQueries_learnParentLoop_le oracle v m T ω (Y₀.erase v)
  have hfin : ParQueryAlg.numQueries oracle
      (if Yf.card ≤ m then queryMaximalIn Yf.toList v else .ret v) ≤ m * m := by
    split_ifs with hle
    · simp only [numQueries_queryMaximalIn, Finset.length_toList]
      exact Nat.mul_le_mul hle hle
    · simp
  calc Fintype.card V + (ParQueryAlg.numQueries oracle (learnParentLoop v m T ω (Y₀.erase v)) +
        ParQueryAlg.numQueries oracle
          (if Yf.card ≤ m then queryMaximalIn Yf.toList v else .ret v))
      ≤ Fintype.card V + (T * (m * m + Fintype.card V) + m * m) :=
        Nat.add_le_add_left (Nat.add_le_add hloop hfin) _
    _ = (T + 1) * (Fintype.card V + m * m) := by ring

theorem numRounds_learnParentDet_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (v : V) (m T : ℕ) (ω : ShrinkTape V m T) :
    ParQueryAlg.numRounds oracle (learnParentDet v m T ω) ≤ 2 * T + 2 := by
  simp only [learnParentDet, ParQueryAlg.numRounds_bind, numRounds_queryAncestorsIn]
  set Y₀ := ParQueryAlg.eval oracle (queryAncestorsIn Finset.univ v)
  set Yf := ParQueryAlg.eval oracle (learnParentLoop v m T ω (Y₀.erase v))
  have hloop := numRounds_learnParentLoop_le oracle v m T ω (Y₀.erase v)
  have hfin : ParQueryAlg.numRounds oracle
      (if Yf.card ≤ m then queryMaximalIn Yf.toList v else .ret v) ≤ 1 := by
    split_ifs
    · simp [numRounds_queryMaximalIn]
    · simp
  omega

/-- Inductive failure bound for `learnParentLoop` (exact dual of `learnRootLoop_fail_le`). -/
private theorem learnParentLoop_fail_le [Fintype V] [DecidableEq V] {G : Digraph V}
    (hDAG : IsDAG G) {v : V} {c m : ℕ}
    (hn : 2 ≤ Fintype.card V) (hc : c ≤ Fintype.card V)
    (hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ))
    (hbp : HasBoundedRootPaths G v c) :
    let ρ : ℝ := 4 * (c : ℝ) * Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)
    ∀ (T : ℕ) (Y : Finset V) (B : ℝ),
      IsParentCandidateSet G v Y → (Y.card : ℝ) ≤ B →
      ((shrinkTapePMF V m T).toOuterMeasure
        {ω : ShrinkTape V m T |
          let Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m T ω Y)
          ¬(IsParentCandidateSet G v Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ T * B))}) ≤
        ENNReal.ofReal ((T : ℝ) / ((Fintype.card V : ℝ) ^ 2)) := by
  intro ρ
  obtain ⟨P, hPcard, hP, hPcov⟩ := exists_dipath_cover_of_boundedRootPaths hDAG hbp
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hm_pos : 1 ≤ m := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hm1
  have hρ_nn : 0 ≤ ρ := by
    have hlog := half_le_log_of_two_le hn
    positivity
  intro T
  induction T with
  | zero =>
    intro Y B hY hYB
    have hempty : {ω : ShrinkTape V m 0 |
        let Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m 0 ω Y)
        ¬(IsParentCandidateSet G v Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ 0 * B))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, pow_zero, one_mul,
        learnParentLoop, ParQueryAlg.eval_ret]
      exact ⟨hY, le_max_of_le_right hYB⟩
    rw [hempty]
    simp
  | succ T ih =>
    intro Y B hY hYB
    by_cases hle : Y.card ≤ m
    · have hempty : {ω : ShrinkTape V m (T + 1) |
          let Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m (T + 1) ω Y)
          ¬(IsParentCandidateSet G v Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ (T + 1) * B))} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        rcases ω with ⟨ω₀, ωs⟩
        simp only [learnParentLoop, dite_eq_left hle, ParQueryAlg.eval_ret]
        exact ⟨hY, le_max_of_le_left (by exact_mod_cast hle)⟩
      rw [hempty]
      simp
    · have hlt : m < Y.card := Nat.lt_of_not_ge hle
      have hne : Y.Nonempty := hY.1
      have hYsub : Y ⊆ ancestors G v :=
        hY.2.1.trans fun x hx => mem_ancestors.mpr (mem_strictAncestors.mp hx).to_reflTransGen
      obtain ⟨Q, hQcard, hQ, hQcov⟩ := restrict_dipath_cover hPcard hP hPcov hYsub
      let s := max 1 ⌈(Y.card : ℝ) * Real.log (Fintype.card V : ℝ) /
        Real.sqrt (Fintype.card V : ℝ)⌉₊
      let badS : Set (Fin m → V) :=
        {S : Fin m → V | ∀ p ∈ Q, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
          (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
          b - a < 2 * s}ᶜ
      let bad0 : Set (StepTape V m) := (fun ω₀ : StepTape V m => ω₀ ⟨Y, hne⟩) ⁻¹' badS
      have hbad0_le : (stepTapePMF V m).toOuterMeasure bad0 ≤
          ENNReal.ofReal (1 / ((Fintype.card V : ℝ) ^ 2)) := by
        have hmap : (stepTapePMF V m).toOuterMeasure bad0 =
            (sampleFinset Y hne m).toOuterMeasure badS := by
          rw [← PMF.toOuterMeasure_map_apply, stepTapePMF_map_eval]
        rw [hmap]
        have hscat := lemma_elements_scattered hne hn hQcard hc
          (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.2⟩) hm
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (sampleFinset Y hne m) badSᶜ
        rw [compl_compl] at hadd
        have hfail_real : ((sampleFinset Y hne m).toOuterMeasure badS).toReal ≤
            1 / ((Fintype.card V : ℝ) ^ 2) := by
          linarith
        rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hfail_real
      have hstep : ∀ ω₀ ∈ (stepTapePMF V m).support, ω₀ ∉ bad0 →
          ((shrinkTapePMF V m T).map fun ωs => (ω₀, ωs)).toOuterMeasure
            {ω : ShrinkTape V m (T + 1) |
              let Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m (T + 1) ω Y)
              ¬(IsParentCandidateSet G v Yf ∧
                (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ (T + 1) * B))} ≤
            ENNReal.ofReal ((T : ℝ) / ((Fintype.card V : ℝ) ^ 2)) := by
        intro ω₀ hsupp hgood
        set S := ω₀ ⟨Y, hne⟩
        have hSY : ∀ i : Fin m, S i ∈ Y := (mem_support_stepTapePMF_iff ω₀).mp hsupp ⟨Y, hne⟩
        have hSlist_ne : (List.finRange m).map S ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp at this
          omega
        obtain ⟨hy_in_S, hy_max_list⟩ :=
          eval_queryMaximalIn_of_isDAG hDAG hSlist_ne v
        set y := ParQueryAlg.eval (pairPathOracle G) (queryMaximalIn ((List.finRange m).map S) v)
        have hy_mem_Y : y ∈ Y := by
          obtain ⟨j, -, hj⟩ := List.mem_map.mp hy_in_S
          exact hj ▸ hSY j
        have hy_max : ∀ j : Fin m, S j ≠ y → ¬Relation.ReflTransGen G.Adj y (S j) := by
          intro j hne_j
          exact hy_max_list (S j) (List.mem_map_of_mem (List.mem_finRange j)) hne_j
        set Y' := ParQueryAlg.eval (pairPathOracle G) (queryDescendantsIn Y y)
        have hY'_eq : Y' = Y.filter fun b => pathQuery G y b = true :=
          eval_queryDescendantsIn G Y y
        have hY'_cand : IsParentCandidateSet G v Y' := by
          rw [hY'_eq]
          refine ⟨⟨y, Finset.mem_filter.mpr ⟨hy_mem_Y, pathQuery_eq_true.mpr .refl⟩⟩,
            (Finset.filter_subset _ Y).trans hY.2.1, fun x w hx hw hxw => ?_⟩
          obtain ⟨hxY, hyx⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr
            ⟨hY.2.2 x w hxY hw hxw, pathQuery_eq_true.mpr ((pathQuery_eq_true.mp hyx).trans hxw)⟩
        have hscat_S : ∀ p ∈ Q, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
            (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
            b - a < 2 * s := by
          simpa [bad0, badS] using hgood
        have hY'_card_nat : Y'.card ≤ 2 * c * s := by
          rw [hY'_eq]
          exact shrink_descendants_card_le hDAG hQcard hQ hQcov hscat_S hy_max
        have hY'_card_R : (Y'.card : ℝ) ≤ ρ * B := by
          have h1 : (Y'.card : ℝ) ≤ ((2 * c * s : ℕ) : ℝ) := by exact_mod_cast hY'_card_nat
          have h2 : ((2 * c * s : ℕ) : ℝ) ≤ ρ * (Y.card : ℝ) :=
            two_mul_c_mul_s_le hn hm hlt
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hYB hρ_nn))
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : ((fun ωs => (ω₀, ωs)) ⁻¹' {ω : ShrinkTape V m (T + 1) |
              let Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m (T + 1) ω Y)
              ¬(IsParentCandidateSet G v Yf ∧
                (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ (T + 1) * B))}) =
            {ωs : ShrinkTape V m T |
              let Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m T ωs Y')
              ¬(IsParentCandidateSet G v Yf ∧ (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ T * (ρ * B)))} := by
          ext ωs
          change (¬(IsParentCandidateSet G v
              (ParQueryAlg.eval (pairPathOracle G)
                (learnParentLoop v m (T + 1) (ω₀, ωs) Y)) ∧ _)) ↔ _
          simp only [learnParentLoop, dite_eq_right hle, dite_eq_left hne, ParQueryAlg.eval_bind]
          rw [pow_succ, mul_assoc]
          rfl
        rw [hpre]
        exact ih Y' (ρ * B) hY'_cand hY'_card_R
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le_add (stepTapePMF V m)
        (fun ω₀ => (shrinkTapePMF V m T).map fun ωs => (ω₀, ωs)) bad0 _ _ hstep
      rw [shrinkTapePMF_succ]
      refine hbind.trans ?_
      calc (stepTapePMF V m).toOuterMeasure bad0 +
            ENNReal.ofReal ((T : ℝ) / (Fintype.card V : ℝ) ^ 2)
          ≤ ENNReal.ofReal (1 / (Fintype.card V : ℝ) ^ 2) +
              ENNReal.ofReal ((T : ℝ) / (Fintype.card V : ℝ) ^ 2) := by gcongr
        _ = ENNReal.ofReal (1 / (Fintype.card V : ℝ) ^ 2 + (T : ℝ) / (Fintype.card V : ℝ) ^ 2) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ = ENNReal.ofReal (((T + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2) := by
            congr 1; push_cast; ring

/-- Deterministic soundness certificate for `learnParentLoop`: on every tape in the support of
`shrinkTapePMF`, the parent-candidate invariant is preserved regardless of scattering. -/
private theorem learnParentLoop_preserves_candidate [Fintype V] [DecidableEq V] {G : Digraph V}
    (hDAG : IsDAG G) {v : V} {m : ℕ} (hm : 1 ≤ m) :
    ∀ (T : ℕ) (ω : ShrinkTape V m T) (_hω : ω ∈ (shrinkTapePMF V m T).support) (Y : Finset V),
      IsParentCandidateSet G v Y →
      IsParentCandidateSet G v
        (ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m T ω Y)) := by
  intro T
  induction T with
  | zero =>
    intro _ _ Y hY
    simpa [learnParentLoop] using hY
  | succ T ih =>
    rintro ⟨ω₀, ωs⟩ hω Y hY
    obtain ⟨hω₀, hωs⟩ := mem_support_shrinkTapePMF_succ.mp hω
    dsimp only [learnParentLoop]
    by_cases hle : Y.card ≤ m
    · rw [dite_eq_left hle]
      simpa using hY
    · rw [dite_eq_right hle, dite_eq_left hY.1]
      simp only [ParQueryAlg.eval_bind]
      set S := ω₀ ⟨Y, hY.1⟩
      have hSY : ∀ i : Fin m, S i ∈ Y := (mem_support_stepTapePMF_iff ω₀).mp hω₀ ⟨Y, hY.1⟩
      have hSlist_ne : (List.finRange m).map S ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp at this
        omega
      obtain ⟨hy_in_S, -⟩ := eval_queryMaximalIn_of_isDAG hDAG hSlist_ne v
      set y := ParQueryAlg.eval (pairPathOracle G) (queryMaximalIn ((List.finRange m).map S) v)
      have hy_mem_Y : y ∈ Y := by
        obtain ⟨j, -, hj⟩ := List.mem_map.mp hy_in_S
        exact hj ▸ hSY j
      have hY'_cand : IsParentCandidateSet G v
          (ParQueryAlg.eval (pairPathOracle G) (queryDescendantsIn Y y)) := by
        rw [eval_queryDescendantsIn]
        refine ⟨⟨y, Finset.mem_filter.mpr ⟨hy_mem_Y, pathQuery_eq_true.mpr .refl⟩⟩,
          (Finset.filter_subset _ Y).trans hY.2.1, fun x w hx hw hxw => ?_⟩
        obtain ⟨hxY, hyx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr
          ⟨hY.2.2 x w hxY hw hxw, pathQuery_eq_true.mpr ((pathQuery_eq_true.mp hyx).trans hxw)⟩
      exact ih ωs hωs _ hY'_cand

/-- Deterministic soundness certificate for `learnParentDet`: on every tape in the support of
`shrinkTapePMF`, whenever `learnParentDet` returns a vertex `u ≠ v`, `u` is guaranteed to be a
genuine parent of `v` (`G.Adj u v`). -/
private theorem erase_queryAncestors_eq_strictAncestors [Fintype V] [DecidableEq V]
    {G : Digraph V} (hDAG : IsDAG G) (v : V) :
    (Finset.univ.filter fun u => pathQuery G u v = true).erase v = strictAncestors G v := by
  ext u
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
    pathQuery_eq_true, mem_strictAncestors, hDAG.transGen_iff_reflTransGen_ne]
  tauto

private theorem strictAncestors_isParentCandidateSet [Fintype V] {G : Digraph V}
    {v : V} (hv : ¬IsRoot G v) : IsParentCandidateSet G v (strictAncestors G v) := by
  rw [not_isRoot_iff_exists_adj] at hv
  obtain ⟨u, huv⟩ := hv
  exact ⟨⟨u, mem_strictAncestors.mpr (.single huv)⟩, subset_rfl, fun _ _ _ hw _ => hw⟩

theorem learnParentDet_ne_imp_adj [Fintype V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {v : V} (hv : ¬IsRoot G v) {m T : ℕ} (hm : 1 ≤ m)
    {ω : ShrinkTape V m T} (hω : ω ∈ (shrinkTapePMF V m T).support)
    (hne : ParQueryAlg.eval (pairPathOracle G) (learnParentDet v m T ω) ≠ v) :
    G.Adj (ParQueryAlg.eval (pairPathOracle G) (learnParentDet v m T ω)) v := by
  set Y₀ := (ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Finset.univ v)).erase v
  have hY₀_eq : Y₀ = strictAncestors G v := by
    change (ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Finset.univ v)).erase v =
      strictAncestors G v
    rw [eval_queryAncestorsIn, erase_queryAncestors_eq_strictAncestors hDAG v]
  have hY₀_cand : IsParentCandidateSet G v Y₀ :=
    hY₀_eq ▸ strictAncestors_isParentCandidateSet hv
  have hYf_cand := learnParentLoop_preserves_candidate hDAG hm T ω hω Y₀ hY₀_cand
  simp only [learnParentDet, ParQueryAlg.eval_bind] at hne ⊢
  set Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m T ω Y₀)
  by_cases hle : Yf.card ≤ m
  · rw [ite_eq_left hle]
    have hYf_ne : Yf.toList ≠ [] := toList_ne_nil_of_nonempty hYf_cand.1
    obtain ⟨hu_in, hu_max⟩ := eval_queryMaximalIn_of_isDAG hDAG hYf_ne v
    exact adj_of_maximal_parent_candidate hDAG hYf_cand (Finset.mem_toList.mp hu_in)
      (fun b hb => hu_max b (Finset.mem_toList.mpr hb))
  · rw [ite_eq_right hle, ParQueryAlg.eval_ret] at hne
    exact absurd rfl hne

/-- **Explicit non-asymptotic specification of Algorithm 7 (`alg:learn-parent`)**:
for any non-root vertex `v` (`¬IsRoot G v`), whenever `(4 c log n / √n) ^ T * n ≤ m` (with
`4 √n ≤ m`, `c ≤ n`, `n ≥ 2`), `learnParentAlg v m T` returns a parent `u` (`G.Adj u v`) with
probability at least `1 - T / n²`, using deterministically at most `(T + 1) * (n + m²)` path
queries in at most `2 T + 2` parallel rounds. -/
theorem learnParentAlg_spec [Fintype V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {v : V} (hv : ¬IsRoot G v) {c m T : ℕ} (hn : 2 ≤ Fintype.card V) (hc : c ≤ Fintype.card V)
    (hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ))
    (hbp : HasBoundedRootPaths G v c)
    (hshrink : (4 * (c : ℝ) * Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)) ^ T *
      (Fintype.card V : ℝ) ≤ (m : ℝ)) :
    (1 - (T : ℝ) / ((Fintype.card V : ℝ) ^ 2) ≤
      ((learnParentAlg v m T).toOuterMeasure
        {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v}).toReal) ∧
    (∀ alg ∈ (learnParentAlg v m T).support,
      ParQueryAlg.numQueries (pairPathOracle G) alg ≤ (T + 1) * (Fintype.card V + m * m) ∧
      ParQueryAlg.numRounds (pairPathOracle G) alg ≤ 2 * T + 2) := by
  refine ⟨?_, ?_⟩
  · set Y₀ := (ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Finset.univ v)).erase v
    have hY₀_eq : Y₀ = strictAncestors G v := by
      change (ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Finset.univ v)).erase v =
        strictAncestors G v
      rw [eval_queryAncestorsIn, erase_queryAncestors_eq_strictAncestors hDAG v]
    have hY₀_cand : IsParentCandidateSet G v Y₀ :=
      hY₀_eq ▸ strictAncestors_isParentCandidateSet hv
    have hY₀_card : (Y₀.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ Y₀
    let ρ : ℝ := 4 * (c : ℝ) * Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)
    let goodTape : Set (ShrinkTape V m T) :=
      {ω | let Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m T ω Y₀)
           IsParentCandidateSet G v Yf ∧
             (Yf.card : ℝ) ≤ max (m : ℝ) (ρ ^ T * (Fintype.card V : ℝ))}
    have hfail := learnParentLoop_fail_le hDAG hn hc hm hbp T Y₀ (Fintype.card V : ℝ)
      hY₀_cand hY₀_card
    have hgood_imp : goodTape ⊆
        (learnParentDet v m T) ⁻¹' {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, learnParentDet, ParQueryAlg.eval_bind]
      obtain ⟨hYf_cand, hYf_le⟩ := hω
      set Yf := ParQueryAlg.eval (pairPathOracle G) (learnParentLoop v m T ω Y₀)
      have hYf_m : Yf.card ≤ m := by
        have h1 : (Yf.card : ℝ) ≤ (m : ℝ) := by rwa [max_eq_left hshrink] at hYf_le
        exact_mod_cast h1
      rw [ite_eq_left hYf_m]
      have hYf_ne : Yf.toList ≠ [] := toList_ne_nil_of_nonempty hYf_cand.1
      obtain ⟨hu_in, hu_max⟩ := eval_queryMaximalIn_of_isDAG hDAG hYf_ne v
      exact adj_of_maximal_parent_candidate hDAG hYf_cand (Finset.mem_toList.mp hu_in)
        (fun b hb => hu_max b (Finset.mem_toList.mpr hb))
    have hcompl_le : ((learnParentAlg v m T).toOuterMeasure
        {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v}ᶜ).toReal ≤
        (T : ℝ) / ((Fintype.card V : ℝ) ^ 2) := by
      rw [learnParentAlg, PMF.toOuterMeasure_map_apply]
      have hsub : ((learnParentDet v m T) ⁻¹'
          {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v}ᶜ) ⊆ goodTapeᶜ := by
        intro ω hω hgood
        exact hω (hgood_imp hgood)
      have h1 : (shrinkTapePMF V m T).toOuterMeasure
          ((learnParentDet v m T) ⁻¹'
            {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v}ᶜ) ≤
          ENNReal.ofReal ((T : ℝ) / ((Fintype.card V : ℝ) ^ 2)) :=
        (MeasureTheory.measure_mono hsub).trans hfail
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (learnParentAlg v m T)
      {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v}
    linarith
  · intro alg halg
    rw [learnParentAlg, PMF.mem_support_map_iff] at halg
    obtain ⟨ω, -, rfl⟩ := halg
    exact ⟨numQueries_learnParentDet_le _ v m T ω, numRounds_learnParentDet_le _ v m T ω⟩

/-- Brute-force 2-round parent finder (used for bounded small `|V| ≤ N₀`). -/
noncomputable def bruteForceParent [Fintype V] [DecidableEq V] (v : V) : ParQueryAlg (V × V) V :=
  (queryAncestorsIn Finset.univ v).bind fun Y => queryMaximalIn (Y.erase v).toList v

theorem eval_bruteForceParent [Fintype V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {v : V} (hv : ¬IsRoot G v) :
    G.Adj (ParQueryAlg.eval (pairPathOracle G) (bruteForceParent v)) v := by
  simp only [bruteForceParent, ParQueryAlg.eval_bind, eval_queryAncestorsIn]
  set Y₀ := (Finset.univ.filter fun u => pathQuery G u v = true).erase v
  have hY₀_eq : Y₀ = strictAncestors G v := erase_queryAncestors_eq_strictAncestors hDAG v
  have hY₀_cand : IsParentCandidateSet G v Y₀ :=
    hY₀_eq ▸ strictAncestors_isParentCandidateSet hv
  have hlist_ne : Y₀.toList ≠ [] := toList_ne_nil_of_nonempty hY₀_cand.1
  obtain ⟨hu_in, hu_max⟩ := eval_queryMaximalIn_of_isDAG hDAG hlist_ne v
  exact adj_of_maximal_parent_candidate hDAG hY₀_cand
    (Finset.mem_toList.mp hu_in) (fun b hb => hu_max b (Finset.mem_toList.mpr hb))

/-- Randomized parallel algorithm realizing **Lemma `lem:parent_complexity`** for constants
`C > 0` and `0 < ε < 1 / 2`. -/
noncomputable def learnParentByEps [Fintype V] [DecidableEq V] (C ε : ℝ) (v : V) :
    RandParAlg (V × V) V :=
  if Fintype.card V ≤ rootEpsThreshold C ε then
    PMF.pure (bruteForceParent v)
  else
    learnParentAlg v ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊ (⌈1 / ε⌉₊ + 1)

/-- **Lemma `lem:parent_complexity` (`main.tex:1175-1191`)**:
For any constants `C > 0` and `0 < ε < 1 / 2`, there exist explicit constants `Q_const, R_const`
such that on every finite DAG `G = (V, E)` and non-root vertex `v ∈ V` (`¬IsRoot G v`) with at most
`c ≤ C |V|^(1/2 - ε)` directed paths from roots to `v`, `learnParentByEps C ε v` outputs a parent
`u` (`G.Adj u v`) with probability at least `1 - 1 / |V|`, using at most `Q_const * |V|` (`O(n)`)
path queries in at most `R_const` (`O(1)`) parallel rounds. -/
theorem lemma_parent_complexity {C ε : ℝ} (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (Q_const R_const : ℕ),
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}, IsDAG G →
        ∀ {v : V} {c : ℕ},
        ¬IsRoot G v →
        HasBoundedRootPaths G v c →
        (c : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 / 2 - ε) →
        (1 - 1 / (Fintype.card V : ℝ) ≤
          ((learnParentByEps C ε v).toOuterMeasure
            {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v}).toReal) ∧
        (∀ alg ∈ (learnParentByEps C ε v).support,
          ParQueryAlg.numQueries (pairPathOracle G) alg ≤ Q_const * Fintype.card V ∧
          ParQueryAlg.numRounds (pairPathOracle G) alg ≤ R_const) := by
  let T := ⌈1 / ε⌉₊ + 1
  let N₀ := rootEpsThreshold C ε
  refine ⟨max (N₀ + 1) (26 * (T + 1)), 2 * T + 2, ?_⟩
  intro V _ _ G hDAG v c hv hbp hc
  have : Nonempty V := ⟨v⟩
  unfold learnParentByEps
  by_cases hsmall : Fintype.card V ≤ N₀
  · rw [ite_eq_left hsmall]
    refine ⟨?_, ?_⟩
    · have hmem : bruteForceParent v ∈
          {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v} :=
        eval_bruteForceParent hDAG hv
      have hprob : ((PMF.pure (bruteForceParent v)).toOuterMeasure
          {alg | G.Adj (ParQueryAlg.eval (pairPathOracle G) alg) v}).toReal = 1 := by
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_left hmem]
        simp
      rw [hprob]
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
      linarith
    · intro alg halg
      rw [PMF.mem_support_pure_iff] at halg
      subst halg
      refine ⟨?_, ?_⟩
      · simp only [bruteForceParent, ParQueryAlg.numQueries_bind, numQueries_queryAncestorsIn,
          numQueries_queryMaximalIn, Finset.card_univ, Finset.length_toList]
        have herase : ((ParQueryAlg.eval (pairPathOracle G)
            (queryAncestorsIn Finset.univ v)).erase v).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        calc Fintype.card V + _ * _
            ≤ Fintype.card V + Fintype.card V * Fintype.card V :=
              Nat.add_le_add_left (Nat.mul_le_mul herase herase) _
          _ = (Fintype.card V + 1) * Fintype.card V := by ring
          _ ≤ (N₀ + 1) * Fintype.card V := Nat.mul_le_mul_right _ (by omega)
          _ ≤ max (N₀ + 1) (26 * (T + 1)) * Fintype.card V :=
              Nat.mul_le_mul_right _ (le_max_left _ _)
      · simp only [bruteForceParent, ParQueryAlg.numRounds_bind, numRounds_queryAncestorsIn,
          numRounds_queryMaximalIn]
        omega
  · rw [ite_eq_right hsmall]
    have hgt : N₀ < Fintype.card V := Nat.lt_of_not_ge hsmall
    obtain ⟨hn2, hc_le, hTdiv, hshrink⟩ := rootEpsThreshold_spec hC hε0 hε1 hgt hc
    have hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤
        (⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    obtain ⟨hprob, hsupp⟩ := learnParentAlg_spec hDAG hv hn2 hc_le hm hbp hshrink
    refine ⟨by linarith, fun alg halg => ?_⟩
    obtain ⟨hq, hr⟩ := hsupp alg halg
    refine ⟨?_, hr⟩
    have hsq := ceil_four_sqrt_sq_le (by omega : 1 ≤ Fintype.card V)
    calc ParQueryAlg.numQueries (pairPathOracle G) alg
        ≤ (T + 1) * (Fintype.card V +
            ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊ * ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊) := hq
      _ ≤ (T + 1) * (Fintype.card V + 25 * Fintype.card V) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hsq _)
      _ = 26 * (T + 1) * Fintype.card V := by ring
      _ ≤ max (N₀ + 1) (26 * (T + 1)) * Fintype.card V :=
          Nat.mul_le_mul_right _ (le_max_right _ _)

end LearnParent

end Papers.arxiv_2208_04216
