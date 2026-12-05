module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Eichfelder, Ernest Quintana,
   "Set-based Robust Optimization of Uncertain Multiobjective Problems via Epigraphical
   Reformulations", arXiv:2212.14018 (arXiv:2212.14018v1), https://arxiv.org/abs/2212.14018.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SetOptimization.Vectorization
public import Papers.arxiv_2212_14018.SetRelationEquivalence

/-!
# Epigraphical Reformulation and Approximation Properties

Preliminary vectorization theorems on Euclidean spaces, scalar epigraphical reformulation
equivalences, regularity and set-relation properties of the auxiliary epigraphical set-valued
mapping `F`, projection equivalence between `(MP_p)` and `(VP_p)`, hierarchy and `ε`-approximation
of robust weakly efficient solutions, and sufficient epigraphical vectorization on compact feasible
sets (`arXiv:2212.14018v1`).

## Main declarations

- **Euclidean vectorization preliminaries (`(VP_p)` for `(SP)`)**:
  `Papers.arxiv_2212_14018.preliminary_euclidVpEpsWargminProj_mono`,
  `Papers.arxiv_2212_14018.preliminary_iUnion_euclidVpWargminProj_subset`,
  `Papers.arxiv_2212_14018.preliminary_euclidWargminLower_eq_iInter_iUnion`,
  `Papers.arxiv_2212_14018.preliminary_exists_euclidVpWargminProj_approx`,
  `Papers.arxiv_2212_14018.preliminary_euclidVpWargminProj_exact_of_finite_omega`,
  `Papers.arxiv_2212_14018.preliminary_euclidVpWargminProj_exact_of_ncard_ge_two`,
  `Papers.arxiv_2212_14018.preliminary_euclidVpWargminProj_exact_of_paretoMinimalSet_bdd`,
  `Papers.arxiv_2212_14018.preliminary_sufficient_vectorization`.
- **Single-objective epigraphical equivalence (`m = 1`)**:
  `Papers.arxiv_2212_14018.scalarEpiFeasibleSet`,
  `Papers.arxiv_2212_14018.isRobustWeaklyEfficient_fin_one_iff_exists_scalarEpiMin`,
  `Papers.arxiv_2212_14018.mem_mpWargmin_fin_one_nonnegOrthant_iff`,
  `Papers.arxiv_2212_14018.mpWargminProj_fin_one_eq_robustWargmin`,
  `Papers.arxiv_2212_14018.satisfiesWFDVP_fin_one`.
- **Continuity of `ub` and basic properties of `F`**:
  `Papers.arxiv_2212_14018.BasicSetup.continuousOn_upperBoundMap`,
  `Papers.arxiv_2212_14018.MainAssumption.epiSetMap_nonempty`,
  `Papers.arxiv_2212_14018.MainAssumption.epiSetMap_isCompact`,
  `Papers.arxiv_2212_14018.MainAssumption.epiSetMap_nonempty_and_isCompact`,
  `Papers.arxiv_2212_14018.MainAssumption.epiSetMap_biUnion_isBounded`,
  `Papers.arxiv_2212_14018.MainAssumption.epiSetMap_graph_isClosed`,
  `Papers.arxiv_2212_14018.MainAssumption.euclidSetUpperLt_uncertaintyImage_iff_epiSetMap`,
  `Papers.arxiv_2212_14018.MainAssumption.euclidSetUpperLe_uncertaintyImage_of_epiSetMap`.
- **Robust-to-lower equivalence, semi-infinite representation, and `(MP_p)` approximation**:
  `Papers.arxiv_2212_14018.robustWargmin_eq_euclidWargminLower_epiSetMap`,
  `Papers.arxiv_2212_14018.closure_compl_uncertaintyImage_sub_eq_setOf`,
  `Papers.arxiv_2212_14018.BasicSetup.closure_compl_uncertaintyImage_sub_eq`,
  `Papers.arxiv_2212_14018.mpEpsWargminProj_eq_setOf_mem_epiSetMap`,
  `Papers.arxiv_2212_14018.mpEpsWargminProj_eq_euclidVpEpsWargminProj`,
  `Papers.arxiv_2212_14018.mpWargminProj_eq_euclidVpWargminProj`,
  `Papers.arxiv_2212_14018.mpEpsWargminProj_mono`,
  `Papers.arxiv_2212_14018.mpWargminProj_mono`,
  `Papers.arxiv_2212_14018.mpWargminProj_subset_robustWargmin`,
  `Papers.arxiv_2212_14018.iUnion_mpWargminProj_subset_robustWargmin`,
  `Papers.arxiv_2212_14018.robustWargmin_eq_iInter_iUnion_mpEpsWargminProj`,
  `Papers.arxiv_2212_14018.exists_mpWargminProj_subset_and_robustWargmin_subset_of_isBounded`,
  `Papers.arxiv_2212_14018.exists_mem_closure_iUnion_mpWargminProj_euclidSetUpperLe`.

## Source correspondence

Read against `epi-reformulation_RMOP.tex` (`arXiv:2212.14018v1`):
- Theorem 2.4 (, items ,
  , , lines 398–416):
  `preliminary_euclidVpEpsWargminProj_mono`, `preliminary_iUnion_euclidVpWargminProj_subset`,
  `preliminary_euclidWargminLower_eq_iInter_iUnion`,
  `preliminary_exists_euclidVpWargminProj_approx`,
  `preliminary_euclidVpWargminProj_exact_of_finite_omega`,
  `preliminary_euclidVpWargminProj_exact_of_ncard_ge_two`,
  `preliminary_euclidVpWargminProj_exact_of_paretoMinimalSet_bdd`.
- Theorem 2.5 (, lines 420–425):
  `preliminary_sufficient_vectorization`.
- Single-objective epigraphical reformulation (`\eqref{eq:epi ref scalar}`, lines 713–719,
  775–777, and 957): `scalarEpiFeasibleSet`,
  `isRobustWeaklyEfficient_fin_one_iff_exists_scalarEpiMin`,
  `mem_mpWargmin_fin_one_nonnegOrthant_iff`, `mpWargminProj_fin_one_eq_robustWargmin`,
  `satisfiesWFDVP_fin_one`.
- Proposition 4.4 (, items ,
  , , ,
  , lines 783–811): `BasicSetup.continuousOn_upperBoundMap`,
  `MainAssumption.epiSetMap_nonempty`, `MainAssumption.epiSetMap_isCompact`,
  `MainAssumption.epiSetMap_nonempty_and_isCompact`, `MainAssumption.epiSetMap_biUnion_isBounded`,
  `MainAssumption.epiSetMap_graph_isClosed`,
  `MainAssumption.euclidSetUpperLt_uncertaintyImage_iff_epiSetMap`,
  `MainAssumption.euclidSetUpperLe_uncertaintyImage_of_epiSetMap`.
- Proposition 4.5 (, lines 815–820):
  `robustWargmin_eq_euclidWargminLower_epiSetMap`.
- Lemma 4.6 (, lines 823–837):
  `closure_compl_uncertaintyImage_sub_eq_setOf`,
  `BasicSetup.closure_compl_uncertaintyImage_sub_eq`.
- Lemma 4.7 (, lines 839–883):
  `mpEpsWargminProj_eq_setOf_mem_epiSetMap`, `mpEpsWargminProj_eq_euclidVpEpsWargminProj`,
  `mpWargminProj_eq_euclidVpWargminProj`.
- Theorem 4.8 (, items ,
  , lines 886–924) and Remark 4.9 (lines 926–928):
  `mpEpsWargminProj_mono`, `mpWargminProj_mono`, `mpWargminProj_subset_robustWargmin`,
  `iUnion_mpWargminProj_subset_robustWargmin`, `robustWargmin_eq_iInter_iUnion_mpEpsWargminProj`,
  `exists_mpWargminProj_subset_and_robustWargmin_subset_of_isBounded`.
- Theorem 4.10 (lines 932–944): `exists_mem_closure_iUnion_mpWargminProj_euclidSetUpperLe`.

## Formalization Notes

In Theorem 2.4(iii) (, line 414), the formula `p = |Ω| - 1` requires `p ≥ 1`
(since `(VP_p)` is indexed by `p ∈ ℕ = {1, 2, …}`), so at `|Ω| = 1` the threshold is `p = 1`
(`max 1 (|Ω| - 1)`), while `p = |Ω| - 1` holds verbatim for `|Ω| ≥ 2`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_14018

open Set Filter
open scoped Pointwise NNReal Topology

/-! ### Preliminary Euclidean vectorization theorems -/

/-- Monotonicity of `ε-wargmin_x(VP_p)` in `p ≥ 1` on Euclidean spaces. -/
theorem preliminary_euclidVpEpsWargminProj_mono {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    SetOptimization.euclidVpEpsWargminProj Ω F ε p₁ ⊆
      SetOptimization.euclidVpEpsWargminProj Ω F ε p₂ :=
  SetOptimization.euclidVpEpsWargminProj_mono hp₁ hp

/-- Inner approximation `⋃_{p ≥ 1} wargmin_x(VP_p) ⊆ wargmin^l(SP)` on Euclidean spaces. -/
theorem preliminary_iUnion_euclidVpWargminProj_subset {n m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    (⋃ (p : ℕ) (_ : 1 ≤ p), SetOptimization.euclidVpWargminProj Ω F p) ⊆
      SetOptimization.euclidWargminLower Ω F :=
  SetOptimization.iUnion_euclidVpWargminProj_subset_euclidWargminLower Ω F

/-- Outer `ε`-characterization `wargmin^l(SP) = ⋂_{ε > 0} ⋃_{p ≥ 1} ε-wargmin_x(VP_p)` for
nonempty compact-valued `F`. -/
theorem preliminary_euclidWargminLower_eq_iInter_iUnion {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    SetOptimization.euclidWargminLower Ω F =
      ⋂ (ε : ℝ) (_ : 0 < ε), ⋃ (p : ℕ) (_ : 1 ≤ p),
        SetOptimization.euclidVpEpsWargminProj Ω F ε p := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  exact SetOptimization.euclidWargminLower_eq_iInter_iUnion_euclidVpEpsWargminProj hF

/-- Uniform `p` two-sided approximation `wargmin_x(VP_p) ⊆ wargmin^l(SP) ⊆ ε-wargmin_x(VP_p)` when
`F(wargmin^l(SP))` is bounded. -/
theorem preliminary_exists_euclidVpWargminProj_approx {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x))
    (hbdd : Bornology.IsBounded (⋃ x ∈ SetOptimization.euclidWargminLower Ω F, F x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧
      SetOptimization.euclidVpWargminProj Ω F p ⊆ SetOptimization.euclidWargminLower Ω F ∧
      SetOptimization.euclidWargminLower Ω F ⊆ SetOptimization.euclidVpEpsWargminProj Ω F ε p :=
  SetOptimization.exists_euclidVpWargminProj_subset_and_euclidWargminLower_subset_of_isBounded
    hF hbdd hε

/-- Exact finite-dimensional vectorization `wargmin_x(VP_p) = wargmin^l(SP)` at
`p = max 1 (|Ω| - 1)` for any finite `Ω`. -/
theorem preliminary_euclidVpWargminProj_exact_of_finite_omega {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hΩ_fin : Ω.Finite) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    SetOptimization.euclidVpWargminProj Ω F (max 1 (Ω.ncard - 1)) =
      SetOptimization.euclidWargminLower Ω F := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  exact SetOptimization.euclidVpWargminProj_max_one_ncard_sub_one_eq_euclidWargminLower hΩ_fin hF

/-- Exact finite-dimensional vectorization at `p = |Ω| - 1` when `|Ω| ≥ 2`. -/
theorem preliminary_euclidVpWargminProj_exact_of_ncard_ge_two {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hΩ_fin : Ω.Finite) (hcard : 2 ≤ Ω.ncard) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    1 ≤ Ω.ncard - 1 ∧
      SetOptimization.euclidVpWargminProj Ω F (Ω.ncard - 1) =
        SetOptimization.euclidWargminLower Ω F := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  exact SetOptimization.euclidVpWargminProj_ncard_sub_one_eq_euclidWargminLower hΩ_fin hcard hF

/-- Exact finite-dimensional vectorization at `p = sup_{x ∈ Ω} |Min(F(x), ℝ^m_+)|` when minimal-set
cardinalities are uniformly bounded on `Ω`. -/
theorem preliminary_euclidVpWargminProj_exact_of_paretoMinimalSet_bdd {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hΩ_ne : Ω.Nonempty) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x))
    (hbdd : ∃ M : ℕ, ∀ x ∈ Ω,
      (SetOptimization.euclidParetoMinimalSet (F x)).Finite ∧
        (SetOptimization.euclidParetoMinimalSet (F x)).ncard ≤ M) :
    let p := sSup ((fun x ↦ (SetOptimization.euclidParetoMinimalSet (F x)).ncard) '' Ω)
    1 ≤ p ∧ SetOptimization.euclidVpWargminProj Ω F p = SetOptimization.euclidWargminLower Ω F :=
  SetOptimization.euclidVpWargminProj_sSup_euclidParetoMinimalSet_ncard_eq_euclidWargminLower
    hΩ_ne hF hbdd

/-- Sufficient vectorization property on compact `Ω`: every `x ∈ Ω` is lower-dominated by some
`xBar` in the closure of `⋃_{p ≥ 1} wargmin_x(VP_p)`. -/
theorem preliminary_sufficient_vectorization {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsCompact Ω) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x))
    (hbdd : Bornology.IsBounded (⋃ x ∈ Ω, F x))
    (hclosed : IsClosed {xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      xy.1 ∈ Ω ∧ xy.2 ∈ F xy.1}) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure (⋃ (p : ℕ) (_ : 1 ≤ p), SetOptimization.euclidVpWargminProj Ω F p),
      xBar ∈ Ω ∧ SetOptimization.euclidSetLowerLe (F xBar) (F x) := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  exact SetOptimization.exists_mem_closure_iUnion_euclidVpWargminProj_euclidSetLowerLe
    hΩ hF hbdd hclosed

/-! ### Single-objective epigraphical reformulation (`m = 1`) -/

/-- Feasible set `{(x, y) ∈ Ω × ℝ | ∀ u ∈ U, f(x, u) ≤ y}` of the single-objective epigraphical
reformulation. -/
def scalarEpiFeasibleSet {n k : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {xy | xy.1 ∈ Ω ∧ ∀ u ∈ U, (f xy.1 u).ofLp 0 ≤ xy.2}

theorem scalarEpiFeasibleSet_def {n k : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) :
    scalarEpiFeasibleSet Ω U f = {xy | xy.1 ∈ Ω ∧ ∀ u ∈ U, (f xy.1 u).ofLp 0 ≤ xy.2} := by rfl

@[simp, grind =]
theorem mem_scalarEpiFeasibleSet_iff {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    {xy : EuclideanSpace ℝ (Fin n) × ℝ} :
    xy ∈ scalarEpiFeasibleSet Ω U f ↔ xy.1 ∈ Ω ∧ ∀ u ∈ U, (f xy.1 u).ofLp 0 ≤ xy.2 := by rfl

/-- In the single-objective case `m = 1`, `xBar` is a robust weakly efficient solution of `(UP)` if
and only if there exists `yBar : ℝ` such that `(xBar, yBar)` minimizes `(x, y) ↦ y` on
`scalarEpiFeasibleSet Ω U f`. -/
theorem isRobustWeaklyEfficient_fin_one_iff_exists_scalarEpiMin {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    (h : BasicSetup Ω U f) {xBar : EuclideanSpace ℝ (Fin n)} :
    IsRobustWeaklyEfficient Ω U f xBar ↔
      ∃ yBar : ℝ, (xBar, yBar) ∈ scalarEpiFeasibleSet Ω U f ∧
        IsMinOn Prod.snd (scalarEpiFeasibleSet Ω U f) (xBar, yBar) := by
  rw [isRobustWeaklyEfficient_fin_one_iff h]
  have hne : ∀ x : EuclideanSpace ℝ (Fin n), ((fun u ↦ (f x u).ofLp 0) '' U).Nonempty :=
    fun _ ↦ h.uncertainty_nonempty.image _
  have hfeas_sup : ∀ x ∈ Ω, (x, scalarWorstCaseObj U f x) ∈ scalarEpiFeasibleSet Ω U f := by
    intro x hx
    refine mem_scalarEpiFeasibleSet_iff.mpr ⟨hx, fun u hu ↦ ?_⟩
    dsimp only
    rw [scalarWorstCaseObj_def]
    exact le_csSup (h.bddAbove_coord_image hx 0) ⟨u, hu, rfl⟩
  constructor
  · rintro ⟨hxBar, hmin⟩
    refine ⟨scalarWorstCaseObj U f xBar, hfeas_sup xBar hxBar, ?_⟩
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_scalarEpiFeasibleSet_iff.mp hxy
    change scalarWorstCaseObj U f xBar ≤ y
    refine (hmin hx).trans ?_
    rw [scalarWorstCaseObj_def]
    exact csSup_le (hne x) (by rintro _ ⟨u, hu, rfl⟩; exact hy u hu)
  · rintro ⟨yBar, hxyBar, hmin⟩
    obtain ⟨hxBar, hyBar⟩ := mem_scalarEpiFeasibleSet_iff.mp hxyBar
    refine ⟨hxBar, fun x hx ↦ ?_⟩
    have hle1 : scalarWorstCaseObj U f xBar ≤ yBar := by
      rw [scalarWorstCaseObj_def]
      exact csSup_le (hne xBar) (by rintro _ ⟨u, hu, rfl⟩; exact hyBar u hu)
    exact hle1.trans (hmin (hfeas_sup x hx))

/-- For `m = 1`, `p = 1`, and `C = ℝ_+`, `(xBar, yBar)` is a weakly efficient solution of `(MP_1)`
if and only if `(xBar, (yBar 0).ofLp 0)` minimizes `y` on `scalarEpiFeasibleSet Ω U f`, provided
`lb` lower-bounds `f(Ω × U)`. -/
theorem mem_mpWargmin_fin_one_nonnegOrthant_iff {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    {lb : EuclideanSpace ℝ (Fin 1)} (hU : U.Nonempty)
    (hlb : ∀ x ∈ Ω, ∀ u ∈ U, lb.ofLp 0 ≤ (f x u).ofLp 0)
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : Fin 1 → EuclideanSpace ℝ (Fin 1)} :
    (xBar, yBar) ∈ mpEpsWargmin Ω U f lb
        (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) 0 1 ↔
      (xBar, (yBar 0).ofLp 0) ∈ scalarEpiFeasibleSet Ω U f ∧
        IsMinOn Prod.snd (scalarEpiFeasibleSet Ω U f) (xBar, (yBar 0).ofLp 0) := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hfeas : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      (x, y) ∈ mpFeasibleSet Ω U f lb
          (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) 1 ↔
        (x, (y 0).ofLp 0) ∈ scalarEpiFeasibleSet Ω U f := by
    intro x y
    simp only [mem_mpFeasibleSet_iff, mem_scalarEpiFeasibleSet_iff, minCoordDiff_le_zero_iff,
      Fin.forall_fin_one, Fin.exists_fin_one, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff,
      WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg]
    exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, hy, (hlb x hx u₀ hu₀).trans (hy u₀ hu₀)⟩⟩
  simp only [mem_mpEpsWargmin_iff, Multiobjective.isEpsWeaklyEfficient_zero_iff,
    Multiobjective.isWeaklyEfficient_iff, Multiobjective.stronglyDominates_iff, Prod.forall,
    Fin.forall_fin_one, mpObj_apply, hfeas, isMinOn_iff, not_lt]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h x ((y 0).ofLp 0) hxy⟩
  simpa using h x (fun _ ↦ WithLp.toLp 2 fun _ ↦ y) hxy

/-- Under `MainAssumption` in the single-objective case `m = 1`, `wargmin_x(MP_1) = wargmin(UP)`. -/
theorem mpWargminProj_fin_one_eq_robustWargmin {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    {lb : EuclideanSpace ℝ (Fin 1)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))}
    (h : MainAssumption Ω U f lb C) :
    mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin 1))) 1 = robustWargmin Ω U f := by
  have hC_eq : (C : Set (EuclideanSpace ℝ (Fin 1))) =
      (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) := by
    refine Subset.antisymm h.cone_subset_nonnegOrthant fun y hy ↦ ?_
    obtain ⟨c, hc⟩ := ProperCone.isSolid_iff.mp h.cone_solid
    have hc0 : 0 < c.ofLp 0 := ProperCone.mem_interior_nonnegOrthant_iff.mp
      (interior_subset_interior_nonnegOrthant h.cone_subset_posOrthant_union_zero hc) 0
    have hy0 : 0 ≤ y.ofLp 0 := ProperCone.mem_nonnegOrthant_iff.mp hy 0
    have hy_eq : y = (y.ofLp 0 / c.ofLp 0) • c := (WithLp.equiv 2 (Fin 1 → ℝ)).injective
      (funext fun j ↦ by fin_cases j; simp [div_mul_cancel₀ _ hc0.ne'])
    rw [hy_eq]
    exact Submodule.smul_mem C.toSubmodule (⟨y.ofLp 0 / c.ofLp 0, div_nonneg hy0 hc0.le⟩ : ℝ≥0)
      (interior_subset hc)
  have hlb : ∀ x ∈ Ω, ∀ u ∈ U, lb.ofLp 0 ≤ (f x u).ofLp 0 := by
    intro x hx u hu
    have hmem := h.image_subset_lb_add_interior ⟨(x, u), ⟨hx, hu⟩, rfl⟩
    rw [Set.singleton_add] at hmem
    rcases hmem with ⟨c, hc, heq⟩
    have hc0 : 0 < c.ofLp 0 := ProperCone.mem_interior_nonnegOrthant_iff.mp
      (interior_subset_interior_nonnegOrthant h.cone_subset_posOrthant_union_zero hc) 0
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    dsimp [Function.uncurry] at hj
    linarith
  ext xBar
  rw [mpWargminProj_def, mem_mpEpsWargminProj_iff, hC_eq, mem_robustWargmin_iff,
    isRobustWeaklyEfficient_fin_one_iff_exists_scalarEpiMin h.toBasicSetup]
  constructor
  · rintro ⟨yBar, hyBar⟩
    exact ⟨(yBar 0).ofLp 0,
      (mem_mpWargmin_fin_one_nonnegOrthant_iff h.uncertainty_nonempty hlb).mp hyBar⟩
  · rintro ⟨t, ht⟩
    exact ⟨fun _ ↦ WithLp.toLp 2 fun _ ↦ t,
      (mem_mpWargmin_fin_one_nonnegOrthant_iff h.uncertainty_nonempty hlb).mpr ht⟩

/-- Under `MainAssumption` in the single-objective case `m = 1`, `(UP)` satisfies `(wFDVP)` with
`p = 1`. -/
theorem satisfiesWFDVP_fin_one {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    {lb : EuclideanSpace ℝ (Fin 1)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))}
    (h : MainAssumption Ω U f lb C) :
    SatisfiesWFDVP Ω U f lb (C : Set (EuclideanSpace ℝ (Fin 1))) :=
  satisfiesWFDVP_iff.mpr ⟨1, le_rfl, mpWargminProj_fin_one_eq_robustWargmin h⟩

/-! ### Continuity of `ub` and regularity of the epigraphical set-valued mapping `F` -/

/-- Under `BasicSetup`, the upper-bound map `ub(x)` is continuous on `Ω`. -/
theorem BasicSetup.continuousOn_upperBoundMap {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) :
    ContinuousOn (upperBoundMap U f) Ω := by
  have hcoord : ∀ j : Fin m,
      ContinuousOn (fun x ↦ sSup ((fun u ↦ (f x u).ofLp j) '' U) + 1) Ω := by
    intro j
    refine ContinuousOn.add (fun x₀ hx₀ ↦ ?_) continuousOn_const
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hf_j : ContinuousOn (fun xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
        (f xu.1 xu.2).ofLp j) (Ω ×ˢ U) :=
      (PiLp.continuous_apply 2 _ j).continuousOn.comp h.f_continuousOn (mapsTo_univ _ _)
    have hloc : ∀ u : U, ∃ r > 0, ∀ x ∈ Ω, ∀ v ∈ U,
        dist (x, v) (x₀, u.1) < r → |(f x v).ofLp j - (f x₀ u.1).ofLp j| < ε / 3 := by
      intro u
      obtain ⟨r, hr, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_j (x₀, u.1) ⟨hx₀, u.2⟩) (ε / 3) (by linarith)
      exact ⟨r, hr, fun x hx v hv hdist ↦ by simpa [Real.dist_eq] using hball ⟨hx, hv⟩ hdist⟩
    choose r hr_pos hr_bound using hloc
    obtain ⟨t, ht⟩ := h.uncertainty_compact.elim_finite_subcover
      (fun u : U ↦ Metric.ball u.1 (r u / 2))
      (fun _ ↦ Metric.isOpen_ball)
      fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨v, hv⟩))⟩
    have ht_ne : t.Nonempty := t.eq_empty_or_nonempty.resolve_left fun hemp ↦ by
      obtain ⟨u₀, hu₀⟩ := h.uncertainty_nonempty; simpa [hemp] using ht hu₀
    let δ : ℝ := t.inf' ht_ne fun u ↦ r u / 2
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun u _ ↦ half_pos (hr_pos u)
    refine ⟨δ, hδ_pos, fun x hx hdist_x ↦ ?_⟩
    have hpt : ∀ v ∈ U, |(f x v).ofLp j - (f x₀ v).ofLp j| ≤ 2 * ε / 3 := by
      intro v hv
      obtain ⟨u, hu_t, hvu⟩ := Set.mem_iUnion₂.mp (ht hv)
      have hvu_lt : dist v u.1 < r u / 2 := Metric.mem_ball.mp hvu
      have hδ_le : δ ≤ r u / 2 := Finset.inf'_le (fun w ↦ r w / 2) hu_t
      have hd1 : dist (x, v) (x₀, u.1) < r u := by
        rw [Prod.dist_eq]
        exact max_lt (by linarith) (by linarith [hr_pos u])
      have hd2 : dist (x₀, v) (x₀, u.1) < r u := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt (hr_pos u) (by linarith [hr_pos u])
      have hb1 := hr_bound u x hx v hv hd1
      have hb2 := hr_bound u x₀ hx₀ v hv hd2
      have htri := abs_sub_le ((f x v).ofLp j) ((f x₀ u.1).ofLp j) ((f x₀ v).ofLp j)
      rw [abs_sub_comm ((f x₀ u.1).ofLp j) ((f x₀ v).ofLp j)] at htri
      linarith
    have hne : ∀ z : EuclideanSpace ℝ (Fin n), ((fun u ↦ (f z u).ofLp j) '' U).Nonempty :=
      fun _ ↦ h.uncertainty_nonempty.image _
    have h1 : sSup ((fun u ↦ (f x u).ofLp j) '' U) ≤
        sSup ((fun u ↦ (f x₀ u).ofLp j) '' U) + 2 * ε / 3 := by
      refine csSup_le (hne x) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv0 : (f x₀ v).ofLp j ≤ sSup ((fun u ↦ (f x₀ u).ofLp j) '' U) :=
        le_csSup (h.bddAbove_coord_image hx₀ j) ⟨v, hv, rfl⟩
      linarith [(abs_le.mp (hpt v hv)).2]
    have h2 : sSup ((fun u ↦ (f x₀ u).ofLp j) '' U) ≤
        sSup ((fun u ↦ (f x u).ofLp j) '' U) + 2 * ε / 3 := by
      refine csSup_le (hne x₀) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hvx : (f x v).ofLp j ≤ sSup ((fun u ↦ (f x u).ofLp j) '' U) :=
        le_csSup (h.bddAbove_coord_image hx j) ⟨v, hv, rfl⟩
      linarith [(abs_le.mp (hpt v hv)).1]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hub_eq : upperBoundMap U f = fun x ↦
      (PiLp.homeomorph 2 fun _ : Fin m ↦ ℝ).symm
        (fun j : Fin m ↦ sSup ((fun u ↦ (f x u).ofLp j) '' U) + 1) :=
    funext fun x ↦ (PiLp.homeomorph 2 fun _ : Fin m ↦ ℝ).injective
      (funext fun j ↦ by rw [Homeomorph.apply_symm_apply]; exact upperBoundMap_ofLp U f x j)
  rw [hub_eq]
  exact (PiLp.homeomorph 2 fun _ : Fin m ↦ ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr hcoord)

/-- Under `MainAssumption`, `F(x)` is nonempty for every `x ∈ Ω`. -/
theorem MainAssumption.epiSetMap_nonempty {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := h.uncertainty_nonempty
  have hmem_oo :=
    h.uncertaintyImage_subset_coneIoo hx (mem_uncertaintyImage_iff.mpr ⟨u₀, hu₀, rfl⟩)
  let v : EuclideanSpace ℝ (Fin m) := f x u₀ - lb
  have hv_int : v ∈ interior (C : Set (EuclideanSpace ℝ (Fin m))) :=
    (mem_coneIoo_iff.mp hmem_oo).1
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hvi₀ : 0 < v.ofLp i₀ := ProperCone.mem_interior_nonnegOrthant_iff.mp
    (interior_subset_interior_nonnegOrthant h.cone_subset_posOrthant_union_zero hv_int) i₀
  let T : ℝ := max 1 (((upperBoundMap U f x).ofLp i₀ - lb.ofLp i₀) / v.ofLp i₀)
  have hT_nonneg : 0 ≤ T := le_trans zero_le_one (le_max_left _ _)
  let y : EuclideanSpace ℝ (Fin m) := lb + T • v
  have hy_cl : y ∈ closure (uncertaintyImage f U x -
      (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := by
    rw [closure_compl_sub_nonnegOrthant_eq, Set.mem_compl_iff]
    rintro ⟨_, hu_img, k, hk, heq⟩
    obtain ⟨u, hu, rfl⟩ := mem_uncertaintyImage_iff.mp hu_img
    have hub := compStrictLt_iff.mp (h.toBasicSetup.compStrictLt_upperBoundMap hx hu) i₀
    have hk₀ : 0 < k.ofLp i₀ := ProperCone.mem_interior_nonnegOrthant_iff.mp hk i₀
    have heq₀ := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i₀) heq
    have hT_ge : ((upperBoundMap U f x).ofLp i₀ - lb.ofLp i₀) / v.ofLp i₀ ≤ T := le_max_right _ _
    have hy₀ : (upperBoundMap U f x).ofLp i₀ ≤ y.ofLp i₀ := by
      change (upperBoundMap U f x).ofLp i₀ ≤ lb.ofLp i₀ + T * v.ofLp i₀
      have hmul : ((upperBoundMap U f x).ofLp i₀ - lb.ofLp i₀) ≤ T * v.ofLp i₀ :=
        (div_le_iff₀ hvi₀).mp hT_ge
      linarith
    dsimp only at heq₀
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at heq₀
    linarith
  have hy_cone : y ∈ {lb} + (C : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [Set.singleton_add]
    exact ⟨T • v, Submodule.smul_mem C.toSubmodule (⟨T, hT_nonneg⟩ : ℝ≥0) (interior_subset hv_int),
      rfl⟩
  obtain ⟨yBar, hyBar, _, _, _⟩ := closure_compl_inter_add_cone_subset
    (h.toBasicSetup.uncertaintyImage_nonempty x) (h.toBasicSetup.uncertaintyImage_isCompact hx)
    h.cone_subset_posOrthant_union_zero (h.uncertaintyImage_subset_coneIoo hx) ⟨hy_cl, hy_cone⟩
  rw [epiSetMap_def]
  exact ⟨yBar, hyBar⟩

/-- Under `MainAssumption`, `F(x)` is compact for every `x ∈ ℝ^n`. -/
theorem MainAssumption.epiSetMap_isCompact {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x) := by
  rw [epiSetMap_def]
  exact (isCompact_coneIcc C.isClosed h.cone_subset_nonnegOrthant lb (upperBoundMap U f x)
    |>.inter_left isClosed_closure)

/-- Bundled nonemptiness and compactness of `F(x)` on `Ω`. -/
theorem MainAssumption.epiSetMap_nonempty_and_isCompact {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) :
    ∀ x ∈ Ω, (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x).Nonempty ∧
      IsCompact (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x) :=
  fun x hx ↦ ⟨h.epiSetMap_nonempty hx, h.epiSetMap_isCompact x⟩

/-- Under `MainAssumption`, if `f(Ω' × U)` is bounded in `ℝ^m`, then `F(Ω') = ⋃_{x ∈ Ω'} F(x)` is
bounded in `ℝ^m`. -/
theorem MainAssumption.epiSetMap_biUnion_isBounded {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded (Function.uncurry f '' (Ω' ×ˢ U))) :
    Bornology.IsBounded (⋃ x ∈ Ω', epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x) := by
  obtain ⟨M, hM⟩ := SetOptimization.euclid_isBounded_iff_exists_forall_abs_le.mp hbdd
  refine SetOptimization.euclid_isBounded_iff_exists_forall_abs_le.mpr
    ⟨∑ i : Fin m, max |lb.ofLp i| (|M| + 1), fun y hy j ↦ ?_⟩
  obtain ⟨x, hx', hyF⟩ := Set.mem_iUnion₂.mp hy
  rw [epiSetMap_def] at hyF
  obtain ⟨hlb_le, hy_ub⟩ := coneIcc_subset_Icc h.cone_subset_nonnegOrthant lb
    (upperBoundMap U f x) hyF.2
  have hub_le : (upperBoundMap U f x).ofLp j ≤ |M| + 1 := by
    rw [upperBoundMap_ofLp]
    have hsup : sSup ((fun u ↦ (f x u).ofLp j) '' U) ≤ |M| := by
      refine csSup_le (h.uncertainty_nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hfu := hM (f x u) ⟨(x, u), ⟨hx', hu⟩, rfl⟩ j
      exact (le_abs_self _).trans (hfu.trans (le_abs_self M))
    linarith
  have hlbj : lb.ofLp j ≤ y.ofLp j := hlb_le j
  have hyubj : y.ofLp j ≤ (upperBoundMap U f x).ofLp j := hy_ub j
  have habs_j : |y.ofLp j| ≤ max |lb.ofLp j| (|M| + 1) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -max |lb.ofLp j| (|M| + 1) ≤ -|lb.ofLp j| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le (lb.ofLp j)]
    · have : |M| + 1 ≤ max |lb.ofLp j| (|M| + 1) := le_max_right _ _
      linarith
  exact habs_j.trans (Finset.single_le_sum
    (fun i _ ↦ le_trans (abs_nonneg (lb.ofLp i)) (le_max_left |lb.ofLp i| (|M| + 1)))
    (Finset.mem_univ j))

/-- Algebraic semi-infinite representation `cl (F_U(x) - ℝ^m_+)ᶜ = {y | ∀ u ∈ U,
min_{j ∈ [m]} (f_j(x, u) - y_j) ≤ 0}` for any `x`. -/
theorem closure_compl_uncertaintyImage_sub_eq_setOf {X W : Type*} {m : ℕ} [NeZero m]
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m)) (x : X) :
    closure (uncertaintyImage f U x -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ =
      {y | ∀ u ∈ U, minCoordDiff (f x u) y ≤ 0} := by
  rw [closure_compl_sub_nonnegOrthant_eq]
  ext y
  simp only [Set.mem_compl_iff, Set.mem_sub, mem_uncertaintyImage_iff,
    ProperCone.mem_interior_nonnegOrthant_iff, Set.mem_ofPred_eq, minCoordDiff_le_zero_iff]
  constructor
  · intro hnot u hu
    by_contra! hlt
    exact hnot ⟨f x u, ⟨u, hu, rfl⟩, f x u - y, fun j ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith [hlt j], sub_sub_cancel (f x u) y⟩
  · rintro hall ⟨_, ⟨u, hu, rfl⟩, k, hk, heq⟩
    obtain ⟨j, hj⟩ := hall u hu
    have hkj := hk j
    have heqj := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j) heq
    dsimp only at heqj
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at heqj
    linarith

/-- Under `MainAssumption`, the restricted graph `{(x, y) ∈ Ω × ℝ^m | y ∈ F(x)}` is closed in
`ℝ^n × ℝ^m`. -/
theorem MainAssumption.epiSetMap_graph_isClosed {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) :
    IsClosed {xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      xy.1 ∈ Ω ∧ xy.2 ∈ epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) xy.1} := by
  refine IsSeqClosed.isClosed fun seq xy hseq hlim ↦ ?_
  have hx_mem : ∀ r : ℕ, (seq r).1 ∈ Ω := fun r ↦ (hseq r).1
  have hy_epi : ∀ r : ℕ, (seq r).2 ∈ closure (uncertaintyImage f U (seq r).1 -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩
      coneIcc (C : Set (EuclideanSpace ℝ (Fin m))) lb (upperBoundMap U f (seq r).1) := by
    intro r
    have hr := (hseq r).2
    rwa [epiSetMap_def] at hr
  have hxBar : xy.1 ∈ Ω :=
    h.omega_closed.mem_of_tendsto (continuous_fst.tendsto xy |>.comp hlim)
      (Eventually.of_forall hx_mem)
  have hy_cone : xy.2 - lb ∈ C := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        p.2 - lb := continuous_snd.sub continuous_const
    exact C.isClosed.mem_of_tendsto (hcont.tendsto xy |>.comp hlim)
      (Eventually.of_forall fun r ↦ (mem_coneIcc_iff.mp (hy_epi r).2).1)
  have hub_lim : Tendsto (fun r ↦ upperBoundMap U f (seq r).1) atTop
      (nhds (upperBoundMap U f xy.1)) := by
    have hx_nhdsWithin : Tendsto (fun r ↦ (seq r).1) atTop (nhdsWithin xy.1 Ω) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.tendsto xy |>.comp hlim,
        Eventually.of_forall hx_mem⟩
    exact (h.toBasicSetup.continuousOn_upperBoundMap xy.1 hxBar).tendsto.comp hx_nhdsWithin
  have hy_ub : xy.2 ≤ upperBoundMap U f xy.1 := fun j ↦ by
    change xy.2.ofLp j ≤ (upperBoundMap U f xy.1).ofLp j
    refine le_of_tendsto_of_tendsto
      (((PiLp.continuous_apply 2 _ j).comp continuous_snd).tendsto xy |>.comp hlim)
      ((PiLp.continuous_apply 2 _ j).tendsto _ |>.comp hub_lim)
      (Eventually.of_forall fun r ↦ (mem_coneIcc_iff.mp (hy_epi r).2).2 j)
  have hy_cl : xy.2 ∈ closure (uncertaintyImage f U xy.1 -
      (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := by
    rw [closure_compl_uncertaintyImage_sub_eq_setOf, Set.mem_ofPred_eq]
    intro u hu
    rw [minCoordDiff_le_zero_iff]
    by_contra! hlt
    have hpair_lim : Tendsto (fun r ↦ ((seq r).1, u)) atTop
        (nhdsWithin (xy.1, u) (Ω ×ˢ U)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_fst.tendsto xy |>.comp hlim).prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun r ↦ ⟨hx_mem r, hu⟩⟩
    have hf_lim : Tendsto (fun r ↦ f (seq r).1 u) atTop (nhds (f xy.1 u)) :=
      (h.f_continuousOn (xy.1, u) ⟨hxBar, hu⟩).tendsto.comp hpair_lim
    have hev : ∀ᶠ r in atTop, ∀ j : Fin m, (seq r).2.ofLp j < (f (seq r).1 u).ofLp j :=
      Filter.eventually_all.mpr fun j ↦
        Tendsto.eventually_lt
          (((PiLp.continuous_apply 2 _ j).comp continuous_snd).tendsto xy |>.comp hlim)
          ((PiLp.continuous_apply 2 _ j).tendsto _ |>.comp hf_lim)
          (hlt j)
    obtain ⟨r, hr_lt⟩ := hev.exists
    have hr_cl := (hy_epi r).1
    rw [closure_compl_uncertaintyImage_sub_eq_setOf, Set.mem_ofPred_eq] at hr_cl
    obtain ⟨j, hj_le⟩ := minCoordDiff_le_zero_iff.mp (hr_cl u hu)
    exact lt_irrefl _ (hj_le.trans_lt (hr_lt j))
  refine ⟨hxBar, ?_⟩
  rw [epiSetMap_def]
  exact ⟨hy_cl, mem_coneIcc_iff.mpr ⟨hy_cone, hy_ub⟩⟩

/-- Strict upper dominance `F_U(x) ≺^u F_U(x')` on `Ω` is equivalent to strict lower dominance
`F(x) ≺^l F(x')`. -/
theorem MainAssumption.euclidSetUpperLt_uncertaintyImage_iff_epiSetMap {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hx' : x' ∈ Ω) :
    SetOptimization.euclidSetUpperLt (uncertaintyImage f U x) (uncertaintyImage f U x') ↔
      SetOptimization.euclidSetLowerLt
        (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x)
        (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x') := by
  rw [epiSetMap_def, epiSetMap_def]
  exact euclidSetUpperLt_iff_euclidSetLowerLt_coneIcc
    (h.toBasicSetup.uncertaintyImage_nonempty x) (h.toBasicSetup.uncertaintyImage_isCompact hx)
    (h.toBasicSetup.uncertaintyImage_nonempty x') (h.toBasicSetup.uncertaintyImage_isCompact hx')
    h.cone_subset_posOrthant_union_zero
    (h.uncertaintyImage_subset_coneIoo hx) (h.uncertaintyImage_subset_coneIoo hx')

/-- Non-strict lower dominance `F(x) ⪯^l F(x')` on `Ω` implies non-strict upper dominance
`F_U(x) ⪯^u F_U(x')`. -/
theorem MainAssumption.euclidSetUpperLe_uncertaintyImage_of_epiSetMap {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hx' : x' ∈ Ω)
    (hle : SetOptimization.euclidSetLowerLe
      (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x)
      (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x')) :
    SetOptimization.euclidSetUpperLe (uncertaintyImage f U x) (uncertaintyImage f U x') := by
  by_contra hnot
  rw [SetOptimization.euclidSetUpperLe_iff_subset_sub, Set.not_subset] at hnot
  obtain ⟨y, hy_x, hy_not_x'⟩ := hnot
  have hB_ne := h.toBasicSetup.uncertaintyImage_nonempty x'
  have hB_comp := h.toBasicSetup.uncertaintyImage_isCompact hx'
  have hpsi_pos : 0 < psiSet (uncertaintyImage f U x') y := by
    rw [sub_nonnegOrthant_eq_psiSet_nonpos hB_ne hB_comp, Set.mem_ofPred_eq, not_le] at hy_not_x'
    exact hy_not_x'
  have hy_intC : y - lb ∈ interior (C : Set (EuclideanSpace ℝ (Fin m))) :=
    (mem_coneIoo_iff.mp (h.uncertaintyImage_subset_coneIoo hx hy_x)).1
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_intC)
  let t : ℝ := min (psiSet (uncertaintyImage f U x') y / 2) (r / (2 * (‖onesVec m‖ + 1)))
  have ht_pos : 0 < t := lt_min (by linarith) (by have := norm_nonneg (onesVec m); positivity)
  let w : EuclideanSpace ℝ (Fin m) := y - t • onesVec m
  have hw_cl : w ∈ closure (uncertaintyImage f U x' -
      (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := by
    rw [closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg hB_ne hB_comp, Set.mem_ofPred_eq]
    have hshift : psiSet (uncertaintyImage f U x') w =
        psiSet (uncertaintyImage f U x') y - t := by
      have := psiSet_add_smul_onesVec hB_ne hB_comp y (-t)
      simpa [w, sub_eq_add_neg, neg_smul] using this
    rw [hshift]
    linarith [min_le_left (psiSet (uncertaintyImage f U x') y / 2) (r / (2 * (‖onesVec m‖ + 1)))]
  have hw_cone : w ∈ {lb} + (C : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [Set.singleton_add]
    refine ⟨w - lb, hball ?_, add_sub_cancel lb w⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (w - lb) - (y - lb) = -(t • onesVec m) := by dsimp [w]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hle_r : t ≤ r / (2 * (‖onesVec m‖ + 1)) := min_le_right _ _
    have hden : 2 * (‖onesVec m‖ + 1) ≠ 0 := by have := norm_nonneg (onesVec m); positivity
    calc t * ‖onesVec m‖ ≤ (r / (2 * (‖onesVec m‖ + 1))) * (‖onesVec m‖ + 1) := by
          nlinarith [norm_nonneg (onesVec m)]
      _ = r / 2 := by field_simp [hden]
      _ < r := by linarith
  obtain ⟨y', hy'_F, k, hk, hy'_eq⟩ := closure_compl_inter_add_cone_subset hB_ne hB_comp
    h.cone_subset_posOrthant_union_zero (h.uncertaintyImage_subset_coneIoo hx') ⟨hw_cl, hw_cone⟩
  rw [← epiSetMap_def] at hy'_F
  obtain ⟨z, hz_F, hzy'⟩ := SetOptimization.euclidSetLowerLe_iff.mp hle y' hy'_F
  rw [epiSetMap_def] at hz_F
  have hz_not : z ∉ uncertaintyImage f U x -
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) := by
    have hz_cl := hz_F.1
    rwa [closure_compl_sub_nonnegOrthant_eq] at hz_cl
  refine hz_not ⟨y, hy_x, y - z, ?_, sub_sub_cancel y z⟩
  rw [ProperCone.mem_interior_nonnegOrthant_iff]
  intro j
  have hzy'j : z.ofLp j ≤ y'.ofLp j := hzy' j
  have hkj : 0 ≤ k.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk j
  have heqj := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp j) hy'_eq
  dsimp only [w] at heqj
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, onesVec_ofLp, smul_eq_mul, mul_one] at heqj
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  linarith

/-! ### Solution-set equivalence between `(UP)`, `(SP)`, `(VP_p)`, and `(MP_p)` -/

/-- Under `MainAssumption`, the robust weakly efficient solution set `wargmin(UP)` coincides with
the `l`-weakly efficient solution set `wargmin^l(SP)` associated with `F`. -/
theorem robustWargmin_eq_euclidWargminLower_epiSetMap {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) :
    robustWargmin Ω U f =
      SetOptimization.euclidWargminLower Ω
        (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m)))) := by
  ext xBar
  simp only [mem_robustWargmin_iff, isRobustWeaklyEfficient_iff,
    SetOptimization.mem_euclidWargminLower_iff, SetOptimization.isEuclidSetLowerWeaklyEfficient_iff]
  exact and_congr_right fun hxBar ↦ forall₂_congr fun x hx ↦
    not_congr (h.euclidSetUpperLt_uncertaintyImage_iff_epiSetMap hx hxBar)

/-- Under `BasicSetup`, for every `x ∈ Ω`, `cl (F_U(x) - ℝ^m_+)ᶜ = {y | ∀ u ∈ U,
min_{j ∈ [m]} (f_j(x, u) - y_j) ≤ 0}` via `ψ_{F_U(x)}`. -/
theorem BasicSetup.closure_compl_uncertaintyImage_sub_eq {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    closure (uncertaintyImage f U x -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ =
      {y | ∀ u ∈ U, minCoordDiff (f x u) y ≤ 0} := by
  have hne := h.uncertaintyImage_nonempty x
  have hcomp := h.uncertaintyImage_isCompact hx
  rw [closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg hne hcomp]
  ext y
  obtain ⟨a₀, ha₀, heq₀, hle₀⟩ := exists_mem_psiSet_eq hne hcomp y
  simp only [Set.mem_ofPred_eq, minCoordDiff_le_zero_iff]
  constructor
  · intro hy u hu
    have hpsi : 0 ≤ psiVec (y - f x u) :=
      hy.trans (hle₀ (f x u) (mem_uncertaintyImage_iff.mpr ⟨u, hu, rfl⟩))
    by_contra! hlt
    have hneg : psiVec (y - f x u) < 0 := psiVec_lt_iff.mpr fun j ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith [hlt j]
    linarith
  · intro hall
    obtain ⟨u₀, hu₀, rfl⟩ := mem_uncertaintyImage_iff.mp ha₀
    obtain ⟨j, hj⟩ := hall u₀ hu₀
    have hj' : 0 ≤ (y - f x u₀).ofLp j := by
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith
    exact hj'.trans ((le_psiVec (y - f x u₀) j).trans_eq heq₀.symm)

private lemma exists_mem_epiSetMap_le_of_mpFeasible {n k m p : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {x : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin m)}
    (hfeas : (x, y) ∈ mpFeasibleSet Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p) :
    ∃ z : Fin p → EuclideanSpace ℝ (Fin m),
      (∀ i : Fin p, z i ∈ epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x) ∧
        ∀ i : Fin p, z i ≤ y i := by
  obtain ⟨hx, hy_min, hy_cone⟩ := mem_mpFeasibleSet_iff.mp hfeas
  have hex : ∀ i : Fin p,
      ∃ zi ∈ epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x, zi ≤ y i := by
    intro i
    have hyi_cl : y i ∈ closure (uncertaintyImage f U x -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := by
      rw [h.toBasicSetup.closure_compl_uncertaintyImage_sub_eq hx, Set.mem_ofPred_eq]
      exact hy_min i
    have hyi_add : y i ∈ {lb} + (C : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [Set.singleton_add]
      exact ⟨y i - lb, hy_cone i, add_sub_cancel lb (y i)⟩
    obtain ⟨zi, hzi, ki, hki, heq⟩ := closure_compl_inter_add_cone_subset
      (h.toBasicSetup.uncertaintyImage_nonempty x) (h.toBasicSetup.uncertaintyImage_isCompact hx)
      h.cone_subset_posOrthant_union_zero (h.uncertaintyImage_subset_coneIoo hx) ⟨hyi_cl, hyi_add⟩
    rw [← epiSetMap_def] at hzi
    refine ⟨zi, hzi, fun j ↦ ?_⟩
    have hkij : 0 ≤ ki.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hki j
    have heqj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) heq
    dsimp only at heqj
    simp only [WithLp.ofLp_add, Pi.add_apply] at heqj
    change zi.ofLp j ≤ (y i).ofLp j
    linarith
  choose z hz_mem hz_le using hex
  exact ⟨z, hz_mem, hz_le⟩

private lemma euclidVpFeasible_subset_mpFeasible {n k m p : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) :
    SetOptimization.euclidVpFeasibleSet Ω (epiSetMap U f lb C) p ⊆
      mpFeasibleSet Ω U f lb C p := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy⟩ := SetOptimization.mem_euclidVpFeasibleSet_iff.mp hxy
  have hy' : ∀ i : Fin p, y i ∈ closure (uncertaintyImage f U x -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩
      coneIcc C lb (upperBoundMap U f x) := by
    intro i
    have hi := hy i
    rwa [epiSetMap_def] at hi
  refine mem_mpFeasibleSet_iff.mpr ⟨hx, fun i u hu ↦ ?_, fun i ↦ (mem_coneIcc_iff.mp (hy' i).2).1⟩
  have hyi_cl := (hy' i).1
  rw [closure_compl_uncertaintyImage_sub_eq_setOf, Set.mem_ofPred_eq] at hyi_cl
  exact hyi_cl u hu

/-- Under `MainAssumption`, the unrestricted projection `mpEpsWargminProj` coincides with the
`F(x')`-restricted projection `{x' | ∃ y, (∀ i, y i ∈ F(x')) ∧ (x', y) ∈ ε-wargmin(MP_p)}`. -/
theorem mpEpsWargminProj_eq_setOf_mem_epiSetMap {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (ε : ℝ) (p : ℕ) :
    mpEpsWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) ε p =
      {x' | ∃ y : Fin p → EuclideanSpace ℝ (Fin m),
        (∀ i : Fin p, y i ∈ epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x') ∧
          (x', y) ∈ mpEpsWargmin Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) ε p} := by
  ext xBar
  simp only [mem_mpEpsWargminProj_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨yBar, hyBar⟩ ↦ ?_, fun ⟨yBar, _, hyBar⟩ ↦ ⟨yBar, hyBar⟩⟩
  rw [mem_mpEpsWargmin_iff, Multiobjective.isEpsWeaklyEfficient_iff] at hyBar
  obtain ⟨zBar, hzBar_mem, hzBar_le⟩ := exists_mem_epiSetMap_le_of_mpFeasible h hyBar.1
  have hxBar_Ω : xBar ∈ Ω := (mem_mpFeasibleSet_iff.mp hyBar.1).1
  refine ⟨zBar, hzBar_mem, ?_⟩
  rw [mem_mpEpsWargmin_iff, Multiobjective.isEpsWeaklyEfficient_iff]
  refine ⟨euclidVpFeasible_subset_mpFeasible Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m)))
      (SetOptimization.mem_euclidVpFeasibleSet_iff.mpr ⟨hxBar_Ω, hzBar_mem⟩),
    fun xy hxy hdom ↦ hyBar.2 xy hxy fun ij ↦ ?_⟩
  have hzij : (zBar ij.1).ofLp ij.2 ≤ (yBar ij.1).ofLp ij.2 := hzBar_le ij.1 ij.2
  have hdomij := hdom ij
  simp only [mpObj_apply] at hdomij ⊢
  linarith

/-- Under `MainAssumption`, the `ε`-weakly efficient decision-space projections of `(MP_p)` and
`(VP_p)` (associated with `F`) coincide: `ε-wargmin_x(MP_p) = ε-wargmin_x(VP_p)`. -/
theorem mpEpsWargminProj_eq_euclidVpEpsWargminProj {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (ε : ℝ) (p : ℕ) :
    mpEpsWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) ε p =
      SetOptimization.euclidVpEpsWargminProj Ω
        (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m)))) ε p := by
  ext xBar
  simp only [mem_mpEpsWargminProj_iff, SetOptimization.mem_euclidVpEpsWargminProj_iff,
    mem_mpEpsWargmin_iff, SetOptimization.mem_euclidVpEpsWargmin_iff,
    Multiobjective.isEpsWeaklyEfficient_iff]
  constructor
  · rintro ⟨yBar, hyBar_feas, hyBar_nd⟩
    obtain ⟨zBar, hzBar_mem, hzBar_le⟩ := exists_mem_epiSetMap_le_of_mpFeasible h hyBar_feas
    have hxBar_Ω : xBar ∈ Ω := (mem_mpFeasibleSet_iff.mp hyBar_feas).1
    refine ⟨zBar, SetOptimization.mem_euclidVpFeasibleSet_iff.mpr ⟨hxBar_Ω, hzBar_mem⟩,
      fun xy hxy hdom ↦ ?_⟩
    refine hyBar_nd xy
      (euclidVpFeasible_subset_mpFeasible Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) hxy)
      fun ij ↦ ?_
    have hzij : (zBar ij.1).ofLp ij.2 ≤ (yBar ij.1).ofLp ij.2 := hzBar_le ij.1 ij.2
    have hdomij := hdom ij
    simp only [SetOptimization.euclidVpObj_apply] at hdomij
    simp only [mpObj_apply]
    linarith
  · rintro ⟨yBar, hyBar_feas, hyBar_nd⟩
    refine ⟨yBar,
      euclidVpFeasible_subset_mpFeasible Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) hyBar_feas,
      fun ⟨x, y⟩ hxy hdom ↦ ?_⟩
    obtain ⟨z, hz_mem, hz_le⟩ := exists_mem_epiSetMap_le_of_mpFeasible h hxy
    have hx_Ω : x ∈ Ω := (mem_mpFeasibleSet_iff.mp hxy).1
    refine hyBar_nd (x, z)
      (SetOptimization.mem_euclidVpFeasibleSet_iff.mpr ⟨hx_Ω, hz_mem⟩) fun ij ↦ ?_
    have hzij : (z ij.1).ofLp ij.2 ≤ (y ij.1).ofLp ij.2 := hz_le ij.1 ij.2
    have hdomij := hdom ij
    simp only [mpObj_apply] at hdomij
    simp only [SetOptimization.euclidVpObj_apply]
    linarith

/-- Exact (`ε = 0`) projection equality `wargmin_x(MP_p) = wargmin_x(VP_p)` under
`MainAssumption`. -/
theorem mpWargminProj_eq_euclidVpWargminProj {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (p : ℕ) :
    mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p =
      SetOptimization.euclidVpWargminProj Ω
        (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m)))) p := by
  rw [mpWargminProj_def, SetOptimization.euclidVpWargminProj_def]
  exact mpEpsWargminProj_eq_euclidVpEpsWargminProj h 0 p

/-! ### Hierarchy, `ε`-approximation, and sufficient epigraphical vectorization -/

/-- Under `MainAssumption`, `ε-wargmin_x(MP_p)` is monotonically increasing in `p ≥ 1`. -/
theorem mpEpsWargminProj_mono {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {ε : ℝ} {p₁ p₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    mpEpsWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) ε p₁ ⊆
      mpEpsWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) ε p₂ := by
  simp only [mpEpsWargminProj_eq_euclidVpEpsWargminProj h]
  exact SetOptimization.euclidVpEpsWargminProj_mono hp₁ hp

/-- Monotonicity of `wargmin_x(MP_p)` in `p ≥ 1` under `MainAssumption`. -/
theorem mpWargminProj_mono {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p₁ ⊆
      mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p₂ := by
  rw [mpWargminProj_def, mpWargminProj_def]
  exact mpEpsWargminProj_mono h hp₁ hp

/-- Under `MainAssumption`, every `wargmin_x(MP_p)` is an inner approximation of `wargmin(UP)`. -/
theorem mpWargminProj_subset_robustWargmin {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (p : ℕ) :
    mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p ⊆ robustWargmin Ω U f := by
  rw [mpWargminProj_eq_euclidVpWargminProj h, robustWargmin_eq_euclidWargminLower_epiSetMap h]
  exact SetOptimization.euclidVpWargminProj_subset_euclidWargminLower Ω _ p

/-- Inner union inclusion `⋃_{p ≥ 1} wargmin_x(MP_p) ⊆ wargmin(UP)` under `MainAssumption`. -/
theorem iUnion_mpWargminProj_subset_robustWargmin {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) :
    (⋃ (p : ℕ) (_ : 1 ≤ p), mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p) ⊆
      robustWargmin Ω U f :=
  Set.iUnion₂_subset fun p _ ↦ mpWargminProj_subset_robustWargmin h p

/-- Asymptotic characterization `wargmin(UP) = ⋂_{ε > 0} ⋃_{p ≥ 1} ε-wargmin_x(MP_p)` under
`MainAssumption`. -/
theorem robustWargmin_eq_iInter_iUnion_mpEpsWargminProj {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) :
    robustWargmin Ω U f =
      ⋂ (ε : ℝ) (_ : 0 < ε), ⋃ (p : ℕ) (_ : 1 ≤ p),
        mpEpsWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) ε p := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  rw [robustWargmin_eq_euclidWargminLower_epiSetMap h,
    SetOptimization.euclidWargminLower_eq_iInter_iUnion_euclidVpEpsWargminProj
      h.epiSetMap_nonempty_and_isCompact]
  simp only [mpEpsWargminProj_eq_euclidVpEpsWargminProj h]

/-- Uniform `p` two-sided approximation `wargmin_x(MP_p) ⊆ wargmin(UP) ⊆ ε-wargmin_x(MP_p)` when
`f(wargmin(UP) × U)` is bounded. -/
theorem exists_mpWargminProj_subset_and_robustWargmin_subset_of_isBounded {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C)
    (hbdd : Bornology.IsBounded (Function.uncurry f '' (robustWargmin Ω U f ×ˢ U)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧
      mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p ⊆ robustWargmin Ω U f ∧
      robustWargmin Ω U f ⊆ mpEpsWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) ε p := by
  have hF_bdd : Bornology.IsBounded
      (⋃ x ∈ SetOptimization.euclidWargminLower Ω
          (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m)))),
        epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x) := by
    rw [← robustWargmin_eq_euclidWargminLower_epiSetMap h]
    exact h.epiSetMap_biUnion_isBounded hbdd
  obtain ⟨p, hp, hsub1, hsub2⟩ :=
    SetOptimization.exists_euclidVpWargminProj_subset_and_euclidWargminLower_subset_of_isBounded
      h.epiSetMap_nonempty_and_isCompact hF_bdd hε
  rw [← mpWargminProj_eq_euclidVpWargminProj h] at hsub1
  rw [← mpEpsWargminProj_eq_euclidVpEpsWargminProj h] at hsub2
  rw [← robustWargmin_eq_euclidWargminLower_epiSetMap h] at hsub1 hsub2
  exact ⟨p, hp, hsub1, hsub2⟩

/-- Sufficient epigraphical vectorization on compact `Ω`: for every `x ∈ Ω`, there exists `xBar`
in the closure of `⋃_{p ≥ 1} wargmin_x(MP_p)` (hence `xBar ∈ Ω`) such that `F_U(xBar) ⪯^u F_U(x)`.
-/
theorem exists_mem_closure_iUnion_mpWargminProj_euclidSetUpperLe {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hΩ_comp : IsCompact Ω) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure
        (⋃ (p : ℕ) (_ : 1 ≤ p), mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p),
      xBar ∈ Ω ∧
        SetOptimization.euclidSetUpperLe (uncertaintyImage f U xBar) (uncertaintyImage f U x) := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  have hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Ω ×ˢ U)) :=
    ((hΩ_comp.prod h.uncertainty_compact).image_of_continuousOn h.f_continuousOn).isBounded
  have hF_bdd : Bornology.IsBounded
      (⋃ x ∈ Ω, epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m))) x) :=
    h.epiSetMap_biUnion_isBounded hf_bdd
  intro x hx
  obtain ⟨xBar, hxBar_cl, hxBar_Ω, hlow⟩ :=
    SetOptimization.exists_mem_closure_iUnion_euclidVpWargminProj_euclidSetLowerLe
      hΩ_comp h.epiSetMap_nonempty_and_isCompact hF_bdd h.epiSetMap_graph_isClosed x hx
  have hunion_eq :
      (⋃ (p : ℕ) (_ : 1 ≤ p), SetOptimization.euclidVpWargminProj Ω
        (epiSetMap U f lb (C : Set (EuclideanSpace ℝ (Fin m)))) p) =
      ⋃ (p : ℕ) (_ : 1 ≤ p), mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) p := by
    simp only [mpWargminProj_eq_euclidVpWargminProj h]
  rw [hunion_eq] at hxBar_cl
  exact ⟨xBar, hxBar_cl, hxBar_Ω,
    h.euclidSetUpperLe_uncertaintyImage_of_epiSetMap hxBar_Ω hx hlow⟩

end Papers.arxiv_2212_14018
