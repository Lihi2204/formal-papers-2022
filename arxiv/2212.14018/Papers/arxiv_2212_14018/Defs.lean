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

public import PaperLib.Optimization.SetOptimization.Defs

/-!
# Problem Setup and Epigraphical Carriers for Set-Based Robust Multiobjective Optimization

Core definitions, standing assumptions, conic intervals, epigraphical set-valued mappings,
semi-infinite multiobjective reformulations, polyhedral cones `C^α`, and single-objective minmax
equivalences for Eichfelder and Quintana (`arXiv:2212.14018v1`).

## Main declarations

- **Ambient Euclidean conventions & multiobjective solution sets**:
  `Papers.arxiv_2212_14018.onesVec`, `Papers.arxiv_2212_14018.CompStrictLt`,
  `Papers.arxiv_2212_14018.euclidEpsWargmin`, `Papers.arxiv_2212_14018.euclidWargmin`,
  `Papers.arxiv_2212_14018.euclidEffArgmin`, `Papers.arxiv_2212_14018.euclidStrongArgmin`.
- **Uncertain multiobjective problem and robust weak efficiency**:
  `Papers.arxiv_2212_14018.BasicSetup`, `Papers.arxiv_2212_14018.uncertaintyImage`,
  `Papers.arxiv_2212_14018.IsRobustWeaklyEfficient`,
  `Papers.arxiv_2212_14018.robustWargmin`,
  `Papers.arxiv_2212_14018.scalarWorstCaseObj`,
  `Papers.arxiv_2212_14018.isRobustWeaklyEfficient_fin_one_iff`.
- **Conic intervals and ordering subcones**:
  `Papers.arxiv_2212_14018.coneIcc`, `Papers.arxiv_2212_14018.coneIoo`,
  `Papers.arxiv_2212_14018.interior_coneIcc`, `Papers.arxiv_2212_14018.isCompact_coneIcc`,
  `Papers.arxiv_2212_14018.exists_properCone_isRegular_iff`.
- **Proper lower boundedness, epigraphical mappings, and `(MP_p)`**:
  `Papers.arxiv_2212_14018.IsProperlyLowerBoundedWith`,
  `Papers.arxiv_2212_14018.IsProperlyLowerBounded`,
  `Papers.arxiv_2212_14018.IsLowerBounded`, `Papers.arxiv_2212_14018.IsBoundedOnProd`,
  `Papers.arxiv_2212_14018.MainAssumption`, `Papers.arxiv_2212_14018.upperBoundMap`,
  `Papers.arxiv_2212_14018.epiSetMap`, `Papers.arxiv_2212_14018.minCoordDiff`,
  `Papers.arxiv_2212_14018.mpFeasibleSet`, `Papers.arxiv_2212_14018.mpObj`,
  `Papers.arxiv_2212_14018.mpEpsWargmin`, `Papers.arxiv_2212_14018.mpEpsWargminProj`,
  `Papers.arxiv_2212_14018.mpWargminProj`, `Papers.arxiv_2212_14018.SatisfiesWFDVP`.
- **Polyhedral cones `C^α` and matrices `M^α`**:
  `Papers.arxiv_2212_14018.coneMatrix`, `Papers.arxiv_2212_14018.polyhedralConeSet`,
  `Papers.arxiv_2212_14018.polyhedralCone`.

## Source correspondence

Read against `epi-reformulation_RMOP.tex` (`arXiv:2212.14018v1`):
- Section 2.1 (, Definition 2.1 at lines 337–343): `onesVec`, `CompStrictLt`,
  `euclidEpsWargmin`, `euclidWargmin`, `euclidEffArgmin`, `euclidStrongArgmin`.
- Section 2.2 (Definition 2.2 , Definition 2.3
  ): canonical re-use of `SetOptimization.euclidSetLowerLt`,
  `SetOptimization.euclidSetLowerLe`, `SetOptimization.euclidSetUpperLt`,
  `SetOptimization.euclidSetUpperLe`, `SetOptimization.euclidWargminLower`,
  `SetOptimization.euclidWargminUpper`, `SetOptimization.euclidParetoMinimalSet`.
- Assumption A (, lines 432–434) and `\eqref{eq:F_U}` (line 446):
  `BasicSetup`, `uncertaintyImage`.
- Definition 2.6 (, lines 456–467): `IsRobustWeaklyEfficient`,
  `robustWargmin`, `isRobustWeaklyEfficient_iff_not_exists_subset_sub_interior`.
- Remark 2.7 (, lines 471–479): `scalarWorstCaseObj`,
  `isRobustWeaklyEfficient_fin_one_iff`.
- Section 3 conic intervals and cone regularity (lines 561–568): `coneIcc`, `coneIoo`,
  `coneIcc_subset_Icc`, `coneIoo_subset_compStrictLt`, `interior_coneIcc`, `isCompact_coneIcc`,
  `exists_properCone_isRegular_iff`.
- Definition 4.1 (, lines 723–725) and Remark 4.2 bounds
  (lines 727–730): `IsProperlyLowerBoundedWith`, `IsProperlyLowerBounded`, `IsLowerBounded`,
  `IsBoundedOnProd`.
- Assumption B (, lines 741–743), `\eqref{eq:ub def}` (line 747),
  `\eqref{eq:Fhood}` (line 750), Remark 4.3 (lines 753–755), `\eqref{eq:F_UsubsetyU}` (line 760),
  and `\eqref{mp}` (lines 763–773): `MainAssumption`, `upperBoundMap`, `epiSetMap`,
  `MainAssumption.uncertaintyImage_subset_coneIoo`, `minCoordDiff`, `mpFeasibleSet`, `mpObj`,
  `mpEpsWargmin`, `mpEpsWargminProj`, `mpWargminProj`.
- Definition 4.11 (`(wFDVP)`, lines 952–955) and `\eqref{eq:C^alpha}` (lines 960–970):
  `SatisfiesWFDVP`, `coneMatrix`, `polyhedralConeSet`, `polyhedralCone`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_14018

open Set
open scoped Pointwise NNReal

/-! ### Ambient Euclidean vectors, componentwise strict order, and multiobjective sets -/

/-- The all-ones vector `e = (1, …, 1)` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun _ : Fin m ↦ (1 : ℝ)

theorem onesVec_def (m : ℕ) :
    onesVec m = WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem onesVec_ofLp (m : ℕ) (j : Fin m) : (onesVec m).ofLp j = 1 := by rfl

/-- Componentwise strict vector inequality `y < z` (`∀ j, y_j < z_j`) in `EuclideanSpace ℝ (Fin m)`.
-/
def CompStrictLt {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j : Fin m, y.ofLp j < z.ofLp j

theorem compStrictLt_def {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    CompStrictLt y z = ∀ j : Fin m, y.ofLp j < z.ofLp j := by rfl

@[simp, grind =]
theorem compStrictLt_iff {m : ℕ} {y z : EuclideanSpace ℝ (Fin m)} :
    CompStrictLt y z ↔ ∀ j : Fin m, y.ofLp j < z.ofLp j := by rfl

theorem compStrictLt_iff_stronglyDominates {m : ℕ} {y z : EuclideanSpace ℝ (Fin m)} :
    CompStrictLt y z ↔ Multiobjective.StronglyDominates y.ofLp z.ofLp := by rfl

theorem compStrictLt_iff_sub_mem_interior_nonnegOrthant {m : ℕ} {y z : EuclideanSpace ℝ (Fin m)} :
    CompStrictLt y z ↔
      z - y ∈ interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) := by
  simp only [compStrictLt_iff, ProperCone.mem_interior_nonnegOrthant_iff, WithLp.ofLp_sub,
    Pi.sub_apply, sub_pos]

theorem CompStrictLt.le {m : ℕ} {y z : EuclideanSpace ℝ (Fin m)} (h : CompStrictLt y z) :
    y ≤ z := fun j ↦ (h j).le

theorem CompStrictLt.trans {m : ℕ} {x y z : EuclideanSpace ℝ (Fin m)}
    (hxy : CompStrictLt x y) (hyz : CompStrictLt y z) : CompStrictLt x z :=
  fun j ↦ (hxy j).trans (hyz j)

theorem CompStrictLt.trans_le {m : ℕ} {x y z : EuclideanSpace ℝ (Fin m)}
    (hxy : CompStrictLt x y) (hyz : y ≤ z) : CompStrictLt x z :=
  fun j ↦ lt_of_lt_of_le (hxy j) (hyz j)

theorem CompStrictLt.le_trans {m : ℕ} {x y z : EuclideanSpace ℝ (Fin m)}
    (hxy : x ≤ y) (hyz : CompStrictLt y z) : CompStrictLt x z :=
  fun j ↦ lt_of_le_of_lt (hxy j) (hyz j)

theorem CompStrictLt.irrefl {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) :
    ¬ CompStrictLt y y := fun h ↦ lt_irrefl _ (h ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)

/-- Kutateladze `ε`-weakly efficient solution set `ε-wargmin(MP)` for `g : X → ℝ^m` on `Ω`. -/
def euclidEpsWargmin {X : Type*} {m : ℕ} (ε : ℝ) (Ω : Set X)
    (g : X → EuclideanSpace ℝ (Fin m)) : Set X :=
  {xBar | Multiobjective.IsEpsWeaklyEfficient ε Ω (fun x ↦ (g x).ofLp) xBar}

theorem euclidEpsWargmin_def {X : Type*} {m : ℕ} (ε : ℝ) (Ω : Set X)
    (g : X → EuclideanSpace ℝ (Fin m)) :
    euclidEpsWargmin ε Ω g =
      {xBar | Multiobjective.IsEpsWeaklyEfficient ε Ω (fun x ↦ (g x).ofLp) xBar} := by rfl

@[simp, grind =]
theorem mem_euclidEpsWargmin_iff {X : Type*} {m : ℕ} {ε : ℝ} {Ω : Set X}
    {g : X → EuclideanSpace ℝ (Fin m)} {xBar : X} :
    xBar ∈ euclidEpsWargmin ε Ω g ↔
      xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ CompStrictLt (g x) (g xBar - ε • onesVec m) := by
  simp only [euclidEpsWargmin, Set.mem_ofPred_eq, Multiobjective.isEpsWeaklyEfficient_iff,
    Multiobjective.stronglyDominates_iff, compStrictLt_iff, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, onesVec_ofLp, smul_eq_mul, mul_one]

/-- Weakly efficient solution set `wargmin(MP)` for `g : X → ℝ^m` on `Ω`. -/
def euclidWargmin {X : Type*} {m : ℕ} (Ω : Set X) (g : X → EuclideanSpace ℝ (Fin m)) : Set X :=
  {xBar | Multiobjective.IsWeaklyEfficient Ω (fun x ↦ (g x).ofLp) xBar}

theorem euclidWargmin_def {X : Type*} {m : ℕ} (Ω : Set X) (g : X → EuclideanSpace ℝ (Fin m)) :
    euclidWargmin Ω g =
      {xBar | Multiobjective.IsWeaklyEfficient Ω (fun x ↦ (g x).ofLp) xBar} := by rfl

@[simp, grind =]
theorem mem_euclidWargmin_iff {X : Type*} {m : ℕ} {Ω : Set X}
    {g : X → EuclideanSpace ℝ (Fin m)} {xBar : X} :
    xBar ∈ euclidWargmin Ω g ↔ xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ CompStrictLt (g x) (g xBar) := by rfl

@[simp]
theorem euclidEpsWargmin_zero {X : Type*} {m : ℕ} (Ω : Set X)
    (g : X → EuclideanSpace ℝ (Fin m)) : euclidEpsWargmin 0 Ω g = euclidWargmin Ω g := by
  ext xBar; simp [euclidEpsWargmin, euclidWargmin]

/-- Pareto-efficient solution set for `g : X → ℝ^m` on `Ω`. -/
def euclidEffArgmin {X : Type*} {m : ℕ} (Ω : Set X) (g : X → EuclideanSpace ℝ (Fin m)) : Set X :=
  {xBar | Multiobjective.IsEfficient Ω (fun x ↦ (g x).ofLp) xBar}

theorem euclidEffArgmin_def {X : Type*} {m : ℕ} (Ω : Set X) (g : X → EuclideanSpace ℝ (Fin m)) :
    euclidEffArgmin Ω g =
      {xBar | Multiobjective.IsEfficient Ω (fun x ↦ (g x).ofLp) xBar} := by rfl

@[simp, grind =]
theorem mem_euclidEffArgmin_iff {X : Type*} {m : ℕ} {Ω : Set X}
    {g : X → EuclideanSpace ℝ (Fin m)} {xBar : X} :
    xBar ∈ euclidEffArgmin Ω g ↔ xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ (g x ≤ g xBar ∧ g x ≠ g xBar) := by
  simp only [euclidEffArgmin, Set.mem_ofPred_eq, Multiobjective.isEfficient_iff, lt_iff_le_and_ne,
    ne_eq]
  exact and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ not_congr <| and_congr Iff.rfl <|
    not_congr (WithLp.equiv 2 (Fin m → ℝ)).injective.eq_iff

/-- Strongly efficient solution set `sargmin(MP)` for `g : X → ℝ^m` on `Ω`. -/
def euclidStrongArgmin {X : Type*} {m : ℕ} (Ω : Set X) (g : X → EuclideanSpace ℝ (Fin m)) :
    Set X :=
  {xBar | Multiobjective.IsStronglyEfficient Ω (fun x ↦ (g x).ofLp) xBar}

theorem euclidStrongArgmin_def {X : Type*} {m : ℕ} (Ω : Set X)
    (g : X → EuclideanSpace ℝ (Fin m)) :
    euclidStrongArgmin Ω g =
      {xBar | Multiobjective.IsStronglyEfficient Ω (fun x ↦ (g x).ofLp) xBar} := by rfl

@[simp, grind =]
theorem mem_euclidStrongArgmin_iff {X : Type*} {m : ℕ} {Ω : Set X}
    {g : X → EuclideanSpace ℝ (Fin m)} {xBar : X} :
    xBar ∈ euclidStrongArgmin Ω g ↔ xBar ∈ Ω ∧ ∀ x ∈ Ω, g xBar ≤ g x := by rfl

/-! ### Uncertain multiobjective problem setup and single-objective worst-case equivalence -/

/-- Standing setup for the uncertain multiobjective problem: `Ω ⊆ ℝ^n` and `U ⊆ ℝ^k` are nonempty
and closed with `U` compact, and `f : Ω × U → ℝ^m` is continuous on `Ω × U`. -/
structure BasicSetup {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    Prop where
  /-- Feasibility set `Ω` is nonempty. -/
  omega_nonempty : Ω.Nonempty
  /-- Feasibility set `Ω` is closed in `ℝ^n`. -/
  omega_closed : IsClosed Ω
  /-- Uncertainty set `U` is nonempty. -/
  uncertainty_nonempty : U.Nonempty
  /-- Uncertainty set `U` is compact in `ℝ^k`. -/
  uncertainty_compact : IsCompact U
  /-- Objective function `f` is continuous on `Ω × U`. -/
  f_continuousOn : ContinuousOn (Function.uncurry f) (Ω ×ˢ U)

/-- Under `BasicSetup`, the compact uncertainty set `U` is closed. -/
theorem BasicSetup.uncertainty_closed {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) : IsClosed U := h.uncertainty_compact.isClosed

/-- Scenario cost-set mapping `F_U(x) := {f(x, u) | u ∈ U}`. -/
def uncertaintyImage {X W Y : Type*} (f : X → W → Y) (U : Set W) (x : X) : Set Y :=
  f x '' U

theorem uncertaintyImage_def {X W Y : Type*} (f : X → W → Y) (U : Set W) (x : X) :
    uncertaintyImage f U x = f x '' U := by rfl

@[simp, grind =]
theorem mem_uncertaintyImage_iff {X W Y : Type*} {f : X → W → Y} {U : Set W} {x : X} {y : Y} :
    y ∈ uncertaintyImage f U x ↔ ∃ u ∈ U, f x u = y := by rfl

theorem BasicSetup.continuousOn_uncertainty {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ContinuousOn (f x) U :=
  h.f_continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hu ↦ ⟨hx, hu⟩

/-- Under `BasicSetup`, `F_U(x)` is nonempty for every `x`. -/
theorem BasicSetup.uncertaintyImage_nonempty {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) (x : EuclideanSpace ℝ (Fin n)) :
    (uncertaintyImage f U x).Nonempty := h.uncertainty_nonempty.image (f x)

/-- Under `BasicSetup`, `F_U(x)` is compact for every `x ∈ Ω`. -/
theorem BasicSetup.uncertaintyImage_isCompact {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsCompact (uncertaintyImage f U x) :=
  h.uncertainty_compact.image_of_continuousOn (h.continuousOn_uncertainty hx)

/-- `xBar` is a robust weakly efficient solution of `(UP)` if it is a `u`-weakly efficient solution
of the robust counterpart `min_{x ∈ Ω} F_U(x)`. -/
def IsRobustWeaklyEfficient {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  SetOptimization.IsEuclidSetUpperWeaklyEfficient Ω (uncertaintyImage f U) xBar

theorem isRobustWeaklyEfficient_def {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    IsRobustWeaklyEfficient Ω U f xBar =
      SetOptimization.IsEuclidSetUpperWeaklyEfficient Ω (uncertaintyImage f U) xBar := by rfl

@[simp, grind =]
theorem isRobustWeaklyEfficient_iff {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    IsRobustWeaklyEfficient Ω U f xBar ↔
      xBar ∈ Ω ∧ ∀ x ∈ Ω,
        ¬ SetOptimization.euclidSetUpperLt (uncertaintyImage f U x) (uncertaintyImage f U xBar) :=
  by rfl

/-- Minkowski-difference characterization of robust weak efficiency: no `x ∈ Ω` satisfies
`F_U(x) ⊆ F_U(xBar) - int ℝ^m_+`. -/
theorem isRobustWeaklyEfficient_iff_not_exists_subset_sub_interior {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    IsRobustWeaklyEfficient Ω U f xBar ↔
      xBar ∈ Ω ∧ ¬ ∃ x ∈ Ω,
        uncertaintyImage f U x ⊆
          uncertaintyImage f U xBar -
            interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) := by
  simp only [isRobustWeaklyEfficient_iff, SetOptimization.euclidSetUpperLt_iff_subset_sub_interior,
    not_exists, not_and]

/-- Set `wargmin(UP)` of all robust weakly efficient solutions of `(UP)`. -/
def robustWargmin {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  SetOptimization.euclidWargminUpper Ω (uncertaintyImage f U)

theorem robustWargmin_def {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    robustWargmin Ω U f = SetOptimization.euclidWargminUpper Ω (uncertaintyImage f U) := by rfl

@[simp, grind =]
theorem mem_robustWargmin_iff {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    xBar ∈ robustWargmin Ω U f ↔ IsRobustWeaklyEfficient Ω U f xBar := by rfl

theorem robustWargmin_subset {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    robustWargmin Ω U f ⊆ Ω := fun _ hx ↦ hx.1

/-- Worst-case scalar objective `x ↦ sup_{u ∈ U} f_0(x, u)` in the single-objective case `m = 1`. -/
noncomputable def scalarWorstCaseObj {X W : Type*}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin 1)) (x : X) : ℝ :=
  sSup ((fun u ↦ (f x u).ofLp 0) '' U)

theorem scalarWorstCaseObj_def {X W : Type*}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin 1)) (x : X) :
    scalarWorstCaseObj U f x = sSup ((fun u ↦ (f x u).ofLp 0) '' U) := by rfl

/-- In the single-objective case `m = 1`, `xBar` is a robust weakly efficient solution of `(UP)` if
and only if `xBar ∈ Ω` minimizes `x ↦ sup_{u ∈ U} f(x, u)` on `Ω`. -/
theorem isRobustWeaklyEfficient_fin_one_iff {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    (h : BasicSetup Ω U f) {xBar : EuclideanSpace ℝ (Fin n)} :
    IsRobustWeaklyEfficient Ω U f xBar ↔
      xBar ∈ Ω ∧ IsMinOn (scalarWorstCaseObj U f) Ω xBar := by
  have hatt : ∀ x ∈ Ω, ∃ uMax ∈ U, (f x uMax).ofLp 0 = scalarWorstCaseObj U f x ∧
      ∀ u ∈ U, (f x u).ofLp 0 ≤ scalarWorstCaseObj U f x := by
    intro x hx
    have hcont : ContinuousOn (fun u ↦ (f x u).ofLp 0) U :=
      (PiLp.continuous_apply 2 _ (0 : Fin 1)).continuousOn.comp
        (h.continuousOn_uncertainty hx) (mapsTo_univ _ _)
    have hK : IsCompact ((fun u ↦ (f x u).ofLp 0) '' U) :=
      h.uncertainty_compact.image_of_continuousOn hcont
    have hne : ((fun u ↦ (f x u).ofLp 0) '' U).Nonempty := h.uncertainty_nonempty.image _
    obtain ⟨uMax, huMax, heq⟩ := hK.sSup_mem hne
    exact ⟨uMax, huMax, heq, fun u hu ↦ le_csSup hK.bddAbove ⟨u, hu, rfl⟩⟩
  rw [isRobustWeaklyEfficient_iff, isMinOn_iff]
  refine and_congr_right fun hxBar ↦ ?_
  obtain ⟨uBar, huBar, hEqBar, hLeBar⟩ := hatt xBar hxBar
  refine forall₂_congr fun x hx ↦ ?_
  obtain ⟨uX, huX, hEqX, hLeX⟩ := hatt x hx
  simp only [SetOptimization.euclidSetUpperLt_iff, Multiobjective.stronglyDominates_iff,
    Fin.forall_fin_one, mem_uncertaintyImage_iff]
  constructor
  · intro hnot
    by_contra hlt
    push Not at hlt
    refine hnot fun a ⟨u, hu, ha⟩ ↦ ⟨f xBar uBar, ⟨uBar, huBar, rfl⟩, ?_⟩
    rw [← ha]; exact (hLeX u hu).trans_lt (hEqBar.symm ▸ hlt)
  · intro hle hall
    obtain ⟨b, ⟨u', hu', rfl⟩, hlt⟩ := hall (f x uX) ⟨uX, huX, rfl⟩
    exact absurd ((hEqX ▸ hlt).trans_le (hLeBar u' hu')) (not_lt_of_ge hle)

/-! ### Conic intervals `[y¹, y²]_C`, `(y¹, y²)_C`, and regular cone characterization -/

/-- Closed conic interval `[y¹, y²]_C := ({y¹} + C) ∩ ({y²} - ℝ^m_+)`. -/
def coneIcc {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  ({y₁} + C) ∩ ({y₂} - (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))

theorem coneIcc_def {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    coneIcc C y₁ y₂ =
      ({y₁} + C) ∩ ({y₂} - (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))) :=
  by rfl

@[simp, grind =]
theorem mem_coneIcc_iff {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    {y₁ y₂ y : EuclideanSpace ℝ (Fin m)} :
    y ∈ coneIcc C y₁ y₂ ↔ y - y₁ ∈ C ∧ y ≤ y₂ := by
  simp only [coneIcc, Set.mem_inter_iff, Set.singleton_add, Set.singleton_sub, Set.mem_image,
    SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, ⟨k, hk, heq⟩⟩
    refine ⟨by simpa using hc, fun j ↦ ?_⟩
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j) heq
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply] at hj
    change (y₁ + c).ofLp j ≤ y₂.ofLp j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    linarith [hk j]
  · rintro ⟨hyc, hyle⟩
    refine ⟨⟨y - y₁, hyc, add_sub_cancel y₁ y⟩, ⟨y₂ - y, fun j ↦ ?_, sub_sub_cancel y₂ y⟩⟩
    have hylej : y.ofLp j ≤ y₂.ofLp j := hyle j
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    linarith

/-- Open conic interval `(y¹, y²)_C := ({y¹} + int C) ∩ ({y²} - int ℝ^m_+)`. -/
def coneIoo {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  ({y₁} + interior C) ∩
    ({y₂} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))

theorem coneIoo_def {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    coneIoo C y₁ y₂ =
      ({y₁} + interior C) ∩
        ({y₂} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))) :=
  by rfl

@[simp, grind =]
theorem mem_coneIoo_iff {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    {y₁ y₂ y : EuclideanSpace ℝ (Fin m)} :
    y ∈ coneIoo C y₁ y₂ ↔ y - y₁ ∈ interior C ∧ CompStrictLt y y₂ := by
  simp only [coneIoo, Set.mem_inter_iff, Set.singleton_add, Set.singleton_sub, Set.mem_image,
    ProperCone.mem_interior_nonnegOrthant_iff, compStrictLt_iff]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, ⟨k, hk, heq⟩⟩
    refine ⟨by simpa using hc, fun j ↦ ?_⟩
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j) heq
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply] at hj
    simp only [WithLp.ofLp_add, Pi.add_apply]
    linarith [hk j]
  · rintro ⟨hyc, hylt⟩
    refine ⟨⟨y - y₁, hyc, add_sub_cancel y₁ y⟩, ⟨y₂ - y, fun j ↦ ?_, sub_sub_cancel y₂ y⟩⟩
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    linarith [hylt j]

theorem coneIoo_subset_coneIcc {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : coneIoo C y₁ y₂ ⊆ coneIcc C y₁ y₂ :=
  fun _ hy ↦ mem_coneIcc_iff.mpr ⟨interior_subset (mem_coneIoo_iff.mp hy).1,
    (mem_coneIoo_iff.mp hy).2.le⟩

/-- The topological interior of `[y¹, y²]_C` coincides with `(y¹, y²)_C`. -/
theorem interior_coneIcc {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : interior (coneIcc C y₁ y₂) = coneIoo C y₁ y₂ := by
  have hsub_eq : ∀ S : Set (EuclideanSpace ℝ (Fin m)),
      ({y₂} - S : Set (EuclideanSpace ℝ (Fin m))) = (Homeomorph.subLeft y₂) '' S := by
    intro S; ext z; simp [Set.singleton_sub]
  have hadd_eq : ∀ S : Set (EuclideanSpace ℝ (Fin m)),
      ({y₁} + S : Set (EuclideanSpace ℝ (Fin m))) = (Homeomorph.addLeft y₁) '' S := by
    intro S; ext z; simp [Set.singleton_add]
  rw [coneIcc, interior_inter, hadd_eq, hsub_eq, ← Homeomorph.image_interior,
    ← Homeomorph.image_interior, ← hadd_eq, ← hsub_eq, ← coneIoo]

/-- If `C ⊆ (int ℝ^m_+) ∪ {0}`, then `int C ⊆ int ℝ^m_+` when `m ≥ 1`. -/
theorem interior_subset_interior_nonnegOrthant {m : ℕ} [NeZero m]
    {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC : C ⊆ interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0}) :
    interior C ⊆ interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) := by
  intro v hv
  rcases hC (interior_subset hv) with hv_pos | rfl
  · exact hv_pos
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
    let δ : ℝ := r / (2 * (‖onesVec m‖ + 1))
    have hδ_pos : 0 < δ := by
      have : 0 ≤ ‖onesVec m‖ := norm_nonneg _
      positivity
    let w : EuclideanSpace ℝ (Fin m) := -(δ • onesVec m)
    have hw_ball : w ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [w]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hden : 2 * (‖onesVec m‖ + 1) ≠ 0 := by have := norm_nonneg (onesVec m); positivity
      calc δ * ‖onesVec m‖ ≤ δ * (‖onesVec m‖ + 1) := by linarith
        _ = r / 2 := by dsimp [δ]; field_simp [hden]
        _ < r := by linarith
    have hmem := hC (hball hw_ball)
    let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    rcases hmem with hpos | hzero
    · have h0 := (ProperCone.mem_interior_nonnegOrthant_iff.mp hpos) i₀
      dsimp [w] at h0
      simp only [onesVec_ofLp, mul_one] at h0
      linarith
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i₀) hzero
      dsimp [w] at h0
      simp only [onesVec_ofLp, mul_one] at h0
      linarith

/-- If `C ⊆ ℝ^m_+`, then `[y¹, y²]_C ⊆ {y | y¹ ≤ y ∧ y ≤ y²}`. -/
theorem coneIcc_subset_Icc {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC : C ⊆ (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    coneIcc C y₁ y₂ ⊆ {y | y₁ ≤ y ∧ y ≤ y₂} := by
  intro y hy
  rw [mem_coneIcc_iff] at hy
  refine ⟨fun j ↦ ?_, hy.2⟩
  have hj := (ProperCone.mem_nonnegOrthant_iff.mp (hC hy.1)) j
  simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg] at hj
  exact hj

/-- If `C ⊆ (int ℝ^m_+) ∪ {0}` (`m ≥ 1`), then `(y¹, y²)_C ⊆ {y | y¹ < y < y²}` componentwise. -/
theorem coneIoo_subset_compStrictLt {m : ℕ} [NeZero m] {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC : C ⊆ interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0})
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    coneIoo C y₁ y₂ ⊆ {y | CompStrictLt y₁ y ∧ CompStrictLt y y₂} := by
  intro y hy
  rw [mem_coneIoo_iff] at hy
  refine ⟨fun j ↦ ?_, hy.2⟩
  have hj := (ProperCone.mem_interior_nonnegOrthant_iff.mp
    (interior_subset_interior_nonnegOrthant hC hy.1)) j
  simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_pos] at hj
  exact hj

/-- For closed `C ⊆ ℝ^m_+`, the conic interval `[y¹, y²]_C` is compact in `ℝ^m`. -/
theorem isCompact_coneIcc {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC_closed : IsClosed C)
    (hC_sub : C ⊆ (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    IsCompact (coneIcc C y₁ y₂) := by
  let box : Set (EuclideanSpace ℝ (Fin m)) := {y | y₁ ≤ y ∧ y ≤ y₂}
  have hbox_eq : box = (PiLp.homeomorph 2 fun _ : Fin m ↦ ℝ).symm ''
      (Set.univ.pi fun j : Fin m ↦ Set.Icc (y₁.ofLp j) (y₂.ofLp j)) := by
    ext y
    simp only [box, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨y.ofLp, fun j ↦ ⟨h1 j, h2 j⟩, rfl⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨fun j ↦ (hv j).1, fun j ↦ (hv j).2⟩
  have hbox_compact : IsCompact box := by
    rw [hbox_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.homeomorph 2 fun _ : Fin m ↦ ℝ).symm.continuous
  have hclosed : IsClosed (coneIcc C y₁ y₂) := by
    have heq : coneIcc C y₁ y₂ =
        ((fun y ↦ y - y₁) ⁻¹' C) ∩
          ((fun y ↦ y₂ - y) ⁻¹'
            (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))) := by
      ext y
      simp only [mem_coneIcc_iff, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
        ProperCone.mem_nonnegOrthant_iff, WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg]
      exact Iff.rfl
    rw [heq]
    exact (hC_closed.preimage (continuous_id.sub continuous_const)).inter
      ((ProperCone.nonnegOrthant (Fin m)).isClosed.preimage (continuous_const.sub continuous_id))
  exact hbox_compact.of_isClosed_subset hclosed (coneIcc_subset_Icc hC_sub y₁ y₂)

/-- Equivalence between a closed, convex, pointed (`S ∩ -S = {0}`), and solid (`int S ≠ ∅`) cone
`S ⊆ ℝ^m` and a `ProperCone` satisfying `IsRegular` (`IsSalient ∧ IsSolid`). -/
theorem exists_properCone_isRegular_iff {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))} :
    (IsClosed S ∧ Convex ℝ S ∧ (∀ (t : ℝ), 0 ≤ t → ∀ c ∈ S, t • c ∈ S) ∧
        S ∩ -S = {0} ∧ (interior S).Nonempty) ↔
      ∃ C : ProperCone ℝ (EuclideanSpace ℝ (Fin m)), (C : Set _) = S ∧ C.IsRegular := by
  constructor
  · rintro ⟨hcl, hconv, hsmul, hpt, hsol⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ S := by
      have : (0 : EuclideanSpace ℝ (Fin m)) ∈ S ∩ -S := hpt.symm ▸ Set.mem_singleton 0
      exact this.1
    let C : ProperCone ℝ (EuclideanSpace ℝ (Fin m)) :=
      { carrier := S
        add_mem' := fun {x y} hx hy ↦ by
          have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
            hconv hx hy (by norm_num) (by norm_num) (by norm_num)
          simpa [smul_add, smul_smul] using hsmul 2 (by norm_num) _ hmid
        zero_mem' := h0
        smul_mem' := fun c _ hx ↦ hsmul c c.2 _ hx
        isClosed' := hcl }
    refine ⟨C, rfl, ProperCone.isRegular_iff.mpr ⟨?_, ?_⟩⟩
    · exact ProperCone.isSalient_iff_inter_neg_eq_singleton.mpr hpt
    · exact ProperCone.isSolid_iff.mpr hsol
  · rintro ⟨C, rfl, hreg⟩
    rw [ProperCone.isRegular_iff] at hreg
    exact ⟨C.isClosed, C.convex,
      fun t ht c hc ↦ Submodule.smul_mem C.toSubmodule (⟨t, ht⟩ : ℝ≥0) hc,
      ProperCone.isSalient_iff_inter_neg_eq_singleton.mp hreg.1,
      ProperCone.isSolid_iff.mp hreg.2⟩

/-! ### Proper lower boundedness, epigraphical mappings, and `(MP_p)` -/

/-- `f` is properly lower bounded on `Ω × U` with respect to `lb ∈ ℝ^m` and `C` if `C` is pointed
and solid, `C ⊆ (int ℝ^m_+) ∪ {0}`, and `f(Ω × U) ⊆ {lb} + int C`. -/
def IsProperlyLowerBoundedWith {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) : Prop :=
  C.IsSalient ∧ C.IsSolid ∧
    (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0} ∧
    Function.uncurry f '' (Ω ×ˢ U) ⊆ {lb} + interior (C : Set (EuclideanSpace ℝ (Fin m)))

theorem isProperlyLowerBoundedWith_def {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) :
    IsProperlyLowerBoundedWith Ω U f lb C =
      (C.IsSalient ∧ C.IsSolid ∧
        (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
          interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0} ∧
        Function.uncurry f '' (Ω ×ˢ U) ⊆
          {lb} + interior (C : Set (EuclideanSpace ℝ (Fin m)))) := by rfl

@[simp, grind =]
theorem isProperlyLowerBoundedWith_iff {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} :
    IsProperlyLowerBoundedWith Ω U f lb C ↔
      C.IsSalient ∧ C.IsSolid ∧
        (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
          interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0} ∧
        Function.uncurry f '' (Ω ×ˢ U) ⊆
          {lb} + interior (C : Set (EuclideanSpace ℝ (Fin m))) := by rfl

/-- `f` is properly lower bounded on `Ω × U` if there exist `lb ∈ ℝ^m` and a regular cone
`C ⊆ (int ℝ^m_+) ∪ {0}` with `f(Ω × U) ⊆ {lb} + int C`. -/
def IsProperlyLowerBounded {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (lb : EuclideanSpace ℝ (Fin m)) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))),
    IsProperlyLowerBoundedWith Ω U f lb C

theorem isProperlyLowerBounded_def {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    IsProperlyLowerBounded Ω U f =
      ∃ (lb : EuclideanSpace ℝ (Fin m)) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))),
        IsProperlyLowerBoundedWith Ω U f lb C := by rfl

@[simp, grind =]
theorem isProperlyLowerBounded_iff {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsProperlyLowerBounded Ω U f ↔
      ∃ (lb : EuclideanSpace ℝ (Fin m)) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))),
        IsProperlyLowerBoundedWith Ω U f lb C := by rfl

/-- `f` is lower bounded on `Ω × U` if `f(Ω × U) ⊆ {lb} + int ℝ^m_+` for some `lb ∈ ℝ^m`. -/
def IsLowerBounded {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lb : EuclideanSpace ℝ (Fin m),
    Function.uncurry f '' (Ω ×ˢ U) ⊆
      {lb} + interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))

theorem isLowerBounded_def {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    IsLowerBounded Ω U f =
      ∃ lb : EuclideanSpace ℝ (Fin m),
        Function.uncurry f '' (Ω ×ˢ U) ⊆
          {lb} + interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) :=
  by rfl

@[simp, grind =]
theorem isLowerBounded_iff {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsLowerBounded Ω U f ↔
      ∃ lb : EuclideanSpace ℝ (Fin m),
        Function.uncurry f '' (Ω ×ˢ U) ⊆
          {lb} + interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) :=
  by rfl

/-- `f` is bounded on `Ω × U` if `f(Ω × U)` is a bounded subset of `ℝ^m`. -/
def IsBoundedOnProd {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) : Prop :=
  Bornology.IsBounded (Function.uncurry f '' (Ω ×ˢ U))

theorem isBoundedOnProd_def {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    IsBoundedOnProd Ω U f = Bornology.IsBounded (Function.uncurry f '' (Ω ×ˢ U)) := by rfl

@[simp, grind =]
theorem isBoundedOnProd_iff {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsBoundedOnProd Ω U f ↔ Bornology.IsBounded (Function.uncurry f '' (Ω ×ˢ U)) := by rfl

/-- Epigraphical reformulation hypothesis bundle combining `BasicSetup Ω U f` with proper lower
boundedness of `f` on `Ω × U` with respect to `lb ∈ ℝ^m` and `C`. -/
structure MainAssumption {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) :
    Prop extends BasicSetup Ω U f where
  /-- `C` is pointed (`C ∩ -C = {0}`). -/
  cone_salient : C.IsSalient
  /-- `C` is solid (`int C ≠ ∅`). -/
  cone_solid : C.IsSolid
  /-- `C ⊆ (int ℝ^m_+) ∪ {0}`. -/
  cone_subset_posOrthant_union_zero :
    (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0}
  /-- `f(Ω × U) ⊆ {lb} + int C`. -/
  image_subset_lb_add_interior :
    Function.uncurry f '' (Ω ×ˢ U) ⊆ {lb} + interior (C : Set (EuclideanSpace ℝ (Fin m)))

theorem MainAssumption.cone_regular {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) : C.IsRegular :=
  ProperCone.isRegular_iff.mpr ⟨h.cone_salient, h.cone_solid⟩

theorem MainAssumption.isProperlyLowerBoundedWith {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) : IsProperlyLowerBoundedWith Ω U f lb C :=
  ⟨h.cone_salient, h.cone_solid, h.cone_subset_posOrthant_union_zero,
    h.image_subset_lb_add_interior⟩

theorem MainAssumption.cone_subset_nonnegOrthant {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) :
    (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
      (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) := by
  intro v hv
  rcases h.cone_subset_posOrthant_union_zero hv with hpos | rfl
  · exact interior_subset hpos
  · exact (ProperCone.nonnegOrthant (Fin m)).zero_mem

/-- Upper-bound map `ub(x)_j := sup_{u ∈ U} f_j(x, u) + 1`. -/
noncomputable def upperBoundMap {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m)) (x : X) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ sSup ((fun u ↦ (f x u).ofLp j) '' U)) + onesVec m

theorem upperBoundMap_def {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m)) (x : X) :
    upperBoundMap U f x =
      WithLp.toLp 2 (fun j : Fin m ↦ sSup ((fun u ↦ (f x u).ofLp j) '' U)) + onesVec m := by rfl

@[simp, grind =]
theorem upperBoundMap_ofLp {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m)) (x : X) (j : Fin m) :
    (upperBoundMap U f x).ofLp j = sSup ((fun u ↦ (f x u).ofLp j) '' U) + 1 := by rfl

theorem BasicSetup.bddAbove_coord_image {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (j : Fin m) :
    BddAbove ((fun u ↦ (f x u).ofLp j) '' U) := by
  have hcont : ContinuousOn (fun u ↦ (f x u).ofLp j) U :=
    (PiLp.continuous_apply 2 _ j).continuousOn.comp
      (h.continuousOn_uncertainty hx) (mapsTo_univ _ _)
  exact (h.uncertainty_compact.image_of_continuousOn hcont).bddAbove

theorem BasicSetup.compStrictLt_upperBoundMap {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ U) :
    CompStrictLt (f x u) (upperBoundMap U f x) := by
  intro j
  simp only [upperBoundMap_ofLp]
  linarith [le_csSup (h.bddAbove_coord_image hx j) ⟨u, hu, rfl⟩]

/-- Under `MainAssumption`, `F_U(x) ⊆ (lb, ub(x))_C` for every `x ∈ Ω`. -/
theorem MainAssumption.uncertaintyImage_subset_coneIoo {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    uncertaintyImage f U x ⊆ coneIoo (C : Set _) lb (upperBoundMap U f x) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_coneIoo_iff]
  refine ⟨?_, h.toBasicSetup.compStrictLt_upperBoundMap hx hu⟩
  have hmem := h.image_subset_lb_add_interior ⟨(x, u), ⟨hx, hu⟩, rfl⟩
  rw [Set.singleton_add] at hmem
  rcases hmem with ⟨c, hc, heq⟩
  dsimp [Function.uncurry] at heq
  have hsub : f x u - lb = c := by rw [← heq, add_sub_cancel_left]
  rwa [hsub]

/-- Auxiliary epigraphical set-valued mapping `F(x) := cl (F_U(x) - ℝ^m_+)ᶜ ∩ [lb, ub(x)]_C`. -/
noncomputable def epiSetMap {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (x : X) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  closure (uncertaintyImage f U x -
    (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩
    coneIcc C lb (upperBoundMap U f x)

theorem epiSetMap_def {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (x : X) :
    epiSetMap U f lb C x =
      closure (uncertaintyImage f U x -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩
        coneIcc C lb (upperBoundMap U f x) := by rfl

/-- Minimum coordinate difference `min_{j ∈ [m]} {v_j - w_j}` for `m ≥ 1`. -/
noncomputable def minCoordDiff {m : ℕ} [NeZero m]
    (v w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty fun j ↦ v.ofLp j - w.ofLp j

theorem minCoordDiff_def {m : ℕ} [NeZero m] (v w : EuclideanSpace ℝ (Fin m)) :
    minCoordDiff v w =
      (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty fun j ↦ v.ofLp j - w.ofLp j :=
  by rfl

@[simp, grind =]
theorem minCoordDiff_le_zero_iff {m : ℕ} [NeZero m] {v w : EuclideanSpace ℝ (Fin m)} :
    minCoordDiff v w ≤ 0 ↔ ∃ j : Fin m, v.ofLp j ≤ w.ofLp j := by
  simp [minCoordDiff, Finset.inf'_le_iff]

/-- Feasible set of the `p`-fold semi-infinite epigraphical problem `(MP_p)`. -/
def mpFeasibleSet {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (p : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × (Fin p → EuclideanSpace ℝ (Fin m))) :=
  {xy | xy.1 ∈ Ω ∧ (∀ i : Fin p, ∀ u ∈ U, minCoordDiff (f xy.1 u) (xy.2 i) ≤ 0) ∧
    ∀ i : Fin p, xy.2 i - lb ∈ C}

theorem mpFeasibleSet_def {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (p : ℕ) :
    mpFeasibleSet Ω U f lb C p =
      {xy | xy.1 ∈ Ω ∧ (∀ i : Fin p, ∀ u ∈ U, minCoordDiff (f xy.1 u) (xy.2 i) ≤ 0) ∧
        ∀ i : Fin p, xy.2 i - lb ∈ C} := by rfl

@[simp, grind =]
theorem mem_mpFeasibleSet_iff {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin m))} {p : ℕ}
    {xy : EuclideanSpace ℝ (Fin n) × (Fin p → EuclideanSpace ℝ (Fin m))} :
    xy ∈ mpFeasibleSet Ω U f lb C p ↔
      xy.1 ∈ Ω ∧ (∀ i : Fin p, ∀ u ∈ U, minCoordDiff (f xy.1 u) (xy.2 i) ≤ 0) ∧
        ∀ i : Fin p, xy.2 i - lb ∈ C := by rfl

/-- Objective map `(x, y¹, …, y^p) ↦ (i, j) ↦ y^i_j` of `(MP_p)`. -/
def mpObj {n m p : ℕ}
    (xy : EuclideanSpace ℝ (Fin n) × (Fin p → EuclideanSpace ℝ (Fin m)))
    (ij : Fin p × Fin m) : ℝ :=
  (xy.2 ij.1).ofLp ij.2

@[simp, grind =]
theorem mpObj_apply {n m p : ℕ}
    (xy : EuclideanSpace ℝ (Fin n) × (Fin p → EuclideanSpace ℝ (Fin m)))
    (ij : Fin p × Fin m) : mpObj xy ij = (xy.2 ij.1).ofLp ij.2 := by rfl

/-- Set `ε-wargmin(MP_p)` of `ε`-weakly efficient solutions of `(MP_p)`. -/
def mpEpsWargmin {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (p : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × (Fin p → EuclideanSpace ℝ (Fin m))) :=
  {xy | Multiobjective.IsEpsWeaklyEfficient ε (mpFeasibleSet Ω U f lb C p) mpObj xy}

@[simp, grind =]
theorem mem_mpEpsWargmin_iff {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {p : ℕ} {xy : EuclideanSpace ℝ (Fin n) × (Fin p → EuclideanSpace ℝ (Fin m))} :
    xy ∈ mpEpsWargmin Ω U f lb C ε p ↔
      Multiobjective.IsEpsWeaklyEfficient ε (mpFeasibleSet Ω U f lb C p) mpObj xy := by rfl

/-- Decision-space projection `ε-wargmin_x(MP_p)` onto `ℝ^n`. -/
def mpEpsWargminProj {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (p : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {xBar | ∃ y : Fin p → EuclideanSpace ℝ (Fin m), (xBar, y) ∈ mpEpsWargmin Ω U f lb C ε p}

@[simp, grind =]
theorem mem_mpEpsWargminProj_iff {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {p : ℕ} {xBar : EuclideanSpace ℝ (Fin n)} :
    xBar ∈ mpEpsWargminProj Ω U f lb C ε p ↔
      ∃ y : Fin p → EuclideanSpace ℝ (Fin m), (xBar, y) ∈ mpEpsWargmin Ω U f lb C ε p := by rfl

/-- Exact decision-space projection `wargmin_x(MP_p) := 0-wargmin_x(MP_p)`. -/
def mpWargminProj {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (p : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  mpEpsWargminProj Ω U f lb C 0 p

theorem mpWargminProj_def {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (p : ℕ) :
    mpWargminProj Ω U f lb C p = mpEpsWargminProj Ω U f lb C 0 p := by rfl

@[simp]
theorem mpEpsWargminProj_zero {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (p : ℕ) :
    mpEpsWargminProj Ω U f lb C 0 p = mpWargminProj Ω U f lb C p := by rfl

/-- `(UP)` satisfies the weakly efficient finite-dimensional vectorization property `(wFDVP)` if
there exists `p ≥ 1` such that `wargmin_x(MP_p) = wargmin(UP)`. -/
def SatisfiesWFDVP {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ mpWargminProj Ω U f lb C p = robustWargmin Ω U f

theorem satisfiesWFDVP_def {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) :
    SatisfiesWFDVP Ω U f lb C =
      (∃ p : ℕ, 1 ≤ p ∧ mpWargminProj Ω U f lb C p = robustWargmin Ω U f) := by rfl

@[simp, grind =]
theorem satisfiesWFDVP_iff {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin m))} :
    SatisfiesWFDVP Ω U f lb C ↔
      ∃ p : ℕ, 1 ≤ p ∧ mpWargminProj Ω U f lb C p = robustWargmin Ω U f := by rfl

/-! ### Polyhedral cone `C^α` and matrix `M^α` -/

/-- The `m × m` matrix `M^α` with diagonal entries `-α` and off-diagonal entries `1`. -/
def coneMatrix (m : ℕ) (α : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then -α else 1

@[simp, grind =]
theorem coneMatrix_apply (m : ℕ) (α : ℝ) (i j : Fin m) :
    coneMatrix m α i j = if i = j then -α else 1 := by rfl

/-- Underlying set `C^α := {y ∈ ℝ^m | M^α y ≤ 0}`. -/
def polyhedralConeSet (m : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | Matrix.mulVec (coneMatrix m α) y.ofLp ≤ 0}

theorem polyhedralConeSet_def (m : ℕ) (α : ℝ) :
    polyhedralConeSet m α = {y | Matrix.mulVec (coneMatrix m α) y.ofLp ≤ 0} := by rfl

@[simp, grind =]
theorem mem_polyhedralConeSet_iff {m : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ polyhedralConeSet m α ↔
      ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, y.ofLp j ≤ α * y.ofLp i := by
  simp only [polyhedralConeSet, Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply, Matrix.mulVec,
    dotProduct, coneMatrix_apply]
  refine forall_congr' fun i ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, neg_mul]
  have hsum : ∑ x ∈ Finset.univ.erase i, (if i = x then -α else 1) * y.ofLp x =
      ∑ x ∈ Finset.univ.erase i, y.ofLp x := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    simp [hij]
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Bundled proper cone `C^α` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def polyhedralCone (m : ℕ) (α : ℝ) : ProperCone ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := polyhedralConeSet m α
  add_mem' {x y} hx hy := by
    rw [mem_polyhedralConeSet_iff] at hx hy ⊢
    intro i
    simp only [WithLp.ofLp_add, Pi.add_apply, Finset.sum_add_distrib]
    linarith [hx i, hy i]
  zero_mem' := by simp [mem_polyhedralConeSet_iff]
  smul_mem' c {y} hy := by
    rw [mem_polyhedralConeSet_iff] at hy ⊢
    intro i
    have hc : 0 ≤ (c : ℝ) := c.2
    have hy' : ∑ j ∈ Finset.univ.erase i, (c • y).ofLp j =
        (c : ℝ) * ∑ j ∈ Finset.univ.erase i, y.ofLp j := by
      rw [Finset.mul_sum]
      rfl
    have hci : (c • y).ofLp i = (c : ℝ) * y.ofLp i := rfl
    rw [hy', hci]
    calc (c : ℝ) * ∑ j ∈ Finset.univ.erase i, y.ofLp j ≤ (c : ℝ) * (α * y.ofLp i) :=
          mul_le_mul_of_nonneg_left (hy i) hc
      _ = α * ((c : ℝ) * y.ofLp i) := by ring
  isClosed' := by
    have heq : polyhedralConeSet m α =
        ⋂ i : Fin m, {y : EuclideanSpace ℝ (Fin m) |
          ∑ j ∈ Finset.univ.erase i, y.ofLp j ≤ α * y.ofLp i} := by
      ext y; simp [mem_polyhedralConeSet_iff]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_finsetSum _ fun j _ ↦ PiLp.continuous_apply 2 _ j)
      (continuous_const.mul (PiLp.continuous_apply 2 _ i))

@[simp]
theorem coe_polyhedralCone (m : ℕ) (α : ℝ) :
    (polyhedralCone m α : Set (EuclideanSpace ℝ (Fin m))) = polyhedralConeSet m α := by rfl

@[simp]
theorem mem_polyhedralCone_iff {m : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ polyhedralCone m α ↔
      ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, y.ofLp j ≤ α * y.ofLp i := by
  change y ∈ polyhedralConeSet m α ↔ _
  exact mem_polyhedralConeSet_iff

end Papers.arxiv_2212_14018
