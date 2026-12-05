module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Khojasteh,
   "On the (s,r)-contractive multi-valued operator and affirmative answers to an open question"
   (arXiv metadata title: "On the (s,r)-contractive multi-valued operator and affirmative
   answer to an open question"), arXiv:2209.03404 (v1), https://arxiv.org/abs/2209.03404.
   Original paper copyright (c) 2022 Farshid Khojasteh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied.
   See README.md. -/

public import PaperLib.Topology.FixedPoint.MultivaluedWardowski
public import PaperLib.Topology.FixedPoint.MultivaluedWellPosed
public import PaperLib.Topology.FixedPoint.Suzuki

/-!
# Introductory Definitions, Suzuki Bridge, and Popescu $(s, r)$-Contractive Operators

Section 1 preliminaries and operator classes of Farshid Khojasteh, *"On the $(s,r)$-contractive
multi-valued operator and affirmative answers to an open question"* (`arXiv:2209.03404v1`), inside
`Papers.arxiv_2209_03404`: canonical recalls, Pompeiu–Hausdorff minimax formula, Suzuki's
fixed-point principle, the extended Ćirić–Popescu gauge `extMultivaluedCiricMax`, and Popescu
$(s, r)$-contractive operators on $\mathcal{CB}(X)$ (`IsPopescuContractiveWith`) and
$\mathcal{CL}(X)$ (`IsClosedPopescuContractiveWith`).

## Main declarations

- `Papers.arxiv_2209_03404.hausdorffDist_eq_max_sSup_infDist`: Pompeiu–Hausdorff minimax
  identity on $\mathcal{CB}(X)$.
- `Papers.arxiv_2209_03404.suzuki_fixedPoint_of_exists_param`,
  `Papers.arxiv_2209_03404.existsUnique_fixedPt_of_suzuki_param`: existential-parameter forms of
  Suzuki's fixed-point and Picard convergence theorem.
- `Papers.arxiv_2209_03404.extMultivaluedCiricMax`,
  `Papers.arxiv_2209_03404.extMultivaluedCiricMax_eq_ofReal_multivaluedCiricMax`,
  `Papers.arxiv_2209_03404.extMultivaluedCiricMax_ne_top`: extended Ćirić–Popescu gauge in
  $\mathbb{R}_{\ge 0}^\infty$ and agreement with `multivaluedCiricMax` on nonempty values.
- `Papers.arxiv_2209_03404.IsPopescuContractiveWith`,
  `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`,
  `Papers.arxiv_2209_03404.isClosedPopescuContractiveWith_iff_of_cb`,
  `Papers.arxiv_2209_03404.IsPopescuContractiveWith.toClosed`: Popescu $(s, r)$-contractive
  operators on $\mathcal{CB}(X)$ and $\mathcal{CL}(X)$ and their equivalence on $\mathcal{CB}(X)$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2209.03404v1`)
- Section 1 fixed points, $\mathcal{CB}(X)$, $\mathcal{CL}(X)$, and $\mathcal{MWP}$ (lines 83–90,
  117–124): `Papers.arxiv_2209_03404.IsMultivaluedFixedPt`,
  `Papers.arxiv_2209_03404.multivaluedFixedPoints`,
  `Papers.arxiv_2209_03404.IsStrictMultivaluedFixedPt`,
  `Papers.arxiv_2209_03404.strictMultivaluedFixedPoints`,
  `Papers.arxiv_2209_03404.IsClosedBounded`, `Papers.arxiv_2209_03404.ClosedBoundeds`,
  `Papers.arxiv_2209_03404.IsClosedBoundedValued`, `Papers.arxiv_2209_03404.IsClosedValued`,
  `Papers.arxiv_2209_03404.IsNonemptyClosedValued`,
  `Papers.arxiv_2209_03404.IsMultivaluedWeaklyPicard`,
  `Papers.arxiv_2209_03404.isMultivaluedWeaklyPicard_iff`
- Equation `(1.1)` (lines 91–97):
  `Papers.arxiv_2209_03404.infDist_eq_sInf_image`,
  `Papers.arxiv_2209_03404.hausdorffDist_eq_max_sSup_infDist`
- Theorem 1.1 and Equation `(1.2)` (lines 100–116):
  `Papers.arxiv_2209_03404.suzukiTheta`, `Papers.arxiv_2209_03404.suzukiTheta_def`,
  `Papers.arxiv_2209_03404.antitoneOn_suzukiTheta`,
  `Papers.arxiv_2209_03404.suzukiTheta_mem_Ioc`,
  `Papers.arxiv_2209_03404.IsSuzukiContractionWith`,
  `Papers.arxiv_2209_03404.IsSuzukiContraction`,
  `Papers.arxiv_2209_03404.suzuki_fixedPoint_of_exists_param`,
  `Papers.arxiv_2209_03404.existsUnique_fixedPt_of_suzuki_param`
- Definition 1.3 (Popescu, Definition 1.7) and Equation `(1.3)` (lines 125–135):
  `Papers.arxiv_2209_03404.multivaluedCiricMax`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_def`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_apply`,
  `Papers.arxiv_2209_03404.extMultivaluedCiricMax`,
  `Papers.arxiv_2209_03404.IsPopescuContractiveWith`,
  `Papers.arxiv_2209_03404.isPopescuContractiveWith_of_contraction`,
  `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`,
  `Papers.arxiv_2209_03404.isClosedPopescuContractiveWith_iff_of_cb`,
  `Papers.arxiv_2209_03404.IsPopescuContractiveWith.toClosed`,
  `Papers.arxiv_2209_03404.isClosedPopescuContractiveWith_of_contraction`
- Definition 1.4 (Popescu, Definition 4.2, lines 137–143):
  `Papers.arxiv_2209_03404.IsMultivaluedWellPosedOn`,
  `Papers.arxiv_2209_03404.IsMultivaluedWellPosed`,
  `Papers.arxiv_2209_03404.isMultivaluedWellPosedOn_iff_hausdorffDist`,
  `Papers.arxiv_2209_03404.isMultivaluedWellPosed_iff_hausdorffDist`
-/

public section

namespace Papers.arxiv_2209_03404

open Filter Set
open scoped NNReal Topology ENNReal

/-! ### Fixed Points, Hyperspaces, and Pompeiu–Hausdorff Metric -/

section FixedPointsAndHyperspaces

/-- Fixed point of a multivalued mapping: $x \in T(x)$. -/
abbrev IsMultivaluedFixedPt {X : Type*} (T : X → Set X) (x : X) : Prop :=
  Function.IsMultivaluedFixedPt T x

/-- The fixed-point set $\mathrm{Fix}(T) = \{x \in X : x \in T(x)\}$. -/
abbrev multivaluedFixedPoints {X : Type*} (T : X → Set X) : Set X :=
  Function.multivaluedFixedPoints T

/-- Strict fixed point (endpoint) of a multivalued mapping: $T(x) = \{x\}$. -/
abbrev IsStrictMultivaluedFixedPt {X : Type*} (T : X → Set X) (x : X) : Prop :=
  Function.IsStrictMultivaluedFixedPt T x

/-- The strict fixed-point (endpoint) set $\mathrm{SFix}(T) = \{x \in X : T(x) = \{x\}\}$. -/
abbrev strictMultivaluedFixedPoints {X : Type*} (T : X → Set X) : Set X :=
  Function.strictMultivaluedFixedPoints T

/-- A subset $s \subseteq X$ is closed-bounded ($s \in \mathcal{CB}(X)$) if it is nonempty, closed,
and metrically bounded. -/
abbrev IsClosedBounded {X : Type*} [PseudoMetricSpace X] (s : Set X) : Prop :=
  Metric.IsClosedBounded s

/-- The hyperspace $\mathcal{CB}(X)$ of nonempty, closed, and bounded subsets of $X$. -/
abbrev ClosedBoundeds (X : Type*) [PseudoMetricSpace X] : Type _ :=
  Metric.ClosedBoundeds X

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is closed-bounded valued if
$T(x) \in \mathcal{CB}(X)$ for every $x \in X$. -/
abbrev IsClosedBoundedValued {X : Type*} [PseudoMetricSpace X] (T : X → Set X) : Prop :=
  Metric.IsClosedBoundedValued T

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is closed valued if $T(x)$ is closed for
every $x \in X$. -/
abbrev IsClosedValued {X : Type*} [TopologicalSpace X] (T : X → Set X) : Prop :=
  Metric.IsClosedValued T

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is nonempty-closed valued
($T : X \to \mathcal{CL}(X)$) if $T(x)$ is nonempty and closed for every $x \in X$. -/
abbrev IsNonemptyClosedValued {X : Type*} [TopologicalSpace X] (T : X → Set X) : Prop :=
  Metric.IsNonemptyClosedValued T

/-- Point-to-set distance identity $D(x, s) = \inf \{d(x, y) : y \in s\}$ for nonempty
$s \subseteq X$. -/
theorem infDist_eq_sInf_image {X : Type*} [PseudoMetricSpace X] {x : X} {s : Set X}
    (hs : s.Nonempty) : Metric.infDist x s = sInf ((dist x ·) '' s) :=
  Metric.infDist_eq_sInf_image hs

/-- Minimax representation of the Pompeiu–Hausdorff distance on closed-bounded subsets
$A, B \in \mathcal{CB}(X)$:
$\mathcal{H}(A, B) = \max\bigl\{\sup_{x \in B} d(x, A),\; \sup_{x \in A} d(x, B)\bigr\}$. -/
theorem hausdorffDist_eq_max_sSup_infDist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : IsClosedBounded A) (hB : IsClosedBounded B) :
    Metric.hausdorffDist A B =
      max (sSup ((fun x ↦ Metric.infDist x A) '' B))
        (sSup ((fun x ↦ Metric.infDist x B) '' A)) := by
  have h := Metric.ClosedBoundeds.dist_eq_max_sSup_infDist ⟨A, hA⟩ ⟨B, hB⟩
  rw [Metric.ClosedBoundeds.dist_eq, Metric.ClosedBoundeds.coe_mk,
    Metric.ClosedBoundeds.coe_mk, max_comm] at h
  exact h

end FixedPointsAndHyperspaces

/-! ### Suzuki's Control Function and Fixed-Point Theorem -/

section SuzukiBridge

/-- Suzuki's piecewise control function $\theta : \mathbb{R} \to \mathbb{R}$. -/
noncomputable abbrev suzukiTheta (r : ℝ) : ℝ := Metric.suzukiTheta r

/-- Definitional piecewise formula for `Papers.arxiv_2209_03404.suzukiTheta`. -/
theorem suzukiTheta_def (r : ℝ) :
    suzukiTheta r =
      if r < (Real.sqrt 5 - 1) / 2 then 1
      else if r < 1 / Real.sqrt 2 then (1 - r) / r ^ 2
      else 1 / (1 + r) :=
  Metric.suzukiTheta_def r

/-- Suzuki's control function $\theta$ is antitone on $[0, 1)$. -/
theorem antitoneOn_suzukiTheta : AntitoneOn suzukiTheta (Set.Ico 0 1) :=
  Metric.antitoneOn_suzukiTheta

/-- Suzuki's control function $\theta$ maps $[0, 1)$ into $(1/2, 1]$. -/
theorem suzukiTheta_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    suzukiTheta r ∈ Set.Ioc (1 / 2) 1 :=
  Metric.suzukiTheta_mem_Ioc hr

/-- An $r$-Suzuki contraction on a pseudometric space. -/
abbrev IsSuzukiContractionWith {X : Type*} [PseudoMetricSpace X] (r : ℝ) (T : X → X) : Prop :=
  Metric.IsSuzukiContractionWith r T

/-- A Suzuki contraction on a pseudometric space. -/
abbrev IsSuzukiContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  Metric.IsSuzukiContraction T

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

/-- **Suzuki's Fixed-Point Theorem** (existential parameter form): if $T : X \to X$ on a nonempty
complete metric space admits $r \in [0, 1)$ such that $\theta(r)\,d(x, Tx) \le d(x, y)$ implies
$d(Tx, Ty) \le r\,d(x, y)$ for all $x, y \in X$, then $T$ has a unique fixed point $z \in X$ and
every Picard orbit $(T^n(x))_{n \in \mathbb{N}}$ converges to $z$. -/
theorem suzuki_fixedPoint_of_exists_param (T : X → X)
    (h : ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ x y : X, suzukiTheta r * dist x (T x) ≤ dist x y → dist (T x) (T y) ≤ r * dist x y) :
    ∃ z : X, Function.IsFixedPt T z ∧ (∀ w : X, Function.IsFixedPt T w → w = z) ∧
      ∀ x : X, Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (nhds z) := by
  rcases h with ⟨r, ⟨hr₀, hr₁⟩, hcontr⟩
  have hS : IsSuzukiContraction T :=
    Metric.isSuzukiContraction_iff.mpr
      ⟨r, Metric.isSuzukiContractionWith_iff.mpr ⟨hr₀, hr₁, hcontr⟩⟩
  exact hS.exists_unique_fixedPt_and_tendsto_iterate

/-- Existence and uniqueness of a fixed point for $T : X \to X$ on a nonempty complete metric space
under Suzuki's conditional contraction hypothesis with parameter $r \in [0, 1)$. -/
theorem existsUnique_fixedPt_of_suzuki_param (T : X → X)
    (h : ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ x y : X, suzukiTheta r * dist x (T x) ≤ dist x y → dist (T x) (T y) ≤ r * dist x y) :
    ∃! z : X, Function.IsFixedPt T z := by
  rcases h with ⟨r, ⟨hr₀, hr₁⟩, hcontr⟩
  exact (Metric.isSuzukiContraction_iff.mpr
    ⟨r, Metric.isSuzukiContractionWith_iff.mpr ⟨hr₀, hr₁, hcontr⟩⟩).existsUnique_fixedPt

end SuzukiBridge

/-! ### Weakly Picard Operators, Ćirić–Popescu Gauge, and Well-Posedness -/

section WeaklyPicardAndWellPosed

/-- Multivalued weakly Picard ($\mathcal{MWP}$) operator on a topological space. -/
abbrev IsMultivaluedWeaklyPicard {X : Type*} [TopologicalSpace X] (T : X → Set X) : Prop :=
  Metric.IsMultivaluedWeaklyPicard T

/-- Unfolding characterization of `Papers.arxiv_2209_03404.IsMultivaluedWeaklyPicard`. -/
theorem isMultivaluedWeaklyPicard_iff {X : Type*} [TopologicalSpace X] {T : X → Set X} :
    IsMultivaluedWeaklyPicard T ↔
      IsNonemptyClosedValued T ∧
        ∀ x : X, ∀ y ∈ T x, ∃ u : ℕ → X,
          u 0 = x ∧ u 1 = y ∧ (∀ n : ℕ, u (n + 1) ∈ T (u n)) ∧
            ∃ z ∈ multivaluedFixedPoints T, Filter.Tendsto u Filter.atTop (nhds z) :=
  Metric.isMultivaluedWeaklyPicard_iff

/-- The real-valued Ćirić–Popescu multivalued gauge $\mathcal{M}_T(x, y)$. -/
noncomputable abbrev multivaluedCiricMax {X : Type*} [PseudoMetricSpace X] (T : X → Set X)
    (x y : X) : ℝ :=
  Metric.multivaluedCiricMax T x y

/-- Definitional unfolding of `Papers.arxiv_2209_03404.multivaluedCiricMax`. -/
theorem multivaluedCiricMax_def {X : Type*} [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    multivaluedCiricMax T x y =
      max (dist x y) (max (Metric.infDist x (T x)) (max (Metric.infDist y (T y))
        ((Metric.infDist x (T y) + Metric.infDist y (T x)) / 2))) :=
  Metric.multivaluedCiricMax_def T x y

/-- Evaluation formula for `Papers.arxiv_2209_03404.multivaluedCiricMax`. -/
@[grind =]
theorem multivaluedCiricMax_apply {X : Type*} [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    multivaluedCiricMax T x y =
      max (dist x y) (max (Metric.infDist x (T x)) (max (Metric.infDist y (T y))
        ((Metric.infDist x (T y) + Metric.infDist y (T x)) / 2))) :=
  Metric.multivaluedCiricMax_apply T x y

/-- Endpoint well-posedness of a multivalued operator on $Y \subseteq X$ with respect to the
Pompeiu–Hausdorff distance. -/
abbrev IsMultivaluedWellPosedOn {X : Type*} [PseudoMetricSpace X] (Y : Set X) (T : X → Set X) :
    Prop :=
  Metric.IsMultivaluedWellPosedOn Y T

/-- Global endpoint well-posedness of a multivalued operator with respect to the
Pompeiu–Hausdorff distance. -/
abbrev IsMultivaluedWellPosed {X : Type*} [PseudoMetricSpace X] (T : X → Set X) : Prop :=
  Metric.IsMultivaluedWellPosed T

/-- For a closed-bounded-valued mapping $T$, endpoint well-posedness on $Y$ is equivalently
formulated using the real Hausdorff distance $\mathcal{H}(\{u_n\}, T(u_n)) \to 0$. -/
theorem isMultivaluedWellPosedOn_iff_hausdorffDist {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {T : X → Set X} (hT : IsClosedBoundedValued T) :
    IsMultivaluedWellPosedOn Y T ↔
      ∃ z : X, strictMultivaluedFixedPoints T = {z} ∧
        ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ Y) →
          Filter.Tendsto (fun n ↦ Metric.hausdorffDist {u n} (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0) :=
  Metric.IsClosedBoundedValued.isMultivaluedWellPosedOn_iff hT

/-- For a closed-bounded-valued mapping $T$, global endpoint well-posedness is equivalently
formulated using the real Hausdorff distance $\mathcal{H}(\{u_n\}, T(u_n)) \to 0$. -/
theorem isMultivaluedWellPosed_iff_hausdorffDist {X : Type*} [PseudoMetricSpace X]
    {T : X → Set X} (hT : IsClosedBoundedValued T) :
    IsMultivaluedWellPosed T ↔
      ∃ z : X, strictMultivaluedFixedPoints T = {z} ∧
        ∀ u : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.hausdorffDist {u n} (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0) :=
  Metric.IsClosedBoundedValued.isMultivaluedWellPosed_iff hT

end WeaklyPicardAndWellPosed

/-! ### Extended Ćirić–Popescu Gauge on $\mathcal{CL}(X)$ -/

section ExtCiricMax

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- The extended Ćirić–Popescu multivalued gauge in $\mathbb{R}_{\ge 0}^\infty$:
$\mathcal{M}_T^e(x, y) = \max\bigl\{d_e(x, y),\; D_e(x, Tx),\; D_e(y, Ty),\;
\tfrac{1}{2}(D_e(x, Ty) + D_e(y, Tx))\bigr\}$. -/
noncomputable def extMultivaluedCiricMax (T : X → Set X) (x y : X) : ENNReal :=
  max (edist x y) (max (Metric.infEDist x (T x)) (max (Metric.infEDist y (T y))
    ((Metric.infEDist x (T y) + Metric.infEDist y (T x)) / 2)))

/-- Definitional unfolding of `Papers.arxiv_2209_03404.extMultivaluedCiricMax`. -/
lemma extMultivaluedCiricMax_def (T : X → Set X) (x y : X) :
    extMultivaluedCiricMax T x y =
      max (edist x y) (max (Metric.infEDist x (T x)) (max (Metric.infEDist y (T y))
        ((Metric.infEDist x (T y) + Metric.infEDist y (T x)) / 2))) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2209_03404.extMultivaluedCiricMax`. -/
@[grind =]
lemma extMultivaluedCiricMax_apply (T : X → Set X) (x y : X) :
    extMultivaluedCiricMax T x y =
      max (edist x y) (max (Metric.infEDist x (T x)) (max (Metric.infEDist y (T y))
        ((Metric.infEDist x (T y) + Metric.infEDist y (T x)) / 2))) := by
  rfl

/-- Lower bound $d_e(x, y) \le \mathcal{M}_T^e(x, y)$. -/
lemma edist_le_extMultivaluedCiricMax (T : X → Set X) (x y : X) :
    edist x y ≤ extMultivaluedCiricMax T x y :=
  le_max_left _ _

/-- Lower bound $D_e(x, Tx) \le \mathcal{M}_T^e(x, y)$. -/
lemma infEDist_left_le_extMultivaluedCiricMax (T : X → Set X) (x y : X) :
    Metric.infEDist x (T x) ≤ extMultivaluedCiricMax T x y :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Lower bound $D_e(y, Ty) \le \mathcal{M}_T^e(x, y)$. -/
lemma infEDist_right_le_extMultivaluedCiricMax (T : X → Set X) (x y : X) :
    Metric.infEDist y (T y) ≤ extMultivaluedCiricMax T x y :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Lower bound $\tfrac{1}{2}(D_e(x, Ty) + D_e(y, Tx)) \le \mathcal{M}_T^e(x, y)$. -/
lemma infEDist_avg_le_extMultivaluedCiricMax (T : X → Set X) (x y : X) :
    (Metric.infEDist x (T y) + Metric.infEDist y (T x)) / 2 ≤ extMultivaluedCiricMax T x y :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Upper-bound characterization for `Papers.arxiv_2209_03404.extMultivaluedCiricMax`. -/
lemma extMultivaluedCiricMax_le_iff {T : X → Set X} {x y : X} {r : ENNReal} :
    extMultivaluedCiricMax T x y ≤ r ↔
      edist x y ≤ r ∧ Metric.infEDist x (T x) ≤ r ∧ Metric.infEDist y (T y) ≤ r ∧
        (Metric.infEDist x (T y) + Metric.infEDist y (T x)) / 2 ≤ r := by
  simp only [extMultivaluedCiricMax_apply, max_le_iff]

/-- Symmetry of the extended Ćirić–Popescu gauge:
$\mathcal{M}_T^e(x, y) = \mathcal{M}_T^e(y, x)$. -/
theorem extMultivaluedCiricMax_comm (T : X → Set X) (x y : X) :
    extMultivaluedCiricMax T x y = extMultivaluedCiricMax T y x := by
  refine le_antisymm ?_ ?_ <;>
  · rw [extMultivaluedCiricMax_le_iff, edist_comm, add_comm]
    exact ⟨edist_le_extMultivaluedCiricMax _ _ _,
      infEDist_right_le_extMultivaluedCiricMax _ _ _,
      infEDist_left_le_extMultivaluedCiricMax _ _ _,
      infEDist_avg_le_extMultivaluedCiricMax _ _ _⟩

/-- Diagonal collapse $\mathcal{M}_T^e(x, x) = D_e(x, Tx)$. -/
@[simp]
theorem extMultivaluedCiricMax_self_eq_infEDist (T : X → Set X) (x : X) :
    extMultivaluedCiricMax T x x = Metric.infEDist x (T x) := by
  refine le_antisymm ?_ (infEDist_left_le_extMultivaluedCiricMax T x x)
  rw [extMultivaluedCiricMax_le_iff, edist_self]
  refine ⟨zero_le, le_rfl, le_rfl, ?_⟩
  rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]

/-- Singleton simplification for `Papers.arxiv_2209_03404.extMultivaluedCiricMax`. -/
@[simp]
theorem extMultivaluedCiricMax_singleton_eq (f : X → X) (x y : X) :
    extMultivaluedCiricMax (fun z ↦ {f z}) x y =
      max (edist x y) (max (edist x (f x)) (max (edist y (f y))
        ((edist x (f y) + edist y (f x)) / 2))) := by
  simp only [extMultivaluedCiricMax_apply, Metric.infEDist_singleton]

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Whenever $T(x)$ and $T(y)$ are nonempty in a pseudometric space, the extended Ćirić–Popescu
gauge equals `ENNReal.ofReal (multivaluedCiricMax T x y)`. -/
theorem extMultivaluedCiricMax_eq_ofReal_multivaluedCiricMax {T : X → Set X} {x y : X}
    (hx : (T x).Nonempty) (hy : (T y).Nonempty) :
    extMultivaluedCiricMax T x y = ENNReal.ofReal (multivaluedCiricMax T x y) := by
  have hxx : Metric.infEDist x (T x) = ENNReal.ofReal (Metric.infDist x (T x)) :=
    (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hx)).symm
  have hyx : Metric.infEDist y (T x) = ENNReal.ofReal (Metric.infDist y (T x)) :=
    (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hx)).symm
  have hyy : Metric.infEDist y (T y) = ENNReal.ofReal (Metric.infDist y (T y)) :=
    (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hy)).symm
  have hxy : Metric.infEDist x (T y) = ENNReal.ofReal (Metric.infDist x (T y)) :=
    (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hy)).symm
  have havg : (Metric.infEDist x (T y) + Metric.infEDist y (T x)) / 2 =
      ENNReal.ofReal ((Metric.infDist x (T y) + Metric.infDist y (T x)) / 2) := by
    rw [hxy, hyx, ← ENNReal.ofReal_add Metric.infDist_nonneg Metric.infDist_nonneg,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [extMultivaluedCiricMax_apply, multivaluedCiricMax_apply, edist_dist, hxx, hyy, havg,
    ENNReal.ofReal_mono.map_max, ENNReal.ofReal_mono.map_max, ENNReal.ofReal_mono.map_max]

/-- Whenever $T(x)$ and $T(y)$ are nonempty in a pseudometric space, the extended Ćirić–Popescu
gauge $\mathcal{M}_T^e(x, y)$ is finite. -/
theorem extMultivaluedCiricMax_ne_top {T : X → Set X} {x y : X}
    (hx : (T x).Nonempty) (hy : (T y).Nonempty) :
    extMultivaluedCiricMax T x y ≠ ⊤ := by
  rw [extMultivaluedCiricMax_eq_ofReal_multivaluedCiricMax hx hy]
  exact ENNReal.ofReal_ne_top

end PseudoMetric

end ExtCiricMax

/-! ### Popescu's $(s, r)$-Contractive Multi-Valued Operators -/

section PopescuContractive

variable {X : Type*} [PseudoMetricSpace X]

/-- A multi-valued operator $T : X \to \mathcal{P}(X)$ on a pseudometric space is *Popescu
$(s, r)$-contractive* on $\mathcal{CB}(X)$ if $T$ is closed-bounded valued, $r \in [0, 1)$,
$r \le s$, and $D(y, Tx) \le s\,d(y, x)$ implies $\mathcal{H}(Tx, Ty) \le r\,\mathcal{M}_T(x, y)$
for all $x, y \in X$. -/
def IsPopescuContractiveWith (s r : ℝ) (T : X → Set X) : Prop :=
  IsClosedBoundedValued T ∧ 0 ≤ r ∧ r < 1 ∧ r ≤ s ∧
    ∀ x y : X, Metric.infDist y (T x) ≤ s * dist y x →
      Metric.hausdorffDist (T x) (T y) ≤ r * multivaluedCiricMax T x y

/-- Definitional unfolding of `Papers.arxiv_2209_03404.IsPopescuContractiveWith`. -/
lemma isPopescuContractiveWith_def (s r : ℝ) (T : X → Set X) :
    IsPopescuContractiveWith s r T =
      (IsClosedBoundedValued T ∧ 0 ≤ r ∧ r < 1 ∧ r ≤ s ∧
        ∀ x y : X, Metric.infDist y (T x) ≤ s * dist y x →
          Metric.hausdorffDist (T x) (T y) ≤ r * multivaluedCiricMax T x y) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2209_03404.IsPopescuContractiveWith`. -/
@[grind =]
lemma isPopescuContractiveWith_iff {s r : ℝ} {T : X → Set X} :
    IsPopescuContractiveWith s r T ↔
      IsClosedBoundedValued T ∧ 0 ≤ r ∧ r < 1 ∧ r ≤ s ∧
        ∀ x y : X, Metric.infDist y (T x) ≤ s * dist y x →
          Metric.hausdorffDist (T x) (T y) ≤ r * multivaluedCiricMax T x y := Iff.rfl

/-- Every Popescu $(s, r)$-contractive operator on $\mathcal{CB}(X)$ is closed-bounded valued. -/
lemma IsPopescuContractiveWith.isClosedBoundedValued {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) : IsClosedBoundedValued T := hT.1

/-- Nonnegativity $0 \le r$ of the contraction constant. -/
lemma IsPopescuContractiveWith.r_nonneg {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) : 0 ≤ r := hT.2.1

/-- Strict bound $r < 1$ of the contraction constant. -/
lemma IsPopescuContractiveWith.r_lt_one {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) : r < 1 := hT.2.2.1

/-- Parameter ordering $r \le s$ for a Popescu $(s, r)$-contractive operator. -/
lemma IsPopescuContractiveWith.r_le_s {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) : r ≤ s := hT.2.2.2.1

/-- Nonnegativity $0 \le s$ of the threshold parameter. -/
lemma IsPopescuContractiveWith.s_nonneg {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) : 0 ≤ s := hT.r_nonneg.trans hT.r_le_s

/-- Conditional Hausdorff contraction inequality for
`Papers.arxiv_2209_03404.IsPopescuContractiveWith`. -/
lemma IsPopescuContractiveWith.hausdorffDist_le_mul {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) {x y : X}
    (hxy : Metric.infDist y (T x) ≤ s * dist y x) :
    Metric.hausdorffDist (T x) (T y) ≤ r * multivaluedCiricMax T x y :=
  hT.2.2.2.2 x y hxy

/-- Decreasing the threshold parameter from $s$ to $s' \in [r, s]$ preserves
`Papers.arxiv_2209_03404.IsPopescuContractiveWith`. -/
theorem IsPopescuContractiveWith.mono_left {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) {s' : ℝ} (hrs' : r ≤ s') (hs's : s' ≤ s) :
    IsPopescuContractiveWith s' r T :=
  ⟨hT.isClosedBoundedValued, hT.r_nonneg, hT.r_lt_one, hrs', fun _ _ hxy ↦
    hT.hausdorffDist_le_mul (hxy.trans (mul_le_mul_of_nonneg_right hs's dist_nonneg))⟩

/-- Every Nadler multivalued contraction with constant $L \in [0, 1)$ is Popescu
$(s, L)$-contractive for every $s \ge L$. -/
theorem isPopescuContractiveWith_of_contraction {s L : ℝ} {T : X → Set X}
    (hT : Metric.IsMultivaluedContractionWith L T) (hLs : L ≤ s) :
    IsPopescuContractiveWith s L T :=
  ⟨hT.isClosedBoundedValued, hT.nonneg, hT.lt_one, hLs, fun x y _ ↦
    (hT.hausdorffDist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_multivaluedCiricMax T x y) hT.nonneg)⟩

/-- A closed-valued multi-valued operator $T : X \to \mathcal{CL}(X)$ on a pseudometric space is
*Popescu $(s, r)$-contractive on $\mathcal{CL}(X)$* if $T$ is closed valued, $r \in [0, 1)$,
$r \le s$, and $D_e(y, Tx) \le s\,d_e(y, x)$ implies
$\mathcal{H}_e(Tx, Ty) \le r\,\mathcal{M}_T^e(x, y)$ in $\mathbb{R}_{\ge 0}^\infty$ for all
$x, y \in X$. -/
def IsClosedPopescuContractiveWith (s r : ℝ) (T : X → Set X) : Prop :=
  IsClosedValued T ∧ 0 ≤ r ∧ r < 1 ∧ r ≤ s ∧
    ∀ x y : X, Metric.infEDist y (T x) ≤ ENNReal.ofReal s * edist y x →
      Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal r * extMultivaluedCiricMax T x y

/-- Definitional unfolding of `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`. -/
lemma isClosedPopescuContractiveWith_def (s r : ℝ) (T : X → Set X) :
    IsClosedPopescuContractiveWith s r T =
      (IsClosedValued T ∧ 0 ≤ r ∧ r < 1 ∧ r ≤ s ∧
        ∀ x y : X, Metric.infEDist y (T x) ≤ ENNReal.ofReal s * edist y x →
          Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal r * extMultivaluedCiricMax T x y) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`. -/
@[grind =]
lemma isClosedPopescuContractiveWith_iff {s r : ℝ} {T : X → Set X} :
    IsClosedPopescuContractiveWith s r T ↔
      IsClosedValued T ∧ 0 ≤ r ∧ r < 1 ∧ r ≤ s ∧
        ∀ x y : X, Metric.infEDist y (T x) ≤ ENNReal.ofReal s * edist y x →
          Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal r * extMultivaluedCiricMax T x y :=
  Iff.rfl

/-- Every Popescu $(s, r)$-contractive operator on $\mathcal{CL}(X)$ is closed valued. -/
lemma IsClosedPopescuContractiveWith.isClosedValued {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) : IsClosedValued T := hT.1

/-- Nonnegativity $0 \le r$ of the contraction constant. -/
lemma IsClosedPopescuContractiveWith.r_nonneg {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) : 0 ≤ r := hT.2.1

/-- Strict bound $r < 1$ of the contraction constant. -/
lemma IsClosedPopescuContractiveWith.r_lt_one {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) : r < 1 := hT.2.2.1

/-- Parameter ordering $r \le s$ for `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`. -/
lemma IsClosedPopescuContractiveWith.r_le_s {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) : r ≤ s := hT.2.2.2.1

/-- Nonnegativity $0 \le s$ of the threshold parameter. -/
lemma IsClosedPopescuContractiveWith.s_nonneg {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) : 0 ≤ s := hT.r_nonneg.trans hT.r_le_s

/-- Conditional extended Hausdorff contraction inequality for
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`. -/
lemma IsClosedPopescuContractiveWith.hausdorffEDist_le_mul {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) {x y : X}
    (hxy : Metric.infEDist y (T x) ≤ ENNReal.ofReal s * edist y x) :
    Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal r * extMultivaluedCiricMax T x y :=
  hT.2.2.2.2 x y hxy

/-- Decreasing the threshold parameter from $s$ to $s' \in [r, s]$ preserves
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`. -/
theorem IsClosedPopescuContractiveWith.mono_left {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) {s' : ℝ} (hrs' : r ≤ s') (hs's : s' ≤ s) :
    IsClosedPopescuContractiveWith s' r T :=
  ⟨hT.isClosedValued, hT.r_nonneg, hT.r_lt_one, hrs', fun _ _ hxy ↦
    hT.hausdorffEDist_le_mul
      (hxy.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hs's) zero_le))⟩

/-- On closed-bounded-valued operators $T : X \to \mathcal{CB}(X)$, the extended
$\mathcal{CL}(X)$-level condition `IsClosedPopescuContractiveWith` is equivalent to the
real-valued condition `IsPopescuContractiveWith`. -/
theorem isClosedPopescuContractiveWith_iff_of_cb {s r : ℝ} {T : X → Set X}
    (hT : IsClosedBoundedValued T) :
    IsClosedPopescuContractiveWith s r T ↔ IsPopescuContractiveWith s r T := by
  rw [isClosedPopescuContractiveWith_iff, isPopescuContractiveWith_iff]
  refine and_congr ⟨fun _ ↦ hT, fun _ ↦ hT.isClosedValued⟩
    (and_congr_right fun hr₀ ↦ and_congr_right fun _ ↦ and_congr_right fun hrs ↦ ?_)
  have hs₀ : 0 ≤ s := hr₀.trans hrs
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr ?_ ?_
  · have hyx : Metric.infEDist y (T x) = ENNReal.ofReal (Metric.infDist y (T x)) :=
      (ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hT.nonempty x))).symm
    rw [hyx, edist_dist, ← ENNReal.ofReal_mul hs₀,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs₀ dist_nonneg)]
  · have hH :
        Metric.hausdorffEDist (T x) (T y) = ENNReal.ofReal (Metric.hausdorffDist (T x) (T y)) :=
      (ENNReal.ofReal_toReal (hT.hausdorffEDist_ne_top x y)).symm
    rw [hH, extMultivaluedCiricMax_eq_ofReal_multivaluedCiricMax (hT.nonempty x) (hT.nonempty y),
      ← ENNReal.ofReal_mul hr₀,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr₀ (Metric.multivaluedCiricMax_nonneg T x y))]

/-- Every Popescu $(s, r)$-contractive operator on $\mathcal{CB}(X)$ satisfies the
$\mathcal{CL}(X)$-level condition `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith`. -/
theorem IsPopescuContractiveWith.toClosed {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) : IsClosedPopescuContractiveWith s r T :=
  (isClosedPopescuContractiveWith_iff_of_cb hT.isClosedBoundedValued).mpr hT

/-- Every Nadler multivalued contraction with constant $L \in [0, 1)$ satisfies
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith s L T` for every $s \ge L$. -/
theorem isClosedPopescuContractiveWith_of_contraction {s L : ℝ} {T : X → Set X}
    (hT : Metric.IsMultivaluedContractionWith L T) (hLs : L ≤ s) :
    IsClosedPopescuContractiveWith s L T :=
  (isPopescuContractiveWith_of_contraction hT hLs).toClosed

end PopescuContractive

end Papers.arxiv_2209_03404
