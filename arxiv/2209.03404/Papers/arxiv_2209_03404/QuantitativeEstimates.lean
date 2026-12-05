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

public import Papers.arxiv_2209_03404.Defs

/-!
# Automatic Boundedness and Quantitative Proof Estimates

Section 2 quantitative estimates, singleton contraction inequalities, and automatic boundedness
results of Farshid Khojasteh, *"On the $(s,r)$-contractive multi-valued operator and affirmative
answers to an open question"* (`arXiv:2209.03404v1`), formalized inside
`Papers.arxiv_2209_03404` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- singleton contraction inequalities against a strict fixed point $z$ ($Tz = \{z\}$) and
  automatic $\mathcal{CB}(X)$ boundedness of nonempty-closed-valued Popescu $(s, r)$-contractive
  operators with $s \ge 1$ and $\mathrm{SFix}(T) \ne \emptyset$;
- step-by-step upper bounds on the extended and real Ćirić–Popescu gauges
  $\mathcal{M}_T^e(x, z)$ and $\mathcal{M}_T(x, z)$ around a strict fixed point $z$;
- quantitative Hausdorff residual bounds
  $\mathcal{H}(Tx, \{z\}) \le \frac{2r}{1 - r}\,\mathcal{H}(\{x\}, Tx)$, point-to-endpoint
  error bounds $d(x, z) \le \frac{1 + r}{1 - r}\,\mathcal{H}(\{x\}, Tx)$, and image Hausdorff
  convergence $\mathcal{H}_e(T(u_n), \{z\}) \to 0$.

## Main declarations

- `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith.hausdorffEDist_apply_singleton_le`,
  `Papers.arxiv_2209_03404.IsPopescuContractiveWith.hausdorffDist_apply_singleton_le`,
  `IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_of_ne_top`:
  contraction bounds against a strict fixed point on $\mathcal{CL}(X)$ and $\mathcal{CB}(X)$.
- `IsClosedPopescuContractiveWith.isClosedBoundedValued_of_nonemptyClosed`,
  `IsClosedPopescuContractiveWith.toPopescu_of_nonemptyClosed`,
  `IsClosedPopescuContractiveWith.isClosedBoundedValued_of_sfix_nonempty`,
  `IsClosedPopescuContractiveWith.toPopescu_of_sfix_nonempty`:
  automatic boundedness of nonempty-closed-valued $(s, r)$-contractive operators with $s \ge 1$.
- `Papers.arxiv_2209_03404.extMultivaluedCiricMax_le_edist_add_hausdorffEDist`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_eq_max_three_of_strictFixedPt`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_le_max_infDist_hausdorffDist`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_le_max_of_hausdorffEDist_ne_top`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_le_max_of_cb`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_le_dist_add_hausdorffDist`,
  `Papers.arxiv_2209_03404.multivaluedCiricMax_le_dist_add_hausdorffDist_of_cb`:
  Ćirić–Popescu gauge identities and bounds around a strict fixed point.
- `IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_div_mul`,
  `IsPopescuContractiveWith.hausdorffDist_apply_singleton_le_div_mul`,
  `IsClosedPopescuContractiveWith.dist_le_div_mul_hausdorffDist`,
  `IsPopescuContractiveWith.dist_le_div_mul_hausdorffDist`,
  `IsClosedPopescuContractiveWith.tendsto_hausdorffEDist_singleton_zero`,
  `IsPopescuContractiveWith.tendsto_hausdorffDist_singleton_zero`:
  quantitative error bounds and approximate-endpoint image convergence.

## Source correspondence

- Source file: `main.tex` (`arXiv:2209.03404v1`)
- Equation `(2.1)` (lines 190–193) and automatic boundedness:
  `IsClosedPopescuContractiveWith.hausdorffEDist_apply_singleton_le`,
  `IsPopescuContractiveWith.hausdorffDist_apply_singleton_le`,
  `IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_of_ne_top`,
  `IsClosedPopescuContractiveWith.isClosedBoundedValued_of_nonemptyClosed`,
  `IsClosedPopescuContractiveWith.toPopescu_of_nonemptyClosed`,
  `IsClosedPopescuContractiveWith.isClosedBoundedValued_of_sfix_nonempty`,
  `IsClosedPopescuContractiveWith.toPopescu_of_sfix_nonempty`
- Equation `(2.2)` (lines 195–202):
  `extMultivaluedCiricMax_le_edist_add_hausdorffEDist`,
  `multivaluedCiricMax_eq_max_three_of_strictFixedPt`,
  `multivaluedCiricMax_le_max_infDist_hausdorffDist`,
  `multivaluedCiricMax_le_max_of_hausdorffEDist_ne_top`,
  `multivaluedCiricMax_le_max_of_cb`,
  `multivaluedCiricMax_le_dist_add_hausdorffDist`,
  `multivaluedCiricMax_le_dist_add_hausdorffDist_of_cb`
- Equation `(2.3)` and line 209 (lines 204–210):
  `mul_dist_add_hausdorffDist_le`,
  `IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_mul_add`,
  `IsPopescuContractiveWith.hausdorffDist_apply_singleton_le_mul_add`,
  `IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_div_mul`,
  `IsPopescuContractiveWith.hausdorffDist_apply_singleton_le_div_mul`
- Equation `(2.4)` (lines 212–214):
  `IsClosedPopescuContractiveWith.tendsto_hausdorffEDist_singleton_zero`,
  `IsPopescuContractiveWith.tendsto_hausdorffDist_singleton_zero`
- Equation `(2.5)` (lines 216–218):
  `dist_le_hausdorffDist_singleton_add`,
  `dist_le_hausdorffDist_singleton_add_of_cb`,
  `IsClosedPopescuContractiveWith.dist_le_div_mul_hausdorffDist`,
  `IsPopescuContractiveWith.dist_le_div_mul_hausdorffDist`

## Formalization notes

The final equality displayed in Equation `(2.2)` (`main.tex:200`)
does not hold in general; the sharp additive estimate
`Papers.arxiv_2209_03404.multivaluedCiricMax_le_dist_add_hausdorffDist`
($\mathcal{M}_T(x, z) \le d(x, z) + \mathcal{H}(\{x\}, Tx)$) is proved in its place and supplies
the exact bound required for all subsequent estimates. See `Papers/arxiv_2209_03404/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2209_03404

open Filter Set
open scoped NNReal Topology ENNReal

/-! ### Singleton Contraction Estimate and Automatic Boundedness -/

section AutomaticBoundedness

variable {X : Type*} [PseudoMetricSpace X]

/-- Contraction against a strict fixed point $z$ ($Tz = \{z\}$) in $\mathbb{R}_{\ge 0}^\infty$:
if $T$ is Popescu $(s, r)$-contractive on $\mathcal{CL}(X)$ with $s \ge 1$, then
$\mathcal{H}_e(Tx, \{z\}) \le r\,\mathcal{M}_T^e(x, z)$ for every $x \in X$. -/
theorem IsClosedPopescuContractiveWith.hausdorffEDist_apply_singleton_le {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) (x : X) :
    Metric.hausdorffEDist (T x) {z} ≤ ENNReal.ofReal r * extMultivaluedCiricMax T x z := by
  have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
  have hcond : Metric.infEDist x (T z) ≤ ENNReal.ofReal s * edist x z := by
    rw [htz, Metric.infEDist_singleton]
    calc edist x z = 1 * edist x z := (one_mul _).symm
      _ ≤ ENNReal.ofReal s * edist x z := by
          gcongr
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs
  have hle := hT.hausdorffEDist_le_mul hcond
  rwa [htz, Metric.hausdorffEDist_comm, extMultivaluedCiricMax_comm] at hle

/-- Contraction against a strict fixed point $z$ ($Tz = \{z\}$) on $\mathcal{CB}(X)$: if $T$ is
Popescu $(s, r)$-contractive with $s \ge 1$, then
$\mathcal{H}(Tx, \{z\}) \le r\,\mathcal{M}_T(x, z)$ for every $x \in X$. -/
theorem IsPopescuContractiveWith.hausdorffDist_apply_singleton_le {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) (x : X) :
    Metric.hausdorffDist (T x) {z} ≤ r * multivaluedCiricMax T x z := by
  have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
  have hcond : Metric.infDist x (T z) ≤ s * dist x z := by
    rw [htz, Metric.infDist_singleton]
    calc dist x z = 1 * dist x z := (one_mul _).symm
      _ ≤ s * dist x z := mul_le_mul_of_nonneg_right hs dist_nonneg
  have hle : Metric.hausdorffDist (T z) (T x) ≤ r * Metric.multivaluedCiricMax T z x :=
    hT.hausdorffDist_le_mul hcond
  rwa [htz, Metric.hausdorffDist_comm, Metric.multivaluedCiricMax_comm] at hle

/-- Real-valued contraction against a strict fixed point $z$ for
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith` whenever
$\mathcal{H}_e(\{x\}, Tx) \ne \top$. -/
theorem IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_of_ne_top {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s) {z x : X}
    (hz : IsStrictMultivaluedFixedPt T z) (hfin : Metric.hausdorffEDist {x} (T x) ≠ ⊤) :
    Metric.hausdorffDist (T x) {z} ≤ r * multivaluedCiricMax T x z := by
  have hne_x : (T x).Nonempty :=
    Metric.nonempty_of_hausdorffEDist_ne_top (singleton_nonempty x) hfin
  have hed := hT.hausdorffEDist_apply_singleton_le hs hz x
  rw [extMultivaluedCiricMax_eq_ofReal_multivaluedCiricMax hne_x hz.nonempty,
    ← ENNReal.ofReal_mul hT.r_nonneg] at hed
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hT.r_nonneg (Metric.multivaluedCiricMax_nonneg T x z)) hed

/-- Automatic boundedness: if $T : X \to \mathcal{P}(X)$ is nonempty-closed valued, satisfies
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith s r T` with $s \ge 1$, and admits a strict
fixed point $z$, then $T$ is automatically closed-bounded valued ($T : X \to \mathcal{CB}(X)$). -/
theorem IsClosedPopescuContractiveWith.isClosedBoundedValued_of_nonemptyClosed {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T)
    (hT_ne : IsNonemptyClosedValued T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) :
    IsClosedBoundedValued T := by
  refine Metric.isClosedBoundedValued_iff.mpr fun x ↦ ?_
  have hfin : Metric.hausdorffEDist {z} (T x) ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]
    refine ne_top_of_le_ne_top ?_ (hT.hausdorffEDist_apply_singleton_le hs hz x)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (extMultivaluedCiricMax_ne_top (hT_ne.nonempty x) hz.nonempty)
  exact Metric.isClosedBounded_of_isClosed_of_hausdorffEDist_singleton_ne_top
    (hT_ne.isClosed x) hfin

/-- Every nonempty-closed-valued operator satisfying
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith s r T` with $s \ge 1$ and admitting a
strict fixed point $z$ satisfies `Papers.arxiv_2209_03404.IsPopescuContractiveWith s r T` on
$\mathcal{CB}(X)$. -/
theorem IsClosedPopescuContractiveWith.toPopescu_of_nonemptyClosed {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) (hT_ne : IsNonemptyClosedValued T) (hs : 1 ≤ s)
    {z : X} (hz : IsStrictMultivaluedFixedPt T z) :
    IsPopescuContractiveWith s r T :=
  (isClosedPopescuContractiveWith_iff_of_cb
    (hT.isClosedBoundedValued_of_nonemptyClosed hT_ne hs hz)).mp hT

/-- Automatic boundedness: if $T : X \to \mathcal{P}(X)$ on a pseudometric space is nonempty-closed
valued, satisfies `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith s r T` with $s \ge 1$,
and satisfies $\mathrm{SFix}(T) \ne \emptyset$, then $T$ is closed-bounded valued. -/
theorem IsClosedPopescuContractiveWith.isClosedBoundedValued_of_sfix_nonempty {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T)
    (hT_ne : IsNonemptyClosedValued T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsClosedBoundedValued T := by
  obtain ⟨z, hz⟩ := hne
  exact hT.isClosedBoundedValued_of_nonemptyClosed hT_ne hs
    (Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mp hz)

/-- If $T : X \to \mathcal{P}(X)$ on a pseudometric space is nonempty-closed valued, satisfies
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith s r T` with $s \ge 1$, and satisfies
$\mathrm{SFix}(T) \ne \emptyset$, then $T$ satisfies
`Papers.arxiv_2209_03404.IsPopescuContractiveWith s r T`. -/
theorem IsClosedPopescuContractiveWith.toPopescu_of_sfix_nonempty {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) (hT_ne : IsNonemptyClosedValued T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsPopescuContractiveWith s r T :=
  (isClosedPopescuContractiveWith_iff_of_cb
    (hT.isClosedBoundedValued_of_sfix_nonempty hT_ne hs hne)).mp hT

end AutomaticBoundedness

/-! ### Quantitative Proof Estimates Around a Strict Fixed Point -/

section QuantitativeEstimates

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- Extended Ćirić–Popescu upper bound around a strict fixed point $z$ ($Tz = \{z\}$):
$\mathcal{M}_T^e(x, z) \le d_e(x, z) + \mathcal{H}_e(\{x\}, Tx)$ in $\mathbb{R}_{\ge 0}^\infty$ for
all $x \in X$. -/
theorem extMultivaluedCiricMax_le_edist_add_hausdorffEDist {T : X → Set X} {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) (x : X) :
    extMultivaluedCiricMax T x z ≤ edist x z + Metric.hausdorffEDist {x} (T x) := by
  have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
  rw [extMultivaluedCiricMax_le_iff]
  refine ⟨le_self_add,
    (Metric.infEDist_le_hausdorffEDist_of_mem (mem_singleton x)).trans le_add_self, ?_, ?_⟩
  · rw [htz, Metric.infEDist_singleton, edist_self]
    exact zero_le
  · rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
    have h1 : Metric.infEDist x (T z) ≤ edist x z + Metric.hausdorffEDist {x} (T x) := by
      rw [htz, Metric.infEDist_singleton]
      exact le_self_add
    have h2 : Metric.infEDist z (T x) ≤ edist x z + Metric.hausdorffEDist {x} (T x) := by
      calc Metric.infEDist z (T x)
          ≤ Metric.hausdorffEDist {z} (T x) :=
            Metric.infEDist_le_hausdorffEDist_of_mem (mem_singleton z)
        _ ≤ Metric.hausdorffEDist {z} {x} + Metric.hausdorffEDist {x} (T x) :=
            Metric.hausdorffEDist_triangle
        _ = edist x z + Metric.hausdorffEDist {x} (T x) := by
            rw [Metric.hausdorffEDist_singleton, edist_comm]
    exact add_le_add h1 h2

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

private lemma hausdorffEDist_singleton_other_ne_top {x : X} {A : Set X} (z : X)
    (hfin : Metric.hausdorffEDist {x} A ≠ ⊤) : Metric.hausdorffEDist {z} A ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (Metric.hausdorffEDist_triangle (s := {z}) (t := {x}) (u := A))
  rw [Metric.hausdorffEDist_singleton]
  exact ENNReal.add_ne_top.mpr ⟨edist_ne_top z x, hfin⟩

/-- Three-term reduction of the Ćirić–Popescu gauge $\mathcal{M}_T(x, z)$ around a strict fixed
point $z$ ($Tz = \{z\}$):
$\mathcal{M}_T(x, z) = \max\bigl\{d(x, z),\; D(x, Tx),\;
\tfrac{1}{2}(D(x, Tz) + D(z, Tx))\bigr\}$. -/
theorem multivaluedCiricMax_eq_max_three_of_strictFixedPt {T : X → Set X} {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) (x : X) :
    multivaluedCiricMax T x z =
      max (dist x z) (max (Metric.infDist x (T x))
        ((Metric.infDist x (T z) + Metric.infDist z (T x)) / 2)) := by
  have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
  have hzz : Metric.infDist z (T z) = 0 := by
    rw [htz, Metric.infDist_singleton, dist_self]
  have havg : 0 ≤ (Metric.infDist x (T z) + Metric.infDist z (T x)) / 2 :=
    div_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg) zero_le_two
  rw [multivaluedCiricMax_apply, hzz, max_eq_right havg]

/-- Intermediate Hausdorff maximum bound on $\mathcal{M}_T(x, z)$ around a strict fixed point $z$
whenever $\mathcal{H}_e(\{x\}, Tx) \ne \top$:
$\mathcal{M}_T(x, z) \le \max\bigl\{d(x, z),\; \mathcal{H}(\{x\}, Tx),\;
\tfrac{1}{2}(d(x, z) + \mathcal{H}(\{z\}, Tx))\bigr\}$. -/
theorem multivaluedCiricMax_le_max_infDist_hausdorffDist {T : X → Set X} {z x : X}
    (hz : IsStrictMultivaluedFixedPt T z) (hfin : Metric.hausdorffEDist {x} (T x) ≠ ⊤) :
    multivaluedCiricMax T x z ≤
      max (dist x z) (max (Metric.hausdorffDist {x} (T x))
        ((dist x z + Metric.hausdorffDist {z} (T x)) / 2)) := by
  have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
  have hfin_z : Metric.hausdorffEDist {z} (T x) ≠ ⊤ :=
    hausdorffEDist_singleton_other_ne_top z hfin
  have hxT : Metric.infDist x (T x) ≤ Metric.hausdorffDist {x} (T x) :=
    Metric.infDist_le_hausdorffDist_of_mem (mem_singleton x) hfin
  have hzT : Metric.infDist z (T x) ≤ Metric.hausdorffDist {z} (T x) :=
    Metric.infDist_le_hausdorffDist_of_mem (mem_singleton z) hfin_z
  rw [multivaluedCiricMax_eq_max_three_of_strictFixedPt hz x, htz, Metric.infDist_singleton]
  gcongr

/-- Sharp three-term maximum bound on $\mathcal{M}_T(x, z)$ around a strict fixed point $z$
whenever $\mathcal{H}_e(\{x\}, Tx) \ne \top$:
$\mathcal{M}_T(x, z) \le \max\bigl\{d(x, z),\; \mathcal{H}(\{x\}, Tx),\;
\tfrac{1}{2}(2\,d(x, z) + \mathcal{H}(\{x\}, Tx))\bigr\}$. -/
theorem multivaluedCiricMax_le_max_of_hausdorffEDist_ne_top {T : X → Set X} {z x : X}
    (hz : IsStrictMultivaluedFixedPt T z) (hfin : Metric.hausdorffEDist {x} (T x) ≠ ⊤) :
    multivaluedCiricMax T x z ≤
      max (dist x z) (max (Metric.hausdorffDist {x} (T x))
        ((2 * dist x z + Metric.hausdorffDist {x} (T x)) / 2)) := by
  have htri : Metric.hausdorffDist {z} (T x) ≤ dist x z + Metric.hausdorffDist {x} (T x) := by
    calc Metric.hausdorffDist {z} (T x)
        ≤ Metric.hausdorffDist {z} {x} + Metric.hausdorffDist {x} (T x) := by
            refine Metric.hausdorffDist_triangle ?_
            rw [Metric.hausdorffEDist_singleton]
            exact edist_ne_top z x
      _ = dist x z + Metric.hausdorffDist {x} (T x) := by
          rw [Metric.hausdorffDist_singleton, dist_comm]
  refine (multivaluedCiricMax_le_max_infDist_hausdorffDist hz hfin).trans ?_
  rw [max_le_iff, max_le_iff]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (div_le_div_of_nonneg_right (by linarith) zero_le_two).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Sharp three-term maximum bound on $\mathcal{M}_T(x, z)$ around a strict fixed point $z$ when
$T(x) \in \mathcal{CB}(X)$. -/
theorem multivaluedCiricMax_le_max_of_cb {T : X → Set X} {z x : X}
    (hx : IsClosedBounded (T x)) (hz : IsStrictMultivaluedFixedPt T z) :
    multivaluedCiricMax T x z ≤
      max (dist x z) (max (Metric.hausdorffDist {x} (T x))
        ((2 * dist x z + Metric.hausdorffDist {x} (T x)) / 2)) :=
  multivaluedCiricMax_le_max_of_hausdorffEDist_ne_top hz (hx.hausdorffEDist_singleton_ne_top x)

/-- Additive upper bound $\mathcal{M}_T(x, z) \le d(x, z) + \mathcal{H}(\{x\}, Tx)$ around a strict
fixed point $z$ whenever $\mathcal{H}_e(\{x\}, Tx) \ne \top$. -/
theorem multivaluedCiricMax_le_dist_add_hausdorffDist {T : X → Set X} {z x : X}
    (hz : IsStrictMultivaluedFixedPt T z) (hfin : Metric.hausdorffEDist {x} (T x) ≠ ⊤) :
    multivaluedCiricMax T x z ≤ dist x z + Metric.hausdorffDist {x} (T x) := by
  refine (multivaluedCiricMax_le_max_of_hausdorffEDist_ne_top hz hfin).trans ?_
  rw [max_le_iff, max_le_iff]
  exact ⟨le_add_of_nonneg_right Metric.hausdorffDist_nonneg, le_add_of_nonneg_left dist_nonneg,
    by linarith [Metric.hausdorffDist_nonneg (s := {x}) (t := T x)]⟩

/-- Additive upper bound $\mathcal{M}_T(x, z) \le d(x, z) + \mathcal{H}(\{x\}, Tx)$ around a strict
fixed point $z$ when $T(x) \in \mathcal{CB}(X)$. -/
theorem multivaluedCiricMax_le_dist_add_hausdorffDist_of_cb {T : X → Set X} {z x : X}
    (hx : IsClosedBounded (T x)) (hz : IsStrictMultivaluedFixedPt T z) :
    multivaluedCiricMax T x z ≤ dist x z + Metric.hausdorffDist {x} (T x) :=
  multivaluedCiricMax_le_dist_add_hausdorffDist hz (hx.hausdorffEDist_singleton_ne_top x)

/-- Hausdorff triangle bound $d(x, z) \le \mathcal{H}(\{x\}, A) + \mathcal{H}(A, \{z\})$ whenever
$\mathcal{H}_e(\{x\}, A) \ne \top$. -/
theorem dist_le_hausdorffDist_singleton_add {x z : X} {A : Set X}
    (hfin : Metric.hausdorffEDist {x} A ≠ ⊤) :
    dist x z ≤ Metric.hausdorffDist {x} A + Metric.hausdorffDist A {z} := by
  simpa only [Metric.hausdorffDist_singleton] using
    Metric.hausdorffDist_triangle (s := {x}) (t := A) (u := {z}) hfin

/-- Hausdorff triangle bound $d(x, z) \le \mathcal{H}(\{x\}, A) + \mathcal{H}(A, \{z\})$ for
$A \in \mathcal{CB}(X)$. -/
theorem dist_le_hausdorffDist_singleton_add_of_cb {x z : X} {A : Set X}
    (hA : IsClosedBounded A) :
    dist x z ≤ Metric.hausdorffDist {x} A + Metric.hausdorffDist A {z} :=
  dist_le_hausdorffDist_singleton_add (hA.hausdorffEDist_singleton_ne_top x)

/-- Scaled triangle estimate
$r\,(d(x, z) + \mathcal{H}(\{x\}, A)) \le r\,(\mathcal{H}(\{z\}, A) + 2\,\mathcal{H}(\{x\}, A))$
for $r \ge 0$ whenever $\mathcal{H}_e(\{x\}, A) \ne \top$. -/
theorem mul_dist_add_hausdorffDist_le {r : ℝ} (hr : 0 ≤ r) {x z : X} {A : Set X}
    (hfin : Metric.hausdorffEDist {x} A ≠ ⊤) :
    r * (dist x z + Metric.hausdorffDist {x} A) ≤
      r * (Metric.hausdorffDist {z} A + 2 * Metric.hausdorffDist {x} A) := by
  have htri := dist_le_hausdorffDist_singleton_add (z := z) hfin
  rw [Metric.hausdorffDist_comm (s := A) (t := {z})] at htri
  exact mul_le_mul_of_nonneg_left (by linarith) hr

/-- First contraction estimate $\mathcal{H}(Tx, \{z\}) \le r\,(d(x, z) + \mathcal{H}(\{x\}, Tx))$
for `Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith` with $s \ge 1$ whenever
$\mathcal{H}_e(\{x\}, Tx) \ne \top$. -/
theorem IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_mul_add {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s) {z x : X}
    (hz : IsStrictMultivaluedFixedPt T z) (hfin : Metric.hausdorffEDist {x} (T x) ≠ ⊤) :
    Metric.hausdorffDist (T x) {z} ≤ r * (dist x z + Metric.hausdorffDist {x} (T x)) :=
  (hT.hausdorffDist_apply_singleton_le_of_ne_top hs hz hfin).trans
    (mul_le_mul_of_nonneg_left
      (multivaluedCiricMax_le_dist_add_hausdorffDist hz hfin) hT.r_nonneg)

/-- First contraction estimate $\mathcal{H}(Tx, \{z\}) \le r\,(d(x, z) + \mathcal{H}(\{x\}, Tx))$
for `Papers.arxiv_2209_03404.IsPopescuContractiveWith` with $s \ge 1$. -/
theorem IsPopescuContractiveWith.hausdorffDist_apply_singleton_le_mul_add {s r : ℝ}
    {T : X → Set X} (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) (x : X) :
    Metric.hausdorffDist (T x) {z} ≤ r * (dist x z + Metric.hausdorffDist {x} (T x)) :=
  hT.toClosed.hausdorffDist_apply_singleton_le_mul_add hs hz
    (hT.isClosedBoundedValued.hausdorffEDist_singleton_ne_top x)

/-- Quantitative Hausdorff residual bound
$\mathcal{H}(Tx, \{z\}) \le \frac{2r}{1 - r}\,\mathcal{H}(\{x\}, Tx)$ for
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith` with $s \ge 1$ whenever
$\mathcal{H}_e(\{x\}, Tx) \ne \top$. -/
theorem IsClosedPopescuContractiveWith.hausdorffDist_apply_singleton_le_div_mul {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s) {z x : X}
    (hz : IsStrictMultivaluedFixedPt T z) (hfin : Metric.hausdorffEDist {x} (T x) ≠ ⊤) :
    Metric.hausdorffDist (T x) {z} ≤ 2 * r / (1 - r) * Metric.hausdorffDist {x} (T x) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hT.r_lt_one
  have hstep : Metric.hausdorffDist (T x) {z} ≤
      r * (Metric.hausdorffDist {z} (T x) + 2 * Metric.hausdorffDist {x} (T x)) :=
    (hT.hausdorffDist_apply_singleton_le_mul_add hs hz hfin).trans
      (mul_dist_add_hausdorffDist_le hT.r_nonneg hfin)
  rw [Metric.hausdorffDist_comm (s := {z}) (t := T x)] at hstep
  rw [div_mul_eq_mul_div, le_div_iff₀ h1r]
  linarith

/-- Quantitative Hausdorff residual bound
$\mathcal{H}(Tx, \{z\}) \le \frac{2r}{1 - r}\,\mathcal{H}(\{x\}, Tx)$ for
`Papers.arxiv_2209_03404.IsPopescuContractiveWith` with $s \ge 1$. -/
theorem IsPopescuContractiveWith.hausdorffDist_apply_singleton_le_div_mul {s r : ℝ}
    {T : X → Set X} (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) (x : X) :
    Metric.hausdorffDist (T x) {z} ≤ 2 * r / (1 - r) * Metric.hausdorffDist {x} (T x) :=
  hT.toClosed.hausdorffDist_apply_singleton_le_div_mul hs hz
    (hT.isClosedBoundedValued.hausdorffEDist_singleton_ne_top x)

/-- Quantitative point-to-endpoint error bound
$d(x, z) \le \frac{1 + r}{1 - r}\,\mathcal{H}(\{x\}, Tx)$ for
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith` with $s \ge 1$ whenever
$\mathcal{H}_e(\{x\}, Tx) \ne \top$. -/
theorem IsClosedPopescuContractiveWith.dist_le_div_mul_hausdorffDist {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s) {z x : X}
    (hz : IsStrictMultivaluedFixedPt T z) (hfin : Metric.hausdorffEDist {x} (T x) ≠ ⊤) :
    dist x z ≤ (1 + r) / (1 - r) * Metric.hausdorffDist {x} (T x) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hT.r_lt_one
  have htri : dist x z ≤ Metric.hausdorffDist {x} (T x) + Metric.hausdorffDist (T x) {z} :=
    dist_le_hausdorffDist_singleton_add hfin
  have hH : Metric.hausdorffDist (T x) {z} ≤
      2 * r / (1 - r) * Metric.hausdorffDist {x} (T x) :=
    hT.hausdorffDist_apply_singleton_le_div_mul hs hz hfin
  have hid : 1 + 2 * r / (1 - r) = (1 + r) / (1 - r) := by
    rw [one_add_div h1r.ne']
    congr 1
    ring
  calc dist x z
      ≤ Metric.hausdorffDist {x} (T x) +
          2 * r / (1 - r) * Metric.hausdorffDist {x} (T x) := by linarith
    _ = (1 + 2 * r / (1 - r)) * Metric.hausdorffDist {x} (T x) := by ring
    _ = (1 + r) / (1 - r) * Metric.hausdorffDist {x} (T x) := by rw [hid]

/-- Quantitative point-to-endpoint error bound
$d(x, z) \le \frac{1 + r}{1 - r}\,\mathcal{H}(\{x\}, Tx)$ for
`Papers.arxiv_2209_03404.IsPopescuContractiveWith` with $s \ge 1$. -/
theorem IsPopescuContractiveWith.dist_le_div_mul_hausdorffDist {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) (x : X) :
    dist x z ≤ (1 + r) / (1 - r) * Metric.hausdorffDist {x} (T x) :=
  hT.toClosed.dist_le_div_mul_hausdorffDist hs hz
    (hT.isClosedBoundedValued.hausdorffEDist_singleton_ne_top x)

/-- Image Hausdorff convergence $\lim_{n \to \infty} \mathcal{H}_e(T(u_n), \{z\}) = 0$ along any
approximate-endpoint sequence $\mathcal{H}_e(\{u_n\}, T(u_n)) \to 0$ for
`Papers.arxiv_2209_03404.IsClosedPopescuContractiveWith` with $s \ge 1$. -/
theorem IsClosedPopescuContractiveWith.tendsto_hausdorffEDist_singleton_zero {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) {u : ℕ → X}
    (ht : Filter.Tendsto (fun n ↦ Metric.hausdorffEDist {u n} (T (u n))) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (T (u n)) {z}) Filter.atTop (nhds 0) := by
  have hfin : ∀ᶠ n in atTop, Metric.hausdorffEDist {u n} (T (u n)) ≠ ⊤ :=
    (ht.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).mono fun _ hn ↦ hn.ne
  have ht_real : Tendsto (fun n ↦ Metric.hausdorffDist {u n} (T (u n))) atTop (𝓝 0) :=
    (Metric.tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero hfin).mp ht
  have hrhs :
      Tendsto (fun n ↦ 2 * r / (1 - r) * Metric.hausdorffDist {u n} (T (u n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * r / (1 - r))).mul ht_real
  have ht_z : Tendsto (fun n ↦ Metric.hausdorffDist (T (u n)) {z}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
      (hfin.mono fun _ hn ↦ hT.hausdorffDist_apply_singleton_le_div_mul hs hz hn)
  have hfin_z : ∀ᶠ n in atTop, Metric.hausdorffEDist (T (u n)) {z} ≠ ⊤ :=
    hfin.mono fun n hn ↦ by
      rw [Metric.hausdorffEDist_comm]
      exact hausdorffEDist_singleton_other_ne_top z hn
  exact (Metric.tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero hfin_z).mpr ht_z

/-- Image Hausdorff convergence $\lim_{n \to \infty} \mathcal{H}(T(u_n), \{z\}) = 0$ along any
approximate-endpoint sequence $\mathcal{H}(\{u_n\}, T(u_n)) \to 0$ for
`Papers.arxiv_2209_03404.IsPopescuContractiveWith` with $s \ge 1$. -/
theorem IsPopescuContractiveWith.tendsto_hausdorffDist_singleton_zero {s r : ℝ}
    {T : X → Set X} (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) {u : ℕ → X}
    (ht : Filter.Tendsto (fun n ↦ Metric.hausdorffDist {u n} (T (u n))) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffDist (T (u n)) {z}) Filter.atTop (nhds 0) := by
  have hrhs :
      Tendsto (fun n ↦ 2 * r / (1 - r) * Metric.hausdorffDist {u n} (T (u n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * r / (1 - r))).mul ht
  exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
    (fun n ↦ hT.hausdorffDist_apply_singleton_le_div_mul hs hz (u n)) hrhs

end PseudoMetric

end QuantitativeEstimates

end Papers.arxiv_2209_03404
