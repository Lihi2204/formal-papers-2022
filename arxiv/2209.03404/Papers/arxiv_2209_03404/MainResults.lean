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
public import Papers.arxiv_2209_03404.QuantitativeEstimates
public import Papers.arxiv_2209_03404.Witnesses

/-!
# Affirmative Answer to Popescu's Open Question and General $s \ge 1$ Theorems

Main fixed-point uniqueness and Pompeiu–Hausdorff endpoint well-posedness theorems of Farshid
Khojasteh, *"On the $(s,r)$-contractive multi-valued operator and affirmative answers to an open
question"* (`arXiv:2209.03404v1`), inside `Papers.arxiv_2209_03404` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Khojasteh's Affirmative Answer to Popescu's Open Question** at the critical threshold $s = 1$
  on $\mathcal{CL}(X)$ (`IsClosedPopescuContractiveWith`) and $\mathcal{CB}(X)$
  (`IsPopescuContractiveWith`): every $(1, r)$-contractive multi-valued operator $T$ admitting
  a strict fixed point satisfies $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$ and has an
  endpoint well-posed fixed-point problem with respect to the Pompeiu–Hausdorff distance (both
  globally on $X$ and on every subset $Y \subseteq X$);
- **Popescu's General $s \ge 1$ Theorem** (`popescu_fixedPoints_and_wellPosed` on
  `IsClosedPopescuContractiveWith` and `IsPopescuContractiveWith`), together with unified $s \ge 1$
  well-posedness deduced via threshold monotonicity;
- **Unconditional Non-Degenerate Joint-Hypothesis Witnesses**:
  `nonvacuity_open_question_cl_and_cb` on $\mathbb{R} \times \mathbb{R}$ and
  `nonvacuity_popescu_theorem_cl_and_cb` on $\mathbb{R}$.

Metric completeness is not needed once $\mathrm{SFix}(T) \ne \emptyset$ is assumed, so all main
theorems are stated on general `[MetricSpace X]` (which applies directly to complete metric
spaces).

## Main declarations

- `IsClosedPopescuContractiveWith.answer_open_question`,
  `IsClosedPopescuContractiveWith.answer_open_question_on`,
  `IsPopescuContractiveWith.answer_open_question`,
  `IsPopescuContractiveWith.answer_open_question_on`: affirmative answers to Popescu's Open
  Question at $s = 1$ on $\mathcal{CL}(X)$ and $\mathcal{CB}(X)$.
- `IsClosedPopescuContractiveWith.popescu_fixedPoints_and_wellPosed`,
  `IsPopescuContractiveWith.popescu_fixedPoints_and_wellPosed`: Popescu's general $s \ge 1$
  fixed-point uniqueness and endpoint well-posedness theorem on $\mathcal{CL}(X)$ and
  $\mathcal{CB}(X)$.
- `nonvacuity_open_question_cl_and_cb`, `nonvacuity_popescu_theorem_cl_and_cb`: unconditional
  non-degenerate joint-hypothesis witnesses instantiating both main theorems.

## Source correspondence

- Source: `main.tex` (`arXiv:2209.03404v1`)
- Theorem 1.6 (Open Question) and Theorem 2.1 (lines 164–185):
  `IsClosedPopescuContractiveWith.multivaluedFixedPoints_eq_singleton`,
  `IsClosedPopescuContractiveWith.strictMultivaluedFixedPoints_eq_singleton`,
  `IsClosedPopescuContractiveWith.exists_fixedPoints_eq_singleton`,
  `IsClosedPopescuContractiveWith.multivaluedFixedPoints_eq_sfix`,
  `IsClosedPopescuContractiveWith.wellPosed_of_strictFixedPt`,
  `IsClosedPopescuContractiveWith.isMultivaluedWellPosed`,
  `IsClosedPopescuContractiveWith.isMultivaluedWellPosedOn`,
  `IsClosedPopescuContractiveWith.answer_open_question`,
  `IsClosedPopescuContractiveWith.answer_open_question_on`,
  `IsPopescuContractiveWith.multivaluedFixedPoints_eq_singleton`,
  `IsPopescuContractiveWith.strictMultivaluedFixedPoints_eq_singleton`,
  `IsPopescuContractiveWith.exists_fixedPoints_eq_singleton`,
  `IsPopescuContractiveWith.multivaluedFixedPoints_eq_sfix`,
  `IsPopescuContractiveWith.wellPosed_of_strictFixedPt`,
  `IsPopescuContractiveWith.isMultivaluedWellPosed`,
  `IsPopescuContractiveWith.isMultivaluedWellPosedOn`,
  `IsPopescuContractiveWith.answer_open_question`,
  `IsPopescuContractiveWith.answer_open_question_on`
- Theorem 1.5 (Popescu, Theorem 4.4, lines 144–155):
  `IsClosedPopescuContractiveWith.exists_fixedPoints_eq_singleton_of_one_le`,
  `IsClosedPopescuContractiveWith.isMultivaluedWellPosed_of_one_le`,
  `IsClosedPopescuContractiveWith.isMultivaluedWellPosed_of_one_lt`,
  `IsClosedPopescuContractiveWith.isMultivaluedWellPosedOn_of_one_lt`,
  `IsClosedPopescuContractiveWith.popescu_fixedPoints_and_wellPosed`,
  `IsPopescuContractiveWith.exists_fixedPoints_eq_singleton_of_one_le`,
  `IsPopescuContractiveWith.isMultivaluedWellPosed_of_one_le`,
  `IsPopescuContractiveWith.isMultivaluedWellPosed_of_one_lt`,
  `IsPopescuContractiveWith.isMultivaluedWellPosedOn_of_one_lt`,
  `IsPopescuContractiveWith.popescu_fixedPoints_and_wellPosed`

## Formalization notes

See `Papers/arxiv_2209_03404/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2209_03404/Witnesses.lean` for the intermediate proof-display discrepancy in
Equation `(2.2)` (`main.tex:200`) and `multivaluedCiricMax_le_dist_add_hausdorffDist`.
-/

public section

namespace Papers.arxiv_2209_03404

open Filter Set
open scoped NNReal Topology ENNReal

/-! ### Khojasteh's Affirmative Answer to Popescu's Open Question ($s = 1$) -/

section OpenQuestionCL

variable {X : Type*} [MetricSpace X]

/-- For a $(1, r)$-contractive multi-valued operator $T$ on $\mathcal{CL}(X)$ admitting a strict
fixed point $z$ ($Tz = \{z\}$), $z$ is the unique fixed point of $T$: $\mathrm{Fix}(T) = \{z\}$. -/
theorem IsClosedPopescuContractiveWith.multivaluedFixedPoints_eq_singleton {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) :
    multivaluedFixedPoints T = {z} := by
  ext w
  rw [Function.mem_multivaluedFixedPoints, mem_singleton_iff]
  constructor
  · intro hw
    have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
    have h1 : edist w z ≤ Metric.hausdorffEDist (T w) {z} := by
      simpa only [Metric.infEDist_singleton] using
        Metric.infEDist_le_hausdorffEDist_of_mem (t := {z}) hw
    have h2 : Metric.hausdorffEDist (T w) {z} ≤ ENNReal.ofReal r * extMultivaluedCiricMax T w z :=
      hT.hausdorffEDist_apply_singleton_le le_rfl hz w
    have hM : extMultivaluedCiricMax T w z ≤ edist w z := by
      simp only [extMultivaluedCiricMax_le_iff, Metric.infEDist_zero_of_mem hw, htz,
        Metric.infEDist_singleton, edist_self]
      refine ⟨le_rfl, zero_le, zero_le, ?_⟩
      rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
      have hzw : Metric.infEDist z (T w) ≤ edist w z := by
        rw [edist_comm]
        exact Metric.infEDist_le_edist_of_mem hw
      exact add_le_add le_rfl hzw
    have hed : edist w z ≤ ENNReal.ofReal r * edist w z :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left hM zero_le))
    rw [edist_dist, ← ENNReal.ofReal_mul hT.r_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.r_nonneg dist_nonneg)] at hed
    by_contra hne
    have hpos : 0 < dist w z := dist_pos.mpr hne
    linarith [mul_lt_mul_of_pos_right hT.r_lt_one hpos]
  · rintro rfl
    exact Function.isMultivaluedFixedPt_iff.mp hz.isMultivaluedFixedPt

/-- For a $(1, r)$-contractive multi-valued operator $T$ on $\mathcal{CL}(X)$ admitting a strict
fixed point $z$, $\mathrm{SFix}(T) = \{z\}$. -/
theorem IsClosedPopescuContractiveWith.strictMultivaluedFixedPoints_eq_singleton {r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith 1 r T) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) :
    strictMultivaluedFixedPoints T = {z} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · exact (Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T).trans_eq
      (hT.multivaluedFixedPoints_eq_singleton hz)
  · exact Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr hz

/-- If a closed-valued multi-valued operator $T : X \to \mathcal{P}(X)$ on a metric space is
Popescu $(1, r)$-contractive (`IsClosedPopescuContractiveWith 1 r T`) and satisfies
$\mathrm{SFix}(T) \ne \emptyset$, then there exists $z \in X$ such that
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$. -/
theorem IsClosedPopescuContractiveWith.exists_fixedPoints_eq_singleton {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    ∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z} := by
  obtain ⟨z, hz⟩ := hne
  have hsz := Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mp hz
  exact ⟨z, hT.multivaluedFixedPoints_eq_singleton hsz,
    hT.strictMultivaluedFixedPoints_eq_singleton hsz⟩

/-- If a closed-valued multi-valued operator $T : X \to \mathcal{P}(X)$ on a metric space satisfies
`IsClosedPopescuContractiveWith 1 r T` and $\mathrm{SFix}(T) \ne \emptyset$, then its fixed-point
set coincides with its strict fixed-point set: $\mathrm{Fix}(T) = \mathrm{SFix}(T)$. -/
theorem IsClosedPopescuContractiveWith.multivaluedFixedPoints_eq_sfix {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    multivaluedFixedPoints T = strictMultivaluedFixedPoints T := by
  obtain ⟨z, hfix, hsfix⟩ := hT.exists_fixedPoints_eq_singleton hne
  exact hfix.trans hsfix.symm

/-- If a closed-valued multi-valued operator $T : X \to \mathcal{P}(X)$ on a metric space satisfies
`IsClosedPopescuContractiveWith 1 r T` and admits a strict fixed point $z$ ($Tz = \{z\}$), then
the fixed-point problem for $T$ is well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsClosedPopescuContractiveWith.wellPosed_of_strictFixedPt {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T) {z : X}
    (hz : IsStrictMultivaluedFixedPt T z) :
    IsMultivaluedWellPosed T := by
  refine Metric.isMultivaluedWellPosed_iff.mpr ?_
  refine ⟨z, hT.strictMultivaluedFixedPoints_eq_singleton hz, fun u ht ↦ ?_⟩
  have hfin : ∀ᶠ n in atTop, Metric.hausdorffEDist {u n} (T (u n)) ≠ ⊤ :=
    (ht.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).mono fun _ hn ↦ hn.ne
  have ht_real : Tendsto (fun n ↦ Metric.hausdorffDist {u n} (T (u n))) atTop (𝓝 0) :=
    (Metric.tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero hfin).mp ht
  have hrhs :
      Tendsto (fun n ↦ (1 + r) / (1 - r) * Metric.hausdorffDist {u n} (T (u n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1 + r) / (1 - r))).mul ht_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ dist_nonneg)
    (hfin.mono fun _ hn ↦ hT.dist_le_div_mul_hausdorffDist le_rfl hz hn)

/-- Affirmative resolution of Popescu's Open Question on $\mathcal{CL}(X)$: if a closed-valued
multi-valued operator $T : X \to \mathcal{P}(X)$ on a metric space satisfies
`IsClosedPopescuContractiveWith 1 r T` and $\mathrm{SFix}(T) \ne \emptyset$, then the fixed-point
problem for $T$ is well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsClosedPopescuContractiveWith.isMultivaluedWellPosed {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsMultivaluedWellPosed T := by
  obtain ⟨z, hz⟩ := hne
  exact hT.wellPosed_of_strictFixedPt
    (Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mp hz)

/-- If a closed-valued multi-valued operator $T : X \to \mathcal{P}(X)$ on a metric space satisfies
`IsClosedPopescuContractiveWith 1 r T` and $\mathrm{SFix}(T) \ne \emptyset$, then for every subset
$Y \subseteq X$ the fixed-point problem for $T$ is well-posed on $Y$ with respect to the
Pompeiu–Hausdorff distance. -/
theorem IsClosedPopescuContractiveWith.isMultivaluedWellPosedOn {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) (Y : Set X) :
    IsMultivaluedWellPosedOn Y T :=
  (hT.isMultivaluedWellPosed hne).isMultivaluedWellPosedOn Y

/-- **Khojasteh's Affirmative Answer to Popescu's Open Question** (on $\mathcal{CL}(X)$): for every
$(1, r)$-contractive multi-valued operator $T : X \to \mathcal{CL}(X)$ on a metric space with
$\mathrm{SFix}(T) \ne \emptyset$, there exists $z \in X$ with
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$ and the fixed-point problem for $T$ is well-posed with
respect to the Pompeiu–Hausdorff distance. -/
theorem IsClosedPopescuContractiveWith.answer_open_question {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    (∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z}) ∧
      IsMultivaluedWellPosed T :=
  ⟨hT.exists_fixedPoints_eq_singleton hne, hT.isMultivaluedWellPosed hne⟩

/-- **Khojasteh's Affirmative Answer to Popescu's Open Question** on arbitrary $Y \subseteq X$
(on $\mathcal{CL}(X)$): for every $(1, r)$-contractive multi-valued operator $T$ with
$\mathrm{SFix}(T) \ne \emptyset$ and every $Y \subseteq X$,
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$ and $T$ is endpoint well-posed on $Y$. -/
theorem IsClosedPopescuContractiveWith.answer_open_question_on {r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith 1 r T)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) (Y : Set X) :
    (∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z}) ∧
      IsMultivaluedWellPosedOn Y T :=
  ⟨hT.exists_fixedPoints_eq_singleton hne, hT.isMultivaluedWellPosedOn hne Y⟩

end OpenQuestionCL

section OpenQuestionCB

variable {X : Type*} [MetricSpace X]

/-- For a $(1, r)$-contractive multi-valued operator $T$ on $\mathcal{CB}(X)$ admitting a strict
fixed point $z$ ($Tz = \{z\}$), $\mathrm{Fix}(T) = \{z\}$. -/
theorem IsPopescuContractiveWith.multivaluedFixedPoints_eq_singleton {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) {z : X} (hz : IsStrictMultivaluedFixedPt T z) :
    multivaluedFixedPoints T = {z} :=
  hT.toClosed.multivaluedFixedPoints_eq_singleton hz

/-- For a $(1, r)$-contractive multi-valued operator $T$ on $\mathcal{CB}(X)$ admitting a strict
fixed point $z$ ($Tz = \{z\}$), $\mathrm{SFix}(T) = \{z\}$. -/
theorem IsPopescuContractiveWith.strictMultivaluedFixedPoints_eq_singleton {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) {z : X} (hz : IsStrictMultivaluedFixedPt T z) :
    strictMultivaluedFixedPoints T = {z} :=
  hT.toClosed.strictMultivaluedFixedPoints_eq_singleton hz

/-- If $T : X \to \mathcal{P}(X)$ on a metric space satisfies `IsPopescuContractiveWith 1 r T` and
$\mathrm{SFix}(T) \ne \emptyset$, then $\exists z \in X$,
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$. -/
theorem IsPopescuContractiveWith.exists_fixedPoints_eq_singleton {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    ∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z} :=
  hT.toClosed.exists_fixedPoints_eq_singleton hne

/-- If $T : X \to \mathcal{P}(X)$ on a metric space satisfies `IsPopescuContractiveWith 1 r T` and
$\mathrm{SFix}(T) \ne \emptyset$, then $\mathrm{Fix}(T) = \mathrm{SFix}(T)$. -/
theorem IsPopescuContractiveWith.multivaluedFixedPoints_eq_sfix {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    multivaluedFixedPoints T = strictMultivaluedFixedPoints T :=
  hT.toClosed.multivaluedFixedPoints_eq_sfix hne

/-- If $T : X \to \mathcal{P}(X)$ on a metric space satisfies `IsPopescuContractiveWith 1 r T` and
admits a strict fixed point $z$, then the fixed-point problem for $T$ is endpoint well-posed. -/
theorem IsPopescuContractiveWith.wellPosed_of_strictFixedPt {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) {z : X} (hz : IsStrictMultivaluedFixedPt T z) :
    IsMultivaluedWellPosed T :=
  hT.toClosed.wellPosed_of_strictFixedPt hz

/-- Affirmative resolution of Popescu's Open Question on $\mathcal{CB}(X)$: if
$T$ satisfies `IsPopescuContractiveWith 1 r T` and $\mathrm{SFix}(T) \ne \emptyset$, then $T$ is
endpoint well-posed. -/
theorem IsPopescuContractiveWith.isMultivaluedWellPosed {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsMultivaluedWellPosed T :=
  hT.toClosed.isMultivaluedWellPosed hne

/-- If $T$ satisfies `IsPopescuContractiveWith 1 r T` and $\mathrm{SFix}(T) \ne \emptyset$, then
for every $Y \subseteq X$ the fixed-point problem for $T$ is endpoint well-posed on $Y$. -/
theorem IsPopescuContractiveWith.isMultivaluedWellPosedOn {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) (hne : (strictMultivaluedFixedPoints T).Nonempty)
    (Y : Set X) :
    IsMultivaluedWellPosedOn Y T :=
  hT.toClosed.isMultivaluedWellPosedOn hne Y

/-- **Khojasteh's Affirmative Answer to Popescu's Open Question** (on $\mathcal{CB}(X)$): for every
$(1, r)$-contractive multi-valued operator $T : X \to \mathcal{CB}(X)$ on a metric space with
$\mathrm{SFix}(T) \ne \emptyset$, there exists $z \in X$ with
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$ and $T$ is endpoint well-posed with respect to
$\mathcal{H}$. -/
theorem IsPopescuContractiveWith.answer_open_question {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    (∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z}) ∧
      IsMultivaluedWellPosed T :=
  hT.toClosed.answer_open_question hne

/-- **Khojasteh's Affirmative Answer to Popescu's Open Question** on arbitrary $Y \subseteq X$
(on $\mathcal{CB}(X)$): for every $(1, r)$-contractive multi-valued operator $T$ with
$\mathrm{SFix}(T) \ne \emptyset$ and every $Y \subseteq X$,
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$ and $T$ is endpoint well-posed on $Y$. -/
theorem IsPopescuContractiveWith.answer_open_question_on {r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith 1 r T) (hne : (strictMultivaluedFixedPoints T).Nonempty)
    (Y : Set X) :
    (∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z}) ∧
      IsMultivaluedWellPosedOn Y T :=
  hT.toClosed.answer_open_question_on hne Y

end OpenQuestionCB

/-! ### Popescu's General $s \ge 1$ Fixed-Point and Well-Posedness Theorem -/

section PopescuGeneralS

variable {X : Type*} [MetricSpace X]

/-- Popescu's fixed-point uniqueness theorem on $\mathcal{CL}(X)$ for $s \ge 1$: if
$T$ satisfies `IsClosedPopescuContractiveWith s r T` with $s \ge 1$ and
$\mathrm{SFix}(T) \ne \emptyset$, then $\exists z \in X$,
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$. -/
theorem IsClosedPopescuContractiveWith.exists_fixedPoints_eq_singleton_of_one_le {s r : ℝ}
    {T : X → Set X} (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    ∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z} :=
  (hT.mono_left hT.r_lt_one.le hs).exists_fixedPoints_eq_singleton hne

/-- Unified $s \ge 1$ endpoint well-posedness on $\mathcal{CL}(X)$: if $T$ satisfies
`IsClosedPopescuContractiveWith s r T` with $s \ge 1$ and $\mathrm{SFix}(T) \ne \emptyset$, then
$T$ is endpoint well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsClosedPopescuContractiveWith.isMultivaluedWellPosed_of_one_le {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsMultivaluedWellPosed T :=
  (hT.mono_left hT.r_lt_one.le hs).isMultivaluedWellPosed hne

/-- Popescu's $s > 1$ endpoint well-posedness theorem on $\mathcal{CL}(X)$: if $T$ satisfies
`IsClosedPopescuContractiveWith s r T` with $s > 1$ and $\mathrm{SFix}(T) \ne \emptyset$, then
$T$ is endpoint well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsClosedPopescuContractiveWith.isMultivaluedWellPosed_of_one_lt {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 < s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsMultivaluedWellPosed T :=
  hT.isMultivaluedWellPosed_of_one_le hs.le hne

/-- If $T$ satisfies `IsClosedPopescuContractiveWith s r T` with $s > 1$ and
$\mathrm{SFix}(T) \ne \emptyset$, then for every $Y \subseteq X$ the fixed-point problem for
$T$ is endpoint well-posed on $Y$ with respect to $\mathcal{H}$. -/
theorem IsClosedPopescuContractiveWith.isMultivaluedWellPosedOn_of_one_lt {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 < s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) (Y : Set X) :
    IsMultivaluedWellPosedOn Y T :=
  (hT.isMultivaluedWellPosed_of_one_lt hs hne).isMultivaluedWellPosedOn Y

/-- **Popescu's Fixed-Point and Well-Posedness Theorem** (on $\mathcal{CL}(X)$): if $T$ satisfies
`IsClosedPopescuContractiveWith s r T` with $s \ge 1$ and $\mathrm{SFix}(T) \ne \emptyset$, then
$\exists z \in X$ with $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$, and whenever $s > 1$ the
fixed-point problem for $T$ is endpoint well-posed with respect to $\mathcal{H}$. -/
theorem IsClosedPopescuContractiveWith.popescu_fixedPoints_and_wellPosed {s r : ℝ} {T : X → Set X}
    (hT : IsClosedPopescuContractiveWith s r T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    (∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z}) ∧
      (1 < s → IsMultivaluedWellPosed T) :=
  ⟨hT.exists_fixedPoints_eq_singleton_of_one_le hs hne,
    fun hs_gt ↦ hT.isMultivaluedWellPosed_of_one_lt hs_gt hne⟩

/-- Popescu's fixed-point uniqueness theorem on $\mathcal{CB}(X)$ for $s \ge 1$: if $T$ satisfies
`IsPopescuContractiveWith s r T` with $s \ge 1$ and $\mathrm{SFix}(T) \ne \emptyset$, then
$\exists z \in X$, $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$. -/
theorem IsPopescuContractiveWith.exists_fixedPoints_eq_singleton_of_one_le {s r : ℝ}
    {T : X → Set X} (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    ∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z} :=
  hT.toClosed.exists_fixedPoints_eq_singleton_of_one_le hs hne

/-- Unified $s \ge 1$ endpoint well-posedness on $\mathcal{CB}(X)$: if $T$ satisfies
`IsPopescuContractiveWith s r T` with $s \ge 1$ and $\mathrm{SFix}(T) \ne \emptyset$, then
$T$ is endpoint well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsPopescuContractiveWith.isMultivaluedWellPosed_of_one_le {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsMultivaluedWellPosed T :=
  hT.toClosed.isMultivaluedWellPosed_of_one_le hs hne

/-- Popescu's $s > 1$ endpoint well-posedness theorem on $\mathcal{CB}(X)$: if $T$ satisfies
`IsPopescuContractiveWith s r T` with $s > 1$ and $\mathrm{SFix}(T) \ne \emptyset$, then $T$ is
endpoint well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsPopescuContractiveWith.isMultivaluedWellPosed_of_one_lt {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) (hs : 1 < s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    IsMultivaluedWellPosed T :=
  hT.toClosed.isMultivaluedWellPosed_of_one_lt hs hne

/-- If $T$ satisfies `IsPopescuContractiveWith s r T` with $s > 1$ and
$\mathrm{SFix}(T) \ne \emptyset$, then for every $Y \subseteq X$ the fixed-point problem for
$T$ is endpoint well-posed on $Y$ with respect to $\mathcal{H}$. -/
theorem IsPopescuContractiveWith.isMultivaluedWellPosedOn_of_one_lt {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) (hs : 1 < s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) (Y : Set X) :
    IsMultivaluedWellPosedOn Y T :=
  hT.toClosed.isMultivaluedWellPosedOn_of_one_lt hs hne Y

/-- **Popescu's Fixed-Point and Well-Posedness Theorem** (on $\mathcal{CB}(X)$): if $T$ satisfies
`IsPopescuContractiveWith s r T` with $s \ge 1$ and $\mathrm{SFix}(T) \ne \emptyset$, then
$\exists z \in X$ with $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$, and whenever $s > 1$ the
fixed-point problem for $T$ is endpoint well-posed with respect to $\mathcal{H}$. -/
theorem IsPopescuContractiveWith.popescu_fixedPoints_and_wellPosed {s r : ℝ} {T : X → Set X}
    (hT : IsPopescuContractiveWith s r T) (hs : 1 ≤ s)
    (hne : (strictMultivaluedFixedPoints T).Nonempty) :
    (∃ z : X, multivaluedFixedPoints T = {z} ∧ strictMultivaluedFixedPoints T = {z}) ∧
      (1 < s → IsMultivaluedWellPosed T) :=
  hT.toClosed.popescu_fixedPoints_and_wellPosed hs hne

end PopescuGeneralS

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for Khojasteh's Affirmative Answer to
Popescu's Open Question at $s = 1$: on $\mathbb{R} \times \mathbb{R}$, `strictBoundaryPopescuMap`
is genuinely set-valued at $(1, 21/10)$, satisfies both $(1, 4/5)$ Popescu contractivity
conditions with $\mathrm{SFix}(T) \ne \emptyset$, fails to be $(s, r')$-contractive for every
$s > 1$ and $r' \in \mathbb{R}$, and satisfies
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{(0, 0)\}$ and `IsMultivaluedWellPosed T`. -/
theorem nonvacuity_open_question_cl_and_cb :
    let T := strictBoundaryPopescuMap
    CompleteSpace (ℝ × ℝ) ∧
      IsClosedPopescuContractiveWith 1 (4 / 5) T ∧
      IsPopescuContractiveWith 1 (4 / 5) T ∧
      (strictMultivaluedFixedPoints T).Nonempty ∧
      (∀ q : ℝ × ℝ, T (1, 21 / 10) ≠ {q}) ∧
      (∀ s r' : ℝ, 1 < s → ¬ IsClosedPopescuContractiveWith s r' T) ∧
      (∀ s r' : ℝ, 1 < s → ¬ IsPopescuContractiveWith s r' T) ∧
      multivaluedFixedPoints T = {(0, 0)} ∧
      strictMultivaluedFixedPoints T = {(0, 0)} ∧
      IsMultivaluedWellPosed T := by
  intro T
  have hcl := isClosedPopescuContractiveWith_strictBoundaryPopescuMap
  have hcb := isPopescuContractiveWith_strictBoundaryPopescuMap
  have hz := isStrictMultivaluedFixedPt_strictBoundaryPopescuMap_zero
  have hne := strictMultivaluedFixedPoints_strictBoundaryPopescuMap_nonempty
  refine ⟨inferInstance, hcl, hcb, hne, forall_ne_singleton_strictBoundaryPopescuMap,
    fun s r' hs ↦ not_isClosedPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt hs,
    fun s r' hs ↦ not_isPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt hs,
    hcl.multivaluedFixedPoints_eq_singleton hz,
    hcl.strictMultivaluedFixedPoints_eq_singleton hz,
    hcl.isMultivaluedWellPosed hne⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Popescu's $s \ge 1$ Fixed-Point and
Well-Posedness Theorem: on $\mathbb{R}$, `discontinuousPopescuMap` is genuinely set-valued at
$x = 2$, satisfies both $(2, 3/4)$ Popescu contractivity conditions with $s = 2 > 1$ and
$\mathrm{SFix}(T) \ne \emptyset$, fails to be a Nadler multivalued contraction, and satisfies
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{0\}$ and `IsMultivaluedWellPosed T`. -/
theorem nonvacuity_popescu_theorem_cl_and_cb :
    let T := discontinuousPopescuMap
    CompleteSpace ℝ ∧
      IsClosedPopescuContractiveWith 2 (3 / 4) T ∧
      IsPopescuContractiveWith 2 (3 / 4) T ∧
      (strictMultivaluedFixedPoints T).Nonempty ∧
      (∀ y : ℝ, T 2 ≠ {y}) ∧
      ¬ Metric.IsMultivaluedContraction T ∧
      multivaluedFixedPoints T = {0} ∧
      strictMultivaluedFixedPoints T = {0} ∧
      IsMultivaluedWellPosed T := by
  intro T
  have hcl := isClosedPopescuContractiveWith_discontinuousPopescuMap_two
  have hcb := isPopescuContractiveWith_discontinuousPopescuMap_two
  have hne := strictMultivaluedFixedPoints_discontinuousPopescuMap_nonempty
  obtain ⟨z, hfix, hsfix⟩ :=
    hcl.exists_fixedPoints_eq_singleton_of_one_le (by norm_num) hne
  have hz0 : (0 : ℝ) ∈ strictMultivaluedFixedPoints T :=
    Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr
      isStrictMultivaluedFixedPt_discontinuousPopescuMap_zero
  have hz_eq : (0 : ℝ) = z := by
    rw [hsfix, mem_singleton_iff] at hz0
    exact hz0
  subst hz_eq
  exact ⟨inferInstance, hcl, hcb, hne, forall_ne_singleton_discontinuousPopescuMap_two,
    not_isMultivaluedContraction_discontinuousPopescuMap, hfix, hsfix,
    hcl.isMultivaluedWellPosed_of_one_lt (by norm_num) hne⟩

end NonVacuityWitnesses

end Papers.arxiv_2209_03404
