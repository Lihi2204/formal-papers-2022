module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_2206_10279.ThreadingSpace

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Transfinite Construction of the Skein Metric Spaces

This module formalizes the transfinite construction of the $\beta$-skein complete metric spaces
$\mathrm{Sk}(\beta)$ for every ordinal $\beta$, and in particular the $\omega_1$-skein metric
space $\mathrm{Sk}(\omega_1)$, from Section 4.1 of Petr Hájek and Andrés Quilis, *A complete
metric space without non-trivial separable Lipschitz retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

All stages $\mathrm{Sk}(\beta)$ are realized as an increasing transfinite chain of closed subsets
of a single concrete inductive code type `SkeinCode : Type` (which has cardinality at most
continuum). At $\beta = 0$, $\mathrm{Sk}(0)$ is the two-point anchor space at distance $1/2$; at
every successor $\beta = \lambda + 1$, $\mathrm{Sk}(\lambda + 1)$ is isometrically identified with
the metric attachment of $\mathrm{Sk}(\lambda)$ with threading spaces $\mathrm{Th}(p, q)$ over all
unordered pairs $\{p, q\}$ with $0 < d(p, q) \le 1/2$ and at least one endpoint in generation
$G_\lambda$; and at every limit ordinal $\beta$, $\mathrm{Sk}(\beta)$ is isometrically identified
with the metric completion of $\bigcup_{\alpha < \beta} \mathrm{Sk}(\alpha)$. For ordinals of
uncountable cofinality (in particular $\omega_1$), the union is already complete so no new points
are added and $G_{\omega_1} = \emptyset$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `SkeinCode`, `card_skeinCode_le_continuum`: concrete ambient code type of cardinality $\le
  \mathfrak{c}$.
- `skeinSet`, `skeinDist`, `SkeinSpace`, `SkeinSpace.instMetricSpace`,
  `SkeinSpace.instCompleteSpace`: the $\beta$-skein complete metric space for every ordinal $\beta$.
- `omega1`, `aleph0_lt_cof_omega1`, `SkOmega1`, `card_skOmega1`: the first uncountable ordinal
  $\omega_1$ and the complete metric space $\mathrm{Sk}(\omega_1)$ of cardinality $\mathfrak{c}$.
- `skSub`, `isClosed_skSub`, `skSub_mono`, `skSub_omega1`, `skSub_zero`,
  `skSub_eq_closure_iUnion_of_isSuccLimit`, `exists_mem_skSub_lt_omega1`: the nested closed
  subspaces $\mathrm{Sk}(\beta) \subseteq \mathrm{Sk}(\omega_1)$.
- `skGen`, `skGen_omega1`, `skOrd`, `skOrd_lt_omega1`, `mem_skGen_skOrd`, `skOrd_le_iff`,
  `skOrdSet`, `skOrdSet_le_iff`, `skOrdSet_lt_omega1_of_isSeparable`: skein generations and orders.
- `skPairs`, `skSuccAttach`, `skSuccEquiv`: the exact isometric equivalence between
  $\mathrm{Sk}(\lambda + 1)$ and the metric attachment of $\mathrm{Sk}(\lambda)$ with threading
  spaces indexed by `skPairs λ`.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 4.1 (lines 868–898): `SkeinSpace`, `SkOmega1`, `skSub`, `skGen`, `skOrd`, `skOrdSet`,
    `card_skOmega1`, `skSuccEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10279

open Filter Metric Set UniformSpace
open scoped Cardinal NNReal Ordinal Topology

/-! ### Ambient Code Type and Cardinality Bound -/

/-- Concrete inductive ambient type carrying all points of every skein space `Sk(β)`:
initial anchors, interior points of attached fat Cantor threads, and Cauchy-sequence limits. -/
inductive SkeinCode : Type where
  /-- One of the two base anchors `A` (`false`) and `B` (`true`) of `Sk(0)`. -/
  | anchor (b : Bool) : SkeinCode
  /-- Interior point at coordinate `t` of thread `γ` attached to ordered anchor pair `(p, q)`. -/
  | thread (p q : SkeinCode) (γ : DeltaSeq) (t : ℝ) : SkeinCode
  /-- Newly added limit point represented by a chosen Cauchy sequence `u`. -/
  | lim (u : ℕ → SkeinCode) : SkeinCode

private def encodeSkeinCode : SkeinCode → List ℕ → Option (Bool ⊕ DeltaSeq × ℝ)
  | .anchor b, [] => some (Sum.inl b)
  | .anchor _, _ :: _ => none
  | .thread _ _ γ t, [] => some (Sum.inr (γ, t))
  | .thread p _ _ _, 0 :: l => encodeSkeinCode p l
  | .thread _ q _ _, 1 :: l => encodeSkeinCode q l
  | .thread _ _ _ _, (_ + 2) :: _ => none
  | .lim _, [] => none
  | .lim u, n :: l => encodeSkeinCode (u n) l

private theorem encodeSkeinCode_injective : Function.Injective encodeSkeinCode := by
  intro x
  induction x with
  | anchor b₁ =>
    intro y h
    cases y with
    | anchor b₂ =>
      have h0 : some (Sum.inl b₁ : Bool ⊕ DeltaSeq × ℝ) = some (Sum.inl b₂) := congrFun h []
      cases h0; rfl
    | thread _ _ _ _ =>
      have h0 := congrFun h []
      simp only [encodeSkeinCode, Option.some.injEq, reduceCtorEq] at h0
    | lim _ =>
      have h0 := congrFun h []
      simp only [encodeSkeinCode, reduceCtorEq] at h0
  | thread p₁ q₁ γ₁ t₁ ihp ihq =>
    intro y h
    cases y with
    | anchor _ =>
      have h0 := congrFun h []
      simp only [encodeSkeinCode, Option.some.injEq, reduceCtorEq] at h0
    | thread p₂ q₂ γ₂ t₂ =>
      have h0 : some (Sum.inr (γ₁, t₁) : Bool ⊕ DeltaSeq × ℝ) = some (Sum.inr (γ₂, t₂)) :=
        congrFun h []
      cases h0
      have hp : p₁ = p₂ :=
        ihp (funext fun l ↦ by simpa only [encodeSkeinCode] using congrFun h (0 :: l))
      have hq : q₁ = q₂ :=
        ihq (funext fun l ↦ by simpa only [encodeSkeinCode] using congrFun h (1 :: l))
      rw [hp, hq]
    | lim _ =>
      have h0 := congrFun h []
      simp only [encodeSkeinCode, reduceCtorEq] at h0
  | lim u₁ ih =>
    intro y h
    cases y with
    | anchor _ =>
      have h0 := congrFun h []
      simp only [encodeSkeinCode, reduceCtorEq] at h0
    | thread _ _ _ _ =>
      have h0 := congrFun h []
      simp only [encodeSkeinCode, reduceCtorEq] at h0
    | lim u₂ =>
      congr 1
      funext n
      exact ih n (funext fun l ↦ by simpa only [encodeSkeinCode] using congrFun h (n :: l))

/-- The ambient code type `SkeinCode` has cardinality at most continuum. -/
theorem card_skeinCode_le_continuum : #SkeinCode ≤ Cardinal.continuum := by
  have hbase : #(Option (Bool ⊕ DeltaSeq × ℝ)) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_option, Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_bool,
      card_deltaSeq, Cardinal.mk_real]
    simp only [Cardinal.lift_id]
    have h2 : (2 : Cardinal) ≤ Cardinal.continuum :=
      (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum).le
    have h1 : (1 : Cardinal) ≤ Cardinal.continuum :=
      (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).le
    calc
      2 + Cardinal.continuum * Cardinal.continuum + 1
          = 2 + Cardinal.continuum + 1 := by
            rw [Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
      _ ≤ Cardinal.continuum + Cardinal.continuum + Cardinal.continuum := by gcongr
      _ = Cardinal.continuum := by
            rw [Cardinal.add_eq_self Cardinal.aleph0_le_continuum,
              Cardinal.add_eq_self Cardinal.aleph0_le_continuum]
  have hexp : #(List ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  calc
    #SkeinCode ≤ #(List ℕ → Option (Bool ⊕ DeltaSeq × ℝ)) :=
      Cardinal.mk_le_of_injective encodeSkeinCode_injective
    _ = #(Option (Bool ⊕ DeltaSeq × ℝ)) ^ #(List ℕ) := by
      simpa only [Cardinal.lift_id] using Cardinal.mk_arrow (List ℕ) (Option (Bool ⊕ DeltaSeq × ℝ))
    _ ≤ Cardinal.continuum ^ #(List ℕ) := Cardinal.power_le_power_right hbase
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_continuum).ne' hexp
    _ = Cardinal.continuum := by
      rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]

/-! ### Subset Metrics and Metric Transport -/

/-- A function `d : SkeinCode → SkeinCode → ℝ` restricts to a metric on `S ⊆ SkeinCode`. -/
@[expose]
def IsSubsetMetric (S : Set SkeinCode) (d : SkeinCode → SkeinCode → ℝ) : Prop :=
  (∀ x ∈ S, d x x = 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, d x y = d y x) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x z ≤ d x y + d y z) ∧
  (∀ x ∈ S, ∀ y ∈ S, d x y = 0 → x = y)

/-- Metric space structure on `S : Set SkeinCode` induced by `IsSubsetMetric S d`. -/
@[expose, instance_reducible]
def subsetMetricSpace {S : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (h : IsSubsetMetric S d) : MetricSpace S where
  dist x y := d x.1 y.1
  dist_self x := h.1 x.1 x.2
  dist_comm x y := h.2.1 x.1 x.2 y.1 y.2
  dist_triangle x y z := h.2.2.1 x.1 x.2 y.1 y.2 z.1 z.2
  eq_of_dist_eq_zero {x y} hxy := Subtype.ext (h.2.2.2 x.1 x.2 y.1 y.2 hxy)

private theorem completeSpace_of_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] (e : X ≃ᵢ Y) : CompleteSpace Y := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hv : CauchySeq (fun n ↦ e.symm (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [e.symm.dist_eq]; exact hN m hm n hn⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨e a, ((e.continuous.tendsto a).comp ha).congr fun n ↦ e.apply_symm_apply (u n)⟩

private noncomputable def transportDist {X : Type*} [MetricSpace X] (e : X → SkeinCode) :
    SkeinCode → SkeinCode → ℝ := fun x y ↦ by
  classical
  exact if hx : x ∈ Set.range e then
    if hy : y ∈ Set.range e then dist (Classical.choose hx) (Classical.choose hy) else 0
  else 0

private theorem transportDist_apply {X : Type*} [MetricSpace X] {e : X → SkeinCode}
    (he : Function.Injective e) (a b : X) :
    transportDist e (e a) (e b) = dist a b := by
  classical
  have ha : e a ∈ Set.range e := ⟨a, rfl⟩
  have hb : e b ∈ Set.range e := ⟨b, rfl⟩
  simp only [transportDist, ha, hb, ↓reduceDIte]
  rw [he (Classical.choose_spec ha), he (Classical.choose_spec hb)]

private theorem isSubsetMetric_transport {X : Type*} [MetricSpace X] {e : X → SkeinCode}
    (he : Function.Injective e) :
    IsSubsetMetric (Set.range e) (transportDist e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; rw [transportDist_apply he, dist_self]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [transportDist_apply he, transportDist_apply he, dist_comm]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    rw [transportDist_apply he, transportDist_apply he, transportDist_apply he]
    exact dist_triangle a b c
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [transportDist_apply he] at h
    rw [eq_of_dist_eq_zero h]

private noncomputable def transportIsometryEquiv {X : Type*} [MetricSpace X] {e : X → SkeinCode}
    (he : Function.Injective e) :
    let _ := subsetMetricSpace (isSubsetMetric_transport he)
    X ≃ᵢ Set.range e :=
  let _ := subsetMetricSpace (isSubsetMetric_transport he)
  { toFun := fun a ↦ ⟨e a, a, rfl⟩
    invFun := fun x ↦ Classical.choose x.2
    left_inv := fun a ↦ he (Classical.choose_spec (⟨a, rfl⟩ : e a ∈ Set.range e))
    right_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2)
    isometry_toFun := Isometry.of_dist_eq fun a b ↦ transportDist_apply he a b }

private theorem completeSpace_transport {X : Type*} [MetricSpace X] [CompleteSpace X]
    {e : X → SkeinCode} (he : Function.Injective e) :
    @CompleteSpace (Set.range e) (subsetMetricSpace (isSubsetMetric_transport he)).toUniformSpace :=
  let _ := subsetMetricSpace (isSubsetMetric_transport he)
  completeSpace_of_isometryEquiv (transportIsometryEquiv he)

/-! ### Step Operators for Transfinite Recursion -/

private abbrev StageData := Set SkeinCode × (SkeinCode → SkeinCode → ℝ)

private def zeroEmbed : AnchorPair (1 / 2 : ℝ) (by norm_num) → SkeinCode
  | .anchorA => .anchor false
  | .anchorB => .anchor true

private theorem zeroEmbed_injective : Function.Injective zeroEmbed := by
  intro x y h
  cases x <;> cases y <;> simp [zeroEmbed] at h ⊢

private noncomputable def skeinStepZero : StageData :=
  (Set.range zeroEmbed, transportDist zeroEmbed)

/-- Ordered anchor pairs `{p, q}` in `S` with at least one point outside `prev`, canonical order
`WellOrderingRel p q`, and distance `0 < d p q ≤ 1 / 2`. -/
@[expose]
def PairIndex (S prev : Set SkeinCode) (d : SkeinCode → SkeinCode → ℝ) :
    Set (S × S) :=
  {pq | (pq.1.1 ∉ prev ∨ pq.2.1 ∉ prev) ∧ WellOrderingRel pq.1.1 pq.2.1 ∧
    0 < d pq.1.1 pq.2.1 ∧ d pq.1.1 pq.2.1 ≤ 1 / 2}

/-- The threading space attached to a pair `i : PairIndex S prev d`. -/
abbrev pairThreadSpace {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (i : PairIndex S prev d) : Type :=
  ThreadingSpace (d i.1.1.1 i.1.2.1) i.2.2.2.1 (i.2.2.2.2.trans (by norm_num))

/-- The two-point anchor gluing map from `ThreadingSpace.anchorSet` into `S`. -/
noncomputable def pairAnchorMap {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (i : PairIndex S prev d) :
    (ThreadingSpace.anchorSet (a := d i.1.1.1 i.1.2.1)
      (ha := i.2.2.2.1) (ha1 := i.2.2.2.2.trans (by norm_num))) → S := by
  classical
  exact fun x ↦ if x.1 = ThreadingSpace.anchorA then i.1.1 else i.1.2

theorem pairAnchorMap_anchorA {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (i : PairIndex S prev d) :
    pairAnchorMap i ⟨ThreadingSpace.anchorA, Or.inl rfl⟩ = i.1.1 := by
  classical
  simp [pairAnchorMap]

theorem pairAnchorMap_anchorB {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (i : PairIndex S prev d) :
    pairAnchorMap i ⟨ThreadingSpace.anchorB, Or.inr rfl⟩ = i.1.2 := by
  classical
  simp [pairAnchorMap, ThreadingSpace.anchorA_ne_anchorB.symm]

/-- The two-point anchor gluing map `pairAnchorMap i` is an isometry into `S`. -/
theorem isometry_pairAnchorMap {S prev : Set SkeinCode}
    {d : SkeinCode → SkeinCode → ℝ} (hM : IsSubsetMetric S d) (i : PairIndex S prev d) :
    let _ := subsetMetricSpace hM
    Isometry (pairAnchorMap i) := by
  let _ := subsetMetricSpace hM
  classical
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have hx : x.1 = ThreadingSpace.anchorA ∨ x.1 = ThreadingSpace.anchorB := x.2
  have hy : y.1 = ThreadingSpace.anchorA ∨ y.1 = ThreadingSpace.anchorB := y.2
  have hne : (ThreadingSpace.anchorB : pairThreadSpace i) ≠ ThreadingSpace.anchorA :=
    ThreadingSpace.anchorA_ne_anchorB.symm
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · have hxy : x = y := Subtype.ext (hxA.trans hyA.symm)
    rw [hxy, dist_self, dist_self]
  · simp only [pairAnchorMap, hxA, hyB, ↓reduceIte, hne]
    change d i.1.1.1 i.1.2.1 = dist x.1 y.1
    rw [hxA, hyB, ThreadingSpace.dist_anchorA_anchorB]
  · simp only [pairAnchorMap, hxB, hyA, ↓reduceIte, hne]
    change d i.1.2.1 i.1.1.1 = dist x.1 y.1
    rw [hxB, hyA, ThreadingSpace.dist_anchorB_anchorA]
    exact hM.2.1 _ i.1.2.2 _ i.1.1.2
  · have hxy : x = y := Subtype.ext (hxB.trans hyB.symm)
    rw [hxy, dist_self, dist_self]

/-- Raw successor attachment type for `(S, prev, d)`. -/
@[expose]
def SuccAttachment (S prev : Set SkeinCode) (d : SkeinCode → SkeinCode → ℝ) : Type :=
  Attachment S (fun i : PairIndex S prev d ↦ pairThreadSpace i)
    (fun _ ↦ ThreadingSpace.anchorSet)

/-- Metric space structure on `SuccAttachment S prev d`. -/
@[instance_reducible]
noncomputable def succMetricSpace {S prev : Set SkeinCode}
    {d : SkeinCode → SkeinCode → ℝ} (hM : IsSubsetMetric S d) :
    MetricSpace (SuccAttachment S prev d) :=
  let _ := subsetMetricSpace hM
  Attachment.metricSpace pairAnchorMap
    (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
    (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
    (fun i ↦ isometry_pairAnchorMap hM i)

private def succEmbed {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ} :
    SuccAttachment S prev d → SkeinCode
  | .base x => x.1
  | .piece i y hy =>
    match h : y.toAttachment with
    | Attachment.base a =>
      False.elim (by
        cases a
        · exact hy (Or.inl (ThreadingSpace.ext h))
        · exact hy (Or.inr (ThreadingSpace.ext h)))
    | Attachment.piece γ t _ => .thread i.1.1.1 i.1.2.1 γ t.val

private theorem succEmbed_injective {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (hThread : ∀ p q γ t, SkeinCode.thread p q γ t ∈ S → p ∈ prev ∧ q ∈ prev) :
    Function.Injective (succEmbed (S := S) (prev := prev) (d := d)) := by
  intro a b hab
  cases a with
  | base x₁ =>
    cases b with
    | base x₂ => exact congrArg Attachment.base (Subtype.ext hab)
    | piece i₂ y₂ hy₂ =>
      dsimp only [succEmbed] at hab
      split at hab
      · rename_i a h; cases a
        · exact absurd (Or.inl (ThreadingSpace.ext h)) hy₂
        · exact absurd (Or.inr (ThreadingSpace.ext h)) hy₂
      · rename_i γ₂ t₂ ht₂ h
        have hprev := hThread _ _ _ _ (hab ▸ x₁.2)
        exact (i₂.2.1.elim (fun h1 ↦ h1 hprev.1) (fun h2 ↦ h2 hprev.2)).elim
  | piece i₁ y₁ hy₁ =>
    cases b with
    | base x₂ =>
      dsimp only [succEmbed] at hab
      split at hab
      · rename_i a h; cases a
        · exact absurd (Or.inl (ThreadingSpace.ext h)) hy₁
        · exact absurd (Or.inr (ThreadingSpace.ext h)) hy₁
      · rename_i γ₁ t₁ ht₁ h
        have hprev := hThread _ _ _ _ (hab.symm ▸ x₂.2)
        exact (i₁.2.1.elim (fun h1 ↦ h1 hprev.1) (fun h2 ↦ h2 hprev.2)).elim
    | piece i₂ y₂ hy₂ =>
      dsimp only [succEmbed] at hab
      split at hab
      · rename_i a h; cases a
        · exact absurd (Or.inl (ThreadingSpace.ext h)) hy₁
        · exact absurd (Or.inr (ThreadingSpace.ext h)) hy₁
      · split at hab
        · rename_i a h; cases a
          · exact absurd (Or.inl (ThreadingSpace.ext h)) hy₂
          · exact absurd (Or.inr (ThreadingSpace.ext h)) hy₂
        · rename_i γ₁ t₁ ht₁ h₁ γ₂ t₂ ht₂ h₂
          injection hab with hp hq hγ ht
          have hi : i₁ = i₂ := Subtype.ext (Prod.ext (Subtype.ext hp) (Subtype.ext hq))
          subst hi; subst hγ
          have ht' : t₁ = t₂ := RThread.Point.ext ht
          subst ht'
          have hy : y₁ = y₂ := ThreadingSpace.ext (h₁.trans h₂.symm)
          subst hy; rfl

private noncomputable def skeinStepSucc (S prev : Set SkeinCode)
    (d : SkeinCode → SkeinCode → ℝ) : StageData := by
  classical
  exact if hM : IsSubsetMetric S d then
    let _ := succMetricSpace hM (prev := prev)
    (Set.range (succEmbed (S := S) (prev := prev) (d := d)),
     transportDist (succEmbed (S := S) (prev := prev) (d := d)))
  else (S, d)

private theorem exists_seq_tendsto_completion {X : Type*} [MetricSpace X] (z : Completion X) :
    ∃ u : ℕ → X, Tendsto (fun n ↦ (u n : Completion X)) atTop (nhds z) := by
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe z)
  choose u hu using fun n ↦ hv_mem n
  exact ⟨u, hv_lim.congr fun n ↦ (hu n).symm⟩

private noncomputable def limEmbed {U : Set SkeinCode} {dU : SkeinCode → SkeinCode → ℝ}
    (hMU : IsSubsetMetric U dU) :
    let _ := subsetMetricSpace hMU
    Completion U → SkeinCode :=
  let _ := subsetMetricSpace hMU
  fun z ↦ by
    classical
    exact if hz : z ∈ Set.range ((↑) : U → Completion U) then
      (Classical.choose hz).1
    else
      SkeinCode.lim (fun n ↦ (Classical.choose (exists_seq_tendsto_completion z) n).1)

private theorem limEmbed_coe {U : Set SkeinCode} {dU : SkeinCode → SkeinCode → ℝ}
    (hMU : IsSubsetMetric U dU) (x : U) :
    let _ := subsetMetricSpace hMU
    limEmbed hMU (x : Completion U) = x.1 := by
  let _ := subsetMetricSpace hMU
  classical
  have hx : (x : Completion U) ∈ Set.range ((↑) : U → Completion U) := ⟨x, rfl⟩
  simp only [limEmbed, hx, ↓reduceDIte]
  exact congrArg Subtype.val (Completion.coe_injective U (Classical.choose_spec hx))

private theorem limEmbed_injective {U : Set SkeinCode} {dU : SkeinCode → SkeinCode → ℝ}
    (hMU : IsSubsetMetric U dU)
    (hLim : ∀ u : ℕ → SkeinCode, SkeinCode.lim u ∈ U →
      (∀ n, u n ∈ U) ∧ Tendsto (fun n ↦ dU (u n) (SkeinCode.lim u)) atTop (nhds 0)) :
    let _ := subsetMetricSpace hMU
    Function.Injective (limEmbed hMU) := by
  let _ := subsetMetricSpace hMU
  classical
  dsimp only
  intro z₁ z₂ h
  by_cases hz₁ : z₁ ∈ Set.range ((↑) : U → Completion U) <;>
    by_cases hz₂ : z₂ ∈ Set.range ((↑) : U → Completion U)
  · simp only [limEmbed, hz₁, hz₂, ↓reduceDIte] at h
    rw [← Classical.choose_spec hz₁, ← Classical.choose_spec hz₂, Subtype.ext h]
  · simp only [limEmbed, hz₁, hz₂, ↓reduceDIte] at h
    let x := Classical.choose hz₁
    let u := Classical.choose (exists_seq_tendsto_completion z₂)
    have hu_lim : Tendsto (fun n ↦ ((u n : U) : Completion U)) atTop (nhds z₂) :=
      Classical.choose_spec (exists_seq_tendsto_completion z₂)
    have hconv := (hLim _ (h ▸ x.2)).2
    have hdist0 : Tendsto (fun n ↦ dist ((u n : U) : Completion U) (x : Completion U))
        atTop (nhds 0) :=
      hconv.congr fun n ↦ by
        rw [Completion.dist_eq]; change dU (u n).1 (SkeinCode.lim _) = dU (u n).1 x.1; rw [h]
    have htx : Tendsto (fun n ↦ ((u n : U) : Completion U)) atTop (nhds (x : Completion U)) :=
      tendsto_iff_dist_tendsto_zero.mpr hdist0
    exact (hz₂ ⟨x, (tendsto_nhds_unique hu_lim htx).symm⟩).elim
  · simp only [limEmbed, hz₁, hz₂, ↓reduceDIte] at h
    let x := Classical.choose hz₂
    let u := Classical.choose (exists_seq_tendsto_completion z₁)
    have hu_lim : Tendsto (fun n ↦ ((u n : U) : Completion U)) atTop (nhds z₁) :=
      Classical.choose_spec (exists_seq_tendsto_completion z₁)
    have hconv := (hLim _ (h.symm ▸ x.2)).2
    have hdist0 : Tendsto (fun n ↦ dist ((u n : U) : Completion U) (x : Completion U))
        atTop (nhds 0) :=
      hconv.congr fun n ↦ by
        rw [Completion.dist_eq]; change dU (u n).1 (SkeinCode.lim _) = dU (u n).1 x.1; rw [← h]
    have htx : Tendsto (fun n ↦ ((u n : U) : Completion U)) atTop (nhds (x : Completion U)) :=
      tendsto_iff_dist_tendsto_zero.mpr hdist0
    exact (hz₁ ⟨x, (tendsto_nhds_unique hu_lim htx).symm⟩).elim
  · simp only [limEmbed, hz₁, hz₂, ↓reduceDIte] at h
    injection h with hu
    have hu_eq : Classical.choose (exists_seq_tendsto_completion z₁) =
        Classical.choose (exists_seq_tendsto_completion z₂) := by
      funext n; exact Subtype.ext (congrFun hu n)
    have h1 := Classical.choose_spec (exists_seq_tendsto_completion z₁)
    have h2 := Classical.choose_spec (exists_seq_tendsto_completion z₂)
    rw [hu_eq] at h1
    exact tendsto_nhds_unique h1 h2

private noncomputable def unionDist (β : Ordinal.{0})
    (rec : ∀ α < β, StageData) : SkeinCode → SkeinCode → ℝ := fun x y ↦ by
  classical
  exact if h : ∃ α : Set.Iio β, x ∈ (rec α.1 α.2).1 ∧ y ∈ (rec α.1 α.2).1 then
    (rec (Classical.choose h).1 (Classical.choose h).2).2 x y
  else 0

private noncomputable def skeinStepLim (β : Ordinal.{0})
    (rec : ∀ α < β, StageData) : StageData := by
  classical
  let U : Set SkeinCode := ⋃ α : Set.Iio β, (rec α.1 α.2).1
  let dU := unionDist β rec
  exact if hMU : IsSubsetMetric U dU then
    let _ := subsetMetricSpace hMU
    (Set.range (limEmbed hMU), transportDist (limEmbed hMU))
  else (U, dU)

/-! ### Transfinite Recursion Defining `Sk(β)` -/

private noncomputable def skeinRaw : Ordinal.{0} → StageData :=
  WellFounded.fix (wellFounded_lt : WellFounded (· < · : Ordinal.{0} → Ordinal.{0} → Prop))
    fun β rec ↦ by
      classical
      exact if h0 : β = 0 then skeinStepZero
      else if hs : ∃ lam : Ordinal.{0}, β = Order.succ lam then
        let lam := Classical.choose hs
        have hlam : lam < β := by rw [Classical.choose_spec hs]; exact Order.lt_succ lam
        let prev : Set SkeinCode := ⋃ α : Set.Iio lam, (rec α.1 (α.2.trans hlam)).1
        skeinStepSucc (rec lam hlam).1 prev (rec lam hlam).2
      else
        skeinStepLim β rec

/-- The subset of `SkeinCode` forming the `β`-skein metric space `Sk(β)`. -/
noncomputable def skeinSet (β : Ordinal.{0}) : Set SkeinCode := (skeinRaw β).1

/-- The distance function on `skeinSet β`. -/
noncomputable def skeinDist (β : Ordinal.{0}) : SkeinCode → SkeinCode → ℝ := (skeinRaw β).2

private theorem skeinRaw_zero : skeinRaw 0 = skeinStepZero := by
  rw [skeinRaw, WellFounded.fix_eq]; simp

private theorem skeinRaw_succ (lam : Ordinal.{0}) :
    skeinRaw (Order.succ lam) =
      skeinStepSucc (skeinSet lam) (⋃ α : Set.Iio lam, skeinSet α.1) (skeinDist lam) := by
  rw [skeinRaw, WellFounded.fix_eq]
  have h0 : Order.succ lam ≠ 0 := Order.succ_ne_bot lam
  have hs : ∃ μ : Ordinal.{0}, Order.succ lam = Order.succ μ := ⟨lam, rfl⟩
  simp only [h0, ↓reduceDIte, hs]
  change skeinStepSucc (skeinRaw (Classical.choose hs)).1
    (⋃ α : Set.Iio (Classical.choose hs), (skeinRaw α.1).1)
    (skeinRaw (Classical.choose hs)).2 = _
  have heq : Classical.choose hs = lam := Order.succ_injective (Classical.choose_spec hs).symm
  rw [heq]; rfl

private theorem skeinRaw_limit {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) :
    skeinRaw β = skeinStepLim β (fun α _ ↦ skeinRaw α) := by
  rw [skeinRaw, WellFounded.fix_eq]
  have h0 : β ≠ 0 := hβ.ne_bot
  have hs : ¬ ∃ lam : Ordinal.{0}, β = Order.succ lam := by
    rintro ⟨lam, rfl⟩; exact Order.not_isSuccLimit_succ lam hβ
  simp only [h0, ↓reduceDIte, hs]

private theorem skeinStepSucc_fst {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (hM : IsSubsetMetric S d) :
    (skeinStepSucc S prev d).1 = Set.range (succEmbed (S := S) (prev := prev) (d := d)) := by
  classical
  unfold skeinStepSucc
  simp only [hM, ↓reduceDIte]

private theorem skeinStepSucc_snd {S prev : Set SkeinCode} {d : SkeinCode → SkeinCode → ℝ}
    (hM : IsSubsetMetric S d) :
    (skeinStepSucc S prev d).2 =
      let _ := succMetricSpace hM (prev := prev)
      transportDist (succEmbed (S := S) (prev := prev) (d := d)) := by
  classical
  unfold skeinStepSucc
  simp only [hM, ↓reduceDIte]

private theorem skeinStepLim_fst {β : Ordinal.{0}}
    (hMU : IsSubsetMetric (⋃ α : Set.Iio β, skeinSet α.1) (unionDist β (fun α _ ↦ skeinRaw α))) :
    (skeinStepLim β (fun α _ ↦ skeinRaw α)).1 =
      let _ := subsetMetricSpace hMU
      Set.range (limEmbed hMU) := by
  classical
  have hMU' : IsSubsetMetric (⋃ α : Set.Iio β, (skeinRaw α.1).1)
      (unionDist β (fun α _ ↦ skeinRaw α)) := hMU
  unfold skeinStepLim
  simp only [hMU', ↓reduceDIte]
  rfl

private theorem skeinStepLim_snd {β : Ordinal.{0}}
    (hMU : IsSubsetMetric (⋃ α : Set.Iio β, skeinSet α.1) (unionDist β (fun α _ ↦ skeinRaw α))) :
    (skeinStepLim β (fun α _ ↦ skeinRaw α)).2 =
      let _ := subsetMetricSpace hMU
      transportDist (limEmbed hMU) := by
  classical
  have hMU' : IsSubsetMetric (⋃ α : Set.Iio β, (skeinRaw α.1).1)
      (unionDist β (fun α _ ↦ skeinRaw α)) := hMU
  unfold skeinStepLim
  simp only [hMU', ↓reduceDIte]
  rfl

/-! ### Inductive Verification of the Skein Invariants -/

private structure SkeinInv (β : Ordinal.{0}) : Prop where
  isMetric : IsSubsetMetric (skeinSet β) (skeinDist β)
  isComplete : @CompleteSpace (skeinSet β) (subsetMetricSpace isMetric).toUniformSpace
  mono : ∀ α ≤ β, skeinSet α ⊆ skeinSet β ∧
    ∀ x ∈ skeinSet α, ∀ y ∈ skeinSet α, skeinDist β x y = skeinDist α x y
  threadPrev : ∀ p q γ t, SkeinCode.thread p q γ t ∈ skeinSet β →
    p ∈ (⋃ α : Set.Iio β, skeinSet α.1) ∧ q ∈ (⋃ α : Set.Iio β, skeinSet α.1)
  limConv : ∀ u : ℕ → SkeinCode, SkeinCode.lim u ∈ skeinSet β →
    (∀ n, u n ∈ skeinSet β) ∧
      Tendsto (fun n ↦ skeinDist β (u n) (SkeinCode.lim u)) atTop (nhds 0)

private theorem unionDist_eq_of_inv {β : Ordinal.{0}} (ih : ∀ α < β, SkeinInv α)
    (α : Set.Iio β) {x y : SkeinCode} (hx : x ∈ skeinSet α.1) (hy : y ∈ skeinSet α.1) :
    unionDist β (fun γ _ ↦ skeinRaw γ) x y = skeinDist α.1 x y := by
  classical
  have hex : ∃ γ : Set.Iio β, x ∈ (skeinRaw γ.1).1 ∧ y ∈ (skeinRaw γ.1).1 := ⟨α, hx, hy⟩
  rw [unionDist]
  simp only [hex, ↓reduceDIte]
  let γ := Classical.choose hex
  have hγ : x ∈ skeinSet γ.1 ∧ y ∈ skeinSet γ.1 := Classical.choose_spec hex
  rcases le_total α.1 γ.1 with hle | hle
  · exact ((ih γ.1 γ.2).mono α.1 hle).2 x hx y hy
  · exact (((ih α.1 α.2).mono γ.1 hle).2 x hγ.1 y hγ.2).symm

private theorem isSubsetMetric_union {β : Ordinal.{0}} (ih : ∀ α < β, SkeinInv α) :
    IsSubsetMetric (⋃ α : Set.Iio β, skeinSet α.1) (unionDist β (fun γ _ ↦ skeinRaw γ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨α, hα⟩ := mem_iUnion.mp hx
    rw [unionDist_eq_of_inv ih α hα hα]; exact (ih α.1 α.2).isMetric.1 x hα
  · intro x hx y hy
    obtain ⟨α₁, hα₁⟩ := mem_iUnion.mp hx; obtain ⟨α₂, hα₂⟩ := mem_iUnion.mp hy
    let γ : Set.Iio β := ⟨max α₁.1 α₂.1, mem_Iio.mpr (max_lt α₁.2 α₂.2)⟩
    have hxγ := ((ih γ.1 γ.2).mono α₁.1 (le_max_left _ _)).1 hα₁
    have hyγ := ((ih γ.1 γ.2).mono α₂.1 (le_max_right _ _)).1 hα₂
    rw [unionDist_eq_of_inv ih γ hxγ hyγ, unionDist_eq_of_inv ih γ hyγ hxγ]
    exact (ih γ.1 γ.2).isMetric.2.1 x hxγ y hyγ
  · intro x hx y hy z hz
    obtain ⟨α₁, hα₁⟩ := mem_iUnion.mp hx; obtain ⟨α₂, hα₂⟩ := mem_iUnion.mp hy
    obtain ⟨α₃, hα₃⟩ := mem_iUnion.mp hz
    let γ : Set.Iio β :=
      ⟨max (max α₁.1 α₂.1) α₃.1, mem_Iio.mpr (max_lt (max_lt α₁.2 α₂.2) α₃.2)⟩
    have hxγ := ((ih γ.1 γ.2).mono α₁.1 ((le_max_left _ _).trans (le_max_left _ _))).1 hα₁
    have hyγ := ((ih γ.1 γ.2).mono α₂.1 ((le_max_right _ _).trans (le_max_left _ _))).1 hα₂
    have hzγ := ((ih γ.1 γ.2).mono α₃.1 (le_max_right _ _)).1 hα₃
    rw [unionDist_eq_of_inv ih γ hxγ hzγ, unionDist_eq_of_inv ih γ hxγ hyγ,
      unionDist_eq_of_inv ih γ hyγ hzγ]
    exact (ih γ.1 γ.2).isMetric.2.2.1 x hxγ y hyγ z hzγ
  · intro x hx y hy hxy
    obtain ⟨α₁, hα₁⟩ := mem_iUnion.mp hx; obtain ⟨α₂, hα₂⟩ := mem_iUnion.mp hy
    let γ : Set.Iio β := ⟨max α₁.1 α₂.1, mem_Iio.mpr (max_lt α₁.2 α₂.2)⟩
    have hxγ := ((ih γ.1 γ.2).mono α₁.1 (le_max_left _ _)).1 hα₁
    have hyγ := ((ih γ.1 γ.2).mono α₂.1 (le_max_right _ _)).1 hα₂
    rw [unionDist_eq_of_inv ih γ hxγ hyγ] at hxy
    exact (ih γ.1 γ.2).isMetric.2.2.2 x hxγ y hyγ hxy

private theorem limConv_union {β : Ordinal.{0}} (ih : ∀ α < β, SkeinInv α) :
    ∀ u : ℕ → SkeinCode, SkeinCode.lim u ∈ (⋃ α : Set.Iio β, skeinSet α.1) →
      (∀ n, u n ∈ (⋃ α : Set.Iio β, skeinSet α.1)) ∧
        Tendsto (fun n ↦ unionDist β (fun γ _ ↦ skeinRaw γ) (u n) (SkeinCode.lim u))
          atTop (nhds 0) := by
  intro u hu
  obtain ⟨α, hα⟩ := mem_iUnion.mp hu
  have hconv := (ih α.1 α.2).limConv u hα
  exact ⟨fun n ↦ mem_iUnion.mpr ⟨α, hconv.1 n⟩,
    hconv.2.congr fun n ↦ (unionDist_eq_of_inv ih α (hconv.1 n) hα).symm⟩

private theorem skeinInv_all (β : Ordinal.{0}) : SkeinInv β := by
  refine (wellFounded_lt : WellFounded (· < · : Ordinal.{0} → Ordinal.{0} → Prop)).induction β
    fun β ih ↦ ?_
  by_cases h0 : β = 0
  · subst h0
    have hset : skeinSet 0 = Set.range zeroEmbed := congrArg Prod.fst skeinRaw_zero
    have hdist : skeinDist 0 = transportDist zeroEmbed := congrArg Prod.snd skeinRaw_zero
    have hM : IsSubsetMetric (skeinSet 0) (skeinDist 0) := by
      rw [hset, hdist]; exact isSubsetMetric_transport zeroEmbed_injective
    have hC : @CompleteSpace (skeinSet 0) (subsetMetricSpace hM).toUniformSpace := by
      have : ∀ (S : Set SkeinCode) (d : SkeinCode → SkeinCode → ℝ)
          (_ : S = Set.range zeroEmbed) (_ : d = transportDist zeroEmbed)
          (hM' : IsSubsetMetric S d),
          @CompleteSpace S (subsetMetricSpace hM').toUniformSpace := by
        rintro _ _ rfl rfl hM'; exact completeSpace_transport zeroEmbed_injective
      exact this _ _ hset hdist hM
    refine ⟨hM, hC, ?_, ?_, ?_⟩
    · intro α hα; have hα0 : α = 0 := le_bot_iff.mp hα; subst hα0
      exact ⟨Subset.rfl, fun _ _ _ _ ↦ rfl⟩
    · intro p q γ t hmem; rw [hset] at hmem; obtain ⟨a, ha⟩ := hmem
      cases a <;> simp [zeroEmbed] at ha
    · intro u hmem; rw [hset] at hmem; obtain ⟨a, ha⟩ := hmem
      cases a <;> simp [zeroEmbed] at ha
  · by_cases hs : ∃ lam : Ordinal.{0}, β = Order.succ lam
    · obtain ⟨lam, rfl⟩ := hs
      have hlam : SkeinInv lam := ih lam (Order.lt_succ lam)
      let prev : Set SkeinCode := ⋃ α : Set.Iio lam, skeinSet α.1
      have hraw := skeinRaw_succ lam
      have hset : skeinSet (Order.succ lam) =
          Set.range (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)) := by
        rw [skeinSet, hraw, skeinStepSucc_fst hlam.isMetric]
      have hdist : skeinDist (Order.succ lam) =
          let _ := succMetricSpace hlam.isMetric (prev := prev)
          transportDist (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)) := by
        rw [skeinDist, hraw, skeinStepSucc_snd hlam.isMetric]
      have hinj : Function.Injective
          (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)) :=
        succEmbed_injective hlam.threadPrev
      let hAttM : MetricSpace (SuccAttachment (skeinSet lam) prev (skeinDist lam)) :=
        succMetricSpace hlam.isMetric (prev := prev)
      have hM : IsSubsetMetric (skeinSet (Order.succ lam)) (skeinDist (Order.succ lam)) := by
        rw [hset, hdist]; exact isSubsetMetric_transport hinj
      have hAttC : CompleteSpace (SuccAttachment (skeinSet lam) prev (skeinDist lam)) := by
        let _ := subsetMetricSpace hlam.isMetric
        have := hlam.isComplete
        exact Attachment.completeSpace pairAnchorMap
          (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
          (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
          (fun i ↦ isometry_pairAnchorMap hlam.isMetric i)
      have hC : @CompleteSpace (skeinSet (Order.succ lam))
          (subsetMetricSpace hM).toUniformSpace := by
        have : ∀ (S : Set SkeinCode) (d : SkeinCode → SkeinCode → ℝ)
            (_ : S = Set.range (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)))
            (_ : d = transportDist (succEmbed (S := skeinSet lam) (prev := prev)
              (d := skeinDist lam)))
            (hM' : IsSubsetMetric S d),
            @CompleteSpace S (subsetMetricSpace hM').toUniformSpace := by
          rintro _ _ rfl rfl hM'; exact completeSpace_transport hinj
        exact this _ _ hset hdist hM
      have hbase_sub : skeinSet lam ⊆ skeinSet (Order.succ lam) := fun x hx ↦ by
        rw [hset]; exact ⟨.base ⟨x, hx⟩, rfl⟩
      have hbase_dist : ∀ x ∈ skeinSet lam, ∀ y ∈ skeinSet lam,
          skeinDist (Order.succ lam) x y = skeinDist lam x y := fun x hx y hy ↦ by
        rw [hdist]
        have ht := transportDist_apply hinj
          (Attachment.base (⟨x, hx⟩ : skeinSet lam) :
            SuccAttachment (skeinSet lam) prev (skeinDist lam))
          (Attachment.base (⟨y, hy⟩ : skeinSet lam))
        dsimp only [succEmbed] at ht
        rw [ht]
        let _ := subsetMetricSpace hlam.isMetric
        exact Attachment.dist_base_base pairAnchorMap
          (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
          (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
          (fun i ↦ isometry_pairAnchorMap hlam.isMetric i) ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨hM, hC, ?_, ?_, ?_⟩
      · intro α hα
        rcases eq_or_lt_of_le hα with rfl | hlt
        · exact ⟨Subset.rfl, fun _ _ _ _ ↦ rfl⟩
        · have ⟨hsub, hdeq⟩ := hlam.mono α (Order.le_of_lt_succ hlt)
          exact ⟨hsub.trans hbase_sub, fun x hx y hy ↦
            (hbase_dist x (hsub hx) y (hsub hy)).trans (hdeq x hx y hy)⟩
      · intro p q γ t hmem
        rw [hset] at hmem; obtain ⟨a, ha⟩ := hmem
        cases a with
        | base x =>
          have hprev := hlam.threadPrev p q γ t (ha.symm ▸ x.2)
          have hsub_u : prev ⊆ ⋃ α : Set.Iio (Order.succ lam), skeinSet α.1 := fun z hz ↦ by
            obtain ⟨⟨α, hα⟩, hza⟩ := mem_iUnion.mp hz
            exact mem_iUnion.mpr ⟨⟨α, mem_Iio.mpr (hα.trans (Order.lt_succ lam))⟩, hza⟩
          exact ⟨hsub_u hprev.1, hsub_u hprev.2⟩
        | piece i y hy =>
          dsimp only [succEmbed] at ha
          split at ha
          · rename_i a h; cases a
            · exact absurd (Or.inl (ThreadingSpace.ext h)) hy
            · exact absurd (Or.inr (ThreadingSpace.ext h)) hy
          · injection ha with hp hq; subst hp; subst hq
            exact ⟨mem_iUnion.mpr ⟨⟨lam, Order.lt_succ lam⟩, i.1.1.2⟩,
              mem_iUnion.mpr ⟨⟨lam, Order.lt_succ lam⟩, i.1.2.2⟩⟩
      · intro u hmem
        rw [hset] at hmem; obtain ⟨a, ha⟩ := hmem
        cases a with
        | base x =>
          have hlim := hlam.limConv u (ha.symm ▸ x.2)
          exact ⟨fun n ↦ hbase_sub (hlim.1 n),
            hlim.2.congr fun n ↦ (hbase_dist _ (hlim.1 n) _ (ha.symm ▸ x.2)).symm⟩
        | piece i y hy =>
          dsimp only [succEmbed] at ha
          split at ha
          · rename_i a h; cases a
            · exact absurd (Or.inl (ThreadingSpace.ext h)) hy
            · exact absurd (Or.inr (ThreadingSpace.ext h)) hy
          · cases ha
    · have hlimβ : Order.IsSuccLimit β :=
        Order.isSuccLimit_iff_of_orderBot.mpr ⟨h0,
          Order.isSuccPrelimit_of_succ_ne fun α hα ↦ hs ⟨α, hα.symm⟩⟩
      let U : Set SkeinCode := ⋃ α : Set.Iio β, skeinSet α.1
      let dU := unionDist β (fun α _ ↦ skeinRaw α)
      have hMU : IsSubsetMetric U dU := isSubsetMetric_union ih
      have hLimU := limConv_union ih
      let _ := subsetMetricSpace hMU
      have hinj : Function.Injective (limEmbed hMU) := limEmbed_injective hMU hLimU
      have hraw := skeinRaw_limit hlimβ
      have hset : skeinSet β = Set.range (limEmbed hMU) := by
        rw [skeinSet, hraw, skeinStepLim_fst hMU]
      have hdist : skeinDist β = transportDist (limEmbed hMU) := by
        rw [skeinDist, hraw, skeinStepLim_snd hMU]
      have hM : IsSubsetMetric (skeinSet β) (skeinDist β) := by
        rw [hset, hdist]; exact isSubsetMetric_transport hinj
      have hC : @CompleteSpace (skeinSet β) (subsetMetricSpace hM).toUniformSpace := by
        have : ∀ (S : Set SkeinCode) (d : SkeinCode → SkeinCode → ℝ)
            (_ : S = Set.range (limEmbed hMU)) (_ : d = transportDist (limEmbed hMU))
            (hM' : IsSubsetMetric S d),
            @CompleteSpace S (subsetMetricSpace hM').toUniformSpace := by
          rintro _ _ rfl rfl hM'; exact completeSpace_transport hinj
        exact this _ _ hset hdist hM
      have hU_sub : U ⊆ skeinSet β := fun x hx ↦ by
        rw [hset]; exact ⟨(⟨x, hx⟩ : U), limEmbed_coe hMU ⟨x, hx⟩⟩
      have hU_dist : ∀ x (hx : x ∈ U) y (hy : y ∈ U), skeinDist β x y = dU x y := fun x hx y hy ↦ by
        rw [hdist]
        change transportDist (limEmbed hMU) (⟨x, hx⟩ : U).1 (⟨y, hy⟩ : U).1 = dU x y
        rw [← limEmbed_coe hMU ⟨x, hx⟩, ← limEmbed_coe hMU ⟨y, hy⟩,
          transportDist_apply hinj, Completion.dist_eq]
        rfl
      refine ⟨hM, hC, ?_, ?_, ?_⟩
      · intro α hα
        rcases eq_or_lt_of_le hα with rfl | hlt
        · exact ⟨Subset.rfl, fun _ _ _ _ ↦ rfl⟩
        · have hsub : skeinSet α ⊆ U := fun x hx ↦ mem_iUnion.mpr ⟨⟨α, hlt⟩, hx⟩
          exact ⟨hsub.trans hU_sub, fun x hx y hy ↦
            (hU_dist x (hsub hx) y (hsub hy)).trans (unionDist_eq_of_inv ih ⟨α, hlt⟩ hx hy)⟩
      · intro p q γ t hmem
        rw [hset] at hmem; obtain ⟨z, hz⟩ := hmem
        by_cases hzr : z ∈ Set.range ((↑) : U → Completion U)
        · simp only [limEmbed, hzr, ↓reduceDIte] at hz
          obtain ⟨α, hα⟩ := mem_iUnion.mp (hz ▸ (Classical.choose hzr).2)
          have hprev := (ih α.1 α.2).threadPrev p q γ t hα
          have hsub_u : (⋃ η : Set.Iio α.1, skeinSet η.1) ⊆ U := fun w hw ↦ by
            obtain ⟨⟨η, hη⟩, hwη⟩ := mem_iUnion.mp hw
            exact mem_iUnion.mpr ⟨⟨η, mem_Iio.mpr (hη.trans α.2)⟩, hwη⟩
          exact ⟨hsub_u hprev.1, hsub_u hprev.2⟩
        · simp only [limEmbed, hzr, ↓reduceDIte] at hz; cases hz
      · intro u hmem
        rw [hset] at hmem; obtain ⟨z, hz⟩ := hmem
        by_cases hzr : z ∈ Set.range ((↑) : U → Completion U)
        · simp only [limEmbed, hzr, ↓reduceDIte] at hz
          have hlu : SkeinCode.lim u ∈ U := hz ▸ (Classical.choose hzr).2
          have hconv := hLimU u hlu
          exact ⟨fun n ↦ hU_sub (hconv.1 n),
            hconv.2.congr fun n ↦ (hU_dist _ (hconv.1 n) _ hlu).symm⟩
        · simp only [limEmbed, hzr, ↓reduceDIte] at hz
          injection hz with hu
          let v := Classical.choose (exists_seq_tendsto_completion z)
          have hv_lim : Tendsto (fun n ↦ ((v n : U) : Completion U)) atTop (nhds z) :=
            Classical.choose_spec (exists_seq_tendsto_completion z)
          have hu_eq : ∀ n, u n = (v n).1 := fun n ↦ (congrFun hu n).symm
          refine ⟨fun n ↦ hU_sub (hu_eq n ▸ (v n).2), ?_⟩
          refine (tendsto_iff_dist_tendsto_zero.mp hv_lim).congr fun n ↦ ?_
          have hzn : limEmbed hMU z = SkeinCode.lim u := by
            simp only [limEmbed, hzr, ↓reduceDIte]; exact congrArg SkeinCode.lim hu
          rw [hdist, hu_eq n, ← limEmbed_coe hMU (v n), ← hzn, transportDist_apply hinj]

/-- `skeinDist β` restricts to a metric on `skeinSet β` for every ordinal `β`. -/
theorem isSubsetMetric_skeinSet (β : Ordinal.{0}) :
    IsSubsetMetric (skeinSet β) (skeinDist β) :=
  (skeinInv_all β).isMetric

/-- `skeinSet β` is complete under `skeinDist β` for every ordinal `β`. -/
theorem completeSpace_skeinSet (β : Ordinal.{0}) :
    @CompleteSpace (skeinSet β) (subsetMetricSpace (isSubsetMetric_skeinSet β)).toUniformSpace :=
  (skeinInv_all β).isComplete

/-! ### The `β`-Skein Spaces and `Sk(ω₁)` -/

/-- The `β`-skein complete metric space `Sk(β)` for any ordinal `β`. -/
@[expose]
def SkeinSpace (β : Ordinal.{0}) : Type := {x : SkeinCode // x ∈ skeinSet β}

namespace SkeinSpace

noncomputable instance instMetricSpace (β : Ordinal.{0}) : MetricSpace (SkeinSpace β) :=
  subsetMetricSpace (isSubsetMetric_skeinSet β)

instance instCompleteSpace (β : Ordinal.{0}) : CompleteSpace (SkeinSpace β) :=
  completeSpace_skeinSet β

theorem dist_eq (β : Ordinal.{0}) (x y : SkeinSpace β) :
    dist x y = skeinDist β x.1 y.1 := rfl

end SkeinSpace

/-- The first uncountable ordinal `ω₁ = ℵ₁.ord`. -/
noncomputable def omega1 : Ordinal.{0} := (Cardinal.aleph 1).ord

/-- `ω₁` has uncountable cofinality (`ℵ₀ < ω₁.cof`). -/
theorem aleph0_lt_cof_omega1 : Cardinal.aleph0 < omega1.cof := by
  rw [omega1, Cardinal.isRegular_aleph_one.cof_ord]
  exact Cardinal.aleph0_lt_aleph_one

theorem isSuccLimit_of_aleph0_lt_cof {κ : Ordinal.{0}} (hκ : Cardinal.aleph0 < κ.cof) :
    Order.IsSuccLimit κ := by
  refine Order.isSuccLimit_iff_of_orderBot.mpr ⟨?_, Order.isSuccPrelimit_of_succ_ne fun α hα ↦ ?_⟩
  · rintro rfl
    change Cardinal.aleph0 < (0 : Ordinal.{0}).cof at hκ
    rw [Ordinal.cof_zero] at hκ
    exact not_lt_of_ge zero_le hκ
  · rw [← hα, Order.succ_eq_add_one, Ordinal.cof_add_one] at hκ
    exact not_lt_of_ge Cardinal.one_lt_aleph0.le hκ

theorem isSuccLimit_omega1 : Order.IsSuccLimit omega1 :=
  isSuccLimit_of_aleph0_lt_cof aleph0_lt_cof_omega1

private theorem iSup_lt_of_aleph0_lt_cof {κ : Ordinal.{0}} (hκ : Cardinal.aleph0 < κ.cof)
    {ι : Type} [Countable ι] (f : ι → Ordinal.{0}) (hf : ∀ i, f i < κ) :
    (⨆ i, f i) < κ :=
  Ordinal.iSup_lt_of_lt_cof (Cardinal.mk_le_aleph0.trans_lt hκ) hf

/-- If `ℵ₀ < κ.cof`, then `⋃ α < κ, skeinSet α` is already complete, so `skeinSet κ` equals it. -/
theorem skeinSet_eq_iUnion_of_aleph0_lt_cof {κ : Ordinal.{0}} (hκ : Cardinal.aleph0 < κ.cof) :
    skeinSet κ = ⋃ α : Set.Iio κ, skeinSet α.1 := by
  have hlim : Order.IsSuccLimit κ := isSuccLimit_of_aleph0_lt_cof hκ
  refine Subset.antisymm ?_ ?_
  · intro x hx
    let U : Set SkeinCode := ⋃ α : Set.Iio κ, skeinSet α.1
    let dU := unionDist κ (fun α _ ↦ skeinRaw α)
    have hMU : IsSubsetMetric U dU := isSubsetMetric_union fun α _ ↦ skeinInv_all α
    have hset : skeinSet κ = Set.range (limEmbed hMU) := by
      rw [skeinSet, skeinRaw_limit hlim, skeinStepLim_fst hMU]
    let _ := subsetMetricSpace hMU
    have hUC : CompleteSpace U := by
      refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
      have hidx : ∀ n : ℕ, ∃ α : Set.Iio κ, (u n).1 ∈ skeinSet α.1 :=
        fun n ↦ mem_iUnion.mp (u n).2
      choose idx hidx_mem using hidx
      let αstar : Ordinal.{0} := ⨆ n, (idx n).1
      have hαstar : αstar < κ :=
        iSup_lt_of_aleph0_lt_cof hκ (fun n ↦ (idx n).1) (fun n ↦ (idx n).2)
      have hbdd : BddAbove (Set.range fun n ↦ (idx n).1) :=
        ⟨κ, by rintro _ ⟨n, rfl⟩; exact (idx n).2.le⟩
      have hv_mem : ∀ n, (u n).1 ∈ skeinSet αstar := fun n ↦
        ((skeinInv_all αstar).mono (idx n).1 (le_ciSup hbdd n)).1 (hidx_mem n)
      let v : ℕ → SkeinSpace αstar := fun n ↦ ⟨(u n).1, hv_mem n⟩
      have hd_eq : ∀ m n, dist (v m) (v n) = dist (u m) (u n) := fun m n ↦ by
        rw [SkeinSpace.dist_eq]
        exact (unionDist_eq_of_inv (fun α _ ↦ skeinInv_all α) ⟨αstar, hαstar⟩
          (hv_mem m) (hv_mem n)).symm
      have hv_cauchy : CauchySeq v := by
        rw [Metric.cauchySeq_iff] at hu ⊢
        intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
        exact ⟨N, fun m hm n hn ↦ (hd_eq m n).symm ▸ hN m hm n hn⟩
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hv_cauchy
      refine ⟨⟨a.1, mem_iUnion.mpr ⟨⟨αstar, hαstar⟩, a.2⟩⟩, ?_⟩
      rw [Metric.tendsto_atTop] at ha ⊢
      intro ε hε; obtain ⟨N, hN⟩ := ha ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have heq : dist (u n) ⟨a.1, mem_iUnion.mpr ⟨⟨αstar, hαstar⟩, a.2⟩⟩ = dist (v n) a := by
        rw [SkeinSpace.dist_eq]
        exact unionDist_eq_of_inv (fun α _ ↦ skeinInv_all α) ⟨αstar, hαstar⟩ (hv_mem n) a.2
      rw [heq]; exact hN n hn
    rw [hset] at hx; obtain ⟨z, rfl⟩ := hx
    obtain ⟨u, hu⟩ := exists_seq_tendsto_completion z
    have hu_cauchy : CauchySeq u := by
      have hc := hu.cauchySeq
      rw [Metric.cauchySeq_iff] at hc ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hc ε hε
      exact ⟨N, fun m hm n hn ↦ by simpa only [Completion.dist_eq] using hN m hm n hn⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hcoe : Tendsto (fun n ↦ ((u n : U) : Completion U)) atTop (nhds (y : Completion U)) :=
      (Completion.continuous_coe U).tendsto y |>.comp hy
    rw [tendsto_nhds_unique hu hcoe, limEmbed_coe hMU y]
    exact y.2
  · intro x hx
    obtain ⟨α, hα⟩ := mem_iUnion.mp hx
    exact ((skeinInv_all κ).mono α.1 α.2.le).1 hα

/-- The main `ω₁`-skein complete metric space `Sk(ω₁)`. -/
abbrev SkOmega1 : Type := SkeinSpace omega1

/-- The closed subspace `Sk(β) ⊆ Sk(ω₁)` for any ordinal `β`. -/
@[expose]
def skSub (β : Ordinal.{0}) : Set SkOmega1 := {x | x.1 ∈ skeinSet β}

/-- The skein generation `G_β = Sk(β) \ ⋃_{α < β} Sk(α)` inside `Sk(ω₁)`. -/
@[expose]
def skGen (β : Ordinal.{0}) : Set SkOmega1 := skSub β \ ⋃ α : Set.Iio β, skSub α.1

theorem skSub_mono {α β : Ordinal.{0}} (h : α ≤ β) : skSub α ⊆ skSub β :=
  fun _ hx ↦ ((skeinInv_all β).mono α h).1 hx

@[simp]
theorem skSub_omega1 : skSub omega1 = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ x.2

theorem dist_eq_skeinDist {β : Ordinal.{0}} (hβ : β ≤ omega1) {x y : SkOmega1}
    (hx : x ∈ skSub β) (hy : y ∈ skSub β) :
    dist x y = skeinDist β x.1 y.1 :=
  (SkeinSpace.dist_eq omega1 x y).trans (((skeinInv_all omega1).mono β hβ).2 x.1 hx y.1 hy)

theorem exists_mem_skSub_lt_omega1 (x : SkOmega1) : ∃ α < omega1, x ∈ skSub α := by
  have hx : x.1 ∈ ⋃ α : Set.Iio omega1, skeinSet α.1 :=
    skeinSet_eq_iUnion_of_aleph0_lt_cof aleph0_lt_cof_omega1 ▸ x.2
  obtain ⟨⟨α, hα⟩, hxα⟩ := mem_iUnion.mp hx
  exact ⟨α, hα, hxα⟩

theorem skGen_omega1 : skGen omega1 = ∅ := by
  ext x
  simp only [skGen, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false, not_and, not_not]
  intro _
  obtain ⟨α, hα, hx⟩ := exists_mem_skSub_lt_omega1 x
  exact ⟨⟨α, hα⟩, hx⟩

/-- For every `β ≤ ω₁`, `skSub β` is isometric to `SkeinSpace β` via subtype inclusion. -/
noncomputable def skSubEquiv {β : Ordinal.{0}} (hβ : β ≤ omega1) : SkeinSpace β ≃ᵢ skSub β where
  toFun x := ⟨⟨x.1, ((skeinInv_all omega1).mono β hβ).1 x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Subtype.dist_eq, dist_eq_skeinDist hβ x.2 y.2, SkeinSpace.dist_eq]

theorem skSubEquiv_val {β : Ordinal.{0}} (hβ : β ≤ omega1) (x : SkeinSpace β) :
    (skSubEquiv hβ x).1.1 = x.1 := by rfl

/-- Every `skSub β` (`β ≤ ω₁`) is a closed subset of `Sk(ω₁)`. -/
theorem isClosed_skSub {β : Ordinal.{0}} (hβ : β ≤ omega1) : IsClosed (skSub β) :=
  (completeSpace_coe_iff_isComplete.mp
    (completeSpace_of_isometryEquiv (skSubEquiv hβ))).isClosed

/-- The first initial anchor point `A` of `Sk(0) ⊆ Sk(ω₁)`. -/
noncomputable def anchorA_sk : SkOmega1 :=
  ⟨.anchor false, ((skeinInv_all omega1).mono 0 zero_le).1
    (by rw [show skeinSet 0 = Set.range zeroEmbed from congrArg Prod.fst skeinRaw_zero]
        exact ⟨.anchorA, rfl⟩)⟩

/-- The second initial anchor point `B` of `Sk(0) ⊆ Sk(ω₁)`. -/
noncomputable def anchorB_sk : SkOmega1 :=
  ⟨.anchor true, ((skeinInv_all omega1).mono 0 zero_le).1
    (by rw [show skeinSet 0 = Set.range zeroEmbed from congrArg Prod.fst skeinRaw_zero]
        exact ⟨.anchorB, rfl⟩)⟩

theorem anchorA_sk_mem_skSub_zero : anchorA_sk ∈ skSub 0 := by
  change SkeinCode.anchor false ∈ skeinSet 0
  rw [skeinSet, skeinRaw_zero]; exact ⟨.anchorA, rfl⟩

theorem anchorB_sk_mem_skSub_zero : anchorB_sk ∈ skSub 0 := by
  change SkeinCode.anchor true ∈ skeinSet 0
  rw [skeinSet, skeinRaw_zero]; exact ⟨.anchorB, rfl⟩

theorem skSub_nonempty (β : Ordinal.{0}) : (skSub β).Nonempty :=
  ⟨anchorA_sk, skSub_mono zero_le anchorA_sk_mem_skSub_zero⟩

theorem skSub_zero : skSub 0 = {anchorA_sk, anchorB_sk} := by
  ext x
  simp only [skSub, Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  rw [skeinSet, skeinRaw_zero]
  constructor
  · rintro ⟨a, ha⟩
    cases a
    · left; exact Subtype.ext ha.symm
    · right; exact Subtype.ext ha.symm
  · rintro (rfl | rfl)
    · exact ⟨.anchorA, rfl⟩
    · exact ⟨.anchorB, rfl⟩

theorem dist_anchorA_sk_anchorB_sk : dist anchorA_sk anchorB_sk = 1 / 2 := by
  rw [dist_eq_skeinDist zero_le anchorA_sk_mem_skSub_zero anchorB_sk_mem_skSub_zero,
    skeinDist, skeinRaw_zero]
  change transportDist zeroEmbed (zeroEmbed .anchorA) (zeroEmbed .anchorB) = 1 / 2
  rw [transportDist_apply zeroEmbed_injective, AnchorPair.dist_anchorA_anchorB]

theorem anchorA_sk_ne_anchorB_sk : anchorA_sk ≠ anchorB_sk := fun h ↦ by
  have hd := dist_anchorA_sk_anchorB_sk
  rw [h, dist_self] at hd; norm_num at hd

/-- For a limit ordinal `β ≤ ω₁`, `skSub β = closure (⋃ α < β, skSub α)`. -/
theorem skSub_eq_closure_iUnion_of_isSuccLimit {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β)
    (hβω : β ≤ omega1) :
    skSub β = closure (⋃ α : Set.Iio β, skSub α.1) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    let U : Set SkeinCode := ⋃ α : Set.Iio β, skeinSet α.1
    let dU := unionDist β (fun α _ ↦ skeinRaw α)
    have hMU : IsSubsetMetric U dU := isSubsetMetric_union fun α _ ↦ skeinInv_all α
    have hLimU := limConv_union (β := β) fun α _ ↦ skeinInv_all α
    have hset : skeinSet β = Set.range (limEmbed hMU) := by
      rw [skeinSet, skeinRaw_limit hβ, skeinStepLim_fst hMU]
    have hdist : skeinDist β = transportDist (limEmbed hMU) := by
      rw [skeinDist, skeinRaw_limit hβ, skeinStepLim_snd hMU]
    let _ := subsetMetricSpace hMU
    have hinj := limEmbed_injective hMU hLimU
    obtain ⟨z, hz⟩ : x.1 ∈ Set.range (limEmbed hMU) := hset ▸ hx
    obtain ⟨u, hu⟩ := exists_seq_tendsto_completion z
    let seq : ℕ → SkOmega1 := fun n ↦
      ⟨(u n).1, ((skeinInv_all omega1).mono β hβω).1
        (hset ▸ ⟨(u n : U), limEmbed_coe hMU (u n)⟩)⟩
    refine mem_closure_iff_seq_limit.mpr ⟨seq, fun n ↦ ?_, ?_⟩
    · obtain ⟨α, hα⟩ := mem_iUnion.mp (u n).2
      exact mem_iUnion.mpr ⟨α, hα⟩
    · refine tendsto_iff_dist_tendsto_zero.mpr ?_
      refine (tendsto_iff_dist_tendsto_zero.mp hu).congr fun n ↦ ?_
      have hun_β : seq n ∈ skSub β :=
        show (u n).1 ∈ skeinSet β from hset ▸ ⟨(u n : U), limEmbed_coe hMU (u n)⟩
      rw [dist_eq_skeinDist hβω hun_β hx, hdist]
      change dist ((u n : U) : Completion U) z = transportDist (limEmbed hMU) (u n).1 x.1
      rw [← limEmbed_coe hMU (u n), ← hz, transportDist_apply hinj]
  · exact closure_minimal (iUnion_subset fun α ↦ skSub_mono α.2.le) (isClosed_skSub hβω)

/-! ### Skein Order of Points and Subsets -/

/-- The skein order `ord(p)` of a point `p ∈ Sk(ω₁)`: the least ordinal `α` with `p ∈ Sk(α)`. -/
@[expose]
noncomputable def skOrd (p : SkOmega1) : Ordinal.{0} := sInf {α : Ordinal.{0} | p ∈ skSub α}

theorem mem_skSub_skOrd (p : SkOmega1) : p ∈ skSub (skOrd p) :=
  csInf_mem (s := {α : Ordinal.{0} | p ∈ skSub α}) ⟨omega1, by simp⟩

theorem skOrd_le_iff {p : SkOmega1} {β : Ordinal.{0}} : skOrd p ≤ β ↔ p ∈ skSub β :=
  ⟨fun h ↦ skSub_mono h (mem_skSub_skOrd p), fun h ↦ csInf_le' h⟩

theorem skOrd_lt_omega1 (p : SkOmega1) : skOrd p < omega1 := by
  obtain ⟨α, hα, hx⟩ := exists_mem_skSub_lt_omega1 p
  exact (skOrd_le_iff.mpr hx).trans_lt hα

theorem mem_skGen_skOrd (p : SkOmega1) : p ∈ skGen (skOrd p) := by
  refine ⟨mem_skSub_skOrd p, ?_⟩
  simp only [mem_iUnion, not_exists]
  intro α hα
  exact not_lt_of_ge (skOrd_le_iff.mpr hα) α.2

theorem skOrd_eq_iff {p : SkOmega1} {β : Ordinal.{0}} : skOrd p = β ↔ p ∈ skGen β := by
  constructor
  · rintro rfl; exact mem_skGen_skOrd p
  · rintro ⟨hmem, hnot⟩
    refine le_antisymm (skOrd_le_iff.mpr hmem) ?_
    by_contra hlt
    exact hnot (mem_iUnion.mpr ⟨⟨skOrd p, lt_of_not_ge hlt⟩, mem_skSub_skOrd p⟩)

/-- The skein order `ord(S)` of a subset `S ⊆ Sk(ω₁)`: the least ordinal `α` with `S ⊆ Sk(α)`. -/
@[expose]
noncomputable def skOrdSet (S : Set SkOmega1) : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | S ⊆ skSub α}

theorem subset_skSub_skOrdSet (S : Set SkOmega1) : S ⊆ skSub (skOrdSet S) :=
  csInf_mem (s := {α : Ordinal.{0} | S ⊆ skSub α}) ⟨omega1, by simp⟩

theorem skOrdSet_le_iff {S : Set SkOmega1} {β : Ordinal.{0}} : skOrdSet S ≤ β ↔ S ⊆ skSub β :=
  ⟨fun h ↦ (subset_skSub_skOrdSet S).trans (skSub_mono h), fun h ↦ csInf_le' h⟩

theorem skOrdSet_le_omega1 (S : Set SkOmega1) : skOrdSet S ≤ omega1 :=
  skOrdSet_le_iff.mpr (by simp)

/-- Every separable subset of `Sk(ω₁)` is contained in `Sk(α)` for some countable ordinal `α < ω₁`.
-/
theorem exists_subset_skSub_of_isSeparable {S : Set SkOmega1}
    (hS : TopologicalSpace.IsSeparable S) :
    ∃ α < omega1, S ⊆ skSub α := by
  obtain ⟨D, hDc, hSD⟩ := hS
  have : Countable D := hDc.to_subtype
  let α : Ordinal.{0} := ⨆ x : D, skOrd x.1
  have hα : α < omega1 := iSup_lt_of_aleph0_lt_cof aleph0_lt_cof_omega1
    (fun x : D ↦ skOrd x.1) (fun x : D ↦ skOrd_lt_omega1 x.1)
  have hbdd : BddAbove (Set.range fun x : D ↦ skOrd x.1) :=
    ⟨omega1, by rintro _ ⟨x, rfl⟩; exact (skOrd_lt_omega1 x.1).le⟩
  have hDsub : D ⊆ skSub α := fun x hx ↦
    skSub_mono (le_ciSup hbdd ⟨x, hx⟩) (mem_skSub_skOrd x)
  exact ⟨α, hα, hSD.trans (closure_minimal hDsub (isClosed_skSub hα.le))⟩

theorem skOrdSet_lt_omega1_of_isSeparable {S : Set SkOmega1}
    (hS : TopologicalSpace.IsSeparable S) :
    skOrdSet S < omega1 := by
  obtain ⟨α, hα, hsub⟩ := exists_subset_skSub_of_isSeparable hS
  exact (skOrdSet_le_iff.mpr hsub).trans_lt hα

/-! ### Successor Stage Attachment Equivalence and Cardinality -/

/-- The canonical index set `Γ_λ` of ordered anchor pairs at stage `λ < ω₁`. -/
noncomputable abbrev skPairs (lam : Ordinal.{0}) : Set (skeinSet lam × skeinSet lam) :=
  PairIndex (skeinSet lam) (⋃ α : Set.Iio lam, skeinSet α.1) (skeinDist lam)

/-- The metric attachment type corresponding to stage `λ + 1`. -/
abbrev skSuccAttach (lam : Ordinal.{0}) : Type :=
  SuccAttachment (skeinSet lam) (⋃ α : Set.Iio lam, skeinSet α.1) (skeinDist lam)

noncomputable instance instMetricSpace_skSuccAttach (lam : Ordinal.{0}) :
    MetricSpace (skSuccAttach lam) :=
  succMetricSpace (isSubsetMetric_skeinSet lam)

/-- Exact isometric equivalence `skSuccAttach λ ≃ᵢ skSub (Order.succ λ)` for any `λ < ω₁`. -/
noncomputable def skSuccEquiv {lam : Ordinal.{0}} (hlam : lam < omega1) :
    skSuccAttach lam ≃ᵢ skSub (Order.succ lam) := by
  have hsucc_le : Order.succ lam ≤ omega1 := Order.succ_le_of_lt hlam
  let prev : Set SkeinCode := ⋃ α : Set.Iio lam, skeinSet α.1
  have hraw := skeinRaw_succ lam
  have hset : skeinSet (Order.succ lam) =
      Set.range (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)) := by
    rw [skeinSet, hraw, skeinStepSucc_fst (isSubsetMetric_skeinSet lam)]
  have hdist : skeinDist (Order.succ lam) =
      transportDist (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)) := by
    rw [skeinDist, hraw, skeinStepSucc_snd (isSubsetMetric_skeinSet lam)]
  have hinj : Function.Injective
      (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)) :=
    succEmbed_injective (skeinInv_all lam).threadPrev
  have hmem_succ : ∀ a : skSuccAttach lam, succEmbed a ∈ skeinSet (Order.succ lam) :=
    fun a ↦ hset ▸ ⟨a, rfl⟩
  have hmem_ran : ∀ y : skSub (Order.succ lam),
      y.1.1 ∈ Set.range (succEmbed (S := skeinSet lam) (prev := prev) (d := skeinDist lam)) :=
    fun y ↦ hset ▸ y.2
  refine
    { toFun := fun a ↦
        ⟨⟨succEmbed a, ((skeinInv_all omega1).mono _ hsucc_le).1 (hmem_succ a)⟩, hmem_succ a⟩
      invFun := fun y ↦ Classical.choose (hmem_ran y)
      left_inv := fun a ↦ hinj (Classical.choose_spec (hmem_ran
        ⟨⟨succEmbed a, ((skeinInv_all omega1).mono _ hsucc_le).1 (hmem_succ a)⟩, hmem_succ a⟩))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (Classical.choose_spec (hmem_ran y)))
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        rw [Subtype.dist_eq, dist_eq_skeinDist hsucc_le (hmem_succ a) (hmem_succ b)]
        dsimp only
        rw [hdist, transportDist_apply hinj] }

theorem skSuccEquiv_base {lam : Ordinal.{0}} (hlam : lam < omega1) (x : skeinSet lam) :
    (skSuccEquiv hlam (.base x)).1.1 = x.1 := by
  simp only [skSuccEquiv, succEmbed]
  rfl

theorem skSuccEquiv_dist_eq {lam : Ordinal.{0}} (hlam : lam < omega1)
    (a b : Attachment (skeinSet lam) (fun i : skPairs lam ↦ pairThreadSpace i)
      (fun _ ↦ ThreadingSpace.anchorSet)) :
    let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
    dist (skSuccEquiv hlam a).1 (skSuccEquiv hlam b).1 =
      @dist _ (Attachment.metricSpace pairAnchorMap
        (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
        (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
        (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j)).toDist a b :=
  (skSuccEquiv hlam).dist_eq a b

theorem skSuccEquiv_inclPiece_anchorA {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) :
    (skSuccEquiv hlam (Attachment.inclPiece pairAnchorMap i ThreadingSpace.anchorA)).1.1 =
      i.1.1.1 := by
  classical
  rw [Attachment.inclPiece_mem pairAnchorMap (Or.inl rfl), skSuccEquiv_base]
  simp [pairAnchorMap]

theorem skSuccEquiv_inclPiece_anchorB {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) :
    (skSuccEquiv hlam (Attachment.inclPiece pairAnchorMap i ThreadingSpace.anchorB)).1.1 =
      i.1.2.1 := by
  classical
  rw [Attachment.inclPiece_mem pairAnchorMap (Or.inr rfl), skSuccEquiv_base]
  simp [pairAnchorMap, ThreadingSpace.anchorA_ne_anchorB.symm]

/-- `Sk(ω₁)` has cardinality equal to the continuum `𝔠`. -/
theorem card_skOmega1 : #SkOmega1 = Cardinal.continuum := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans card_skeinCode_le_continuum) ?_
  have h0lt : (0 : Ordinal.{0}) < omega1 :=
    (zero_le : (0 : Ordinal.{0}) ≤ omega1).lt_of_ne isSuccLimit_omega1.ne_bot.symm
  have h0A : anchorA_sk.1 ∈ skeinSet 0 := anchorA_sk_mem_skSub_zero
  have h0B : anchorB_sk.1 ∈ skeinSet 0 := anchorB_sk_mem_skSub_zero
  have h0ne : anchorA_sk.1 ≠ anchorB_sk.1 := fun h ↦ anchorA_sk_ne_anchorB_sk (Subtype.ext h)
  have hdAB : skeinDist 0 anchorA_sk.1 anchorB_sk.1 = 1 / 2 := by
    rw [← dist_eq_skeinDist zero_le h0A h0B]; exact dist_anchorA_sk_anchorB_sk
  have hprev_empty : (⋃ α : Set.Iio (0 : Ordinal.{0}), skeinSet α.1) = ∅ := by
    ext z; simp
  have hpair_ex : Nonempty (skPairs 0) := by
    rcases trichotomous_of WellOrderingRel anchorA_sk.1 anchorB_sk.1 with hlt | heq | hgt
    · refine ⟨⟨(⟨anchorA_sk.1, h0A⟩, ⟨anchorB_sk.1, h0B⟩), ?_⟩⟩
      exact ⟨Or.inl (by rw [hprev_empty]; exact notMem_empty _), hlt,
        by rw [hdAB]; norm_num, by rw [hdAB]⟩
    · exact absurd heq h0ne
    · have hdBA : skeinDist 0 anchorB_sk.1 anchorA_sk.1 = 1 / 2 := by
        rw [(isSubsetMetric_skeinSet 0).2.1 _ h0B _ h0A, hdAB]
      refine ⟨⟨(⟨anchorB_sk.1, h0B⟩, ⟨anchorA_sk.1, h0A⟩), ?_⟩⟩
      exact ⟨Or.inl (by rw [hprev_empty]; exact notMem_empty _), hgt,
        by rw [hdBA]; norm_num, by rw [hdBA]⟩
  obtain ⟨i⟩ := hpair_ex
  let _ := subsetMetricSpace (isSubsetMetric_skeinSet 0)
  let _ := Attachment.metricSpace (Φ := pairAnchorMap (S := skeinSet 0)
    (prev := ⋃ α : Set.Iio (0 : Ordinal.{0}), skeinSet α.1) (d := skeinDist 0))
    (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
    (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
    (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet 0) j)
  have hinj : Function.Injective fun y : pairThreadSpace i ↦
      (skSuccEquiv h0lt (Attachment.inclPiece pairAnchorMap i y)).1 := fun y₁ y₂ h ↦
    (Attachment.isometry_inclPiece pairAnchorMap
      (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
      (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
      (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet 0) j) i).injective
      ((skSuccEquiv h0lt).injective (Subtype.ext h))
  calc
    Cardinal.continuum = #(pairThreadSpace i) :=
      (ThreadingSpace.card_eq_continuum (a := skeinDist 0 i.1.1.1 i.1.2.1)
        (ha := i.2.2.2.1) (ha1 := i.2.2.2.2.trans (by norm_num))).symm
    _ ≤ #SkOmega1 := Cardinal.mk_le_of_injective hinj

end Papers.arxiv_2206_10279
