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

public import Papers.arxiv_2206_10279.Skein.Threads

/-!
# Second Reduction: Ancestors and Ultrastability in `Sk(ω₁)`

This module formalizes Section 4.3 (*Second reduction: points in limit ordinal generations*) of
Petr Hájek and Andrés Quilis, *A complete metric space without non-trivial separable Lipschitz
retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`,
lines 931–1078).

For every countable ordinal $\beta < \omega_1$, we define the open neighborhood
$B(\mathrm{Sk}(\beta), r)^\circ = \{p \in \mathrm{Sk}(\omega_1) \mid
d(p, \mathrm{Sk}(\beta)) < r\}$, the set of order-$\beta$ ancestors
$P_\beta(p) = \{x \in \mathrm{Sk}(\beta) \mid d(p, x) = d(p, \mathrm{Sk}(\beta))\}$, and
$\beta$-stability. By transfinite induction on $\alpha = \mathrm{ord}\{p, q\}$ (base case
$\alpha = \beta + 1$, successor case $\alpha = \eta + 1$ with $\eta > \beta$, and limit case), we
prove Proposition `\label{ultrastability}` showing that every point in
$B(\mathrm{Sk}(\beta), 1/8)^\circ$ has a unique order-$\beta$ ancestor, that points with distinct
ancestors satisfy the exact additive distance identity, and hence that
$B(\mathrm{Sk}(\beta), 1/8)^\circ$ is $\beta$-stable. As consequences, we deduce Proposition
`\label{betaSkeinisRetractionofBall18}` ($1$-Lipschitz retraction onto $\mathrm{Sk}(\beta)$),
Lemma `\label{EngordarS}` (enlarging any separable subset to a closed separable subset closed
under $< 1/8$-ancestors), and Lemma `\label{Containedincountable}` (covering all
successor-generation points of a separable subset by countably many thread interiors).

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `openBallSet`, `mem_openBallSet_iff`, `isOpen_openBallSet`, `subset_openBallSet`,
  `openBallSet_mono`: open neighborhood $B(S, r)^\circ$ around $S \subseteq \mathrm{Sk}(\omega_1)$.
- `ancestors`, `ancestor`, `ancestor_mem_ancestors`, `ancestor_mem_skSub`,
  `ancestor_eq_of_unique`, `ancestors_of_mem_skSub`, `ancestor_of_mem_skSub`: order-$\beta$
  ancestors $P_\beta(p)$.
- `IsBetaStable`: $\beta$-stability predicate for subsets of $\mathrm{Sk}(\omega_1)$.
- `existsUnique_ancestor_of_mem_openBallSet`, `dist_eq_dist_ancestor_add`,
  `dist_eq_of_ancestor_ne`, `dist_ancestor_le_dist`, `ancestor_ancestor_eq`,
  `ancestor_mem_openBallSet`, `isBetaStable_openBallSet`, `ancestor_pairThread_mem_anchors`:
  Proposition `\label{ultrastability}`.
- `exists_oneLipschitz_retraction_openBallSet`: Proposition `\label{betaSkeinisRetractionofBall18}`.
- `exists_separable_ancestor_closed`: Lemma `\label{EngordarS}`.
- `exists_countable_threads_covering_succ_gen`: Lemma `\label{Containedincountable}`.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 4.3 (lines 935–950): `openBallSet`, `ancestors`, `ancestor`, `IsBetaStable`.
  - Proposition `\label{ultrastability}` (lines 954–1032):
    `existsUnique_ancestor_of_mem_openBallSet`, `dist_eq_dist_ancestor_add`,
    `dist_eq_of_ancestor_ne`, `dist_ancestor_le_dist`, `ancestor_ancestor_eq`,
    `ancestor_mem_openBallSet`, `isBetaStable_openBallSet`, `ancestor_pairThread_mem_anchors`.
  - Proposition `\label{betaSkeinisRetractionofBall18}` (lines 939–942, 1043–1045):
    `exists_oneLipschitz_retraction_openBallSet`.
  - Lemma `\label{EngordarS}` (lines 1048–1064): `exists_separable_ancestor_closed`.
  - Lemma `\label{Containedincountable}` (lines 1068–1078):
    `exists_countable_threads_covering_succ_gen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10279

open Filter Metric Set
open scoped NNReal Ordinal Topology

/-! ### Open Balls Around Subsets and Ancestors -/

/-- The open ball `B(S, r)° = {p ∈ Sk(ω₁) | d(p, S) < r}` around a subset `S ⊆ Sk(ω₁)`. -/
@[expose]
def openBallSet (S : Set SkOmega1) (r : ℝ) : Set SkOmega1 :=
  {p | Metric.infDist p S < r}

theorem mem_openBallSet_iff {S : Set SkOmega1} (hS : S.Nonempty) {r : ℝ} {p : SkOmega1} :
    p ∈ openBallSet S r ↔ ∃ x ∈ S, dist p x < r :=
  Metric.infDist_lt_iff hS

theorem isOpen_openBallSet (S : Set SkOmega1) (r : ℝ) : IsOpen (openBallSet S r) :=
  isOpen_lt (Metric.continuous_infDist_pt S) continuous_const

theorem subset_openBallSet {S : Set SkOmega1} {r : ℝ} (hr : 0 < r) : S ⊆ openBallSet S r := by
  intro x hx
  change Metric.infDist x S < r
  rwa [Metric.infDist_zero_of_mem hx]

theorem openBallSet_mono {S₁ S₂ : Set SkOmega1} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) {r : ℝ} :
    openBallSet S₁ r ⊆ openBallSet S₂ r := by
  intro p hp
  obtain ⟨x, hx, hpx⟩ := (mem_openBallSet_iff hS₁).mp hp
  exact (mem_openBallSet_iff (hS₁.mono hsub)).mpr ⟨x, hsub hx, hpx⟩

/-- The set `P_β(p) = {x ∈ Sk(β) | d(p, x) = d(p, Sk(β))}` of ancestors of `p` of order `β`. -/
@[expose]
def ancestors (β : Ordinal.{0}) (p : SkOmega1) : Set SkOmega1 :=
  {x ∈ skSub β | dist p x = Metric.infDist p (skSub β)}

/-- A chosen order-`β` ancestor of `p` when `ancestors β p` is nonempty, and `p` otherwise. -/
noncomputable def ancestor (β : Ordinal.{0}) (p : SkOmega1) : SkOmega1 := by
  classical
  exact if h : (ancestors β p).Nonempty then Classical.choose h else p

theorem ancestor_mem_ancestors {β : Ordinal.{0}} {p : SkOmega1} (h : (ancestors β p).Nonempty) :
    ancestor β p ∈ ancestors β p := by
  classical
  unfold ancestor
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem ancestor_mem_skSub {β : Ordinal.{0}} {p : SkOmega1} (h : (ancestors β p).Nonempty) :
    ancestor β p ∈ skSub β :=
  (ancestor_mem_ancestors h).1

theorem ancestor_eq_of_unique {β : Ordinal.{0}} {p x : SkOmega1}
    (hx : x ∈ ancestors β p) (huniq : ∀ y ∈ ancestors β p, y = x) :
    ancestor β p = x :=
  huniq _ (ancestor_mem_ancestors ⟨x, hx⟩)

theorem ancestors_of_mem_skSub {β : Ordinal.{0}} {x : SkOmega1} (hx : x ∈ skSub β) :
    ancestors β x = {x} := by
  refine Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have h0 : dist x y = 0 := hy.2.trans (Metric.infDist_zero_of_mem hx)
    exact mem_singleton_iff.mpr (dist_eq_zero.mp h0).symm
  · rcases mem_singleton_iff.mp hy with rfl
    exact ⟨hx, by rw [dist_self, Metric.infDist_zero_of_mem hx]⟩

theorem ancestor_of_mem_skSub {β : Ordinal.{0}} {x : SkOmega1} (hx : x ∈ skSub β) :
    ancestor β x = x := by
  have h := ancestors_of_mem_skSub hx
  exact ancestor_eq_of_unique (h ▸ mem_singleton x) fun y hy ↦ by
    rwa [h, mem_singleton_iff] at hy

/-- A subset `S ⊆ Sk(ω₁)` containing `Sk(β)` is `β`-stable if every point of `S` has a unique
order-`β` ancestor and `ancestor β` is a `1`-Lipschitz retraction of `S` onto `Sk(β)`. -/
@[expose]
def IsBetaStable (β : Ordinal.{0}) (S : Set SkOmega1) : Prop :=
  skSub β ⊆ S ∧ (∀ p ∈ S, ∃! x, x ∈ ancestors β p) ∧
  LipschitzOnWith 1 (ancestor β) S ∧
  (∀ p ∈ S, ancestor β p ∈ skSub β) ∧ (∀ x ∈ skSub β, ancestor β x = x)

/-- If `a ∈ Sk(β)` satisfies the boundness identity `d(p, z) = d(p, a) + d(a, z)` for every
`z ∈ Sk(β)`, then `a` is the unique order-`β` ancestor of `p`. -/
private theorem ancestor_of_bound {β : Ordinal.{0}} {p a : SkOmega1} (ha : a ∈ skSub β)
    (hbound : ∀ z ∈ skSub β, dist p z = dist p a + dist a z) :
    (∃! x, x ∈ ancestors β p) ∧ ancestor β p = a := by
  have hinf : Metric.infDist p (skSub β) = dist p a := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem ha) ?_
    rw [Metric.le_infDist (skSub_nonempty β)]
    intro z hz
    rw [hbound z hz]
    linarith [dist_nonneg (x := a) (y := z)]
  have ha_anc : a ∈ ancestors β p := ⟨ha, hinf.symm⟩
  have huniq : ∀ y ∈ ancestors β p, y = a := by
    intro y hy
    have h1 : dist p y = dist p a := hy.2.trans hinf
    have h2 : dist p y = dist p a + dist a y := hbound y hy.1
    have hd : dist a y = 0 := by linarith
    exact (dist_eq_zero.mp hd).symm
  exact ⟨⟨a, ha_anc, huniq⟩, ancestor_eq_of_unique ha_anc huniq⟩

/-! ### Base Case (`α = λ + 1`) of Proposition `\label{ultrastability}` -/

private theorem pairThread_bound_and_anchor {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point)
    (ht : inclPairThread hlam i γ t ∈ openBallSet (skSub lam) (1 / 8)) :
    (∃! x, x ∈ ancestors lam (inclPairThread hlam i γ t)) ∧
    ((ancestor lam (inclPairThread hlam i γ t) = skPairA hlam i ∧
        dist (inclPairThread hlam i γ t) (skPairA hlam i) ≤
          dist (inclPairThread hlam i γ t) (skPairB hlam i)) ∨
      (ancestor lam (inclPairThread hlam i γ t) = skPairB hlam i ∧
        dist (inclPairThread hlam i γ t) (skPairB hlam i) ≤
          dist (inclPairThread hlam i γ t) (skPairA hlam i))) ∧
    (∀ z ∈ skSub lam, dist (inclPairThread hlam i γ t) z =
      dist (inclPairThread hlam i γ t) (ancestor lam (inclPairThread hlam i γ t)) +
        dist (ancestor lam (inclPairThread hlam i γ t)) z) := by
  have hmin : min (dist (inclPairThread hlam i γ t) (skPairA hlam i))
      (dist (inclPairThread hlam i γ t) (skPairB hlam i)) < 1 / 8 :=
    (infDist_skSub_pairThread hlam i γ t).symm ▸ ht
  rcases le_total (dist (inclPairThread hlam i γ t) (skPairA hlam i))
      (dist (inclPairThread hlam i γ t) (skPairB hlam i)) with hle | hle
  · have hdA : dist (inclPairThread hlam i γ t) (skPairA hlam i) < 1 / 4 := by
      rw [min_eq_left hle] at hmin; linarith
    have hb := fun z hz ↦ dist_pairThread_base_of_lt_quarter_left hlam i γ t hdA hle (z := z) hz
    obtain ⟨huniq, heq⟩ := ancestor_of_bound (skPairA_mem_skSub hlam i) hb
    exact ⟨huniq, Or.inl ⟨heq, hle⟩, fun z hz ↦ by rw [heq]; exact hb z hz⟩
  · have hdB : dist (inclPairThread hlam i γ t) (skPairB hlam i) < 1 / 4 := by
      rw [min_eq_right hle] at hmin; linarith
    have hb := fun z hz ↦ dist_pairThread_base_of_lt_quarter_right hlam i γ t hdB hle (z := z) hz
    obtain ⟨huniq, heq⟩ := ancestor_of_bound (skPairB_mem_skSub hlam i) hb
    exact ⟨huniq, Or.inr ⟨heq, hle⟩, fun z hz ↦ by rw [heq]; exact hb z hz⟩

/-- For any thread point in `B(Sk(λ), 1/8)°`, its order-`λ` ancestor is one of its two anchors. -/
theorem ancestor_pairThread_mem_anchors {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i : skPairs lam} {γ : DeltaSeq} {t : (pairThread i γ).Point}
    (ht : inclPairThread hlam i γ t ∈ openBallSet (skSub lam) (1 / 8)) :
    ancestor lam (inclPairThread hlam i γ t) = skPairA hlam i ∨
      ancestor lam (inclPairThread hlam i γ t) = skPairB hlam i :=
  (pairThread_bound_and_anchor hlam i γ t ht).2.1.imp And.left And.left

private theorem mem_skGen_succ_of_notMem {lam : Ordinal.{0}} {p : SkOmega1}
    (hp_sub : p ∈ skSub (Order.succ lam)) (hp_not : p ∉ skSub lam) :
    p ∈ skGen (Order.succ lam) := by
  refine ⟨hp_sub, ?_⟩
  simp only [mem_iUnion, not_exists]
  exact fun α hα ↦ hp_not (skSub_mono (Order.le_of_lt_succ α.2) hα)

private theorem base_bound_of_mem_skSub_succ {lam : Ordinal.{0}} (hlam : lam < omega1)
    {p : SkOmega1} (hp_sub : p ∈ skSub (Order.succ lam))
    (hp : p ∈ openBallSet (skSub lam) (1 / 8)) :
    (∃! x, x ∈ ancestors lam p) ∧
    ∀ z ∈ skSub lam, dist p z = dist p (ancestor lam p) + dist (ancestor lam p) z := by
  by_cases hp_lam : p ∈ skSub lam
  · obtain ⟨huniq, heq⟩ := ancestor_of_bound hp_lam fun z _ ↦ by rw [dist_self, zero_add]
    exact ⟨huniq, fun z _ ↦ by rw [heq, dist_self, zero_add]⟩
  · obtain ⟨i, γ, hp_int⟩ :=
      exists_pairThread_of_mem_skGen hlam (mem_skGen_succ_of_notMem hp_sub hp_lam)
    obtain ⟨t, _, _, rfl⟩ := (mem_pairThreadInterior_iff hlam i γ).mp hp_int
    have h := pairThread_bound_and_anchor hlam i γ t hp
    exact ⟨h.1, h.2.2⟩

private theorem base_dist_of_ancestor_ne {lam : Ordinal.{0}} (hlam : lam < omega1)
    {p q : SkOmega1} (hp_sub : p ∈ skSub (Order.succ lam)) (hq_sub : q ∈ skSub (Order.succ lam))
    (hp : p ∈ openBallSet (skSub lam) (1 / 8)) (hq : q ∈ openBallSet (skSub lam) (1 / 8))
    (hne : ancestor lam p ≠ ancestor lam q) :
    dist p q = dist p (ancestor lam p) + dist (ancestor lam p) (ancestor lam q) +
      dist (ancestor lam q) q := by
  by_cases hp_lam : p ∈ skSub lam
  · by_cases hq_lam : q ∈ skSub lam
    · rw [ancestor_of_mem_skSub hp_lam, ancestor_of_mem_skSub hq_lam,
        dist_self, dist_self, zero_add, add_zero]
    · have hb := (base_bound_of_mem_skSub_succ hlam hq_sub hq).2 p hp_lam
      rw [ancestor_of_mem_skSub hp_lam, dist_self, zero_add, dist_comm p q, hb,
        dist_comm (ancestor lam q) p, dist_comm q (ancestor lam q), add_comm]
  · by_cases hq_lam : q ∈ skSub lam
    · have hb := (base_bound_of_mem_skSub_succ hlam hp_sub hp).2 q hq_lam
      rw [ancestor_of_mem_skSub hq_lam, dist_self, add_zero, hb]
    · obtain ⟨i₁, γ₁, hp_int⟩ :=
        exists_pairThread_of_mem_skGen hlam (mem_skGen_succ_of_notMem hp_sub hp_lam)
      obtain ⟨t₁, _, _, rfl⟩ := (mem_pairThreadInterior_iff hlam i₁ γ₁).mp hp_int
      obtain ⟨i₂, γ₂, hq_int⟩ :=
        exists_pairThread_of_mem_skGen hlam (mem_skGen_succ_of_notMem hq_sub hq_lam)
      obtain ⟨t₂, _, _, rfl⟩ := (mem_pairThreadInterior_iff hlam i₂ γ₂).mp hq_int
      have h1 := pairThread_bound_and_anchor hlam i₁ γ₁ t₁ hp
      have h2 := pairThread_bound_and_anchor hlam i₂ γ₂ t₂ hq
      have hd1 : dist (inclPairThread hlam i₁ γ₁ t₁)
          (ancestor lam (inclPairThread hlam i₁ γ₁ t₁)) < 1 / 8 := by
        rw [(ancestor_mem_ancestors h1.1.exists).2]; exact hp
      have hd2 : dist (inclPairThread hlam i₂ γ₂ t₂)
          (ancestor lam (inclPairThread hlam i₂ γ₂ t₂)) < 1 / 8 := by
        rw [(ancestor_mem_ancestors h2.1.exists).2]; exact hq
      by_cases hij : i₁ = i₂
      · subst hij
        rcases h1.2.1 with ⟨hA1, hle1⟩ | ⟨hB1, hle1⟩ <;>
          rcases h2.2.1 with ⟨hA2, hle2⟩ | ⟨hB2, hle2⟩
        · exact (hne (hA1.trans hA2.symm)).elim
        · rw [hA1] at hd1 ⊢; rw [hB2] at hd2 ⊢
          exact dist_pairThread_pairThread_same_pair hlam i₁ γ₁ γ₂ t₁ t₂ hd1 hle1 hd2 hle2
        · rw [hB1] at hd1 ⊢; rw [hA2] at hd2 ⊢
          have hsym := dist_pairThread_pairThread_same_pair hlam i₁ γ₂ γ₁ t₂ t₁ hd2 hle2 hd1 hle1
          rw [dist_comm] at hsym
          rw [hsym, dist_comm (skPairA hlam i₁) (skPairB hlam i₁),
            dist_comm (inclPairThread hlam i₁ γ₂ t₂) (skPairA hlam i₁),
            dist_comm (skPairB hlam i₁) (inclPairThread hlam i₁ γ₁ t₁)]
          ring
        · exact (hne (hB1.trans hB2.symm)).elim
      · exact dist_pairThread_pairThread_ne_pair hlam hij γ₁ γ₂ t₁ t₂ h1.2.1 h2.2.1
          (by linarith) (by linarith)

/-! ### Transfinite Induction for Proposition `\label{ultrastability}` -/

private def UltrastableAt (β α : Ordinal.{0}) : Prop :=
  (∀ p ∈ skSub α, p ∈ openBallSet (skSub β) (1 / 8) →
    (∃! x, x ∈ ancestors β p) ∧
    ∀ z ∈ skSub β, dist p z = dist p (ancestor β p) + dist (ancestor β p) z) ∧
  (∀ p ∈ skSub α, ∀ q ∈ skSub α,
    p ∈ openBallSet (skSub β) (1 / 8) → q ∈ openBallSet (skSub β) (1 / 8) →
    ancestor β p ≠ ancestor β q →
    dist p q = dist p (ancestor β p) + dist (ancestor β p) (ancestor β q) +
      dist (ancestor β q) q)

private theorem ultrastableAt_succ_step {β η : Ordinal.{0}} (hβη : β ≤ η) (hη : η < omega1)
    (ih : UltrastableAt β η) : UltrastableAt β (Order.succ η) := by
  have hsingle : ∀ p ∈ skSub (Order.succ η), p ∈ openBallSet (skSub β) (1 / 8) →
      ancestor η p ∈ skSub η ∧ ancestor η p ∈ openBallSet (skSub β) (1 / 8) ∧
      (∃! x, x ∈ ancestors β p) ∧ ancestor β p = ancestor β (ancestor η p) ∧
      (∀ z ∈ skSub η, dist p z = dist p (ancestor η p) + dist (ancestor η p) z) ∧
      (∀ z ∈ skSub β, dist p z = dist p (ancestor β p) + dist (ancestor β p) z) := by
    intro p hp_sub hp
    have hp_η := openBallSet_mono (skSub_nonempty β) (skSub_mono hβη) hp
    obtain ⟨huniq_η, hbound_η⟩ := base_bound_of_mem_skSub_succ hη hp_sub hp_η
    have hmem_η : ancestor η p ∈ skSub η := ancestor_mem_skSub huniq_η.exists
    have hball_η : ancestor η p ∈ openBallSet (skSub β) (1 / 8) := by
      obtain ⟨z₀, hz₀, hpz₀⟩ := (mem_openBallSet_iff (skSub_nonempty β)).mp hp
      have hb := hbound_η z₀ (skSub_mono hβη hz₀)
      exact (mem_openBallSet_iff (skSub_nonempty β)).mpr
        ⟨z₀, hz₀, by linarith [dist_nonneg (x := p) (y := ancestor η p)]⟩
    obtain ⟨huniq_β, hbound_β⟩ := ih.1 (ancestor η p) hmem_η hball_η
    let a := ancestor β (ancestor η p)
    have ha_mem : a ∈ skSub β := ancestor_mem_skSub huniq_β.exists
    have hbound_p : ∀ z ∈ skSub β, dist p z = dist p a + dist a z := fun z hz ↦ by
      linarith [hbound_η z (skSub_mono hβη hz), hbound_β z hz, hbound_η a (skSub_mono hβη ha_mem)]
    obtain ⟨huniq_p, heq_p⟩ := ancestor_of_bound ha_mem hbound_p
    exact ⟨hmem_η, hball_η, huniq_p, heq_p, hbound_η, fun z hz ↦ by rw [heq_p]; exact hbound_p z hz⟩
  refine ⟨fun p hp_sub hp ↦ ⟨(hsingle p hp_sub hp).2.2.1, (hsingle p hp_sub hp).2.2.2.2.2⟩,
    fun p hp_sub q hq_sub hp hq hne ↦ ?_⟩
  obtain ⟨hmp, hbp, hup, hcp, hηp, _⟩ := hsingle p hp_sub hp
  obtain ⟨hmq, hbq, huq, hcq, hηq, _⟩ := hsingle q hq_sub hq
  have hp_η := openBallSet_mono (skSub_nonempty β) (skSub_mono hβη) hp
  have hq_η := openBallSet_mono (skSub_nonempty β) (skSub_mono hβη) hq
  have hne_η : ancestor η p ≠ ancestor η q := fun h ↦ hne (by rw [hcp, hcq, h])
  have hd_η := base_dist_of_ancestor_ne hη hp_sub hq_sub hp_η hq_η hne_η
  have hd_β := ih.2 (ancestor η p) hmp (ancestor η q) hmq hbp hbq (by rwa [← hcp, ← hcq])
  rw [← hcp, ← hcq] at hd_β
  have h1 := hηp (ancestor β p) (skSub_mono hβη (ancestor_mem_skSub hup.exists))
  have h2 := hηq (ancestor β q) (skSub_mono hβη (ancestor_mem_skSub huq.exists))
  rw [dist_comm (ancestor η q) q] at hd_η
  rw [dist_comm (ancestor β q) (ancestor η q)] at hd_β
  rw [dist_comm (ancestor β q) q]
  linarith

private theorem ultrastableAt_limit_step {β α : Ordinal.{0}} (hβ : β < omega1)
    (hlim : Order.IsSuccLimit α) (hα : α < omega1)
    (ih : ∀ δ < α, UltrastableAt β δ) : UltrastableAt β α := by
  have hlip : ∀ u ∈ ⋃ δ : Set.Iio α, skSub δ.1, ∀ v ∈ ⋃ δ : Set.Iio α, skSub δ.1,
      u ∈ openBallSet (skSub β) (1 / 8) → v ∈ openBallSet (skSub β) (1 / 8) →
      dist (ancestor β u) (ancestor β v) ≤ dist u v := by
    intro u hu v hv hu_ball hv_ball
    obtain ⟨δ₁, hu₁⟩ := mem_iUnion.mp hu; obtain ⟨δ₂, hv₂⟩ := mem_iUnion.mp hv
    by_cases hne : ancestor β u = ancestor β v
    · rw [hne, dist_self]; exact dist_nonneg
    · have hd := (ih (max δ₁.1 δ₂.1) (max_lt δ₁.2 δ₂.2)).2 u (skSub_mono (le_max_left _ _) hu₁)
        v (skSub_mono (le_max_right _ _) hv₂) hu_ball hv_ball hne
      linarith [dist_nonneg (x := u) (y := ancestor β u), dist_nonneg (x := ancestor β v) (y := v)]
  have happrox : ∀ p ∈ skSub α, p ∈ openBallSet (skSub β) (1 / 8) →
      ∃ u : ℕ → SkOmega1,
        (∀ n, u n ∈ ⋃ δ : Set.Iio α, skSub δ.1) ∧ (∀ n, u n ∈ openBallSet (skSub β) (1 / 8)) ∧
        Tendsto u atTop (nhds p) ∧ (∃! x, x ∈ ancestors β p) ∧
        Tendsto (fun n ↦ ancestor β (u n)) atTop (nhds (ancestor β p)) ∧
        (∀ z ∈ skSub β, dist p z = dist p (ancestor β p) + dist (ancestor β p) z) := by
    intro p hp_sub hp
    have hp_cl : p ∈ closure (⋃ δ : Set.Iio α, skSub δ.1) :=
      skSub_eq_closure_iUnion_of_isSuccLimit hlim hα.le ▸ hp_sub
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hp_cl
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hseq_lim.eventually ((isOpen_openBallSet (skSub β) (1 / 8)).mem_nhds hp))
    let u : ℕ → SkOmega1 := fun n ↦ seq (n + N)
    have hu_mem : ∀ n, u n ∈ ⋃ δ : Set.Iio α, skSub δ.1 := fun n ↦ hseq_mem (n + N)
    have hu_ball : ∀ n, u n ∈ openBallSet (skSub β) (1 / 8) :=
      fun n ↦ hN (n + N) (Nat.le_add_left N n)
    have hu_lim : Tendsto u atTop (nhds p) := hseq_lim.comp (tendsto_add_atTop_nat N)
    let a : ℕ → SkOmega1 := fun n ↦ ancestor β (u n)
    have ha_mem : ∀ n, a n ∈ skSub β := fun n ↦ by
      obtain ⟨δ, hδ⟩ := mem_iUnion.mp (hu_mem n)
      exact ancestor_mem_skSub ((ih δ.1 δ.2).1 (u n) hδ (hu_ball n)).1.exists
    have ha_cauchy : CauchySeq a := by
      have hc := Metric.cauchySeq_iff.mp hu_lim.cauchySeq
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨M, hM⟩ := hc ε hε
      exact ⟨M, fun m hm n hn ↦
        (hlip (u m) (hu_mem m) (u n) (hu_mem n) (hu_ball m) (hu_ball n)).trans_lt (hM m hm n hn)⟩
    obtain ⟨pStar, hpStar⟩ := cauchySeq_tendsto_of_complete ha_cauchy
    have hpStar_mem : pStar ∈ skSub β :=
      (isClosed_skSub hβ.le).mem_of_tendsto hpStar (Eventually.of_forall ha_mem)
    have hbound : ∀ z ∈ skSub β, dist p z = dist p pStar + dist pStar z := fun z hz ↦ by
      have h1 : Tendsto (fun n ↦ dist (u n) z) atTop (nhds (dist p z)) :=
        hu_lim.dist tendsto_const_nhds
      have h2 := (hu_lim.dist hpStar).add (hpStar.dist (tendsto_const_nhds (x := z)))
      have heq : (fun n ↦ dist (u n) z) = fun n ↦ dist (u n) (a n) + dist (a n) z := funext fun n ↦
        by obtain ⟨δ, hδ⟩ := mem_iUnion.mp (hu_mem n)
           exact ((ih δ.1 δ.2).1 (u n) hδ (hu_ball n)).2 z hz
      exact tendsto_nhds_unique (heq ▸ h1) h2
    obtain ⟨huniq, heq_pStar⟩ := ancestor_of_bound hpStar_mem hbound
    exact ⟨u, hu_mem, hu_ball, hu_lim, huniq, by rwa [heq_pStar],
      fun z hz ↦ by rw [heq_pStar]; exact hbound z hz⟩
  refine ⟨fun p hp_sub hp ↦ ?_, fun p hp_sub q hq_sub hp hq hne ↦ ?_⟩
  · obtain ⟨_, _, _, _, huniq, _, hbound⟩ := happrox p hp_sub hp
    exact ⟨huniq, hbound⟩
  · obtain ⟨u, hu_mem, hu_ball, hu_lim, _, hua_lim, _⟩ := happrox p hp_sub hp
    obtain ⟨v, hv_mem, hv_ball, hv_lim, _, hva_lim, _⟩ := happrox q hq_sub hq
    have hev_ne : ∀ᶠ n in atTop, ancestor β (u n) ≠ ancestor β (v n) :=
      ((hua_lim.dist hva_lim).eventually (Ioi_mem_nhds (dist_pos.mpr hne))).mono fun _ ↦ dist_pos.mp
    have hev_eq : (fun n ↦ dist (u n) (v n)) =ᶠ[atTop]
        fun n ↦ dist (u n) (ancestor β (u n)) +
          dist (ancestor β (u n)) (ancestor β (v n)) + dist (ancestor β (v n)) (v n) :=
      hev_ne.mono fun n hn ↦ by
        obtain ⟨δ₁, hu₁⟩ := mem_iUnion.mp (hu_mem n); obtain ⟨δ₂, hv₂⟩ := mem_iUnion.mp (hv_mem n)
        exact (ih (max δ₁.1 δ₂.1) (max_lt δ₁.2 δ₂.2)).2 (u n) (skSub_mono (le_max_left _ _) hu₁)
          (v n) (skSub_mono (le_max_right _ _) hv₂) (hu_ball n) (hv_ball n) hn
    have h2 := ((hu_lim.dist hua_lim).add (hua_lim.dist hva_lim)).add (hva_lim.dist hv_lim)
    exact tendsto_nhds_unique ((hu_lim.dist hv_lim).congr' hev_eq) h2

private theorem ultrastableAt_of_lt_omega1 {β α : Ordinal.{0}}
    (hβ : β < omega1) (hα : α < omega1) : UltrastableAt β α := by
  refine (wellFounded_lt : WellFounded (· < · : Ordinal.{0} → Ordinal.{0} → Prop)).induction
    (C := fun α ↦ α < omega1 → UltrastableAt β α) α (fun α ih hα ↦ ?_) hα
  by_cases hle : α ≤ β
  · refine ⟨fun p hp_sub _ ↦ ?_, fun p hp_sub q hq_sub _ _ _ ↦ ?_⟩
    · obtain ⟨huniq, heq⟩ := ancestor_of_bound (skSub_mono hle hp_sub)
        fun z _ ↦ by rw [dist_self, zero_add]
      exact ⟨huniq, fun z _ ↦ by rw [heq, dist_self, zero_add]⟩
    · rw [ancestor_of_mem_skSub (skSub_mono hle hp_sub),
        ancestor_of_mem_skSub (skSub_mono hle hq_sub), dist_self, dist_self, zero_add, add_zero]
  · have hβα : β < α := lt_of_not_ge hle
    by_cases hs : ∃ η : Ordinal.{0}, α = Order.succ η
    · obtain ⟨η, rfl⟩ := hs
      have hη : η < omega1 := (Order.lt_succ η).trans hα
      exact ultrastableAt_succ_step (Order.le_of_lt_succ hβα) hη (ih η (Order.lt_succ η) hη)
    · have hlim : Order.IsSuccLimit α :=
        Order.isSuccLimit_iff_of_orderBot.mpr
          ⟨ne_of_gt (zero_le.trans_lt hβα),
            Order.isSuccPrelimit_of_succ_ne fun η hη ↦ hs ⟨η, hη.symm⟩⟩
      exact ultrastableAt_limit_step hβ hlim hα fun δ hδ ↦ ih δ hδ (hδ.trans hα)

/-! ### Public Statements of Proposition `\label{ultrastability}` and
Proposition `\label{betaSkeinisRetractionofBall18}` -/

/-- Proposition `\label{ultrastability}` (existence and uniqueness of order-`β` ancestors on
`B(Sk(β), 1/8)°`). -/
theorem existsUnique_ancestor_of_mem_openBallSet {β : Ordinal.{0}} (hβ : β < omega1)
    {p : SkOmega1} (hp : p ∈ openBallSet (skSub β) (1 / 8)) :
    ∃! x, x ∈ ancestors β p :=
  ((ultrastableAt_of_lt_omega1 hβ (skOrd_lt_omega1 p)).1 p (mem_skSub_skOrd p) hp).1

/-- Proposition `\label{ultrastability}` (boundness identity to `Sk(β)` for points in
`B(Sk(β), 1/8)°`). -/
theorem dist_eq_dist_ancestor_add {β : Ordinal.{0}} (hβ : β < omega1)
    {p : SkOmega1} (hp : p ∈ openBallSet (skSub β) (1 / 8))
    {x : SkOmega1} (hx : x ∈ skSub β) :
    dist p x = dist p (ancestor β p) + dist (ancestor β p) x :=
  ((ultrastableAt_of_lt_omega1 hβ (skOrd_lt_omega1 p)).1 p (mem_skSub_skOrd p) hp).2 x hx

/-- Proposition `\label{ultrastability}` (exact additive distance identity for points in
`B(Sk(β), 1/8)°` with distinct order-`β` ancestors). -/
theorem dist_eq_of_ancestor_ne {β : Ordinal.{0}} (hβ : β < omega1)
    {p q : SkOmega1} (hp : p ∈ openBallSet (skSub β) (1 / 8))
    (hq : q ∈ openBallSet (skSub β) (1 / 8)) (hne : ancestor β p ≠ ancestor β q) :
    dist p q = dist p (ancestor β p) + dist (ancestor β p) (ancestor β q) +
      dist (ancestor β q) q := by
  let α := max (skOrd p) (skOrd q)
  have hα : α < omega1 := max_lt (skOrd_lt_omega1 p) (skOrd_lt_omega1 q)
  exact (ultrastableAt_of_lt_omega1 hβ hα).2 p (skSub_mono (le_max_left _ _) (mem_skSub_skOrd p))
    q (skSub_mono (le_max_right _ _) (mem_skSub_skOrd q)) hp hq hne

/-- The order-`β` ancestor map is `1`-Lipschitz on `B(Sk(β), 1/8)°`. -/
theorem dist_ancestor_le_dist {β : Ordinal.{0}} (hβ : β < omega1)
    {p q : SkOmega1} (hp : p ∈ openBallSet (skSub β) (1 / 8))
    (hq : q ∈ openBallSet (skSub β) (1 / 8)) :
    dist (ancestor β p) (ancestor β q) ≤ dist p q := by
  by_cases hne : ancestor β p = ancestor β q
  · rw [hne, dist_self]; exact dist_nonneg
  · have hd := dist_eq_of_ancestor_ne hβ hp hq hne
    linarith [dist_nonneg (x := p) (y := ancestor β p), dist_nonneg (x := ancestor β q) (y := q)]

/-- For `β ≤ η < ω₁`, taking the order-`η` ancestor preserves membership in `B(Sk(β), 1/8)°`. -/
theorem ancestor_mem_openBallSet {β η : Ordinal.{0}} (hβη : β ≤ η) (hη : η < omega1)
    {p : SkOmega1} (hp : p ∈ openBallSet (skSub β) (1 / 8)) :
    ancestor η p ∈ openBallSet (skSub β) (1 / 8) := by
  have hp_η : p ∈ openBallSet (skSub η) (1 / 8) :=
    openBallSet_mono (skSub_nonempty β) (skSub_mono hβη) hp
  obtain ⟨z, hz, hpz⟩ := (mem_openBallSet_iff (skSub_nonempty β)).mp hp
  have hb := dist_eq_dist_ancestor_add hη hp_η (skSub_mono hβη hz)
  exact (mem_openBallSet_iff (skSub_nonempty β)).mpr
    ⟨z, hz, by linarith [dist_nonneg (x := p) (y := ancestor η p)]⟩

/-- Tower property `P_β(P_η(p)) = P_β(p)` for `β ≤ η < ω₁` and `p ∈ B(Sk(β), 1/8)°`. -/
theorem ancestor_ancestor_eq {β η : Ordinal.{0}} (hβη : β ≤ η) (hη : η < omega1)
    {p : SkOmega1} (hp : p ∈ openBallSet (skSub β) (1 / 8)) :
    ancestor β (ancestor η p) = ancestor β p := by
  have hβ : β < omega1 := hβη.trans_lt hη
  have hp_η : p ∈ openBallSet (skSub η) (1 / 8) :=
    openBallSet_mono (skSub_nonempty β) (skSub_mono hβη) hp
  have hanc_ball : ancestor η p ∈ openBallSet (skSub β) (1 / 8) :=
    ancestor_mem_openBallSet hβη hη hp
  let a := ancestor β (ancestor η p)
  have ha_mem : a ∈ skSub β :=
    ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hβ hanc_ball).exists
  have hbound : ∀ z ∈ skSub β, dist p z = dist p a + dist a z := by
    intro z hz
    have h1 := dist_eq_dist_ancestor_add hη hp_η (skSub_mono hβη hz)
    have h2 := dist_eq_dist_ancestor_add hβ hanc_ball hz
    have h3 := dist_eq_dist_ancestor_add hη hp_η (skSub_mono hβη ha_mem)
    linarith
  exact (ancestor_of_bound ha_mem hbound).2.symm

/-- Proposition `\label{ultrastability}`: `B(Sk(β), 1/8)°` is `β`-stable for every `β < ω₁`. -/
theorem isBetaStable_openBallSet {β : Ordinal.{0}} (hβ : β < omega1) :
    IsBetaStable β (openBallSet (skSub β) (1 / 8)) := by
  refine ⟨subset_openBallSet (by norm_num),
    fun p hp ↦ existsUnique_ancestor_of_mem_openBallSet hβ hp,
    LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_,
    fun p hp ↦ ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hβ hp).exists,
    fun x hx ↦ ancestor_of_mem_skSub hx⟩
  simpa using dist_ancestor_le_dist hβ hp hq

/-- Proposition `\label{betaSkeinisRetractionofBall18}`: for every `β < ω₁`, `Sk(β)` is a
`1`-Lipschitz retract of the open ball `B(Sk(β), 1/8)°`. -/
theorem exists_oneLipschitz_retraction_openBallSet {β : Ordinal.{0}} (hβ : β < omega1) :
    ∃ P : SkOmega1 → SkOmega1,
      LipschitzOnWith 1 P (openBallSet (skSub β) (1 / 8)) ∧
      (∀ p ∈ openBallSet (skSub β) (1 / 8), P p ∈ skSub β) ∧
      (∀ x ∈ skSub β, P x = x) := by
  have h := isBetaStable_openBallSet hβ
  exact ⟨ancestor β, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Countability of Ancestor Orbits and Lemma `\label{EngordarS}` -/

private theorem countable_of_strictAnti_ordinal {S : Set Ordinal.{0}} {f : S → ℝ}
    (hf : StrictAnti f) : S.Countable := by
  classical
  let above (a : S) : Set Ordinal.{0} := {β | β ∈ S ∧ a.1 < β}
  let g : S → Option ℚ := fun a ↦
    if h : (above a).Nonempty then
      some (Classical.choose (exists_rat_btwn
        (hf (show a < ⟨sInf (above a), (csInf_mem h).1⟩ from (csInf_mem h).2))))
    else none
  have hcontra : ∀ x y : S, x < y → g x = g y → False := by
    intro x y hxy hgx
    have hx_ne : (above x).Nonempty := ⟨y.1, y.2, hxy⟩
    let mx : S := ⟨sInf (above x), (csInf_mem hx_ne).1⟩
    have hmx_gt : x < mx := (csInf_mem hx_ne).2
    have hgx_val : g x = some (Classical.choose (exists_rat_btwn (hf hmx_gt))) := by
      simp only [g, hx_ne, ↓reduceDIte]
    have hy_ne : (above y).Nonempty := by
      by_contra hny
      have hgy_none : g y = none := by simp only [g, hny, ↓reduceDIte]
      rw [hgx_val, hgy_none] at hgx; cases hgx
    let my : S := ⟨sInf (above y), (csInf_mem hy_ne).1⟩
    have hmy_gt : y < my := (csInf_mem hy_ne).2
    have hgy_val : g y = some (Classical.choose (exists_rat_btwn (hf hmy_gt))) := by
      simp only [g, hy_ne, ↓reduceDIte]
    rw [hgx_val, hgy_val] at hgx
    injection hgx with hq
    have hq1 := Classical.choose_spec (exists_rat_btwn (hf hmx_gt))
    have hq2 := Classical.choose_spec (exists_rat_btwn (hf hmy_gt))
    have hle : f y ≤ f mx := hf.antitone (show mx.1 ≤ y.1 from csInf_le' ⟨y.2, hxy⟩)
    rw [hq] at hq1; linarith [hq1.1, hq2.2]
  have hginj : Function.Injective g := fun a₁ a₂ hEq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra a₁ a₂ hlt hEq
    · exact hcontra a₂ a₁ hgt hEq.symm
  exact Set.countable_coe_iff.mp hginj.countable

private def allAncestors (x : SkOmega1) : Set SkOmega1 :=
  {y | ∃ β < omega1, x ∈ openBallSet (skSub β) (1 / 8) ∧ y = ancestor β x}

private theorem ancestor_skOrd_eq_self_of_mem_allAncestors {x y : SkOmega1}
    (hy : y ∈ allAncestors x) :
    x ∈ openBallSet (skSub (skOrd y)) (1 / 8) ∧ ancestor (skOrd y) x = y := by
  obtain ⟨β, hβ, hxβ, rfl⟩ := hy
  have hex := (existsUnique_ancestor_of_mem_openBallSet hβ hxβ).exists
  have hord_le : skOrd (ancestor β x) ≤ β := skOrd_le_iff.mpr (ancestor_mem_skSub hex)
  have hd_lt : dist x (ancestor β x) < 1 / 8 := by rw [(ancestor_mem_ancestors hex).2]; exact hxβ
  have hx_ord : x ∈ openBallSet (skSub (skOrd (ancestor β x))) (1 / 8) :=
    (mem_openBallSet_iff (skSub_nonempty _)).mpr ⟨ancestor β x, mem_skSub_skOrd _, hd_lt⟩
  exact ⟨hx_ord, by
    rw [← ancestor_ancestor_eq hord_le hβ hx_ord, ancestor_of_mem_skSub (mem_skSub_skOrd _)]⟩

private theorem countable_allAncestors (x : SkOmega1) : (allAncestors x).Countable := by
  let S : Set Ordinal.{0} := skOrd '' allAncestors x
  have hS_count : S.Countable := by
    refine countable_of_strictAnti_ordinal (f := fun α : S ↦ dist x (ancestor α.1 x)) ?_
    intro α₁ α₂ hlt
    obtain ⟨y₁, hy₁, hα₁⟩ := α₁.2; obtain ⟨y₂, hy₂, hα₂⟩ := α₂.2
    have h1 := ancestor_skOrd_eq_self_of_mem_allAncestors hy₁
    have h2 := ancestor_skOrd_eq_self_of_mem_allAncestors hy₂
    have hne : y₁ ≠ y₂ := fun h ↦
      ne_of_lt hlt (Subtype.ext (hα₁.symm.trans ((congrArg skOrd h).trans hα₂)))
    have hy1_sub2 : y₁ ∈ skSub (skOrd y₂) :=
      skSub_mono (show skOrd y₁ ≤ skOrd y₂ by rw [hα₁, hα₂]; exact hlt.le) (mem_skSub_skOrd y₁)
    have hb := dist_eq_dist_ancestor_add (skOrd_lt_omega1 y₂) h2.1 hy1_sub2
    rw [h2.2] at hb
    change dist x (ancestor α₂.1 x) < dist x (ancestor α₁.1 x)
    rw [← hα₁, ← hα₂, h1.2, h2.2, hb]
    linarith [dist_pos.mpr hne.symm]
  exact (hS_count.image (fun α ↦ ancestor α x)).mono
    (show allAncestors x ⊆ (fun α ↦ ancestor α x) '' S from fun y hy ↦
      ⟨skOrd y, ⟨y, hy, rfl⟩, (ancestor_skOrd_eq_self_of_mem_allAncestors hy).2⟩)

/-- Lemma `\label{EngordarS}`: every separable subset `S ⊆ Sk(ω₁)` is contained in a closed
separable subset `S'` closed under taking order-`β` ancestors at distance `< 1 / 8`. -/
theorem exists_separable_ancestor_closed {S : Set SkOmega1}
    (hS : TopologicalSpace.IsSeparable S) :
    ∃ S' : Set SkOmega1,
      IsClosed S' ∧ TopologicalSpace.IsSeparable S' ∧ S ⊆ S' ∧
      ∀ x ∈ S', ∀ β < omega1, x ∈ openBallSet (skSub β) (1 / 8) → ancestor β x ∈ S' := by
  obtain ⟨D, hDc, hSD⟩ := hS
  let step : Set SkOmega1 → Set SkOmega1 := fun E ↦ E ∪ ⋃ x ∈ E, allAncestors x
  have hiter_count : ∀ n : ℕ, (step^[n] D).Countable := by
    intro n
    induction n with
    | zero => exact hDc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.union (ih.biUnion fun x _ ↦ countable_allAncestors x)
  let D' : Set SkOmega1 := ⋃ n : ℕ, step^[n] D
  have hD'_anc : ∀ x ∈ D', ∀ β < omega1, x ∈ openBallSet (skSub β) (1 / 8) →
      ancestor β x ∈ D' := fun x hx β hβ hx_ball ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (mem_biUnion hn ⟨β, hβ, hx_ball, rfl⟩)
  refine ⟨closure D', isClosed_closure, ⟨D', Set.countable_iUnion hiter_count, Subset.rfl⟩,
    hSD.trans (closure_mono fun x hx ↦ mem_iUnion.mpr ⟨0, hx⟩), ?_⟩
  intro x hx β hβ hx_ball
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hu_lim.eventually ((isOpen_openBallSet (skSub β) (1 / 8)).mem_nhds hx_ball))
  let v : ℕ → SkOmega1 := fun n ↦ u (n + N)
  have hv_ball : ∀ n, v n ∈ openBallSet (skSub β) (1 / 8) :=
    fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hv_lim : Tendsto v atTop (nhds x) := hu_lim.comp (tendsto_add_atTop_nat N)
  have ha_lim : Tendsto (fun n ↦ ancestor β (v n)) atTop (nhds (ancestor β x)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_ancestor_le_dist hβ (hv_ball n) hx_ball)
      (tendsto_iff_dist_tendsto_zero.mp hv_lim)
  exact mem_closure_iff_seq_limit.mpr
    ⟨fun n ↦ ancestor β (v n), fun n ↦ hD'_anc (v n) (hu_mem (n + N)) β hβ (hv_ball n), ha_lim⟩

/-! ### Lemma `\label{Containedincountable}` -/

private theorem isOpen_ancestor_preimage_pairThreadInterior {lam : Ordinal.{0}}
    (hlam : lam < omega1) (i : skPairs lam) (γ : DeltaSeq) :
    IsOpen {z : SkOmega1 | z ∈ openBallSet (skSub (Order.succ lam)) (1 / 8) ∧
      ancestor (Order.succ lam) z ∈ pairThreadInterior hlam i γ} := by
  have hsucc : Order.succ lam < omega1 := isSuccLimit_omega1.succ_lt hlam
  rw [Metric.isOpen_iff]
  rintro z ⟨hz_ball, hz_int⟩
  have hza_mem : ancestor (Order.succ lam) z ∈ skSub (Order.succ lam) :=
    ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hsucc hz_ball).exists
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_pairThreadInterior_in_skSub hlam i γ)
    ⟨ancestor (Order.succ lam) z, hza_mem⟩ hz_int
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp
    (isOpen_openBallSet (skSub (Order.succ lam)) (1 / 8)) z hz_ball
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  have hy_lt : dist y z < min r₁ r₂ := Metric.mem_ball.mp hy
  have hy_ball : y ∈ openBallSet (skSub (Order.succ lam)) (1 / 8) :=
    hball₂ (Metric.mem_ball.mpr (lt_of_lt_of_le hy_lt (min_le_right _ _)))
  have hya_mem : ancestor (Order.succ lam) y ∈ skSub (Order.succ lam) :=
    ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hsucc hy_ball).exists
  have hdist_anc : dist (⟨ancestor (Order.succ lam) y, hya_mem⟩ : skSub (Order.succ lam))
      ⟨ancestor (Order.succ lam) z, hza_mem⟩ < r₁ := by
    rw [Subtype.dist_eq]
    exact (dist_ancestor_le_dist hsucc hy_ball hz_ball).trans_lt
      (lt_of_lt_of_le hy_lt (min_le_left _ _))
  exact ⟨hy_ball, hball₁ (Metric.mem_ball.mpr hdist_anc)⟩

/-- Lemma `\label{Containedincountable}`: for every separable subset `S ⊆ Sk(ω₁)`, there exists a
countable family of threads whose interiors cover all points of `S` lying in successor generations.
-/
theorem exists_countable_threads_covering_succ_gen {S : Set SkOmega1}
    (hS : TopologicalSpace.IsSeparable S) :
    ∃ T : Set (Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq),
      T.Countable ∧
      ∀ x ∈ S, ∀ (lam : Ordinal.{0}) (hlam : lam < omega1),
        x ∈ skGen (Order.succ lam) →
        ∃ i γ, (⟨⟨lam, hlam⟩, i, γ⟩ :
          Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq) ∈ T ∧
          x ∈ pairThreadInterior hlam i γ := by
  obtain ⟨D, hDc, hSD⟩ := hS
  let Idx := Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq
  let U : Idx → Set SkOmega1 := fun p ↦
    {z | z ∈ openBallSet (skSub (Order.succ p.1.1)) (1 / 8) ∧
      ancestor (Order.succ p.1.1) z ∈ pairThreadInterior p.1.2 p.2.1 p.2.2}
  let J : SkOmega1 → Set Idx := fun d ↦ {p | d ∈ U p}
  have hJ_count : ∀ d : SkOmega1, (J d).Countable := by
    intro d
    let φ : J d → allAncestors d := fun p ↦
      ⟨ancestor (Order.succ p.1.1.1) d,
        ⟨Order.succ p.1.1.1, isSuccLimit_omega1.succ_lt p.1.1.2, p.2.1, rfl⟩⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨⟨lam₁, hlam₁⟩, i₁, γ₁⟩, hp₁⟩ ⟨⟨⟨lam₂, hlam₂⟩, i₂, γ₂⟩, hp₂⟩ heq
      have ha_eq : ancestor (Order.succ lam₁) d = ancestor (Order.succ lam₂) d :=
        congrArg Subtype.val heq
      have hord₁ : skOrd (ancestor (Order.succ lam₁) d) = Order.succ lam₁ :=
        skOrd_eq_iff.mpr (pairThreadInterior_subset_skGen hlam₁ i₁ γ₁ hp₁.2)
      have hord₂ : skOrd (ancestor (Order.succ lam₂) d) = Order.succ lam₂ :=
        skOrd_eq_iff.mpr (pairThreadInterior_subset_skGen hlam₂ i₂ γ₂ hp₂.2)
      have hlam_eq : lam₁ = lam₂ :=
        Order.succ_injective (hord₁.symm.trans ((congrArg skOrd ha_eq).trans hord₂))
      subst hlam_eq
      have hmem₁ : ancestor (Order.succ lam₁) d ∈ pairThreadInterior hlam₁ i₁ γ₁ := hp₁.2
      have hmem₂ : ancestor (Order.succ lam₁) d ∈ pairThreadInterior hlam₁ i₂ γ₂ := by
        rw [ha_eq]; exact hp₂.2
      have hiγ : i₁ = i₂ ∧ γ₁ = γ₂ := by
        by_contra hne
        have hdisj := disjoint_pairThreadInterior hlam₁ (not_and_or.mp hne)
        exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
      rcases hiγ with ⟨rfl, rfl⟩
      rfl
    have _ : Countable (allAncestors d) := (countable_allAncestors d).to_subtype
    exact Set.countable_coe_iff.mp hφ_inj.countable
  refine ⟨⋃ d ∈ D, J d, hDc.biUnion fun d _ ↦ hJ_count d, ?_⟩
  intro x hxS lam hlam hx_gen
  obtain ⟨i, γ, hx_int⟩ := exists_pairThread_of_mem_skGen hlam hx_gen
  let p : Idx := ⟨⟨lam, hlam⟩, i, γ⟩
  have hx_sub : x ∈ skSub (Order.succ lam) := hx_gen.1
  have hx_U : x ∈ U p :=
    ⟨subset_openBallSet (by norm_num) hx_sub, by rwa [ancestor_of_mem_skSub hx_sub]⟩
  have hU_open : IsOpen (U p) := isOpen_ancestor_preimage_pairThreadInterior hlam i γ
  obtain ⟨d, hd_U, hd_D⟩ := mem_closure_iff.mp (hSD hxS) (U p) hU_open hx_U
  exact ⟨i, γ, mem_biUnion hd_D hd_U, hx_int⟩

end Papers.arxiv_2206_10279
