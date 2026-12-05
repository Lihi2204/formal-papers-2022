module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.ContinuousMap.CEmbedded
public import Papers.arxiv_2211_16545.Defs
public import Papers.arxiv_2211_16545.Helpers

/-!
# The Intermediate Plank $P$: Ensuring $C^*$-Embeddedness (`arXiv:2211.16545`)

This module formalizes the second half of Section 3 (Subsection "Ensuring $C^*$-embeddedness") and
the corresponding overview in the Introduction of Dow--Hart--van Mill--Vermeer, *Some realcompact
spaces* (`arXiv:2211.16545`).

Modifying the second factor of $\mathbb{J}$ from $A(\aleph_0)$ to $\beta\omega_0$ yields the
intermediate plank
$P = ((\omega_1 + 1) \times \beta\omega_0) \setminus (\{\omega_1\} \times \omega_0^*)$
(`Papers.arxiv_2211_16545.PlankP`):

1. **Subspace structure and $C^*$-embeddedness of $R$**: the right-hand side
   $R = \{\omega_1\} \times \omega_0$ (`plankPRight`) is a closed copy of $\mathbb{N}$ that is
   $C^*$-embedded in $P$ (`isCStarEmbedded_plankPRight`), because bounded continuous functions on
   $R$ extend via $\beta\omega_0$ along every vertical slice.
2. **Failure of $C$-embedding and non-normality**: continuous functions on $P$ stabilize on
   countable tails of vertical slices (`exists_tail_eq_of_continuous_plankP`), so every continuous
   real-valued function on $P$ is bounded on $R$ (`isBounded_rightPt_of_continuous_plankP`). Hence
   no closed copy of $\mathbb{N}$ inside $R$ is $C$-embedded in $P$
   (`forall_isClosedCopyOfNat_subset_plankPRight_not_isCEmbedded`, `not_isCEmbedded_plankPRight`),
   and $P$ is not normal (`not_normalSpace_plankP`).
3. **Failure of realcompactness and pseudocompactness**: for every $u \in \omega_0^*$, the tail
   cylinders $[\alpha, \omega_1) \times W$ ($u \in W \in \mathcal{Z}(\omega_0^*)$) generate a free
   zero-set ultrafilter `plankPZeroSetFilter u` with the countable intersection property
   (`not_isRealcompactSpace_plankP`), and the diagonal
   $\{\langle n, \eta(n) \rangle : n \in \omega_0\}$ is a clopen closed copy of $\mathbb{N}$
   (`isClopen_plankPDiag`, `not_isPseudocompact_plankP`).

## Main declarations

- `t35Space_plankP`, `PlankP.continuous_val`, `PlankP.cell`, `PlankP.natCell`, `PlankP.rightPt`,
  `plankPRight`, `plankPTop`, `isClosed_plankPRight`, `isClosed_plankPTop`,
  `plankPRightHomeomorphNat`, `isClosedCopyOfNat_plankPRight`, `isCStarEmbedded_plankPRight`:
  subspace structure of $P$ and $C^*$-embeddedness of $R$.
- `exists_tail_eq_of_continuous_plankP`, `isBounded_rightPt_of_continuous_plankP`,
  `forall_isClosedCopyOfNat_subset_plankPRight_not_isCEmbedded`, `not_isCEmbedded_plankPRight`,
  `not_normalSpace_plankP`: tail constancy of continuous functions, failure of $C$-embedding on
  $R$, and non-normality of $P$.
- `plankPTail`, `plankPTail_subset_plankPTop`, `exists_tail_zeroSet_subset_inter_plankPTop`,
  `plankPZeroSetFilter`, `nonempty_iInter_plankPZeroSetFilter`,
  `isSetUltrafilter_plankPZeroSetFilter`, `sInter_plankPZeroSetFilter_eq_empty`,
  `not_isRealcompactSpace_plankP`, `not_isRealcompactSpace_plankP_of_right`: free c.i.p. zero-set
  ultrafilters and non-realcompactness of $P$.
- `plankPDiag`, `isClopen_plankPDiag`, `isClosedCopyOfNat_plankPDiag`,
  `not_isPseudocompact_plankP`: clopen diagonal and non-pseudocompactness of $P$.

## Source correspondence

- `main.tex` (Section 1, line 113; Section 3, Subsection
  "Ensuring $C^*$-embeddedness", lines 374--411): `PlankP`, `plankPRight`, `plankPTop`,
  `isClosedCopyOfNat_plankPRight`, `isCStarEmbedded_plankPRight`,
  `exists_tail_eq_of_continuous_plankP`, `isBounded_rightPt_of_continuous_plankP`,
  `forall_isClosedCopyOfNat_subset_plankPRight_not_isCEmbedded`, `not_isCEmbedded_plankPRight`,
  `not_normalSpace_plankP`, `plankPTail`, `exists_tail_zeroSet_subset_inter_plankPTop`,
  `plankPZeroSetFilter`, `nonempty_iInter_plankPZeroSetFilter`,
  `isSetUltrafilter_plankPZeroSetFilter`, `sInter_plankPZeroSetFilter_eq_empty`,
  `not_isRealcompactSpace_plankP`, `not_isRealcompactSpace_plankP_of_right`, `plankPDiag`,
  `isClopen_plankPDiag`, `isClosedCopyOfNat_plankPDiag`, `not_isPseudocompact_plankP`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16545

open Cardinal Filter Function Set Topology unitInterval TopologicalSpace
open scoped BoundedContinuousFunction DiscreteOmega1 OnePoint

/-- The intermediate plank $P$ is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
theorem t35Space_plankP : T35Space PlankP :=
  inferInstance

namespace PlankP

/-- Continuity of the ambient inclusion `PlankP → OnePoint DiscreteOmega1 × StoneCech ℕ`. -/
theorem continuous_val :
    Continuous (Subtype.val : PlankP → OnePoint DiscreteOmega1 × StoneCech ℕ) :=
  continuous_subtype_val

/-- Point $(\alpha, y) \in \omega_1 \times \beta\omega_0 \subseteq P$. -/
@[expose] def cell (α : DiscreteOmega1) (y : StoneCech ℕ) : PlankP :=
  ⟨((α : OnePoint DiscreteOmega1), y), by simp⟩

/-- Definitional unfolding of `PlankP.cell`. -/
theorem cell_def (α : DiscreteOmega1) (y : StoneCech ℕ) :
    cell α y = ⟨((α : OnePoint DiscreteOmega1), y), by simp⟩ := rfl

/-- Ambient coordinates of `PlankP.cell`. -/
@[simp, grind =] theorem coe_cell (α : DiscreteOmega1) (y : StoneCech ℕ) :
    (cell α y).1 = ((α : OnePoint DiscreteOmega1), y) := rfl

/-- Interior grid point $(\alpha, \eta(n)) \in \omega_1 \times \omega_0 \subseteq P$. -/
@[expose] noncomputable def natCell (α : DiscreteOmega1) (n : ℕ) : PlankP :=
  cell α (stoneCechUnit n)

/-- Definitional unfolding of `PlankP.natCell`. -/
theorem natCell_def (α : DiscreteOmega1) (n : ℕ) :
    natCell α n = cell α (stoneCechUnit n) := rfl

/-- Ambient coordinates of `PlankP.natCell`. -/
@[simp, grind =] theorem coe_natCell (α : DiscreteOmega1) (n : ℕ) :
    (natCell α n).1 = ((α : OnePoint DiscreteOmega1), stoneCechUnit n) := rfl

/-- Right-edge point $(\omega_1, \eta(n)) \in \{\omega_1\} \times \omega_0 \subseteq P$. -/
@[expose] noncomputable def rightPt (n : ℕ) : PlankP :=
  ⟨(∞, stoneCechUnit n), by simp⟩

/-- Definitional unfolding of `PlankP.rightPt`. -/
theorem rightPt_def (n : ℕ) : rightPt n = ⟨(∞, stoneCechUnit n), by simp⟩ := rfl

/-- Ambient coordinates of `PlankP.rightPt`. -/
@[simp, grind =] theorem coe_rightPt (n : ℕ) : (rightPt n).1 = (∞, stoneCechUnit n) := rfl

/-- `PlankP.rightPt` is injective. -/
theorem rightPt_injective : Injective rightPt := fun _ _ h ↦
  isEmbedding_stoneCechUnit.injective (Prod.mk.inj (Subtype.ext_iff.mp h)).2

end PlankP

/-- Right-hand side $R = \{\omega_1\} \times \omega_0$ of `PlankP`. -/
@[expose] def plankPRight : Set PlankP := {p | p.1.1 = ∞}

/-- Definitional unfolding of `plankPRight`. -/
theorem plankPRight_def : plankPRight = {p : PlankP | p.1.1 = ∞} := rfl

/-- Membership characterization for `plankPRight`. -/
@[simp, grind =] theorem mem_plankPRight_iff {p : PlankP} : p ∈ plankPRight ↔ p.1.1 = ∞ := Iff.rfl

/-- Top line $T = \omega_1 \times \omega_0^*$ of `PlankP`. -/
@[expose] def plankPTop : Set PlankP := {p | p.1.1 ≠ ∞ ∧ p.1.2 ∉ Set.range stoneCechUnit}

/-- Definitional unfolding of `plankPTop`. -/
theorem plankPTop_def :
    plankPTop = {p : PlankP | p.1.1 ≠ ∞ ∧ p.1.2 ∉ Set.range stoneCechUnit} := rfl

/-- Membership characterization for `plankPTop`. -/
@[simp, grind =] theorem mem_plankPTop_iff {p : PlankP} :
    p ∈ plankPTop ↔ p.1.1 ≠ ∞ ∧ p.1.2 ∉ Set.range stoneCechUnit := Iff.rfl

/-- Second-coordinate characterization of membership in `plankPTop`. -/
theorem mem_plankPTop_iff_snd {p : PlankP} :
    p ∈ plankPTop ↔ p.1.2 ∉ Set.range stoneCechUnit :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun h1 ↦ p.2 ⟨h1, h⟩, h⟩⟩

/-- `plankPRight` is closed in `PlankP`. -/
theorem isClosed_plankPRight : IsClosed plankPRight :=
  isClosed_singleton.preimage (continuous_fst.comp PlankP.continuous_val)

/-- `plankPTop` is closed in `PlankP`. -/
theorem isClosed_plankPTop : IsClosed plankPTop := by
  have heq : plankPTop = (fun p : PlankP ↦ p.1.2) ⁻¹' (Set.range stoneCechUnit)ᶜ :=
    Set.ext fun _ ↦ mem_plankPTop_iff_snd
  exact heq ▸ isClosed_compl_range_stoneCechUnit_of_discrete.preimage
    (continuous_snd.comp PlankP.continuous_val)

/-- `plankPRight` is homeomorphic to the discrete space $\mathbb{N}$. -/
noncomputable def plankPRightHomeomorphNat : plankPRight ≃ₜ ℕ :=
  discreteEdgeHomeomorph (fun q : PlankP ↦ q.1.2) (continuous_snd.comp PlankP.continuous_val)
    stoneCechUnit isEmbedding_stoneCechUnit.injective
    (fun n ↦ (isClopen_singleton_stoneCechUnit_of_discrete n).isOpen)
    (fun n ↦ ⟨PlankP.rightPt n, rfl⟩) (fun _ ↦ rfl) fun ⟨p, hp₁⟩ ↦ by
      have hr : p.1.2 ∈ Set.range (stoneCechUnit (α := ℕ)) := by
        by_contra hnot; exact p.2 ⟨hp₁, hnot⟩
      exact let ⟨n, hn⟩ := hr; ⟨n, hn, Subtype.ext (Subtype.ext (Prod.ext hp₁.symm hn))⟩

/-- The right-hand side `plankPRight` is a closed copy of $\mathbb{N}$ in `PlankP`. -/
theorem isClosedCopyOfNat_plankPRight : IsClosedCopyOfNat plankPRight :=
  ⟨isClosed_plankPRight, ⟨plankPRightHomeomorphNat⟩⟩

/-- **The right-hand side $R$ is $C^*$-embedded in $P$**: every bounded continuous function on
`plankPRight` extends to a bounded continuous function on `PlankP` by replicating its Stone--Čech
extension along vertical lines. -/
theorem isCStarEmbedded_plankPRight : IsCStarEmbedded plankPRight := by
  rw [isCStarEmbedded_iff_unitInterval]; intro f
  let φ : ℕ → unitInterval := fun n ↦ f ⟨PlankP.rightPt n, rfl⟩
  have hφ : Continuous φ := continuous_of_discreteTopology
  refine ⟨⟨fun p ↦ stoneCechExtend hφ p.1.2,
    (continuous_stoneCechExtend hφ).comp (continuous_snd.comp PlankP.continuous_val)⟩,
    fun ⟨p, hp₁⟩ ↦ ?_⟩
  have hr : p.1.2 ∈ Set.range (stoneCechUnit (α := ℕ)) := by
    by_contra hnot; exact p.2 ⟨hp₁, hnot⟩
  obtain ⟨n, hn⟩ := hr
  have hp_eq : (⟨p, hp₁⟩ : plankPRight) = ⟨PlankP.rightPt n, rfl⟩ :=
    Subtype.ext (Subtype.ext (Prod.ext hp₁ hn.symm))
  rw [hp_eq]; exact stoneCechExtend_stoneCechUnit hφ n

/-- **Tail constancy of continuous functions on $P$**: for every continuous function
$g \in C(P, \mathbb{R})$, there exists $\alpha \in \omega_1$ such that for all $\beta \ge \alpha$:
1. $g(\beta, \eta(n)) = g(\omega_1, \eta(n))$ for all $n \in \mathbb{N}$; and
2. $g(\beta, y) = g(\alpha, y)$ for all $y \in \beta\omega_0$. -/
theorem exists_tail_eq_of_continuous_plankP (g : C(PlankP, ℝ)) :
    ∃ α : DiscreteOmega1,
      (∀ (n : ℕ) (β : DiscreteOmega1), α ≤ β → g (PlankP.natCell β n) = g (PlankP.rightPt n)) ∧
      (∀ (β : DiscreteOmega1), α ≤ β → ∀ y : StoneCech ℕ,
        g (PlankP.cell β y) = g (PlankP.cell α y)) := by
  have hcnt : ∀ n : ℕ,
      {β : DiscreteOmega1 | g (PlankP.natCell β n) ≠ g (PlankP.rightPt n)}.Countable := fun n ↦
    countable_ne_infty_of_continuous_onePoint (fun x ↦ g ⟨(x, stoneCechUnit n), by simp⟩)
      (g.continuous.comp (Continuous.subtype_mk (continuous_id.prodMk continuous_const)
        fun _ ↦ by simp))
  obtain ⟨α, hα⟩ := DiscreteOmega1.exists_forall_lt_of_countable (Set.countable_iUnion hcnt)
  have hnat : ∀ (n : ℕ) (β : DiscreteOmega1), α ≤ β →
      g (PlankP.natCell β n) = g (PlankP.rightPt n) := fun n β hle ↦ by
    by_contra hne; exact not_lt_of_ge hle (hα β (Set.mem_iUnion.mpr ⟨n, hne⟩))
  have hcont_slice : ∀ γ : DiscreteOmega1, Continuous (fun y : StoneCech ℕ ↦ g (PlankP.cell γ y)) :=
    fun _ ↦ g.continuous.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_id)
      fun _ ↦ by simp)
  refine ⟨α, hnat, fun β hle ↦ congrFun (Continuous.ext_on denseRange_stoneCechUnit
    (hcont_slice β) (hcont_slice α) ?_)⟩
  rintro _ ⟨n, rfl⟩; exact (hnat n β hle).trans (hnat n α le_rfl).symm

/-- For every continuous function $g \in C(P, \mathbb{R})$, the sequence
$n \mapsto g(\omega_1, \eta(n))$ has bounded range in $\mathbb{R}$. -/
theorem isBounded_rightPt_of_continuous_plankP (g : C(PlankP, ℝ)) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ g (PlankP.rightPt n)) := by
  obtain ⟨α, hnat, -⟩ := exists_tail_eq_of_continuous_plankP g
  exact (isCompact_range (g.continuous.comp (Continuous.subtype_mk
    (continuous_const.prodMk continuous_id) fun _ ↦ by simp))).isBounded.subset
    fun _ ⟨n, hn⟩ ↦ ⟨stoneCechUnit n, (hnat n α le_rfl).trans hn⟩

/-- No closed copy of $\mathbb{N}$ contained in `plankPRight` is $C$-embedded in `PlankP`. -/
theorem forall_isClosedCopyOfNat_subset_plankPRight_not_isCEmbedded {N : Set PlankP}
    (hNR : N ⊆ plankPRight) (hN : IsClosedCopyOfNat N) : ¬ IsCEmbedded N := by
  intro hC; obtain ⟨_, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp hN
  have : DiscreteTopology N := e.isEmbedding.discreteTopology
  obtain ⟨g, hg⟩ := hC ⟨fun x ↦ (e x : ℝ), continuous_of_discreteTopology⟩
  have hsub : Set.range ((↑) : ℕ → ℝ) ⊆ Set.range (fun n : ℕ ↦ g (PlankP.rightPt n)) := by
    rintro _ ⟨k, rfl⟩; let x : N := e.symm k; have hxR : x.1.1.1 = ∞ := hNR x.2
    have hr : x.1.1.2 ∈ Set.range (stoneCechUnit (α := ℕ)) := by
      by_contra hnot; exact x.1.2 ⟨hxR, hnot⟩
    obtain ⟨n, hn⟩ := hr
    refine ⟨n, ?_⟩; change g (PlankP.rightPt n) = (k : ℝ)
    rw [show PlankP.rightPt n = x.1 from Subtype.ext (Prod.ext hxR.symm hn), hg x]
    exact congrArg Nat.cast (e.apply_symm_apply k)
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    ((isBounded_rightPt_of_continuous_plankP g).subset hsub)
  let m : ℕ := ⌈max M 0⌉₊ + 1
  have hm : |(m : ℝ)| ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM (Set.mem_range_self m)
  rw [abs_of_nonneg (Nat.cast_nonneg m)] at hm; push_cast [m] at hm
  linarith [le_max_left M 0, Nat.le_ceil (max M 0)]

/-- **The right-hand side $R$ is not $C$-embedded in $P$**. -/
theorem not_isCEmbedded_plankPRight : ¬ IsCEmbedded plankPRight :=
  forall_isClosedCopyOfNat_subset_plankPRight_not_isCEmbedded Subset.rfl
    isClosedCopyOfNat_plankPRight

/-- The intermediate plank $P$ is not normal. -/
theorem not_normalSpace_plankP : ¬ NormalSpace PlankP := fun _ ↦
  not_isCEmbedded_plankPRight isClosed_plankPRight.isCEmbedded

/-- Top-line tail cylinder $A(\alpha, W) = [\alpha, \omega_1) \times W \subseteq T \subseteq P$,
for $\alpha \in \omega_1$ and $W \subseteq \omega_0^*$. -/
@[expose] def plankPTail (α : DiscreteOmega1)
    (W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ) : Set PlankP :=
  {p | ∃ (β : DiscreteOmega1) (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ),
    α ≤ β ∧ u ∈ W ∧ PlankP.cell β u.1 = p}

/-- Definitional unfolding of `plankPTail`. -/
theorem plankPTail_def (α : DiscreteOmega1) (W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ) :
    plankPTail α W = {p | ∃ (β : DiscreteOmega1) (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ),
      α ≤ β ∧ u ∈ W ∧ PlankP.cell β u.1 = p} := rfl

/-- Membership characterization for `plankPTail`. -/
@[simp, grind =] theorem mem_plankPTail_iff {α : DiscreteOmega1}
    {W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ} {p : PlankP} :
    p ∈ plankPTail α W ↔ ∃ (β : DiscreteOmega1) (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ),
      α ≤ β ∧ u ∈ W ∧ PlankP.cell β u.1 = p := Iff.rfl

/-- Every `plankPTail α W` is contained in the top line `plankPTop`. -/
theorem plankPTail_subset_plankPTop (α : DiscreteOmega1)
    (W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ) : plankPTail α W ⊆ plankPTop := by
  rintro _ ⟨β, u, -, -, rfl⟩; exact ⟨OnePoint.coe_ne_infty β, u.2⟩

/-- **Top-line zero-set tail theorem for $P$**: for every zero set $Z \in \mathcal{Z}(P)$, there
exist $\alpha \in \omega_1$ and a zero set $W \in \mathcal{Z}(\omega_0^*)$ such that
$A(\alpha, W) \subseteq Z \cap T$ (with exact agreement on $[\alpha, \omega_1) \times
\omega_0^*$). -/
theorem exists_tail_zeroSet_subset_inter_plankPTop {Z : Set PlankP} (hZ : Z ∈ zeroSets PlankP) :
    ∃ (α : DiscreteOmega1) (W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ),
      W ∈ zeroSets ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ ∧ plankPTail α W ⊆ Z ∩ plankPTop ∧
      ∀ (β : DiscreteOmega1), α ≤ β → ∀ u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ,
        PlankP.cell β u.1 ∈ Z ↔ u ∈ W := by
  obtain ⟨g, rfl⟩ := mem_zeroSets_iff.mp hZ
  obtain ⟨α, -, hcell⟩ := exists_tail_eq_of_continuous_plankP g
  let h : C(↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ, ℝ) :=
    ⟨fun u ↦ g (PlankP.cell α u.1), g.continuous.comp
      (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) fun _ ↦ by simp)⟩
  refine ⟨α, h.zeroSet, ⟨h, rfl⟩, ?_, fun β hle u ↦ ?_⟩
  · rintro _ ⟨β, u, hle, huW, rfl⟩; refine ⟨?_, OnePoint.coe_ne_infty β, u.2⟩
    change g (PlankP.cell β u.1) = 0; rw [hcell β hle u.1]; exact huW
  · change g (PlankP.cell β u.1) = 0 ↔ g (PlankP.cell α u.1) = 0; rw [hcell β hle u.1]

/-- For $u \in \omega_0^*$, the family of zero sets of `PlankP` containing a tail cylinder
$A(\alpha, W)$ for some $\alpha \in \omega_1$ and zero set $W \in \mathcal{Z}(\omega_0^*)$ with
$u \in W$. -/
@[expose] def plankPZeroSetFilter (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ) :
    Set (Set PlankP) :=
  {Z ∈ zeroSets PlankP | ∃ (α : DiscreteOmega1) (W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ),
    W ∈ zeroSets ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ ∧ u ∈ W ∧ plankPTail α W ⊆ Z}

/-- Definitional unfolding of `plankPZeroSetFilter`. -/
theorem plankPZeroSetFilter_def (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ) :
    plankPZeroSetFilter u = {Z ∈ zeroSets PlankP |
      ∃ (α : DiscreteOmega1) (W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ),
        W ∈ zeroSets ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ ∧ u ∈ W ∧ plankPTail α W ⊆ Z} := rfl

/-- Membership characterization for `plankPZeroSetFilter`. -/
@[simp, grind =] theorem mem_plankPZeroSetFilter_iff
    {u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ} {Z : Set PlankP} :
    Z ∈ plankPZeroSetFilter u ↔ Z ∈ zeroSets PlankP ∧
      ∃ (α : DiscreteOmega1) (W : Set ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ),
        W ∈ zeroSets ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ ∧ u ∈ W ∧ plankPTail α W ⊆ Z := Iff.rfl

/-- For every $u \in \omega_0^*$, `plankPZeroSetFilter u` has the countable intersection
property. -/
theorem nonempty_iInter_plankPZeroSetFilter (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ)
    (S : ℕ → Set PlankP) (hS : ∀ n, S n ∈ plankPZeroSetFilter u) : (⋂ n, S n).Nonempty := by
  choose α W _ huW hsub using fun n ↦ (hS n).2
  obtain ⟨γ, hγ⟩ := DiscreteOmega1.exists_forall_lt_of_countable (Set.countable_range α)
  exact ⟨PlankP.cell γ u.1, Set.mem_iInter.mpr fun n ↦
    hsub n ⟨γ, u, (hγ (α n) ⟨n, rfl⟩).le, huW n, rfl⟩⟩

/-- For every $u \in \omega_0^*$, `plankPZeroSetFilter u` is a zero-set ultrafilter on `PlankP`. -/
theorem isSetUltrafilter_plankPZeroSetFilter (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ) :
    IsSetUltrafilter (zeroSets PlankP) (plankPZeroSetFilter u) := by
  have hbase : IsSetFilterBase (zeroSets PlankP) (plankPZeroSetFilter u) := by
    refine ⟨⟨Set.univ, univ_mem_zeroSets, ⊥, Set.univ, univ_mem_zeroSets, trivial, subset_univ _⟩,
      fun _ h ↦ h.1, ?_⟩
    rintro Z₁ ⟨hZ₁, α₁, W₁, hW₁, hu₁, hs₁⟩ Z₂ ⟨hZ₂, α₂, W₂, hW₂, hu₂, hs₂⟩
    rcases le_total α₁ α₂ with h12 | h21
    · refine ⟨Z₁ ∩ Z₂, ⟨inter_mem_zeroSets hZ₁ hZ₂, α₂, W₁ ∩ W₂,
        inter_mem_zeroSets hW₁ hW₂, ⟨hu₁, hu₂⟩, ?_⟩,
        ⟨PlankP.cell α₂ u.1, hs₁ ⟨α₂, u, h12, hu₁, rfl⟩,
          hs₂ ⟨α₂, u, le_rfl, hu₂, rfl⟩⟩, Subset.rfl⟩
      rintro _ ⟨β, v, hle, ⟨hv₁, hv₂⟩, rfl⟩
      exact ⟨hs₁ ⟨β, v, h12.trans hle, hv₁, rfl⟩, hs₂ ⟨β, v, hle, hv₂, rfl⟩⟩
    · refine ⟨Z₁ ∩ Z₂, ⟨inter_mem_zeroSets hZ₁ hZ₂, α₁, W₁ ∩ W₂,
        inter_mem_zeroSets hW₁ hW₂, ⟨hu₁, hu₂⟩, ?_⟩,
        ⟨PlankP.cell α₁ u.1, hs₁ ⟨α₁, u, le_rfl, hu₁, rfl⟩,
          hs₂ ⟨α₁, u, h21, hu₂, rfl⟩⟩, Subset.rfl⟩
      rintro _ ⟨β, v, hle, ⟨hv₁, hv₂⟩, rfl⟩
      exact ⟨hs₁ ⟨β, v, hle, hv₁, rfl⟩, hs₂ ⟨β, v, h21.trans hle, hv₂, rfl⟩⟩
  rw [isSetUltrafilter_iff_forall_inter_nonempty (fun _ h₁ _ h₂ ↦ inter_mem_zeroSets h₁ h₂) hbase]
  intro Z hZ hinter
  obtain ⟨g, rfl⟩ := mem_zeroSets_iff.mp hZ
  obtain ⟨α, -, hcell⟩ := exists_tail_eq_of_continuous_plankP g
  let h : C(↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ, ℝ) :=
    ⟨fun v ↦ g (PlankP.cell α v.1), g.continuous.comp
      (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) fun _ ↦ by simp)⟩
  by_cases hu0 : h u = 0
  · refine ⟨⟨g, rfl⟩, α, h.zeroSet, ⟨h, rfl⟩, hu0, ?_⟩
    rintro _ ⟨β, v, hle, hv, rfl⟩; change g (PlankP.cell β v.1) = 0; rw [hcell β hle v.1]; exact hv
  · let r := h u; let g' : C(PlankP, ℝ) := g - ContinuousMap.const _ r
    let h' : C(↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ, ℝ) := h - ContinuousMap.const _ r
    have hg'_mem : g'.zeroSet ∈ plankPZeroSetFilter u := by
      refine ⟨⟨g', rfl⟩, α, h'.zeroSet, ⟨h', rfl⟩, sub_self r, ?_⟩
      rintro _ ⟨β, v, hle, hv, rfl⟩
      change g (PlankP.cell β v.1) - r = 0; rw [hcell β hle v.1]; exact hv
    obtain ⟨p, hp0, hpr⟩ := hinter g'.zeroSet hg'_mem
    exact False.elim (hu0 ((sub_eq_zero.mp hpr : g p = r).symm.trans hp0))

/-- For every $u \in \omega_0^*$, the zero-set ultrafilter `plankPZeroSetFilter u` has empty total
intersection. -/
theorem sInter_plankPZeroSetFilter_eq_empty (u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ) :
    ⋂₀ plankPZeroSetFilter u = ∅ := by
  ext p; simp only [mem_sInter, mem_empty_iff_false, iff_false]; push Not
  by_cases hp1 : p.1.1 = ∞
  · have hr : p.1.2 ∈ Set.range (stoneCechUnit (α := ℕ)) := by
      by_contra hnot; exact p.2 ⟨hp1, hnot⟩
    obtain ⟨n₀, hn₀⟩ := hr
    let L : Set PlankP := ((fun q : PlankP ↦ q.1.2) ⁻¹' {stoneCechUnit n₀})ᶜ
    refine ⟨L, ⟨mem_zeroSets_of_isClopen
      (((isClopen_singleton_stoneCechUnit_of_discrete n₀).preimage
        (continuous_snd.comp PlankP.continuous_val)).compl),
      ⊥, Set.univ, univ_mem_zeroSets, trivial, ?_⟩, by simp [L, hn₀]⟩
    rintro _ ⟨_, v, -, -, rfl⟩ he; exact v.2 ⟨n₀, he.symm⟩
  · obtain ⟨β₀, hβ₀⟩ := OnePoint.ne_infty_iff_exists.mp hp1
    let K : Set PlankP := ((fun q : PlankP ↦ q.1.1) ⁻¹' {(β₀ : OnePoint DiscreteOmega1)})ᶜ
    refine ⟨K, ⟨mem_zeroSets_of_isClopen (((isClopen_singleton_coe_onePoint β₀).preimage
      (continuous_fst.comp PlankP.continuous_val)).compl),
      β₀.succ, Set.univ, univ_mem_zeroSets, trivial, ?_⟩, by simp [K, hβ₀]⟩
    rintro _ ⟨β, _, hle, -, rfl⟩
    simpa [K] using (lt_of_lt_of_le (DiscreteOmega1.lt_succ β₀) hle).ne'

/-- **The intermediate plank $P$ is not realcompact**, proved via the zero-set ultrafilter
`plankPZeroSetFilter u` generated by $\{[\alpha, \omega_1) \times W : u \in W \in
\mathcal{Z}(\omega_0^*)\}$ for $u \in \omega_0^*$. -/
theorem not_isRealcompactSpace_plankP : ¬ IsRealcompactSpace PlankP := by
  rw [isRealcompactSpace_iff_zeroSetUltrafilter]
  push Not
  obtain ⟨u₀, -, hu₀⟩ := exists_mem_closure_stoneCechUnit_notMem_range
    (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  let u : ↥(Set.range (stoneCechUnit (α := ℕ)))ᶜ := ⟨u₀, hu₀⟩
  refine ⟨plankPZeroSetFilter u, isSetUltrafilter_plankPZeroSetFilter u,
    nonempty_iInter_plankPZeroSetFilter u, ?_⟩
  rw [not_isFixedSetFilter_iff_isFreeSetFilter, isFreeSetFilter_iff]
  exact sInter_plankPZeroSetFilter_eq_empty u

/-- Alternative proof that $P$ is not realcompact, using the non-compact closed copy `plankPRight`
of $\mathbb{N}$ and `forall_isClosedCopyOfNat_subset_plankPRight_not_isCEmbedded`. -/
theorem not_isRealcompactSpace_plankP_of_right : ¬ IsRealcompactSpace PlankP :=
  not_isRealcompactSpace_of_closedCopyOfNat isClosedCopyOfNat_plankPRight
    fun _ hNR hN ↦ forall_isClosedCopyOfNat_subset_plankPRight_not_isCEmbedded hNR hN

/-- The diagonal $\{\langle n, \eta(n) \rangle : n \in \omega_0\} \subseteq P$. -/
@[expose] noncomputable def plankPDiag : Set PlankP :=
  Set.range (fun n : ℕ ↦ PlankP.natCell (DiscreteOmega1.ofNat n) n)

/-- Definitional unfolding of `plankPDiag`. -/
theorem plankPDiag_def :
    plankPDiag = Set.range (fun n : ℕ ↦ PlankP.natCell (DiscreteOmega1.ofNat n) n) := rfl

/-- Membership characterization for `plankPDiag`. -/
@[simp, grind =] theorem mem_plankPDiag_iff {p : PlankP} :
    p ∈ plankPDiag ↔ ∃ n : ℕ, PlankP.natCell (DiscreteOmega1.ofNat n) n = p := Iff.rfl

private lemma plankPDiag_props : IsClopen plankPDiag ∧ IsClosedCopyOfNat plankPDiag := by
  refine isClopen_and_copyOfNat_plankDiag
    (fun _ _ h ↦ DiscreteOmega1.ofNat_injective (OnePoint.coe_injective h))
    isEmbedding_stoneCechUnit.injective
    (fun n ↦ (isClopen_singleton_coe_onePoint (DiscreteOmega1.ofNat n)).isOpen)
    (fun n ↦ (isClopen_singleton_stoneCechUnit_of_discrete n).isOpen) (fun _ ↦ by simp)
    fun p hp2 ↦ ?_
  obtain ⟨α, hα⟩ := OnePoint.ne_infty_iff_exists.mp (fun h1 ↦ p.2 ⟨h1, hp2⟩)
  exact ⟨{(α : OnePoint DiscreteOmega1)}, (isClopen_singleton_coe_onePoint α).isOpen, hα.symm,
    fun _ hn ↦ hα.symm.trans hn.symm⟩

/-- The diagonal `plankPDiag` is clopen in `PlankP`. -/
theorem isClopen_plankPDiag : IsClopen plankPDiag := plankPDiag_props.1

/-- The diagonal `plankPDiag` is a closed copy of $\mathbb{N}$ in `PlankP`. -/
theorem isClosedCopyOfNat_plankPDiag : IsClosedCopyOfNat plankPDiag := plankPDiag_props.2

/-- **The intermediate plank $P$ is not pseudocompact**, since `plankPDiag` is a clopen infinite
discrete subset. -/
theorem not_isPseudocompact_plankP : ¬ IsPseudocompact PlankP := fun hps ↦
  @not_isCEmbedded_of_isPseudocompact_of_isClosedCopyOfNat PlankP _ hps plankPDiag
    isClosedCopyOfNat_plankPDiag (isCEmbedded_of_isClopen isClopen_plankPDiag)

end Papers.arxiv_2211_16545
