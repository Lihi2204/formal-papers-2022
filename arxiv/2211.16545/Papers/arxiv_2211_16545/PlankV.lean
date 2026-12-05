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

public import PaperLib.Topology.ContinuousMap.CEmbedded
public import Papers.arxiv_2211_16545.Defs
public import Papers.arxiv_2211_16545.Helpers

import PaperLib.MeasureTheory.Constructions.BaireRealcompact
import PaperLib.SetTheory.Cardinal.UlamMatrix

/-!
# The Plank $\mathbb{V}$: Realcompactness and $C^*$-Embedding Without $C$-Embedding

This module formalizes Section 4 ("The plank $\mathbb{V}$", excluding the closing "Comments"
subsection in `Papers.arxiv_2211_16545.PlankVMaps`) of Alan Dow, Klaas Pieter Hart, Jan van Mill,
and Hans Vermeer, *Some realcompact spaces* (`arXiv:2211.16545`):

1. **Construction and subspace structure of $\mathbb{V}$**: over the discrete space
   `DiscreteOmega1` of cardinality $\aleph_1$, the plank
   $\mathbb{V} = (\beta\omega_1 \times \beta\omega_0) \setminus (\omega_1^* \times \omega_0^*)$
   (`Papers.arxiv_2211_16545.PlankV`) is the open dense punctured product inside
   `StoneCech DiscreteOmega1 × StoneCech ℕ`, equipped with its closed top line
   $T = \omega_1 \times \omega_0^*$ (`Papers.arxiv_2211_16545.plankVTop`), closed right-hand side
   $R = \omega_1^* \times \omega_0$ (`Papers.arxiv_2211_16545.plankVRight`), clopen compact
   horizontal lines $H_n = \beta\omega_1 \times \{\eta(n)\}$
   (`Papers.arxiv_2211_16545.plankVHoriz`), and clopen compact vertical lines
   $V_\alpha = \{\eta(\alpha)\} \times \beta\omega_0$ (`Papers.arxiv_2211_16545.plankVVert`).
2. **$R$ is $C^*$-embedded but not $C$-embedded in $\mathbb{V}$**: every bounded continuous map on
   $R$ extends continuously to $\mathbb{V}$ by Tietze extension along each $H_n$ followed by
   Stone--Čech extension along each $V_\alpha$
   (`Papers.arxiv_2211_16545.isCStarEmbedded_plankVRight`), whereas the continuous map
   $(x, \eta(n)) \mapsto n$ on $R$ admits no continuous real-valued extension to $\mathbb{V}$
   (`Papers.arxiv_2211_16545.not_isCEmbedded_plankVRight`), witnessing non-normality
   (`Papers.arxiv_2211_16545.not_normalSpace_plankV`).
3. **Realcompactness of $\mathbb{V}$**: every zero-set ultrafilter on $\mathbb{V}$ with the
   countable intersection property has nonempty intersection—either by meeting some compact
   horizontal line $H_n$, or by concentrating on $T = \bigcap_n H_n^{\mathrm{c}}$ and inducing a
   countably complete ultrafilter on discrete $\omega_1$, which is principal by Ulam's
   non-measurability theorem for $\aleph_1$ and therefore concentrates on a compact remainder fiber
   $\{\eta(\alpha)\} \times \omega_0^*$ (`Papers.arxiv_2211_16545.isRealcompactSpace_plankV`).

## Main declarations

- `Papers.arxiv_2211_16545.t35Space_plankV`, `Papers.arxiv_2211_16545.not_compactSpace_plankV`,
  `Papers.arxiv_2211_16545.plankVTop`, `Papers.arxiv_2211_16545.isClosed_plankVTop`,
  `Papers.arxiv_2211_16545.plankVRight`, `Papers.arxiv_2211_16545.isClosed_plankVRight`,
  `Papers.arxiv_2211_16545.plankVHoriz`, `Papers.arxiv_2211_16545.isClopen_plankVHoriz`,
  `Papers.arxiv_2211_16545.plankVHorizHomeomorph`,
  `Papers.arxiv_2211_16545.isCompact_plankVHoriz`, `Papers.arxiv_2211_16545.plankVVert`,
  `Papers.arxiv_2211_16545.isClopen_plankVVert`, `Papers.arxiv_2211_16545.plankVVertHomeomorph`,
  `Papers.arxiv_2211_16545.isCompact_plankVVert`,
  `Papers.arxiv_2211_16545.iUnion_plankVVert_union_iUnion_plankVHoriz`,
  `Papers.arxiv_2211_16545.iInter_compl_plankVHoriz`:
  subspace decomposition and topological properties of $\mathbb{V}$.
- `Papers.arxiv_2211_16545.isCStarEmbedded_plankVRight`,
  `Papers.arxiv_2211_16545.not_isCEmbedded_plankVRight`,
  `Papers.arxiv_2211_16545.not_normalSpace_plankV`:
  $R$ is $C^*$-embedded in $\mathbb{V}$ but not $C$-embedded in $\mathbb{V}$, hence $\mathbb{V}$ is
  not normal.
- `Papers.arxiv_2211_16545.plankVTopSub`, `Papers.arxiv_2211_16545.plankVTop_mem_zeroSets`,
  `Papers.arxiv_2211_16545.plankVTopSub_mem_zeroSets`,
  `Papers.arxiv_2211_16545.isCompact_plankVTopSub_singleton`,
  `Papers.arxiv_2211_16545.isRealcompactSpace_plankV`,
  `Papers.arxiv_2211_16545.isRealcompactSpace_plankV_and_cStarEmbedded_not_cEmbedded`:
  partial top lines, zero-set ultrafilter realcompactness proof, and combined Section 4 theorem.

## Source correspondence

`main.tex`, Section 4 ("The plank $\mathbb{V}$", `lines 414–489`):
- Construction of $\Pi = \beta\omega_1 \times \beta\omega_0$,
  $\mathbb{V} = \Pi \setminus (\omega_1^* \times \omega_0^*)$, $T = \omega_1 \times \omega_0^*$,
  and $R = \omega_1^* \times \omega_0$ (`lines 420–428`):
  `PlankV`, `t35Space_plankV`, `not_compactSpace_plankV`, `plankVTop`, `isClosed_plankVTop`,
  `plankVRight`, `isClosed_plankVRight`, `plankVHoriz`, `isClopen_plankVHoriz`,
  `plankVHorizHomeomorph`, `isCompact_plankVHoriz`, `plankVVert`, `isClopen_plankVVert`,
  `plankVVertHomeomorph`, `isCompact_plankVVert`, `iUnion_plankVVert_union_iUnion_plankVHoriz`,
  `iInter_compl_plankVHoriz`.
- Subsection "The right-hand side $R$ is $C^*$-embedded in $\mathbb{V}$" (`lines 429–442`):
  `isCStarEmbedded_plankVRight`.
- Subsection "The right-hand side $R$ is not $C$-embedded in $\mathbb{V}$" (`lines 443–458`):
  `not_isCEmbedded_plankVRight`, `not_normalSpace_plankV`.
- Subsection "The space $\mathbb{V}$ is realcompact" (`lines 459–488`):
  `plankVTopSub`, `plankVTop_mem_zeroSets`, `plankVTopSub_mem_zeroSets`,
  `isCompact_plankVTopSub_singleton`, `isRealcompactSpace_plankV`,
  `isRealcompactSpace_plankV_and_cStarEmbedded_not_cEmbedded`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16545

open Cardinal Filter Function Set Topology unitInterval TopologicalSpace

private instance instInfiniteDiscreteOmega1 : Infinite DiscreteOmega1 :=
  DiscreteOmega1.infinite

/-! ### 1. Subspace structure of the plank $\mathbb{V}$ -/

/-- The plank $\mathbb{V}$ is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
theorem t35Space_plankV : T35Space PlankV :=
  inferInstance

/-- The plank $\mathbb{V}$ embeds as an open subset of
`StoneCech DiscreteOmega1 × StoneCech ℕ`. -/
theorem isOpen_range_val_plankV :
    IsOpen (Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ)) := by
  rw [Subtype.range_coe_subtype]
  exact (isOpen_range_stoneCechUnit_of_discrete.preimage continuous_fst).union
    (isOpen_range_stoneCechUnit_of_discrete.preimage continuous_snd)

/-- The plank $\mathbb{V}$ embeds densely into `StoneCech DiscreteOmega1 × StoneCech ℕ`. -/
theorem denseRange_val_plankV :
    DenseRange (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ) := by
  rw [DenseRange, Subtype.range_coe_subtype]
  refine dense_iff_closure_eq.mpr (eq_univ_of_forall fun p ↦ ?_)
  have hd : Dense (Set.range (stoneCechUnit : DiscreteOmega1 → _) ×ˢ
      Set.range (stoneCechUnit : ℕ → _)) :=
    denseRange_stoneCechUnit.prod denseRange_stoneCechUnit
  exact closure_mono
    (fun q (hq : q ∈ Set.range stoneCechUnit ×ˢ Set.range stoneCechUnit) ↦ Or.inl hq.1) (hd p)

/-- The plank $\mathbb{V}$ is not compact. -/
theorem not_compactSpace_plankV : ¬ CompactSpace PlankV := by
  intro hcomp
  obtain ⟨u₁, -, hu₁⟩ := exists_mem_closure_stoneCechUnit_notMem_range
    (Set.infinite_univ : (Set.univ : Set DiscreteOmega1).Infinite)
  obtain ⟨u₂, -, hu₂⟩ := exists_mem_closure_stoneCechUnit_notMem_range
    (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  have hcl : IsClosed
      (Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ)) :=
    (isCompact_range continuous_subtype_val).isClosed
  have huniv :
      Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ) = Set.univ :=
    hcl.closure_eq ▸ denseRange_val_plankV.closure_range
  have hmem :
      (u₁, u₂) ∈ Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ) :=
    huniv ▸ mem_univ (u₁, u₂)
  rw [Subtype.range_coe_subtype] at hmem
  exact hmem.elim hu₁ hu₂

/-- The top line $T = \omega_1 \times \omega_0^*$ of the plank $\mathbb{V}$. -/
@[expose] def plankVTop : Set PlankV :=
  {p | p.1.1 ∈ Set.range stoneCechUnit ∧ p.1.2 ∉ Set.range stoneCechUnit}

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVTop`. -/
theorem plankVTop_def :
    plankVTop = {p : PlankV | p.1.1 ∈ Set.range stoneCechUnit ∧ p.1.2 ∉ Set.range stoneCechUnit} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2211_16545.plankVTop`. -/
@[simp, grind =]
theorem mem_plankVTop_iff {p : PlankV} :
    p ∈ plankVTop ↔ p.1.1 ∈ Set.range stoneCechUnit ∧ p.1.2 ∉ Set.range stoneCechUnit :=
  Iff.rfl

private lemma mem_plankVTop_iff_snd {p : PlankV} :
    p ∈ plankVTop ↔ p.1.2 ∉ Set.range stoneCechUnit :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨p.2.resolve_right h, h⟩⟩

/-- The top line $T = \omega_1 \times \omega_0^*$ is closed in $\mathbb{V}$. -/
theorem isClosed_plankVTop : IsClosed plankVTop := by
  have heq : plankVTop = (fun p : PlankV ↦ p.1.2) ⁻¹' (Set.range stoneCechUnit)ᶜ := by
    ext p
    exact mem_plankVTop_iff_snd
  rw [heq]
  exact isClosed_compl_range_stoneCechUnit_of_discrete.preimage
    (continuous_snd.comp continuous_subtype_val)

/-- The right-hand side $R = \omega_1^* \times \omega_0$ of the plank $\mathbb{V}$. -/
@[expose] def plankVRight : Set PlankV :=
  {p | p.1.1 ∉ Set.range stoneCechUnit ∧ p.1.2 ∈ Set.range stoneCechUnit}

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVRight`. -/
theorem plankVRight_def :
    plankVRight =
      {p : PlankV | p.1.1 ∉ Set.range stoneCechUnit ∧ p.1.2 ∈ Set.range stoneCechUnit} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2211_16545.plankVRight`. -/
@[simp, grind =]
theorem mem_plankVRight_iff {p : PlankV} :
    p ∈ plankVRight ↔ p.1.1 ∉ Set.range stoneCechUnit ∧ p.1.2 ∈ Set.range stoneCechUnit :=
  Iff.rfl

private lemma mem_plankVRight_iff_fst {p : PlankV} :
    p ∈ plankVRight ↔ p.1.1 ∉ Set.range stoneCechUnit :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, p.2.resolve_left h⟩⟩

/-- The right-hand side $R = \omega_1^* \times \omega_0$ is closed in $\mathbb{V}$. -/
theorem isClosed_plankVRight : IsClosed plankVRight := by
  have heq : plankVRight = (fun p : PlankV ↦ p.1.1) ⁻¹' (Set.range stoneCechUnit)ᶜ := by
    ext p
    exact mem_plankVRight_iff_fst
  rw [heq]
  exact isClosed_compl_range_stoneCechUnit_of_discrete.preimage
    (continuous_fst.comp continuous_subtype_val)

/-- The $n$-th horizontal line $H_n = \beta\omega_1 \times \{\eta(n)\}$ in $\mathbb{V}$. -/
@[expose] def plankVHoriz (n : ℕ) : Set PlankV :=
  {p | p.1.2 = stoneCechUnit n}

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVHoriz`. -/
theorem plankVHoriz_def (n : ℕ) :
    plankVHoriz n = {p : PlankV | p.1.2 = stoneCechUnit n} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2211_16545.plankVHoriz`. -/
@[simp, grind =]
theorem mem_plankVHoriz_iff {n : ℕ} {p : PlankV} :
    p ∈ plankVHoriz n ↔ p.1.2 = stoneCechUnit n :=
  Iff.rfl

/-- Each horizontal line $H_n$ is clopen in $\mathbb{V}$. -/
theorem isClopen_plankVHoriz (n : ℕ) : IsClopen (plankVHoriz n) :=
  (isClopen_singleton_stoneCechUnit_of_discrete n).preimage
    (continuous_snd.comp continuous_subtype_val)

/-- Canonical homeomorphism between $\beta\omega_1$ and the $n$-th horizontal line $H_n$ of
$\mathbb{V}$. -/
@[expose] def plankVHorizHomeomorph (n : ℕ) : StoneCech DiscreteOmega1 ≃ₜ plankVHoriz n where
  toFun x := ⟨⟨(x, stoneCechUnit n), Or.inr ⟨n, rfl⟩⟩, rfl⟩
  invFun q := q.1.1.1
  left_inv _ := rfl
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl q.2.symm))
  continuous_toFun :=
    ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

@[simp, grind =]
theorem coe_plankVHorizHomeomorph_apply (n : ℕ) (x : StoneCech DiscreteOmega1) :
    ((plankVHorizHomeomorph n x : plankVHoriz n) : PlankV) =
      ⟨(x, stoneCechUnit n), Or.inr ⟨n, rfl⟩⟩ :=
  rfl

@[simp, grind =]
theorem plankVHorizHomeomorph_symm_apply (n : ℕ) (q : plankVHoriz n) :
    (plankVHorizHomeomorph n).symm q = q.1.1.1 :=
  rfl

/-- Each horizontal line $H_n$ is compact in $\mathbb{V}$. -/
theorem isCompact_plankVHoriz (n : ℕ) : IsCompact (plankVHoriz n) := by
  have heq : plankVHoriz n =
      Set.range (Subtype.val ∘ plankVHorizHomeomorph n : StoneCech DiscreteOmega1 → PlankV) := by
    ext p
    exact ⟨fun hp ↦ ⟨p.1.1, Subtype.ext (Prod.ext rfl hp.symm)⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ rfl⟩
  rw [heq]
  exact isCompact_range (continuous_subtype_val.comp (plankVHorizHomeomorph n).continuous)

/-- The $\alpha$-th vertical line $V_\alpha = \{\eta(\alpha)\} \times \beta\omega_0$ in
$\mathbb{V}$. -/
@[expose] def plankVVert (α : DiscreteOmega1) : Set PlankV :=
  {p | p.1.1 = stoneCechUnit α}

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVVert`. -/
theorem plankVVert_def (α : DiscreteOmega1) :
    plankVVert α = {p : PlankV | p.1.1 = stoneCechUnit α} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2211_16545.plankVVert`. -/
@[simp, grind =]
theorem mem_plankVVert_iff {α : DiscreteOmega1} {p : PlankV} :
    p ∈ plankVVert α ↔ p.1.1 = stoneCechUnit α :=
  Iff.rfl

/-- Each vertical line $V_\alpha$ is clopen in $\mathbb{V}$. -/
theorem isClopen_plankVVert (α : DiscreteOmega1) : IsClopen (plankVVert α) :=
  (isClopen_singleton_stoneCechUnit_of_discrete α).preimage
    (continuous_fst.comp continuous_subtype_val)

/-- Canonical homeomorphism between $\beta\omega_0$ and the $\alpha$-th vertical line $V_\alpha$
of $\mathbb{V}$. -/
@[expose] def plankVVertHomeomorph (α : DiscreteOmega1) : StoneCech ℕ ≃ₜ plankVVert α where
  toFun y := ⟨⟨(stoneCechUnit α, y), Or.inl ⟨α, rfl⟩⟩, rfl⟩
  invFun q := q.1.1.2
  left_inv _ := rfl
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext q.2.symm rfl))
  continuous_toFun :=
    ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _
  continuous_invFun := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

@[simp, grind =]
theorem coe_plankVVertHomeomorph_apply (α : DiscreteOmega1) (y : StoneCech ℕ) :
    ((plankVVertHomeomorph α y : plankVVert α) : PlankV) =
      ⟨(stoneCechUnit α, y), Or.inl ⟨α, rfl⟩⟩ :=
  rfl

@[simp, grind =]
theorem plankVVertHomeomorph_symm_apply (α : DiscreteOmega1) (q : plankVVert α) :
    (plankVVertHomeomorph α).symm q = q.1.1.2 :=
  rfl

/-- Each vertical line $V_\alpha$ is compact in $\mathbb{V}$. -/
theorem isCompact_plankVVert (α : DiscreteOmega1) : IsCompact (plankVVert α) := by
  have heq : plankVVert α =
      Set.range (Subtype.val ∘ plankVVertHomeomorph α : StoneCech ℕ → PlankV) := by
    ext p
    exact ⟨fun hp ↦ ⟨p.1.2, Subtype.ext (Prod.ext hp.symm rfl)⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ rfl⟩
  rw [heq]
  exact isCompact_range (continuous_subtype_val.comp (plankVVertHomeomorph α).continuous)

/-- The vertical lines $(V_\alpha)_{\alpha \in \omega_1}$ and horizontal lines
$(H_n)_{n \in \mathbb{N}}$ jointly cover the plank $\mathbb{V}$. -/
theorem iUnion_plankVVert_union_iUnion_plankVHoriz :
    (⋃ α : DiscreteOmega1, plankVVert α) ∪ (⋃ n : ℕ, plankVHoriz n) = Set.univ := by
  ext p
  simp only [mem_union, mem_iUnion, mem_plankVVert_iff, mem_plankVHoriz_iff, mem_univ, iff_true]
  exact p.2.imp (fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩) (fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩)

/-- The intersection $\bigcap_{n \in \mathbb{N}} H_n^{\mathrm{c}}$ of the complements of the
horizontal lines in $\mathbb{V}$ equals the top line $T$. -/
theorem iInter_compl_plankVHoriz :
    (⋂ n : ℕ, (plankVHoriz n)ᶜ) = plankVTop := by
  ext p
  rw [mem_plankVTop_iff_snd]
  simp [eq_comm]

/-! ### 2. The right-hand side $R$ is $C^*$-embedded in $\mathbb{V}$ -/

/-- The closed right-hand side $R = \omega_1^* \times \omega_0$ is $C^*$-embedded in the plank
$\mathbb{V}$. -/
theorem isCStarEmbedded_plankVRight : IsCStarEmbedded plankVRight := by
  classical
  rw [isCStarEmbedded_iff_unitInterval]
  intro f
  let K₁ : Set (StoneCech DiscreteOmega1) := (Set.range stoneCechUnit)ᶜ
  have hK₁ : IsClosed K₁ := isClosed_compl_range_stoneCechUnit_of_discrete
  let φ : ℕ → C(K₁, unitInterval) := fun n ↦
    ⟨fun x ↦ f ⟨⟨(x.1, stoneCechUnit n), Or.inr ⟨n, rfl⟩⟩, ⟨x.2, ⟨n, rfl⟩⟩⟩,
      f.continuous.comp
        (((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _)⟩
  choose fn hfn using fun n ↦ isCStarEmbedded_iff_unitInterval.mp hK₁.isCStarEmbedded (φ n)
  let gα : DiscreteOmega1 → StoneCech ℕ → unitInterval := fun α ↦
    stoneCechExtend
      (continuous_of_discreteTopology : Continuous fun n : ℕ ↦ fn n (stoneCechUnit α))
  have hgα_cont : ∀ α, Continuous (gα α) := fun _ ↦ continuous_stoneCechExtend _
  have hgα_unit : ∀ (α : DiscreteOmega1) (n : ℕ),
      gα α (stoneCechUnit n) = fn n (stoneCechUnit α) :=
    fun α n ↦ stoneCechExtend_stoneCechUnit
      (continuous_of_discreteTopology : Continuous fun m : ℕ ↦ fn m (stoneCechUnit α)) n
  let G : PlankV → unitInterval := fun p ↦
    if hn : p.1.2 ∈ Set.range stoneCechUnit then
      fn hn.choose p.1.1
    else
      gα (p.2.resolve_right hn).choose p.1.2
  have hG_horiz : ∀ (n : ℕ) (p : PlankV), p ∈ plankVHoriz n → G p = fn n p.1.1 := by
    intro n p hp
    dsimp only [G]
    split_ifs with hn
    · have hchoose : hn.choose = n :=
        isEmbedding_stoneCechUnit.injective (hn.choose_spec.trans hp)
      rw [hchoose]
    · exact False.elim (hn ⟨n, hp.symm⟩)
  have hG_vert : ∀ (α : DiscreteOmega1) (p : PlankV), p ∈ plankVVert α → G p = gα α p.1.2 := by
    intro α p hp
    dsimp only [G]
    split_ifs with hn
    · let m : ℕ := hn.choose
      have hm : stoneCechUnit m = p.1.2 := hn.choose_spec
      change fn m p.1.1 = gα α p.1.2
      rw [hp, ← hm, hgα_unit]
    · have hchoose_α : (p.2.resolve_right hn).choose = α :=
        isEmbedding_stoneCechUnit.injective ((p.2.resolve_right hn).choose_spec.trans hp)
      rw [hchoose_α]
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro p
    rcases p.2 with ⟨α, hα⟩ | ⟨n, hn⟩
    · have hp : p ∈ plankVVert α := hα.symm
      have hcont : ContinuousAt (fun q : PlankV ↦ gα α q.1.2) p :=
        ((hgα_cont α).comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      refine hcont.congr (eventually_of_mem ((isClopen_plankVVert α).isOpen.mem_nhds hp) ?_)
      intro q hq
      exact (hG_vert α q hq).symm
    · have hp : p ∈ plankVHoriz n := hn.symm
      have hcont : ContinuousAt (fun q : PlankV ↦ fn n q.1.1) p :=
        ((fn n).continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousAt
      refine hcont.congr (eventually_of_mem ((isClopen_plankVHoriz n).isOpen.mem_nhds hp) ?_)
      intro q hq
      exact (hG_horiz n q hq).symm
  refine ⟨⟨G, hG_cont⟩, fun a ↦ ?_⟩
  obtain ⟨n, hn⟩ := a.2.2
  have ha_horiz : a.1 ∈ plankVHoriz n := hn.symm
  change G a.1 = f a
  rw [hG_horiz n a.1 ha_horiz, hfn n ⟨a.1.1.1, a.2.1⟩]
  exact congrArg f (Subtype.ext (Subtype.ext (Prod.ext rfl hn)))

/-! ### 3. The right-hand side $R$ is not $C$-embedded in $\mathbb{V}$ -/

private lemma exists_forall_eq_of_forall_pow_two_inv_finite
    (u : DiscreteOmega1 → ℕ → ℝ) (v : ℕ → ℝ)
    (hfin : ∀ n k : ℕ, ({α : DiscreteOmega1 | (2 : ℝ)⁻¹ ^ k ≤ |u α n - v n|}).Finite) :
    ∃ α₀ : DiscreteOmega1, ∀ n : ℕ, u α₀ n = v n := by
  have hcnt : ∀ n : ℕ, ({α : DiscreteOmega1 | u α n ≠ v n}).Countable := fun n ↦ by
    refine (Set.countable_iUnion fun k ↦ (hfin n k).countable).mono fun α hα ↦ ?_
    have hpos : 0 < |u α n - v n| := abs_pos.mpr (sub_ne_zero.mpr hα)
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    exact mem_iUnion.mpr ⟨k, hk.le⟩
  let B : Set DiscreteOmega1 := ⋃ n : ℕ, {α : DiscreteOmega1 | u α n ≠ v n}
  have hB_cnt : B.Countable := Set.countable_iUnion hcnt
  have hB_ne : B ≠ Set.univ := fun huniv ↦ by
    have : Uncountable DiscreteOmega1 := DiscreteOmega1.uncountable
    rw [huniv] at hB_cnt
    exact not_countable (Set.countable_univ_iff.mp hB_cnt)
  obtain ⟨α₀, hα₀⟩ := Set.nonempty_compl.mpr hB_ne
  exact ⟨α₀, fun n ↦ by_contra fun hne ↦ hα₀ (mem_iUnion.mpr ⟨n, hne⟩)⟩

/-- The closed right-hand side $R = \omega_1^* \times \omega_0$ is not $C$-embedded in the plank
$\mathbb{V}$. -/
theorem not_isCEmbedded_plankVRight : ¬ IsCEmbedded plankVRight := by
  classical
  intro hC
  let fFun : plankVRight → ℝ := fun a ↦ (a.2.2.choose : ℝ)
  have hf_val : ∀ (a : plankVRight) (n : ℕ), a.1.1.2 = stoneCechUnit n → fFun a = (n : ℝ) := by
    intro a n hn
    have hchoose : a.2.2.choose = n :=
      isEmbedding_stoneCechUnit.injective (a.2.2.choose_spec.trans hn)
    simp only [fFun, hchoose]
  have hf_cont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro a
    obtain ⟨n, hn⟩ := a.2.2
    let U : Set plankVRight := Subtype.val ⁻¹' plankVHoriz n
    have hUo : IsOpen U := (isClopen_plankVHoriz n).isOpen.preimage continuous_subtype_val
    have haU : a ∈ U := hn.symm
    have hconst : ContinuousAt (fun _ : plankVRight ↦ (n : ℝ)) a := continuousAt_const
    refine hconst.congr (eventually_of_mem (hUo.mem_nhds haU) fun b hb ↦ ?_)
    exact (hf_val b n hb).symm
  obtain ⟨g, hg⟩ := isCEmbedded_iff.mp hC ⟨fFun, hf_cont⟩
  let pt : DiscreteOmega1 → ℕ → PlankV :=
    fun α n ↦ ⟨(stoneCechUnit α, stoneCechUnit n), Or.inl ⟨α, rfl⟩⟩
  have hfin : ∀ n k : ℕ,
      ({α : DiscreteOmega1 | (2 : ℝ)⁻¹ ^ k ≤ |g (pt α n) - (n : ℝ)|}).Finite := by
    intro n k
    by_contra hinf
    replace hinf :
        ({α : DiscreteOmega1 | (2 : ℝ)⁻¹ ^ k ≤ |g (pt α n) - (n : ℝ)|}).Infinite :=
      hinf
    obtain ⟨x, hx_cl, hx_not⟩ := exists_mem_closure_stoneCechUnit_notMem_range hinf
    let ψ : StoneCech DiscreteOmega1 → ℝ := fun y ↦
      |g ⟨(y, stoneCechUnit n), Or.inr ⟨n, rfl⟩⟩ - (n : ℝ)|
    have hψ_cont : Continuous ψ :=
      ((g.continuous.comp
        ((continuous_id.prodMk continuous_const).subtype_mk _)).sub continuous_const).abs
    have hsub : closure (stoneCechUnit ''
        {α : DiscreteOmega1 | (2 : ℝ)⁻¹ ^ k ≤ |g (pt α n) - (n : ℝ)|}) ⊆
        ψ ⁻¹' Set.Ici ((2 : ℝ)⁻¹ ^ k) := by
      refine closure_minimal ?_ (isClosed_Ici.preimage hψ_cont)
      rintro _ ⟨α, hα, rfl⟩
      exact hα
    have hx_ge : (2 : ℝ)⁻¹ ^ k ≤ ψ x := hsub hx_cl
    let aR : plankVRight := ⟨⟨(x, stoneCechUnit n), Or.inr ⟨n, rfl⟩⟩, ⟨hx_not, ⟨n, rfl⟩⟩⟩
    have hgx : g aR.1 = (n : ℝ) := (hg aR).trans (hf_val aR n rfl)
    have hψx : ψ x = 0 := by
      change |g aR.1 - (n : ℝ)| = 0
      rw [hgx, sub_self, abs_zero]
    rw [hψx] at hx_ge
    exact (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k).not_ge hx_ge
  obtain ⟨α₀, hg_α₀⟩ := exists_forall_eq_of_forall_pow_two_inv_finite
    (fun α n ↦ g (pt α n)) (fun n ↦ (n : ℝ)) hfin
  let h : StoneCech ℕ → ℝ := fun y ↦ g ⟨(stoneCechUnit α₀, y), Or.inl ⟨α₀, rfl⟩⟩
  have hh_cont : Continuous h :=
    g.continuous.comp ((continuous_const.prodMk continuous_id).subtype_mk _)
  obtain ⟨M, hM⟩ := (isCompact_range hh_cont).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : (n : ℝ) ≤ M := by
    have hnorm : ‖h (stoneCechUnit n)‖ ≤ M := hM (h (stoneCechUnit n)) ⟨stoneCechUnit n, rfl⟩
    have heq : h (stoneCechUnit n) = (n : ℝ) := hg_α₀ n
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
    exact hnorm
  exact hn.not_ge hle

/-- The plank $\mathbb{V}$ is not a normal space, since its closed subset $R$ is not
$C$-embedded. -/
theorem not_normalSpace_plankV : ¬ NormalSpace PlankV :=
  fun _ ↦ not_isCEmbedded_plankVRight isClosed_plankVRight.isCEmbedded

/-! ### 4. The plank $\mathbb{V}$ is realcompact -/

/-- The partial top line $T_A = (\eta '' A \times \omega_0^*) \subseteq T$ associated to a subset
$A \subseteq \omega_1$. -/
@[expose] def plankVTopSub (A : Set DiscreteOmega1) : Set PlankV :=
  {p ∈ plankVTop | p.1.1 ∈ stoneCechUnit '' A}

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVTopSub`. -/
theorem plankVTopSub_def (A : Set DiscreteOmega1) :
    plankVTopSub A = {p ∈ plankVTop | p.1.1 ∈ stoneCechUnit '' A} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2211_16545.plankVTopSub`. -/
@[simp, grind =]
theorem mem_plankVTopSub_iff {A : Set DiscreteOmega1} {p : PlankV} :
    p ∈ plankVTopSub A ↔ p ∈ plankVTop ∧ p.1.1 ∈ stoneCechUnit '' A :=
  Iff.rfl

private lemma plankVTopSub_eq_inter_clopen (A : Set DiscreteOmega1) :
    plankVTopSub A =
      plankVTop ∩ (fun p : PlankV ↦ p.1.1) ⁻¹' closure (stoneCechUnit '' A) := by
  ext p
  simp only [mem_plankVTopSub_iff, mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨hpT, hpA⟩ ↦ ⟨hpT, subset_closure hpA⟩, fun ⟨hpT, hpcl⟩ ↦ ⟨hpT, ?_⟩⟩
  obtain ⟨α, hα⟩ := hpT.1
  rw [← hα] at hpcl ⊢
  obtain ⟨_, ⟨hq_eq, β, hβA, rfl⟩⟩ := mem_closure_iff.mp hpcl {stoneCechUnit α}
    (isClopen_singleton_stoneCechUnit_of_discrete α).isOpen rfl
  have hβα : β = α := isEmbedding_stoneCechUnit.injective hq_eq
  exact ⟨α, hβα ▸ hβA, rfl⟩

/-- The top line $T$ is a zero set in $\mathbb{V}$. -/
theorem plankVTop_mem_zeroSets : plankVTop ∈ zeroSets PlankV := by
  rw [← iInter_compl_plankVHoriz]
  exact iInter_mem_zeroSets fun n ↦ mem_zeroSets_of_isClopen (isClopen_plankVHoriz n).compl

/-- For every subset $A \subseteq \omega_1$, the partial top line $T_A$ is a zero set in
$\mathbb{V}$. -/
theorem plankVTopSub_mem_zeroSets (A : Set DiscreteOmega1) :
    plankVTopSub A ∈ zeroSets PlankV := by
  rw [plankVTopSub_eq_inter_clopen]
  exact inter_mem_zeroSets plankVTop_mem_zeroSets (mem_zeroSets_of_isClopen
    ((isClopen_closure_stoneCechUnit_of_isClopen (isClopen_discrete A)).preimage
      (continuous_fst.comp continuous_subtype_val)))

/-- For every $\alpha \in \omega_1$, the singleton partial top line
$T_{\{\alpha\}} = \{\eta(\alpha)\} \times \omega_0^*$ is compact in $\mathbb{V}$. -/
theorem isCompact_plankVTopSub_singleton (α : DiscreteOmega1) :
    IsCompact (plankVTopSub {α}) := by
  let emb : StoneCech ℕ → PlankV := fun y ↦ ⟨(stoneCechUnit α, y), Or.inl ⟨α, rfl⟩⟩
  have hemb_cont : Continuous emb :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  have heq : plankVTopSub {α} = emb '' (Set.range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ := by
    ext p
    simp only [mem_plankVTopSub_iff, mem_plankVTop_iff, image_singleton, mem_singleton_iff,
      mem_image, mem_compl_iff]
    refine ⟨fun ⟨⟨_, hp2⟩, hp1⟩ ↦ ⟨p.1.2, hp2, Subtype.ext (Prod.ext hp1.symm rfl)⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨⟨⟨α, rfl⟩, hy⟩, rfl⟩
  rw [heq]
  exact isClosed_compl_range_stoneCechUnit_of_discrete.isCompact.image hemb_cont

/-- The plank $\mathbb{V}$ is realcompact. -/
theorem isRealcompactSpace_plankV : IsRealcompactSpace PlankV := by
  rw [isRealcompactSpace_iff_zeroSetUltrafilter]
  intro 𝒰 h𝒰 hcip
  have hfilt : IsSetFilter (zeroSets PlankV) 𝒰 := (isSetUltrafilter_iff.mp h𝒰).1
  have hbase : IsSetFilterBase (zeroSets PlankV) 𝒰 := (isSetFilter_iff.mp hfilt).1
  have hσ : IsSigmaCompleteSetFilter 𝒰 :=
    (h𝒰.hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB)
      (fun _ hF ↦ iInter_mem_zeroSets hF)).mp hcip
  by_cases hH : ∃ n : ℕ, plankVHoriz n ∈ 𝒰
  · obtain ⟨n, hn⟩ := hH
    exact isFixedSetFilter_iff.mpr
      (nonempty_sInter_of_isCompact_mem_zeroSetUltrafilter h𝒰 hn (isCompact_plankVHoriz n))
  · push Not at hH
    have hHc : ∀ n : ℕ, (plankVHoriz n)ᶜ ∈ 𝒰 := fun n ↦
      (mem_or_compl_mem_of_isClopen_zeroSetUltrafilter h𝒰
        (isClopen_plankVHoriz n)).resolve_left (hH n)
    have hT_mem : plankVTop ∈ 𝒰 := by
      rw [← iInter_compl_plankVHoriz]
      exact isSigmaCompleteSetFilter_iff.mp hσ _ hHc
    have hup : ∀ {Y Z : Set PlankV}, Y ∈ 𝒰 → Z ∈ zeroSets PlankV → Y ⊆ Z → Z ∈ 𝒰 :=
      fun hY hZ hYZ ↦ (isSetFilter_iff.mp hfilt).2 _ hY _ hZ hYZ
    let f : Filter DiscreteOmega1 :=
      { sets := {A : Set DiscreteOmega1 | plankVTopSub A ∈ 𝒰}
        univ_sets := by
          change plankVTopSub Set.univ ∈ 𝒰
          have heq : plankVTopSub Set.univ = plankVTop := by
            ext p
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using h.1⟩⟩
          rwa [heq]
        sets_of_superset := fun {A B} hA hAB ↦
          hup hA (plankVTopSub_mem_zeroSets B)
            (fun _ ⟨hpT, hpA⟩ ↦ ⟨hpT, image_mono hAB hpA⟩)
        inter_sets := fun {A B} hA hB ↦ by
          change plankVTopSub (A ∩ B) ∈ 𝒰
          have heq : plankVTopSub (A ∩ B) = plankVTopSub A ∩ plankVTopSub B := by
            ext p
            simp only [mem_plankVTopSub_iff, mem_inter_iff,
              image_inter isEmbedding_stoneCechUnit.injective]
            tauto
          rw [heq]
          exact hfilt.inter_mem (fun _ hX _ hY ↦ inter_mem_zeroSets hX hY) hA hB }
    have hf_neBot : f.NeBot := by
      rw [Filter.neBot_iff, ne_eq, Filter.ext_iff]
      intro hbot
      have hemp : (∅ : Set DiscreteOmega1) ∈ f := by
        rw [hbot]
        exact mem_bot
      have hsub_emp : plankVTopSub ∅ = ∅ := by simp [plankVTopSub_def]
      exact hbase.not_empty_mem (hsub_emp ▸ hemp)
    have hf_compl : ∀ A : Set DiscreteOmega1, Aᶜ ∉ f ↔ A ∈ f := by
      intro A
      refine ⟨fun hnot ↦ ?_, fun hA hAc ↦ ?_⟩
      · let C_A : Set PlankV := (fun p : PlankV ↦ p.1.1) ⁻¹' closure (stoneCechUnit '' A)
        have hCA_clopen : IsClopen C_A :=
          (isClopen_closure_stoneCechUnit_of_isClopen (isClopen_discrete A)).preimage
            (continuous_fst.comp continuous_subtype_val)
        rcases mem_or_compl_mem_of_isClopen_zeroSetUltrafilter h𝒰 hCA_clopen with hCA | hCAc
        · change plankVTopSub A ∈ 𝒰
          rw [plankVTopSub_eq_inter_clopen]
          exact hfilt.inter_mem (fun _ hX _ hY ↦ inter_mem_zeroSets hX hY) hT_mem hCA
        · exfalso
          apply hnot
          refine hup (hfilt.inter_mem (fun _ hX _ hY ↦ inter_mem_zeroSets hX hY) hT_mem hCAc)
            (plankVTopSub_mem_zeroSets Aᶜ) ?_
          rintro p ⟨hpT, hpCAc⟩
          obtain ⟨α, hα⟩ := hpT.1
          refine ⟨hpT, ⟨α, fun hαA ↦ hpCAc ?_, hα⟩⟩
          change p.1.1 ∈ closure (stoneCechUnit '' A)
          rw [← hα]
          exact subset_closure (mem_image_of_mem stoneCechUnit hαA)
      · have hinter : A ∩ Aᶜ ∈ f := f.inter_sets hA hAc
        rw [inter_compl_self] at hinter
        have hsub_emp : plankVTopSub ∅ = ∅ := by simp [plankVTopSub_def]
        exact hbase.not_empty_mem (hsub_emp ▸ hinter)
    let u : Ultrafilter DiscreteOmega1 := Ultrafilter.ofComplNotMemIff f hf_compl
    have hu_nat : ∀ g : ℕ → Set DiscreteOmega1, (∀ n, g n ∈ (u : Filter DiscreteOmega1)) →
        (⋂ n : ℕ, g n) ∈ (u : Filter DiscreteOmega1) := by
      intro g hg
      change plankVTopSub (⋂ n : ℕ, g n) ∈ 𝒰
      refine hup (isSigmaCompleteSetFilter_iff.mp hσ (fun n ↦ plankVTopSub (g n)) hg)
        (plankVTopSub_mem_zeroSets (⋂ n : ℕ, g n)) ?_
      intro p hp
      have hp0 : p ∈ plankVTopSub (g 0) := mem_iInter.mp hp 0
      obtain ⟨α, hα⟩ := hp0.1.1
      refine ⟨hp0.1, ⟨α, mem_iInter.mpr fun n ↦ ?_, hα⟩⟩
      obtain ⟨β, hβ, hβα⟩ := (mem_iInter.mp hp n).2
      rwa [← isEmbedding_stoneCechUnit.injective (hβα.trans hα.symm)]
    have hu_cif : CountableInterFilter (u : Filter DiscreteOmega1) :=
      ⟨fun S hSc hS ↦ by
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · rw [sInter_empty]
          exact univ_mem
        · obtain ⟨g, rfl⟩ := hSc.exists_eq_range hSne
          rw [sInter_range]
          exact hu_nat g fun n ↦ hS (g n) (mem_range_self n)⟩
    have hnot_all := Ultrafilter.not_countableInterFilter_of_card_le_aleph_one
      DiscreteOmega1.card.le u
    have hex_α : ∃ α : DiscreteOmega1, ({α} : Set DiscreteOmega1) ∈ u := by
      by_contra hno
      push Not at hno
      exact hnot_all (fun α ↦ u.compl_mem_iff_notMem.mpr (hno α)) hu_cif
    obtain ⟨α, hα_mem⟩ := hex_α
    exact isFixedSetFilter_iff.mpr
      (nonempty_sInter_of_isCompact_mem_zeroSetUltrafilter h𝒰 hα_mem
        (isCompact_plankVTopSub_singleton α))

/-- Combined main result of Section 4: the plank $\mathbb{V}$ is a realcompact, non-compact,
non-normal Tychonoff space containing a closed subset $R$ that is $C^*$-embedded but not
$C$-embedded. -/
theorem isRealcompactSpace_plankV_and_cStarEmbedded_not_cEmbedded :
    IsRealcompactSpace PlankV ∧ ¬ CompactSpace PlankV ∧ IsClosed plankVRight ∧
      IsCStarEmbedded plankVRight ∧ ¬ IsCEmbedded plankVRight :=
  ⟨isRealcompactSpace_plankV, not_compactSpace_plankV, isClosed_plankVRight,
    isCStarEmbedded_plankVRight, not_isCEmbedded_plankVRight⟩

end Papers.arxiv_2211_16545
