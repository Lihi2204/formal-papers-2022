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

import PaperLib.Topology.Compactification.StoneCechChar
import PaperLib.Topology.Compactness.Pseudocompact
import Mathlib.Topology.Instances.Discrete
import Papers.arxiv_2211_16545.Helpers

/-!
# Closed Copies of $\mathbb{N}$, Katětov's Space $\mathbb{K}$, and Its Double Quotient

Formalization of Section 2 ("Context") of Dow, Hart, van Mill, and Vermeer,
*Some realcompact spaces* (`arXiv:2211.16545`):

1. **Closed $C$-embedded copies of $\mathbb{N}$ in realcompact spaces** (`Proposition 2.1`):
   `realcompact_exists_closed_discrete_cEmbedded_countable_infinite` and
   `realcompact_exists_cEmbedded_subset_of_infinite_subset_isClosedCopyOfNat`.
2. **Unions of closed copies of $\mathbb{N}$ in Tychonoff spaces** (`Questions (1) and (3)`):
   `union_isCEmbedded_of_isClosedCopyOfNat` and
   `union_isCStarEmbedded_of_isCEmbedded_isCStarEmbedded`.
3. **Katětov's space $\mathbb{K} = \beta\mathbb{R} \setminus \mathbb{N}^*$ and its double
   quotient** (`Question (2)` counterexample in pseudocompact Tychonoff spaces):
   `KatetovSpace`, `KatetovDouble`, and
   `exists_t35Space_isPseudocompact_closedCopyOfNat_cStar_not_union_cStar`.
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

universe u

/-! ### 1. Closed $C$-embedded copies of $\mathbb{N}$ in realcompact spaces -/

section RealcompactCopyOfNat

/-- Every subset $A$ of a realcompact space $X$ whose closure $\overline{A}$ is not compact
contains a countably infinite closed discrete $C$-embedded subset $N \subseteq A$. -/
theorem realcompact_exists_closed_discrete_cEmbedded_countable_infinite
    {X : Type u} [TopologicalSpace X] (hX : IsRealcompactSpace X) {A : Set X}
    (hA : ¬ IsCompact (closure A)) :
    ∃ N ⊆ A, N.Countable ∧ N.Infinite ∧ IsClosed N ∧ DiscreteTopology N ∧ IsCEmbedded N := by
  obtain ⟨N, hNA, hN_copy, hN_c⟩ :=
    exists_isClosedCopyOfNat_isCEmbedded_subset_of_not_isCompact_closure hX hA
  obtain ⟨hclosed, hdisc, hcnt, hinf⟩ :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp hN_copy
  exact ⟨N, hNA, hcnt, hinf, hclosed, hdisc, hN_c⟩

/-- Every infinite subset $A$ of a closed copy of $\mathbb{N}$ in a realcompact space $X$ contains
a subset $N \subseteq A$ that is a closed $C$-embedded copy of $\mathbb{N}$ in $X$. -/
theorem realcompact_exists_cEmbedded_subset_of_infinite_subset_isClosedCopyOfNat
    {X : Type u} [TopologicalSpace X] (hX : IsRealcompactSpace X) {M A : Set X}
    (hM : IsClosedCopyOfNat M) (hAM : A ⊆ M) (hA_inf : A.Infinite) :
    ∃ N ⊆ A, IsClosedCopyOfNat N ∧ IsCEmbedded N := by
  obtain ⟨hM_closed, hM_disc, -, -⟩ :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp hM
  have : DiscreteTopology M := hM_disc
  have : DiscreteTopology A :=
    (IsEmbedding.of_comp (continuous_inclusion hAM) continuous_subtype_val
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : A → X))).discreteTopology
  have hA_closed : IsClosed A := by
    have heq : A = (Subtype.val : M → X) '' ((Subtype.val : M → X) ⁻¹' A) := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hAM]
    exact heq ▸ hM_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  have hnot_comp : ¬ IsCompact (closure A) := by
    rw [hA_closed.closure_eq]
    intro hcomp
    have : CompactSpace A := isCompact_iff_compactSpace.mp hcomp
    have : Finite A := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
    exact hA_inf (Set.toFinite A)
  exact exists_isClosedCopyOfNat_isCEmbedded_subset_of_not_isCompact_closure hX hnot_comp

end RealcompactCopyOfNat

/-! ### 2. Unions of closed copies of $\mathbb{N}$ in Tychonoff spaces -/

section UnionQuestions

variable {X : Type*} [TopologicalSpace X] [T35Space X]

/-- In a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the union of two closed $C$-embedded copies of
$\mathbb{N}$ is $C$-embedded in $X$. -/
theorem union_isCEmbedded_of_isClosedCopyOfNat {N₁ N₂ : Set X}
    (h₁ : IsClosedCopyOfNat N₁) (h₂ : IsClosedCopyOfNat N₂)
    (hC₁ : IsCEmbedded N₁) (hC₂ : IsCEmbedded N₂) :
    IsCEmbedded (N₁ ∪ N₂) :=
  isCEmbedded_union_of_isCEmbedded h₁ h₂ hC₁ hC₂

/-- In a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, if $N_1$ and $N_2$ are closed copies of
$\mathbb{N}$ with $N_1$ $C$-embedded and $N_2$ $C^*$-embedded in $X$, then $N_1 \cup N_2$ is
$C^*$-embedded in $X$. -/
theorem union_isCStarEmbedded_of_isCEmbedded_isCStarEmbedded {N₁ N₂ : Set X}
    (h₁ : IsClosedCopyOfNat N₁) (h₂ : IsClosedCopyOfNat N₂)
    (hC₁ : IsCEmbedded N₁) (hCs₂ : IsCStarEmbedded N₂) :
    IsCStarEmbedded (N₁ ∪ N₂) :=
  isCStarEmbedded_union_of_isCEmbedded_isCStarEmbedded h₁ h₂ hC₁ hCs₂

end UnionQuestions

/-! ### 3. Katětov's space $\mathbb{K}$ and its double quotient -/

section KatetovSpace

private lemma isClosed_range_of_lt_abs {x : ℕ → ℝ} (hx : ∀ n : ℕ, (n : ℝ) < |x n|) :
    IsClosed (Set.range x) := by
  have hlf : LocallyFinite (fun n : ℕ ↦ ({x n} : Set ℝ)) := fun r ↦ by
    refine ⟨Metric.ball r 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
      (Set.finite_le_nat ⌈|r| + 1⌉₊).subset fun n ⟨y, hy_eq, hy_ball⟩ ↦ ?_⟩
    subst hy_eq
    have hdist : |x n - r| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
    have habs : |x n| < |r| + 1 := by
      have htri : |x n| ≤ |x n - r| + |r| := by
        simpa [sub_add_cancel] using abs_add_le (x n - r) r
      linarith
    exact (Nat.ceil_natCast n).symm.le.trans (Nat.ceil_mono ((hx n).trans habs).le)
  have heq : Set.range x = ⋃ n : ℕ, ({x n} : Set ℝ) := by ext y; simp
  exact heq ▸ hlf.isClosed_iUnion fun _ ↦ isClosed_singleton

/-- The Stone--Čech remainder $\mathbb{N}^* = \overline{\eta_{\mathbb{R}}(\mathbb{N})} \setminus
\eta_{\mathbb{R}}(\mathbb{R})$ of $\mathbb{N}$ inside `StoneCech ℝ`. -/
@[expose] def katetovRemainderNat : Set (StoneCech ℝ) :=
  closure (stoneCechUnit '' Set.range ((↑) : ℕ → ℝ)) \ Set.range stoneCechUnit

lemma katetovRemainderNat_def : katetovRemainderNat =
    closure (stoneCechUnit '' Set.range ((↑) : ℕ → ℝ)) \ Set.range stoneCechUnit := rfl

@[simp, grind =]
theorem mem_katetovRemainderNat_iff {p : StoneCech ℝ} :
    p ∈ katetovRemainderNat ↔
      p ∈ closure (stoneCechUnit '' Set.range ((↑) : ℕ → ℝ)) ∧ p ∉ Set.range stoneCechUnit :=
  Iff.rfl

/-- Katětov's space $\mathbb{K} = \beta\mathbb{R} \setminus \mathbb{N}^*$, realized as
`↥(katetovRemainderNatᶜ)`. -/
@[expose] def KatetovSpace : Type := ↥(katetovRemainderNatᶜ)

/-- Subspace topology on `KatetovSpace` inherited from `StoneCech ℝ`. -/
instance instTopologicalSpaceKatetovSpace : TopologicalSpace KatetovSpace :=
  inferInstanceAs (TopologicalSpace ↥(katetovRemainderNatᶜ))

/-- Underlying point in `StoneCech ℝ` of an element of `KatetovSpace`. -/
@[expose] def KatetovSpace.val (x : KatetovSpace) : StoneCech ℝ := Subtype.val x

lemma KatetovSpace.val_def (x : KatetovSpace) : x.val = Subtype.val x := rfl

/-- Membership witness `x.val ∈ katetovRemainderNatᶜ` for `x : KatetovSpace`. -/
theorem KatetovSpace.prop (x : KatetovSpace) : x.val ∈ katetovRemainderNatᶜ := Subtype.prop x

@[ext]
theorem KatetovSpace.ext {x y : KatetovSpace} (h : x.val = y.val) : x = y := Subtype.ext h

theorem KatetovSpace.isEmbedding_val : IsEmbedding KatetovSpace.val := IsEmbedding.subtypeVal

@[continuity, fun_prop]
theorem KatetovSpace.continuous_val : Continuous KatetovSpace.val := continuous_subtype_val

theorem KatetovSpace.val_injective : Injective KatetovSpace.val := Subtype.val_injective

@[simp, grind =]
theorem KatetovSpace.val_inj {x y : KatetovSpace} : x.val = y.val ↔ x = y :=
  KatetovSpace.val_injective.eq_iff

@[simp]
theorem KatetovSpace.range_val : Set.range KatetovSpace.val = katetovRemainderNatᶜ :=
  Subtype.range_coe

/-- `KatetovSpace` is Tychonoff ($T_{3\frac{1}{2}}$) as a subspace of `StoneCech ℝ`. -/
instance instT35SpaceKatetovSpace : T35Space KatetovSpace := by
  have : NormalSpace (StoneCech ℝ) := NormalSpace.of_compactSpace_r1Space
  exact KatetovSpace.isEmbedding_val.t35Space

/-- Canonical inclusion $\iota : \mathbb{R} \to \mathbb{K}$ of the real line into `KatetovSpace`. -/
@[expose] noncomputable def katetovRealEmb (x : ℝ) : KatetovSpace :=
  ⟨stoneCechUnit x, fun h ↦ h.2 ⟨x, rfl⟩⟩

lemma katetovRealEmb_def (x : ℝ) : katetovRealEmb x = ⟨stoneCechUnit x, fun h ↦ h.2 ⟨x, rfl⟩⟩ :=
  rfl

@[simp, grind =]
theorem val_katetovRealEmb (x : ℝ) : (katetovRealEmb x).val = stoneCechUnit x := rfl

instance instNonemptyKatetovSpace : Nonempty KatetovSpace := ⟨katetovRealEmb 0⟩

@[continuity, fun_prop]
theorem continuous_katetovRealEmb : Continuous katetovRealEmb :=
  continuous_stoneCechUnit.subtype_mk _

/-- `katetovRealEmb : ℝ → KatetovSpace` is a topological embedding. -/
theorem isEmbedding_katetovRealEmb : IsEmbedding katetovRealEmb :=
  IsEmbedding.of_comp continuous_katetovRealEmb KatetovSpace.continuous_val
    isEmbedding_stoneCechUnit

theorem injective_katetovRealEmb : Injective katetovRealEmb := isEmbedding_katetovRealEmb.injective

@[simp, grind =]
theorem katetovRealEmb_inj {x y : ℝ} : katetovRealEmb x = katetovRealEmb y ↔ x = y :=
  injective_katetovRealEmb.eq_iff

theorem mem_range_katetovRealEmb_iff {p : KatetovSpace} :
    p ∈ Set.range katetovRealEmb ↔ p.val ∈ Set.range (stoneCechUnit (α := ℝ)) :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ rfl⟩, fun ⟨x, hx⟩ ↦ ⟨x, KatetovSpace.ext hx⟩⟩

/-- The real line is dense in `KatetovSpace` along `katetovRealEmb`. -/
theorem denseRange_katetovRealEmb : DenseRange katetovRealEmb := fun p ↦ by
  rw [mem_closure_iff]
  intro U hUo hpU
  obtain ⟨W, hWo, rfl⟩ := KatetovSpace.isEmbedding_val.isInducing.isOpen_iff.mp hUo
  obtain ⟨_, ⟨hxW, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (denseRange_stoneCechUnit p.val) W hWo hpU
  exact ⟨katetovRealEmb x, hxW, ⟨x, rfl⟩⟩

/-- The image `Set.range katetovRealEmb` of $\mathbb{R}$ is open in `KatetovSpace`. -/
theorem isOpen_range_katetovRealEmb : IsOpen (Set.range katetovRealEmb) := by
  have hopen_sc : IsOpen (Set.range (stoneCechUnit : ℝ → StoneCech ℝ)) :=
    isHausdorffCompactification_stoneCechUnit.isOpen_range_of_weaklyLocallyCompactSpace
  have heq : Set.range katetovRealEmb =
      KatetovSpace.val ⁻¹' Set.range (stoneCechUnit : ℝ → StoneCech ℝ) :=
    Set.ext fun _ ↦ mem_range_katetovRealEmb_iff
  exact heq ▸ hopen_sc.preimage KatetovSpace.continuous_val

theorem isOpenEmbedding_katetovRealEmb : IsOpenEmbedding katetovRealEmb :=
  ⟨isEmbedding_katetovRealEmb, isOpen_range_katetovRealEmb⟩

/-- Katětov's space $\mathbb{K} = \beta\mathbb{R} \setminus \mathbb{N}^*$ is pseudocompact. -/
theorem isPseudocompact_katetovSpace : IsPseudocompact KatetovSpace := by
  rw [isPseudocompact_iff]
  intro f
  by_contra hunb
  let fR : ℝ → ℝ := fun x ↦ f (katetovRealEmb x)
  have hfR_cont : Continuous fR := f.continuous.comp continuous_katetovRealEmb
  have hfR_unb : ∀ M : ℝ, ∃ x : ℝ, x ∉ Set.range ((↑) : ℕ → ℝ) ∧ M < |fR x| := fun M ↦ by
    have hex0 : ∃ x₀ : ℝ, M < |fR x₀| := by
      by_contra! hle
      have huniv : (Set.univ : Set KatetovSpace) ⊆ {p : KatetovSpace | |f p| ≤ max M 0} :=
        denseRange_katetovRealEmb.closure_range ▸ closure_minimal
          (Set.range_subset_iff.mpr fun x ↦ (hle x).trans (le_max_left M 0))
          (isClosed_le f.continuous.abs continuous_const)
      refine hunb ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max M 0)).subset ?_)
      rintro _ ⟨p, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using huniv (Set.mem_univ p)
    obtain ⟨x₀, hx₀⟩ := hex0
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const hfR_cont.abs) x₀ hx₀
    by_cases hx₀_nat : x₀ ∈ Set.range ((↑) : ℕ → ℝ)
    · obtain ⟨m, rfl⟩ := hx₀_nat
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      refine ⟨(m : ℝ) + δ, fun ⟨n, hn⟩ ↦ ?_, hball ?_⟩
      · have h1 : m < n := by exact_mod_cast (by linarith : (m : ℝ) < n)
        have h2 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < m + 1)
        omega
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact ⟨x₀, hx₀_nat, hx₀⟩
  have hB : ∀ k : ℕ, ∃ B : ℝ, ∀ z ∈ Set.Icc (-(k : ℝ)) k, |fR z| ≤ B := fun k ↦ by
    obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      ((isCompact_Icc (a := -(k : ℝ)) (b := k)).image hfR_cont).isBounded
    exact ⟨B, fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨z, hz, rfl⟩⟩
  choose B hB_le using hB
  choose x hx_not_nat hx_gt using fun k : ℕ ↦ hfR_unb (max (k : ℝ) (B k))
  have hx_abs : ∀ k : ℕ, (k : ℝ) < |x k| := fun k ↦ by
    by_contra! hle
    exact (hx_gt k).not_ge ((hB_le k (x k) (abs_le.mp hle)).trans (le_max_right _ _))
  have hdisj : Disjoint (Set.range x) (Set.range ((↑) : ℕ → ℝ)) :=
    Set.disjoint_left.mpr fun _ ⟨k, hk⟩ hnat ↦ hx_not_nat k (hk ▸ hnat)
  have hdisj_cl := disjoint_closure_stoneCechUnit_image_of_disjoint
    (isClosed_range_of_lt_abs hx_abs) Nat.isClosedEmbedding_coe_real.isClosed_range hdisj
  have hcl_sub : closure (stoneCechUnit '' Set.range x) ⊆ katetovRemainderNatᶜ := fun p hp hrem ↦
    Set.disjoint_left.mp hdisj_cl hp hrem.1
  let K : Set KatetovSpace := KatetovSpace.val ⁻¹' closure (stoneCechUnit '' Set.range x)
  have hK_img : KatetovSpace.val '' K = closure (stoneCechUnit '' Set.range x) := by
    rw [Set.image_preimage_eq_inter_range, KatetovSpace.range_val, Set.inter_eq_left.mpr hcl_sub]
  have hK_comp : IsCompact K := by
    rw [KatetovSpace.isEmbedding_val.isCompact_iff, hK_img]
    exact isClosed_closure.isCompact
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (hK_comp.image f.continuous).isBounded
  let k₀ : ℕ := ⌈max M 0⌉₊ + 1
  have hfk_le : |fR (x k₀)| ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, fR] using
      hM ⟨katetovRealEmb (x k₀), subset_closure ⟨x k₀, ⟨k₀, rfl⟩, rfl⟩, rfl⟩
  have hk_lt : (k₀ : ℝ) < M := ((le_max_left (k₀ : ℝ) (B k₀)).trans_lt (hx_gt k₀)).trans_le hfk_le
  push_cast [k₀] at hk_lt
  linarith [le_max_left M 0, Nat.le_ceil (max M 0)]

instance instIsPseudocompactKatetovSpace : IsPseudocompact KatetovSpace :=
  isPseudocompact_katetovSpace

/-- The canonical copy $\mathbb{N} \subseteq \mathbb{K}$ inside `KatetovSpace`. -/
@[expose] noncomputable def katetovNatCopy : Set KatetovSpace :=
  Set.range (katetovRealEmb ∘ ((↑) : ℕ → ℝ))

lemma katetovNatCopy_def : katetovNatCopy = Set.range (katetovRealEmb ∘ ((↑) : ℕ → ℝ)) := rfl

@[simp, grind =]
theorem mem_katetovNatCopy_iff {p : KatetovSpace} :
    p ∈ katetovNatCopy ↔ ∃ n : ℕ, katetovRealEmb n = p := Iff.rfl

theorem katetovNatCopy_eq_image : katetovNatCopy = katetovRealEmb '' Set.range ((↑) : ℕ → ℝ) := by
  rw [katetovNatCopy_def, Set.range_comp]

/-- `katetovNatCopy` is closed in `KatetovSpace`. -/
theorem isClosed_katetovNatCopy : IsClosed katetovNatCopy := by
  let NR : Set ℝ := Set.range ((↑) : ℕ → ℝ)
  have heq : katetovNatCopy = KatetovSpace.val ⁻¹' closure (stoneCechUnit '' NR) := by
    ext p
    rw [mem_katetovNatCopy_iff, Set.mem_preimage]
    refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ subset_closure ⟨(n : ℝ), ⟨n, rfl⟩, rfl⟩, fun hp_cl ↦ ?_⟩
    have hp_range : p.val ∈ Set.range (stoneCechUnit (α := ℝ)) := by
      by_contra hp_not
      exact p.prop ⟨hp_cl, hp_not⟩
    obtain ⟨r, hr⟩ := hp_range
    have hr_cl : r ∈ closure NR := by
      rw [isEmbedding_stoneCechUnit.isInducing.closure_eq_preimage_closure_image NR]
      simpa [hr] using hp_cl
    obtain ⟨n, rfl⟩ := Nat.isClosedEmbedding_coe_real.isClosed_range.closure_eq ▸ hr_cl
    exact ⟨n, KatetovSpace.ext hr⟩
  exact heq ▸ isClosed_closure.preimage KatetovSpace.continuous_val

/-- `katetovNatCopy` is a closed copy of $\mathbb{N}$ in `KatetovSpace`. -/
theorem isClosedCopyOfNat_katetovNatCopy : IsClosedCopyOfNat katetovNatCopy := by
  rw [isClosedCopyOfNat_iff]
  have hemb : IsEmbedding (katetovRealEmb ∘ ((↑) : ℕ → ℝ)) :=
    isEmbedding_katetovRealEmb.comp Nat.isClosedEmbedding_coe_real.isEmbedding
  exact ⟨isClosed_katetovNatCopy, ⟨hemb.toHomeomorph.symm⟩⟩

/-- `katetovNatCopy` is $C^*$-embedded in `KatetovSpace`. -/
theorem isCStarEmbedded_katetovNatCopy : IsCStarEmbedded katetovNatCopy := by
  rw [isCStarEmbedded_iff_unitInterval]
  intro f
  let NR : Set ℝ := Set.range ((↑) : ℕ → ℝ)
  let eNR : NR ≃ₜ katetovRealEmb '' NR := isEmbedding_katetovRealEmb.homeomorphImage NR
  let eCongr := Homeomorph.setCongr katetovNatCopy_eq_image.symm
  obtain ⟨gR, hgR⟩ :=
    isCStarEmbedded_iff_unitInterval.mp isCEmbedded_range_natCast_real.isCStarEmbedded
      ((f.comp ⟨eCongr, eCongr.continuous⟩).comp ⟨eNR, eNR.continuous⟩)
  refine ⟨⟨stoneCechExtend gR.continuous ∘ KatetovSpace.val,
    (continuous_stoneCechExtend gR.continuous).comp KatetovSpace.continuous_val⟩,
    fun ⟨_, n, rfl⟩ ↦ ?_⟩
  change stoneCechExtend gR.continuous (stoneCechUnit (n : ℝ)) = _
  rw [stoneCechExtend_stoneCechUnit]
  exact hgR ⟨(n : ℝ), ⟨n, rfl⟩⟩

/-- `katetovNatCopy` is not $C$-embedded in `KatetovSpace`. -/
theorem not_isCEmbedded_katetovNatCopy : ¬ IsCEmbedded katetovNatCopy :=
  not_isCEmbedded_of_isPseudocompact_of_isClosedCopyOfNat isClosedCopyOfNat_katetovNatCopy

end KatetovSpace

section KatetovDouble

/-- Equivalence relation on `KatetovSpace × Bool` identifying `(x, false)` with `(x, true)` for
every remainder point `x ∈ KatetovSpace \ Set.range katetovRealEmb`. -/
@[expose] def katetovDoubleRel (p q : KatetovSpace × Bool) : Prop :=
  p = q ∨ (p.1 = q.1 ∧ p.1 ∉ Set.range katetovRealEmb)

lemma katetovDoubleRel_def (p q : KatetovSpace × Bool) :
    katetovDoubleRel p q = (p = q ∨ (p.1 = q.1 ∧ p.1 ∉ Set.range katetovRealEmb)) := rfl

theorem equivalence_katetovDoubleRel : Equivalence katetovDoubleRel where
  refl _ := Or.inl rfl
  symm := by
    intro p q h
    rcases h with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1.symm, h1 ▸ h2⟩
  trans := by
    intro p q r h1 h2
    rcases h1 with rfl | ⟨h1a, h1b⟩ <;> rcases h2 with rfl | ⟨h2a, h2b⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h2a, h2b⟩
    · exact Or.inr ⟨h1a, h1b⟩
    · exact Or.inr ⟨h1a.trans h2a, h1b⟩

/-- Setoid on `KatetovSpace × Bool` identifying `(x, false)` with `(x, true)` on remainder
points. -/
@[expose] def katetovDoubleSetoid : Setoid (KatetovSpace × Bool) :=
  ⟨katetovDoubleRel, equivalence_katetovDoubleRel⟩

lemma katetovDoubleSetoid_def :
    katetovDoubleSetoid = ⟨katetovDoubleRel, equivalence_katetovDoubleRel⟩ := rfl

/-- Katětov's double quotient obtained from `KatetovSpace × Bool` by identifying `(x, false)` and
`(x, true)` for all `x ∉ Set.range katetovRealEmb`. -/
@[expose] def KatetovDouble : Type := Quotient katetovDoubleSetoid

/-- Quotient topology on `KatetovDouble` induced from `KatetovSpace × Bool`. -/
instance instTopologicalSpaceKatetovDouble : TopologicalSpace KatetovDouble :=
  inferInstanceAs (TopologicalSpace (Quotient katetovDoubleSetoid))

/-- Quotient projection `KatetovSpace × Bool → KatetovDouble`. -/
@[expose] def katetovDoubleMk (p : KatetovSpace × Bool) : KatetovDouble :=
  Quotient.mk katetovDoubleSetoid p

lemma katetovDoubleMk_def (p : KatetovSpace × Bool) :
    katetovDoubleMk p = Quotient.mk katetovDoubleSetoid p := rfl

@[simp, grind =]
theorem katetovDoubleMk_eq_iff {p q : KatetovSpace × Bool} :
    katetovDoubleMk p = katetovDoubleMk q ↔
      p = q ∨ (p.1 = q.1 ∧ p.1 ∉ Set.range katetovRealEmb) :=
  Quotient.eq (r := katetovDoubleSetoid)

@[continuity, fun_prop]
theorem continuous_katetovDoubleMk : Continuous katetovDoubleMk := continuous_quotient_mk'

theorem surjective_katetovDoubleMk : Surjective katetovDoubleMk :=
  fun z ↦ Quotient.inductionOn z fun p ↦ ⟨p, rfl⟩

theorem isQuotientMap_katetovDoubleMk : IsQuotientMap katetovDoubleMk := isQuotientMap_quot_mk

/-- Canonical inclusion of the `b`-th sheet (`b : Bool`) of `KatetovSpace` into `KatetovDouble`. -/
@[expose] def katetovSheet (b : Bool) (x : KatetovSpace) : KatetovDouble :=
  katetovDoubleMk (x, b)

lemma katetovSheet_def (b : Bool) (x : KatetovSpace) : katetovSheet b x = katetovDoubleMk (x, b) :=
  rfl

@[continuity, fun_prop]
theorem continuous_katetovSheet (b : Bool) : Continuous (katetovSheet b) :=
  continuous_katetovDoubleMk.comp (continuous_id.prodMk continuous_const)

/-- Canonical first-coordinate retraction `KatetovDouble → KatetovSpace`. -/
@[expose] def katetovDoubleFst : KatetovDouble → KatetovSpace :=
  Quotient.lift (s := katetovDoubleSetoid) Prod.fst
    (fun _ _ h ↦ h.elim (congrArg Prod.fst) And.left)

lemma katetovDoubleFst_def : katetovDoubleFst = Quotient.lift (s := katetovDoubleSetoid) Prod.fst
    (fun _ _ h ↦ h.elim (congrArg Prod.fst) And.left) := rfl

@[simp, grind =]
theorem katetovDoubleFst_mk (p : KatetovSpace × Bool) :
    katetovDoubleFst (katetovDoubleMk p) = p.1 := rfl

@[simp, grind =]
theorem katetovDoubleFst_sheet (b : Bool) (x : KatetovSpace) :
    katetovDoubleFst (katetovSheet b x) = x := rfl

@[continuity, fun_prop]
theorem continuous_katetovDoubleFst : Continuous katetovDoubleFst :=
  isQuotientMap_katetovDoubleMk.continuous_iff.mpr continuous_fst

/-- Each sheet inclusion `katetovSheet b : KatetovSpace → KatetovDouble` is a closed embedding. -/
theorem isClosedEmbedding_katetovSheet (b : Bool) : IsClosedEmbedding (katetovSheet b) := by
  have hcomp_id : katetovDoubleFst ∘ katetovSheet b = id := funext (katetovDoubleFst_sheet b)
  refine ⟨IsEmbedding.of_comp (continuous_katetovSheet b) continuous_katetovDoubleFst
    (hcomp_id.symm ▸ IsEmbedding.id), ?_⟩
  rw [← isQuotientMap_katetovDoubleMk.isClosed_preimage, ← isOpen_compl_iff]
  have heq : (katetovDoubleMk ⁻¹' Set.range (katetovSheet b))ᶜ =
      Set.range katetovRealEmb ×ˢ ({!b} : Set Bool) := by
    ext ⟨x, b'⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_range, katetovSheet_def,
      katetovDoubleMk_eq_iff, Prod.mk.injEq, Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨fun hnot ↦ ⟨by_contra fun hx ↦ hnot ⟨x, Or.inr ⟨rfl, hx⟩⟩, ?_⟩, ?_⟩
    · by_cases hb : b' = !b
      · exact hb
      · exact False.elim (hnot ⟨x, Or.inl ⟨rfl, by cases b <;> cases b' <;> simp_all⟩⟩)
    · rintro ⟨hx, rfl⟩ ⟨y, ⟨rfl, hb⟩ | ⟨rfl, hnot_range⟩⟩
      · cases b <;> simp at hb
      · exact hnot_range hx
  exact heq ▸ isOpen_range_katetovRealEmb.prod (isOpen_discrete _)

/-- `KatetovDouble` is a $T_1$ space. -/
instance instT1SpaceKatetovDouble : T1Space KatetovDouble where
  t1 z := by
    obtain ⟨⟨x, b⟩, rfl⟩ := surjective_katetovDoubleMk z
    rw [← isQuotientMap_katetovDoubleMk.isClosed_preimage]
    by_cases hx : x ∈ Set.range katetovRealEmb
    · have heq : katetovDoubleMk ⁻¹' {katetovDoubleMk (x, b)} = {(x, b)} := by
        ext ⟨y, b'⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, katetovDoubleMk_eq_iff]
        exact ⟨fun h ↦ h.resolve_right fun ⟨hyx, hnot⟩ ↦ hnot (hyx ▸ hx), Or.inl⟩
      exact heq ▸ isClosed_singleton
    · have heq : katetovDoubleMk ⁻¹' {katetovDoubleMk (x, b)} = {(x, false), (x, true)} := by
        ext ⟨y, b'⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
          katetovDoubleMk_eq_iff, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, -⟩) <;> cases b' <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inr ⟨rfl, hx⟩
      exact heq ▸ (Set.finite_singleton (x, true) |>.insert (x, false)).isClosed

/-- `KatetovDouble` is completely regular. -/
instance instCompletelyRegularSpaceKatetovDouble : CompletelyRegularSpace KatetovDouble where
  completely_regular z K hK hzK := by
    obtain ⟨⟨x, b⟩, rfl⟩ := surjective_katetovDoubleMk z
    by_cases hx : x ∈ Set.range katetovRealEmb
    · let U : Set KatetovSpace := Set.range katetovRealEmb \ katetovSheet b ⁻¹' K
      obtain ⟨φ, hφc, hφx, hφ_compl⟩ := CompletelyRegularSpace.completely_regular_isOpen x U
        (isOpen_range_katetovRealEmb.sdiff (hK.preimage (continuous_katetovSheet b))) ⟨hx, hzK⟩
      let Φ : KatetovSpace × Bool → unitInterval := fun p ↦ if p.2 = b then φ p.1 else 1
      have hΦc : Continuous Φ := by
        have hclop : IsClopen {p : KatetovSpace × Bool | p.2 = b} :=
          ⟨isClosed_eq continuous_snd continuous_const,
            (isOpen_discrete ({b} : Set Bool)).preimage continuous_snd⟩
        exact Continuous.if (fun a ha ↦ absurd ha (hclop.frontier_eq ▸ Set.notMem_empty a))
          (hφc.comp continuous_fst) continuous_const
      have hΦ_rel : ∀ p q : KatetovSpace × Bool, katetovDoubleSetoid p q → Φ p = Φ q := by
        rintro ⟨y₁, b₁⟩ ⟨y₂, b₂⟩ (h | ⟨rfl, hy_not⟩)
        · rw [h]
        · have hφ1 : φ y₁ = 1 := hφ_compl fun hyU ↦ hy_not hyU.1
          dsimp only [Φ]
          split_ifs <;> simp [hφ1]
      refine ⟨Quotient.lift (s := katetovDoubleSetoid) Φ hΦ_rel,
        isQuotientMap_katetovDoubleMk.continuous_iff.mpr hΦc, ?_, fun w hwK ↦ ?_⟩
      · change Φ (x, b) = 0
        simp [Φ, hφx]
      · obtain ⟨⟨y, b'⟩, rfl⟩ := surjective_katetovDoubleMk w
        change Φ (y, b') = 1
        dsimp only [Φ]
        split_ifs with hb'
        · subst hb'; exact hφ_compl fun hyU ↦ hyU.2 hwK
        · rfl
    · let F : Set KatetovSpace := katetovSheet false ⁻¹' K ∪ katetovSheet true ⁻¹' K
      have hxF : x ∉ F := by
        rintro (h0 | h1)
        · have heq0 : katetovDoubleMk (x, false) = katetovDoubleMk (x, b) :=
            katetovDoubleMk_eq_iff.mpr (Or.inr ⟨rfl, hx⟩)
          exact hzK (heq0 ▸ h0)
        · have heq1 : katetovDoubleMk (x, true) = katetovDoubleMk (x, b) :=
            katetovDoubleMk_eq_iff.mpr (Or.inr ⟨rfl, hx⟩)
          exact hzK (heq1 ▸ h1)
      obtain ⟨ψ, hψc, hψx, hψF⟩ := CompletelyRegularSpace.completely_regular x F
        ((hK.preimage (continuous_katetovSheet false)).union
          (hK.preimage (continuous_katetovSheet true))) hxF
      refine ⟨ψ ∘ katetovDoubleFst, hψc.comp continuous_katetovDoubleFst, hψx, fun w hwK ↦ ?_⟩
      obtain ⟨⟨y, b'⟩, rfl⟩ := surjective_katetovDoubleMk w
      cases b'
      · exact hψF (Or.inl hwK)
      · exact hψF (Or.inr hwK)

/-- `KatetovDouble` is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
instance instT35SpaceKatetovDouble : T35Space KatetovDouble where

/-- `KatetovDouble` is pseudocompact as a continuous quotient of `KatetovSpace × Bool`. -/
theorem isPseudocompact_katetovDouble : IsPseudocompact KatetovDouble := by
  have : IsPseudocompact (KatetovSpace × Bool) :=
    isPseudocompact_prod_discrete_iff.mpr ⟨isPseudocompact_katetovSpace, inferInstance⟩
  exact IsPseudocompact.of_continuous_surjective continuous_katetovDoubleMk
    surjective_katetovDoubleMk

instance instIsPseudocompactKatetovDouble : IsPseudocompact KatetovDouble :=
  isPseudocompact_katetovDouble

/-- The `b`-th copy $\mathbb{N} \times \{b\}$ (`b : Bool`) of $\mathbb{N}$ inside
`KatetovDouble`. -/
@[expose] noncomputable def katetovDoubleNatCopy (b : Bool) : Set KatetovDouble :=
  katetovSheet b '' katetovNatCopy

lemma katetovDoubleNatCopy_def (b : Bool) :
    katetovDoubleNatCopy b = katetovSheet b '' katetovNatCopy := rfl

@[simp, grind =]
theorem mem_katetovDoubleNatCopy_iff {b : Bool} {z : KatetovDouble} :
    z ∈ katetovDoubleNatCopy b ↔ ∃ n : ℕ, katetovSheet b (katetovRealEmb n) = z := by
  rw [katetovDoubleNatCopy_def]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨katetovRealEmb n, ⟨n, rfl⟩, rfl⟩

/-- The two copies `katetovDoubleNatCopy false` and `katetovDoubleNatCopy true` are disjoint. -/
theorem disjoint_katetovDoubleNatCopy :
    Disjoint (katetovDoubleNatCopy false) (katetovDoubleNatCopy true) := by
  rw [Set.disjoint_iff]
  intro z ⟨hz0, hz1⟩
  obtain ⟨m, rfl⟩ := mem_katetovDoubleNatCopy_iff.mp hz0
  obtain ⟨n, hn⟩ := mem_katetovDoubleNatCopy_iff.mp hz1
  rw [katetovSheet_def, katetovSheet_def, katetovDoubleMk_eq_iff] at hn
  rcases hn with h | ⟨-, hnot⟩
  · exact Bool.false_ne_true (congrArg Prod.snd h).symm
  · exact hnot ⟨n, rfl⟩

/-- Each copy `katetovDoubleNatCopy b` (`b : Bool`) is a closed copy of $\mathbb{N}$ in
`KatetovDouble`. -/
theorem isClosedCopyOfNat_katetovDoubleNatCopy (b : Bool) :
    IsClosedCopyOfNat (katetovDoubleNatCopy b) := by
  rw [katetovDoubleNatCopy_def, isClosedCopyOfNat_iff]
  obtain ⟨hcl, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp isClosedCopyOfNat_katetovNatCopy
  have hce := isClosedEmbedding_katetovSheet b
  exact ⟨hce.isClosedMap _ hcl, ⟨(hce.isEmbedding.homeomorphImage katetovNatCopy).symm.trans e⟩⟩

/-- Each copy `katetovDoubleNatCopy b` (`b : Bool`) is $C^*$-embedded in `KatetovDouble`. -/
theorem isCStarEmbedded_katetovDoubleNatCopy (b : Bool) :
    IsCStarEmbedded (katetovDoubleNatCopy b) := by
  rw [katetovDoubleNatCopy_def, isCStarEmbedded_iff]
  intro f
  let e : katetovNatCopy ≃ₜ katetovSheet b '' katetovNatCopy :=
    (isClosedEmbedding_katetovSheet b).isEmbedding.homeomorphImage katetovNatCopy
  obtain ⟨g, hg⟩ := isCStarEmbedded_iff.mp isCStarEmbedded_katetovNatCopy
    (f.compContinuous ⟨e, e.continuous⟩)
  refine ⟨g.compContinuous ⟨katetovDoubleFst, continuous_katetovDoubleFst⟩, DFunLike.ext _ _ ?_⟩
  rintro ⟨_, y, hy, rfl⟩
  change g (katetovDoubleFst (katetovSheet b y)) = f ⟨katetovSheet b y, y, hy, rfl⟩
  rw [katetovDoubleFst_sheet]
  exact DFunLike.congr_fun hg ⟨y, hy⟩

/-- The union `katetovDoubleNatCopy false ∪ katetovDoubleNatCopy true` is a closed copy of
$\mathbb{N}$ in `KatetovDouble`. -/
theorem isClosedCopyOfNat_union_katetovDoubleNatCopy :
    IsClosedCopyOfNat (katetovDoubleNatCopy false ∪ katetovDoubleNatCopy true) := by
  obtain ⟨hcl0, hdisc0, hcnt0, hinf0⟩ :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp
      (isClosedCopyOfNat_katetovDoubleNatCopy false)
  obtain ⟨hcl1, hdisc1, hcnt1, -⟩ :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp
      (isClosedCopyOfNat_katetovDoubleNatCopy true)
  have : DiscreteTopology (katetovDoubleNatCopy false) := hdisc0
  have : DiscreteTopology (katetovDoubleNatCopy true) := hdisc1
  rw [isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite]
  exact ⟨hcl0.union hcl1,
    discreteTopology_union_of_isClosed_disjoint hcl0 hcl1 disjoint_katetovDoubleNatCopy,
    hcnt0.union hcnt1, hinf0.mono Set.subset_union_left⟩

/-- The union `katetovDoubleNatCopy false ∪ katetovDoubleNatCopy true` is not $C^*$-embedded in
`KatetovDouble`. -/
theorem not_isCStarEmbedded_union_katetovDoubleNatCopy :
    ¬ IsCStarEmbedded (katetovDoubleNatCopy false ∪ katetovDoubleNatCopy true) := by
  classical
  intro hCs
  let U_nat := katetovDoubleNatCopy false ∪ katetovDoubleNatCopy true
  have hdisc : DiscreteTopology U_nat :=
    (isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp
      isClosedCopyOfNat_union_katetovDoubleNatCopy).2.1
  let f : C(U_nat, unitInterval) :=
    ⟨fun z ↦ if z.1 ∈ katetovDoubleNatCopy false then 0 else 1, continuous_of_discreteTopology⟩
  obtain ⟨G, hG⟩ := isCStarEmbedded_iff_unitInterval.mp hCs f
  let F₀ : KatetovSpace → ℝ := fun y ↦ (G (katetovSheet false y) : ℝ)
  let F₁ : KatetovSpace → ℝ := fun y ↦ (G (katetovSheet true y) : ℝ)
  have hF₀_cont : Continuous F₀ :=
    continuous_subtype_val.comp (G.continuous.comp (continuous_katetovSheet false))
  have hF₁_cont : Continuous F₁ :=
    continuous_subtype_val.comp (G.continuous.comp (continuous_katetovSheet true))
  let g₀ : ℝ → ℝ := F₀ ∘ katetovRealEmb
  let g₁ : ℝ → ℝ := F₁ ∘ katetovRealEmb
  have hg_nat : ∀ n : ℕ, g₀ n = 0 ∧ g₁ n = 1 := fun n ↦ by
    have hm0 : katetovSheet false (katetovRealEmb n) ∈ katetovDoubleNatCopy false :=
      mem_katetovDoubleNatCopy_iff.mpr ⟨n, rfl⟩
    have hm1 : katetovSheet true (katetovRealEmb n) ∈ katetovDoubleNatCopy true :=
      mem_katetovDoubleNatCopy_iff.mpr ⟨n, rfl⟩
    have hnot0 : katetovSheet true (katetovRealEmb n) ∉ katetovDoubleNatCopy false :=
      fun h0 ↦ Set.disjoint_left.mp disjoint_katetovDoubleNatCopy h0 hm1
    have hf0 : f ⟨katetovSheet false (katetovRealEmb n), Or.inl hm0⟩ = 0 := by
      change (if katetovSheet false (katetovRealEmb n) ∈ katetovDoubleNatCopy false then
        (0 : unitInterval) else 1) = 0
      simp only [hm0, ↓reduceIte]
    have hf1 : f ⟨katetovSheet true (katetovRealEmb n), Or.inr hm1⟩ = 1 := by
      change (if katetovSheet true (katetovRealEmb n) ∈ katetovDoubleNatCopy false then
        (0 : unitInterval) else 1) = 1
      simp only [hnot0, ↓reduceIte]
    exact ⟨congrArg Subtype.val ((hG ⟨_, Or.inl hm0⟩).trans hf0),
      congrArg Subtype.val ((hG ⟨_, Or.inr hm1⟩).trans hf1)⟩
  have hex_x : ∀ n : ℕ, ∃ r : ℝ,
      (n : ℝ) < r ∧ r < (n : ℝ) + 1 ∧ g₀ r < 1 / 3 ∧ 2 / 3 < g₁ r := fun n ↦ by
    have hnV : (n : ℝ) ∈ ({r : ℝ | g₀ r < 1 / 3 ∧ 2 / 3 < g₁ r} : Set ℝ) :=
      ⟨by rw [(hg_nat n).1]; norm_num, by rw [(hg_nat n).2]; norm_num⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_lt (hF₀_cont.comp continuous_katetovRealEmb) continuous_const).inter
        (isOpen_lt continuous_const (hF₁_cont.comp continuous_katetovRealEmb))) n hnV
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨h_lo, h_hi⟩ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε))
    exact ⟨(n : ℝ) + δ, by linarith, by linarith, h_lo, h_hi⟩
  choose x hx_gt hx_lt hx_g0 hx_g1 using hex_x
  have hx_abs : ∀ n : ℕ, (n : ℝ) < |x n| := fun n ↦ (hx_gt n).trans_le (le_abs_self _)
  have hx_not_nat : ∀ n : ℕ, x n ∉ Set.range ((↑) : ℕ → ℝ) := fun n ⟨m, hm⟩ ↦ by
    have h1 : n < m := by exact_mod_cast (hm ▸ hx_gt n : (n : ℝ) < (m : ℝ))
    have h2 : m < n + 1 := by exact_mod_cast (hm ▸ hx_lt n : (m : ℝ) < (n : ℝ) + 1)
    omega
  let S : Set ℝ := Set.range x
  have hS_closed : IsClosed S := isClosed_range_of_lt_abs hx_abs
  have hS_not_comp : ¬ IsCompact S := fun hcomp ↦ by
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hcomp.isBounded
    let k : ℕ := ⌈max M 0⌉₊ + 1
    have hle : |x k| ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ⟨k, rfl⟩
    have hk_lt : (k : ℝ) < M := (hx_abs k).trans_le hle
    push_cast [k] at hk_lt
    linarith [le_max_left M 0, Nat.le_ceil (max M 0)]
  have hnot_sub : ¬ closure (stoneCechUnit '' S) ⊆ Set.range (stoneCechUnit (α := ℝ)) := by
    intro hsub
    have hpre : stoneCechUnit ⁻¹' closure (stoneCechUnit '' S) = S :=
      (isEmbedding_stoneCechUnit.isInducing.closure_eq_preimage_closure_image S).symm.trans
        hS_closed.closure_eq
    have himg : stoneCechUnit '' S = closure (stoneCechUnit '' S) := by
      nth_rw 1 [← hpre]; exact Set.image_preimage_eq_iff.mpr hsub
    exact hS_not_comp (isEmbedding_stoneCechUnit.isCompact_iff.mpr
      (himg ▸ isClosed_closure.isCompact))
  obtain ⟨p, hp_cl, hp_not_range⟩ := Set.not_subset.mp hnot_sub
  have hdisj_cl := disjoint_closure_stoneCechUnit_image_of_disjoint hS_closed
    Nat.isClosedEmbedding_coe_real.isClosed_range
    (Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hnat ↦ hx_not_nat n (hn ▸ hnat))
  let q : KatetovSpace := ⟨p, fun hrem ↦ Set.disjoint_left.mp hdisj_cl hp_cl hrem.1⟩
  have hsheet_eq : katetovSheet false q = katetovSheet true q :=
    katetovDoubleMk_eq_iff.mpr (Or.inr ⟨rfl, fun hqr ↦
      hp_not_range (mem_range_katetovRealEmb_iff.mp hqr)⟩)
  have hq_cl : q ∈ closure (katetovRealEmb '' S) := by
    rw [mem_closure_iff]
    intro U hUo hqU
    obtain ⟨W, hWo, rfl⟩ := KatetovSpace.isEmbedding_val.isInducing.isOpen_iff.mp hUo
    obtain ⟨_, ⟨hrW, ⟨r, hrS, rfl⟩⟩⟩ := mem_closure_iff.mp hp_cl W hWo hqU
    exact ⟨katetovRealEmb r, hrW, ⟨r, hrS, rfl⟩⟩
  have hF₀_le : F₀ q ≤ 1 / 3 := closure_minimal
    (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact (hx_g0 n).le)
    (isClosed_le hF₀_cont continuous_const) hq_cl
  have hF₁_ge : 2 / 3 ≤ F₁ q := closure_minimal
    (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact (hx_g1 n).le)
    (isClosed_le continuous_const hF₁_cont) hq_cl
  have hF_eq : F₀ q = F₁ q := congrArg (fun z ↦ (G z : ℝ)) hsheet_eq
  linarith

/-- There exists a pseudocompact Tychonoff space containing two closed $C^*$-embedded copies of
$\mathbb{N}$ whose union is a closed copy of $\mathbb{N}$ that is not $C^*$-embedded. -/
theorem exists_t35Space_isPseudocompact_closedCopyOfNat_cStar_not_union_cStar :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ IsPseudocompact X ∧
      ∃ N₁ N₂ : Set X,
        IsClosedCopyOfNat N₁ ∧ IsClosedCopyOfNat N₂ ∧ IsClosedCopyOfNat (N₁ ∪ N₂) ∧
        IsCStarEmbedded N₁ ∧ IsCStarEmbedded N₂ ∧ ¬ IsCStarEmbedded (N₁ ∪ N₂) :=
  ⟨KatetovDouble, inferInstance, inferInstance, isPseudocompact_katetovDouble,
    katetovDoubleNatCopy false, katetovDoubleNatCopy true,
    isClosedCopyOfNat_katetovDoubleNatCopy false, isClosedCopyOfNat_katetovDoubleNatCopy true,
    isClosedCopyOfNat_union_katetovDoubleNatCopy,
    isCStarEmbedded_katetovDoubleNatCopy false, isCStarEmbedded_katetovDoubleNatCopy true,
    not_isCStarEmbedded_union_katetovDoubleNatCopy⟩

end KatetovDouble

end Papers.arxiv_2211_16545
