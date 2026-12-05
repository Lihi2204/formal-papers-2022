module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Illanes, Benjamin Vejnar, "The
   hyperspace of non-blockers of singletons, all the possible examples", arXiv:2212.07077,
   https://arxiv.org/abs/2212.07077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Metrizable.HilbertCube
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Topology.GDelta.Basic
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Non-Blockers of Singletons, Hilbert Cube Zero-Slice Decompositions, and Cube Boxes

This module sets up the foundational definitions and topological building blocks used in the
construction of continua realizing arbitrary separable completely metrizable spaces as
hyperspaces of non-blockers of singletons:

1. **Non-blockers of singletons**: `DoesNotBlock`, `nonBlockerSet`, the equivalence between
   `TopologicalSpace.IsContinuum` and nonempty closed connected subsets on compact Hausdorff
   spaces, the empty-interior necessity theorem (`interior_eq_empty_of_mem_nonBlockerSet`), the
   connecting-subcontinuum sufficiency criterion
   (`mem_nonBlockerSet_of_forall_isContinuum_connecting`), and positive/negative domain witnesses on
   `unitInterval`.
2. **Hilbert cube zero-slice embedding and $G_\delta$ continuum decomposition**: the coordinate
   shift `hilbertCubeShift`, the slice homeomorphism `hilbertCubeQ0Equiv`, zero-slice Urysohn
   embedding `exists_isEmbedding_hilbertCube_zeroSlice`, the continuum pieces `continuumPiece`
   (`isContinuum_continuumPiece`), and `exists_continuumPieces_compl_range` decomposing the
   complement of any completely metrizable subspace of the zero slice into countably many
   continua.
3. **Countable continuum-closure basis on the Hilbert cube**: rational open basic boxes
   `CubeBox`, countability and encodability (`instCountableCubeBox`, `instEncodableCubeBox`,
   `cubeBoxEncode`), explicit box closures (`CubeBox.closure_toSet`), continuum closures
   (`CubeBox.isContinuum_closure_toSet`), neighborhood approximation
   (`exists_cubeBox_closure_subset_of_mem_open`), and disjoint-closure separation
   (`exists_cubeBox_pair_disjoint_closure`, `exists_cubeBox_pair_disjoint_closure_avoiding`).

## Main declarations

- `DoesNotBlock`, `nonBlockerSet`, `isContinuum_iff_nonempty_isClosed_isConnected`,
  `interior_eq_empty_of_mem_nonBlockerSet`, `mem_nonBlockerSet_of_forall_isContinuum_connecting`,
  `singleton_zero_mem_nonBlockerSet_unitInterval`,
  `singleton_half_notMem_nonBlockerSet_unitInterval`.
- `hilbertCubeShift`, `hilbertCubeQ0Equiv`, `isEmbedding_hilbertCubeShift`,
  `range_hilbertCubeShift`, `exists_isEmbedding_hilbertCube_zeroSlice`, `continuumPiece`,
  `isContinuum_continuumPiece`, `exists_continuumPieces_compl_range`.
- `CubeBox`, `CubeBox.toSet`, `instCountableCubeBox`, `instEncodableCubeBox`, `cubeBoxEncode`,
  `CubeBox.isOpen_toSet`, `CubeBox.nonempty_toSet`, `CubeBox.closure_toSet`,
  `CubeBox.isContinuum_closure_toSet`, `exists_cubeBox_closure_subset_of_mem_open`,
  `exists_cubeBox_pair_disjoint_closure`, `exists_cubeBox_pair_disjoint_closure_avoiding`.

## Source correspondence

- Specification file: `main.tex`
- Section 1 (definitions of non-blocking and $NB(F_1(X))$):
  `DoesNotBlock`, `nonBlockerSet`.
- Section 2 (zero-slice Hilbert cube embedding, $G_\delta$ continuum cover $\mathcal{C}$, and
  countable continuum-closure basis $\mathcal{B}$):
  `hilbertCubeShift`, `hilbertCubeQ0Equiv`, `exists_isEmbedding_hilbertCube_zeroSlice`,
  `continuumPiece`, `isContinuum_continuumPiece`, `exists_continuumPieces_compl_range`,
  `CubeBox`, `CubeBox.isContinuum_closure_toSet`, `exists_cubeBox_closure_subset_of_mem_open`.
- Section 3 (connecting-subcontinuum criterion, empty-interior criterion, and basis separation):
  `interior_eq_empty_of_mem_nonBlockerSet`, `mem_nonBlockerSet_of_forall_isContinuum_connecting`,
  `exists_cubeBox_pair_disjoint_closure`, `exists_cubeBox_pair_disjoint_closure_avoiding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07077

open Set Topology TopologicalSpace

section NonBlockers

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty compact subset `B` of `X` *does not block* a point `p ∉ B` if the union of all
continua `K ⊆ (B : Set X)ᶜ` containing `p` is dense in `X`. -/
@[expose]
def DoesNotBlock (B : NonemptyCompacts X) (p : X) : Prop :=
  p ∉ (B : Set X) ∧
    Dense (⋃ (K : Set X) (_ : IsContinuum K) (_ : p ∈ K) (_ : K ⊆ (B : Set X)ᶜ), K)

/-- Definitional unfolding of `DoesNotBlock`. -/
lemma doesNotBlock_def (B : NonemptyCompacts X) (p : X) :
    DoesNotBlock B p =
      (p ∉ (B : Set X) ∧
        Dense (⋃ (K : Set X) (_ : IsContinuum K) (_ : p ∈ K) (_ : K ⊆ (B : Set X)ᶜ), K)) :=
  rfl

/-- Characterization of `DoesNotBlock` by membership avoidance and density of continuum union. -/
@[simp, grind =]
lemma doesNotBlock_iff {B : NonemptyCompacts X} {p : X} :
    DoesNotBlock B p ↔
      p ∉ (B : Set X) ∧
        Dense (⋃ (K : Set X) (_ : IsContinuum K) (_ : p ∈ K) (_ : K ⊆ (B : Set X)ᶜ), K) :=
  Iff.rfl

/-- If `B` does not block `p`, then `p ∉ (B : Set X)`. -/
lemma DoesNotBlock.notMem {B : NonemptyCompacts X} {p : X} (h : DoesNotBlock B p) :
    p ∉ (B : Set X) :=
  h.1

/-- If `B` does not block `p`, then the union of all continua in `(B : Set X)ᶜ` containing `p` is
dense in `X`. -/
lemma DoesNotBlock.dense {B : NonemptyCompacts X} {p : X} (h : DoesNotBlock B p) :
    Dense (⋃ (K : Set X) (_ : IsContinuum K) (_ : p ∈ K) (_ : K ⊆ (B : Set X)ᶜ), K) :=
  h.2

variable (X) in
/-- The hyperspace `nonBlockerSet X` of all proper nonempty compact subsets `B` of `X` that do
not block any point `p ∈ X \ B`. -/
@[expose]
def nonBlockerSet : Set (NonemptyCompacts X) :=
  {B : NonemptyCompacts X |
    (B : Set X) ≠ univ ∧ ∀ p : X, p ∉ (B : Set X) → DoesNotBlock B p}

/-- Definitional unfolding of `nonBlockerSet`. -/
lemma nonBlockerSet_def :
    nonBlockerSet X =
      {B : NonemptyCompacts X |
        (B : Set X) ≠ univ ∧ ∀ p : X, p ∉ (B : Set X) → DoesNotBlock B p} :=
  rfl

/-- Membership characterization for `nonBlockerSet`. -/
@[simp, grind =]
lemma mem_nonBlockerSet_iff {B : NonemptyCompacts X} :
    B ∈ nonBlockerSet X ↔
      (B : Set X) ≠ univ ∧ ∀ p : X, p ∉ (B : Set X) → DoesNotBlock B p :=
  Iff.rfl

/-- In a compact Hausdorff space `X`, a subset `K` is a continuum (`TopologicalSpace.IsContinuum`)
if and only if `K` is nonempty, closed, and connected. -/
theorem isContinuum_iff_nonempty_isClosed_isConnected [CompactSpace X] [T2Space X]
    {K : Set X} :
    IsContinuum K ↔ K.Nonempty ∧ IsClosed K ∧ IsConnected K :=
  ⟨fun h ↦ ⟨h.nonempty, h.isClosed, h.isConnected⟩,
    fun ⟨hne, hcl, hconn⟩ ↦ ⟨hne, hcl.isCompact, hconn⟩⟩

/-- Every element of `nonBlockerSet X` has empty interior in `X`. -/
theorem interior_eq_empty_of_mem_nonBlockerSet {B : NonemptyCompacts X}
    (hB : B ∈ nonBlockerSet X) : interior (B : Set X) = ∅ := by
  rw [mem_nonBlockerSet_iff] at hB
  obtain ⟨p, hp⟩ : ∃ p : X, p ∉ (B : Set X) := by
    by_contra h
    exact hB.1 (eq_univ_iff_forall.mpr fun x ↦ by_contra fun hx ↦ h ⟨x, hx⟩)
  have hsub :
      (⋃ (K : Set X) (_ : IsContinuum K) (_ : p ∈ K) (_ : K ⊆ (B : Set X)ᶜ), K) ⊆
        (B : Set X)ᶜ := by
    simp only [iUnion_subset_iff]
    exact fun _ _ _ hK ↦ hK
  have hdense : Dense ((B : Set X)ᶜ) := (hB.2 p hp).dense.mono hsub
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨y, hyint, hyc⟩ :=
    hdense.inter_open_nonempty (interior (B : Set X)) isOpen_interior ⟨x, hx⟩
  exact hyc (interior_subset hyint)

/-- A proper nonempty compact subset `B` with empty interior belongs to `nonBlockerSet X` whenever
every point of `(B : Set X)ᶜ` can be joined to a fixed point `z₀ : X` by a continuum inside
`(B : Set X)ᶜ`. -/
theorem mem_nonBlockerSet_of_forall_isContinuum_connecting {B : NonemptyCompacts X}
    (hB_ne : (B : Set X) ≠ univ) (hB_int : interior (B : Set X) = ∅) (z₀ : X)
    (hconn : ∀ w : X, w ∉ (B : Set X) →
      ∃ K : Set X, IsContinuum K ∧ z₀ ∈ K ∧ w ∈ K ∧ K ⊆ (B : Set X)ᶜ) :
    B ∈ nonBlockerSet X := by
  refine mem_nonBlockerSet_iff.mpr ⟨hB_ne, fun p hp ↦ ?_⟩
  refine doesNotBlock_iff.mpr ⟨hp, ?_⟩
  obtain ⟨Kp, hKp, hz₀p, hpp, hKp_sub⟩ := hconn p hp
  have hdense_compl : Dense ((B : Set X)ᶜ) := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_contra hinter
    have hUsub : U ⊆ (B : Set X) := fun y hy ↦ by_contra fun hyc ↦ hinter ⟨y, hy, hyc⟩
    have hUint : U ⊆ interior (B : Set X) := interior_maximal hUsub hUo
    rw [hB_int] at hUint
    obtain ⟨y, hy⟩ := hUne
    exact hUint hy
  refine hdense_compl.mono fun w hw ↦ ?_
  obtain ⟨Kw, hKw, hz₀w, hww, hKw_sub⟩ := hconn w hw
  have hK : IsContinuum (Kp ∪ Kw) :=
    ⟨⟨p, Or.inl hpp⟩, hKp.isCompact.union hKw.isCompact,
      hKp.isConnected.union ⟨z₀, hz₀p, hz₀w⟩ hKw.isConnected⟩
  simp only [mem_iUnion, exists_prop]
  exact ⟨Kp ∪ Kw, hK, Or.inl hpp, union_subset hKp_sub hKw_sub, Or.inr hww⟩

/-- Positive domain witness: `{0}` belongs to `nonBlockerSet unitInterval`. -/
theorem singleton_zero_mem_nonBlockerSet_unitInterval :
    ({0} : NonemptyCompacts unitInterval) ∈ nonBlockerSet unitInterval := by
  have hne : (({0} : NonemptyCompacts unitInterval) : Set unitInterval) ≠ univ := by
    intro h
    have h1 : (1 : unitInterval) ∈ ({0} : NonemptyCompacts unitInterval) := by
      change (1 : unitInterval) ∈ (({0} : NonemptyCompacts unitInterval) : Set unitInterval)
      rw [h]
      exact mem_univ 1
    exact one_ne_zero (congrArg Subtype.val (NonemptyCompacts.mem_singleton 1 0 |>.mp h1))
  have hint : interior (({0} : NonemptyCompacts unitInterval) : Set unitInterval) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hx0 : x = 0 := interior_subset hx
    subst hx0
    set y : unitInterval := ⟨min (r / 2) (1 / 2),
      le_min (by positivity) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    have hy_ball : y ∈ Metric.ball (0 : unitInterval) r := by
      simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg y.2.1]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hy0 : y = 0 := interior_subset (hball hy_ball)
    have hy_pos : (0 : ℝ) < y := lt_min (half_pos hr) (by norm_num)
    exact hy_pos.ne' (congrArg Subtype.val hy0)
  refine mem_nonBlockerSet_of_forall_isContinuum_connecting hne hint (1 : unitInterval)
    fun w hw ↦ ?_
  have hw_pos : 0 < w := lt_of_le_of_ne unitInterval.nonneg' fun h0 ↦ hw h0.symm
  refine ⟨Icc w 1, ⟨⟨1, unitInterval.le_one', le_rfl⟩, isClosed_Icc.isCompact,
    isConnected_Icc unitInterval.le_one'⟩, ⟨unitInterval.le_one', le_rfl⟩,
    ⟨le_rfl, unitInterval.le_one'⟩, fun u hu h0 ↦ ?_⟩
  have hle : w ≤ 0 := h0 ▸ hu.1
  exact not_lt_of_ge hle hw_pos

/-- Negative domain witness: `{1 / 2}` does not belong to `nonBlockerSet unitInterval`. -/
theorem singleton_half_notMem_nonBlockerSet_unitInterval :
    ({⟨1 / 2, by norm_num, by norm_num⟩} : NonemptyCompacts unitInterval) ∉
      nonBlockerSet unitInterval := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  intro hmem
  have h0ne : (0 : unitInterval) ∉ (({half} : NonemptyCompacts unitInterval) : Set unitInterval) :=
    fun h ↦ by
      have h0 : (0 : ℝ) = (1 / 2 : ℝ) := congrArg Subtype.val h
      norm_num at h0
  have hd : Dense (⋃ (K : Set unitInterval) (_ : IsContinuum K) (_ : (0 : unitInterval) ∈ K)
      (_ : K ⊆ (({half} : NonemptyCompacts unitInterval) : Set unitInterval)ᶜ), K) :=
    ((mem_nonBlockerSet_iff.mp hmem).2 0 h0ne).dense
  have hsub : (⋃ (K : Set unitInterval) (_ : IsContinuum K) (_ : (0 : unitInterval) ∈ K)
      (_ : K ⊆ (({half} : NonemptyCompacts unitInterval) : Set unitInterval)ᶜ), K) ⊆
        Iio half := by
    simp only [iUnion_subset_iff]
    intro K hK h0K hKsub x hxK
    by_contra hx_not
    have hx_le : half ≤ x := not_lt.mp hx_not
    have hx_ne : x ≠ half := fun h ↦ hKsub hxK (NonemptyCompacts.mem_singleton x half |>.mpr h)
    have hx_gt : half < x := lt_of_le_of_ne hx_le hx_ne.symm
    have h0_lt : (0 : unitInterval) < half := by
      change (0 : ℝ) < 1 / 2
      norm_num
    have hcov : K ⊆ Iio half ∪ Ioi half := fun y hyK ↦
      lt_or_gt_of_ne (a := y) (b := half) fun h ↦
        hKsub hyK (NonemptyCompacts.mem_singleton y half |>.mpr h)
    obtain ⟨z, -, hzl, hzr⟩ := hK.isPreconnected (Iio half) (Ioi half) isOpen_Iio isOpen_Ioi hcov
      ⟨0, h0K, h0_lt⟩ ⟨x, hxK, hx_gt⟩
    exact lt_asymm hzl hzr
  have hd_iio : Dense (Iio half) := hd.mono hsub
  have h1_gt : half < (1 : unitInterval) := by
    change (1 / 2 : ℝ) < 1
    norm_num
  obtain ⟨y, hy1, hy2⟩ := hd_iio.inter_open_nonempty (Ioi half) isOpen_Ioi ⟨1, h1_gt⟩
  exact lt_asymm hy1 hy2

end NonBlockers

section ZeroSliceDecomposition

/-- Prepend `0` at index `0` and shift all coordinates of `x : HilbertCube` by one. -/
@[expose]
def hilbertCubeShift (x : HilbertCube) : HilbertCube :=
  fun n ↦ match n with
  | 0 => 0
  | k + 1 => x k

/-- Definitional unfolding of `hilbertCubeShift`. -/
lemma hilbertCubeShift_def (x : HilbertCube) :
    hilbertCubeShift x = fun n ↦ match n with | 0 => 0 | k + 1 => x k :=
  rfl

/-- The `0`-th coordinate of `hilbertCubeShift x` is `0`. -/
@[simp, grind =]
lemma hilbertCubeShift_zero (x : HilbertCube) : hilbertCubeShift x 0 = 0 :=
  rfl

/-- Shifting coordinates advances index `n` to `n + 1`. -/
@[simp, grind =]
lemma hilbertCubeShift_succ (x : HilbertCube) (n : ℕ) :
    hilbertCubeShift x (n + 1) = x n :=
  rfl

/-- `hilbertCubeShift` is continuous on `HilbertCube`. -/
theorem continuous_hilbertCubeShift : Continuous hilbertCubeShift :=
  continuous_pi fun n ↦ match n with
  | 0 => continuous_const
  | k + 1 => continuous_apply k

/-- Homeomorphism between `HilbertCube` and its zero slice `{x : HilbertCube | x 0 = 0}`. -/
@[expose]
def hilbertCubeQ0Equiv : HilbertCube ≃ₜ {x : HilbertCube | x 0 = 0} where
  toFun x := ⟨hilbertCubeShift x, hilbertCubeShift_zero x⟩
  invFun y n := y.1 (n + 1)
  left_inv x := by
    funext n
    rfl
  right_inv y := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact y.2.symm
    | succ k => rfl
  continuous_toFun := by exact continuous_hilbertCubeShift.subtype_mk _
  continuous_invFun :=
    by exact continuous_pi fun n ↦ (continuous_apply (n + 1)).comp continuous_subtype_val

/-- Application formula for `hilbertCubeQ0Equiv`. -/
@[simp, grind =]
lemma hilbertCubeQ0Equiv_apply (x : HilbertCube) :
    hilbertCubeQ0Equiv x = ⟨hilbertCubeShift x, hilbertCubeShift_zero x⟩ :=
  rfl

/-- Coercion to `HilbertCube` of `hilbertCubeQ0Equiv x`. -/
lemma coe_hilbertCubeQ0Equiv_apply (x : HilbertCube) :
    (hilbertCubeQ0Equiv x : HilbertCube) = hilbertCubeShift x :=
  rfl

/-- Inverse application formula for `hilbertCubeQ0Equiv`. -/
@[simp, grind =]
lemma hilbertCubeQ0Equiv_symm_apply (y : {x : HilbertCube | x 0 = 0}) :
    hilbertCubeQ0Equiv.symm y = fun n ↦ y.1 (n + 1) :=
  rfl

/-- `hilbertCubeShift` is a topological embedding of `HilbertCube` into itself. -/
theorem isEmbedding_hilbertCubeShift : IsEmbedding hilbertCubeShift :=
  IsEmbedding.subtypeVal.comp hilbertCubeQ0Equiv.isEmbedding

/-- The range of `hilbertCubeShift` is the zero slice `{x : HilbertCube | x 0 = 0}`. -/
theorem range_hilbertCubeShift : range hilbertCubeShift = {x : HilbertCube | x 0 = 0} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact hilbertCubeShift_zero x
  · intro y hy
    refine ⟨fun n ↦ y (n + 1), ?_⟩
    funext n
    cases n with
    | zero => exact hy.symm
    | succ k => rfl

/-- Every separable completely metrizable space `Z` embeds into the zero slice of `HilbertCube`. -/
theorem exists_isEmbedding_hilbertCube_zeroSlice (Z : Type*) [TopologicalSpace Z]
    [IsCompletelyMetrizableSpace Z] [SeparableSpace Z] :
    ∃ e : Z → HilbertCube, IsEmbedding e ∧ ∀ z : Z, e z 0 = 0 := by
  obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube Z
  exact ⟨hilbertCubeShift ∘ j, isEmbedding_hilbertCubeShift.comp hj,
    fun z ↦ hilbertCubeShift_zero (j z)⟩

/-- Given a set `F ⊆ HilbertCube` and `n : ℕ`, `continuumPiece F n` is the union of the cylinder
over the zero-coordinate projection into `F` and the slab `{x | 2⁻¹ ^ (n + 1) ≤ (x 0 : ℝ)}`. -/
@[expose]
def continuumPiece (F : Set HilbertCube) (n : ℕ) : Set HilbertCube :=
  {x | Function.update x 0 0 ∈ F} ∪ {x | (2 : ℝ)⁻¹ ^ (n + 1) ≤ (x 0 : ℝ)}

/-- Definitional unfolding of `continuumPiece`. -/
lemma continuumPiece_def (F : Set HilbertCube) (n : ℕ) :
    continuumPiece F n =
      {x | Function.update x 0 0 ∈ F} ∪ {x | (2 : ℝ)⁻¹ ^ (n + 1) ≤ (x 0 : ℝ)} :=
  rfl

/-- Membership characterization for `continuumPiece`. -/
@[simp, grind =]
lemma mem_continuumPiece_iff {F : Set HilbertCube} {n : ℕ} {x : HilbertCube} :
    x ∈ continuumPiece F n ↔
      Function.update x 0 0 ∈ F ∨ (2 : ℝ)⁻¹ ^ (n + 1) ≤ (x 0 : ℝ) :=
  Iff.rfl

private def cubeLerp (x y : HilbertCube) (t : unitInterval) : HilbertCube :=
  fun i ↦ ⟨(1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ), by
    have h0 : 0 ≤ (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ) := by
      have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
      have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
      have hx0 : 0 ≤ (x i : ℝ) := unitInterval.nonneg (x i)
      have hy0 : 0 ≤ (y i : ℝ) := unitInterval.nonneg (y i)
      positivity
    have h1 : (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ) ≤ 1 := by
      have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
      have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
      have hx1 : (x i : ℝ) ≤ 1 := unitInterval.le_one (x i)
      have hy1 : (y i : ℝ) ≤ 1 := unitInterval.le_one (y i)
      calc (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ)
          ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by gcongr
        _ = 1 := by ring
    exact ⟨h0, h1⟩⟩

private lemma continuous_cubeLerp (x y : HilbertCube) : Continuous (cubeLerp x y) :=
  continuous_pi fun _ ↦ Continuous.subtype_mk (by fun_prop) _

private lemma cubeLerp_zero (x y : HilbertCube) : cubeLerp x y 0 = x := by
  ext i
  simp [cubeLerp]

private lemma cubeLerp_one (x y : HilbertCube) : cubeLerp x y 1 = y := by
  ext i
  simp [cubeLerp]

/-- For every closed set `F ⊆ HilbertCube` and every `n : ℕ`, `continuumPiece F n` is a
continuum in `HilbertCube` (including when `F = ∅` or `F = {x | x 0 = 0}`). -/
theorem isContinuum_continuumPiece {F : Set HilbertCube} (hF : IsClosed F) (n : ℕ) :
    IsContinuum (continuumPiece F n) := by
  have hpow_le : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h1_mem : hilbertCubeOne ∈ continuumPiece F n := by
    rw [mem_continuumPiece_iff]
    exact Or.inr <| by simpa [coe_hilbertCubeOne_apply] using hpow_le
  have hclosed_A : IsClosed {x : HilbertCube | Function.update x 0 0 ∈ F} :=
    hF.preimage (continuous_id.update 0 continuous_const)
  have hclosed_B : IsClosed {x : HilbertCube | (2 : ℝ)⁻¹ ^ (n + 1) ≤ (x 0 : ℝ)} :=
    isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply 0))
  have hcompact : IsCompact (continuumPiece F n) := (hclosed_A.union hclosed_B).isCompact
  have hpre : IsPreconnected (continuumPiece F n) := by
    refine isPreconnected_of_forall hilbertCubeOne fun y hy ↦ ?_
    rw [mem_continuumPiece_iff] at hy
    rcases hy with hyA | hyB
    · let seg : Set HilbertCube := (fun t : unitInterval ↦ Function.update y 0 t) '' univ
      let ray : Set HilbertCube := cubeLerp hilbertCubeOne (Function.update y 0 1) '' univ
      refine ⟨seg ∪ ray, union_subset ?_ ?_,
        Or.inr ⟨0, mem_univ 0, cubeLerp_zero _ _⟩,
        Or.inl ⟨y 0, mem_univ (y 0), Function.update_eq_self 0 y⟩, ?_⟩
      · rintro _ ⟨t, -, rfl⟩
        rw [mem_continuumPiece_iff]
        exact Or.inl <| by simpa [Function.update_idem] using hyA
      · rintro _ ⟨t, -, rfl⟩
        rw [mem_continuumPiece_iff]
        right
        change (2 : ℝ)⁻¹ ^ (n + 1) ≤
          (1 - (t : ℝ)) * (hilbertCubeOne 0 : ℝ) + (t : ℝ) * (Function.update y 0 1 0 : ℝ)
        have hcalc :
            (1 - (t : ℝ)) * (hilbertCubeOne 0 : ℝ) + (t : ℝ) * (Function.update y 0 1 0 : ℝ) = 1 :=
          by simp
        rw [hcalc]
        exact hpow_le
      · have hseg_conn : IsConnected seg :=
          isConnected_univ.image _
            ((continuous_const (y := y)).update 0 continuous_id).continuousOn
        have hray_conn : IsConnected ray :=
          isConnected_univ.image _ (continuous_cubeLerp _ _).continuousOn
        exact hseg_conn.isPreconnected.union (Function.update y 0 1)
          ⟨1, mem_univ 1, rfl⟩ ⟨1, mem_univ 1, cubeLerp_one _ _⟩ hray_conn.isPreconnected
    · refine ⟨cubeLerp hilbertCubeOne y '' univ, ?_,
        ⟨0, mem_univ 0, cubeLerp_zero _ _⟩, ⟨1, mem_univ 1, cubeLerp_one _ _⟩, ?_⟩
      · rintro _ ⟨t, -, rfl⟩
        rw [mem_continuumPiece_iff]
        right
        change (2 : ℝ)⁻¹ ^ (n + 1) ≤
          (1 - (t : ℝ)) * (hilbertCubeOne 0 : ℝ) + (t : ℝ) * (y 0 : ℝ)
        have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
        have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
        calc (2 : ℝ)⁻¹ ^ (n + 1)
            = (1 - (t : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1) + (t : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by ring
          _ ≤ (1 - (t : ℝ)) * (hilbertCubeOne 0 : ℝ) + (t : ℝ) * (y 0 : ℝ) := by
            rw [coe_hilbertCubeOne_apply]
            gcongr
      · exact (isConnected_univ.image _ (continuous_cubeLerp _ _).continuousOn).isPreconnected
  exact ⟨⟨hilbertCubeOne, h1_mem⟩, hcompact, ⟨⟨hilbertCubeOne, h1_mem⟩, hpre⟩⟩

/-- If `Z` is completely metrizable and `e : Z → HilbertCube` is a topological embedding into the
zero slice `{x : HilbertCube | x 0 = 0}`, then `(range e)ᶜ` is a countable union of continua in
`HilbertCube`. -/
theorem exists_continuumPieces_compl_range {Z : Type*} [TopologicalSpace Z]
    [IsCompletelyMetrizableSpace Z] (e : Z → HilbertCube) (he : IsEmbedding e)
    (he0 : ∀ z : Z, e z 0 = 0) :
    ∃ C : ℕ → Set HilbertCube, (∀ n, IsContinuum (C n)) ∧ (⋃ n, C n) = (range e)ᶜ := by
  have hPol : PolishSpace HilbertCube := polishSpace_hilbertCube
  have hcm_range : IsCompletelyMetrizableSpace (range e) :=
    he.toHomeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hgdelta : IsGδ (range e) :=
    TauCeti.isGδ_of_isCompletelyMetrizableSpace isClosed_closure.isGδ
  obtain ⟨U, hUopen, hUeq⟩ := hgdelta.eq_iInter_nat
  let Q0 : Set HilbertCube := {x : HilbertCube | x 0 = 0}
  have hQ0_closed : IsClosed Q0 := isClosed_singleton.preimage (continuous_apply 0)
  let F : ℕ → Set HilbertCube := fun n ↦ (U n)ᶜ ∩ Q0
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ (hUopen n).isClosed_compl.inter hQ0_closed
  refine ⟨fun n ↦ continuumPiece (F n) n,
    fun n ↦ isContinuum_continuumPiece (hF_closed n) n, ?_⟩
  refine Subset.antisymm ?_ ?_
  · refine iUnion_subset fun n x hx ↦ ?_
    rw [mem_continuumPiece_iff] at hx
    rintro ⟨z, rfl⟩
    rcases hx with hupd | hpow
    · have he_upd : Function.update (e z) 0 0 = e z := by
        funext i
        cases i with
        | zero => exact (he0 z).symm
        | succ k => rfl
      rw [he_upd] at hupd
      have hz_U : e z ∈ U n := by
        have hmem : e z ∈ range e := mem_range_self z
        rw [hUeq] at hmem
        exact mem_iInter.mp hmem n
      exact hupd.1 hz_U
    · have h0_eq : (e z 0 : ℝ) = 0 := congrArg Subtype.val (he0 z)
      rw [h0_eq] at hpow
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
      exact not_lt_of_ge hpow hpos
  · intro x hx
    by_cases hx0 : x 0 = 0
    · have hx_not_iInter : x ∉ ⋂ n, U n := hUeq ▸ hx
      rw [mem_iInter, not_forall] at hx_not_iInter
      obtain ⟨n, hn⟩ := hx_not_iInter
      refine mem_iUnion.mpr ⟨n, mem_continuumPiece_iff.mpr (Or.inl ?_)⟩
      have hx_upd : Function.update x 0 0 = x := by
        funext i
        cases i with
        | zero => exact hx0.symm
        | succ k => rfl
      rw [hx_upd]
      exact ⟨hn, hx0⟩
    · have hx0_pos : 0 < (x 0 : ℝ) :=
        lt_of_le_of_ne (unitInterval.nonneg _) fun h ↦
          hx0 (Subtype.ext h.symm)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hn1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (x 0 : ℝ) := by
        have hstep : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)
        exact hstep.trans hn.le
      exact mem_iUnion.mpr ⟨n, mem_continuumPiece_iff.mpr (Or.inr hn1)⟩

end ZeroSliceDecomposition

section CubeBoxBasis

/-- A rational open basic box in `HilbertCube` constrained on the first `bound` coordinates and
meeting `[0, 1]` nontrivially on each constrained coordinate. -/
structure CubeBox where
  /-- Number of constrained initial coordinates. -/
  bound : ℕ
  /-- Rational lower endpoints on the first `bound` coordinates. -/
  lower : Fin bound → ℚ
  /-- Rational upper endpoints on the first `bound` coordinates. -/
  upper : Fin bound → ℚ
  /-- Strict ordering between the lower and upper rational endpoints. -/
  lower_lt_upper : ∀ i : Fin bound, lower i < upper i
  /-- Nonempty intersection condition for the open box with `HilbertCube`. -/
  nonempty_box : ∀ i : Fin bound, max (0 : ℝ) (lower i) < min (1 : ℝ) (upper i)

private lemma cubeBox_toSigma_injective :
    Function.Injective
      (fun b : CubeBox ↦ (⟨b.bound, (b.lower, b.upper)⟩ : Σ n : ℕ, (Fin n → ℚ) × (Fin n → ℚ))) := by
  rintro ⟨n₁, l₁, u₁, hl₁, hn₁⟩ ⟨n₂, l₂, u₂, hl₂, hn₂⟩ h
  cases h
  rfl

/-- `CubeBox` is countable. -/
instance instCountableCubeBox : Countable CubeBox :=
  cubeBox_toSigma_injective.countable

/-- Choice-based `Encodable` instance on `CubeBox`. -/
noncomputable instance instEncodableCubeBox : Encodable CubeBox :=
  Encodable.ofCountable CubeBox

/-- Explicit injective encoding `CubeBox ↪ ℕ`. -/
@[expose]
noncomputable def cubeBoxEncode : CubeBox ↪ ℕ where
  toFun := Encodable.encode
  inj' := by exact Encodable.encode_injective

/-- Definitional unfolding of `cubeBoxEncode`. -/
lemma cubeBoxEncode_def : cubeBoxEncode = ⟨Encodable.encode, Encodable.encode_injective⟩ :=
  rfl

/-- Application formula for `cubeBoxEncode`. -/
@[simp, grind =]
lemma cubeBoxEncode_apply (b : CubeBox) : cubeBoxEncode b = Encodable.encode b :=
  rfl

namespace CubeBox

/-- The open subset of `HilbertCube` cut out by a `CubeBox`. -/
@[expose]
def toSet (b : CubeBox) : Set HilbertCube :=
  {x : HilbertCube | ∀ i : Fin b.bound, (b.lower i : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < (b.upper i : ℝ)}

/-- Definitional unfolding of `CubeBox.toSet`. -/
lemma toSet_def (b : CubeBox) :
    b.toSet =
      {x : HilbertCube |
        ∀ i : Fin b.bound, (b.lower i : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < (b.upper i : ℝ)} :=
  rfl

/-- Membership characterization for `CubeBox.toSet`. -/
@[simp, grind =]
lemma mem_toSet_iff {b : CubeBox} {x : HilbertCube} :
    x ∈ b.toSet ↔
      ∀ i : Fin b.bound, (b.lower i : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < (b.upper i : ℝ) :=
  Iff.rfl

/-- Every `b.toSet` is an open subset of `HilbertCube`. -/
theorem isOpen_toSet (b : CubeBox) : IsOpen b.toSet := by
  have heq : b.toSet = ⋂ i : Fin b.bound,
      (fun x : HilbertCube ↦ (x i : ℝ)) ⁻¹' Ioo (b.lower i : ℝ) (b.upper i : ℝ) := by
    ext x
    simp [mem_toSet_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply (i : ℕ)))

private noncomputable def midpointCoord (b : CubeBox) (i : Fin b.bound) : unitInterval :=
  ⟨(max (0 : ℝ) (b.lower i) + min (1 : ℝ) (b.upper i)) / 2, by
    have hlt := b.nonempty_box i
    have h0 : 0 ≤ (max (0 : ℝ) (b.lower i) + min (1 : ℝ) (b.upper i)) / 2 := by
      linarith [le_max_left (0 : ℝ) (b.lower i)]
    have h1 : (max (0 : ℝ) (b.lower i) + min (1 : ℝ) (b.upper i)) / 2 ≤ 1 := by
      linarith [min_le_left (1 : ℝ) (b.upper i)]
    exact ⟨h0, h1⟩⟩

private lemma lower_lt_midpointCoord (b : CubeBox) (i : Fin b.bound) :
    (b.lower i : ℝ) < (b.midpointCoord i : ℝ) := by
  have hlt := b.nonempty_box i
  change (b.lower i : ℝ) < (max (0 : ℝ) (b.lower i) + min (1 : ℝ) (b.upper i)) / 2
  linarith [le_max_right (0 : ℝ) (b.lower i)]

private lemma midpointCoord_lt_upper (b : CubeBox) (i : Fin b.bound) :
    (b.midpointCoord i : ℝ) < (b.upper i : ℝ) := by
  have hlt := b.nonempty_box i
  change (max (0 : ℝ) (b.lower i) + min (1 : ℝ) (b.upper i)) / 2 < (b.upper i : ℝ)
  linarith [min_le_right (1 : ℝ) (b.upper i)]

private noncomputable def center (b : CubeBox) : HilbertCube :=
  fun n ↦ if h : n < b.bound then b.midpointCoord ⟨n, h⟩ else 0

private lemma center_mem_toSet (b : CubeBox) : b.center ∈ b.toSet := by
  rw [mem_toSet_iff]
  intro i
  have hcenter : b.center i = b.midpointCoord i := by
    simp [center, i.isLt]
  rw [hcenter]
  exact ⟨b.lower_lt_midpointCoord i, b.midpointCoord_lt_upper i⟩

/-- Every `b.toSet` is nonempty. -/
theorem nonempty_toSet (b : CubeBox) : b.toSet.Nonempty :=
  ⟨b.center, b.center_mem_toSet⟩

/-- Explicit closed-box formula for `closure b.toSet` in `HilbertCube`. -/
theorem closure_toSet (b : CubeBox) :
    closure b.toSet =
      {x : HilbertCube |
        ∀ i : Fin b.bound, (b.lower i : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (b.upper i : ℝ)} := by
  let K : Set HilbertCube :=
    {x : HilbertCube |
      ∀ i : Fin b.bound, (b.lower i : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (b.upper i : ℝ)}
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ i : Fin b.bound,
        (fun x : HilbertCube ↦ (x i : ℝ)) ⁻¹' Icc (b.lower i : ℝ) (b.upper i : ℝ) := by
      ext x
      simp [K]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_apply (i : ℕ)))
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (fun x hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩) hK_closed
  · intro x hx
    let tSeq : ℕ → unitInterval := fun k ↦
      ⟨((k : ℝ) + 2)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    let y : ℕ → HilbertCube := fun k ↦ cubeLerp x b.center (tSeq k)
    have hy_mem : ∀ k : ℕ, y k ∈ b.toSet := by
      intro k
      rw [mem_toSet_iff]
      intro i
      have hcenter : b.center i = b.midpointCoord i := by
        simp [center, i.isLt]
      have htk_pos : (0 : ℝ) < (tSeq k : ℝ) := by
        change (0 : ℝ) < ((k : ℝ) + 2)⁻¹
        positivity
      have h1tk : 0 ≤ 1 - (tSeq k : ℝ) := unitInterval.one_sub_nonneg (tSeq k)
      have hlow_c : (b.lower i : ℝ) < (b.center i : ℝ) := by
        rw [hcenter]
        exact b.lower_lt_midpointCoord i
      have hupp_c : (b.center i : ℝ) < (b.upper i : ℝ) := by
        rw [hcenter]
        exact b.midpointCoord_lt_upper i
      have hlow_x : (b.lower i : ℝ) ≤ (x i : ℝ) := (hx i).1
      have hupp_x : (x i : ℝ) ≤ (b.upper i : ℝ) := (hx i).2
      constructor
      · change (b.lower i : ℝ) <
          (1 - (tSeq k : ℝ)) * (x i : ℝ) + (tSeq k : ℝ) * (b.center i : ℝ)
        calc (b.lower i : ℝ)
            = (1 - (tSeq k : ℝ)) * (b.lower i : ℝ) + (tSeq k : ℝ) * (b.lower i : ℝ) := by ring
          _ < (1 - (tSeq k : ℝ)) * (x i : ℝ) + (tSeq k : ℝ) * (b.center i : ℝ) :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hlow_x h1tk)
              (mul_lt_mul_of_pos_left hlow_c htk_pos)
      · change (1 - (tSeq k : ℝ)) * (x i : ℝ) + (tSeq k : ℝ) * (b.center i : ℝ) <
          (b.upper i : ℝ)
        calc (1 - (tSeq k : ℝ)) * (x i : ℝ) + (tSeq k : ℝ) * (b.center i : ℝ)
            < (1 - (tSeq k : ℝ)) * (b.upper i : ℝ) + (tSeq k : ℝ) * (b.upper i : ℝ) :=
              add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hupp_x h1tk)
                (mul_lt_mul_of_pos_left hupp_c htk_pos)
          _ = (b.upper i : ℝ) := by ring
    have hy_tendsto : Filter.Tendsto y Filter.atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro n
      rw [tendsto_subtype_rng]
      have ht_zero : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      have hlim :
          Filter.Tendsto
            (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * (x n : ℝ) + ((k : ℝ) + 2)⁻¹ * (b.center n : ℝ))
            Filter.atTop (𝓝 ((1 - 0) * (x n : ℝ) + 0 * (b.center n : ℝ))) :=
        ((tendsto_const_nhds.sub ht_zero).mul tendsto_const_nhds).add
          (ht_zero.mul tendsto_const_nhds)
      simpa [y, cubeLerp, tSeq] using hlim
    exact mem_closure_of_tendsto hy_tendsto (Filter.Eventually.of_forall hy_mem)

/-- Membership characterization for `closure b.toSet`. -/
lemma mem_closure_toSet_iff {b : CubeBox} {x : HilbertCube} :
    x ∈ closure b.toSet ↔
      ∀ i : Fin b.bound, (b.lower i : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (b.upper i : ℝ) := by
  rw [b.closure_toSet]
  rfl

/-- Every `b.toSet` is connected in `HilbertCube`. -/
theorem isConnected_toSet (b : CubeBox) : IsConnected b.toSet := by
  refine ⟨b.nonempty_toSet, isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
  refine ⟨cubeLerp x y '' univ, ?_,
    ⟨0, mem_univ 0, cubeLerp_zero x y⟩, ⟨1, mem_univ 1, cubeLerp_one x y⟩,
    (isConnected_univ.image _ (continuous_cubeLerp x y).continuousOn).isPreconnected⟩
  rintro _ ⟨t, -, rfl⟩
  rw [mem_toSet_iff] at hx hy ⊢
  intro i
  have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
  have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
  have hmin_lt : (b.lower i : ℝ) < min (x i : ℝ) (y i : ℝ) := lt_min (hx i).1 (hy i).1
  have hmax_lt : max (x i : ℝ) (y i : ℝ) < (b.upper i : ℝ) := max_lt (hx i).2 (hy i).2
  change (b.lower i : ℝ) < (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ) ∧
    (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ) < (b.upper i : ℝ)
  constructor
  · calc (b.lower i : ℝ)
        < min (x i : ℝ) (y i : ℝ) := hmin_lt
      _ = (1 - (t : ℝ)) * min (x i : ℝ) (y i : ℝ) + (t : ℝ) * min (x i : ℝ) (y i : ℝ) := by ring
      _ ≤ (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht1)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
  · calc (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ)
        ≤ (1 - (t : ℝ)) * max (x i : ℝ) (y i : ℝ) + (t : ℝ) * max (x i : ℝ) (y i : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (x i : ℝ) (y i : ℝ) := by ring
      _ < (b.upper i : ℝ) := hmax_lt

/-- The closure of `b.toSet` is a continuum in `HilbertCube`. -/
theorem isContinuum_closure_toSet (b : CubeBox) : IsContinuum (closure b.toSet) :=
  IsContinuum.of_closure b.isConnected_toSet

end CubeBox

private lemma exists_rat_box_of_mem_open_unitInterval {y : unitInterval} {V : Set unitInterval}
    (hV : IsOpen V) (hy : y ∈ V) :
    ∃ l u : ℚ, l < u ∧ max (0 : ℝ) l < min (1 : ℝ) u ∧
      (l : ℝ) < (y : ℝ) ∧ (y : ℝ) < (u : ℝ) ∧
      ∀ z : unitInterval, (l : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (u : ℝ) → z ∈ V := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV y hy
  have hδ : 0 < r / 2 := half_pos hr
  obtain ⟨l, hyl, hly⟩ := exists_rat_btwn (sub_lt_self (y : ℝ) hδ)
  obtain ⟨u, hyu, huy⟩ := exists_rat_btwn (lt_add_of_pos_right (y : ℝ) hδ)
  have hlu : l < u := Rat.cast_lt.mp (hly.trans hyu)
  have hbox : max (0 : ℝ) l < min (1 : ℝ) u := by
    refine max_lt (lt_min zero_lt_one ?_) (lt_min ?_ (Rat.cast_lt.mpr hlu))
    · exact (unitInterval.nonneg y).trans_lt hyu
    · exact hly.trans_le (unitInterval.le_one y)
  refine ⟨l, u, hlu, hbox, hly, hyu, fun z hzl hzu ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Any point `x` in an open set `U ⊆ HilbertCube` belongs to `b.toSet` for some `b : CubeBox`
whose closure `closure b.toSet` is contained in `U`. -/
theorem exists_cubeBox_closure_subset_of_mem_open (x : HilbertCube) {U : Set HilbertCube}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ b : CubeBox, x ∈ b.toSet ∧ closure b.toSet ⊆ U := by
  classical
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU x hxU
  let N : ℕ := I.sup (· + 1)
  have hcoord : ∀ j : Fin N,
      ∃ l uq : ℚ, l < uq ∧ max (0 : ℝ) l < min (1 : ℝ) uq ∧
        (l : ℝ) < (x j : ℝ) ∧ (x j : ℝ) < (uq : ℝ) ∧
        ((j : ℕ) ∈ I → ∀ z : unitInterval, (l : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (uq : ℝ) →
          z ∈ u j) := by
    intro j
    by_cases hj : (j : ℕ) ∈ I
    · obtain ⟨l, uq, hlu, hbox, hlx, hxu, hz⟩ :=
        exists_rat_box_of_mem_open_unitInterval (hu j hj).1 (hu j hj).2
      exact ⟨l, uq, hlu, hbox, hlx, hxu, fun _ ↦ hz⟩
    · refine ⟨-1, 2, by norm_num, by norm_num, ?_, ?_, fun hj' ↦ False.elim (hj hj')⟩
      · have hx0 : 0 ≤ (x j : ℝ) := unitInterval.nonneg _
        norm_num
        linarith
      · have hx1 : (x j : ℝ) ≤ 1 := unitInterval.le_one _
        norm_num
        linarith
  choose l uq hlu hbox hlx hxu hmem using hcoord
  let b : CubeBox :=
    { bound := N
      lower := l
      upper := uq
      lower_lt_upper := hlu
      nonempty_box := hbox }
  refine ⟨b, ?_, fun y hy ↦ hIU fun i hi ↦ ?_⟩
  · rw [CubeBox.mem_toSet_iff]
    intro i
    exact ⟨hlx i, hxu i⟩
  · have hiN : i < N := by
      have hle : i + 1 ≤ I.sup (· + 1) := Finset.le_sup (f := (· + 1)) hi
      exact Nat.lt_of_succ_le hle
    have hyi := (CubeBox.mem_closure_toSet_iff.mp hy) ⟨i, hiN⟩
    exact hmem ⟨i, hiN⟩ hi (y i) hyi.1 hyi.2

/-- Distinct points `s ≠ t` in `HilbertCube` can be separated by `CubeBox` neighborhoods whose
closures are disjoint. -/
theorem exists_cubeBox_pair_disjoint_closure {s t : HilbertCube} (hst : s ≠ t) :
    ∃ U V : CubeBox, s ∈ U.toSet ∧ t ∈ V.toSet ∧ Disjoint (closure U.toSet) (closure V.toSet) := by
  obtain ⟨A, B, hAo, hBo, hsA, htB, hAB⟩ := t2_separation hst
  obtain ⟨U, hsU, hUA⟩ := exists_cubeBox_closure_subset_of_mem_open s hAo hsA
  obtain ⟨V, htV, hVB⟩ := exists_cubeBox_closure_subset_of_mem_open t hBo htB
  exact ⟨U, V, hsU, htV, hAB.mono hUA hVB⟩

/-- Distinct points `w ≠ z` in `HilbertCube` different from a third point `s` can be separated by
`CubeBox` neighborhoods whose closures are disjoint and do not contain `s`. -/
theorem exists_cubeBox_pair_disjoint_closure_avoiding {w z s : HilbertCube}
    (hwz : w ≠ z) (hsw : s ≠ w) (hsz : s ≠ z) :
    ∃ U V : CubeBox,
      w ∈ U.toSet ∧ z ∈ V.toSet ∧ Disjoint (closure U.toSet) (closure V.toSet) ∧
        s ∉ closure U.toSet ∧ s ∉ closure V.toSet := by
  obtain ⟨A, B, hAo, hBo, hwA, hzB, hAB⟩ := t2_separation hwz
  have hs_open : IsOpen ({s}ᶜ : Set HilbertCube) := isClosed_singleton.isOpen_compl
  obtain ⟨U, hwU, hUA⟩ :=
    exists_cubeBox_closure_subset_of_mem_open w (hAo.inter hs_open) ⟨hwA, hsw.symm⟩
  obtain ⟨V, hzV, hVB⟩ :=
    exists_cubeBox_closure_subset_of_mem_open z (hBo.inter hs_open) ⟨hzB, hsz.symm⟩
  refine ⟨U, V, hwU, hzV, ?_, fun hsU ↦ (hUA hsU).2 rfl, fun hsV ↦ (hVB hsV).2 rfl⟩
  exact hAB.mono (hUA.trans inter_subset_left) (hVB.trans inter_subset_left)

end CubeBoxBasis

end Papers.arxiv_2212_07077
