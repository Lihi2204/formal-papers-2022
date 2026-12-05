module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Lie.Weights.Sl2System

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# Weight-Space Projections and `sl₂`-Submodule Lowering for Lemma 2.3

This module collects the Cartan/root/weight-space projection helpers and the `sl₂`-submodule
lowering construction needed for Case 1 and Case 2 of Lemma 2.3 in Ivan
Kaygorodov, Karimbergen Kudaybergenov, and Inomjon Yuldashev, *Local derivations of semisimple
Leibniz algebras* (`arXiv:2202.00305v1`).

In particular, `exists_sl2_lowering_pair` extracts a root-lowering witness `(v_r, w_r, t₀)` with
`t₀ ≠ 0`, `w_r = -⁅e (-α.1), v_r⁆ ≠ 0`, and `-⁅e α.1, w_r⁆ = t₀ • v_r` inside an irreducible
`sl₂(α)`-subquotient of a finite-dimensional `S`-module without assuming unit weight multiplicity.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_00305.rootSubmodule`, `Papers.arxiv_2202_00305.modSubmodule`:
  weight-space submodules used as `DirectSum.Decomposition` families.
* `Papers.arxiv_2202_00305.exists_cartan_add_sum_root`,
  `Papers.arxiv_2202_00305.mem_cartan_of_bracket_regular_eq_zero`: Cartan plus root-vector
  decomposition and Cartan membership via regular elements.
* `Papers.arxiv_2202_00305.homogeneousComponent_rootAct_self`,
  `Papers.arxiv_2202_00305.homogeneousComponent_rootAct_add`,
  `Papers.arxiv_2202_00305.homogeneousComponent_rootAct_eq_zero`: homogeneous weight components
  of `(h_a + ∑ c_γ e_γ) • u`.
* `Papers.arxiv_2202_00305.exists_sl2_lowering_pair`: `sl₂`-submodule lowering witness replacing
  the paper's unproved unit-multiplicity claim in Case 2 of Lemma 2.3.

## Source correspondence

- `959-Kaygorodov_Kudaybergenov_Yuldashev.tex`, lines 336–536
  (Lemma 2.3, ): weight/root projections and `sl₂` lowering pair.
-/

public section

namespace Papers.arxiv_2202_00305

open LieAlgebra LieModule TauCeti

/-! ### Weight-space and root-space decomposition helpers -/

section WeightDecompHelpers

/-- Membership in `LieModule.weightSpace M χ` characterizes Cartan eigenvectors. -/
private theorem mem_weightSpace_iff
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [FiniteDimensional K M] {χ : H → K} {m : M} :
    m ∈ LieModule.weightSpace M χ ↔ ∀ x : H, ⁅(x : S), m⁆ = χ x • m := by
  rw [← TauCeti.genWeightSpace_eq_weightSpace, TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul]

/-- Acting by a root vector `x ∈ rootSpace H α` shifts weight `ψ` to `α + ψ`. -/
theorem lie_root_mem_weightSpace
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [FiniteDimensional K M] {α ψ : H → K} {x : S} {u : M}
    (hx : x ∈ rootSpace H α) (hu : u ∈ LieModule.weightSpace M ψ) :
    ⁅x, u⁆ ∈ LieModule.weightSpace M (α + ψ) := by
  rw [← TauCeti.genWeightSpace_eq_weightSpace]
  exact lie_mem_genWeightSpace_of_mem_genWeightSpace hx (weightSpace_le_genWeightSpace M ψ hu)

/-- Underlying `K`-submodule of the root space `rootSpace H χ` for a weight `χ : Weight K H S`. -/
abbrev rootSubmodule {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra] (χ : Weight K H S) : Submodule K S :=
  (rootSpace H χ).toSubmodule

/-- Underlying `K`-submodule of `weightSpace M (χ : H → K)` for a weight `χ : Weight K H M`. -/
abbrev modSubmodule {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra] (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    (χ : Weight K H M) : Submodule K M :=
  (weightSpace M (χ : H → K)).toSubmodule

/-- Sum of all root-space homogeneous components of `x : S` equals `x`. -/
theorem sum_homogeneousComponent_rootSpace
    {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S] [FiniteDimensional K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    [DecidableEq (Weight K H S)] [DirectSum.Decomposition (rootSubmodule H)] (x : S) :
    ∑ χ : Weight K H S, homogeneousComponent (rootSubmodule H) χ x = x := by
  classical
  have hsum := DirectSum.sum_support_decompose (rootSubmodule H) x
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · simpa only [homogeneousComponent_apply] using hsum
  · intro χ _ hχ
    rw [DFinsupp.notMem_support_iff] at hχ
    rw [homogeneousComponent_apply, hχ, ZeroMemClass.coe_zero]

/-- Sum of all weight-space homogeneous components of `v : M` equals `v`. -/
theorem sum_homogeneousComponent_weightSpace
    {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [FiniteDimensional K M] [DecidableEq (Weight K H M)]
    [DirectSum.Decomposition (modSubmodule H M)] (v : M) :
    ∑ ψ : Weight K H M, homogeneousComponent (modSubmodule H M) ψ v = v := by
  classical
  have hsum := DirectSum.sum_support_decompose (modSubmodule H M) v
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · simpa only [homogeneousComponent_apply] using hsum
  · intro ψ _ hψ
    rw [DFinsupp.notMem_support_iff] at hψ
    rw [homogeneousComponent_apply, hψ, ZeroMemClass.coe_zero]

/-- Root-space homogeneous component at `χ` vanishes on vectors of weight `f ≠ χ`. -/
theorem homogeneousComponent_rootSpace_eq_zero_of_ne
    {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    [DecidableEq (Weight K H S)] [DirectSum.Decomposition (rootSubmodule H)]
    {f : H → K} {χ : Weight K H S} {z : S} (hz : z ∈ rootSpace H f) (hf : f ≠ χ) :
    homogeneousComponent (rootSubmodule H) χ z = 0 := by
  by_cases hbot : rootSpace H f = ⊥
  · rw [hbot, LieSubmodule.mem_bot] at hz
    rw [hz, map_zero]
  · let ψ : Weight K H S := ⟨f, hbot⟩
    have hne : ψ ≠ χ := fun h ↦ hf (congrArg (fun ω : Weight K H S ↦ (ω : H → K)) h)
    have hz' : z ∈ rootSubmodule H ψ := by simpa [rootSubmodule, ψ] using hz
    exact homogeneousComponent_apply_of_mem_ne (rootSubmodule H) hz' hne

/-- Weight-space homogeneous component at `ψ` vanishes on vectors of weight `f ≠ ψ`. -/
theorem homogeneousComponent_weightSpace_eq_zero_of_ne
    {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [DecidableEq (Weight K H M)] [DirectSum.Decomposition (modSubmodule H M)]
    {f : H → K} {ψ : Weight K H M} {v : M} (hv : v ∈ weightSpace M f) (hf : f ≠ ψ) :
    homogeneousComponent (modSubmodule H M) ψ v = 0 := by
  by_cases hbot : genWeightSpace M f = ⊥
  · have hmem : v ∈ genWeightSpace M f := weightSpace_le_genWeightSpace M f hv
    rw [hbot, LieSubmodule.mem_bot] at hmem
    rw [hmem, map_zero]
  · let φ : Weight K H M := ⟨f, hbot⟩
    have hne : φ ≠ ψ := fun h ↦ hf (congrArg (fun ω : Weight K H M ↦ (ω : H → K)) h)
    have hv' : v ∈ modSubmodule H M φ := by simpa [modSubmodule, φ] using hv
    exact homogeneousComponent_apply_of_mem_ne (modSubmodule H M) hv' hne

/-- Decompose any element `a : S` into a Cartan part `h ∈ H` plus a linear combination of
root vectors `e γ.1`. -/
theorem exists_cartan_add_sum_root
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e) (a : S) :
    ∃ (h : H) (c : H.root → K), a = (h : S) + ∑ γ : H.root, c γ • e γ.1 := by
  classical
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H S).chooseDecomposition
  have hzero_mem : ∀ χ : Weight K H S, χ.IsZero →
      homogeneousComponent (rootSubmodule H) χ a ∈ H := by
    intro χ hχ
    have hmem := homogeneousComponent_mem (rootSubmodule H) χ a
    change homogeneousComponent (rootSubmodule H) χ a ∈ (rootSpace H χ).toSubmodule at hmem
    rwa [TauCeti.toSubmodule_rootSpace_eq_of_isZero hχ] at hmem
  let h : H := ⟨∑ χ : Weight K H S with χ.IsZero, homogeneousComponent (rootSubmodule H) χ a,
    H.sum_mem fun χ hχ ↦ hzero_mem χ (Finset.mem_filter.mp hχ).2⟩
  have hroot_mem : ∀ γ : H.root, ∃ c : K,
      homogeneousComponent (rootSubmodule H) γ.1 a = c • e γ.1 := by
    intro γ
    have hmem : homogeneousComponent (rootSubmodule H) γ.1 a ∈ K ∙ e γ.1 := by
      rw [← he.toSubmodule_rootSpace_eq_span γ.1 (H.isNonZero_coe_root γ)]
      exact homogeneousComponent_mem (rootSubmodule H) γ.1 a
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  choose c hc using hroot_mem
  refine ⟨h, c, ?_⟩
  calc
    a = ∑ χ : Weight K H S, homogeneousComponent (rootSubmodule H) χ a :=
      (sum_homogeneousComponent_rootSpace H a).symm
    _ = (∑ χ : Weight K H S with χ.IsZero, homogeneousComponent (rootSubmodule H) χ a) +
          (∑ χ : Weight K H S with ¬ χ.IsZero, homogeneousComponent (rootSubmodule H) χ a) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    _ = (h : S) + ∑ γ : H.root, c γ • e γ.1 := by
      congr 1
      rw [← Finset.sum_coe_sort H.root]
      refine Finset.sum_congr ?_ fun γ _ ↦ hc γ
      ext χ
      simp [LieSubalgebra.root, Weight.IsNonZero]

/-- Any element `a : S` commuting with a regular Cartan element `h₀ ∈ H` lies in `H`. -/
theorem mem_cartan_of_bracket_regular_eq_zero
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    (h₀ : H) (hh₀ : ∀ α ∈ H.root, (α : H → K) h₀ ≠ 0)
    {a : S} (ha : ⁅(h₀ : S), a⁆ = 0) : a ∈ H := by
  classical
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H S).chooseDecomposition
  obtain ⟨h, c, rfl⟩ := exists_cartan_add_sum_root H e he a
  have hbr : ∑ γ : H.root, (c γ * γ.1 h₀) • e γ.1 = 0 := by
    have htriv : ⁅(h₀ : S), (h : S)⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero H H h₀ h)
    have hact : ∀ γ : H.root, ⁅(h₀ : S), c γ • e γ.1⁆ = (c γ * γ.1 h₀) • e γ.1 := fun γ ↦ by
      rw [lie_smul, ← LieSubalgebra.coe_bracket_of_module,
        IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace γ.1) h₀, smul_smul]
    rw [lie_add, htriv, zero_add, lie_sum] at ha
    simpa only [hact] using ha
  have hc0 : ∀ α : H.root, c α = 0 := by
    intro α
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) α.1) hbr
    rw [map_sum, map_zero, Finset.sum_eq_single α] at hproj
    · rw [map_smul, homogeneousComponent_apply_of_mem (rootSubmodule H)
        (he.mem_rootSpace α.1)] at hproj
      have hmul : c α * α.1 h₀ = 0 :=
        (smul_eq_zero.mp hproj).resolve_right (he.ne_zero α.1 (H.isNonZero_coe_root α))
      exact (mul_eq_zero.mp hmul).resolve_right (hh₀ α α.2)
    · intro γ _ hne
      have hne' : (γ.1 : H → K) ≠ α.1 := fun h1 ↦ hne (Subtype.ext (DFunLike.coe_injective h1))
      rw [map_smul, homogeneousComponent_rootSpace_eq_zero_of_ne H (he.mem_rootSpace γ.1) hne',
        smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ α) hmem
  simp only [hc0, zero_smul, Finset.sum_const_zero, add_zero]
  exact h.2

/-- If a nonzero functional `f : H → K` is not a root, then `-f` is not a root either. -/
theorem rootSpace_neg_eq_bot_of_rootSpace_eq_bot
    {K S : Type*} [Field K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    {H : LieSubalgebra K S} [H.IsCartanSubalgebra]
    {f : H → K} (hf : f ≠ 0) (hbot : rootSpace H f = ⊥) :
    rootSpace H (-f) = ⊥ := by
  by_contra hne
  have hnz : (⟨-f, hne⟩ : Weight K H S).IsNonZero := by
    intro h0
    apply hf
    ext x
    have hx := congrFun h0 x
    simp only [Weight.coe_weight_mk, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hx
    exact hx
  have hneg := (-(⟨-f, hne⟩ : Weight K H S)).genWeightSpace_ne_bot
  apply hneg
  have heq : ((-(⟨-f, hne⟩ : Weight K H S) : Weight K H S) : H → K) = f := by
    ext x
    simp
  rwa [heq]

/-- Weight-`ψ` component of `(h_a + ∑ c_γ e_γ) • u` when `u` has weight `ψ`. -/
theorem homogeneousComponent_rootAct_self
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [FiniteDimensional K M] [DecidableEq (Weight K H M)]
    [DirectSum.Decomposition (modSubmodule H M)]
    (h_a : H) (c : H.root → K) {ψ : Weight K H M} {u : M}
    (hu : u ∈ LieModule.weightSpace M (ψ : H → K)) :
    homogeneousComponent (modSubmodule H M) ψ ⁅(h_a : S) + ∑ γ : H.root, c γ • e γ.1, u⁆ =
      ψ h_a • u := by
  rw [add_lie, sum_lie, map_add, map_sum]
  have hact : ⁅(h_a : S), u⁆ = ψ h_a • u := (mem_weightSpace_iff H).mp hu h_a
  have h1 : homogeneousComponent (modSubmodule H M) ψ ⁅(h_a : S), u⁆ = ψ h_a • u := by
    rw [hact, map_smul, homogeneousComponent_apply_of_mem (modSubmodule H M) hu]
  have h2 : (∑ γ : H.root, homogeneousComponent (modSubmodule H M) ψ ⁅c γ • e γ.1, u⁆) = 0 := by
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hmem := lie_root_mem_weightSpace H (he.mem_rootSpace γ.1) hu
    have hne : (γ.1 : H → K) + ψ ≠ ψ := by
      intro heq
      apply H.isNonZero_coe_root γ
      ext x
      have hx := congrFun heq x
      simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
      exact add_right_cancel (hx.trans (zero_add _).symm)
    rw [smul_lie, map_smul, homogeneousComponent_weightSpace_eq_zero_of_ne H hmem hne, smul_zero]
  rw [h1, h2, add_zero]

/-- Weight-`φ` component of `(h_a + ∑ c_γ e_γ) • u` when `φ = β + ψ` for a root `β`. -/
theorem homogeneousComponent_rootAct_add
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [FiniteDimensional K M] [DecidableEq (Weight K H M)]
    [DirectSum.Decomposition (modSubmodule H M)]
    (h_a : H) (c : H.root → K) {φ ψ : Weight K H M} {β : H.root} {u : M}
    (hu : u ∈ LieModule.weightSpace M (ψ : H → K))
    (hφ : (φ : H → K) = (β.1 : H → K) + ψ) :
    homogeneousComponent (modSubmodule H M) φ ⁅(h_a : S) + ∑ γ : H.root, c γ • e γ.1, u⁆ =
      c β • ⁅e β.1, u⁆ := by
  rw [add_lie, sum_lie, map_add, map_sum]
  have hne : (ψ : H → K) ≠ φ := by
    intro heq
    apply H.isNonZero_coe_root β
    ext x
    have hx := congrFun (heq.trans hφ) x
    simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
    linear_combination -hx
  have h1 : homogeneousComponent (modSubmodule H M) φ ⁅(h_a : S), u⁆ = 0 := by
    rw [(mem_weightSpace_iff H).mp hu h_a, map_smul,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hu hne, smul_zero]
  have h2 : (∑ γ : H.root, homogeneousComponent (modSubmodule H M) φ ⁅c γ • e γ.1, u⁆) =
      c β • ⁅e β.1, u⁆ := by
    rw [Finset.sum_eq_single β]
    · have hmem : ⁅e β.1, u⁆ ∈ LieModule.weightSpace M (φ : H → K) := by
        rw [hφ]
        exact lie_root_mem_weightSpace H (he.mem_rootSpace β.1) hu
      rw [smul_lie, map_smul, homogeneousComponent_apply_of_mem (modSubmodule H M) hmem]
    · intro γ _ hneγ
      have hmem := lie_root_mem_weightSpace H (he.mem_rootSpace γ.1) hu
      have hne_add : (γ.1 : H → K) + ψ ≠ φ := by
        intro heq
        apply hneγ
        ext x
        have hx := congrFun (heq.trans hφ) x
        exact add_right_cancel hx
      rw [smul_lie, map_smul, homogeneousComponent_weightSpace_eq_zero_of_ne H hmem hne_add,
        smul_zero]
    · intro hm
      exact absurd (Finset.mem_univ β) hm
  rw [h1, h2, zero_add]

/-- Weight-`φ` component of `(h_a + ∑ c_γ e_γ) • u` vanishes when `φ ≠ ψ` and `φ - ψ` is not a
root. -/
theorem homogeneousComponent_rootAct_eq_zero
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [FiniteDimensional K M] [DecidableEq (Weight K H M)]
    [DirectSum.Decomposition (modSubmodule H M)]
    (h_a : H) (c : H.root → K) {φ ψ : Weight K H M} {u : M}
    (hu : u ∈ LieModule.weightSpace M (ψ : H → K)) (hne : φ ≠ ψ)
    (hbot : rootSpace H ((φ : H → K) - ψ) = ⊥) :
    homogeneousComponent (modSubmodule H M) φ ⁅(h_a : S) + ∑ γ : H.root, c γ • e γ.1, u⁆ = 0 := by
  rw [add_lie, sum_lie, map_add, map_sum]
  have hne' : (ψ : H → K) ≠ φ := fun h ↦ hne (DFunLike.coe_injective h.symm)
  have h1 : homogeneousComponent (modSubmodule H M) φ ⁅(h_a : S), u⁆ = 0 := by
    rw [(mem_weightSpace_iff H).mp hu h_a, map_smul,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hu hne', smul_zero]
  have h2 : (∑ γ : H.root, homogeneousComponent (modSubmodule H M) φ ⁅c γ • e γ.1, u⁆) = 0 := by
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hmem := lie_root_mem_weightSpace H (he.mem_rootSpace γ.1) hu
    have hne_add : (γ.1 : H → K) + ψ ≠ φ := by
      intro heq
      apply γ.1.genWeightSpace_ne_bot
      change rootSpace H (γ.1 : H → K) = ⊥
      rw [eq_sub_of_add_eq heq]
      exact hbot
    rw [smul_lie, map_smul, homogeneousComponent_weightSpace_eq_zero_of_ne H hmem hne_add,
      smul_zero]
  rw [h1, h2, add_zero]

end WeightDecompHelpers

/-! ### `sl₂`-submodule lowering without assuming unit weight multiplicity -/

section Sl2Lowering

private lemma isIrreducible_of_lieModuleEquiv
    {K L₀ M₁ M₂ : Type*} [Field K] [LieRing L₀]
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L₀ M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L₀ M₂]
    [LieModule.IsIrreducible K L₀ M₁] (e : M₁ ≃ₗ⁅K,L₀⁆ M₂) :
    LieModule.IsIrreducible K L₀ M₂ := by
  have _inst : Nontrivial M₂ := by
    obtain ⟨x, y, hxy⟩ := (LieModule.nontrivial_of_isIrreducible K L₀ M₁).exists_pair_ne
    exact ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  let N₀ : LieSubmodule K L₀ M₁ := N.comap (e : M₁ →ₗ⁅K,L₀⁆ M₂)
  have hN0 : N₀ ≠ ⊥ := by
    intro hb
    apply hN
    rw [eq_bot_iff]
    intro w hw
    have hw0 : e.symm w ∈ N₀ := by
      change e (e.symm w) ∈ N
      simpa using hw
    rw [hb, LieSubmodule.mem_bot] at hw0
    have hw' : w = 0 := by simpa using congrArg e hw0
    rw [hw']
    exact (⊥ : LieSubmodule K L₀ M₂).zero_mem
  have htop0 : N₀ = ⊤ := eq_bot_or_eq_top N₀ |>.resolve_left hN0
  rw [eq_top_iff]
  intro w _
  have hw0 : e.symm w ∈ N₀ := htop0 ▸ trivial
  change e (e.symm w) ∈ N at hw0
  simpa using hw0

private lemma irreducible_map_incl
    {K L₀ M : Type*} [Field K] [LieRing L₀] {h₀ f₀ : L₀}
    [AddCommGroup M] [Module K M] [LieRingModule L₀ M]
    (N : LieSubmodule K L₀ M) (W₀ : LieSubmodule K L₀ N)
    [LieModule.IsIrreducible K L₀ W₀] {u₀ : W₀} {μ : K}
    (hu_h : ⁅h₀, u₀⁆ = μ • u₀) (hu_f : ⁅f₀, u₀⁆ ≠ 0) :
    ∃ (W : LieSubmodule K L₀ M) (u : W),
      LieModule.IsIrreducible K L₀ W ∧ ⁅h₀, u⁆ = μ • u ∧ ⁅f₀, u⁆ ≠ 0 := by
  let eW : W₀ ≃ₗ⁅K,L₀⁆ W₀.map N.incl :=
    W₀.equivMapOfInjective (f := N.incl) Subtype.val_injective
  refine ⟨W₀.map N.incl, eW u₀, isIrreducible_of_lieModuleEquiv eW, ?_, ?_⟩
  · have hm : eW ⁅h₀, u₀⁆ = ⁅h₀, eW u₀⁆ := eW.map_lie h₀ u₀
    rw [← hm, hu_h, map_smul]
  · intro h0
    apply hu_f
    apply eW.injective
    have hm : eW ⁅f₀, u₀⁆ = ⁅f₀, eW u₀⁆ := eW.map_lie f₀ u₀
    rw [hm, h0, map_zero]

private lemma exists_isIrreducible_sl2_component
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {L₀ : Type*} [LieRing L₀] [LieAlgebra K L₀] {h₀ e₀ f₀ : L₀}
    {t₀ : IsSl2Triple h₀ e₀ f₀} (htop : t₀.toLieSubalgebra K = ⊤) :
    ∀ (n : ℕ) (M : Type*) [AddCommGroup M] [Module K M]
      [LieRingModule L₀ M] [LieModule K L₀ M] [FiniteDimensional K M],
      Module.finrank K M ≤ n →
      ∀ (v : M) (μ : K), ⁅h₀, v⁆ = μ • v → ⁅f₀, v⁆ ≠ 0 →
      ∃ (W : LieSubmodule K L₀ M) (u : W),
        LieModule.IsIrreducible K L₀ W ∧ ⁅h₀, u⁆ = μ • u ∧ ⁅f₀, u⁆ ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ _ hfin v μ _ hf0
    exfalso
    have hsub : Subsingleton M := Module.finrank_zero_iff.mp (Nat.le_zero.mp hfin)
    exact hf0 (Subsingleton.elim _ _)
  | succ n ih =>
    intro M _ _ _ _ _ hfin v μ hvμ hfv
    by_cases hIrr : LieModule.IsIrreducible K L₀ M
    · refine ⟨⊤, ⟨v, trivial⟩,
        isIrreducible_of_lieModuleEquiv (LieModuleEquiv.ofTop K L₀ M).symm,
        Subtype.ext (by simpa using hvμ), fun h0 ↦ hfv (congrArg Subtype.val h0)⟩
    · have hv0 : v ≠ 0 := fun hvz ↦ hfv (by rw [hvz, lie_zero])
      have _inst_nt : Nontrivial M := ⟨⟨v, 0, hv0⟩⟩
      have hexN : ∃ N : LieSubmodule K L₀ M, N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! hall
        exact hIrr (LieModule.IsIrreducible.mk fun N hN ↦ hall N hN)
      obtain ⟨N, hNbot, hNtop⟩ := hexN
      obtain ⟨N', hcompl⟩ := TauCeti.exists_isCompl_of_toLieSubalgebra_eq_top htop N
      have hN'bot : N' ≠ ⊥ := by
        intro h
        apply hNtop
        have hsup := hcompl.sup_eq_top
        rwa [h, sup_bot_eq] at hsup
      have hcompl_sub : IsCompl (N : Submodule K M) (N' : Submodule K M) :=
        ⟨LieSubmodule.disjoint_toSubmodule.mpr hcompl.disjoint,
          LieSubmodule.codisjoint_toSubmodule.mpr hcompl.codisjoint⟩
      have hfin_sum : Module.finrank K N + Module.finrank K N' = Module.finrank K M :=
        Submodule.finrank_add_eq_of_isCompl hcompl_sub
      have hntN : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K L₀ M).mpr hNbot
      have hntN' : Nontrivial N' := (LieSubmodule.nontrivial_iff_ne_bot K L₀ M).mpr hN'bot
      have hposN : 0 < Module.finrank K N := Module.finrank_pos
      have hposN' : 0 < Module.finrank K N' := Module.finrank_pos
      have hleN : Module.finrank K N ≤ n := by omega
      have hleN' : Module.finrank K N' ≤ n := by omega
      have hsup : (N : Submodule K M) ⊔ (N' : Submodule K M) = ⊤ := hcompl_sub.sup_eq_top
      obtain ⟨v₁, hv₁, v₂, hv₂, hv_sum⟩ :=
        Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := v))
      have hv1_h : ⁅h₀, (⟨v₁, hv₁⟩ : N)⁆ = μ • ⟨v₁, hv₁⟩ := by
        apply Subtype.ext
        have hdiff : (⁅h₀, v₁⁆ - μ • v₁) + (⁅h₀, v₂⁆ - μ • v₂) = 0 := by
          calc
            (⁅h₀, v₁⁆ - μ • v₁) + (⁅h₀, v₂⁆ - μ • v₂)
                = (⁅h₀, v₁⁆ + ⁅h₀, v₂⁆) - μ • (v₁ + v₂) := by rw [smul_add]; abel
            _ = ⁅h₀, v⁆ - μ • v := by rw [← lie_add, hv_sum]
            _ = 0 := sub_eq_zero.mpr hvμ
        have h1m : ⁅h₀, v₁⁆ - μ • v₁ ∈ N := N.sub_mem (N.lie_mem hv₁) (N.smul_mem _ hv₁)
        have h2m : ⁅h₀, v₂⁆ - μ • v₂ ∈ N' := N'.sub_mem (N'.lie_mem hv₂) (N'.smul_mem _ hv₂)
        have heq1 : ⁅h₀, v₁⁆ - μ • v₁ = -(⁅h₀, v₂⁆ - μ • v₂) := eq_neg_of_add_eq_zero_left hdiff
        have hbot : ⁅h₀, v₁⁆ - μ • v₁ ∈ (⊥ : Submodule K M) :=
          hcompl_sub.disjoint.le_bot ⟨h1m, heq1 ▸ N'.neg_mem h2m⟩
        exact sub_eq_zero.mp ((Submodule.mem_bot K).mp hbot)
      have hv2_h : ⁅h₀, (⟨v₂, hv₂⟩ : N')⁆ = μ • ⟨v₂, hv₂⟩ := by
        apply Subtype.ext
        have h1eq : ⁅h₀, v₁⁆ = μ • v₁ := congrArg Subtype.val hv1_h
        have hsum_h : ⁅h₀, v₁⁆ + ⁅h₀, v₂⁆ = μ • v₁ + μ • v₂ := by
          rw [← lie_add, hv_sum, hvμ, ← hv_sum, smul_add]
        rw [h1eq] at hsum_h
        exact add_left_cancel hsum_h
      by_cases hf1 : ⁅f₀, (⟨v₁, hv₁⟩ : N)⁆ ≠ 0
      · obtain ⟨W₀, u₀, hIrrW, hu_h, hu_f⟩ := ih N hleN ⟨v₁, hv₁⟩ μ hv1_h hf1
        exact irreducible_map_incl N W₀ hu_h hu_f
      · push Not at hf1
        have hf2 : ⁅f₀, (⟨v₂, hv₂⟩ : N')⁆ ≠ 0 := by
          intro h0
          apply hfv
          have h1 : ⁅f₀, v₁⁆ = 0 := congrArg Subtype.val hf1
          have h2 : ⁅f₀, v₂⁆ = 0 := congrArg Subtype.val h0
          rw [← hv_sum, lie_add, h1, h2, add_zero]
        obtain ⟨W₀, u₀, hIrrW, hu_h, hu_f⟩ := ih N' hleN' ⟨v₂, hv₂⟩ μ hv2_h hf2
        exact irreducible_map_incl N' W₀ hu_h hu_f

private lemma sl2_lowering_of_isIrreducible
    {K L₀ W : Type*} [Field K] [CharZero K] [LieRing L₀] [LieAlgebra K L₀]
    {h₀ e₀ f₀ : L₀} (t₀ : IsSl2Triple h₀ e₀ f₀) (htop : t₀.toLieSubalgebra K = ⊤)
    [AddCommGroup W] [Module K W] [LieRingModule L₀ W] [LieModule K L₀ W] [FiniteDimensional K W]
    [LieModule.IsIrreducible K L₀ W] {u : W} {μ : K} (hu_h : ⁅h₀, u⁆ = μ • u)
    (hu_f : ⁅f₀, u⁆ ≠ 0) :
    ∃ t_val : K, t_val ≠ 0 ∧ ⁅e₀, ⁅f₀, u⁆⁆ = t_val • u := by
  have _inst_irr : LieModule.IsIrreducible K (t₀.toLieSubalgebra K) W := by
    have _inst_nt : Nontrivial W := LieModule.nontrivial_of_isIrreducible K L₀ W
    refine LieModule.IsIrreducible.mk fun K' hK' ↦ ?_
    let K'' : LieSubmodule K L₀ W :=
      { __ := K'.toSubmodule
        lie_mem := fun {x w} hw ↦ K'.lie_mem (x := ⟨x, htop ▸ trivial⟩) hw }
    have hK'' : K'' ≠ ⊥ := by
      intro hb
      apply hK'
      rw [eq_bot_iff]
      intro w hw
      have hw' : w ∈ K'' := hw
      rwa [hb, LieSubmodule.mem_bot] at hw'
    have htop'' : K'' = ⊤ := eq_bot_or_eq_top K'' |>.resolve_left hK''
    rw [eq_top_iff]
    intro w _
    exact show w ∈ K'' from htop'' ▸ trivial
  have hu0 : u ≠ 0 := fun h0 ↦ hu_f (by rw [h0, lie_zero])
  obtain ⟨k, P⟩ := TauCeti.exists_hasPrimitiveVectorWith_pow_toEnd_e t₀ hu_h hu0
  obtain ⟨n, hn⟩ := P.exists_nat
  let m : W := (LieModule.toEnd K L₀ W e₀ ^ k) u
  have P' : t₀.HasPrimitiveVectorWith m (n : K) := hn ▸ P
  let B := TauCeti.basisOfHasPrimitiveVectorWith P'
  have hcoord : ∀ i : Fin (n + 1), (i : ℕ) ≠ k → B.repr u i = 0 := by
    intro i hne_ik
    have hlie_B : ⁅h₀, u⁆ =
        ∑ j : Fin (n + 1), (B.repr u j * ((n : K) - 2 * (j : ℕ))) • B j := by
      conv_lhs => rw [← B.sum_repr u, lie_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lie_smul, TauCeti.lie_h_basisOfHasPrimitiveVectorWith P' j, smul_smul]
    have hlie_rhs : μ • u = ∑ j : Fin (n + 1), (B.repr u j * μ) • B j := by
      conv_lhs => rw [← B.sum_repr u, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm]
    have hcoeff : B.repr u i * ((n : K) - 2 * (i : ℕ)) = B.repr u i * μ :=
      (Fintype.linearIndependent_iffₛ.mp B.linearIndependent _ _
        (hlie_B.symm.trans (hu_h.trans hlie_rhs))) i
    have heig_ne : (n : K) - 2 * (i : ℕ) ≠ μ := by
      have hμ_eq : μ = (n : K) - 2 * (k : ℕ) := by rw [← hn]; ring
      rw [hμ_eq]
      intro heq
      have hnat : ((i : ℕ) : K) = (k : K) :=
        mul_left_cancel₀ (two_ne_zero (α := K)) (by linear_combination -heq)
      exact hne_ik (Nat.cast_injective hnat)
    have hdiff0 : B.repr u i * ((n : K) - 2 * (i : ℕ) - μ) = 0 := by linear_combination hcoeff
    exact (mul_eq_zero.mp hdiff0).resolve_right (sub_ne_zero.mpr heig_ne)
  have hk_lt : k < n + 1 := by
    by_contra hk_ge
    have hrep0 : B.repr u = 0 := by ext i; exact hcoord i (by omega)
    exact hu0 (B.repr.injective (hrep0.trans (map_zero B.repr).symm))
  let k_fin : Fin (n + 1) := ⟨k, hk_lt⟩
  have hu_eq : u = B.repr u k_fin • B k_fin := by
    conv_lhs => rw [← B.sum_repr u]
    rw [Finset.sum_eq_single k_fin]
    · intro i _ hne
      rw [hcoord i (fun h ↦ hne (Fin.ext h)), zero_smul]
    · intro hm
      exact absurd (Finset.mem_univ k_fin) hm
  have hk_lt_n : k + 1 < n + 1 := by
    by_contra hk_ge
    have hk_eq : k_fin = Fin.last n := Fin.ext (by dsimp [k_fin, Fin.last]; omega)
    apply hu_f
    rw [hu_eq, lie_smul, hk_eq, TauCeti.lie_f_basisOfHasPrimitiveVectorWith_last P', smul_zero]
  refine ⟨(((k : ℕ) : K) + 1) * ((n : K) - (k : K)), ?_, ?_⟩
  · refine mul_ne_zero ?_ ?_
    · exact_mod_cast Nat.succ_ne_zero k
    · rw [sub_ne_zero]
      exact_mod_cast (by omega : n ≠ k)
  · conv_lhs => rw [hu_eq, lie_smul, lie_smul]
    rw [TauCeti.lie_f_basisOfHasPrimitiveVectorWith P' k_fin hk_lt_n,
      TauCeti.lie_e_basisOfHasPrimitiveVectorWith P' k_fin hk_lt_n, smul_smul, mul_comm,
      ← smul_smul, ← hu_eq]

/-- Given a weight vector `v ∈ weightSpace M χ` with `⁅e (-α.1), v⁆ ≠ 0`, construct a lowering
pair `(v_r, w_r, t₀)` inside an irreducible `sl₂(α)`-subquotient with `t₀ ≠ 0`,
`w_r = -⁅e (-α.1), v_r⁆ ≠ 0`, and `-⁅e α.1, w_r⁆ = t₀ • v_r`. -/
theorem exists_sl2_lowering_pair
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    [FiniteDimensional K M]
    (α : H.root) (χ : Weight K H M) {v : M}
    (hv : v ∈ LieModule.weightSpace M (χ : H → K)) (hf : ⁅e (-α.1), v⁆ ≠ 0) :
    ∃ (v_r w_r : M) (t₀ : K),
      t₀ ≠ 0 ∧
      v_r ∈ LieModule.weightSpace M (χ : H → K) ∧
      w_r ∈ LieModule.weightSpace M ((χ : H → K) - (α.1 : H → K)) ∧
      w_r ≠ 0 ∧
      -⁅e (-α.1), v_r⁆ = w_r ∧
      -⁅e α.1, w_r⁆ = t₀ • v_r := by
  classical
  have hαnz : α.1.IsNonZero := H.isNonZero_coe_root α
  let t := he.isSl2Triple α.1 hαnz
  let Wfam : ℤ → Submodule K M := fun k ↦
    (LieModule.weightSpace M ((χ : H → K) + k • (α.1 : H → K))).toSubmodule
  let U_sub : Submodule K M := ⨆ k : ℤ, Wfam k
  have hstab_e : ∀ m ∈ U_sub, ⁅e α.1, m⁆ ∈ U_sub := by
    intro m hm
    refine Submodule.iSup_induction (p := Wfam) (motive := fun m ↦ ⁅e α.1, m⁆ ∈ U_sub)
      hm (fun k u hu ↦ ?_) (by simp) (fun x y hx hy ↦ by rw [lie_add]; exact add_mem hx hy)
    refine Submodule.mem_iSup_of_mem (k + 1) ?_
    have hmem := lie_root_mem_weightSpace H (he.mem_rootSpace α.1) hu
    have heq : (α.1 : H → K) + ((χ : H → K) + k • (α.1 : H → K)) =
        (χ : H → K) + (k + 1) • (α.1 : H → K) := by
      rw [add_zsmul, one_zsmul]
      abel
    change ⁅e α.1, u⁆ ∈ LieModule.weightSpace M ((χ : H → K) + (k + 1) • (α.1 : H → K))
    rwa [← heq]
  have hstab_f : ∀ m ∈ U_sub, ⁅e (-α.1), m⁆ ∈ U_sub := by
    intro m hm
    refine Submodule.iSup_induction (p := Wfam) (motive := fun m ↦ ⁅e (-α.1), m⁆ ∈ U_sub)
      hm (fun k u hu ↦ ?_) (by simp) (fun x y hx hy ↦ by rw [lie_add]; exact add_mem hx hy)
    refine Submodule.mem_iSup_of_mem (k - 1) ?_
    have hmem := lie_root_mem_weightSpace H (he.mem_rootSpace (-α.1)) hu
    have heq : ((-α.1 : Weight K H S) : H → K) + ((χ : H → K) + k • (α.1 : H → K)) =
        (χ : H → K) + (k - 1) • (α.1 : H → K) := by
      rw [Weight.coe_neg, sub_zsmul, one_zsmul]
      abel
    change ⁅e (-α.1), u⁆ ∈ LieModule.weightSpace M ((χ : H → K) + (k - 1) • (α.1 : H → K))
    rwa [← heq]
  let U : LieSubmodule K (t.toLieSubalgebra K) M :=
    t.lieSubmoduleOfStable U_sub hstab_e hstab_f
  have hvU : v ∈ U := by
    rw [t.mem_lieSubmoduleOfStable]
    refine Submodule.mem_iSup_of_mem 0 ?_
    change v ∈ LieModule.weightSpace M ((χ : H → K) + (0 : ℤ) • (α.1 : H → K))
    simpa only [zero_zsmul, add_zero] using hv
  have h_mem_weight : ∀ u ∈ U,
      ⁅(IsKilling.coroot α.1 : S), u⁆ = χ (IsKilling.coroot α.1) • u →
      u ∈ LieModule.weightSpace M (χ : H → K) := by
    intro u hu hlie
    let _ : DirectSum.Decomposition (modSubmodule H M) :=
      (TauCeti.isInternal_weightSpace K H M).chooseDecomposition
    have huU : u ∈ U_sub := (t.mem_lieSubmoduleOfStable _ _ _).mp hu
    have hvanish_out : ∀ ψ : Weight K H M,
        (∀ k : ℤ, (ψ : H → K) ≠ (χ : H → K) + k • (α.1 : H → K)) →
        homogeneousComponent (modSubmodule H M) ψ u = 0 := by
      intro ψ hψ
      refine Submodule.iSup_induction (p := Wfam)
        (motive := fun m ↦ homogeneousComponent (modSubmodule H M) ψ m = 0)
        huU (fun k w hw ↦ homogeneousComponent_weightSpace_eq_zero_of_ne H hw (hψ k).symm)
        (by simp) (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
    have hcomp_coroot : ∀ ψ : Weight K H M,
        homogeneousComponent (modSubmodule H M) ψ ⁅(IsKilling.coroot α.1 : S), u⁆ =
          ψ (IsKilling.coroot α.1) • homogeneousComponent (modSubmodule H M) ψ u := by
      intro ψ
      conv_lhs => rw [← sum_homogeneousComponent_weightSpace H u, lie_sum, map_sum]
      rw [Finset.sum_eq_single ψ]
      · have hmemγ := homogeneousComponent_mem (modSubmodule H M) ψ u
        have hact := (mem_weightSpace_iff H).mp hmemγ (IsKilling.coroot α.1)
        rw [hact, map_smul, homogeneousComponent_apply_of_mem (modSubmodule H M) hmemγ]
      · intro γ _ hneγ
        have hmemγ := homogeneousComponent_mem (modSubmodule H M) γ u
        have hact := (mem_weightSpace_iff H).mp hmemγ (IsKilling.coroot α.1)
        rw [hact, map_smul, homogeneousComponent_apply_of_mem_ne (modSubmodule H M) hmemγ hneγ,
          smul_zero]
      · intro hm
        exact absurd (Finset.mem_univ ψ) hm
    have hvanish_ne : ∀ ψ : Weight K H M, ψ ≠ χ →
        homogeneousComponent (modSubmodule H M) ψ u = 0 := by
      intro ψ hneψ
      by_cases hform : ∃ k : ℤ, (ψ : H → K) = (χ : H → K) + k • (α.1 : H → K)
      · obtain ⟨k, hk⟩ := hform
        have hk0 : k ≠ 0 := by
          rintro rfl
          apply hneψ
          ext x
          simpa using congrFun hk x
        have hval : ψ (IsKilling.coroot α.1) = χ (IsKilling.coroot α.1) + 2 * (k : K) := by
          have hfx := congrFun hk (IsKilling.coroot α.1)
          rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
            IsKilling.root_apply_coroot hαnz] at hfx
          rw [hfx]
          ring
        have hdiff : ψ (IsKilling.coroot α.1) - χ (IsKilling.coroot α.1) ≠ 0 := by
          rw [hval, add_sub_cancel_left]
          exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk0)
        have hproj := congrArg (homogeneousComponent (modSubmodule H M) ψ) hlie
        rw [hcomp_coroot ψ, map_smul] at hproj
        exact (smul_eq_zero.mp (by rw [sub_smul, hproj, sub_self])).resolve_left hdiff
      · push Not at hform
        exact hvanish_out ψ hform
    rw [← sum_homogeneousComponent_weightSpace H u,
      Finset.sum_eq_single χ (fun ψ _ hneψ ↦ hvanish_ne ψ hneψ)
        (fun hm ↦ absurd (Finset.mem_univ χ) hm)]
    exact homogeneousComponent_mem (modSubmodule H M) χ u
  let t_res := t.isSl2Triple_restrict (K := K)
  have hres_top : t_res.toLieSubalgebra K = ⊤ := t.restrict_toLieSubalgebra_eq_top
  let h_res : t.toLieSubalgebra K := ⟨IsKilling.coroot α.1, t.h_mem_toLieSubalgebra⟩
  let f_res : t.toLieSubalgebra K := ⟨e (-α.1), t.f_mem_toLieSubalgebra⟩
  have hv_h : ⁅h_res, (⟨v, hvU⟩ : U)⁆ = χ (IsKilling.coroot α.1) • ⟨v, hvU⟩ :=
    Subtype.ext ((mem_weightSpace_iff H).mp hv (IsKilling.coroot α.1))
  have hv_f : ⁅f_res, (⟨v, hvU⟩ : U)⁆ ≠ 0 := fun h0 ↦ hf (congrArg Subtype.val h0)
  obtain ⟨W, u, hIrrW, hu_h, hu_f⟩ :=
    exists_isIrreducible_sl2_component hres_top (Module.finrank K U) U le_rfl
      ⟨v, hvU⟩ (χ (IsKilling.coroot α.1)) hv_h hv_f
  obtain ⟨t₀, ht₀, hfe⟩ := sl2_lowering_of_isIrreducible t_res hres_top hu_h hu_f
  let v_r : M := ((u : U) : M)
  let w_r : M := -⁅e (-α.1), v_r⁆
  have hv_r_mem : v_r ∈ LieModule.weightSpace M (χ : H → K) :=
    h_mem_weight v_r (u : U).2
      (congrArg (fun x : U ↦ (x : M)) (congrArg (fun x : W ↦ (x : U)) hu_h))
  have hw_r_mem : w_r ∈ LieModule.weightSpace M ((χ : H → K) - (α.1 : H → K)) := by
    have hneg := lie_root_mem_weightSpace H (he.mem_rootSpace (-α.1)) hv_r_mem
    have heq : ((-α.1 : Weight K H S) : H → K) + χ = (χ : H → K) - (α.1 : H → K) := by
      rw [Weight.coe_neg]
      abel
    rw [← heq]
    exact neg_mem hneg
  have hw_r_ne : w_r ≠ 0 := by
    intro h0
    apply hu_f
    apply Subtype.ext
    apply Subtype.ext
    change ⁅e (-α.1), v_r⁆ = 0
    exact neg_eq_zero.mp h0
  have he_wr : -⁅e α.1, w_r⁆ = t₀ • v_r := by
    have hval := congrArg (fun x : W ↦ ((x : U) : M)) hfe
    change ⁅e α.1, ⁅e (-α.1), v_r⁆⁆ = t₀ • v_r at hval
    simpa only [w_r, lie_neg, neg_neg] using hval
  exact ⟨v_r, w_r, t₀, ht₀, hv_r_mem, hw_r_mem, hw_r_ne, rfl, he_wr⟩

end Sl2Lowering

end Papers.arxiv_2202_00305
