module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_00389.FinestTopology

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Separation of Convex Sets and Examples for the Finest Locally Convex Topology

This module formalizes the separation results and examples from Section 3 of Kumar and Jindal:
the algebraic interior (`core`), separation of a point from a convex set in a real Hausdorff
extended locally convex space (Proposition 3.13), characterization of closed convex sets with
convex complement in $\tau_F$ (Theorem 3.14), and Examples 3.8 and 3.11.

## Main declarations

- `ExtendedLocallyConvex.algebraicCore`: the algebraic interior $\mathrm{core}(A)$
  (Definition 3.12).
- `ExtendedLocallyConvex.exists_separating_functional_iff`: Proposition 3.13.
- `ExtendedLocallyConvex.isClosed_flc_iff_core_and_isClosed`: Theorem 3.14.
- `ExtendedLocallyConvex.discreteExtendedNorm`, `ExtendedLocallyConvex.example38Norm1`,
  `ExtendedLocallyConvex.example_same_flc_different_elcs`: Example 3.8.
- `ExtendedLocallyConvex.example_closed_convex_not_flc_closed`: Example 3.11.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 3, Example 3.8: `example38Norm1`, `discreteExtendedNorm`,
  `example_same_flc_different_elcs`.
- Section 3, Example 3.11: `example_closed_convex_not_flc_closed`.
- Section 3, Definition 3.12: `algebraicCore`.
- Section 3, Proposition 3.13:
  `exists_separating_functional_iff`.
- Section 3, Theorem 3.14:
  `isClosed_flc_iff_core_and_isClosed`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2208_00389

namespace ExtendedLocallyConvex

section Separation

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The algebraic interior (`core(A)`) of a subset `A ⊆ X`: `a ∈ core(A)` iff for every `x ∈ X`,
there exists `δ > 0` such that `a + t • x ∈ A` for all `0 ≤ t ≤ δ`. -/
def algebraicCore (A : Set X) : Set X :=
  {a : X | ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → a + t • x ∈ A}

theorem algebraicCore_def (A : Set X) :
    algebraicCore A =
      {a : X | ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → a + t • x ∈ A} :=
  rfl

@[simp]
theorem mem_algebraicCore {A : Set X} {a : X} :
    a ∈ algebraicCore A ↔
      ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → a + t • x ∈ A :=
  Iff.rfl

theorem algebraicCore_mono {A B : Set X} (h : A ⊆ B) : algebraicCore A ⊆ algebraicCore B :=
  fun _ ha x ↦ let ⟨δ, hδ, ht⟩ := ha x; ⟨δ, hδ, fun t ht0 htδ ↦ h (ht t ht0 htδ)⟩

/-- If `0 ∈ algebraicCore A` and `A` is `ℝ`-balanced, then `A` is `ℝ`-absorbing. -/
theorem absorbent_of_zero_mem_algebraicCore {A : Set X} (h0 : (0 : X) ∈ algebraicCore A)
    (hbal : Balanced ℝ A) : Absorbent ℝ A := by
  rw [absorbent_iff_eventually_nhdsNE_zero]
  intro x
  obtain ⟨δ, hδ, ht⟩ := h0 x
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin] with c hc hc0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc
  have hmem : |c| • x ∈ A := by simpa using ht |c| (abs_nonneg c) hc.le
  have hsign : ‖c / |c|‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.mpr hc0)]
  have heq : c • x = (c / |c|) • (|c| • x) := by
    rw [smul_smul, div_mul_cancel₀ _ (abs_ne_zero.mpr hc0)]
  rw [heq]
  exact hbal (c / |c|) hsign (smul_mem_smul_set hmem)

/-- For a real elcs `(X, τ)`, a convex set `A ⊆ X`, and `b : X`, the following are equivalent:
(i) There exist a `τ`-continuous linear functional `f` and `α : ℝ` with `f b < α ≤ f x` for all
`x ∈ A` (for nonempty `A`, equivalently `f b < inf_{x ∈ A} f x`).
(ii) There exists a convex set `B ⊆ X` with `b ∈ algebraicCore B ∩ interior B` and `B ∩ A = ∅`. -/
theorem exists_separating_functional_iff [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex ℝ X) {A : Set X} (hA : Convex ℝ A)
    {b : X} :
    (∃ (f : X →ₗ[ℝ] ℝ) (α : ℝ), Continuous f ∧ f b < α ∧ ∀ x ∈ A, α ≤ f x) ↔
      ∃ B : Set X, Convex ℝ B ∧ b ∈ algebraicCore B ∧ b ∈ interior B ∧ Disjoint B A := by
  have hadd : IsTopologicalAddGroup X := he.1
  constructor
  · rintro ⟨f, α, hf_cont, hfb, hfA⟩
    let α' : ℝ := (f b + α) / 2
    have h1 : f b < α' := by dsimp [α']; linarith
    have h2 : α' < α := by dsimp [α']; linarith
    let B : Set X := {x : X | f x ≤ α'}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy u v hu hv huv
      change f (u • x + v • y) ≤ α'
      rw [map_add, map_smul, map_smul]
      change u * f x + v * f y ≤ α'
      have hfx : f x ≤ α' := hx
      have hfy : f y ≤ α' := hy
      calc u * f x + v * f y ≤ u * α' + v * α' :=
            add_le_add (mul_le_mul_of_nonneg_left hfx hu) (mul_le_mul_of_nonneg_left hfy hv)
        _ = (u + v) * α' := (add_mul u v α').symm
        _ = α' := by rw [huv, one_mul]
    · intro x
      let δ : ℝ := (α' - f b) / (|f x| + 1)
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      refine ⟨δ, hδ, fun s hs0 hsδ ↦ ?_⟩
      change f (b + s • x) ≤ α'
      rw [map_add, map_smul]
      change f b + s * f x ≤ α'
      have hfx : f x ≤ |f x| := le_abs_self _
      have hprod : s * f x ≤ δ * (|f x| + 1) := by
        calc s * f x ≤ s * (|f x| + 1) := mul_le_mul_of_nonneg_left (by linarith) hs0
          _ ≤ δ * (|f x| + 1) := mul_le_mul_of_nonneg_right hsδ (by positivity)
      have hcancel : δ * (|f x| + 1) = α' - f b := div_mul_cancel₀ _ (by positivity)
      linarith
    · have hopen : IsOpen (f ⁻¹' Iio α') := hf_cont.isOpen_preimage (Iio α') isOpen_Iio
      have hsub : f ⁻¹' Iio α' ⊆ B := fun x hx ↦ le_of_lt hx
      exact mem_interior.mpr ⟨f ⁻¹' Iio α', hsub, hopen, h1⟩
    · rw [Set.disjoint_left]
      intro x hxB hxA
      exact (lt_of_le_of_lt hxB h2).not_ge (hfA x hxA)
  · rintro ⟨B, hBconv, hb_core, hb_int, hdisj⟩
    let C : Set X := (fun x ↦ x - b) '' B
    let K : Set X := C ∩ (-C)
    have hC_conv : Convex ℝ C := by
      have ht := hBconv.translate (-b)
      convert ht using 1
      ext x
      simp [C, sub_eq_add_neg, add_comm]
    have hK_conv : Convex ℝ K := hC_conv.inter hC_conv.neg
    have hK_bal : Balanced ℝ K := by
      have hsym : ∀ x ∈ K, -x ∈ K := by
        rintro x ⟨hxC, hxneg⟩
        exact ⟨by simpa using hxneg, by simpa using hxC⟩
      intro r hr y hy
      rcases hy with ⟨x, hxK, rfl⟩
      rw [Real.norm_eq_abs, abs_le] at hr
      have hcomb : (fun z : X ↦ r • z) x = ((1 + r) / 2) • x + ((1 - r) / 2) • (-x) := by
        change r • x = _
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
        congr 1
        ring
      rw [hcomb]
      exact hK_conv hxK (hsym x hxK) (by linarith) (by linarith) (by ring)
    have h0_coreK : (0 : X) ∈ algebraicCore K := by
      intro x
      obtain ⟨δ₁, hδ₁, h1⟩ := hb_core x
      obtain ⟨δ₂, hδ₂, h2⟩ := hb_core (-x)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs0 hs ↦ ?_⟩
      have hm1 : b + s • x ∈ B := h1 s hs0 (hs.trans (min_le_left _ _))
      have hm2 : b + s • (-x) ∈ B := h2 s hs0 (hs.trans (min_le_right _ _))
      refine ⟨⟨b + s • x, hm1, by abel_nf⟩, ?_⟩
      change -(0 + s • x) ∈ C
      refine ⟨b + s • (-x), hm2, ?_⟩
      rw [smul_neg]
      abel_nf
    have hK_abs : Absorbent ℝ K := absorbent_of_zero_mem_algebraicCore h0_coreK hK_bal
    have hK_nhds : K ∈ 𝓝 (0 : X) := by
      have hC_nhds : C ∈ 𝓝 (0 : X) := by
        have hpre : (fun x : X ↦ x + b) ⁻¹' B ∈ 𝓝 (0 : X) :=
          (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
            (by simpa [zero_add] using mem_interior_iff_mem_nhds.mp hb_int)
        refine Filter.mem_of_superset hpre fun x hx ↦ ⟨x + b, hx, by abel_nf⟩
      have hnegC_nhds : -C ∈ 𝓝 (0 : X) := by
        simpa using continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hC_nhds)
      exact Filter.inter_mem hC_nhds hnegC_nhds
    let ρK : Seminorm ℝ X := gaugeSeminorm hK_bal hK_conv hK_abs
    have hρK_cont_t : Continuous ρK := by
      rw [← ExtendedSeminorm.ofSeminorm_continuous_iff]
      have h0K : (0 : X) ∈ K := mem_of_mem_nhds hK_nhds
      have heq : ExtendedSeminorm.ofSeminorm ρK = minkowskiExtendedSeminorm h0K hK_bal hK_conv := by
        ext x
        exact (extendedGauge_eq_ofReal_gauge hK_abs x).symm
      rw [heq]
      exact (continuous_minkowskiExtendedSeminorm_iff h0K hK_bal hK_conv).mpr hK_nhds
    have hρK_cont_F : @Continuous X ℝ (@flcTopology ℝ X _ _ _ t) _ ρK :=
      (continuous_seminorm_iff_flc he ρK).mp hρK_cont_t
    have h0K : (0 : X) ∈ K := mem_of_mem_nhds hK_nhds
    have hlcF := @flcTopology_isLocallyConvex ℝ X _ _ _ _ _ t
    have hb_not_clF : b ∉ @closure X (@flcTopology ℝ X _ _ _ t) A := by
      intro hcl
      let _ : TopologicalSpace X := @flcTopology ℝ X _ _ _ t
      have _ : IsTopologicalAddGroup X := hlcF.1
      have hopenF : IsOpen ((fun x ↦ x - b) ⁻¹' ρK.ball 0 1) := by
        have hsub_cont : Continuous (fun x : X ↦ x - b) := continuous_id.sub continuous_const
        have hball_open : IsOpen (ρK.ball 0 1) := by
          have heq : ρK.ball 0 1 = ρK ⁻¹' Iio 1 := by ext x; simp
          rw [heq]
          exact hρK_cont_F.isOpen_preimage (Iio 1) isOpen_Iio
        exact hball_open.preimage hsub_cont
      have hb_in : b ∈ (fun x ↦ x - b) ⁻¹' ρK.ball 0 1 := by
        simp
      obtain ⟨a, ha_ball, haA⟩ := (mem_closure_iff.mp hcl) _ hopenF hb_in
      have ha_lt : gauge K (a - b) < 1 := by simpa [Seminorm.mem_ball_zero, ρK] using ha_ball
      have hmemK : a - b ∈ K := setOfPred_gauge_lt_one_subset_self hK_conv h0K hK_abs ha_lt
      rcases hmemK.1 with ⟨y, hyB, hy_eq⟩
      have hya : y = a := by
        have := congrArg (· + b) hy_eq
        simpa [sub_add_cancel] using this
      exact Set.disjoint_left.mp hdisj (hya ▸ hyB) haA
    have hex_sep : ∃ (f : X →ₗ[ℝ] ℝ) (u : ℝ),
        @Continuous X ℝ (@flcTopology ℝ X _ _ _ t) _ f ∧ f b < u ∧ ∀ a ∈ A, u ≤ f a := by
      let _ : TopologicalSpace X := @flcTopology ℝ X _ _ _ t
      have _ : IsTopologicalAddGroup X := hlcF.1
      have _ : ContinuousSMul ℝ X := hlcF.2.1
      have _ : LocallyConvexSpace ℝ X := hlcF.2.2
      have hcl_conv : Convex ℝ (closure A) := hA.closure
      obtain ⟨f, u, hfb_u, hu_cl⟩ :=
        geometric_hahn_banach_point_closed hcl_conv isClosed_closure hb_not_clF
      exact ⟨f.toLinearMap, u, f.continuous, hfb_u,
        fun a haA ↦ le_of_lt (hu_cl a (subset_closure haA))⟩
    rcases hex_sep with ⟨f, u, hfF, hfb_u, huA⟩
    exact ⟨f, u, (continuous_linearMap_iff_flc he f).mpr hfF, hfb_u, huA⟩

/-- For a real elcs `(X, τ)` with finest locally convex topology `τ_F` and a subset `A ⊆ X` such
that both `A` and `Aᶜ` are convex, `A` is closed in `τ_F` if and only if `algebraicCore Aᶜ = Aᶜ`
and `A` is closed in `τ`. -/
theorem isClosed_flc_iff_core_and_isClosed [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex ℝ X) {A : Set X}
    (hA : Convex ℝ A) (hAc : Convex ℝ Aᶜ) :
    @IsClosed X (@flcTopology ℝ X _ _ _ t) A ↔
      algebraicCore Aᶜ = Aᶜ ∧ @IsClosed X t A := by
  have hadd : IsTopologicalAddGroup X := he.1
  have hlcF := @flcTopology_isLocallyConvex ℝ X _ _ _ _ _ t
  constructor
  · intro hclF
    have hcl_t : @IsClosed X t A := by
      have hopenF : @IsOpen X (@flcTopology ℝ X _ _ _ t) Aᶜ :=
        (@isOpen_compl_iff X A (@flcTopology ℝ X _ _ _ t)).mpr hclF
      exact (@isOpen_compl_iff X A t).mp (@le_flcTopology ℝ X _ _ _ _ _ t hadd Aᶜ hopenF)
    refine ⟨Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_), hcl_t⟩
    · obtain ⟨δ, hδ, ht⟩ := hx 0
      simpa using ht 0 le_rfl hδ.le
    · have hex_sep : ∃ (f : X →ₗ[ℝ] ℝ) (α : ℝ),
          @Continuous X ℝ (@flcTopology ℝ X _ _ _ t) _ f ∧ f x < α ∧ ∀ a ∈ A, α ≤ f a := by
        let _ : TopologicalSpace X := @flcTopology ℝ X _ _ _ t
        have _ : IsTopologicalAddGroup X := hlcF.1
        have _ : ContinuousSMul ℝ X := hlcF.2.1
        have _ : LocallyConvexSpace ℝ X := hlcF.2.2
        obtain ⟨f, u, hfu, huA⟩ := geometric_hahn_banach_point_closed hA hclF hx
        exact ⟨f.toLinearMap, u, f.continuous, hfu, fun a ha ↦ le_of_lt (huA a ha)⟩
      rcases hex_sep with ⟨f, α, hfF, hfx, hfA⟩
      have hf_cont : @Continuous X ℝ t _ f := (continuous_linearMap_iff_flc he f).mpr hfF
      obtain ⟨B, _, hx_core, _, hdisj⟩ :=
        (exists_separating_functional_iff he hA).mp ⟨f, α, hf_cont, hfx, hfA⟩
      have hBsub : B ⊆ Aᶜ := fun y hyB hyA ↦ Set.disjoint_left.mp hdisj hyB hyA
      exact algebraicCore_mono hBsub hx_core
  · rintro ⟨hcore, hcl_t⟩
    rw [← @isOpen_compl_iff X A (@flcTopology ℝ X _ _ _ t),
      @isOpen_iff_mem_nhds X (@flcTopology ℝ X _ _ _ t)]
    intro x hx
    have hx_core : x ∈ algebraicCore Aᶜ := hcore.symm ▸ hx
    have hx_int : x ∈ @interior X t Aᶜ := by
      rw [(@IsClosed.isOpen_compl X t A hcl_t).interior_eq]
      exact hx
    obtain ⟨f, α, hf_cont, hfx, hfA⟩ :=
      (exists_separating_functional_iff he hA).mpr
        ⟨Aᶜ, hAc, hx_core, hx_int, disjoint_compl_left⟩
    have hf_contF : @Continuous X ℝ (@flcTopology ℝ X _ _ _ t) _ f :=
      (continuous_linearMap_iff_flc he f).mp hf_cont
    have hopenF : @IsOpen X (@flcTopology ℝ X _ _ _ t) (f ⁻¹' Iio α) :=
      @Continuous.isOpen_preimage X ℝ (@flcTopology ℝ X _ _ _ t) _ f hf_contF
        (Iio α) isOpen_Iio
    have hsub : f ⁻¹' Iio α ⊆ Aᶜ := fun y hy hyA ↦
      (lt_of_lt_of_le hy (hfA y hyA)).false
    exact Filter.mem_of_superset
      (@IsOpen.mem_nhds X (@flcTopology ℝ X _ _ _ t) x _ hopenF hfx) hsub

end Separation

section Examples

/-- The extended norm on `ℝ × ℝ` given by `‖(x, y)‖ = |y|` if `x = 0` and `∞` if `x ≠ 0`. -/
noncomputable def example38Norm1 : ExtendedNorm ℝ (ℝ × ℝ) where
  toFun p := if p.1 = 0 then ENNReal.ofReal |p.2| else ⊤
  map_smul' a p := by
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hp : p.1 = 0
      · simp only [Prod.smul_fst, smul_eq_mul, hp, mul_zero, ↓reduceIte, Prod.smul_snd,
          abs_mul, ENNReal.ofReal_mul (abs_nonneg a)]
        rw [← Real.norm_eq_abs a, ofReal_norm]
      · have hne : a * p.1 ≠ 0 := mul_ne_zero ha hp
        have ha_ne : ‖a‖ₑ ≠ 0 := by simp [ha]
        simp [hp, hne, ENNReal.mul_top ha_ne]
  map_add_le' p q := by
    by_cases hp : p.1 = 0
    · by_cases hq : q.1 = 0
      · simp only [Prod.fst_add, hp, hq, add_zero, ↓reduceIte, Prod.snd_add]
        rw [← ENNReal.ofReal_add (abs_nonneg p.2) (abs_nonneg q.2)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le p.2 q.2)
      · simp [hq]
    · simp [hp]
  eq_zero_of_map_eq_zero' p hp := by
    by_cases hp1 : p.1 = 0
    · simp only [hp1, ↓reduceIte, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hp
      exact Prod.ext hp1 hp
    · simp [hp1] at hp

/-- The discrete extended norm on a vector space `X`: `‖0‖ = 0`, `‖x‖ = ∞` for `x ≠ 0`. -/
noncomputable def discreteExtendedNorm (𝕜 : Type*) (X : Type*) [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] : ExtendedNorm 𝕜 X where
  toFun x := by classical exact if x = 0 then 0 else ⊤
  map_smul' a x := by
    classical
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hx : x = 0
      · simp [hx]
      · have hne : a • x ≠ 0 := smul_ne_zero ha hx
        have ha_ne : ‖a‖ₑ ≠ 0 := by simp [ha]
        simp [hx, hne, ENNReal.mul_top ha_ne]
  map_add_le' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  eq_zero_of_map_eq_zero' x hx := by
    classical
    by_contra hne
    simp [hne] at hx

@[simp]
theorem discreteExtendedNorm_apply {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (x : X) : discreteExtendedNorm 𝕜 X x = by classical exact if x = 0 then 0 else ⊤ :=
  rfl

/-- On `ℝ × ℝ`, `example38Norm1` and `discreteExtendedNorm ℝ (ℝ × ℝ)` induce distinct extended
normed topologies (having different finite subspaces), yet share the same finest locally convex
topology (namely the standard Euclidean topology on `ℝ × ℝ`). -/
theorem example_same_flc_different_elcs :
    example38Norm1.topology ≠ (discreteExtendedNorm ℝ (ℝ × ℝ)).topology ∧
      @flcTopology ℝ (ℝ × ℝ) _ _ _ example38Norm1.topology =
        @flcTopology ℝ (ℝ × ℝ) _ _ _ (discreteExtendedNorm ℝ (ℝ × ℝ)).topology := by
  have hdiff : example38Norm1.topology ≠ (discreteExtendedNorm ℝ (ℝ × ℝ)).topology := by
    intro heq
    have hfin1 : (0, (1 : ℝ)) ∈ example38Norm1.toExtendedSeminorm.finiteSubmodule := by
      simp [example38Norm1, ExtendedSeminorm.mem_finiteSubmodule]
    have hfin2 : (0, (1 : ℝ)) ∉
        (discreteExtendedNorm ℝ (ℝ × ℝ)).toExtendedSeminorm.finiteSubmodule := by
      simp [discreteExtendedNorm, ExtendedSeminorm.mem_finiteSubmodule]
    have hsub_eq :
        @ExtendedLocallyConvex.finiteSubspace ℝ (ℝ × ℝ) _ _ _ example38Norm1.topology =
          @ExtendedLocallyConvex.finiteSubspace ℝ (ℝ × ℝ) _ _ _
            (discreteExtendedNorm ℝ (ℝ × ℝ)).topology := by
      rw [heq]
    rw [example38Norm1.finiteSubspace_eq,
      (discreteExtendedNorm ℝ (ℝ × ℝ)).finiteSubspace_eq] at hsub_eq
    exact hfin2 (hsub_eq ▸ hfin1)
  have hstd_eq : ∀ (N : ExtendedNorm ℝ (ℝ × ℝ)),
      @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology = (inferInstance : TopologicalSpace (ℝ × ℝ)) := by
    intro N
    have hstd_lc : IsLocallyConvexTopology ℝ (ℝ × ℝ) (inferInstance : TopologicalSpace (ℝ × ℝ)) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    have hN_le_std : N.topology ≤ (inferInstance : TopologicalSpace (ℝ × ℝ)) := by
      refine topologicalSpace_le_of_nhds_zero N.toExtendedSeminorm.isTopologicalAddGroup
        inferInstance fun V hV ↦ ?_
      -- On `ℝ × ℝ`, the `N`-ball of small radius lies in `V` because `N` is a definite norm on
      -- finite-dimensional `N.finiteSubmodule`, where all norms are equivalent.
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
      -- Use a finite basis of `N.finiteSubmodule` to bound `‖x‖ ≤ C * (N x).toReal`.
      let S := N.toExtendedSeminorm.finiteSubmodule
      let b := Module.finBasis ℝ S
      have hpos_min : ∃ c : ℝ, 0 < c ∧ ∀ x : S, c * ‖(x : ℝ × ℝ)‖ ≤ (N x.1).toReal := by
        by_cases hS : Subsingleton S
        · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
          have hx0 : x = 0 := Subsingleton.elim x 0
          simp [hx0]
        · -- `S` has a positive lower bound of `N` on the compact unit sphere `{x ∈ S : ‖x‖ = 1}`.
          have hne_sph : ({x : S | ‖(x : ℝ × ℝ)‖ = 1}).Nonempty := by
            have hnt : Nontrivial S := not_subsingleton_iff_nontrivial.mp hS
            obtain ⟨x, hx0⟩ := exists_ne (0 : S)
            have hx_norm : ‖(x : ℝ × ℝ)‖ ≠ 0 := by
              intro h0
              exact hx0 (Subtype.ext (norm_eq_zero.mp h0))
            refine ⟨(‖(x : ℝ × ℝ)‖⁻¹) • x, ?_⟩
            change ‖‖(x : ℝ × ℝ)‖⁻¹ • (x : ℝ × ℝ)‖ = 1
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_norm]
          have hcomp_sph : IsCompact ({x : S | ‖(x : ℝ × ℝ)‖ = 1}) := by
            have hclosed_S : IsClosed (S : Set (ℝ × ℝ)) := S.isClosed_of_finiteDimensional
            have hcomp_prod : IsCompact ((S : Set (ℝ × ℝ)) ∩ Metric.sphere (0 : ℝ × ℝ) 1) :=
              (isCompact_sphere (0 : ℝ × ℝ) 1).inter_left hclosed_S
            have himg : (Subtype.val : S → ℝ × ℝ) ⁻¹'
                ((S : Set (ℝ × ℝ)) ∩ Metric.sphere (0 : ℝ × ℝ) 1) =
                {x : S | ‖(x : ℝ × ℝ)‖ = 1} := by
              ext x; simp
            rw [← himg]
            have hce : Topology.IsClosedEmbedding (Subtype.val : S → ℝ × ℝ) :=
              ⟨⟨Topology.IsInducing.subtypeVal, Subtype.val_injective⟩, by simpa using hclosed_S⟩
            exact hce.isCompact_preimage hcomp_prod
          have hcont_N : Continuous (fun x : S ↦ (N x.1).toReal) := by
            have htri : ∀ x y : S, |(N x.1).toReal - (N y.1).toReal| ≤
                (N (x.1 - y.1)).toReal := fun x y ↦ by
              have h1 : (N x.1).toReal ≤ (N (x.1 - y.1)).toReal + (N y.1).toReal := by
                have := map_add_le_add N.toExtendedSeminorm.toSeminormOnFinite (x - y) y
                rw [sub_add_cancel] at this
                exact this
              have h2 : (N y.1).toReal ≤ (N (y.1 - x.1)).toReal + (N x.1).toReal := by
                have := map_add_le_add N.toExtendedSeminorm.toSeminormOnFinite (y - x) x
                rw [sub_add_cancel] at this
                exact this
              have hrev : (N (y.1 - x.1)).toReal = (N (x.1 - y.1)).toReal := by
                change (N.toExtendedSeminorm (y.1 - x.1)).toReal =
                  (N.toExtendedSeminorm (x.1 - y.1)).toReal
                rw [N.toExtendedSeminorm.map_sub_rev]
              rw [abs_sub_le_iff]
              exact ⟨by linarith, by linarith⟩
            have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : S, (N x.1).toReal ≤ M * ‖(x : ℝ × ℝ)‖ := by
              let e := b.equivFunL
              have hbound_e : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : S, ∀ i, |b.repr x i| ≤ K * ‖(x : ℝ × ℝ)‖ := by
                obtain ⟨K, hK0, hK⟩ := e.toContinuousLinearMap.bound
                refine ⟨K, hK0.le, fun x i ↦ ?_⟩
                have hi : |b.repr x i| ≤ ‖e x‖ := by
                  simpa [e, Real.norm_eq_abs] using norm_le_pi_norm (e x) i
                exact hi.trans (hK x)
              rcases hbound_e with ⟨K, hK0, hK⟩
              refine ⟨K * ∑ i, (N (b i).1).toReal,
                mul_nonneg hK0 (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg), fun x ↦ ?_⟩
              have hrepr : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
              have hsum_le : ∀ (s : Finset (Fin (Module.finrank ℝ S)))
                  (g : Fin (Module.finrank ℝ S) → S),
                  N.toExtendedSeminorm.toSeminormOnFinite (∑ i ∈ s, g i) ≤
                    ∑ i ∈ s, N.toExtendedSeminorm.toSeminormOnFinite (g i) := by
                classical
                intro s g
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha]
                  exact (map_add_le_add _ _ _).trans (add_le_add_right ih _)
              calc (N x.1).toReal =
                    N.toExtendedSeminorm.toSeminormOnFinite (∑ i, b.repr x i • b i) := by
                      rw [← hrepr]; rfl
                _ ≤ ∑ i, N.toExtendedSeminorm.toSeminormOnFinite (b.repr x i • b i) :=
                    hsum_le _ _
                _ = ∑ i, |b.repr x i| * (N (b i).1).toReal := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [map_smul_eq_mul, Real.norm_eq_abs]; rfl
                _ ≤ ∑ i, (K * ‖(x : ℝ × ℝ)‖) * (N (b i).1).toReal :=
                    Finset.sum_le_sum fun i _ ↦
                      mul_le_mul_of_nonneg_right (hK x i) ENNReal.toReal_nonneg
                _ = (K * ∑ i, (N (b i).1).toReal) * ‖(x : ℝ × ℝ)‖ := by
                    rw [← Finset.mul_sum]; ring
            rcases hbound with ⟨M, hM0, hM⟩
            rw [Metric.continuous_iff]
            intro x ε hε
            refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
            rw [Real.dist_eq]
            calc |(N y.1).toReal - (N x.1).toReal| ≤ (N (y.1 - x.1)).toReal := htri y x
              _ ≤ M * ‖(y - x : S).1‖ := hM (y - x)
              _ < (M + 1) * (ε / (M + 1)) := by
                  have hdist : ‖(y - x : S).1‖ < ε / (M + 1) := by
                    simpa [Subtype.dist_eq, dist_eq_norm] using hy
                  have hnn : 0 ≤ ‖(y - x : S).1‖ := norm_nonneg _
                  nlinarith
              _ = ε := mul_div_cancel₀ ε (by linarith)
          obtain ⟨x₀, hx₀_sph, hx₀_min⟩ := hcomp_sph.exists_isMinOn hne_sph hcont_N.continuousOn
          have hx₀_ne : x₀.1 ≠ 0 := by
            intro h0
            simp [h0] at hx₀_sph
          have hc_pos : 0 < (N x₀.1).toReal :=
            ENNReal.toReal_pos (fun h0 ↦ hx₀_ne (N.eq_zero_of_map_eq_zero h0)) x₀.2.ne
          refine ⟨(N x₀.1).toReal, hc_pos, fun x ↦ ?_⟩
          by_cases hx0 : x.1 = 0
          · simp [hx0]
          · have hnx_pos : 0 < ‖(x : ℝ × ℝ)‖ := norm_pos_iff.mpr hx0
            let u : S := (‖(x : ℝ × ℝ)‖⁻¹) • x
            have hu_sph : u ∈ {z : S | ‖(z : ℝ × ℝ)‖ = 1} := by
              change ‖‖(x : ℝ × ℝ)‖⁻¹ • (x : ℝ × ℝ)‖ = 1
              rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx_pos.ne']
            have hle_u : (N x₀.1).toReal ≤ (N u.1).toReal := hx₀_min hu_sph
            have hNu : (N u.1).toReal = ‖(x : ℝ × ℝ)‖⁻¹ * (N x.1).toReal := by
              change (N.toExtendedSeminorm (‖(x : ℝ × ℝ)‖⁻¹ • x.1)).toReal = _
              rw [N.toExtendedSeminorm.map_smul_eq_mul, ENNReal.toReal_mul, toReal_eNorm,
                norm_inv, norm_norm]
              rfl
            rw [hNu] at hle_u
            have hmul := mul_le_mul_of_nonneg_right hle_u hnx_pos.le
            rwa [mul_comm (‖(x : ℝ × ℝ)‖⁻¹), mul_assoc,
              inv_mul_cancel₀ hnx_pos.ne', mul_one] at hmul
      rcases hpos_min with ⟨c, hc_pos, hc⟩
      refine Filter.mem_of_superset
        ((N.toExtendedSeminorm.hasBasis_nhds_zero).mem_of_mem
          (ENNReal.ofReal_pos.mpr (mul_pos hc_pos hr_pos)))
        fun x hx ↦ hr_sub ?_
      rw [ExtendedSeminorm.mem_ball_zero] at hx
      have hx_fin : x ∈ S := lt_of_lt_of_le hx ENNReal.ofReal_ne_top.lt_top.le
      have hNx_lt : (N x).toReal < c * r := by
        have hlt := (ENNReal.toReal_lt_toReal hx_fin.ne ENNReal.ofReal_ne_top).mpr hx
        simpa [ENNReal.toReal_ofReal (mul_pos hc_pos hr_pos).le] using hlt
      have hnorm_lt : ‖x‖ < r := by
        have h1 := hc ⟨x, hx_fin⟩
        nlinarith
      simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt
    have hflc_le_std : @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology ≤
        (inferInstance : TopologicalSpace (ℝ × ℝ)) :=
      @flcTopology_le_of_le ℝ (ℝ × ℝ) _ _ _ _ _ N.topology _ hstd_lc hN_le_std
    have hstd_le_flc : (inferInstance : TopologicalSpace (ℝ × ℝ)) ≤
        @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology := by
      have hlcF := @flcTopology_isLocallyConvex ℝ (ℝ × ℝ) _ _ _ _ _ N.topology
      have hline1 : @Continuous ℝ (ℝ × ℝ) _ (@flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology)
          (fun a : ℝ ↦ a • ((1 : ℝ), (0 : ℝ))) := by
        let _ : TopologicalSpace (ℝ × ℝ) := @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology
        have _ : ContinuousSMul ℝ (ℝ × ℝ) := hlcF.2.1
        exact continuous_id.smul continuous_const
      have hline2 : @Continuous ℝ (ℝ × ℝ) _ (@flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology)
          (fun b : ℝ ↦ b • ((0 : ℝ), (1 : ℝ))) := by
        let _ : TopologicalSpace (ℝ × ℝ) := @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology
        have _ : ContinuousSMul ℝ (ℝ × ℝ) := hlcF.2.1
        exact continuous_id.smul continuous_const
      refine topologicalSpace_le_of_nhds_zero inferInstance hlcF.1 fun V hV ↦ ?_
      have hadd_mem : ∃ W ∈ @nhds (ℝ × ℝ) (@flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology) 0,
          W + W ⊆ V := by
        let _ : TopologicalSpace (ℝ × ℝ) := @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology
        have _ : IsTopologicalAddGroup (ℝ × ℝ) := hlcF.1
        obtain ⟨W, hW, hWV⟩ := exists_nhds_zero_half hV
        exact ⟨W, hW, fun z ⟨a, ha, b, hb, hab⟩ ↦ hab ▸ hWV a ha b hb⟩
      rcases hadd_mem with ⟨W, hW, hWV⟩
      have h1 : (fun a : ℝ ↦ a • ((1 : ℝ), (0 : ℝ))) ⁻¹' W ∈ 𝓝 (0 : ℝ) := by
        let _ : TopologicalSpace (ℝ × ℝ) := @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology
        exact hline1.continuousAt.preimage_mem_nhds (by simpa using hW)
      have h2 : (fun b : ℝ ↦ b • ((0 : ℝ), (1 : ℝ))) ⁻¹' W ∈ 𝓝 (0 : ℝ) := by
        let _ : TopologicalSpace (ℝ × ℝ) := @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology
        exact hline2.continuousAt.preimage_mem_nhds (by simpa using hW)
      have hprod_mem : ((fun a : ℝ ↦ a • ((1 : ℝ), (0 : ℝ))) ⁻¹' W) ×ˢ
          ((fun b : ℝ ↦ b • ((0 : ℝ), (1 : ℝ))) ⁻¹' W) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod h1 h2
      refine Filter.mem_of_superset hprod_mem fun p hp ↦ ?_
      have hp_eq : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hp_eq]
      exact hWV ⟨_, hp.1, _, hp.2, rfl⟩
    exact le_antisymm hflc_le_std hstd_le_flc
  exact ⟨hdiff, by rw [hstd_eq example38Norm1, hstd_eq (discreteExtendedNorm ℝ (ℝ × ℝ))]⟩

/-- On `ℝ × ℝ` with the extended norm `‖(x, y)‖ = |x|` if `y = 0` and `∞` if `y ≠ 0`, the strip
`A = {(x, y) : |y| < 1}` is balanced, convex, absorbing, and closed in `(ℝ × ℝ, τ)`, yet not
closed in `(ℝ × ℝ, τ_F)`. -/
theorem example_closed_convex_not_flc_closed :
    let N : ExtendedNorm ℝ (ℝ × ℝ) :=
      { toFun := fun p ↦ if p.2 = 0 then ENNReal.ofReal |p.1| else ⊤
        map_smul' := fun a p ↦ by
          by_cases ha : a = 0
          · simp [ha]
          · by_cases hp : p.2 = 0
            · simp only [Prod.smul_snd, smul_eq_mul, hp, mul_zero, ↓reduceIte, Prod.smul_fst,
                abs_mul, ENNReal.ofReal_mul (abs_nonneg a)]
              rw [← Real.norm_eq_abs a, ofReal_norm]
            · have hne : a * p.2 ≠ 0 := mul_ne_zero ha hp
              have ha_ne : ‖a‖ₑ ≠ 0 := by simp [ha]
              simp [hp, hne, ENNReal.mul_top ha_ne]
        map_add_le' := fun p q ↦ by
          by_cases hp : p.2 = 0
          · by_cases hq : q.2 = 0
            · simp only [Prod.snd_add, hp, hq, add_zero, ↓reduceIte, Prod.fst_add]
              rw [← ENNReal.ofReal_add (abs_nonneg p.1) (abs_nonneg q.1)]
              exact ENNReal.ofReal_le_ofReal (abs_add_le p.1 q.1)
            · simp [hq]
          · simp [hp]
        eq_zero_of_map_eq_zero' := fun p hp ↦ by
          by_cases hp2 : p.2 = 0
          · simp only [hp2, ↓reduceIte, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hp
            exact Prod.ext hp hp2
          · simp [hp2] at hp }
    let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| < 1}
    Balanced ℝ A ∧ Convex ℝ A ∧ Absorbent ℝ A ∧
      @IsClosed (ℝ × ℝ) N.topology A ∧
        ¬ @IsClosed (ℝ × ℝ) (@flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology) A := by
  intro N A
  have hbal : Balanced ℝ A := by
    rintro a ha _ ⟨p, hp, rfl⟩
    change |a * p.2| < 1
    rw [abs_mul]
    rw [Real.norm_eq_abs] at ha
    calc |a| * |p.2| ≤ 1 * |p.2| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ = |p.2| := one_mul _
      _ < 1 := hp
  have hconv : Convex ℝ A := by
    intro p hp q hq a b ha hb hab
    change |a * p.2 + b * q.2| < 1
    have hp2 : |p.2| < 1 := hp
    have hq2 : |q.2| < 1 := hq
    calc |a * p.2 + b * q.2| ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
      _ = a * |p.2| + b * |q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          by_cases ha0 : a = 0
          · subst ha0
            have hb1 : b = 1 := by linarith
            subst hb1
            linarith
          · by_cases hb0 : b = 0
            · subst hb0
              have ha1 : a = 1 := by linarith
              subst ha1
              linarith
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
              nlinarith
      _ = 1 := by linarith
  have habs : Absorbent ℝ A := by
    rw [absorbent_iff_eventually_nhdsNE_zero]
    intro p
    have hpos : (0 : ℝ) < (|p.2| + 1)⁻¹ := inv_pos.mpr (by positivity)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hpos)] with c hc
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc
    change |c * p.2| < 1
    rw [abs_mul]
    calc |c| * |p.2| ≤ |c| * (|p.2| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
      _ < (|p.2| + 1)⁻¹ * (|p.2| + 1) := mul_lt_mul_of_pos_right hc (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hcl_N : @IsClosed (ℝ × ℝ) N.topology A := by
    rw [← @isOpen_compl_iff (ℝ × ℝ) A N.topology, @isOpen_iff_mem_nhds (ℝ × ℝ) N.topology]
    intro p hp
    refine Filter.mem_of_superset
      ((N.toExtendedSeminorm.hasBasis_nhds p).mem_of_mem zero_lt_one) fun q hq ↦ ?_
    change N (q - p) < 1 at hq
    have hqp2 : q.2 = p.2 := by
      by_contra hne
      have hsub : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr hne
      have htop : N (q - p) = ⊤ := by
        change (if (q - p).2 = 0 then ENNReal.ofReal |(q - p).1| else ⊤) = ⊤
        simp [hsub]
      rw [htop] at hq
      exact hq.not_ge le_top
    change ¬ |q.2| < 1
    rwa [hqp2]
  have hnot_clF : ¬ @IsClosed (ℝ × ℝ) (@flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology) A := by
    intro hclF
    have hlcF := @flcTopology_isLocallyConvex ℝ (ℝ × ℝ) _ _ _ _ _ N.topology
    have hcont_line : @Continuous ℝ (ℝ × ℝ) _ (@flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology)
        (fun t : ℝ ↦ (0, t)) := by
      let _ : TopologicalSpace (ℝ × ℝ) := @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology
      have _ : IsTopologicalAddGroup (ℝ × ℝ) := hlcF.1
      have _ : ContinuousSMul ℝ (ℝ × ℝ) := hlcF.2.1
      have heq : (fun t : ℝ ↦ (0, t)) = (fun t : ℝ ↦ t • ((0 : ℝ), (1 : ℝ))) := by
        ext t <;> simp
      rw [heq]
      exact continuous_id.smul continuous_const
    have hcl_pre : IsClosed ((fun t : ℝ ↦ (0, t)) ⁻¹' A) := by
      let _ : TopologicalSpace (ℝ × ℝ) := @flcTopology ℝ (ℝ × ℝ) _ _ _ N.topology
      exact hclF.preimage hcont_line
    have hpre_eq : (fun t : ℝ ↦ (0, t)) ⁻¹' A = Ioo (-1 : ℝ) 1 := by
      ext t
      simp [A, abs_lt]
    rw [hpre_eq] at hcl_pre
    have h1_mem : (1 : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      exact right_mem_Icc.mpr (by norm_num)
    rw [hcl_pre.closure_eq] at h1_mem
    exact (lt_irrefl (1 : ℝ)) h1_mem.2
  exact ⟨hbal, hconv, habs, hcl_N, hnot_clF⟩

end Examples

end ExtendedLocallyConvex

end Papers.arxiv_2208_00389
