module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wnuk, "A Short Note on Compact
   Embeddings of Reproducing Kernel Hilbert Spaces in $L^2$ and Infinite-variate Function
   Approximation", arXiv:2206.07432, https://arxiv.org/abs/2206.07432. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07432.InfiniteVariateEmbedding
public import Papers.arxiv_2206_07432.WeightedSequence

import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2206_07432.CompactEmbedding
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Witness Helpers and Zero-Atom Counterexample Space for Section 2

Supporting discrete $L^2$ separability and infinite-dimensionality lemmas together with the
zero-at-$0$ antipodal RKHS `ZeroAtomSpace` and counterexample weights `zeroAtomCounterGamma` used
in `Papers.arxiv_2206_07432.AnovaWitnesses`.

## Main declarations

* `lpToDiscreteWeightedL2Equiv`, `not_finiteDimensional_of_orthogonal_nonzero`,
  `not_finiteDimensional_lp_of_disjoint`, `separableSpace_lp_two_subtype_pi`,
  `isFiniteMeasure_infiniteDomainMeasure_discrete`
* `zeroAtomWeight`, `zeroAtomMeasure`, `zeroAtomKernel`, `posSemidef_zeroAtomKernel`,
  `ZeroAtomSpace`, `zeroAtomEquivLp`, `zeroAtom_memLp`, `isAnovaKernel_zeroAtom`,
  `isCompactOperator_rkhsToL2CLM_zeroAtom`, `injective_rkhsToL2CLM_zeroAtom`,
  `pos_opNorm_rkhsToL2CLM_zeroAtom`, `zeroAtomCounterGamma`, `zeroAtomCounterEnum`
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology ContinuousLinearMap Filter MeasureTheory RKHS Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology lp Papers.arxiv_2206_07432

/-! ### 0. Discrete Weighted $L^2$ and Subtype Product $L^2$ Helpers -/

section DiscreteHelpers

/-- Equiv between `ℕ` and `activeSubsets γ` induced by singleton bijection. -/
def singletonEquivActive (γ : Finset ℕ → ℝ)
    (hbij : BijOn (fun n : ℕ ↦ ({n} : Finset ℕ)) univ (activeSubsets γ)) :
    ℕ ≃ activeSubsets γ :=
  Equiv.ofBijective (fun n : ℕ ↦ (⟨{n}, hbij.mapsTo (mem_univ n)⟩ : activeSubsets γ))
    ⟨fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h),
     fun u ↦ by
       obtain ⟨n, -, hn⟩ := hbij.surjOn u.2
       exact ⟨n, Subtype.ext hn⟩⟩

/-- Evaluation of `singletonEquivActive`. -/
theorem singletonEquivActive_apply (γ : Finset ℕ → ℝ)
    (hbij : BijOn (fun n : ℕ ↦ ({n} : Finset ℕ)) univ (activeSubsets γ)) (n : ℕ) :
    singletonEquivActive γ hbij n = ⟨{n}, hbij.mapsTo (mem_univ n)⟩ := by
  rfl

/-- Isometric equivalence between `ℓ²(α)` and `L²` of a strictly positive discrete measure. -/
def lpToDiscreteWeightedL2Equiv {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (w : α → ℝ) (hw : ∀ a : α, 0 < w a) :
    lp (fun _ : α ↦ ℝ) 2 ≃ₗᵢ[ℝ]
      Lp ℝ 2 (Measure.count.withDensity (fun a : α ↦ ENNReal.ofReal (w a))) := by
  let μ := Measure.count.withDensity (fun a : α ↦ ENNReal.ofReal (w a))
  have hlint : ∀ f : α → ℝ≥0∞, ∫⁻ a, f a ∂μ = ∑' a : α, ENNReal.ofReal (w a) * f a := fun f ↦ by
    dsimp only [μ]
    rw [lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
      lintegral_count]
    rfl
  have hmem_of_lp : ∀ u : lp (fun _ : α ↦ ℝ) 2,
      MemLp (fun a : α ↦ u a / Real.sqrt (w a)) 2 μ := by
    intro u
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable, Integrable,
      and_iff_right Measurable.of_discrete.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm,
      hlint, lt_top_iff_ne_top]
    have hlp := (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hsum : Summable (fun a : α ↦ w a * (u a / Real.sqrt (w a)) ^ 2) :=
      hlp.congr fun a ↦ by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt (hw a).le, mul_div_cancel₀ _ (hw a).ne']
    have heq : (fun a : α ↦ ENNReal.ofReal (w a) * ‖(u a / Real.sqrt (w a)) ^ 2‖ₑ) =
        fun a : α ↦ ENNReal.ofReal (w a * (u a / Real.sqrt (w a)) ^ 2) := funext fun a ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (hw a).le]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ mul_nonneg (hw a).le (sq_nonneg _)) hsum]
    exact ENNReal.ofReal_ne_top
  let L : lp (fun _ : α ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u ↦ (hmem_of_lp u).toLp (fun a : α ↦ u a / Real.sqrt (w a))
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem_of_lp (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem_of_lp u).toLp _) ((hmem_of_lp v).toLp _),
          (hmem_of_lp u).coeFn_toLp, (hmem_of_lp v).coeFn_toLp] with a huv hadd hu hv
        rw [huv, lp.coeFn_add, Pi.add_apply, add_div, hadd, Pi.add_apply, hu, hv]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem_of_lp (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem_of_lp u).toLp _), (hmem_of_lp u).coeFn_toLp] with a hcu hsmul hu
        rw [hcu, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
          hsmul, Pi.smul_apply, smul_eq_mul, hu]
      norm_map' := fun u ↦ by
        refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
        change ‖(hmem_of_lp u).toLp (fun a : α ↦ u a / Real.sqrt (w a))‖ ^ 2 = ‖u‖ ^ 2
        have hrpow := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
        have hnorm_sq : ‖(hmem_of_lp u).toLp (fun a : α ↦ u a / Real.sqrt (w a))‖ ^ 2 =
            ∫ a, (u a / Real.sqrt (w a)) ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(hmem_of_lp u).coeFn_toLp] with a ha
          rw [ha, RCLike.inner_apply, conj_trivial, sq]
        rw [hnorm_sq, hrpow]
        have h1 : ENNReal.ofReal (∫ a, (u a / Real.sqrt (w a)) ^ 2 ∂μ) =
            ENNReal.ofReal (∑' a : α, ‖u a‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hmem_of_lp u).integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _),
            hlint, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (by
              have hlp := (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp)]
          refine tsum_congr fun a ↦ ?_
          rw [← ENNReal.ofReal_mul (hw a).le]
          congr 1
          rw [div_pow, Real.sq_sqrt (hw a).le, mul_div_cancel₀ _ (hw a).ne',
            Real.norm_eq_abs, sq_abs]
        rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), h1,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] }
  refine LinearIsometryEquiv.ofSurjective L fun F ↦ ?_
  have hsq : Integrable (fun a : α ↦ ((F : α → ℝ) a) ^ 2) μ := (Lp.memLp F).integrable_sq
  have hfin : (∫⁻ a, ‖((F : α → ℝ) a) ^ 2‖ₑ ∂μ) < ⊤ := hsq.2
  rw [hlint, lt_top_iff_ne_top] at hfin
  have hsum : Summable (fun a : α ↦ ((F : α → ℝ) a * Real.sqrt (w a)) ^ 2) :=
    (ENNReal.summable_toReal hfin).congr fun a ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
        ← ENNReal.ofReal_mul (hw a).le,
        ENNReal.toReal_ofReal (mul_nonneg (hw a).le (sq_nonneg _)),
        mul_pow, Real.sq_sqrt (hw a).le, mul_comm]
  let u : lp (fun _ : α ↦ ℝ) 2 :=
    ⟨fun a : α ↦ (F : α → ℝ) a * Real.sqrt (w a), memℓp_gen (hsum.congr fun a ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])⟩
  refine ⟨u, Lp.ext ?_⟩
  filter_upwards [(hmem_of_lp u).coeFn_toLp] with a ha
  change ((hmem_of_lp u).toLp (fun b : α ↦ u b / Real.sqrt (w b)) : α → ℝ) a = (F : α → ℝ) a
  rw [ha]
  dsimp only [u]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hw a)).ne'

/-- Any real inner-product space admitting an infinite pairwise orthogonal family of nonzero vectors
is infinite-dimensional. -/
theorem not_finiteDimensional_of_orthogonal_nonzero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℕ → E) (hv_ne : ∀ n : ℕ, v n ≠ 0)
    (hv_orth : ∀ {m n : ℕ}, m ≠ n → ⟪v m, v n⟫_ℝ = 0) :
    ¬ FiniteDimensional ℝ E := by
  intro hfin
  let w : ℕ → E := fun n ↦ ‖v n‖⁻¹ • v n
  have hw_ortho : Orthonormal ℝ w := by
    refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
    · dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]
    · dsimp only [w]
      rw [real_inner_smul_left, real_inner_smul_right, hv_orth hmn, mul_zero, mul_zero]
  have hfin_nat : Finite ℕ := hw_ortho.linearIndependent.finite
  exact not_finite ℕ

/-- `Lp ℝ 2 ν` is infinite-dimensional whenever `ν` admits an infinite sequence of pairwise
disjoint measurable sets of strictly positive finite measure. -/
theorem not_finiteDimensional_lp_of_disjoint {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (S : ℕ → Set α) (hS_meas : ∀ n : ℕ, MeasurableSet (S n))
    (hS_disj : ∀ {m n : ℕ}, m ≠ n → Disjoint (S m) (S n)) (hS_pos : ∀ n : ℕ, 0 < ν (S n))
    (hS_fin : ∀ n : ℕ, ν (S n) ≠ ⊤) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 ν) := by
  let v : ℕ → Lp ℝ 2 ν := fun n ↦ indicatorConstLp 2 (hS_meas n) (hS_fin n) (1 : ℝ)
  refine not_finiteDimensional_of_orthogonal_nonzero v (fun n h0 ↦ ?_) (fun {m n} hmn ↦ ?_)
  · have hnorm : ‖v n‖ = 0 := by rw [h0, norm_zero]
    dsimp only [v] at hnorm
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, measureReal_def,
      Real.sqrt_eq_zero ENNReal.toReal_nonneg] at hnorm
    have h0' : ν (S n) = 0 := (ENNReal.toReal_eq_zero_iff (ν (S n))).mp hnorm |>.resolve_right
      (hS_fin n)
    exact (hS_pos n).ne' h0'
  · dsimp only [v]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hμs := hS_fin m)
      (hμt := hS_fin n)]
    simp [(hS_disj hmn).inter_eq]

/-- `Lp ℝ 2 ν` is separable for any finite measure `ν` on a subtype of `ℕ → Ω` when `Ω` is
countable and discrete. -/
theorem separableSpace_lp_two_subtype_pi {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (X : Set (ℕ → Ω)) (ν : Measure X) [IsFiniteMeasure ν] :
    SeparableSpace (Lp ℝ 2 ν) := by
  let cyl : (n : ℕ) → (Fin n → Ω) → Set (ℕ → Ω) := fun n f ↦ {x | ∀ i : Fin n, x i.1 = f i}
  let C : Set (Set (ℕ → Ω)) := insert ∅ (range fun p : Σ n : ℕ, (Fin n → Ω) ↦ cyl p.1 p.2)
  have hC_count : C.Countable := (countable_range _).insert ∅
  have hC_pi : IsPiSystem C := by
    rintro s hs t ht ⟨x, hxs, hxt⟩
    rcases hs with rfl | ⟨⟨n, f⟩, rfl⟩
    · exact False.elim hxs
    rcases ht with rfl | ⟨⟨m, g⟩, rfl⟩
    · exact False.elim hxt
    refine Or.inr ⟨⟨max n m, fun i ↦ x i.1⟩, ?_⟩
    ext y
    refine ⟨fun hy ↦ ?_, fun ⟨hys, hyt⟩ i ↦ ?_⟩
    · refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hy' := hy ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_max_left n m)⟩
        exact hy'.trans (hxs i)
      · have hy' := hy ⟨j.1, Nat.lt_of_lt_of_le j.2 (le_max_right n m)⟩
        exact hy'.trans (hxt j)
    · by_cases hin : i.1 < n
      · exact (hys ⟨i.1, hin⟩).trans (hxs ⟨i.1, hin⟩).symm
      · have hlt : i.1 < max n m := i.2
        have him : i.1 < m := (lt_max_iff.mp hlt).resolve_left hin
        exact (hyt ⟨i.1, him⟩).trans (hxt ⟨i.1, him⟩).symm
  have hC_meas : ∀ s ∈ C, MeasurableSet s := by
    rintro s (rfl | ⟨⟨n, f⟩, rfl⟩)
    · exact MeasurableSet.empty
    · have hcyl : cyl n f = ⋂ i : Fin n, (fun x : ℕ → Ω ↦ x i.1) ⁻¹' {f i} := by
        ext x; simp [cyl]
      dsimp only
      rw [hcyl]
      exact MeasurableSet.iInter fun i ↦
        (measurable_pi_apply i.1) (MeasurableSet.singleton (f i))
  have hC_gen : (inferInstance : MeasurableSpace (ℕ → Ω)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hC_meas)
    change (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → Ω ↦ x k) inferInstance) ≤ _
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨A, _, rfl⟩
    have hpre : (fun x : ℕ → Ω ↦ x k) ⁻¹' A =
        ⋃ (ω : Ω) (_ : ω ∈ A), ⋃ (f : Fin (k + 1) → Ω)
          (_ : f ⟨k, Nat.lt_succ_self k⟩ = ω), cyl (k + 1) f := by
      ext x
      simp only [mem_preimage, mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ⟨x k, hx, fun i ↦ x i.1, rfl, fun _ ↦ rfl⟩, ?_⟩
      rintro ⟨ω, hω, f, hfω, hxf⟩
      have hxk : x k = ω := (hxf ⟨k, Nat.lt_succ_self k⟩).trans hfω
      rwa [hxk]
    rw [hpre]
    refine MeasurableSet.iUnion fun ω ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun f ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨⟨k + 1, f⟩, rfl⟩)
  let CX : Set (Set X) := (fun s ↦ Subtype.val ⁻¹' s) '' C
  have hCX_count : CX.Countable := hC_count.image _
  have hCX_pi : IsPiSystem CX := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ ⟨x, hxs, hxt⟩
    exact ⟨s ∩ t, hC_pi s hs t ht ⟨x.1, hxs, hxt⟩, rfl⟩
  have hCX_gen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom CX := by
    change MeasurableSpace.comap Subtype.val (inferInstance : MeasurableSpace (ℕ → Ω)) = _
    rw [hC_gen, MeasurableSpace.comap_generateFrom]
  have hCX_meas : ∀ s : Set X, s ∈ CX → MeasurableSet s := by
    rintro _ ⟨t, ht, rfl⟩
    exact measurable_subtype_coe (hC_meas t ht)
  have huniv_CX : univ ∈ CX := by
    refine ⟨cyl 0 Fin.elim0, Or.inr ⟨⟨0, Fin.elim0⟩, rfl⟩, ?_⟩
    ext x
    simp [cyl]
  let S : Set (Lp ℝ 2 ν) :=
    range fun s : CX ↦ indicatorConstLp 2 (hCX_meas s.1 s.2) (measure_ne_top ν s.1) (1 : ℝ)
  have hS_count : S.Countable := by
    have : Countable CX := hCX_count.to_subtype
    exact countable_range _
  let M : Submodule ℝ (Lp ℝ 2 ν) := (Submodule.span ℝ S).topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℝ 2 ν)) := isClosed_closure
  have hM_meas : ∀ (s : Set X) (hs : MeasurableSet s),
      indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ) ∈ M := by
    intro s hs
    refine MeasurableSpace.induction_on_inter hCX_gen hCX_pi ?_ ?_ ?_ ?_ s hs
    · have h0 : indicatorConstLp 2 MeasurableSet.empty (measure_ne_top ν ∅) (1 : ℝ) =
          (0 : Lp ℝ 2 ν) := by
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.empty)
            (hμs := measure_ne_top ν ∅) (c := (1 : ℝ)),
          Lp.coeFn_zero ℝ 2 ν] with x hx h0
        rw [hx, h0]
        simp
      rw [h0]
      exact M.zero_mem
    · intro t ht
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
    · intro t htm htM
      have huniv_mem : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν univ) (1 : ℝ) ∈ M :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨univ, huniv_CX⟩, rfl⟩)
      have hcompl :
          indicatorConstLp 2 htm.compl (measure_ne_top ν tᶜ) (1 : ℝ) =
            indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν univ) (1 : ℝ) -
              indicatorConstLp 2 htm (measure_ne_top ν t) (1 : ℝ) := by
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := htm.compl)
            (hμs := measure_ne_top ν tᶜ) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
            (hμs := measure_ne_top ν univ) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := htm) (hμs := measure_ne_top ν t) (c := (1 : ℝ)),
          Lp.coeFn_sub (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν univ) (1 : ℝ))
            (indicatorConstLp 2 htm (measure_ne_top ν t) (1 : ℝ))] with x hxc hxu hxt hsub
        rw [hxc, hsub, Pi.sub_apply, hxu, hxt]
        by_cases hx : x ∈ t <;> simp [hx]
      rw [hcompl]
      exact M.sub_mem huniv_mem htM
    · intro f hf_disj hfm hfM
      let g : ℕ → Lp ℝ 2 ν := fun N ↦
        ∑ i ∈ Finset.range N, indicatorConstLp 2 (hfm i) (measure_ne_top ν (f i)) (1 : ℝ)
      have hg_mem : ∀ N : ℕ, g N ∈ M := fun N ↦ M.sum_mem fun i _ ↦ hfM i
      have hcoe_sum : ∀ K : ℕ,
          (⇑(g K) : X → ℝ) =ᵐ[ν] fun x ↦
            ∑ i ∈ Finset.range K,
              ⇑(indicatorConstLp 2 (hfm i) (measure_ne_top ν (f i)) (1 : ℝ)) x := by
        intro K
        induction K with
        | zero =>
          filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
          dsimp only [g]
          rw [Finset.sum_range_zero, hx]
          simp
        | succ k ih =>
          filter_upwards [ih, Lp.coeFn_add (g k)
            (indicatorConstLp 2 (hfm k) (measure_ne_top ν (f k)) (1 : ℝ))] with x hxk hadd
          dsimp only [g]
          rw [Finset.sum_range_succ]
          change ⇑(g k + indicatorConstLp 2 (hfm k) (measure_ne_top ν (f k)) (1 : ℝ)) x =
            ∑ i ∈ Finset.range (k + 1),
              ⇑(indicatorConstLp 2 (hfm i) (measure_ne_top ν (f i)) (1 : ℝ)) x
          rw [hadd, Pi.add_apply, hxk, Finset.sum_range_succ]
      have hsum_meas : Summable (fun i : ℕ ↦ (ν (f i)).toReal) := by
        have hsum_enn : (∑' i : ℕ, ν (f i)) = ν (⋃ i, f i) :=
          (measure_iUnion hf_disj hfm).symm
        have hne_top : (∑' i : ℕ, ν (f i)) ≠ ⊤ := by
          rw [hsum_enn]
          exact measure_ne_top ν _
        exact ENNReal.summable_toReal hne_top
      have htend_tail : Tendsto (fun N : ℕ ↦ ∑' i : ℕ, (ν (f (i + N))).toReal) atTop (𝓝 0) := by
        have htend_sum := hsum_meas.hasSum.tendsto_sum_nat
        have hsub : (fun N : ℕ ↦ ∑' i : ℕ, (ν (f (i + N))).toReal) =
            fun N : ℕ ↦ (∑' i : ℕ, (ν (f i)).toReal) - ∑ i ∈ Finset.range N, (ν (f i)).toReal :=
          funext fun N ↦ by
            rw [← hsum_meas.sum_add_tsum_nat_add N, add_sub_cancel_left]
        rw [hsub]
        have hlim := (tendsto_const_nhds (x := ∑' i : ℕ, (ν (f i)).toReal)).sub htend_sum
        rwa [sub_self] at hlim
      have htend_g : Tendsto g atTop
          (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top ν _) (1 : ℝ))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev := (Metric.tendsto_atTop.mp htend_tail) (ε ^ 2) (sq_pos_of_pos hε)
        obtain ⟨N₀, hN₀⟩ := hev
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [dist_eq_norm, norm_sub_rev]
        have hdiff : indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top ν _) (1 : ℝ) -
            g N = indicatorConstLp 2 (MeasurableSet.iUnion fun i ↦ hfm (i + N))
              (measure_ne_top ν _) (1 : ℝ) := by
          refine Lp.ext ?_
          have hcoe_all : ∀ i : ℕ,
              ⇑(indicatorConstLp 2 (hfm i) (measure_ne_top ν (f i)) (1 : ℝ)) =ᵐ[ν]
                (f i).indicator (fun _ ↦ (1 : ℝ)) :=
            fun i ↦ indicatorConstLp_coeFn
          have hae_all : ∀ᵐ x ∂ν, ∀ i : ℕ,
              ⇑(indicatorConstLp 2 (hfm i) (measure_ne_top ν (f i)) (1 : ℝ)) x =
                (f i).indicator (fun _ ↦ (1 : ℝ)) x :=
            ae_all_iff.mpr hcoe_all
          filter_upwards [Lp.coeFn_sub
            (indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top ν _) (1 : ℝ)) (g N),
            indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.iUnion hfm)
              (hμs := measure_ne_top ν _) (c := (1 : ℝ)),
            hcoe_sum N,
            indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.iUnion fun i ↦ hfm (i + N))
              (hμs := measure_ne_top ν _) (c := (1 : ℝ)),
            hae_all] with x hsub hxU hxg hxtall hxall
          rw [hsub, Pi.sub_apply, hxU, hxg, hxtall]
          have hsum_ind :
              (∑ i ∈ Finset.range N,
                ⇑(indicatorConstLp 2 (hfm i) (measure_ne_top ν (f i)) (1 : ℝ)) x) =
                ∑ i ∈ Finset.range N, (f i).indicator (fun _ ↦ (1 : ℝ)) x :=
            Finset.sum_congr rfl fun i _ ↦ hxall i
          rw [hsum_ind]
          by_cases hx_all : ∃ i, x ∈ f i
          · obtain ⟨i₀, hi₀⟩ := hx_all
            have huniq : ∀ j, x ∈ f j → j = i₀ := fun j hj ↦ by
              by_contra hne
              exact (hf_disj hne).le_bot ⟨hj, hi₀⟩
            have hLHS1 : (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) x = 1 :=
              Set.indicator_of_mem (mem_iUnion.mpr ⟨i₀, hi₀⟩) _
            by_cases hi₀N : i₀ < N
            · have hsum1 : (∑ i ∈ Finset.range N, (f i).indicator (fun _ ↦ (1 : ℝ)) x) = 1 := by
                rw [Finset.sum_eq_single i₀]
                · exact Set.indicator_of_mem hi₀ _
                · intro j _ hji
                  exact Set.indicator_of_notMem (fun hj ↦ hji (huniq j hj)) _
                · intro hnot
                  exact False.elim (hnot (Finset.mem_range.mpr hi₀N))
              have htail0 : (⋃ i, f (i + N)).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
                refine Set.indicator_of_notMem ?_ _
                rw [mem_iUnion]
                rintro ⟨i, hi⟩
                have := huniq (i + N) hi
                omega
              rw [hLHS1, hsum1, sub_self, htail0]
            · have hsum0 : (∑ i ∈ Finset.range N, (f i).indicator (fun _ ↦ (1 : ℝ)) x) = 0 := by
                refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hfj ↦ ?_) _
                have := huniq j hfj
                rw [Finset.mem_range] at hj
                omega
              have htail1 : (⋃ i, f (i + N)).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
                refine Set.indicator_of_mem ?_ _
                exact mem_iUnion.mpr ⟨i₀ - N, by rwa [Nat.sub_add_cancel (not_lt.mp hi₀N)]⟩
              rw [hLHS1, hsum0, sub_zero, htail1]
          · have hLHS0 : (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
              Set.indicator_of_notMem (by simpa using hx_all) _
            have hsum0 : (∑ i ∈ Finset.range N, (f i).indicator (fun _ ↦ (1 : ℝ)) x) = 0 :=
              Finset.sum_eq_zero fun j _ ↦
                Set.indicator_of_notMem (fun hfj ↦ hx_all ⟨j, hfj⟩) _
            have htail0 : (⋃ i, f (i + N)).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
              refine Set.indicator_of_notMem ?_ _
              rw [mem_iUnion]
              rintro ⟨i, hi⟩
              exact hx_all ⟨i + N, hi⟩
            rw [hLHS0, hsum0, sub_zero, htail0]
        rw [hdiff, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
          ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
        have htail_lt : (ν (⋃ i, f (i + N))).toReal < ε ^ 2 := by
          have hdisj_shift : Pairwise (Function.onFun Disjoint fun i : ℕ ↦ f (i + N)) :=
            fun i j hij ↦ hf_disj (by omega)
          have hmeas_union : ν (⋃ i, f (i + N)) = ∑' i : ℕ, ν (f (i + N)) :=
            measure_iUnion hdisj_shift fun i ↦ hfm (i + N)
          have htoReal : (ν (⋃ i, f (i + N))).toReal = ∑' i : ℕ, (ν (f (i + N))).toReal := by
            rw [hmeas_union, ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top ν _]
          rw [htoReal]
          have hdist := hN₀ N hN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
            at hdist
          exact hdist
        calc
          Real.sqrt (ν (⋃ i, f (i + N))).toReal < Real.sqrt (ε ^ 2) :=
            Real.sqrt_lt_sqrt ENNReal.toReal_nonneg htail_lt
          _ = ε := Real.sqrt_sq hε.le
      exact hM_closed.mem_of_tendsto htend_g (Eventually.of_forall hg_mem)
  have hM_sf : ∀ f : Lp.simpleFunc ℝ 2 ν, (f : Lp ℝ 2 ν) ∈ M := by
    intro f
    induction f using Lp.simpleFunc.induction (E := ℝ) (p := 2) (μ := ν)
        (by norm_num) (by norm_num) with
    | @indicatorConst c s hs hμs =>
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hsmul : indicatorConstLp 2 hs hμs.ne c =
          c • indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ) := by
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top ν s) (c := (1 : ℝ))]
          with x hxc hsmul hx1
        rw [hxc, hsmul, Pi.smul_apply, hx1, smul_eq_mul]
        by_cases hx : x ∈ s <;> simp [hx]
      rw [hsmul]
      exact M.smul_mem c (hM_meas _ hs)
    | add _ _ _ hf hg =>
      change ((_ : Lp.simpleFunc ℝ 2 ν) : Lp ℝ 2 ν) + ((_ : Lp.simpleFunc ℝ 2 ν) : Lp ℝ 2 ν) ∈ M
      exact M.add_mem hf hg
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hdense : DenseRange ((↑) : Lp.simpleFunc ℝ 2 ν → Lp ℝ 2 ν) :=
      (Lp.simpleFunc.isDenseEmbedding (E := ℝ) (p := 2) (μ := ν) (by norm_num)).dense
    have hmem_univ : f ∈ univ := mem_univ f
    rw [← hdense.closure_eq] at hmem_univ
    exact hM_closed.closure_subset (closure_mono (by rintro _ ⟨g, rfl⟩; exact hM_sf g) hmem_univ)
  have hspan_sep : IsSeparable (Submodule.span ℝ S : Set (Lp ℝ 2 ν)) := hS_count.isSeparable.span
  have hdense_span : Dense (Submodule.span ℝ S : Set (Lp ℝ 2 ν)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hM_top
  exact hdense_span.isSeparable_iff.mp hspan_sep

/-- `infiniteDomainMeasure k γ μ` is a finite measure whenever `μ` is a probability measure on a
discrete measurable space. -/
theorem isFiniteMeasure_infiniteDomainMeasure_discrete {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (k : Ω → Ω → ℝ)
    (hk : Matrix.PosSemidef k) (γ : Finset ℕ → ℝ) :
    IsFiniteMeasure (infiniteDomainMeasure k γ μ) := by
  refine ⟨?_⟩
  have hX_meas : MeasurableSet (infiniteDomain k γ) :=
    measurableSet_infiniteDomain hk Measurable.of_discrete γ
  rw [infiniteDomainMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht ↦ hX_meas.subtype_image ht) _ MeasurableSet.univ]
  exact lt_of_le_of_lt (measure_mono (subset_univ _)) (by simp)

end DiscreteHelpers

/-! ### 1. Zero-Atom Antipodal RKHS and Partial-Measure Counterexample Helpers -/

section ZeroAtomBase

/-- Point weights `w(0) = 1/2` and `w(n + 1) = 2^{-(n / 2 + 3)}` on `ℕ`. -/
def zeroAtomWeight : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => (1 / 2 : ℝ) ^ (n / 2 + 3)

/-- Strict positivity of `zeroAtomWeight`. -/
theorem zeroAtomWeight_pos (n : ℕ) : 0 < zeroAtomWeight n := by
  cases n with
  | zero => simp [zeroAtomWeight]
  | succ n => simp [zeroAtomWeight]

private lemma summable_zeroAtomWeight_succ : Summable (fun n : ℕ ↦ zeroAtomWeight (n + 1)) := by
  refine Summable.even_add_odd ?_ ?_
  · refine (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 3)).congr fun m ↦ ?_
    simp only [zeroAtomWeight]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv, pow_add, mul_comm]
  · refine (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 3)).congr fun m ↦ ?_
    simp only [zeroAtomWeight]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, pow_add, mul_comm]

private lemma tsum_zeroAtomWeight : ∑' n : ℕ, zeroAtomWeight n = 1 := by
  have hsum : Summable zeroAtomWeight :=
    summable_nat_add_iff 1 |>.mp summable_zeroAtomWeight_succ
  rw [hsum.tsum_eq_zero_add]
  have heven_sum : Summable (fun m : ℕ ↦ zeroAtomWeight (2 * m + 1)) :=
    (summable_geometric_two.mul_left (1 / 8 : ℝ)).congr fun m ↦ by
      simp only [zeroAtomWeight]
      have hdiv : (2 * m) / 2 = m := by omega
      rw [hdiv]; ring
  have hodd_sum : Summable (fun m : ℕ ↦ zeroAtomWeight (2 * m + 1 + 1)) :=
    (summable_geometric_two.mul_left (1 / 8 : ℝ)).congr fun m ↦ by
      simp only [zeroAtomWeight]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]; ring
  have hsucc : (∑' n : ℕ, zeroAtomWeight (n + 1)) = 1 / 2 := by
    rw [← _root_.tsum_even_add_odd (f := fun n : ℕ ↦ zeroAtomWeight (n + 1)) heven_sum hodd_sum]
    have heven : (∑' m : ℕ, zeroAtomWeight (2 * m + 1)) = 1 / 4 := by
      have hterm : (fun m : ℕ ↦ zeroAtomWeight (2 * m + 1)) =
          fun m : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
        ext m
        simp only [zeroAtomWeight]
        have hdiv : (2 * m) / 2 = m := by omega
        rw [hdiv]; ring
      rw [hterm, tsum_mul_left, tsum_geometric_two]
      norm_num
    have hodd : (∑' m : ℕ, zeroAtomWeight (2 * m + 1 + 1)) = 1 / 4 := by
      have hterm : (fun m : ℕ ↦ zeroAtomWeight (2 * m + 1 + 1)) =
          fun m : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
        ext m
        simp only [zeroAtomWeight]
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv]; ring
      rw [hterm, tsum_mul_left, tsum_geometric_two]
      norm_num
    rw [heven, hodd]
    norm_num
  rw [hsucc]
  simp [zeroAtomWeight]
  norm_num

/-- Probability measure on `ℕ` with `μ({0}) = 1/2` and `μ({2m+1}) = μ({2m+2}) = 2^{-(m+3)}`. -/
def zeroAtomMeasure : Measure ℕ :=
  Measure.count.withDensity (fun n : ℕ ↦ ENNReal.ofReal (zeroAtomWeight n))

/-- Explicit unfolding equation for `zeroAtomMeasure`. -/
theorem zeroAtomMeasure_def :
    zeroAtomMeasure =
      Measure.count.withDensity (fun n : ℕ ↦ ENNReal.ofReal (zeroAtomWeight n)) := by
  rfl

/-- Singleton measure under `zeroAtomMeasure`. -/
@[simp, grind =]
theorem zeroAtomMeasure_singleton (n : ℕ) :
    zeroAtomMeasure {n} = ENNReal.ofReal (zeroAtomWeight n) := by
  rw [zeroAtomMeasure_def, withDensity_apply _ (MeasurableSet.singleton n),
    Measure.restrict_singleton, Measure.count_singleton, one_smul,
    lintegral_dirac' _ Measurable.of_discrete]

/-- `zeroAtomMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureZeroAtom : IsProbabilityMeasure zeroAtomMeasure where
  measure_univ := by
    have hsum : Summable zeroAtomWeight :=
      summable_nat_add_iff 1 |>.mp summable_zeroAtomWeight_succ
    rw [zeroAtomMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (zeroAtomWeight_pos n).le) hsum,
      tsum_zeroAtomWeight, ENNReal.ofReal_one]

private def zeroAtomFeature : ℕ → lp (fun _ : ℕ ↦ ℝ) 2
  | 0 => 0
  | n + 1 => lp.single 2 (n / 2) (if n % 2 = 0 then 1 else -1)

/-- Reproducing kernel on `ℕ` vanishing at `0` and taking antipodal unit vectors on
`{2m+1, 2m+2}`. -/
def zeroAtomKernel (s t : ℕ) : ℝ :=
  ⟪zeroAtomFeature s, zeroAtomFeature t⟫_ℝ

/-- Explicit evaluation of `zeroAtomKernel` on the diagonal. -/
@[simp, grind =]
theorem zeroAtomKernel_self (n : ℕ) : zeroAtomKernel n n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp [zeroAtomKernel, zeroAtomFeature]
  | succ n =>
    simp only [zeroAtomKernel, zeroAtomFeature, Nat.succ_ne_zero, ↓reduceIte,
      real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    split_ifs <;> norm_num

/-- `zeroAtomKernel 0 t = 0` for all `t`. -/
@[simp, grind =]
theorem zeroAtomKernel_zero_left (t : ℕ) : zeroAtomKernel 0 t = 0 := by
  simp [zeroAtomKernel, zeroAtomFeature]

/-- `zeroAtomKernel s 0 = 0` for all `s`. -/
@[simp, grind =]
theorem zeroAtomKernel_zero_right (s : ℕ) : zeroAtomKernel s 0 = 0 := by
  simp [zeroAtomKernel, zeroAtomFeature]

/-- Symmetry of `zeroAtomKernel`. -/
theorem zeroAtomKernel_symm (s t : ℕ) : zeroAtomKernel s t = zeroAtomKernel t s := by
  rw [zeroAtomKernel, real_inner_comm, zeroAtomKernel]

/-- Positive semidefiniteness of `zeroAtomKernel`. -/
theorem posSemidef_zeroAtomKernel : Matrix.PosSemidef zeroAtomKernel := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun s t ↦ by rw [star_trivial, zeroAtomKernel, real_inner_comm, zeroAtomKernel],
    fun {ι} _ v c ↦ ?_⟩
  have hsum : (∑ i : ι, ∑ j : ι, star (c i) * zeroAtomKernel (v i) (v j) * c j) =
      ‖∑ i : ι, c i • zeroAtomFeature (v i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, zeroAtomKernel, star_trivial]
    ring
  rw [hsum]
  exact sq_nonneg _

/-- Concrete infinite-dimensional ANOVA RKHS on `ℕ` whose functions all vanish at `0`. -/
abbrev ZeroAtomSpace := posSemidef_zeroAtomKernel.KolmogorovSpace

/-- Scalar reproducing kernel of `ZeroAtomSpace`. -/
theorem scalarKernel_zeroAtomSpace (s t : ℕ) :
    scalarKernel ZeroAtomSpace s t = zeroAtomKernel s t :=
  scalarKernel_kolmogorovSpace posSemidef_zeroAtomKernel s t

private lemma inner_kerFun_zeroAtomSpace (s t : ℕ) :
    ⟪RKHS.kerFun ZeroAtomSpace s 1, RKHS.kerFun ZeroAtomSpace t 1⟫_ℝ = zeroAtomKernel s t := by
  rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_zeroAtomSpace,
    zeroAtomKernel, real_inner_comm, zeroAtomKernel]

private lemma dense_span_kerFun_zeroAtomSpace :
    Submodule.topologicalClosure
      (Submodule.span ℝ (range fun s : ℕ ↦ RKHS.kerFun ZeroAtomSpace s 1)) = ⊤ := by
  have hspan :
      Submodule.span ℝ {y | ∃ (s : ℕ) (z : ℝ), RKHS.kerFun ZeroAtomSpace s z = y} =
        Submodule.span ℝ (range fun s : ℕ ↦ RKHS.kerFun ZeroAtomSpace s 1) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨s, z, rfl⟩
      have hz : RKHS.kerFun ZeroAtomSpace s z = z • RKHS.kerFun ZeroAtomSpace s 1 := by
        simpa using (RKHS.kerFun ZeroAtomSpace s).map_smul z (1 : ℝ)
      rw [hz]
      exact Submodule.smul_mem _ z (Submodule.subset_span (mem_range_self s))
    · rintro _ ⟨s, rfl⟩
      exact Submodule.subset_span ⟨s, 1, rfl⟩
  have hdense := RKHS.kerFun_dense (H := ZeroAtomSpace)
  rwa [hspan] at hdense

private lemma dense_span_zeroAtomFeature :
    Submodule.topologicalClosure (Submodule.span ℝ (range zeroAtomFeature)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hsingle_mem : ∀ (m : ℕ) (c : ℝ),
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 m c ∈ Submodule.span ℝ (range zeroAtomFeature) := by
    intro m c
    have hfeat : zeroAtomFeature (2 * m + 1) = lp.single 2 m 1 := by
      simp [zeroAtomFeature]
    have heq : lp.single (E := fun _ : ℕ ↦ ℝ) 2 m c = c • zeroAtomFeature (2 * m + 1) := by
      rw [hfeat, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (mem_range_self (2 * m + 1)))
  exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num) u)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun m _ ↦ hsingle_mem m (u m))

/-- Canonical linear isometric equivalence `ZeroAtomSpace ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2`. -/
def zeroAtomEquivLp : ZeroAtomSpace ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ((posSemidef_zeroAtomKernel).kolmogorovEquiv
      (fun s : ℕ ↦ RKHS.kerFun ZeroAtomSpace s 1)
      (inner_kerFun_zeroAtomSpace) (dense_span_kerFun_zeroAtomSpace)).symm.trans
    ((posSemidef_zeroAtomKernel).kolmogorovEquiv zeroAtomFeature
      (fun _ _ ↦ rfl) dense_span_zeroAtomFeature)

/-- `ZeroAtomSpace` is separable. -/
theorem separableSpace_zeroAtomSpace : SeparableSpace ZeroAtomSpace := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  let e := zeroAtomEquivLp.symm.toHomeomorph
  exact e.isQuotientMap.separableSpace

/-- `ZeroAtomSpace` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_zeroAtomSpace : ¬ FiniteDimensional ℝ ZeroAtomSpace := by
  intro hfin
  have : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    LinearEquiv.finiteDimensional zeroAtomEquivLp.toLinearEquiv
  have : Finite ℕ := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite
  exact not_finite ℕ

/-- `Lp ℝ 2 zeroAtomMeasure` is separable. -/
theorem separableSpace_l2_zeroAtomMeasure : SeparableSpace (Lp ℝ 2 zeroAtomMeasure) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  let e := (lpToDiscreteWeightedL2Equiv zeroAtomWeight zeroAtomWeight_pos).toHomeomorph
  exact e.isQuotientMap.separableSpace

/-- `Lp ℝ 2 zeroAtomMeasure` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2_zeroAtomMeasure :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 zeroAtomMeasure) := by
  intro hfin
  let e : Lp ℝ 2 zeroAtomMeasure ≃ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (lpToDiscreteWeightedL2Equiv zeroAtomWeight zeroAtomWeight_pos).symm.toLinearEquiv
  have : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    LinearEquiv.finiteDimensional e
  have : Finite ℕ := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite
  exact not_finite ℕ

/-- Every function in `ZeroAtomSpace` belongs to `MemLp · 2 zeroAtomMeasure`. -/
theorem zeroAtom_memLp (f : ZeroAtomSpace) : MemLp (⇑f) 2 zeroAtomMeasure := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, ← inner_kerFun_one f n]
  have hker : ‖RKHS.kerFun ZeroAtomSpace n 1‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_kerFun_one_sq, scalarKernel_zeroAtomSpace, zeroAtomKernel_self]
    split_ifs <;> norm_num
  calc
    |⟪f, RKHS.kerFun ZeroAtomSpace n 1⟫_ℝ|
      ≤ ‖f‖ * ‖RKHS.kerFun ZeroAtomSpace n 1‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hker (norm_nonneg _)
    _ = ‖f‖ := mul_one _

/-- `ZeroAtomSpace` satisfies the ANOVA zero-mean condition with respect to `zeroAtomMeasure`. -/
theorem isAnovaKernel_zeroAtom : IsAnovaKernel ZeroAtomSpace zeroAtomMeasure := by
  rw [isAnovaKernel_iff_forall_scalarKernel_integral_eq_zero zeroAtom_memLp]
  intro s
  cases s with
  | zero =>
    have heq : (fun t : ℕ ↦ scalarKernel ZeroAtomSpace 0 t) = fun _ ↦ (0 : ℝ) :=
      funext fun t ↦ by simp [zeroAtomKernel, zeroAtomFeature]
    rw [heq, integral_zero]
  | succ n =>
    let m : ℕ := n / 2
    let S : Set ℕ := {2 * m + 1, 2 * m + 2}
    have hind : (fun t : ℕ ↦ scalarKernel ZeroAtomSpace (n + 1) t) =
        S.indicator (fun t ↦ scalarKernel ZeroAtomSpace (n + 1) t) := by
      ext t
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        cases t with
        | zero => simp [zeroAtomKernel, zeroAtomFeature]
        | succ k =>
          simp only [scalarKernel_zeroAtomSpace, zeroAtomKernel, zeroAtomFeature,
            lp.inner_single_left]
          have hne : m ≠ k / 2 := by
            intro heq
            have hmem : k + 1 = 2 * m + 1 ∨ k + 1 = 2 * m + 2 := by omega
            exact ht hmem
          rw [lp.single_apply_ne 2 (k / 2) _ hne, inner_zero_right]
    have hint_ker : Integrable (fun t : ℕ ↦ scalarKernel ZeroAtomSpace (n + 1) t)
        zeroAtomMeasure :=
      (zeroAtom_memLp (RKHS.kerFun ZeroAtomSpace (n + 1) 1)).integrable one_le_two |>.congr
        (Eventually.of_forall fun t ↦ by rw [kerFun_one_apply, scalarKernel_symm])
    have hsplit : S = {2 * m + 1} ∪ {2 * m + 2} := by
      ext t; simp [S, or_comm]
    rw [hind, integral_indicator (MeasurableSet.of_discrete), hsplit,
      setIntegral_union (disjoint_singleton.mpr (by omega)) (MeasurableSet.singleton _)
        hint_ker.integrableOn hint_ker.integrableOn,
      integral_singleton, integral_singleton]
    have hw1 : zeroAtomWeight (2 * m + 1) = (1 / 2 : ℝ) ^ (m + 3) := by
      simp [zeroAtomWeight, show (2 * m) / 2 = m by omega]
    have hw2 : zeroAtomWeight (2 * m + 2) = (1 / 2 : ℝ) ^ (m + 3) := by
      simp [zeroAtomWeight, show (2 * m + 1) / 2 = m by omega]
    have hk1 : scalarKernel ZeroAtomSpace (n + 1) (2 * m + 1) = if n % 2 = 0 then 1 else -1 := by
      simp only [scalarKernel_zeroAtomSpace, zeroAtomKernel, zeroAtomFeature, lp.inner_single_left]
      have hdiv : (2 * m) / 2 = m := by omega
      rw [hdiv, lp.single_apply_self, RCLike.inner_apply, conj_trivial,
        ite_eq_left_iff.mpr (by omega)]
      split_ifs <;> norm_num
    have hk2 : scalarKernel ZeroAtomSpace (n + 1) (2 * m + 2) = if n % 2 = 0 then -1 else 1 := by
      simp only [scalarKernel_zeroAtomSpace, zeroAtomKernel, zeroAtomFeature, lp.inner_single_left]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv, lp.single_apply_self, RCLike.inner_apply, conj_trivial,
        ite_eq_right_iff.mpr (by omega)]
      split_ifs <;> norm_num
    simp only [measureReal_def, zeroAtomMeasure_singleton,
      ENNReal.toReal_ofReal (zeroAtomWeight_pos _).le, smul_eq_mul]
    rw [hw1, hw2, hk1, hk2]
    split_ifs <;> ring

/-- `rkhsToL2CLM zeroAtom_memLp` is a compact operator. -/
theorem isCompactOperator_rkhsToL2CLM_zeroAtom :
    IsCompactOperator ⇑(rkhsToL2CLM zeroAtom_memLp) := by
  have : SeparableSpace ZeroAtomSpace := separableSpace_zeroAtomSpace
  refine isCompactOperator_rkhsToL2CLM_of_integrable_scalarKernel_diag zeroAtom_memLp ?_
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Eventually.of_forall fun n ↦ ?_)
  rw [scalarKernel_zeroAtomSpace, zeroAtomKernel_self, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- Injectivity of `rkhsToL2CLM zeroAtom_memLp`. -/
theorem injective_rkhsToL2CLM_zeroAtom :
    Function.Injective (rkhsToL2CLM zeroAtom_memLp) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine RKHS.ext fun n ↦ ?_
  rw [RKHS.coe_zero, Pi.zero_apply]
  by_contra hn
  have hae := coeFn_rkhsToL2CLM zeroAtom_memLp f
  rw [hf] at hae
  have hzero : (fun m : ℕ ↦ (0 : Lp ℝ 2 zeroAtomMeasure) m) =ᵐ[zeroAtomMeasure] 0 :=
    Lp.coeFn_zero ℝ 2 zeroAtomMeasure
  have hae0 : (⇑f : ℕ → ℝ) =ᵐ[zeroAtomMeasure] 0 := hae.symm.trans hzero
  have hnull : zeroAtomMeasure {m | f m ≠ 0} = 0 := ae_iff.mp hae0
  have hle : zeroAtomMeasure {n} ≤ zeroAtomMeasure {m | f m ≠ 0} :=
    measure_mono (singleton_subset_iff.mpr hn)
  rw [hnull, zeroAtomMeasure_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact (zeroAtomWeight_pos n).not_ge hle

/-- Strict positivity of the operator norm `‖rkhsToL2CLM zeroAtom_memLp‖`. -/
theorem pos_opNorm_rkhsToL2CLM_zeroAtom : 0 < ‖rkhsToL2CLM zeroAtom_memLp‖ := by
  let f₀ : ZeroAtomSpace := RKHS.kerFun ZeroAtomSpace 1 1
  have hf₀ : f₀ ≠ 0 := by
    intro h0
    have hval : f₀ 1 = 1 := by
      dsimp only [f₀]
      rw [kerFun_one_apply, scalarKernel_zeroAtomSpace, zeroAtomKernel_self]
      norm_num
    rw [h0, RKHS.coe_zero, Pi.zero_apply] at hval
    norm_num at hval
  have hSf₀ : rkhsToL2CLM zeroAtom_memLp f₀ ≠ 0 := fun h0 ↦
    hf₀ (injective_rkhsToL2CLM_zeroAtom (h0.trans (map_zero _).symm))
  have hpos : 0 < ‖rkhsToL2CLM zeroAtom_memLp f₀‖ := norm_pos_iff.mpr hSf₀
  have hle := (rkhsToL2CLM zeroAtom_memLp).le_opNorm f₀
  by_contra hno
  have h0 : ‖rkhsToL2CLM zeroAtom_memLp‖ = 0 := le_antisymm (not_lt.mp hno) (norm_nonneg _)
  rw [h0, zero_mul] at hle
  linarith

/-- Counterexample weights `γ_{\{j\}} = 2^{-j}` and `γ_{\{0, j\}} = 1` for `j ≥ 1`, and `0`
otherwise. -/
def zeroAtomCounterGamma (u : Finset ℕ) : ℝ :=
  if h1 : u.card = 1 then
    let j := u.min' (Finset.card_pos.mp (by omega))
    if 1 ≤ j then (1 / 2 : ℝ) ^ j else 0
  else if u.card = 2 ∧ 0 ∈ u then 1
  else 0

/-- Evaluation of `zeroAtomCounterGamma` on `{m + 1}`. -/
@[simp, grind =]
theorem zeroAtomCounterGamma_singleton_succ (m : ℕ) :
    zeroAtomCounterGamma {m + 1} = (1 / 2 : ℝ) ^ (m + 1) := by
  simp [zeroAtomCounterGamma]

/-- Evaluation of `zeroAtomCounterGamma` on `{0, m + 1}`. -/
@[simp, grind =]
theorem zeroAtomCounterGamma_pair_zero_succ (m : ℕ) :
    zeroAtomCounterGamma {0, m + 1} = 1 := by
  have hne : (0 : ℕ) ≠ m + 1 := by omega
  have hcard : ({0, m + 1} : Finset ℕ).card = 2 := Finset.card_pair hne
  simp [zeroAtomCounterGamma, hcard]

/-- Evaluation of `zeroAtomCounterGamma` on `{0}`. -/
@[simp, grind =]
theorem zeroAtomCounterGamma_singleton_zero :
    zeroAtomCounterGamma {0} = 0 := by
  simp [zeroAtomCounterGamma]

/-- Explicit enumeration of `activeSubsets zeroAtomCounterGamma`: even indices enumerate
`{0, m + 1}` and odd indices enumerate `{m + 1}`. -/
def zeroAtomCounterEnum (k : ℕ) : Finset ℕ :=
  if k % 2 = 0 then {0, k / 2 + 1} else {k / 2 + 1}

@[simp, grind =]
theorem zeroAtomCounterEnum_two_mul (m : ℕ) :
    zeroAtomCounterEnum (2 * m) = {0, m + 1} := by
  simp [zeroAtomCounterEnum]

@[simp, grind =]
theorem zeroAtomCounterEnum_two_mul_add_one (m : ℕ) :
    zeroAtomCounterEnum (2 * m + 1) = {m + 1} := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [zeroAtomCounterEnum, hmod, hdiv]

theorem bijOn_zeroAtomCounterEnum :
    BijOn zeroAtomCounterEnum univ (activeSubsets zeroAtomCounterGamma) := by
  refine ⟨fun k _ ↦ ?_, fun m _ n _ h ↦ ?_, fun u hu ↦ ?_⟩
  · rw [mem_activeSubsets_iff]
    by_cases hmod : k % 2 = 0
    · simp only [zeroAtomCounterEnum, hmod, ↓reduceIte, zeroAtomCounterGamma_pair_zero_succ]
      exact zero_lt_one
    · simp only [zeroAtomCounterEnum, hmod, ↓reduceIte, zeroAtomCounterGamma_singleton_succ]
      positivity
  · by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
    · simp only [zeroAtomCounterEnum, hm, hn, ↓reduceIte] at h
      have hmem : m / 2 + 1 ∈ ({0, n / 2 + 1} : Finset ℕ) := by
        rw [← h]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · have hcard := congrArg Finset.card h
      simp only [zeroAtomCounterEnum, hm, hn, ↓reduceIte] at hcard
      rw [Finset.card_pair (by omega), Finset.card_singleton] at hcard
      omega
    · have hcard := congrArg Finset.card h
      simp only [zeroAtomCounterEnum, hm, hn, ↓reduceIte] at hcard
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcard
      omega
    · simp only [zeroAtomCounterEnum, hm, hn, ↓reduceIte] at h
      have hsing := Finset.singleton_injective h
      omega
  · rw [mem_activeSubsets_iff, zeroAtomCounterGamma] at hu
    by_cases h1 : u.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [h1, ↓reduceDIte, Finset.min'_singleton] at hu
      by_cases h1_le : 1 ≤ j
      · refine ⟨2 * (j - 1) + 1, mem_univ _, ?_⟩
        rw [zeroAtomCounterEnum_two_mul_add_one, show j - 1 + 1 = j by omega]
      · simp [h1_le] at hu
    · simp only [h1, ↓reduceDIte] at hu
      by_cases h2 : u.card = 2 ∧ 0 ∈ u
      · have hcard_erase : (u.erase 0).card = 1 := by
          rw [Finset.card_erase_of_mem h2.2, h2.1]
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_erase
        have hj_mem : j ∈ u.erase 0 := by rw [hj]; simp
        have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp hj_mem).1
        have hu_eq : {0, j} = u := by
          rw [← Finset.insert_erase h2.2, hj]
        refine ⟨2 * (j - 1), mem_univ _, ?_⟩
        rw [zeroAtomCounterEnum_two_mul, show j - 1 + 1 = j by omega, hu_eq]
      · simp [h2] at hu

/-- Equiv between `ℕ` and `activeSubsets zeroAtomCounterGamma`. -/
def enumEquivActiveZeroAtom : ℕ ≃ activeSubsets zeroAtomCounterGamma :=
  Equiv.ofBijective (fun k : ℕ ↦ (⟨zeroAtomCounterEnum k,
      bijOn_zeroAtomCounterEnum.mapsTo (mem_univ k)⟩ : activeSubsets zeroAtomCounterGamma))
    ⟨fun _ _ h ↦ bijOn_zeroAtomCounterEnum.injOn (mem_univ _) (mem_univ _)
        (congrArg Subtype.val h),
     fun u ↦ by
       obtain ⟨k, -, hk⟩ := bijOn_zeroAtomCounterEnum.surjOn u.2
       exact ⟨k, Subtype.ext hk⟩⟩

/-- Evaluation of `enumEquivActiveZeroAtom`. -/
theorem enumEquivActiveZeroAtom_apply (k : ℕ) :
    (enumEquivActiveZeroAtom k).1 = zeroAtomCounterEnum k := by
  rfl

private lemma summable_zeroAtomCounter_bound :
    Summable fun k : ℕ ↦ if k % 2 = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (k / 2 + 1) := by
  refine Summable.even_add_odd ?_ ?_
  · refine (summable_zero (α := ℝ) (β := ℕ)).congr fun m ↦ ?_
    simp
  · refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun m ↦ ?_
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [hmod, hdiv]
    ring

theorem mem_infiniteDomain_zeroAtomCounter_of_zero {x : ℕ → ℕ} (hx0 : x 0 = 0) :
    x ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma := by
  rw [mem_infiniteDomain_iff, ← enumEquivActiveZeroAtom.summable_iff]
  refine summable_zeroAtomCounter_bound.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · dsimp only [Function.comp_apply]
    rw [enumEquivActiveZeroAtom_apply]
    by_cases hk : k % 2 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
      simp [zeroAtomCounterEnum_two_mul, subsetKernel_def, hx0, zeroAtomKernel_self]
    · have hk1 : k % 2 = 1 := by omega
      have hdiv : k = 2 * (k / 2) + 1 := by omega
      conv_rhs => rw [hdiv]
      simp only [zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
        subsetKernel_def, Finset.prod_singleton, scalarKernel_zeroAtomSpace, zeroAtomKernel_self]
      split_ifs <;> positivity
  · dsimp only [Function.comp_apply]
    rw [enumEquivActiveZeroAtom_apply]
    by_cases hk : k % 2 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
      simp only [zeroAtomCounterEnum_two_mul, Nat.mul_mod_right, ↓reduceIte,
        zeroAtomCounterGamma_pair_zero_succ, one_mul, subsetKernel_def]
      rw [Finset.prod_pair (by omega), scalarKernel_zeroAtomSpace, hx0, zeroAtomKernel_self]
      simp
    · have hk1 : k % 2 = 1 := by omega
      have hdiv : k = 2 * (k / 2) + 1 := by omega
      simp only [hk, ↓reduceIte]
      conv_lhs => rw [hdiv]
      simp only [zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
        subsetKernel_def, Finset.prod_singleton, scalarKernel_zeroAtomSpace, zeroAtomKernel_self]
      split_ifs
      · rw [mul_zero]
        positivity
      · rw [mul_one]

theorem mem_infiniteDomain_zeroAtomCounter_of_finitelySupported {x : ℕ → ℕ}
    (hx : ∃ N : ℕ, ∀ n ≥ N, x n = 0) :
    x ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma := by
  obtain ⟨N, hN⟩ := hx
  rw [mem_infiniteDomain_iff, ← enumEquivActiveZeroAtom.summable_iff,
    ← summable_nat_add_iff (2 * N)]
  refine (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [enumEquivActiveZeroAtom_apply]
  by_cases hk : (k + 2 * N) % 2 = 0
  · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hk
    have hmN : m ≥ N := by omega
    rw [hm, zeroAtomCounterEnum_two_mul, zeroAtomCounterGamma_pair_zero_succ, one_mul,
      subsetKernel_def, Finset.prod_pair (by omega), scalarKernel_zeroAtomSpace,
      scalarKernel_zeroAtomSpace, zeroAtomKernel_self, zeroAtomKernel_self,
      hN (m + 1) (by omega)]
    simp
  · have hm : k + 2 * N = 2 * ((k + 2 * N) / 2) + 1 := by omega
    have hmN : (k + 2 * N) / 2 ≥ N := by omega
    rw [hm, zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
      subsetKernel_def, Finset.prod_singleton, scalarKernel_zeroAtomSpace, zeroAtomKernel_self,
      hN ((k + 2 * N) / 2 + 1) (by omega)]
    simp

theorem mem_infiniteDomain_zeroAtomCounter_sub (x : ℕ → ℕ)
    (hx : x ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :
    x 0 = 0 ∨ ∃ N : ℕ, ∀ n ≥ N, x n = 0 := by
  by_cases hx0 : x 0 = 0
  · exact Or.inl hx0
  · refine Or.inr ?_
    rw [mem_infiniteDomain_iff, ← enumEquivActiveZeroAtom.summable_iff] at hx
    have heven : Summable (fun m : ℕ ↦
        (fun u : activeSubsets zeroAtomCounterGamma ↦
          zeroAtomCounterGamma u.1 * subsetKernel (scalarKernel ZeroAtomSpace) u.1 x x)
          (enumEquivActiveZeroAtom (2 * m))) :=
      hx.comp_injective fun _ _ h ↦ by omega
    have hterm : (fun m : ℕ ↦
        zeroAtomCounterGamma (enumEquivActiveZeroAtom (2 * m)).1 *
          subsetKernel (scalarKernel ZeroAtomSpace)
            (enumEquivActiveZeroAtom (2 * m)).1 x x) =
        fun m : ℕ ↦ if x (m + 1) = 0 then (0 : ℝ) else 1 := by
      ext m
      rw [enumEquivActiveZeroAtom_apply, zeroAtomCounterEnum_two_mul,
        zeroAtomCounterGamma_pair_zero_succ, one_mul, subsetKernel_def,
        Finset.prod_pair (by omega), scalarKernel_zeroAtomSpace, scalarKernel_zeroAtomSpace,
        zeroAtomKernel_self, zeroAtomKernel_self]
      simp [hx0]
    rw [hterm] at heven
    have hev := Metric.tendsto_nhds.mp heven.tendsto_atTop_zero (1 / 2) (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hne
    have hlt := hN (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hlt
    simp [hne] at hlt
    linarith

theorem infiniteProductMeasure_finitelySupported_eq_zero :
    infiniteProductMeasure zeroAtomMeasure {x : ℕ → ℕ | ∃ N : ℕ, ∀ n ≥ N, x n = 0} = 0 := by
  let A : ℕ → Set (ℕ → ℕ) := fun N ↦ {x : ℕ → ℕ | ∀ n ≥ N, x n = 0}
  have hsub : {x : ℕ → ℕ | ∃ N : ℕ, ∀ n ≥ N, x n = 0} = ⋃ N : ℕ, A N := by
    ext x; simp [A]
  rw [hsub]
  refine measure_iUnion_null fun N ↦ ?_
  rw [← nonpos_iff_eq_zero]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
    (Eventually.of_forall fun k ↦ ?_)
  let I : Finset ℕ := Finset.Ico N (N + k)
  have hsub_k : A N ⊆ (↑I : Set ℕ).pi (fun _ : ℕ ↦ ({0} : Set ℕ)) := by
    intro x hx n hn
    rw [Finset.mem_coe, Finset.mem_Ico] at hn
    exact hx n hn.1
  calc
    infiniteProductMeasure zeroAtomMeasure (A N)
      ≤ infiniteProductMeasure zeroAtomMeasure ((↑I : Set ℕ).pi (fun _ : ℕ ↦ ({0} : Set ℕ))) :=
        measure_mono hsub_k
    _ = ∏ _ ∈ I, zeroAtomMeasure {0} := by
        rw [infiniteProductMeasure_def]
        exact Measure.infinitePi_pi (fun _ : ℕ ↦ zeroAtomMeasure)
          (fun _ _ ↦ MeasurableSet.singleton 0)
    _ = (1 / 2 : ℝ≥0∞) ^ k := by
        rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left,
          zeroAtomMeasure_singleton]
        simp [zeroAtomWeight, ENNReal.ofReal_inv_of_pos]

theorem infiniteProductMeasure_zeroAtomCounter_domain :
    infiniteProductMeasure zeroAtomMeasure
      (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) =
      ENNReal.ofReal (1 / 2) := by
  let Z0 : Set (ℕ → ℕ) := {x : ℕ → ℕ | x 0 = 0}
  have hZ0_pi : Z0 = (({0} : Finset ℕ) : Set ℕ).pi (fun _ ↦ {0}) := by
    ext x; simp [Z0]
  have hZ0_meas_eq : infiniteProductMeasure zeroAtomMeasure Z0 = ENNReal.ofReal (1 / 2) := by
    rw [hZ0_pi, infiniteProductMeasure_def,
      Measure.infinitePi_pi (fun _ : ℕ ↦ zeroAtomMeasure) (fun _ _ ↦ MeasurableSet.singleton 0),
      Finset.prod_singleton, zeroAtomMeasure_singleton]
    simp [zeroAtomWeight]
  refine le_antisymm ?_ ?_
  · let F : Set (ℕ → ℕ) := {x : ℕ → ℕ | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
    have hsub : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma ⊆ Z0 ∪ F :=
      fun x hx ↦ mem_infiniteDomain_zeroAtomCounter_sub x hx
    calc
      infiniteProductMeasure zeroAtomMeasure
          (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma)
        ≤ infiniteProductMeasure zeroAtomMeasure (Z0 ∪ F) := measure_mono hsub
      _ ≤ infiniteProductMeasure zeroAtomMeasure Z0 +
            infiniteProductMeasure zeroAtomMeasure F := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 2) := by
          rw [hZ0_meas_eq, infiniteProductMeasure_finitelySupported_eq_zero, add_zero]
  · rw [← hZ0_meas_eq]
    exact measure_mono fun _ hx ↦ mem_infiniteDomain_zeroAtomCounter_of_zero hx

theorem not_ae_mem_infiniteDomain_zeroAtomCounter :
    ¬ (∀ᵐ z ∂(infiniteProductMeasure zeroAtomMeasure),
      z ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) := by
  intro hae
  have h1 : infiniteProductMeasure zeroAtomMeasure
      (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) = 1 := by
    rw [← measure_univ (μ := infiniteProductMeasure zeroAtomMeasure)]
    exact measure_congr (ae_eq_univ.mpr hae)
  rw [infiniteProductMeasure_zeroAtomCounter_domain] at h1
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hreal
  norm_num at hreal

theorem ae_zero_coord0_zeroAtomCounter :
    ∀ᵐ z ∂(infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
        zeroAtomMeasure),
      z.1 0 = 0 := by
  let μX :=
    infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma zeroAtomMeasure
  have hX_meas :
      MeasurableSet (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :=
    measurableSet_infiniteDomain (posSemidef_scalarKernel (H := ZeroAtomSpace))
      Measurable.of_discrete zeroAtomCounterGamma
  change μX {z | z.1 0 ≠ 0} = 0
  have hmeas_set : MeasurableSet
      {z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma | z.1 0 ≠ 0} :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe) (MeasurableSet.singleton 0).compl
  dsimp only [μX]
  rw [infiniteDomainMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht ↦ hX_meas.subtype_image ht) _ hmeas_set]
  have hsub :
      Subtype.val '' {z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma |
          z.1 0 ≠ 0} ⊆
        {x : ℕ → ℕ | ∃ N : ℕ, ∀ n ≥ N, x n = 0} := by
    rintro x ⟨z, hz, rfl⟩
    exact (mem_infiniteDomain_zeroAtomCounter_sub z.1 z.2).resolve_left hz
  exact measure_mono_null hsub infiniteProductMeasure_finitelySupported_eq_zero

theorem scalarKernel_zeroAtomCounter_le_one_of_zero
    {z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma} (hz0 : z.1 0 = 0) :
    scalarKernel
      (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) z z ≤ 1 := by
  rw [scalarKernel_infiniteVariateSpace, infiniteKernel_def,
    ← enumEquivActiveZeroAtom.tsum_eq]
  have hsumm : Summable fun k : ℕ ↦
      zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
        subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1 z.1 z.1 :=
    enumEquivActiveZeroAtom.summable_iff.mpr (mem_infiniteDomain_iff.mp z.2)
  have hsum1 : (∑' k : ℕ, if k % 2 = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (k / 2 + 1)) = 1 := by
    let f : ℕ → ℝ := fun k ↦ if k % 2 = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (k / 2 + 1)
    have heven : Summable (fun m : ℕ ↦ f (2 * m)) :=
      (summable_zero (α := ℝ) (β := ℕ)).congr fun m ↦ by simp [f]
    have hodd : Summable (fun m : ℕ ↦ f (2 * m + 1)) := by
      refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun m ↦ ?_
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [f, hmod, hdiv]
      ring
    change (∑' k : ℕ, f k) = 1
    rw [← _root_.tsum_even_add_odd (f := f) heven hodd]
    have heq0 : (fun m : ℕ ↦ f (2 * m)) = fun _ : ℕ ↦ (0 : ℝ) :=
      funext fun m ↦ by simp [f]
    have h0 : (∑' m : ℕ, f (2 * m)) = 0 := by rw [heq0, tsum_zero]
    have h1 : (∑' m : ℕ, f (2 * m + 1)) = 1 := by
      have heq : (fun m : ℕ ↦ f (2 * m + 1)) = fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
        ext m
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp [f, hmod, hdiv]
        ring
      rw [heq, tsum_mul_left, tsum_geometric_two]
      norm_num
    rw [h0, h1, zero_add]
  rw [← hsum1]
  refine hsumm.tsum_le_tsum (fun k ↦ ?_) summable_zeroAtomCounter_bound
  rw [enumEquivActiveZeroAtom_apply]
  by_cases hk : k % 2 = 0
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
    simp [zeroAtomCounterEnum_two_mul, subsetKernel_def, hz0, zeroAtomKernel_self]
  · have hdiv : k = 2 * (k / 2) + 1 := by omega
    simp only [hk, ↓reduceIte]
    conv_lhs => rw [hdiv]
    simp only [zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
      subsetKernel_def, Finset.prod_singleton, scalarKernel_zeroAtomSpace, zeroAtomKernel_self]
    split_ifs
    · rw [mul_zero]
      positivity
    · rw [mul_one]

end ZeroAtomBase

end Papers.arxiv_2206_07432

end
