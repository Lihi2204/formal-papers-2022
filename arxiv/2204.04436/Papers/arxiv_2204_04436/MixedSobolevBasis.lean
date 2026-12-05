module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.MixedSobolevCube
public import Papers.arxiv_2204_04436.SobolevH2Basis
public import Papers.arxiv_2204_04436.SobolevUnitInterval

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mixed Sobolev Singular Values, `L₂` Bases, Coordinate Splits, and Slice Operators

Tensorized singular values `σH1MixSq`/`σH2MixSq` (`σH1MixSq_def`, `σH1MixSq_pos`, `σH2MixSq_def`,
`σH2MixSq_pos`), `L₂((0, 1)^d)` bases `etaH1MixHilbertBasisL2`/`etaH2MixHilbertBasisL2`, BOS
bounds, coordinate splits `piSplitMul`, tensor test functions `tensorTest`, and slice adjoints
`sliceOp` (*arXiv:2204.04436v1*, Subsec. 4.4, lines 961–984), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped Distributions ENNReal InnerProductSpace Real

local instance instFactOneLeTwoENNRealMixBasis : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance instIsProbabilityMeasureUnitIntervalMixBasis :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

/-! ### Section 1: Tensorized Singular Values -/

section SingularValues

private lemma fin_prod_le_coord {d : ℕ} {f : ℕ → ℝ} (h0 : ∀ n, 0 < f n) (h1 : ∀ n, f n ≤ 1)
    (k : Fin d → ℕ) (j : Fin d) : ∏ i : Fin d, f (k i) ≤ f (k j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  exact mul_le_of_le_one_right (h0 _).le
    (Finset.prod_le_one₀ (fun _ _ ↦ (h0 _).le) fun _ _ ↦ h1 _)

private lemma strictAntiOn_fin_prod {d : ℕ} {f : ℕ → ℝ} (hf_pos : ∀ n, 0 < f n)
    (hf_anti : Antitone f) {S : Set (Fin d → ℕ)}
    (hf_strict : ∀ {k l : Fin d → ℕ}, k ∈ S → l ∈ S → ∀ j, k j < l j → f (l j) < f (k j)) :
    StrictAntiOn (fun k : Fin d → ℕ ↦ ∏ j, f (k j)) S := fun k hk l hl hkl ↦ by
  rcases Pi.lt_def.mp hkl with ⟨hle, j₀, hj₀⟩; dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f (l j)) (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ f (k j)) (Finset.mem_univ j₀)]
  exact (mul_lt_mul_of_pos_right (hf_strict hk hl j₀ hj₀)
    (Finset.prod_pos fun _ _ ↦ hf_pos _)).trans_le (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ (hf_pos _).le) fun j _ ↦ hf_anti (hle j)) (hf_pos _).le)

private lemma σH1Sq_le_one (n : ℕ) : σH1Sq n ≤ 1 := by
  rw [σH1Sq_apply]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg (Real.pi * n)]) (by positivity)

private lemma σH2Sq_le_one (n : ℕ) : σH2Sq n ≤ 1 := by
  by_cases hn : n < 2
  · simp [σH2Sq_apply, hn]
  · rw [σH2Sq_of_two_le (by omega)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg (tH2 n ^ 2)]) (by positivity)

/-- Tensorized squared singular values `∏ j, σ_1(k j)²` for `H¹_mix((0, 1)^d)`. -/
noncomputable def σH1MixSq (d : ℕ) (k : Fin d → ℕ) : ℝ := ∏ j : Fin d, σH1Sq (k j)
theorem σH1MixSq_def (d : ℕ) : σH1MixSq d = fun k ↦ ∏ j : Fin d, σH1Sq (k j) := by rfl
@[simp] theorem σH1MixSq_apply (d : ℕ) (k : Fin d → ℕ) :
    σH1MixSq d k = ∏ j : Fin d, σH1Sq (k j) := by rfl
theorem σH1MixSq_pos (d : ℕ) (k : Fin d → ℕ) : 0 < σH1MixSq d k :=
  Finset.prod_pos fun j _ ↦ σH1Sq_pos (k j)
theorem σH1MixSq_le_one (d : ℕ) (k : Fin d → ℕ) : σH1MixSq d k ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ (σH1Sq_pos _).le) fun _ _ ↦ σH1Sq_le_one _
theorem σH1MixSq_antitone (d : ℕ) : Antitone (σH1MixSq d) := fun _ _ hkl ↦
  Finset.prod_le_prod₀ (fun _ _ ↦ (σH1Sq_pos _).le) fun j _ ↦ σH1Sq_antitone (hkl j)
theorem σH1MixSq_strictAnti (d : ℕ) : StrictAnti (σH1MixSq d) := fun _ _ hkl ↦
  strictAntiOn_fin_prod σH1Sq_pos σH1Sq_antitone (fun _ _ _ hj ↦ σH1Sq_strictAnti hj)
    (Set.mem_univ _) (Set.mem_univ _) hkl
theorem σH1MixSq_le_coord {d : ℕ} (k : Fin d → ℕ) (j : Fin d) : σH1MixSq d k ≤ σH1Sq (k j) :=
  fin_prod_le_coord σH1Sq_pos σH1Sq_le_one k j

theorem σH1MixSq_coord_bound {d : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin d → ℕ}
    (hk : R ≤ σH1MixSq d k) (j : Fin d) : 1 + (Real.pi * (k j : ℝ)) ^ 2 ≤ R⁻¹ := by
  have hle := hk.trans (σH1MixSq_le_coord k j); rw [σH1Sq_apply, one_div] at hle
  exact le_inv_of_le_inv₀ hR hle

theorem σH1MixSq_nat_bound {d : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin d → ℕ}
    (hk : R ≤ σH1MixSq d k) (j : Fin d) : k j < Nat.floor (Real.sqrt R⁻¹) + 1 := by
  have hbd := σH1MixSq_coord_bound hR hk j
  have h1 : (k j : ℝ) ≤ Real.pi * (k j : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
  have hsq : (k j : ℝ) ^ 2 ≤ R⁻¹ := by linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2]
  exact Nat.cast_lt (α := ℝ).mp <| by
    push_cast; linarith [(Real.le_sqrt_of_sq_le hsq).trans_lt (Nat.lt_floor_add_one _)]

theorem finite_setOf_le_σH1MixSq (d : ℕ) {R : ℝ} (hR : 0 < R) :
    {k : Fin d → ℕ | R ≤ σH1MixSq d k}.Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_lt_nat _).subset fun _ hk j ↦ σH1MixSq_nat_bound hR hk j

/-- Tensorized squared singular values `∏ j, σ_2(k j)²` for `H²_mix((0, 1)^d)`. -/
noncomputable def σH2MixSq (d : ℕ) (k : Fin d → ℕ) : ℝ := ∏ j : Fin d, σH2Sq (k j)
theorem σH2MixSq_def (d : ℕ) : σH2MixSq d = fun k ↦ ∏ j : Fin d, σH2Sq (k j) := by rfl
@[simp] theorem σH2MixSq_apply (d : ℕ) (k : Fin d → ℕ) :
    σH2MixSq d k = ∏ j : Fin d, σH2Sq (k j) := by rfl
theorem σH2MixSq_pos (d : ℕ) (k : Fin d → ℕ) : 0 < σH2MixSq d k :=
  Finset.prod_pos fun j _ ↦ σH2Sq_pos (k j)
theorem σH2MixSq_le_one (d : ℕ) (k : Fin d → ℕ) : σH2MixSq d k ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ (σH2Sq_pos _).le) fun _ _ ↦ σH2Sq_le_one _
theorem σH2MixSq_antitone (d : ℕ) : Antitone (σH2MixSq d) := fun _ _ hkl ↦
  Finset.prod_le_prod₀ (fun _ _ ↦ (σH2Sq_pos _).le) fun j _ ↦ σH2Sq_antitone (hkl j)
theorem σH2MixSq_strictAntiOn (d : ℕ) :
    StrictAntiOn (σH2MixSq d) {k : Fin d → ℕ | ∀ j, 1 ≤ k j} :=
  strictAntiOn_fin_prod σH2Sq_pos σH2Sq_antitone
    fun hk hl j hj ↦ σH2Sq_strictAntiOn (hk j) (hl j) hj
theorem σH2MixSq_le_coord {d : ℕ} (k : Fin d → ℕ) (j : Fin d) : σH2MixSq d k ≤ σH2Sq (k j) :=
  fin_prod_le_coord σH2Sq_pos σH2Sq_le_one k j

theorem σH2MixSq_coord_bound {d : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin d → ℕ}
    (hk : R ≤ σH2MixSq d k) {j : Fin d} (hj : 2 ≤ k j) : 1 + tH2 (k j) ^ 4 ≤ R⁻¹ := by
  have hle := hk.trans (σH2MixSq_le_coord k j); rw [σH2Sq_of_two_le hj, one_div] at hle
  exact le_inv_of_le_inv₀ hR hle

theorem σH2MixSq_nat_bound {d : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin d → ℕ}
    (hk : R ≤ σH2MixSq d k) (j : Fin d) : k j < Nat.floor (Real.sqrt (Real.sqrt R⁻¹)) + 2 := by
  by_cases hj : k j < 2
  · exact hj.trans_le (Nat.le_add_left 2 _)
  · have hj2 : 2 ≤ k j := by omega
    have hbd := σH2MixSq_coord_bound hR hk hj2
    have h2 : (2 : ℝ) ≤ k j := Nat.ofNat_le_cast.mpr hj2
    have ht : (k j : ℝ) - 1 ≤ tH2 (k j) := by nlinarith [(tH2_mem_Ioo hj2).1, Real.pi_gt_three]
    have hpow4 : ((k j : ℝ) - 1) ^ 4 ≤ R⁻¹ :=
      (pow_le_pow_left₀ (by linarith) ht 4).trans (by linarith)
    have hsq : (k j : ℝ) - 1 ≤ Real.sqrt (Real.sqrt R⁻¹) :=
      Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((k j : ℝ) - 1)]))
    exact Nat.cast_lt (α := ℝ).mp <| by
      push_cast; linarith [hsq.trans_lt (Nat.lt_floor_add_one (Real.sqrt (Real.sqrt R⁻¹)))]

theorem finite_setOf_le_σH2MixSq (d : ℕ) {R : ℝ} (hR : 0 < R) :
    {k : Fin d → ℕ | R ≤ σH2MixSq d k}.Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_lt_nat _).subset fun _ hk j ↦ σH2MixSq_nat_bound hR hk j

end SingularValues

/-! ### Section 2: Tensor `L₂((0, 1)^d)` Basis Functions and Hilbert Bases -/

section L2Bases

/-- Pointwise a.e. product representation of `TauCeti.L2piMul` on `(0, 1)^d`. -/
theorem coeFn_L2piMul_prod {d : ℕ} (F : Fin d → Lp ℝ 2 unitIntervalMeasure)
    (f : Fin d → ℝ → ℝ) (hf : ∀ j, (F j : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f j) :
    (TauCeti.L2piMul F : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d] fun x ↦ ∏ j, f j (x j) := by
  have hcoord : ∀ j : Fin d, ∀ᵐ x ∂unitCubeMeasure d, (F j : ℝ → ℝ) (x j) = f j (x j) := fun j ↦
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin d ↦ unitIntervalMeasure) j).tendsto_ae.eventually (hf j)
  rw [← ae_all_iff] at hcoord
  filter_upwards [TauCeti.coeFn_L2piMul (μ := fun _ : Fin d ↦ unitIntervalMeasure) F,
    hcoord] with x hx1 hx2
  rw [hx1]; exact Finset.prod_congr rfl fun j _ ↦ hx2 j

/-- Tensorized `H¹_mix` eigenfunction `η_k(x) = ∏ j, η_{k j}(x j)`. -/
noncomputable def etaH1Mix (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, etaH1 (k j) (x j)
theorem etaH1Mix_def (d : ℕ) : etaH1Mix d = fun k x ↦ ∏ j : Fin d, etaH1 (k j) (x j) := by rfl
@[simp] theorem etaH1Mix_apply (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    etaH1Mix d k x = ∏ j : Fin d, etaH1 (k j) (x j) := by rfl

theorem abs_etaH1Mix_le (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    |etaH1Mix d k x| ≤ (Real.sqrt 2) ^ d := by
  rw [etaH1Mix_apply, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun j _ ↦ etaH1_abs_le_sqrt_two (k j) (x j)).trans_eq (by simp)

/-- Tensorized `H¹_mix` basis element in `L₂((0, 1)^d)`. -/
noncomputable def etaH1MixLp (d : ℕ) (k : Fin d → ℕ) : Lp ℝ 2 (unitCubeMeasure d) :=
  TauCeti.L2piMul fun j : Fin d ↦ etaH1Lp (k j)
theorem etaH1MixLp_def (d : ℕ) (k : Fin d → ℕ) :
    etaH1MixLp d k = TauCeti.L2piMul fun j : Fin d ↦ etaH1Lp (k j) := by rfl
theorem etaH1MixLp_coeFn (d : ℕ) (k : Fin d → ℕ) :
    (etaH1MixLp d k : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d] etaH1Mix d k :=
  coeFn_L2piMul_prod (fun j ↦ etaH1Lp (k j)) (fun j ↦ etaH1 (k j)) fun j ↦ etaH1Lp_coeFn (k j)
theorem orthonormal_etaH1MixLp (d : ℕ) : Orthonormal ℝ (etaH1MixLp d) :=
  TauCeti.orthonormal_L2piMul (μ := fun _ : Fin d ↦ unitIntervalMeasure)
    (b := fun _ : Fin d ↦ etaH1Lp) (fun _ ↦ orthonormal_etaH1Lp)

private lemma orthogonal_span_range_etaH1Lp_eq_bot :
    (Submodule.span ℝ (Set.range etaH1Lp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg
  let extBCF : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
          (⇑f ∘ Set.projIcc 0 1 zero_le_one) (f.continuous.comp continuous_projIcc) ‖f‖
          fun _ ↦ f.norm_coe_le_norm _
        map_add' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl } 1 fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
          (f.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
          (norm_nonneg f) fun _ ↦ f.norm_coe_le_norm _
  let toL2 := (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ).comp extBCF
  have htoL2 (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
      (toL2 f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun x ↦ f (Set.projIcc 0 1 zero_le_one x) :=
    BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ (extBCF f)
  have h_Icc : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := unitIntervalMeasure_def ▸
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ Set.Ioo_subset_Icc_self hx
  set cMap : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k ↦
    ⟨fun x ↦ Real.cos (Real.pi * (k : ℝ) * x.1), by fun_prop⟩
  let kerSub := LinearMap.ker ((innerSL ℝ g).toLinearMap.comp toL2.toLinearMap)
  have hc_mem (k : ℕ) : cMap k ∈ kerSub := by
    let s : ℝ := if k = 0 then 1 else Real.sqrt 2
    have h_eq : s * ⟪toL2 (cMap k), g⟫_ℝ = ⟪etaH1Lp k, g⟫_ℝ := by
      rw [← real_inner_smul_left, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul s (toL2 (cMap k)), htoL2 (cMap k),
        etaH1Lp_coeFn k, h_Icc] with x hxs hx1 hx2 hxm
      simp only [RCLike.inner_apply, conj_trivial, hxs, Pi.smul_apply, smul_eq_mul, hx1, hx2,
        Set.projIcc_of_mem zero_le_one hxm]
      by_cases hk : k = 0 <;> simp [hk, s, cMap]
    have h0 : ⟪etaH1Lp k, g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
    simp only [kerSub, LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]; rw [real_inner_comm]
    refine (mul_eq_zero.mp (h_eq.trans h0)).resolve_left ?_
    dsimp only [s]; split_ifs <;> positivity
  let S := Submodule.span ℝ (Set.range cMap)
  have hc0 : cMap 0 = 1 := by ext x; simp [cMap]
  have hc_mul1 (j : ℕ) : cMap j * cMap 1 ∈ S := by
    rcases j with _ | j
    · rw [hc0, one_mul]; exact Submodule.subset_span ⟨1, rfl⟩
    · have heq : cMap (j + 1) * cMap 1 = (1 / 2 : ℝ) • cMap (j + 2) + (1 / 2 : ℝ) • cMap j := by
        ext x; dsimp [cMap]
        rw [show Real.pi * ((j + 2 : ℕ) : ℝ) * x.1 = Real.pi * ((j + 1 : ℕ) : ℝ) * x.1 +
              Real.pi * x.1 by push_cast; ring,
            show Real.pi * (j : ℝ) * x.1 = Real.pi * ((j + 1 : ℕ) : ℝ) * x.1 -
              Real.pi * x.1 by push_cast; ring, Real.cos_add, Real.cos_sub]; ring
      exact heq ▸ S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨j + 2, rfl⟩))
        (S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
  let A := Algebra.adjoin ℝ {cMap 1}
  have hmul_S : ∀ f ∈ S, ∀ h ∈ A, f * h ∈ S := fun f hf h hh ↦ by
    induction hh using Algebra.adjoin_induction generalizing f with
    | mem _ hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      refine Submodule.span_induction (by rintro _ ⟨j, rfl⟩; exact hc_mul1 j) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact S.add_mem hu hv)
        (fun a _ _ hu ↦ by rw [smul_mul_assoc]; exact S.smul_mem a hu) hf
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact S.smul_mem r hf
    | add _ _ _ _ ha hb => rw [mul_add]; exact S.add_mem (ha f hf) (hb f hf)
    | mul _ _ _ _ ha hb => rw [← mul_assoc]; exact hb _ (ha f hf)
  have hA_top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A
    fun x y hxy ↦ ⟨⇑(cMap 1), ⟨cMap 1, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩, by
      simp only [cMap, ContinuousMap.coe_mk, Nat.cast_one, mul_one]
      exact Real.strictAntiOn_cos.injOn.ne
        ⟨mul_nonneg Real.pi_pos.le x.2.1, mul_le_of_le_one_right Real.pi_pos.le x.2.2⟩
        ⟨mul_nonneg Real.pi_pos.le y.2.1, mul_le_of_le_one_right Real.pi_pos.le y.2.2⟩
        fun hmul ↦ hxy (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero hmul))⟩
  apply ext_inner_left ℝ; intro h; rw [inner_zero_right]
  refine (BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on h (isClosed_eq (continuous_id.inner
    continuous_const) continuous_const) fun b ↦ ?_
  let fb : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ b x.1, b.continuous.comp continuous_subtype_val⟩
  rw [show BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ b = toL2 fb from Lp.ext (by
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ b,
      htoL2 fb, h_Icc] with x hx1 hx2 hxm
    rw [hx1, hx2, Set.projIcc_of_mem zero_le_one hxm]; rfl), real_inner_comm]
  exact ((isClosed_eq ((innerSL ℝ g).continuous.comp toL2.continuous)
    continuous_const).closure_subset_iff.mpr fun f hf ↦ (Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩; exact hc_mem k)) (one_mul f ▸ hmul_S 1 (hc0 ▸
        Submodule.subset_span ⟨0, rfl⟩) f hf))
    (show fb ∈ (A.topologicalClosure : Set _) by rw [hA_top]; trivial)

private noncomputable def etaH1LocalBasisL2 : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_etaH1Lp orthogonal_span_range_etaH1Lp_eq_bot
private lemma etaH1LocalBasisL2_apply (k : ℕ) : etaH1LocalBasisL2 k = etaH1Lp k := by
  rw [etaH1LocalBasisL2, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Complete orthonormal `HilbertBasis` of `L₂((0, 1)^d)` formed by `{etaH1MixLp d k}`. -/
noncomputable def etaH1MixHilbertBasisL2 (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (unitCubeMeasure d)) :=
  TauCeti.piHilbertBasis (fun _ : Fin d ↦ etaH1LocalBasisL2)

@[simp] theorem etaH1MixHilbertBasisL2_apply (d : ℕ) (k : Fin d → ℕ) :
    etaH1MixHilbertBasisL2 d k = etaH1MixLp d k := by
  have h := TauCeti.piHilbertBasis_apply (fun _ : Fin d ↦ etaH1LocalBasisL2) k
  simp_rw [etaH1LocalBasisL2_apply] at h; exact h

/-- Tensorized `H²_mix` eigenfunction `η_k(x) = ∏ j, η_{k j}(x j)`. -/
noncomputable def etaH2Mix (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, etaH2 (k j) (x j)
theorem etaH2Mix_def (d : ℕ) : etaH2Mix d = fun k x ↦ ∏ j : Fin d, etaH2 (k j) (x j) := by rfl
@[simp] theorem etaH2Mix_apply (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    etaH2Mix d k x = ∏ j : Fin d, etaH2 (k j) (x j) := by rfl

theorem abs_etaH2Mix_le (d : ℕ) (k : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1) : |etaH2Mix d k x| ≤ (Real.sqrt 6) ^ d := by
  rw [etaH2Mix_apply, Finset.abs_prod]
  have hcoord (j : Fin d) : |etaH2 (k j) (x j)| ≤ Real.sqrt 6 := by
    rcases hk : k j with _ | _ | _
    · exact (abs_etaH2_zero_le _).trans (Real.one_le_sqrt.mpr (by norm_num))
    · exact (abs_etaH2_one_le (hx j)).trans (Real.sqrt_le_sqrt (by norm_num))
    · exact abs_etaH2_le_sqrt_six (by omega) (hx j)
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hcoord j).trans_eq (by simp)

/-- Tensorized `H²_mix` basis element in `L₂((0, 1)^d)`. -/
noncomputable def etaH2MixLp (d : ℕ) (k : Fin d → ℕ) : Lp ℝ 2 (unitCubeMeasure d) :=
  TauCeti.L2piMul fun j : Fin d ↦ etaH2Lp (k j)
theorem etaH2MixLp_def (d : ℕ) (k : Fin d → ℕ) :
    etaH2MixLp d k = TauCeti.L2piMul fun j : Fin d ↦ etaH2Lp (k j) := by rfl
theorem etaH2MixLp_coeFn (d : ℕ) (k : Fin d → ℕ) :
    (etaH2MixLp d k : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d] etaH2Mix d k :=
  coeFn_L2piMul_prod (fun j ↦ etaH2Lp (k j)) (fun j ↦ etaH2 (k j)) fun j ↦ etaH2Lp_coeFn (k j)
theorem orthonormal_etaH2MixLp (d : ℕ) : Orthonormal ℝ (etaH2MixLp d) :=
  TauCeti.orthonormal_L2piMul (μ := fun _ : Fin d ↦ unitIntervalMeasure)
    (b := fun _ : Fin d ↦ etaH2Lp) (fun _ ↦ orthonormal_etaH2Lp)

/-- Complete orthonormal `HilbertBasis` of `L₂((0, 1)^d)` formed by `{etaH2MixLp d k}`. -/
noncomputable def etaH2MixHilbertBasisL2 (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (unitCubeMeasure d)) :=
  TauCeti.piHilbertBasis (fun _ : Fin d ↦ etaH2HilbertBasisL2)

@[simp] theorem etaH2MixHilbertBasisL2_apply (d : ℕ) (k : Fin d → ℕ) :
    etaH2MixHilbertBasisL2 d k = etaH2MixLp d k := by
  have h := TauCeti.piHilbertBasis_apply (fun _ : Fin d ↦ etaH2HilbertBasisL2) k
  simp_rw [etaH2HilbertBasisL2_apply] at h; exact h

end L2Bases

/-! ### Section 3: `(d - 1)`-Cube Measure and Coordinate-Split Product Maps -/

section CoordinateSplit

/-- Open `(d - 1)`-dimensional unit cube `(0, 1)^{i ≠ j}` in `{i : Fin d // i ≠ j} → ℝ`. -/
def unitOpenCubeHat {d : ℕ} (j : Fin d) : TopologicalSpace.Opens ({i : Fin d // i ≠ j} → ℝ) :=
  ⟨Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1), isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo⟩
@[simp] theorem unitOpenCubeHat_coe {d : ℕ} (j : Fin d) :
    (unitOpenCubeHat j : Set ({i : Fin d // i ≠ j} → ℝ)) =
      Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1) := by rfl

/-- Product Lebesgue measure on `(0, 1)^{i ≠ j}`. -/
@[expose] noncomputable def unitCubeMeasureHat {d : ℕ} (j : Fin d) :
    Measure ({i : Fin d // i ≠ j} → ℝ) :=
  Measure.pi (fun _ : {i : Fin d // i ≠ j} ↦ unitIntervalMeasure)
theorem unitCubeMeasureHat_def {d : ℕ} (j : Fin d) :
    unitCubeMeasureHat j =
      Measure.pi (fun _ : {i : Fin d // i ≠ j} ↦ unitIntervalMeasure) := by rfl
instance instIsProbabilityMeasureUnitCubeHat {d : ℕ} (j : Fin d) :
    IsProbabilityMeasure (unitCubeMeasureHat j) := Measure.pi.instIsProbabilityMeasure _

theorem unitCubeMeasureHat_eq_restrict {d : ℕ} (j : Fin d) :
    unitCubeMeasureHat j =
      (volume : Measure ({i : Fin d // i ≠ j} → ℝ)).restrict (unitOpenCubeHat j : Set _) := by
  rw [unitCubeMeasureHat_def, unitIntervalMeasure_def, unitOpenCubeHat_coe,
    MeasureTheory.volume_pi, Measure.restrict_pi_pi]

/-- Coordinate splitting `Homeomorph.funSplitAt ℝ j` preserves product measure on `(0, 1)^d`. -/
theorem measurePreserving_funSplitAt {d : ℕ} (j : Fin d) :
    MeasurePreserving ((Homeomorph.funSplitAt ℝ j).toMeasurableEquiv)
      (unitCubeMeasure d) (unitIntervalMeasure.prod (unitCubeMeasureHat j)) := by
  refine (TauCeti.measurePreserving_piSplitAt (fun _ : Fin d ↦ unitIntervalMeasure) j).congr
    (Homeomorph.funSplitAt ℝ j).continuous.measurable (Filter.Eventually.of_forall fun x ↦ ?_)
  change (Equiv.piSplitAt j (fun _ ↦ ℝ)) x = (Homeomorph.funSplitAt ℝ j) x
  rw [Equiv.piSplitAt_apply, Homeomorph.funSplitAt_apply]

private lemma memLp_piSplitProd {d : ℕ} (j : Fin d)
    (φ : Lp ℝ 2 unitIntervalMeasure) (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) :
    MemLp (fun x : Fin d → ℝ ↦ (φ : ℝ → ℝ) (x j) * (ψ : ({i : Fin d // i ≠ j} → ℝ) → ℝ)
      (fun i ↦ x i.1)) 2 (unitCubeMeasure d) := by
  have hi {α : Type} [MeasurableSpace α] {ν : Measure α} (w : Lp ℝ 2 ν) :
      Integrable (fun y : α ↦ (w : α → ℝ) y ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have hm := ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).mul ((Lp.aestronglyMeasurable ψ)
      |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hsq : Integrable (fun p : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
      ‖(φ : ℝ → ℝ) p.1 * (ψ : _ → ℝ) p.2‖ ^ 2)
        (unitIntervalMeasure.prod (unitCubeMeasureHat j)) := by
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using (hi φ).mul_prod (hi ψ)
  exact ((memLp_two_iff_integrable_sq_norm hm).mpr hsq).comp_measurePreserving
    (measurePreserving_funSplitAt j)

/-- Coordinate-split product of `φ ∈ L₂(0, 1)` and `ψ ∈ L₂((0, 1)^{i ≠ j})` in `L₂((0, 1)^d)`. -/
noncomputable def piSplitMul {d : ℕ} (j : Fin d)
    (φ : Lp ℝ 2 unitIntervalMeasure) (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) :
    Lp ℝ 2 (unitCubeMeasure d) := (memLp_piSplitProd j φ ψ).toLp _
theorem piSplitMul_coeFn {d : ℕ} (j : Fin d)
    (φ : Lp ℝ 2 unitIntervalMeasure) (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) :
    (piSplitMul j φ ψ : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d]
      fun x ↦ (φ : ℝ → ℝ) (x j) * (ψ : ({i : Fin d // i ≠ j} → ℝ) → ℝ) (fun i ↦ x i.1) :=
  MemLp.coeFn_toLp _

theorem norm_piSplitMul {d : ℕ} (j : Fin d)
    (φ : Lp ℝ 2 unitIntervalMeasure) (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) :
    ‖piSplitMul j φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  have hnorm {α : Type} [MeasurableSpace α] (ν : Measure α) (w : Lp ℝ 2 ν) :
      (∫ y : α, (w : α → ℝ) y ^ 2 ∂ν) = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [sq_abs])
  have hsq : ‖piSplitMul j φ ψ‖ ^ 2 = (‖φ‖ * ‖ψ‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae ((piSplitMul_coeFn j φ ψ).mono fun x hx ↦ by
        rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow])]
    have hcomp := (measurePreserving_funSplitAt j).integral_comp'
      (fun p : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦ (φ : ℝ → ℝ) p.1 ^ 2 * (ψ : _ → ℝ) p.2 ^ 2)
    change (∫ x : Fin d → ℝ, (φ : ℝ → ℝ) ((Homeomorph.funSplitAt ℝ j).toMeasurableEquiv x).1 ^ 2 *
      (ψ : _ → ℝ) ((Homeomorph.funSplitAt ℝ j).toMeasurableEquiv x).2 ^ 2 ∂unitCubeMeasure d) = _
    rw [hcomp, integral_prod_mul (fun y ↦ (φ : ℝ → ℝ) y ^ 2) (fun y ↦ (ψ : _ → ℝ) y ^ 2),
      hnorm _ φ, hnorm _ ψ, mul_pow]
  nlinarith [norm_nonneg (piSplitMul j φ ψ), mul_nonneg (norm_nonneg φ) (norm_nonneg ψ)]

private lemma qmp_split_fst {d : ℕ} (j : Fin d) :
    QuasiMeasurePreserving (fun x : Fin d → ℝ ↦ x j) (unitCubeMeasure d) unitIntervalMeasure :=
  Measure.quasiMeasurePreserving_fst.comp (measurePreserving_funSplitAt j).quasiMeasurePreserving

private lemma qmp_split_snd {d : ℕ} (j : Fin d) :
    QuasiMeasurePreserving (fun x : Fin d → ℝ ↦ (fun i : {i : Fin d // i ≠ j} ↦ x i.1))
      (unitCubeMeasure d) (unitCubeMeasureHat j) :=
  Measure.quasiMeasurePreserving_snd.comp (measurePreserving_funSplitAt j).quasiMeasurePreserving

/-- Continuous linear map `φ ↦ piSplitMul j φ ψ`. -/
noncomputable def piSplitMulLeft {d : ℕ} (j : Fin d) (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) :
    Lp ℝ 2 unitIntervalMeasure →L[ℝ] Lp ℝ 2 (unitCubeMeasure d) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ piSplitMul j φ ψ
      map_add' := fun φ₁ φ₂ ↦ Lp.ext (by
        filter_upwards [piSplitMul_coeFn j (φ₁ + φ₂) ψ, piSplitMul_coeFn j φ₁ ψ,
          piSplitMul_coeFn j φ₂ ψ, Lp.coeFn_add (piSplitMul j φ₁ ψ) (piSplitMul j φ₂ ψ),
          (qmp_split_fst j).tendsto_ae.eventually (Lp.coeFn_add φ₁ φ₂)] with x hx h1 h2 ha hφ
        rw [hx, ha, Pi.add_apply, h1, h2, hφ, Pi.add_apply, add_mul])
      map_smul' := fun c φ ↦ Lp.ext (by
        filter_upwards [piSplitMul_coeFn j (c • φ) ψ, piSplitMul_coeFn j φ ψ,
          Lp.coeFn_smul c (piSplitMul j φ ψ),
          (qmp_split_fst j).tendsto_ae.eventually (Lp.coeFn_smul c φ)] with x hx ha hs hφ
        simp only [RingHom.id_apply, hx, hs, Pi.smul_apply, smul_eq_mul, ha, hφ, mul_assoc]) }
    ‖ψ‖ (fun _ ↦ by simp [norm_piSplitMul, mul_comm])
@[simp] theorem piSplitMulLeft_apply {d : ℕ} (j : Fin d) (ψ : Lp ℝ 2 (unitCubeMeasureHat j))
    (φ : Lp ℝ 2 unitIntervalMeasure) : piSplitMulLeft j ψ φ = piSplitMul j φ ψ := by
  exact LinearMap.mkContinuous_apply _ _ _ _

/-- Continuous linear map `ψ ↦ piSplitMul j φ ψ`. -/
noncomputable def piSplitMulRight {d : ℕ} (j : Fin d) (φ : Lp ℝ 2 unitIntervalMeasure) :
    Lp ℝ 2 (unitCubeMeasureHat j) →L[ℝ] Lp ℝ 2 (unitCubeMeasure d) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ piSplitMul j φ ψ
      map_add' := fun ψ₁ ψ₂ ↦ Lp.ext (by
        filter_upwards [piSplitMul_coeFn j φ (ψ₁ + ψ₂), piSplitMul_coeFn j φ ψ₁,
          piSplitMul_coeFn j φ ψ₂, Lp.coeFn_add (piSplitMul j φ ψ₁) (piSplitMul j φ ψ₂),
          (qmp_split_snd j).tendsto_ae.eventually (Lp.coeFn_add ψ₁ ψ₂)] with x hx h1 h2 ha hψ
        rw [hx, ha, Pi.add_apply, h1, h2, hψ, Pi.add_apply, mul_add])
      map_smul' := fun c ψ ↦ Lp.ext (by
        filter_upwards [piSplitMul_coeFn j φ (c • ψ), piSplitMul_coeFn j φ ψ,
          Lp.coeFn_smul c (piSplitMul j φ ψ),
          (qmp_split_snd j).tendsto_ae.eventually (Lp.coeFn_smul c ψ)] with x hx ha hs hψ
        simp only [RingHom.id_apply, hx, hs, Pi.smul_apply, smul_eq_mul, ha, hψ]; ring) }
    ‖φ‖ (fun _ ↦ by simp [norm_piSplitMul])
@[simp] theorem piSplitMulRight_apply {d : ℕ} (j : Fin d) (φ : Lp ℝ 2 unitIntervalMeasure)
    (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) : piSplitMulRight j φ ψ = piSplitMul j φ ψ := by
  exact LinearMap.mkContinuous_apply _ _ _ _

theorem piSplitMul_L2piMul {d : ℕ} (j : Fin d) (F : Fin d → Lp ℝ 2 unitIntervalMeasure) :
    piSplitMul j (F j) (TauCeti.L2piMul fun i : {i : Fin d // i ≠ j} ↦ F i.1) =
      TauCeti.L2piMul F := by
  apply Lp.ext
  let G : Lp ℝ 2 (unitCubeMeasureHat j) := TauCeti.L2piMul fun i ↦ F i.1
  have hG : (G : _ → ℝ) =ᵐ[unitCubeMeasureHat j] fun y ↦ ∏ i, (F i.1 : ℝ → ℝ) (y i) :=
    TauCeti.coeFn_L2piMul (μ := fun _ ↦ unitIntervalMeasure) _
  filter_upwards [piSplitMul_coeFn j (F j) G,
    TauCeti.coeFn_L2piMul (μ := fun _ : Fin d ↦ unitIntervalMeasure) F,
    (qmp_split_snd j).tendsto_ae.eventually hG] with x hx1 hx2 hx3
  change (piSplitMul j (F j) G : _ → ℝ) x = (TauCeti.L2piMul F : _ → ℝ) x
  rw [hx1, hx2, hx3, ← Finset.mul_prod_erase Finset.univ (fun i ↦ (F i : ℝ → ℝ) (x i))
    (Finset.mem_univ j)]
  congr 1; exact Finset.prod_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

end CoordinateSplit

/-! ### Section 4: Tensor Test Functions and Coordinate-Slice Operators -/

section TensorSlice

private noncomputable def testToLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [OpensMeasurableSpace E] {Ω : TopologicalSpace.Opens E} {μ : Measure E}
    [IsFiniteMeasure μ] (φ : 𝓓(Ω, ℝ)) : Lp ℝ 2 μ :=
  have hex := φ.continuous.norm.bddAbove_range_of_hasCompactSupport φ.hasCompactSupport.norm
  (MemLp.of_bound φ.continuous.aestronglyMeasurable (max (Classical.choose hex) 0)
    (Filter.Eventually.of_forall fun x ↦
      (Classical.choose_spec hex ⟨x, rfl⟩).trans (le_max_left _ _))).toLp φ

private lemma testToLp_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [OpensMeasurableSpace E] {Ω : TopologicalSpace.Opens E} {μ : Measure E}
    [IsFiniteMeasure μ] (φ : 𝓓(Ω, ℝ)) : (testToLp (μ := μ) φ : E → ℝ) =ᵐ[μ] (φ : E → ℝ) := by
  dsimp only [testToLp]; exact MemLp.coeFn_toLp _

private lemma integral_test_mul_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [OpensMeasurableSpace E] {Ω : TopologicalSpace.Opens E} {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Ω : Set E)) (φ : 𝓓(Ω, ℝ))
    (w : Lp ℝ 2 μ) : (∫ x, (φ : E → ℝ) x * (w : E → ℝ) x) = ⟪testToLp φ, w⟫_ℝ := by
  have h1 : (∫ x, (φ : E → ℝ) x * (w : E → ℝ) x) = ∫ x, (φ : E → ℝ) x * (w : E → ℝ) x ∂μ := by
    rw [congrArg (fun ν ↦ ∫ x, (φ : E → ℝ) x * (w : E → ℝ) x ∂ν) hμ]; symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]
  rw [h1, L2.inner_def]
  exact integral_congr_ae ((testToLp_coeFn (μ := μ) φ).mono fun x hx ↦ by simp [hx, mul_comm])

private lemma tensorTest_tsupport_subset {d : ℕ} (j : Fin d) (φ₁ : 𝓓(unitOpenInterval, ℝ))
    (ψ : 𝓓(unitOpenCubeHat j, ℝ)) :
    tsupport (fun x : Fin d → ℝ ↦
      (φ₁ : ℝ → ℝ) (x j) * (ψ : ({i : Fin d // i ≠ j} → ℝ) → ℝ) (fun i ↦ x i.1)) ⊆
      (Homeomorph.funSplitAt ℝ j).symm '' (tsupport (φ₁ : ℝ → ℝ) ×ˢ tsupport (ψ : _ → ℝ)) := by
  let e := Homeomorph.funSplitAt ℝ j
  have hK := (φ₁.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
    e.symm.continuous
  refine closure_minimal (fun x hx ↦ ⟨e x,
    ⟨subset_tsupport _ fun h0 ↦ hx (by simp [e, Homeomorph.funSplitAt_apply] at h0; simp [h0]),
     subset_tsupport _ fun h0 ↦ hx (by simp [e, Homeomorph.funSplitAt_apply] at h0; simp [h0])⟩,
    e.symm_apply_apply x⟩) hK.isClosed

/-- Tensor product test function `x ↦ φ₁ (x j) * ψ (fun i ↦ x i.1)` on `(0, 1)^d`. -/
noncomputable def tensorTest {d : ℕ} (j : Fin d) (φ₁ : 𝓓(unitOpenInterval, ℝ))
    (ψ : 𝓓(unitOpenCubeHat j, ℝ)) : 𝓓(unitOpenCube d, ℝ) where
  toFun x := (φ₁ : ℝ → ℝ) (x j) * (ψ : ({i : Fin d // i ≠ j} → ℝ) → ℝ) (fun i ↦ x i.1)
  contDiff' :=
    (φ₁.contDiff.comp (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).contDiff).mul
      (ψ.contDiff.comp (ContinuousLinearMap.pi fun i : {i : Fin d // i ≠ j} ↦
        (ContinuousLinearMap.proj i.1 : (Fin d → ℝ) →L[ℝ] ℝ)).contDiff)
  hasCompactSupport' :=
    ((φ₁.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
      (Homeomorph.funSplitAt ℝ j).symm.continuous).of_isClosed_subset (isClosed_tsupport _)
      (tensorTest_tsupport_subset j φ₁ ψ)
  tsupport_subset' := (tensorTest_tsupport_subset j φ₁ ψ).trans <| by
    rintro _ ⟨⟨y, yhat⟩, ⟨hy, hyhat⟩, rfl⟩; rw [unitOpenCube_coe]; intro i _
    rw [Homeomorph.funSplitAt_symm_apply]; split_ifs with hi
    · subst hi; exact unitOpenInterval_coe ▸ φ₁.tsupport_subset hy
    · exact (unitOpenCubeHat_coe j ▸ ψ.tsupport_subset hyhat) ⟨i, hi⟩ trivial
@[simp] theorem tensorTest_apply {d : ℕ} (j : Fin d) (φ₁ : 𝓓(unitOpenInterval, ℝ))
    (ψ : 𝓓(unitOpenCubeHat j, ℝ)) (x : Fin d → ℝ) :
    (tensorTest j φ₁ ψ : (Fin d → ℝ) → ℝ) x =
      (φ₁ : ℝ → ℝ) (x j) * (ψ : ({i : Fin d // i ≠ j} → ℝ) → ℝ) (fun i ↦ x i.1) := by rfl

theorem lineDeriv_tensorTest {d : ℕ} (j : Fin d) (φ₁ : 𝓓(unitOpenInterval, ℝ))
    (ψ : 𝓓(unitOpenCubeHat j, ℝ)) (x : Fin d → ℝ) :
    lineDeriv ℝ (tensorTest j φ₁ ψ : (Fin d → ℝ) → ℝ) x (Pi.single j 1) =
      deriv (φ₁ : ℝ → ℝ) (x j) * (ψ : ({i : Fin d // i ≠ j} → ℝ) → ℝ) (fun i ↦ x i.1) := by
  have hfun : (fun t : ℝ ↦ (tensorTest j φ₁ ψ : (Fin d → ℝ) → ℝ) (x + t • Pi.single j 1)) =
      fun t : ℝ ↦ (φ₁ : ℝ → ℝ) (x j + t) * (ψ : _ → ℝ) (fun i ↦ x i.1) := by
    ext t; simp only [tensorTest_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2; · rw [Pi.single_eq_same, mul_one]
    · funext i; rw [Pi.single_eq_of_ne i.2, mul_zero, add_zero]
  have hd : HasDerivAt (fun t : ℝ ↦ (φ₁ : ℝ → ℝ) (x j + t)) (deriv (φ₁ : ℝ → ℝ) (x j)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ x j + t) 1 0 := by
      simpa using (hasDerivAt_id 0).const_add (x j)
    have h1 : HasDerivAt (φ₁ : ℝ → ℝ) (deriv (φ₁ : ℝ → ℝ) (x j)) (x j + 0) := by
      rw [add_zero]; exact (φ₁.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_one] using h1.comp 0 h0
  change deriv (fun t : ℝ ↦ (tensorTest j φ₁ ψ : (Fin d → ℝ) → ℝ) (x + t • Pi.single j 1)) 0 = _
  rw [hfun]; exact (hd.mul_const _).deriv

/-- Lift a test function `ψ ∈ 𝓓((0, 1)^{i ≠ j}, ℝ)` to `L₂((0, 1)^{i ≠ j})`. -/
noncomputable def testHatToLp {d : ℕ} (j : Fin d) (ψ : 𝓓(unitOpenCubeHat j, ℝ)) :
    Lp ℝ 2 (unitCubeMeasureHat j) := testToLp ψ
theorem testHatToLp_coeFn {d : ℕ} (j : Fin d) (ψ : 𝓓(unitOpenCubeHat j, ℝ)) :
    (testHatToLp j ψ : ({i : Fin d // i ≠ j} → ℝ) → ℝ) =ᵐ[unitCubeMeasureHat j] (ψ : _ → ℝ) :=
  testToLp_coeFn ψ

/-- Lift a 1D test function `φ₁ ∈ 𝓓((0, 1), ℝ)` to `L₂(0, 1)`. -/
noncomputable def test1DToLp (φ₁ : 𝓓(unitOpenInterval, ℝ)) : Lp ℝ 2 unitIntervalMeasure :=
  testToLp φ₁
theorem test1DToLp_coeFn (φ₁ : 𝓓(unitOpenInterval, ℝ)) :
    (test1DToLp φ₁ : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (φ₁ : ℝ → ℝ) := testToLp_coeFn φ₁

/-- Coordinate-slice adjoint `Lp((0, 1)^d) →L[ℝ] Lp(0, 1)` against `ψ ∈ L₂((0, 1)^{i≠j})`. -/
noncomputable def sliceOp {d : ℕ} (j : Fin d) (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) :
    Lp ℝ 2 (unitCubeMeasure d) →L[ℝ] Lp ℝ 2 unitIntervalMeasure := (piSplitMulLeft j ψ).adjoint
theorem sliceOp_def {d : ℕ} (j : Fin d) (ψ : Lp ℝ 2 (unitCubeMeasureHat j)) :
    sliceOp j ψ = (piSplitMulLeft j ψ).adjoint := by rfl

theorem integral_test1D_mul_L2 (φ₁ : 𝓓(unitOpenInterval, ℝ)) (w : Lp ℝ 2 unitIntervalMeasure) :
    (∫ y, (φ₁ : ℝ → ℝ) y * (w : ℝ → ℝ) y) = ⟪test1DToLp φ₁, w⟫_ℝ :=
  integral_test_mul_lp (by rw [unitIntervalMeasure_def, unitOpenInterval_coe]) φ₁ w

theorem inner_test1D_sliceOp {d : ℕ} (j : Fin d) (φ₁ : 𝓓(unitOpenInterval, ℝ))
    (ψ : 𝓓(unitOpenCubeHat j, ℝ)) (w : Lp ℝ 2 (unitCubeMeasure d)) :
    ⟪test1DToLp φ₁, sliceOp j (testHatToLp j ψ) w⟫_ℝ =
      ∫ x, (tensorTest j φ₁ ψ : (Fin d → ℝ) → ℝ) x * (w : (Fin d → ℝ) → ℝ) x := by
  rw [sliceOp_def, ContinuousLinearMap.adjoint_inner_right, piSplitMulLeft_apply,
    show piSplitMul j (test1DToLp φ₁) (testHatToLp j ψ) = testToLp (tensorTest j φ₁ ψ) from
      Lp.ext (by
        filter_upwards [piSplitMul_coeFn j (test1DToLp φ₁) (testHatToLp j ψ),
          testToLp_coeFn (μ := unitCubeMeasure d) (tensorTest j φ₁ ψ),
          (qmp_split_fst j).tendsto_ae.eventually (test1DToLp_coeFn φ₁),
          (qmp_split_snd j).tendsto_ae.eventually (testHatToLp_coeFn j ψ)] with x ha hb h1x h2x
        rw [ha, hb, h1x, h2x]; rfl)]
  exact (integral_test_mul_lp (unitCubeMeasure_eq_restrict d) (tensorTest j φ₁ ψ) w).symm

theorem hat_lp_eq_of_forall_test_inner_eq {d : ℕ} (j : Fin d)
    {z₁ z₂ : Lp ℝ 2 (unitCubeMeasureHat j)}
    (h : ∀ ψ : 𝓓(unitOpenCubeHat j, ℝ), ⟪testHatToLp j ψ, z₁⟫_ℝ = ⟪testHatToLp j ψ, z₂⟫_ℝ) :
    z₁ = z₂ := by
  have hloc (z : Lp ℝ 2 (unitCubeMeasureHat j)) :
      LocallyIntegrableOn (z : ({i : Fin d // i ≠ j} → ℝ) → ℝ)
        (unitOpenCubeHat j : Set _) volume := IntegrableOn.locallyIntegrableOn <| by
    rw [IntegrableOn, ← unitCubeMeasureHat_eq_restrict]
    exact (Lp.memLp z).integrable (by norm_num)
  have hzero := (unitOpenCubeHat j).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hloc z₁).sub (hloc z₂)) fun ψ hψ hψc hψs ↦ by
      let ψt : 𝓓(unitOpenCubeHat j, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
      have hi (z : Lp ℝ 2 (unitCubeMeasureHat j)) := by
        simpa only [smul_eq_mul] using TestFunction.integrable_smul ψt (hloc z)
      have h_int (z) := integral_test_mul_lp (unitCubeMeasureHat_eq_restrict j) ψt z
      have hψt : ⟪testToLp ψt, z₁⟫_ℝ = ⟪testToLp ψt, z₂⟫_ℝ := h ψt
      rw [show (fun x ↦ ψ x • ((z₁ : _ → ℝ) - (z₂ : _ → ℝ)) x) = fun x ↦
            (ψt : _ → ℝ) x * (z₁ : _ → ℝ) x - (ψt : _ → ℝ) x * (z₂ : _ → ℝ) x by
          ext; simp [ψt, mul_sub],
        integral_sub (hi z₁) (hi z₂), h_int z₁, h_int z₂, hψt, sub_self]
  refine Lp.ext ?_
  let d1 : ({i : Fin d // i ≠ j} → ℝ) → ℝ := z₁
  let d2 : ({i : Fin d // i ≠ j} → ℝ) → ℝ := z₂
  change d1 =ᵐ[unitCubeMeasureHat j] d2
  rw [unitCubeMeasureHat_eq_restrict, Filter.EventuallyEq,
    ae_restrict_iff' (unitOpenCubeHat j).isOpen.measurableSet]
  exact hzero.mono fun x hx hxΩ ↦ sub_eq_zero.mp (hx hxΩ)

end TensorSlice

end Papers.arxiv_2204_04436
