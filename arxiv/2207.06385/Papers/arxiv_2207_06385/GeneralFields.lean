module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Papers.arxiv_2207_06385.UnaryForms
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding

import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Units.Log.Covolume
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Reduction Sets and Minkowski Non-Unit-Reducibility Bounds for General Totally Real Fields

This module formalizes Section 3 of `arXiv:2207.06385` for arbitrary totally real number fields
$K$ of degree $n = [K : \mathbb{Q}]$:

1. **Lower bound on the top successive minimum**:
   `covolume_le_successiveMin_last_pow` and `covolume_rpow_le_successiveMin_last` prove
   $\mathrm{covol}(L)^{1/d} \le \lambda_d(L)$ for a full discrete `ℤ`-lattice $L$ ($0 < d$).
2. **Reduction sets, generation modulo $\pm 1$, finite existence, and boundary forms**:
   `IsReductionSet`, `IsNonRedundantReductionSet`, `closure_union_neg_one_eq_top_of_isReductionSet`,
   `exists_finite_isNonRedundantReductionSet`, and
   `exists_mem_reductionDomain_trace_eq_of_isNonRedundantReductionSet`.
3. **Minkowski non-unit-reducibility criterion**:
   `exists_unit_mem_abs_log_ge_of_isReductionSet`, `exists_nonzero_unaryTrace_le_minkowski`,
   `not_isUnitReducible_of_exists_mem_reductionDomain_minkowski_lt`, `sharp_minkowski_bound_iff`,
   and the sharp degree $n \ge 2$ bound `not_isUnitReducible_of_sharp_minkowski_bound`.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 3.
  In Lemma 3, $\mathrm{Tr}(a) \le \mathrm{Tr}(a u^2)$ is even in $u$, so $U$
  generates $(\mathcal{O}_K)^\times$ together with $-1$. In `main.tex:596`, dividing
  $2\,\mathrm{Tr}(a_i) > n(2 + \dots)^{1/n}\mathrm{Nm}(a_i)^{1/n}$ by $2$ yields
  $2(n\pi / 8)^n / \Gamma(n/2 + 1)^2$ on the right-hand side.
-/

public section

open MeasureTheory Module NumberField InfinitePlace NumberField.Units
open scoped Matrix NumberField Pointwise RealInnerProductSpace

namespace Papers.arxiv_2207_06385

section Lemma2

/-- Lower bound on the top successive minimum of a full `ℤ`-lattice wrt a closed unit ball. -/
theorem covolume_le_successiveMin_last_pow_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 0 < Module.finrank ℝ E) {B : ConvexBody E}
    (hB : (B : Set E) = Metric.closedBall 0 1) :
    ZLattice.covolume L volume ≤
      (ZLattice.successiveMin L B ⟨Module.finrank ℝ E - 1, Nat.sub_lt hd zero_lt_one⟩) ^
        Module.finrank ℝ E := by
  have hBint : (0 : E) ∈ interior (B : Set E) := hB ▸ mem_interior.mpr
    ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨a, ha, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L hBint
  let b := basisOfLinearIndependentOfCardEqFinrank' a ha (Fintype.card_fin _)
  have hb : ∀ i, b i = a i := fun i ↦ by simp [b]
  let o : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hhad : |o.toBasis.det b| ≤ ∏ i : Fin (Module.finrank ℝ E), ‖b i‖ := by
    simpa only [Real.norm_eq_abs] using o.norm_det_le_prod_norm b
  have hlast : ∀ i : Fin (Module.finrank ℝ E),
      ‖b i‖ ≤ ZLattice.successiveMin L B ⟨Module.finrank ℝ E - 1, Nat.sub_lt hd zero_lt_one⟩ :=
    fun i ↦ by
      rw [hb, ← div_one ‖a i‖, ← gauge_closedBall zero_le_one, ← hB, (haL i).2]
      exact ZLattice.monotone_successiveMin L hBint (Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt))
  exact (ZLattice.covolume_le_abs_det L b (fun i ↦ hb i ▸ (haL i).1) o).trans <| hhad.trans <|
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hlast i).trans_eq (by simp)

/-- `rpow` lower bound on the top successive minimum of a full `ℤ`-lattice wrt a unit ball. -/
theorem covolume_rpow_le_successiveMin_last_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 0 < Module.finrank ℝ E) {B : ConvexBody E}
    (hB : (B : Set E) = Metric.closedBall 0 1) :
    ZLattice.covolume L volume ^ ((1 : ℝ) / Module.finrank ℝ E) ≤
      ZLattice.successiveMin L B ⟨Module.finrank ℝ E - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  set d := Module.finrank ℝ E
  have hr := Real.rpow_le_rpow (ZLattice.covolume_pos L volume).le
    (covolume_le_successiveMin_last_pow_of_closedBall L hd hB) (by positivity : (0 : ℝ) ≤ 1 / d)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (ZLattice.successiveMin_nonneg L B _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one] at hr

/-- `covolume L ≤ (successiveMin L (euclideanUnitBall d) ⟨d - 1, _⟩) ^ d` in `ℝ^d`. -/
theorem covolume_le_successiveMin_last_pow {d : ℕ} (hd : 0 < d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume L volume ≤
      (ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d)
        ⟨d - 1, by simpa using Nat.sub_lt hd zero_lt_one⟩) ^ d := by
  simpa using covolume_le_successiveMin_last_pow_of_closedBall L (by simpa using hd)
    (ConvexBody.coe_euclideanUnitBall d)

/-- `covolume L ^ (1 / d) ≤ successiveMin L (euclideanUnitBall d) ⟨d - 1, _⟩` in `ℝ^d`. -/
theorem covolume_rpow_le_successiveMin_last {d : ℕ} (hd : 0 < d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume L volume ^ ((1 : ℝ) / d) ≤
      ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d)
        ⟨d - 1, by simpa using Nat.sub_lt hd zero_lt_one⟩ := by
  simpa using covolume_rpow_le_successiveMin_last_of_closedBall L (by simpa using hd)
    (ConvexBody.coe_euclideanUnitBall d)

end Lemma2

section ReductionSets

/-- A set `U : Set (𝓞 K)ˣ` is a **reduction set** for `K` if any totally positive `a : K`
satisfying `Tr(a) ≤ Tr(a u^2)` for all `u ∈ U` is already reduced (`IsReducedUnary a`). -/
def IsReductionSet (K : Type*) [Field K] [NumberField K] (U : Set (𝓞 K)ˣ) : Prop :=
  ∀ a : K, IsTotallyPositive a →
    (∀ u ∈ U, Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2)) →
    IsReducedUnary a

/-- Definitional characterization of `IsReductionSet`. -/
theorem isReductionSet_iff (K : Type*) [Field K] [NumberField K] (U : Set (𝓞 K)ˣ) :
    IsReductionSet K U ↔ ∀ a : K, IsTotallyPositive a →
      (∀ u ∈ U, Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2)) →
      IsReducedUnary a := Iff.rfl

/-- The full unit group `(Set.univ : Set (𝓞 K)ˣ)` is a reduction set. -/
theorem isReductionSet_univ (K : Type*) [Field K] [NumberField K] :
    IsReductionSet K (Set.univ : Set (𝓞 K)ˣ) :=
  fun _ ha h ↦ (isReducedUnary_iff _).mpr ⟨ha, fun u ↦ h u (Set.mem_univ u)⟩

/-- A reduction set `U` is **non-redundant** if removing any element `u ∈ U` breaks reduction:
some totally positive `a : K` satisfies `Tr(a) ≤ Tr(a v^2)` for all `v ∈ U \ {u}` while
`Tr(a u^2) < Tr(a)`. -/
def IsNonRedundantReductionSet (K : Type*) [Field K] [NumberField K] (U : Set (𝓞 K)ˣ) : Prop :=
  IsReductionSet K U ∧
    ∀ u ∈ U, ∃ a : K, IsTotallyPositive a ∧
      (∀ v ∈ U, v ≠ u → Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((v : 𝓞 K) : K) ^ 2)) ∧
      Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) < Algebra.trace ℚ K a

/-- Definitional characterization of `IsNonRedundantReductionSet`. -/
theorem isNonRedundantReductionSet_iff (K : Type*) [Field K] [NumberField K] (U : Set (𝓞 K)ˣ) :
    IsNonRedundantReductionSet K U ↔ IsReductionSet K U ∧
      ∀ u ∈ U, ∃ a : K, IsTotallyPositive a ∧
        (∀ v ∈ U, v ≠ u → Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((v : 𝓞 K) : K) ^ 2)) ∧
        Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) < Algebra.trace ℚ K a := Iff.rfl

private noncomputable def realEmbeddingEquivInfinitePlace (K : Type*) [Field K]
    [IsTotallyReal K] : (K →+* ℝ) ≃ InfinitePlace K where
  toFun σ := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  invFun w := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  left_inv σ := by
    ext x; apply Complex.ofReal_injective
    have hφ : ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) :=
      ComplexEmbedding.isReal_iff.mpr (by ext; simp)
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hφ]; rfl
  right_inv w := by
    dsimp only
    have hcomp : Complex.ofRealHom.comp
        (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)) = w.embedding := by
      ext x; exact InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w) x
    rw [hcomp, InfinitePlace.mk_embedding]

private theorem realEmbeddingEquivInfinitePlace_apply_val {K : Type*} [Field K] [IsTotallyReal K]
    (σ : K →+* ℝ) (x : K) : (realEmbeddingEquivInfinitePlace K σ) x = |σ x| := by
  change ‖(Complex.ofRealHom.comp σ) x‖ = |σ x|; simp [Complex.norm_real, Real.norm_eq_abs]

section ReductionSetTheorems

variable {K : Type*} [Field K] [NumberField K]

/-- Enlarging a reduction set preserves `IsReductionSet`. -/
theorem IsReductionSet.mono {U V : Set (𝓞 K)ˣ} (hU : IsReductionSet K U) (hUV : U ⊆ V) :
    IsReductionSet K V := fun a ha hV ↦ hU a ha fun u hu ↦ hV u (hUV hu)

/-- `1` cannot belong to a non-redundant reduction set. -/
theorem IsNonRedundantReductionSet.one_notMem {U : Set (𝓞 K)ˣ}
    (hU : IsNonRedundantReductionSet K U) : (1 : (𝓞 K)ˣ) ∉ U := fun h1 ↦ by
  obtain ⟨_, _, _, hlt⟩ := hU.2 1 h1; simp at hlt

/-- `-1` cannot belong to a non-redundant reduction set. -/
theorem IsNonRedundantReductionSet.neg_one_notMem {U : Set (𝓞 K)ˣ}
    (hU : IsNonRedundantReductionSet K U) : (-1 : (𝓞 K)ˣ) ∉ U := fun hm1 ↦ by
  obtain ⟨_, _, _, hlt⟩ := hU.2 (-1) hm1
  rw [show (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 = 1 by simp, mul_one] at hlt; exact lt_irrefl _ hlt

/-- Any reduction set `U` together with `-1` generates the full unit group `(𝓞 K)ˣ`. -/
theorem closure_union_neg_one_eq_top_of_isReductionSet [IsTotallyReal K] {U : Set (𝓞 K)ˣ}
    (hU : IsReductionSet K U) : Subgroup.closure (U ∪ {(-1 : (𝓞 K)ˣ)}) = ⊤ := by
  classical
  let H : Subgroup (𝓞 K)ˣ := Subgroup.closure (U ∪ {(-1 : (𝓞 K)ˣ)})
  rw [eq_top_iff]; intro v _
  let S : Set (𝓞 K)ˣ := {w : (𝓞 K)ˣ | ∃ h ∈ H, w = v * h}
  have hfin : {w : (𝓞 K)ˣ | w ∈ S ∧
      unaryTrace (1 : K) (w : K) ≤ unaryTrace (1 : K) (v : K)}.Finite :=
    ((finite_ringOfIntegers_unaryTrace_le (K := K) isTotallyPositive_one
      (unaryTrace (1 : K) (v : K))).preimage Units.val_injective.injOn).subset fun _ hw ↦ hw.2
  have hvF : v ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset hfin).mpr ⟨⟨1, H.one_mem, (mul_one v).symm⟩, le_rfl⟩
  obtain ⟨w₀, hw₀F, hw₀min⟩ :=
    Finset.exists_min_image hfin.toFinset (fun w : (𝓞 K)ˣ ↦ unaryTrace (1 : K) (w : K)) ⟨v, hvF⟩
  obtain ⟨⟨h₀, hh₀H, hw₀eq⟩, _⟩ := (Set.Finite.mem_toFinset hfin).mp hw₀F
  have hw₀_le : ∀ w ∈ S, unaryTrace (1 : K) (w₀ : K) ≤ unaryTrace (1 : K) (w : K) := fun w hwS ↦
    if hw : unaryTrace (1 : K) (w : K) ≤ unaryTrace (1 : K) (v : K) then
      hw₀min w ((Set.Finite.mem_toFinset hfin).mpr ⟨hwS, hw⟩)
    else (hw₀min v hvF).trans (lt_of_not_ge hw).le
  let a : K := ((w₀ : 𝓞 K) : K) ^ 2
  have ha_red : IsReducedUnary a := hU a
    (isTotallyPositive_sq (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero w₀))) fun u hu ↦ by
      have hwuS : w₀ * u ∈ S :=
        ⟨h₀ * u, H.mul_mem hh₀H (Subgroup.subset_closure (Or.inl hu)), by rw [hw₀eq, mul_assoc]⟩
      have hcoe : (((w₀ * u : (𝓞 K)ˣ) : 𝓞 K) : K) = ((w₀ : 𝓞 K) : K) * ((u : 𝓞 K) : K) := by
        simp [RingOfIntegers.coe_eq_algebraMap]
      simpa [unaryTrace_def, a, hcoe, mul_pow] using hw₀_le (w₀ * u) hwuS
  have hle_inv := ((isReducedUnary_iff a).mp ha_red).2 w₀⁻¹
  have hmul_inv : a * (((w₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 = 1 := by
    have hcoe : ((w₀ : 𝓞 K) : K) * (((w₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, map_one]
    calc a * (((w₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
        = (((w₀ : 𝓞 K) : K) * (((w₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) ^ 2 := by dsimp only [a]; ring
      _ = 1 := by rw [hcoe, one_pow]
  rw [hmul_inv, ← unaryTrace_one_right (1 : K), unaryTrace_one_one, ← unaryMin_one (K := K)]
    at hle_inv
  have hmem_min : (w₀ : 𝓞 K) ∈ minimalVectors (1 : K) :=
    (mem_minimalVectors_iff _ _).mpr <| le_antisymm (by simpa [unaryTrace_def, a] using hle_inv)
      (unaryMin_le isTotallyPositive_one (Units.ne_zero w₀))
  rw [minimalVectors_one] at hmem_min
  have hw₀H : w₀ ∈ H := by
    rcases hmem_min with h1 | hm1
    · rw [show w₀ = 1 from Units.ext h1]; exact H.one_mem
    · rw [show w₀ = -1 from Units.ext (by simpa using hm1)]
      exact Subgroup.subset_closure (Or.inr rfl)
  rw [show v = w₀ * h₀⁻¹ by rw [hw₀eq, mul_inv_cancel_right]]
  exact H.mul_mem hw₀H (H.inv_mem hh₀H)

private theorem exists_unit_sq_lt_one_on_subset [IsTotallyReal K]
    {I : Finset (K →+* ℝ)} (_hne : I.Nonempty) (hprop : I ≠ Finset.univ) :
    ∃ u : (𝓞 K)ˣ, ∀ σ ∈ I, (σ (u : K)) ^ 2 < 1 := by
  classical
  let e := realEmbeddingEquivInfinitePlace K
  let J : Finset (InfinitePlace K) := I.image e
  have hJcne : Jᶜ.Nonempty := by
    obtain ⟨σ, hσ⟩ : ∃ σ : K →+* ℝ, σ ∉ I := by
      by_contra! h; exact hprop (Finset.eq_univ_iff_forall.mpr h)
    exact ⟨e σ, Finset.mem_compl.mpr fun hm ↦
      let ⟨τ, hτI, hτeq⟩ := Finset.mem_image.mp hm; hσ ((e.injective hτeq) ▸ hτI)⟩
  let v : InfinitePlace K → ℝ := fun w ↦ if w ∈ J then -((Jᶜ.card : ℕ) : ℝ) else (J.card : ℝ)
  have hv_sum : ∑ w : InfinitePlace K, v w = 0 := by
    rw [← Finset.sum_add_sum_compl J v,
      Finset.sum_congr rfl fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h,
      Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_compl.mp hw)]
    simp [nsmul_eq_mul]; ring
  let y₀ : NumberField.Units.dirichletUnitTheorem.logSpace K := fun w ↦ v w.1
  have hy₀ : TauCeti.NumberField.Units.logSpaceExtend K y₀ = v :=
    TauCeti.NumberField.Units.logSpaceExtend_eq_self hv_sum
  let b' := (NumberField.Units.basisUnitLattice K).ofZLatticeBasis ℝ
    (NumberField.Units.unitLattice K)
  let c : Fin (NumberField.Units.rank K) → ℝ := fun i ↦ b'.repr y₀ i
  let M : ℝ := ∑ i, ∑ w : InfinitePlace K, |TauCeti.NumberField.Units.logSpaceExtend K (b' i) w|
  let N : ℕ := Nat.floor M + 2
  have hMN : M < (N : ℝ) := (Nat.lt_floor_add_one M).trans (by dsimp only [N]; push_cast; linarith)
  let m : Fin (NumberField.Units.rank K) → ℤ := fun i ↦ ⌊(N : ℝ) * c i⌋
  let u : (𝓞 K)ˣ := ∏ i, NumberField.Units.fundSystem K i ^ m i
  refine ⟨u, fun σ hσ ↦ ?_⟩
  let w : InfinitePlace K := e σ
  have hdiff : Real.log (w (u : K)) - (N : ℝ) * v w =
      ∑ i, ((m i : ℝ) - (N : ℝ) * c i) * TauCeti.NumberField.Units.logSpaceExtend K (b' i) w := by
    have heval := congrFun (TauCeti.NumberField.Units.logSpaceExtend_logEmbedding u) w
    have hle : NumberField.Units.logEmbedding K (Additive.ofMul u) = ∑ i, (m i : ℝ) • b' i := by
      dsimp only [u]; rw [ofMul_prod, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ofMul_zpow, map_zsmul, Int.cast_smul_eq_zsmul, NumberField.Units.logEmbedding_fundSystem,
        ← Basis.ofZLatticeBasis_apply ℝ (NumberField.Units.unitLattice K)
          (NumberField.Units.basisUnitLattice K) i]
    have hy₀_repr : (N : ℝ) • y₀ = ∑ i, ((N : ℝ) * c i) • b' i := by
      conv_lhs => rw [← b'.sum_repr y₀]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul (N : ℝ) (c i) (b' i)
    rw [hle, map_sum] at heval
    have hv_repr : (N : ℝ) • v =
        ∑ i, ((N : ℝ) * c i) • TauCeti.NumberField.Units.logSpaceExtend K (b' i) := by
      rw [← hy₀, ← map_smul, hy₀_repr, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    have h1 : Real.log (w (u : K)) =
        ∑ i, (m i : ℝ) * TauCeti.NumberField.Units.logSpaceExtend K (b' i) w := by
      simpa [IsTotallyReal.mult_eq w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
        using heval.symm
    have h2 : (N : ℝ) * v w =
        ∑ i, ((N : ℝ) * c i) * TauCeti.NumberField.Units.logSpaceExtend K (b' i) w := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv_repr w
    rw [h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff_le : |Real.log (w (u : K)) - (N : ℝ) * v w| ≤ M := by
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ ?_).trans <| Finset.sum_le_sum fun i _ ↦
        (one_mul _).trans_le <| Finset.single_le_sum
          (f := fun w' ↦ |TauCeti.NumberField.Units.logSpaceExtend K (b' i) w'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
    rw [abs_mul]
    have hfl : (m i : ℝ) ≤ (N : ℝ) * c i := Int.floor_le _
    have hlt : (N : ℝ) * c i < (m i : ℝ) + 1 := Int.lt_floor_add_one _
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hvw : v w ≤ -1 := by
    have hcard : (1 : ℝ) ≤ ((Jᶜ.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJcne
    rw [show v w = -((Jᶜ.card : ℕ) : ℝ) from
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image_of_mem e hσ) h]; linarith
  have hlog_neg : Real.log (w (u : K)) < 0 := by
    have hmul : (N : ℝ) * v w ≤ -(N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [(abs_le.mp hdiff_le).2]
  have hw_lt := (Real.log_neg_iff (NumberField.Units.pos_at_place u w)).mp hlog_neg
  rw [realEmbeddingEquivInfinitePlace_apply_val] at hw_lt
  rw [← sq_abs]; nlinarith [abs_nonneg (σ (u : K))]

private theorem exists_ratio_bound_of_isReduced_contracting [IsTotallyReal K]
    (hn : 2 ≤ Module.finrank ℚ K) :
    ∃ (S₁ : Finset (𝓞 K)ˣ) (C₀ : ℝ), 1 ≤ C₀ ∧ ∀ a : K, IsTotallyPositive a →
      (∀ u ∈ S₁, Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2)) →
      ∀ σ τ : K →+* ℝ, σ a ≤ C₀ * τ a := by
  classical
  let P := Finset.univ.powerset.filter fun I : Finset (K →+* ℝ) ↦ I.Nonempty ∧ I ≠ Finset.univ
  have hP : ∀ I ∈ P, ∃ u : (𝓞 K)ˣ, ∀ σ ∈ I, (σ (u : K)) ^ 2 < 1 := fun I hI ↦
    exists_unit_sq_lt_one_on_subset (Finset.mem_filter.mp hI).2.1 (Finset.mem_filter.mp hI).2.2
  choose uI huI using fun I : {I : Finset (K →+* ℝ) // I ∈ P} ↦ hP I.1 I.2
  let S₁ : Finset (𝓞 K)ˣ := P.attach.image uI
  let denom : (𝓞 K)ˣ → ℝ := fun u ↦
    let T := Finset.univ.filter fun σ : K →+* ℝ ↦ (σ (u : K)) ^ 2 < 1
    if hT : T.Nonempty then T.inf' hT (fun σ ↦ 1 - (σ (u : K)) ^ 2) else 1
  let numer : (𝓞 K)ˣ → ℝ := fun u ↦ ∑ σ : K →+* ℝ, max ((σ (u : K)) ^ 2 - 1) 0
  let B : (𝓞 K)ˣ → ℝ := fun u ↦ max (numer u / denom u) 1
  have hdenom_pos : ∀ u : (𝓞 K)ˣ, 0 < denom u := fun u ↦ by
    dsimp only [denom]; split_ifs with hT
    · exact (Finset.lt_inf'_iff hT).mpr fun σ hσ ↦ sub_pos.mpr (Finset.mem_filter.mp hσ).2
    · exact zero_lt_one
  let Bmax : ℝ := if hS : S₁.Nonempty then S₁.sup' hS B else 1
  have hBmax_ge : 1 ≤ Bmax := by
    dsimp only [Bmax]; split_ifs with hS
    · obtain ⟨u₀, hu₀⟩ := hS; exact (le_max_right _ _).trans (Finset.le_sup' B hu₀)
    · exact le_rfl
  let n : ℕ := Module.finrank ℚ K
  refine ⟨S₁, Bmax ^ (n - 1), one_le_pow₀ hBmax_ge, fun a ha hred σ₀ τ₀ ↦ ?_⟩
  obtain ⟨σmin, _, hσmin⟩ := Finset.exists_min_image (Finset.univ : Finset (K →+* ℝ)) (fun σ ↦ σ a)
    ⟨Classical.choice (IsTotallyReal.nonempty_ringHom_real (K := K)), Finset.mem_univ _⟩
  have hstep : ∀ (I : Finset (K →+* ℝ)) (hIne : I.Nonempty) (hIprop : I ≠ Finset.univ)
      {Mhi Mlo : ℝ} (hMhi : ∀ σ ∈ I, Mhi ≤ σ a) (hMlo : ∀ τ ∉ I, τ a ≤ Mlo),
      0 < Mlo → Mhi ≤ Bmax * Mlo := by
    intro I hIne hIprop Mhi Mlo hMhi hMlo hMlo_pos
    have hIP : I ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I),
      hIne, hIprop⟩
    let u : (𝓞 K)ˣ := uI ⟨I, hIP⟩
    have huS₁ : u ∈ S₁ := Finset.mem_image_of_mem uI (Finset.mem_attach P ⟨I, hIP⟩)
    have htr : ((Algebra.trace ℚ K a : ℚ) : ℝ) ≤
        ((Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) := Rat.cast_le.mpr (hred u huS₁)
    rw [← unaryTrace_one_right, unaryTrace_eq_sum_real,
      ← unaryTrace_one_right, unaryTrace_eq_sum_real] at htr
    simp only [map_one, one_pow, mul_one, map_mul, map_pow] at htr
    have hsplit : ∑ σ ∈ I, σ a * (1 - (σ (u : K)) ^ 2) ≤
        ∑ τ ∈ Iᶜ, τ a * ((τ (u : K)) ^ 2 - 1) := by
      have hsum_nonneg : 0 ≤ ∑ σ : K →+* ℝ, σ a * ((σ (u : K)) ^ 2 - 1) := by
        rw [show ∑ σ : K →+* ℝ, σ a * ((σ (u : K)) ^ 2 - 1) =
          ∑ σ : K →+* ℝ, σ a * (σ (u : K)) ^ 2 - ∑ σ : K →+* ℝ, σ a by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        linarith
      rw [← Finset.sum_add_sum_compl I (fun σ ↦ σ a * ((σ (u : K)) ^ 2 - 1)),
        show ∑ σ ∈ I, σ a * ((σ (u : K)) ^ 2 - 1) = - ∑ σ ∈ I, σ a * (1 - (σ (u : K)) ^ 2) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        at hsum_nonneg
      linarith
    have hlhs : denom u * Mhi ≤ ∑ σ ∈ I, σ a * (1 - (σ (u : K)) ^ 2) := by
      obtain ⟨σ₁, hσ₁I⟩ := hIne
      have hsingle := Finset.single_le_sum (f := fun σ ↦ σ a * (1 - (σ (u : K)) ^ 2))
        (fun σ hσ ↦ mul_nonneg (ha.pos_of_ringHom_real σ).le
          (sub_nonneg.mpr (huI ⟨I, hIP⟩ σ hσ).le)) hσ₁I
      have hσ₁T : σ₁ ∈ Finset.univ.filter fun σ : K →+* ℝ ↦ (σ (u : K)) ^ 2 < 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ σ₁, huI ⟨I, hIP⟩ σ₁ hσ₁I⟩
      have hdenom_le : denom u ≤ 1 - (σ₁ (u : K)) ^ 2 := by
        dsimp only [denom]; split_ifs with hT
        · exact Finset.inf'_le (fun σ ↦ 1 - (σ (u : K)) ^ 2) hσ₁T
        · exact absurd ⟨σ₁, hσ₁T⟩ hT
      have h1 := mul_le_mul_of_nonneg_left (hMhi σ₁ hσ₁I) (hdenom_pos u).le
      have h2 := mul_le_mul_of_nonneg_right hdenom_le (ha.pos_of_ringHom_real σ₁).le
      linarith [mul_comm (1 - (σ₁ (u : K)) ^ 2) (σ₁ a), hsingle]
    have hrhs : ∑ τ ∈ Iᶜ, τ a * ((τ (u : K)) ^ 2 - 1) ≤ numer u * Mlo := by
      refine (Finset.sum_le_sum fun τ hτ ↦ ?_).trans <|
        (Finset.sum_mul _ _ _).symm.trans_le <| mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ le_max_right _ _) hMlo_pos.le
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (ha.pos_of_ringHom_real τ).le).trans <|
        (mul_le_mul_of_nonneg_right (hMlo τ (Finset.mem_compl.mp hτ)) (le_max_right _ _)).trans_eq
          (mul_comm _ _)
    have hdiv : Mhi ≤ (numer u / denom u) * Mlo := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hdenom_pos u)]
      linarith [hlhs.trans (hsplit.trans hrhs), mul_comm (denom u) Mhi]
    have hB : numer u / denom u ≤ Bmax := by
      have hSne : S₁.Nonempty := ⟨u, huS₁⟩
      have hB_eq : Bmax = S₁.sup' hSne B := by dsimp only [Bmax]; split_ifs; rfl
      exact (le_max_left _ _).trans (hB_eq ▸ Finset.le_sup' B huS₁)
    exact hdiv.trans (mul_le_mul_of_nonneg_right hB hMlo_pos.le)
  let A : ℕ → Finset (K →+* ℝ) := fun k ↦
    Finset.univ.filter fun σ : K →+* ℝ ↦ σ a ≤ Bmax ^ k * σmin a
  have hind : ∀ k : ℕ, A k = Finset.univ ∨ k + 1 ≤ (A k).card := fun k ↦ by
    induction k with
    | zero =>
      exact Or.inr (Finset.card_pos.mpr ⟨σmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩)
    | succ k ih =>
      have hsub : A k ⊆ A (k + 1) := fun σ hσ ↦ by
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨hσ.1, hσ.2.trans (mul_le_mul_of_nonneg_right ?_
          (ha.pos_of_ringHom_real σmin).le)⟩
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) k) hBmax_ge
      rcases ih with hAk | hcard
      · exact Or.inl (Finset.eq_univ_iff_forall.mpr fun σ ↦ hsub (hAk ▸ Finset.mem_univ σ))
      · by_cases hAk_univ : A k = Finset.univ
        · exact Or.inl (Finset.eq_univ_iff_forall.mpr fun σ ↦ hsub (hAk_univ ▸ Finset.mem_univ σ))
        · right
          let I := (A k)ᶜ
          have hIne : I.Nonempty := by
            obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ A k := by
              by_contra! h; exact hAk_univ (Finset.eq_univ_iff_forall.mpr h)
            exact ⟨σ, Finset.mem_compl.mpr hσ⟩
          have hσmin_Ak : σmin ∈ A k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_mul_of_one_le_left (ha.pos_of_ringHom_real σmin).le (one_le_pow₀ hBmax_ge)⟩
          have hIprop : I ≠ Finset.univ := fun hI ↦
            Finset.mem_compl.mp (show σmin ∈ I by rw [hI]; exact Finset.mem_univ σmin) hσmin_Ak
          obtain ⟨σ₁, hσ₁I, hσ₁min⟩ := Finset.exists_min_image I (fun σ ↦ σ a) hIne
          have hbound := hstep I hIne hIprop hσ₁min
            (fun τ hτ ↦ (Finset.mem_filter.mp (Finset.notMem_compl.mp hτ)).2)
            (mul_pos (pow_pos (by linarith) k) (ha.pos_of_ringHom_real σmin))
          have hσ₁_Ak1 : σ₁ ∈ A (k + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rwa [pow_succ, mul_comm (Bmax ^ k) Bmax, mul_assoc]⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun hEq ↦ Finset.mem_compl.mp hσ₁I (hEq ▸ hσ₁_Ak1)⟩)
          omega
  have hfinal : A (n - 1) = Finset.univ := by
    rcases hind (n - 1) with h | hcard
    · exact h
    · apply Finset.eq_univ_of_card
      have hcard_univ : Fintype.card (K →+* ℝ) = n := card_ringHom_real
      have hle_univ := Finset.card_le_univ (A (n - 1))
      rw [hcard_univ] at hle_univ ⊢; omega
  exact ((Finset.mem_filter.mp (hfinal ▸ Finset.mem_univ σ₀)).2).trans
    (mul_le_mul_of_nonneg_left (hσmin τ₀ (Finset.mem_univ τ₀)) (pow_nonneg (by linarith) _))

/-- Every totally real number field admits a finite non-redundant reduction set. -/
theorem exists_finite_isNonRedundantReductionSet [IsTotallyReal K] :
    ∃ U : Finset (𝓞 K)ˣ, IsNonRedundantReductionSet K (U : Set (𝓞 K)ˣ) := by
  classical
  have hfin_red : ∃ U₀ : Finset (𝓞 K)ˣ, IsReductionSet K (U₀ : Set (𝓞 K)ˣ) := by
    by_cases hn1 : Module.finrank ℚ K = 1
    · refine ⟨∅, fun a ha _ ↦ (isReducedUnary_iff a).mpr ⟨ha, fun u ↦ ?_⟩⟩
      have htor : NumberField.Units.torsion K = ⊤ :=
        TauCeti.NumberField.Units.torsion_eq_top_of_rank_eq_zero
          (NumberField.Units.rank_eq_zero_of_finrank_eq_one K hn1)
      obtain ⟨σ⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
      rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal
        (IsTotallyReal.isReal (InfinitePlace.mk (Complex.ofRealHom.comp σ)))
        ⟨u, htor ▸ Subgroup.mem_top u⟩ with h1 | hm1
      · rw [show u = 1 from h1]; simp
      · rw [show u = -1 from hm1]; simp
    · have hn2 : 2 ≤ Module.finrank ℚ K := by
        have hpos := Module.finrank_pos (R := ℚ) (M := K); omega
      obtain ⟨S₁, C₀, hC₀, hratio⟩ := exists_ratio_bound_of_isReduced_contracting (K := K) hn2
      let n : ℕ := Module.finrank ℚ K
      let R : ℝ := Real.sqrt (n * C₀)
      have hfinS₂ : {v : (𝓞 K)ˣ | ∀ σ : K →+* ℝ, |σ (v : K)| ≤ R}.Finite :=
        (finite_ringOfIntegers_of_forall_realEmbedding_abs_le (K := K) R).preimage
          Units.val_injective.injOn
      refine ⟨S₁ ∪ hfinS₂.toFinset, fun a ha hU₀ ↦ (isReducedUnary_iff a).mpr ⟨ha, fun v ↦ ?_⟩⟩
      by_cases hv : ∀ σ : K →+* ℝ, |σ (v : K)| ≤ R
      · exact hU₀ v (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfinS₂).mpr hv))
      · push Not at hv; obtain ⟨σ₀, hσ₀⟩ := hv
        have hsq_gt : (n : ℝ) * C₀ < (σ₀ (v : K)) ^ 2 := by
          have h2 : R ^ 2 < |σ₀ (v : K)| ^ 2 := by nlinarith [Real.sqrt_nonneg (n * C₀)]
          rwa [Real.sq_sqrt (by positivity), sq_abs] at h2
        rw [← Rat.cast_le (K := ℝ), ← unaryTrace_one_right, unaryTrace_eq_sum_real,
          ← unaryTrace_one_right, unaryTrace_eq_sum_real]
        simp only [map_one, one_pow, mul_one, map_mul, map_pow]
        have hterm_ge := Finset.single_le_sum (f := fun σ : K →+* ℝ ↦ σ a * (σ (v : K)) ^ 2)
          (fun σ _ ↦ mul_nonneg (ha.pos_of_ringHom_real σ).le (sq_nonneg _)) (Finset.mem_univ σ₀)
        have hsum_le : ∑ τ : K →+* ℝ, τ a ≤ (n : ℝ) * (C₀ * σ₀ a) :=
          (Finset.sum_le_sum fun τ _ ↦ hratio a ha
            (fun u hu ↦ hU₀ u (Finset.mem_union_left _ hu)) τ σ₀).trans_eq <| by
              rw [Finset.sum_const, Finset.card_univ, card_ringHom_real, nsmul_eq_mul]
        exact hsum_le.trans ((by nlinarith [ha.pos_of_ringHom_real σ₀] :
          (n : ℝ) * (C₀ * σ₀ a) ≤ σ₀ a * (σ₀ (v : K)) ^ 2).trans hterm_ge)
  obtain ⟨U₀, hU₀⟩ := hfin_red
  let P : Finset (Finset (𝓞 K)ˣ) :=
    U₀.powerset.filter fun V ↦ IsReductionSet K (V : Set (𝓞 K)ˣ)
  obtain ⟨U, hUP, hUmin⟩ := Finset.exists_min_image P Finset.card
    ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hU₀⟩⟩
  have hU_red : IsReductionSet K (U : Set (𝓞 K)ˣ) := (Finset.mem_filter.mp hUP).2
  refine ⟨U, hU_red, fun u huU ↦ ?_⟩
  have hV_not_red : ¬ IsReductionSet K ((U.erase u : Finset (𝓞 K)ˣ) : Set (𝓞 K)ˣ) := fun hV ↦ by
    have hVsub := Finset.mem_powerset.mpr
      ((Finset.erase_subset u U).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hUP).1))
    have := hUmin (U.erase u) (Finset.mem_filter.mpr ⟨hVsub, hV⟩)
    have := Finset.card_erase_lt_of_mem huU; omega
  rw [isReductionSet_iff] at hV_not_red; push Not at hV_not_red
  obtain ⟨a, ha, hVa, ha_not_red⟩ := hV_not_red
  refine ⟨a, ha, fun v hvU hvu ↦ hVa v (Finset.mem_erase.mpr ⟨hvu, hvU⟩), ?_⟩
  by_contra! hge
  exact ha_not_red (hU_red a ha fun v hvU ↦ by
    rcases eq_or_ne v u with rfl | hvu
    · exact hge
    · exact hVa v (Finset.mem_erase.mpr ⟨hvu, hvU⟩))

/-- If `U` is a non-redundant reduction set for `K`, then for every `u ∈ U` there exists
`a ∈ reductionDomain K` with `Algebra.trace ℚ K a = Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2)`. -/
theorem exists_mem_reductionDomain_trace_eq_of_isNonRedundantReductionSet [IsTotallyReal K]
    {U : Set (𝓞 K)ˣ} (hU : IsNonRedundantReductionSet K U) {u : (𝓞 K)ˣ} (hu : u ∈ U) :
    ∃ a ∈ reductionDomain K,
      Algebra.trace ℚ K a = Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) := by
  obtain ⟨b, hb, hb_other, hb_lt⟩ := hU.2 u hu
  have hu_not_min : (u : 𝓞 K) ∉ minimalVectors (1 : K) := by
    rw [minimalVectors_one]; rintro (h1 | hm1)
    · exact hU.one_notMem ((show u = 1 from Units.ext h1) ▸ hu)
    · exact hU.neg_one_notMem ((show u = -1 from Units.ext (by simpa using hm1)) ▸ hu)
  have hd₁ : 0 < Algebra.trace ℚ K (((u : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K (1 : K) := by
    have hmin_lt := lt_of_le_of_ne (unaryMin_le isTotallyPositive_one (Units.ne_zero u))
      (Ne.symm ((mem_minimalVectors_iff (1 : K) (u : 𝓞 K)).not.mp hu_not_min))
    rw [unaryMin_one, ← unaryTrace_one_one (K := K)] at hmin_lt
    simpa [unaryTrace_def] using sub_pos.mpr hmin_lt
  have hd₂ := sub_pos.mpr hb_lt
  let d₁ : ℚ := Algebra.trace ℚ K (((u : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K (1 : K)
  let d₂ : ℚ := Algebra.trace ℚ K b - Algebra.trace ℚ K (b * ((u : 𝓞 K) : K) ^ 2)
  let t : ℚ := d₁ / (d₁ + d₂)
  have ht₀ : 0 < t := div_pos hd₁ (add_pos hd₁ hd₂)
  have ht₁ : t < 1 := (div_lt_one (add_pos hd₁ hd₂)).mpr (by linarith)
  let a : K := ((1 - t : ℚ) : K) * 1 + (t : K) * b
  have htr_comb : ∀ v : (𝓞 K)ˣ,
      Algebra.trace ℚ K (a * ((v : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K a =
        (1 - t) * (Algebra.trace ℚ K (((v : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K (1 : K)) +
          t * (Algebra.trace ℚ K (b * ((v : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K b) := fun v ↦ by
    have h0 := unaryTrace_add_left (((1 - t : ℚ) : K) * 1) ((t : K) * b) 1
    have h1 := unaryTrace_add_left (((1 - t : ℚ) : K) * 1) ((t : K) * b) ((v : 𝓞 K) : K)
    rw [unaryTrace_ratCast_mul_left, unaryTrace_ratCast_mul_left] at h0 h1
    simp only [unaryTrace_def, one_pow, mul_one, one_mul] at h0 h1
    have ha_eq' : a = ((1 - t : ℚ) : K) + (t : K) * b := by dsimp only [a]; ring
    rw [ha_eq', h0, h1]; ring
  have htr_u : Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K a = 0 := by
    rw [htr_comb u,
      show Algebra.trace ℚ K (((u : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K (1 : K) = d₁ from rfl,
      show Algebra.trace ℚ K (b * ((u : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K b = -d₂ by
        dsimp only [d₂]; ring]
    have hne : d₁ + d₂ ≠ 0 := (add_pos hd₁ hd₂).ne'
    dsimp only [t]; field_simp; ring
  have ha_red : IsReducedUnary a := hU.1 a
    (isTotallyPositive_convex_comb isTotallyPositive_one hb ht₀ ht₁) fun v hv ↦ by
      rcases eq_or_ne v u with rfl | hvu
      · linarith [htr_u]
      · have h1v : 0 ≤ Algebra.trace ℚ K (((v : 𝓞 K) : K) ^ 2) - Algebra.trace ℚ K (1 : K) := by
          simpa using sub_nonneg.mpr (((isReducedUnary_iff (1 : K)).mp isReducedUnary_one).2 v)
        have hdiff := add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁.le) h1v)
          (mul_nonneg ht₀.le (sub_nonneg.mpr (hb_other v hv hvu)))
        rw [← htr_comb v] at hdiff; linarith
  exact ⟨a, (mem_reductionDomain_iff a).mpr ha_red, by linarith [htr_u]⟩

end ReductionSetTheorems

end ReductionSets

section MinkowskiCriterion

private noncomputable def eLogHom (K : Type*) [Field K] [NumberField K] :
    Additive (𝓞 K)ˣ →+ TauCeti.euclideanLogSpace K :=
  ((TauCeti.euclideanLogSpaceEquiv K).symm.toLinearMap.toAddMonoidHom).comp
    (TauCeti.unitLogEmbedding K)

/-- Equivalence between the `(2 + exp(...))` / `(nπ/8)^n` form and the `(1 + (1/2) exp(...))` /
`2(nπ/8)^n` form of the sharp Minkowski bound. -/
theorem sharp_minkowski_bound_iff (K : Type*) [Field K] [NumberField K] :
    |(NumberField.discr K : ℝ)| /
        (2 + Real.exp ((2 / Real.sqrt (Module.finrank ℚ K)) *
          (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((Module.finrank ℚ K : ℝ) - 1)))) ≤
        ((Module.finrank ℚ K : ℝ) * Real.pi / 8) ^ Module.finrank ℚ K /
          (Real.Gamma ((Module.finrank ℚ K : ℝ) / 2 + 1)) ^ 2 ↔
      |(NumberField.discr K : ℝ)| /
        (1 + (1 / 2 : ℝ) * Real.exp ((2 / Real.sqrt (Module.finrank ℚ K)) *
          (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((Module.finrank ℚ K : ℝ) - 1)))) ≤
        2 * (((Module.finrank ℚ K : ℝ) * Real.pi / 8) ^ Module.finrank ℚ K) /
          (Real.Gamma ((Module.finrank ℚ K : ℝ) / 2 + 1)) ^ 2 := by
  set n : ℕ := Module.finrank ℚ K
  set E := Real.exp ((2 / Real.sqrt n) *
    (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1)))
  set R := ((n : ℝ) * Real.pi / 8) ^ n / (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2
  have h1 : 0 < 1 + (1 / 2 : ℝ) * E := by positivity
  rw [show 2 + E = 2 * (1 + (1 / 2 : ℝ) * E) by ring,
    show 2 * (((n : ℝ) * Real.pi / 8) ^ n) / (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 = 2 * R by
      dsimp only [R]; ring,
    div_le_iff₀ (mul_pos two_pos h1), div_le_iff₀ h1]
  constructor <;> intro h <;> linarith

section MinkowskiTheorems

variable {K : Type*} [Field K] [NumberField K]

private theorem eLogHom_apply_equiv (v : Additive (𝓞 K)ˣ) :
    TauCeti.euclideanLogSpaceEquiv K (eLogHom K v) = TauCeti.unitLogEmbedding K v :=
  (TauCeti.euclideanLogSpaceEquiv K).apply_symm_apply _

private theorem eLogHom_apply_val (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    ((eLogHom K (Additive.ofMul u) : TauCeti.euclideanLogSpace K) :
      EuclideanSpace ℝ (InfinitePlace K)) w = (w.mult : ℝ) * Real.log (w (u : K)) := by
  rw [← TauCeti.euclideanLogSpaceEquiv_apply K, eLogHom_apply_equiv,
    TauCeti.unitLogEmbedding_apply]; rfl

private theorem finrank_euclideanLogSpace [IsTotallyReal K] :
    Module.finrank ℝ (TauCeti.euclideanLogSpace K) = Module.finrank ℚ K - 1 := by
  have h1 : Module.finrank ℝ (TauCeti.euclideanLogSpace K) = NumberField.Units.rank K := by
    rw [LinearEquiv.finrank_eq (TauCeti.euclideanLogCoordinates K).toLinearEquiv,
      NumberField.Units.finrank_eq_rank]
  have h2 := NumberField.Units.rank_add_nrComplexPlaces_add_one K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, add_zero] at h2; omega

private theorem covolume_euclideanUnitLattice_eq_sqrt_finrank [IsTotallyReal K] :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) volume =
      Real.sqrt (Module.finrank ℚ K) * NumberField.Units.regulator K := by
  rw [TauCeti.covolume_euclideanUnitLattice]
  have h2 := NumberField.Units.rank_add_nrComplexPlaces_add_one K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, add_zero] at h2
  rw [show (NumberField.Units.rank K : ℝ) + 1 = (Module.finrank ℚ K : ℝ) by exact_mod_cast h2]

private theorem span_eLogHom_eq_top [IsTotallyReal K] {U : Finset (𝓞 K)ˣ}
    (hU : IsReductionSet K (U : Set (𝓞 K)ˣ)) :
    Submodule.span ℝ ((fun u : (𝓞 K)ˣ ↦ eLogHom K (Additive.ofMul u)) '' (U : Set (𝓞 K)ˣ)) = ⊤ := by
  let S := (fun u : (𝓞 K)ˣ ↦ eLogHom K (Additive.ofMul u)) '' (U : Set (𝓞 K)ˣ)
  have hlat_le : TauCeti.euclideanUnitLattice K ≤ Submodule.span ℤ S := fun x hx ↦ by
    obtain ⟨v, hv⟩ := (TauCeti.mem_fullUnitLattice K _).mp
      ((TauCeti.mem_euclideanUnitLattice_iff K x).mp hx)
    have hx_eq : x = eLogHom K (Additive.ofMul v.toMul) :=
      (TauCeti.euclideanLogSpaceEquiv K).injective
        (by rw [eLogHom_apply_equiv, ofMul_toMul]; exact hv.symm)
    rw [hx_eq]
    refine Subgroup.closure_induction (p := fun y _ ↦
      eLogHom K (Additive.ofMul y) ∈ Submodule.span ℤ S) ?_ (by simp [map_zero])
      (fun a b _ _ ha hb ↦ by rw [ofMul_mul, map_add]; exact Submodule.add_mem _ ha hb)
      (fun a _ ha ↦ by rw [ofMul_inv, map_neg]; exact Submodule.neg_mem _ ha)
      (closure_union_neg_one_eq_top_of_isReductionSet hU ▸ Subgroup.mem_top v.toMul)
    rintro y (hyU | rfl)
    · exact Submodule.subset_span ⟨y, hyU, rfl⟩
    · have h0 : eLogHom K (Additive.ofMul (-1 : (𝓞 K)ˣ)) = 0 :=
        (TauCeti.euclideanLogSpaceEquiv K).injective <| by
          have htor : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K :=
            (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by simp⟩)
          rw [eLogHom_apply_equiv, map_zero]
          exact (TauCeti.unitLogEmbedding_eq_zero_iff K _).mpr htor
      rw [h0]; exact Submodule.zero_mem _
  exact top_unique <|
    (IsZLattice.span_top (K := ℝ) (L := TauCeti.euclideanUnitLattice K)).symm.trans_le <|
      (Submodule.span_mono hlat_le).trans <| Submodule.span_le.mpr fun x hx ↦
        Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span ℝ S)
          (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun c y _ hy ↦ Int.cast_smul_eq_zsmul ℝ c y ▸ Submodule.smul_mem _ (c : ℝ) hy) hx

/-- In a totally real number field of degree `n ≥ 2`, any finite reduction set `U` contains a
unit `u ∈ U` whose logarithmic vector has `ℓ^∞` norm at least `(1 / √n) * R_K^{1/(n-1)}`. -/
theorem exists_unit_mem_abs_log_ge_of_isReductionSet [IsTotallyReal K]
    (hn : 2 ≤ Module.finrank ℚ K) {U : Finset (𝓞 K)ˣ}
    (hU : IsReductionSet K (U : Set (𝓞 K)ˣ)) :
    ∃ (u : (𝓞 K)ˣ) (_ : u ∈ U) (w : InfinitePlace K),
      (1 / Real.sqrt (Module.finrank ℚ K)) *
        (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((Module.finrank ℚ K : ℝ) - 1)) ≤
        |Real.log (w (u : K))| := by
  classical
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := by omega
  have hr_pos : 0 < Module.finrank ℝ (TauCeti.euclideanLogSpace K) := by
    rw [finrank_euclideanLogSpace]; omega
  let S := (fun u : (𝓞 K)ˣ ↦ eLogHom K (Additive.ofMul u)) '' (U : Set (𝓞 K)ˣ)
  have hspan_top : Submodule.span ℝ S = ⊤ := span_eLogHom_eq_top hU
  have hUne : U.Nonempty := by
    by_contra! hUempty
    rw [show S = ∅ by simp [S, hUempty], Submodule.span_empty] at hspan_top
    have : Module.finrank ℝ (TauCeti.euclideanLogSpace K) = 0 := by
      rw [← finrank_top, ← hspan_top, finrank_bot]
    omega
  obtain ⟨u₀, hu₀U, hu₀max⟩ :=
    Finset.exists_max_image U (fun u : (𝓞 K)ˣ ↦ ‖eLogHom K (Additive.ofMul u)‖) hUne
  let t : ℝ := ‖eLogHom K (Additive.ofMul u₀)‖
  have ht_pos : 0 < t := by
    by_contra! htle
    have ht0 : t = 0 := le_antisymm htle (norm_nonneg _)
    have hbot : Submodule.span ℝ S = ⊥ := Submodule.span_eq_bot.mpr fun x ⟨u, hu, hux⟩ ↦
      hux ▸ norm_eq_zero.mp (le_antisymm ((hu₀max u hu).trans_eq ht0) (norm_nonneg _))
    rw [hbot] at hspan_top
    have : Module.finrank ℝ (TauCeti.euclideanLogSpace K) = 0 := by
      rw [← finrank_top, ← hspan_top, finrank_bot]
    omega
  let B : ConvexBody (TauCeti.euclideanLogSpace K) :=
    ⟨Metric.closedBall 0 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
      Metric.nonempty_closedBall.mpr zero_le_one⟩
  have hBc : (B : Set (TauCeti.euclideanLogSpace K)) = Metric.closedBall 0 1 := rfl
  have hBint : (0 : TauCeti.euclideanLogSpace K) ∈
      interior (B : Set (TauCeti.euclideanLogSpace K)) :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hSsub : S ⊆ (TauCeti.euclideanUnitLattice K : Set _) ∩ t • (B : Set _) := by
    rintro x ⟨u, huU, rfl⟩
    refine ⟨(TauCeti.mem_euclideanUnitLattice_iff K _).mpr
      ((TauCeti.mem_fullUnitLattice K _).mpr ⟨Additive.ofMul u, (eLogHom_apply_equiv _).symm⟩), ?_⟩
    rw [← ConvexBody.gauge_le_iff_mem_smul hBint ht_pos, hBc, gauge_closedBall zero_le_one, div_one]
    exact hu₀max u huU
  have hspan_inter : Submodule.span ℝ ((TauCeti.euclideanUnitLattice K : Set _) ∩
      t • (B : Set (TauCeti.euclideanLogSpace K))) = ⊤ :=
    top_unique (hspan_top ▸ Submodule.span_mono hSsub)
  let d : ℕ := Module.finrank ℝ (TauCeti.euclideanLogSpace K)
  have hlast_le : ZLattice.successiveMin (TauCeti.euclideanUnitLattice K) B
      ⟨d - 1, Nat.sub_lt hr_pos zero_lt_one⟩ ≤ t := by
    rw [ZLattice.successiveMin_le_iff_finrank _ hBint ht_pos.le, hspan_inter, finrank_top]; omega
  have hcov_ge : (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ t := by
    have hd_real : (d : ℝ) = (n : ℝ) - 1 := by
      rw [show d = n - 1 from finrank_euclideanLogSpace, Nat.cast_sub (by omega), Nat.cast_one]
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hreg_pos := NumberField.Units.regulator_pos K
    have hsqrt_ge : 1 ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn_pos)
    refine (Real.rpow_le_rpow hreg_pos.le (le_mul_of_one_le_left hreg_pos.le hsqrt_ge)
      (one_div_pos.mpr hnm1_pos).le).trans ?_
    rw [← covolume_euclideanUnitLattice_eq_sqrt_finrank, ← hd_real]
    exact (covolume_rpow_le_successiveMin_last_of_closedBall
      (TauCeti.euclideanUnitLattice K) hr_pos hBc).trans hlast_le
  obtain ⟨w₀, _, hw₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (InfinitePlace K))
    (fun w ↦ |Real.log (w (u₀ : K))|) ⟨Classical.arbitrary (InfinitePlace K), Finset.mem_univ _⟩
  have hnorm_sq : t ^ 2 ≤ (n : ℝ) * |Real.log (w₀ (u₀ : K))| ^ 2 := by
    have hteq : t ^ 2 = ∑ w : InfinitePlace K, |Real.log (w (u₀ : K))| ^ 2 := by
      change ‖(eLogHom K (Additive.ofMul u₀) : EuclideanSpace ℝ (InfinitePlace K))‖ ^ 2 = _
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Real.norm_eq_abs, eLogHom_apply_val, IsTotallyReal.mult_eq w, Nat.cast_one, one_mul]
    have hcard_w : (Finset.univ : Finset (InfinitePlace K)).card = n := by
      have h2 := NumberField.Units.rank_add_nrComplexPlaces_add_one K
      rw [IsTotallyReal.nrComplexPlaces_eq_zero, add_zero] at h2
      rw [Finset.card_univ]; change Fintype.card (InfinitePlace K) = Module.finrank ℚ K
      have hrank : NumberField.Units.rank K = Fintype.card (InfinitePlace K) - 1 := rfl
      have hpos_w : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos; omega
    calc t ^ 2 = ∑ w : InfinitePlace K, |Real.log (w (u₀ : K))| ^ 2 := hteq
      _ ≤ ∑ _w : InfinitePlace K, |Real.log (w₀ (u₀ : K))| ^ 2 := Finset.sum_le_sum fun w _ ↦ by
            nlinarith [hw₀max w (Finset.mem_univ w), abs_nonneg (Real.log (w (u₀ : K)))]
      _ = (n : ℝ) * |Real.log (w₀ (u₀ : K))| ^ 2 := by rw [Finset.sum_const, hcard_w, nsmul_eq_mul]
  refine ⟨u₀, hu₀U, w₀, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))]
  exact hcov_ge.trans <| (Real.le_sqrt_of_sq_le hnorm_sq).trans_eq <| by
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (abs_nonneg _)]

/-- **Trace-lattice Minkowski upper bound**: for any totally positive `a : K` in a totally real
number field `K` of degree `n = Module.finrank ℚ K`, there exists a nonzero algebraic integer
`x : 𝓞 K` with
`Tr(a x^2) ≤ (4 / π) * |Δ_K|^{1/n} * Nm(a)^{1/n} * Γ(n / 2 + 1)^{2/n}`. -/
theorem exists_nonzero_unaryTrace_le_minkowski [IsTotallyReal K] {a : K}
    (ha : IsTotallyPositive a) :
    ∃ x : 𝓞 K, x ≠ 0 ∧
      ((unaryTrace a (x : K) : ℚ) : ℝ) ≤
        (4 / Real.pi) * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / Module.finrank ℚ K) *
          ((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) *
          (Real.Gamma ((Module.finrank ℚ K : ℝ) / 2 + 1)) ^ ((2 : ℝ) / Module.finrank ℚ K) := by
  classical
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have hnR_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
  have hcard_int :
      Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank,
      Fintype.card_fin]
  let bℤ : Basis (Fin n) ℤ (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq hcard_int)
  let eσ : Fin n ≃ (K →+* ℝ) :=
    (Fintype.equivOfCardEq (card_ringHom_real.trans (Fintype.card_fin n).symm)).symm
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ eσ i ((bℤ j : 𝓞 K) : K)
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ Real.sqrt (eσ i a) * eσ i ((bℤ j : 𝓞 K) : K)
  have hB_eq : B = Matrix.diagonal (fun i ↦ Real.sqrt (eσ i a)) * E := by
    ext i j; simp [B, E, Matrix.diagonal_mul]
  have hEtE : Eᵀ * E =
      ((Algebra.traceMatrix ℚ (fun j ↦ algebraMap (𝓞 K) K (bℤ j))).map (algebraMap ℚ ℝ)) := by
    ext j k
    rw [Matrix.mul_apply, Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    simp only [E, Matrix.transpose_apply, Matrix.of_apply, eq_ratCast]
    have hsum : ∑ i : Fin n, eσ i ((bℤ j : 𝓞 K) : K) * eσ i ((bℤ k : 𝓞 K) : K) =
        ∑ σ : K →+* ℝ, σ (((bℤ j : 𝓞 K) : K) * ((bℤ k : 𝓞 K) : K)) := by
      rw [← eσ.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ (map_mul (eσ i) _ _).symm
    rw [hsum, ← unaryTrace_one_right, unaryTrace_eq_sum_real]; simp
  have hEtE_det : (Eᵀ * E).det = (NumberField.discr K : ℝ) := by
    rw [hEtE, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def,
      NumberField.discr_eq_of_integralBasis bℤ]; simp
  have hE_det_sq : E.det ^ 2 = (NumberField.discr K : ℝ) := by
    rw [sq]; nth_rw 1 [← Matrix.det_transpose E]; rw [← Matrix.det_mul, hEtE_det]
  have hdiscr_pos : 0 < (NumberField.discr K : ℝ) :=
    lt_of_le_of_ne (hE_det_sq ▸ sq_nonneg _)
      (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)).symm
  have hB_det : B.det = (∏ i : Fin n, Real.sqrt (eσ i a)) * E.det := by
    rw [hB_eq, Matrix.det_mul, Matrix.det_diagonal]
  have hB_det_ne : B.det ≠ 0 := hB_det ▸ mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (ha.pos_of_ringHom_real (eσ i))).ne')
    fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hE_det_sq; linarith
  have hBtB_det : (Bᵀ * B).det =
      ((Algebra.norm ℚ a : ℚ) : ℝ) * |(NumberField.discr K : ℝ)| := by
    have hprod_sqrt : (∏ i : Fin n, Real.sqrt (eσ i a)) ^ 2 = ((Algebra.norm ℚ a : ℚ) : ℝ) := by
      rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ ↦
        Real.sq_sqrt (ha.pos_of_ringHom_real (eσ i)).le, prod_ringHom_real_eq_norm, ← eσ.prod_comp]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hB_det, mul_pow, hprod_sqrt, hE_det_sq,
      abs_of_pos hdiscr_pos]
  obtain ⟨z, hz0, hmink⟩ := Matrix.exists_nonzero_int_norm_mulVec_le_two_mul_gh hn_pos
    (Matrix.linearIndependent_cols_of_det_ne_zero hB_det_ne)
  let x : 𝓞 K := ∑ j : Fin n, z j • bℤ j
  have hx0 : x ≠ 0 := fun hx ↦ hz0 (funext fun j ↦
    Fintype.linearIndependent_iff.mp bℤ.linearIndependent z hx j)
  have hnorm_sq : ‖WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ))‖ ^ 2 =
      ((unaryTrace a (x : K) : ℚ) : ℝ) := by
    have hcoord : ∀ i : Fin n,
        (B *ᵥ fun j ↦ (z j : ℝ)) i = Real.sqrt (eσ i a) * eσ i (x : K) := fun i ↦ by
      rw [Matrix.mulVec, dotProduct]
      have hxcoe : (x : K) = ∑ j : Fin n, (z j : K) * ((bℤ j : 𝓞 K) : K) := by
        simp [x, map_sum, RingOfIntegers.coe_eq_algebraMap]
      rw [hxcoe, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [B, Matrix.of_apply, map_mul, map_intCast]; ring
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      unaryTrace_eq_sum_real, ← eσ.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    change (B *ᵥ fun j ↦ (z j : ℝ)) i ^ 2 = eσ i a * eσ i (x : K) ^ 2
    rw [hcoord i, mul_pow, Real.sq_sqrt (ha.pos_of_ringHom_real (eσ i)).le]
  refine ⟨x, hx0, ?_⟩
  have hsq := sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)))]) hmink
  rw [hnorm_sq] at hsq
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hnorm_pos : 0 < ((Algebra.norm ℚ a : ℚ) : ℝ) :=
    prod_ringHom_real_eq_norm a ▸ Finset.prod_pos fun σ _ ↦ ha.pos_of_ringHom_real σ
  have hdet_nonneg : 0 ≤ (Bᵀ * B).det := by rw [hBtB_det]; positivity
  set V := volume.real (ConvexBody.euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n)))
  have hV_simp : (V ^ (-(1 : ℝ) / n)) ^ 2 =
      (1 / Real.pi) * (Real.Gamma ((n : ℝ) / 2 + 1)) ^ ((2 : ℝ) / n) := by
    rw [show V = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) from
      ConvexBody.volume_real_euclideanUnitBall n, ← Real.rpow_two,
      ← Real.rpow_mul (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hG_pos.le),
      show (-(1 : ℝ) / n) * (2 : ℝ) = -((2 : ℝ) / n) by ring,
      Real.div_rpow (Real.rpow_nonneg Real.pi_nonneg _) hG_pos.le, ← Real.rpow_mul Real.pi_nonneg,
      show ((n : ℝ) / 2) * -((2 : ℝ) / n) = -1 by field_simp [hnR_ne],
      Real.rpow_neg_one, Real.rpow_neg hG_pos.le, div_inv_eq_mul, one_div]
  have hdet_simp : ((Real.sqrt (Bᵀ * B).det) ^ ((1 : ℝ) / n)) ^ 2 =
      |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / n) *
        ((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdet_nonneg, ← Real.rpow_two,
      ← Real.rpow_mul hdet_nonneg,
      show ((1 : ℝ) / 2 * ((1 : ℝ) / n)) * (2 : ℝ) = (1 : ℝ) / n by ring,
      hBtB_det, Real.mul_rpow hnorm_pos.le (abs_nonneg _), mul_comm]
  exact hsq.trans_eq <| by
    rw [show (2 * V ^ (-(1 : ℝ) / n) * (Real.sqrt (Bᵀ * B).det) ^ ((1 : ℝ) / n)) ^ 2 =
      4 * (V ^ (-(1 : ℝ) / n)) ^ 2 * ((Real.sqrt (Bᵀ * B).det) ^ ((1 : ℝ) / n)) ^ 2 by ring,
      hV_simp, hdet_simp]; ring

/-- If some `a ∈ reductionDomain K` satisfies
`Tr(a) > (4 / π) * |Δ_K|^{1/n} * Nm(a)^{1/n} * Γ(n / 2 + 1)^{2/n}`, then `K` is not unit
reducible. -/
theorem not_isUnitReducible_of_exists_mem_reductionDomain_minkowski_lt [IsTotallyReal K]
    (h : ∃ a ∈ reductionDomain K,
      (4 / Real.pi) * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / Module.finrank ℚ K) *
        ((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) *
        (Real.Gamma ((Module.finrank ℚ K : ℝ) / 2 + 1)) ^ ((2 : ℝ) / Module.finrank ℚ K) <
        ((Algebra.trace ℚ K a : ℚ) : ℝ)) : ¬ IsUnitReducible K := fun hUR ↦ by
  obtain ⟨a, ha_red, hlt⟩ := h
  have ha_tp := ((isReducedUnary_iff a).mp ((mem_reductionDomain_iff a).mp ha_red)).1
  obtain ⟨x, hx0, hle⟩ := exists_nonzero_unaryTrace_le_minkowski ha_tp
  have hmin_lt := (unaryMin_le ha_tp hx0).trans_lt (Rat.cast_lt.mp (hle.trans_lt hlt))
  linarith [(isUnitReducible_iff_isReducedUnary.mp hUR) a ha_red]

private theorem prod_ringHom_real_one_add_unit_sq_gt [IsTotallyReal K]
    (hn : 2 ≤ Module.finrank ℚ K) (u : (𝓞 K)ˣ) (w₀ : InfinitePlace K) :
    2 + Real.exp (2 * |Real.log (w₀ (u : K))|) < ∏ σ : K →+* ℝ, (1 + (σ (u : K)) ^ 2) := by
  classical
  let x : (K →+* ℝ) → ℝ := fun σ ↦ (σ (u : K)) ^ 2
  have hxpos : ∀ σ : K →+* ℝ, 0 < x σ := fun σ ↦
    sq_pos_iff.mpr ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u)))
  have hnorm_sq : ∏ σ : K →+* ℝ, x σ = 1 := by
    have hsq : ((Algebra.norm ℚ ((u : 𝓞 K) : K) : ℚ) : ℝ) ^ 2 = 1 := by
      rw [← Algebra.coe_norm_int]
      rcases Int.isUnit_iff.mp ((Units.isUnit u).map (Algebra.norm ℤ)) with h1 | hm1 <;>
        [rw [h1]; rw [hm1]] <;> norm_num
    rwa [prod_ringHom_real_eq_norm, ← Finset.prod_pow] at hsq
  have hbound : ∀ (y : (K →+* ℝ) → ℝ), (∀ σ, 0 < y σ) → (∏ σ, y σ = 1) →
      ∀ σ₀ : K →+* ℝ, 2 + y σ₀ < ∏ σ : K →+* ℝ, (1 + y σ) := fun y hypos hyprod σ₀ ↦ by
    have hcard : 2 ≤ (Finset.univ : Finset (K →+* ℝ)).card := by
      rw [Finset.card_univ, card_ringHom_real]; exact hn
    obtain ⟨σ₁, hσ₁ne⟩ : ∃ σ₁ : K →+* ℝ, σ₁ ≠ σ₀ := by
      by_contra! hall
      have hle : (Finset.univ : Finset (K →+* ℝ)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a _ b _ ↦ (hall a).trans (hall b).symm
      omega
    rw [Finset.prod_one_add (Finset.univ : Finset (K →+* ℝ))]
    let T : Finset (Finset (K →+* ℝ)) := {∅, {σ₀}, {σ₁}, Finset.univ}
    have hsum_ge : ∑ s ∈ T, ∏ σ ∈ s, y σ ≤
        ∑ s ∈ (Finset.univ : Finset (K →+* ℝ)).powerset, ∏ σ ∈ s, y σ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
        fun _ _ _ ↦ Finset.prod_nonneg fun σ _ ↦ (hypos σ).le
    have hcard_u : ∀ s : Finset (K →+* ℝ), s.card ≤ 1 → s ≠ Finset.univ := fun s hs h ↦ by
      have hc := congrArg Finset.card h; omega
    have h01 : (∅ : Finset (K →+* ℝ)) ≠ {σ₀} := Finset.empty_ne_singleton _
    have h02 : (∅ : Finset (K →+* ℝ)) ≠ {σ₁} := Finset.empty_ne_singleton _
    have h12 : ({σ₀} : Finset (K →+* ℝ)) ≠ {σ₁} := fun h ↦ hσ₁ne (Finset.singleton_injective h.symm)
    have hsumT : ∑ s ∈ T, ∏ σ ∈ s, y σ = 1 + y σ₀ + y σ₁ + 1 := by
      dsimp only [T]
      rw [Finset.sum_insert (by simp [h01, h02, hcard_u ∅ (by simp)]),
        Finset.sum_insert (by simp [h12, hcard_u {σ₀} (by simp)]),
        Finset.sum_insert (by simp [hcard_u {σ₁} (by simp)]), Finset.sum_singleton,
        Finset.prod_empty, Finset.prod_singleton, Finset.prod_singleton, hyprod]; ring
    linarith [hypos σ₁, hsumT, hsum_ge]
  let σ₀ : K →+* ℝ := (realEmbeddingEquivInfinitePlace K).symm w₀
  have hw₀σ₀ : w₀ (u : K) = |σ₀ (u : K)| := by
    rw [← (realEmbeddingEquivInfinitePlace K).apply_symm_apply w₀,
      realEmbeddingEquivInfinitePlace_apply_val]
  have hσ₀pos : 0 < |σ₀ (u : K)| :=
    abs_pos.mpr ((map_ne_zero σ₀).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u)))
  rcases le_or_gt 1 |σ₀ (u : K)| with hge1 | hlt1
  · rw [hw₀σ₀, abs_of_nonneg (Real.log_nonneg hge1), two_mul, Real.exp_add,
      Real.exp_log hσ₀pos, ← sq, sq_abs]
    exact hbound x hxpos hnorm_sq σ₀
  · rw [hw₀σ₀, abs_of_neg (Real.log_neg hσ₀pos hlt1), mul_neg, Real.exp_neg, two_mul,
      Real.exp_add, Real.exp_log hσ₀pos, ← sq, sq_abs]
    have hprod_eq : ∏ σ : K →+* ℝ, (1 + x σ) = ∏ σ : K →+* ℝ, (1 + (x σ)⁻¹) := by
      calc ∏ σ : K →+* ℝ, (1 + x σ)
          = (∏ σ : K →+* ℝ, x σ) * ∏ σ : K →+* ℝ, (1 + (x σ)⁻¹) := by
              rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun σ _ ↦ ?_
              have hxne : x σ ≠ 0 := (hxpos σ).ne'; field_simp; ring
        _ = ∏ σ : K →+* ℝ, (1 + (x σ)⁻¹) := by rw [hnorm_sq, one_mul]
    rw [hprod_eq]
    exact hbound (fun σ ↦ (x σ)⁻¹) (fun σ ↦ inv_pos.mpr (hxpos σ))
      (by rw [Finset.prod_inv_distrib, hnorm_sq, inv_one]) σ₀

/-- **Sharp Minkowski non-unit-reducibility criterion**: if `K` is a totally real number field of
degree `n ≥ 2` satisfying
`|Δ_K| / (1 + (1 / 2) * exp((2 / √n) * R_K^{1/(n - 1)})) ≤ 2 * (n * π / 8)^n / Γ(n / 2 + 1)^2`,
then `K` is not unit reducible (`¬ IsUnitReducible K`). -/
theorem not_isUnitReducible_of_sharp_minkowski_bound [IsTotallyReal K]
    (hn : 2 ≤ Module.finrank ℚ K)
    (hbound :
      |(NumberField.discr K : ℝ)| /
        (1 + (1 / 2 : ℝ) * Real.exp ((2 / Real.sqrt (Module.finrank ℚ K)) *
          (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((Module.finrank ℚ K : ℝ) - 1)))) ≤
        2 * (((Module.finrank ℚ K : ℝ) * Real.pi / 8) ^ Module.finrank ℚ K) /
          (Real.Gamma ((Module.finrank ℚ K : ℝ) / 2 + 1)) ^ 2) :
    ¬ IsUnitReducible K := by
  classical
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnR_ne : (n : ℝ) ≠ 0 := hnR_pos.ne'
  obtain ⟨U, hU⟩ := exists_finite_isNonRedundantReductionSet (K := K)
  obtain ⟨u, huU, w₀, hw₀⟩ := exists_unit_mem_abs_log_ge_of_isReductionSet hn hU.1
  obtain ⟨a, ha_red, ha_eq⟩ :=
    exists_mem_reductionDomain_trace_eq_of_isNonRedundantReductionSet hU huU
  have ha_tp := ((isReducedUnary_iff a).mp ((mem_reductionDomain_iff a).mp ha_red)).1
  let E : ℝ := Real.exp ((2 / Real.sqrt n) *
    (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1)))
  have hE_le : E ≤ Real.exp (2 * |Real.log (w₀ (u : K))|) := Real.exp_le_exp.mpr <| by
    rw [show (2 / Real.sqrt n) * (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) =
      2 * ((1 / Real.sqrt n) * (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1)))
      by ring]
    exact mul_le_mul_of_nonneg_left hw₀ zero_le_two
  have hprod_gt : 2 + E < ∏ σ : K →+* ℝ, (1 + (σ (u : K)) ^ 2) :=
    (add_le_add_right hE_le 2).trans_lt (prod_ringHom_real_one_add_unit_sq_gt hn u w₀)
  have hnorm_a_pos : 0 < ((Algebra.norm ℚ a : ℚ) : ℝ) :=
    prod_ringHom_real_eq_norm a ▸ Finset.prod_pos fun σ _ ↦ ha_tp.pos_of_ringHom_real σ
  have hamgm : ((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / n) * (2 + E) ^ ((1 : ℝ) / n) <
      ((1 : ℝ) / n) * (2 * ((Algebra.trace ℚ K a : ℚ) : ℝ)) := by
    have hw_sum : ∑ _σ : K →+* ℝ, (1 : ℝ) / n = 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_ringHom_real, nsmul_eq_mul,
        mul_one_div_cancel hnR_ne]
    have hterm_nn : ∀ σ ∈ (Finset.univ : Finset (K →+* ℝ)),
        0 ≤ σ a * (1 + (σ (u : K)) ^ 2) := fun σ _ ↦
      mul_nonneg (ha_tp.pos_of_ringHom_real σ).le (add_nonneg zero_le_one (sq_nonneg _))
    have hle_amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _σ : K →+* ℝ ↦ (1 : ℝ) / n) (fun σ : K →+* ℝ ↦ σ a * (1 + (σ (u : K)) ^ 2))
      (fun _ _ ↦ (one_div_pos.mpr hnR_pos).le) hw_sum hterm_nn
    rw [Real.finsetProd_rpow Finset.univ _ hterm_nn ((1 : ℝ) / n),
      Finset.prod_mul_distrib, ← prod_ringHom_real_eq_norm, ← Finset.mul_sum] at hle_amgm
    have hrhs_eq : ∑ σ : K →+* ℝ, σ a * (1 + (σ (u : K)) ^ 2) =
        2 * ((Algebra.trace ℚ K a : ℚ) : ℝ) := by
      have h1 : ∑ σ : K →+* ℝ, σ a = ((Algebra.trace ℚ K a : ℚ) : ℝ) := by
        have h := unaryTrace_eq_sum_real a 1; simpa [unaryTrace_one_right] using h.symm
      have h2 : ∑ σ : K →+* ℝ, σ a * (σ (u : K)) ^ 2 =
          ((Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) := by
        have h := unaryTrace_eq_sum_real (a * ((u : 𝓞 K) : K) ^ 2) 1
        simpa [unaryTrace_one_right, map_mul, map_pow] using h.symm
      calc ∑ σ : K →+* ℝ, σ a * (1 + (σ (u : K)) ^ 2)
          = ∑ σ : K →+* ℝ, σ a + ∑ σ : K →+* ℝ, σ a * (σ (u : K)) ^ 2 := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 2 * ((Algebra.trace ℚ K a : ℚ) : ℝ) := by rw [h1, h2, ← ha_eq]; ring
    rw [hrhs_eq] at hle_amgm
    have hrpow_gt := Real.rpow_lt_rpow (by positivity)
      (mul_lt_mul_of_pos_left hprod_gt hnorm_a_pos) (one_div_pos.mpr hnR_pos)
    rw [Real.mul_rpow hnorm_a_pos.le (by positivity)] at hrpow_gt
    exact hrpow_gt.trans_le hle_amgm
  have htr_gt :
      ((n : ℝ) / 2) ^ n * (2 + E) * ((Algebra.norm ℚ a : ℚ) : ℝ) <
        ((Algebra.trace ℚ K a : ℚ) : ℝ) ^ n := by
    have hmul := mul_lt_mul_of_pos_left hamgm (div_pos hnR_pos two_pos)
    have hpow := pow_lt_pow_left₀ hmul (by positivity) hn_pos.ne'
    have hlhs : (((n : ℝ) / 2) * (((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / n) *
        (2 + E) ^ ((1 : ℝ) / n))) ^ n =
        ((n : ℝ) / 2) ^ n * (2 + E) * ((Algebra.norm ℚ a : ℚ) : ℝ) := by
      rw [mul_pow, mul_pow,
        ← Real.rpow_natCast (((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / n)) n,
        ← Real.rpow_mul hnorm_a_pos.le,
        ← Real.rpow_natCast ((2 + E) ^ ((1 : ℝ) / n)) n,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hnR_ne,
        Real.rpow_one, Real.rpow_one]; ring
    have hrhs : (((n : ℝ) / 2) * (((1 : ℝ) / n) * (2 * ((Algebra.trace ℚ K a : ℚ) : ℝ)))) ^ n =
        ((Algebra.trace ℚ K a : ℚ) : ℝ) ^ n := by
      congr 1; field_simp [hnR_ne]
    rwa [hlhs, hrhs] at hpow
  let G : ℝ := Real.Gamma ((n : ℝ) / 2 + 1)
  have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have h2E_pos : 0 < 2 + E := by positivity
  have hpow_le : |(NumberField.discr K : ℝ)| * (4 / Real.pi) ^ n * G ^ 2 ≤
      ((n : ℝ) / 2) ^ n * (2 + E) := by
    have h1 : |(NumberField.discr K : ℝ)| ≤ (((n : ℝ) * Real.pi / 8) ^ n / G ^ 2) * (2 + E) :=
      (div_le_iff₀ h2E_pos).mp ((sharp_minkowski_bound_iff K).mpr hbound)
    have h2 : |(NumberField.discr K : ℝ)| * G ^ 2 ≤ ((n : ℝ) * Real.pi / 8) ^ n * (2 + E) :=
      (mul_le_mul_of_nonneg_right h1 (pow_nonneg hG_pos.le 2)).trans_eq
        (by field_simp [(pow_pos hG_pos 2).ne'])
    have h3 := mul_le_mul_of_nonneg_right h2
      (pow_pos (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) n).le
    have hrhs : ((n : ℝ) * Real.pi / 8) ^ n * (2 + E) * (4 / Real.pi) ^ n =
        ((n : ℝ) / 2) ^ n * (2 + E) := by
      rw [mul_right_comm, ← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']; ring
    linarith [show |(NumberField.discr K : ℝ)| * G ^ 2 * (4 / Real.pi) ^ n =
      |(NumberField.discr K : ℝ)| * (4 / Real.pi) ^ n * G ^ 2 by ring]
  have htr_lt :
      (4 / Real.pi) * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / n) *
        ((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / n) * G ^ ((2 : ℝ) / n) <
        ((Algebra.trace ℚ K a : ℚ) : ℝ) := by
    have hpow_full := (mul_le_mul_of_nonneg_right hpow_le hnorm_a_pos.le).trans_lt htr_gt
    have h0 : 0 ≤ |(NumberField.discr K : ℝ)| * (4 / Real.pi) ^ n * G ^ 2 *
        ((Algebra.norm ℚ a : ℚ) : ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hG_pos.le 2)) hnorm_a_pos.le
    have htr_pos : 0 < ((Algebra.trace ℚ K a : ℚ) : ℝ) := by
      rw [← unaryTrace_one_right, unaryTrace_eq_sum_real]
      exact Finset.sum_pos (fun σ _ ↦ by simpa using ha_tp.pos_of_ringHom_real σ)
        ⟨Classical.choice (IsTotallyReal.nonempty_ringHom_real (K := K)), Finset.mem_univ _⟩
    have hle := Real.rpow_lt_rpow h0 hpow_full (one_div_pos.mpr hnR_pos)
    have hlhs : (|(NumberField.discr K : ℝ)| * (4 / Real.pi) ^ n * G ^ 2 *
        ((Algebra.norm ℚ a : ℚ) : ℝ)) ^ ((1 : ℝ) / n) =
        (4 / Real.pi) * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / n) *
          ((Algebra.norm ℚ a : ℚ) : ℝ) ^ ((1 : ℝ) / n) * G ^ ((2 : ℝ) / n) := by
      rw [Real.mul_rpow (mul_nonneg (by positivity) (pow_nonneg hG_pos.le 2)) hnorm_a_pos.le,
        Real.mul_rpow (by positivity) (pow_nonneg hG_pos.le 2),
        Real.mul_rpow (abs_nonneg _) (by positivity),
        ← Real.rpow_natCast (4 / Real.pi) n, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hnR_ne, Real.rpow_one, ← Real.rpow_two G, ← Real.rpow_mul hG_pos.le,
        show (2 : ℝ) * ((1 : ℝ) / n) = (2 : ℝ) / n by ring]; ring
    have hrhs : (((Algebra.trace ℚ K a : ℚ) : ℝ) ^ n) ^ ((1 : ℝ) / n) =
        ((Algebra.trace ℚ K a : ℚ) : ℝ) := by
      rw [← Real.rpow_natCast ((Algebra.trace ℚ K a : ℚ) : ℝ) n, ← Real.rpow_mul htr_pos.le,
        mul_one_div_cancel hnR_ne, Real.rpow_one]
    rwa [hlhs, hrhs] at hle
  exact not_isUnitReducible_of_exists_mem_reductionDomain_minkowski_lt ⟨a, ha_red, htr_lt⟩

end MinkowskiTheorems

end MinkowskiCriterion

end Papers.arxiv_2207_06385
