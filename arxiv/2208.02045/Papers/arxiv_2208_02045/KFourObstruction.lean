module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02045.Defs
public import Papers.arxiv_2208_02045.OddGirth
public import PaperLib.Combinatorics.DenseGraphLimits.WalshKernel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Tensor Products and the `K₄` Obstruction for Common Pairs

This module formalizes Section 4 of Natalie Behague, Natasha Morrison, and Jonathan A. Noel,
*Common Pairs of Graphs* (`arXiv:2208.02045`), together with  from Section 1.

## Main declarations

- `Papers.arxiv_2208_02045.tensorUnit`, `Papers.arxiv_2208_02045.tensorPow`: tensor product
  and iterated tensor powers of symmetric kernels on `([0, 1], volume)` pulled back along
  `DenseGraphLimits.unitIntervalPairCoding`.
- `Papers.arxiv_2208_02045.kernelHomDensity_tensorUnit`,
  `Papers.arxiv_2208_02045.kernelHomDensity_tensorPow`: multiplicativity of kernel
  homomorphism densities under tensor products and tensor powers (`lem:tensorLem`).
- `Papers.arxiv_2208_02045.walshKernel`, `Papers.arxiv_2208_02045.walshKernel_eq_K4one`,
  `Papers.arxiv_2208_02045.walshKernel_abs_le_half`,
  `Papers.arxiv_2208_02045.walshKernel_abs_le_fourth`,
  `Papers.arxiv_2208_02045.abs_kernelHomDensity_walshKernel_le_fourth_of_card_support_le_four`:
  the four-block `±1` Walsh kernel (`defn:kernel`), the Jagger--Šťovíček--Thomason bounds
  (`lem:blackBox`), and the `K₂ ⊔ K₂` / 4-vertex non-`K₄` subgraph bound.
- `Papers.arxiv_2208_02045.local_kFour_obstruction`: local `L^∞`-bounded perturbation making
  `expansionExpr` strictly negative whenever `H₁` or `H₂` contains `K₄` (`rem:local`).
- `Papers.arxiv_2208_02045.cliqueFree_four_of_isCommonPair`: every `(p₁, p₂)`-common pair of
  graphs consists of two `K₄`-free graphs (`th:KFour`).

## Source correspondence

- `common1.tex:1028-1034` -> `tensorUnit`.
- `common1.tex:1039-1043` -> `kernelHomDensity_tensorUnit`,
  `kernelHomDensity_tensorPow`.
- `common1.tex:1047-1050` -> `walshKernel`,
  `walshKernel_eq_quarterIntervals`.
- `common1.tex:1054-1065` -> `walshKernel_eq_K4one`,
  `walshKernel_abs_le_half`, `walshKernel_abs_le_fourth`.
- `common1.tex:1067` -> `tensorPow`.
- `common1.tex:1076-1078` -> `kernelHomDensity_sum_top_fin_two_walshKernel`,
  `abs_kernelHomDensity_walshKernel_le_fourth_of_card_support_le_four`.
- `common1.tex:1092-1095` -> `local_kFour_obstruction`.
- `common1.tex:837, 1069-1088` -> `cliqueFree_four_of_isCommonPair`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_02045

open Finset MeasureTheory Set SimpleGraph
open TauCeti.DenseGraphLimits

open scoped unitInterval

section TensorProducts

/-- Tensor product of two symmetric kernels on `([0, 1], volume)`, pulled back along the fixed
measure-preserving coding `unitIntervalPairCoding : I → I × I`. -/
noncomputable def tensorUnit (U₁ U₂ : SymmKernel I (volume : Measure I)) :
    SymmKernel I (volume : Measure I) :=
  (U₁.tensor U₂).comap DenseGraphLimits.unitIntervalPairCoding
    DenseGraphLimits.measurePreserving_unitIntervalPairCoding.measurable volume

/-- Definitional characterization of `tensorUnit`. -/
theorem tensorUnit_def (U₁ U₂ : SymmKernel I (volume : Measure I)) :
    tensorUnit U₁ U₂ =
      (U₁.tensor U₂).comap DenseGraphLimits.unitIntervalPairCoding
        DenseGraphLimits.measurePreserving_unitIntervalPairCoding.measurable volume := by
  rfl

/-- Pointwise evaluation of `tensorUnit`. -/
@[simp, grind =]
theorem tensorUnit_apply (U₁ U₂ : SymmKernel I (volume : Measure I)) (x y : I) :
    tensorUnit U₁ U₂ x y =
      U₁ (DenseGraphLimits.unitIntervalPairCoding x).1
          (DenseGraphLimits.unitIntervalPairCoding y).1 *
        U₂ (DenseGraphLimits.unitIntervalPairCoding x).2
          (DenseGraphLimits.unitIntervalPairCoding y).2 := by
  rw [tensorUnit_def, SymmKernel.comap_apply, SymmKernel.tensor_apply]

/-- Pointwise bound on `tensorUnit` from uniform bounds on its factors. -/
theorem abs_tensorUnit_le {U₁ U₂ : SymmKernel I (volume : Measure I)} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hU₁ : ∀ x y : I, |U₁ x y| ≤ C₁) (hU₂ : ∀ x y : I, |U₂ x y| ≤ C₂)
    (x y : I) :
    |tensorUnit U₁ U₂ x y| ≤ C₁ * C₂ := by
  rw [tensorUnit_apply, abs_mul]
  exact mul_le_mul (hU₁ _ _) (hU₂ _ _) (abs_nonneg _) hC₁

/-- If `|U₁| ≤ 1` and `|U₂| ≤ 1` pointwise, then `|tensorUnit U₁ U₂| ≤ 1` pointwise. -/
theorem abs_tensorUnit_le_one {U₁ U₂ : SymmKernel I (volume : Measure I)}
    (hU₁ : ∀ x y : I, |U₁ x y| ≤ 1) (hU₂ : ∀ x y : I, |U₂ x y| ≤ 1) (x y : I) :
    |tensorUnit U₁ U₂ x y| ≤ 1 := by
  simpa using abs_tensorUnit_le zero_le_one hU₁ hU₂ x y

/-- Iterated tensor powers of a symmetric kernel on `([0, 1], volume)`: `U^⊗0 = 1` and
`U^⊗(m+1) = U^⊗m ⊗ U`. -/
noncomputable def tensorPow (U : SymmKernel I (volume : Measure I)) :
    ℕ → SymmKernel I (volume : Measure I)
  | 0 => SymmKernel.const volume 1
  | n + 1 => tensorUnit (tensorPow U n) U

/-- Zero-th tensor power equals the constant kernel `1`. -/
@[simp]
theorem tensorPow_zero (U : SymmKernel I (volume : Measure I)) :
    tensorPow U 0 = SymmKernel.const volume 1 := by
  rfl

/-- Succ tensor power identity `U^⊗(n + 1) = U^⊗n ⊗ U`. -/
@[simp]
theorem tensorPow_succ (U : SymmKernel I (volume : Measure I)) (n : ℕ) :
    tensorPow U (n + 1) = tensorUnit (tensorPow U n) U := by
  rfl

/-- Pointwise bound on `tensorPow U m` when `|U| ≤ C`. -/
theorem abs_tensorPow_le {U : SymmKernel I (volume : Measure I)} {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ x y : I, |U x y| ≤ C) : ∀ (m : ℕ) (x y : I), |tensorPow U m x y| ≤ C ^ m
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [tensorPow_succ, pow_succ]
    exact abs_tensorUnit_le (pow_nonneg hC n) (abs_tensorPow_le hC hU n) hU x y

/-- If `|U| ≤ 1` pointwise, then `|tensorPow U m| ≤ 1` pointwise for all `m`. -/
theorem abs_tensorPow_le_one {U : SymmKernel I (volume : Measure I)}
    (hU : ∀ x y : I, |U x y| ≤ 1) (m : ℕ) (x y : I) :
    |tensorPow U m x y| ≤ 1 := by
  simpa using abs_tensorPow_le zero_le_one hU m x y

/-- Multiplicativity of `kernelHomDensity` under `tensorUnit` (`lem:tensorLem`). -/
theorem kernelHomDensity_tensorUnit {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U₁ U₂ : SymmKernel I (volume : Measure I)) :
    kernelHomDensity F (tensorUnit U₁ U₂) =
      kernelHomDensity F U₁ * kernelHomDensity F U₂ := by
  rw [tensorUnit_def,
    DenseGraphLimits.kernelHomDensity_comap F (U₁.tensor U₂)
      DenseGraphLimits.measurePreserving_unitIntervalPairCoding,
    DenseGraphLimits.kernelHomDensity_tensor]

private lemma kernelHomDensity_const_one {V : Type*} [Fintype V] (F : SimpleGraph V) :
    kernelHomDensity F (SymmKernel.const (volume : Measure I) 1) = 1 := by
  classical
  rw [kernelHomDensity_def]
  have h1 : ∀ x : V → I,
      ∏ e ∈ F.edgeFinset, (SymmKernel.const (volume : Measure I) 1).edgeFactor x e = 1 :=
    fun x ↦ Finset.prod_eq_one fun e _ ↦ by
      induction e using Sym2.ind with | _ a b => simp
  simp [h1]

/-- Multiplicativity of `kernelHomDensity` under `tensorPow` (`lem:tensorLem`). -/
theorem kernelHomDensity_tensorPow {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U : SymmKernel I (volume : Measure I)) (m : ℕ) :
    kernelHomDensity F (tensorPow U m) = kernelHomDensity F U ^ m := by
  induction m with
  | zero =>
    rw [tensorPow_zero, kernelHomDensity_const_one, pow_zero]
  | succ n ih =>
    rw [tensorPow_succ, kernelHomDensity_tensorUnit, ih, pow_succ]

end TensorProducts

section WalshKernelBounds

/-- The four-block `±1` Walsh kernel on `([0, 1], volume)` (`defn:kernel`). -/
noncomputable def walshKernel : SymmKernel I (volume : Measure I) :=
  DenseGraphLimits.quarterIntervalWalshKernel

/-- Definitional equality linking `walshKernel` to
`DenseGraphLimits.quarterIntervalWalshKernel`. -/
theorem walshKernel_def : walshKernel = DenseGraphLimits.quarterIntervalWalshKernel := by
  rfl

/-- Pointwise cell-index formula for `walshKernel`. -/
@[simp, grind =]
theorem walshKernel_apply (x y : I) :
    walshKernel x y =
      if TauCeti.unitInterval.cellIdx 4 x = TauCeti.unitInterval.cellIdx 4 y then (1 : ℝ)
      else -1 := by
  rw [walshKernel_def, DenseGraphLimits.quarterIntervalWalshKernel_apply]

/-- Explicit four-interval characterization of `walshKernel` (`defn:kernel`): partitioning
`[0, 1]` into four intervals of volume `1 / 4`, `walshKernel x y = 1` if `x` and `y` lie in the
same interval and `-1` otherwise. -/
theorem walshKernel_eq_quarterIntervals (x y : I) :
    let q0 : Set I := {z | (z : ℝ) < 1 / 4}
    let q1 : Set I := {z | 1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2}
    let q2 : Set I := {z | 1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4}
    let q3 : Set I := {z | 3 / 4 ≤ (z : ℝ)}
    volume q0 = 1 / 4 ∧ volume q1 = 1 / 4 ∧ volume q2 = 1 / 4 ∧ volume q3 = 1 / 4 ∧
      walshKernel x y =
        if (x ∈ q0 ∧ y ∈ q0) ∨ (x ∈ q1 ∧ y ∈ q1) ∨ (x ∈ q2 ∧ y ∈ q2) ∨ (x ∈ q3 ∧ y ∈ q3) then
          1
        else -1 := by
  have h0 : {z : I | (z : ℝ) < 1 / 4} = TauCeti.unitInterval.cellIdx 4 ⁻¹' {0} := by
    ext z
    have hc := TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by norm_num : 0 + 1 < 4) z
    simp only [Nat.cast_zero, Nat.cast_ofNat] at hc
    change (z : ℝ) < 1 / 4 ↔ TauCeti.unitInterval.cellIdx 4 z = 0
    rw [hc]
    exact ⟨fun h ↦ ⟨by linarith [z.2.1], by linarith⟩, fun h ↦ by linarith [h.2]⟩
  have h1 : {z : I | 1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2} =
      TauCeti.unitInterval.cellIdx 4 ⁻¹' {1} := by
    ext z
    have hc := TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by norm_num : 1 + 1 < 4) z
    simp only [Nat.cast_one, Nat.cast_ofNat] at hc
    change (1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2) ↔ TauCeti.unitInterval.cellIdx 4 z = 1
    rw [hc]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h2 : {z : I | 1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4} =
      TauCeti.unitInterval.cellIdx 4 ⁻¹' {2} := by
    ext z
    have hc := TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by norm_num : 2 + 1 < 4) z
    simp only [Nat.cast_ofNat] at hc
    change (1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4) ↔ TauCeti.unitInterval.cellIdx 4 z = 2
    rw [hc]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h3 : {z : I | 3 / 4 ≤ (z : ℝ)} = TauCeti.unitInterval.cellIdx 4 ⁻¹' {3} := by
    ext z
    have hc := TauCeti.unitInterval.cellIdx_eq_sub_one_iff (by norm_num : 0 < 4) z
    rw [show (4 - 1 : ℕ) = 3 from rfl] at hc
    simp only [Nat.cast_ofNat] at hc
    change 3 / 4 ≤ (z : ℝ) ↔ TauCeti.unitInterval.cellIdx 4 z = 3
    rw [hc]
  have hv0 : volume {z : I | (z : ℝ) < 1 / 4} = 1 / 4 := by
    rw [h0, TauCeti.unitInterval.volume_preimage_cellIdx (by norm_num : 0 < 4)]
    norm_num
  have hv1 : volume {z : I | 1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2} = 1 / 4 := by
    rw [h1, TauCeti.unitInterval.volume_preimage_cellIdx (by norm_num : 1 < 4)]
    norm_num
  have hv2 : volume {z : I | 1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4} = 1 / 4 := by
    rw [h2, TauCeti.unitInterval.volume_preimage_cellIdx (by norm_num : 2 < 4)]
    norm_num
  have hv3 : volume {z : I | 3 / 4 ≤ (z : ℝ)} = 1 / 4 := by
    rw [h3, TauCeti.unitInterval.volume_preimage_cellIdx (by norm_num : 3 < 4)]
    norm_num
  refine ⟨hv0, hv1, hv2, hv3, ?_⟩
  have hx0 : x ∈ {z : I | (z : ℝ) < 1 / 4} ↔ TauCeti.unitInterval.cellIdx 4 x = 0 := by
    rw [h0]; rfl
  have hy0 : y ∈ {z : I | (z : ℝ) < 1 / 4} ↔ TauCeti.unitInterval.cellIdx 4 y = 0 := by
    rw [h0]; rfl
  have hx1 : x ∈ {z : I | 1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2} ↔
      TauCeti.unitInterval.cellIdx 4 x = 1 := by
    rw [h1]; rfl
  have hy1 : y ∈ {z : I | 1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2} ↔
      TauCeti.unitInterval.cellIdx 4 y = 1 := by
    rw [h1]; rfl
  have hx2 : x ∈ {z : I | 1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4} ↔
      TauCeti.unitInterval.cellIdx 4 x = 2 := by
    rw [h2]; rfl
  have hy2 : y ∈ {z : I | 1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4} ↔
      TauCeti.unitInterval.cellIdx 4 y = 2 := by
    rw [h2]; rfl
  have hx3 : x ∈ {z : I | 3 / 4 ≤ (z : ℝ)} ↔ TauCeti.unitInterval.cellIdx 4 x = 3 := by
    rw [h3]; rfl
  have hy3 : y ∈ {z : I | 3 / 4 ≤ (z : ℝ)} ↔ TauCeti.unitInterval.cellIdx 4 y = 3 := by
    rw [h3]; rfl
  have hx : TauCeti.unitInterval.cellIdx 4 x < 4 :=
    TauCeti.unitInterval.cellIdx_lt (by norm_num) x
  have hy : TauCeti.unitInterval.cellIdx 4 y < 4 :=
    TauCeti.unitInterval.cellIdx_lt (by norm_num) y
  have hiff : TauCeti.unitInterval.cellIdx 4 x = TauCeti.unitInterval.cellIdx 4 y ↔
      (x ∈ {z : I | (z : ℝ) < 1 / 4} ∧ y ∈ {z : I | (z : ℝ) < 1 / 4}) ∨
        (x ∈ {z : I | 1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2} ∧
          y ∈ {z : I | 1 / 4 ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2}) ∨
        (x ∈ {z : I | 1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4} ∧
          y ∈ {z : I | 1 / 2 ≤ (z : ℝ) ∧ (z : ℝ) < 3 / 4}) ∨
        (x ∈ {z : I | 3 / 4 ≤ (z : ℝ)} ∧ y ∈ {z : I | 3 / 4 ≤ (z : ℝ)}) := by
    rw [hx0, hy0, hx1, hy1, hx2, hy2, hx3, hy3]
    omega
  rw [walshKernel_apply]
  by_cases ha : TauCeti.unitInterval.cellIdx 4 x = TauCeti.unitInterval.cellIdx 4 y
  · have hb := hiff.mp ha
    simp only [ha, hb, ↓reduceIte]
  · have hb := mt hiff.mpr ha
    simp only [ha, hb, ↓reduceIte]

/-- Uniform bound `|walshKernel x y| ≤ 1`. -/
theorem abs_walshKernel_le_one (x y : I) : |walshKernel x y| ≤ 1 := by
  rw [walshKernel_def]
  exact DenseGraphLimits.abs_quarterIntervalWalshKernel_le_one x y

/-- `lem:blackBox` (1): `t(K₄, K) = -1 / 2`. -/
theorem walshKernel_eq_K4one :
    kernelHomDensity (⊤ : SimpleGraph (Fin 4)) walshKernel = -1 / 2 := by
  rw [walshKernel_def]
  exact DenseGraphLimits.kernelHomDensity_top_fin_four_quarterIntervalWalshKernel

/-- `lem:blackBox` (2): `|t(F, K)| ≤ 1 / 2` for every nonempty-edge finite graph `F ≠ ⊥`. -/
theorem walshKernel_abs_le_half {V : Type*} [Fintype V] {F : SimpleGraph V} (hF : F ≠ ⊥) :
    |kernelHomDensity F walshKernel| ≤ 1 / 2 := by
  rw [walshKernel_def]
  exact DenseGraphLimits.abs_kernelHomDensity_quarterIntervalWalshKernel_le_half hF

/-- `lem:blackBox` (3): `|t(F, K)| ≤ 1 / 4` for every connected graph `F` on `3` or `4` vertices
not isomorphic to `K₄`. -/
theorem walshKernel_abs_le_fourth {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hconn : F.Connected)
    (hcard : Fintype.card V = 3 ∨
      (Fintype.card V = 4 ∧ IsEmpty (F ≃g (⊤ : SimpleGraph (Fin 4))))) :
    |kernelHomDensity F walshKernel| ≤ 1 / 4 := by
  rw [walshKernel_def]
  exact DenseGraphLimits.abs_kernelHomDensity_quarterIntervalWalshKernel_le_fourth hconn hcard

/-- Exact density of `K₂ ⊔ K₂` in `walshKernel`: `t(K₂ ⊔ K₂, K) = 1 / 4`. -/
theorem kernelHomDensity_sum_top_fin_two_walshKernel :
    kernelHomDensity ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) walshKernel =
      1 / 4 := by
  have hreg : walshKernel.IsRegularOf (-1 / 2) := by
    rw [walshKernel_def]
    exact DenseGraphLimits.isRegularOf_quarterIntervalWalshKernel
  have hk2 : kernelHomDensity (⊤ : SimpleGraph (Fin 2)) walshKernel = -1 / 2 := by
    rw [← SymmKernel.meanDegree_eq_kernelHomDensity_top_fin_two, hreg.meanDegree_eq]
  rw [kernelHomDensity_sum, hk2]
  norm_num

private lemma card_edgeFinset_le_one_of_card_le_two {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hcard : Fintype.card W ≤ 2) :
    G.edgeFinset.card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := G.ne_of_adj he₁
  have hcd : c ≠ d := G.ne_of_adj he₂
  have huniv : ({a, b} : Finset W) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hab]
    have h2 : 2 ≤ Fintype.card W := by
      have := Finset.card_le_univ ({a, b} : Finset W)
      rwa [Finset.card_pair hab] at this
    omega
  have hc : c = a ∨ c = b := by
    have := Finset.mem_univ c
    rw [← huniv, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hd : d = a ∨ d = b := by
    have := Finset.mem_univ d
    rw [← huniv, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd rfl hcd
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hcd

private lemma card_edgeFinset_induce_support {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.support]
    [DecidableRel (F.induce F.support).Adj] :
    (F.induce F.support).edgeFinset.card = F.edgeFinset.card := by
  classical
  let f : F.support ↪ V := Function.Embedding.subtype _
  have hmap : (F.induce F.support).map f = F := by
    ext a b
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a', b', hab, rfl, rfl⟩
      exact hab
    · intro hab
      exact ⟨⟨a, b, hab⟩, ⟨b, a, hab.symm⟩, hab, rfl, rfl⟩
  have hedge_eq : ((F.induce F.support).map f).edgeFinset = F.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset]
    change ((F.induce F.support).map f).Adj a b ↔ F.Adj a b
    rw [hmap]
  have hcard : ((F.induce F.support).map f).edgeFinset.card = F.edgeFinset.card :=
    congrArg Finset.card hedge_eq
  rw [← hcard, SimpleGraph.edgeFinset_map, Finset.card_map]

private lemma three_le_card_support_of_two_le_edgeFinset {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.support]
    (he : 2 ≤ F.edgeFinset.card) :
    3 ≤ Fintype.card F.support := by
  classical
  by_contra! hle
  have hcard : (F.induce F.support).edgeFinset.card ≤ 1 :=
    card_edgeFinset_le_one_of_card_le_two (F.induce F.support) (by omega)
  rw [card_edgeFinset_induce_support] at hcard
  omega

private lemma abs_kernelHomDensity_walshKernel_le_fourth_of_not_connected
    {W : Type*} [Fintype W] (G : SimpleGraph W) (hne : Nonempty W)
    (hnoiso : ∀ w : W, ∃ u : W, G.Adj w u) (hdisc : ¬ G.Connected) :
    |kernelHomDensity G walshKernel| ≤ 1 / 4 := by
  classical
  have hnot_pre : ¬ G.Preconnected := fun hpre ↦ hdisc ⟨hpre⟩
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨x, y, hnot_reach⟩ := hnot_pre
  let S : Set W := {z | G.Reachable x z}
  let G₁ := G.induce S
  let G₂ := G.induce Sᶜ
  let e : ↥S ⊕ ↥Sᶜ ≃ W := Equiv.Set.sumCompl S
  have hiso : G₁ ⊕g G₂ ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro p q
        rcases p with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases q with ⟨b, hb⟩ | ⟨b, hb⟩
        · dsimp only [e]
          rw [Equiv.Set.sumCompl_apply_inl]
          rfl
        · dsimp only [e]
          rw [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
          constructor
          · intro hadj
            exact absurd (ha.trans hadj.reachable) hb
          · intro h
            simp at h
        · dsimp only [e]
          rw [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
          constructor
          · intro hadj
            exact absurd (hb.trans hadj.symm.reachable) ha
          · intro h
            simp at h
        · dsimp only [e]
          rw [Equiv.Set.sumCompl_apply_inr]
          rfl }
  have hG₁_ne : G₁ ≠ ⊥ := by
    obtain ⟨x', hxx'⟩ := hnoiso x
    have hxS : x ∈ S := SimpleGraph.Reachable.refl x
    have hx'S : x' ∈ S := hxx'.reachable
    intro hbot
    have hadj : G₁.Adj ⟨x, hxS⟩ ⟨x', hx'S⟩ := hxx'
    rw [hbot] at hadj
    exact hadj
  have hG₂_ne : G₂ ≠ ⊥ := by
    obtain ⟨y', hyy'⟩ := hnoiso y
    have hySc : y ∈ Sᶜ := hnot_reach
    have hy'Sc : y' ∈ Sᶜ := fun hy'S ↦ hySc (hy'S.trans hyy'.symm.reachable)
    intro hbot
    have hadj : G₂.Adj ⟨y, hySc⟩ ⟨y', hy'Sc⟩ := hyy'
    rw [hbot] at hadj
    exact hadj
  have hdens : kernelHomDensity G walshKernel =
      kernelHomDensity G₁ walshKernel * kernelHomDensity G₂ walshKernel := by
    rw [kernelHomDensity_eq_of_iso hiso walshKernel, kernelHomDensity_sum]
  rw [hdens, abs_mul]
  have h1 := walshKernel_abs_le_half hG₁_ne
  have h2 := walshKernel_abs_le_half hG₂_ne
  calc |kernelHomDensity G₁ walshKernel| * |kernelHomDensity G₂ walshKernel|
      ≤ (1 / 2) * (1 / 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 1 / 4 := by norm_num

/-- Bound for all subgraphs on at most `4` non-isolated vertices (`≥ 2` edges) not isomorphic to
`K₄`, covering both connected graphs (`lem:blackBox` (3)) and `K₂ ⊔ K₂`. -/
theorem abs_kernelHomDensity_walshKernel_le_fourth_of_card_support_le_four
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.support]
    (he : 2 ≤ F.edgeFinset.card) (hcard : Fintype.card F.support ≤ 4)
    (hnotK4 : IsEmpty ((F.induce F.support) ≃g (⊤ : SimpleGraph (Fin 4)))) :
    |kernelHomDensity F walshKernel| ≤ 1 / 4 := by
  classical
  have h3 : 3 ≤ Fintype.card F.support := three_le_card_support_of_two_le_edgeFinset F he
  let F' := F.induce F.support
  have hdens : kernelHomDensity F walshKernel = kernelHomDensity F' walshKernel :=
    (DenseGraphLimits.kernelHomDensity_induce_support F walshKernel).symm
  rw [hdens]
  by_cases hconn : F'.Connected
  · have h34 : Fintype.card F.support = 3 ∨
        (Fintype.card F.support = 4 ∧ IsEmpty (F' ≃g (⊤ : SimpleGraph (Fin 4)))) := by
      have hc : Fintype.card F.support = 3 ∨ Fintype.card F.support = 4 := by omega
      rcases hc with h3' | h4'
      · exact Or.inl h3'
      · exact Or.inr ⟨h4', hnotK4⟩
    exact walshKernel_abs_le_fourth hconn h34
  · have hne : Nonempty F.support := Fintype.card_pos_iff.mp (by omega)
    have hnoiso : ∀ w : F.support, ∃ u : F.support, F'.Adj w u := by
      intro ⟨w, hw⟩
      obtain ⟨u, hwu⟩ := (F.mem_support).mp hw
      have hu : u ∈ F.support := ⟨w, hwu.symm⟩
      exact ⟨⟨u, hu⟩, hwu⟩
    exact abs_kernelHomDensity_walshKernel_le_fourth_of_not_connected F' hne hnoiso hconn

end WalshKernelBounds

section KFourObstruction

private lemma card_edgeFinset_of_induce_support_iso_top_four {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.support]
    (φ : (F.induce F.support) ≃g (⊤ : SimpleGraph (Fin 4))) :
    Fintype.card F.support = 4 ∧ F.edgeFinset.card = 6 := by
  classical
  refine ⟨Fintype.card_congr φ.toEquiv, ?_⟩
  rw [← card_edgeFinset_induce_support F, ← SimpleGraph.card_edgeSet]
  have htop : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
    rw [SimpleGraph.card_edgeSet]
    decide
  rw [← htop]
  exact Fintype.card_congr φ.mapEdgeSet

private lemma kernelHomDensity_perturbation_eq {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.support]
    (q : ℝ) (δ : I) (k : ℕ) :
    kernelHomDensity F (q • (tensorPow walshKernel (2 * k + 1)).scaleDown δ) =
      q ^ F.edgeFinset.card * (δ : ℝ) ^ Fintype.card F.support *
        kernelHomDensity F walshKernel ^ (2 * k + 1) := by
  rw [kernelHomDensity_smul, DenseGraphLimits.kernelHomDensity_scaleDown,
    kernelHomDensity_tensorPow]
  ring

private lemma edgeFinset_fromEdgeSet_eq_of_subset {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {E : Finset (Sym2 V)} (hE : E ⊆ H.edgeFinset)
    (d : Fintype (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet) :
    @SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) d = E := by
  classical
  convert DenseGraphLimits.edgeFinset_fromEdgeSet_of_subset hE

private lemma exists_kFour_edgeSubset_of_not_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hnot : ¬ H.CliqueFree 4) :
    ∃ E ∈ H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
      Nonempty ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support ≃g (⊤ : SimpleGraph (Fin 4))) := by
  classical
  rw [SimpleGraph.CliqueFree] at hnot
  push Not at hnot
  obtain ⟨s, hs⟩ := hnot
  rw [SimpleGraph.isNClique_iff] at hs
  obtain ⟨hclique, hscard⟩ := hs
  let E : Finset (Sym2 V) := H.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ s)
  have hE_sub : E ⊆ H.edgeFinset := Finset.filter_subset _ _
  let F : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hF_adj : ∀ u v : V, F.Adj u v ↔ u ∈ s ∧ v ∈ s ∧ u ≠ v := by
    intro u v
    rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · rintro ⟨he, huv⟩
      have hmem := (Finset.mem_filter.mp he).2
      exact ⟨hmem u (by simp), hmem v (by simp), huv⟩
    · rintro ⟨hu, hv, huv⟩
      have hadj : H.Adj u v := hclique hu hv huv
      refine ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun w hw ↦ ?_⟩, huv⟩
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
  have hsupp : F.support = (s : Set V) := by
    ext v
    rw [SimpleGraph.mem_support, Finset.mem_coe]
    constructor
    · rintro ⟨w, hvw⟩
      exact ((hF_adj v w).mp hvw).1
    · intro hv
      have hs1 : 1 < s.card := by omega
      obtain ⟨w, hws, hwv⟩ := Finset.exists_mem_ne hs1 v
      exact ⟨w, (hF_adj v w).mpr ⟨hv, hws, hwv.symm⟩⟩
  have hcard_supp : Fintype.card F.support = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsupp, Set.ncard_coe_finset, hscard]
  let eV : F.support ≃ Fin 4 := Fintype.equivFinOfCardEq hcard_supp
  have hiso : F.induce F.support ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        change (⊤ : SimpleGraph (Fin 4)).Adj (eV u) (eV v) ↔ F.Adj u.1 v.1
        rw [SimpleGraph.top_adj, eV.injective.ne_iff, ← Subtype.coe_injective.ne_iff, hF_adj]
        have hu : u.1 ∈ s := by simp [← Finset.mem_coe, ← hsupp]
        have hv : v.1 ∈ s := by simp [← Finset.mem_coe, ← hsupp]
        exact ⟨fun huv ↦ ⟨hu, hv, huv⟩, fun ⟨_, _, huv⟩ ↦ huv⟩ }
  have hF_edge_card : F.edgeFinset.card = 6 := by
    convert (card_edgeFinset_of_induce_support_iso_top_four F hiso).2
  have hE_card : E.card = 6 := by
    rw [← edgeFinset_fromEdgeSet_eq_of_subset hE_sub _]
    exact hF_edge_card
  refine ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE_sub, by omega⟩, ⟨hiso⟩⟩

private noncomputable def largeSubsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) := by
  classical
  exact (G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)).filter
    (fun E : Finset (Sym2 V) ↦
      5 ≤ Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support)

private noncomputable def kFourSubsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) := by
  classical
  exact ((G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)).filter
    (fun E : Finset (Sym2 V) ↦
      ¬ 5 ≤ Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support)).filter
    (fun E : Finset (Sym2 V) ↦
      Nonempty ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support ≃g (⊤ : SimpleGraph (Fin 4))))

private noncomputable def smallOtherSubsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) := by
  classical
  exact ((G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)).filter
    (fun E : Finset (Sym2 V) ↦
      ¬ 5 ≤ Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support)).filter
    (fun E : Finset (Sym2 V) ↦
      ¬ Nonempty ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support ≃g (⊤ : SimpleGraph (Fin 4))))

private lemma kFourSubsets_nonempty_of_not_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnot : ¬ G.CliqueFree 4) :
    (kFourSubsets G).Nonempty := by
  classical
  obtain ⟨E, hE, ⟨φ⟩⟩ := exists_kFour_edgeSubset_of_not_cliqueFree G hnot
  have hcard4 : Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support = 4 :=
    (card_edgeFinset_of_induce_support_iso_top_four _ φ).1
  refine ⟨E, ?_⟩
  rw [kFourSubsets, Finset.mem_filter, Finset.mem_filter]
  exact ⟨⟨hE, by omega⟩, ⟨φ⟩⟩

private lemma single_graph_expansion_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (δ : I) (hδ0 : 0 < (δ : ℝ)) (k : ℕ) (sgn : ℕ → ℝ) (hsgn_abs : ∀ m, |sgn m| = 1)
    (hsgn_six : sgn 6 = 1) :
    (∑ E ∈ G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
      sgn E.card *
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
          (q • (tensorPow walshKernel (2 * k + 1)).scaleDown δ) /
        ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1))) ≤
      (1 / 2 : ℝ) ^ (2 * k + 1) *
        (((largeSubsets G).card : ℝ) / ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1)) *
          (δ : ℝ) ^ 5 -
        ((kFourSubsets G).card : ℝ) * (q ^ 6 / ((G.edgeFinset.card : ℝ) * r ^ 5)) *
          (δ : ℝ) ^ 4) +
      (1 / 4 : ℝ) ^ (2 * k + 1) *
        (((smallOtherSubsets G).card : ℝ) /
          ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1))) := by
  classical
  let U : SymmKernel I (volume : Measure I) :=
    q • (tensorPow walshKernel (2 * k + 1)).scaleDown δ
  let term : Finset (Sym2 V) → ℝ := fun E ↦
    sgn E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) U /
      ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1))
  have hepos : 0 < G.edgeFinset.card :=
    Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hG)
  have hsplit1 := Finset.sum_filter_add_sum_filter_not
    (G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card))
    (fun E : Finset (Sym2 V) ↦
      5 ≤ Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support)
    term
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)).filter
      (fun E : Finset (Sym2 V) ↦
        ¬ 5 ≤ Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support))
    (fun E : Finset (Sym2 V) ↦
      Nonempty ((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support ≃g (⊤ : SimpleGraph (Fin 4))))
    term
  have hsum_eq : (∑ E ∈ G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card), term E) =
      (∑ E ∈ largeSubsets G, term E) + (∑ E ∈ kFourSubsets G, term E) +
        (∑ E ∈ smallOtherSubsets G, term E) := by
    dsimp only [largeSubsets, kFourSubsets, smallOtherSubsets]
    linarith
  have hB : (∑ E ∈ largeSubsets G, term E) ≤
      (1 / 2 : ℝ) ^ (2 * k + 1) *
        (((largeSubsets G).card : ℝ) / ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1)) *
          (δ : ℝ) ^ 5) := by
    have hterm_le : ∀ E ∈ largeSubsets G, term E ≤
        (1 / 2 : ℝ) ^ (2 * k + 1) * (δ : ℝ) ^ 5 /
          ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1)) := by
      intro E hE
      simp only [largeSubsets, Finset.mem_filter, Finset.mem_powerset] at hE
      obtain ⟨⟨hEsub, hE2⟩, hE5⟩ := hE
      let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      have hFbot : F ≠ ⊥ := by
        intro hbot
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
        have hmem : e ∈ F.edgeSet := by
          rw [← SimpleGraph.mem_edgeFinset, edgeFinset_fromEdgeSet_eq_of_subset hEsub _]
          exact he
        rw [show F = ⊥ from hbot, SimpleGraph.edgeSet_bot] at hmem
        exact hmem
      have hval : kernelHomDensity F U =
          q ^ E.card * (δ : ℝ) ^ Fintype.card F.support *
            kernelHomDensity F walshKernel ^ (2 * k + 1) := by
        change kernelHomDensity F (q • (tensorPow walshKernel (2 * k + 1)).scaleDown δ) = _
        rw [kernelHomDensity_perturbation_eq F q δ k, edgeFinset_fromEdgeSet_eq_of_subset hEsub _]
      have habs_F : |kernelHomDensity F walshKernel| ≤ 1 / 2 := walshKernel_abs_le_half hFbot
      have habs_U : |kernelHomDensity F U| ≤ (1 / 2 : ℝ) ^ (2 * k + 1) * (δ : ℝ) ^ 5 := by
        rw [hval, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _),
          abs_of_nonneg (pow_nonneg hδ0.le _), abs_pow]
        have hq_le : q ^ E.card ≤ 1 := pow_le_one₀ hq0.le hq1
        have hδ_le : (δ : ℝ) ^ Fintype.card F.support ≤ (δ : ℝ) ^ 5 :=
          pow_le_pow_of_le_one δ.2.1 δ.2.2 hE5
        have hw_le : |kernelHomDensity F walshKernel| ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ (2 * k + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) habs_F _
        calc q ^ E.card * (δ : ℝ) ^ Fintype.card F.support *
              |kernelHomDensity F walshKernel| ^ (2 * k + 1)
            ≤ 1 * (δ : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (2 * k + 1) := by
              refine mul_le_mul (mul_le_mul hq_le hδ_le (pow_nonneg hδ0.le _) zero_le_one) hw_le
                (pow_nonneg (abs_nonneg _) _) (mul_nonneg zero_le_one (pow_nonneg hδ0.le _))
          _ = (1 / 2 : ℝ) ^ (2 * k + 1) * (δ : ℝ) ^ 5 := by ring
      have habs_num : |sgn E.card * kernelHomDensity F U| ≤
          (1 / 2 : ℝ) ^ (2 * k + 1) * (δ : ℝ) ^ 5 := by
        rw [abs_mul, hsgn_abs, one_mul]
        exact habs_U
      have hden_pos : 0 < (G.edgeFinset.card : ℝ) * r ^ (E.card - 1) := by positivity
      have hden_le : (G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1) ≤
          (G.edgeFinset.card : ℝ) * r ^ (E.card - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hcard_le : E.card - 1 ≤ G.edgeFinset.card - 1 :=
          Nat.sub_le_sub_right (Finset.card_le_card hEsub) 1
        exact pow_le_pow_of_le_one hr0.le hr1.le hcard_le
      have hden_small_pos : 0 < (G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1) := by
        positivity
      calc term E
          ≤ |sgn E.card * kernelHomDensity F U| / ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) :=
            div_le_div_of_nonneg_right (le_abs_self _) hden_pos.le
        _ ≤ ((1 / 2 : ℝ) ^ (2 * k + 1) * (δ : ℝ) ^ 5) /
              ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) :=
            div_le_div_of_nonneg_right habs_num hden_pos.le
        _ ≤ ((1 / 2 : ℝ) ^ (2 * k + 1) * (δ : ℝ) ^ 5) /
              ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1)) :=
            div_le_div_of_nonneg_left (by positivity) hden_small_pos hden_le
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hN : (∑ E ∈ kFourSubsets G, term E) =
      -((1 / 2 : ℝ) ^ (2 * k + 1) *
        (((kFourSubsets G).card : ℝ) * (q ^ 6 / ((G.edgeFinset.card : ℝ) * r ^ 5)) *
          (δ : ℝ) ^ 4)) := by
    have hcongr : ∀ E ∈ kFourSubsets G, term E =
        -((1 / 2 : ℝ) ^ (2 * k + 1) * (q ^ 6 / ((G.edgeFinset.card : ℝ) * r ^ 5)) *
          (δ : ℝ) ^ 4) := by
      intro E hE
      simp only [kFourSubsets, Finset.mem_filter, Finset.mem_powerset] at hE
      obtain ⟨⟨⟨hEsub, _⟩, _⟩, ⟨φ⟩⟩ := hE
      let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      obtain ⟨hsupp4, hF6⟩ := card_edgeFinset_of_induce_support_iso_top_four F φ
      have hE6 : E.card = 6 := by
        rw [← edgeFinset_fromEdgeSet_eq_of_subset hEsub _]
        exact hF6
      have hdens_K : kernelHomDensity F walshKernel = -1 / 2 := by
        rw [← DenseGraphLimits.kernelHomDensity_induce_support F walshKernel,
          ← kernelHomDensity_eq_of_iso φ walshKernel, walshKernel_eq_K4one]
      have hval : kernelHomDensity F U =
          q ^ 6 * (δ : ℝ) ^ 4 * (-1 / 2 : ℝ) ^ (2 * k + 1) := by
        have hp := kernelHomDensity_perturbation_eq F q δ k
        rw [edgeFinset_fromEdgeSet_eq_of_subset hEsub _, hE6, hsupp4, hdens_K] at hp
        exact hp
      have hodd : (-1 / 2 : ℝ) ^ (2 * k + 1) = -((1 / 2 : ℝ) ^ (2 * k + 1)) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Odd.neg_pow (by simp)]
      dsimp only [term]
      rw [hE6, hsgn_six, one_mul, hval, hodd]
      norm_num
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  have hR : (∑ E ∈ smallOtherSubsets G, term E) ≤
      (1 / 4 : ℝ) ^ (2 * k + 1) *
        (((smallOtherSubsets G).card : ℝ) /
          ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1))) := by
    have hterm_le : ∀ E ∈ smallOtherSubsets G, term E ≤
        (1 / 4 : ℝ) ^ (2 * k + 1) / ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1)) := by
      intro E hE
      simp only [smallOtherSubsets, Finset.mem_filter, Finset.mem_powerset] at hE
      obtain ⟨⟨⟨hEsub, hE2⟩, hnot5⟩, hnotK4⟩ := hE
      let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      have hF4 : Fintype.card F.support ≤ 4 := by
        convert Nat.lt_succ_iff.mp (Nat.not_le.mp hnot5)
      have hEmptyK4 : IsEmpty ((F.induce F.support) ≃g (⊤ : SimpleGraph (Fin 4))) :=
        ⟨fun φ ↦ hnotK4 ⟨φ⟩⟩
      have habs_F : |kernelHomDensity F walshKernel| ≤ 1 / 4 :=
        abs_kernelHomDensity_walshKernel_le_fourth_of_card_support_le_four F
          (by rw [edgeFinset_fromEdgeSet_eq_of_subset hEsub _]; exact hE2) hF4 hEmptyK4
      have hval : kernelHomDensity F U =
          q ^ E.card * (δ : ℝ) ^ Fintype.card F.support *
            kernelHomDensity F walshKernel ^ (2 * k + 1) := by
        change kernelHomDensity F (q • (tensorPow walshKernel (2 * k + 1)).scaleDown δ) = _
        rw [kernelHomDensity_perturbation_eq F q δ k, edgeFinset_fromEdgeSet_eq_of_subset hEsub _]
      have habs_U : |kernelHomDensity F U| ≤ (1 / 4 : ℝ) ^ (2 * k + 1) := by
        rw [hval, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _),
          abs_of_nonneg (pow_nonneg hδ0.le _), abs_pow]
        have hq_le : q ^ E.card ≤ 1 := pow_le_one₀ hq0.le hq1
        have hδ_le : (δ : ℝ) ^ Fintype.card F.support ≤ 1 := pow_le_one₀ δ.2.1 δ.2.2
        have hw_le : |kernelHomDensity F walshKernel| ^ (2 * k + 1) ≤ (1 / 4 : ℝ) ^ (2 * k + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) habs_F _
        calc q ^ E.card * (δ : ℝ) ^ Fintype.card F.support *
              |kernelHomDensity F walshKernel| ^ (2 * k + 1)
            ≤ 1 * 1 * (1 / 4 : ℝ) ^ (2 * k + 1) := by
              refine mul_le_mul (mul_le_mul hq_le hδ_le (pow_nonneg hδ0.le _) zero_le_one) hw_le
                (pow_nonneg (abs_nonneg _) _) (mul_nonneg zero_le_one zero_le_one)
          _ = (1 / 4 : ℝ) ^ (2 * k + 1) := by ring
      have habs_num : |sgn E.card * kernelHomDensity F U| ≤ (1 / 4 : ℝ) ^ (2 * k + 1) := by
        rw [abs_mul, hsgn_abs, one_mul]
        exact habs_U
      have hden_pos : 0 < (G.edgeFinset.card : ℝ) * r ^ (E.card - 1) := by positivity
      have hden_le : (G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1) ≤
          (G.edgeFinset.card : ℝ) * r ^ (E.card - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hcard_le : E.card - 1 ≤ G.edgeFinset.card - 1 :=
          Nat.sub_le_sub_right (Finset.card_le_card hEsub) 1
        exact pow_le_pow_of_le_one hr0.le hr1.le hcard_le
      have hden_small_pos : 0 < (G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1) := by
        positivity
      calc term E
          ≤ |sgn E.card * kernelHomDensity F U| / ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) :=
            div_le_div_of_nonneg_right (le_abs_self _) hden_pos.le
        _ ≤ (1 / 4 : ℝ) ^ (2 * k + 1) / ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) :=
            div_le_div_of_nonneg_right habs_num hden_pos.le
        _ ≤ (1 / 4 : ℝ) ^ (2 * k + 1) /
              ((G.edgeFinset.card : ℝ) * r ^ (G.edgeFinset.card - 1)) :=
            div_le_div_of_nonneg_left (by positivity) hden_small_pos hden_le
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_eq, hN]
  linarith

/-- Local `K₄` obstruction (`rem:local`): if `H₁` or `H₂` contains `K₄`, then for every `ε > 0`
there exists a symmetric kernel `U` with `|U x y| ≤ ε` and `-p₁ ≤ U x y ≤ p₂` everywhere such
that `expansionExpr H₁ H₂ p₁ p₂ U < 0`. -/
theorem local_kFour_obstruction {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {p₁ p₂ ε : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1)
    (hH₁ : H₁ ≠ ⊥) (hH₂ : H₂ ≠ ⊥) (hε : 0 < ε)
    (hK4 : ¬ H₁.CliqueFree 4 ∨ ¬ H₂.CliqueFree 4) :
    ∃ U : SymmKernel I (volume : Measure I),
      (∀ x y : I, |U x y| ≤ ε) ∧
      (∀ x y : I, -p₁ ≤ U x y ∧ U x y ≤ p₂) ∧
      expansionExpr H₁ H₂ p₁ p₂ U < 0 := by
  classical
  have hp₁_lt : p₁ < 1 := by linarith
  have hp₂_lt : p₂ < 1 := by linarith
  let q : ℝ := min ε (min p₁ p₂)
  have hq_pos : 0 < q := lt_min hε (lt_min hp₁ hp₂)
  have hq_ε : q ≤ ε := min_le_left _ _
  have hq_p₁ : q ≤ p₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hq_p₂ : q ≤ p₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hq_le1 : q ≤ 1 := hq_p₁.trans hp₁_lt.le
  have he₁ : 0 < H₁.edgeFinset.card :=
    Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hH₁)
  have he₂ : 0 < H₂.edgeFinset.card :=
    Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hH₂)
  let cN : ℝ :=
    ((kFourSubsets H₁).card : ℝ) * (q ^ 6 / ((H₁.edgeFinset.card : ℝ) * p₁ ^ 5)) +
      ((kFourSubsets H₂).card : ℝ) * (q ^ 6 / ((H₂.edgeFinset.card : ℝ) * p₂ ^ 5))
  have hcN_pos : 0 < cN := by
    rcases hK4 with hK4₁ | hK4₂
    · have hne := kFourSubsets_nonempty_of_not_cliqueFree H₁ hK4₁
      have hcard_pos : 0 < ((kFourSubsets H₁).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have h1 : 0 < ((kFourSubsets H₁).card : ℝ) *
          (q ^ 6 / ((H₁.edgeFinset.card : ℝ) * p₁ ^ 5)) := by positivity
      have h2 : 0 ≤ ((kFourSubsets H₂).card : ℝ) *
          (q ^ 6 / ((H₂.edgeFinset.card : ℝ) * p₂ ^ 5)) := by positivity
      linarith
    · have hne := kFourSubsets_nonempty_of_not_cliqueFree H₂ hK4₂
      have hcard_pos : 0 < ((kFourSubsets H₂).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have h1 : 0 ≤ ((kFourSubsets H₁).card : ℝ) *
          (q ^ 6 / ((H₁.edgeFinset.card : ℝ) * p₁ ^ 5)) := by positivity
      have h2 : 0 < ((kFourSubsets H₂).card : ℝ) *
          (q ^ 6 / ((H₂.edgeFinset.card : ℝ) * p₂ ^ 5)) := by positivity
      linarith
  let cB : ℝ :=
    ((largeSubsets H₁).card : ℝ) / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
      ((largeSubsets H₂).card : ℝ) / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1))
  have hcB_nonneg : 0 ≤ cB := by positivity
  let cR : ℝ :=
    ((smallOtherSubsets H₁).card : ℝ) /
        ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
      ((smallOtherSubsets H₂).card : ℝ) /
        ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1))
  have hcR_nonneg : 0 ≤ cR := by positivity
  let δ₀ : ℝ := min (1 / 2) (cN / (2 * (cB + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hcN_pos (by positivity))
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let δ : I := ⟨δ₀, hδ₀_pos.le, hδ₀_le1⟩
  have hδ_pos : 0 < (δ : ℝ) := hδ₀_pos
  have hcB_lt : cB * (δ : ℝ) < cN / 2 := by
    have hδ_le : (δ : ℝ) ≤ cN / (2 * (cB + 1)) := min_le_right _ _
    have hcB1 : (0 : ℝ) < cB + 1 := by linarith
    calc cB * (δ : ℝ) ≤ cB * (cN / (2 * (cB + 1))) := mul_le_mul_of_nonneg_left hδ_le hcB_nonneg
      _ < (cB + 1) * (cN / (2 * (cB + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hcN_pos (by positivity))
      _ = cN / 2 := by field_simp [hcB1.ne']
  let D : ℝ := cN * (δ : ℝ) ^ 4 / 2
  have hD_pos : 0 < D := by positivity
  have hcB_sub : cB * (δ : ℝ) ^ 5 - cN * (δ : ℝ) ^ 4 < -D := by
    have hmul : (δ : ℝ) ^ 4 * (cB * (δ : ℝ) - cN) < (δ : ℝ) ^ 4 * (-(cN / 2)) :=
      mul_lt_mul_of_pos_left (by linarith) (pow_pos hδ_pos 4)
    dsimp only [D]
    linarith [show (δ : ℝ) ^ 4 * (cB * (δ : ℝ) - cN) =
        cB * (δ : ℝ) ^ 5 - cN * (δ : ℝ) ^ 4 by ring,
      show (δ : ℝ) ^ 4 * (-(cN / 2)) = -(cN * (δ : ℝ) ^ 4 / 2) by ring]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hD_pos (by linarith : 0 < cR + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_le : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hcR_lt : (1 / 2 : ℝ) ^ (2 * k + 1) * cR < D := by
    calc (1 / 2 : ℝ) ^ (2 * k + 1) * cR ≤ (1 / 2 : ℝ) ^ k * cR :=
          mul_le_mul_of_nonneg_right hpow_le hcR_nonneg
      _ ≤ (1 / 2 : ℝ) ^ k * (cR + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) k)
      _ < (D / (cR + 1)) * (cR + 1) := mul_lt_mul_of_pos_right hk (by positivity)
      _ = D := by field_simp [(by linarith : cR + 1 ≠ 0)]
  let U : SymmKernel I (volume : Measure I) :=
    q • (tensorPow walshKernel (2 * k + 1)).scaleDown δ
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x y
    have hsc : |(tensorPow walshKernel (2 * k + 1)).scaleDown δ x y| ≤ 1 :=
      SymmKernel.abs_scaleDown_le zero_le_one
        (abs_tensorPow_le_one abs_walshKernel_le_one (2 * k + 1)) δ x y
    calc |U x y| = q * |(tensorPow walshKernel (2 * k + 1)).scaleDown δ x y| := by
          change |q * (tensorPow walshKernel (2 * k + 1)).scaleDown δ x y| = _
          rw [abs_mul, abs_of_nonneg hq_pos.le]
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hsc hq_pos.le
      _ ≤ ε := by linarith
  · intro x y
    have hsc : |(tensorPow walshKernel (2 * k + 1)).scaleDown δ x y| ≤ 1 :=
      SymmKernel.abs_scaleDown_le zero_le_one
        (abs_tensorPow_le_one abs_walshKernel_le_one (2 * k + 1)) δ x y
    have hUq : |U x y| ≤ q := by
      change |q * (tensorPow walshKernel (2 * k + 1)).scaleDown δ x y| ≤ q
      rw [abs_mul, abs_of_nonneg hq_pos.le]
      exact mul_le_of_le_one_right hq_pos.le hsc
    exact ⟨by linarith [(abs_le.mp hUq).1], by linarith [(abs_le.mp hUq).2]⟩
  · have h1 := single_graph_expansion_bound H₁ hH₁ hp₁ hp₁_lt hq_pos hq_le1 δ hδ_pos k
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num) (by norm_num)
    have h2 := single_graph_expansion_bound H₂ hH₂ hp₂ hp₂_lt hq_pos hq_le1 δ hδ_pos k
      (fun m ↦ (-1 : ℝ) ^ m) (fun m ↦ by simp) (by norm_num)
    have hpow4 :
        (1 / 4 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) ^ (2 * k + 1) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
      rw [← mul_pow]
      norm_num
    have hexp_le : expansionExpr H₁ H₂ p₁ p₂ U ≤
        (1 / 2 : ℝ) ^ (2 * k + 1) * (cB * (δ : ℝ) ^ 5 - cN * (δ : ℝ) ^ 4 +
          (1 / 2 : ℝ) ^ (2 * k + 1) * cR) := by
      rw [expansionExpr_def]
      simp only [one_mul] at h1
      refine (add_le_add h1 h2).trans_eq ?_
      dsimp only [cN, cB, cR]
      rw [hpow4]
      ring
    have hneg : cB * (δ : ℝ) ^ 5 - cN * (δ : ℝ) ^ 4 + (1 / 2 : ℝ) ^ (2 * k + 1) * cR < 0 := by
      linarith
    have hhalf_pos : 0 < (1 / 2 : ℝ) ^ (2 * k + 1) := by positivity
    linarith [mul_neg_of_pos_of_neg hhalf_pos hneg]

/-- Every `(p₁, p₂)`-common pair of graphs consists of two `K₄`-free graphs (`th:KFour`). -/
theorem cliqueFree_four_of_isCommonPair {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {p₁ p₂ : ℝ}
    (hcomm : IsCommonPair H₁ H₂ p₁ p₂) :
    H₁.CliqueFree 4 ∧ H₂.CliqueFree 4 := by
  by_contra! hnot
  have hK4 : ¬ H₁.CliqueFree 4 ∨ ¬ H₂.CliqueFree 4 := by
    by_cases h1 : H₁.CliqueFree 4
    · exact Or.inr (hnot h1)
    · exact Or.inl h1
  obtain ⟨U, -, hUbdd, hUneg⟩ := local_kFour_obstruction H₁ H₂ hcomm.pos_left hcomm.pos_right
    hcomm.add_eq_one hcomm.ne_bot_left hcomm.ne_bot_right one_pos hK4
  have hnonneg : 0 ≤ expansionExpr H₁ H₂ p₁ p₂ U :=
    (isCommonPair_iff_forall_expansionExpr_nonneg H₁ H₂ hcomm.pos_left hcomm.pos_right
      hcomm.add_eq_one hcomm.ne_bot_left hcomm.ne_bot_right).mp hcomm U hUbdd
  linarith

end KFourObstruction

end Papers.arxiv_2208_02045
