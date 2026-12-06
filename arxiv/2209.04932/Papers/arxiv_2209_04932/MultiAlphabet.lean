module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AnalyticPartitionRank
public import PaperLib.Combinatorics.Additive.TensorAnalyticRank
public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2209_04932.MultiAlphabetMixing
public import Papers.arxiv_2209_04932.SumsetDensity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Multi-Alphabet Equidistribution of Multilinear Forms (§4)

Inverse-rank averaging for bilinear forms, inductive projection-rank bounds, and bias decay for
combinations of multilinear forms on linearly independent alphabets $\pi_1, \dots, \pi_k$,
under standard Lean axioms together with the registered `TensorRank` analytic-to-partition rank
pillar (`AnalyticPartitionRank`), re-exporting `MultiAlphabetMixing`.

Source (`main.tex`, `arXiv:2209.04932`, §4):
- Prop `\label{Multi-alphabet projections with high rank}` (L754):
  `avg_inv_pow_linearFormRank_le`, `multiAlphabet_projection_rank_bound_two_at`,
  `multiAlphabet_projection_rank_bound_three_le_at`, `multiAlphabet_projection_rank_bound`.
- Prop `\label{Equidistribution of multi-alphabet multilinear forms}` (L787):
  `multiAlphabetMixingSteps`, `multiAlphabetBound`, `norm_biasUniform_multiAlphabet_le`,
  `norm_biasUniform_multiAlphabet_le_of_partitionRank`,
  `norm_biasUniform_multiAlphabet_le_of_add_one_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2209_04932

section MultiAlphabetProjections

private lemma fin1_update {α : Type*} (f : Fin 1 → α) (u : α) :
    Function.update f 0 u = fun _ ↦ u := funext fun i ↦ by fin_cases i; rfl

private lemma fin2_update0 {α : Type*} (u u₀ v : α) :
    Function.update ![u₀, v] 0 u = ![u, v] := funext fun i ↦ by fin_cases i <;> rfl

private lemma fin2_update1 {α : Type*} (u v v₀ : α) :
    Function.update ![u, v₀] 1 v = ![u, v] := funext fun i ↦ by fin_cases i <;> rfl

/-- View an order-`1` multilinear form `(Fin 1 → Fin n → F) → F` as a linear form. -/
def oneLinearToLinearForm {F : Type*} [CommSemiring F] {n : ℕ}
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin 1 ↦ Fin n → F) F) : (Fin n → F) →ₗ[F] F where
  toFun v := m (fun _ ↦ v)
  map_add' u v := by simpa [fin1_update] using m.map_update_add (fun _ ↦ u) 0 u v
  map_smul' c v := by simpa [fin1_update] using m.map_update_smul (fun _ ↦ v) 0 c v

lemma oneLinearToLinearForm_def {F : Type*} [CommSemiring F] {n : ℕ}
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin 1 ↦ Fin n → F) F) (v : Fin n → F) :
    oneLinearToLinearForm m v = m (fun _ ↦ v) := by rfl

/-- View an order-`2` multilinear form `(Fin 2 → Fin n → F) → F` as a bilinear form. -/
def bilinOfMultilinearTwo {F : Type*} [CommSemiring F] {n : ℕ}
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin 2 ↦ Fin n → F) F) :
    (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F where
  toFun u :=
    { toFun := fun v ↦ m ![u, v]
      map_add' := fun v₁ v₂ ↦ by simpa [fin2_update1] using m.map_update_add ![u, 0] 1 v₁ v₂
      map_smul' := fun c v ↦ by simpa [fin2_update1] using m.map_update_smul ![u, 0] 1 c v }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simpa [fin2_update0] using m.map_update_add ![0, v] 0 u₁ u₂
  map_smul' c u := LinearMap.ext fun v ↦ by
    simpa [fin2_update0] using m.map_update_smul ![0, v] 0 c u

lemma bilinOfMultilinearTwo_def {F : Type*} [CommSemiring F] {n : ℕ}
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin 2 ↦ Fin n → F) F) (u v : Fin n → F) :
    bilinOfMultilinearTwo m u v = m ![u, v] := by rfl

private def contractVec {F : Type*} {n d : ℕ} (hd : 1 ≤ d) (u : Fin n → F)
    (y : Fin (d - 1) → Fin n → F) (r : Fin d) : Fin n → F :=
  if hr : r.1 = 0 then u else y ⟨r.1 - 1, Nat.sub_lt_right_of_lt_add
    (Nat.one_le_iff_ne_zero.mpr hr) (Nat.lt_of_lt_of_eq r.isLt (Nat.sub_add_cancel hd).symm)⟩

private lemma contractVec_update_succ {F : Type*} {n d : ℕ} [DecidableEq (Fin (d - 1))]
    (hd : 1 ≤ d) (u : Fin n → F) (y : Fin (d - 1) → Fin n → F) (i : Fin (d - 1))
    (w : Fin n → F) :
    contractVec hd u (Function.update y i w) =
      Function.update (contractVec hd u y) ⟨i.1 + 1, by omega⟩ w := by
  ext r j; by_cases hr0 : r.1 = 0
  · simp [contractVec, hr0, Fin.ne_of_val_ne (by dsimp; omega : r.1 ≠ (⟨i.1 + 1, _⟩ : Fin d).1)]
  · by_cases hri : r = ⟨i.1 + 1, by omega⟩
    · subst hri; simp [contractVec]
    · have hne' : (⟨r.1 - 1, Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr hr0)
          (Nat.lt_of_lt_of_eq r.isLt (Nat.sub_add_cancel hd).symm)⟩ : Fin (d - 1)) ≠ i :=
        fun h ↦ hri (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
      simp [contractVec, hr0, hri, hne']

private lemma contractVec_update_zero {F : Type*} {n d : ℕ} (hd : 1 ≤ d) (u₁ : Fin n → F)
    (y : Fin (d - 1) → Fin n → F) (w : Fin n → F) :
    contractVec hd w y = Function.update (contractVec hd u₁ y) ⟨0, hd⟩ w := by
  ext r j; by_cases hr0 : r.1 = 0
  · obtain rfl : r = ⟨0, hd⟩ := Fin.ext hr0; simp [contractVec]
  · simp [contractVec, hr0, show r ≠ ⟨0, hd⟩ from fun h ↦ hr0 (Fin.ext_iff.mp h)]

/-- First-coordinate contraction of a `d`-linear form (`1 ≤ d`) along `u : Fin n → F`. -/
def contractMultilinear {F : Type*} [CommSemiring F] {n d : ℕ} (hd : 1 ≤ d)
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F) (u : Fin n → F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin (d - 1) ↦ Fin n → F) F where
  toFun y := m (contractVec hd u y)
  map_update_add' _ _ _ _ := by simp only [contractVec_update_succ hd, m.map_update_add]
  map_update_smul' _ _ _ _ := by
    simp only [contractVec_update_succ hd, m.map_update_smul, smul_eq_mul]

lemma contractMultilinear_apply {F : Type*} [CommSemiring F] {n d : ℕ} (hd : 1 ≤ d)
    (m : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F) (u : Fin n → F)
    (y : Fin (d - 1) → Fin n → F) :
    contractMultilinear hd m u y =
      m (fun r ↦ if hr : r.1 = 0 then u else y ⟨r.1 - 1, by omega⟩) := by rfl

private lemma contractMultilinear_apply_linearMap {F : Type*} [CommSemiring F] {n d : ℕ}
    (hd : 1 ≤ d) (m : MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F) (u : Fin n → F)
    (y : Fin (d - 1) → Fin n → F) :
    contractMultilinear hd m u y = m.toLinearMap (contractVec hd 0 y) ⟨0, hd⟩ u := by
  change m (contractVec hd u y) = _
  rw [contractVec_update_zero hd 0 y u, MultilinearMap.toLinearMap_apply]

/-- Projected `(d - 1)`-linear form $\sum_j a_j m_j(y_j, \cdot)$. -/
def projMultilinearFirst {F : Type*} [CommSemiring F] {n d k : ℕ} (hd : 1 ≤ d)
    (a : Fin k → F) (m : Fin k → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F)
    (y : Fin k → Fin n → F) : MultilinearMap (RingHom.id F) (fun _ : Fin (d - 1) ↦ Fin n → F) F :=
  ∑ j : Fin k, a j • contractMultilinear hd (m j) (y j)

lemma projMultilinearFirst_def {F : Type*} [CommSemiring F] {n d k : ℕ} (hd : 1 ≤ d)
    (a : Fin k → F) (m : Fin k → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ Fin n → F) F)
    (y : Fin k → Fin n → F) :
    projMultilinearFirst hd a m y =
      ∑ j : Fin k, a j • contractMultilinear hd (m j) (y j) := by rfl

/-- Unified rank of a `d`-linear form over `ZMod p`: `0` at order `0`, `linearFormRank` at order
`1`, and `PaperLib.Function.partitionRank` at order `d ≥ 2`. -/
noncomputable def multiLinearFormRank {p n : ℕ} :
    ∀ {d : ℕ}, MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p) → ℕ
  | 0, _ => 0
  | 1, m => linearFormRank (oneLinearToLinearForm m)
  | d' + 2, m => PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (d := d' + 2) m)

private lemma multiLinearFormRank_zero {p n : ℕ}
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin 0 ↦ Fin n → ZMod p) (ZMod p)) :
    multiLinearFormRank m = 0 := by unfold multiLinearFormRank; rfl

lemma multiLinearFormRank_one {p n : ℕ}
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin 1 ↦ Fin n → ZMod p) (ZMod p)) :
    multiLinearFormRank m = linearFormRank (oneLinearToLinearForm m) := by
  unfold multiLinearFormRank; rfl

lemma multiLinearFormRank_two_le {p n d : ℕ} (hd : 2 ≤ d)
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p)) :
    multiLinearFormRank m = PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd; unfold multiLinearFormRank; rfl

private lemma multiLinearFormRank_zero_form {p n d : ℕ} [Fact p.Prime] :
    multiLinearFormRank
      (0 : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p)) = 0 := by
  match d with
  | 0 => exact multiLinearFormRank_zero _
  | 1 => rw [multiLinearFormRank_one,
      show oneLinearToLinearForm (0 : MultilinearMap _ _ _) = 0 from rfl, linearFormRank_zero]
  | d' + 2 => rw [multiLinearFormRank_two_le (by omega), show TensorRank.ofMultilinearMap
      (0 : MultilinearMap (RingHom.id (ZMod p))
        (fun _ : Fin (d' + 2) ↦ Fin n → ZMod p) (ZMod p)) = 0 by
        ext; simp [TensorRank.ofMultilinearMap_apply], PaperLib.Function.partitionRank_zero]

private lemma multiLinearFormRank_add_le {p n d : ℕ} [Fact p.Prime]
    (m₁ m₂ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p)) :
    multiLinearFormRank (m₁ + m₂) ≤ multiLinearFormRank m₁ + multiLinearFormRank m₂ := by
  match d with
  | 0 => simp [multiLinearFormRank_zero]
  | 1 =>
    classical
    simp only [multiLinearFormRank_one, linearFormRank_def]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra h; push Not at h
    have h1 : m₁ (fun _ ↦ Pi.single i 1) = 0 := h.1
    have h2 : m₂ (fun _ ↦ Pi.single i 1) = 0 := h.2
    exact hi (by change m₁ _ + m₂ _ = 0; rw [h1, h2, add_zero])
  | d' + 2 =>
    rw [multiLinearFormRank_two_le (d := d' + 2) (by omega),
      multiLinearFormRank_two_le (d := d' + 2) (by omega),
      multiLinearFormRank_two_le (d := d' + 2) (by omega),
      show TensorRank.ofMultilinearMap (m₁ + m₂) =
        TensorRank.ofMultilinearMap m₁ + TensorRank.ofMultilinearMap m₂ by
        ext; simp [TensorRank.ofMultilinearMap_apply]]
    exact PaperLib.Function.partitionRank_add_le _ _

private lemma multiLinearFormRank_smul_le {p n d : ℕ} [Fact p.Prime] (c : ZMod p)
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p)) :
    multiLinearFormRank (c • m) ≤ multiLinearFormRank m := by
  match d with
  | 0 => simp [multiLinearFormRank_zero]
  | 1 =>
    classical
    simp only [multiLinearFormRank_one, linearFormRank_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro h
    have h' : m (fun _ ↦ Pi.single i 1) = 0 := h
    exact hi (by change c * m _ = 0; rw [h', mul_zero])
  | d' + 2 =>
    rw [multiLinearFormRank_two_le (d := d' + 2) (by omega),
      multiLinearFormRank_two_le (d := d' + 2) (by omega),
      show TensorRank.ofMultilinearMap (c • m) = c • TensorRank.ofMultilinearMap m by
        ext; simp [TensorRank.ofMultilinearMap_apply]]
    exact TensorRank.partitionRank_smul_le (by omega) c _

private lemma multiLinearFormRank_sub_le {p n d : ℕ} [Fact p.Prime]
    (m₁ m₂ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p)) :
    multiLinearFormRank (m₁ - m₂) ≤ multiLinearFormRank m₁ + multiLinearFormRank m₂ := by
  rw [sub_eq_add_neg, show -m₂ = (-1 : ZMod p) • m₂ by ext; simp]
  exact (multiLinearFormRank_add_le _ _).trans
    (Nat.add_le_add_left (multiLinearFormRank_smul_le _ _) _)

private lemma exists_linIndep_fin_index {K : Type*} [Field K] {ι : Type*} [Finite ι]
    {V : Type*} [AddCommGroup V] [Module K V] (v : ι → V) :
    ∃ g : Fin (Module.finrank K (Submodule.span K (Set.range v))) → ι,
      Function.Injective g ∧ LinearIndependent K (v ∘ g) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨_, g0, hg0_inj, hg0_span, hg0_li⟩ := exists_linearIndependent' K v
  let _ : Fintype _ := Fintype.ofInjective g0 hg0_inj
  let e := (Fintype.equivFinOfCardEq (by rw [← finrank_span_eq_card hg0_li, hg0_span])).symm
  exact ⟨g0 ∘ e, hg0_inj.comp e.injective, hg0_li.comp e e.injective⟩

private lemma exists_submatrix_isUnit {K : Type*} [Field K] {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n K) : ∃ (f : Fin A.rank → m) (g : Fin A.rank → n),
      Function.Injective f ∧ Function.Injective g ∧ IsUnit ((A.submatrix f g)ᵀ) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  obtain ⟨g0, hg0_inj, hg0_li⟩ := exists_linIndep_fin_index (K := K) A.col
  let eg := finCongr (Matrix.rank_eq_finrank_span_cols A)
  let A1 : Matrix m (Fin A.rank) K := A.submatrix id (g0 ∘ eg)
  have hA1_rk : A1.rank = A.rank := by
    rw [← Matrix.rank_transpose]
    simpa using (show LinearIndependent K A1ᵀ.row by simpa [Matrix.row_transpose] using
      ((show A1.col = (A.col ∘ g0) ∘ eg from rfl) ▸ hg0_li.comp eg eg.injective)).rank_matrix
  obtain ⟨f0, hf0_inj, hf0_li⟩ := exists_linIndep_fin_index (K := K) A1.row
  let ef := finCongr (hA1_rk.symm.trans (Matrix.rank_eq_finrank_span_row A1))
  refine ⟨f0 ∘ ef, g0 ∘ eg, hf0_inj.comp ef.injective, hg0_inj.comp eg.injective,
    (Matrix.mulVec_injective_iff_isUnit (A := (A.submatrix (f0 ∘ ef) (g0 ∘ eg))ᵀ)).mp
      fun _ _ hvw ↦ by
        simp_rw [Matrix.mulVec_transpose] at hvw
        exact Matrix.vecMul_injective_iff.mpr ((show (A.submatrix (f0 ∘ ef) (g0 ∘ eg)).row =
          (A1.row ∘ f0) ∘ ef from rfl) ▸ hf0_li.comp ef ef.injective) hvw⟩

/-- Key averaging inequality for $d = 2$ (Proposition
`\label{Multi-alphabet projections with high rank}`): for a bilinear form $b$ over $\mathbb{F}_p$
of matrix rank $r = \mathrm{rk}(b)$,
$\mathbb{E}_{u \in \mathbb{F}_p^{n_1}} p^{-\mathrm{rk}_1(b(u, \cdot))} \le (2/p)^r$. -/
theorem avg_inv_pow_linearFormRank_le {p n₁ n₂ : ℕ} [Fact p.Prime]
    (b : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin n₂ → ZMod p) →ₗ[ZMod p] ZMod p) :
    ((p : ℝ) ^ n₁)⁻¹ * ∑ u : Fin n₁ → ZMod p, ((p : ℝ) ^ linearFormRank (b u))⁻¹ ≤
      (2 / (p : ℝ)) ^ bilinRank b := by
  classical
  let r : ℕ := (bilinMatrix b).rank
  obtain ⟨f, g, _, hg_inj, hM_unit⟩ := exists_submatrix_isUnit (bilinMatrix b)
  let M : Matrix (Fin r) (Fin r) (ZMod p) := (bilinMatrix b).submatrix f g
  let φ : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
    { toFun := fun u s ↦ b u (Pi.single (g s) 1)
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  let sec : (Fin r → ZMod p) →ₗ[ZMod p] (Fin n₁ → ZMod p) :=
    { toFun := fun v ↦ ∑ t : Fin r, (Mᵀ⁻¹.mulVec v t) • Pi.single (f t) 1
      map_add' := fun _ _ ↦ by
        simp_rw [Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _ }
  have hφ_sec (v : Fin r → ZMod p) : φ (sec v) = v := by
    ext s; simp only [φ, sec, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← bilinMatrix_apply]
    have h := congrFun (congrArg (·.mulVec v)
      (Matrix.mul_nonsing_inv Mᵀ (Mᵀ.isUnit_iff_isUnit_det.mp hM_unit))) s
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans h
    change Mᵀ⁻¹.mulVec v t * M t s = Mᵀ s t * Mᵀ⁻¹.mulVec v t
    rw [Matrix.transpose_apply, mul_comm]
  let e : (LinearMap.ker φ × (Fin r → ZMod p)) ≃ (Fin n₁ → ZMod p) :=
    { toFun := fun p ↦ p.1.1 + sec p.2
      invFun := fun u ↦ (⟨u - sec (φ u),
        by rw [LinearMap.mem_ker, map_sub, hφ_sec, sub_self]⟩, φ u)
      left_inv := fun ⟨⟨w, hw⟩, _⟩ ↦ by ext <;> simp [LinearMap.mem_ker.mp hw, hφ_sec]
      right_inv := fun _ ↦ by simp }
  have hker_card : (Fintype.card (LinearMap.ker φ) : ℝ) * (p : ℝ) ^ r = (p : ℝ) ^ n₁ := by
    have h :=
      (Fintype.card_prod (LinearMap.ker φ) (Fin r → ZMod p)).symm.trans (Fintype.card_congr e)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h; exact_mod_cast h
  have hrk_ge (u : Fin n₁ → ZMod p) :
      (Finset.univ.filter (fun s : Fin r ↦ φ u s ≠ 0)).card ≤ linearFormRank (b u) := by
    rw [linearFormRank_def, ← Finset.card_image_of_injective _ hg_inj]
    exact Finset.card_le_card fun j hj ↦ let ⟨s, hs, h⟩ := Finset.mem_image.mp hj
      h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsum_le : ∑ u : Fin n₁ → ZMod p, ((p : ℝ) ^ linearFormRank (b u))⁻¹ ≤
      (Fintype.card (LinearMap.ker φ) : ℝ) * ∑ v : Fin r → ZMod p,
        ((p : ℝ) ^ (Finset.univ.filter (fun s : Fin r ↦ v s ≠ 0)).card)⁻¹ := by
    rw [← e.sum_comp, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ (Finset.sum_le_sum fun w _ ↦ inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by
        simpa [e, LinearMap.mem_ker.mp w.2, hφ_sec] using hrk_ge (e (w, v))))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_v : ∑ v : Fin r → ZMod p,
      ((p : ℝ) ^ (Finset.univ.filter (fun s : Fin r ↦ v s ≠ 0)).card)⁻¹ =
      (1 + ((p - 1 : ℕ) : ℝ) * (p : ℝ)⁻¹) ^ r := by
    have hterm (v : Fin r → ZMod p) :
        ((p : ℝ) ^ (Finset.univ.filter (fun s ↦ v s ≠ 0)).card)⁻¹ =
        ∏ s : Fin r, if v s = 0 then (1 : ℝ) else (p : ℝ)⁻¹ := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← inv_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum fun (_ : Fin r) (x : ZMod p) ↦ if x = 0 then (1 : ℝ) else (p : ℝ)⁻¹,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have hratio : ((p : ℝ) ^ n₁)⁻¹ * (Fintype.card (LinearMap.ker φ) : ℝ) = ((p : ℝ) ^ r)⁻¹ := by
    rw [← hker_card, mul_inv, mul_comm ((Fintype.card (LinearMap.ker φ) : ℝ)⁻¹), mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  rw [bilinRank_def]; change _ ≤ (2 / (p : ℝ)) ^ r
  refine ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by
    rw [← mul_assoc, hratio, hsum_v, div_pow, div_eq_inv_mul])).trans
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hp_pos.le) r)
  have : ((p - 1 : ℕ) : ℝ) * (p : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hp_pos]; exact_mod_cast Nat.sub_le p 1
  linarith

private lemma contractMultilinear_ofMultilinearMap {p n d' : ℕ}
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin (d' + 3) ↦ Fin n → ZMod p) (ZMod p))
    (v : Fin n → ZMod p) :
    TensorRank.contractFirst (TensorRank.ofMultilinearMap m) v =
      TensorRank.ofMultilinearMap (contractMultilinear (by omega : 1 ≤ d' + 3) m v) := by
  classical
  ext y; rw [TensorRank.contractFirst_apply, TensorRank.ofMultilinearMap_apply,
    contractMultilinear_apply]
  let base : Fin (d' + 3) → Fin n → ZMod p := Fin.cons 0 (fun i ↦ Pi.single (y i) 1)
  have hcons (w : Fin n → ZMod p) : (fun r : Fin (d' + 3) ↦ if hr : r.1 = 0 then w
      else Pi.single (y ⟨r.1 - 1, by omega⟩) (1 : ZMod p)) = Function.update base 0 w :=
    funext fun r ↦ Fin.cases (by simp [base]) (by simp [base]) r
  simp_rw [TensorRank.ofMultilinearMap_apply]
  rw [hcons v, show Function.update base 0 v =
      Function.update base 0 (∑ x₀ : Fin n, v x₀ • Pi.single x₀ 1) by
      congr 1; ext j; simp [Pi.single_apply], ← MultilinearMap.toLinearMap_apply]
  simp only [map_sum, map_smul, smul_eq_mul, MultilinearMap.toLinearMap_apply]
  refine Finset.sum_congr rfl fun x₀ _ ↦ congrArg (v x₀ * m ·) ?_
  ext r j; refine Fin.cases ?_ ?_ r <;> simp [base]

private lemma projection_slice_density {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n d k l C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0)
    (m : Fin k → MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p))
    (a : Fin k → ZMod p) (j₀ : Fin k) (ha : a j₀ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hX : ε ≤ ((Finset.univ.filter (fun x : Fin n → Sig ↦
      multiLinearFormRank (projMultilinearFirst (by omega : 1 ≤ d) a m
        (fun j i ↦ π j (x i))) ≤ l)).card : ℝ) / (Fintype.card (Fin n → Sig) : ℝ)) :
    let M : ℕ :=
      Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2)
    ∃ Y : Finset (Fin n → ZMod p),
      ε ^ ((p - 1) * M) ≤ (Y.card : ℝ) / ((p : ℝ) ^ n) ∧
        ∀ v ∈ Y, multiLinearFormRank (contractMultilinear (by omega : 1 ≤ d) (m j₀) v) ≤
          2 * (p - 1) * M * l := by
  classical
  let M := Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2)
  let c : ℝ := (C₀ : ℝ)⁻¹; have hc : 0 < c := by positivity
  have hM : 2 * (k : ℝ) * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2) ≤ M :=
    (le_of_eq (by simp only [c]; field_simp)).trans (Nat.le_ceil _)
  let ψ : Sig → Fin k → ZMod p := fun u j ↦ π j u
  let D : PMF (Fin k → ZMod p) := (pmfUniform Sig).map ψ
  have hD : ∀ (W : AffineSubspace (ZMod p) (Fin k → ZMod p)) [DecidablePred (· ∈ W)], W ≠ ⊤ →
      pmfDensity D (Finset.univ.filter (fun y ↦ y ∈ W)) ≤ 1 - c :=
    fun W _ hW ↦ affine_avoidance_of_pi_nonspan hC₀ hcard π hπ W hW
  let P (z : Fin n → Fin k → ZMod p) :=
    projMultilinearFirst (by omega : 1 ≤ d) a m (fun j i ↦ z i j)
  let X :=
    Finset.univ.filter (fun x : Fin n → Sig ↦ multiLinearFormRank (P fun i j ↦ π j (x i)) ≤ l)
  let A : Finset (Fin n → Fin k → ZMod p) := X.image (fun x i j ↦ π j (x i))
  have hA_den : ε ≤ pmfDensity (pmfPow n D) A := by
    refine hX.trans ?_; rw [pmfDensity_def]
    have hD_sum (w : Fin k → ZMod p) : (D w).toReal =
        ∑ u : Sig, if w = ψ u then (Fintype.card Sig : ℝ)⁻¹ else 0 := by
      rw [show D w = ∑ u : Sig, if w = ψ u then (Fintype.card Sig : ENNReal)⁻¹ else 0 by
        simp [D, PMF.map_apply, tsum_fintype, pmfUniform_apply]]
      rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> simp
    have hpow_sum (y : Fin n → Fin k → ZMod p) : (pmfPow n D y).toReal =
        ∑ x : Fin n → Sig, if y = (fun i ↦ ψ (x i)) then
          (Fintype.card (Fin n → Sig) : ℝ)⁻¹ else 0 := by
      rw [pmfPow_toReal]; simp_rw [hD_sum, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hxy : y = (fun i ↦ ψ (x i))
      · subst hxy; simp [Fintype.card_fin, ← inv_pow]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp_rw [hpow_sum]; rw [Finset.sum_comm, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    rw [Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image.mpr ⟨x, hx, rfl⟩) h]
  let mSteps := (p - 1) * M; let B := iterSumset mSteps A
  have hB_den := dense_sumset_of_pmfPow_pi hp hk hc hM D hD A hε.le hA_den
  let split : (Fin n → Fin k → ZMod p) ≃
      (Fin n → ZMod p) × (Fin n → {j : Fin k // j ≠ j₀} → ZMod p) :=
    { toFun := fun y ↦ (fun i ↦ y i j₀, fun i j ↦ y i j.1)
      invFun := fun p i j ↦ if hj : j = j₀ then p.1 i else p.2 i ⟨j, hj⟩
      left_inv := fun y ↦ by ext i j; by_cases h : j = j₀ <;> simp [h]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext; simp) (by ext i ⟨_, hj⟩; simp [hj]) }
  let slice := fun q ↦ Finset.univ.filter (fun u ↦ split.symm (u, q) ∈ B)
  obtain ⟨q₀, _, hq₀_max⟩ := Finset.univ.exists_max_image (fun q ↦ (slice q).card)
    Finset.univ_nonempty
  have hY0_den : ε ^ mSteps ≤ ((slice q₀).card : ℝ) / (p : ℝ) ^ n := by
    refine hB_den.trans ?_; rw [pmfDensity_uniform]
    have hB_le : B.card ≤
        Fintype.card (Fin n → {j : Fin k // j ≠ j₀} → ZMod p) * (slice q₀).card := by
      have hB_card : B.card = (Finset.univ.filter (fun z ↦ z ∈ B)).card :=
        congrArg Finset.card (by ext z; simp)
      rw [hB_card]
      simp only [slice, Finset.card_filter, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      rw [← split.symm.sum_comp, Fintype.sum_prod_type_right]
      exact Finset.sum_le_sum fun q _ ↦ by
        simpa only [slice, Finset.card_filter] using hq₀_max q (Finset.mem_univ q)
    have hcard : Fintype.card (Fin n → Fin k → ZMod p) =
        p ^ n * Fintype.card (Fin n → {j : Fin k // j ≠ j₀} → ZMod p) := by
      rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        ZMod.card]
    rw [hcard]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hB_le) (by positivity)).trans_eq ?_
    push_cast; rw [mul_comm ((p : ℝ) ^ n),
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  obtain ⟨u₀, hu₀⟩ : (slice q₀).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦
    (pow_pos hε mSteps).not_ge (by simpa [h0] using hY0_den))
  have hP_zero : P 0 = 0 := by
    ext y; simp [P, projMultilinearFirst_def, contractMultilinear_apply_linearMap,
      show (fun _ : Fin n ↦ (0 : ZMod p)) = 0 from rfl]
  have hP_add (z₁ z₂ : Fin n → Fin k → ZMod p) : P (z₁ + z₂) = P z₁ + P z₂ := by
    ext y
    simp only [P, projMultilinearFirst_def, add_apply, sum_apply, smul_apply, smul_eq_mul,
      contractMultilinear_apply_linearMap]
    simp_rw [show ∀ j, (fun i ↦ (z₁ + z₂) i j) = (fun i ↦ z₁ i j) + (fun i ↦ z₂ i j) from
      fun _ ↦ rfl, map_add, mul_add, Finset.sum_add_distrib]
  have hiter_rk (r : ℕ) : ∀ z ∈ iterSumset r A, multiLinearFormRank (P z) ≤ r * l := by
    induction r with
    | zero =>
      intro z hz; rw [iterSumset_zero, Finset.mem_singleton] at hz
      rw [hz, hP_zero, multiLinearFormRank_zero_form]; exact Nat.zero_le _
    | succ r ih =>
      intro z hz; rw [iterSumset_succ] at hz
      rcases Finset.mem_add.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
      have h1 : multiLinearFormRank (P fun i j ↦ π j (x i)) ≤ l := (Finset.mem_filter.mp hx).2
      have h2 := ih z₂ hz₂
      rw [hP_add]; exact (multiLinearFormRank_add_le _ _).trans (by rw [Nat.succ_mul]; omega)
  refine ⟨(slice q₀).image (· - u₀), ?_, fun v hv ↦ ?_⟩
  · rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)]
  · rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have hsub : P (split.symm (u, q₀)) - P (split.symm (u₀, q₀)) =
        a j₀ • contractMultilinear (by omega : 1 ≤ d) (m j₀) (u - u₀) := by
      ext y
      simp only [P, projMultilinearFirst_def, sub_apply, smul_apply, sum_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, contractMultilinear_apply_linearMap]
      refine (Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) fun j _ hj ↦ ?_).trans ?_
      · rw [show (fun i ↦ split.symm (u, q₀) i j) = (fun i ↦ split.symm (u₀, q₀) i j) by
          ext i; simp [split, hj], sub_self]
      · rw [show (fun i ↦ split.symm (u, q₀) i j₀) = u by ext i; simp [split],
          show (fun i ↦ split.symm (u₀, q₀) i j₀) = u₀ by ext i; simp [split], map_sub, mul_sub]
    rw [show contractMultilinear (by omega : 1 ≤ d) (m j₀) (u - u₀) =
        (a j₀)⁻¹ • (P (split.symm (u, q₀)) - P (split.symm (u₀, q₀))) by
      rw [hsub, smul_smul, inv_mul_cancel₀ ha, one_smul]]
    exact (multiLinearFormRank_smul_le _ _).trans ((multiLinearFormRank_sub_le _ _).trans
      ((Nat.add_le_add (hiter_rk mSteps _ (Finset.mem_filter.mp hu).2)
        (hiter_rk mSteps _ (Finset.mem_filter.mp hu₀).2)).trans_eq
        (by dsimp only [mSteps, M]; ring)))

private lemma avg_ge_of_slice_density {p n : ℕ} [Fact p.Prime] {Y : Finset (Fin n → ZMod p)}
    {B : ℝ} (hB : 0 ≤ B) {f : (Fin n → ZMod p) → ℝ} (hf_nn : ∀ v, 0 ≤ f v)
    (hf_ge : ∀ v ∈ Y, B ≤ f v) {lpow : ℝ} (hl : lpow ≤ (Y.card : ℝ) / (p : ℝ) ^ n) :
    lpow * B ≤ ((p : ℝ) ^ n)⁻¹ * ∑ v : Fin n → ZMod p, f v := by
  have h1 : ((Y.card : ℝ) / (p : ℝ) ^ n) * B = ((p : ℝ) ^ n)⁻¹ * ∑ _ ∈ Y, B := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
  exact (mul_le_mul_of_nonneg_right hl hB).trans (h1 ▸ mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum hf_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ hf_nn _)) (by positivity))

/-- Proposition (`Multi-alphabet projections with high rank`, $d = 2$ case, arbitrary `j₀`). -/
theorem multiAlphabet_projection_rank_bound_two_at {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n k l C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0)
    (m : Fin k → MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin 2 ↦ Fin n → ZMod p) (ZMod p))
    (a : Fin k → ZMod p) (j₀ : Fin k) (ha : a j₀ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hX : ε ≤ ((Finset.univ.filter (fun x : Fin n → Sig ↦
      linearFormRank (oneLinearToLinearForm (projMultilinearFirst (by omega : 1 ≤ 2) a m
        (fun j i ↦ π j (x i)))) ≤ l)).card : ℝ) / (Fintype.card (Fin n → Sig) : ℝ)) :
    let M : ℕ :=
      Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2)
    (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (m j₀)) : ℝ) ≤
      2 * (p - 1 : ℝ) * Real.logb ((p : ℝ) / 2) p * (M : ℝ) * (l : ℝ) +
        (p - 1 : ℝ) * (M : ℝ) * Real.logb ((p : ℝ) / 2) ε⁻¹ := by
  classical
  dsimp only
  obtain ⟨Y, hY_den, hY_rk⟩ := projection_slice_density hp hC₀ (by omega : 2 ≤ 2) hk hcard π hπ m
    a j₀ ha hε (by simpa only [multiLinearFormRank_one] using hX)
  let b := bilinOfMultilinearTwo (m j₀)
  have hb_eq (v : Fin n → ZMod p) :
      b v = oneLinearToLinearForm (contractMultilinear (by omega : 1 ≤ 2) (m j₀) v) :=
    LinearMap.ext fun w ↦ by change m j₀ ![v, w] = m j₀ _; congr 1; ext i; fin_cases i <;> rfl
  have hpr_eq :
      PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (m j₀)) = bilinRank b := by
    rw [TensorRank.partitionRank_two_eq_matrix_rank_pi, bilinRank_def]; congr 1; ext i j
    simp only [Matrix.of_apply, TensorRank.ofMultilinearMap_apply, bilinMatrix_apply, b,
      bilinOfMultilinearTwo_def]
    congr 1; ext r; fin_cases r <;> rfl
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2_gt1 : (1 : ℝ) < (p : ℝ) / 2 := by linarith [show (3 : ℝ) ≤ p by exact_mod_cast hp]
  have hinv := inv_anti₀ (by positivity) ((avg_ge_of_slice_density (by positivity)
    (fun _ ↦ by positivity) (fun v hv ↦ inv_anti₀ (by positivity) (pow_le_pow_right₀ hp_gt1.le
      (by have hle := hY_rk v hv; rwa [multiLinearFormRank_one, ← hb_eq v] at hle))) hY_den).trans
    (avg_inv_pow_linearFormRank_le b))
  rw [mul_inv, inv_inv, ← inv_pow (2 / (p : ℝ)), inv_div, ← inv_pow ε] at hinv
  have hlog := Real.logb_le_logb_of_le hp2_gt1 (by positivity) hinv
  rw [Real.logb_pow, Real.logb_mul (pow_ne_zero _ (inv_ne_zero hε.ne'))
    (pow_ne_zero _ hp_pos.ne'), Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hp2_gt1,
    mul_one, ← hpr_eq] at hlog
  exact hlog.trans_eq (by push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring)

/-- Proposition (`Multi-alphabet projections with high rank`, $d \ge 3$ case, arbitrary `j₀`). -/
theorem multiAlphabet_projection_rank_bound_three_le_at {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n d k l C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0)
    (m : Fin k → MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p))
    (a : Fin k → ZMod p) (j₀ : Fin k) (ha : a j₀ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hX : ε ≤ ((Finset.univ.filter (fun x : Fin n → Sig ↦
      PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap
        (projMultilinearFirst (by omega : 1 ≤ d) a m (fun j i ↦ π j (x i)))) ≤ l)).card :
          ℝ) / (Fintype.card (Fin n → Sig) : ℝ)) :
    let M : ℕ :=
      Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2)
    (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (m j₀)) : ℝ) ≤
      TensorRank.janzerMilicevicBound (by omega : 2 ≤ d) (ZMod p)
        (2 * (p - 1 : ℝ) * (M : ℝ) * (l : ℝ) +
          (p - 1 : ℝ) * (M : ℝ) * Real.logb (p : ℝ) ε⁻¹) := by
  classical
  dsimp only
  set M := Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2)
  obtain ⟨Y, hY_den, hY_rk⟩ := projection_slice_density hp hC₀ (by omega : 2 ≤ d) hk hcard π hπ m
    a j₀ ha hε (by simpa only [multiLinearFormRank_two_le (by omega : 2 ≤ d - 1)] using hX)
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd; let T := TensorRank.ofMultilinearMap (m j₀)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hbias_ge : ε ^ ((p - 1) * M) * ((p : ℝ) ^ (2 * (p - 1) * M * l))⁻¹ ≤
      TensorRank.piTensorBias T := by
    rw [TensorRank.piTensorBias_eq_avg_contractFirst T, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Nat.cast_pow]
    refine avg_ge_of_slice_density (by positivity) (fun _ ↦ TensorRank.piTensorBias_nonneg _)
      (fun v hv ↦ (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp_gt1.le (by
        simpa only [multiLinearFormRank_two_le (by omega : 2 ≤ d' + 3 - 1),
          ← contractMultilinear_ofMultilinearMap (m j₀) v] using hY_rk v hv))).trans (by
        simpa only [ZMod.card] using TensorRank.piTensorBias_ge_inv_pow_partitionRank
          (d := d' + 2) (by omega) (TensorRank.contractFirst T v))) hY_den
  rw [TensorRank.piTensorBias_eq_rpow_neg_piAnalyticRank (by omega : 2 ≤ d' + 3) T, ZMod.card]
    at hbias_ge
  have hinv := inv_anti₀ (by positivity) hbias_ge
  rw [mul_inv, inv_inv, ← inv_pow ε, ← Real.rpow_neg hp_pos.le, neg_neg] at hinv
  have hlog := Real.logb_le_logb_of_le hp_gt1 (by positivity) hinv
  rw [Real.logb_rpow hp_pos hp_gt1.ne', Real.logb_mul (pow_ne_zero _ (inv_ne_zero hε.ne'))
    (pow_ne_zero _ hp_pos.ne'), Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hp_gt1,
    mul_one] at hlog
  exact (TensorRank.partitionRank_le_janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p) T).trans
    (TensorRank.janzerMilicevicBound_mono (by omega : 2 ≤ d' + 3) (ZMod p)
      (hlog.trans_eq (by push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring)))

/-- Unified Proposition (`Multi-alphabet projections with high rank`, `j₀ = 0`). -/
theorem multiAlphabet_projection_rank_bound {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n d k l C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0)
    (m : Fin k → MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p))
    (a : Fin k → ZMod p) (ha : a ⟨0, hk⟩ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hX : ε ≤ ((Finset.univ.filter (fun x : Fin n → Sig ↦
      multiLinearFormRank (projMultilinearFirst (by omega : 1 ≤ d) a m
        (fun j i ↦ π j (x i))) ≤ l)).card : ℝ) / (Fintype.card (Fin n → Sig) : ℝ)) :
    let M : ℕ :=
      Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2)
    (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (m ⟨0, hk⟩)) : ℝ) ≤
      if d = 2 then
        2 * (p - 1 : ℝ) * Real.logb ((p : ℝ) / 2) p * (M : ℝ) * (l : ℝ) +
          (p - 1 : ℝ) * (M : ℝ) * Real.logb ((p : ℝ) / 2) ε⁻¹
      else
        TensorRank.janzerMilicevicBound hd (ZMod p)
          (2 * (p - 1 : ℝ) * (M : ℝ) * (l : ℝ) +
            (p - 1 : ℝ) * (M : ℝ) * Real.logb (p : ℝ) ε⁻¹) := by
  split_ifs with hd2
  · subst hd2; exact multiAlphabet_projection_rank_bound_two_at hp hC₀ hk hcard π hπ m a ⟨0, hk⟩
      ha hε (by simpa only [multiLinearFormRank_one] using hX)
  · exact multiAlphabet_projection_rank_bound_three_le_at hp hC₀ (by omega) hk hcard π hπ m a
      ⟨0, hk⟩ ha hε (by simpa only [multiLinearFormRank_two_le (by omega : 2 ≤ d - 1)] using hX)

end MultiAlphabetProjections

/-! ### Inductive multi-alphabet multilinear equidistribution -/

section MultiAlphabetMultilinear

/-- Integer mixing parameter $M = \lceil 2 k C_0 p^2 \log p / \pi^2 \rceil$. -/
noncomputable def multiAlphabetMixingSteps (p k C₀ : ℕ) : ℕ :=
  Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2)

lemma multiAlphabetMixingSteps_def (p k C₀ : ℕ) :
    multiAlphabetMixingSteps p k C₀ =
      Nat.ceil (2 * (k : ℝ) * (C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log p / Real.pi ^ 2) := by rfl

/-- Quantitative rank threshold $B_{d, p, k, C_0}(\varepsilon)$ for Proposition
`\label{Equidistribution of multi-alphabet multilinear forms}` ($\log_{p/2}$ at $d = 2$ and
`TensorRank.janzerMilicevicBound` for $d \ge 3$). -/
noncomputable def multiAlphabetBound : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | 1, p, _, C₀, ε => max 0 ((C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log ε⁻¹ / Real.pi ^ 2)
  | 2, p, k, C₀, ε =>
      max 0 (2 * (p - 1 : ℝ) * Real.logb ((p : ℝ) / 2) p *
        (multiAlphabetMixingSteps p k C₀ : ℝ) * multiAlphabetBound 1 p k C₀ (ε / 2) +
        (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) *
        Real.logb ((p : ℝ) / 2) (ε / 2)⁻¹)
  | d' + 3, p, k, C₀, ε =>
      if hp : p.Prime then
        let _ : Fact p.Prime := ⟨hp⟩
        TensorRank.janzerMilicevicBound (d := d' + 3) (by omega) (ZMod p)
          (2 * (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) *
            multiAlphabetBound (d' + 2) p k C₀ (ε / 2) +
            (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) * Real.logb (p : ℝ) (ε / 2)⁻¹)
      else 0

@[simp] lemma multiAlphabetBound_zero (p k C₀ : ℕ) (ε : ℝ) :
    multiAlphabetBound 0 p k C₀ ε = 0 := by unfold multiAlphabetBound; rfl

lemma multiAlphabetBound_one (p k C₀ : ℕ) (ε : ℝ) :
    multiAlphabetBound 1 p k C₀ ε =
      max 0 ((C₀ : ℝ) * (p : ℝ) ^ 2 * Real.log ε⁻¹ / Real.pi ^ 2) := by
  unfold multiAlphabetBound; rfl

lemma multiAlphabetBound_two (p k C₀ : ℕ) (ε : ℝ) :
    multiAlphabetBound 2 p k C₀ ε =
      max 0 (2 * (p - 1 : ℝ) * Real.logb ((p : ℝ) / 2) p *
        (multiAlphabetMixingSteps p k C₀ : ℝ) * multiAlphabetBound 1 p k C₀ (ε / 2) +
        (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) *
        Real.logb ((p : ℝ) / 2) (ε / 2)⁻¹) := by
  unfold multiAlphabetBound; rfl

lemma multiAlphabetBound_add_three (d' p k C₀ : ℕ) [hp : Fact p.Prime] (ε : ℝ) :
    multiAlphabetBound (d' + 3) p k C₀ ε =
      TensorRank.janzerMilicevicBound (d := d' + 3) (by omega) (ZMod p)
        (2 * (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) *
          multiAlphabetBound (d' + 2) p k C₀ (ε / 2) +
          (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) * Real.logb (p : ℝ) (ε / 2)⁻¹) := by
  conv_lhs => unfold multiAlphabetBound
  split_ifs with h
  · rfl
  · exact absurd hp.out h

lemma multiAlphabetBound_nonneg (d p k C₀ : ℕ) (ε : ℝ) : 0 ≤ multiAlphabetBound d p k C₀ ε := by
  match d with
  | 0 => simp
  | 1 => rw [multiAlphabetBound_one]; exact le_max_left _ _
  | 2 => rw [multiAlphabetBound_two]; exact le_max_left _ _
  | d' + 3 =>
    unfold multiAlphabetBound; split_ifs with hp
    · let _ : Fact p.Prime := ⟨hp⟩; exact TensorRank.janzerMilicevicBound_nonneg (by omega) _ _
    · rfl

private lemma nonspan_erase_of_all {Sig : Type*} {p k : ℕ} [Fact p.Prime]
    (π : Fin k → Sig → ZMod p) (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0) (j₀ : Fin k) :
    ¬ ∃ (c₀ : ZMod p) (β : Fin k → ZMod p),
      ∀ u : Sig, π j₀ u = c₀ + ∑ j ∈ Finset.univ.erase j₀, β j * π j u := by
  rintro ⟨c₀, β, hβ⟩; let β' : Fin k → ZMod p := fun j ↦ if j = j₀ then 1 else -β j
  have h0 := (hπ β' c₀ fun u ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hβ u]
    simp only [β', ite_true, one_mul, add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj], add_zero]).1 j₀
  simp [β'] at h0

private def finConsEquiv {m : ℕ} (α : Type*) : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun r ↦ f r.succ)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)

/-- Proposition (`Equidistribution of multi-alphabet multilinear forms`): for prime $p \ge 3$,
$C_0, d, k \ge 1$, nonempty $|\Sigma| \le C_0$, linearly independent $\pi_1, \dots, \pi_k$ not
spanning a nonzero constant, and `multiAlphabetBound d p k C₀ ε < multiLinearFormRank (m ι₀)`
with `a ι₀ ≠ 0`, $|\mathrm{bias}_t(\sum_\iota a_\iota m_\iota(\pi_{\iota_1}^n(x_1), \dots))|
\le \varepsilon$. -/
theorem norm_biasUniform_multiAlphabet_le {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n d k C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0) :
    ∀ {ε : ℝ}, 0 < ε →
      ∀ (m : (Fin d → Fin k) →
        MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p))
        (a : (Fin d → Fin k) → ZMod p) (ι₀ : Fin d → Fin k), a ι₀ ≠ 0 →
        multiAlphabetBound d p k C₀ ε < (multiLinearFormRank (m ι₀) : ℝ) →
        ∀ {t : ZMod p}, t ≠ 0 →
          ‖biasUniform t (fun x : Fin d → Fin n → Sig ↦
            ∑ ι : Fin d → Fin k, a ι * m ι (fun r i ↦ π (ι r) (x r i)))‖ ≤ ε := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro ε hε m a ι₀ ha hrk t ht
    by_cases hε1 : 1 ≤ ε
    · exact (norm_biasUniform_le_one t _).trans hε1
    cases d with
    | zero =>
      let l : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
        fun j ↦ oneLinearToLinearForm (m (fun _ ↦ j))
      let a' : Fin k → ZMod p := fun j ↦ a (fun _ ↦ j)
      have hj₀ : (fun _ : Fin 1 ↦ ι₀ 0) = ι₀ := funext fun r ↦ by fin_cases r; rfl
      rw [show biasUniform t (fun x : Fin 1 → Fin n → Sig ↦
          ∑ ι : Fin 1 → Fin k, a ι * m ι (fun r i ↦ π (ι r) (x r i))) =
          biasUniform t (fun y : Fin n → Sig ↦ ∑ j : Fin k, a' j * l j (fun i ↦ π j (y i))) by
        let e₁ := Equiv.funUnique (Fin 1) (Fin k)
        let e₂ := Equiv.funUnique (Fin 1) (Fin n → Sig)
        rw [biasUniform_def, biasUniform_def, Fintype.card_congr e₂, ← e₂.sum_comp]
        refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ congrArg (charOf p t) ?_)
        rw [← e₁.symm.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show e₁.symm j = fun _ ↦ j from funext fun r ↦ by fin_cases r; rfl,
          show (fun r i ↦ π j (y r i)) = (fun _ i ↦ π j (e₂ y i)) from
            funext fun r ↦ by fin_cases r; rfl]; rfl]
      refine (norm_biasUniform_multiAlphabet_linearForm_le_at hp hC₀ hcard π (ι₀ 0)
        (nonspan_erase_of_all π hπ (ι₀ 0)) l a' (by simpa only [a', hj₀] using ha) ht).trans
        ((Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hε))
      rw [multiAlphabetBound_one] at hrk
      have hmul := (div_le_iff₀ (by positivity : 0 < Real.pi ^ 2)).mp
        (show (C₀ : ℝ) * (p : ℝ) ^ 2 * (-Real.log ε) / Real.pi ^ 2 ≤
            (linearFormRank (l (ι₀ 0)) : ℝ) by
          simpa only [multiLinearFormRank_one, ← congrArg m hj₀, Real.log_inv]
            using (le_max_right 0 _).trans hrk.le)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (C₀ : ℝ) * (p : ℝ) ^ 2)]; linarith
    | succ d' =>
      classical
      have hε2 : 0 < ε / 2 := by positivity
      let ι'₀ : Fin (d' + 1) → Fin k := fun r ↦ ι₀ r.succ
      have hcons_eq : Fin.cons (ι₀ 0) ι'₀ = ι₀ := funext (Fin.cases rfl fun _ ↦ rfl)
      let m₀ := fun j ↦ m (Fin.cons j ι'₀); let a₀ := fun j ↦ a (Fin.cons j ι'₀)
      let mProj (x₀ : Fin n → Sig) (ι' : Fin (d' + 1) → Fin k) :=
        projMultilinearFirst (by omega : 1 ≤ d' + 2) (fun j ↦ a (Fin.cons j ι'))
          (fun j ↦ m (Fin.cons j ι')) (fun j i ↦ π j (x₀ i))
      let L : ℕ := Nat.floor (multiAlphabetBound (d' + 1) p k C₀ (ε / 2))
      let X := Finset.univ.filter (fun x₀ : Fin n → Sig ↦ multiLinearFormRank (mProj x₀ ι'₀) ≤ L)
      have hX_lt : ((X.card : ℝ) / (Fintype.card (Fin n → Sig) : ℝ)) < ε / 2 := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hL_le := Nat.floor_le (multiAlphabetBound_nonneg (d' + 1) p k C₀ (ε / 2))
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
        have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
        have ha₀ : a₀ (ι₀ 0) ≠ 0 := by simpa only [a₀, hcons_eq] using ha
        cases d' with
        | zero =>
          have hb := multiAlphabet_projection_rank_bound_two_at hp hC₀ hk hcard π hπ m₀ a₀
            (ι₀ 0) ha₀ hε2 (by simpa only [X, mProj, a₀, m₀, multiLinearFormRank_one] using hge)
          dsimp only at hb; rw [← multiAlphabetMixingSteps_def,
            show m₀ (ι₀ 0) = m ι₀ by simp only [m₀, hcons_eq],
            ← multiLinearFormRank_two_le (by omega)] at hb
          have hlogp : 0 ≤ Real.logb ((p : ℝ) / 2) p :=
            Real.logb_nonneg (by linarith) (by linarith)
          have hle : 2 * (p - 1 : ℝ) * Real.logb ((p : ℝ) / 2) p *
              (multiAlphabetMixingSteps p k C₀ : ℝ) * (L : ℝ) +
              (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) *
                Real.logb ((p : ℝ) / 2) (ε / 2)⁻¹ ≤ multiAlphabetBound 2 p k C₀ ε := by
            rw [multiAlphabetBound_two]; exact le_trans (by gcongr) (le_max_right 0 _)
          linarith
        | succ d'' =>
          have hb := multiAlphabet_projection_rank_bound_three_le_at hp hC₀
            (by omega : 3 ≤ d'' + 3) hk hcard π hπ m₀ a₀ (ι₀ 0) ha₀ hε2
            (by simpa only [X, mProj, a₀, m₀,
              multiLinearFormRank_two_le (by omega : 2 ≤ d'' + 2)] using hge)
          dsimp only at hb; rw [← multiAlphabetMixingSteps_def,
            show m₀ (ι₀ 0) = m ι₀ by simp only [m₀, hcons_eq],
            ← multiLinearFormRank_two_le (by omega)] at hb
          have hle : TensorRank.janzerMilicevicBound (by omega : 2 ≤ d'' + 3) (ZMod p)
              (2 * (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) * (L : ℝ) +
                (p - 1 : ℝ) * (multiAlphabetMixingSteps p k C₀ : ℝ) *
                  Real.logb (p : ℝ) (ε / 2)⁻¹) ≤
              multiAlphabetBound (d'' + 3) p k C₀ ε := by
            rw [multiAlphabetBound_add_three]
            exact TensorRank.janzerMilicevicBound_mono _ _ (by gcongr)
          linarith
      let avg (x₀ : Fin n → Sig) : ℂ := biasUniform t (fun x' : Fin (d' + 1) → Fin n → Sig ↦
        ∑ ι' : Fin (d' + 1) → Fin k, (1 : ZMod p) * mProj x₀ ι' (fun r i ↦ π (ι' r) (x' r i)))
      have hslice_le (x₀ : Fin n → Sig) (hx₀ : x₀ ∉ X) : ‖avg x₀‖ ≤ ε / 2 := by
        refine ih (by omega) hε2 (mProj x₀) (fun _ ↦ 1) ι'₀ one_ne_zero
          ((Nat.lt_floor_add_one _).trans_le ?_) ht
        exact_mod_cast Nat.succ_le_of_lt
          (lt_of_not_ge fun hle ↦ hx₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → Sig) := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_split : (∑ x₀ : Fin n → Sig, ∑ x' : Fin (d' + 1) → Fin n → Sig,
          charOf p t (∑ ι : Fin (d' + 1 + 1) → Fin k,
            a ι * m ι (fun r i ↦ π (ι r) (finConsEquiv (Fin n → Sig) (x₀, x') r i)))) =
          ∑ x₀ : Fin n → Sig, (Fintype.card (Fin (d' + 1) → Fin n → Sig) : ℂ) * avg x₀ := by
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [show avg x₀ = _ from biasUniform_def t _, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
        refine Finset.sum_congr rfl fun x' _ ↦ congrArg (charOf p t) ?_
        rw [← (finConsEquiv (m := d' + 1) (Fin k)).sum_comp, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun ι' _ ↦ ?_
        simp only [one_mul, mProj, projMultilinearFirst_def, sum_apply, smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (a (Fin.cons j ι') * ·) (congrArg _ ?_)
        ext r i; refine Fin.cases ?_ ?_ r <;> simp [finConsEquiv, contractVec]
      have h1 : ‖∑ x₀ ∈ Finset.univ.filter (· ∈ X), avg x₀‖ ≤ (X.card : ℝ) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦
          norm_biasUniform_le_one t _).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact congrArg Nat.cast (congrArg Finset.card (by ext x₀; simp))))
      have h2 : ‖∑ x₀ ∈ Finset.univ.filter (· ∉ X), avg x₀‖ ≤
          (Fintype.card (Fin n → Sig) : ℝ) * (ε / 2) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x₀ hx₀ ↦
          hslice_le x₀ (Finset.mem_filter.mp hx₀).2).trans (by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hε2.le))
      rw [biasUniform_def, Fintype.card_congr (finConsEquiv (Fin n → Sig)).symm, Fintype.card_prod,
        ← (finConsEquiv (Fin n → Sig)).sum_comp, Fintype.sum_prod_type, hsum_split,
        ← Finset.mul_sum, Nat.cast_mul, mul_inv,
        ← mul_assoc _ (Fintype.card (Fin (d' + 1) → Fin n → Sig) : ℂ) _,
        mul_assoc (Fintype.card (Fin n → Sig) : ℂ)⁻¹,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one, norm_mul, norm_inv,
        Complex.norm_natCast, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X)]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
        (inv_nonneg.mpr hcard_pos.le)).trans ?_
      rw [mul_add, ← div_eq_inv_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
      linarith

/-- `PaperLib.Function.partitionRank` form of Proposition
`\label{Equidistribution of multi-alphabet multilinear forms}` for orders $d \ge 2$. -/
theorem norm_biasUniform_multiAlphabet_le_of_partitionRank {Sig : Type*} [Fintype Sig]
    [Nonempty Sig] {p n d k C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hd : 2 ≤ d)
    (hk : 1 ≤ k) (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0)
    {ε : ℝ} (hε : 0 < ε)
    (m : (Fin d → Fin k) →
      MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p))
    (a : (Fin d → Fin k) → ZMod p) (ι₀ : Fin d → Fin k) (ha : a ι₀ ≠ 0)
    (hrk : multiAlphabetBound d p k C₀ ε <
      (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (m ι₀)) : ℝ))
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasUniform t (fun x : Fin d → Fin n → Sig ↦
      ∑ ι : Fin d → Fin k, a ι * m ι (fun r i ↦ π (ι r) (x r i)))‖ ≤ ε :=
  norm_biasUniform_multiAlphabet_le hp hC₀ (by omega) hk hcard π hπ hε m a ι₀ ha
    (by simpa only [multiLinearFormRank_two_le hd] using hrk) ht

/-- `+ 1 ≤` corollary of Proposition `\label{Equidistribution of multi-alphabet multilinear forms}`
for direct application. -/
theorem norm_biasUniform_multiAlphabet_le_of_add_one_le {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n d k C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0)
    {ε : ℝ} (hε : 0 < ε)
    (m : (Fin d → Fin k) →
      MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin n → ZMod p) (ZMod p))
    (a : (Fin d → Fin k) → ZMod p) (ι₀ : Fin d → Fin k) (ha : a ι₀ ≠ 0)
    (hrk : multiAlphabetBound d p k C₀ ε + 1 ≤ (multiLinearFormRank (m ι₀) : ℝ))
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasUniform t (fun x : Fin d → Fin n → Sig ↦
      ∑ ι : Fin d → Fin k, a ι * m ι (fun r i ↦ π (ι r) (x r i)))‖ ≤ ε :=
  norm_biasUniform_multiAlphabet_le hp hC₀ hd hk hcard π hπ hε m a ι₀ ha (by linarith) ht

end MultiAlphabetMultilinear

end Papers.arxiv_2209_04932
