module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors",
   lipics-ccc-2022-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_9.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.KrullDimension

import PaperLib.AlgebraicGeometry.Variety.Constructible
import PaperLib.AlgebraicGeometry.Variety.FiberDimension
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Topology.Constructible.Basic

/-!
# Bilinear-Map Equivalence and Upper Bounds on Generic Subrank (§1.1, §2)

Formalization of the bilinear-map / 3-tensor subrank equivalence (§1.1) and the upper bounds on
generic subrank (§2) from Harm Derksen, Visu Makam, and Jeroen Zuiddam,
*Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors*
(LIPIcs CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.9`), using standard Lean axioms.

## Main results

- `Papers.«lipics-ccc-2022-9».bilinearReducesTo_iff_restrictsTo`,
  `Papers.«lipics-ccc-2022-9».bilinearSubrank_coordTensorToBilinear`:
  equivalence of bilinear-map reduction and subrank with 3-tensor restriction and subrank (§1.1).
- `Papers.«lipics-ccc-2022-9».lemma_10_general`, `Papers.«lipics-ccc-2022-9».lemma_10`:
  image characterization `im(ψ_r) = C_r` (Lemma 10).
- `Papers.«lipics-ccc-2022-9».proposition_9_general`, `Papers.«lipics-ccc-2022-9».proposition_9`:
  existence and uniqueness of generic subrank on a nonempty Zariski-open locus (Proposition 9).
- `Papers.«lipics-ccc-2022-9».lemma_11_general`, `Papers.«lipics-ccc-2022-9».lemma_11`:
  dimension characterization `Q(n_1, ..., n_k) = max {r | dim(C_r) = ∏ n_i}` (Lemma 11).
- `Papers.«lipics-ccc-2022-9».proposition_12_general`, `Papers.«lipics-ccc-2022-9».proposition_12`:
  upper bound on the Zariski dimension of `C_r` via fiber dimensions of `ψ_r` (Proposition 12).
- `Papers.«lipics-ccc-2022-9».theorem_5_nat`, `Papers.«lipics-ccc-2022-9».theorem_5`,
  `Papers.«lipics-ccc-2022-9».theorem_2`:
  upper bounds on the generic subrank of `k`-tensors (Theorem 5) and cubic 3-tensors (Theorem 2).
-/

public section

namespace Papers.lipics_ccc_2022_9

open PiTensorProduct

/-! ### Helper identities for 3-tensor dimensions -/

/-- `threeDims n n n` agrees pointwise with `cubeDims 3 n`. -/
theorem threeDims_eq_cubeDims (n : ℕ) : threeDims n n n = cubeDims 3 n := by
  funext i; fin_cases i <;> rfl

/-- Componentwise bound `r ≤ threeDims n n n i` from `r ≤ n`. -/
theorem threeDims_le_of_le {n r : ℕ} (hr : r ≤ n) :
    ∀ i : Fin 3, r ≤ threeDims n n n i := fun i ↦ by fin_cases i <;> exact hr

private lemma prod_threeDims (n₁ n₂ n₃ : ℕ) :
    ∏ i : Fin 3, threeDims n₁ n₂ n₃ i = n₁ * n₂ * n₃ := by
  rw [Fin.prod_univ_three]
  rfl

/-! ### Section 1.1: Bilinear-map reduction and subrank equivalence -/

section BilinearEquiv

variable {K : Type*} [Field K]

private def threeIdxEquiv (n₁ n₂ n₃ : ℕ) :
    Fin n₁ × Fin n₂ × Fin n₃ ≃ ∀ idx : Fin 3, Fin (threeDims n₁ n₂ n₃ idx) where
  toFun p := threeIdx p.1 p.2.1 p.2.2
  invFun x := (x 0, x 1, x 2)
  left_inv _ := by simp
  right_inv x := by
    funext idx
    change threeIdx (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (x 0) (x 1) (x 2) idx = x idx
    fin_cases idx
    · exact threeIdx_zero _ _ _
    · exact threeIdx_one _ _ _
    · exact threeIdx_two _ _ _

private def linTranspose {m n : ℕ} (L : (Fin m → K) →ₗ[K] (Fin n → K)) :
    (Fin n → K) →ₗ[K] (Fin m → K) where
  toFun w i := ∑ a : Fin n, L (Pi.single i 1) a * w a
  map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma piFunEquiv_map_threeIdx {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (φ : ∀ idx : Fin 3, (Fin (threeDims n₁ n₂ n₃ idx) → K) →ₗ[K]
      (Fin (threeDims m₁ m₂ m₃ idx) → K))
    (T : (∀ idx : Fin 3, Fin (threeDims n₁ n₂ n₃ idx)) → K)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    piFunEquiv (R := K) (fun idx ↦ Fin (threeDims m₁ m₂ m₃ idx))
      (PiTensorProduct.map φ
        ((piFunEquiv (R := K) (fun idx ↦ Fin (threeDims n₁ n₂ n₃ idx))).symm T))
      (threeIdx i j k) =
      ∑ a : Fin n₁, ∑ b : Fin n₂, ∑ c : Fin n₃,
        φ 0 (Pi.single a 1) i * φ 1 (Pi.single b 1) j * φ 2 (Pi.single c 1) k *
          T (threeIdx a b c) := by
  rw [piFunEquiv_symm_apply, map_sum, map_sum, Finset.sum_apply,
    ← (threeIdxEquiv n₁ n₂ n₃).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  change (PiTensorProduct.piFunEquiv (R := K) (fun idx ↦ Fin (threeDims m₁ m₂ m₃ idx)))
      (PiTensorProduct.map φ (T (threeIdx a b c) •
        ⨂ₜ[K] idx : Fin 3, Pi.single (threeIdx a b c idx) (1 : K))) (threeIdx i j k) = _
  simp only [map_smul, map_tprod, Pi.smul_apply, smul_eq_mul, piFunEquiv_tprod_apply,
    Fin.prod_univ_three, threeIdx_zero, threeIdx_one, threeIdx_two]
  ring

private lemma bilinear_apply_single_triple {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (T : (∀ idx : Fin 3, Fin (threeDims n₁ n₂ n₃ idx)) → K)
    (L₁ : (Fin m₁ → K) →ₗ[K] (Fin n₁ → K))
    (L₂ : (Fin m₂ → K) →ₗ[K] (Fin n₂ → K))
    (L₃ : (Fin n₃ → K) →ₗ[K] (Fin m₃ → K))
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    L₃ (coordTensorToBilinear K T (L₁ (Pi.single i 1)) (L₂ (Pi.single j 1))) k =
      ∑ a : Fin n₁, ∑ b : Fin n₂, ∑ c : Fin n₃,
        L₁ (Pi.single i 1) a * L₂ (Pi.single j 1) b * L₃ (Pi.single c 1) k *
          T (threeIdx a b c) := by
  set w : Fin n₃ → K := coordTensorToBilinear K T (L₁ (Pi.single i 1)) (L₂ (Pi.single j 1))
  have hw : w = ∑ c : Fin n₃, w c • Pi.single c (1 : K) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, w,
    coordTensorToBilinear_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma bilinear_eq_iff_single {m₁ m₂ m₃ : ℕ}
    (B₁ B₂ : (Fin m₁ → K) →ₗ[K] (Fin m₂ → K) →ₗ[K] (Fin m₃ → K)) :
    (∀ u v, B₁ u v = B₂ u v) ↔
      ∀ (i : Fin m₁) (j : Fin m₂) (k : Fin m₃),
        B₁ (Pi.single i 1) (Pi.single j 1) k = B₂ (Pi.single i 1) (Pi.single j 1) k := by
  refine ⟨fun h i j k ↦ congrFun (h (Pi.single i 1) (Pi.single j 1)) k, fun h u v ↦ ?_⟩
  have hu : u = ∑ i : Fin m₁, u i • Pi.single i (1 : K) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : Fin m₂, v j • Pi.single j (1 : K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hu, hv]
  ext k
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (v j * ·) ?_
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) (h i j k)

/-- Reduction of associated bilinear maps coincides with Strassen's tensor restriction
preorder on coordinate 3-tensors (§1.1). -/
theorem bilinearReducesTo_iff_restrictsTo {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (S : (∀ idx : Fin 3, Fin (threeDims m₁ m₂ m₃ idx)) → K)
    (T : (∀ idx : Fin 3, Fin (threeDims n₁ n₂ n₃ idx)) → K) :
    BilinearReducesTo K (coordTensorToBilinear K S) (coordTensorToBilinear K T) ↔
      PiTensorProduct.RestrictsTo K
        ((piFunEquiv (R := K) (fun idx ↦ Fin (threeDims m₁ m₂ m₃ idx))).symm S)
        ((piFunEquiv (R := K) (fun idx ↦ Fin (threeDims n₁ n₂ n₃ idx))).symm T) := by
  rw [bilinearReducesTo_iff]
  constructor
  · rintro ⟨L₁, L₂, L₃, hL⟩
    let φ : ∀ idx : Fin 3, (Fin (threeDims n₁ n₂ n₃ idx) → K) →ₗ[K]
        (Fin (threeDims m₁ m₂ m₃ idx) → K)
      | ⟨0, _⟩ => linTranspose L₁
      | ⟨1, _⟩ => linTranspose L₂
      | ⟨2, _⟩ => L₃
    refine ⟨φ, (piFunEquiv (R := K) _).injective ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    ext x
    let i : Fin m₁ := x 0
    let j : Fin m₂ := x 1
    let k : Fin m₃ := x 2
    have hx : x = threeIdx i j k := ((threeIdxEquiv m₁ m₂ m₃).right_inv x).symm
    rw [hx, piFunEquiv_map_threeIdx]
    have hpt := congrFun (hL (Pi.single i 1) (Pi.single j 1)) k
    have hS : coordTensorToBilinear K S (Pi.single i 1) (Pi.single j 1) k = S (threeIdx i j k) := by
      simp [coordTensorToBilinear_apply, Pi.single_apply]
    rw [hS, bilinear_apply_single_triple] at hpt
    rw [hpt]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    refine congrArg (· * T (threeIdx a b c)) (congrArg (· * L₃ (Pi.single c 1) k) ?_)
    refine congrArg₂ (· * ·) ?_ ?_
    · change ∑ x : Fin n₁, L₁ (Pi.single i 1) x * (Pi.single a (1 : K) : Fin n₁ → K) x =
        L₁ (Pi.single i 1) a
      simp [Pi.single_apply]
    · change ∑ x : Fin n₂, L₂ (Pi.single j 1) x * (Pi.single b (1 : K) : Fin n₂ → K) x =
        L₂ (Pi.single j 1) b
      simp [Pi.single_apply]
  · rintro ⟨φ, hφ⟩
    let L₁ : (Fin m₁ → K) →ₗ[K] (Fin n₁ → K) := linTranspose (φ 0)
    let L₂ : (Fin m₂ → K) →ₗ[K] (Fin n₂ → K) := linTranspose (φ 1)
    let L₃ : (Fin n₃ → K) →ₗ[K] (Fin m₃ → K) := φ 2
    refine ⟨L₁, L₂, L₃, ?_⟩
    let RHS : (Fin m₁ → K) →ₗ[K] (Fin m₂ → K) →ₗ[K] (Fin m₃ → K) :=
      LinearMap.mk₂ K (fun u v ↦ L₃ (coordTensorToBilinear K T (L₁ u) (L₂ v)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    change ∀ u v, coordTensorToBilinear K S u v = RHS u v
    rw [bilinear_eq_iff_single]
    intro i j k
    change coordTensorToBilinear K S (Pi.single i 1) (Pi.single j 1) k =
      L₃ (coordTensorToBilinear K T (L₁ (Pi.single i 1)) (L₂ (Pi.single j 1))) k
    have hS : coordTensorToBilinear K S (Pi.single i 1) (Pi.single j 1) k = S (threeIdx i j k) := by
      simp [coordTensorToBilinear_apply, Pi.single_apply]
    rw [hS, bilinear_apply_single_triple]
    have hφ' := congrFun (congrArg (piFunEquiv (R := K) _) hφ) (threeIdx i j k)
    rw [LinearEquiv.apply_symm_apply, piFunEquiv_map_threeIdx] at hφ'
    rw [← hφ']
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    refine congrArg (· * T (threeIdx a b c)) (congrArg (· * L₃ (Pi.single c 1) k) ?_)
    refine congrArg₂ (· * ·) ?_ ?_
    · change (φ 0) (Pi.single a (1 : K)) i =
        ∑ x : Fin m₁, (φ 0) (Pi.single a (1 : K)) x * (Pi.single i (1 : K) : Fin m₁ → K) x
      simp [Pi.single_apply]
    · change (φ 1) (Pi.single b (1 : K)) j =
        ∑ x : Fin m₂, (φ 1) (Pi.single b (1 : K)) x * (Pi.single j (1 : K) : Fin m₂ → K) x
      simp [Pi.single_apply]

private def diagThreeTensor (r : ℕ) :
    (∀ idx : Fin 3, Fin (threeDims r r r idx)) → K :=
  fun x ↦ if (x 0).val = (x 1).val ∧ (x 1).val = (x 2).val then 1 else 0

private lemma coordTensorToBilinear_diagThreeTensor (r : ℕ) :
    coordTensorToBilinear K (diagThreeTensor (K := K) r) = diagBilinear K r := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ funext fun k ↦ ?_
  rw [coordTensorToBilinear_apply, diagBilinear_apply]
  simp only [diagThreeTensor, threeIdx_zero, threeIdx_one, threeIdx_two]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have : ¬ (k.val = j.val ∧ j.val = k.val) := fun h ↦ hjk (Fin.ext h.1.symm)
      simp [this]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : ¬ (i.val = j.val ∧ j.val = k.val) := fun h ↦ hik (Fin.ext (h.1.trans h.2))
    simp [this]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma restrictsTo_diagThreeTensor_iff {n₁ n₂ n₃ : ℕ}
    (T : (∀ idx : Fin 3, Fin (threeDims n₁ n₂ n₃ idx)) → K) (r : ℕ) :
    PiTensorProduct.RestrictsTo K
        ((piFunEquiv (R := K) (fun idx ↦ Fin (threeDims r r r idx))).symm
          (diagThreeTensor (K := K) r))
        ((piFunEquiv (R := K) (fun idx ↦ Fin (threeDims n₁ n₂ n₃ idx))).symm T) ↔
      PiTensorProduct.HasSubrankAtLeast K
        ((piFunEquiv (R := K) (fun idx ↦ Fin (threeDims n₁ n₂ n₃ idx))).symm T) r := by
  let eFin (idx : Fin 3) : Fin (threeDims r r r idx) ≃ Fin r :=
    (Fin.castOrderIso (by fin_cases idx <;> rfl)).toEquiv
  let eLin (idx : Fin 3) : (Fin (threeDims r r r idx) → K) ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.funCongrLeft K K (eFin idx).symm
  have hdiag : PiTensorProduct.map (fun idx ↦ (eLin idx).toLinearMap)
      ((piFunEquiv (R := K) (fun idx ↦ Fin (threeDims r r r idx))).symm
        (diagThreeTensor (K := K) r)) =
      diagTensor K (Fin 3) r := by
    apply (piFunEquiv (R := K) (fun _ : Fin 3 ↦ Fin r)).injective
    ext x
    rw [piFunEquiv_diagTensor_apply, piFunEquiv_symm_apply, map_sum, map_sum, Finset.sum_apply]
    let x' : ∀ idx : Fin 3, Fin (threeDims r r r idx) := fun idx ↦ (eFin idx).symm (x idx)
    rw [Finset.sum_eq_single x']
    · have hprod : (∏ idx : Fin 3, eLin idx (Pi.single (x' idx) (1 : K)) (x idx)) = 1 :=
        Finset.prod_eq_one fun idx _ ↦ by simp [eLin, x']
      simp only [map_smul, map_tprod, Pi.smul_apply, smul_eq_mul, piFunEquiv_tprod_apply,
        LinearEquiv.coe_coe, hprod, mul_one, diagThreeTensor]
      have hiff : ((x' 0).val = (x' 1).val ∧ (x' 1).val = (x' 2).val) ↔
          (∃ a : Fin r, x = fun _ ↦ a) := by
        have h0 : (x' 0).val = (x 0).val := rfl
        have h1 : (x' 1).val = (x 1).val := rfl
        have h2 : (x' 2).val = (x 2).val := rfl
        rw [h0, h1, h2]
        constructor
        · rintro ⟨h01, h12⟩
          exact ⟨x 0, funext fun idx ↦ by
            fin_cases idx
            · rfl
            · exact Fin.ext h01.symm
            · exact Fin.ext (h01.trans h12).symm⟩
        · rintro ⟨a, ha⟩
          exact ⟨congrArg Fin.val ((congrFun ha 0).trans (congrFun ha 1).symm),
            congrArg Fin.val ((congrFun ha 1).trans (congrFun ha 2).symm)⟩
      simp [hiff]
    · intro y _ hy
      simp only [map_smul, map_tprod, Pi.smul_apply, smul_eq_mul, piFunEquiv_tprod_apply]
      obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hy
      have hne : (eFin idx).symm (x idx) ≠ y idx := fun h ↦ hidx h.symm
      rw [Finset.prod_eq_zero (Finset.mem_univ idx) (by simp [eLin, hne]), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hdiag_symm : PiTensorProduct.map (fun idx ↦ (eLin idx).symm.toLinearMap)
      (diagTensor K (Fin 3) r) =
      (piFunEquiv (R := K) (fun idx ↦ Fin (threeDims r r r idx))).symm
        (diagThreeTensor (K := K) r) := by
    rw [← hdiag, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hcomp : (fun idx ↦ (eLin idx).symm.toLinearMap.comp (eLin idx).toLinearMap) =
        fun _ ↦ LinearMap.id := funext fun idx ↦ LinearMap.ext fun v ↦ (eLin idx).symm_apply_apply v
    rw [hcomp, PiTensorProduct.map_id, LinearMap.id_apply]
  exact ⟨fun h ↦ by rw [hasSubrankAtLeast_def, ← hdiag]; exact h.map_left _,
    fun h ↦ by rw [← hdiag_symm]; exact h.map_left _⟩

/-- The bilinear-map subrank of `coordTensorToBilinear K T` equals the coordinate 3-tensor
subrank `coordSubrank K T` (§1.1). -/
theorem bilinearSubrank_coordTensorToBilinear {n₁ n₂ n₃ : ℕ}
    (T : (∀ idx : Fin 3, Fin (threeDims n₁ n₂ n₃ idx)) → K) :
    bilinearSubrank K (coordTensorToBilinear K T) = coordSubrank K T := by
  rw [bilinearSubrank_eq_sSup, coordSubrank_def, subrank_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  rw [← coordTensorToBilinear_diagThreeTensor (K := K) r,
    bilinearReducesTo_iff_restrictsTo, restrictsTo_diagThreeTensor_iff]

end BilinearEquiv

/-! ### Section 2: Lemma 10, Proposition 9, Lemma 11, Proposition 12, Theorems 5 & 2 -/

section Lemma10

variable {K ι : Type*} [Field K]

private lemma subrankSupportSpace_subset_tangentSupportSpace {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) {T : (∀ i, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr) :
    T ∈ tangentSupportSpace K n r := by
  rw [mem_tangentSupportSpace_iff]
  intro x hx
  let y : ι → Fin r := fun i ↦ ⟨(x i).val, hx.1 i⟩
  have hy : ¬ (∀ i j, y i = y j) := fun h ↦ hx.2 fun i j ↦ congrArg Fin.val (h i j)
  have hxy : (fun i ↦ Fin.castLE (hr i) (y i)) = x := funext fun i ↦ Fin.ext rfl
  rw [← hxy]
  exact hT.1 y hy

/-- **Lemma 10 (higher-order version)**: for `2 ≤ Fintype.card ι` and `∀ i, r ≤ n i`, the image
of the polynomial parametrization `ψ_r` on `D(paramOpenPoly)` is precisely `coordSubrankLocus`. -/
theorem lemma_10_general [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι)
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) ''
      {v : ParamIdx n r → K | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} =
      coordSubrankLocus K n r := by
  ext T
  rw [mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Set.mem_ofPred_eq, aeval_paramOpenPoly_ne_zero_iff] at hv
    let A : ∀ i, GL (Fin (n i)) K :=
      fun i ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (paramMat K v i) (hv.1 i)
    refine ⟨A, paramTensor K v, hv.2, ?_⟩
    ext x; dsimp only
    rw [aeval_subrankMapPoly, ← matPiAction_gl]
    rfl
  · rintro ⟨A, T', hT', rfl⟩
    let v : ParamIdx n r → K := mkParam K r (fun i ↦ (A i : Matrix (Fin (n i)) (Fin (n i)) K)) T'
    have hT'_tan : T' ∈ tangentSupportSpace K n r :=
      subrankSupportSpace_subset_tangentSupportSpace hr hT'
    have hv : MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0 := by
      rw [aeval_paramOpenPoly_ne_zero_iff]
      exact ⟨fun i ↦ by simpa [v] using (A i).det_ne_zero,
        by simpa [v, paramTensor_mkParam K r _ hT'_tan] using hT'⟩
    refine ⟨v, hv, ?_⟩
    ext x; dsimp only
    rw [aeval_subrankMapPoly, paramTensor_mkParam K r _ hT'_tan]
    have hmat : paramMat K v = fun i ↦ (A i : Matrix (Fin (n i)) (Fin (n i)) K) :=
      funext fun i ↦ paramMat_mkParam K r _ _ i
    rw [hmat, matPiAction_gl]

/-- **Lemma 10 (3-tensor version)**: for `r ≤ n`, the image of `ψ_r` on
`GL_n × GL_n × GL_n × X_r` is precisely `C_r ⊆ K^{n, n, n}`. -/
theorem lemma_10 (n r : ℕ) (hr : r ≤ n) :
    (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K (threeDims n n n) r x)) ''
      {v : ParamIdx (threeDims n n n) r → K |
        MvPolynomial.aeval v (paramOpenPoly K (threeDims n n n) r (threeDims_le_of_le hr)) ≠ 0} =
      coordSubrankLocus K (threeDims n n n) r :=
  lemma_10_general (K := K) (by decide : 2 ≤ Fintype.card (Fin 3))
    (threeDims n n n) r (threeDims_le_of_le hr)

end Lemma10

section Proposition9AndLemma11

private lemma isOpen_affineZariski_basicOpen {K σ : Type*} [Field K] (h : MvPolynomial σ K) :
    @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
      {v : σ → K | MvPolynomial.aeval v h ≠ 0} := by
  rw [AlgebraicGeometry.isOpen_affineZariski_iff]
  exact ⟨Ideal.span {h}, by ext v; simp [MvPolynomial.zeroLocus_span]⟩

variable {K ι : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, each subrank locus `C_r` is Zariski-constructible. -/
theorem isConstructible_coordSubrankLocus [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (n : ι → ℕ) (r : ℕ) :
    @Topology.IsConstructible ((∀ i, Fin (n i)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i)))
      (coordSubrankLocus K n r) := by
  classical
  by_cases hr : ∀ i, r ≤ n i
  · rw [← lemma_10_general (K := K) hι n r hr]
    exact AlgebraicGeometry.isConstructible_affineZariski_image_polynomialMap
      (subrankMapPoly K n r)
      (AlgebraicGeometry.isConstructible_affineZariski_of_isOpen
        (isOpen_affineZariski_basicOpen (paramOpenPoly K n r hr)))
  · push Not at hr
    obtain ⟨i₀, hi₀⟩ := hr
    rw [coordSubrankLocus_eq_empty_of_lt hι i₀ hi₀]
    let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
      AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
    exact AlgebraicGeometry.isConstructible_affineZariski_of_isOpen isOpen_empty

/-- **Proposition 9 (higher-order version)**: over an algebraically closed field `K` and
`2 ≤ Fintype.card ι`, there exists a nonempty Zariski-open subset `U ⊆ K^{n_1, ..., n_k}` on
which `coordSubrank` is identically equal to `genericSubrank K n`, and `genericSubrank K n` is
the unique integer with this property. -/
theorem proposition_9_general [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    (∃ U : Set ((∀ i, Fin (n i)) → K),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K _) U ∧ U.Nonempty ∧
      ∀ T ∈ U, coordSubrank K T = genericSubrank K n) ∧
    ∀ (U : Set ((∀ i, Fin (n i)) → K)) (r : ℕ),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K _) U → U.Nonempty →
      (∀ T ∈ U, coordSubrank K T = r) → r = genericSubrank K n := by
  classical
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
  have huniv_irr : IsIrreducible (Set.univ : Set ((∀ i, Fin (n i)) → K)) := by
    simpa using AlgebraicGeometry.isIrreducible_affineZariski_submodule
      (⊤ : Submodule K ((∀ i, Fin (n i)) → K))
  have _ : PreirreducibleSpace ((∀ i, Fin (n i)) → K) := ⟨huniv_irr.isPreirreducible⟩
  have huniq : ∀ (U : Set ((∀ i, Fin (n i)) → K)) (r : ℕ),
      IsOpen U → U.Nonempty → (∀ T ∈ U, coordSubrank K T = r) → r = genericSubrank K n := by
    intro U r hU hUne hconst
    have hle : r ≤ genericSubrank K n := by
      rw [le_genericSubrank_iff hι n]
      exact (hU.dense hUne).mono fun T hTU ↦ by rw [mem_coordSubrankLocus_iff, hconst T hTU]
    have hge : genericSubrank K n ≤ r := by
      by_contra hlt
      have hdense : Dense (coordSubrankLocus K n (r + 1)) :=
        (le_genericSubrank_iff hι n).1 (by omega)
      have hV_dense : Dense (interior (coordSubrankLocus K n (r + 1))) :=
        Topology.IsConstructible.dense_interior
          (isConstructible_coordSubrankLocus (K := K) hι n (r + 1)) hdense
      obtain ⟨T, hTU, hTV⟩ := hV_dense.inter_open_nonempty U hU hUne
      have h1 : coordSubrank K T = r := hconst T hTU
      have h2 : r + 1 ≤ coordSubrank K T := interior_subset hTV
      omega
    exact le_antisymm hle hge
  refine ⟨?_, huniq⟩
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let P : ℕ → Set ((∀ i, Fin (n i)) → K) := fun r ↦
    coordSubrankLocus K n r \ coordSubrankLocus K n (r + 1)
  have hP_cons (r : ℕ) : Topology.IsConstructible (P r) :=
    (isConstructible_coordSubrankLocus (K := K) hι n r).inter
      (isConstructible_coordSubrankLocus (K := K) hι n (r + 1)).compl
  have hcov : (Set.univ : Set ((∀ i, Fin (n i)) → K)) ⊆
      ⋃ r ∈ Finset.range (n i₀ + 1), closure (P r) := by
    intro T _
    refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (coordSubrank_le_dim K hι i₀ T)))
      ?_
    exact subset_closure ⟨mem_coordSubrankLocus_iff.2 le_rfl, by simp [mem_coordSubrankLocus_iff]⟩
  obtain ⟨Z, hZ_mem, hZ_cov⟩ :=
    isIrreducible_iff_sUnion_isClosed.1 huniv_irr
      ((Finset.range (n i₀ + 1)).image (fun r ↦ closure (P r)))
      (by rintro Z hZ; obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hZ; exact isClosed_closure)
      (by simpa [Set.sUnion_image] using hcov)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hZ_mem
  have hdense : Dense (P j) := dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset hZ_cov)
  have hdense_int : Dense (interior (P j)) :=
    Topology.IsConstructible.dense_interior (hP_cons j) hdense
  have hne_int : (interior (P j)).Nonempty := by
    simpa using hdense_int.inter_open_nonempty Set.univ isOpen_univ ⟨0, Set.mem_univ _⟩
  have hconst_j : ∀ T ∈ interior (P j), coordSubrank K T = j := by
    intro T hT
    have hmem : T ∈ P j := interior_subset hT
    have h1 : j ≤ coordSubrank K T := hmem.1
    have h2 : ¬ (j + 1 ≤ coordSubrank K T) := hmem.2
    omega
  have hj_eq : j = genericSubrank K n := huniq (interior (P j)) j isOpen_interior hne_int hconst_j
  exact ⟨interior (P j), isOpen_interior, hne_int, fun T hT ↦ (hconst_j T hT).trans hj_eq⟩

/-- **Proposition 9 (3-tensor version)**: over an algebraically closed field `K`, there exists a
nonempty Zariski-open subset `U ⊆ K^{n, n, n}` on which `coordSubrank` is constant and equal to
the unique value `genericSubrank K (threeDims n n n)`. -/
theorem proposition_9 (n : ℕ) :
    (∃ U : Set ((∀ i : Fin 3, Fin (threeDims n n n i)) → K),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K _) U ∧ U.Nonempty ∧
      ∀ T ∈ U, coordSubrank K T = genericSubrank K (threeDims n n n)) ∧
    ∀ (U : Set ((∀ i : Fin 3, Fin (threeDims n n n i)) → K)) (r : ℕ),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K _) U → U.Nonempty →
      (∀ T ∈ U, coordSubrank K T = r) → r = genericSubrank K (threeDims n n n) :=
  proposition_9_general (K := K) (by decide : 2 ≤ Fintype.card (Fin 3)) (threeDims n n n)

/-- **Lemma 11 (higher-order version)**: over an algebraically closed field `K` and
`2 ≤ Fintype.card ι`, `genericSubrank K n` is the supremum of `r` such that `C_r` has full
Zariski topological Krull dimension `∏ i, n i`. -/
theorem lemma_11_general [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    genericSubrank K n =
      sSup {r : ℕ |
        @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
          (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) =
        ((∏ i, n i : ℕ) : WithBot ℕ∞)} := by
  classical
  rw [genericSubrank_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  have hcard : Nat.card (∀ i, Fin (n i)) = ∏ i, n i := by
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin]
  rw [← hcard]
  exact (AlgebraicGeometry.topologicalKrullDim_eq_natCard_iff_dense_of_isConstructible
    (isConstructible_coordSubrankLocus (K := K) hι n r)).symm

/-- **Lemma 11 (3-tensor version)**: over an algebraically closed field `K`,
`genericSubrank K (threeDims n n n) = sSup {r | dim(C_r) = n^3}`. -/
theorem lemma_11 (n : ℕ) :
    genericSubrank K (threeDims n n n) =
      sSup {r : ℕ |
        @topologicalKrullDim {T // T ∈ coordSubrankLocus K (threeDims n n n) r}
          (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) =
        ((n ^ 3 : ℕ) : WithBot ℕ∞)} := by
  have hprod : ∏ i : Fin 3, threeDims n n n i = n ^ 3 := by rw [prod_threeDims]; ring
  rw [← hprod]
  exact lemma_11_general (K := K) (by decide : 2 ≤ Fintype.card (Fin 3)) (threeDims n n n)

/-- The subrank locus at `r = genericSubrank K n` has full Zariski dimension `∏ i, n i`. -/
theorem topologicalKrullDim_coordSubrankLocus_genericSubrank [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K n (genericSubrank K n)}
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) =
      ((∏ i, n i : ℕ) : WithBot ℕ∞) := by
  classical
  have hcard : Nat.card (∀ i, Fin (n i)) = ∏ i, n i := by
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin]
  rw [← hcard]
  exact (AlgebraicGeometry.topologicalKrullDim_eq_natCard_iff_dense_of_isConstructible
    (isConstructible_coordSubrankLocus (K := K) hι n (genericSubrank K n))).2
    ((le_genericSubrank_iff hι n).1 le_rfl)

end Proposition9AndLemma11

/-! ### Proposition 12: Dimension upper bound via fiber dimensions of `ψ_r` -/

section Proposition12

variable {K ι : Type*} [Field K]

private abbrev BlockIdx (n : ι → ℕ) (r : ℕ) : Type _ :=
  (i : ι) × {p : Fin (n i) × Fin (n i) // p.1.val < r → p.2 = p.1}

private def blockSlotEquiv (m r : ℕ) (hr : r ≤ m) :
    {p : Fin m × Fin m // p.1.val < r → p.2 = p.1} ≃ Fin r ⊕ (Fin (m - r) × Fin m) where
  toFun p :=
    if h : p.1.1.val < r then Sum.inl ⟨p.1.1.val, h⟩
    else Sum.inr (⟨p.1.1.val - r, by omega⟩, p.1.2)
  invFun
    | Sum.inl a => ⟨(Fin.castLE hr a, Fin.castLE hr a), fun _ ↦ rfl⟩
    | Sum.inr (a, b) => ⟨(⟨r + a.val, by omega⟩, b), fun h ↦ by dsimp only at h; omega⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    dsimp only
    split_ifs with ha
    · exact Subtype.ext (Prod.ext (Fin.ext rfl) (hp ha).symm)
    · exact Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
  right_inv q := by
    cases q with
    | inl a => simp [a.isLt]
    | inr p =>
      rcases p with ⟨a, b⟩
      have hnot : ¬ (r + a.val < r) := by omega
      simp [hnot]

private lemma card_blockIdx [Fintype ι] (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    Fintype.card (BlockIdx n r) = ∑ i, (n i * (n i - r) + r) := by
  simp only [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_congr (blockSlotEquiv (n i) r (hr i))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private def blockMat (n : ι → ℕ) (r : ℕ) (w : BlockIdx n r → K) (i : ι) :
    Matrix (Fin (n i)) (Fin (n i)) K :=
  Matrix.of fun a b ↦ if h : a.val < r → b = a then w ⟨i, ⟨(a, b), h⟩⟩ else 0

private noncomputable def blockMatPoly (n : ι → ℕ) (r : ℕ) (i : ι) :
    Matrix (Fin (n i)) (Fin (n i)) (MvPolynomial (BlockIdx n r) K) :=
  Matrix.of fun a b ↦
    if h : a.val < r → b = a then MvPolynomial.X ⟨i, ⟨(a, b), h⟩⟩ else 0

private lemma mapMatrix_aeval_blockMatPoly (n : ι → ℕ) (r : ℕ) (w : BlockIdx n r → K) (i : ι) :
    (MvPolynomial.aeval w).toRingHom.mapMatrix (blockMatPoly (K :=
      K) n r i) = blockMat n r w i := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, blockMatPoly, blockMat, Matrix.of_apply]
  split_ifs <;> simp

private noncomputable def blockOpenPoly [Fintype ι] (n : ι → ℕ) (r : ℕ) :
    MvPolynomial (BlockIdx n r) K :=
  ∏ i : ι, (blockMatPoly (K := K) n r i).det

private lemma aeval_blockOpenPoly [Fintype ι] (n : ι → ℕ) (r : ℕ) (w : BlockIdx n r → K) :
    MvPolynomial.aeval w (blockOpenPoly (K := K) n r) = ∏ i : ι, (blockMat n r w i).det := by
  simp only [blockOpenPoly, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (MvPolynomial.aeval w).toRingHom (blockMatPoly (K := K) n r i).det = _
  rw [RingHom.map_det, mapMatrix_aeval_blockMatPoly]

private lemma blockOpen_nonempty [Fintype ι] (n : ι → ℕ) (r : ℕ) :
    {w : BlockIdx n r → K | MvPolynomial.aeval w (blockOpenPoly (K := K) n r) ≠ 0}.Nonempty := by
  let w₁ : BlockIdx n r → K := fun ⟨_, ⟨(a, b), _⟩⟩ ↦ if a = b then 1 else 0
  refine ⟨w₁, ?_⟩
  rw [Set.mem_ofPred_eq, aeval_blockOpenPoly]
  have h1 (i : ι) : blockMat n r w₁ i = 1 := by
    ext a b
    simp only [blockMat, Matrix.of_apply, Matrix.one_apply, w₁]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  simp [h1]

private lemma blockMat_top_eq_zero {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (w : BlockIdx n r → K) (i : ι) (a : Fin r) (b : Fin (n i)) (hb : b ≠ Fin.castLE (hr i) a) :
    blockMat n r w i (Fin.castLE (hr i) a) b = 0 := by
  simp [blockMat, a.isLt, hb]

private lemma blockMat_diag_ne_zero {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    {w : BlockIdx n r → K} {i : ι} (hdet : (blockMat n r w i).det ≠ 0) (a : Fin r) :
    blockMat n r w i (Fin.castLE (hr i) a) (Fin.castLE (hr i) a) ≠ 0 := by
  intro h0
  apply hdet
  refine Matrix.det_eq_zero_of_row_eq_zero (Fin.castLE (hr i) a) fun b ↦ ?_
  by_cases hb : b = Fin.castLE (hr i) a
  · subst hb; exact h0
  · exact blockMat_top_eq_zero hr w i a b hb

private lemma matPiAction_blockMat_mem_subrankSupportSpace [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) {w : BlockIdx n r → K}
    (hw : ∀ i, (blockMat n r w i).det ≠ 0)
    {S : (∀ i, Fin (n i)) → K} (hS : S ∈ subrankSupportSpace K n r hr) :
    matPiAction K (blockMat n r w) S ∈ subrankSupportSpace K n r hr := by
  have heval (x : ι → Fin r) :
      matPiAction K (blockMat n r w) S (fun i ↦ Fin.castLE (hr i) (x i)) =
        (∏ i, blockMat n r w i (Fin.castLE (hr i) (x i)) (Fin.castLE (hr i) (x i))) *
          S (fun i ↦ Fin.castLE (hr i) (x i)) := by
    rw [matPiAction_apply, Finset.sum_eq_single (fun i ↦ Fin.castLE (hr i) (x i))]
    · intro y _ hy
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (blockMat_top_eq_zero hr w i (x i) (y i) hi),
        zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [mem_subrankSupportSpace_iff]
  refine ⟨fun x hx ↦ by rw [heval x, hS.1 x hx, mul_zero], fun a ↦ by
    rw [heval (fun _ ↦ a)]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ blockMat_diag_ne_zero hr (hw i) a)
      (hS.2 a)⟩

private lemma matrix_mul_inv_inv_mul {m : ℕ} {g A : Matrix (Fin m) (Fin m) K}
    (hg : g.det ≠ 0) (hA : A.det ≠ 0) :
    (g * A⁻¹)⁻¹ * g = A := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hdet_gAinv : IsUnit (g * A⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.2 (mul_ne_zero hg (inv_ne_zero hA))
  calc
    (g * A⁻¹)⁻¹ * g
        = (g * A⁻¹)⁻¹ * (g * (A⁻¹ * A)) := by rw [Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    _ = ((g * A⁻¹)⁻¹ * (g * A⁻¹)) * A := by simp only [Matrix.mul_assoc]
    _ = 1 * A := by rw [Matrix.nonsing_inv_mul _ hdet_gAinv]
    _ = A := Matrix.one_mul A

private lemma continuous_fiberEmbed [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ}
    (g : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (S : (∀ i, Fin (n i)) → K) :
    @Continuous
      {w : BlockIdx n r → K // w ∈ {w | MvPolynomial.aeval w (blockOpenPoly (K := K) n r) ≠ 0}}
      (ParamIdx n r → K)
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K (BlockIdx n r)))
      (AlgebraicGeometry.affineZariskiTopology K (ParamIdx n r))
      (fun w ↦ mkParam K r (fun i ↦ g i * (blockMat n r w.1 i)⁻¹)
        (matPiAction K (blockMat n r w.1) S)) := by
  let P : ParamIdx n r → MvPolynomial (BlockIdx n r) K
    | Sum.inl ⟨i, (a, b)⟩ =>
        ∑ c : Fin (n i), MvPolynomial.C (g i a c) * (blockMatPoly (K := K) n r i).adjugate c b
    | Sum.inr y =>
        ∑ z : ∀ i, Fin (n i),
          (∏ i : ι, blockMatPoly (K := K) n r i (y.1 i) (z i)) * MvPolynomial.C (S z)
  let Q : ParamIdx n r → MvPolynomial (BlockIdx n r) K
    | Sum.inl ⟨i, _⟩ => (blockMatPoly (K := K) n r i).det
    | Sum.inr _ => 1
  have hQ : ∀ w ∈ {w : BlockIdx n r → K | MvPolynomial.aeval w (blockOpenPoly (K := K) n r) ≠ 0},
      ∀ q : ParamIdx n r, MvPolynomial.aeval w (Q q) ≠ 0 := by
    intro w hw q
    rw [Set.mem_ofPred_eq, aeval_blockOpenPoly, Finset.prod_ne_zero_iff] at hw
    cases q with
    | inl p =>
      rcases p with ⟨i, _⟩
      dsimp only [Q]
      change (MvPolynomial.aeval w).toRingHom (blockMatPoly (K := K) n r i).det ≠ 0
      rw [RingHom.map_det, mapMatrix_aeval_blockMatPoly]
      exact hw i (Finset.mem_univ i)
    | inr _ => simp [Q]
  have hfun :
      (fun w : {w : BlockIdx n r → K //
          w ∈ {w | MvPolynomial.aeval w (blockOpenPoly (K := K) n r) ≠ 0}} ↦
          mkParam K r (fun i ↦ g i * (blockMat n r w.1 i)⁻¹)
            (matPiAction K (blockMat n r w.1) S)) =
        (fun w q ↦ MvPolynomial.aeval w.1 (P q) / MvPolynomial.aeval w.1 (Q q)) := by
    funext w q
    cases q with
    | inl p =>
      rcases p with ⟨i, ⟨a, b⟩⟩
      have hinv : (blockMat n r w.1 i)⁻¹ =
          ((blockMat n r w.1 i).det)⁻¹ • (blockMat n r w.1 i).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      have hadj (c : Fin (n i)) :
          MvPolynomial.aeval w.1 ((blockMatPoly (K := K) n r i).adjugate c b) =
            (blockMat n r w.1 i).adjugate c b := by
        change ((MvPolynomial.aeval w.1).toRingHom.mapMatrix
          (blockMatPoly (K := K) n r i).adjugate) c b = _
        rw [RingHom.map_adjugate, mapMatrix_aeval_blockMatPoly]
      have hdet : MvPolynomial.aeval w.1 (Q (Sum.inl ⟨i, (a, b)⟩)) = (blockMat n r w.1 i).det := by
        change (MvPolynomial.aeval w.1).toRingHom (blockMatPoly (K := K) n r i).det = _
        rw [RingHom.map_det, mapMatrix_aeval_blockMatPoly]
      simp only [mkParam_inl, Matrix.mul_apply, hinv, Matrix.smul_apply, smul_eq_mul,
        P, map_sum, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        hadj, hdet, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    | inr y =>
      simp only [mkParam_inr, matPiAction_apply, P, Q, map_sum, map_mul, map_prod, map_one,
        div_one, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.sum_congr rfl fun z _ ↦ congrArg (· * S z) ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hme := congrFun (congrFun (mapMatrix_aeval_blockMatPoly n r w.1 i) (y.1 i)) (z i)
      simpa using hme.symm
  rw [hfun]
  exact AlgebraicGeometry.continuous_rationalMap_affineZariski P Q hQ

private lemma continuous_fiberRetract [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (g : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    @Continuous
      {v : ParamIdx n r → K //
        v ∈ {v | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
          (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) v = T}
      (BlockIdx n r → K)
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K (ParamIdx n r)))
      (AlgebraicGeometry.affineZariskiTopology K (BlockIdx n r))
      (fun v idx ↦ ((paramMat K v.1 idx.1)⁻¹ * g idx.1) idx.2.1.1 idx.2.1.2) := by
  let M (i : ι) : Matrix (Fin (n i)) (Fin (n i)) (MvPolynomial (ParamIdx n r) K) :=
    Matrix.of fun a b ↦ MvPolynomial.X (Sum.inl ⟨i, (a, b)⟩)
  have hM (v : ParamIdx n r → K) (i : ι) :
      (MvPolynomial.aeval v).toRingHom.mapMatrix (M i) = paramMat K v i := by
    ext a b; simp [M, paramMat_apply]
  let P : BlockIdx n r → MvPolynomial (ParamIdx n r) K := fun ⟨i, ⟨(a, b), _⟩⟩ ↦
    ∑ c : Fin (n i), (M i).adjugate a c * MvPolynomial.C (g i c b)
  let Q : BlockIdx n r → MvPolynomial (ParamIdx n r) K := fun ⟨i, _⟩ ↦ (M i).det
  have hQ : ∀ v ∈ {v : ParamIdx n r → K |
      v ∈ {v | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
        (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) v = T},
      ∀ idx : BlockIdx n r, MvPolynomial.aeval v (Q idx) ≠ 0 := by
    intro v hv ⟨i, _⟩
    have hdet : (paramMat K v i).det ≠ 0 :=
      ((aeval_paramOpenPoly_ne_zero_iff K n r hr v).1 hv.1).1 i
    have hev : MvPolynomial.aeval v (Q ⟨i, ‹_›⟩) = (paramMat K v i).det := by
      change (MvPolynomial.aeval v).toRingHom (M i).det = _
      rw [RingHom.map_det, hM v i]
    rwa [hev]
  have hfun :
      (fun v : {v : ParamIdx n r → K //
          v ∈ {v | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
            (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) v = T} ↦
          fun idx : BlockIdx n r ↦ ((paramMat K v.1 idx.1)⁻¹ * g idx.1) idx.2.1.1 idx.2.1.2) =
        (fun v idx ↦ MvPolynomial.aeval v.1 (P idx) / MvPolynomial.aeval v.1 (Q idx)) := by
    funext v ⟨i, ⟨(a, b), _⟩⟩
    have hinv : (paramMat K v.1 i)⁻¹ =
        ((paramMat K v.1 i).det)⁻¹ • (paramMat K v.1 i).adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hadj (c : Fin (n i)) :
        MvPolynomial.aeval v.1 ((M i).adjugate a c) = (paramMat K v.1 i).adjugate a c := by
      change ((MvPolynomial.aeval v.1).toRingHom.mapMatrix (M i).adjugate) a c = _
      rw [RingHom.map_adjugate, hM v.1 i]
    have hdet : MvPolynomial.aeval v.1 (Q ⟨i, ⟨(a, b), ‹_›⟩⟩) = (paramMat K v.1 i).det := by
      change (MvPolynomial.aeval v.1).toRingHom (M i).det = _
      rw [RingHom.map_det, hM v.1 i]
    simp only [Matrix.mul_apply, hinv, Matrix.smul_apply, smul_eq_mul, P, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hadj, hdet,
      div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hfun]
  exact AlgebraicGeometry.continuous_rationalMap_affineZariski P Q hQ

private lemma card_blockIdx_le_fiber_dim [Infinite K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) {T : (∀ i, Fin (n i)) → K}
    (hT : T ∈ (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) ''
      {v : ParamIdx n r → K | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0}) :
    ((∑ i, (n i * (n i - r) + r) : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim
        {v : ParamIdx n r → K //
          v ∈ {v | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
            (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) v = T}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (ParamIdx n r))) := by
  obtain ⟨v₀, hv₀, rfl⟩ := hT
  have hv₀' := (aeval_paramOpenPoly_ne_zero_iff K n r hr v₀).1 hv₀
  let g : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K := paramMat K v₀
  let S : (∀ i, Fin (n i)) → K := paramTensor K v₀
  let U_block : Set (BlockIdx n r → K) := {w | MvPolynomial.aeval w (blockOpenPoly (K :=
    K) n r) ≠ 0}
  let _ : TopologicalSpace (BlockIdx n r → K) :=
    AlgebraicGeometry.affineZariskiTopology K (BlockIdx n r)
  let _ : TopologicalSpace (ParamIdx n r → K) :=
    AlgebraicGeometry.affineZariskiTopology K (ParamIdx n r)
  let emb : {w // w ∈ U_block} →
      {v : ParamIdx n r → K //
        v ∈ {v | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
          (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) v =
            (fun x ↦ MvPolynomial.aeval v₀ (subrankMapPoly K n r x))} := fun w ↦
    ⟨mkParam K r (fun i ↦ g i * (blockMat n r w.1 i)⁻¹) (matPiAction K (blockMat n r w.1) S), by
      have hw_det : ∀ i, (blockMat n r w.1 i).det ≠ 0 := by
        have hw := w.2
        rw [Set.mem_ofPred_eq, aeval_blockOpenPoly, Finset.prod_ne_zero_iff] at hw
        exact fun i ↦ hw i (Finset.mem_univ i)
      have hS_sup : matPiAction K (blockMat n r w.1) S ∈ subrankSupportSpace K n r hr :=
        matPiAction_blockMat_mem_subrankSupportSpace hr hw_det hv₀'.2
      have hS_tan : matPiAction K (blockMat n r w.1) S ∈ tangentSupportSpace K n r :=
        subrankSupportSpace_subset_tangentSupportSpace hr hS_sup
      refine ⟨?_, ?_⟩
      · rw [Set.mem_ofPred_eq, aeval_paramOpenPoly_ne_zero_iff]
        refine ⟨fun i ↦ ?_, by rwa [paramTensor_mkParam K r _ hS_tan]⟩
        rw [paramMat_mkParam, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact mul_ne_zero (hv₀'.1 i) (inv_ne_zero (hw_det i))
      · ext x; dsimp only
        rw [aeval_subrankMapPoly, aeval_subrankMapPoly, paramTensor_mkParam K r _ hS_tan]
        have hpm : paramMat K
            (mkParam K r (fun i ↦ g i * (blockMat n r w.1 i)⁻¹)
              (matPiAction K (blockMat n r w.1) S)) =
            fun i ↦ g i * (blockMat n r w.1 i)⁻¹ :=
          funext fun i ↦ paramMat_mkParam K r _ _ i
        rw [hpm, matPiAction_mul]
        have hmul_eq : (fun i ↦ g i * (blockMat n r w.1 i)⁻¹ * blockMat n r w.1 i) = g :=
          funext fun i ↦ by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hw_det i)),
              Matrix.mul_one]
        rw [hmul_eq]⟩
  let retract :
      {v : ParamIdx n r → K //
        v ∈ {v | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
          (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) v =
            (fun x ↦ MvPolynomial.aeval v₀ (subrankMapPoly K n r x))} →
      (BlockIdx n r → K) :=
    fun v idx ↦ ((paramMat K v.1 idx.1)⁻¹ * g idx.1) idx.2.1.1 idx.2.1.2
  have hemb_cont : Continuous emb := Continuous.subtype_mk (continuous_fiberEmbed g S) _
  have hret_cont : Continuous retract :=
    continuous_fiberRetract hr g (fun x ↦ MvPolynomial.aeval v₀ (subrankMapPoly K n r x))
  have hcomp : retract ∘ emb = Subtype.val := by
    funext w ⟨i, ⟨(a, b), hab⟩⟩
    have hw_det : (blockMat n r w.1 i).det ≠ 0 := by
      have hw := w.2
      rw [Set.mem_ofPred_eq, aeval_blockOpenPoly, Finset.prod_ne_zero_iff] at hw
      exact hw i (Finset.mem_univ i)
    dsimp only [Function.comp_apply, retract, emb]
    rw [paramMat_mkParam, matrix_mul_inv_inv_mul (hv₀'.1 i) hw_det]
    dsimp only [blockMat, Matrix.of_apply]
    have hab' : a.val < r → b = a := hab
    split_ifs
    rfl
  have hemb_ind : Topology.IsInducing emb := by
    rw [Topology.isInducing_iff]
    refine TopologicalSpace.ext_iff.2 fun U ↦ ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
    · obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨retract ⁻¹' W, hW.preimage hret_cont, ?_⟩
      rw [Set.preimage_preimage]
      exact congrArg (fun f ↦ f ⁻¹' W) hcomp
    · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      exact hV.preimage hemb_cont
  have hU_open : IsOpen U_block := isOpen_affineZariski_basicOpen (blockOpenPoly (K := K) n r)
  calc
    ((∑ i, (n i * (n i - r) + r) : ℕ) : WithBot ℕ∞)
        = (Nat.card (BlockIdx n r) : WithBot ℕ∞) := by
          rw [Nat.card_eq_fintype_card, card_blockIdx n r hr]
    _ = @topologicalKrullDim {w // w ∈ U_block} _ :=
          (AlgebraicGeometry.topologicalKrullDim_affineZariski_open_eq
            hU_open (blockOpen_nonempty n r)).symm
    _ ≤ _ := hemb_ind.topologicalKrullDim_le

/-- **Proposition 12 (raw higher-order dimension bound)**: over an infinite field `K`, for
`2 ≤ Fintype.card ι` and `∀ i, r ≤ n i`,
`dim(C_r) + ∑ i, (n_i (n_i - r) + r) ≤ |ParamIdx n r|`. -/
theorem proposition_12_general [Infinite K] [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) +
      ((∑ i, (n i * (n i - r) + r) : ℕ) : WithBot ℕ∞) ≤
      ((Fintype.card (ParamIdx n r) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
  have himg := lemma_10_general (K := K) hι n r hr
  have hdim_eq :
      @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r} _ =
        @topologicalKrullDim
          {T // T ∈ (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) ''
            {v : ParamIdx n r → K | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0}} _ :=
    (Homeomorph.setCongr himg.symm).isHomeomorph.topologicalKrullDim_eq
  rw [hdim_eq, ← Nat.card_eq_fintype_card]
  exact AlgebraicGeometry.topologicalKrullDim_image_poly_basicOpen_add_le_of_fiber_ge
    (subrankMapPoly K n r) (paramOpenPoly_ne_zero K n r hr)
    fun T hT ↦ card_blockIdx_le_fiber_dim hr hT

private lemma withBot_enat_add_le_nat_ne_top {a b : ℕ}
    (h : ((⊤ : ℕ∞) : WithBot ℕ∞) + (a : WithBot ℕ∞) ≤ (b : WithBot ℕ∞)) : False := by
  have h' : ((⊤ : ℕ∞) + (a : ℕ∞)) ≤ (b : ℕ∞) := WithBot.coe_le_coe.1 h
  rw [top_add] at h'
  exact ENat.natCast_ne_top b (top_unique h')

/-- **Proposition 12 (simplified higher-order form)**:
`dim(C_r) + r^k + (k - 1) r ≤ ∏ n_i + r ∑ n_i`. -/
theorem proposition_12_general_simplified [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) +
      ((r ^ Fintype.card ι + (Fintype.card ι - 1) * r : ℕ) : WithBot ℕ∞) ≤
      (((∏ i, n i) + r * (∑ i, n i) : ℕ) : WithBot ℕ∞) := by
  classical
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hraw := proposition_12_general (K := K) hι n r hr
  have hcardP := card_paramIdx_add n r hr
  have hsumB : (∑ i, (n i * (n i - r) + r)) + r * (∑ i, n i) =
      (∑ i, n i ^ 2) + Fintype.card ι * r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt (i : ι) : n i * (n i - r) + r + r * n i = n i ^ 2 + r := by
      have hmul : n i * (n i - r) + n i * r = n i * n i := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (hr i)]
      have hsq : n i ^ 2 = n i * n i := sq (n i)
      rw [mul_comm r (n i)]
      omega
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  generalize hd :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K n r}
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) = d at hraw ⊢
  rcases eq_or_ne d ⊥ with rfl | hnbot
  · simp
  · lift d to ℕ∞ using hnbot with e
    cases e with
    | top => exact (withBot_enat_add_le_nat_ne_top hraw).elim
    | coe m =>
      have hm_le : m + ∑ i, (n i * (n i - r) + r) ≤ Fintype.card (ParamIdx n r) := by
        have h' : ((m + ∑ i, (n i * (n i - r) + r) : ℕ) : ℕ∞) ≤
            ((Fintype.card (ParamIdx n r) : ℕ) : ℕ∞) := by
          simpa [Nat.cast_add] using WithBot.coe_le_coe.1 hraw
        exact Nat.cast_le.1 h'
      have hk1 : (Fintype.card ι - 1) * r + r = Fintype.card ι * r := by
        calc
          (Fintype.card ι - 1) * r + r = (Fintype.card ι - 1 + 1) * r := by ring
          _ = Fintype.card ι * r := by rw [Nat.sub_add_cancel (by omega)]
      have hnat : m + (r ^ Fintype.card ι + (Fintype.card ι - 1) * r) ≤
          (∏ i, n i) + r * (∑ i, n i) := by omega
      have hcast : ((m + (r ^ Fintype.card ι + (Fintype.card ι - 1) * r) : ℕ) : WithBot ℕ∞) ≤
          (((∏ i, n i) + r * (∑ i, n i) : ℕ) : WithBot ℕ∞) := by exact_mod_cast hnat
      simpa [Nat.cast_add] using hcast

/-- **Proposition 12 (3-tensor version)**: over an infinite field `K`, for `r ≤ n`,
`dim(C_r) + (r^3 + 2r) ≤ n^3 + 3nr`. -/
theorem proposition_12 [Infinite K] (n r : ℕ) (hr : r ≤ n) :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K (threeDims n n n) r}
        (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) +
      ((r ^ 3 + 2 * r : ℕ) : WithBot ℕ∞) ≤
      ((n ^ 3 + 3 * n * r : ℕ) : WithBot ℕ∞) := by
  have h := proposition_12_general_simplified (K := K) (by decide : 2 ≤ Fintype.card (Fin 3))
    (threeDims n n n) r (threeDims_le_of_le hr)
  have hprod : ∏ i : Fin 3, threeDims n n n i = n ^ 3 := by rw [prod_threeDims]; ring
  have hsum : ∑ i : Fin 3, threeDims n n n i = 3 * n := by
    rw [Fin.sum_univ_three]
    change n + n + n = 3 * n
    ring
  rw [hprod, hsum, Fintype.card_fin] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- **Proposition 12 (integer form)**: `dim(C_r) ≤ n^3 - r (r^2 - 3n + 2)` in `ℤ`. -/
theorem proposition_12_int [Infinite K] (n r : ℕ) (hr : r ≤ n) :
    (((@topologicalKrullDim {T // T ∈ coordSubrankLocus K (threeDims n n n) r}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K _))).unbotD 0).toNat : ℤ) ≤
      (n : ℤ) ^ 3 - (r : ℤ) * ((r : ℤ) ^ 2 - 3 * (n : ℤ) + 2) := by
  have h := proposition_12 (K := K) n r hr
  generalize hd :
    @topologicalKrullDim {T // T ∈ coordSubrankLocus K (threeDims n n n) r}
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K _)) = d at h ⊢
  rcases eq_or_ne d ⊥ with rfl | hnbot
  · rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have : (r : ℤ) ≤ (n : ℤ) := by exact_mod_cast hr
      have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hrpos
      have hnn : (0 : ℤ) ≤ (n : ℤ) ^ 3 - (r : ℤ) * ((r : ℤ) ^ 2 - 3 * (n : ℤ) + 2) := by
        have : (n : ℤ) ^ 3 - (r : ℤ) * ((r : ℤ) ^ 2 - 3 * (n : ℤ) + 2) =
            ((n : ℤ) - (r : ℤ)) * ((n : ℤ) ^ 2 + (n : ℤ) * (r : ℤ) + (r : ℤ) ^ 2) +
              (r : ℤ) * (3 * (n : ℤ) - 2) := by ring
        have ht1 : (0 : ℤ) ≤
            ((n : ℤ) - (r : ℤ)) * ((n : ℤ) ^ 2 + (n : ℤ) * (r : ℤ) + (r : ℤ) ^ 2) :=
          mul_nonneg (by linarith) (by positivity)
        have ht2 : (0 : ℤ) ≤ (r : ℤ) * (3 * (n : ℤ) - 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      simpa using hnn
  · lift d to ℕ∞ using hnbot with e
    cases e with
    | top => exact (withBot_enat_add_le_nat_ne_top h).elim
    | coe m =>
      have hm_le : m + (r ^ 3 + 2 * r) ≤ n ^ 3 + 3 * n * r := by
        have h' : ((m + (r ^ 3 + 2 * r) : ℕ) : ℕ∞) ≤ ((n ^ 3 + 3 * n * r : ℕ) : ℕ∞) := by
          simpa [Nat.cast_add] using WithBot.coe_le_coe.1 h
        exact Nat.cast_le.1 h'
      have : (m : ℤ) + ((r : ℤ) ^ 3 + 2 * (r : ℤ)) ≤
          (n : ℤ) ^ 3 + 3 * (n : ℤ) * (r : ℤ) := by exact_mod_cast hm_le
      simp only [WithBot.unbotD_coe, ENat.toNat_natCast]
      linarith

end Proposition12

/-! ### Theorems 5 and 2: Upper bounds on generic subrank -/

section Theorems5And2

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **Theorem 5 (natural-number inequality)**: over an algebraically closed field `K`, for `k ≥ 2`
and `n : Fin k → ℕ`, if `1 ≤ genericSubrank K n`, then
`Q(n_1, ..., n_k)^{k - 1} + (k - 1) ≤ ∑ i, n_i`. -/
theorem theorem_5_nat {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hpos : 1 ≤ genericSubrank K n) :
    (genericSubrank K n) ^ (k - 1) + (k - 1) ≤ ∑ i, n i := by
  have hk_card : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  set t := genericSubrank K n
  have hdim_eq := topologicalKrullDim_coordSubrankLocus_genericSubrank (K := K) hk_card n
  have hdim_le := proposition_12_general_simplified (K := K) hk_card n t
    (fun i ↦ genericSubrank_le_dim hk_card n i)
  rw [hdim_eq, Fintype.card_fin] at hdim_le
  have hnat : (∏ i, n i) + (t ^ k + (k - 1) * t) ≤ (∏ i, n i) + t * (∑ i, n i) := by
    have h' : (((∏ i, n i) + (t ^ k + (k - 1) * t) : ℕ) : ℕ∞) ≤
        (((∏ i, n i) + t * (∑ i, n i) : ℕ) : ℕ∞) := by
      simpa [Nat.cast_add] using WithBot.coe_le_coe.1 hdim_le
    exact Nat.cast_le.1 h'
  have hmul : t * (t ^ (k - 1) + (k - 1)) ≤ t * (∑ i, n i) := by
    have hpow : t ^ k = t * t ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h1 : t ^ k + (k - 1) * t ≤ t * (∑ i, n i) := by omega
    rw [hpow, mul_comm (k - 1) t, ← mul_add] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Theorem 5**: over an algebraically closed field `K`, for `k ≥ 2` and positive dimensions
`n : Fin k → ℕ`, `Q(n_1, ..., n_k) ≤ (∑_{i=1}^k n_i - (k - 1))^{1 / (k - 1)}`. -/
theorem theorem_5 {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (genericSubrank K n : ℝ) ≤
      ((∑ i, (n i : ℝ)) - ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by
  have hsum_ge : k ≤ ∑ i : Fin k, n i := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, n i := Finset.sum_le_sum fun i _ ↦ hn i
  have hbase_nonneg : (0 : ℝ) ≤ (∑ i, (n i : ℝ)) - ((k : ℝ) - 1) := by
    have hsum_r : (k : ℝ) ≤ ∑ i : Fin k, (n i : ℝ) := by exact_mod_cast hsum_ge
    linarith
  rcases Nat.eq_zero_or_pos (genericSubrank K n) with ht0 | hpos
  · rw [ht0, Nat.cast_zero]
    exact Real.rpow_nonneg hbase_nonneg _
  · have hnat := theorem_5_nat (K := K) hk n hpos
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hreal : (genericSubrank K n : ℝ) ^ (k - 1) ≤ (∑ i, (n i : ℝ)) - ((k : ℝ) - 1) := by
      have h1 : ((genericSubrank K n : ℝ) ^ (k - 1)) + ((k - 1 : ℕ) : ℝ) ≤
          ∑ i : Fin k, (n i : ℝ) := by exact_mod_cast hnat
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hpow_le := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (genericSubrank K n : ℝ) ^ (k - 1))
      hreal (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) - 1))
    rw [← Real.rpow_natCast, hk1_cast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one] at hpow_le
    exact hpow_le

/-- **Theorem 5 (`ℕ`-subtraction form)**:
`Q(n_1, ..., n_k) ≤ ((∑ i, n_i - (k - 1) : ℕ) : ℝ) ^ (1 / (k - 1 : ℕ))`. -/
theorem theorem_5_natSub {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (genericSubrank K n : ℝ) ≤
      (((∑ i, n i) - (k - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  have hsum_ge : k - 1 ≤ ∑ i : Fin k, n i := by
    calc k - 1 ≤ k := Nat.sub_le k 1
      _ = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, n i := Finset.sum_le_sum fun i _ ↦ hn i
  have hbase : (((∑ i, n i) - (k - 1) : ℕ) : ℝ) = (∑ i, (n i : ℝ)) - ((k : ℝ) - 1) := by
    rw [Nat.cast_sub hsum_ge, Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hexp : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hbase, hexp]
  exact theorem_5 hk n hn

/-- **Theorem 2 (real square-root form)**: for every `n : ℕ`, `Q(n, n, n) ≤ √(3n - 2)`. -/
theorem theorem_2_real (n : ℕ) :
    (genericSubrank K (cubeDims 3 n) : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) := by
  rcases Nat.eq_zero_or_pos (genericSubrank K (cubeDims 3 n)) with ht0 | hpos
  · rw [ht0, Nat.cast_zero]
    exact Real.sqrt_nonneg _
  · have hnat := theorem_5_nat (K := K) (by decide : 2 ≤ 3) (cubeDims 3 n) hpos
    have hsum : ∑ i : Fin 3, cubeDims 3 n i = 3 * n := by
      rw [Fin.sum_univ_three]
      change n + n + n = 3 * n
      ring
    rw [hsum] at hnat
    have hsq : (genericSubrank K (cubeDims 3 n) : ℝ) ^ 2 ≤ 3 * (n : ℝ) - 2 := by
      have h1 : (genericSubrank K (cubeDims 3 n) : ℝ) ^ 2 + 2 ≤ 3 * (n : ℝ) := by
        exact_mod_cast hnat
      linarith
    exact Real.le_sqrt_of_sq_le hsq

/-- **Theorem 2**: over an algebraically closed field `K`, for every `n : ℕ`,
`Q(n, n, n) ≤ ⌊√(3n - 2)⌋`. -/
theorem theorem_2 (n : ℕ) :
    genericSubrank K (cubeDims 3 n) ≤ Nat.floor (Real.sqrt (3 * (n : ℝ) - 2)) :=
  Nat.le_floor (theorem_2_real n)

end Theorems5And2

end Papers.lipics_ccc_2022_9
