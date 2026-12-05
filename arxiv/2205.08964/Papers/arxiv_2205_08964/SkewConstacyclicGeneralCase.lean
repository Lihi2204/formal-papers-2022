module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.CompTypeclasses
public import Papers.arxiv_2205_08964.RingAutomorphisms
public import Papers.arxiv_2205_08964.RingCodeDecomposition
public import Papers.arxiv_2205_08964.SkewConstacyclicOverField

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FinCases

/-!
# General and Idempotent-Permuting Skew Constacyclic Codes over Product Rings

Formalization of Sections 4.2 and 4.3 (`CodeoverR.tex`, lines 443–559) of Ying Zhao,
*"Skew constacyclic codes over a class of finite commutative semisimple rings"*,
`arXiv:2205.08964v1` (`https://arxiv.org/abs/2205.08964`).

## Main declarations

- **General componentwise characterization (Section 4.3)**:
  `Papers.arxiv_2205_08964.skewConstacyclicShiftSemilinear`,
  `Papers.arxiv_2205_08964.skewConstacyclicShiftSemilinear_def`,
  `Papers.arxiv_2205_08964.skewConstacyclicShiftSemilinear_apply`,
  `Papers.arxiv_2205_08964.skewConstacyclicShiftSemilinear_injective`,
  `Papers.arxiv_2205_08964.skewConstacyclicShift_ring_smul_ringIdemp`,
  `Papers.arxiv_2205_08964.skewConstacyclicShift_ring_eq_sum`,
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_iff_forall_componentCode`,
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_iff_map_componentCode`,
  `Papers.arxiv_2205_08964.isSkewCyclicCode_iff_forall_componentCode`,
  `Papers.arxiv_2205_08964.isSkewCyclicCode_iff_map_componentCode`,
  `Papers.arxiv_2205_08964.isQuasiCyclicCode_componentCode_of_mem_autSubgroupG2`.
- **Cyclic idempotent-permutation automorphism `θ ∈ G₂` (Section 4.2)**:
  `Papers.arxiv_2205_08964.cycleShiftAut`,
  `Papers.arxiv_2205_08964.cycleShiftAut_def`,
  `Papers.arxiv_2205_08964.cycleShiftAut_apply`,
  `Papers.arxiv_2205_08964.mem_autSubgroupG2_cycleShiftAut`,
  `Papers.arxiv_2205_08964.permOfRingAut_cycleShiftAut`,
  `Papers.arxiv_2205_08964.ringAutComponent_cycleShiftAut`,
  `Papers.arxiv_2205_08964.cycleShiftAut_ringIdemp`,
  `Papers.arxiv_2205_08964.iterate_skewConstacyclicShift_cycleShiftAut`,
  `Papers.arxiv_2205_08964.iterate_skewConstacyclicShiftEquiv_cycleShiftAut`.
- **Quasi-cyclic reduction for arbitrary `(t, n)` (Theorem 4.9)**:
  `Papers.arxiv_2205_08964.isSkewCyclicCode_cycleShiftAut_iff_gcd`,
  `Papers.arxiv_2205_08964.componentCode_add_mul_gcd_eq_of_isSkewCyclicCode`,
  `Papers.arxiv_2205_08964.isSkewCyclicCode_cycleShiftAut_iff_gcd_periodic`,
  `Papers.arxiv_2205_08964.skewCyclicCodeCycleShiftEquivQuasiCyclic`,
  `Papers.arxiv_2205_08964.skewCyclicCodeCycleShiftEquivQuasiCyclic_apply`,
  `Papers.arxiv_2205_08964.skewCyclicCodeCycleShiftEquivQuasiCyclic_symm_apply`,
  `Papers.arxiv_2205_08964.card_isSkewCyclicCode_cycleShiftAut_eq_card_quasiCyclic`.
- **Coprime case `(t, n) = 1` (Theorem 4.7 `\label{thm:specialcase}`, Corollary 4.8
  `\label{cor:specialcase_coprime}`)**:
  `Papers.arxiv_2205_08964.isSkewCyclicCode_cycleShiftAut_iff_coprime`,
  `Papers.arxiv_2205_08964.isSkewCyclicCode_cycleShiftAut_iff_pairwise_eq_of_coprime`,
  `Papers.arxiv_2205_08964.isSkewCyclicCode_cycleShiftAut_iff_one_le_of_coprime`,
  `Papers.arxiv_2205_08964.isCyclicCode_of_isSkewCyclicCode_cycleShiftAut_of_coprime`,
  `Papers.arxiv_2205_08964.isSkewCyclicCode_cycleShiftAut_euclideanDual_of_coprime`,
  `Papers.arxiv_2205_08964.isSelfDual_iff_componentCode_zero_of_coprime`,
  `Papers.arxiv_2205_08964.skewCyclicCodeCycleShiftEquivCyclic_of_coprime`,
  `Papers.arxiv_2205_08964.skewCyclicCodeCycleShiftEquivCyclic_of_coprime_apply`,
  `Papers.arxiv_2205_08964.skewCyclicCodeCycleShiftEquivCyclic_of_coprime_symm_apply`,
  `Papers.arxiv_2205_08964.card_isSkewCyclicCode_cycleShiftAut_of_coprime`,
  `Papers.arxiv_2205_08964.card_isSkewCyclicCode_cycleShiftAut_eq_prod_of_coprime`,
  `Papers.arxiv_2205_08964.skewCyclic_cycleShiftAut_witness`.

## Source correspondence

- `CodeoverR.tex` (`arXiv:2205.08964v1`):
  - Section 4.3 (`CodeoverR.tex`, lines 525–559): Theorem 4.10 `\label{thm:Generalcase}`
    (`isSkewConstacyclicCode_iff_forall_componentCode`,
    `isSkewConstacyclicCode_iff_map_componentCode`), Theorem 4.11 and Remark 4.3 `θ`-cyclic
    specialization (`isSkewCyclicCode_iff_forall_componentCode`,
    `isSkewCyclicCode_iff_map_componentCode`), and prose at line 523
    (`isQuasiCyclicCode_componentCode_of_mem_autSubgroupG2`).
  - Section 4.2 (`CodeoverR.tex`, lines 443–523): automorphism `θ ∈ G₂` (`cycleShiftAut`),
    Theorem 4.7 `\label{thm:specialcase}` (`isSkewCyclicCode_cycleShiftAut_iff_coprime`),
    Remark 4.2 at line 482 (`isCyclicCode_of_isSkewCyclicCode_cycleShiftAut_of_coprime`),
    Corollary 4.8 `\label{cor:specialcase_coprime}`
    (`isSkewCyclicCode_cycleShiftAut_euclideanDual_of_coprime`,
    `isSelfDual_iff_componentCode_zero_of_coprime`,
    `card_isSkewCyclicCode_cycleShiftAut_of_coprime`,
    `card_isSkewCyclicCode_cycleShiftAut_eq_prod_of_coprime`), and Theorem 4.9
    `\label{thm:generalcase}` (`isSkewCyclicCode_cycleShiftAut_iff_gcd`,
    `componentCode_add_mul_gcd_eq_of_isSkewCyclicCode`,
    `skewCyclicCodeCycleShiftEquivQuasiCyclic`,
    `card_isSkewCyclicCode_cycleShiftAut_eq_card_quasiCyclic`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Polynomial TauCeti

/-! ### 1. General componentwise action of `θ`-`λ`-shifts (Section 4.3) -/

section GeneralComponentAction

/-- The `(θ, λ)`-constacyclic shift on `Fin n → F` viewed as a `θ`-semilinear endomorphism. -/
def skewConstacyclicShiftSemilinear (F : Type*) [Field F] (n : ℕ) (θ : F ≃+* F) (lam : F) :
    (Fin n → F) →ₛₗ[(θ : F →+* F)] (Fin n → F) where
  toFun := skewConstacyclicShift F n θ lam
  map_add' := (skewConstacyclicShift F n θ lam).map_add'
  map_smul' c v := skewConstacyclicShift_smul n θ lam c v

/-- Definitional unfolding of `skewConstacyclicShiftSemilinear`. -/
theorem skewConstacyclicShiftSemilinear_def (F : Type*) [Field F] (n : ℕ) (θ : F ≃+* F)
    (lam : F) :
    skewConstacyclicShiftSemilinear F n θ lam =
      { toFun := skewConstacyclicShift F n θ lam
        map_add' := (skewConstacyclicShift F n θ lam).map_add'
        map_smul' := fun c v ↦ skewConstacyclicShift_smul n θ lam c v } :=
  rfl

/-- Evaluation of `skewConstacyclicShiftSemilinear` on a vector `v : Fin n → F`. -/
@[simp, grind =]
theorem skewConstacyclicShiftSemilinear_apply (F : Type*) [Field F] (n : ℕ) (θ : F ≃+* F)
    (lam : F) (v : Fin n → F) :
    skewConstacyclicShiftSemilinear F n θ lam v = skewConstacyclicShift F n θ lam v :=
  rfl

/-- When `lam` is a unit, `skewConstacyclicShiftSemilinear F n θ (lam : F)` is injective. -/
theorem skewConstacyclicShiftSemilinear_injective (F : Type*) [Field F] (n : ℕ) (θ : F ≃+* F)
    (lam : Fˣ) :
    Function.Injective (skewConstacyclicShiftSemilinear F n θ (lam : F)) :=
  (skewConstacyclicShiftEquiv F n θ lam).injective

private lemma ringAut_smul_ringIdemp_apply {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (c : F) (j k : Fin t) :
    (θ : (Fin t → F) →+* (Fin t → F)) (c • ringIdemp F t j) k =
      (ringAutComponent F t θ j : F →+* F) c * ringIdemp F t (permOfRingAut F t θ j) k := by
  change θ (c • ringIdemp F t j) k =
    ringAutComponent F t θ j c * ringIdemp F t (permOfRingAut F t θ j) k
  rw [ringAut_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = permOfRingAut F t θ j
  · subst hk
    simp only [Equiv.symm_apply_apply, ringIdemp_self, mul_one]
  · have hne : (permOfRingAut F t θ).symm k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq _).mp h)
    simp only [ringIdemp_ne F t hne, ringIdemp_ne F t hk, mul_zero, map_zero]

/-- Action of the ring `(θ, λ)`-constacyclic shift on a component codeword `v • e_j`. -/
theorem skewConstacyclicShift_ring_smul_ringIdemp {F : Type*} [Field F] {t n : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (lam : (Fin t → F)ˣ) (j : Fin t) (v : Fin n → F) :
    skewConstacyclicShift (Fin t → F) n θ (lam : Fin t → F) (fun i ↦ v i • ringIdemp F t j) =
      fun i ↦
        skewConstacyclicShift F n (ringAutComponent F t θ j)
          (MulEquiv.piUnits lam (permOfRingAut F t θ j) : F) v i •
          ringIdemp F t (permOfRingAut F t θ j) := by
  ext i k
  rw [skewConstacyclicShift_apply, Pi.smul_apply, smul_eq_mul, skewConstacyclicShift_apply]
  split_ifs with hi
  · rw [Pi.mul_apply, ringAut_smul_ringIdemp_apply, ringIdemp_apply]
    split_ifs with hk
    · subst hk
      rw [mul_one, mul_one]
      rfl
    · rw [mul_zero, mul_zero, mul_zero]
  · rw [ringAut_smul_ringIdemp_apply]

/-- Componentwise decomposition of the ring `(θ, λ)`-constacyclic shift on `Fin n → (Fin t → F)`.
-/
theorem skewConstacyclicShift_ring_eq_sum {F : Type*} [Field F] {t n : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (lam : (Fin t → F)ˣ) (x : Fin n → (Fin t → F)) :
    skewConstacyclicShift (Fin t → F) n θ (lam : Fin t → F) x =
      ∑ j : Fin t, fun i ↦
        skewConstacyclicShift F n (ringAutComponent F t θ j)
          (MulEquiv.piUnits lam (permOfRingAut F t θ j) : F) (fun i' ↦ x i' j) i •
          ringIdemp F t (permOfRingAut F t θ j) := by
  have hx : x = ∑ j : Fin t, fun i ↦ x i j • ringIdemp F t j := by
    ext i k
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [Pi.smul_apply, smul_eq_mul, ringIdemp_self, mul_one]
    · intro j _ hj
      simp only [Pi.smul_apply, smul_eq_mul, ringIdemp_ne F t hj.symm, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    skewConstacyclicShift_ring_smul_ringIdemp θ lam j (fun i' ↦ x i' j)

private lemma mem_componentCode_iff_ringIdemp {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) (j : Fin t) (v : Fin n → F) :
    v ∈ componentCode C j ↔ (fun i ↦ v i • ringIdemp F t j) ∈ C := by
  rw [mem_componentCode_iff, ringIdemp_def]

private lemma finrank_le_finrank_map_semilinear {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {σ : F →+* F} [RingHomSurjective σ]
    (f : V →ₛₗ[σ] V) (hf : Function.Injective f) (W : Submodule F V) :
    Module.finrank F W ≤ Module.finrank F (W.map f) := by
  let k := Module.finrank F W
  let b : Module.Basis (Fin k) F W := Module.finBasis F W
  have hg : LinearIndependent F (fun i : Fin k ↦
      (⟨f (b i), Submodule.mem_map_of_mem (b i).2⟩ : W.map f)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have haV : (∑ j : Fin k, a j • f (b j : V)) = 0 := by
      have hcoe := congrArg Subtype.val ha
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at hcoe
      simpa only [SetLike.val_smul] using hcoe
    choose s hs using fun j : Fin k ↦ RingHom.surjective σ (a j)
    have hsum : f (∑ j : Fin k, s j • (b j : V)) = 0 := by
      rw [map_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [map_smulₛₗ, hs j]).trans haV
    have hW : (∑ j : Fin k, s j • b j) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simpa only [SetLike.val_smul] using hf (hsum.trans (map_zero f).symm)
    rw [← hs i, (Fintype.linearIndependent_iff.mp b.linearIndependent) s hW i, map_zero]
  simpa only [k, Fintype.card_fin] using hg.fintype_card_le_finrank

/-- Pointwise componentwise characterization of `θ`-`λ`-cyclic codes over `Fin t → F`:
`C` is `θ`-`λ`-cyclic if and only if each `j`-th component code is mapped into the
`permOfRingAut F t θ j`-th component code by the `(ψ_j, λ_{π(j)})`-shift. -/
theorem isSkewConstacyclicCode_iff_forall_componentCode {F : Type*} [Field F] {t n : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (lam : (Fin t → F)ˣ)
    (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewConstacyclicCode θ lam C ↔
      ∀ j : Fin t, ∀ v ∈ componentCode C j,
        skewConstacyclicShift F n (ringAutComponent F t θ j)
          (MulEquiv.piUnits lam (permOfRingAut F t θ j) : F) v ∈
          componentCode C (permOfRingAut F t θ j) := by
  rw [isSkewConstacyclicCode_iff]
  constructor
  · intro hC j v hv
    rw [mem_componentCode_iff_ringIdemp] at hv ⊢
    rw [← skewConstacyclicShift_ring_smul_ringIdemp θ lam j v]
    exact hC _ hv
  · intro hcomp x hx
    rw [skewConstacyclicShift_ring_eq_sum θ lam x]
    refine C.sum_mem fun j _ ↦ ?_
    rw [← mem_componentCode_iff_ringIdemp]
    exact hcomp j _ ((mem_componentCode_iff_exists C j _).mpr ⟨x, hx, fun _ ↦ rfl⟩)

/-- Submodule-image characterization of `θ`-`λ`-cyclic codes over `Fin t → F`:
`C` is `θ`-`λ`-cyclic if and only if
`ρ_{ψ_j, λ_{π(j)}}(componentCode C j) = componentCode C (π j)` for every `j : Fin t`. -/
theorem isSkewConstacyclicCode_iff_map_componentCode {F : Type*} [Field F] {t n : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (lam : (Fin t → F)ˣ)
    (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewConstacyclicCode θ lam C ↔
      ∀ j : Fin t,
        Submodule.map
          (skewConstacyclicShiftSemilinear F n (ringAutComponent F t θ j)
            (MulEquiv.piUnits lam (permOfRingAut F t θ j) : F))
          (componentCode C j) =
          componentCode C (permOfRingAut F t θ j) := by
  rw [isSkewConstacyclicCode_iff_forall_componentCode]
  let π := permOfRingAut F t θ
  let T (j : Fin t) :
      (Fin n → F) →ₛₗ[(ringAutComponent F t θ j : F →+* F)] (Fin n → F) :=
    skewConstacyclicShiftSemilinear F n (ringAutComponent F t θ j)
      (MulEquiv.piUnits lam (π j) : F)
  refine ⟨fun h j ↦ ?_, fun h j v hv ↦ h j ▸ Submodule.mem_map_of_mem hv⟩
  have hle : ∀ k : Fin t, (componentCode C k).map (T k) ≤ componentCode C (π k) :=
    fun k ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦ h k v hv
  have hstep : ∀ k : Fin t,
      Module.finrank F (componentCode C k) ≤ Module.finrank F (componentCode C (π k)) :=
    fun k ↦ le_trans (finrank_le_finrank_map_semilinear (T k)
      (skewConstacyclicShiftSemilinear_injective F n _ _) (componentCode C k))
      (Submodule.finrank_mono (hle k))
  have hiter : ∀ (m : ℕ) (k : Fin t),
      Module.finrank F (componentCode C k) ≤ Module.finrank F (componentCode C ((π ^ m) k)) := by
    intro m
    induction m with
    | zero =>
      intro k
      rw [pow_zero, Equiv.Perm.one_apply]
    | succ m ih =>
      intro k
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact le_trans (hstep k) (ih (π k))
  have hcycle : (π ^ (orderOf π - 1)) (π j) = j := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos π),
      pow_orderOf_eq_one, Equiv.Perm.one_apply]
  refine Submodule.eq_of_le_of_finrank_eq (hle j) (le_antisymm (Submodule.finrank_mono (hle j)) ?_)
  have hback := hiter (orderOf π - 1) (π j)
  rw [hcycle] at hback
  exact le_trans hback (finrank_le_finrank_map_semilinear (T j)
    (skewConstacyclicShiftSemilinear_injective F n _ _) (componentCode C j))

/-- Pointwise componentwise characterization of `θ`-cyclic codes over `Fin t → F`. -/
theorem isSkewCyclicCode_iff_forall_componentCode {F : Type*} [Field F] {t n : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewCyclicCode θ C ↔
      ∀ j : Fin t, ∀ v ∈ componentCode C j,
        skewConstacyclicShift F n (ringAutComponent F t θ j) 1 v ∈
          componentCode C (permOfRingAut F t θ j) := by
  have h := isSkewConstacyclicCode_iff_forall_componentCode θ 1 C
  rw [isSkewConstacyclicCode_iff] at h
  rw [isSkewCyclicCode_iff]
  simpa only [map_one, Pi.one_apply, Units.val_one] using h

/-- Submodule-image characterization of `θ`-cyclic codes over `Fin t → F`:
`C` is `θ`-cyclic if and only if
`ρ_{ψ_j}(componentCode C j) = componentCode C (π j)` for every `j : Fin t`. -/
theorem isSkewCyclicCode_iff_map_componentCode {F : Type*} [Field F] {t n : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewCyclicCode θ C ↔
      ∀ j : Fin t,
        Submodule.map
          (skewConstacyclicShiftSemilinear F n (ringAutComponent F t θ j) 1)
          (componentCode C j) =
          componentCode C (permOfRingAut F t θ j) := by
  have h := isSkewConstacyclicCode_iff_map_componentCode θ 1 C
  rw [isSkewConstacyclicCode_iff] at h
  rw [isSkewCyclicCode_iff]
  simpa only [map_one, Pi.one_apply, Units.val_one] using h

private lemma skewConstacyclicShiftSemilinear_refl_one (F : Type*) [Field F] (n : ℕ) :
    skewConstacyclicShiftSemilinear F n (RingEquiv.refl F) 1 = cyclicShift F n := by
  ext v i
  simp only [skewConstacyclicShiftSemilinear_apply, skewConstacyclicShift_apply, one_mul, ite_self]
  rfl

private lemma bezout_nat_mul_eq_gcd_add (m n : ℕ) (hm_pos : 0 < m) (hn_pos : 0 < n) :
    ∃ a b : ℕ, a * m = Nat.gcd m n + b * n := by
  have hbez : (Nat.gcd m n : ℤ) = (m : ℤ) * Int.gcdA m n + (n : ℤ) * Int.gcdB m n :=
    Int.gcd_eq_gcd_ab m n
  let k : ℤ := ((Int.gcdA m n).natAbs : ℤ) + ((Int.gcdB m n).natAbs : ℤ) + 1
  have hm1 : (1 : ℤ) ≤ m := Int.ofNat_le.mpr hm_pos
  have hn1 : (1 : ℤ) ≤ n := Int.ofNat_le.mpr hn_pos
  have hkA : |Int.gcdA m n| ≤ k := by dsimp only [k]; rw [← Int.natCast_natAbs]; omega
  have hkB : |Int.gcdB m n| ≤ k := by dsimp only [k]; rw [← Int.natCast_natAbs]; omega
  have ha_nonneg : 0 ≤ Int.gcdA m n + k * (n : ℤ) := by
    have h1 : -Int.gcdA m n ≤ k * (n : ℤ) :=
      calc -Int.gcdA m n ≤ |Int.gcdA m n| := neg_le_abs _
        _ ≤ k := hkA
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * (n : ℤ) := mul_le_mul_of_nonneg_left hn1 (by omega)
    omega
  have hb_nonneg : 0 ≤ k * (m : ℤ) - Int.gcdB m n := by
    have h1 : Int.gcdB m n ≤ k * (m : ℤ) :=
      calc Int.gcdB m n ≤ |Int.gcdB m n| := le_abs_self _
        _ ≤ k := hkB
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * (m : ℤ) := mul_le_mul_of_nonneg_left hm1 (by omega)
    omega
  refine ⟨(Int.gcdA m n + k * (n : ℤ)).toNat, (k * (m : ℤ) - Int.gcdB m n).toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg ha_nonneg, Int.toNat_of_nonneg hb_nonneg]
  linear_combination -hbez

private lemma isQuasiCyclicCode_gcd_of_pow_mem {F : Type*} [Field F] {n m : ℕ}
    (hm_pos : 0 < m) (hn_pos : 0 < n) {D : LinearCode F (Fin n)}
    (hm : ∀ v ∈ D, ((cyclicShiftEquiv F n) ^ m) v ∈ D) :
    IsQuasiCyclicCode (Nat.gcd m n) D := by
  have ham : ∀ (a : ℕ) (u : Fin n → F), u ∈ D → ((cyclicShiftEquiv F n) ^ (a * m)) u ∈ D := by
    intro a
    induction a with
    | zero =>
      intro u hu
      rw [zero_mul, pow_zero]
      exact hu
    | succ a ih =>
      intro u hu
      rw [Nat.succ_mul, pow_add, mul_apply_eq_comp]
      exact ih ((cyclicShiftEquiv F n ^ m) u) (hm u hu)
  intro v hv
  obtain ⟨a, b, hab⟩ := bezout_nat_mul_eq_gcd_add m n hm_pos hn_pos
  have hmem := ham a v hv
  rw [hab, add_comm (Nat.gcd m n) (b * n), pow_add, mul_apply_eq_comp] at hmem
  have hbn : ((cyclicShiftEquiv F n) ^ (b * n)) (((cyclicShiftEquiv F n) ^ Nat.gcd m n) v) =
      ((cyclicShiftEquiv F n) ^ Nat.gcd m n) v := by
    rw [mul_comm b n, pow_mul, cyclicShiftEquiv_pow_self, one_pow]; rfl
  rwa [hbn] at hmem

/-- For any `θ ∈ autSubgroupG2 F t` and `n ≠ 0`, every component code of a `θ`-cyclic code
over `Fin t → F` is quasi-cyclic of index `Nat.gcd (orderOf (permOfRingAut F t θ)) n`. -/
theorem isQuasiCyclicCode_componentCode_of_mem_autSubgroupG2 {F : Type*} [Field F] {t n : ℕ}
    [NeZero n] {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG2 F t)
    {C : LinearCode (Fin t → F) (Fin n)} (hC : IsSkewCyclicCode θ C) (j : Fin t) :
    IsQuasiCyclicCode (Nat.gcd (orderOf (permOfRingAut F t θ)) n) (componentCode C j) := by
  have hcomp := (mem_autSubgroupG2_iff θ).mp hθ
  have hmap := (isSkewCyclicCode_iff_map_componentCode θ C).mp hC
  let π := permOfRingAut F t θ
  have hshift :
      ∀ k : Fin t, ∀ v ∈ componentCode C k, cyclicShift F n v ∈ componentCode C (π k) := by
    intro k v hv
    rw [← hmap k, hcomp k, skewConstacyclicShiftSemilinear_refl_one]
    exact Submodule.mem_map_of_mem hv
  have hiter : ∀ (m : ℕ) (k : Fin t), ∀ v ∈ componentCode C k,
      ((cyclicShiftEquiv F n) ^ m) v ∈ componentCode C ((π ^ m) k) := by
    intro m
    induction m with
    | zero =>
      intro k v hv
      rw [pow_zero, Equiv.Perm.one_apply]
      exact hv
    | succ m ih =>
      intro k v hv
      have h1 : ((cyclicShiftEquiv F n) ^ (m + 1)) v =
          cyclicShiftEquiv F n (((cyclicShiftEquiv F n) ^ m) v) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [h1, pow_succ', Equiv.Perm.mul_apply]
      exact hshift _ _ (ih k v hv)
  refine isQuasiCyclicCode_gcd_of_pow_mem (orderOf_pos π) (NeZero.pos n) fun v hv ↦ ?_
  have hpow := hiter (orderOf π) j v hv
  rwa [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hpow

end GeneralComponentAction

/-! ### 2. Cyclic idempotent-permutation automorphism `θ ∈ G₂` (Section 4.2) -/

section CycleShiftAut

/-- The ring automorphism of `Fin t → F` acting trivially on `F · 1` and cyclically
permuting the standard basis idempotents via `cyclicShiftPerm t`. -/
def cycleShiftAut (F : Type*) [Field F] (t : ℕ) : (Fin t → F) ≃+* (Fin t → F) :=
  ringAutOfComponents F t (fun _ ↦ RingEquiv.refl F) (cyclicShiftPerm t)

/-- Definitional unfolding of `cycleShiftAut`. -/
theorem cycleShiftAut_def (F : Type*) [Field F] (t : ℕ) :
    cycleShiftAut F t =
      ringAutOfComponents F t (fun _ ↦ RingEquiv.refl F) (cyclicShiftPerm t) :=
  rfl

/-- Coordinatewise evaluation of `cycleShiftAut F t`. -/
@[simp, grind =]
theorem cycleShiftAut_apply (F : Type*) [Field F] (t : ℕ) (α : Fin t → F) (i : Fin t) :
    cycleShiftAut F t α i = α ((cyclicShiftPerm t).symm i) :=
  rfl

/-- `cycleShiftAut F t` belongs to the subgroup `autSubgroupG2 F t`. -/
theorem mem_autSubgroupG2_cycleShiftAut (F : Type*) [Field F] (t : ℕ) :
    cycleShiftAut F t ∈ autSubgroupG2 F t :=
  (mem_autSubgroupG2_iff _).mpr fun j ↦ ringAutComponent_ringAutOfComponents _ _ j

/-- The permutation induced by `cycleShiftAut F t` on basis idempotents is `cyclicShiftPerm t`. -/
@[simp]
theorem permOfRingAut_cycleShiftAut (F : Type*) [Field F] (t : ℕ) :
    permOfRingAut F t (cycleShiftAut F t) = cyclicShiftPerm t :=
  permOfRingAut_ringAutOfComponents _ _

/-- Every field automorphism component of `cycleShiftAut F t` is the identity `RingEquiv.refl F`.
-/
@[simp]
theorem ringAutComponent_cycleShiftAut (F : Type*) [Field F] (t : ℕ) (j : Fin t) :
    ringAutComponent F t (cycleShiftAut F t) j = RingEquiv.refl F :=
  ringAutComponent_ringAutOfComponents _ _ j

/-- Action of `cycleShiftAut F t` on the `j`-th standard basis idempotent. -/
theorem cycleShiftAut_ringIdemp (F : Type*) [Field F] (t : ℕ) (j : Fin t) :
    cycleShiftAut F t (ringIdemp F t j) = ringIdemp F t (cyclicShiftPerm t j) := by
  rw [ringAut_ringIdemp, permOfRingAut_cycleShiftAut]

private lemma skewConstacyclicShift_cycleShiftAut_one_apply {F : Type*} [Field F] {t n : ℕ}
    (v : Fin n → F) (j : Fin t) :
    skewConstacyclicShift (Fin t → F) n (cycleShiftAut F t) 1 (fun i ↦ v i • ringIdemp F t j) =
      fun i ↦ cyclicShiftEquiv F n v i • ringIdemp F t (cyclicShiftPerm t j) := by
  change skewConstacyclicShift (Fin t → F) n (cycleShiftAut F t)
      ((1 : (Fin t → F)ˣ) : Fin t → F) (fun i ↦ v i • ringIdemp F t j) = _
  rw [skewConstacyclicShift_ring_smul_ringIdemp]
  ext i k
  simp only [ringAutComponent_cycleShiftAut, permOfRingAut_cycleShiftAut, map_one, Pi.one_apply,
    Units.val_one, skewConstacyclicShift_apply, one_mul, ite_self, cyclicShiftEquiv_apply]
  rfl

/-- Permutation-power form of the `k`-th iterate of the `cycleShiftAut F t`-cyclic shift on
`v • e_j` for `(skewConstacyclicShiftEquiv (Fin t → F) n (cycleShiftAut F t) 1).toEquiv ^ k`. -/
theorem iterate_skewConstacyclicShiftEquiv_cycleShiftAut {F : Type*} [Field F] {t n : ℕ}
    (k : ℕ) (v : Fin n → F) (j : Fin t) :
    ((skewConstacyclicShiftEquiv (Fin t → F) n (cycleShiftAut F t) 1).toEquiv ^ k)
        (fun i ↦ v i • ringIdemp F t j) =
      fun i ↦ (((cyclicShiftEquiv F n) ^ k) v i) • ringIdemp F t (((cyclicShiftPerm t) ^ k) j) := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply]
    rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change skewConstacyclicShift (Fin t → F) n (cycleShiftAut F t) 1
      (fun i ↦ (((cyclicShiftEquiv F n) ^ k) v i) •
        ringIdemp F t (((cyclicShiftPerm t) ^ k) j)) = _
    rw [skewConstacyclicShift_cycleShiftAut_one_apply, pow_succ', mul_apply_eq_comp,
      pow_succ', Equiv.Perm.mul_apply]

/-- Function-iterate form of the `k`-th iterate of the `cycleShiftAut F t`-cyclic shift on
`v • e_j` for `(skewConstacyclicShift (Fin t → F) n (cycleShiftAut F t) 1)^[k]`. -/
theorem iterate_skewConstacyclicShift_cycleShiftAut {F : Type*} [Field F] {t n : ℕ}
    (k : ℕ) (v : Fin n → F) (j : Fin t) :
    ((skewConstacyclicShift (Fin t → F) n (cycleShiftAut F t) 1)^[k])
        (fun i ↦ v i • ringIdemp F t j) =
      fun i ↦ (((cyclicShiftEquiv F n) ^ k) v i) • ringIdemp F t (((cyclicShiftPerm t) ^ k) j) := by
  have h : ∀ (m : ℕ) (x : Fin n → Fin t → F),
      ((skewConstacyclicShift (Fin t → F) n (cycleShiftAut F t) 1)^[m]) x =
        ((skewConstacyclicShiftEquiv (Fin t → F) n (cycleShiftAut F t) 1).toEquiv ^ m) x := by
    intro m
    induction m with
    | zero =>
      intro x
      rfl
    | succ m ihm =>
      intro x
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ihm]
      rfl
  rw [h k, iterate_skewConstacyclicShiftEquiv_cycleShiftAut]

end CycleShiftAut

/-! ### 3. General `(t, n)` quasi-cyclic reduction -/

section GeneralGcdReduction

private lemma cyclicShiftEquiv_pow_zero_toLinearMap (F : Type*) [Field F] (n : ℕ) :
    ((cyclicShiftEquiv F n) ^ 0).toLinearMap = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

private lemma cyclicShiftEquiv_pow_add_toLinearMap (F : Type*) [Field F] (n a b : ℕ) :
    ((cyclicShiftEquiv F n) ^ (a + b)).toLinearMap =
      ((cyclicShiftEquiv F n) ^ b).toLinearMap.comp ((cyclicShiftEquiv F n) ^ a).toLinearMap := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change ((cyclicShiftEquiv F n) ^ (a + b)) v i =
    ((cyclicShiftEquiv F n) ^ b) (((cyclicShiftEquiv F n) ^ a) v) i
  rw [add_comm a b, pow_add, mul_apply_eq_comp]

private lemma cyclicShiftEquiv_pow_succ_toLinearMap (F : Type*) [Field F] (n k : ℕ) :
    ((cyclicShiftEquiv F n) ^ (k + 1)).toLinearMap =
      (cyclicShift F n).comp ((cyclicShiftEquiv F n) ^ k).toLinearMap := by
  rw [cyclicShiftEquiv_pow_add_toLinearMap, pow_one, cyclicShift_def]

private lemma isQuasiCyclicCode_iff_map_eq {F : Type*} [Field F] {n : ℕ} (p : ℕ)
    (D : LinearCode F (Fin n)) :
    IsQuasiCyclicCode p D ↔ D.map ((cyclicShiftEquiv F n) ^ p).toLinearMap = D := by
  rw [isQuasiCyclicCode_iff]
  constructor
  · intro hD
    have hle : D.map ((cyclicShiftEquiv F n) ^ p).toLinearMap ≤ D :=
      Submodule.map_le_iff_le_comap.mpr hD
    have hrank_le :
        Module.finrank F D ≤ Module.finrank F (D.map ((cyclicShiftEquiv F n) ^ p).toLinearMap) :=
      finrank_le_finrank_map_semilinear ((cyclicShiftEquiv F n) ^ p).toLinearMap
        ((cyclicShiftEquiv F n) ^ p).injective D
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) hrank_le)
  · intro hmap v hv
    rw [← hmap]
    exact Submodule.mem_map_of_mem hv

private lemma map_cyclicShiftEquiv_pow_add {F : Type*} [Field F] {n : ℕ} (a b : ℕ)
    (D : LinearCode F (Fin n)) :
    D.map ((cyclicShiftEquiv F n) ^ (a + b)).toLinearMap =
      (D.map ((cyclicShiftEquiv F n) ^ a).toLinearMap).map
        ((cyclicShiftEquiv F n) ^ b).toLinearMap := by
  rw [cyclicShiftEquiv_pow_add_toLinearMap, Submodule.map_comp]

private lemma map_cyclicShiftEquiv_pow_mul_of_isQuasiCyclic {F : Type*} [Field F] {n ℓ : ℕ}
    {D : LinearCode F (Fin n)} (hD : IsQuasiCyclicCode ℓ D) (m : ℕ) :
    D.map ((cyclicShiftEquiv F n) ^ (m * ℓ)).toLinearMap = D := by
  induction m with
  | zero =>
    rw [zero_mul, cyclicShiftEquiv_pow_zero_toLinearMap, Submodule.map_id]
  | succ m ih =>
    rw [Nat.succ_mul, map_cyclicShiftEquiv_pow_add, ih, (isQuasiCyclicCode_iff_map_eq ℓ D).mp hD]

private lemma map_cyclicShiftEquiv_pow_mod_of_isQuasiCyclic {F : Type*} [Field F] {n ℓ : ℕ}
    {D : LinearCode F (Fin n)} (hD : IsQuasiCyclicCode ℓ D) (k : ℕ) :
    D.map ((cyclicShiftEquiv F n) ^ k).toLinearMap =
      D.map ((cyclicShiftEquiv F n) ^ (k % ℓ)).toLinearMap := by
  conv_lhs => rw [← Nat.mod_add_div k ℓ, mul_comm ℓ (k / ℓ), add_comm (k % ℓ) ((k / ℓ) * ℓ),
    map_cyclicShiftEquiv_pow_add, map_cyclicShiftEquiv_pow_mul_of_isQuasiCyclic hD (k / ℓ)]

private lemma cyclicShiftPerm_pow_zero_eq {t : ℕ} [NeZero t] (j : Fin t) :
    ((cyclicShiftPerm t) ^ (j : ℕ)) 0 = j := by
  have hval : ((((cyclicShiftPerm t) ^ (j : ℕ)) (0 : Fin t)) : ℕ) = (0 + (j : ℕ)) % t := by
    induction (j : ℕ) with
    | zero =>
      simp only [add_zero, pow_zero, Equiv.Perm.one_apply, Fin.val_zero, Nat.zero_mod]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
        Nat.add_assoc]
  exact Fin.ext (by rw [hval, zero_add, Nat.mod_eq_of_lt j.2])

/-- Characterization of `cycleShiftAut F t`-cyclic codes of length `n` over `Fin t → F`
when `t ≠ 0` and `n ≠ 0` with `ℓ = Nat.gcd t n`: `C` is `cycleShiftAut F t`-cyclic if and
only if `componentCode C 0` is quasi-cyclic of index `ℓ` and
`componentCode C j = (componentCode C 0).map ((cyclicShiftEquiv F n) ^ (j.1 % ℓ)).toLinearMap`
for all `j : Fin t`. -/
theorem isSkewCyclicCode_cycleShiftAut_iff_gcd {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewCyclicCode (cycleShiftAut F t) C ↔
      IsQuasiCyclicCode (Nat.gcd t n) (componentCode C 0) ∧
        ∀ j : Fin t,
          componentCode C j =
            Submodule.map ((cyclicShiftEquiv F n) ^ (j.1 % Nat.gcd t n)).toLinearMap
              (componentCode C 0) := by
  rw [isSkewCyclicCode_iff_map_componentCode]
  have hshift_eq : ∀ j : Fin t,
      Submodule.map
          (skewConstacyclicShiftSemilinear F n
            (ringAutComponent F t (cycleShiftAut F t) j) 1)
          (componentCode C j) =
        (componentCode C j).map (cyclicShift F n) := fun j ↦ by
    rw [ringAutComponent_cycleShiftAut, skewConstacyclicShiftSemilinear_refl_one]
    rfl
  simp_rw [hshift_eq, permOfRingAut_cycleShiftAut]
  constructor
  · intro hshift
    have hiter : ∀ (k : ℕ) (j : Fin t),
        componentCode C (((cyclicShiftPerm t) ^ k) j) =
          (componentCode C j).map ((cyclicShiftEquiv F n) ^ k).toLinearMap := by
      intro k
      induction k with
      | zero =>
        intro j
        rw [pow_zero, Equiv.Perm.one_apply, cyclicShiftEquiv_pow_zero_toLinearMap, Submodule.map_id]
      | succ k ih =>
        intro j
        rw [pow_succ', Equiv.Perm.mul_apply, ← hshift (((cyclicShiftPerm t) ^ k) j), ih j,
          ← Submodule.map_comp, cyclicShiftEquiv_pow_succ_toLinearMap]
    have ht_pow :
        (componentCode C 0).map ((cyclicShiftEquiv F n) ^ t).toLinearMap = componentCode C 0 := by
      have h0 := (hiter t 0).symm
      rwa [cyclicShiftPerm_pow_self, Equiv.Perm.one_apply] at h0
    have hqc : IsQuasiCyclicCode (Nat.gcd t n) (componentCode C 0) :=
      isQuasiCyclicCode_gcd_of_pow_mem (NeZero.pos t) (NeZero.pos n) fun v hv ↦
        ht_pow ▸ Submodule.mem_map_of_mem hv
    refine ⟨hqc, fun j ↦ ?_⟩
    conv_lhs => rw [← cyclicShiftPerm_pow_zero_eq j]
    rw [hiter (j : ℕ) 0, map_cyclicShiftEquiv_pow_mod_of_isQuasiCyclic hqc]
  · rintro ⟨hqc, hj⟩ j
    rw [hj j, hj (cyclicShiftPerm t j), ← Submodule.map_comp,
      ← cyclicShiftEquiv_pow_succ_toLinearMap,
      map_cyclicShiftEquiv_pow_mod_of_isQuasiCyclic hqc (j.1 % Nat.gcd t n + 1)]
    congr 2
    rw [cyclicShiftPerm_apply_val j, Nat.mod_mod_of_dvd (j.1 + 1) (Nat.gcd_dvd_left t n),
      Nat.mod_add_mod]

/-- Periodicity of component codes along cosets of `ℓ = Nat.gcd t n` for a
`cycleShiftAut F t`-cyclic code: `C_{i + m * ℓ} = C_i`. -/
theorem componentCode_add_mul_gcd_eq_of_isSkewCyclicCode {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewCyclicCode (cycleShiftAut F t) C)
    (i m : ℕ) (hi : i < Nat.gcd t n) (him : i + m * Nat.gcd t n < t) :
    componentCode C ⟨i + m * Nat.gcd t n, him⟩ =
      componentCode C
        ⟨i, lt_of_lt_of_le hi (Nat.le_of_dvd (NeZero.pos t) (Nat.gcd_dvd_left t n))⟩ := by
  have hj := ((isSkewCyclicCode_cycleShiftAut_iff_gcd C).mp hC).2
  rw [hj ⟨i + m * Nat.gcd t n, him⟩,
    hj ⟨i, lt_of_lt_of_le hi (Nat.le_of_dvd (NeZero.pos t) (Nat.gcd_dvd_left t n))⟩]
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- Periodic characterization of `cycleShiftAut F t`-cyclic codes: `C` is
`cycleShiftAut F t`-cyclic if and only if `componentCode C 0` is `ℓ`-quasi-cyclic
(`ℓ = Nat.gcd t n`), `componentCode C ⟨i, _⟩ =
(componentCode C 0).map ((cyclicShiftEquiv F n) ^ i).toLinearMap` for `i < ℓ`, and
`componentCode C ⟨i + m * ℓ, _⟩ = componentCode C ⟨i, _⟩`. -/
theorem isSkewCyclicCode_cycleShiftAut_iff_gcd_periodic {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewCyclicCode (cycleShiftAut F t) C ↔
      IsQuasiCyclicCode (Nat.gcd t n) (componentCode C 0) ∧
        (∀ (i : ℕ) (hi : i < Nat.gcd t n),
          componentCode C
              ⟨i, lt_of_lt_of_le hi (Nat.le_of_dvd (NeZero.pos t) (Nat.gcd_dvd_left t n))⟩ =
            Submodule.map ((cyclicShiftEquiv F n) ^ i).toLinearMap (componentCode C 0)) ∧
        (∀ (i m : ℕ) (hi : i < Nat.gcd t n) (him : i + m * Nat.gcd t n < t),
          componentCode C ⟨i + m * Nat.gcd t n, him⟩ =
            componentCode C
              ⟨i, lt_of_lt_of_le hi (Nat.le_of_dvd (NeZero.pos t) (Nat.gcd_dvd_left t n))⟩) := by
  have hℓ_pos : 0 < Nat.gcd t n := Nat.gcd_pos_of_pos_left n (NeZero.pos t)
  have hℓt : Nat.gcd t n ≤ t := Nat.le_of_dvd (NeZero.pos t) (Nat.gcd_dvd_left t n)
  rw [isSkewCyclicCode_cycleShiftAut_iff_gcd C]
  constructor
  · rintro ⟨hqc, hj⟩
    refine ⟨hqc, fun i hi ↦ ?_, fun i m hi him ↦ ?_⟩
    · rw [hj ⟨i, lt_of_lt_of_le hi hℓt⟩]; simp only [Nat.mod_eq_of_lt hi]
    · rw [hj ⟨i + m * Nat.gcd t n, him⟩, hj ⟨i, lt_of_lt_of_le hi hℓt⟩]
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · rintro ⟨hqc, hbase, hper⟩
    refine ⟨hqc, fun j ↦ ?_⟩
    have hj_mod_lt : j.1 % Nat.gcd t n < Nat.gcd t n := Nat.mod_lt j.1 hℓ_pos
    have hj_eq : j.1 % Nat.gcd t n + (j.1 / Nat.gcd t n) * Nat.gcd t n = j.1 := by
      rw [mul_comm (j.1 / Nat.gcd t n) (Nat.gcd t n)]
      exact Nat.mod_add_div j.1 (Nat.gcd t n)
    have him : j.1 % Nat.gcd t n + (j.1 / Nat.gcd t n) * Nat.gcd t n < t := by
      rw [hj_eq]
      exact j.2
    have hstep := hper (j.1 % Nat.gcd t n) (j.1 / Nat.gcd t n) hj_mod_lt him
    rw [show (⟨j.1 % Nat.gcd t n + (j.1 / Nat.gcd t n) * Nat.gcd t n, him⟩ : Fin t) = j from
      Fin.ext hj_eq] at hstep
    exact hstep.trans (hbase (j.1 % Nat.gcd t n) hj_mod_lt)

/-- Explicit bijection between `cycleShiftAut F t`-cyclic codes of length `n` over `Fin t → F`
and index-`Nat.gcd t n` quasi-cyclic codes of length `n` over `F`. -/
def skewCyclicCodeCycleShiftEquivQuasiCyclic (F : Type*) [Field F] (t n : ℕ)
    [NeZero t] [NeZero n] :
    {C : LinearCode (Fin t → F) (Fin n) // IsSkewCyclicCode (cycleShiftAut F t) C} ≃
      {D : LinearCode F (Fin n) // IsQuasiCyclicCode (Nat.gcd t n) D} where
  toFun C := ⟨componentCode C.1 0, ((isSkewCyclicCode_cycleShiftAut_iff_gcd C.1).mp C.2).1⟩
  invFun D :=
    let Ccomp : Fin t → LinearCode F (Fin n) := fun j ↦
      Submodule.map ((cyclicShiftEquiv F n) ^ (j.1 % Nat.gcd t n)).toLinearMap D.1
    ⟨assembleCode Ccomp, (isSkewCyclicCode_cycleShiftAut_iff_gcd (assembleCode Ccomp)).mpr <| by
      have hCcomp0 : Ccomp 0 = D.1 := by
        dsimp only [Ccomp]
        rw [Fin.val_zero, Nat.zero_mod, cyclicShiftEquiv_pow_zero_toLinearMap]
        exact Submodule.map_id D.1
      have hcomp0 : componentCode (assembleCode Ccomp) 0 = D.1 := by
        rw [componentCode_assembleCode, hCcomp0]
      refine ⟨hcomp0 ▸ D.2, fun j ↦ ?_⟩
      rw [componentCode_assembleCode, hCcomp0]⟩
  left_inv C := Subtype.ext <| by
    dsimp only
    have hj := ((isSkewCyclicCode_cycleShiftAut_iff_gcd C.1).mp C.2).2
    have hfun : (fun j : Fin t ↦
        Submodule.map ((cyclicShiftEquiv F n) ^ (j.1 % Nat.gcd t n)).toLinearMap
          (componentCode C.1 0)) = componentCode C.1 := funext fun j ↦ (hj j).symm
    rw [hfun, assembleCode_componentCode]
  right_inv D := Subtype.ext <| by
    change componentCode (assembleCode (fun j : Fin t ↦
      Submodule.map ((cyclicShiftEquiv F n) ^ (j.1 % Nat.gcd t n)).toLinearMap D.1)) 0 = D.1
    rw [componentCode_assembleCode, Fin.val_zero, Nat.zero_mod,
      cyclicShiftEquiv_pow_zero_toLinearMap]
    exact Submodule.map_id D.1

/-- Forward evaluation of `skewCyclicCodeCycleShiftEquivQuasiCyclic`. -/
@[simp]
theorem skewCyclicCodeCycleShiftEquivQuasiCyclic_apply (F : Type*) [Field F] (t n : ℕ)
    [NeZero t] [NeZero n]
    (C : {C : LinearCode (Fin t → F) (Fin n) // IsSkewCyclicCode (cycleShiftAut F t) C}) :
    (skewCyclicCodeCycleShiftEquivQuasiCyclic F t n C : LinearCode F (Fin n)) =
      componentCode C.1 0 :=
  rfl

/-- Inverse evaluation of `skewCyclicCodeCycleShiftEquivQuasiCyclic`. -/
@[simp]
theorem skewCyclicCodeCycleShiftEquivQuasiCyclic_symm_apply (F : Type*) [Field F] (t n : ℕ)
    [NeZero t] [NeZero n]
    (D : {D : LinearCode F (Fin n) // IsQuasiCyclicCode (Nat.gcd t n) D}) :
    ((skewCyclicCodeCycleShiftEquivQuasiCyclic F t n).symm D :
        LinearCode (Fin t → F) (Fin n)) =
      assembleCode (fun j : Fin t ↦
        Submodule.map ((cyclicShiftEquiv F n) ^ (j.1 % Nat.gcd t n)).toLinearMap D.1) :=
  rfl

/-- The number of `cycleShiftAut F t`-cyclic codes of length `n` over `Fin t → F` equals the
number of index-`Nat.gcd t n` quasi-cyclic codes of length `n` over `F`. -/
theorem card_isSkewCyclicCode_cycleShiftAut_eq_card_quasiCyclic (F : Type*) [Field F]
    (t n : ℕ) [NeZero t] [NeZero n] :
    Nat.card {C : LinearCode (Fin t → F) (Fin n) // IsSkewCyclicCode (cycleShiftAut F t) C} =
      Nat.card {D : LinearCode F (Fin n) // IsQuasiCyclicCode (Nat.gcd t n) D} :=
  Nat.card_congr (skewCyclicCodeCycleShiftEquivQuasiCyclic F t n)

end GeneralGcdReduction

/-! ### 4. Coprime case `(t, n) = 1` (Theorem 4.7, Corollary 4.8) -/

section CoprimeCase

/-- When `Nat.Coprime t n` (`t ≠ 0`), a linear code `C` over `Fin t → F` is
`cycleShiftAut F t`-cyclic if and only if all component codes `componentCode C j` equal
`componentCode C 0` and `componentCode C 0` is a cyclic code over `F`. -/
theorem isSkewCyclicCode_cycleShiftAut_iff_coprime {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] (hcop : Nat.Coprime t n) (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewCyclicCode (cycleShiftAut F t) C ↔
      (∀ j : Fin t, componentCode C j = componentCode C 0) ∧
        IsCyclicCode (componentCode C 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have ht1 : t = 1 := (Nat.coprime_zero_right t).mp hcop
    subst ht1
    refine ⟨fun _ ↦ ⟨fun j ↦ by rw [Fin.eq_zero j], fun v _ ↦ ?_⟩, fun _ x _ ↦ ?_⟩
    · rw [show v = 0 from funext fun i ↦ Fin.elim0 i, map_zero]; exact (componentCode C 0).zero_mem
    · rw [show x = 0 from funext fun i ↦ Fin.elim0 i, map_zero]; exact C.zero_mem
  · have hne_n : NeZero n := ⟨hn_pos.ne'⟩
    rw [isSkewCyclicCode_cycleShiftAut_iff_gcd C, hcop.gcd_eq_one,
      isQuasiCyclicCode_one_iff_isCyclicCode]
    simp_rw [Nat.mod_one, cyclicShiftEquiv_pow_zero_toLinearMap, Submodule.map_id]
    exact and_comm

/-- Pairwise-equality variant of `isSkewCyclicCode_cycleShiftAut_iff_coprime`. -/
theorem isSkewCyclicCode_cycleShiftAut_iff_pairwise_eq_of_coprime {F : Type*} [Field F]
    {t n : ℕ} [NeZero t] (hcop : Nat.Coprime t n) (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewCyclicCode (cycleShiftAut F t) C ↔
      (∀ i j : Fin t, componentCode C i = componentCode C j) ∧
        ∀ j : Fin t, IsCyclicCode (componentCode C j) := by
  rw [isSkewCyclicCode_cycleShiftAut_iff_coprime hcop C]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨fun i j ↦ (hc i).trans (hc j).symm, fun j ↦ (hc j).symm ▸ h⟩,
    fun ⟨hc, h⟩ ↦ ⟨fun j ↦ hc j 0, h 0⟩⟩

/-- Positive-index variant of `isSkewCyclicCode_cycleShiftAut_iff_coprime` equating
`componentCode C j` with `componentCode C 0` for all `1 ≤ j`. -/
theorem isSkewCyclicCode_cycleShiftAut_iff_one_le_of_coprime {F : Type*} [Field F]
    {t n : ℕ} [NeZero t] (hcop : Nat.Coprime t n) (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewCyclicCode (cycleShiftAut F t) C ↔
      (∀ j : Fin t, 1 ≤ (j : ℕ) → componentCode C j = componentCode C 0) ∧
        IsCyclicCode (componentCode C 0) := by
  rw [isSkewCyclicCode_cycleShiftAut_iff_coprime hcop C]
  refine and_congr_left' ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
  · have hjz : j = 0 := Fin.ext hj0; subst hjz; rfl
  · exact h j hj_pos

/-- When `Nat.Coprime t n` (`t ≠ 0`), every `cycleShiftAut F t`-cyclic code over `Fin t → F`
is an ordinary cyclic code over `Fin t → F`. -/
theorem isCyclicCode_of_isSkewCyclicCode_cycleShiftAut_of_coprime {F : Type*} [Field F]
    {t n : ℕ} [NeZero t] (hcop : Nat.Coprime t n) {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewCyclicCode (cycleShiftAut F t) C) :
    IsCyclicCode C := by
  obtain ⟨hcomp, hcyc⟩ := (isSkewCyclicCode_cycleShiftAut_iff_coprime hcop C).mp hC
  intro x hx
  rw [← assembleCode_componentCode C, mem_assembleCode_iff] at hx ⊢
  intro j
  rw [show (fun i ↦ cyclicShift (Fin t → F) n x i j) = cyclicShift F n (fun i ↦ x i j) from rfl,
    hcomp j]
  exact hcyc _ (hcomp j ▸ hx j)

/-- When `Nat.Coprime t n` (`t ≠ 0`), the Euclidean dual of a `cycleShiftAut F t`-cyclic code
over `Fin t → F` is again `cycleShiftAut F t`-cyclic. -/
theorem isSkewCyclicCode_cycleShiftAut_euclideanDual_of_coprime {F : Type*} [Field F]
    {t n : ℕ} [NeZero t] (hcop : Nat.Coprime t n) {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewCyclicCode (cycleShiftAut F t) C) :
    IsSkewCyclicCode (cycleShiftAut F t) (Submodule.euclideanDual C) := by
  obtain ⟨hcomp, hcyc⟩ := (isSkewCyclicCode_cycleShiftAut_iff_coprime hcop C).mp hC
  refine (isSkewCyclicCode_cycleShiftAut_iff_coprime hcop (Submodule.euclideanDual C)).mpr ⟨?_, ?_⟩
  · intro j; rw [componentCode_euclideanDual, componentCode_euclideanDual, hcomp j]
  · rw [componentCode_euclideanDual]; exact hcyc.euclideanDual

/-- When `Nat.Coprime t n` (`t ≠ 0`), a `cycleShiftAut F t`-cyclic code `C` over `Fin t → F`
is self-dual if and only if its `0`-th component code `componentCode C 0` is self-dual. -/
theorem isSelfDual_iff_componentCode_zero_of_coprime {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] (hcop : Nat.Coprime t n) {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewCyclicCode (cycleShiftAut F t) C) :
    C.IsSelfDual ↔ (componentCode C 0).IsSelfDual := by
  obtain ⟨hcomp, _⟩ := (isSkewCyclicCode_cycleShiftAut_iff_coprime hcop C).mp hC
  rw [isSelfDual_iff_forall_componentCode C]
  exact ⟨fun h ↦ h 0, fun h j ↦ (hcomp j).symm ▸ h⟩

/-- Explicit bijection between `cycleShiftAut F t`-cyclic codes of length `n` over `Fin t → F`
and cyclic codes of length `n` over `F` when `Nat.Coprime t n` (`t ≠ 0`). -/
def skewCyclicCodeCycleShiftEquivCyclic_of_coprime (F : Type*) [Field F] (t n : ℕ)
    [NeZero t] (hcop : Nat.Coprime t n) :
    {C : LinearCode (Fin t → F) (Fin n) // IsSkewCyclicCode (cycleShiftAut F t) C} ≃
      {D : LinearCode F (Fin n) // IsCyclicCode D} where
  toFun C := ⟨componentCode C.1 0, ((isSkewCyclicCode_cycleShiftAut_iff_coprime hcop C.1).mp C.2).2⟩
  invFun D :=
    ⟨assembleCode (fun _ : Fin t ↦ D.1),
      (isSkewCyclicCode_cycleShiftAut_iff_coprime hcop _).mpr
        ⟨fun j ↦ by simp only [componentCode_assembleCode],
         by simpa only [componentCode_assembleCode] using D.2⟩⟩
  left_inv C := Subtype.ext <| by
    dsimp only
    have hcomp := ((isSkewCyclicCode_cycleShiftAut_iff_coprime hcop C.1).mp C.2).1
    rw [show (fun _ : Fin t ↦ componentCode C.1 0) = componentCode C.1 from
      funext fun j ↦ (hcomp j).symm, assembleCode_componentCode]
  right_inv D := Subtype.ext (congrFun (componentCode_assembleCode _) 0)

/-- Forward evaluation of `skewCyclicCodeCycleShiftEquivCyclic_of_coprime`. -/
@[simp]
theorem skewCyclicCodeCycleShiftEquivCyclic_of_coprime_apply (F : Type*) [Field F] (t n : ℕ)
    [NeZero t] (hcop : Nat.Coprime t n)
    (C : {C : LinearCode (Fin t → F) (Fin n) // IsSkewCyclicCode (cycleShiftAut F t) C}) :
    (skewCyclicCodeCycleShiftEquivCyclic_of_coprime F t n hcop C : LinearCode F (Fin n)) =
      componentCode C.1 0 :=
  rfl

/-- Inverse evaluation of `skewCyclicCodeCycleShiftEquivCyclic_of_coprime`. -/
@[simp]
theorem skewCyclicCodeCycleShiftEquivCyclic_of_coprime_symm_apply (F : Type*) [Field F] (t n : ℕ)
    [NeZero t] (hcop : Nat.Coprime t n)
    (D : {D : LinearCode F (Fin n) // IsCyclicCode D}) :
    ((skewCyclicCodeCycleShiftEquivCyclic_of_coprime F t n hcop).symm D :
        LinearCode (Fin t → F) (Fin n)) =
      assembleCode (fun _ : Fin t ↦ D.1) :=
  rfl

/-- When `Nat.Coprime t n` (`t ≠ 0`), the number of `cycleShiftAut F t`-cyclic codes of length
`n` over `Fin t → F` equals the number of cyclic codes of length `n` over `F`. -/
theorem card_isSkewCyclicCode_cycleShiftAut_of_coprime (F : Type*) [Field F] (t n : ℕ)
    [NeZero t] (hcop : Nat.Coprime t n) :
    Nat.card {C : LinearCode (Fin t → F) (Fin n) // IsSkewCyclicCode (cycleShiftAut F t) C} =
      Nat.card {D : LinearCode F (Fin n) // IsCyclicCode D} :=
  Nat.card_congr (skewCyclicCodeCycleShiftEquivCyclic_of_coprime F t n hcop)

end CoprimeCase

section CyclicCodeDivisorCount

private lemma ideal_cyclicCode_eq_span {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {D : LinearCode F (Fin n)} (hD : IsCyclicCode D) :
    ∃ g : F[X], g.Monic ∧ g ∣ Polynomial.X ^ n - 1 ∧ cyclicCodeOfGenPoly n g = D := by
  classical
  let I : Ideal F[X] :=
    Ideal.span (codewordToPoly '' (D : Set (Fin n → F)) ∪ {Polynomial.X ^ n - 1})
  let g₀ : F[X] := Submodule.IsPrincipal.generator I
  have hg₀ : Ideal.span {g₀} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg₀_dvd_Xn : g₀ ∣ Polynomial.X ^ n - 1 := by
    rw [← Ideal.mem_span_singleton, hg₀]
    exact Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _))
  let g : F[X] := normalize g₀
  have hg_monic : g.Monic := Polynomial.monic_normalize (ne_zero_of_dvd_X_pow_sub_one hg₀_dvd_Xn)
  have hg_assoc : Associated g₀ g := associated_normalize g₀
  have hg_span : Ideal.span {g} = I :=
    (Ideal.span_singleton_eq_span_singleton.mpr hg_assoc.symm).trans hg₀
  have hmul_mem : ∀ (p : F[X]) (u : Fin n → F), u ∈ D →
      ∃ u' ∈ D, ∃ q : F[X],
        p * codewordToPoly u = codewordToPoly u' + q * (Polynomial.X ^ n - 1) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      exact fun u hu ↦ ⟨a • u, D.smul_mem a hu, 0, by
        rw [map_smul, Polynomial.smul_eq_C_mul, zero_mul, add_zero]⟩
    | add p₁ p₂ ih₁ ih₂ =>
      exact fun u hu ↦
        let ⟨u₁, hu₁, q₁, hp₁⟩ := ih₁ u hu
        let ⟨u₂, hu₂, q₂, hp₂⟩ := ih₂ u hu
        ⟨u₁ + u₂, D.add_mem hu₁ hu₂, q₁ + q₂, by rw [add_mul, hp₁, hp₂, map_add]; ring⟩
    | monomial k a ih =>
      intro u hu
      set c := u ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have hcyc : Polynomial.X * codewordToPoly u =
          codewordToPoly (cyclicShift F n u) + Polynomial.C c * (Polynomial.X ^ n - 1) :=
        sub_eq_iff_eq_add.mp (codewordToPoly_cyclicShift u).symm
      obtain ⟨u', hu', q, hq⟩ := ih (cyclicShift F n u) (hD u hu)
      refine ⟨u', hu', q + Polynomial.C a * Polynomial.X ^ k * Polynomial.C c, ?_⟩
      rw [show Polynomial.C a * Polynomial.X ^ (k + 1) * codewordToPoly u =
        (Polynomial.C a * Polynomial.X ^ k) * (Polynomial.X * codewordToPoly u) by ring,
        hcyc, mul_add, hq]; ring
  have hI_mem : ∀ f ∈ I,
      ∃ u ∈ D, ∃ q : F[X], f = codewordToPoly u + q * (Polynomial.X ^ n - 1) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨u, hu, rfl⟩ | rfl
      · exact ⟨u, hu, 0, by rw [zero_mul, add_zero]⟩
      · exact ⟨0, D.zero_mem, 1, by rw [map_zero, zero_add, one_mul]⟩
    | zero => exact ⟨0, D.zero_mem, 0, by rw [map_zero, zero_mul, add_zero]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨ux, hux, qx, hx⟩ := ihx; obtain ⟨uy, huy, qy, hy⟩ := ihy
      exact ⟨ux + uy, D.add_mem hux huy, qx + qy, by rw [hx, hy, map_add]; ring⟩
    | smul p x _ ihx =>
      obtain ⟨ux, hux, qx, hx⟩ := ihx; obtain ⟨u', hu', q', hp⟩ := hmul_mem p ux hux
      exact ⟨u', hu', q' + p * qx, by rw [smul_eq_mul, hx, mul_add, hp]; ring⟩
  refine ⟨g, hg_monic, hg_assoc.dvd_iff_dvd_left.mp hg₀_dvd_Xn, ?_⟩
  ext v
  rw [mem_cyclicCodeOfGenPoly, ← Ideal.mem_span_singleton, hg_span]
  refine ⟨fun hv ↦ ?_, fun hv ↦ Ideal.subset_span (Set.mem_union_left _ ⟨v, hv, rfl⟩)⟩
  obtain ⟨u, hu, q, hvu⟩ := hI_mem (codewordToPoly v) hv
  have hsub : codewordToPoly (v - u) = q * (Polynomial.X ^ n - 1) := by rw [map_sub, hvu]; ring
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hXn_deg : (Polynomial.X ^ n - 1 : F[X]).degree = (n : WithBot ℕ) := by
      simpa only [Polynomial.C_1] using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : F)
    have hq_nonneg : (0 : WithBot ℕ) ≤ q.degree :=
      (Polynomial.degree_eq_natDegree hq_ne).symm ▸ WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hle : (n : WithBot ℕ) ≤ (codewordToPoly (v - u)).degree := by
      rw [hsub, Polynomial.degree_mul, hXn_deg]
      simpa only [zero_add] using add_le_add_left hq_nonneg (n : WithBot ℕ)
    exact not_lt_of_ge hle (degree_codewordToPoly_lt (v - u))
  rw [hq0, zero_mul, add_zero] at hvu
  rwa [codewordToPoly_injective hvu]

private lemma eq_of_monic_dvd_of_natDegree_eq {F : Type*} [Field F] {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) (hdvd : f ∣ g) (hdeg : f.natDegree = g.natDegree) :
    f = g := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := fun h0 ↦ hg.ne_zero (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hf.ne_zero hq_ne
    rw [← hq, hdeg] at hmul
    omega
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hqc : q.coeff 0 = 1 := by
    have h := congrArg Polynomial.leadingCoeff hq
    rw [hg.leadingCoeff, Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul, hqC,
      Polynomial.leadingCoeff_C] at h
    exact h.symm
  rw [hq, hqC, hqc, Polynomial.C_1, mul_one]

private noncomputable def cyclicCodeEquivMonicDvd (F : Type*) [Field F] (n : ℕ) [NeZero n] :
    {D : LinearCode F (Fin n) // IsCyclicCode D} ≃
      {g : F[X] // g.Monic ∧ g ∣ Polynomial.X ^ n - 1} where
  toFun D :=
    let h := ideal_cyclicCode_eq_span D.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  invFun g := ⟨cyclicCodeOfGenPoly n g.1, isCyclicCode_cyclicCodeOfGenPoly g.2.2⟩
  left_inv D := Subtype.ext (ideal_cyclicCode_eq_span D.2).choose_spec.2.2
  right_inv g := Subtype.ext <| by
    have hsp := (ideal_cyclicCode_eq_span (isCyclicCode_cyclicCodeOfGenPoly g.2.2)).choose_spec
    set g₁ := (ideal_cyclicCode_eq_span (isCyclicCode_cyclicCodeOfGenPoly g.2.2)).choose
    have hdeg1 : g₁.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hsp.2.1
    have hdeg2 : g.1.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one g.2.2
    have hfin : n - g₁.natDegree = n - g.1.natDegree := by
      rw [← finrank_cyclicCodeOfGenPoly hsp.2.1, ← finrank_cyclicCodeOfGenPoly g.2.2, hsp.2.2]
    have hdeg_eq : g₁.natDegree = g.1.natDegree := by omega
    by_cases hgn : g.1.natDegree = n
    · have hXn_mon : (Polynomial.X ^ n - 1 : F[X]).Monic := by
        simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : F) (NeZero.ne n)
      have hXn_deg : (Polynomial.X ^ n - 1 : F[X]).natDegree = n := by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
      exact (eq_of_monic_dvd_of_natDegree_eq hsp.1 hXn_mon hsp.2.1 (by omega)).trans
        (eq_of_monic_dvd_of_natDegree_eq g.2.1 hXn_mon g.2.2 (by omega)).symm
    · have hlt : g₁.degree < (n : WithBot ℕ) :=
        (Polynomial.degree_eq_natDegree hsp.1.ne_zero).symm ▸ Nat.cast_lt.mpr (by omega)
      have hmem : polyToCodeword n g₁ ∈ cyclicCodeOfGenPoly n g.1 :=
        hsp.2.2 ▸ polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hlt dvd_rfl
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hlt] at hmem
      exact (eq_of_monic_dvd_of_natDegree_eq g.2.1 hsp.1 hmem hdeg_eq.symm).symm

private lemma normalizedFactors_finset_prod {F ι : Type*} [Field F] [DecidableEq F]
    (s : Finset ι) (f : ι → F[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, UniqueFactorizationMonoid.normalizedFactors (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, UniqueFactorizationMonoid.normalizedFactors_one,
      Finset.sum_empty]
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, UniqueFactorizationMonoid.normalizedFactors_mul
      (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs0), ih hs0,
      Finset.sum_insert ha]

private lemma count_normalizedFactors_finset_prod {F ι : Type*} [Field F] [DecidableEq F]
    (s : Finset ι) (p : ι → F[X]) (e : ι → ℕ)
    (hp_mon : ∀ i ∈ s, (p i).Monic) (hp_irr : ∀ i ∈ s, Irreducible (p i)) (q : F[X]) :
    (UniqueFactorizationMonoid.normalizedFactors (∏ j ∈ s, p j ^ e j)).count q =
      ∑ j ∈ s, if q = p j then e j else 0 := by
  rw [normalizedFactors_finset_prod s _ fun j hj ↦ pow_ne_zero _ (hp_irr j hj).ne_zero,
    Multiset.count_sum']
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible (hp_irr j hj),
    (hp_mon j hj).normalize_eq_self, Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs <;> simp only [mul_one, mul_zero]

private lemma count_normalizedFactors_finset_prod_eq {F ι : Type*} [Field F] [DecidableEq F]
    (s : Finset ι) (p : ι → F[X]) (e : ι → ℕ)
    (hp_mon : ∀ i ∈ s, (p i).Monic) (hp_irr : ∀ i ∈ s, Irreducible (p i))
    (hp_inj : Set.InjOn p s) {i : ι} (hi : i ∈ s) :
    (UniqueFactorizationMonoid.normalizedFactors (∏ j ∈ s, p j ^ e j)).count (p i) = e i := by
  rw [count_normalizedFactors_finset_prod s p e hp_mon hp_irr (p i), Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro j hj hji
    have hne : p i ≠ p j := fun h ↦ hji (hp_inj hj hi h.symm)
    simp only [hne, ↓reduceIte]
  · exact fun him ↦ absurd hi him

private noncomputable def monicDvdProdEquivPiFin {F ι : Type*} [Field F] [DecidableEq F]
    (s : Finset ι) (p : ι → F[X]) (k : ι → ℕ)
    (hp_mon : ∀ i ∈ s, (p i).Monic) (hp_irr : ∀ i ∈ s, Irreducible (p i))
    (hp_inj : Set.InjOn p s) :
    {g : F[X] // g.Monic ∧ g ∣ ∏ i ∈ s, p i ^ k i} ≃ (∀ i : s, Fin (k i + 1)) :=
  have hprod_ne : (∏ i ∈ s, p i ^ k i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (hp_irr i hi).ne_zero
  have hp_mon' : ∀ i ∈ s.attach, (p i.1).Monic := fun i _ ↦ hp_mon i.1 i.2
  have hp_irr' : ∀ i ∈ s.attach, Irreducible (p i.1) := fun i _ ↦ hp_irr i.1 i.2
  have hp_inj' : Set.InjOn (fun i : s ↦ p i.1) s.attach :=
    fun i _ j _ h ↦ Subtype.ext (hp_inj i.2 j.2 h)
  let toFun : {g : F[X] // g.Monic ∧ g ∣ ∏ i ∈ s, p i ^ k i} → (∀ i : s, Fin (k i + 1)) :=
    fun g i ↦ ⟨(UniqueFactorizationMonoid.normalizedFactors g.1).count (p i.1), by
      have hle := Multiset.count_le_of_le (p i.1)
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          g.2.1.ne_zero hprod_ne).mp g.2.2)
      rw [count_normalizedFactors_finset_prod_eq s p k hp_mon hp_irr hp_inj i.2] at hle
      omega⟩
  { toFun := toFun
    invFun := fun e ↦ ⟨∏ i ∈ s.attach, p i.1 ^ (e i).1,
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (hp_mon i.1 i.2).pow _, by
        have h1 : (∏ i ∈ s.attach, p i.1 ^ (e i).1) ∣ ∏ i ∈ s.attach, p i.1 ^ k i.1 :=
          Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow _ (Nat.le_of_lt_succ (e i).2)
        rwa [Finset.prod_attach s (fun i ↦ p i ^ k i)] at h1⟩
    left_inv := fun g ↦ Subtype.ext <| by
      dsimp only [toFun]
      have hnf_g :
          UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s.attach, p i.1 ^ (toFun g i).1) =
            UniqueFactorizationMonoid.normalizedFactors g.1 := by
        ext q
        by_cases hq : ∃ i ∈ s, p i = q
        · obtain ⟨i, hi, rfl⟩ := hq
          exact count_normalizedFactors_finset_prod_eq s.attach (fun j : s ↦ p j.1)
            (fun j : s ↦ (toFun g j).1) hp_mon' hp_irr' hp_inj' (Finset.mem_attach s ⟨i, hi⟩)
        · push Not at hq
          rw [count_normalizedFactors_finset_prod s.attach (fun j : s ↦ p j.1)
            (fun j : s ↦ (toFun g j).1) hp_mon' hp_irr' q,
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hq j.1 j.2)]
          have hle := Multiset.count_le_of_le q
            ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
              g.2.1.ne_zero hprod_ne).mp g.2.2)
          rw [count_normalizedFactors_finset_prod s p k hp_mon hp_irr q,
            Finset.sum_eq_zero fun j hj ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hq j hj)] at hle
          omega
      have hmon : (∏ i ∈ s.attach, p i.1 ^ (toFun g i).1).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (hp_mon i.1 i.2).pow _
      rw [← hmon.normalize_eq_self,
        ← UniqueFactorizationMonoid.prod_normalizedFactors_eq hmon.ne_zero, hnf_g,
        UniqueFactorizationMonoid.prod_normalizedFactors_eq g.2.1.ne_zero,
        g.2.1.normalize_eq_self]
    right_inv := fun e ↦ funext fun i ↦ Fin.ext <|
      count_normalizedFactors_finset_prod_eq s.attach (fun j : s ↦ p j.1)
        (fun j : s ↦ (e j).1) hp_mon' hp_irr' hp_inj' (Finset.mem_attach s i) }

/-- Given the irreducible factorization `X ^ n - 1 = ∏ i ∈ s, p i ^ k i` in `F[X]` into distinct
monic irreducibles `p i` with `Nat.Coprime t n` (`t ≠ 0`), the number of `cycleShiftAut F t`-cyclic
codes of length `n` over `Fin t → F` equals `∏ i ∈ s, (k i + 1)`. -/
theorem card_isSkewCyclicCode_cycleShiftAut_eq_prod_of_coprime {F ι : Type*} [Field F]
    (t n : ℕ) [NeZero t] (hcop : Nat.Coprime t n)
    (s : Finset ι) (p : ι → F[X]) (k : ι → ℕ)
    (hp_mon : ∀ i ∈ s, (p i).Monic) (hp_irr : ∀ i ∈ s, Irreducible (p i))
    (hp_inj : Set.InjOn p s) (hfac : (Polynomial.X ^ n - 1 : F[X]) = ∏ i ∈ s, p i ^ k i) :
    Nat.card {C : LinearCode (Fin t → F) (Fin n) // IsSkewCyclicCode (cycleShiftAut F t) C} =
      ∏ i ∈ s, (k i + 1) := by
  classical
  have hprod_ne : (∏ i ∈ s, p i ^ k i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (hp_irr i hi).ne_zero
  have hne_n : NeZero n :=
    ⟨fun h0 ↦ hprod_ne (by rw [h0, pow_zero, sub_self] at hfac; exact hfac.symm)⟩
  rw [card_isSkewCyclicCode_cycleShiftAut_of_coprime F t n hcop,
    Nat.card_congr (cyclicCodeEquivMonicDvd F n)]
  have heq : {g : F[X] // g.Monic ∧ g ∣ Polynomial.X ^ n - 1} =
      {g : F[X] // g.Monic ∧ g ∣ ∏ i ∈ s, p i ^ k i} :=
    congrArg (fun x ↦ {g : F[X] // g.Monic ∧ g ∣ x}) hfac
  rw [heq, Nat.card_congr (monicDvdProdEquivPiFin s p k hp_mon hp_irr hp_inj), Nat.card_pi]
  simp only [Nat.card_fin]
  exact Finset.prod_coe_sort s (fun i ↦ k i + 1)

end CyclicCodeDivisorCount

/-! ### 5. Non-vacuity and separation witness -/

section Witness

/-- Concrete witness over `Fin 2 → ZMod 2` of length `4` (`Nat.gcd 2 4 = 2`) exhibiting a
nontrivial (`C ≠ ⊥`, `C ≠ ⊤`) `cycleShiftAut (ZMod 2) 2`-cyclic code that is not an ordinary
cyclic code over `Fin 2 → ZMod 2`. -/
theorem skewCyclic_cycleShiftAut_witness :
    let F := ZMod 2
    ∃ C : LinearCode (Fin 2 → F) (Fin 4),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧
      IsSkewCyclicCode (cycleShiftAut F 2) C ∧
      ¬ IsCyclicCode C ∧
      IsQuasiCyclicCode 2 (componentCode C 0) ∧
      ¬ IsCyclicCode (componentCode C 0) := by
  dsimp only
  let v₀ : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
  let D₀ : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {v₀}
  let D₁ : LinearCode (ZMod 2) (Fin 4) := D₀.map (cyclicShift (ZMod 2) 4)
  let C : LinearCode (Fin 2 → ZMod 2) (Fin 4) := assembleCode ![D₀, D₁]
  have hshift0 : cyclicShift (ZMod 2) 4 v₀ = ![0, 1, 0, 1] := by ext i; fin_cases i <;> rfl
  have hshift2 : ((cyclicShiftEquiv (ZMod 2) 4) ^ 2) v₀ = v₀ := by ext i; fin_cases i <;> rfl
  have hD₀_qc : IsQuasiCyclicCode 2 D₀ := fun v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [LinearEquiv.map_smul, hshift2]
    exact D₀.smul_mem c (Submodule.subset_span (Set.mem_singleton _))
  have hD₀_not_cyc : ¬ IsCyclicCode D₀ := by
    intro hcyc
    have hmem : cyclicShift (ZMod 2) 4 v₀ ∈ D₀ :=
      hcyc v₀ (Submodule.subset_span (Set.mem_singleton _))
    rw [hshift0] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, v₀, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero] at hc1
    exact one_ne_zero hc1.symm
  have hcomp0 : componentCode C 0 = D₀ := by rw [componentCode_assembleCode]; rfl
  have hC_skew : IsSkewCyclicCode (cycleShiftAut (ZMod 2) 2) C := by
    rw [isSkewCyclicCode_cycleShiftAut_iff_gcd, show Nat.gcd 2 4 = 2 from by decide, hcomp0]
    refine ⟨hD₀_qc, fun j ↦ ?_⟩
    fin_cases j
    · change componentCode C 0 =
        Submodule.map ((cyclicShiftEquiv (ZMod 2) 4) ^ (0 % 2)).toLinearMap D₀
      rw [hcomp0, Nat.zero_mod, cyclicShiftEquiv_pow_zero_toLinearMap, Submodule.map_id]
    · rw [componentCode_assembleCode]; rfl
  have hC_ne_bot : C ≠ ⊥ := fun hbot ↦ by
    have hv₀ := (mem_componentCode_iff C 0 v₀).mp
      (hcomp0 ▸ Submodule.subset_span (Set.mem_singleton _))
    have h0 := congrFun (congrFun (hbot ▸ hv₀) 0) 0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, v₀,
      Matrix.cons_val_zero] at h0
    exact one_ne_zero h0
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hcomp0 ▸ (mem_componentCode_iff C 0 ![1, 0, 0, 0]).mpr (htop ▸ Submodule.mem_top))
    have hc0 := congrFun hc 0; have hc2 := congrFun hc 2
    simp only [Pi.smul_apply, smul_eq_mul, v₀, Matrix.cons_val_zero, Matrix.cons_val] at hc0 hc2
    exact one_ne_zero (by rw [mul_one] at hc0 hc2; exact hc0.symm.trans hc2)
  have hC_not_cyc : ¬ IsCyclicCode C := fun hcyc ↦
    hD₀_not_cyc (hcomp0 ▸ fun v hv ↦ (mem_componentCode_iff C 0 _).mpr
      (hcyc _ ((mem_componentCode_iff C 0 v).mp hv)))
  exact ⟨C, hC_ne_bot, hC_ne_top, hC_skew, hC_not_cyc, by rwa [hcomp0], by rwa [hcomp0]⟩

end Witness

end Papers.arxiv_2205_08964
