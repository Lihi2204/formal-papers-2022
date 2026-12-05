module
/-
Source paper attribution (adapted work):
- Authors: Habibul Islam, Anna-Lena Horlemann
- Title: Galois Hull Dimensions of Gabidulin Codes
- Source: arXiv:2211.05068 (v1), https://arxiv.org/abs/2211.05068
- Copyright: Copyright (c) 2022 Habibul Islam, Anna-Lena Horlemann. Retained under License.
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ;
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 License).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the mathematical content of the source preprint above.
- Non-endorsement: The original authors and licensors do not endorse this adaptation.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_05068.HullDimension
import all PaperLib.InformationTheory.Coding.Hull

/-!
# Applications of Gabidulin Galois Hulls to EAQECCs (Section 4)

This module formalizes Section 4 of Habibul Islam and Anna-Lena Horlemann,
*"Galois Hull Dimensions of Gabidulin Codes"* (`arXiv:2211.05068v1`), on `TauCeti`'s canonical
symplectic phase space (`TauCeti.symplecticForm`, `TauCeti.symplecticWeight`,
`TauCeti.symplecticDual`, `TauCeti.symplecticHull`, `TauCeti.cssEAQECC`,
`TauCeti.eaqeccLogicalDim`, `TauCeti.eaqeccEbits`, `TauCeti.eaqeccMinDist`, `TauCeti.IsEAQECCMDS`
from `PaperLib.InformationTheory.Coding.Hull`):

1. **$e$-Galois CSS Entanglement-Assisted Quantum Error-Correcting Codes (`galoisCSSEAQECC`)**
   (Section 4, lines 314–326):
   * `frobeniusTwistSubmodule`: the coordinatewise $\sigma^{-1}$-twisted submodule
     $\{x : \iota \to L \mid \sigma \circ x \in C\}$, which satisfies
     `(RingEquiv.galoisDual σ C).euclideanDual = frobeniusTwistSubmodule σ C`.
   * `galoisCSSEAQECC`: the $e$-Galois CSS EAQECC stabilizer submodule
     $C^{\perp_0} \times C^{\perp_e} \le (\iota \to L) \times (\iota \to L)$, which reduces
     at $e = 0$ to `TauCeti.cssEAQECC C`.
   * `SatisfiesEAQECCSingletonBound`, `eaqeccLogicalDim_galoisCSSEAQECC`,
     `eaqeccEbits_galoisCSSEAQECC`, `eaqeccMinDist_galoisCSSEAQECC`,
     `isEAQECCMDS_galoisCSSEAQECC_iff`, and `galoisCSSEAQECC_zero_agrees_with_cssEAQECC`: exact
     quantum parameters stated directly on `TauCeti.eaqeccLogicalDim`, `TauCeti.eaqeccEbits`,
     `TauCeti.eaqeccMinDist`, and `TauCeti.IsEAQECCMDS`.
2. **Lemma 4.1 (`\label{lemma EAQECC}`)** (Section 4, lines 324–326):
   * `lemma_4_1_eaqecc_of_isMDS`: every classical $[n, k, d]_L$ MDS code $C$ yields an
     entanglement-assisted quantum MDS code (`IsEAQECCMDS (galoisCSSEAQECC K e C)`) with
     parameters $[[n, k - \dim_L(\mathrm{Hull}_e(C)), d; n - k - \dim_L(\mathrm{Hull}_e(C))]]_L$
     attaining the EAQECC Singleton bound (Equation (3), `\label{bound}`).
3. **Theorem 4.2 (`\label{theorem EAQ1}`)** (Section 4, lines 329–335):
   * `theorem_4_2_part1_eaqecc_gabidulin_of_le`: for a self-dual basis $\boldsymbol{\alpha}$ and
     $0 \le e \le k \le m$ ($1 \le k$), `galoisCSSEAQECC K e (RankMetric.gabidulinCode K α k)` is
     an $[[m, k - \ell, m - k + 1; m - k - \ell]]_L$ EAQECC attaining the EAQECC Singleton bound,
     where $\ell = \min(m - k, e)$.
   * `theorem_4_2_part2_eaqecc_gabidulin_of_gt`: for a self-dual basis $\boldsymbol{\alpha}$ and
     $k + 1 \le e \le m - 1$ ($1 \le k$), `galoisCSSEAQECC K e (RankMetric.gabidulinCode K α k)` is
     an $[[m, k - \ell, m - k + 1; m - k - \ell]]_L$ EAQECC attaining the EAQECC Singleton bound,
     where $\ell = \min(m - e, k)$.
4. **Table 1 (`\label{tab1}`)** (Section 4, lines 339–363):
   * `table1_rows1_and_2_binary_100`, `table1_rows1_and_2_binary_100_concrete` (instantiated on
     `GaloisField 2 100`), and `table1_rows3_and_4_ternary_67`,
     `table1_rows3_and_4_ternary_67_concrete` (instantiated on `GaloisField 3 67`).
-/

public section

namespace Papers.arxiv_2211_05068

open Module Matrix RankMetric TauCeti
open scoped Matrix

noncomputable section

/-! ### 1. $e$-Galois CSS EAQECC Construction and Exact Quantum Parameters -/

section GaloisCSSEAQECC

variable {L ι : Type*} [Field L]

/-- For a field automorphism $\sigma : L \simeq+* L$ and a linear code $C \le (\iota \to L)$,
`frobeniusTwistSubmodule σ C` is the $L$-submodule $\{x : \iota \to L \mid \sigma \circ x \in C\}$.
Its Euclidean dual is `RingEquiv.galoisDual σ C`. -/
def frobeniusTwistSubmodule (σ : L ≃+* L) (C : Submodule L (ι → L)) :
    Submodule L (ι → L) where
  carrier := { x : ι → L | (fun i ↦ σ (x i)) ∈ C }
  add_mem' {x y} hx hy := by
    have hEq : (fun i ↦ σ ((x + y) i)) = (fun i ↦ σ (x i)) + (fun i ↦ σ (y i)) := by
      ext i; exact map_add σ (x i) (y i)
    change (fun i ↦ σ ((x + y) i)) ∈ C
    rw [hEq]
    exact C.add_mem hx hy
  zero_mem' := by
    have hEq : (fun i : ι ↦ σ ((0 : ι → L) i)) = 0 := by
      ext i; exact map_zero σ
    change (fun i : ι ↦ σ ((0 : ι → L) i)) ∈ C
    rw [hEq]
    exact C.zero_mem
  smul_mem' c {x} hx := by
    have hEq : (fun i ↦ σ ((c • x) i)) = σ c • (fun i ↦ σ (x i)) := by
      ext i; exact map_mul σ c (x i)
    change (fun i ↦ σ ((c • x) i)) ∈ C
    rw [hEq]
    exact C.smul_mem (σ c) hx

@[simp]
theorem mem_frobeniusTwistSubmodule (σ : L ≃+* L) (C : Submodule L (ι → L)) (x : ι → L) :
    x ∈ frobeniusTwistSubmodule σ C ↔ (fun i ↦ σ (x i)) ∈ C :=
  Iff.rfl

variable [Fintype ι]

/-- The Euclidean dual of `frobeniusTwistSubmodule σ C` equals `RingEquiv.galoisDual σ C`. -/
theorem euclideanDual_frobeniusTwistSubmodule (σ : L ≃+* L) (C : Submodule L (ι → L)) :
    (frobeniusTwistSubmodule σ C).euclideanDual = RingEquiv.galoisDual σ C := by
  ext y
  rw [Submodule.mem_euclideanDual, RingEquiv.mem_galoisDual]
  constructor
  · intro h x hx
    have hmem : (fun i ↦ σ.symm (x i)) ∈ frobeniusTwistSubmodule σ C := by
      rw [mem_frobeniusTwistSubmodule]
      simpa using hx
    have hdot := h (fun i ↦ σ.symm (x i)) hmem
    rw [← σ.symm.map_eq_zero_iff, map_sum]
    simpa [dotProduct, map_mul] using hdot
  · intro h x hx
    rw [mem_frobeniusTwistSubmodule] at hx
    have hgal := h (fun i ↦ σ (x i)) hx
    rw [← σ.map_eq_zero_iff, dotProduct, map_sum]
    simpa [map_mul] using hgal

/-- The Euclidean dual of `RingEquiv.galoisDual σ C` is `frobeniusTwistSubmodule σ C`. -/
theorem euclideanDual_ringEquivGaloisDual (σ : L ≃+* L) (C : Submodule L (ι → L)) :
    (RingEquiv.galoisDual σ C).euclideanDual = frobeniusTwistSubmodule σ C := by
  rw [← euclideanDual_frobeniusTwistSubmodule, Submodule.euclideanDual_euclideanDual]

/-- Coordinatewise application of $\sigma$ preserves Hamming weight `hammingNorm`. -/
theorem hammingNorm_comp_ringEquiv [DecidableEq L] (σ : L ≃+* L) (x : ι → L) :
    hammingNorm (fun i ↦ σ (x i)) = hammingNorm x := by
  simp [hammingNorm]

/-- **Equidimensional Grassmann hull symmetry**: for any two subspaces
$C_1, C_2 \le (\iota \to L)$ of equal dimension ($\dim_L C_1 = \dim_L C_2$),
$\dim_L(C_1 \sqcap C_2^{\perp_0}) = \dim_L(C_2 \sqcap C_1^{\perp_0})$. -/
theorem finrank_inf_euclideanDual_eq_of_finrank_eq
    {C₁ C₂ : Submodule L (ι → L)} (h : Module.finrank L C₁ = Module.finrank L C₂) :
    Module.finrank L ↥(C₁ ⊓ C₂.euclideanDual) =
      Module.finrank L ↥(C₂ ⊓ C₁.euclideanDual) := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual (C₁.euclideanDual ⊔ C₂)
  rw [Submodule.euclideanDual_sup, Submodule.euclideanDual_euclideanDual] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq C₁.euclideanDual C₂
  have h3 := Submodule.finrank_add_finrank_euclideanDual C₁
  rw [inf_comm] at h2
  omega

/-- An EAQECC with phase-space stabilizer submodule $S$ satisfies the **EAQECC Singleton bound**
(Equation (3), `\label{bound}`, Section 4, line 317: $k_Q + 2 d \le n + c + 2$, written without
truncated natural-number subtraction). -/
def SatisfiesEAQECCSingletonBound [DecidableEq L]
    (S : Submodule L ((ι → L) × (ι → L))) : Prop :=
  eaqeccLogicalDim S + 2 * eaqeccMinDist S ≤ Fintype.card ι + eaqeccEbits S + 2

theorem satisfiesEAQECCSingletonBound_def [DecidableEq L]
    (S : Submodule L ((ι → L) × (ι → L))) :
    SatisfiesEAQECCSingletonBound S ↔
      eaqeccLogicalDim S + 2 * eaqeccMinDist S ≤ Fintype.card ι + eaqeccEbits S + 2 :=
  Iff.rfl

variable (K : Type*) [Field K] [Finite K] [Finite L] [Algebra K L]

/-- The **$e$-Galois Calderbank–Shor–Steane (CSS) entanglement-assisted quantum error-correcting
code** attached to a classical linear code $C \le (\iota \to L)$ (Section 4, lines 321–326, citing
Cao 2021, Guenda et al. 2020, and Liu et al. 2019), modeled on `TauCeti`'s canonical symplectic
phase space `Submodule L ((ι → L) × (ι → L))` as the product stabilizer submodule
$C^{\perp_0} \times C^{\perp_e}$. -/
def galoisCSSEAQECC (e : ℕ) (C : LinearCode L ι) : Submodule L ((ι → L) × (ι → L)) :=
  C.euclideanDual.prod (galoisDual K e C)

theorem galoisCSSEAQECC_def (e : ℕ) (C : LinearCode L ι) :
    galoisCSSEAQECC K e C = C.euclideanDual.prod (galoisDual K e C) := by
  rfl

/-- At $e = 0$, `galoisCSSEAQECC K 0 C` coincides with `TauCeti.cssEAQECC C`. -/
@[simp]
theorem galoisCSSEAQECC_zero_eq_cssEAQECC (C : LinearCode L ι) :
    galoisCSSEAQECC K 0 C = cssEAQECC C := by
  rw [galoisCSSEAQECC_def, galoisDual_zero_eq_euclideanDual, cssEAQECC_def]

/-- The symplectic dual of `galoisCSSEAQECC K e C` is
`(frobeniusTwistSubmodule (qFrobeniusEquiv K L e) C).prod C`. -/
theorem symplecticDual_galoisCSSEAQECC (e : ℕ) (C : LinearCode L ι) :
    symplecticDual (galoisCSSEAQECC K e C) =
      (frobeniusTwistSubmodule (qFrobeniusEquiv K L (e : ℤ)) C).prod C := by
  rw [galoisCSSEAQECC_def, symplecticDual_prod, galoisDual_def,
    euclideanDual_ringEquivGaloisDual, Submodule.euclideanDual_euclideanDual]

/-- The $L$-dimension of `galoisCSSEAQECC K e C` is $2 (|\iota| - \dim_L C)$. -/
theorem finrank_galoisCSSEAQECC (e : ℕ) (C : LinearCode L ι) :
    Module.finrank L (galoisCSSEAQECC K e C) = 2 * (Fintype.card ι - Module.finrank L C) := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual C
  have h2 := finrank_add_finrank_galoisDual K e C
  rw [galoisCSSEAQECC_def, (Submodule.prodEquiv C.euclideanDual (galoisDual K e C)).finrank_eq,
    Module.finrank_prod]
  omega

/-- The $L$-dimension of `symplecticDual (galoisCSSEAQECC K e C)` is $2 \dim_L C$. -/
theorem finrank_symplecticDual_galoisCSSEAQECC (e : ℕ) (C : LinearCode L ι) :
    Module.finrank L (symplecticDual (galoisCSSEAQECC K e C)) = 2 * Module.finrank L C := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual
    (frobeniusTwistSubmodule (qFrobeniusEquiv K L (e : ℤ)) C)
  rw [euclideanDual_frobeniusTwistSubmodule, ← galoisDual_def] at h1
  have h2 := finrank_add_finrank_galoisDual K e C
  rw [symplecticDual_galoisCSSEAQECC,
    (Submodule.prodEquiv (frobeniusTwistSubmodule (qFrobeniusEquiv K L (e : ℤ)) C) C).finrank_eq,
    Module.finrank_prod]
  omega

/-- The $L$-dimension of `symplecticHull (galoisCSSEAQECC K e C)` is
$2 \dim_L(\mathrm{Hull}_e(C))$. -/
theorem finrank_symplecticHull_galoisCSSEAQECC (e : ℕ) (C : LinearCode L ι) :
    Module.finrank L (symplecticHull (galoisCSSEAQECC K e C)) = 2 * galoisHullDim K e C := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual C
  have h2 := finrank_add_finrank_galoisDual K e C
  have hdim_eq : Module.finrank L C.euclideanDual = Module.finrank L (galoisDual K e C) := by
    omega
  have hsymm := finrank_inf_euclideanDual_eq_of_finrank_eq hdim_eq
  rw [galoisCSSEAQECC_def, symplecticHull_prod,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, hsymm,
    Submodule.euclideanDual_euclideanDual, inf_comm, ← galoisHull_def, ← galoisHullDim_def,
    two_mul]

/-- The $e$-Galois hull dimension of $C$ never exceeds $\dim_L C$. -/
theorem galoisHullDim_le_finrank (e : ℕ) (C : LinearCode L ι) :
    galoisHullDim K e C ≤ Module.finrank L C := by
  rw [galoisHullDim_def, galoisHull_def]
  exact Submodule.finrank_mono inf_le_left

/-- The $e$-Galois hull dimension of $C$ never exceeds $|\iota| - \dim_L C$. -/
theorem galoisHullDim_le_card_sub_finrank (e : ℕ) (C : LinearCode L ι) :
    galoisHullDim K e C ≤ Fintype.card ι - Module.finrank L C := by
  have hle : galoisHullDim K e C ≤ Module.finrank L (galoisDual K e C) := by
    rw [galoisHullDim_def, galoisHull_def]
    exact Submodule.finrank_mono inf_le_right
  have hsum := finrank_add_finrank_galoisDual K e C
  omega

omit [Finite L] in
private lemma eaqeccLogicalDim_eq (S : Submodule L ((ι → L) × (ι → L))) :
    eaqeccLogicalDim S =
      (Module.finrank L (symplecticDual S) - Module.finrank L (symplecticHull S)) / 2 :=
  rfl

omit [Finite L] in
private lemma eaqeccEbits_eq (S : Submodule L ((ι → L) × (ι → L))) :
    eaqeccEbits S = (Module.finrank L S - Module.finrank L (symplecticHull S)) / 2 :=
  rfl

omit [Finite L] in
private lemma eaqeccMinDist_eq [DecidableEq L] (S : Submodule L ((ι → L) × (ι → L))) :
    eaqeccMinDist S =
      ((fun u : (ι → L) × (ι → L) ↦ fun i ↦ (u.1 i, u.2 i)) ''
        (symplecticDual S : Set ((ι → L) × (ι → L)))).hammingMinDist :=
  rfl

/-- **Logical qudit dimension of `galoisCSSEAQECC`** (Lemma 4.1, line 325):
`eaqeccLogicalDim (galoisCSSEAQECC K e C) = Module.finrank L C - galoisHullDim K e C`. -/
theorem eaqeccLogicalDim_galoisCSSEAQECC (e : ℕ) (C : LinearCode L ι) :
    eaqeccLogicalDim (galoisCSSEAQECC K e C) =
      Module.finrank L C - galoisHullDim K e C := by
  rw [eaqeccLogicalDim_eq, finrank_symplecticDual_galoisCSSEAQECC,
    finrank_symplecticHull_galoisCSSEAQECC, ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- **Entanglement ebit count of `galoisCSSEAQECC`** (Lemma 4.1, line 325):
`eaqeccEbits (galoisCSSEAQECC K e C) = Fintype.card ι - Module.finrank L C -
galoisHullDim K e C`. -/
theorem eaqeccEbits_galoisCSSEAQECC (e : ℕ) (C : LinearCode L ι) :
    eaqeccEbits (galoisCSSEAQECC K e C) =
      Fintype.card ι - Module.finrank L C - galoisHullDim K e C := by
  rw [eaqeccEbits_eq, finrank_galoisCSSEAQECC, finrank_symplecticHull_galoisCSSEAQECC,
    ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- **Symplectic minimum distance of `galoisCSSEAQECC`** (Lemma 4.1, line 325):
`eaqeccMinDist (galoisCSSEAQECC K e C)` equals the classical minimum Hamming distance of $C$. -/
theorem eaqeccMinDist_galoisCSSEAQECC [DecidableEq L] (e : ℕ) (C : LinearCode L ι) :
    eaqeccMinDist (galoisCSSEAQECC K e C) = (C : Set (ι → L)).hammingMinDist := by
  rw [eaqeccMinDist_eq, symplecticDual_galoisCSSEAQECC]
  let σ := qFrobeniusEquiv K L (e : ℤ)
  let D := frobeniusTwistSubmodule σ C
  let φ : ((ι → L) × (ι → L)) →ₗ[L] (ι → L × L) :=
    { toFun := fun u i ↦ (u.1 i, u.2 i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    ext i
    · exact congrArg Prod.fst (congrFun huv i)
    · exact congrArg Prod.snd (congrFun huv i)
  change (((D.prod C).map φ : Submodule L (ι → L × L)) : Set (ι → L × L)).hammingMinDist =
    (C : Set (ι → L)).hammingMinDist
  by_cases hC : C = ⊥
  · subst hC
    have hD_bot : D = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [mem_frobeniusTwistSubmodule, Submodule.mem_bot] at hx
      ext i
      exact σ.injective ((congrFun hx i).trans (map_zero σ).symm)
    have hbot : D.prod (⊥ : Submodule L (ι → L)) = ⊥ := by
      rw [hD_bot]
      ext ⟨x, y⟩
      simp
    rw [hbot, Submodule.map_bot]
    simp [Set.hammingMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton]
  · have hprod_ne : (D.prod C).map φ ≠ ⊥ := by
      intro hbot
      apply hC
      rw [eq_bot_iff]
      intro x hx
      have hmem : φ (0, x) ∈ (⊥ : Submodule L (ι → L × L)) :=
        hbot ▸ Submodule.mem_map_of_mem (Submodule.mem_prod.mpr ⟨D.zero_mem, hx⟩)
      rw [Submodule.mem_bot] at hmem ⊢
      exact (Prod.mk.inj (hφ_inj (hmem.trans φ.map_zero.symm))).2
    have hC_add : C.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    have hprod_add : ((D.prod C).map φ).toAddSubgroup ≠ ⊥ :=
      fun h ↦ hprod_ne (Submodule.toAddSubgroup_injective h)
    apply le_antisymm
    · obtain ⟨x, hxC, hx0, hxd⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC_add
      rw [Submodule.coe_toAddSubgroup] at hxd
      have hmem : φ (0, x) ∈ (D.prod C).map φ :=
        Submodule.mem_map_of_mem (Submodule.mem_prod.mpr ⟨D.zero_mem, hxC⟩)
      have hne : φ (0, x) ≠ 0 := fun h ↦ hx0 (Prod.mk.inj (hφ_inj (h.trans φ.map_zero.symm))).2
      have hle := Set.hammingMinDist_le_hammingNorm ((D.prod C).map φ).zero_mem hmem hne
      have hwt : hammingNorm (φ (0, x)) = hammingNorm x :=
        (symplecticWeight_def ((0 : ι → L), x)).symm.trans (symplecticWeight_inr x)
      rw [hwt, hxd] at hle
      exact hle
    · rw [← Submodule.coe_toAddSubgroup ((D.prod C).map φ),
        Set.le_hammingMinDist_iff_hammingNorm hprod_add]
      rintro _ ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩ hne
      have hφ_wt : hammingNorm (φ (u₁, u₂)) = symplecticWeight (u₁, u₂) :=
        (symplecticWeight_def (u₁, u₂)).symm
      rw [hφ_wt]
      have hu_ne : (u₁, u₂) ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
      by_cases hu₂0 : u₂ = 0
      · have hu₁0 : u₁ ≠ 0 := fun h ↦ hu_ne (Prod.ext h hu₂0)
        have hσu₁_mem : (fun i ↦ σ (u₁ i)) ∈ C := hu₁
        have hσu₁_ne : (fun i ↦ σ (u₁ i)) ≠ 0 := by
          intro h0
          apply hu₁0
          ext i
          exact σ.injective ((congrFun h0 i).trans (map_zero σ).symm)
        have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hσu₁_mem hσu₁_ne
        rw [hammingNorm_comp_ringEquiv] at hle
        exact hle.trans (hammingNorm_fst_le_symplecticWeight (u₁, u₂))
      · exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hu₂ hu₂0).trans
          (hammingNorm_snd_le_symplecticWeight (u₁, u₂))

/-- The $e$-Galois CSS EAQECC `galoisCSSEAQECC K e C` attains the EAQECC Singleton bound
(Equation (3), `\label{bound}`) if and only if the classical linear code $C$ is MDS
(`TauCeti.IsMDS C`). -/
theorem isEAQECCMDS_galoisCSSEAQECC_iff [DecidableEq L] (e : ℕ) (C : LinearCode L ι) :
    IsEAQECCMDS (galoisCSSEAQECC K e C) ↔ IsMDS C := by
  rw [isEAQECCMDS_def, isMDS_def, symplecticDual_galoisCSSEAQECC,
    eaqeccLogicalDim_galoisCSSEAQECC, eaqeccEbits_galoisCSSEAQECC,
    eaqeccMinDist_galoisCSSEAQECC]
  let D := frobeniusTwistSubmodule (qFrobeniusEquiv K L (e : ℤ)) C
  have hbot : D.prod C ≠ ⊥ ↔ C ≠ ⊥ := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [eq_bot_iff] at h ⊢
      intro x hx
      have : ((0 : ι → L), x) ∈ (⊥ : Submodule L ((ι → L) × (ι → L))) :=
        h (Submodule.mem_prod.mpr ⟨D.zero_mem, hx⟩)
      simpa using this
    · subst h
      ext ⟨x, y⟩
      simp only [Submodule.mem_prod, Submodule.mem_bot, Prod.mk_eq_zero]
      refine ⟨fun ⟨hx, hy⟩ ↦ ⟨?_, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx.symm ▸ D.zero_mem, hy⟩⟩
      ext i
      exact (qFrobeniusEquiv K L (e : ℤ)).injective
        ((congrFun hx i).trans (map_zero _).symm)
  have hle1 := galoisHullDim_le_finrank K e C
  have hle2 := galoisHullDim_le_card_sub_finrank K e C
  have hdim : Module.finrank L C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [hbot]
  refine and_congr_right fun _ ↦ ?_
  omega

/-- At $e = 0$, every parameter of `galoisCSSEAQECC K 0 C` agrees identically with `TauCeti`'s
canonical `cssEAQECC C`, `eaqeccLogicalDim`, `eaqeccEbits`, `eaqeccMinDist`, and `IsEAQECCMDS`. -/
theorem galoisCSSEAQECC_zero_agrees_with_cssEAQECC [DecidableEq L] (C : LinearCode L ι) :
    galoisCSSEAQECC K 0 C = cssEAQECC C ∧
      eaqeccLogicalDim (galoisCSSEAQECC K 0 C) = eaqeccLogicalDim (cssEAQECC C) ∧
      eaqeccEbits (galoisCSSEAQECC K 0 C) = eaqeccEbits (cssEAQECC C) ∧
      eaqeccMinDist (galoisCSSEAQECC K 0 C) = eaqeccMinDist (cssEAQECC C) ∧
      (IsEAQECCMDS (galoisCSSEAQECC K 0 C) ↔ IsEAQECCMDS (cssEAQECC C)) := by
  have h0 := galoisCSSEAQECC_zero_eq_cssEAQECC K C
  exact ⟨h0, by rw [h0], by rw [h0], by rw [h0], by rw [h0]⟩

/-- **Lemma 4.1 of `arXiv:2211.05068v1` (`\label{lemma EAQECC}`)** (Section 4, lines 324–326,
citing Cao 2021, Corollary IV.1): For any classical MDS code $C \le (\iota \to L)$ of parameters
$[n, k, d]_L$ (where $n = |\iota|$, $k = \dim_L C$, and $d = \mathrm{hammingMinDist}(C)$), the
$e$-Galois CSS construction `S := galoisCSSEAQECC K e C` is an entanglement-assisted quantum MDS
code (`IsEAQECCMDS S`) with parameters
$[[n, k - \dim_L(\mathrm{Hull}_e(C)), d; n - k - \dim_L(\mathrm{Hull}_e(C))]]_L$ attaining the
EAQECC Singleton bound $2 d = n - k_Q + 2 + c$ of Equation (3) (`\label{bound}`). -/
theorem lemma_4_1_eaqecc_of_isMDS [DecidableEq L] {C : LinearCode L ι} (hC : IsMDS C) (e : ℕ) :
    let S := galoisCSSEAQECC K e C
    IsEAQECCMDS S ∧
      SatisfiesEAQECCSingletonBound S ∧
      eaqeccLogicalDim S = Module.finrank L C - galoisHullDim K e C ∧
      eaqeccMinDist S = (C : Set (ι → L)).hammingMinDist ∧
      eaqeccEbits S = Fintype.card ι - Module.finrank L C - galoisHullDim K e C ∧
      2 * eaqeccMinDist S =
        Fintype.card ι - eaqeccLogicalDim S + 2 + eaqeccEbits S := by
  dsimp only
  have hmds : IsEAQECCMDS (galoisCSSEAQECC K e C) :=
    (isEAQECCMDS_galoisCSSEAQECC_iff K e C).mpr hC
  have hle1 := galoisHullDim_le_finrank K e C
  have hle2 := galoisHullDim_le_card_sub_finrank K e C
  have hdim : Module.finrank L C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hbound := (isEAQECCMDS_def (galoisCSSEAQECC K e C)).mp hmds
  have hlog := eaqeccLogicalDim_galoisCSSEAQECC K e C
  have hebits := eaqeccEbits_galoisCSSEAQECC K e C
  have heq : 2 * eaqeccMinDist (galoisCSSEAQECC K e C) =
      Fintype.card ι - eaqeccLogicalDim (galoisCSSEAQECC K e C) + 2 +
        eaqeccEbits (galoisCSSEAQECC K e C) := by
    omega
  exact ⟨hmds, hbound.2.le, hlog, eaqeccMinDist_galoisCSSEAQECC K e C, hebits, heq⟩

end GaloisCSSEAQECC

/-! ### 2. Theorem 4.2 (`\label{theorem EAQ1}`) and Table 1 (`\label{tab1}`) -/

section Theorem4_2AndTable1

variable {K L ι : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]
  [Fintype ι] [DecidableEq ι] [DecidableEq L]

/-- **Theorem 4.2(1) of `arXiv:2211.05068v1` (`\label{theorem EAQ1}`, Case 1: $0 \le e \le k$)**
(Section 4, lines 329–332): Let $\boldsymbol{\alpha}$ be a self-dual basis of $L$ over $K$, and
let $G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m = [L : K]$ and dimension
$1 \le k \le m$. Then for $0 \le e \le k$,
`S := galoisCSSEAQECC K e (RankMetric.gabidulinCode K α k)` is an
$[[m, k - \ell, m - k + 1; m - k - \ell]]_L$ EAQECC attaining the EAQECC Singleton bound
(`IsEAQECCMDS S`), where $\ell = \min(m - k, e)$. -/
theorem theorem_4_2_part1_eaqecc_gabidulin_of_le
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank K L) (he : e ≤ k) :
    let m := Module.finrank K L
    let ℓ := min (m - k) e
    let S := galoisCSSEAQECC K e (RankMetric.gabidulinCode K α k)
    IsEAQECCMDS S ∧
      Fintype.card ι = m ∧
      eaqeccLogicalDim S = k - ℓ ∧
      eaqeccMinDist S = m - k + 1 ∧
      eaqeccEbits S = m - k - ℓ ∧
      2 * eaqeccMinDist S = m - eaqeccLogicalDim S + 2 + eaqeccEbits S := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card ι = Module.finrank K L :=
    (Module.finrank_eq_card_basis α).symm
  have hmds := isMDS_gabidulinCode α hk1 hk
  obtain ⟨hqmds, _, hlog, hdist, hebits, hbound⟩ := lemma_4_1_eaqecc_of_isMDS K hmds e
  have hhull := galoisHullDim_gabidulinCode_of_le hα hk he
  have hdim := finrank_gabidulinCode α hk
  have hd := hammingMinDist_gabidulinCode α hk1 hk
  dsimp only
  refine ⟨hqmds, hcard, ?_, ?_, ?_, ?_⟩
  · rw [hlog, hdim, hhull]
  · rw [hdist, hd, hcard]
  · rw [hebits, hcard, hdim, hhull]
  · rw [← hcard, hbound]

/-- **Theorem 4.2(2) of `arXiv:2211.05068v1` (`\label{theorem EAQ1}`, Case 2:
$k + 1 \le e \le m - 1$)** (Section 4, lines 329–335): Let $\boldsymbol{\alpha}$ be a self-dual
basis of $L$ over $K$, and let $G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length
$m = [L : K]$ and dimension $1 \le k$. Then for $k + 1 \le e \le m - 1$,
`S := galoisCSSEAQECC K e (RankMetric.gabidulinCode K α k)` is an
$[[m, k - \ell, m - k + 1; m - k - \ell]]_L$ EAQECC attaining the EAQECC Singleton bound
(`IsEAQECCMDS S`), where $\ell = \min(m - e, k)$. -/
theorem theorem_4_2_part2_eaqecc_gabidulin_of_gt
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk1 : 1 ≤ k) (hk : k < e) (he : e < Module.finrank K L) :
    let m := Module.finrank K L
    let ℓ := min (m - e) k
    let S := galoisCSSEAQECC K e (RankMetric.gabidulinCode K α k)
    IsEAQECCMDS S ∧
      Fintype.card ι = m ∧
      eaqeccLogicalDim S = k - ℓ ∧
      eaqeccMinDist S = m - k + 1 ∧
      eaqeccEbits S = m - k - ℓ ∧
      2 * eaqeccMinDist S = m - eaqeccLogicalDim S + 2 + eaqeccEbits S := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hkm : k ≤ Module.finrank K L := le_of_lt (lt_trans hk he)
  have hcard : Fintype.card ι = Module.finrank K L :=
    (Module.finrank_eq_card_basis α).symm
  have hmds := isMDS_gabidulinCode α hk1 hkm
  obtain ⟨hqmds, _, hlog, hdist, hebits, hbound⟩ := lemma_4_1_eaqecc_of_isMDS K hmds e
  have hhull := galoisHullDim_gabidulinCode_of_gt hα hk he
  have hdim := finrank_gabidulinCode α hkm
  have hd := hammingMinDist_gabidulinCode α hk1 hkm
  dsimp only
  refine ⟨hqmds, hcard, ?_, ?_, ?_, ?_⟩
  · rw [hlog, hdim, hhull]
  · rw [hdist, hd, hcard]
  · rw [hebits, hcard, hdim, hhull]
  · rw [← hcard, hbound]

end Theorem4_2AndTable1

section Table1

/-- **Table 1 (`\label{tab1}`), Rows 1 and 2 (`(q^m, e) = (2^{100}, 2)`)** (Section 4,
lines 345–355): For any degree-$100$ extension $L$ of $\mathbb{F}_2 = \mathrm{ZMod}\ 2$,
$\lfloor \frac{2^2 + 100}{2^2 + 1} \rfloor = 20$, Lemma 2.1 guarantees a self-dual basis
$\boldsymbol{\alpha}$ of $L$ over $\mathbb{F}_2$, and for $e = 2$:
* **Row 1 ($21 \le k \le 98$)**: `S := galoisCSSEAQECC (ZMod 2) 2 (gabidulinCode (ZMod 2) α k)` is
  a $[[100, k - 2, 101 - k; 98 - k]]_L$ EAQECC with $k > 20$.
* **Row 2 ($98 \le k \le 100$)**: `S := galoisCSSEAQECC (ZMod 2) 2 (gabidulinCode (ZMod 2) α k)`
  is a $[[100, 2 k - 100, 101 - k; 0]]_L$ standard ($0$-ebit) QECC with $k > 20$. -/
theorem table1_rows1_and_2_binary_100 (L : Type*) [Field L] [Finite L] [Algebra (ZMod 2) L]
    [DecidableEq L] (hm : Module.finrank (ZMod 2) L = 100) :
    (2 ^ 2 + 100) / (2 ^ 2 + 1) = 20 ∧
    ∃ α : Module.Basis (Fin (Module.finrank (ZMod 2) L)) (ZMod 2) L,
      IsSelfDualBasis α ∧
      (∀ k : ℕ, 21 ≤ k → k ≤ 98 →
        let S := galoisCSSEAQECC (ZMod 2) 2 (RankMetric.gabidulinCode (ZMod 2) α k)
        (2 ^ 2 + 100) / (2 ^ 2 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = k - 2 ∧
        eaqeccMinDist S = 101 - k ∧
        eaqeccEbits S = 98 - k) ∧
      (∀ k : ℕ, 98 ≤ k → k ≤ 100 →
        let S := galoisCSSEAQECC (ZMod 2) 2 (RankMetric.gabidulinCode (ZMod 2) α k)
        (2 ^ 2 + 100) / (2 ^ 2 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = 2 * k - 100 ∧
        eaqeccMinDist S = 101 - k ∧
        eaqeccEbits S = 0) := by
  refine ⟨by decide, ?_⟩
  have hparity : Even (Nat.card (ZMod 2)) ∨
      (Odd (Nat.card (ZMod 2)) ∧ Odd (Module.finrank (ZMod 2) L)) := by
    left; rw [Nat.card_zmod]; decide
  obtain ⟨α, hα⟩ := (exists_isSelfDualBasis_iff (ZMod 2) L).mpr hparity
  refine ⟨α, hα, fun k hk21 hk98 ↦ ?_, fun k hk98 hk100 ↦ ?_⟩
  · obtain ⟨hmds, _, hlog, hdist, hebits, _⟩ :=
      theorem_4_2_part1_eaqecc_gabidulin_of_le hα (k := k) (e := 2)
        (by omega) (by omega) (by omega)
    dsimp only at hlog hdist hebits ⊢
    refine ⟨by omega, hmds, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨hmds, _, hlog, hdist, hebits, _⟩ :=
      theorem_4_2_part1_eaqecc_gabidulin_of_le hα (k := k) (e := 2)
        (by omega) (by omega) (by omega)
    dsimp only at hlog hdist hebits ⊢
    refine ⟨by omega, hmds, ?_, ?_, ?_⟩ <;> omega

/-- Concrete instantiation of **Table 1, Rows 1 and 2** on Mathlib's `GaloisField 2 100`,
confirming non-vacuity of the degree-$100$ binary extension hypothesis. -/
theorem table1_rows1_and_2_binary_100_concrete :
    let _ : DecidableEq (GaloisField 2 100) := Classical.decEq _
    (2 ^ 2 + 100) / (2 ^ 2 + 1) = 20 ∧
    ∃ α : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 100)))
        (ZMod 2) (GaloisField 2 100),
      IsSelfDualBasis α ∧
      (∀ k : ℕ, 21 ≤ k → k ≤ 98 →
        let S := galoisCSSEAQECC (ZMod 2) 2 (RankMetric.gabidulinCode (ZMod 2) α k)
        (2 ^ 2 + 100) / (2 ^ 2 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = k - 2 ∧
        eaqeccMinDist S = 101 - k ∧
        eaqeccEbits S = 98 - k) ∧
      (∀ k : ℕ, 98 ≤ k → k ≤ 100 →
        let S := galoisCSSEAQECC (ZMod 2) 2 (RankMetric.gabidulinCode (ZMod 2) α k)
        (2 ^ 2 + 100) / (2 ^ 2 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = 2 * k - 100 ∧
        eaqeccMinDist S = 101 - k ∧
        eaqeccEbits S = 0) := by
  let _ : DecidableEq (GaloisField 2 100) := Classical.decEq _
  exact table1_rows1_and_2_binary_100 (GaloisField 2 100)
    (GaloisField.finrank (p := 2) (n := 100) (by decide))

/-- **Table 1 (`\label{tab1}`), Rows 3 and 4 (`(q^m, e) = (3^{67}, 40)`)** (Section 4,
lines 357–359): For any degree-$67$ extension $L$ of $\mathbb{F}_3 = \mathrm{ZMod}\ 3$,
$\lfloor \frac{3^{40} + 67}{3^{40} + 1} \rfloor = 1$, Lemma 2.1 guarantees a self-dual basis
$\boldsymbol{\alpha}$ of $L$ over $\mathbb{F}_3$, and for $e = 40$:
* **Row 3 ($2 \le k \le 27$)**: `S := galoisCSSEAQECC (ZMod 3) 40 (gabidulinCode (ZMod 3) α k)` is
  a $[[67, 0, 68 - k; 67 - 2 k]]_L$ EAQECC with $k > 1$.
* **Row 4 ($27 \le k \le 39$)**: `S := galoisCSSEAQECC (ZMod 3) 40 (gabidulinCode (ZMod 3) α k)`
  is a $[[67, k - 27, 68 - k; 40 - k]]_L$ EAQECC with $k > 1$. -/
theorem table1_rows3_and_4_ternary_67 (L : Type*) [Field L] [Finite L] [Algebra (ZMod 3) L]
    [DecidableEq L] (hm : Module.finrank (ZMod 3) L = 67) :
    (3 ^ 40 + 67) / (3 ^ 40 + 1) = 1 ∧
    ∃ α : Module.Basis (Fin (Module.finrank (ZMod 3) L)) (ZMod 3) L,
      IsSelfDualBasis α ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ 27 →
        let S := galoisCSSEAQECC (ZMod 3) 40 (RankMetric.gabidulinCode (ZMod 3) α k)
        (3 ^ 40 + 67) / (3 ^ 40 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = 0 ∧
        eaqeccMinDist S = 68 - k ∧
        eaqeccEbits S = 67 - 2 * k) ∧
      (∀ k : ℕ, 27 ≤ k → k ≤ 39 →
        let S := galoisCSSEAQECC (ZMod 3) 40 (RankMetric.gabidulinCode (ZMod 3) α k)
        (3 ^ 40 + 67) / (3 ^ 40 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = k - 27 ∧
        eaqeccMinDist S = 68 - k ∧
        eaqeccEbits S = 40 - k) := by
  have hthresh : (3 ^ 40 + 67) / (3 ^ 40 + 1) = 1 := by decide
  refine ⟨hthresh, ?_⟩
  have hparity : Even (Nat.card (ZMod 3)) ∨
      (Odd (Nat.card (ZMod 3)) ∧ Odd (Module.finrank (ZMod 3) L)) := by
    right; rw [Nat.card_zmod, hm]; exact ⟨by decide, by decide⟩
  obtain ⟨α, hα⟩ := (exists_isSelfDualBasis_iff (ZMod 3) L).mpr hparity
  refine ⟨α, hα, fun k hk2 hk27 ↦ ?_, fun k hk27 hk39 ↦ ?_⟩
  · obtain ⟨hmds, _, hlog, hdist, hebits, _⟩ :=
      theorem_4_2_part2_eaqecc_gabidulin_of_gt hα (k := k) (e := 40)
        (by omega) (by omega) (by omega)
    dsimp only at hlog hdist hebits ⊢
    rw [hthresh]
    refine ⟨by omega, hmds, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨hmds, _, hlog, hdist, hebits, _⟩ :=
      theorem_4_2_part2_eaqecc_gabidulin_of_gt hα (k := k) (e := 40)
        (by omega) (by omega) (by omega)
    dsimp only at hlog hdist hebits ⊢
    rw [hthresh]
    refine ⟨by omega, hmds, ?_, ?_, ?_⟩ <;> omega

/-- Concrete instantiation of **Table 1, Rows 3 and 4** on Mathlib's `GaloisField 3 67`,
confirming non-vacuity of the degree-$67$ ternary extension hypothesis. -/
theorem table1_rows3_and_4_ternary_67_concrete :
    let _ : DecidableEq (GaloisField 3 67) := Classical.decEq _
    (3 ^ 40 + 67) / (3 ^ 40 + 1) = 1 ∧
    ∃ α : Module.Basis (Fin (Module.finrank (ZMod 3) (GaloisField 3 67)))
        (ZMod 3) (GaloisField 3 67),
      IsSelfDualBasis α ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ 27 →
        let S := galoisCSSEAQECC (ZMod 3) 40 (RankMetric.gabidulinCode (ZMod 3) α k)
        (3 ^ 40 + 67) / (3 ^ 40 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = 0 ∧
        eaqeccMinDist S = 68 - k ∧
        eaqeccEbits S = 67 - 2 * k) ∧
      (∀ k : ℕ, 27 ≤ k → k ≤ 39 →
        let S := galoisCSSEAQECC (ZMod 3) 40 (RankMetric.gabidulinCode (ZMod 3) α k)
        (3 ^ 40 + 67) / (3 ^ 40 + 1) < k ∧
        IsEAQECCMDS S ∧
        eaqeccLogicalDim S = k - 27 ∧
        eaqeccMinDist S = 68 - k ∧
        eaqeccEbits S = 40 - k) := by
  let _ : DecidableEq (GaloisField 3 67) := Classical.decEq _
  exact table1_rows3_and_4_ternary_67 (GaloisField 3 67)
    (GaloisField.finrank (p := 3) (n := 67) (by decide))

end Table1

end

end Papers.arxiv_2211_05068
