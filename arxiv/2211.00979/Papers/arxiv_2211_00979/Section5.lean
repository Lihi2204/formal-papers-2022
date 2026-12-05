module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Geng, Shoumin Liu, Xumin Wang,
   "Characteristic polynomials and finitely dimensional representations of simple Lie Algebras",
   arXiv:2211.00979, https://arxiv.org/abs/2211.00979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieCharPoly.DynkinRootMultiplicities
public import PaperLib.Algebra.LieCharPoly.Sl2CharPoly
public import Mathlib.Algebra.Lie.Weights.IsSimple
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import Papers.arxiv_2211_00979.Section2
public import TauCeti.Algebra.Lie.Weights.Sl2System
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.RootLength
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Model
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import PaperLib.Algebra.LieCharPoly.BorelSpectral
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.Algebra.Lie.Sl2.Embedding
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Isomorphism
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Section 5: The Adjoint Representation of `sl(2, ℂ)` on Simple Lie Algebras

Formalization of Section 5 (`main.tex`, lines 723–833) of Amin Geng, Shoumin Liu, and Xumin Wang,
*Characteristic polynomials and finitely dimensional representations of simple Lie Algebras*
(`arXiv:2211.00979`), under standard Lean axioms. Concrete Table 1 instantiations live in
`Papers/arxiv_2211_00979/Section5Witnesses.lean`.

## Main declarations

* **Theorem 5.1**: `thm5_1_toLieHom_injective`, `ad_coroot_eigenspace_eq_bot_of_gt_three`,
  `thm5_1_charPoly_ad_of_isSl2Triple`, `thm5_1_charPoly_ad_sl2Triple`, `adCorootMult`,
  `adSl2CharPoly`.
* **Remark 5.2 & Dynkin bridge**: `rem5_2_weylOrbit_charPoly_eq`,
  `rem5_2_exists_simple_charPoly_eq`, `rem5_2_exists_weylGroup_of_same_rootLength`,
  `rem5_2_exists_weylGroup_of_isLongRoot_iff`, `rem5_2_same_rootLength_charPoly_eq`,
  `rem5_2_same_longness_charPoly_eq`, `rem5_2_exists_simple_long_short_charPoly_eq`,
  `IsLongRoot`, `finrank_cartan_eq_classifiedDynkinType_rank`,
  `finrank_eigenspace_coroot_simple_eq_pairingMult`, `finrank_eigenspace_coroot_eq_pairingMult`.
* **Remark 5.3, Theorem 5.4 & Table 1**: `rem5_3_typeC_rootSystem_realization`,
  `thm5_4_typeC_long`, `thm5_4_typeC_short`, `table1_typeA`, `table1_typeB_long`,
  `table1_typeB_short`, `table1_typeD`, `table1_typeG2_long` .. `table1_typeE8`.

## Formalization Notes

1. **Theorem 5.1 / Eq. (5.1)**: `main.tex:737` prints $z_0^{2 k_0}$ instead of $z_0^{k_0}$.
2. **Theorem 5.4 (`Cₙ` long root)**: `main.tex:773,787` prints $k_0 = 2n^2 - 3n + 6$, $k_1 = 2n - 4$
   instead of true $k_0 = 2n^2 - 3n + 2$, $k_1 = 2n - 2$.
3. **Table 1**: `main.tex:805–829` misprints entries for $A_n$, $B_n$, $C_n$ long, $G_2$, $F_4$,
   $E_6$, $E_7$, $E_8$; repaired with true values throughout.
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra LieModule
open scoped BigOperators

/-! ### 1. Eigenspace–root-space decomposition and Theorem 5.1 -/

section Theorem5_1

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

private lemma eigenspace_coroot_eq_biSup_rootSpace (α : H.root) (c : ℂ) :
    (toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace c =
      ⨆ (χ : Weight ℂ H L) (_ : χ (IsKilling.coroot (α : Weight ℂ H L)) = c),
        (rootSpace H (χ : H → ℂ)).toSubmodule := by
  classical
  let h : H := IsKilling.coroot (α : Weight ℂ H L); let T := toEnd ℂ L L h.1
  let V : Weight ℂ H L → Submodule ℂ L := fun χ ↦ (rootSpace H (χ : H → ℂ)).toSubmodule
  have hint := TauCeti.isInternal_rootSpace H; have hind := hint.submodule_iSupIndep
  refine le_antisymm (fun v hv ↦ ?_) (iSup_le fun χ ↦ iSup_le fun hχ v hv ↦ by
    rw [Module.End.mem_eigenspace_iff]; change ⁅h.1, v⁆ = c • v; rw [← hχ]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hv h)
  rw [Module.End.mem_eigenspace_iff] at hv
  obtain ⟨f, hfV, hfv⟩ := (Submodule.mem_iSup_iff_exists_finsupp V v).mp
    (hint.submodule_iSup_eq_top ▸ Submodule.mem_top)
  have hsum_f : ∑ χ ∈ f.support, f χ = v := by simpa [Finsupp.sum] using hfv
  have hTv : T v = ∑ χ ∈ f.support, χ h • f χ := by
    rw [← hsum_f, map_sum]
    exact Finset.sum_congr rfl fun χ _ ↦ IsKilling.lie_eq_smul_of_mem_rootSpace (hfV χ) h
  have hsum_zero : ∑ χ ∈ f.support, (χ h - c) • f χ = 0 := by
    have hsub : T v - c • v = 0 := sub_eq_zero.mpr hv
    rw [hTv, ← hsum_f, Finset.smul_sum, ← Finset.sum_sub_distrib] at hsub
    simpa only [sub_smul] using hsub
  have hcomp_zero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero V).mp hind f.support
    (fun χ ↦ (χ h - c) • f χ) (fun η _ ↦ (V η).smul_mem _ (hfV η)) hsum_zero
  have hv_eq : v = ∑ χ ∈ f.support.filter (fun χ : Weight ℂ H L ↦ χ h = c), f χ := by
    rw [← hsum_f, Finset.sum_filter]; refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    by_cases hχc : χ h = c
    · rw [ite_eq_left hχc]
    · rw [ite_eq_right hχc]
      exact (smul_eq_zero.mp (hcomp_zero χ hχ)).resolve_left (sub_ne_zero.mpr hχc)
  rw [hv_eq]; exact Submodule.sum_mem _ fun χ hχ ↦ Submodule.mem_iSup_of_mem χ
    (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hχ).2 (hfV χ))

private lemma weight_apply_coroot_of_mem_root (β α : H.root) :
    (β : Weight ℂ H L) (IsKilling.coroot (α : Weight ℂ H L)) =
      (((IsKilling.rootSystem H).pairingIn ℤ β α : ℤ) : ℂ) := by
  rw [← IsKilling.rootSystem_pairing_apply H α β,
    ← (IsKilling.rootSystem H).algebraMap_pairingIn ℤ β α]
  simp

private lemma finrank_eigenspace_coroot_int (α : H.root) (z : ℤ) :
    Module.finrank ℂ
        ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (z : ℂ)) =
      (if z = 0 then Module.finrank ℂ H else 0) +
        (Finset.univ.filter fun β : H.root ↦
          (IsKilling.rootSystem H).pairingIn ℤ β α = z).card := by
  classical
  let h : H := IsKilling.coroot (α : Weight ℂ H L)
  let P : Weight ℂ H L → Prop := fun χ ↦ χ h = (z : ℂ); let S := Finset.univ.filter P
  have heig : (toEnd ℂ L L h.1).eigenspace (z : ℂ) =
      ⨆ χ : S, (rootSpace H (χ.1 : H → ℂ)).toSubmodule := by
    rw [eigenspace_coroot_eq_biSup_rootSpace α (z : ℂ)]
    exact le_antisymm (iSup_le fun χ ↦ iSup_le fun hχ ↦ le_iSup
      (fun η : S ↦ (rootSpace H (η.1 : H → ℂ)).toSubmodule)
      ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩⟩)
      (iSup_le fun χ ↦ le_iSup_of_le χ.1 (le_iSup (fun _ ↦ _) (Finset.mem_filter.mp χ.2).2))
  have hind : iSupIndep fun χ : S ↦ (rootSpace H (χ.1 : H → ℂ)).toSubmodule :=
    (TauCeti.isInternal_rootSpace H).submodule_iSupIndep.comp Subtype.coe_injective
  have hsum_w : Module.finrank ℂ ((toEnd ℂ L L h.1).eigenspace (z : ℂ)) =
      ∑ χ ∈ S, Module.finrank ℂ (rootSpace H (χ : H → ℂ)) := by
    rw [heig, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind]
    simp only [LieSubmodule.finrank_toSubmodule]
    exact Finset.sum_coe_sort S fun χ ↦ Module.finrank ℂ (rootSpace H (χ : H → ℂ))
  let R : Finset (Weight ℂ H L) := H.root
  rw [hsum_w, ← Finset.sum_filter_add_sum_filter_not S (· ∈ R), add_comm]
  have hf1 : S.filter (· ∉ R) = (Finset.univ \ R).filter P := by ext χ; simp [S, and_comm]
  have hf2 : S.filter (· ∈ R) = R.filter P := by ext χ; simp [S, and_comm]
  have hsdiff : ∑ χ ∈ Finset.univ \ R, Module.finrank ℂ (rootSpace H (χ : H → ℂ)) =
      Module.finrank ℂ H := by
    have hmem : ∀ χ : Weight ℂ H L, χ ∈ Finset.univ \ R ↔ (χ : H → ℂ) = 0 := fun χ ↦ by simp [R]
    by_cases h0 : rootSpace H (0 : H → ℂ) = ⊥
    · have hH : Module.finrank ℂ H = 0 := by
        rw [← TauCeti.finrank_rootSpace_zero_eq_finrank_cartan H,
          ← LieSubmodule.finrank_toSubmodule, h0, LieSubmodule.bot_toSubmodule]; simp
      rw [Finset.eq_empty_of_forall_notMem (s := Finset.univ \ R) fun χ hχ ↦
        Weight.genWeightSpace_ne_bot L χ ((hmem χ).mp hχ ▸ h0), Finset.sum_empty, hH]
    · rw [(show Finset.univ \ R = {⟨0, h0⟩} by
        ext χ; rw [hmem χ, Finset.mem_singleton, ← Weight.ext_iff']; simp), Finset.sum_singleton]
      exact TauCeti.finrank_rootSpace_zero_eq_finrank_cartan H
  have hcompl : ∑ χ ∈ (Finset.univ \ R).filter P, Module.finrank ℂ (rootSpace H (χ : H → ℂ)) =
      if z = 0 then Module.finrank ℂ H else 0 := by
    have hzero_of : ∀ χ ∈ Finset.univ \ R, χ h = 0 := fun χ hχ ↦
      congrFun ((by simpa [R, LieSubalgebra.root] using hχ : χ.IsZero).eq) h
    by_cases hz : z = 0
    · subst hz; rw [ite_eq_left rfl, Finset.filter_true_of_mem fun χ hχ ↦ by
        dsimp only [P]; rw [Int.cast_zero]; exact hzero_of χ hχ, hsdiff]
    · rw [ite_eq_right hz, Finset.filter_eq_empty_iff.mpr fun χ hχ hp ↦ hz
        (Int.cast_eq_zero.mp (hp.symm.trans (hzero_of χ hχ))), Finset.sum_empty]
  have hroot : ∑ χ ∈ R.filter P, Module.finrank ℂ (rootSpace H (χ : H → ℂ)) =
      (Finset.univ.filter fun β : H.root ↦
        (IsKilling.rootSystem H).pairingIn ℤ β α = z).card := by
    rw [Finset.sum_congr rfl fun χ hχ ↦ IsKilling.finrank_rootSpace_eq_one χ
      (by simpa [R, LieSubalgebra.root] using (Finset.mem_filter.mp hχ).1),
      Finset.sum_const, smul_eq_mul, mul_one]
    refine Finset.card_bij (fun χ hχ ↦ ⟨χ, (Finset.mem_filter.mp hχ).1⟩) ?_
      (fun _ _ _ _ h12 ↦ congrArg Subtype.val h12) fun β hβ ↦
      ⟨β.1, Finset.mem_filter.mpr ⟨β.2, by
        change β.1 h = _; rw [weight_apply_coroot_of_mem_root β α,
          (Finset.mem_filter.mp hβ).2]⟩, Subtype.eta β β.2⟩
    intro χ hχ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hw := weight_apply_coroot_of_mem_root ⟨χ, (Finset.mem_filter.mp hχ).1⟩ α
    rw [show χ h = (z : ℂ) from (Finset.mem_filter.mp hχ).2] at hw
    exact Int.cast_injective hw.symm
  rw [hf1, hf2, hcompl, hroot]

/-- **Vanishing of higher coroot eigenspaces**: on a finite-dimensional complex simple Lie algebra,
for every root `α : H.root` and every `m > 3`, the `m`-eigenspace of `ad h_α` vanishes. -/
theorem ad_coroot_eigenspace_eq_bot_of_gt_three (α : H.root) {m : ℕ} (hm : 3 < m) :
    (toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (m : ℂ) = ⊥ := by
  have hfin : Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (m : ℂ)) = 0 := by
    rw [← Int.cast_natCast m, finrank_eigenspace_coroot_int α (m : ℤ),
      ite_eq_right (by omega : (m : ℤ) ≠ 0), zero_add, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro β _ hβ
    have habs := RootPairing.abs_pairingIn_le_three (IsKilling.rootSystem H) β α
    rw [hβ] at habs; have hle : (m : ℤ) ≤ 3 := (abs_le.mp habs).2; omega
  exact Submodule.finrank_eq_zero.mp hfin

private lemma isHomogeneous_sl2_prod (k : ℕ → ℕ) :
    (MvPolynomial.X none ^ k 0 *
        ∏ i ∈ Finset.Icc (1 : ℕ) 3, MvPolynomial.sl2QuadPoly ((i : ℂ) ^ 2) ^ k i).IsHomogeneous
      (k 0 + 2 * (k 1 + k 2 + k 3)) := by
  have hP : (∏ i ∈ Finset.Icc (1 : ℕ) 3,
      MvPolynomial.sl2QuadPoly ((i : ℂ) ^ 2) ^ k i).IsHomogeneous
      (∑ i ∈ Finset.Icc (1 : ℕ) 3, 2 * k i) := MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ by
    simpa only [smul_eq_mul] using (MvPolynomial.isHomogeneous_sl2QuadPoly ((i : ℂ) ^ 2)).pow _
  have hdeg : k 0 + ∑ i ∈ Finset.Icc (1 : ℕ) 3, 2 * k i = k 0 + 2 * (k 1 + k 2 + k 3) := by
    rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton]; ring
  rw [← hdeg]; exact (MvPolynomial.isHomogeneous_X_pow none (k 0)).mul hP

/-- **Theorem 5.1 (Lie algebra embedding injectivity)**: the homomorphism
`ht.toLieHom ℂ : sl(2, ℂ) →ₗ⁅ℂ⁆ L` attached to an `sl₂`-triple `(h_α, e, f)` for a root
`α : H.root` is injective. -/
theorem thm5_1_toLieHom_injective (α : H.root) {e f : L}
    (ht : IsSl2Triple (IsKilling.coroot (α : Weight ℂ H L)).1 e f) :
    Function.Injective (ht.toLieHom ℂ) :=
  ht.toLieHom_injective ℂ

/-- **Theorem 5.1 (repaired, single-root `sl₂`-triple)**: for a finite-dimensional complex simple
Lie algebra `L`, a Cartan subalgebra `H`, a root `α : H.root`, and an `sl₂`-triple `(h_α, e, f)`,
let `φ` be the `sl(2, ℂ)`-embedding sending `(h₀, e₀, f₀)` to `(h_α, e, f)`. Then `f_{ad ∘ φ}`
equals `z₀^{k₀} ∏_{i=1}^3 (z₀² - i²(z₁² + z₂ z₃))^{kᵢ}` and
`finrank ℂ L = k₀ + 2 * (k₁ + k₂ + k₃)`. -/
theorem thm5_1_charPoly_ad_of_isSl2Triple (α : H.root) {e f : L}
    (ht : IsSl2Triple (IsKilling.coroot (α : Weight ℂ H L)).1 e f) :
    let φ := ht.toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ k 0 *
         ∏ i ∈ Finset.Icc (1 : ℕ) 3, MvPolynomial.sl2QuadPoly ((i : ℂ) ^ 2) ^ k i) ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ k 0 *
         ∏ i ∈ Finset.Icc (1 : ℕ) 3,
           (MvPolynomial.X none ^ 2 - MvPolynomial.C ((i : ℂ) ^ 2) *
             (MvPolynomial.X (some 0) ^ 2 +
               MvPolynomial.X (some 1) * MvPolynomial.X (some 2))) ^ k i) ∧
    Module.finrank ℂ L = k 0 + 2 * (k 1 + k 2 + k 3) := by
  intro φ k; let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
  have hcp : def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
      MvPolynomial.X none ^ k 0 *
        ∏ i ∈ Finset.Icc (1 : ℕ) 3, MvPolynomial.sl2QuadPoly ((i : ℂ) ^ 2) ^ k i := by
    rw [def2_1_charPoly_def, show k 0 = Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace 0) by
      dsimp only [k]; rw [Nat.cast_zero]]
    exact LieModule.charPoly_compLieHom_isSl2Triple_eq_of_bound (K := ℂ) (L := L) (V := L)
      ht 3 fun _ hm ↦ ad_coroot_eigenspace_eq_bot_of_gt_three α hm
  have hdeg_lhs := MvPolynomial.IsHomogeneous.totalDegree
    (def2_1_isHomogeneous_charPoly (SpecialLinear.sl (Fin 2) ℂ) L
      (SpecialLinear.sl2StandardBasis ℂ))
    (def2_1_charPoly_ne_zero (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ))
  have hdeg_rhs := MvPolynomial.IsHomogeneous.totalDegree (isHomogeneous_sl2_prod k)
    (by rw [← hcp]; exact def2_1_charPoly_ne_zero _ _ _)
  refine ⟨hcp, ?_, by rw [← hdeg_lhs, ← hdeg_rhs]; exact congrArg MvPolynomial.totalDegree hcp⟩
  dsimp only; rw [hcp]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [MvPolynomial.sl2QuadPoly_def]

/-- **Theorem 5.1 (`sl₂`-system specialization)**: specialization of
`thm5_1_charPoly_ad_of_isSl2Triple` to `(h_α, x α, x (-α))` from an `sl₂`-system `x`. -/
theorem thm5_1_charPoly_ad_sl2Triple {x : Weight ℂ H L → L} (hx : TauCeti.IsSl2System x)
    (α : H.root) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ k 0 *
         ∏ i ∈ Finset.Icc (1 : ℕ) 3, MvPolynomial.sl2QuadPoly ((i : ℂ) ^ 2) ^ k i) ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ k 0 *
         ∏ i ∈ Finset.Icc (1 : ℕ) 3,
           (MvPolynomial.X none ^ 2 - MvPolynomial.C ((i : ℂ) ^ 2) *
             (MvPolynomial.X (some 0) ^ 2 +
               MvPolynomial.X (some 1) * MvPolynomial.X (some 2))) ^ k i) ∧
    Module.finrank ℂ L = k 0 + 2 * (k 1 + k 2 + k 3) :=
  thm5_1_charPoly_ad_of_isSl2Triple α (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α))

/-- Multiplicity `k_i` of the eigenvalue `i` of `ad h_α` on `L`. -/
noncomputable def adCorootMult (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (α : H.root)
    (i : ℕ) : ℕ :=
  Module.finrank ℂ
    ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))

theorem adCorootMult_def (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    adCorootMult (L := L) H = fun (α : H.root) (i : ℕ) ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ)) := by rfl

@[simp]
theorem adCorootMult_apply (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (α : H.root)
    (i : ℕ) :
    adCorootMult H α i = Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ)) := by rfl

/-- The `sl(2, ℂ)`-restricted adjoint characteristic polynomial `f_{ad ∘ φ}` for a root `α` of
an `sl₂`-system `x`. -/
noncomputable def adSl2CharPoly (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x)
    (α : H.root) : MvPolynomial (Option (Fin 3)) ℂ :=
  let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
  let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
  def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ)

theorem adSl2CharPoly_def :
    adSl2CharPoly (L := L) (H := H) = fun (x : Weight ℂ H L → L)
      (hx : TauCeti.IsSl2System x) (α : H.root) ↦
      let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
      let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
      def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) := by rfl

@[simp]
theorem adSl2CharPoly_apply (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root) :
    adSl2CharPoly x hx α =
      let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
      let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
      def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) := by rfl

end Theorem5_1

/-! ### 2. Remark 5.2: Weyl-group invariance and reduction to simple roots -/

section Remark5_2

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

private lemma card_pairingIn_aut_smul (w : (IsKilling.rootSystem H).Aut) (α : H.root) (m : ℤ) :
    (Finset.univ.filter fun γ : H.root ↦
        (IsKilling.rootSystem H).pairingIn ℤ γ (w.indexEquiv α) = m).card =
      (Finset.univ.filter fun γ : H.root ↦
        (IsKilling.rootSystem H).pairingIn ℤ γ α = m).card := by
  refine Finset.card_bij (fun γ _ ↦ w.indexEquiv.symm γ) (fun γ hγ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    have h := w.toHom.pairingIn_indexEquiv ℤ (w.indexEquiv.symm γ) α
    rw [Equiv.apply_symm_apply] at h; exact h.symm.trans hγ)
    (fun _ _ _ _ h ↦ w.indexEquiv.symm.injective h) fun γ hγ ↦ ⟨w.indexEquiv γ, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      exact (w.toHom.pairingIn_indexEquiv ℤ γ α).trans hγ, w.indexEquiv.symm_apply_apply γ⟩

private lemma finrank_eigenspace_coroot_weylGroupToPerm
    (a : (IsKilling.rootSystem H).weylGroup) (α : H.root) (m : ℕ) :
    Module.finrank ℂ ((toEnd ℂ L L (IsKilling.coroot
      (((IsKilling.rootSystem H).weylGroupToPerm a α : H.root) : Weight ℂ H L)).1).eigenspace
        (m : ℂ)) =
      Module.finrank ℂ
        ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (m : ℂ)) := by
  have hperm : (IsKilling.rootSystem H).weylGroupToPerm a α = a.1.indexEquiv α := rfl
  rw [hperm, ← Int.cast_natCast m, finrank_eigenspace_coroot_int,
    finrank_eigenspace_coroot_int, card_pairingIn_aut_smul]

/-- **Remark 5.2 (Weyl-orbit invariance)**: Weyl-conjugate roots `α` and `w • α` have identical
coroot eigenspace multiplicities `k_m` and identical `sl₂`-restricted adjoint characteristic
polynomials; moreover `w` lifts to an inner automorphism preserving `def2_1_charPoly L L B`. -/
theorem rem5_2_weylOrbit_charPoly_eq {x₁ x₂ : Weight ℂ H L → L}
    (hx₁ : TauCeti.IsSl2System x₁) (hx₂ : TauCeti.IsSl2System x₂)
    (a : (IsKilling.rootSystem H).weylGroup) (α : H.root) :
    let β := (IsKilling.rootSystem H).weylGroupToPerm a α
    let φ₁ := (hx₁.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let φ₂ := (hx₂.isSl2Triple β (LieSubalgebra.isNonZero_coe_root β)).toLieHom ℂ
    (∀ m : ℕ,
      Module.finrank ℂ
          ((toEnd ℂ L L (IsKilling.coroot (β : Weight ℂ H L)).1).eigenspace (m : ℂ)) =
        Module.finrank ℂ
          ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (m : ℂ))) ∧
    ((let _ := LieRingModule.compLieHom L φ₂; let _ := LieModule.compLieHom L φ₂
      def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ)) =
     (let _ := LieRingModule.compLieHom L φ₁; let _ := LieModule.compLieHom L φ₁
      def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ))) ∧
    (∃ u : LieModule.InnerAutGroup ℂ L L,
      ∃ hu : H.map (u.adAct : L →ₗ⁅ℂ⁆ L) = H,
        TauCeti.weightPerm u.adAct hu (α : Weight ℂ H L) = (β : Weight ℂ H L) ∧
        ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ L),
          def2_1_charPoly L L (B.map u.adAct.toLinearEquiv) = def2_1_charPoly L L B) := by
  intro β φ₁ φ₂
  have hfin (m : ℕ) := finrank_eigenspace_coroot_weylGroupToPerm (L := L) (H := H) a α m
  have h1 := (thm5_1_charPoly_ad_sl2Triple hx₁ α).1
  have h2 := (thm5_1_charPoly_ad_sl2Triple hx₂ β).1; dsimp only at h1 h2
  obtain ⟨u, hu, _, hroot, hinv⟩ := cor2_5_weylGroup_invariance (V := L) (H := H) a
  refine ⟨hfin, ?_, ⟨u, hu, hroot α, fun {ι} _ B ↦ hinv B⟩⟩
  rw [h2, h1, hfin 0]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hfin i]

/-- **Remark 5.2 (reduction to a simple root)**: for any base `b` of `IsKilling.rootSystem H` and
any root `α : H.root`, there exists `i ∈ b.support` with the same coroot eigenspace multiplicities
and the same `sl₂`-restricted adjoint characteristic polynomial as `α`. -/
theorem rem5_2_exists_simple_charPoly_eq (b : (IsKilling.rootSystem H).Base)
    {x : Weight ℂ H L → L} (hx : TauCeti.IsSl2System x) (α : H.root) :
    ∃ i : b.support, ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w i.1 = α ∧
      (∀ m : ℕ,
        Module.finrank ℂ
            ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (m : ℂ)) =
          Module.finrank ℂ
            ((toEnd ℂ L L (IsKilling.coroot (i.1 : Weight ℂ H L)).1).eigenspace (m : ℂ))) ∧
      (let φi := (hx.isSl2Triple i.1 (LieSubalgebra.isNonZero_coe_root i.1)).toLieHom ℂ
       let φα := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
       (let _ := LieRingModule.compLieHom L φα; let _ := LieModule.compLieHom L φα
        def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ)) =
       (let _ := LieRingModule.compLieHom L φi; let _ := LieModule.compLieHom L φi
        def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ))) := by
  obtain ⟨i₀, hi₀, w, hw⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq b α
  obtain ⟨hfin, hcp, _⟩ := rem5_2_weylOrbit_charPoly_eq.{_, 0} hx hx w i₀
  subst hw; exact ⟨⟨i₀, hi₀⟩, w, rfl, hfin, hcp⟩

end Remark5_2

/-! ### 3. General bridge to `TauCeti.DynkinType.pairingMult` and root length -/

section DynkinBridge

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

/-- A root `α : H.root` is **long** when its squared length under the canonical root-positive form
`(IsKilling.rootSystem H).posRootForm ℤ` is maximal among all roots. -/
def IsLongRoot (α : H.root) : Prop :=
  ∀ β : H.root,
    ((IsKilling.rootSystem H).posRootForm ℤ).rootLength β ≤
      ((IsKilling.rootSystem H).posRootForm ℤ).rootLength α

theorem isLongRoot_def :
    IsLongRoot (H := H) = fun α ↦ ∀ β : H.root,
      ((IsKilling.rootSystem H).posRootForm ℤ).rootLength β ≤
        ((IsKilling.rootSystem H).posRootForm ℤ).rootLength α := by rfl

/-- The dimension of a Cartan subalgebra `H` equals the rank of its classified Dynkin type. -/
theorem finrank_cartan_eq_classifiedDynkinType_rank (b : (IsKilling.rootSystem H).Base) :
    Module.finrank ℂ H = (TauCeti.classifiedDynkinType b).rank := by
  rw [Module.finrank_eq_card_basis b.toCoweightBasis, Fintype.card_coe,
    TauCeti.rank_classifiedDynkinType]

private lemma rootLength_mul_eq (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (k₁ k₂ : b.support) :
    ((IsKilling.rootSystem H).posRootForm ℤ).rootLength k₁.1 * t.rootLength (e k₂) =
      ((IsKilling.rootSystem H).posRootForm ℤ).rootLength k₂.1 * t.rootLength (e k₁) := by
  let B := (IsKilling.rootSystem H).posRootForm ℤ
  refine b.induction_on_cartanMatrix
    (fun k ↦ B.rootLength k₁.1 * t.rootLength (e k) = B.rootLength k.1 * t.rootLength (e k₁))
    (i := k₁) (j := k₂) rfl fun u v hu huv ↦ ?_
  have huv_ne : t.cartanMatrix (e v) (e u) ≠ 0 := by rwa [← he v u]
  have hvu_ne : b.cartanMatrix u v ≠ 0 := by
    rw [he u v]; exact mt (t.cartanMatrix_apply_eq_zero_iff_symm (e u) (e v)).mp huv_ne
  have hswapB : b.cartanMatrix v u * B.rootLength u.1 = b.cartanMatrix u v * B.rootLength v.1 := by
    simpa only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def] using
      B.pairingIn_mul_eq_pairingIn_mul_swap (i := u.1) (j := v.1)
  have hswapt := t.cartanMatrix_mul_rootLength (e v) (e u); rw [← he v u, ← he u v] at hswapt
  refine mul_left_cancel₀ hvu_ne ?_
  calc b.cartanMatrix u v * (B.rootLength k₁.1 * t.rootLength (e v))
      = B.rootLength k₁.1 * (b.cartanMatrix v u * t.rootLength (e u)) := by
          rw [mul_left_comm (b.cartanMatrix u v), ← hswapt]
    _ = b.cartanMatrix v u * (B.rootLength k₁.1 * t.rootLength (e u)) := by ring
    _ = b.cartanMatrix u v * (B.rootLength v.1 * t.rootLength (e k₁)) := by
          rw [hu, ← mul_assoc, hswapB]; ring

private lemma rootLength_le_iff_dynkinRootLength_le_all (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (k₁ k₂ : b.support) :
    ((IsKilling.rootSystem H).posRootForm ℤ).rootLength k₁.1 ≤
        ((IsKilling.rootSystem H).posRootForm ℤ).rootLength k₂.1 ↔
      t.rootLength (e k₁) ≤ t.rootLength (e k₂) := by
  let B := (IsKilling.rootSystem H).posRootForm ℤ
  have hBpos := B.rootLength_pos k₁.1; have htpos := t.rootLength_pos (e k₁)
  have hrel := rootLength_mul_eq b e he k₁ k₂
  constructor <;> intro h
  · exact (mul_le_mul_iff_right₀ hBpos).mp (hrel ▸ mul_le_mul_of_nonneg_right h htpos.le)
  · exact (mul_le_mul_iff_left₀ htpos).mp (hrel.symm ▸ mul_le_mul_of_nonneg_left h hBpos.le)

private lemma isLongRoot_mem_support_iff (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (ht : t.Valid) (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (i : b.support) :
    IsLongRoot (H := H) i.1 ↔ t.IsLongSimpleRoot (e i) := by
  let B := (IsKilling.rootSystem H).posRootForm ℤ
  rw [isLongRoot_def, t.isLongSimpleRoot_iff_of_valid ht (e i)]
  constructor
  · intro hlong j
    rw [← e.apply_symm_apply j, ← rootLength_le_iff_dynkinRootLength_le_all b e he (e.symm j) i]
    exact hlong (e.symm j).1
  · intro hlong β
    obtain ⟨k, hk, hlen⟩ := B.exists_mem_support_rootLength_eq b β
    change B.rootLength β ≤ B.rootLength i.1; rw [hlen]
    exact (rootLength_le_iff_dynkinRootLength_le_all b e he ⟨k, hk⟩ i).mpr (hlong (e ⟨k, hk⟩))

private lemma card_pairingIn_eq_pairingMult_of_equiv (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (ht : t.Valid) (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (i : b.support) (m : ℤ) :
    (Finset.univ.filter fun β : H.root ↦
        (IsKilling.rootSystem H).pairingIn ℤ β i.1 = m).card =
      t.pairingMult ht (t.simpleIndex ht (e i)) m := by
  let b_C := t.baseChangeBase ht ℂ
  let eBase : b.support ≃ b_C.support :=
    (e.trans (t.simpleSupportEquiv ht)).trans (t.supportBaseChangeEquiv ht ℂ).symm
  have heBase : ∀ u v : b.support, b_C.cartanMatrix (eBase u) (eBase v) = b.cartanMatrix u v := by
    intro u v
    rw [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
    change (t.rootSystemBaseChange ht ℂ).pairingIn ℤ
        ((t.supportBaseChangeEquiv ht ℂ).symm (t.simpleSupportEquiv ht (e u)) : Fin t.numRoots)
        ((t.supportBaseChangeEquiv ht ℂ).symm (t.simpleSupportEquiv ht (e v)) : Fin t.numRoots) =
      b.cartanMatrix u v
    simp_rw [TauCeti.pairingIn_rootPairingBaseChange, t.coe_supportBaseChangeEquiv_symm,
      t.coe_simpleSupportEquiv, t.pairingIn_rationalRootSystem, t.pairingIn_simpleIndex, he]
  let eqv := b.equivOfCartanMatrixEq b_C eBase heBase
  have hi_idx : eqv.indexEquiv i.1 = t.simpleIndex ht (e i) := by
    rw [TauCeti.equivOfCartanMatrixEq_indexEquiv_apply]; dsimp only [eBase, Equiv.trans_apply]
    rw [t.coe_supportBaseChangeEquiv_symm, t.coe_simpleSupportEquiv]
  rw [t.pairingMult_def]
  refine Finset.card_bij (fun β _ ↦ eqv.indexEquiv β) (fun β hβ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    rw [← hi_idx, ← TauCeti.pairingIn_rootPairingBaseChange ℂ (t.rationalRootSystem ht)
      (t.toLinearMap_rationalRootSystem ht) (eqv.indexEquiv β) (eqv.indexEquiv i.1)]
    exact (eqv.toHom.pairingIn_indexEquiv ℤ β i.1).trans hβ)
    (fun _ _ _ _ h ↦ eqv.indexEquiv.injective h) fun γ hγ ↦ ⟨eqv.indexEquiv.symm γ, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      have hp := eqv.toHom.pairingIn_indexEquiv ℤ (eqv.indexEquiv.symm γ) i.1
      rw [Equiv.apply_symm_apply, hi_idx, TauCeti.pairingIn_rootPairingBaseChange ℂ
        (t.rationalRootSystem ht) (t.toLinearMap_rationalRootSystem ht)] at hp
      exact hp.symm.trans hγ, eqv.indexEquiv.apply_symm_apply γ⟩

/-- **Simple-root pairing multiplicity bridge**: given `e : b.support ≃ Fin t.rank`, the coroot
eigenspace dimensions of `i : b.support` equal
`t.rank + t.pairingMult ht (t.simpleIndex ht (e i)) 0` and
`t.pairingMult ht (t.simpleIndex ht (e i)) m` (`0 < m`), and
`IsLongRoot i.1 ↔ t.IsLongSimpleRoot (e i)`. -/
theorem finrank_eigenspace_coroot_simple_eq_pairingMult (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (ht : t.Valid) (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (i : b.support) :
    (IsLongRoot (H := H) i.1 ↔ t.IsLongSimpleRoot (e i)) ∧
    Module.finrank ℂ
        ((toEnd ℂ L L (IsKilling.coroot (i.1 : Weight ℂ H L)).1).eigenspace 0) =
      t.rank + t.pairingMult ht (t.simpleIndex ht (e i)) 0 ∧
    (∀ m : ℕ, 0 < m →
      Module.finrank ℂ
          ((toEnd ℂ L L (IsKilling.coroot (i.1 : Weight ℂ H L)).1).eigenspace (m : ℂ)) =
        t.pairingMult ht (t.simpleIndex ht (e i)) m) := by
  have hrank : Module.finrank ℂ H = t.rank := by
    rw [Module.finrank_eq_card_basis b.toCoweightBasis, Fintype.card_congr e, Fintype.card_fin]
  refine ⟨isLongRoot_mem_support_iff b ht e he i, ?_, fun m hm ↦ ?_⟩
  · rw [← Int.cast_zero, finrank_eigenspace_coroot_int i.1 0, ite_eq_left rfl, hrank,
      card_pairingIn_eq_pairingMult_of_equiv b ht e he i 0]
  · rw [← Int.cast_natCast m, finrank_eigenspace_coroot_int i.1 (m : ℤ),
      ite_eq_right (by omega : (m : ℤ) ≠ 0), zero_add,
      card_pairingIn_eq_pairingMult_of_equiv b ht e he i m]

/-- **General pairing multiplicity bridge**: for every `α : H.root` and base `b` of type `t`,
there exists `j : Fin t.rank` having the same long/short status as `α` and matching all coroot
eigenspace multiplicities. -/
theorem finrank_eigenspace_coroot_eq_pairingMult (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (ht : TauCeti.classifiedDynkinType b = t) (α : H.root) :
    ∃ j : Fin t.rank,
      let htv : t.Valid := ht ▸ TauCeti.valid_classifiedDynkinType b
      (IsLongRoot (H := H) α ↔ t.IsLongSimpleRoot j) ∧
      Module.finrank ℂ
          ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace 0) =
        t.rank + t.pairingMult htv (t.simpleIndex htv j) 0 ∧
      (∀ m : ℕ, 0 < m →
        Module.finrank ℂ
            ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (m : ℂ)) =
          t.pairingMult htv (t.simpleIndex htv j) m) := by
  have htv : t.Valid := ht ▸ TauCeti.valid_classifiedDynkinType b
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp
    (ht ▸ TauCeti.hasCartanType_classifiedDynkinType b)
  obtain ⟨i₀, hi₀, w, hw⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq b α
  have hlong_eq : IsLongRoot (H := H) α ↔ IsLongRoot (H := H) i₀ := by
    have hlen := hw ▸ ((IsKilling.rootSystem H).posRootForm ℤ).rootLength_weylGroupToPerm w i₀
    simp only [isLongRoot_def]; constructor <;> intro h β <;> [rw [← hlen]; rw [hlen]] <;> exact h β
  obtain ⟨hlong_i, h0_i, hm_i⟩ :=
    finrank_eigenspace_coroot_simple_eq_pairingMult b htv e he ⟨i₀, hi₀⟩
  refine ⟨e ⟨i₀, hi₀⟩, hlong_eq.trans hlong_i, ?_, fun m hm ↦ ?_⟩
  · have hp0 := finrank_eigenspace_coroot_weylGroupToPerm w i₀ 0
    rw [hw, Nat.cast_zero] at hp0; exact hp0.trans h0_i
  · have hpm := finrank_eigenspace_coroot_weylGroupToPerm w i₀ m
    rw [hw] at hpm; exact hpm.trans (hm_i m hm)

private lemma weylGroup_conj_of_cartanMatrix_eq_neg_one
    (b : (IsKilling.rootSystem H).Base) (u v : b.support)
    (huv : b.cartanMatrix u v = -1) (hvu : b.cartanMatrix v u = -1) :
    ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w u.1 = v.1 := by
  let P := IsKilling.rootSystem H
  refine ⟨RootPairing.weylGroup.ofIdx P u.1 * RootPairing.weylGroup.ofIdx P v.1, ?_⟩
  rw [RootPairing.weylGroupToPerm_ofIdx_mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply]
  apply P.root.injective
  have hpuv : P.pairingIn ℤ u.1 v.1 = -1 := by
    simpa only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def] using huv
  have hpvu : P.pairingIn ℤ v.1 u.1 = -1 := by
    simpa only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def] using hvu
  rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_apply_root' ℤ, hpuv,
    neg_one_smul, sub_neg_eq_add, map_add, P.reflection_apply_self,
    P.reflection_apply_root' ℤ, hpvu, neg_one_smul, sub_neg_eq_add]; abel

private lemma weylGroup_conj_of_dynkin_edge (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    {u v : Fin t.rank} (huv : t.cartanMatrix u v = -1) (hvu : t.cartanMatrix v u = -1) :
    ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w (e.symm u).1 = (e.symm v).1 :=
  weylGroup_conj_of_cartanMatrix_eq_neg_one b (e.symm u) (e.symm v)
    (by simpa [he] using huv) (by simpa [he] using hvu)

private lemma weylGroup_conj_inv {α β : H.root}
    (h : ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w α = β) :
    ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w β = α :=
  let ⟨w, hw⟩ := h
  ⟨w⁻¹, by rw [← hw, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩

private lemma weylGroup_conj_of_common {α₀ α β : H.root}
    (h1 : ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w α₀ = α)
    (h2 : ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w α₀ = β) :
    ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w α = β :=
  by obtain ⟨w₁, hw₁⟩ := h1; obtain ⟨w₂, hw₂⟩ := h2
     have h11 : (IsKilling.rootSystem H).weylGroupToPerm w₁⁻¹ α = α₀ := by
       rw [← hw₁, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
     exact ⟨w₂ * w₁⁻¹, by rw [map_mul, Equiv.Perm.mul_apply, h11, hw₂]⟩

private lemma exists_weylGroup_chain_pair (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (a₀ m : ℕ) (_ha₀ : a₀ < m) (_hm : m ≤ t.rank)
    (hedge : ∀ k : ℕ, a₀ ≤ k → (hk : k + 1 < m) →
      t.cartanMatrix ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = -1 ∧
      t.cartanMatrix ⟨k + 1, by omega⟩ ⟨k, by omega⟩ = -1)
    (j₁ j₂ : Fin t.rank) (h1a : a₀ ≤ j₁) (h1b : (j₁ : ℕ) < m)
    (h2a : a₀ ≤ j₂) (h2b : (j₂ : ℕ) < m) :
    ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w (e.symm j₁).1 = (e.symm j₂).1 := by
  have hc (k : ℕ) (hak : a₀ ≤ k) (hk : k < m) : ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w (e.symm ⟨a₀, by omega⟩).1 =
        (e.symm ⟨k, by omega⟩).1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hak
    induction d with
    | zero => exact ⟨1, by simp⟩
    | succ d ih =>
      obtain ⟨w₁, hw₁⟩ := ih (by omega) (by omega)
      obtain ⟨h12, h21⟩ := hedge (a₀ + d) (by omega) hk
      obtain ⟨w₂, hw₂⟩ := weylGroup_conj_of_dynkin_edge b e he h12 h21
      rw [show (⟨a₀ + d + 1, by omega⟩ : Fin t.rank) = ⟨a₀ + (d + 1), by omega⟩ from
        Fin.ext (Nat.add_assoc _ _ _)] at hw₂
      exact ⟨w₂ * w₁, by rw [map_mul, Equiv.Perm.mul_apply, hw₁, hw₂]⟩
  exact weylGroup_conj_of_common (hc j₁.1 h1a h1b) (hc j₂.1 h2a h2b)

private lemma exists_weylGroup_E (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} {n : ℕ} (hn : 4 ≤ n) (hr : t.rank = n)
    (hcart : ∀ i j : Fin t.rank,
      t.cartanMatrix i j = CartanMatrix.E n (finCongr hr i) (finCongr hr j))
    (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (j₁ j₂ : Fin t.rank) :
    ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w (e.symm j₁).1 = (e.symm j₂).1 := by
  have hrank : 4 ≤ t.rank := hr ▸ hn
  have hfc (k : Fin t.rank) : ((finCongr hr k : Fin n) : ℕ) = k := rfl
  have hE (u v : Fin t.rank) (h : ((u : ℕ) = 0 ∧ (v : ℕ) = 2) ∨ ((u : ℕ) = 3 ∧ (v : ℕ) = 1) ∨
      (2 ≤ (u : ℕ) ∧ (u : ℕ) + 1 = v)) : t.cartanMatrix u v = -1 ∧ t.cartanMatrix v u = -1 := by
    simp only [hcart, CartanMatrix.E, Matrix.of_apply, Fin.ext_iff, hfc]; split_ifs <;> omega
  have h2 (u v : Fin t.rank) (h1 : 2 ≤ (u : ℕ)) (h2' : (u : ℕ) < t.rank)
      (h3 : 2 ≤ (v : ℕ)) (h4 : (v : ℕ) < t.rank) :=
    exists_weylGroup_chain_pair b e he 2 t.rank (by omega) le_rfl
      (fun k hk1 _ ↦ hE _ _ (Or.inr (Or.inr ⟨hk1, rfl⟩))) u v h1 h2' h3 h4
  have h02 := hE ⟨0, by omega⟩ ⟨2, by omega⟩ (Or.inl ⟨rfl, rfl⟩)
  have h31 := hE ⟨3, by omega⟩ ⟨1, by omega⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hall (j : Fin t.rank) : ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w (e.symm ⟨2, by omega⟩).1 = (e.symm j).1 := by
    by_cases h0 : (j : ℕ) = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext h0]
      exact weylGroup_conj_inv (weylGroup_conj_of_dynkin_edge b e he h02.1 h02.2)
    · by_cases h1 : (j : ℕ) = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext h1]
        obtain ⟨w₁, hw₁⟩ := h2 ⟨2, by omega⟩ ⟨3, by omega⟩ le_rfl (by omega) (Nat.le_succ 2)
          (by omega)
        obtain ⟨w₂, hw₂⟩ := weylGroup_conj_of_dynkin_edge b e he h31.1 h31.2
        exact ⟨w₂ * w₁, by rw [map_mul, Equiv.Perm.mul_apply, hw₁, hw₂]⟩
      · exact h2 ⟨2, by omega⟩ j le_rfl (by omega) (by omega) j.isLt
  exact weylGroup_conj_of_common (hall j₁) (hall j₂)

private lemma exists_weylGroup_of_dynkin_rootLength_eq
    (b : (IsKilling.rootSystem H).Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (e : b.support ≃ Fin t.rank)
    (he : ∀ i j : b.support, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (j₁ j₂ : Fin t.rank) (hlen : t.rootLength j₁ = t.rootLength j₂) :
    ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w (e.symm j₁).1 = (e.symm j₂).1 := by
  cases t with
  | A n =>
    have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp ht
    have hr : (TauCeti.DynkinType.A n).rank = n := TauCeti.DynkinType.rank_A n
    have hfc (x : Fin (TauCeti.DynkinType.A n).rank) : ((finCongr hr x : Fin n) : ℕ) = x := rfl
    exact exists_weylGroup_chain_pair b e he 0 n (by omega) hr.ge (fun k _ hk ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_A]
      change CartanMatrix.A n (finCongr hr ⟨k, by omega⟩) (finCongr hr ⟨k + 1, by omega⟩) = -1 ∧
        CartanMatrix.A n (finCongr hr ⟨k + 1, by omega⟩) (finCongr hr ⟨k, by omega⟩) = -1
      simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, hfc]
      exact ⟨by rw [ite_eq_right (by omega), ite_eq_left (Or.inl trivial)],
        by rw [ite_eq_right (by omega), ite_eq_left (Or.inr trivial)]⟩)
      j₁ j₂ (Nat.zero_le _) (Nat.lt_of_lt_of_eq j₁.isLt hr)
      (Nat.zero_le _) (Nat.lt_of_lt_of_eq j₂.isLt hr)
  | B n =>
    have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp ht
    have hr : (TauCeti.DynkinType.B n).rank = n := TauCeti.DynkinType.rank_B n
    have hfc (x : Fin (TauCeti.DynkinType.B n).rank) : ((finCongr hr x : Fin n) : ℕ) = x := rfl
    have h1l := Nat.lt_of_lt_of_eq j₁.isLt hr; have h2l := Nat.lt_of_lt_of_eq j₂.isLt hr
    simp only [TauCeti.DynkinType.rootLength_B] at hlen; split_ifs at hlen with h1 h2 <;> try omega
    · rw [Fin.ext (by omega : (j₁ : ℕ) = j₂)]; exact ⟨1, by simp⟩
    · exact exists_weylGroup_chain_pair b e he 0 (n - 1) (by omega) (by omega) (fun k _ hk ↦ by
        rw [TauCeti.DynkinType.cartanMatrix_B]
        change CartanMatrix.B n (finCongr hr ⟨k, by omega⟩) (finCongr hr ⟨k + 1, by omega⟩) =
          -1 ∧ CartanMatrix.B n (finCongr hr ⟨k + 1, by omega⟩) (finCongr hr ⟨k, by omega⟩) = -1
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, hfc]; split_ifs <;> omega)
        j₁ j₂ (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
  | C n =>
    have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp ht
    have hr : (TauCeti.DynkinType.C n).rank = n := TauCeti.DynkinType.rank_C n
    have hfc (x : Fin (TauCeti.DynkinType.C n).rank) : ((finCongr hr x : Fin n) : ℕ) = x := rfl
    have h1l := Nat.lt_of_lt_of_eq j₁.isLt hr; have h2l := Nat.lt_of_lt_of_eq j₂.isLt hr
    simp only [TauCeti.DynkinType.rootLength_C] at hlen; split_ifs at hlen with h1 h2 <;> try omega
    · rw [Fin.ext (by omega : (j₁ : ℕ) = j₂)]; exact ⟨1, by simp⟩
    · exact exists_weylGroup_chain_pair b e he 0 (n - 1) (by omega) (by omega) (fun k _ hk ↦ by
        rw [TauCeti.DynkinType.cartanMatrix_C]
        change CartanMatrix.C n (finCongr hr ⟨k, by omega⟩) (finCongr hr ⟨k + 1, by omega⟩) =
          -1 ∧ CartanMatrix.C n (finCongr hr ⟨k + 1, by omega⟩) (finCongr hr ⟨k, by omega⟩) = -1
        simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, hfc]; split_ifs <;> omega)
        j₁ j₂ (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp ht
    have hr : (TauCeti.DynkinType.D n).rank = n := TauCeti.DynkinType.rank_D n
    have hfc (x : Fin (TauCeti.DynkinType.D n).rank) : ((finCongr hr x : Fin n) : ℕ) = x := rfl
    have hDc (u v : Fin (TauCeti.DynkinType.D n).rank)
        (h : (u : ℕ) + 1 = v ∧ (v : ℕ) < n - 2 ∨ (u : ℕ) = n - 3 ∧ n - 2 ≤ v) :
        (TauCeti.DynkinType.D n).cartanMatrix u v = -1 ∧
        (TauCeti.DynkinType.D n).cartanMatrix v u = -1 := by
      rw [TauCeti.DynkinType.cartanMatrix_D]
      change CartanMatrix.D n (finCongr hr u) (finCongr hr v) = -1 ∧
        CartanMatrix.D n (finCongr hr v) (finCongr hr u) = -1
      have := Nat.lt_of_lt_of_eq u.isLt hr; have := Nat.lt_of_lt_of_eq v.isLt hr
      simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, hfc]; split_ifs <;> omega
    have hch := exists_weylGroup_chain_pair b e he 0 (n - 2) (by omega) (by omega)
      (fun k _ hk ↦ hDc _ _ (Or.inl ⟨rfl, hk⟩)) ⟨0, by omega⟩
    have hall (j : Fin (TauCeti.DynkinType.D n).rank) : ∃ w : (IsKilling.rootSystem H).weylGroup,
        (IsKilling.rootSystem H).weylGroupToPerm w (e.symm ⟨0, by omega⟩).1 = (e.symm j).1 := by
      by_cases hj : (j : ℕ) < n - 2
      · exact hch j (Nat.zero_le _) (by dsimp; omega) (Nat.zero_le _) hj
      · obtain ⟨w₁, hw₁⟩ := hch ⟨n - 3, by omega⟩ (Nat.zero_le _) (by dsimp; omega) (Nat.zero_le _)
          (by dsimp; omega)
        have hjlt := Nat.lt_of_lt_of_eq j.isLt hr
        obtain ⟨h1, h2⟩ := hDc ⟨n - 3, by omega⟩ j (Or.inr ⟨rfl, by omega⟩)
        obtain ⟨w₂, hw₂⟩ := weylGroup_conj_of_dynkin_edge b e he h1 h2
        exact ⟨w₂ * w₁, by rw [map_mul, Equiv.Perm.mul_apply, hw₁, hw₂]⟩
    exact weylGroup_conj_of_common (hall j₁) (hall j₂)
  | E6 => exact exists_weylGroup_E b (by omega) TauCeti.DynkinType.rank_E6 (fun i j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E6]; rfl) e he j₁ j₂
  | E7 => exact exists_weylGroup_E b (by omega) TauCeti.DynkinType.rank_E7 (fun i j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E7]; rfl) e he j₁ j₂
  | E8 => exact exists_weylGroup_E b (by omega) TauCeti.DynkinType.rank_E8 (fun i j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E8]; rfl) e he j₁ j₂
  | F4 =>
    let fc := finCongr TauCeti.DynkinType.rank_F4
    have hfc (x : Fin 4) : ((fc.symm x : Fin TauCeti.DynkinType.F4.rank) : ℕ) = x := rfl
    have h01 := weylGroup_conj_of_dynkin_edge b e he (u := fc.symm 0) (v := fc.symm 1)
      (by rw [TauCeti.DynkinType.cartanMatrix_F4]; decide)
      (by rw [TauCeti.DynkinType.cartanMatrix_F4]; decide)
    have h23 := weylGroup_conj_of_dynkin_edge b e he (u := fc.symm 2) (v := fc.symm 3)
      (by rw [TauCeti.DynkinType.cartanMatrix_F4]; decide)
      (by rw [TauCeti.DynkinType.cartanMatrix_F4]; decide)
    obtain ⟨a, rfl⟩ := fc.symm.surjective j₁; obtain ⟨c, rfl⟩ := fc.symm.surjective j₂
    simp only [TauCeti.DynkinType.rootLength_F4, hfc] at hlen
    fin_cases a <;> fin_cases c <;> dsimp only at * <;> first
      | exact ⟨1, by rw [map_one]; rfl⟩ | exact h01 | exact weylGroup_conj_inv h01
      | exact h23 | exact weylGroup_conj_inv h23 | (exfalso; revert hlen; decide)
  | G2 =>
    let fc := finCongr TauCeti.DynkinType.rank_G2
    have hfc (x : Fin 2) : ((fc.symm x : Fin TauCeti.DynkinType.G2.rank) : ℕ) = x := rfl
    obtain ⟨a, rfl⟩ := fc.symm.surjective j₁; obtain ⟨c, rfl⟩ := fc.symm.surjective j₂
    simp only [TauCeti.DynkinType.rootLength_G2, hfc] at hlen
    fin_cases a <;> fin_cases c <;> dsimp only at * <;> first
      | exact ⟨1, by rw [map_one]; rfl⟩ | (exfalso; revert hlen; decide)

private lemma dynkinType_isLongSimpleRoot_iff_rootLength_eq
    (t : TauCeti.DynkinType) (j₁ j₂ : Fin t.rank) :
    (t.IsLongSimpleRoot j₁ ↔ t.IsLongSimpleRoot j₂) ↔ t.rootLength j₁ = t.rootLength j₂ := by
  cases t with
  | A _ | D _ | E6 | E7 | E8 => simp
  | B n =>
    have h1 := Nat.lt_of_lt_of_eq j₁.isLt (TauCeti.DynkinType.rank_B n)
    have h2 := Nat.lt_of_lt_of_eq j₂.isLt (TauCeti.DynkinType.rank_B n)
    simp only [TauCeti.DynkinType.isLongSimpleRoot_B, TauCeti.DynkinType.rootLength_B]
    split_ifs <;> omega
  | C n =>
    have h1 := Nat.lt_of_lt_of_eq j₁.isLt (TauCeti.DynkinType.rank_C n)
    have h2 := Nat.lt_of_lt_of_eq j₂.isLt (TauCeti.DynkinType.rank_C n)
    simp only [TauCeti.DynkinType.isLongSimpleRoot_C, TauCeti.DynkinType.rootLength_C]
    split_ifs <;> omega
  | F4 => change Fin 4 at j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> simp
  | G2 => change Fin 2 at j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> simp

private lemma exists_simple_rootLength_eq (b : (IsKilling.rootSystem H).Base) (α : H.root) :
    ∃ i : b.support, ∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w i.1 = α ∧
      ((IsKilling.rootSystem H).posRootForm ℤ).rootLength α =
        ((IsKilling.rootSystem H).posRootForm ℤ).rootLength i.1 :=
  let ⟨i, hi, w, hw⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq b α
  ⟨⟨i, hi⟩, w, hw,
    hw ▸ ((IsKilling.rootSystem H).posRootForm ℤ).rootLength_weylGroupToPerm w i⟩

private lemma isLongRoot_iff_rootLength_eq (α β : H.root) :
    (IsLongRoot (H := H) α ↔ IsLongRoot (H := H) β) ↔
      ((IsKilling.rootSystem H).posRootForm ℤ).rootLength α =
        ((IsKilling.rootSystem H).posRootForm ℤ).rootLength β := by
  let P := IsKilling.rootSystem H; constructor
  · intro hlong; obtain ⟨b⟩ := P.nonempty_base; let t := TauCeti.classifiedDynkinType b
    have htv : t.Valid := TauCeti.valid_classifiedDynkinType b
    obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp
      (TauCeti.hasCartanType_classifiedDynkinType b)
    obtain ⟨k₁, _, _, hlen1⟩ := exists_simple_rootLength_eq b α
    obtain ⟨k₂, _, _, hlen2⟩ := exists_simple_rootLength_eq b β
    have hl (γ : H.root) (k : b.support)
        (h : (P.posRootForm ℤ).rootLength γ = (P.posRootForm ℤ).rootLength k.1) :
        IsLongRoot (H := H) γ ↔ t.IsLongSimpleRoot (e k) := by
      rw [← isLongRoot_mem_support_iff b htv e he k, isLongRoot_def]
      dsimp only [P] at h; simp only [h]
    have htl := (dynkinType_isLongSimpleRoot_iff_rootLength_eq t _ _).mp
      ((hl α k₁ hlen1).symm.trans (hlong.trans (hl β k₂ hlen2)))
    rw [hlen1, hlen2]
    exact le_antisymm ((rootLength_le_iff_dynkinRootLength_le_all b e he k₁ k₂).mpr htl.le)
      ((rootLength_le_iff_dynkinRootLength_le_all b e he k₂ k₁).mpr htl.ge)
  · intro hlen; simp only [isLongRoot_def]
    constructor <;> intro h γ <;> [rw [← hlen]; rw [hlen]] <;> exact h γ

/-- **Remark 5.2 (same-length Weyl transitivity, root-length form)**: two roots of `H` have the
same squared length if and only if they lie in the same orbit of the Weyl group. -/
theorem rem5_2_exists_weylGroup_of_same_rootLength (α β : H.root) :
    ((IsKilling.rootSystem H).posRootForm ℤ).rootLength α =
        ((IsKilling.rootSystem H).posRootForm ℤ).rootLength β ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        (IsKilling.rootSystem H).weylGroupToPerm w α = β := by
  let P := IsKilling.rootSystem H; constructor
  · intro hlen; obtain ⟨b⟩ := P.nonempty_base; let t := TauCeti.classifiedDynkinType b
    have htv : t.Valid := TauCeti.valid_classifiedDynkinType b
    obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp
      (TauCeti.hasCartanType_classifiedDynkinType b)
    obtain ⟨k₁, w₁, hw₁, hlen1⟩ := exists_simple_rootLength_eq b α
    obtain ⟨k₂, w₂, hw₂, hlen2⟩ := exists_simple_rootLength_eq b β
    have hleni := hlen1.symm.trans (hlen.trans hlen2)
    have htl : t.rootLength (e k₁) = t.rootLength (e k₂) := le_antisymm
      ((rootLength_le_iff_dynkinRootLength_le_all b e he k₁ k₂).mp hleni.le)
      ((rootLength_le_iff_dynkinRootLength_le_all b e he k₂ k₁).mp hleni.ge)
    obtain ⟨w₀, hw₀⟩ := exists_weylGroup_of_dynkin_rootLength_eq b htv e he _ _ htl
    simp only [Equiv.symm_apply_apply] at hw₀
    exact weylGroup_conj_of_common ⟨w₁, hw₁⟩
      ⟨w₂ * w₀, by rw [map_mul, Equiv.Perm.mul_apply, hw₀, hw₂]⟩
  · rintro ⟨w, rfl⟩; exact ((P.posRootForm ℤ).rootLength_weylGroupToPerm w α).symm

/-- **Remark 5.2 (same-length Weyl transitivity, long/short form)**: two roots of `H` are both
long or both short if and only if they lie in the same orbit of the Weyl group. -/
theorem rem5_2_exists_weylGroup_of_isLongRoot_iff (α β : H.root) :
    (IsLongRoot (H := H) α ↔ IsLongRoot (H := H) β) ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        (IsKilling.rootSystem H).weylGroupToPerm w α = β :=
  (isLongRoot_iff_rootLength_eq α β).trans (rem5_2_exists_weylGroup_of_same_rootLength α β)

/-- **Remark 5.2 (same-length characteristic polynomial invariance, root-length form)**: any two
roots `α, β` of equal squared length are conjugate by a Weyl element `w` extending to an inner
automorphism `u` preserving `def2_1_charPoly L L B`, and share the same coroot multiplicities and
`sl₂`-restricted adjoint characteristic polynomial. -/
theorem rem5_2_same_rootLength_charPoly_eq {x₁ x₂ : Weight ℂ H L → L}
    (hx₁ : TauCeti.IsSl2System x₁) (hx₂ : TauCeti.IsSl2System x₂) {α β : H.root}
    (hlen : ((IsKilling.rootSystem H).posRootForm ℤ).rootLength α =
      ((IsKilling.rootSystem H).posRootForm ℤ).rootLength β) :
    (∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w α = β ∧
      ∃ u : LieModule.InnerAutGroup ℂ L L,
        ∃ hu : H.map (u.adAct : L →ₗ⁅ℂ⁆ L) = H,
          TauCeti.weightPerm u.adAct hu (α : Weight ℂ H L) = (β : Weight ℂ H L) ∧
          ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ L),
            def2_1_charPoly L L (B.map u.adAct.toLinearEquiv) = def2_1_charPoly L L B) ∧
    (∀ m : ℕ, adCorootMult H β m = adCorootMult H α m) ∧
    adSl2CharPoly x₂ hx₂ β = adSl2CharPoly x₁ hx₁ α := by
  obtain ⟨w, hw⟩ := (rem5_2_exists_weylGroup_of_same_rootLength α β).mp hlen
  obtain ⟨hfin, hcp, u, hu, hwt, hinv⟩ := rem5_2_weylOrbit_charPoly_eq hx₁ hx₂ w α; subst hw
  exact ⟨⟨w, rfl, u, hu, hwt, fun {ι} _ B ↦ hinv B⟩,
    fun m ↦ by simpa only [adCorootMult_apply] using hfin m,
    by simpa only [adSl2CharPoly_apply] using hcp⟩

/-- **Remark 5.2 (same-length characteristic polynomial invariance, long/short form)**: any two
roots `α, β` of the same long/short status are Weyl-conjugate, admit an extending inner
automorphism preserving `def2_1_charPoly L L B`, and have identical coroot multiplicities and
`sl₂`-restricted adjoint characteristic polynomials. -/
theorem rem5_2_same_longness_charPoly_eq {x₁ x₂ : Weight ℂ H L → L}
    (hx₁ : TauCeti.IsSl2System x₁) (hx₂ : TauCeti.IsSl2System x₂) {α β : H.root}
    (hlong : IsLongRoot (H := H) α ↔ IsLongRoot (H := H) β) :
    (∃ w : (IsKilling.rootSystem H).weylGroup,
      (IsKilling.rootSystem H).weylGroupToPerm w α = β ∧
      ∃ u : LieModule.InnerAutGroup ℂ L L,
        ∃ hu : H.map (u.adAct : L →ₗ⁅ℂ⁆ L) = H,
          TauCeti.weightPerm u.adAct hu (α : Weight ℂ H L) = (β : Weight ℂ H L) ∧
          ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ L),
            def2_1_charPoly L L (B.map u.adAct.toLinearEquiv) = def2_1_charPoly L L B) ∧
    (∀ m : ℕ, adCorootMult H β m = adCorootMult H α m) ∧
    adSl2CharPoly x₂ hx₂ β = adSl2CharPoly x₁ hx₁ α :=
  rem5_2_same_rootLength_charPoly_eq hx₁ hx₂ ((isLongRoot_iff_rootLength_eq α β).mp hlong)

/-- **Remark 5.2 (canonical long/short simple root representatives)**: for any base `b`, there is
a long simple root `iL : b.support` representing every long root, every root is long when `b` is
simply laced, and otherwise there is a short simple root `iS : b.support` representing every short
root (up to Weyl conjugacy, coroot multiplicities, and `adSl2CharPoly`). -/
theorem rem5_2_exists_simple_long_short_charPoly_eq (b : (IsKilling.rootSystem H).Base)
    {x : Weight ℂ H L → L} (hx : TauCeti.IsSl2System x) :
    (∃ iL : b.support, IsLongRoot (H := H) iL.1 ∧
      ∀ α : H.root, IsLongRoot (H := H) α →
        (∃ w : (IsKilling.rootSystem H).weylGroup,
          (IsKilling.rootSystem H).weylGroupToPerm w iL.1 = α) ∧
        (∀ m : ℕ, adCorootMult H α m = adCorootMult H iL.1 m) ∧
        adSl2CharPoly x hx α = adSl2CharPoly x hx iL.1) ∧
    ((TauCeti.classifiedDynkinType b).IsSimplyLaced →
      ∀ α : H.root, IsLongRoot (H := H) α) ∧
    (¬ (TauCeti.classifiedDynkinType b).IsSimplyLaced →
      ∃ iS : b.support, ¬ IsLongRoot (H := H) iS.1 ∧
        ∀ α : H.root, ¬ IsLongRoot (H := H) α →
          (∃ w : (IsKilling.rootSystem H).weylGroup,
            (IsKilling.rootSystem H).weylGroupToPerm w iS.1 = α) ∧
          (∀ m : ℕ, adCorootMult H α m = adCorootMult H iS.1 m) ∧
          adSl2CharPoly x hx α = adSl2CharPoly x hx iS.1) := by
  let t := TauCeti.classifiedDynkinType b
  have htv : t.Valid := TauCeti.valid_classifiedDynkinType b
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp
    (TauCeti.hasCartanType_classifiedDynkinType b)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨jL, hjL⟩ := TauCeti.DynkinType.exists_isLongSimpleRoot htv
    have hiL : IsLongRoot (H := H) (e.symm jL).1 :=
      (isLongRoot_mem_support_iff b htv e he _).mpr (by simpa using hjL)
    refine ⟨e.symm jL, hiL, fun α hα ↦ ?_⟩
    obtain ⟨⟨w, hw, _⟩, hmult, hcp⟩ :=
      rem5_2_same_longness_charPoly_eq.{_, 0} hx hx (iff_of_true hiL hα)
    exact ⟨⟨w, hw⟩, hmult, hcp⟩
  · intro hsl α; obtain ⟨k, _, _, hlen⟩ := exists_simple_rootLength_eq b α
    exact ((isLongRoot_iff_rootLength_eq α k.1).mpr hlen).mpr
      ((isLongRoot_mem_support_iff b htv e he k).mpr
        (TauCeti.DynkinType.isLongSimpleRoot_of_isSimplyLaced hsl _))
  · intro hnsl; have hna : ¬ ∀ j, t.IsLongSimpleRoot j :=
      mt (TauCeti.DynkinType.forall_isLongSimpleRoot_iff_isSimplyLaced htv).mp hnsl
    push Not at hna; obtain ⟨jS, hjS⟩ := hna
    have hiS : ¬ IsLongRoot (H := H) (e.symm jS).1 := fun hl ↦
      hjS (by simpa using (isLongRoot_mem_support_iff b htv e he _).mp hl)
    refine ⟨e.symm jS, hiS, fun α hα ↦ ?_⟩
    obtain ⟨⟨w, hw, _⟩, hmult, hcp⟩ :=
      rem5_2_same_longness_charPoly_eq.{_, 0} hx hx (iff_of_false hiS hα)
    exact ⟨⟨w, hw⟩, hmult, hcp⟩

end DynkinBridge

/-! ### 4. Remark 5.3: Realization of the type `Cₙ` root system in `ℝⁿ` -/

section Remark5_3

private noncomputable def typeCWeightToRn (n : ℕ) (x : Fin n → ℤ) : Fin n → ℝ :=
  fun j ↦ ((x ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (j : ℕ) : ℤ) : ℝ)

private lemma typeCWeightToRn_add (n : ℕ) (x y : Fin n → ℤ) :
    typeCWeightToRn n (x + y) = typeCWeightToRn n x + typeCWeightToRn n y := by
  ext j; simp [typeCWeightToRn, add_dotProduct]

private lemma typeCWeightToRn_sub (n : ℕ) (x y : Fin n → ℤ) :
    typeCWeightToRn n (x - y) = typeCWeightToRn n x - typeCWeightToRn n y := by
  ext j; simp [typeCWeightToRn, sub_dotProduct]

private lemma typeCWeightToRn_neg (n : ℕ) (x : Fin n → ℤ) :
    typeCWeightToRn n (-x) = -typeCWeightToRn n x := by
  ext j; simp [typeCWeightToRn, neg_dotProduct]

private lemma typeCWeightToRn_weight (n : ℕ) (a : Fin n) :
    typeCWeightToRn n (TauCeti.DynkinType.TypeC.weight n (a : ℕ)) = Pi.single a (1 : ℝ) := by
  ext j; rw [typeCWeightToRn, TauCeti.DynkinType.TypeC.weight_dotProduct_coweight a.isLt,
    Pi.single_apply]
  by_cases haj : (a : ℕ) = (j : ℕ)
  · have ha : a = j := Fin.ext haj; subst ha; simp
  · have ha : j ≠ a := fun h ↦ haj (congrArg Fin.val h.symm); simp [haj, ha]

private lemma typeCWeightToRn_signedWeight (n : ℕ) (a : Fin n) (s : Bool) :
    typeCWeightToRn n (TauCeti.DynkinType.TypeC.signedWeight ((a, s) :
      TauCeti.DynkinType.TypeC.Signed n)) = (if s then (-1 : ℝ) else 1) • Pi.single a (1 : ℝ) := by
  cases s <;> simp [TauCeti.DynkinType.TypeC.signedWeight_false,
    TauCeti.DynkinType.TypeC.signedWeight_true, typeCWeightToRn_neg, typeCWeightToRn_weight]

private lemma typeCWeightToRn_injective (n : ℕ) : Function.Injective (typeCWeightToRn n) := by
  intro x y hxy
  have hdot (k : Fin n) : x ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (k : ℕ) =
      y ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (k : ℕ) := by
    simpa [typeCWeightToRn, Int.cast_inj] using congrFun hxy k
  ext j; by_cases hj : (j : ℕ) + 1 < n
  · have hstep (v : Fin n → ℤ) : v ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (j : ℕ) -
        v ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n ((j : ℕ) + 1) = v j := by
      simp only [dotProduct, TauCeti.DynkinType.TypeC.coweight_apply, mul_ite, mul_one, mul_zero,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        have : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h); split_ifs <;> omega)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
    rw [← hstep x, ← hstep y, hdot j, hdot ⟨(j : ℕ) + 1, hj⟩]
  · have hlast (v : Fin n → ℤ) : v ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (j : ℕ) = v j := by
      have hiff : ∀ k : Fin n, (j : ℕ) ≤ (k : ℕ) ↔ k = j :=
        fun k ↦ ⟨fun h ↦ Fin.ext (by have := k.isLt; omega), fun h ↦ by subst h; rfl⟩
      simp [dotProduct, TauCeti.DynkinType.TypeC.coweight_apply, hiff]
    rw [← hlast x, ← hlast y, hdot j]

private lemma typeCWeightToRn_root_pairing (n : ℕ) (α β : Fin (2 * n ^ 2)) :
    let v := typeCWeightToRn n ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root α)
    let w := typeCWeightToRn n ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β)
    ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).pairing α β : ℝ) * (w ⬝ᵥ w) =
      2 * (v ⬝ᵥ w) := by
  intro v w; let R := TauCeti.DynkinType.typeCSimplyConnectedRootDatum n
  rw [show (R.pairing α β : ℝ) = ((R.root α ⬝ᵥ R.coroot β : ℤ) : ℝ) by
    rw [← R.root_coroot_eq_pairing, TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum]]
  obtain ⟨⟨a, b, s⟩, hβ_eq⟩ : ∃ p, β = TauCeti.DynkinType.typeCIndexEquiv n p :=
    ⟨_, ((TauCeti.DynkinType.typeCIndexEquiv n).apply_symm_apply β).symm⟩
  have hsingle (c : Fin n) (t : Bool) :
      (if t then (-1 : ℝ) else 1) * (v ⬝ᵥ Pi.single c (1 : ℝ)) =
        ((R.root α ⬝ᵥ TauCeti.DynkinType.TypeC.signedCoweight (c, t) : ℤ) : ℝ) := by
    rw [(dotProduct_single _ _ _).trans (mul_one _)]; dsimp only [v, R, typeCWeightToRn]
    cases t <;> simp [TauCeti.DynkinType.TypeC.signedCoweight_false,
      TauCeti.DynkinType.TypeC.signedCoweight_true, dotProduct_neg]
  have hsingle_dot (c d : Fin n) :
      (Pi.single c (1 : ℝ) ⬝ᵥ Pi.single d (1 : ℝ)) = if c = d then (1 : ℝ) else 0 := by
    rw [dotProduct_single, mul_one, Pi.single_apply]; split_ifs <;> simp_all [eq_comm]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hwb : w = (if s then (-1 : ℝ) else 1) • Pi.single a (1 : ℝ) -
        (if s then (-1 : ℝ) else 1) • Pi.single b (1 : ℝ) := by
      dsimp only [w, R]; rw [hβ_eq, TauCeti.DynkinType.root_typeCIndexEquiv_of_lt hab,
        typeCWeightToRn_sub, typeCWeightToRn_signedWeight, typeCWeightToRn_signedWeight]
    have hww : w ⬝ᵥ w = 2 := by
      simp only [hwb, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        hsingle_dot, smul_eq_mul]; cases s <;> simp [hab.ne, hab.ne.symm] <;> norm_num
    rw [hww, hβ_eq, TauCeti.DynkinType.coroot_typeCIndexEquiv_of_lt hab, hwb, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Int.cast_sub,
      hsingle, hsingle]; ring
  · have hwb : w = (if s then (-2 : ℝ) else 2) • Pi.single a (1 : ℝ) := by
      dsimp only [w, R]; rw [hβ_eq, TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt (lt_irrefl a),
        typeCWeightToRn_add, typeCWeightToRn_signedWeight, ← two_smul ℝ]; cases s <;> simp
    have hww : w ⬝ᵥ w = 4 := by
      simp only [hwb, dotProduct_smul, smul_dotProduct, hsingle_dot, smul_eq_mul]
      cases s <;> simp <;> norm_num
    rw [hww, hβ_eq, TauCeti.DynkinType.coroot_typeCIndexEquiv_diag, hwb, dotProduct_smul,
      smul_eq_mul, show (if s then (-2 : ℝ) else 2) = 2 * (if s then (-1 : ℝ) else 1) by
        cases s <;> norm_num, mul_assoc, hsingle]; ring
  · have hwb : w = (if s then (-1 : ℝ) else 1) • Pi.single a (1 : ℝ) +
        (if s then (-1 : ℝ) else 1) • Pi.single b (1 : ℝ) := by
      dsimp only [w, R]; rw [hβ_eq, TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt
        (not_lt.mpr hba.le), typeCWeightToRn_add, typeCWeightToRn_signedWeight,
        typeCWeightToRn_signedWeight]
    have hww : w ⬝ᵥ w = 2 := by
      simp only [hwb, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        hsingle_dot, smul_eq_mul]; cases s <;> simp [hba.ne', hba.ne'.symm] <;> norm_num
    rw [hww, hβ_eq, TauCeti.DynkinType.coroot_typeCIndexEquiv_of_gt hba, hwb, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Int.cast_add,
      hsingle, hsingle]; ring

/-- **Remark 5.3 (type `Cₙ` root system realization in `ℝⁿ`)**:
The simply connected type-`Cₙ` root datum has Cartan type `C n`, `2 * n ^ 2` roots (`2 * n` long
roots `± 2 ε_a` and `2 * n ^ 2 - 2 * n` short roots `± (ε_a ± ε_b)`), and an injective embedding
`ι` into `ℝⁿ` preserving `2 (ι α, ι β) / (ι β, ι β)` and Bourbaki simple roots. -/
theorem rem5_3_typeC_rootSystem_realization (n : ℕ) :
    TauCeti.HasCartanType (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n)
      (TauCeti.DynkinType.typeCSimplyConnectedBase n) (.C n) ∧
    (∀ i : Fin n,
      (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
        (TauCeti.DynkinType.typeCSimpleIndex n i) = fun k ↦ CartanMatrix.C n i k) ∧
    (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1).card = 2 * n ∧
    (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 ≠ p.2.1).card =
      2 * n ^ 2 - 2 * n ∧
    ∃ ι : (Fin n → ℤ) →+ (Fin n → ℝ), Function.Injective ι ∧
      (∀ (a : Fin n) (s : Bool),
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCIndexEquiv n (a, a, s))) =
          (if s then (-2 : ℝ) else 2) • Pi.single a (1 : ℝ)) ∧
      (∀ {a b : Fin n} (_ : a < b) (s : Bool),
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCIndexEquiv n (a, b, s))) =
          (if s then (-1 : ℝ) else 1) • (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ))) ∧
      (∀ {a b : Fin n} (_ : b < a) (s : Bool),
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCIndexEquiv n (a, b, s))) =
          (if s then (-1 : ℝ) else 1) • (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ))) ∧
      (∀ i : Fin n,
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCSimpleIndex n i)) =
          if hi : (i : ℕ) + 1 < n then
            Pi.single i (1 : ℝ) - Pi.single ⟨(i : ℕ) + 1, hi⟩ (1 : ℝ)
          else (2 : ℝ) • Pi.single i (1 : ℝ)) ∧
      (∀ α β : Fin (2 * n ^ 2),
        ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).pairing α β : ℝ) =
          2 * (ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root α) ⬝ᵥ
              ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β)) /
            (ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β) ⬝ᵥ
              ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β))) := by
  let R := TauCeti.DynkinType.typeCSimplyConnectedRootDatum n
  let ι : (Fin n → ℤ) →+ (Fin n → ℝ) :=
    { toFun := typeCWeightToRn n, map_zero' := by ext j; simp [typeCWeightToRn]
      map_add' := typeCWeightToRn_add n }
  have hdiag : (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1).card =
      2 * n := by
    let f : Fin n × Bool → TauCeti.DynkinType.TypeCIndex n := fun q ↦ (q.1, q.1, q.2)
    rw [(show (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1) =
        Finset.univ.image f by
      ext ⟨a, b, s⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, f]
      exact ⟨fun hab ↦ ⟨a, s, by simp [hab]⟩,
        fun ⟨_, _, h⟩ ↦ (congrArg Prod.fst h).symm.trans (congrArg (fun q ↦ q.2.1) h)⟩),
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [f, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hcompl : (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 ≠ p.2.1).card =
      2 * n ^ 2 - 2 * n := by
    have hadd := Finset.card_filter_add_card_filter_not
      (fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1) (s := Finset.univ)
    rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, show n * (n * 2) =
        2 * n ^ 2 by ring] at hadd; simp only [ne_eq] at *; omega
  refine ⟨TauCeti.DynkinType.hasCartanType_typeCSimplyConnectedRootDatum n,
    TauCeti.DynkinType.root_typeCSimpleIndex, hdiag, hcompl, ι, typeCWeightToRn_injective n,
    fun a s ↦ ?_, fun hab s ↦ ?_, fun hba s ↦ ?_, fun i ↦ ?_, fun α β ↦ ?_⟩
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCIndexEquiv n (a, a, s))) = _
    rw [TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt (lt_irrefl a), typeCWeightToRn_add,
      typeCWeightToRn_signedWeight, ← two_smul ℝ]; cases s <;> simp
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCIndexEquiv n (_, _, s))) = _
    rw [TauCeti.DynkinType.root_typeCIndexEquiv_of_lt hab, typeCWeightToRn_sub,
      typeCWeightToRn_signedWeight, typeCWeightToRn_signedWeight, smul_sub]
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCIndexEquiv n (_, _, s))) = _
    rw [TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt (not_lt.mpr hba.le),
      typeCWeightToRn_add, typeCWeightToRn_signedWeight, typeCWeightToRn_signedWeight, smul_add]
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCSimpleIndex n i)) = _
    rw [TauCeti.DynkinType.root_typeCSimpleIndex i]
    by_cases hi : (i : ℕ) + 1 < n
    · rw [dite_eq_left hi, show (fun k ↦ CartanMatrix.C n i k) =
        TauCeti.DynkinType.TypeC.weight n (i : ℕ) -
          TauCeti.DynkinType.TypeC.weight n ((i : ℕ) + 1) by
        ext k; simp only [CartanMatrix.C, Matrix.of_apply, Pi.sub_apply,
          TauCeti.DynkinType.TypeC.weight_apply, Fin.ext_iff]; have := k.isLt; split_ifs <;> omega,
        typeCWeightToRn_sub, typeCWeightToRn_weight, typeCWeightToRn_weight n ⟨(i : ℕ) + 1, hi⟩]
    · rw [dite_eq_right hi, show (fun k ↦ CartanMatrix.C n i k) =
        (2 : ℤ) • TauCeti.DynkinType.TypeC.weight n (i : ℕ) by
        ext k; simp only [CartanMatrix.C, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          TauCeti.DynkinType.TypeC.weight_apply, Fin.ext_iff]
        have := i.isLt; have := k.isLt; split_ifs <;> omega,
        two_smul, typeCWeightToRn_add, typeCWeightToRn_weight, ← two_smul ℝ]
  · refine eq_div_of_mul_eq (fun h0 ↦ ?_) (typeCWeightToRn_root_pairing n α β)
    have hsum0 : ∑ m : Fin n, (typeCWeightToRn n (R.root β) m) ^ 2 = 0 := by
      change typeCWeightToRn n (R.root β) ⬝ᵥ typeCWeightToRn n (R.root β) = 0 at h0
      simpa only [dotProduct, sq] using h0
    have hnz : typeCWeightToRn n (R.root β) = 0 := funext fun j ↦ sq_eq_zero_iff.mp (le_antisymm
      (hsum0 ▸ Finset.single_le_sum (fun m _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _))
    have hr0 : R.root β = 0 := typeCWeightToRn_injective n (by
      simpa only [show typeCWeightToRn n 0 = 0 by ext j; simp [typeCWeightToRn]] using hnz)
    have h2 : R.root β ⬝ᵥ R.coroot β = 2 := by
      rw [← TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum]
      exact (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root_coroot_two β
    rw [hr0, zero_dotProduct] at h2; norm_num at h2

end Remark5_3

/-! ### 5. Repaired Theorem 5.4, Table 1 (all 13 rows), and concrete `lieAlgebraBaseChange` -/

section Table1General

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

private lemma sl2_table1_common {b : (IsKilling.rootSystem H).Base} {t : TauCeti.DynkinType}
    (ht : TauCeti.classifiedDynkinType b = t) {x : Weight ℂ H L → L} (hx : TauCeti.IsSl2System x)
    (α : H.root) (k₀ k₁ k₂ k₃ d : ℕ)
    (hmult : ∀ (htv : t.Valid) (j : Fin t.rank),
      (IsLongRoot (H := H) α ↔ t.IsLongSimpleRoot j) →
      t.rank + t.pairingMult htv (t.simpleIndex htv j) 0 = k₀ ∧
      t.pairingMult htv (t.simpleIndex htv j) 1 = k₁ ∧
      t.pairingMult htv (t.simpleIndex htv j) 2 = k₂ ∧
      t.pairingMult htv (t.simpleIndex htv j) 3 = k₃)
    (hd : k₀ + 2 * (k₁ + k₂ + k₃) = d) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = k₀ ∧ k 1 = k₁ ∧ k 2 = k₂ ∧ k 3 = k₃) ∧ Module.finrank ℂ L = d ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ k₀ * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ k₁ *
         MvPolynomial.sl2QuadPoly (4 : ℂ) ^ k₂ * MvPolynomial.sl2QuadPoly (9 : ℂ) ^ k₃) := by
  intro φ k
  obtain ⟨j, hlong, h0, hm⟩ := finrank_eigenspace_coroot_eq_pairingMult b ht α
  obtain ⟨e0, e1, e2, e3⟩ := hmult (ht ▸ TauCeti.valid_classifiedDynkinType b) j hlong
  have hk0 : k 0 = k₀ := by dsimp only [k]; rw [Nat.cast_zero]; exact h0.trans e0
  have hk1 : k 1 = k₁ := by have h1 := hm 1 (by omega); norm_num at h1; exact h1.trans e1
  have hk2 : k 2 = k₂ := by have h2 := hm 2 (by omega); norm_num at h2; exact h2.trans e2
  have hk3 : k 3 = k₃ := by have h3 := hm 3 (by omega); norm_num at h3; exact h3.trans e3
  obtain ⟨hcp, _, hdim⟩ := thm5_1_charPoly_ad_sl2Triple hx α
  dsimp only [k] at hk0 hk1 hk2 hk3; dsimp only at hcp hdim
  let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
  refine ⟨⟨hk0, hk1, hk2, hk3⟩, by rw [hdim, hk0, hk1, hk2, hk3, hd], ?_⟩
  dsimp only
  rw [hcp, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide,
    Finset.prod_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
    hk0, hk1, hk2, hk3]; norm_num [mul_assoc]

/-- **Table 1, row `Aₙ` (`1 ≤ n`)**: repaired multiplicities `(n² + 2 - 2n, 2n - 2, 1, 0)`. -/
theorem table1_typeA (b : (IsKilling.rootSystem H).Base) {n : ℕ}
    (ht : TauCeti.classifiedDynkinType b = .A n) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) (α : H.root) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = n ^ 2 + 2 - 2 * n ∧ k 1 = 2 * n - 2 ∧ k 2 = 1 ∧ k 3 = 0) ∧
    Module.finrank ℂ L = n ^ 2 + 2 * n ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ (n ^ 2 + 2 - 2 * n) *
         MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (2 * n - 2) * MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp (ht ▸ TauCeti.valid_classifiedDynkinType b)
  have h1 : 2 * n ≤ n ^ 2 + 2 := (by nlinarith); have h3 : 2 ≤ 2 * n := by omega
  have h2 : 3 * n ≤ n ^ 2 + 2 := by
    rcases lt_or_ge n 3 with hlt | _ <;> [interval_cases n <;> norm_num; nlinarith]
  simpa only [pow_one, pow_zero, mul_one] using
    sl2_table1_common ht hx α (n ^ 2 + 2 - 2 * n) (2 * n - 2) 1 0 (n ^ 2 + 2 * n)
      (fun htv' j _ ↦ by
        obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_A htv' j
        exact ⟨by rw [TauCeti.DynkinType.rank_A, m0]; zify [h1, h2]; linarith, m1, m2, m3⟩)
      (by zify [h1, h3]; linarith)

/-- **Table 1, row `Bₙ` long root (`2 ≤ n`)**: `(2n² + 10 - 7n, 4n - 6, 1, 0)`. -/
theorem table1_typeB_long (b : (IsKilling.rootSystem H).Base) {n : ℕ}
    (ht : TauCeti.classifiedDynkinType b = .B n) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hlong : IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 2 * n ^ 2 + 10 - 7 * n ∧ k 1 = 4 * n - 6 ∧ k 2 = 1 ∧ k 3 = 0) ∧
    Module.finrank ℂ L = 2 * n ^ 2 + n ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ (2 * n ^ 2 + 10 - 7 * n) *
         MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (4 * n - 6) * MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp (ht ▸ TauCeti.valid_classifiedDynkinType b)
  have h1 : 7 * n ≤ 2 * n ^ 2 + 10 := (by nlinarith)
  have h2 : 8 * n ≤ 2 * n ^ 2 + 10 := (by nlinarith); have h3 : 6 ≤ 4 * n := by omega
  simpa only [pow_one, pow_zero, mul_one] using
    sl2_table1_common ht hx α (2 * n ^ 2 + 10 - 7 * n) (4 * n - 6) 1 0 (2 * n ^ 2 + n)
      (fun htv' j hiff ↦ by
        obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_B_long htv' (hiff.mp hlong)
        exact ⟨by rw [TauCeti.DynkinType.rank_B, m0]; zify [h1, h2]; linarith, m1, m2, m3⟩)
      (by zify [h1, h3]; linarith)

/-- **Table 1, row `Bₙ` short root (`2 ≤ n`)**: `(2n² + 2 - 3n, 0, 2n - 1, 0)`. -/
theorem table1_typeB_short (b : (IsKilling.rootSystem H).Base) {n : ℕ}
    (ht : TauCeti.classifiedDynkinType b = .B n) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hshort : ¬ IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 2 * n ^ 2 + 2 - 3 * n ∧ k 1 = 0 ∧ k 2 = 2 * n - 1 ∧ k 3 = 0) ∧
    Module.finrank ℂ L = 2 * n ^ 2 + n ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ (2 * n ^ 2 + 2 - 3 * n) *
         MvPolynomial.sl2QuadPoly (4 : ℂ) ^ (2 * n - 1)) := by
  have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp (ht ▸ TauCeti.valid_classifiedDynkinType b)
  have h1 : 3 * n ≤ 2 * n ^ 2 + 2 := (by nlinarith)
  have h2 : 4 * n ≤ 2 * n ^ 2 + 2 := (by nlinarith); have h3 : 1 ≤ 2 * n := by omega
  simpa only [pow_zero, mul_one] using
    sl2_table1_common ht hx α (2 * n ^ 2 + 2 - 3 * n) 0 (2 * n - 1) 0 (2 * n ^ 2 + n)
      (fun htv' j hiff ↦ by
        obtain ⟨m0, m1, m2, m3⟩ :=
          TauCeti.DynkinType.pairingMult_B_short htv' (fun hj ↦ hshort (hiff.mpr hj))
        exact ⟨by rw [TauCeti.DynkinType.rank_B, m0]; zify [h1, h2]; linarith, m1, m2, m3⟩)
      (by zify [h1, h3]; linarith)

/-- **Theorem 5.4 (repaired) & Table 1, row `Cₙ` long root (`3 ≤ n`)**:
repaired multiplicities `(2n² + 2 - 3n, 2n - 2, 1, 0)`. -/
theorem thm5_4_typeC_long (b : (IsKilling.rootSystem H).Base) {n : ℕ}
    (ht : TauCeti.classifiedDynkinType b = .C n) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hlong : IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 2 * n ^ 2 + 2 - 3 * n ∧ k 1 = 2 * n - 2 ∧ k 2 = 1 ∧ k 3 = 0) ∧
    Module.finrank ℂ L = 2 * n ^ 2 + n ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ (2 * n ^ 2 + 2 - 3 * n) *
         MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (2 * n - 2) * MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp (ht ▸ TauCeti.valid_classifiedDynkinType b)
  have h1 : 3 * n ≤ 2 * n ^ 2 + 2 := (by nlinarith)
  have h2 : 4 * n ≤ 2 * n ^ 2 + 2 := (by nlinarith); have h3 : 2 ≤ 2 * n := by omega
  simpa only [pow_one, pow_zero, mul_one] using
    sl2_table1_common ht hx α (2 * n ^ 2 + 2 - 3 * n) (2 * n - 2) 1 0 (2 * n ^ 2 + n)
      (fun htv' j hiff ↦ by
        obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_C_long htv' (hiff.mp hlong)
        exact ⟨by rw [TauCeti.DynkinType.rank_C, m0]; zify [h1, h2]; linarith, m1, m2, m3⟩)
      (by zify [h1, h3]; linarith)

/-- **Theorem 5.4 & Table 1, row `Cₙ` short root (`3 ≤ n`)**:
multiplicities `(2n² + 10 - 7n, 4n - 8, 3, 0)`. -/
theorem thm5_4_typeC_short (b : (IsKilling.rootSystem H).Base) {n : ℕ}
    (ht : TauCeti.classifiedDynkinType b = .C n) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hshort : ¬ IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 2 * n ^ 2 + 10 - 7 * n ∧ k 1 = 4 * n - 8 ∧ k 2 = 3 ∧ k 3 = 0) ∧
    Module.finrank ℂ L = 2 * n ^ 2 + n ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ (2 * n ^ 2 + 10 - 7 * n) *
         MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (4 * n - 8) *
           MvPolynomial.sl2QuadPoly (4 : ℂ) ^ 3) := by
  have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp (ht ▸ TauCeti.valid_classifiedDynkinType b)
  have h1 : 7 * n ≤ 2 * n ^ 2 + 10 := (by nlinarith)
  have h2 : 8 * n ≤ 2 * n ^ 2 + 10 := (by nlinarith); have h3 : 8 ≤ 4 * n := by omega
  simpa only [pow_zero, mul_one] using
    sl2_table1_common ht hx α (2 * n ^ 2 + 10 - 7 * n) (4 * n - 8) 3 0 (2 * n ^ 2 + n)
      (fun htv' j hiff ↦ by
        obtain ⟨m0, m1, m2, m3⟩ :=
          TauCeti.DynkinType.pairingMult_C_short htv' (fun hj ↦ hshort (hiff.mpr hj))
        exact ⟨by rw [TauCeti.DynkinType.rank_C, m0]; zify [h1, h2]; linarith, m1, m2, m3⟩)
      (by zify [h1, h3]; linarith)

/-- **Table 1, row `Dₙ` (`4 ≤ n`)**: `(2n² + 14 - 9n, 4n - 8, 1, 0)`. -/
theorem table1_typeD (b : (IsKilling.rootSystem H).Base) {n : ℕ}
    (ht : TauCeti.classifiedDynkinType b = .D n) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) (α : H.root) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 2 * n ^ 2 + 14 - 9 * n ∧ k 1 = 4 * n - 8 ∧ k 2 = 1 ∧ k 3 = 0) ∧
    Module.finrank ℂ L = 2 * n ^ 2 - n ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ (2 * n ^ 2 + 14 - 9 * n) *
         MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (4 * n - 8) * MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp (ht ▸ TauCeti.valid_classifiedDynkinType b)
  have h0 : n ≤ 2 * n ^ 2 := (by nlinarith); have h3 : 8 ≤ 4 * n := by omega
  have h1 : 9 * n ≤ 2 * n ^ 2 + 14 := (by nlinarith); have h2 : 10 * n ≤ 2 * n ^ 2 + 14 := by
    nlinarith
  simpa only [pow_one, pow_zero, mul_one] using
    sl2_table1_common ht hx α (2 * n ^ 2 + 14 - 9 * n) (4 * n - 8) 1 0 (2 * n ^ 2 - n)
      (fun htv' j _ ↦ by
        obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_D htv' j
        exact ⟨by rw [TauCeti.DynkinType.rank_D, m0]; zify [h1, h2]; linarith, m1, m2, m3⟩)
      (by zify [h0, h1, h3]; linarith)

/-- **Table 1, row `G₂` long root**: repaired multiplicities `(4, 4, 1, 0)`, dimension `14`. -/
theorem table1_typeG2_long (b : (IsKilling.rootSystem H).Base)
    (ht : TauCeti.classifiedDynkinType b = .G2) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hlong : IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 4 ∧ k 1 = 4 ∧ k 2 = 1 ∧ k 3 = 0) ∧ Module.finrank ℂ L = 14 ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ 4 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 4 *
         MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  simpa only [pow_one, pow_zero, mul_one] using sl2_table1_common ht hx α 4 4 1 0 14
    (fun htv' j hiff ↦ by
      obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_G2_long htv' (hiff.mp hlong)
      rw [TauCeti.DynkinType.rank_G2, m0]; exact ⟨rfl, m1, m2, m3⟩) (by norm_num)

/-- **Table 1, row `G₂` short root**: repaired multiplicities `(4, 2, 1, 2)`, dimension `14`. -/
theorem table1_typeG2_short (b : (IsKilling.rootSystem H).Base)
    (ht : TauCeti.classifiedDynkinType b = .G2) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hshort : ¬ IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 4 ∧ k 1 = 2 ∧ k 2 = 1 ∧ k 3 = 2) ∧ Module.finrank ℂ L = 14 ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ 4 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 2 *
         MvPolynomial.sl2QuadPoly (4 : ℂ) * MvPolynomial.sl2QuadPoly (9 : ℂ) ^ 2) := by
  simpa only [pow_one] using sl2_table1_common ht hx α 4 2 1 2 14
    (fun htv' j hiff ↦ by
      obtain ⟨m0, m1, m2, m3⟩ :=
        TauCeti.DynkinType.pairingMult_G2_short htv' (fun hj ↦ hshort (hiff.mpr hj))
      rw [TauCeti.DynkinType.rank_G2, m0]; exact ⟨rfl, m1, m2, m3⟩) (by norm_num)

/-- **Table 1, row `F₄` long root**: repaired multiplicities `(22, 14, 1, 0)`, dimension `52`. -/
theorem table1_typeF4_long (b : (IsKilling.rootSystem H).Base)
    (ht : TauCeti.classifiedDynkinType b = .F4) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hlong : IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 22 ∧ k 1 = 14 ∧ k 2 = 1 ∧ k 3 = 0) ∧ Module.finrank ℂ L = 52 ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ 22 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 14 *
         MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  simpa only [pow_one, pow_zero, mul_one] using sl2_table1_common ht hx α 22 14 1 0 52
    (fun htv' j hiff ↦ by
      obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_F4_long htv' (hiff.mp hlong)
      rw [TauCeti.DynkinType.rank_F4, m0]; exact ⟨rfl, m1, m2, m3⟩) (by norm_num)

/-- **Table 1, row `F₄` short root**: repaired multiplicities `(22, 8, 7, 0)`, dimension `52`. -/
theorem table1_typeF4_short (b : (IsKilling.rootSystem H).Base)
    (ht : TauCeti.classifiedDynkinType b = .F4) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) {α : H.root} (hshort : ¬ IsLongRoot (H := H) α) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 22 ∧ k 1 = 8 ∧ k 2 = 7 ∧ k 3 = 0) ∧ Module.finrank ℂ L = 52 ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ 22 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 8 *
         MvPolynomial.sl2QuadPoly (4 : ℂ) ^ 7) := by
  simpa only [pow_zero, mul_one] using sl2_table1_common ht hx α 22 8 7 0 52
    (fun htv' j hiff ↦ by
      obtain ⟨m0, m1, m2, m3⟩ :=
        TauCeti.DynkinType.pairingMult_F4_short htv' (fun hj ↦ hshort (hiff.mpr hj))
      rw [TauCeti.DynkinType.rank_F4, m0]; exact ⟨rfl, m1, m2, m3⟩) (by norm_num)

/-- **Table 1, row `E₆`**: repaired multiplicities `(36, 20, 1, 0)`, dimension `78`. -/
theorem table1_typeE6 (b : (IsKilling.rootSystem H).Base)
    (ht : TauCeti.classifiedDynkinType b = .E6) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) (α : H.root) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 36 ∧ k 1 = 20 ∧ k 2 = 1 ∧ k 3 = 0) ∧ Module.finrank ℂ L = 78 ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ 36 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 20 *
         MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  simpa only [pow_one, pow_zero, mul_one] using sl2_table1_common ht hx α 36 20 1 0 78
    (fun htv' j _ ↦ by
      obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_E6 htv' j
      rw [TauCeti.DynkinType.rank_E6, m0]; exact ⟨rfl, m1, m2, m3⟩) (by norm_num)

/-- **Table 1, row `E₇`**: repaired multiplicities `(67, 32, 1, 0)`, dimension `133`. -/
theorem table1_typeE7 (b : (IsKilling.rootSystem H).Base)
    (ht : TauCeti.classifiedDynkinType b = .E7) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) (α : H.root) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 67 ∧ k 1 = 32 ∧ k 2 = 1 ∧ k 3 = 0) ∧ Module.finrank ℂ L = 133 ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ 67 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 32 *
         MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  simpa only [pow_one, pow_zero, mul_one] using sl2_table1_common ht hx α 67 32 1 0 133
    (fun htv' j _ ↦ by
      obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_E7 htv' j
      rw [TauCeti.DynkinType.rank_E7, m0]; exact ⟨rfl, m1, m2, m3⟩) (by norm_num)

/-- **Table 1, row `E₈`**: repaired multiplicities `(134, 56, 1, 0)`, dimension `248`. -/
theorem table1_typeE8 (b : (IsKilling.rootSystem H).Base)
    (ht : TauCeti.classifiedDynkinType b = .E8) {x : Weight ℂ H L → L}
    (hx : TauCeti.IsSl2System x) (α : H.root) :
    let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
    let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
      ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
    (k 0 = 134 ∧ k 1 = 56 ∧ k 2 = 1 ∧ k 3 = 0) ∧ Module.finrank ℂ L = 248 ∧
    (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) =
       MvPolynomial.X none ^ 134 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 56 *
         MvPolynomial.sl2QuadPoly (4 : ℂ)) := by
  simpa only [pow_one, pow_zero, mul_one] using sl2_table1_common ht hx α 134 56 1 0 248
    (fun htv' j _ ↦ by
      obtain ⟨m0, m1, m2, m3⟩ := TauCeti.DynkinType.pairingMult_E8 htv' j
      rw [TauCeti.DynkinType.rank_E8, m0]; exact ⟨rfl, m1, m2, m3⟩) (by norm_num)

end Table1General

end Papers.arxiv_2211_00979
