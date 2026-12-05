/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua E. Ducey, Colby J. Sherwood, "A
   representation-theoretic computation of the rank of $1$-intersection incidence matrices:
   $2$-subsets vs. $n$-subsets", arXiv:2205.04660, https://arxiv.org/abs/2205.04660, DOI:
   https://doi.org/10.1080/00927872.2025.2539431. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.JamesSubmodule
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SpechtSeries
public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2205_04660.IncidenceMatrix
public import Papers.arxiv_2205_04660.PolytabloidMaps

import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.OrthogonalTwo
import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SimpleHead
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Papers.arxiv_2205_04660.ImageFiltration

/-!
# Characteristic-2 Analysis of $W_{2,n}^1(m)$

This module formalizes Section 4.3 of Ducey and Sherwood (arXiv:2205.04660), computing the rank
of the $1$-intersection incidence matrix $W_{2,n}^1(m)$ over any field `F` of characteristic $2$
for `2 ≤ n` and `2 * n ≤ m`:

1. **Kernel containment**: in characteristic $2$, $\rho_{n,2}$ annihilates every $2$-polytabloid
   and the filtration step $S^{(m-n,2),(m-n,n)}$.
2. **Image of $\psi_{n,1}$**: over any field `F` with `1 ≤ n` and `2 * n ≤ m`, the image of
   $\psi_{n,1} : M^{(m-n,n)} \to M^{(m-1,1)}$ always contains $S^{(m-1,1)}$; it equals
   $S^{(m-1,1)}$ when `(n : F) = 0` and equals the entire permutation module $M^{(m-1,1)}$ when
   `(n : F) ≠ 0`.
3. **Subcase $m$ even, $n$ even**: $\mathrm{im}(\rho_{n,2}) \cong D^{(m-1,1)}$ and
   $\mathrm{rank}_F(W_{2,n}^1(m)) = m - 2$.
4. **Subcase $m$ even, $n$ odd**: $\mathrm{im}(\rho_{n,2}) = \mathrm{im}(\psi_{1,2}^{\uparrow})$
   and $\mathrm{rank}_F(W_{2,n}^1(m)) = m - 1$.
5. **Subcase $m$ odd**: $\mathrm{im}(\rho_{n,2}) \cong D^{(m-1,1)}$ and
   $\mathrm{rank}_F(W_{2,n}^1(m)) = m - 1$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04660.oneIntersectionHom_twoRowPrefixPolytabloid_two_eq_zero_of_charTwo`,
  `Papers.arxiv_2205_04660.spechtFiltration_two_le_ker_oneIntersectionHom_of_charTwo`:
  characteristic-$2$ vanishing of $\rho_{n,2}$ on $2$-polytabloids and on
  `twoRowSpechtFiltration F hn 2`.
* `Papers.arxiv_2205_04660.twoRowSpechtSubrep_one_le_range_twoRowInclusionHom`,
  `Papers.arxiv_2205_04660.range_twoRowInclusionHom_n_one_of_even`,
  `Papers.arxiv_2205_04660.range_twoRowInclusionHom_n_one_of_odd`:
  exact identification of `im(ψ_{n,1})` inside `M^{(m-1, 1)}`.
* `Papers.arxiv_2205_04660.range_oneIntersectionHom_equiv_simpleHead_charTwo_even_even`,
  `Papers.arxiv_2205_04660.rank_W2n1_charTwo_even_even`:
  `im(ρ_{n,2}) ≅ D^{(m-1, 1)}` and rank `m - 2` when `ringChar F = 2`, `Even m`, `Even n`.
* `Papers.arxiv_2205_04660.rank_W2n1_charTwo_even_odd`:
  rank `m - 1` when `ringChar F = 2`, `Even m`, `Odd n`.
* `Papers.arxiv_2205_04660.range_oneIntersectionHom_equiv_simpleHead_charTwo_odd`,
  `Papers.arxiv_2205_04660.rank_W2n1_charTwo_odd`:
  `im(ρ_{n,2}) ≅ D^{(m-1, 1)}` and rank `m - 1` when `ringChar F = 2` and `Odd m`.

## Source correspondence

Formalizes Section 4.3 (`Case: char F = 2`, Subcases `$m$ even` with `$n$ even` / `$n$ odd`, and
`$m$ odd`) from `main.tex` (arXiv:2205.04660).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04660

open TauCeti SymmetricGroup
open scoped SymmetricGroup

/-! ### Private characteristic-2 and representation helpers -/

section PrivateHelpers

private theorem two_eq_zero_of_ringChar_eq_two (F : Type*) [Field F] (hchar : ringChar F = 2) :
    (2 : F) = 0 := by
  have hspec := ringChar.spec F 2
  rw [hchar] at hspec
  exact hspec.mpr (dvd_refl 2)

private theorem cast_eq_zero_of_even (F : Type*) [Field F] (h2 : (2 : F) = 0) {k : ℕ}
    (hk : Even k) : (k : F) = 0 := by
  obtain ⟨r, rfl⟩ := hk
  rw [Nat.cast_add, ← two_mul, h2, zero_mul]

private theorem cast_ne_zero_of_odd (F : Type*) [Field F] (h2 : (2 : F) = 0) {k : ℕ}
    (hk : Odd k) : (k : F) ≠ 0 := by
  obtain ⟨r, rfl⟩ := hk
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
  exact one_ne_zero

private theorem twoRowSpechtSubrep_one_eq_ker (F : Type*) [Field F] {m : ℕ} (hm1 : 2 * 1 ≤ m) :
    twoRowSpechtSubrep F hm1 = (twoRowInclusionHom F hm1 (by omega : 2 * 0 ≤ m)).ker := by
  have hker := ker_twoRowInclusionHom_inf_spechtFiltration F hm1 (by omega : 0 + 1 ≤ 1)
  rw [twoRowSpechtFiltration_zero, inf_top_eq] at hker
  rw [twoRowSpechtSubrep_def, ← hker]

private theorem twoRowPolytabloid_zero_eq_allOnesPermVec (F : Type*) [Field F] {m : ℕ}
    (hm0 : 2 * 0 ≤ m)
    (u : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m 0 hm0))) :
    twoRowPolytabloid F hm0 u = allOnesPermVec F hm0 := by
  rw [← twoRowPrefixPolytabloid_self F hm0 u, twoRowPrefixPolytabloid_zero F hm0 u,
    allOnesPermVec_zero_eq_single_empty F hm0]
  congr 2
  exact Subtype.ext (Finset.card_eq_zero.mp (twoRowSecondRow hm0 u).2)

private theorem twoRowInclusionHom_one_zero_comp_n_one_single (F : Type*) [Field F] {m n : ℕ}
    (hn1 : 1 ≤ n) (hn : 2 * n ≤ m) (hm1 : 2 * 1 ≤ m) (hm0 : 2 * 0 ≤ m)
    (q : Equiv.Perm (Fin m) ⧸ youngSubgroup (Nat.Partition.twoRow m n hn)) :
    twoRowInclusionHom F hm1 hm0 (twoRowInclusionHom F hn hm1 (MonoidAlgebra.single q (1 : F))) =
      (n : F) • allOnesPermVec F hm0 := by
  let T := twoRowTabloidEquivFinset m n hn q
  let t := buildTwoRowTableau hn (Nat.zero_le n) Fin.elim0 Fin.elim0
    (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) T (fun r ↦ Fin.elim0 r)
  have hrow : twoRowSecondRow hn t = T :=
    buildTwoRowTableau_secondRow hn (Nat.zero_le n) Fin.elim0 Fin.elim0
      (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) T (fun r ↦ Fin.elim0 r)
  have hsingle : MonoidAlgebra.single q (1 : F) = twoRowPrefixPolytabloid F hn t 0 := by
    apply (twoRowPermutationModuleEquiv F m n hn).toLinearEquiv.injective
    rw [twoRowPrefixPolytabloid_zero, LinearEquiv.apply_symm_apply, hrow]
    exact twoRowPermutationModuleEquiv_single F m n hn q 1
  rw [hsingle, twoRowInclusionHom_comp_twoRowPrefixPolytabloid F (Nat.zero_le 1) hn1 hn hm1 hm0 t,
    twoRowPolytabloid_zero_eq_allOnesPermVec F hm0]
  simp

private theorem range_oneIntersectionHom_eq_map_of_charTwo (F : Type*) [Field F]
    (h2 : (2 : F) = 0) {m n : ℕ} (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) :
    (oneIntersectionHom F hn hm2).range.toSubmodule =
      (twoRowInclusionHom F hn (by omega : 2 * 1 ≤ m)).range.toSubmodule.map
        (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) hm2).toLinearMap := by
  have hm1 : 2 * 1 ≤ m := by omega
  change LinearMap.range (oneIntersectionHom F hn hm2).toLinearMap =
    (LinearMap.range (twoRowInclusionHom F hn hm1).toLinearMap).map
      (twoRowUpInclusionHom F hm1 hm2).toLinearMap
  rw [← LinearMap.range_comp]
  have hlin : (oneIntersectionHom F hn hm2).toLinearMap =
      (twoRowUpInclusionHom F hm1 hm2).toLinearMap.comp
        (twoRowInclusionHom F hn hm1).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hcomp := congrArg (fun f ↦ f v) (oneIntersectionHom_eq_comp_of_charTwo F h2 hn hm2)
    exact hcomp
  rw [hlin]

private noncomputable def rangeEquivSimpleHeadOfMapSpecht (F : Type*) [Field F]
    (h2 : (2 : F) = 0) {m n : ℕ} (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m)
    (hmap : (oneIntersectionHom F hn hm2).range.toSubmodule =
      (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)).toSubmodule.map
        (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) hm2).toLinearMap)
    (hrad : (allOnesSubrep F (by omega : 2 * 1 ≤ m)).toSubmodule.comap
        (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)).toSubmodule.subtype =
      (twoRowSpechtRadical F (by omega : 2 * 1 < m)).toSubmodule) :
    Representation.Equiv
      (oneIntersectionHom F hn hm2).range.toRepresentation
      (twoRowSimpleHead F (by omega : 2 * 1 < m)) := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm1_lt : 2 * 1 < m := by omega
  let ψ : (twoRowSpechtSubrep F hm1).toSubmodule →ₗ[F]
      (oneIntersectionHom F hn hm2).range.toSubmodule :=
    LinearMap.codRestrict (oneIntersectionHom F hn hm2).range.toSubmodule
      ((twoRowUpInclusionHom F hm1 hm2).toLinearMap.domRestrict
        (twoRowSpechtSubrep F hm1).toSubmodule) fun v ↦ by
          change twoRowUpInclusionHom F hm1 hm2 v.1 ∈
            (oneIntersectionHom F hn hm2).range.toSubmodule
          rw [hmap]
          exact Submodule.mem_map_of_mem v.2
  have hsurj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rw [hmap] at hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.ker ψ = (twoRowSpechtRadical F hm1_lt).toSubmodule := by
    rw [← hrad]
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.mem_comap]
    change twoRowUpInclusionHom F hm1 hm2 x = 0 ↔ x ∈ allOnesSubrep F hm1
    have hker2 := ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2
    change x ∈ (twoRowUpInclusionHom F hm1 hm2).ker ↔ x ∈ allOnesSubrep F hm1
    rw [hker2]
  let qEquiv :
      ((twoRowSpechtSubrep F hm1).toSubmodule ⧸ (twoRowSpechtRadical F hm1_lt).toSubmodule) ≃ₗ[F]
        (oneIntersectionHom F hn hm2).range.toSubmodule :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)
  refine (Representation.Equiv.mk qEquiv fun σ ↦ ?_).symm
  apply LinearMap.ext
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := (twoRowSpechtRadical F hm1_lt).toSubmodule) q
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twoRowSimpleHead_apply_mk]
  apply Subtype.ext
  have h1 : (qEquiv (Submodule.Quotient.mk
      ((twoRowSpechtSubrep F hm1).toRepresentation σ ⟨x, hx⟩))).1 =
      twoRowUpInclusionHom F hm1 hm2
        ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ x) := rfl
  have h2' : ((oneIntersectionHom F hn hm2).range.toRepresentation σ
      (qEquiv (Submodule.Quotient.mk ⟨x, hx⟩))).1 =
      (permutationModule (R := F) (Nat.Partition.twoRow m 2 hm2)).ρ σ
        (twoRowUpInclusionHom F hm1 hm2 x) := rfl
  exact h1.trans ((LinearMap.congr_fun ((twoRowUpInclusionHom F hm1 hm2).isIntertwining' σ) x).trans
    h2'.symm)

end PrivateHelpers

/-! ### Section 1: Kernel containment in characteristic $2$ (§4.3) -/

section KernelContainment

/-- In characteristic $2$ (`(2 : F) = 0`), $\rho_{n,2}$ annihilates every $2$-polytabloid
`e_t^2` (directly from Lemma 3.1, Part (3)). -/
theorem oneIntersectionHom_twoRowPrefixPolytabloid_two_eq_zero_of_charTwo
    (F : Type*) [Field F] (h2 : (2 : F) = 0) {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    oneIntersectionHom F hn hm2 (twoRowPrefixPolytabloid F hn t 2) = 0 := by
  have h := lem_maps1_part3 F hn2 hn hm2 t
  exact h.trans (by rw [h2, zero_smul])

/-- **Kernel containment (§4.3)**: in characteristic $2$ (`(2 : F) = 0`), the filtration step
`twoRowSpechtFiltration F hn 2` is contained in `ker(ρ_{n,2})`. -/
theorem spechtFiltration_two_le_ker_oneIntersectionHom_of_charTwo
    (F : Type*) [Field F] (h2 : (2 : F) = 0) {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) :
    twoRowSpechtFiltration F hn 2 ≤ (oneIntersectionHom F hn hm2).ker := by
  let hm1 : 2 * 1 ≤ m := by omega
  intro v hv
  have hcomp := congrArg (fun f ↦ f v) (oneIntersectionHom_eq_comp_of_charTwo F h2 hn hm2)
  have hv1 : twoRowInclusionHom F hn hm1 v = 0 :=
    twoRowSpechtFiltration_succ_le_ker F hn (by omega : 1 + 1 ≤ n) hv
  change oneIntersectionHom F hn hm2 v = 0
  rw [hcomp, Representation.IntertwiningMap.comp_apply, hv1, map_zero]

end KernelContainment

/-! ### Section 2: Image of $\psi_{n,1}$ (§4.3) -/

section ImageInclusion

/-- Over any field `F` with `1 ≤ n` and `2 * n ≤ m`, the image of
$\psi_{n,1} : M^{(m-n, n)} \to M^{(m-1, 1)}$ contains the Specht module $S^{(m-1, 1)}$. -/
theorem twoRowSpechtSubrep_one_le_range_twoRowInclusionHom
    (F : Type*) [Field F] {m n : ℕ} (hn1 : 1 ≤ n) (hn : 2 * n ≤ m) (hm1 : 2 * 1 ≤ m) :
    twoRowSpechtSubrep F hm1 ≤ (twoRowInclusionHom F hn hm1).range := by
  change (twoRowSpechtSubrep F hm1).toSubmodule ≤
    LinearMap.range (twoRowInclusionHom F hn hm1).toLinearMap
  rw [← map_spechtFiltration_twoRowInclusionHom F hn hn1]
  rintro _ ⟨v, _, rfl⟩
  exact ⟨v, rfl⟩

/-- When `(n : F) = 0` (in particular, `Even n` in characteristic $2$), the image of
$\psi_{n,1} : M^{(m-n, n)} \to M^{(m-1, 1)}$ equals $S^{(m-1, 1)}$. -/
theorem range_twoRowInclusionHom_n_one_of_even
    (F : Type*) [Field F] {m n : ℕ} (hn1 : 1 ≤ n) (hn : 2 * n ≤ m) (hm1 : 2 * 1 ≤ m)
    (hn0 : (n : F) = 0) :
    (twoRowInclusionHom F hn hm1).range = twoRowSpechtSubrep F hm1 := by
  have hm0 : 2 * 0 ≤ m := by omega
  apply le_antisymm _ (twoRowSpechtSubrep_one_le_range_twoRowInclusionHom F hn1 hn hm1)
  rw [twoRowSpechtSubrep_one_eq_ker F hm1]
  rintro _ ⟨v, rfl⟩
  change twoRowInclusionHom F hm1 hm0 (twoRowInclusionHom F hn hm1 v) = 0
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul,
      twoRowInclusionHom_one_zero_comp_n_one_single F hn1 hn hm1 hm0 q, hn0, zero_smul, smul_zero]

/-- When `(n : F) ≠ 0` (in particular, `Odd n` in characteristic $2$), the inclusion map
$\psi_{n,1} : M^{(m-n, n)} \to M^{(m-1, 1)}$ is surjective (`range = ⊤`). -/
theorem range_twoRowInclusionHom_n_one_of_odd
    (F : Type*) [Field F] {m n : ℕ} (hn1 : 1 ≤ n) (hn : 2 * n ≤ m) (hm1 : 2 * 1 ≤ m)
    (hn0 : (n : F) ≠ 0) :
    (twoRowInclusionHom F hn hm1).range = ⊤ := by
  have hm0 : 2 * 0 ≤ m := by omega
  have hle := twoRowSpechtSubrep_one_le_range_twoRowInclusionHom F hn1 hn hm1
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))
  have hnot_mem : twoRowInclusionHom F hn hm1 (twoRowPrefixPolytabloid F hn t 0) ∉
      twoRowSpechtSubrep F hm1 := by
    rw [twoRowSpechtSubrep_one_eq_ker F hm1]
    change twoRowInclusionHom F hm1 hm0
      (twoRowInclusionHom F hn hm1 (twoRowPrefixPolytabloid F hn t 0)) ≠ 0
    rw [twoRowInclusionHom_comp_twoRowPrefixPolytabloid F (Nat.zero_le 1) hn1 hn hm1 hm0 t,
      twoRowPolytabloid_zero_eq_allOnesPermVec F hm0]
    simp only [Nat.sub_zero, Nat.choose_one_right]
    exact smul_ne_zero hn0 (allOnesPermVec_ne_zero F hm0)
  have hlt : (twoRowSpechtSubrep F hm1).toSubmodule <
      (twoRowInclusionHom F hn hm1).range.toSubmodule :=
    lt_of_le_of_ne hle fun heq ↦ hnot_mem (by
      rw [← Subrepresentation.mem_toSubmodule, heq]
      exact ⟨twoRowPrefixPolytabloid F hn t 0, rfl⟩)
  have hfin_lt : Module.finrank F (twoRowSpechtSubrep F hm1).toSubmodule <
      Module.finrank F (twoRowInclusionHom F hn hm1).range.toSubmodule :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_le : Module.finrank F (twoRowInclusionHom F hn hm1).range.toSubmodule ≤
      Module.finrank F (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V :=
    Submodule.finrank_le _
  have hdim_S : Module.finrank F (twoRowSpechtSubrep F hm1).toSubmodule = m - 1 := by
    rw [finrank_twoRowSpechtSubrep F hm1]
    simp
  have hdim_M : Module.finrank F
      (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V = m := by
    rw [finrank_permutationModule_twoRow F m 1 hm1, Nat.choose_one_right]
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_top]
  exact Submodule.eq_top_of_finrank_eq (by omega)

end ImageInclusion

/-! ### Section 3: Subcase 4.3.1a (`char F = 2`, `m` even, `n` even) -/

section CharTwoEvenEven

/-- **Subcase 4.3.1a (module structure)**: when `ringChar F = 2`, `Even m`, and `Even n`
(`2 ≤ n`, `2 * n ≤ m`), $\mathrm{im}(\rho_{n,2}) \cong D^{(m-1, 1)}$. -/
theorem range_oneIntersectionHom_equiv_simpleHead_charTwo_even_even
    (F : Type*) [Field F] (hchar : ringChar F = 2) {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm_even : Even m) (hn_even : Even n) :
    Nonempty (Representation.Equiv
      (oneIntersectionHom F hn hm2).range.toRepresentation
      (twoRowSimpleHead F (by omega : 2 * 1 < m))) := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two F hchar
  have hm0 : (m : F) = 0 := cast_eq_zero_of_even F h2 hm_even
  have hn0 : (n : F) = 0 := cast_eq_zero_of_even F h2 hn_even
  have hm1 : 2 * 1 ≤ m := by omega
  have hmap : (oneIntersectionHom F hn hm2).range.toSubmodule =
      (twoRowSpechtSubrep F hm1).toSubmodule.map (twoRowUpInclusionHom F hm1 hm2).toLinearMap := by
    rw [range_oneIntersectionHom_eq_map_of_charTwo F h2 hn hm2,
      range_twoRowInclusionHom_n_one_of_even F (by omega) hn hm1 hn0]
  exact ⟨rangeEquivSimpleHeadOfMapSpecht F h2 hn hm2 hmap
    (twoRowSpechtRadical_one_eq_allOnes F (by omega) hm0).symm⟩

/-- **Subcase 4.3.1a (rank)**: when `ringChar F = 2`, `Even m`, and `Even n`
(`2 ≤ n`, `2 * n ≤ m`), the rank of $W_{2,n}^1(m)$ over `F` is `m - 2`. -/
theorem rank_W2n1_charTwo_even_even
    (F : Type*) [Field F] (hchar : ringChar F = 2) {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm_even : Even m) (hn_even : Even n) :
    (subsetIntersectionMatrix F m 2 n 1).rank = m - 2 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two F hchar
  have hm0 : (m : F) = 0 := cast_eq_zero_of_even F h2 hm_even
  have hm2 : 2 * 2 ≤ m := by omega
  have hm1 : 2 * 1 ≤ m := by omega
  have hm1_lt : 2 * 1 < m := by omega
  obtain ⟨e⟩ :=
    range_oneIntersectionHom_equiv_simpleHead_charTwo_even_even F hchar hn2 hn hm2 hm_even hn_even
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1, ← oneIntersectionHom_def]
  change Module.finrank F (oneIntersectionHom F hn hm2).range.toSubmodule = m - 2
  rw [LinearEquiv.finrank_eq e.toLinearEquiv]
  have hrad := twoRowSpechtRadical_one_eq_allOnes F (by omega) hm0
  have hq : Module.finrank F
      ((twoRowSpechtSubrep F hm1).toSubmodule ⧸ (twoRowSpechtRadical F hm1_lt).toSubmodule) =
      Module.finrank F ((twoRowSpechtSubrep F hm1).toSubmodule ⧸
        ((allOnesSubrep F hm1).toSubmodule.comap (twoRowSpechtSubrep F hm1).toSubmodule.subtype)) :=
    LinearEquiv.finrank_eq (Submodule.quotEquivOfEq _ _ hrad)
  rw [hq]
  exact (finrank_and_isIrreducible_simpleHead_one_of_cast_eq_zero F (by omega) hm0).1

end CharTwoEvenEven

/-! ### Section 4: Subcase 4.3.1b (`char F = 2`, `m` even, `n` odd) -/

section CharTwoEvenOdd

/-- **Subcase 4.3.1b (rank)**: when `ringChar F = 2`, `Even m`, and `Odd n`
(`2 ≤ n`, `2 * n ≤ m`), the rank of $W_{2,n}^1(m)$ over `F` is `m - 1`. -/
theorem rank_W2n1_charTwo_even_odd
    (F : Type*) [Field F] (hchar : ringChar F = 2) {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm_even : Even m) (hn_odd : Odd n) :
    (subsetIntersectionMatrix F m 2 n 1).rank = m - 1 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two F hchar
  have hm0 : (m : F) = 0 := cast_eq_zero_of_even F h2 hm_even
  have hn0 : (n : F) ≠ 0 := cast_ne_zero_of_odd F h2 hn_odd
  have hm2 : 2 * 2 ≤ m := by omega
  have hm1 : 2 * 1 ≤ m := by omega
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1, ← oneIntersectionHom_def]
  change Module.finrank F (oneIntersectionHom F hn hm2).range.toSubmodule = m - 1
  rw [range_oneIntersectionHom_eq_map_of_charTwo F h2 hn hm2,
    range_twoRowInclusionHom_n_one_of_odd F (by omega) hn hm1 hn0,
    Subrepresentation.toSubmodule_top, Submodule.map_top]
  have hsub : (allOnesSubrep F hm1).toSubmodule ≤ (twoRowSpechtSubrep F hm1).toSubmodule := by
    rw [allOnesSubrep_toSubmodule, Submodule.span_singleton_le_iff_mem]
    exact (allOnesPermVec_mem_spechtSubrep_one_iff F (by omega)).mpr hm0
  let onesInSpecht : Submodule F (twoRowSpechtSubrep F hm1).toSubmodule :=
    (allOnesSubrep F hm1).toSubmodule.comap (twoRowSpechtSubrep F hm1).toSubmodule.subtype
  have hquot_D1 :
      Module.finrank F ((twoRowSpechtSubrep F hm1).toSubmodule ⧸ onesInSpecht) = m - 2 :=
    (finrank_and_isIrreducible_simpleHead_one_of_cast_eq_zero F (by omega) hm0).1
  have hmap_ones : onesInSpecht.map (twoRowSpechtSubrep F hm1).toSubmodule.subtype =
      (allOnesSubrep F hm1).toSubmodule :=
    Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hsub)
  have hker_dim :
      Module.finrank F (LinearMap.ker (twoRowUpInclusionHom F hm1 hm2).toLinearMap) =
        Module.finrank F onesInSpecht := by
    change Module.finrank F (twoRowUpInclusionHom F hm1 hm2).ker.toSubmodule = _
    rw [ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2, ← hmap_ones,
      Submodule.finrank_map_subtype_eq]
  have hspecht_split := Submodule.finrank_quotient_add_finrank onesInSpecht
  have hspecht_dim : Module.finrank F (twoRowSpechtSubrep F hm1).toSubmodule = m - 1 := by
    rw [finrank_twoRowSpechtSubrep F hm1]; simp
  have hdim_M : Module.finrank F
      (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V = m := by
    rw [finrank_permutationModule_twoRow F m 1 hm1, Nat.choose_one_right]
  have hrn := LinearMap.finrank_range_add_finrank_ker (twoRowUpInclusionHom F hm1 hm2).toLinearMap
  omega

end CharTwoEvenOdd

/-! ### Section 5: Subcase 4.3.2 (`char F = 2`, `m` odd) -/

section CharTwoOdd

/-- **Subcase 4.3.2 (module structure)**: when `ringChar F = 2` and `Odd m`
(`2 ≤ n`, `2 * n ≤ m`), $\mathrm{im}(\rho_{n,2}) \cong D^{(m-1, 1)}$. -/
theorem range_oneIntersectionHom_equiv_simpleHead_charTwo_odd
    (F : Type*) [Field F] (hchar : ringChar F = 2) {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm_odd : Odd m) :
    Nonempty (Representation.Equiv
      (oneIntersectionHom F hn hm2).range.toRepresentation
      (twoRowSimpleHead F (by omega : 2 * 1 < m))) := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two F hchar
  have hm0 : (m : F) ≠ 0 := cast_ne_zero_of_odd F h2 hm_odd
  have hm1 : 2 * 1 ≤ m := by omega
  have hcompl := isCompl_allOnesSubrep_spechtSubrep_of_cast_ne_zero F (by omega) hm0
  have hmap_top : (⊤ : Submodule F _).map (twoRowUpInclusionHom F hm1 hm2).toLinearMap =
      (twoRowSpechtSubrep F hm1).toSubmodule.map (twoRowUpInclusionHom F hm1 hm2).toLinearMap := by
    have hsup : (⊤ : Submodule F _) =
        (allOnesSubrep F hm1).toSubmodule ⊔ (twoRowSpechtSubrep F hm1).toSubmodule := by
      rw [← Subrepresentation.toSubmodule_sup, hcompl.sup_eq_top, Subrepresentation.toSubmodule_top]
    rw [hsup, Submodule.map_sup]
    have hkill : (allOnesSubrep F hm1).toSubmodule.map
        (twoRowUpInclusionHom F hm1 hm2).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      have hker : x ∈ (twoRowUpInclusionHom F hm1 hm2).ker := by
        rw [ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2]
        exact hx
      exact hker
    rw [hkill, bot_sup_eq]
  have hmap : (oneIntersectionHom F hn hm2).range.toSubmodule =
      (twoRowSpechtSubrep F hm1).toSubmodule.map (twoRowUpInclusionHom F hm1 hm2).toLinearMap := by
    rw [range_oneIntersectionHom_eq_map_of_charTwo F h2 hn hm2]
    apply le_antisymm
    · rw [← hmap_top]
      exact Submodule.map_mono le_top
    · exact Submodule.map_mono
        (twoRowSpechtSubrep_one_le_range_twoRowInclusionHom F (by omega) hn hm1)
  have hrad : (allOnesSubrep F hm1).toSubmodule.comap
        (twoRowSpechtSubrep F hm1).toSubmodule.subtype =
      (twoRowSpechtRadical F (by omega : 2 * 1 < m)).toSubmodule := by
    rw [twoRowSpechtRadical_one_eq_bot F (by omega) hm0, Subrepresentation.toSubmodule_bot]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    constructor
    · intro hx1
      have hinf : x ∈ (allOnesSubrep F hm1 ⊓ twoRowSpechtSubrep F hm1) := ⟨hx1, hx⟩
      rw [hcompl.disjoint.eq_bot] at hinf
      exact (Submodule.mem_bot F).mp hinf
    · rintro rfl
      exact Submodule.zero_mem _
  exact ⟨rangeEquivSimpleHeadOfMapSpecht F h2 hn hm2 hmap hrad⟩

/-- **Subcase 4.3.2 (rank)**: when `ringChar F = 2` and `Odd m` (`2 ≤ n`, `2 * n ≤ m`),
the rank of $W_{2,n}^1(m)$ over `F` is `m - 1`. -/
theorem rank_W2n1_charTwo_odd
    (F : Type*) [Field F] (hchar : ringChar F = 2) {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm_odd : Odd m) :
    (subsetIntersectionMatrix F m 2 n 1).rank = m - 1 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two F hchar
  have hm0 : (m : F) ≠ 0 := cast_ne_zero_of_odd F h2 hm_odd
  have hm2 : 2 * 2 ≤ m := by omega
  have hm1 : 2 * 1 ≤ m := by omega
  have hm1_lt : 2 * 1 < m := by omega
  obtain ⟨e⟩ := range_oneIntersectionHom_equiv_simpleHead_charTwo_odd F hchar hn2 hn hm2 hm_odd
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1, ← oneIntersectionHom_def]
  change Module.finrank F (oneIntersectionHom F hn hm2).range.toSubmodule = m - 1
  rw [LinearEquiv.finrank_eq e.toLinearEquiv]
  have hbot : (twoRowSpechtRadical F hm1_lt).toSubmodule = ⊥ := by
    rw [twoRowSpechtRadical_one_eq_bot F (by omega) hm0, Subrepresentation.toSubmodule_bot]
  rw [LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot _ hbot), finrank_twoRowSpechtSubrep F hm1]
  simp

end CharTwoOdd

end Papers.arxiv_2205_04660
