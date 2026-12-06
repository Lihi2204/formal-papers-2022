module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.UnitaryCore

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Four

/-!
# $U_6(2)$ Transvection Chain Neighbors and Linear-Dependence Obstruction

This module re-exports `Papers.arxiv_2203_10801.UnitaryCore` (Propositions 3 and 8 over
$\mathbb{F}_4$) and establishes the $U_6(2)$ 5-chain and 6-chain extension classifications used
in Proposition 9 and Lemma 5 of `arXiv:2203.10801v1`.

## Main declarations

- `IsLinearlyIndependentUnitaryChain`, `isLinearlyIndependentUnitaryChain_castSucc`,
  `isLinearlyIndependentUnitaryChain_of_snoc`
- `unitaryF4_six_fiveChain_neighbor_card`
- `exists_unitaryF4_six_fiveChain_no_prepend`
- `unitaryF4_six_sixChain_unique_prepend`
- `unitaryF4_six_sixChain_unique_append`

## Implementation notes

- `main.tex:257`: `2` left-extending transpositions for a 5-chain in $U_6(2)$ requires
  $\mathbb{F}_4$-linear independence (`unitaryF4_six_fiveChain_neighbor_card` vs.
  `exists_unitaryF4_six_fiveChain_no_prepend`).
-/

public section

namespace Papers.arxiv_2203_10801

section UnitaryF4

/-! ### $U_6(2)$ chain-neighbor lemmas and linear-dependence counterexample -/

/-- Whether a unitary transvection chain `c : Fin m → U_n(2)` has $\mathbb{F}_4$-linearly
independent isotropic centers. -/
@[expose] def IsLinearlyIndependentUnitaryChain (n : ℕ) {m : ℕ}
    (c : Fin m → (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup) : Prop :=
  ∃ (v : Fin m → (Fin n → GaloisField 2 2))
    (hv_iso : ∀ i, LinearMap.stdHermitianFormF4 n (v i) (v i) = 0),
    LinearIndependent (GaloisField 2 2) v ∧
    (∀ i, v i ≠ 0) ∧
    (∀ i, (c i : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
      LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) (v i) 1 (hv_iso i))

/-- By Lemma 3 (`small`), the proper initial segment `fun i : Fin m ↦ c i.castSucc` of any
`(m + 1)`-chain in $U_n(2)$ has linearly independent centers. -/
theorem isLinearlyIndependentUnitaryChain_castSucc {n m : ℕ}
    {c : Fin (m + 1) → (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup}
    (hc : IsTranspositionChain (unitaryTransvectionSet n) c) :
    IsLinearlyIndependentUnitaryChain n (fun i : Fin m ↦ c i.castSucc) := by
  obtain ⟨v, hv_iso, hv_ne, hv_eq, hv_pair⟩ := unitaryChain_pair hc
  exact ⟨fun i ↦ v i.castSucc, fun i ↦ hv_iso i.castSucc,
    linearIndependent_of_isoSesqPair v hv_pair,
    fun i ↦ hv_ne i.castSucc, fun i ↦ hv_eq i.castSucc⟩

/-- Any chain in $U_n(2)$ admitting a right extension (`Fin.snoc c g`) has linearly independent
centers. -/
theorem isLinearlyIndependentUnitaryChain_of_snoc {n m : ℕ}
    {c : Fin m → (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup}
    {g : (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup}
    (hc : IsTranspositionChain (unitaryTransvectionSet n) (Fin.snoc c g)) :
    IsLinearlyIndependentUnitaryChain n c := by
  have h := isLinearlyIndependentUnitaryChain_castSucc hc
  simpa [Fin.snoc_castSucc] using h

private lemma isTranspositionChain_cons_iff {G : Type*} [Group G] (D : Set G) {m : ℕ}
    (g : G) (c : Fin m → G) : IsTranspositionChain D (Fin.cons (α := fun _ ↦ G) g c) ↔
      g ∈ D ∧ IsTranspositionChain D c ∧ (∀ i : Fin m, g ≠ c i) ∧
        (∀ i : Fin m, Commute g (c i) ↔ i.1 ≠ 0) := by
  let fc := Fin.cons (α := fun _ ↦ G) g c; refine ⟨fun h ↦ ⟨h.1 0,
      ⟨fun i ↦ h.1 i.succ, fun i j hij ↦ Fin.succ_injective m (h.2.1 hij), fun i j hij ↦ by
        simpa using h.2.2 i.succ j.succ ((Fin.succ_injective m).ne hij)⟩,
      fun i hgi ↦ Fin.succ_ne_zero i (h.2.1 (show fc 0 = fc i.succ from hgi)).symm,
      fun i ↦ by simpa using h.2.2 0 i.succ (Fin.succ_ne_zero i).symm⟩,
    fun ⟨hgD, hc, hne, hcomm⟩ ↦ ⟨Fin.cases hgD hc.1,
      Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j h ↦ absurd h (hne j)))
        (fun i ↦ Fin.cases (fun h ↦ absurd h.symm (hne i))
          (fun j h ↦ congrArg Fin.succ (hc.2.1 h))),
      Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun j _ ↦ by
        simp [hcomm j])) (fun i ↦ Fin.cases (fun _ ↦ by simp [Commute.symm_iff, hcomm i])
          (fun j hij ↦ by simpa using hc.2.2 i j (fun h ↦ hij (congrArg Fin.succ h))))⟩⟩

private lemma u4_conj_mem {n : ℕ} (h x : U4 n) (hx : x ∈ unitaryTransvectionSet n) :
    h * x * h⁻¹ ∈ unitaryTransvectionSet n := by
  rcases hx with ⟨w, hw_iso, hw_ne, hweq⟩
  refine ⟨h.1 w, u4_isometry_iso h hw_iso, fun h0 ↦ hw_ne (h.1.map_eq_zero_iff.mp h0), ?_⟩
  have h1 := unitaryTransvection_conj h hw_iso
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1 ⊢; rw [hweq]; exact h1

private noncomputable def u6Canon5Vec (i : Fin 5) : Fin 6 → F4 :=
  unitaryOddChainVec 6 ⟨i.1, by omega⟩

private lemma u6Canon5Vec_iso (i : Fin 5) : HF4 6 (u6Canon5Vec i) (u6Canon5Vec i) = 0 := by
  have hi : (⟨i.1, by omega⟩ : Fin 6).1 + 1 < 6 := by dsimp; omega
  dsimp [u6Canon5Vec]; rw [unitaryOddChainVec_of_lt hi]
  exact hf4_stdPairVec_iso hi

private lemma u6Canon5Vec_linearIndependent : LinearIndependent F4 u6Canon5Vec := by
  have h6 := linearIndependent_of_isoSesqPair (n := 6) (m := 5) (unitaryOddChainVec 6)
    (unitaryOddChainVec_pair (n := 6) (by decide))
  exact h6

private lemma hf4_u6Canon5Vec_apply (j : Fin 5) (y : Fin 6 → F4) :
    HF4 6 (u6Canon5Vec j) y = y ⟨j.1, by omega⟩ + y ⟨j.1 + 1, by omega⟩ := by
  have hj : (⟨j.1, by omega⟩ : Fin 6).1 + 1 < 6 := by dsimp; omega
  dsimp [u6Canon5Vec]
  rw [unitaryOddChainVec_of_lt hj, hf4_stdPairVec_apply hj]

private noncomputable def u6LeftVec (α : F4) (b : Bool) : Fin 6 → F4 :=
  fun q ↦ if q.1 = 0 then (if b then α else α + 1) else 1

private lemma u6LeftVec_ne_zero (α : F4) (b : Bool) : u6LeftVec α b ≠ 0 := fun h ↦
  one_ne_zero (congrFun h ⟨1, by decide⟩)

private lemma u6LeftVec_iso {α : F4} (hα : α ^ 2 + α + 1 = 0) (b : Bool) :
    HF4 6 (u6LeftVec α b) (u6LeftVec α b) = 0 := by
  obtain ⟨_, _, hα3, _, _⟩ := f4_root_props hα
  rw [LinearMap.stdHermitianFormF4_apply, Fin.sum_univ_six]; cases b
  · simp [u6LeftVec, map_add, map_one, iterateFrobeniusEquiv, frobenius_def, sq]
    linear_combination α * hα + 3 * f4_two_eq_zero
  · simp [u6LeftVec, map_one, iterateFrobeniusEquiv, frobenius_def, sq]
    linear_combination hα3 + 3 * f4_two_eq_zero

private noncomputable def u6LeftTransv {α : F4} (hα : α ^ 2 + α + 1 = 0) (b : Bool) : U4 6 :=
  unitaryTransvectionElem (u6LeftVec α b) (u6LeftVec_iso hα b)

private lemma u6LeftTransv_injective {α : F4} (hα : α ^ 2 + α + 1 = 0) :
    Function.Injective (u6LeftTransv hα) := by
  intro b₁ b₂ h; have hspan := (LinearMap.unitaryTransvection_stdHermitianFormF4_eq_iff
    (u6LeftVec_ne_zero α b₁) (u6LeftVec_ne_zero α b₂)
    (u6LeftVec_iso hα b₁) (u6LeftVec_iso hα b₂)).mp (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.mem_span_singleton_self (u6LeftVec α b₂))
  have hk1 : k = 1 := by simpa [u6LeftVec] using congrFun hk ⟨1, by decide⟩
  have h0 := congrFun hk 0; rw [hk1, one_smul] at h0
  cases b₁ <;> cases b₂ <;> simp [u6LeftVec] at h0 ⊢

private lemma u6LeftVec_canon_isChain {α : F4} (hα : α ^ 2 + α + 1 = 0) (b : Bool) :
    IsTranspositionChain (unitaryTransvectionSet 6)
      (Fin.cons (α := fun _ ↦ U4 6) (u6LeftTransv hα b)
        (fun i : Fin 5 ↦ unitaryTransvectionElem (u6Canon5Vec i) (u6Canon5Vec_iso i))) := by
  obtain ⟨hα0, _, _, hαp1, _⟩ := f4_root_props hα
  have h0_pair : ∀ j : Fin 5, (HF4 6 (u6LeftVec α b) (u6Canon5Vec j) = 0 ↔ j.1 ≠ 0) := by
    intro j; rw [← (LinearMap.isSymm_stdHermitianFormF4 6).eq, map_eq_zero, hf4_u6Canon5Vec_apply]
    simp only [u6LeftVec, show j.1 + 1 ≠ 0 by omega, ite_false]; by_cases hj0 : j.1 = 0
    · simp only [hj0, ite_true, ne_eq, not_true_eq_false, iff_false]; cases b
      · simp only [Bool.false_eq_true, ite_false, add_assoc, f4_one_add_one, add_zero]; exact hα0
      · simp only [ite_true]; exact hαp1
    · simp only [hj0, ite_false, f4_one_add_one, true_iff]; exact hj0
  have hcomm : ∀ j : Fin 5, Commute (u6LeftTransv hα b)
      (unitaryTransvectionElem (u6Canon5Vec j) (u6Canon5Vec_iso j)) ↔ j.1 ≠ 0 := fun j ↦ by
    rw [subgroup_commute_iff _]
    exact (commute_unitaryTransvection_iff (u6LeftVec_iso hα b) (u6Canon5Vec_iso j)).trans
      (h0_pair j)
  refine (isTranspositionChain_cons_iff (unitaryTransvectionSet 6) _ _).mpr
    ⟨unitaryTransvectionElem_mem (u6LeftVec_iso hα b) (u6LeftVec_ne_zero α b),
      isTranspositionChain_unitaryF4Vec (by decide) u6Canon5Vec u6Canon5Vec_iso
        (fun i ↦ unitaryOddChainVec_ne_zero (n := 6) (by decide) ⟨i.1, by omega⟩)
        (fun i j hij ↦ unitaryOddChainVec_pair (n := 6) (by decide) ⟨i.1, by
          omega⟩ ⟨j.1, by omega⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))), fun j h ↦ ?_, hcomm⟩
  by_cases hj0 : j.1 = 0
  · exact ((hcomm j).mp (h ▸ Commute.refl _)) hj0
  · have hspan := (LinearMap.unitaryTransvection_stdHermitianFormF4_eq_iff
      (u6LeftVec_ne_zero α b) (unitaryOddChainVec_ne_zero (n := 6) (by decide) ⟨j.1, by omega⟩)
      (u6LeftVec_iso hα b) (u6Canon5Vec_iso j)).mp (congrArg Subtype.val h)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_span_singleton_self (u6Canon5Vec j))
    have h0 := congrFun hk 0; have hj := congrFun hk ⟨j.1, by omega⟩
    cases b <;>
      simp [u6LeftVec, u6Canon5Vec, unitaryOddChainVec_apply, hj0] at h0 hj <;>
      split_ifs at h0 hj <;>
      simp [stdPairVec_apply, stdPrefixVec_apply, Ne.symm hj0, *] at h0 hj

private lemma u6LeftVec_classification {α : F4} (hα : α ^ 2 + α + 1 = 0) {w : Fin 6 → F4}
    (hw0 : w ≠ 0) (hw_iso : HF4 6 w w = 0)
    (hortho : ∀ j : Fin 4, HF4 6 w (u6Canon5Vec j.succ) = 0)
    (hnadj : HF4 6 w (u6Canon5Vec 0) ≠ 0) :
    ∃ (c : F4) (b : Bool), c ≠ 0 ∧ w = c • u6LeftVec α b := by
  classical
  have hadj : ∀ k : ℕ, (hk : k < 4) → w ⟨k + 1, by omega⟩ = w ⟨k + 2, by omega⟩ := by
    intro k hk; have h0 := hortho ⟨k, hk⟩
    rw [← (LinearMap.isSymm_stdHermitianFormF4 6).eq, map_eq_zero, hf4_u6Canon5Vec_apply] at h0
    simp only [Fin.val_succ] at h0; linear_combination h0 - w ⟨k + 2, by omega⟩ * f4_two_eq_zero
  have hw2 : w 2 = w 1 := (hadj 0 (by decide)).symm
  have hw3 : w 3 = w 1 := (hadj 1 (by decide)).symm.trans hw2
  have hw4 : w 4 = w 1 := (hadj 2 (by decide)).symm.trans hw3
  have hw5 : w 5 = w 1 := (hadj 3 (by decide)).symm.trans hw4
  have hconst : ∀ q : Fin 6, q.1 ≠ 0 → w q = w 1 := fun q hq ↦ by fin_cases q <;> simp_all
  rw [LinearMap.stdHermitianFormF4_apply, Fin.sum_univ_six] at hw_iso
  change σF4 (w 0) * w 0 + σF4 (w 1) * w 1 + σF4 (w 2) * w 2 + σF4 (w 3) * w 3 +
    σF4 (w 4) * w 4 + σF4 (w 5) * w 5 = 0 at hw_iso
  rw [hw2, hw3, hw4, hw5] at hw_iso; have hw_quad : σF4 (w 0) * w 0 + σF4 (w 1) * w 1 = 0 := by
    linear_combination hw_iso - 2 * (σF4 (w 1) * w 1) * f4_two_eq_zero
  have hc1_ne : w 1 ≠ 0 := fun hc1 ↦ hw0 (funext fun q ↦ by
    have hw0_coord : w 0 = 0 := by
      rwa [hc1, map_zero, zero_mul, add_zero, f4_frob_mul_self_eq_zero_iff] at hw_quad
    fin_cases q <;> simp_all)
  have hnorm_eq : σF4 (w 0) * w 0 = σF4 (w 1) * w 1 := by
    linear_combination hw_quad - (σF4 (w 1) * w 1) * f4_two_eq_zero
  have hw0_ne_w1 : w 0 ≠ w 1 := fun heq ↦ hnadj (by
    rw [← (LinearMap.isSymm_stdHermitianFormF4 6).eq, map_eq_zero, hf4_u6Canon5Vec_apply]
    change w 0 + w 1 = 0; rw [heq, ← two_mul, f4_two_eq_zero, zero_mul])
  let a := (w 1)⁻¹ * w 0; have ha0 : a ≠ 0 := fun ha ↦ hc1_ne (by
    have hw00 : w 0 = 0 := (mul_eq_zero.mp ha).resolve_left (inv_ne_zero hc1_ne)
    rwa [hw00, map_zero, zero_mul, eq_comm, f4_frob_mul_self_eq_zero_iff] at hnorm_eq)
  have ha1 : a ≠ 1 := fun ha1' ↦ hw0_ne_w1 (by
    have := congrArg (fun x ↦ w 1 * x) ha1'
    dsimp [a] at this; rwa [← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul, mul_one] at this)
  let instFin : Fintype F4 := Fintype.ofFinite F4
  let instDec : DecidableEq F4 := Classical.decEq F4
  have ha_mem : a ∈ @Finset.univ F4 instFin := @Finset.mem_univ F4 instFin a
  rw [@TauCeti.univ_eq_zero_one_root_sq F4 _ instFin instDec f4_card_eq_four α hα] at ha_mem
  simp only [Finset.mem_insert, Finset.mem_singleton, ha0, ha1, false_or] at ha_mem
  have hw0_eq : w 0 = w 1 * a := by dsimp [a]; rw [← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul]
  have hvec : ∀ b : Bool, a = (if b then α else α + 1) → w = w 1 • u6LeftVec α b :=
    fun b hb ↦ funext fun q ↦ by
      by_cases hq : q.1 = 0
      · obtain rfl : q = 0 := Fin.ext hq; simp [u6LeftVec, hw0_eq, hb]
      · simp [u6LeftVec, hq, hconst q hq]
  rcases ha_mem with haα | hsq
  · exact ⟨w 1, true, hc1_ne, hvec true haα⟩
  · exact ⟨w 1, false, hc1_ne, hvec false (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      linear_combination hsq + hα - α * f4_two_eq_zero - f4_two_eq_zero)⟩

private lemma u6_rev_chain {k : ℕ} (f : Fin k → U4 6)
    (hf : IsTranspositionChain (unitaryTransvectionSet 6) f) :
    IsTranspositionChain (unitaryTransvectionSet 6) (fun i ↦ f (Fin.rev i)) :=
  ⟨fun i ↦ hf.1 _, fun i j h ↦ Fin.rev_injective (hf.2.1 h), fun i j hij ↦ by
    rw [hf.2.2 (Fin.rev i) (Fin.rev j) (Fin.rev_injective.ne hij)]; simp only [Fin.val_rev]; omega⟩

private lemma u6_leftVec_of_conj_canon {α : F4} (hα : α ^ 2 + α + 1 = 0) (Φg : U4 6)
    {c₅ : Fin 5 → U4 6} (hconj_c : ∀ i : Fin 5, Φg * c₅ i * Φg⁻¹ =
      unitaryTransvectionElem (u6Canon5Vec i) (u6Canon5Vec_iso i))
    {g : U4 6} (hg_mem : g ∈ unitaryTransvectionSet 6)
    (hchain : IsTranspositionChain (unitaryTransvectionSet 6)
      (Fin.cons (α := fun _ ↦ U4 6) g c₅)) : ∃ b : Bool, g = Φg⁻¹ * u6LeftTransv hα b * Φg := by
  rcases hg_mem with ⟨w, hw_iso, hw_ne, hw_eq⟩; let w' : Fin 6 → F4 := Φg.1 w
  have hw'_iso : HF4 6 w' w' = 0 := u4_isometry_iso Φg hw_iso
  have hΦw : Φg * g * Φg⁻¹ = unitaryTransvectionElem w' hw'_iso := by
    rw [show g = unitaryTransvectionElem w hw_iso from Subtype.ext hw_eq]
    exact unitaryTransvectionElem_conj Φg hw_iso
  have hortho : ∀ j : Fin 4, HF4 6 w' (u6Canon5Vec j.succ) = 0 := fun j ↦ by
    rw [← commute_unitaryTransvection_iff hw'_iso (u6Canon5Vec_iso j.succ)]
    have hcomm' := (commute_conj_iff Φg g (c₅ j.succ)).mpr
      ((hchain.2.2 0 j.succ.succ (Fin.succ_ne_zero _).symm).mpr (by simp))
    rw [hΦw, hconj_c j.succ] at hcomm'; exact congrArg Subtype.val hcomm'.eq
  have hnadj : HF4 6 w' (u6Canon5Vec 0) ≠ 0 := fun h0 ↦ by
    have hcomm' : Commute (Φg * g * Φg⁻¹) (Φg * c₅ 0 * Φg⁻¹) := by
      rw [hΦw, hconj_c 0]
      exact Subtype.ext ((commute_unitaryTransvection_iff hw'_iso (u6Canon5Vec_iso 0)).mpr h0).eq
    have hbad := (hchain.2.2 0 (0 : Fin 5).succ (Fin.succ_ne_zero _).symm).mp
      ((commute_conj_iff Φg g (c₅ 0)).mp hcomm')
    simp only [Fin.val_zero, Fin.val_succ] at hbad; omega
  obtain ⟨k, b, hk0, hw'_eq⟩ := u6LeftVec_classification hα
    (fun h0 ↦ hw_ne (Φg.1.map_eq_zero_iff.mp h0)) hw'_iso hortho hnadj
  have htb : unitaryTransvectionElem w' hw'_iso = u6LeftTransv hα b := by
    have hsmul_iso : HF4 6 (k • u6LeftVec α b) (k • u6LeftVec α b) = 0 := by
      rw [← hw'_eq]; exact hw'_iso
    have h0 : LinearMap.stdHermitianFormF4 6 (u6LeftVec α b) (u6LeftVec α b) = 0 :=
      u6LeftVec_iso hα b
    refine (unitaryTransvectionElem_congr hw'_iso hsmul_iso hw'_eq).trans (Subtype.ext ?_)
    exact LinearMap.unitaryTransvection_stdHermitianFormF4_smul
      (v := u6LeftVec α b) (hcv := hsmul_iso) h0 hk0
  refine ⟨b, Eq.trans (by group : g = Φg⁻¹ * (Φg * g * Φg⁻¹) * Φg) (by rw [hΦw, htb])⟩

private lemma u6_fiveChain_left_neighbors {α : F4} (hα : α ^ 2 + α + 1 = 0)
    (c₅ : Fin 5 → U4 6) (hc₅ : IsTranspositionChain (unitaryTransvectionSet 6) c₅)
    (hli : IsLinearlyIndependentUnitaryChain 6 c₅) : ∃ Φg : U4 6,
      (∀ i : Fin 5, Φg * c₅ i * Φg⁻¹ =
        unitaryTransvectionElem (u6Canon5Vec i) (u6Canon5Vec_iso i)) ∧ (∀ g : U4 6,
        (g ∈ unitaryTransvectionSet 6 ∧ IsTranspositionChain (unitaryTransvectionSet 6)
            (Fin.cons (α := fun _ ↦ U4 6) g c₅)) ↔
        ∃ b : Bool, g = Φg⁻¹ * u6LeftTransv hα b * Φg) := by
  obtain ⟨v, hv_iso, hv_li, hv_ne, hv_eq⟩ := hli
  have hv_pair : ∀ i j : Fin 5, i ≠ j →
      (HF4 6 (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := fun i j hij ↦ by
    rw [← commute_unitaryTransvection_iff (hv_iso i) (hv_iso j), ← hv_eq i, ← hv_eq j,
      ← subgroup_commute_iff _]
    exact hc₅.2.2 i j hij
  have h5_pair : ∀ i j : Fin 5, i ≠ j →
      (HF4 6 (u6Canon5Vec i) (u6Canon5Vec j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) :=
    fun i j hij ↦ unitaryOddChainVec_pair (n := 6) (by decide) ⟨i.1, by omega⟩ ⟨j.1, by
      omega⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := exists_extend_unitaryF4Chain
    hv_li u6Canon5Vec_linearIndependent
    hv_iso u6Canon5Vec_iso hv_ne
    (fun i : Fin 5 ↦ unitaryOddChainVec_ne_zero (n := 6) (by decide) ⟨i.1, by omega⟩)
    hv_pair h5_pair
  let Φg : U4 6 := ⟨Φ, hΦ_mem⟩
  have hconj_c := u4_conj_chain_eq Φg c₅ hv_iso u6Canon5Vec_iso hv_eq hΦ
  refine ⟨Φg, hconj_c, fun g ↦ ⟨fun ⟨hg_mem, hchain⟩ ↦
      u6_leftVec_of_conj_canon hα Φg hconj_c hg_mem hchain, ?_⟩⟩
  rintro ⟨b, rfl⟩; let f0 : Fin 6 → U4 6 := Fin.cons (α := fun _ ↦ U4 6) (u6LeftTransv hα b)
    (fun i ↦ unitaryTransvectionElem (u6Canon5Vec i) (u6Canon5Vec_iso i))
  have hconj_eq : Fin.cons (α := fun _ ↦ U4 6) (Φg⁻¹ * u6LeftTransv hα b * Φg) c₅ =
      fun i : Fin 6 ↦ Φg⁻¹ * f0 i * Φg := funext <| Fin.cases rfl fun j ↦ by
    simp only [Fin.cons_succ, f0, ← hconj_c j, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right]
  refine ⟨u4_conj_mem Φg⁻¹ _ (unitaryTransvectionElem_mem (u6LeftVec_iso hα b)
      (u6LeftVec_ne_zero α b)), ?_⟩
  rw [hconj_eq]
  exact (isTranspositionChain_conj_iff u4_conj_mem Φg⁻¹ f0).mpr (u6LeftVec_canon_isChain hα b)

/-- **Helper for $U_6(2)$ (Proposition 9 & repaired Lemma 5)**: any $\mathbb{F}_4$-linearly
independent 5-chain in $U_6(2)$ (in particular, the initial 5-segment of any 6-chain) has exactly
`2` transvection neighbors extending it on the left to a 6-chain. -/
theorem unitaryF4_six_fiveChain_neighbor_card
    (c : Fin 5 → (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup)
    (hc : IsTranspositionChain (unitaryTransvectionSet 6) c)
    (hli : IsLinearlyIndependentUnitaryChain 6 c) :
    Nat.card {g : (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup //
      g ∈ unitaryTransvectionSet 6 ∧ IsTranspositionChain (unitaryTransvectionSet 6)
        (Fin.cons (α := fun _ ↦ (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup) g c)} =
      2 := by
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card_eq_four
  obtain ⟨Φg, _, hiff⟩ := u6_fiveChain_left_neighbors hα c hc hli
  let emb : Bool ↪ {g : U4 6 // g ∈ unitaryTransvectionSet 6 ∧
      IsTranspositionChain (unitaryTransvectionSet 6) (Fin.cons (α := fun _ ↦ U4 6) g c)} :=
    ⟨fun b ↦ ⟨Φg⁻¹ * u6LeftTransv hα b * Φg, (hiff _).mpr ⟨b, rfl⟩⟩,
      fun b₁ b₂ h ↦ u6LeftTransv_injective hα
        (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))⟩
  simpa using (Nat.card_eq_of_bijective emb ⟨emb.injective, fun ⟨g, hg⟩ ↦ by
    obtain ⟨b, rfl⟩ := (hiff g).mp hg; exact ⟨b, rfl⟩⟩).symm

/-- **Boundary counterexample for $U_6(2)$ (`main.tex:257`)**: there exists a valid 5-chain in
$U_6(2)$ (spanning a degenerate 4-dimensional subspace $U_5(2) \le U_6(2)$) that admits **no**
left-extending transvection (`0` neighbors rather than `2`). -/
theorem exists_unitaryF4_six_fiveChain_no_prepend :
    ∃ c : Fin 5 → (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup,
      IsTranspositionChain (unitaryTransvectionSet 6) c ∧
      ∀ g ∈ unitaryTransvectionSet 6,
        ¬ IsTranspositionChain (unitaryTransvectionSet 6)
          (Fin.cons (α := fun _ ↦ (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup) g c) := by
  let u5 : Fin 5 → (Fin 6 → F4) := fun i q ↦
    if hq : q.1 < 5 then unitaryOddChainVec 5 i ⟨q.1, hq⟩ else 0
  have hemb_pair : ∀ x y : Fin 5 → F4,
      HF4 6 (fun q : Fin 6 ↦ if hq : q.1 < 5 then x ⟨q.1, hq⟩ else 0)
        (fun q : Fin 6 ↦ if hq : q.1 < 5 then y ⟨q.1, hq⟩ else 0) = HF4 5 x y := by
    intro x y
    rw [LinearMap.stdHermitianFormF4_apply, LinearMap.stdHermitianFormF4_apply,
      Fin.sum_univ_six, Fin.sum_univ_five]
    simp [map_zero]
  have hu5_iso : ∀ i : Fin 5, HF4 6 (u5 i) (u5 i) = 0 := fun i ↦ by
    dsimp [u5]; rw [hemb_pair]; exact unitaryOddChainVec_iso (by decide) (by decide) i
  have hu5_ne : ∀ i : Fin 5, u5 i ≠ 0 := fun i h0 ↦ by
    apply unitaryOddChainVec_ne_zero (n := 5) (by decide) i
    ext q; simpa [u5] using congrFun h0 ⟨q.1, by omega⟩
  have hu5_pair : ∀ i j : Fin 5, i ≠ j →
      (HF4 6 (u5 i) (u5 j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := fun i j hij ↦ by
    dsimp [u5]; rw [hemb_pair]; exact unitaryOddChainVec_pair (by decide) i j hij
  refine ⟨fun i ↦ unitaryTransvectionElem (u5 i) (hu5_iso i),
    isTranspositionChain_unitaryF4Vec (by decide) u5 hu5_iso hu5_ne hu5_pair, ?_⟩
  rintro g ⟨w, hw_iso, _, hw_eq⟩ hchain
  have hp := (isTranspositionChain_cons_iff (unitaryTransvectionSet 6) g _).mp hchain
  have hortho : ∀ i : Fin 5, i.1 ≠ 0 → HF4 6 (u5 i) w = 0 := fun i hi0 ↦ by
    have hcomm := (hp.2.2.2 i).mpr hi0
    have hgw : HF4 6 w (u5 i) = 0 := by
      rw [← commute_unitaryTransvection_iff hw_iso (hu5_iso i), ← hw_eq]
      exact congrArg Subtype.val hcomm.eq
    exact ((LinearMap.isSymm_stdHermitianFormF4 6).eq w (u5 i)).symm.trans (by rw [hgw, map_zero])
  have hsum_u5 : u5 0 = u5 4 + u5 2 := by
    ext q; fin_cases q <;>
      simp [u5, unitaryOddChainVec_apply, stdPairVec_apply, stdPrefixVec_apply, f4_one_add_one]
  have hw0 : HF4 6 (u5 0) w = 0 := by
    rw [hsum_u5, map_add, LinearMap.add_apply, hortho 4 (by decide), hortho 2 (by decide), add_zero]
  have hcomm0 : Commute g (unitaryTransvectionElem (u5 0) (hu5_iso 0)) := by
    apply Subtype.ext
    change (g : (Fin 6 → F4) ≃ₗ[F4] (Fin 6 → F4)) * _ = _ * (g : (Fin 6 → F4) ≃ₗ[F4] (Fin 6 → F4))
    rw [hw_eq]
    have hgw0 : HF4 6 w (u5 0) = 0 := by
      rw [← (LinearMap.isSymm_stdHermitianFormF4 6).eq, hw0, map_zero]
    exact (commute_unitaryTransvection_iff hw_iso (hu5_iso 0)).mpr hgw0
  exact (hp.2.2.2 0).mp hcomm0 rfl

private noncomputable def u6RevIso : U4 6 :=
  ⟨{ toFun := fun x q ↦ x (Fin.rev q), invFun := fun x q ↦ x (Fin.rev q)
     left_inv := fun _ ↦ funext fun _ ↦ by simp [Fin.rev_rev]
     right_inv := fun _ ↦ funext fun _ ↦ by simp [Fin.rev_rev]
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }, by
    rw [LinearMap.mem_sesqIsometryGroup_iff, LinearMap.isSesqIsometry_iff]
    intro x y; simp only [LinearMap.stdHermitianFormF4_apply, LinearEquiv.coe_mk]
    exact Equiv.sum_comp Fin.revPerm fun q ↦ σF4 (x q) * y q⟩

/-- **Helper for $U_6(2)$ (Proposition 9 & Lemma 5)**: any 6-chain in $U_6(2)$ has a unique
transvection neighbor extending it on the left to a 7-chain. -/
theorem unitaryF4_six_sixChain_unique_prepend
    (c : Fin 6 → (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup)
    (hc : IsTranspositionChain (unitaryTransvectionSet 6) c) :
    ∃! g : (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup, g ∈ unitaryTransvectionSet 6 ∧
      IsTranspositionChain (unitaryTransvectionSet 6)
        (Fin.cons (α := fun _ ↦ (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup) g c) := by
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card_eq_four
  let c₅ : Fin 5 → U4 6 := fun i ↦ c i.castSucc
  have hc₅ : IsTranspositionChain (unitaryTransvectionSet 6) c₅ :=
    ⟨fun i ↦ hc.1 i.castSucc, fun i j h ↦ Fin.castSucc_injective 5 (hc.2.1 h),
      fun i j hij ↦ hc.2.2 i.castSucc j.castSucc ((Fin.castSucc_injective 5).ne hij)⟩
  obtain ⟨Φg, hconj_c5, hiff_left⟩ :=
    u6_fiveChain_left_neighbors hα c₅ hc₅ (isLinearlyIndependentUnitaryChain_castSucc hc)
  let R := u6RevIso
  let crev5 : Fin 5 → U4 6 := fun i ↦ c₅ (Fin.rev i)
  have hrev_cons : Fin.cons (α := fun _ ↦ U4 6) (c (Fin.last 5)) crev5 =
      fun i : Fin 6 ↦ c (Fin.rev i) := funext <| Fin.cases rfl fun i ↦ by
    simp [crev5, c₅, Fin.rev_succ]
  have hconj_rev : ∀ i : Fin 5, (R * Φg) * crev5 i * (R * Φg)⁻¹ =
      unitaryTransvectionElem (u6Canon5Vec i) (u6Canon5Vec_iso i) := fun i ↦ by
    have hvec : R.1 (u6Canon5Vec (Fin.rev i)) = u6Canon5Vec i := by
      ext q; fin_cases i <;> fin_cases q <;>
        simp [R, u6RevIso, u6Canon5Vec, unitaryOddChainVec_apply, stdPairVec_apply]
    dsimp [crev5]
    calc (R * Φg) * c₅ (Fin.rev i) * (R * Φg)⁻¹ = R * (Φg * c₅ (Fin.rev i) * Φg⁻¹) * R⁻¹ := by
          group
      _ = R * unitaryTransvectionElem (u6Canon5Vec (Fin.rev i))
            (u6Canon5Vec_iso (Fin.rev i)) * R⁻¹ := by rw [hconj_c5]
      _ = _ := by
        rw [unitaryTransvectionElem_conj R (u6Canon5Vec_iso (Fin.rev i))]
        exact unitaryTransvectionElem_congr _ (u6Canon5Vec_iso i) hvec
  obtain ⟨b₅, hb₅⟩ := u6_leftVec_of_conj_canon hα (R * Φg) hconj_rev (hc.1 (Fin.last 5))
    (hrev_cons ▸ u6_rev_chain c hc)
  have hΦc5' : Φg * c (Fin.last 5) * Φg⁻¹ = R⁻¹ * u6LeftTransv hα b₅ * R := by rw [hb₅]; group
  have hform_pair : ∀ b : Bool, HF4 6 (u6LeftVec α b) (R.1 (u6LeftVec α b₅)) = 0 ↔ b = !b₅ := by
    intro b; rw [LinearMap.stdHermitianFormF4_apply, Fin.sum_univ_six]; cases b <;> cases b₅
    · simp only [Bool.not_false, Bool.false_eq_true, iff_false]; intro h0
      have h0' : (α ^ 2 + 1) + 1 + 1 + 1 + 1 + (α + 1) = 0 := by
        simpa [u6LeftVec, R, u6RevIso, map_add, map_one, iterateFrobeniusEquiv, frobenius_def,
          sq] using h0
      exact one_ne_zero (by linear_combination h0' - hα - f4_two_eq_zero - f4_two_eq_zero)
    · simp [u6LeftVec, R, u6RevIso, map_add, map_one, iterateFrobeniusEquiv, frobenius_def, sq]
      linear_combination hα + f4_two_eq_zero + f4_two_eq_zero
    · simp [u6LeftVec, R, u6RevIso, map_one, iterateFrobeniusEquiv, frobenius_def, sq]
      linear_combination hα + f4_two_eq_zero + f4_two_eq_zero
    · simp only [Bool.not_true, Bool.true_eq_false, iff_false]; intro h0
      have h0' : α ^ 2 + 1 + 1 + 1 + 1 + α = 0 := by
        simpa [u6LeftVec, R, u6RevIso, map_one, iterateFrobeniusEquiv, frobenius_def, sq] using h0
      exact one_ne_zero (by linear_combination h0' - hα - f4_two_eq_zero)
  have hpair_comm : ∀ b : Bool,
      Commute (u6LeftTransv hα b) (R⁻¹ * u6LeftTransv hα b₅ * R) ↔ b = !b₅ := fun b ↦ by
    have hconjR := unitaryTransvectionElem_conj R⁻¹ (u6LeftVec_iso hα b₅)
    rw [inv_inv] at hconjR; dsimp [u6LeftTransv]
    rw [hconjR, ← hform_pair b, subgroup_commute_iff _]
    exact commute_unitaryTransvection_iff (u6LeftVec_iso hα b)
      (u4_isometry_iso R⁻¹ (u6LeftVec_iso hα b₅))
  have hcand : ∀ b : Bool, IsTranspositionChain (unitaryTransvectionSet 6)
      (Fin.cons (α := fun _ ↦ U4 6) (Φg⁻¹ * u6LeftTransv hα b * Φg) c) ↔ b = !b₅ := by
    intro b; set gb := Φg⁻¹ * u6LeftTransv hα b * Φg
    obtain ⟨hgb_mem, h5chain⟩ := (hiff_left gb).mpr ⟨b, rfl⟩
    have h5p := (isTranspositionChain_cons_iff (unitaryTransvectionSet 6) gb c₅).mp h5chain
    have hcomm_iff : Commute gb (c (Fin.last 5)) ↔ b = !b₅ := by
      have hc1 : Commute (Φg * gb * Φg⁻¹) (Φg * c (Fin.last 5) * Φg⁻¹) ↔ b = !b₅ := by
        rw [show Φg * gb * Φg⁻¹ = u6LeftTransv hα b by dsimp [gb]; group, hΦc5']; exact hpair_comm b
      exact (commute_conj_iff Φg gb (c (Fin.last 5))).symm.trans hc1
    refine ⟨fun hch ↦ hcomm_iff.mp
        (((isTranspositionChain_cons_iff _ gb c).mp hch).2.2.2 (Fin.last 5) |>.mpr (by decide)),
      fun hb ↦ (isTranspositionChain_cons_iff _ gb c).mpr ⟨hgb_mem, hc,
        fun i ↦ if hi5 : i = Fin.last 5 then hi5 ▸ fun h ↦
          ((h5p.2.2.2 0).mp (h ▸ (hc.2.2 (Fin.last 5) 0 (by decide)).mpr (by decide))) rfl
        else by obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi5; exact h5p.2.2.1 k,
        fun i ↦ if hi5 : i = Fin.last 5 then by
            subst hi5; exact ⟨fun _ ↦ by decide, fun _ ↦ hcomm_iff.mpr hb⟩
          else by obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi5; simpa using h5p.2.2.2 k⟩⟩
  refine ⟨Φg⁻¹ * u6LeftTransv hα (!b₅) * Φg,
    ⟨((hiff_left _).mpr ⟨!b₅, rfl⟩).1, (hcand (!b₅)).mpr rfl⟩, fun g ⟨hg_mem, hchain⟩ ↦ ?_⟩
  have hp := (isTranspositionChain_cons_iff (unitaryTransvectionSet 6) g c).mp hchain
  obtain ⟨b, rfl⟩ := (hiff_left g).mp ⟨hg_mem, (isTranspositionChain_cons_iff _ g c₅).mpr
    ⟨hg_mem, hc₅, fun i ↦ hp.2.2.1 i.castSucc, fun i ↦ by simpa using hp.2.2.2 i.castSucc⟩⟩
  rw [(hcand b).mp hchain]

/-- **Helper for $U_6(2)$ (Proposition 9 & Lemma 5)**: any 6-chain in $U_6(2)$ has a unique
transvection neighbor extending it on the right to a 7-chain. -/
theorem unitaryF4_six_sixChain_unique_append
    (c : Fin 6 → (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup)
    (hc : IsTranspositionChain (unitaryTransvectionSet 6) c) :
    ∃! g : (LinearMap.stdHermitianFormF4 6).sesqIsometryGroup, g ∈ unitaryTransvectionSet 6 ∧
        IsTranspositionChain (unitaryTransvectionSet 6) (Fin.snoc c g) := by
  let crev : Fin 6 → U4 6 := fun i ↦ c (Fin.rev i)
  let rev7 (f : Fin 7 → U4 6) : Fin 7 → U4 6 := fun i ↦ f (Fin.rev i)
  have hiff : ∀ g : U4 6, IsTranspositionChain (unitaryTransvectionSet 6) (Fin.snoc c g) ↔
      IsTranspositionChain (unitaryTransvectionSet 6)
        (Fin.cons (α := fun _ : Fin 7 ↦ U4 6) g crev) := fun g ↦ by
    have hrev_eq : rev7 (Fin.snoc c g) = Fin.cons (α := fun _ : Fin 7 ↦ U4 6) g crev := by
      ext i : 1; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [rev7, Fin.snoc]
      · have hjlt := j.isLt; dsimp [rev7, Fin.snoc, crev]
        rw [dite_eq_left (by simp; omega), Fin.cons_succ]; congr 1; ext; simp
    refine ⟨fun h ↦ hrev_eq ▸ u6_rev_chain _ h, fun h ↦ ?_⟩
    have hrev2 : rev7 (Fin.cons (α := fun _ : Fin 7 ↦ U4 6) g crev) = Fin.snoc c g := by
      ext i : 1; have := congrFun hrev_eq (Fin.rev i); simpa [rev7, Fin.rev_rev] using this.symm
    exact hrev2 ▸ u6_rev_chain _ h
  obtain ⟨g₀, ⟨hg₀_mem, hg₀_chain⟩, hg₀_uniq⟩ :=
    unitaryF4_six_sixChain_unique_prepend crev (u6_rev_chain c hc)
  exact ⟨g₀, ⟨hg₀_mem, (hiff g₀).mpr hg₀_chain⟩,
    fun g ⟨hg_mem, hg_chain⟩ ↦ hg₀_uniq g ⟨hg_mem, (hiff g).mp hg_chain⟩⟩

end UnitaryF4

end Papers.arxiv_2203_10801
