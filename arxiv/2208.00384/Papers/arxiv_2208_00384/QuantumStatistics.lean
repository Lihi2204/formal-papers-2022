module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Follow the Math!: The
   mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert)
   vector spaces", arXiv:2208.00384 (v1), https://arxiv.org/abs/2208.00384v1, DOI:
   https://doi.org/10.1007/s10701-022-00608-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.Data.Sym.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basis

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Indistinguishability and Quantum Statistics

This module formalizes the balls-in-boxes combinatorics, tensor-power subspace dimensions, and
probability distributions for Fermi-Dirac (FD), Bose-Einstein (BE), and Maxwell-Boltzmann (MB)
statistics, together with the two-coin comparison.

## Main declarations

* `Papers.arxiv_2208_00384.permSetoidInj`, `Papers.arxiv_2208_00384.fermionStateEquiv`,
  `Papers.arxiv_2208_00384.card_fermionPlacements`,
  `Papers.arxiv_2208_00384.card_fermionStates`,
  `Papers.arxiv_2208_00384.choose_mul_factorial_eq_descFactorial`,
  `Papers.arxiv_2208_00384.fermionicSubspace`,
  `Papers.arxiv_2208_00384.exteriorPower_finrank_eq`, `Papers.arxiv_2208_00384.fdProb`:
  Fermi-Dirac placements, quotient states, binomial/falling-factorial identity, exterior-power
  dimension, and uniform probability.
* `Papers.arxiv_2208_00384.permSetoidFun`, `Papers.arxiv_2208_00384.bosonStateEquiv`,
  `Papers.arxiv_2208_00384.card_bosonPlacements`,
  `Papers.arxiv_2208_00384.bosonSlots`, `Papers.arxiv_2208_00384.bosonicSlotCount`,
  `Papers.arxiv_2208_00384.card_bosonStates`,
  `Papers.arxiv_2208_00384.multichoose_mul_factorial_eq_ascFactorial`,
  `Papers.arxiv_2208_00384.bosonicSubspace`,
  `Papers.arxiv_2208_00384.symmetricPower_finrank_eq`, `Papers.arxiv_2208_00384.beProb`:
  Bose-Einstein placements, slot-creation counts, quotient states, rising-factorial identity,
  symmetric-power dimension, and uniform probability.
* `Papers.arxiv_2208_00384.occCount`, `Papers.arxiv_2208_00384.partitionedSlotEquiv`,
  `Papers.arxiv_2208_00384.canonicalBoxAssign`, `Papers.arxiv_2208_00384.mbSlotPermEquiv`,
  `Papers.arxiv_2208_00384.withinBoxPermSetoid`, `Papers.arxiv_2208_00384.card_occFiber`,
  `Papers.arxiv_2208_00384.multinomial_mul_prod_factorial`, `Papers.arxiv_2208_00384.mbProb`:
  Maxwell-Boltzmann occupation-number fibers, partitioned-slot permutation action, multinomial
  counting, and normalized distribution.
* `Papers.arxiv_2208_00384.twoCoin_mbProb`, `Papers.arxiv_2208_00384.twoCoin_beProb`,
  `Papers.arxiv_2208_00384.twoCoin_fdProb`:
  Two-coin (`n = 2`, `k = 2`) comparison across MB, BE, and FD statistics.

## Source correspondence

Formalizes Section 7.4 (Indistinguishability of particles) and Figures 8–10 of
`FollowTheMathPaper2.tex` (`arXiv:2208.00384v1`).

## Formalization Notes

None.
-/

public section

open scoped Nat TensorProduct

namespace Papers.arxiv_2208_00384

/-! ### Fermi-Dirac statistics -/

section FermiDirac

/-- Permutation equivalence on distinction-preserving placements `Fin k ↪ Fin n`: two injective
assignments represent the same indistinguishable fermion state when they differ by a particle
permutation. -/
@[expose] def permSetoidInj (n k : ℕ) : Setoid (Fin k ↪ Fin n) where
  r f g := ∃ e : Equiv.Perm (Fin k), ∀ i : Fin k, f (e i) = g i
  iseqv :=
    ⟨fun f ↦ ⟨1, fun _ ↦ rfl⟩,
     fun ⟨e, h⟩ ↦ ⟨e⁻¹, fun i ↦ by simpa using (h (e⁻¹ i)).symm⟩,
     fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁ * e₂, fun i ↦ by simp [h₁, h₂]⟩⟩

@[simp, grind =]
theorem permSetoidInj_iff (n k : ℕ) (f g : Fin k ↪ Fin n) :
    (permSetoidInj n k).r f g ↔ ∃ e : Equiv.Perm (Fin k), ∀ i : Fin k, f (e i) = g i :=
  Iff.rfl

/-- Two injective box placements are permutation-equivalent if and only if they occupy the same
subset of boxes. -/
theorem permSetoidInj_iff_map_eq (n k : ℕ) (f g : Fin k ↪ Fin n) :
    (permSetoidInj n k).r f g ↔ Finset.univ.map f = Finset.univ.map g := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun hmap ↦ ?_⟩
  · ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by rw [← he, Equiv.apply_symm_apply, hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨e i, (he i).trans hi⟩⟩
  · let φf : Fin k → ↥(Finset.univ.map f) :=
      fun i ↦ ⟨f i, Finset.mem_map_of_mem f (Finset.mem_univ i)⟩
    let φg : Fin k → ↥(Finset.univ.map f) :=
      fun j ↦ ⟨g j, hmap ▸ Finset.mem_map_of_mem g (Finset.mem_univ j)⟩
    have hf_inj : Function.Injective φf := fun _ _ h ↦ f.injective (congrArg Subtype.val h)
    have hg_inj : Function.Injective φg := fun _ _ h ↦ g.injective (congrArg Subtype.val h)
    have hcard : Fintype.card (Fin k) = Fintype.card ↥(Finset.univ.map f) := by
      rw [Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let ef : Fin k ≃ ↥(Finset.univ.map f) :=
      Equiv.ofBijective φf ((Fintype.bijective_iff_injective_and_card φf).mpr ⟨hf_inj, hcard⟩)
    let eg : Fin k ≃ ↥(Finset.univ.map f) :=
      Equiv.ofBijective φg ((Fintype.bijective_iff_injective_and_card φg).mpr ⟨hg_inj, hcard⟩)
    refine ⟨eg.trans ef.symm, fun i ↦ ?_⟩
    exact congrArg Subtype.val (Equiv.apply_symm_apply ef (eg i))

/-- Indistinguishable fermion states (the permutation quotient of `Fin k ↪ Fin n`) correspond
bijectively to `k`-element subsets of `Fin n`. -/
@[expose] noncomputable def fermionStateEquiv (n k : ℕ) :
    Quotient (permSetoidInj n k) ≃ ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n))) where
  toFun := Quotient.lift
    (fun f : Fin k ↪ Fin n ↦
      ⟨Finset.univ.map f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩)
    (fun f g h ↦ Subtype.ext ((permSetoidInj_iff_map_eq n k f g).mp h))
  invFun s := ⟦(s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2).toEmbedding⟧
  left_inv q := Quotient.inductionOn q fun f ↦ by
    refine Quotient.sound ((permSetoidInj_iff_map_eq n k _ f).mpr ?_)
    exact Finset.map_orderEmbOfFin_univ (Finset.univ.map f) (by simp)
  right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.1 (Finset.mem_powersetCard.mp s.2).2)

@[simp]
theorem fermionStateEquiv_mk (n k : ℕ) (f : Fin k ↪ Fin n) :
    (fermionStateEquiv n k ⟦f⟧ : Finset (Fin n)) = Finset.univ.map f :=
  rfl

/-- Fintype instance on indistinguishable fermion states. -/
noncomputable instance instFintypeFermionState (n k : ℕ) :
    Fintype (Quotient (permSetoidInj n k)) :=
  Fintype.ofEquiv _ (fermionStateEquiv n k).symm

/-- Ordered distinction-preserving placements of `k` particles in `n` states are counted by the
descending factorial `Nat.descFactorial n k`. -/
theorem card_fermionPlacements (n k : ℕ) :
    Fintype.card (Fin k ↪ Fin n) = Nat.descFactorial n k := by
  simp

/-- Sequential fermion placement product: placing the `i`-th particle leaves `n - i` empty states,
giving the descending factorial `Nat.descFactorial n k`. -/
theorem prod_fermion_choices_eq_descFactorial (n k : ℕ) :
    ∏ i : Fin k, (n - (i : ℕ)) = Nat.descFactorial n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.descFactorial_succ, Nat.mul_comm]

/-- Indistinguishable fermion states are counted by the binomial coefficient `Nat.choose n k`. -/
theorem card_fermionStates (n k : ℕ) :
    Fintype.card (Quotient (permSetoidInj n k)) = Nat.choose n k := by
  rw [Fintype.card_congr (fermionStateEquiv n k), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Each indistinguishable fermion state corresponds to `k!` ordered injective placements. -/
theorem card_fermionStates_mul_factorial (n k : ℕ) :
    Fintype.card (Quotient (permSetoidInj n k)) * k ! = Fintype.card (Fin k ↪ Fin n) := by
  rw [card_fermionStates, card_fermionPlacements, Nat.mul_comm,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Relation between binomial and descending-factorial counts in `ℕ`. -/
theorem choose_mul_factorial_eq_descFactorial (n k : ℕ) :
    Nat.choose n k * k ! = Nat.descFactorial n k := by
  rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]

/-- Real-valued formula for `Nat.choose n k` as `Nat.descFactorial n k / k!`. -/
theorem choose_cast_eq_descFactorial_div (n k : ℕ) :
    (Nat.choose n k : ℝ) = (Nat.descFactorial n k : ℝ) / (k ! : ℝ) := by
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk]
  exact_mod_cast choose_mul_factorial_eq_descFactorial n k

/-- Real-valued factorial ratio formula for `Nat.choose n k` when `k ≤ n`. -/
theorem choose_cast_eq_factorial_div {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
  have hden : (k ! : ℝ) * ((n - k)! : ℝ) ≠ 0 := by
    positivity
  rw [eq_div_iff hden, ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

/-- No distinction-preserving placements exist when the particle count exceeds the state count. -/
theorem isEmpty_fermionPlacements_of_lt {n k : ℕ} (h : n < k) :
    IsEmpty (Fin k ↪ Fin n) := by
  rw [← Fintype.card_eq_zero_iff, card_fermionPlacements, Nat.descFactorial_eq_zero_iff_lt]
  exact h

/-- No indistinguishable fermion states exist when the particle count exceeds the state count. -/
theorem isEmpty_fermionStates_of_lt {n k : ℕ} (h : n < k) :
    IsEmpty (Quotient (permSetoidInj n k)) := by
  rw [← Fintype.card_eq_zero_iff, card_fermionStates]
  exact Nat.choose_eq_zero_of_lt h

/-- Dimension of the `k`-th exterior power of a vector space of dimension `n`. -/
theorem exteriorPower_finrank_eq (𝕜 V : Type*) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (n k : ℕ) (hn : Module.finrank 𝕜 V = n) :
    Module.finrank 𝕜 (⋀[𝕜]^k V) = Nat.choose n k := by
  by_cases hfin : Module.Finite 𝕜 V
  · rw [exteriorPower.finrank_eq 𝕜 V, hn]
  · classical
    let : LinearOrder (Module.Free.ChooseBasisIndex 𝕜 V) := linearOrderOfSTO WellOrderingRel
    rw [Module.finrank_eq_nat_card_basis ((Module.Free.chooseBasis 𝕜 V).exteriorPower k),
      Set.powersetCard.card, ← Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis 𝕜 V),
      hn]

/-- The fermionic subspace inside the `k`-fold tensor product `⨂[R]^k V`, given by the image of
alternating antisymmetrization `exteriorPower.toTensorPower`. -/
noncomputable def fermionicSubspace (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (k : ℕ) : Submodule R (⨂[R]^k V) :=
  LinearMap.range (exteriorPower.toTensorPower R V k)

/-- Projecting the antisymmetrization of an exterior power back via the canonical alternating map
scales by `k!`. -/
theorem toTensorPower_exterior_leftInverse (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] (k : ℕ) :
    (PiTensorProduct.lift (exteriorPower.ιMulti R k (M := V)).toMultilinearMap) ∘ₗ
      (exteriorPower.toTensorPower R V k) = k ! • LinearMap.id := by
  ext m
  simp only [LinearMap.coe_compAlternatingMap]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      Equiv.Perm.sign σ • exteriorPower.ιMulti R k (fun i ↦ m (σ i)) =
        exteriorPower.ιMulti R k m := by
    intro σ
    rw [show (fun i ↦ m (σ i)) = m ∘ σ from rfl,
      (exteriorPower.ιMulti R k).map_perm m σ, smul_smul]
    simp
  simp [hterm, Fintype.card_perm]

/-- Antisymmetrization `exteriorPower.toTensorPower` is injective whenever `k!` is a unit in `R`. -/
theorem exteriorPower_toTensorPower_injective {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {k : ℕ} (hk : IsUnit ((k ! : ℕ) : R)) :
    Function.Injective (exteriorPower.toTensorPower R V k) := by
  obtain ⟨u, hu⟩ := hk
  refine LinearMap.injective_of_comp_eq_id _
    (((u⁻¹ : Rˣ) : R) •
      PiTensorProduct.lift (exteriorPower.ιMulti R k (M := V)).toMultilinearMap) ?_
  rw [LinearMap.smul_comp, toTensorPower_exterior_leftInverse, ← Nat.cast_smul_eq_nsmul R,
    smul_smul, ← hu, u.inv_mul, one_smul]

/-- In characteristic zero, the fermionic subspace of the `k`-fold tensor product of an
`n`-dimensional vector space has dimension `Nat.choose n k`. -/
theorem fermionicSubspace_finrank_eq (𝕜 V : Type*) [Field 𝕜] [CharZero 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (n k : ℕ) (hn : Module.finrank 𝕜 V = n) :
    Module.finrank 𝕜 (fermionicSubspace 𝕜 V k) = Nat.choose n k := by
  have hk : IsUnit ((k ! : ℕ) : 𝕜) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  let e : ⋀[𝕜]^k V ≃ₗ[𝕜] fermionicSubspace 𝕜 V k :=
    LinearEquiv.ofInjective (exteriorPower.toTensorPower 𝕜 V k)
      (exteriorPower_toTensorPower_injective hk)
  rw [← e.finrank_eq]
  exact exteriorPower_finrank_eq 𝕜 V n k hn

/-- Uniform Fermi-Dirac probability for each indistinguishable `k`-fermion state over `n` boxes,
guarded on `k ≤ n`. -/
@[expose] noncomputable def fdProb (n k : ℕ) : ℝ :=
  if k ≤ n then 1 / (Nat.choose n k : ℝ) else 0

theorem fdProb_def (n k : ℕ) :
    fdProb n k = if k ≤ n then 1 / (Nat.choose n k : ℝ) else 0 :=
  rfl

@[simp, grind =]
theorem fdProb_eq_of_le {n k : ℕ} (hk : k ≤ n) :
    fdProb n k = 1 / (Nat.choose n k : ℝ) := by
  simp [fdProb, hk]

/-- When `k ≤ n`, every indistinguishable fermion state has strictly positive probability. -/
theorem fdProb_pos {n k : ℕ} (hk : k ≤ n) : 0 < fdProb n k := by
  rw [fdProb_eq_of_le hk]
  have hc : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  positivity

/-- When `k ≤ n`, the uniform Fermi-Dirac probability equals `k! / Nat.descFactorial n k`. -/
theorem fdProb_eq_factorial_div_descFactorial {n k : ℕ} (hk : k ≤ n) :
    fdProb n k = (k ! : ℝ) / (Nat.descFactorial n k : ℝ) := by
  rw [fdProb_eq_of_le hk, choose_cast_eq_descFactorial_div, one_div_div]

/-- The uniform Fermi-Dirac probabilities over all indistinguishable fermion states sum to `1`
when `k ≤ n`. -/
theorem sum_fdProb_eq_one {n k : ℕ} (hk : k ≤ n) :
    ∑ _q : Quotient (permSetoidInj n k), fdProb n k = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_fermionStates, nsmul_eq_mul, fdProb_eq_of_le hk]
  have hc : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk))
  exact mul_one_div_cancel hc

end FermiDirac

/-! ### Bose-Einstein statistics -/

section BoseEinstein

/-- Arbitrary box assignments of `k` particles to `n` boxes have cardinality `n ^ k`. -/
theorem card_bosonPlacements (n k : ℕ) : Fintype.card (Fin k → Fin n) = n ^ k := by
  simp

/-- Permutation equivalence on arbitrary box assignments `Fin k → Fin n`: two assignments represent
the same indistinguishable boson state when they differ by a particle permutation. -/
@[expose] def permSetoidFun (n k : ℕ) : Setoid (Fin k → Fin n) where
  r f g := ∃ e : Equiv.Perm (Fin k), ∀ i : Fin k, f (e i) = g i
  iseqv :=
    ⟨fun f ↦ ⟨1, fun _ ↦ rfl⟩,
     fun ⟨e, h⟩ ↦ ⟨e⁻¹, fun i ↦ by simpa using (h (e⁻¹ i)).symm⟩,
     fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁ * e₂, fun i ↦ by simp [h₁, h₂]⟩⟩

@[simp, grind =]
theorem permSetoidFun_iff (n k : ℕ) (f g : Fin k → Fin n) :
    (permSetoidFun n k).r f g ↔ ∃ e : Equiv.Perm (Fin k), ∀ i : Fin k, f (e i) = g i :=
  Iff.rfl

/-- Two box assignments are permutation-equivalent if and only if they have the same unordered
multiset `Sym.ofFn`. -/
theorem permSetoidFun_iff_ofFn_eq (n k : ℕ) (f g : Fin k → Fin n) :
    (permSetoidFun n k).r f g ↔ Sym.ofFn f = Sym.ofFn g := by
  rw [permSetoidFun_iff, Sym.ofFn_eq_ofFn_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, funext he⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e, fun _ ↦ rfl⟩

/-- Indistinguishable boson states (the permutation quotient of `Fin k → Fin n`) are equivalent to
unordered `k`-tuples `Sym (Fin n) k`. -/
@[expose] noncomputable def bosonStateEquiv (n k : ℕ) :
    Quotient (permSetoidFun n k) ≃ Sym (Fin n) k where
  toFun := Quotient.lift Sym.ofFn (fun f g h ↦ (permSetoidFun_iff_ofFn_eq n k f g).mp h)
  invFun s := ⟦Function.surjInv Sym.ofFn_surjective s⟧
  left_inv q := Quotient.inductionOn q fun f ↦
    Quotient.sound ((permSetoidFun_iff_ofFn_eq n k _ f).mpr
      (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn f)))
  right_inv s := Function.surjInv_eq Sym.ofFn_surjective s

@[simp]
theorem bosonStateEquiv_mk (n k : ℕ) (f : Fin k → Fin n) :
    bosonStateEquiv n k ⟦f⟧ = Sym.ofFn f :=
  rfl

/-- Fintype instance on indistinguishable boson states. -/
noncomputable instance instFintypeBosonState (n k : ℕ) :
    Fintype (Quotient (permSetoidFun n k)) :=
  Fintype.ofEquiv _ (bosonStateEquiv n k).symm

/-- Indistinguishable boson states are counted by `Nat.multichoose n k`. -/
theorem card_bosonStates (n k : ℕ) :
    Fintype.card (Quotient (permSetoidFun n k)) = Nat.multichoose n k := by
  rw [Fintype.card_congr (bosonStateEquiv n k), Sym.card_sym_eq_multichoose, Fintype.card_fin]

/-- Number of available bosonic slots after placing `i` bosons starting from `n` boxes: when at
least one slot is available, placing a particle occupies one slot and creates two new slots (before
and after the particle), yielding one net additional slot. -/
@[expose] def bosonSlots (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => if bosonSlots n i = 0 then 0 else (bosonSlots n i - 1) + 2

/-- With zero initial boxes, zero slots are available at every step. -/
theorem bosonSlots_zero_boxes (i : ℕ) : bosonSlots 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [bosonSlots, ih]

/-- For `0 < n`, placing each boson increases the number of available slots by `1`. -/
theorem bosonSlots_succ_of_pos {n : ℕ} (hn : 0 < n) (i : ℕ) :
    bosonSlots n (i + 1) = bosonSlots n i + 1 := by
  induction i with
  | zero =>
    conv_lhs => rw [bosonSlots]
    have h0 : bosonSlots n 0 ≠ 0 := Nat.ne_of_gt hn
    rw [ite_eq_right (fun h ↦ absurd h h0)]
    change (n - 1) + 2 = n + 1
    lia
  | succ i ih =>
    have hpos : bosonSlots n (i + 1) ≠ 0 := by
      rw [ih]
      exact Nat.succ_ne_zero _
    conv_lhs => rw [bosonSlots]
    rw [ite_eq_right (fun h ↦ absurd h hpos)]
    lia

/-- For `0 < n`, after `i` bosons have been placed, there are `n + i` available slots. -/
theorem bosonSlots_eq_add {n : ℕ} (hn : 0 < n) (i : ℕ) : bosonSlots n i = n + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [bosonSlots_succ_of_pos hn, ih, Nat.add_assoc]

/-- Recursive count of ordered bosonic slot-placements for `k` particles in `n` initial boxes. -/
@[expose] def bosonicSlotCount (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => bosonicSlotCount n k * bosonSlots n k

/-- The recursive slot-placement count equals the product of `bosonSlots n i` over `Fin k`. -/
theorem bosonicSlotCount_eq_prod (n k : ℕ) :
    bosonicSlotCount n k = ∏ i : Fin k, bosonSlots n i := by
  induction k with
  | zero => simp [bosonicSlotCount]
  | succ k ih => rw [bosonicSlotCount, Fin.prod_univ_castSucc, ih]; rfl

/-- The step-by-step slot-creation count equals the ascending factorial `Nat.ascFactorial n k`. -/
theorem bosonicSlotCount_eq_ascFactorial (n k : ℕ) :
    bosonicSlotCount n k = Nat.ascFactorial n k := by
  cases Nat.eq_zero_or_pos n with
  | inl hn =>
    subst hn
    cases k with
    | zero => rfl
    | succ k =>
      rw [bosonicSlotCount, bosonSlots_zero_boxes, Nat.mul_zero, Nat.zero_ascFactorial]
  | inr hn =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [bosonicSlotCount, ih, bosonSlots_eq_add hn, Nat.ascFactorial_succ, Nat.mul_comm]

/-- Sequential choices of slots `∀ i : Fin k, Fin (bosonSlots n i)` have cardinality
`Nat.ascFactorial n k`. -/
theorem card_bosonSlotPlacements (n k : ℕ) :
    Fintype.card (∀ i : Fin k, Fin (bosonSlots n i)) = Nat.ascFactorial n k := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, ← bosonicSlotCount_eq_prod, bosonicSlotCount_eq_ascFactorial]

/-- Relation between multichoose and ascending-factorial counts in `ℕ`. -/
theorem multichoose_mul_factorial_eq_ascFactorial (n k : ℕ) :
    Nat.multichoose n k * k ! = Nat.ascFactorial n k := by
  rw [Nat.multichoose_eq, Nat.mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose']

/-- Sequential bosonic slot-placements equal `k!` times the number of indistinguishable boson
states. -/
theorem card_bosonSlotPlacements_eq_card_bosonStates_mul_factorial (n k : ℕ) :
    Fintype.card (∀ i : Fin k, Fin (bosonSlots n i)) =
      Fintype.card (Quotient (permSetoidFun n k)) * k ! := by
  rw [card_bosonSlotPlacements, card_bosonStates, multichoose_mul_factorial_eq_ascFactorial]

/-- Real-valued formula for `Nat.multichoose n k` as `Nat.ascFactorial n k / k!`. -/
theorem multichoose_cast_eq_ascFactorial_div (n k : ℕ) :
    (Nat.multichoose n k : ℝ) = (Nat.ascFactorial n k : ℝ) / (k ! : ℝ) := by
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk]
  exact_mod_cast multichoose_mul_factorial_eq_ascFactorial n k

/-- Real-valued formula for `Nat.multichoose n k` in terms of `bosonicSlotCount n k`. -/
theorem multichoose_cast_eq_bosonicSlotCount_div (n k : ℕ) :
    (Nat.multichoose n k : ℝ) = (bosonicSlotCount n k : ℝ) / (k ! : ℝ) := by
  rw [bosonicSlotCount_eq_ascFactorial, multichoose_cast_eq_ascFactorial_div]

/-- Dimension of the `k`-th symmetric power of a free module of rank `n` over a ring with strong
rank condition. -/
theorem symmetricPower_finrank_eq (R : Type) {V : Type*} [CommRing R] [StrongRankCondition R]
    [AddCommGroup V] [Module R V] [Module.Free R V] (n k : ℕ) (hn : Module.finrank R V = n) :
    Module.finrank R (Sym[R]^k V) = Nat.multichoose n k := by
  rw [SymmetricPower.finrank_eq, hn]

/-- The bosonic subspace inside the `k`-fold tensor product `⨂[R]^k V`, given by the image of
symmetrization `SymmetricPower.toTensorPower`. -/
noncomputable def bosonicSubspace (R : Type) (V : Type*) [CommSemiring R] [AddCommMonoid V]
    [Module R V] (k : ℕ) : Submodule R (⨂[R]^k V) :=
  LinearMap.range (SymmetricPower.toTensorPower R (Fin k) V)

/-- In characteristic zero, the bosonic subspace of the `k`-fold tensor product of an
`n`-dimensional vector space has dimension `Nat.multichoose n k`. -/
theorem bosonicSubspace_finrank_eq (𝕜 : Type) (V : Type*) [Field 𝕜] [CharZero 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (n k : ℕ) (hn : Module.finrank 𝕜 V = n) :
    Module.finrank 𝕜 (bosonicSubspace 𝕜 V k) = Nat.multichoose n k := by
  have hk : IsUnit ((Fintype.card (Fin k)).factorial : 𝕜) := by
    rw [Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  let e : Sym[𝕜]^k V ≃ₗ[𝕜] bosonicSubspace 𝕜 V k :=
    LinearEquiv.ofInjective (SymmetricPower.toTensorPower 𝕜 (Fin k) V)
      (SymmetricPower.toTensorPower_injective hk)
  rw [← e.finrank_eq]
  exact symmetricPower_finrank_eq 𝕜 n k hn

/-- Uniform Bose-Einstein probability for each indistinguishable `k`-boson state over `n` boxes,
guarded on `0 < n ∨ k = 0`. -/
@[expose] noncomputable def beProb (n k : ℕ) : ℝ :=
  if 0 < n ∨ k = 0 then 1 / (Nat.multichoose n k : ℝ) else 0

theorem beProb_def (n k : ℕ) :
    beProb n k = if 0 < n ∨ k = 0 then 1 / (Nat.multichoose n k : ℝ) else 0 :=
  rfl

@[simp, grind =]
theorem beProb_eq_of_pos_or_zero {n k : ℕ} (h : 0 < n ∨ k = 0) :
    beProb n k = 1 / (Nat.multichoose n k : ℝ) := by
  simp [beProb, h]

private theorem multichoose_pos_of_pos_or_zero {n k : ℕ} (h : 0 < n ∨ k = 0) :
    0 < Nat.multichoose n k := by
  rw [Nat.multichoose_eq]
  rcases h with hn | rfl
  · exact Nat.choose_pos (by lia)
  · simp

/-- When `0 < n ∨ k = 0`, every indistinguishable boson state has strictly positive probability. -/
theorem beProb_pos {n k : ℕ} (h : 0 < n ∨ k = 0) : 0 < beProb n k := by
  rw [beProb_eq_of_pos_or_zero h]
  have hm : (0 : ℝ) < Nat.multichoose n k := Nat.cast_pos.mpr (multichoose_pos_of_pos_or_zero h)
  positivity

/-- When `0 < n ∨ k = 0`, the uniform Bose-Einstein probability equals
`k! / Nat.ascFactorial n k`. -/
theorem beProb_eq_factorial_div_ascFactorial {n k : ℕ} (h : 0 < n ∨ k = 0) :
    beProb n k = (k ! : ℝ) / (Nat.ascFactorial n k : ℝ) := by
  rw [beProb_eq_of_pos_or_zero h, multichoose_cast_eq_ascFactorial_div, one_div_div]

/-- The uniform Bose-Einstein probabilities over all indistinguishable boson states sum to `1`
when `0 < n ∨ k = 0`. -/
theorem sum_beProb_eq_one {n k : ℕ} (h : 0 < n ∨ k = 0) :
    ∑ _q : Quotient (permSetoidFun n k), beProb n k = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_bosonStates, nsmul_eq_mul,
    beProb_eq_of_pos_or_zero h]
  have hm : (Nat.multichoose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multichoose_pos_of_pos_or_zero h))
  exact mul_one_div_cancel hm

end BoseEinstein

/-! ### Maxwell-Boltzmann statistics -/

section MaxwellBoltzmann

/-- Occupation number of box `j : Fin n` under assignment `f : Fin k → Fin n`. -/
@[expose] def occCount {n k : ℕ} (f : Fin k → Fin n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ f i = j).card

theorem occCount_def {n k : ℕ} (f : Fin k → Fin n) (j : Fin n) :
    occCount f j = (Finset.univ.filter fun i : Fin k ↦ f i = j).card :=
  rfl

/-- The occupation numbers of any `k`-particle placement sum to `k`. -/
theorem sum_occCount {n k : ℕ} (f : Fin k → Fin n) :
    ∑ j : Fin n, occCount f j = k := by
  simp only [occCount]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- The occupation number `occCount f j` equals the subtype cardinality `{i : Fin k // f i = j}`. -/
theorem occCount_eq_card_subtype {n k : ℕ} (f : Fin k → Fin n) (j : Fin n) :
    occCount f j = Fintype.card {i : Fin k // f i = j} := by
  rw [occCount, Fintype.card_subtype]

/-- The occupation number `occCount f j` equals the multiplicity of `j` in `Sym.ofFn f`. -/
theorem occCount_eq_count_ofFn {n k : ℕ} (f : Fin k → Fin n) (j : Fin n) :
    occCount f j = Multiset.count j (Sym.ofFn f : Multiset (Fin n)) :=
  (Sym.count_coe_ofFn f j).symm

/-- Permuting the distinguishable particles preserves occupation numbers. -/
@[simp]
theorem occCount_comp_perm {n k : ℕ} (f : Fin k → Fin n) (e : Equiv.Perm (Fin k)) :
    occCount (f ∘ e) = occCount f := by
  ext j
  rw [occCount_eq_count_ofFn, occCount_eq_count_ofFn, Sym.ofFn_comp_perm]

/-- Two assignments have identical occupation numbers if and only if they differ by a particle
permutation. -/
theorem occCount_eq_iff_perm {n k : ℕ} (f g : Fin k → Fin n) :
    occCount f = occCount g ↔ (permSetoidFun n k).r f g := by
  rw [permSetoidFun_iff_ofFn_eq]
  constructor
  · intro h
    refine Sym.coe_injective (Multiset.ext.mpr fun j ↦ ?_)
    rw [← occCount_eq_count_ofFn, ← occCount_eq_count_ofFn, h]
  · intro h
    ext j
    rw [occCount_eq_count_ofFn, occCount_eq_count_ofFn, h]

/-- Pauli exclusion for occupation numbers: an injective placement places at most one particle in
each state. -/
theorem occCount_le_one_of_injective {n k : ℕ} (f : Fin k ↪ Fin n) (j : Fin n) :
    occCount f j ≤ 1 := by
  rw [occCount, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact f.injective (ha.trans hb.symm)

/-- Canonical identification of the partitioned slots `Σ j : Fin n, Fin (θ j)` (representing
boxes of sizes `θ 0, ..., θ (n - 1)` separated by dividers) with `Fin k` when `∑ j, θ j = k`. -/
@[expose] def partitionedSlotEquiv {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    (Σ j : Fin n, Fin (θ j)) ≃ Fin k :=
  finSigmaFinEquiv.trans (finCongr hθ)

/-- Canonical particle-to-box assignment obtained by filling the partitioned slots of `θ` in
order. -/
@[expose] def canonicalBoxAssign {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) : Fin k → Fin n :=
  fun i ↦ ((partitionedSlotEquiv θ hθ).symm i).1

/-- The canonical partitioned-slot assignment realizes the prescribed occupation numbers `θ`. -/
@[simp]
theorem occCount_canonicalBoxAssign {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    occCount (canonicalBoxAssign θ hθ) = θ := by
  ext j
  rw [occCount_eq_card_subtype]
  let e : {i : Fin k // canonicalBoxAssign θ hθ i = j} ≃ Fin (θ j) :=
    { toFun := fun ⟨i, hi⟩ ↦
        ⟨((partitionedSlotEquiv θ hθ).symm i).2.1,
          hi ▸ ((partitionedSlotEquiv θ hθ).symm i).2.2⟩
      invFun := fun t ↦ ⟨partitionedSlotEquiv θ hθ ⟨j, t⟩, by simp [canonicalBoxAssign]⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        ext1
        have hpair : (⟨j, ⟨((partitionedSlotEquiv θ hθ).symm i).2.1,
            hi ▸ ((partitionedSlotEquiv θ hθ).symm i).2.2⟩⟩ : Σ j', Fin (θ j')) =
            (partitionedSlotEquiv θ hθ).symm i := by
          refine Sigma.ext hi.symm ?_
          have hm : θ j = θ ((partitionedSlotEquiv θ hθ).symm i).1 := congrArg θ hi.symm
          exact (Fin.heq_ext_iff hm).mpr rfl
        have happ : partitionedSlotEquiv θ hθ ((partitionedSlotEquiv θ hθ).symm i) = i :=
          Equiv.apply_symm_apply (partitionedSlotEquiv θ hθ) i
        exact (congrArg (partitionedSlotEquiv θ hθ) hpair).trans happ
      right_inv := fun t ↦ by
        apply Fin.ext
        dsimp
        rw [Equiv.symm_apply_apply] }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Canonical ordered bijection from the partitioned slots `Σ j, Fin (θ j)` onto `Fin k`
compatible with a given assignment `f` having occupation numbers `θ`. -/
private noncomputable def fiberSlotEquiv {n k : ℕ} (θ : Fin n → ℕ) (f : Fin k → Fin n)
    (hf : occCount f = θ) : (Σ j : Fin n, Fin (θ j)) ≃ Fin k :=
  let hs : ∀ j : Fin n, (Finset.univ.filter fun i : Fin k ↦ f i = j).card = θ j := fun j ↦ by
    simpa [occCount] using congrFun hf j
  let e₁ : (Σ j : Fin n, Fin (θ j)) ≃ (Σ j : Fin n, {i : Fin k // f i = j}) :=
    Equiv.sigmaCongrRight fun j ↦
      ((Finset.univ.filter fun i : Fin k ↦ f i = j).orderIsoOfFin (hs j)).toEquiv.trans
        (Equiv.subtypeEquivRight fun i ↦ by simp)
  e₁.trans (Equiv.sigmaFiberEquiv f)

private theorem fiberSlotEquiv_fst_symm {n k : ℕ} (θ : Fin n → ℕ) (f : Fin k → Fin n)
    (hf : occCount f = θ) (i : Fin k) :
    ((fiberSlotEquiv θ f hf).symm i).1 = f i := by
  let s : Fin n → Finset (Fin k) := fun j ↦ Finset.univ.filter fun i' : Fin k ↦ f i' = j
  have hs : ∀ j : Fin n, (s j).card = θ j := fun j ↦ by
    simpa [s, occCount] using congrFun hf j
  let e₁ : (Σ j : Fin n, Fin (θ j)) ≃ (Σ j : Fin n, {i' : Fin k // f i' = j}) :=
    Equiv.sigmaCongrRight fun j ↦
      ((s j).orderIsoOfFin (hs j)).toEquiv.trans (Equiv.subtypeEquivRight fun i' ↦ by simp [s])
  have h1 : (fiberSlotEquiv θ f hf).symm i = e₁.symm ((Equiv.sigmaFiberEquiv f).symm i) := rfl
  rw [h1]
  have h2 : (e₁.symm ((Equiv.sigmaFiberEquiv f).symm i)).1 =
      ((Equiv.sigmaFiberEquiv f).symm i).1 := rfl
  rw [h2]
  rfl

private theorem fiberSlotEquiv_congr {n k : ℕ} (θ : Fin n → ℕ) {f g : Fin k → Fin n}
    (hfg : f = g) (hf : occCount f = θ) (hg : occCount g = θ) (x : Σ j : Fin n, Fin (θ j)) :
    fiberSlotEquiv θ f hf x = fiberSlotEquiv θ g hg x := by
  subst hfg
  rfl

private def sigmaFiberPermOfFstEq {α : Type*} {β : α → Type*}
    (ψ : Equiv.Perm (Σ a : α, β a)) (hψ : ∀ x, (ψ x).1 = x.1) :
    ∀ a : α, Equiv.Perm (β a) :=
  have hsymm : ∀ x, (ψ.symm x).1 = x.1 := fun x ↦ by
    simpa using (hψ (ψ.symm x)).symm
  fun a ↦
    { toFun := fun b ↦ cast (congrArg β (hψ ⟨a, b⟩)) (ψ ⟨a, b⟩).2
      invFun := fun b ↦ cast (congrArg β (hsymm ⟨a, b⟩)) (ψ.symm ⟨a, b⟩).2
      left_inv := fun b ↦ by
        have h1 : (⟨a, cast (congrArg β (hψ ⟨a, b⟩)) (ψ ⟨a, b⟩).2⟩ : Σ x, β x) = ψ ⟨a, b⟩ := by
          refine Sigma.ext (hψ ⟨a, b⟩).symm ?_
          exact cast_heq (congrArg β (hψ ⟨a, b⟩)) (ψ ⟨a, b⟩).2
        have h2 := Equiv.symm_apply_apply ψ ⟨a, b⟩
        rw [← h1] at h2
        exact eq_of_heq ((cast_heq _ _).trans (Sigma.ext_iff.mp h2).2)
      right_inv := fun b ↦ by
        have h1 : (⟨a, cast (congrArg β (hsymm ⟨a, b⟩)) (ψ.symm ⟨a, b⟩).2⟩ : Σ x, β x) =
            ψ.symm ⟨a, b⟩ := by
          refine Sigma.ext (hsymm ⟨a, b⟩).symm ?_
          exact cast_heq (congrArg β (hsymm ⟨a, b⟩)) (ψ.symm ⟨a, b⟩).2
        have h2 := Equiv.apply_symm_apply ψ ⟨a, b⟩
        rw [← h1] at h2
        exact eq_of_heq ((cast_heq _ _).trans (Sigma.ext_iff.mp h2).2) }

private theorem sigmaCongrRight_sigmaFiberPermOfFstEq {α : Type*} {β : α → Type*}
    (ψ : Equiv.Perm (Σ a : α, β a)) (hψ : ∀ x, (ψ x).1 = x.1) :
    Equiv.sigmaCongrRight (sigmaFiberPermOfFstEq ψ hψ) = ψ := by
  ext x
  · rcases x with ⟨a, b⟩
    exact (hψ ⟨a, b⟩).symm
  · rcases x with ⟨a, b⟩
    dsimp [sigmaFiberPermOfFstEq]
    exact cast_heq (congrArg β (hψ ⟨a, b⟩)) (ψ ⟨a, b⟩).2

/-- Bijection for the partitioned-slots argument: a permutation `π : Equiv.Perm (Fin k)` of `k`
distinguishable particles grouped into `n` boxes of fixed capacities `θ` decomposes uniquely into a
box assignment `f` with occupation numbers `θ` and a tuple of within-box permutations
`∀ j : Fin n, Equiv.Perm (Fin (θ j))`. -/
noncomputable def mbSlotPermEquiv {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    {f : Fin k → Fin n // occCount f = θ} × (∀ j : Fin n, Equiv.Perm (Fin (θ j))) ≃
      Equiv.Perm (Fin k) where
  toFun p :=
    ((fiberSlotEquiv θ p.1.1 p.1.2).symm.trans (Equiv.sigmaCongrRight p.2)).trans
      (partitionedSlotEquiv θ hθ)
  invFun π :=
    let f : Fin k → Fin n := canonicalBoxAssign θ hθ ∘ π
    have hf : occCount f = θ := by rw [occCount_comp_perm, occCount_canonicalBoxAssign]
    let ψ : Equiv.Perm (Σ j : Fin n, Fin (θ j)) :=
      (fiberSlotEquiv θ f hf).trans (π.trans (partitionedSlotEquiv θ hθ).symm)
    have hψ : ∀ x, (ψ x).1 = x.1 := fun x ↦ by
      have hfx : f (fiberSlotEquiv θ f hf x) = x.1 := by
        simpa [Equiv.symm_apply_apply] using
          (fiberSlotEquiv_fst_symm θ f hf (fiberSlotEquiv θ f hf x)).symm
      simpa [ψ, f, canonicalBoxAssign] using hfx
    (⟨f, hf⟩, sigmaFiberPermOfFstEq ψ hψ)
  left_inv p := by
    rcases p with ⟨⟨f, hf⟩, τ⟩
    dsimp only
    let π : Equiv.Perm (Fin k) :=
      ((fiberSlotEquiv θ f hf).symm.trans (Equiv.sigmaCongrRight τ)).trans
        (partitionedSlotEquiv θ hθ)
    have hf' : canonicalBoxAssign θ hθ ∘ π = f := by
      funext i
      simp only [Function.comp_apply, canonicalBoxAssign, π, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
      exact fiberSlotEquiv_fst_symm θ f hf i
    refine Prod.ext (Subtype.ext hf') ?_
    funext j
    refine Equiv.ext fun t ↦ ?_
    let f' : Fin k → Fin n := canonicalBoxAssign θ hθ ∘ π
    have hf'' : occCount f' = θ := by rw [occCount_comp_perm, occCount_canonicalBoxAssign]
    let ψ : Equiv.Perm (Σ j : Fin n, Fin (θ j)) :=
      (fiberSlotEquiv θ f' hf'').trans (π.trans (partitionedSlotEquiv θ hθ).symm)
    have hψ : ∀ x, (ψ x).1 = x.1 := fun x ↦ by
      have hfx : f' (fiberSlotEquiv θ f' hf'' x) = x.1 := by
        simpa [Equiv.symm_apply_apply] using
          (fiberSlotEquiv_fst_symm θ f' hf'' (fiberSlotEquiv θ f' hf'' x)).symm
      simpa [ψ, f', canonicalBoxAssign] using hfx
    have hψeq : ψ = Equiv.sigmaCongrRight τ := by
      refine Equiv.ext fun x ↦ ?_
      have hcongr : fiberSlotEquiv θ f' hf'' x = fiberSlotEquiv θ f hf x :=
        fiberSlotEquiv_congr θ hf' hf'' hf x
      change (partitionedSlotEquiv θ hθ).symm (π (fiberSlotEquiv θ f' hf'' x)) =
        Equiv.sigmaCongrRight τ x
      rw [hcongr]
      simp [π]
    have hσ := congrArg (fun g : Equiv.Perm (Σ j : Fin n, Fin (θ j)) ↦ g ⟨j, t⟩)
      ((sigmaCongrRight_sigmaFiberPermOfFstEq ψ hψ).trans hψeq)
    simp only [Equiv.sigmaCongrRight_apply] at hσ
    exact eq_of_heq (Sigma.ext_iff.mp hσ).2
  right_inv π := by
    dsimp only
    let f : Fin k → Fin n := canonicalBoxAssign θ hθ ∘ π
    have hf : occCount f = θ := by rw [occCount_comp_perm, occCount_canonicalBoxAssign]
    let ψ : Equiv.Perm (Σ j : Fin n, Fin (θ j)) :=
      (fiberSlotEquiv θ f hf).trans (π.trans (partitionedSlotEquiv θ hθ).symm)
    have hψ : ∀ x, (ψ x).1 = x.1 := fun x ↦ by
      have hfx : f (fiberSlotEquiv θ f hf x) = x.1 := by
        simpa [Equiv.symm_apply_apply] using
          (fiberSlotEquiv_fst_symm θ f hf (fiberSlotEquiv θ f hf x)).symm
      simpa [ψ, f, canonicalBoxAssign] using hfx
    rw [sigmaCongrRight_sigmaFiberPermOfFstEq ψ hψ]
    refine Equiv.ext fun i ↦ ?_
    change partitionedSlotEquiv θ hθ
      (ψ ((fiberSlotEquiv θ f hf).symm i)) = π i
    simp [ψ]

/-- Equivalence relation on `Equiv.Perm (Fin k)` identifying permutations that differ only by
reordering particles within the boxes of capacity `θ`. -/
@[expose] def withinBoxPermSetoid {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    Setoid (Equiv.Perm (Fin k)) where
  r π₁ π₂ := canonicalBoxAssign θ hθ ∘ π₁ = canonicalBoxAssign θ hθ ∘ π₂
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem withinBoxPermSetoid_iff {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k)
    (π₁ π₂ : Equiv.Perm (Fin k)) :
    (withinBoxPermSetoid θ hθ).r π₁ π₂ ↔
      canonicalBoxAssign θ hθ ∘ π₁ = canonicalBoxAssign θ hθ ∘ π₂ :=
  Iff.rfl

/-- Two particle permutations induce the same box assignment on `canonicalBoxAssign θ hθ` if and
only if they differ by a family of within-box permutations `τ : ∀ j, Equiv.Perm (Fin (θ j))`. -/
theorem withinBoxPermSetoid_iff_exists_within {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k)
    (π₁ π₂ : Equiv.Perm (Fin k)) :
    (withinBoxPermSetoid θ hθ).r π₁ π₂ ↔
      ∃ τ : ∀ j : Fin n, Equiv.Perm (Fin (θ j)),
        ∀ x : Σ j : Fin n, Fin (θ j),
          (partitionedSlotEquiv θ hθ).symm (π₂ ((partitionedSlotEquiv θ hθ) x)) =
            Equiv.sigmaCongrRight τ ((partitionedSlotEquiv θ hθ).symm
              (π₁ ((partitionedSlotEquiv θ hθ) x))) := by
  constructor
  · intro h
    let ψ : Equiv.Perm (Σ j : Fin n, Fin (θ j)) :=
      ((partitionedSlotEquiv θ hθ).trans
        (π₁.symm.trans (π₂.trans (partitionedSlotEquiv θ hθ).symm)))
    have hψ : ∀ x, (ψ x).1 = x.1 := fun x ↦ by
      have hx := congrFun h (π₁.symm ((partitionedSlotEquiv θ hθ) x))
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx
      simpa [ψ, canonicalBoxAssign] using hx.symm
    refine ⟨sigmaFiberPermOfFstEq ψ hψ, fun x ↦ ?_⟩
    rw [sigmaCongrRight_sigmaFiberPermOfFstEq]
    have hinv : ψ ((partitionedSlotEquiv θ hθ).symm (π₁ ((partitionedSlotEquiv θ hθ) x))) =
        (partitionedSlotEquiv θ hθ).symm (π₂ ((partitionedSlotEquiv θ hθ) x)) := by
      simp [ψ]
    exact hinv.symm
  · rintro ⟨τ, hτ⟩
    funext i
    have hi := hτ ((partitionedSlotEquiv θ hθ).symm i)
    have h1 := congrArg Sigma.fst hi
    simpa [canonicalBoxAssign] using h1.symm

/-- Quotient of `Equiv.Perm (Fin k)` by within-box reorderings is equivalent to the fiber of
assignments with occupation numbers `θ`. -/
noncomputable def withinBoxQuotientEquiv {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    Quotient (withinBoxPermSetoid θ hθ) ≃ {f : Fin k → Fin n // occCount f = θ} where
  toFun := Quotient.lift
    (fun π ↦ ⟨canonicalBoxAssign θ hθ ∘ π, by rw [occCount_comp_perm, occCount_canonicalBoxAssign]⟩)
    (fun _ _ h ↦ Subtype.ext h)
  invFun f := ⟦mbSlotPermEquiv θ hθ (f, 1)⟧
  left_inv q := Quotient.inductionOn q fun π ↦ by
    refine Quotient.sound ?_
    have h := congrArg (fun p ↦ p.1.1) ((mbSlotPermEquiv θ hθ).left_inv
      (⟨canonicalBoxAssign θ hθ ∘ π, by rw [occCount_comp_perm, occCount_canonicalBoxAssign]⟩, 1))
    dsimp only at h
    exact h
  right_inv f := by
    have h := congrArg (fun p ↦ p.1) ((mbSlotPermEquiv θ hθ).left_inv (f, 1))
    exact h

/-- Partitioned-slot identity in `ℕ`: the number of assignments with occupation numbers `θ` times
`∏ j, (θ j)!` equals `k!`. -/
theorem card_occFiber_mul_prod_factorial {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    Fintype.card {f : Fin k → Fin n // occCount f = θ} * ∏ j : Fin n, (θ j)! = k ! := by
  have hcard := Fintype.card_congr (mbSlotPermEquiv θ hθ)
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin] at hcard
  simpa [Fintype.card_perm, Fintype.card_fin] using hcard

/-- The fiber of assignments `Fin k → Fin n` with occupation numbers `θ` has cardinality
`Nat.multinomial Finset.univ θ`. -/
theorem card_occFiber {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    Fintype.card {f : Fin k → Fin n // occCount f = θ} = Nat.multinomial Finset.univ θ := by
  have hspec : Nat.multinomial Finset.univ θ * ∏ j : Fin n, (θ j)! = k ! := by
    rw [Nat.mul_comm, Nat.multinomial_spec, hθ]
  have hpos : 0 < ∏ j : Fin n, (θ j)! :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos (θ j)
  exact Nat.eq_of_mul_eq_mul_right hpos ((card_occFiber_mul_prod_factorial θ hθ).trans hspec.symm)

/-- Product of within-box factorials times the multinomial coefficient equals `k!`. -/
theorem multinomial_mul_prod_factorial {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    Nat.multinomial Finset.univ θ * ∏ j : Fin n, (θ j)! = k ! := by
  rw [Nat.mul_comm, Nat.multinomial_spec, hθ]

/-- Real-valued multinomial formula `(k! : ℝ) / ∏ j, ((θ j)! : ℝ)` when `∑ j, θ j = k`. -/
theorem multinomial_cast_eq_factorial_div {n k : ℕ} (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    (Nat.multinomial Finset.univ θ : ℝ) = (k ! : ℝ) / ∏ j : Fin n, ((θ j)! : ℝ) := by
  have hden : (∏ j : Fin n, ((θ j)! : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (θ j))
  rw [eq_div_iff hden]
  have hnat := multinomial_mul_prod_factorial θ hθ
  exact_mod_cast hnat

/-- Maxwell-Boltzmann probability of occupation-number vector `θ : Fin n → ℕ` for `k`
distinguishable particles in `n` boxes, guarded on `0 < n`. -/
@[expose] noncomputable def mbProb (n k : ℕ) (θ : Fin n → ℕ) : ℝ :=
  if 0 < n then (Nat.multinomial Finset.univ θ : ℝ) / (n : ℝ) ^ k else 0

theorem mbProb_def (n k : ℕ) (θ : Fin n → ℕ) :
    mbProb n k θ = if 0 < n then (Nat.multinomial Finset.univ θ : ℝ) / (n : ℝ) ^ k else 0 :=
  rfl

@[simp, grind =]
theorem mbProb_eq_of_pos {n k : ℕ} (hn : 0 < n) (θ : Fin n → ℕ) :
    mbProb n k θ = (Nat.multinomial Finset.univ θ : ℝ) / (n : ℝ) ^ k := by
  simp [mbProb, hn]

/-- When `0 < n` and `∑ j, θ j = k`, the Maxwell-Boltzmann probability equals
`(k! / ∏ j, (θ j)!) / n ^ k`. -/
theorem mbProb_eq_factorial_div {n k : ℕ} (hn : 0 < n) (θ : Fin n → ℕ) (hθ : ∑ j, θ j = k) :
    mbProb n k θ = ((k ! : ℝ) / ∏ j : Fin n, ((θ j)! : ℝ)) / (n : ℝ) ^ k := by
  rw [mbProb_eq_of_pos hn, multinomial_cast_eq_factorial_div θ hθ]

/-- Maxwell-Boltzmann probabilities are nonnegative. -/
theorem mbProb_nonneg (n k : ℕ) (θ : Fin n → ℕ) : 0 ≤ mbProb n k θ := by
  by_cases hn : 0 < n
  · rw [mbProb_eq_of_pos hn]
    positivity
  · simp [mbProb, hn]

/-- Multinomial coefficients over all occupation vectors summing to `k` sum to `n ^ k`. -/
theorem sum_multinomial_finAntidiagonal (n k : ℕ) :
    ∑ θ ∈ Finset.finAntidiagonal n k, Nat.multinomial Finset.univ θ = n ^ k := by
  have hpi := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℕ)) k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    one_pow, Finset.prod_const_one, Nat.cast_id] at hpi
  rw [hpi]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext θ
  simp

/-- Fintype instance on occupation-number vectors `θ : Fin n → ℕ` summing to `k`. -/
noncomputable scoped instance instFintypeSumEq (n k : ℕ) :
    Fintype {θ : Fin n → ℕ // ∑ j, θ j = k} :=
  Fintype.subtype (Finset.finAntidiagonal n k) fun _ ↦ Finset.mem_finAntidiagonal

/-- When `0 < n`, the Maxwell-Boltzmann probabilities over `Finset.finAntidiagonal n k` sum to
`1`. -/
theorem sum_mbProb_finAntidiagonal {n k : ℕ} (hn : 0 < n) :
    ∑ θ ∈ Finset.finAntidiagonal n k, mbProb n k θ = 1 := by
  simp_rw [mbProb_eq_of_pos hn, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : (∑ θ ∈ Finset.finAntidiagonal n k, (Nat.multinomial Finset.univ θ : ℝ)) =
      (n : ℝ) ^ k := by
    exact_mod_cast sum_multinomial_finAntidiagonal n k
  rw [hsum]
  have hpow : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  exact mul_inv_cancel₀ hpow

/-- When `0 < n`, the Maxwell-Boltzmann probabilities over all `θ : Fin n → ℕ` with `∑ j, θ j = k`
sum to `1`. -/
theorem sum_mbProb_eq_one {n k : ℕ} (hn : 0 < n) :
    ∑ θ : {θ : Fin n → ℕ // ∑ j, θ j = k}, mbProb n k θ.1 = 1 := by
  let e : {θ : Fin n → ℕ // ∑ j, θ j = k} ≃ ↥(Finset.finAntidiagonal n k) :=
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_finAntidiagonal).symm
  rw [Fintype.sum_equiv e (fun θ ↦ mbProb n k θ.1) (fun θ ↦ mbProb n k θ.1) (fun _ ↦ rfl),
    Finset.sum_coe_sort (Finset.finAntidiagonal n k)]
  exact sum_mbProb_finAntidiagonal hn

end MaxwellBoltzmann

/-! ### Two-coin example -/

section TwoCoins

/-- For two distinguishable coins (`n = 2`, `k = 2`), there are `2` assignments with one heads and
one tails (`θ = ![1, 1]`). -/
theorem twoCoin_multinomial : Nat.multinomial Finset.univ ![1, 1] = 2 := by
  rw [Nat.multinomial_univ_two]
  norm_num

/-- Fiber of two-coin assignments with one heads and one tails has cardinality `2`. -/
theorem twoCoin_card_occFiber :
    Fintype.card {f : Fin 2 → Fin 2 // occCount f = ![1, 1]} = 2 := by
  rw [card_occFiber ![1, 1] (by simp), twoCoin_multinomial]

/-- In Maxwell-Boltzmann statistics, two coins yield one heads and one tails with probability
`1 / 2`. -/
theorem twoCoin_mbProb : mbProb 2 2 ![1, 1] = 1 / 2 := by
  rw [mbProb_eq_of_pos (by decide), twoCoin_multinomial]
  norm_num

/-- In Maxwell-Boltzmann statistics, the probability of both coins showing the same face (`![2, 0]`
or `![0, 2]`) is `1 / 2`. -/
theorem twoCoin_mbProb_same_state :
    mbProb 2 2 ![2, 0] + mbProb 2 2 ![0, 2] = 1 / 2 := by
  rw [mbProb_eq_of_pos (by decide), mbProb_eq_of_pos (by decide),
    Nat.multinomial_univ_two, Nat.multinomial_univ_two]
  norm_num

/-- There are `3` indistinguishable two-boson states over `{H, T}`. -/
theorem twoCoin_card_bosonStates :
    Fintype.card (Quotient (permSetoidFun 2 2)) = 3 := by
  rw [card_bosonStates, Nat.multichoose_two]

/-- In Bose-Einstein statistics, two boson coins yield one heads and one tails with probability
`1 / 3`. -/
theorem twoCoin_beProb : beProb 2 2 = 1 / 3 := by
  rw [beProb_eq_of_pos_or_zero (Or.inl (by decide)), Nat.multichoose_two]
  norm_num

/-- In Bose-Einstein statistics, two boson coins land in the same state (`{H, H}` or `{T, T}`)
with probability `2 / 3`. -/
theorem twoCoin_beProb_same_state : 1 - beProb 2 2 = 2 / 3 := by
  rw [twoCoin_beProb]
  norm_num

/-- Two boson coins are strictly more likely to occupy the same state than two classical coins. -/
theorem twoCoin_boson_more_social :
    mbProb 2 2 ![2, 0] + mbProb 2 2 ![0, 2] < 1 - beProb 2 2 := by
  rw [twoCoin_mbProb_same_state, twoCoin_beProb_same_state]
  norm_num

/-- There is only `1` indistinguishable two-fermion state over `{H, T}`. -/
theorem twoCoin_card_fermionStates :
    Fintype.card (Quotient (permSetoidInj 2 2)) = 1 := by
  rw [card_fermionStates]
  decide

/-- In Fermi-Dirac statistics, two fermion coins yield one heads and one tails with probability
`1`. -/
theorem twoCoin_fdProb : fdProb 2 2 = 1 := by
  rw [fdProb_eq_of_le (by decide)]
  norm_num

/-- Pauli exclusion for two fermion coins: every distinction-preserving assignment `Fin 2 ↪ Fin 2`
places one coin in heads (`0`) and one in tails (`1`). -/
theorem twoCoin_fermion_pauli_exclusion (f : Fin 2 ↪ Fin 2) :
    occCount f = ![1, 1] := by
  have hsum := sum_occCount f
  rw [Fin.sum_univ_two] at hsum
  have h0 := occCount_le_one_of_injective f 0
  have h1 := occCount_le_one_of_injective f 1
  ext j
  fin_cases j
  · change occCount f 0 = 1
    lia
  · change occCount f 1 = 1
    lia

end TwoCoins

end Papers.arxiv_2208_00384
