module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Pinzauti, Daniela Bubboloni, "Power
   Graphs of Finite Groups", arXiv:2208.13042, https://arxiv.org/abs/2208.13042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13042.CycleWeightBounds
public import Papers.arxiv_2208_13042.Quotients
public import Papers.arxiv_2208_13042.Reconstruction

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes and Clarifications (`arXiv:2208.13042`)

All citations refer to `Thesis_Nicolas_Pinzauti.tex`
(`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged `SOURCE_LICENSE.txt`).
This module provides self-contained Lean 4 counterexamples on genuine groups and finite simple
graphs documenting every discrepancy between compiled statements or proof steps in
Pinzauti–Bubboloni, *Power Graphs of Finite Groups*, and the true mathematical statements
formalized and repaired in the companion modules:

1. **`\label{PG_transitive}` (`directedPowerGraph_not_transitive`)**: looplessness prevents full
   transitivity `(x, y), (y, z) ∈ A → (x, z) ∈ A` whenever `x` has order `≥ 3` (repaired by
   `directedPowerGraph_adj_trans_of_ne` under `x ≠ z`).
2. **`D_4` arc set in Chapter 2.1 (`dihedralFour_directed_arc_correction`)**: line 1068 lists
   `(a^2, a)` in `A_{\vec{P}(D_4)}` instead of `(a^3, a^2)`.
3. **`\label{FirstTypeMethod_1}`, Remarks, and Example criterion (`firstTypeMethod_counterexample`,
   `firstTypeNoProperDvd_closure_counterexample`)**: `\label{FirstTypeMethod_1}` and its companion
   remarks omit `[y]_N ≠ S` (`⟨y⟩ ≠ G`), failing for a generator of `C_{15}`; furthermore, line
   2942 claims `\hat{C} = ⟨y⟩` when no element order is properly divisible by `o(y)`, whereas
   `\hat{C} ≠ ⟨y⟩` in `D_{15}` (`N[y] = ⟨y⟩` holds instead; repaired by
   `closedNeighborSet_eq_zpowers_of_no_proper_dvd_orderOf` and
   `critical_firstType_of_no_proper_dvd_orderOf`).
4. **`C_{12}` closure and `D_{p^k}` (`k = 1`) in Chapter 3.2 (`c12_closure_counterexample`,
   `dihedralThree_not_secondType_counterexample`)**: line 2661 states `\hat{C}' = \hat{C}` in
   `C_{12}`, whereas `ofAdd 4 ∈ \hat{C}' \setminus \hat{C}`; line 2743 claims `[a]_N` in `D_{p^k}`
   is of the second type for all `k ∈ ℕ` (`k ≥ 1`), whereas for `k = 1` (`D_3`) `[a]_N` is of the
   first type (repaired by `dihedralGroup_primePow_secondType_critical` under `2 ≤ k`).
5. **`D_{15}` closure cardinalities (`dihedral15_closure_cardinalities_correction`)**: the true
   cardinalities of `\hat{[x]_N}` (`o(x) = 5`) and `\hat{[z]_N}` (`o(z) = 3`) in `D_{15}` are `13`
   and `11`, not `12` and `10`.
6. **`\label{open_twins=involution}` (`openTwinRel_refl_counterexample`)**: reflexivity `x O x`
   violates the characterization unless `x ≠ y` is imposed (repaired by `openTwinRel_iff_repaired`).
7. **Single-step `T`-quotient of `P(S_4)` (`s4_singleStep_twin_quotient_ne_one`)**: line 3856
   states that `P(S_4) / T` has `1` vertex, whereas `|P(S_4) / T| = 9` (`K_{1,8}`) and `3`
   iterated twin reductions (`9 → 2 → 1`) are needed to reach a single vertex.
8. **`\label{tame_quotient}` (i) (`tame_quotient_ineq_counterexample`)**: the component inequality
   is `c(Γ / ~) ≤ c(Γ)`, not `c(Γ) ≤ c(Γ / ~)` (repaired by `numComponents_quotientGraph_le`).
9. **`\label{orderBound}` (`orderBound_counterexample`)**: fails for finite elementary abelian
   `2`-groups of order `≥ 4` such as `C_2 × C_2` (`DihedralGroup 2`), whose power graph is
   acyclic (repaired by `maxCycleLength_ge_maxOrder_repaired` under `∃ x : G, 3 ≤ orderOf x`).
10. **`\label{Weigth-length}` (`weightLength_counterexample`)**: fails when `exp(G) ∣ 2`
    (`DihedralGroup 2` has `w_G = 1` and no cycles; repaired by
    `maxCycleLength_ge_maxWeight_add_one_repaired`).
11. **Proof-step witnesses**: `c3_diamondQuotient_card_two` (for `\label{C_nHamilton}`, where
    `P(C_3) / ◇` has only `2` vertices and is not Hamiltonian) and
    `zmod4_proper_nQuotient_ne_diamondQuotient` (for the remark `M_{o(G)} ≤ w_G + 1`, where
    `P*(C_4) / N` has size `1` while `P*(C_4) / ◇` has size `2`).
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 1. `\label{PG_transitive}` and `D_4` Arc List (Chapter 2.1) -/

/-- **Counterexample for `\label{PG_transitive}`**: on `G = Multiplicative (ZMod 3)`,
`x = ofAdd 1` and `y = ofAdd 2` satisfy `(directedPowerGraph G).Adj x y` and
`(directedPowerGraph G).Adj y x`, yet `¬ (directedPowerGraph G).Adj x x`.
(Repaired in `Basic.lean` as `directedPowerGraph_adj_trans_of_ne` adding `x ≠ z`.) -/
theorem directedPowerGraph_not_transitive :
    let G := Multiplicative (ZMod 3)
    let x : G := Multiplicative.ofAdd 1
    let y : G := Multiplicative.ofAdd 2
    (directedPowerGraph G).Adj x y ∧ (directedPowerGraph G).Adj y x ∧
      ¬ (directedPowerGraph G).Adj x x := by
  intro G x y
  have hxy : x ≠ y := by decide
  have hy_in : y ∈ Subgroup.zpowers x := ⟨(2 : ℤ), by decide⟩
  have hx_in : x ∈ Subgroup.zpowers y := ⟨(2 : ℤ), by decide⟩
  exact ⟨⟨hxy, hy_in⟩, ⟨hxy.symm, hx_in⟩, directedPowerGraph_isLoopless x⟩

/-- **Correction for `D_4` arc set (Chapter 2.1, line 1068)**: in `DihedralGroup 4`, `(a^2, a)` is
not an arc of `directedPowerGraph (DihedralGroup 4)` (since `o(a^2) = 2 < 4 = o(a)`), whereas
`(a^3, a^2)` is an arc. -/
theorem dihedralFour_directed_arc_correction :
    ¬ (directedPowerGraph (DihedralGroup 4)).Adj (DihedralGroup.r 2) (DihedralGroup.r 1) ∧
      (directedPowerGraph (DihedralGroup 4)).Adj (DihedralGroup.r 3) (DihedralGroup.r 2) := by
  rw [directedPowerGraph_dihedralFour_adj_iff, directedPowerGraph_dihedralFour_adj_iff]
  decide

/-! ### 2. `\label{FirstTypeMethod_1}`, `C_{12}` Closure, and `D_{15}` Cardinalities (Chapter 3) -/

/-- **Counterexample for `\label{FirstTypeMethod_1}` and immediate Remarks**: for the generator
`y = ofAdd 1` in `C_{15} = Multiplicative (ZMod 15)`, `orderOf y = 15` is not a prime power,
`Nat.totient 15 = 3 ^ 2 - 1`, `closureN (nClass y) ⊆ Subgroup.zpowers y`,
`(Group.powerGraph _).closedNeighborSet y = Subgroup.zpowers y`, and
`Subgroup.centralizer {y} = Subgroup.zpowers y`, yet `nClass y = universalVerts` and
`¬ IsFirstType (nClass y)`. (Repaired in `CriticalClasses.lean` as
`critical_firstType_of_closureN_subset`.) -/
theorem firstTypeMethod_counterexample :
    let G := Multiplicative (ZMod 15)
    let y : G := Multiplicative.ofAdd 1
    orderOf y = 15 ∧ ¬ IsPrimePow (orderOf y) ∧ Nat.totient (orderOf y) = 3 ^ 2 - 1 ∧
      (Group.powerGraph G).closedNeighborSet y = (Subgroup.zpowers y : Set G) ∧
      Subgroup.centralizer ({y} : Set G) = Subgroup.zpowers y ∧
      closureN (nClass y) ⊆ (Subgroup.zpowers y : Set G) ∧
      nClass y = (Group.powerGraph G).universalVerts ∧
      ¬ IsFirstType (nClass y) := by
  intro G y
  have hz := zmod_fifteen_generator_not_firstType
  have hnpp : ¬ IsPrimePow (15 : ℕ) := fun ⟨p, k, hp, _, hpk⟩ ↦ by
    have hp' := Nat.prime_iff.mpr hp
    have h3 := (hp'.dvd_iff_eq (by decide)).mp
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 3 ∣ 15)))
    have h5 := (hp'.dvd_iff_eq (by decide)).mp
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 5 ∣ 15)))
    omega
  exact ⟨hz.1, by rw [hz.1]; exact hnpp, by rw [hz.1]; decide, hz.2.2.1, hz.2.2.2.1,
    hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2⟩

/-- **Counterexample for the Example criterion in Chapter 3.2 (lines 2941–2949)**: in
`G = DihedralGroup 15`, `y = DihedralGroup.r 1` satisfies `orderOf y = 15`, `¬ IsPrimePow 15`,
`Nat.totient 15 = 3 ^ 2 - 1`, `Subgroup.zpowers y ≠ ⊤`, and no `x : G` has order properly
divisible by `15`, yet `closureN (nClass y) ≠ (Subgroup.zpowers y : Set G)` (`N[y] = ⟨y⟩` holds
instead; repaired in `CriticalClasses.lean` as
`closedNeighborSet_eq_zpowers_of_no_proper_dvd_orderOf` and
`critical_firstType_of_no_proper_dvd_orderOf`). -/
theorem firstTypeNoProperDvd_closure_counterexample :
    let G := DihedralGroup 15
    let y : G := DihedralGroup.r 1
    orderOf y = 15 ∧ ¬ IsPrimePow (orderOf y) ∧ Nat.totient (orderOf y) = 3 ^ 2 - 1 ∧
      (∀ x : G, orderOf y ∣ orderOf x → orderOf x = orderOf y) ∧
      (Group.powerGraph G).closedNeighborSet y = (Subgroup.zpowers y : Set G) ∧
      closureN (nClass y) ≠ (Subgroup.zpowers y : Set G) := by
  intro G y
  have hy_ord : orderOf y = 15 := DihedralGroup.orderOf_r_one
  have hnpp : ¬ IsPrimePow (15 : ℕ) := fun ⟨p, k, hp, _, hpk⟩ ↦ by
    have hp' := Nat.prime_iff.mpr hp
    have h3 := (hp'.dvd_iff_eq (by decide)).mp
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 3 ∣ 15)))
    have h5 := (hp'.dvd_iff_eq (by decide)).mp
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 5 ∣ 15)))
    omega
  have hr15 : ∀ i : ZMod 15, (DihedralGroup.r i : DihedralGroup 15) ^ 15 = 1 := by decide
  have hno : ∀ x : G, orderOf y ∣ orderOf x → orderOf x = orderOf y := by
    intro x hdiv
    rw [hy_ord] at hdiv ⊢
    cases x with
    | r i =>
      exact Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (hr15 i)) hdiv
    | sr i =>
      rw [DihedralGroup.orderOf_sr] at hdiv
      omega
  have hd := dihedralGroup_fifteen_firstType_critical
  exact ⟨hy_ord, by rw [hy_ord]; exact hnpp, by rw [hy_ord]; decide, hno, hd.2.2.1, hd.2.2.2⟩

/-- **Counterexample for `D_{p^k}` second-type claim at `k = 1` (Chapter 3.2, line 2743)**: for
`p = 3` and `k = 1`, in `G = DihedralGroup (3 ^ 1)`, `a = DihedralGroup.r 1` satisfies
`IsFirstType (nClass a)`, every `z ∈ nClass a` has prime order `3`, and `¬ IsSecondType (nClass a)`
(repaired in `CriticalClasses.lean` as `dihedralGroup_primePow_secondType_critical` under
`2 ≤ k`). -/
theorem dihedralThree_not_secondType_counterexample :
    let G := DihedralGroup (3 ^ 1)
    let a : G := DihedralGroup.r 1
    Nat.Prime 3 ∧ (∀ z ∈ nClass a, orderOf z = 3) ∧
      IsFirstType (nClass a) ∧ ¬ IsSecondType (nClass a) ∧
      ∀ p r s : ℕ, ¬ IsSecondTypeWith (nClass a) p r s := by
  intro G a
  have hr3 : ∀ i : ZMod 3, (DihedralGroup.r i : DihedralGroup 3) ^ 3 = 1 := by decide
  have hord_le : ∀ u : DihedralGroup 3, orderOf u ≤ 3 := fun u ↦ by
    cases u with
    | r i => exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (hr3 i))
    | sr i => rw [DihedralGroup.orderOf_sr]; decide
  have hmem_iff : ∀ u v : DihedralGroup 3,
      v ∈ Subgroup.zpowers u ↔ ∃ m : Fin 3, u ^ (m : ℕ) = v := by
    intro u v
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨(m : ℤ), by simpa using hm⟩⟩
    rw [← zpow_mod_orderOf] at hk
    have hpos : (0 : ℤ) < orderOf u := Nat.cast_pos.mpr (orderOf_pos u)
    have h0 := Int.emod_nonneg k hpos.ne'
    have hlt : k % (orderOf u : ℤ) < 3 :=
      (Int.emod_lt_of_pos k hpos).trans_le (Nat.cast_le.mpr (hord_le u))
    refine ⟨⟨(k % (orderOf u : ℤ)).toNat, by omega⟩, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, hk]
  have hnRel_a : ∀ z : DihedralGroup 3,
      z ∈ nClass a ↔ z = DihedralGroup.r 1 ∨ z = DihedralGroup.r 2 := by
    intro z
    rw [mem_nClass_iff, nRel_def, Set.ext_iff]
    simp only [SimpleGraph.mem_closedNeighborSet, Group.powerGraph_adj, hmem_iff]
    change (∀ w : DihedralGroup 3, _) ↔ _
    revert z; decide
  have hdia_a : nClass a = diamondClass a := by
    ext z
    rw [hnRel_a, mem_diamondClass_iff, diamondRel_iff_zpowers_eq, Subgroup.ext_iff]
    simp only [hmem_iff]
    change (z = DihedralGroup.r 1 ∨ z = DihedralGroup.r 2) ↔ (∀ x : DihedralGroup 3, _)
    revert z; decide
  have hne_star : nClass a ≠ (Group.powerGraph G).universalVerts := fun hstar ↦ by
    have h1 : (1 : G) ∈ nClass a :=
      hstar ▸ mem_universalVerts_iff.mpr fun _ hy ↦ Group.powerGraph_adj_one_left.mpr hy.symm
    rcases (hnRel_a 1).mp h1 with h | h <;> revert h <;> decide
  have hfirst : IsFirstType (nClass a) := ⟨⟨a, rfl⟩, hne_star, ⟨a, hdia_a⟩⟩
  have hall3 : ∀ z ∈ nClass a, orderOf z = 3 := by
    intro z hz
    rcases (hnRel_a z).mp hz with rfl | rfl
    · exact DihedralGroup.orderOf_r_one
    · have h2 : (DihedralGroup.r 2 : DihedralGroup 3) = a⁻¹ := by decide
      rw [h2, orderOf_inv]
      exact DihedralGroup.orderOf_r_one
  exact ⟨by decide, hall3, hfirst, isFirstType_not_isSecondType hfirst,
    fun p r s h2 ↦ isFirstType_not_isSecondType hfirst ⟨p, r, s, h2⟩⟩

/-- **Counterexample for `C_{12}` closures (Chapter 3.2, line 2661)**: in
`C_{12} = Multiplicative (ZMod 12)`, for the order-`6` element `y = ofAdd 2` and the order-`3`
element `y' = ofAdd 4`, `closureN (nClass y) ≠ closureN (nClass y')` because `y'` lies in
`closureN (nClass y')` but not in `closureN (nClass y)`. -/
theorem c12_closure_counterexample :
    let G := Multiplicative (ZMod 12)
    let y : G := Multiplicative.ofAdd 2
    let y' : G := Multiplicative.ofAdd 4
    y' ∉ closureN (nClass y) ∧ y' ∈ closureN (nClass y') ∧
      closureN (nClass y) ≠ closureN (nClass y') := by
  have hc := c12_closure_example
  exact ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩

/-- **Correction for `D_{15}` (Chapter 3.3, line 3331)**: in `DihedralGroup 15`, the closures of
`[r 3]_N` (`orderOf = 5`) and `[r 5]_N` (`orderOf = 3`) have cardinalities `13` and `11`
(including `1`), rather than `12` and `10`. -/
theorem dihedral15_closure_cardinalities_correction :
    let G := DihedralGroup 15
    let x : G := DihedralGroup.r 3
    let z : G := DihedralGroup.r 5
    Nat.card (closureN (nClass x)) = 13 ∧ Nat.card (closureN (nClass z)) = 11 ∧
      Nat.card (closureN (nClass x)) ≠ 12 ∧ Nat.card (closureN (nClass z)) ≠ 10 := by
  have hd := dihedralGroup_fifteen_reconstruction_example
  exact ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by omega, by omega⟩

/-! ### 3. Quotients (`\label{open_twins=involution}`, `P(S_4)/T`) -/

/-- **Counterexample for `\label{open_twins=involution}`**: in `G = Multiplicative (ZMod 3)`,
`x = ofAdd 1` satisfies `openTwinRel (Group.powerGraph G) x x` (since `openTwinRel` is
reflexive), while `orderOf x = 3 ≠ 2`; likewise `openTwinRel (Group.powerGraph G) 1 1` holds
with `orderOf (1 : G) = 1 ≠ 2`. (Repaired in `Quotients.lean` as `openTwinRel_iff_repaired`.) -/
theorem openTwinRel_refl_counterexample :
    let G := Multiplicative (ZMod 3)
    let x : G := Multiplicative.ofAdd 1
    openTwinRel (Group.powerGraph G) x x ∧ orderOf x ≠ 2 ∧
      openTwinRel (Group.powerGraph G) (1 : G) 1 ∧ orderOf (1 : G) ≠ 2 := by
  intro G x
  have hord_x : orderOf x = 3 := by
    change orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  exact ⟨openTwinRel_equivalence _ |>.refl x, by omega,
    openTwinRel_equivalence _ |>.refl 1, by simp⟩

/-- **Correction for single-step `T`-quotient of `P(S_4)` (Chapter 5.1, line 3856)**: for
`G = Equiv.Perm (Fin 4)`, `Nat.card (Quotient (twinSetoid (Group.powerGraph G))) = 9 ≠ 1` (the
star graph `K_{1,8}`, requiring `3` iterated twin reductions `9 → 2 → 1` in `s4_quotients_example`).
-/
theorem s4_singleStep_twin_quotient_ne_one :
    let G := Equiv.Perm (Fin 4)
    Nat.card (Quotient (twinSetoid (Group.powerGraph G))) = 9 ∧
      Nat.card (Quotient (twinSetoid (Group.powerGraph G))) ≠ 1 := by
  have hs := s4_quotients_example
  exact ⟨hs.2.2.2.1, by omega⟩

/-- **Counterexample for `\label{tame_quotient}` (i)**: for the empty simple graph
`Γ = ⊥ : SimpleGraph (Fin 2)` and the total setoid `s = ⊤ : Setoid (Fin 2)`, `numComponents Γ = 2`
while `numComponents (Γ.quotientGraph s) = 1`, refuting `c(Γ) ≤ c(Γ / ~)`.
(Repaired in `Quotients.lean` as `numComponents_quotientGraph_le`.) -/
theorem tame_quotient_ineq_counterexample :
    let Γ : SimpleGraph (Fin 2) := ⊥
    let s : Setoid (Fin 2) := ⊤
    numComponents Γ = 2 ∧ numComponents (Γ.quotientGraph s) = 1 ∧
      ¬ (numComponents Γ ≤ numComponents (Γ.quotientGraph s)) := by
  intro Γ s
  have hcomp_bot : numComponents Γ = 2 := by
    let e : Fin 2 ≃ Γ.ConnectedComponent := Equiv.ofBijective Γ.connectedComponentMk ⟨by
      intro a b hab
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hab
      cases w with
      | nil => rfl
      | cons hadj _ => exact (hadj : False).elim,
      fun C ↦ C.exists_rep⟩
    rw [numComponents_def, ← Nat.card_congr e, Nat.card_fin]
  have hcomp_quot : numComponents (Γ.quotientGraph s) = 1 := by
    have hsub : Subsingleton (Γ.quotientGraph s).ConnectedComponent := ⟨fun C₁ C₂ ↦ by
      obtain ⟨q₁, rfl⟩ := C₁.exists_rep
      obtain ⟨q₂, rfl⟩ := C₂.exists_rep
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
      exact congrArg (Γ.quotientGraph s).connectedComponentMk (Quotient.sound trivial)⟩
    have hne : Nonempty (Γ.quotientGraph s).ConnectedComponent :=
      ⟨(Γ.quotientGraph s).connectedComponentMk (Quotient.mk s 0)⟩
    exact Nat.card_unique
  exact ⟨hcomp_bot, hcomp_quot, by omega⟩

/-! ### 4. `\label{orderBound}` and `\label{Weigth-length}`: Exponent-2 Counterexamples -/

/-- **Counterexample for `\label{orderBound}`**: `DihedralGroup 2 ≅ C_2 × C_2` satisfies
`|G| = 4 ≥ 3` and `Monoid.maxOrder G = 2`, yet `maxCycleLength (Group.powerGraph G) = 0 < 2`.
(Repaired in `CycleWeightBounds.lean` as `maxCycleLength_ge_maxOrder_repaired`.) -/
theorem orderBound_counterexample :
    let G := DihedralGroup 2
    3 ≤ Nat.card G ∧ Monoid.maxOrder G = 2 ∧
      (maxCycleLength (Group.powerGraph G) : ℕ∞) < Monoid.maxOrder G := by
  intro G
  have hdt := dihedralTwo_no_cycle
  have hcard : Nat.card G = 4 := hdt.1
  have hmax : Monoid.maxOrder G = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, _, hx⟩ := Monoid.exists_orderOf_eq_maxOrder
        (show Monoid.maxOrder G < ⊤ from
          Monoid.maxOrder_lt_top_iff_exponentExists.mpr Monoid.ExponentExists.of_finite)
      rw [← hx]
      exact Nat.cast_le.mpr (hdt.2.1 x)
    · have hle := Monoid.extOrderOf_le_maxOrder (DihedralGroup.sr 0 : DihedralGroup 2)
      rwa [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite _), DihedralGroup.orderOf_sr] at hle
  have hcyc0 : maxCycleLength (Group.powerGraph G) = 0 := hdt.2.2.2.1
  refine ⟨by omega, hmax, ?_⟩
  rw [hmax, hcyc0]
  decide

/-- **Counterexample for `\label{Weigth-length}`**: `DihedralGroup 2 ≅ C_2 × C_2` has
`maxPathWeight G = 1`, yet `maxCycleLength (Group.powerGraph G) = 0 < maxPathWeight G + 1`.
(Repaired in `CycleWeightBounds.lean` as `maxCycleLength_ge_maxWeight_add_one_repaired`.) -/
theorem weightLength_counterexample :
    let G := DihedralGroup 2
    maxPathWeight G = 1 ∧ maxCycleLength (Group.powerGraph G) < maxPathWeight G + 1 := by
  have hdt := dihedralTwo_no_cycle
  have hcyc0 : maxCycleLength (Group.powerGraph (DihedralGroup 2)) = 0 := hdt.2.2.2.1
  have hwt1 : maxPathWeight (DihedralGroup 2) = 1 := hdt.2.2.2.2
  exact ⟨hwt1, by omega⟩

/-! ### 5. Proof-Step Witnesses (`\label{C_nHamilton}` and Remark `M_{o(G)} ≤ w_G + 1`) -/

/-- **Proof-step witness for `\label{C_nHamilton}`**: for `G = Multiplicative (ZMod 3)` (`|G| = 3`),
`P(C_3) / ◇` has cardinality `2`, so `P(C_3) / ◇` contains no cycle of length `≥ 3` and is not
Hamiltonian (even though `P(C_3)` itself is Hamiltonian by `cyclic_powerGraph_isHamiltonian`). -/
theorem c3_diamondQuotient_card_two :
    let G := Multiplicative (ZMod 3)
    Nat.card G = 3 ∧
      Nat.card (Quotient (diamondSetoid G)) = 2 ∧
      (∀ [Fintype (Quotient (diamondSetoid G))] [DecidableEq (Quotient (diamondSetoid G))],
        ¬ ((Group.powerGraph G).quotientGraph (diamondSetoid G)).IsHamiltonian) := by
  classical
  intro G
  have hcardG : Nat.card G = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let c₀ : Quotient (diamondSetoid G) := Quotient.mk (diamondSetoid G) 1
  let c₁ : Quotient (diamondSetoid G) := Quotient.mk (diamondSetoid G) (Multiplicative.ofAdd 1)
  have hne : c₀ ≠ c₁ := fun h ↦ by
    have hzp := diamondRel_iff_zpowers_eq.mp (Quotient.exact (s := diamondSetoid G) h)
    have hcard_eq := congrArg (fun H : Subgroup G ↦ Nat.card H) hzp
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_one, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_one] at hcard_eq
    omega
  have hcov : ∀ q : Quotient (diamondSetoid G), q = c₀ ∨ q = c₁ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨y, rfl⟩ : ∃ y : ZMod 3, Multiplicative.ofAdd y = x := ⟨Multiplicative.toAdd x, rfl⟩
    fin_cases y
    · left; rfl
    · right; rfl
    · right
      refine Quotient.sound (s := diamondSetoid G) (diamondRel_iff_zpowers_eq.mpr ?_)
      have h21 : Multiplicative.ofAdd (2 : ZMod 3) = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ := by
        decide
      change Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 3)) =
        Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3))
      rw [h21, Subgroup.zpowers_inv]
  let e : Quotient (diamondSetoid G) ≃ Bool :=
    { toFun := fun q ↦ if q = c₀ then false else true
      invFun := fun b ↦ if b then c₁ else c₀
      left_inv := fun q ↦ by
        rcases hcov q with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
  have hcard_q : Nat.card (Quotient (diamondSetoid G)) = 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  refine ⟨hcardG, hcard_q, fun hHam ↦ ?_⟩
  have hcard_fin : Fintype.card (Quotient (diamondSetoid G)) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard_q]
  obtain ⟨v, w, hw⟩ := hHam (by rw [hcard_fin]; decide)
  have h3 : 3 ≤ w.length := hw.isCycle.three_le_length
  have hle : w.support.dropLast.length ≤ 2 :=
    hcard_fin ▸ hw.isCycle.nodup_dropLast_support.length_le_card
  rw [List.length_dropLast, w.length_support] at hle
  omega

/-- **Proof-step witness for Remark `M_{o(G)} ≤ w_G + 1` (line 4516)**: for
`G = Multiplicative (ZMod 4)` (cyclic of prime-power order `4`), `P*(G) / N` has `1` vertex while
`P*(G) / ◇` has `2` vertices, refuting the claim `P*(⟨x⟩) / ◇ = P*(⟨x⟩) / N` in that proof. -/
theorem zmod4_proper_nQuotient_ne_diamondQuotient :
    let G := Multiplicative (ZMod 4)
    Nat.card (Quotient (properNSetoid G)) = 1 ∧
      Nat.card (Quotient (properDiamondSetoid G)) = 2 := by
  classical
  intro G
  have hcardG : Nat.card G = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcyc : IsCyclic G := by
    change IsCyclic (Multiplicative (ZMod 4))
    infer_instance
  have htop : Group.powerGraph G = ⊤ :=
    powerGraph_eq_top_iff_of_isCyclic.mpr (.inr (hcardG ▸ ⟨2, 2, by decide, by decide, rfl⟩))
  have hN_univ : ∀ x : G, (Group.powerGraph G).closedNeighborSet x = Set.univ := fun x ↦
    mem_universalVerts_iff_closedNeighborSet_eq_univ.mp
      (universalVerts_eq_univ_iff.mpr htop ▸ Set.mem_univ x)
  have hsub_N : Subsingleton (Quotient (properNSetoid G)) := ⟨fun q₁ q₂ ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (s := properNSetoid G)
      (by change nRel G x.1 y.1; rw [nRel_def, hN_univ, hN_univ])⟩
  have hne_N : Nonempty (Quotient (properNSetoid G)) :=
    ⟨Quotient.mk (properNSetoid G) ⟨Multiplicative.ofAdd 1, by decide⟩⟩
  have hcard_N : Nat.card (Quotient (properNSetoid G)) = 1 := Nat.card_unique
  let x₁ : {g : G // g ≠ 1} := ⟨Multiplicative.ofAdd 1, by decide⟩
  let x₂ : {g : G // g ≠ 1} := ⟨Multiplicative.ofAdd 2, by decide⟩
  let c₁ := Quotient.mk (properDiamondSetoid G) x₁
  let c₂ := Quotient.mk (properDiamondSetoid G) x₂
  have hx1_ord : orderOf x₁.1 = 4 := by
    change orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hx2_ord : orderOf x₂.1 = 2 := by
    change orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_iff (by decide)]
    exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m; decide⟩
  have hne_D : c₁ ≠ c₂ := fun h ↦ by
    have hzp := diamondRel_iff_zpowers_eq.mp (Quotient.exact (s := properDiamondSetoid G) h)
    have hcard_eq := congrArg (fun H : Subgroup G ↦ Nat.card H) hzp
    rw [Nat.card_zpowers, Nat.card_zpowers, hx1_ord, hx2_ord] at hcard_eq
    omega
  have hcov_D : ∀ q : Quotient (properDiamondSetoid G), q = c₁ ∨ q = c₂ := fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨y, rfl⟩ : ∃ y : ZMod 4, Multiplicative.ofAdd y = x := ⟨Multiplicative.toAdd x, rfl⟩
    fin_cases y
    · exact absurd rfl hx
    · left; rfl
    · right; rfl
    · left
      refine Quotient.sound (s := properDiamondSetoid G) (diamondRel_iff_zpowers_eq.mpr ?_)
      have h31 : Multiplicative.ofAdd (3 : ZMod 4) = (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ := by
        decide
      change Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 4)) =
        Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4))
      rw [h31, Subgroup.zpowers_inv]
  let e : Quotient (properDiamondSetoid G) ≃ Bool :=
    { toFun := fun q ↦ if q = c₁ then false else true
      invFun := fun b ↦ if b then c₂ else c₁
      left_inv := fun q ↦ by
        rcases hcov_D q with rfl | rfl
        · simp
        · simp [hne_D.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne_D.symm] }
  exact ⟨hcard_N, by rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide⟩

end Papers.arxiv_2208_13042
