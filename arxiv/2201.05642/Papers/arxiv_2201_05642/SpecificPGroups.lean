module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariagrazia Bianchi, Rachel D. Camina,
   and Mark L. Lewis, "Conjugacy classes of maximal cyclic subgroups and nilpotence class of
   p-groups", arXiv:2201.05642 (v1), https://arxiv.org/abs/2201.05642. Original paper copyright
   (c) 2022 Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Papers.arxiv_2201_05642.Defs

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.PrimeCube
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Papers.arxiv_2201_05642.LowerCentralExponent
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Maximal-Class $2$-Group Families and Odd-Prime Heisenberg $p$-Groups

Concrete evaluations of the maximal cyclic conjugacy class count $\eta(G)$, nilpotency class,
cardinality, noncyclicity, and lower-central-series exponent under standard Lean axioms for
Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, *Conjugacy classes of maximal cyclic
subgroups and nilpotence class of $p$-groups* (`arXiv:2201.05642v1`):

1. **Dihedral $2$-groups and the $D_8$ (`DihedralGroup 4`) benchmark**:
   For every even $n \in \mathbb{N}$, `DihedralGroup n` is noncyclic and satisfies
   `maxCyclicConjCount (DihedralGroup n) = 3` (represented by the rotation subgroup together with
   the two reflection conjugacy classes `zpowers (sr 0)` and `zpowers (sr 1)`). Specializing to
   $n = 2^m$ ($m \ge 1$) establishes $\eta(G) = 3$ for all dihedral $2$-groups, and specializing to
   $D_8$ (`DihedralGroup 4`) gives noncyclicity, order $2^3$, nilpotency class $2$, and $\eta = 3$.
2. **Generalized quaternion and semidihedral $2$-groups**:
   Every generalized quaternion group `QuaternionGroup n` with $2 \le n$ and `Even n` (in particular
   every generalized quaternion $2$-group `QuaternionGroup (2 ^ m)` for $m \ge 1$) and every
   semidihedral $2$-group `SemidihedralGroup k` ($k \in \mathbb{N}$) is noncyclic and satisfies
   $\eta(G) = 3$.
3. **Odd-prime Heisenberg $p$-groups `TauCeti.HeisenbergGroup (ZMod p)` and the $p = 3$ benchmark**:
   For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` is noncyclic of order $p^3$ and
   nilpotency class $2$, with derived-subgroup exponent $p = p^{\lfloor 3 / (2 + 1) \rfloor}$
   attaining equality in the lower-central-series exponent bound; for every odd prime $p$, it has
   $\eta = p + 2$ conjugacy classes of maximal cyclic subgroups (realizing $\eta = p + 2$ at order
   $p^3$ for primes $p > 3$ and $\eta = 5$ at $p = 3$).

## Main declarations

- **Dihedral $2$-groups and `DihedralGroup 4`**:
  `not_isCyclic_dihedralGroup_of_even`, `not_isCyclic_dihedralGroup_two_pow`,
  `not_isCyclic_dihedralGroup_four`, `natCard_dihedralGroup_two_pow`,
  `natCard_dihedralGroup_four_eq_two_pow`, `nilpotencyClass_dihedralGroup_four`,
  `maxCyclicConjCount_dihedralGroup_of_even`, `maxCyclicConjCount_dihedralGroup_two_pow`,
  `maxCyclicConjCount_dihedralGroup_four`.
- **Generalized quaternion and semidihedral $2$-groups**:
  `not_isCyclic_quaternionGroup_of_two_le`, `maxCyclicConjCount_quaternionGroup_of_even`,
  `maxCyclicConjCount_quaternionGroup_two_pow`, `not_isCyclic_semidihedralGroup`,
  `maxCyclicConjCount_semidihedralGroup`.
- **Heisenberg $p$-groups over `ZMod p` and `ZMod 3`**:
  `natCard_heisenbergGroup_zmod`, `natCard_heisenbergGroup_zmod_three`,
  `not_isCyclic_heisenbergGroup_zmod`, `not_isCyclic_heisenbergGroup_zmod_three`,
  `nilpotencyClass_heisenbergGroup_zmod`, `nilpotencyClass_heisenbergGroup_zmod_three`,
  `exponent_lowerCentralSeries_heisenbergGroup_zmod`,
  `exponent_lowerCentralSeries_heisenbergGroup_zmod_three`,
  `maxCyclicConjCount_heisenbergGroup_zmod`, `maxCyclicConjCount_heisenbergGroup_zmod_three`.

## Source correspondence

- `main.tex` (`arXiv:2201.05642v1`):
  - Section 1 (line 38): $\eta(G) = 3$ for dihedral $2$-groups
    (`maxCyclicConjCount_dihedralGroup_two_pow`, `maxCyclicConjCount_dihedralGroup_four`),
    generalized quaternion $2$-groups (`maxCyclicConjCount_quaternionGroup_two_pow`), and
    semidihedral $2$-groups (`maxCyclicConjCount_semidihedralGroup`), together with the order-$p^3$
    Heisenberg realization $\eta = p + 2$ for odd primes $p$
    (`maxCyclicConjCount_heisenbergGroup_zmod`, `maxCyclicConjCount_heisenbergGroup_zmod_three`).
  - Section 1 (`\label{nilp cl}`, lines 42–44) and Section 3 (`\label{orders}`, lines 219–249):
    intended-domain witnesses at $p = 2$ on `DihedralGroup 4` (`not_isCyclic_dihedralGroup_four`,
    `natCard_dihedralGroup_four_eq_two_pow`, `nilpotencyClass_dihedralGroup_four`,
    `maxCyclicConjCount_dihedralGroup_four`) and at odd primes $p$ / $p = 3$ on
    `TauCeti.HeisenbergGroup (ZMod p)` (`not_isCyclic_heisenbergGroup_zmod`,
    `not_isCyclic_heisenbergGroup_zmod_three`, `natCard_heisenbergGroup_zmod`,
    `natCard_heisenbergGroup_zmod_three`, `nilpotencyClass_heisenbergGroup_zmod`,
    `nilpotencyClass_heisenbergGroup_zmod_three`,
    `exponent_lowerCentralSeries_heisenbergGroup_zmod`,
    `exponent_lowerCentralSeries_heisenbergGroup_zmod_three`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2201_05642

/-! ### Conjugation helpers on cyclic and normal subgroups -/

section ConjHelpers

private lemma conjAct_smul_zpowers {G : Type*} [Group G] (g x : G) :
    ConjAct.toConjAct g • Subgroup.zpowers x = Subgroup.zpowers (g * x * g⁻¹) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · intro y hy
    rw [Subgroup.mem_conjAct_smul_iff, Subgroup.mem_zpowers_iff] at hy
    obtain ⟨k, hk⟩ := hy
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [conj_zpow, hk]
    group
  · rw [Subgroup.mem_conjAct_smul_iff]
    have heq : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rw [heq]
    exact Subgroup.mem_zpowers x

private lemma conjAct_smul_of_normal {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    (g : ConjAct G) : g • N = N := by
  obtain ⟨a, rfl⟩ := ConjAct.toConjAct.surjective g
  ext x
  rw [Subgroup.mem_conjAct_smul_iff]
  exact ⟨fun hx ↦ by simpa [mul_assoc] using hN.conj_mem _ hx a,
    fun hx ↦ by simpa [mul_assoc] using hN.conj_mem _ hx a⁻¹⟩

private lemma zmod_eq_two_mul_or_one_add_two_mul {n : ℕ} (i : ZMod n) :
    ∃ t : ZMod n, i = 2 * t ∨ i = 1 + 2 * t := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
  rcases Int.even_or_odd z with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨(m : ZMod n), Or.inl (by push_cast; ring)⟩
  · exact ⟨(m : ZMod n), Or.inr (by push_cast; ring)⟩

private lemma quotient_maximalCyclic_eq_of_conj_eq {G : Type*} [Group G]
    {M₁ M₂ : MaximalCyclic G} {g : G} (hg : ConjAct.toConjAct g • M₁.1 = M₂.1) :
    (⟦M₁⟧ : MaximalCyclicConjClasses G) = ⟦M₂⟧ := by
  have hsub : ConjAct.toConjAct g • M₁ = M₂ := Subtype.ext hg
  rw [← hsub]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm

end ConjHelpers

/-! ### 1. Dihedral $2$-groups and `DihedralGroup 4` ($D_8$) -/

section Dihedral

open DihedralGroup

private lemma cyclic_le_rotations_or_eq_zpowers_sr {n : ℕ} {K : Subgroup (DihedralGroup n)}
    (hK : IsCyclic K) :
    K ≤ TauCeti.dihedralRotations n ∨ ∃ i : ZMod n, K = Subgroup.zpowers (sr i) := by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hK
  rcases g with j | i
  · exact Or.inl (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations j))
  · exact Or.inr ⟨i, rfl⟩

private lemma isMaximalCyclic_dihedralRotations {n : ℕ} (hn1 : n ≠ 1) :
    IsMaximalCyclic (TauCeti.dihedralRotations n) := by
  rw [isMaximalCyclic_iff]
  refine ⟨TauCeti.isCyclic_dihedralRotations n, fun K hK hle ↦ ?_⟩
  rcases cyclic_le_rotations_or_eq_zpowers_sr hK with hKR | ⟨i, rfl⟩
  · exact le_antisymm hle hKR
  · exfalso
    have hr1 : (r 1 : DihedralGroup n) = 1 :=
      TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr
        (TauCeti.r_mem_dihedralRotations 1) (hle (TauCeti.r_mem_dihedralRotations 1))
    rw [one_def, r.injEq] at hr1
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by exact_mod_cast hr1)
    exact hn1 (Nat.dvd_one.mp hdvd)

private lemma isMaximalCyclic_zpowers_sr {n : ℕ} (i : ZMod n) :
    IsMaximalCyclic (Subgroup.zpowers (sr i)) := by
  rw [isMaximalCyclic_iff]
  refine ⟨Subgroup.isCyclic_zpowers _, fun K hK hle ↦ ?_⟩
  rcases cyclic_le_rotations_or_eq_zpowers_sr hK with hKR | ⟨j, rfl⟩
  · exact absurd (hKR (hle (Subgroup.mem_zpowers (sr i))))
      (TauCeti.sr_notMem_dihedralRotations i)
  · rcases TauCeti.mem_zpowers_dihedralSr_iff.mp (hle (Subgroup.mem_zpowers (sr i))) with h1 | heq
    · exact absurd h1 (TauCeti.dihedralSr_ne_one i)
    · rw [heq]

private lemma eq_rotations_or_eq_zpowers_sr_of_isMaximalCyclic {n : ℕ}
    {H : Subgroup (DihedralGroup n)} (hH : IsMaximalCyclic H) :
    H = TauCeti.dihedralRotations n ∨ ∃ i : ZMod n, H = Subgroup.zpowers (sr i) := by
  rcases cyclic_le_rotations_or_eq_zpowers_sr hH.isCyclic with hHR | ⟨i, rfl⟩
  · exact Or.inl (hH.eq_of_le (TauCeti.isCyclic_dihedralRotations n) hHR)
  · exact Or.inr ⟨i, rfl⟩

/-- For every even $n \in \mathbb{N}$ (including $n = 0$), `DihedralGroup n` is not cyclic. -/
theorem not_isCyclic_dihedralGroup_of_even {n : ℕ} (hn : Even n) :
    ¬ IsCyclic (DihedralGroup n) := by
  intro hcyc
  have hsurj : Function.Surjective (Group.Abelianization.of (G := DihedralGroup n)) :=
    fun x ↦ QuotientGroup.induction_on x fun g ↦ ⟨g, rfl⟩
  exact (isKleinFour_abelianization_of_even hn).not_isCyclic
    (isCyclic_of_surjective Group.Abelianization.of hsurj)

/-- For every $m \ge 1$, the dihedral $2$-group `DihedralGroup (2 ^ m)` is not cyclic. -/
theorem not_isCyclic_dihedralGroup_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsCyclic (DihedralGroup (2 ^ m)) :=
  not_isCyclic_dihedralGroup_of_even (Nat.even_pow.mpr ⟨even_two, by omega⟩)

/-- The dihedral group `DihedralGroup 4` of order $8$ is not cyclic. -/
theorem not_isCyclic_dihedralGroup_four : ¬ IsCyclic (DihedralGroup 4) :=
  not_isCyclic_dihedralGroup_of_even (by decide)

/-- For every $m \in \mathbb{N}$, `DihedralGroup (2 ^ m)` has natural cardinality $2^{m+1}$. -/
theorem natCard_dihedralGroup_two_pow (m : ℕ) :
    Nat.card (DihedralGroup (2 ^ m)) = 2 ^ (m + 1) := by
  rw [DihedralGroup.nat_card, pow_succ']

/-- The dihedral group `DihedralGroup 4` has cardinality $2^3 = 8$. -/
theorem natCard_dihedralGroup_four_eq_two_pow : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
  rw [DihedralGroup.nat_card]
  decide

/-- The dihedral group `DihedralGroup 4` has nilpotency class $2$. -/
theorem nilpotencyClass_dihedralGroup_four : Group.nilpotencyClass (DihedralGroup 4) = 2 :=
  nilpotencyClass_dihedralGroup_two_pow (m := 2) le_rfl

/-- For every even $n \in \mathbb{N}$ (including $n = 0$), `DihedralGroup n` has exactly $3$
conjugacy classes of maximal cyclic subgroups. -/
theorem maxCyclicConjCount_dihedralGroup_of_even {n : ℕ} (hn : Even n) :
    maxCyclicConjCount (DihedralGroup n) = 3 := by
  have hn1 : n ≠ 1 := by rintro rfl; exact (by decide : ¬ Even 1) hn
  let rep : Fin 3 → MaximalCyclic (DihedralGroup n)
    | 0 => ⟨TauCeti.dihedralRotations n, isMaximalCyclic_dihedralRotations hn1⟩
    | 1 => ⟨Subgroup.zpowers (sr 0), isMaximalCyclic_zpowers_sr 0⟩
    | 2 => ⟨Subgroup.zpowers (sr 1), isMaximalCyclic_zpowers_sr 1⟩
  let cls : Fin 3 → MaximalCyclicConjClasses (DihedralGroup n) := fun k ↦ ⟦rep k⟧
  have hrot_ne_sr : ∀ (g : ConjAct (DihedralGroup n)) (i : ZMod n),
      g • TauCeti.dihedralRotations n ≠ Subgroup.zpowers (sr i) := by
    intro g i heq
    rw [conjAct_smul_of_normal] at heq
    exact TauCeti.sr_notMem_dihedralRotations i (heq.symm ▸ Subgroup.mem_zpowers (sr i))
  have hsr0_ne_sr1 : ∀ g : ConjAct (DihedralGroup n),
      g • Subgroup.zpowers (sr (0 : ZMod n)) ≠ Subgroup.zpowers (sr 1) := by
    intro g heq
    obtain ⟨a, rfl⟩ := ConjAct.toConjAct.surjective g
    rw [conjAct_smul_zpowers] at heq
    let π := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
    have hconj : ∃ t : ZMod n, a * sr 0 * a⁻¹ = sr (2 * t) := by
      rcases a with t | t
      · exact ⟨-t, by simp only [r_mul_sr, inv_r, sr_mul_r, sr.injEq]; ring⟩
      · exact ⟨t, by simp only [sr_mul_sr, inv_sr, r_mul_sr, sr.injEq]; ring⟩
    obtain ⟨t, ht⟩ := hconj
    rw [ht] at heq
    have hmem : sr 1 ∈ Subgroup.zpowers (sr (2 * t)) := heq.symm ▸ Subgroup.mem_zpowers (sr 1)
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hmem with h1 | hsr_eq
    · exact TauCeti.dihedralSr_ne_one 1 h1
    · have hπ := congrArg π (sr.inj hsr_eq)
      rw [map_one, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul] at hπ
      exact one_ne_zero hπ
  have hinj : Function.Injective cls := by
    intro j₁ j₂ hcls
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · obtain ⟨g, hg⟩ := Quotient.exact hcls
      have hval : g • Subgroup.zpowers (sr 0) = TauCeti.dihedralRotations n :=
        congrArg Subtype.val hg
      exact absurd (by rw [← hval, inv_smul_smul]) (hrot_ne_sr g⁻¹ 0)
    · obtain ⟨g, hg⟩ := Quotient.exact hcls
      have hval : g • Subgroup.zpowers (sr 1) = TauCeti.dihedralRotations n :=
        congrArg Subtype.val hg
      exact absurd (by rw [← hval, inv_smul_smul]) (hrot_ne_sr g⁻¹ 1)
    · obtain ⟨g, hg⟩ := Quotient.exact hcls
      exact absurd (congrArg Subtype.val hg) (hrot_ne_sr g 0)
    · rfl
    · obtain ⟨g, hg⟩ := Quotient.exact hcls
      have hval : g • Subgroup.zpowers (sr 1) = Subgroup.zpowers (sr 0) :=
        congrArg Subtype.val hg
      exact absurd (by rw [← hval, inv_smul_smul]) (hsr0_ne_sr1 g⁻¹)
    · obtain ⟨g, hg⟩ := Quotient.exact hcls
      exact absurd (congrArg Subtype.val hg) (hrot_ne_sr g 1)
    · obtain ⟨g, hg⟩ := Quotient.exact hcls
      exact absurd (congrArg Subtype.val hg) (hsr0_ne_sr1 g)
    · rfl
  have hsurj : Function.Surjective cls := by
    intro ω
    obtain ⟨M, rfl⟩ := Quotient.mk_surjective ω
    rcases eq_rotations_or_eq_zpowers_sr_of_isMaximalCyclic M.2 with hM | ⟨i, hM⟩
    · exact ⟨0, congrArg (Quotient.mk _) (Subtype.ext hM.symm)⟩
    · obtain ⟨t, rfl | rfl⟩ := zmod_eq_two_mul_or_one_add_two_mul i
      · refine ⟨1, quotient_maximalCyclic_eq_of_conj_eq (g := r (-t)) ?_⟩
        change ConjAct.toConjAct (r (-t)) • Subgroup.zpowers (sr 0) = M.1
        rw [hM, conjAct_smul_zpowers]
        refine congrArg Subgroup.zpowers ?_
        simp only [r_mul_sr, inv_r, sr_mul_r, sr.injEq]
        ring
      · refine ⟨2, quotient_maximalCyclic_eq_of_conj_eq (g := r (-t)) ?_⟩
        change ConjAct.toConjAct (r (-t)) • Subgroup.zpowers (sr 1) = M.1
        rw [hM, conjAct_smul_zpowers]
        refine congrArg Subgroup.zpowers ?_
        simp only [r_mul_sr, inv_r, sr_mul_r, sr.injEq]
        ring
  rw [maxCyclicConjCount_def, ← Nat.card_congr (Equiv.ofBijective cls ⟨hinj, hsurj⟩), Nat.card_fin]

/-- For every $m \ge 1$, the dihedral $2$-group `DihedralGroup (2 ^ m)` has $\eta = 3$ conjugacy
classes of maximal cyclic subgroups. -/
theorem maxCyclicConjCount_dihedralGroup_two_pow {m : ℕ} (hm : 1 ≤ m) :
    maxCyclicConjCount (DihedralGroup (2 ^ m)) = 3 :=
  maxCyclicConjCount_dihedralGroup_of_even (Nat.even_pow.mpr ⟨even_two, by omega⟩)

/-- The dihedral group `DihedralGroup 4` ($D_8$) has $\eta = 3$ conjugacy classes of maximal cyclic
subgroups. -/
theorem maxCyclicConjCount_dihedralGroup_four : maxCyclicConjCount (DihedralGroup 4) = 3 :=
  maxCyclicConjCount_dihedralGroup_of_even (by decide)

end Dihedral

/-! ### 2. Generalized quaternion and semidihedral $2$-groups -/

section Quaternion

open QuaternionGroup

private lemma cyclic_le_rotations_or_eq_zpowers_xa {n : ℕ} {K : Subgroup (QuaternionGroup n)}
    (hK : IsCyclic K) :
    K ≤ TauCeti.quaternionRotations n ∨ ∃ i : ZMod (2 * n), K = Subgroup.zpowers (xa i) := by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hK
  rcases g with j | i
  · exact Or.inl (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations j))
  · exact Or.inr ⟨i, rfl⟩

private lemma isMaximalCyclic_quaternionRotations {n : ℕ} (hn2 : 2 ≤ n) :
    IsMaximalCyclic (TauCeti.quaternionRotations n) := by
  have : NeZero n := ⟨by omega⟩
  rw [isMaximalCyclic_iff]
  refine ⟨TauCeti.isCyclic_quaternionRotations n, fun K hK hle ↦ ?_⟩
  rcases cyclic_le_rotations_or_eq_zpowers_xa hK with hKR | ⟨i, rfl⟩
  · exact le_antisymm hle hKR
  · exfalso
    have hcard_ge : Nat.card (Subgroup.zpowers (xa i)) ≤
        Nat.card (TauCeti.quaternionRotations n) := by
      rw [Nat.card_zpowers, orderOf_xa, card_quaternionRotations]
      omega
    have heq := Subgroup.eq_of_le_of_card_ge hle hcard_ge
    exact TauCeti.xa_notMem_quaternionRotations i (heq ▸ Subgroup.mem_zpowers (xa i))

private lemma isMaximalCyclic_zpowers_xa {n : ℕ} [NeZero n] (i : ZMod (2 * n)) :
    IsMaximalCyclic (Subgroup.zpowers (xa i)) := by
  rw [isMaximalCyclic_iff]
  refine ⟨Subgroup.isCyclic_zpowers _, fun K hK hle ↦ ?_⟩
  rcases cyclic_le_rotations_or_eq_zpowers_xa hK with hKR | ⟨j, rfl⟩
  · exact absurd (hKR (hle (Subgroup.mem_zpowers (xa i))))
      (TauCeti.xa_notMem_quaternionRotations i)
  · refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_xa, orderOf_xa]

/-- For every $n \ge 2$, the generalized quaternion group `QuaternionGroup n` is not cyclic. -/
theorem not_isCyclic_quaternionGroup_of_two_le {n : ℕ} (hn2 : 2 ≤ n) :
    ¬ IsCyclic (QuaternionGroup n) :=
  mt QuaternionGroup.isCyclic_iff.mp (by omega)

/-- Every even-parameter generalized quaternion group `QuaternionGroup n` with $2 \le n$ has
exactly $3$ conjugacy classes of maximal cyclic subgroups. -/
theorem maxCyclicConjCount_quaternionGroup_of_even {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) :
    maxCyclicConjCount (QuaternionGroup n) = 3 := by
  have : NeZero n := ⟨by omega⟩
  have hge : 3 ≤ maxCyclicConjCount (QuaternionGroup n) := by
    rw [← maxCyclicConjCount_dihedralGroup_of_even hn]
    exact maxCyclicConjCount_le_of_surjective (toDihedralHom n) (toDihedralHom_surjective n)
  let rep : Fin 3 → MaximalCyclic (QuaternionGroup n)
    | 0 => ⟨TauCeti.quaternionRotations n, isMaximalCyclic_quaternionRotations hn2⟩
    | 1 => ⟨Subgroup.zpowers (xa 0), isMaximalCyclic_zpowers_xa 0⟩
    | 2 => ⟨Subgroup.zpowers (xa 1), isMaximalCyclic_zpowers_xa 1⟩
  let cls : Fin 3 → MaximalCyclicConjClasses (QuaternionGroup n) := fun k ↦ ⟦rep k⟧
  have hinv_a : ∀ t : ZMod (2 * n), (a t : QuaternionGroup n)⁻¹ = a (-t) := fun t ↦
    inv_eq_of_mul_eq_one_right (by rw [a_mul_a, add_neg_cancel, a_zero])
  have hsurj : Function.Surjective cls := by
    intro ω
    obtain ⟨M, rfl⟩ := Quotient.mk_surjective ω
    rcases cyclic_le_rotations_or_eq_zpowers_xa M.2.isCyclic with hMR | ⟨i, hM⟩
    · have hM_eq := M.2.eq_of_le (TauCeti.isCyclic_quaternionRotations n) hMR
      exact ⟨0, congrArg (Quotient.mk _) (Subtype.ext hM_eq.symm)⟩
    · obtain ⟨t, rfl | rfl⟩ := zmod_eq_two_mul_or_one_add_two_mul i
      · refine ⟨1, quotient_maximalCyclic_eq_of_conj_eq (g := a (-t)) ?_⟩
        change ConjAct.toConjAct (a (-t)) • Subgroup.zpowers (xa 0) = M.1
        rw [hM, conjAct_smul_zpowers, hinv_a, neg_neg, a_mul_xa, xa_mul_a]
        exact congrArg (fun j ↦ Subgroup.zpowers (xa j)) (by ring)
      · refine ⟨2, quotient_maximalCyclic_eq_of_conj_eq (g := a (-t)) ?_⟩
        change ConjAct.toConjAct (a (-t)) • Subgroup.zpowers (xa 1) = M.1
        rw [hM, conjAct_smul_zpowers, hinv_a, neg_neg, a_mul_xa, xa_mul_a]
        exact congrArg (fun j ↦ Subgroup.zpowers (xa j)) (by ring)
  have hle : maxCyclicConjCount (QuaternionGroup n) ≤ 3 := by
    rw [maxCyclicConjCount_def, ← Nat.card_fin 3]
    exact Nat.card_le_card_of_surjective cls hsurj
  exact le_antisymm hle hge

/-- For every $m \ge 1$, the generalized quaternion $2$-group `QuaternionGroup (2 ^ m)` has
$\eta = 3$ conjugacy classes of maximal cyclic subgroups. -/
theorem maxCyclicConjCount_quaternionGroup_two_pow {m : ℕ} (hm : 1 ≤ m) :
    maxCyclicConjCount (QuaternionGroup (2 ^ m)) = 3 :=
  maxCyclicConjCount_quaternionGroup_of_even
    (calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm)
    (Nat.even_pow.mpr ⟨even_two, by omega⟩)

end Quaternion

section Semidihedral

open SemidihedralGroup

private abbrev baseSub (k : ℕ) : Subgroup (SemidihedralGroup k) :=
  SplitMetacyclicGroup.baseSubgroup (2 ^ (k + 3)) 2 (scaleUnit k) (scaleUnit_sq k)

private def cosetElem (k : ℕ) (i : ZMod (2 ^ (k + 3))) : SemidihedralGroup k :=
  ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩

private lemma cosetElem_notMem_baseSub (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    cosetElem k i ∉ baseSub k := by
  rw [SplitMetacyclicGroup.mem_baseSubgroup_iff]
  change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1
  decide

private lemma eq_cosetElem_of_notMem_baseSub {k : ℕ} {g : SemidihedralGroup k}
    (hg : g ∉ baseSub k) : g = cosetElem k (Multiplicative.toAdd g.left) := by
  rw [SplitMetacyclicGroup.mem_baseSubgroup_iff] at hg
  have hr : g.right = Multiplicative.ofAdd 1 := by
    have hcases : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
    exact (hcases g.right).resolve_left hg
  exact SemidirectProduct.ext (ofAdd_toAdd g.left).symm hr

private lemma cyclic_le_baseSub_or_eq_zpowers_cosetElem {k : ℕ}
    {K : Subgroup (SemidihedralGroup k)} (hK : IsCyclic K) :
    K ≤ baseSub k ∨ ∃ i : ZMod (2 ^ (k + 3)), K = Subgroup.zpowers (cosetElem k i) := by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hK
  by_cases hg : g ∈ baseSub k
  · exact Or.inl (Subgroup.zpowers_le.mpr hg)
  · exact Or.inr ⟨Multiplicative.toAdd g.left,
      congrArg Subgroup.zpowers (eq_cosetElem_of_notMem_baseSub hg)⟩

private lemma orderOf_cosetElem_le_four (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    orderOf (cosetElem k i) ≤ 4 := by
  rcases Nat.even_or_odd i.val with hi | hi
  · rw [cosetElem, orderOf_coset_of_even k hi]; decide
  · rw [cosetElem, orderOf_coset_of_odd k hi]

private lemma isCyclic_baseSub (k : ℕ) : IsCyclic (baseSub k) :=
  isCyclic_of_surjective _
    (SplitMetacyclicGroup.baseSubgroupMulEquiv (2 ^ (k + 3)) 2
      (scaleUnit k) (scaleUnit_sq k)).symm.surjective

private lemma isMaximalCyclic_baseSub (k : ℕ) : IsMaximalCyclic (baseSub k) := by
  have : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  rw [isMaximalCyclic_iff]
  refine ⟨isCyclic_baseSub k, fun K hK hle ↦ ?_⟩
  rcases cyclic_le_baseSub_or_eq_zpowers_cosetElem hK with hKB | ⟨i, rfl⟩
  · exact le_antisymm hle hKB
  · exfalso
    have hcard_base : Nat.card (baseSub k) = 2 ^ (k + 3) := by
      rw [Nat.card_congr (SplitMetacyclicGroup.baseSubgroupMulEquiv (2 ^ (k + 3)) 2
        (scaleUnit k) (scaleUnit_sq k)).toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
    have hle_card := Subgroup.card_le_of_le hle
    rw [hcard_base, Nat.card_zpowers] at hle_card
    have hord := orderOf_cosetElem_le_four k i
    have h8 : 8 ≤ 2 ^ (k + 3) := calc
      8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma isMaximalCyclic_zpowers_cosetElem_one (k : ℕ) :
    IsMaximalCyclic (Subgroup.zpowers (cosetElem k 1)) := by
  have : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  have hval1 : Odd (1 : ZMod (2 ^ (k + 3))).val := by
    have hgt : 1 < 2 ^ (k + 3) := calc
      1 < 2 ^ 3 := by decide
      _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have : Fact (1 < 2 ^ (k + 3)) := ⟨hgt⟩
    rw [ZMod.val_one]
    exact odd_one
  have hord1 : orderOf (cosetElem k 1) = 4 := orderOf_coset_of_odd k hval1
  rw [isMaximalCyclic_iff]
  refine ⟨Subgroup.isCyclic_zpowers _, fun K hK hle ↦ ?_⟩
  rcases cyclic_le_baseSub_or_eq_zpowers_cosetElem hK with hKB | ⟨j, rfl⟩
  · exact absurd (hKB (hle (Subgroup.mem_zpowers _))) (cosetElem_notMem_baseSub k 1)
  · refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, hord1]
    exact orderOf_cosetElem_le_four k j

private lemma isMaximalCyclic_zpowers_cosetElem_zero (k : ℕ) :
    IsMaximalCyclic (Subgroup.zpowers (cosetElem k 0)) := by
  have : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  have hord0 : orderOf (cosetElem k 0) = 2 :=
    orderOf_coset_of_even k (by rw [ZMod.val_zero]; exact ⟨0, rfl⟩)
  rw [isMaximalCyclic_iff]
  refine ⟨Subgroup.isCyclic_zpowers _, fun K hK hle ↦ ?_⟩
  rcases cyclic_le_baseSub_or_eq_zpowers_cosetElem hK with hKB | ⟨j, rfl⟩
  · exact absurd (hKB (hle (Subgroup.mem_zpowers _))) (cosetElem_notMem_baseSub k 0)
  · rcases Nat.even_or_odd j.val with hj | hj
    · have hord_j : orderOf (cosetElem k j) = 2 := orderOf_coset_of_even k hj
      refine Subgroup.eq_of_le_of_card_ge hle ?_
      rw [Nat.card_zpowers, Nat.card_zpowers, hord0, hord_j]
    · exfalso
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers (cosetElem k 0)))
      rcases Int.even_or_odd z with ⟨q, rfl⟩ | hodd_z
      · have hsq_mem : (cosetElem k j) ^ 2 ∈ baseSub k := by
          rw [cosetElem, coset_sq, SplitMetacyclicGroup.mem_baseSubgroup_iff]
          rfl
        have hz_mem : (cosetElem k j) ^ (q + q) ∈ baseSub k := by
          rw [← two_mul, zpow_mul, zpow_two, ← sq]
          exact zpow_mem hsq_mem q
        exact cosetElem_notMem_baseSub k 0 (hz ▸ hz_mem)
      · have hord_j : orderOf (cosetElem k j) = 4 := orderOf_coset_of_odd k hj
        have hodd_abs : Odd z.natAbs := Int.natAbs_odd.mpr hodd_z
        have hgcd : Nat.gcd 4 z.natAbs = 1 :=
          (Nat.Coprime.pow_left 2 hodd_abs.coprime_two_left).gcd_eq_one
        have hord_pow := congrArg orderOf hz
        rw [orderOf_zpow, hord_j, hgcd, Nat.div_one, hord0] at hord_pow
        omega

private lemma conj_inl_cosetElem (k : ℕ) (t b : ZMod (2 ^ (k + 3))) :
    SemidirectProduct.inl (Multiplicative.ofAdd t) * cosetElem k b *
      (SemidirectProduct.inl (Multiplicative.ofAdd t))⁻¹ =
    cosetElem k (b + 2 * (1 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 1)) * t) := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  rw [← SemidirectProduct.inl.map_inv, ← ofAdd_neg]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
  · simp only [cosetElem, SemidirectProduct.mul_left, SemidirectProduct.left_inl, toAdd_mul,
      SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, toAdd_one, ZMod.cast_zero, zpow_zero,
      Units.val_one, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, hcast1,
      zpow_one, val_scaleUnit]
    ring
  · simp [cosetElem]

/-- For every $k \in \mathbb{N}$, the semidihedral $2$-group `SemidihedralGroup k` is not cyclic. -/
theorem not_isCyclic_semidihedralGroup (k : ℕ) : ¬ IsCyclic (SemidihedralGroup k) :=
  fun h ↦ SemidihedralGroup.not_isMulCommutative k h.isMulCommutative

/-- For every $k \in \mathbb{N}$, the semidihedral $2$-group `SemidihedralGroup k` of order
$2^{k+4}$ has $\eta = 3$ conjugacy classes of maximal cyclic subgroups. -/
theorem maxCyclicConjCount_semidihedralGroup (k : ℕ) :
    maxCyclicConjCount (SemidihedralGroup k) = 3 := by
  have : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  have hge : 3 ≤ maxCyclicConjCount (SemidihedralGroup k) := by
    calc
      3 = maxCyclicConjCount (DihedralGroup (2 ^ (k + 2))) :=
        (maxCyclicConjCount_dihedralGroup_two_pow (by omega)).symm
      _ = maxCyclicConjCount
            (SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k)) :=
        maxCyclicConjCount_eq_of_mulEquiv (quotientCenterMulEquiv k).symm
      _ ≤ maxCyclicConjCount (SemidihedralGroup k) :=
        maxCyclicConjCount_quotient_le (SemidihedralGroup k) _
  let rep : Fin 3 → MaximalCyclic (SemidihedralGroup k)
    | 0 => ⟨baseSub k, isMaximalCyclic_baseSub k⟩
    | 1 => ⟨Subgroup.zpowers (cosetElem k 0), isMaximalCyclic_zpowers_cosetElem_zero k⟩
    | 2 => ⟨Subgroup.zpowers (cosetElem k 1), isMaximalCyclic_zpowers_cosetElem_one k⟩
  let cls : Fin 3 → MaximalCyclicConjClasses (SemidihedralGroup k) := fun j ↦ ⟦rep j⟧
  let x : ZMod (2 ^ (k + 3)) := (2 : ZMod (2 ^ (k + 3))) ^ (k + 1)
  let v₀ : ZMod (2 ^ (k + 3)) := (1 + x) * (1 + x ^ 2)
  have hx4 : x ^ 4 = 0 := by
    dsimp only [x]
    rw [← pow_mul]
    have hdvd : 2 ^ (k + 3) ∣ 2 ^ ((k + 1) * 4) := Nat.pow_dvd_pow 2 (by omega)
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hunit : (1 - x) * v₀ = 1 := by
    calc
      (1 - x) * ((1 + x) * (1 + x ^ 2)) = 1 - x ^ 4 := by ring
      _ = 1 := by rw [hx4, sub_zero]
  have hsurj : Function.Surjective cls := by
    intro ω
    obtain ⟨M, rfl⟩ := Quotient.mk_surjective ω
    rcases cyclic_le_baseSub_or_eq_zpowers_cosetElem M.2.isCyclic with hMB | ⟨i, hM⟩
    · have hM_eq := M.2.eq_of_le (isCyclic_baseSub k) hMB
      exact ⟨0, congrArg (Quotient.mk _) (Subtype.ext hM_eq.symm)⟩
    · obtain ⟨m, rfl | rfl⟩ := zmod_eq_two_mul_or_one_add_two_mul i
      · refine ⟨1, quotient_maximalCyclic_eq_of_conj_eq
          (g := SemidirectProduct.inl (Multiplicative.ofAdd (v₀ * m))) ?_⟩
        change ConjAct.toConjAct (SemidirectProduct.inl (Multiplicative.ofAdd (v₀ * m))) •
          Subgroup.zpowers (cosetElem k 0) = M.1
        rw [hM, conjAct_smul_zpowers, conj_inl_cosetElem]
        refine congrArg (fun u ↦ Subgroup.zpowers (cosetElem k u)) ?_
        calc
          0 + 2 * (1 - x) * (v₀ * m) = 2 * ((1 - x) * v₀) * m := by ring
          _ = 2 * m := by rw [hunit, mul_one]
      · refine ⟨2, quotient_maximalCyclic_eq_of_conj_eq
          (g := SemidirectProduct.inl (Multiplicative.ofAdd (v₀ * m))) ?_⟩
        change ConjAct.toConjAct (SemidirectProduct.inl (Multiplicative.ofAdd (v₀ * m))) •
          Subgroup.zpowers (cosetElem k 1) = M.1
        rw [hM, conjAct_smul_zpowers, conj_inl_cosetElem]
        refine congrArg (fun u ↦ Subgroup.zpowers (cosetElem k u)) ?_
        calc
          1 + 2 * (1 - x) * (v₀ * m) = 1 + 2 * ((1 - x) * v₀) * m := by ring
          _ = 1 + 2 * m := by rw [hunit, mul_one]
  have hle : maxCyclicConjCount (SemidihedralGroup k) ≤ 3 := by
    rw [maxCyclicConjCount_def]
    exact (Nat.card_le_card_of_surjective cls hsurj).trans_eq (Nat.card_fin 3)
  exact le_antisymm hle hge

end Semidihedral

/-! ### 3. Odd-prime Heisenberg $p$-groups `TauCeti.HeisenbergGroup (ZMod p)` and $p = 3$ -/

section Heisenberg

open TauCeti TauCeti.HeisenbergGroup

/-- For every $p \in \mathbb{N}$, `TauCeti.HeisenbergGroup (ZMod p)` has natural cardinality $p^3$
(taking the value $0 = 0^3$ at $p = 0$). -/
theorem natCard_heisenbergGroup_zmod (p : ℕ) : Nat.card (HeisenbergGroup (ZMod p)) = p ^ 3 := by
  rw [card_eq, Nat.card_zmod]

/-- The Heisenberg group `TauCeti.HeisenbergGroup (ZMod 3)` has cardinality $3^3 = 27$. -/
theorem natCard_heisenbergGroup_zmod_three : Nat.card (HeisenbergGroup (ZMod 3)) = 3 ^ 3 :=
  natCard_heisenbergGroup_zmod 3

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` is not cyclic. -/
theorem not_isCyclic_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    ¬ IsCyclic (HeisenbergGroup (ZMod p)) :=
  fun h ↦ (isMaximalClassPGroup_heisenbergGroup_zmod (p := p)).not_isMulCommutative
    h.isMulCommutative

/-- The Heisenberg group `TauCeti.HeisenbergGroup (ZMod 3)` of order $27$ is not cyclic. -/
theorem not_isCyclic_heisenbergGroup_zmod_three : ¬ IsCyclic (HeisenbergGroup (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact not_isCyclic_heisenbergGroup_zmod

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` has nilpotency class $2$. -/
theorem nilpotencyClass_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    Group.nilpotencyClass (HeisenbergGroup (ZMod p)) = 2 :=
  (isMaximalClassPGroup_heisenbergGroup_zmod (p := p)).nilpotencyClass_eq_of_natCard_eq_pow
    (natCard_heisenbergGroup_zmod p)

/-- The Heisenberg group `TauCeti.HeisenbergGroup (ZMod 3)` has nilpotency class $2$. -/
theorem nilpotencyClass_heisenbergGroup_zmod_three :
    Group.nilpotencyClass (HeisenbergGroup (ZMod 3)) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact nilpotencyClass_heisenbergGroup_zmod

/-- For every prime $p$, the derived subgroup
`(⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod p))).lowerCentralSeries (2 - 1)` has exponent
$p = p^{\lfloor 3 / (2 + 1) \rfloor}$, attaining equality in the lower-central-series exponent
bound. -/
theorem exponent_lowerCentralSeries_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    Monoid.exponent ((⊤ : Subgroup (HeisenbergGroup (ZMod p))).lowerCentralSeries (2 - 1)) =
      p ^ (3 / (2 + 1)) := by
  have hp : p.Prime := Fact.out
  let L := (⊤ : Subgroup (HeisenbergGroup (ZMod p))).lowerCentralSeries (2 - 1)
  have hdvd : Monoid.exponent L ∣ p ^ (3 / (2 + 1)) :=
    exponent_lowerCentralSeries_dvd hp le_rfl nilpotencyClass_heisenbergGroup_zmod
      (natCard_heisenbergGroup_zmod p)
  have hne : L ≠ ⊥ :=
    lowerCentralSeries_pred_ne_bot (by decide) nilpotencyClass_heisenbergGroup_zmod
  have : Nontrivial L := L.nontrivial_iff_ne_bot.mpr hne
  have hgt : 1 < Monoid.exponent L := Monoid.one_lt_exponent
  have hdvd_p : Monoid.exponent L ∣ p := by simpa using hdvd
  have hexp : Monoid.exponent L = p := (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left (by omega)
  change Monoid.exponent L = p ^ 1
  rw [pow_one]
  exact hexp

/-- Witness at $p = 3$ ($n = 3$, $l = 2$): the derived subgroup
`(⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod 3))).lowerCentralSeries (2 - 1)` has exponent
$3^{\lfloor 3 / (2 + 1) \rfloor} = 3$. -/
theorem exponent_lowerCentralSeries_heisenbergGroup_zmod_three :
    Monoid.exponent ((⊤ : Subgroup (HeisenbergGroup (ZMod 3))).lowerCentralSeries (2 - 1)) =
      3 ^ (3 / (2 + 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact exponent_lowerCentralSeries_heisenbergGroup_zmod

private lemma natCard_zpowers_eq_prime_of_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : HeisenbergGroup (ZMod p)} (hg : g ≠ 1) :
    Nat.card (Subgroup.zpowers g) = p := by
  have hp : p.Prime := Fact.out
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (pow_eq_one_of_odd (hp.odd_of_ne_two hp2) g) hg

private lemma isMaximalCyclic_zpowers_of_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : HeisenbergGroup (ZMod p)} (hg : g ≠ 1) :
    IsMaximalCyclic (Subgroup.zpowers g) := by
  rw [isMaximalCyclic_iff]
  refine ⟨Subgroup.isCyclic_zpowers g, fun K hK hle ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hK
  have hb : b ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot, le_bot_iff, Subgroup.zpowers_eq_bot] at hle
    exact hg hle
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [natCard_zpowers_eq_prime_of_ne_one hp2 hg, natCard_zpowers_eq_prime_of_ne_one hp2 hb]

private lemma exists_ne_one_zpowers_of_isMaximalCyclic {p : ℕ} [Fact p.Prime]
    {H : Subgroup (HeisenbergGroup (ZMod p))} (hH : IsMaximalCyclic H) :
    ∃ g : HeisenbergGroup (ZMod p), g ≠ 1 ∧ H = Subgroup.zpowers g := by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp hH.isCyclic
  refine ⟨g, ?_, rfl⟩
  rintro rfl
  have hw_ne : (⟨0, 0, 1⟩ : HeisenbergGroup (ZMod p)) ≠ 1 :=
    fun h ↦ one_ne_zero (congrArg HeisenbergGroup.z h)
  have hle : Subgroup.zpowers (1 : HeisenbergGroup (ZMod p)) ≤ Subgroup.zpowers ⟨0, 0, 1⟩ := by
    rw [Subgroup.zpowers_one_eq_bot]
    exact bot_le
  have heq := hH.eq_of_le (Subgroup.isCyclic_zpowers _) hle
  rw [Subgroup.zpowers_one_eq_bot, eq_comm, Subgroup.zpowers_eq_bot] at heq
  exact hw_ne heq

private lemma conj_mk_zero {R : Type*} [CommRing R] (a b x y z : R) :
    (⟨a, b, 0⟩ : HeisenbergGroup R) * ⟨x, y, z⟩ * (⟨a, b, 0⟩ : HeisenbergGroup R)⁻¹ =
      ⟨x, y, z + a * y - b * x⟩ := by
  ext <;> simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z] <;> ring

private lemma zpow_x {R : Type*} [CommRing R] (a : HeisenbergGroup R) (k : ℤ) :
    (a ^ k).x = (k : R) * a.x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, pow_eq]
    simp [nsmul_eq_mul]
  | negSucc n =>
    rw [zpow_negSucc, pow_eq, inv_x]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
    ring

private lemma zpow_y {R : Type*} [CommRing R] (a : HeisenbergGroup R) (k : ℤ) :
    (a ^ k).y = (k : R) * a.y := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, pow_eq]
    simp [nsmul_eq_mul]
  | negSucc n =>
    rw [zpow_negSucc, pow_eq, inv_y]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
    ring

private lemma xy_of_mem_zpowers {R : Type*} [CommRing R] {a v : HeisenbergGroup R}
    (hv : v ∈ Subgroup.zpowers a) : ∃ k : R, v.x = k * a.x ∧ v.y = k * a.y := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  exact ⟨(m : R), zpow_x a m, zpow_y a m⟩

/-- For every odd prime $p$, the Heisenberg group `TauCeti.HeisenbergGroup (ZMod p)` of order $p^3$
has $\eta = p + 2$ conjugacy classes of maximal cyclic subgroups. -/
theorem maxCyclicConjCount_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    maxCyclicConjCount (HeisenbergGroup (ZMod p)) = p + 2 := by
  have hw_ne : (⟨0, 0, 1⟩ : HeisenbergGroup (ZMod p)) ≠ 1 :=
    fun h ↦ one_ne_zero (congrArg HeisenbergGroup.z h)
  have hu_ne : (⟨0, 1, 0⟩ : HeisenbergGroup (ZMod p)) ≠ 1 :=
    fun h ↦ one_ne_zero (congrArg HeisenbergGroup.y h)
  have hs_ne : ∀ c : ZMod p, (⟨1, c, 0⟩ : HeisenbergGroup (ZMod p)) ≠ 1 :=
    fun c h ↦ one_ne_zero (congrArg HeisenbergGroup.x h)
  let rep : Unit ⊕ Unit ⊕ ZMod p → MaximalCyclic (HeisenbergGroup (ZMod p))
    | .inl () => ⟨Subgroup.zpowers ⟨0, 0, 1⟩, isMaximalCyclic_zpowers_of_ne_one hp2 hw_ne⟩
    | .inr (.inl ()) => ⟨Subgroup.zpowers ⟨0, 1, 0⟩, isMaximalCyclic_zpowers_of_ne_one hp2 hu_ne⟩
    | .inr (.inr c) => ⟨Subgroup.zpowers ⟨1, c, 0⟩, isMaximalCyclic_zpowers_of_ne_one hp2 (hs_ne c)⟩
  let cls : Unit ⊕ Unit ⊕ ZMod p → MaximalCyclicConjClasses (HeisenbergGroup (ZMod p)) :=
    fun idx ↦ ⟦rep idx⟧
  have hxy_conj : ∀ (g : ConjAct (HeisenbergGroup (ZMod p)))
      (H : Subgroup (HeisenbergGroup (ZMod p))) (u : HeisenbergGroup (ZMod p)),
      u ∈ g • H → ∃ v ∈ H, v.x = u.x ∧ v.y = u.y := by
    intro g H u hu
    obtain ⟨a, rfl⟩ := ConjAct.toConjAct.surjective g
    rw [Subgroup.mem_conjAct_smul_iff] at hu
    refine ⟨a⁻¹ * u * a, hu, ?_, ?_⟩
    · simp only [mul_x, inv_x]; ring
    · simp only [mul_y, inv_y]; ring
  have hinj : Function.Injective cls := by
    intro i₁ i₂ hcls
    obtain ⟨g, hg⟩ := Quotient.exact hcls
    have hval : g • (rep i₂).1 = (rep i₁).1 := congrArg Subtype.val hg
    have hmem_fwd : ∀ u ∈ (rep i₁).1, ∃ v ∈ (rep i₂).1, v.x = u.x ∧ v.y = u.y :=
      fun u hu ↦ hxy_conj g (rep i₂).1 u (hval.symm ▸ hu)
    have hmem_bwd : ∀ u ∈ (rep i₂).1, ∃ v ∈ (rep i₁).1, v.x = u.x ∧ v.y = u.y :=
      fun u hu ↦ hxy_conj g⁻¹ (rep i₁).1 u (by rw [← hval, inv_smul_smul]; exact hu)
    rcases i₁ with ⟨⟩ | (⟨⟩ | c₁) <;> rcases i₂ with ⟨⟩ | (⟨⟩ | c₂)
    · rfl
    · obtain ⟨v, hv, -, hvy⟩ := hmem_bwd ⟨0, 1, 0⟩ (Subgroup.mem_zpowers _)
      obtain ⟨k, -, hky⟩ := xy_of_mem_zpowers hv
      simp only [mul_zero] at hky
      exact absurd (hky.symm.trans hvy) zero_ne_one
    · obtain ⟨v, hv, hvx, -⟩ := hmem_bwd ⟨1, c₂, 0⟩ (Subgroup.mem_zpowers _)
      obtain ⟨k, hkx, -⟩ := xy_of_mem_zpowers hv
      simp only [mul_zero] at hkx
      exact absurd (hkx.symm.trans hvx) zero_ne_one
    · obtain ⟨v, hv, -, hvy⟩ := hmem_fwd ⟨0, 1, 0⟩ (Subgroup.mem_zpowers _)
      obtain ⟨k, -, hky⟩ := xy_of_mem_zpowers hv
      simp only [mul_zero] at hky
      exact absurd (hky.symm.trans hvy) zero_ne_one
    · rfl
    · obtain ⟨v, hv, hvx, -⟩ := hmem_bwd ⟨1, c₂, 0⟩ (Subgroup.mem_zpowers _)
      obtain ⟨k, hkx, -⟩ := xy_of_mem_zpowers hv
      simp only [mul_zero] at hkx
      exact absurd (hkx.symm.trans hvx) zero_ne_one
    · obtain ⟨v, hv, hvx, -⟩ := hmem_fwd ⟨1, c₁, 0⟩ (Subgroup.mem_zpowers _)
      obtain ⟨k, hkx, -⟩ := xy_of_mem_zpowers hv
      simp only [mul_zero] at hkx
      exact absurd (hkx.symm.trans hvx) zero_ne_one
    · obtain ⟨v, hv, hvx, -⟩ := hmem_fwd ⟨1, c₁, 0⟩ (Subgroup.mem_zpowers _)
      obtain ⟨k, hkx, -⟩ := xy_of_mem_zpowers hv
      simp only [mul_zero] at hkx
      exact absurd (hkx.symm.trans hvx) zero_ne_one
    · obtain ⟨v, hv, hvx, hvy⟩ := hmem_fwd ⟨1, c₁, 0⟩ (Subgroup.mem_zpowers _)
      obtain ⟨k, hkx, hky⟩ := xy_of_mem_zpowers hv
      have hk1 : k = 1 := by simpa only [mul_one] using hkx.symm.trans hvx
      have hc : c₂ = c₁ := by simpa only [hk1, one_mul] using hky.symm.trans hvy
      exact congrArg (Sum.inr ∘ Sum.inr) hc.symm
  have hsurj : Function.Surjective cls := by
    intro ω
    obtain ⟨M, rfl⟩ := Quotient.mk_surjective ω
    obtain ⟨g, hg_ne, hM⟩ := exists_ne_one_zpowers_of_isMaximalCyclic M.2
    by_cases hx0 : g.x = 0
    · by_cases hy0 : g.y = 0
      · have hle :
            Subgroup.zpowers g ≤ Subgroup.zpowers (⟨0, 0, 1⟩ : HeisenbergGroup (ZMod p)) := by
          refine Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨g.z.val, ?_⟩)
          rw [zpow_natCast, pow_eq]
          ext <;> simp [hx0, hy0, nsmul_eq_mul]
        have hEq : Subgroup.zpowers (⟨0, 0, 1⟩ : HeisenbergGroup (ZMod p)) = M.1 := by
          rw [hM]
          exact (Subgroup.eq_of_le_of_card_ge hle
            (by rw [natCard_zpowers_eq_prime_of_ne_one hp2 hw_ne,
              natCard_zpowers_eq_prime_of_ne_one hp2 hg_ne])).symm
        exact ⟨.inl (), congrArg (Quotient.mk _) (Subtype.ext hEq)⟩
      · set m : ℕ := (g.y⁻¹).val
        have hm_cast : (m : ZMod p) = g.y⁻¹ := ZMod.natCast_zmod_val _
        let g' : HeisenbergGroup (ZMod p) := g ^ m
        have hg'_y : g'.y = 1 := by
          change (g ^ m).y = 1
          rw [pow_eq]
          dsimp only
          rw [nsmul_eq_mul, hm_cast, inv_mul_cancel₀ hy0]
        have hg'_x : g'.x = 0 := by
          change (g ^ m).x = 0
          rw [pow_eq, hx0, nsmul_zero]
        have hg'_ne : g' ≠ 1 := fun h1 ↦ one_ne_zero (hg'_y ▸ congrArg HeisenbergGroup.y h1)
        have hg'_zpow : Subgroup.zpowers g' = M.1 := by
          rw [hM]
          exact Subgroup.eq_of_le_of_card_ge
            (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers g) m))
            (by rw [natCard_zpowers_eq_prime_of_ne_one hp2 hg_ne,
              natCard_zpowers_eq_prime_of_ne_one hp2 hg'_ne])
        refine ⟨.inr (.inl ()),
          quotient_maximalCyclic_eq_of_conj_eq
            (g := (⟨g'.z, 0, 0⟩ : HeisenbergGroup (ZMod p))) ?_⟩
        change ConjAct.toConjAct (⟨g'.z, 0, 0⟩ : HeisenbergGroup (ZMod p)) •
          Subgroup.zpowers ⟨0, 1, 0⟩ = M.1
        rw [← hg'_zpow, conjAct_smul_zpowers, conj_mk_zero]
        refine congrArg Subgroup.zpowers ?_
        exact HeisenbergGroup.ext hg'_x.symm hg'_y.symm (by ring)
    · set m : ℕ := (g.x⁻¹).val
      have hm_cast : (m : ZMod p) = g.x⁻¹ := ZMod.natCast_zmod_val _
      let g' : HeisenbergGroup (ZMod p) := g ^ m
      have hg'_x : g'.x = 1 := by
        change (g ^ m).x = 1
        rw [pow_eq, nsmul_eq_mul, hm_cast, inv_mul_cancel₀ hx0]
      have hg'_ne : g' ≠ 1 := fun h1 ↦ one_ne_zero (hg'_x ▸ congrArg HeisenbergGroup.x h1)
      have hg'_zpow : Subgroup.zpowers g' = M.1 := by
        rw [hM]
        exact Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers g) m))
          (by rw [natCard_zpowers_eq_prime_of_ne_one hp2 hg_ne,
            natCard_zpowers_eq_prime_of_ne_one hp2 hg'_ne])
      refine ⟨.inr (.inr g'.y),
        quotient_maximalCyclic_eq_of_conj_eq
          (g := (⟨0, -g'.z, 0⟩ : HeisenbergGroup (ZMod p))) ?_⟩
      change ConjAct.toConjAct (⟨0, -g'.z, 0⟩ : HeisenbergGroup (ZMod p)) •
        Subgroup.zpowers ⟨1, g'.y, 0⟩ = M.1
      rw [← hg'_zpow, conjAct_smul_zpowers, conj_mk_zero]
      refine congrArg Subgroup.zpowers ?_
      exact HeisenbergGroup.ext hg'_x.symm rfl (by ring)
  rw [maxCyclicConjCount_def, ← Nat.card_congr (Equiv.ofBijective cls ⟨hinj, hsurj⟩),
    Nat.card_sum, Nat.card_sum, Nat.card_unique, Nat.card_zmod]
  omega

/-- At $p = 3$, the Heisenberg group `TauCeti.HeisenbergGroup (ZMod 3)` of order $27$ has
$\eta = 5$ conjugacy classes of maximal cyclic subgroups. -/
theorem maxCyclicConjCount_heisenbergGroup_zmod_three :
    maxCyclicConjCount (HeisenbergGroup (ZMod 3)) = 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact maxCyclicConjCount_heisenbergGroup_zmod (by decide)

end Heisenberg

end Papers.arxiv_2201_05642

end
