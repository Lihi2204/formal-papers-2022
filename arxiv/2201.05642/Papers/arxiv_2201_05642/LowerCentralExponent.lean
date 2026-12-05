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

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import TauCeti.GroupTheory.FiniteAbelian.Generators

/-!
# Exponent Bound on the Last Non-Trivial Lower Central Series Term of a $p$-Group

For a group $G$, Bianchi, Camina, and Lewis (`arXiv:2201.05642v1`, Section 3) index the lower
central series starting at $G^1 = G$ with $G^{i+1} = [G^i, G]$ for $i \ge 1$, so $G$ has
nilpotence class $l \ge 1$ when $G^{l+1} = 1$ and $G^l > 1$. In Mathlib's $0$-indexed convention,
`(⊤ : Subgroup G).lowerCentralSeries 0 = ⊤` and
`(⊤ : Subgroup G).lowerCentralSeries (i + 1) = ⁅(⊤ : Subgroup G).lowerCentralSeries i, ⊤⁆`, so
$G^{i+1}$ corresponds to `(⊤ : Subgroup G).lowerCentralSeries i` and the last non-trivial lower
central series term $G^l$ of a group of nilpotency class $l \ge 1$ is
`(⊤ : Subgroup G).lowerCentralSeries (l - 1)`.

This module establishes the lower-central-series structure and exponent divisibility results from
Section 3 of `arXiv:2201.05642v1`:

1. **Central commutator power identities and quotient nilpotency structure**:
   When $[x, y] \in Z(G)$, natural powers pull into either argument via $[x, y]^m = [x^m, y]$ and
   $[x, y]^m = [x, y^m]$. If `Group.nilpotencyClass G = l` with $l \ge 1$, then $G^l$ is central
   and nontrivial; when $l \ge 2$, the quotient $G / G^l$ has nilpotency class $l - 1$ and is
   noncyclic, and if $|G| = p^n$ for a prime $p$, then $l + 1 \le n$.
2. **Exponent divisibility of $G^l$ and noncyclicity above $p^{\lfloor n / (l + 1) \rfloor}$**:
   For a prime $p$ and a group $G$ of order $p^n$ and nilpotency class $l \ge 2$, the exponent of
   $G^l$ divides $p^{\lfloor n / (l + 1) \rfloor}$ (`exponent_lowerCentralSeries_dvd`). In
   particular, whenever $|G^l| > p^{\lfloor n / (l + 1) \rfloor}$, the subgroup $G^l$ is not
   cyclic (`not_isCyclic_lowerCentralSeries_of_lt_card`). Sharpness of the exponent bound is
   witnessed on `DihedralGroup 4` ($p = 2$, $n = 3$, $l = 2$).

## Main declarations

- `pow_commutatorElement_left_of_mem_center`,
  `pow_commutatorElement_right_of_mem_center`
- `nilpotencyClass_eq_iff_lowerCentralSeries`,
  `lowerCentralSeries_pred_le_center`,
  `lowerCentralSeries_pred_ne_bot`,
  `nilpotencyClass_quotient_lowerCentralSeries_pred`,
  `not_isCyclic_quotient_lowerCentralSeries_pred`,
  `succ_le_of_nilpotencyClass_of_natCard_eq_pow`
- `exponent_lowerCentralSeries_dvd`,
  `not_isCyclic_lowerCentralSeries_of_lt_card`,
  `exponent_lowerCentralSeries_dihedralGroup_four`

## Source correspondence

- `arXiv:2201.05642v1`, Section 3 (`main.tex`, lines 214–227 and 241–246):
  - Lower central series characterization and quotient properties (`main.tex`, lines 214–216, 224,
    226, 241): `pow_commutatorElement_left_of_mem_center`,
    `pow_commutatorElement_right_of_mem_center`,
    `nilpotencyClass_eq_iff_lowerCentralSeries`,
    `lowerCentralSeries_pred_le_center`, `lowerCentralSeries_pred_ne_bot`,
    `nilpotencyClass_quotient_lowerCentralSeries_pred`,
    `not_isCyclic_quotient_lowerCentralSeries_pred`,
    `succ_le_of_nilpotencyClass_of_natCard_eq_pow`.
  - `\label{orders}` (`main.tex`, lines 219–227): `exponent_lowerCentralSeries_dvd`, with sharpness
    witness `exponent_lowerCentralSeries_dihedralGroup_four`.
  - Noncyclicity deduction from `\label{orders}` (`main.tex`, line 246):
    `not_isCyclic_lowerCentralSeries_of_lt_card`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2201_05642

section LowerCentralStructure

variable {G : Type*} [Group G]

/-- If the commutator $[x, y]$ lies in the center $Z(G)$, then $[x, y]^m = [x^m, y]$ for every
$m \in \mathbb{N}$. -/
theorem pow_commutatorElement_left_of_mem_center {x y : G}
    (hxy : ⁅x, y⁆ ∈ Subgroup.center G) (m : ℕ) :
    ⁅x, y⁆ ^ m = ⁅x ^ m, y⁆ :=
  Commute.commutatorElement_pow_left (Subgroup.mem_center_iff.mp hxy x) m

/-- If the commutator $[x, y]$ lies in the center $Z(G)$, then $[x, y]^m = [x, y^m]$ for every
$m \in \mathbb{N}$. -/
theorem pow_commutatorElement_right_of_mem_center {x y : G}
    (hxy : ⁅x, y⁆ ∈ Subgroup.center G) (m : ℕ) :
    ⁅x, y⁆ ^ m = ⁅x, y ^ m⁆ :=
  Commute.commutatorElement_pow_right (Subgroup.mem_center_iff.mp hxy y) m

private lemma isNilpotent_of_one_le_nilpotencyClass {l : ℕ} (hl : 1 ≤ l)
    (hcl : Group.nilpotencyClass G = l) : Group.IsNilpotent G := by
  by_contra hnot
  have hzero : Group.nilpotencyClass G = 0 := Group.nilpotencyClass_of_not_nilpotent hnot
  omega

/-- If `Group.nilpotencyClass G = l` with $1 \le l$, then the $(l - 1)$-st $0$-indexed term of the
lower central series is contained in the center $Z(G)$. -/
theorem lowerCentralSeries_pred_le_center {l : ℕ} (hl : 1 ≤ l)
    (hcl : Group.nilpotencyClass G = l) :
    (⊤ : Subgroup G).lowerCentralSeries (l - 1) ≤ Subgroup.center G := by
  have : Group.IsNilpotent G := isNilpotent_of_one_le_nilpotencyClass hl hcl
  rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center, ← Subgroup.lowerCentralSeries_succ,
    Nat.sub_add_cancel hl, ← hcl]
  exact Subgroup.lowerCentralSeries_nilpotencyClass

/-- If `Group.nilpotencyClass G = l` with $1 \le l$, then the $(l - 1)$-st $0$-indexed term of the
lower central series is nontrivial. -/
theorem lowerCentralSeries_pred_ne_bot {l : ℕ} (hl : 1 ≤ l)
    (hcl : Group.nilpotencyClass G = l) :
    (⊤ : Subgroup G).lowerCentralSeries (l - 1) ≠ ⊥ := by
  have : Group.IsNilpotent G := isNilpotent_of_one_le_nilpotencyClass hl hcl
  rw [Ne, Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, hcl]
  omega

/-- For $1 \le l$, a group $G$ satisfies `Group.nilpotencyClass G = l` if and only if
`(⊤ : Subgroup G).lowerCentralSeries l = ⊥` and
`(⊤ : Subgroup G).lowerCentralSeries (l - 1) ≠ ⊥`. -/
theorem nilpotencyClass_eq_iff_lowerCentralSeries {l : ℕ} (hl : 1 ≤ l) :
    Group.nilpotencyClass G = l ↔
      (⊤ : Subgroup G).lowerCentralSeries l = ⊥ ∧
        (⊤ : Subgroup G).lowerCentralSeries (l - 1) ≠ ⊥ := by
  refine ⟨fun hcl ↦ ?_, fun ⟨hbot, hne⟩ ↦ ?_⟩
  · have : Group.IsNilpotent G := isNilpotent_of_one_le_nilpotencyClass hl hcl
    exact ⟨hcl ▸ Subgroup.lowerCentralSeries_nilpotencyClass,
      lowerCentralSeries_pred_ne_bot hl hcl⟩
  · have : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨l, hbot⟩
    have hle : Group.nilpotencyClass G ≤ l :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
    have hgt : ¬ Group.nilpotencyClass G ≤ l - 1 :=
      mt Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hne
    omega

/-- If `Group.nilpotencyClass G = l` with $2 \le l$, then the quotient of $G$ by
`(⊤ : Subgroup G).lowerCentralSeries (l - 1)` has nilpotency class $l - 1$. -/
theorem nilpotencyClass_quotient_lowerCentralSeries_pred {l : ℕ} (hl : 2 ≤ l)
    (hcl : Group.nilpotencyClass G = l) :
    Group.nilpotencyClass (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (l - 1)) = l - 1 := by
  have hl1 : 1 ≤ l := Nat.one_le_of_lt hl
  have : Group.IsNilpotent G := isNilpotent_of_one_le_nilpotencyClass hl1 hcl
  let L := (⊤ : Subgroup G).lowerCentralSeries (l - 1)
  let π := QuotientGroup.mk' L
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      ← Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective L),
      ← Subgroup.map_lowerCentralSeries]
    exact (Subgroup.map_eq_bot_iff L).mpr (QuotientGroup.ker_mk' L).symm.le
  · have hker : π.ker ≤ Subgroup.center G := by
      rw [QuotientGroup.ker_mk']
      exact lowerCentralSeries_pred_le_center hl1 hcl
    have hstep : Group.nilpotencyClass G ≤ Group.nilpotencyClass (G ⧸ L) + 1 :=
      Group.nilpotencyClass_le_of_ker_le_center π hker
    dsimp only [L] at hstep
    omega

/-- If `Group.nilpotencyClass G = l` with $2 \le l$, then the quotient of $G$ by
`(⊤ : Subgroup G).lowerCentralSeries (l - 1)` is not cyclic. -/
theorem not_isCyclic_quotient_lowerCentralSeries_pred {l : ℕ} (hl : 2 ≤ l)
    (hcl : Group.nilpotencyClass G = l) :
    ¬ IsCyclic (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (l - 1)) := by
  have hl1 : 1 ≤ l := Nat.one_le_of_lt hl
  have : Group.IsNilpotent G := isNilpotent_of_one_le_nilpotencyClass hl1 hcl
  let L := (⊤ : Subgroup G).lowerCentralSeries (l - 1)
  intro hcyc
  rcases eq_or_lt_of_le hl with rfl | hlt
  · have hker : (QuotientGroup.mk' L).ker ≤ Subgroup.center G := by
      rw [QuotientGroup.ker_mk']
      exact lowerCentralSeries_pred_le_center hl1 hcl
    have hcomm : IsMulCommutative G :=
      (QuotientGroup.mk' L).isMulCommutative_of_isCyclic_of_ker_le_center hker
    have hle1 : Group.nilpotencyClass G ≤ 1 :=
      Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr hcomm
    omega
  · have hcommQ : IsMulCommutative (G ⧸ L) := IsCyclic.isMulCommutative
    have hle1 : Group.nilpotencyClass (G ⧸ L) ≤ 1 :=
      Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr hcommQ
    have hclQ : Group.nilpotencyClass (G ⧸ L) = l - 1 :=
      nilpotencyClass_quotient_lowerCentralSeries_pred hl hcl
    omega

end LowerCentralStructure

section LowerCentralExponentBound

/-- If $p$ is prime and $G$ is a group of order $p^n$ with nilpotency class $l \ge 2$, then
$l + 1 \le n$. -/
theorem succ_le_of_nilpotencyClass_of_natCard_eq_pow {G : Type*} [Group G] {p n l : ℕ}
    (hp : p.Prime) (hl : 2 ≤ l) (hcl : Group.nilpotencyClass G = l)
    (hcard : Nat.card G = p ^ n) : l + 1 ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  have : Group.IsNilpotent G := isNilpotent_of_one_le_nilpotencyClass (Nat.one_le_of_lt hl) hcl
  by_cases hn2 : 2 ≤ n
  · have hle : Group.nilpotencyClass G ≤ n - 1 :=
      IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (p := p) hn2 hcard
    omega
  · push Not at hn2
    have hcomm : IsMulCommutative G := by
      interval_cases n
      · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by simp [hcard])
        infer_instance
      · have : IsCyclic G := isCyclic_of_prime_card (p := p) (by simpa using hcard)
        infer_instance
    have hle1 : Group.nilpotencyClass G ≤ 1 :=
      Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr hcomm
    omega

private lemma exponent_dvd_of_le_center_of_closure {G : Type*} [Group G] {H : Subgroup G}
    {S : Set G} {m : ℕ} (hZ : H ≤ Subgroup.center G) (hS : Subgroup.closure S = H)
    (hpow : ∀ s ∈ S, s ^ m = 1) : Monoid.exponent H ∣ m := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext ?_
  rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
  have hx : (x : G) ∈ Subgroup.closure S := hS ▸ x.2
  refine Subgroup.closure_induction hpow (one_pow m) (fun a b _ hb iha ihb ↦ ?_)
    (fun a _ iha ↦ by rw [inv_pow, iha, inv_one]) hx
  have hcomm : Commute a b := Subgroup.mem_center_iff.mp (hZ (hS ▸ hb)) a
  rw [hcomm.mul_pow, iha, ihb, mul_one]

private lemma exponent_lowerCentralSeries_dvd_class_two {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcl : Group.nilpotencyClass G = 2) (hcard : Nat.card G = p ^ n) :
    Monoid.exponent ((⊤ : Subgroup G).lowerCentralSeries 1) ∣ p ^ (n / 3) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  let L : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries 1
  have hL_eq : L = _root_.commutator G := Subgroup.top_lowerCentralSeries_one
  have hL_center : L ≤ Subgroup.center G :=
    lowerCentralSeries_pred_le_center (l := 2) (by omega) hcl
  obtain ⟨c, -, hL_card⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ L.card_subgroup_dvd_card)
  by_cases hc : c ≤ n / 3
  · exact dvd_trans Group.exponent_dvd_nat_card (hL_card ▸ Nat.pow_dvd_pow p hc)
  · push Not at hc
    have hmul := L.card_eq_card_quotient_mul_card_subgroup
    rw [hcard, hL_card] at hmul
    obtain ⟨q, -, hQ_card⟩ :=
      (Nat.dvd_prime_pow hp).mp ⟨p ^ c, by rw [hmul]⟩
    rw [hQ_card, ← pow_add] at hmul
    have hqc : q + c = n := Nat.pow_right_injective hp.one_lt hmul.symm
    have hof_surj : Function.Surjective (Group.Abelianization.of (G := G)) :=
      fun x ↦ QuotientGroup.induction_on x fun g ↦ ⟨g, rfl⟩
    have : Finite (Group.Abelianization G) :=
      Finite.of_surjective Group.Abelianization.of hof_surj
    let eAb : G ⧸ L ≃* Group.Abelianization G :=
      (QuotientGroup.quotientMulEquivOfEq (hL_eq.trans (Group.Abelianization.ker_of G).symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective Group.Abelianization.of hof_surj)
    have hAb_card : Nat.card (Group.Abelianization G) = p ^ q :=
      (Nat.card_congr eAb.symm.toEquiv).trans hQ_card
    obtain ⟨ι, _, σ, hσ_gen, hσ_prod⟩ :=
      CommGroup.exists_closure_range_eq_top_and_prod_orderOf_eq_card (Group.Abelianization G)
    choose a ha using fun i : ι ↦ hof_surj (σ i)
    let H : Subgroup G := Subgroup.closure (Set.range a)
    have hHL_top : H ⊔ L = ⊤ := by
      have hmap : H.map (Group.Abelianization.of (G := G)) = ⊤ := by
        rw [MonoidHom.map_closure, ← Set.range_comp]
        have hcomp : Group.Abelianization.of ∘ a = σ := funext ha
        rwa [hcomp]
      rw [hL_eq, ← Group.Abelianization.ker_of G, ← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]
    let S : Set G := { z : G | ∃ i j : ι, ⁅a i, a j⁆ = z }
    have hN_le_L : Subgroup.closure S ≤ L := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, j, rfl⟩
      rw [hL_eq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have _ : (Subgroup.closure S).Normal :=
      Subgroup.normal_of_le_center (hN_le_L.trans hL_center)
    have hS_eq : Subgroup.closure S = L := by
      refine le_antisymm hN_le_L ?_
      rw [hL_eq, Subgroup.commutator_eq_of_sup_le_center (hL_eq ▸ hL_center) (hL_eq ▸ hHL_top)]
      refine TauCeti.commutator_closure_closure_le
        Subgroup.le_normalizer_of_normal Subgroup.le_normalizer_of_normal ?_
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact Subgroup.subset_closure ⟨i, j, rfl⟩
    refine exponent_dvd_of_le_center_of_closure hL_center hS_eq ?_
    rintro _ ⟨i, j, rfl⟩
    by_cases hij : i = j
    · rw [hij, commutatorElement_self, one_pow]
    · have hpair_dvd : orderOf (σ i) * orderOf (σ j) ∣ p ^ q := by
        have hpair : ∏ k ∈ ({i, j} : Finset ι), orderOf (σ k) = orderOf (σ i) * orderOf (σ j) :=
          Finset.prod_pair hij
        rw [← hAb_card, ← hσ_prod, ← hpair]
        exact Finset.prod_dvd_prod_of_subset ({i, j} : Finset ι) Finset.univ
          (fun k ↦ orderOf (σ k)) (Finset.subset_univ _)
      obtain ⟨ei, -, hei⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_right_dvd hpair_dvd)
      obtain ⟨ej, -, hej⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_left_dvd hpair_dvd)
      rw [hei, hej, ← pow_add] at hpair_dvd
      have he_sum : ei + ej ≤ q := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpair_dvd
      have hdiv_mod : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
      have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by omega)
      have he_min : ei ≤ n / 3 ∨ ej ≤ n / 3 := by omega
      have hcomm_center : ⁅a i, a j⁆ ∈ Subgroup.center G :=
        hL_center (hL_eq ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
          (Subgroup.mem_top _))
      rcases he_min with hi_le | hj_le
      · have hpow_σ : σ i ^ (p ^ (n / 3)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hei ▸ Nat.pow_dvd_pow p hi_le)
        have hai_mem : a i ^ (p ^ (n / 3)) ∈ Subgroup.center G := by
          refine hL_center (hL_eq ▸ ?_)
          rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker, map_pow, ha i, hpow_σ]
        rw [pow_commutatorElement_left_of_mem_center hcomm_center,
          commutatorElement_eq_one_iff_mul_comm.mpr
            (Subgroup.mem_center_iff.mp hai_mem (a j)).symm]
      · have hpow_σ : σ j ^ (p ^ (n / 3)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hej ▸ Nat.pow_dvd_pow p hj_le)
        have haj_mem : a j ^ (p ^ (n / 3)) ∈ Subgroup.center G := by
          refine hL_center (hL_eq ▸ ?_)
          rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker, map_pow, ha j, hpow_σ]
        rw [pow_commutatorElement_right_of_mem_center hcomm_center,
          commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp haj_mem (a i))]

/-- If $p$ is prime and $G$ is a group of order $p^n$ and nilpotency class $l \ge 2$, then the
exponent of `(⊤ : Subgroup G).lowerCentralSeries (l - 1)` divides $p^{\lfloor n / (l + 1) \rfloor}$.
-/
theorem exponent_lowerCentralSeries_dvd {G : Type*} [Group G] {p n l : ℕ}
    (hp : p.Prime) (hl : 2 ≤ l) (hcl : Group.nilpotencyClass G = l)
    (hcard : Nat.card G = p ^ n) :
    Monoid.exponent ((⊤ : Subgroup G).lowerCentralSeries (l - 1)) ∣ p ^ (n / (l + 1)) := by
  induction l generalizing G n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hl with hk2 | hk_gt
    · have hk1 : k = 1 := by omega
      subst hk1
      exact exponent_lowerCentralSeries_dvd_class_two hp hcl hcard
    · have hk_ge2 : 2 ≤ k := by omega
      have : Finite G :=
        Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
      let L : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries k
      have hL_center : L ≤ Subgroup.center G :=
        lowerCentralSeries_pred_le_center (l := k + 1) (by omega) hcl
      obtain ⟨c, -, hL_card⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ L.card_subgroup_dvd_card)
      by_cases hc : c ≤ n / (k + 2)
      · exact dvd_trans Group.exponent_dvd_nat_card (hL_card ▸ Nat.pow_dvd_pow p hc)
      · push Not at hc
        have hmul := L.card_eq_card_quotient_mul_card_subgroup
        rw [hcard, hL_card] at hmul
        obtain ⟨q, -, hQ_card⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ c, by rw [hmul]⟩
        rw [hQ_card, ← pow_add] at hmul
        have hqc : q + c = n := Nat.pow_right_injective hp.one_lt hmul.symm
        have hdiv_mod : (k + 2) * (n / (k + 2)) + n % (k + 2) = n :=
          Nat.div_add_mod n (k + 2)
        have hmod_lt : n % (k + 2) < k + 2 := Nat.mod_lt n (by omega)
        have hsplit1 : (k + 2) * (n / (k + 2)) = (k + 1) * (n / (k + 2)) + n / (k + 2) := by ring
        have hsplit2 : (n / (k + 2) + 1) * (k + 1) = (k + 1) * (n / (k + 2)) + (k + 1) := by ring
        have hq_lt : q < (n / (k + 2) + 1) * (k + 1) := by omega
        have hq_div_le : q / (k + 1) ≤ n / (k + 2) :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hq_lt)
        have hclQ : Group.nilpotencyClass (G ⧸ L) = k :=
          nilpotencyClass_quotient_lowerCentralSeries_pred (l := k + 1) (by omega) hcl
        have hexpQ : Monoid.exponent ((⊤ : Subgroup (G ⧸ L)).lowerCentralSeries (k - 1)) ∣
            p ^ (n / (k + 2)) :=
          dvd_trans (ih hk_ge2 hclQ hQ_card) (Nat.pow_dvd_pow p hq_div_le)
        let S : Set G :=
          { z : G | ∃ a ∈ (⊤ : Subgroup G).lowerCentralSeries (k - 1),
            ∃ b ∈ (⊤ : Subgroup G), ⁅a, b⁆ = z }
        have hS_eq : Subgroup.closure S = L := by
          change Subgroup.closure S = (⊤ : Subgroup G).lowerCentralSeries k
          rw [show k = (k - 1) + 1 by omega, Subgroup.lowerCentralSeries_succ,
            Subgroup.commutator_def]
        refine exponent_dvd_of_le_center_of_closure hL_center hS_eq ?_
        rintro _ ⟨a, ha, b, -, rfl⟩
        let π := QuotientGroup.mk' L
        have hπa : π a ∈ (⊤ : Subgroup (G ⧸ L)).lowerCentralSeries (k - 1) := by
          rw [← Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective L),
            ← Subgroup.map_lowerCentralSeries]
          exact Subgroup.mem_map_of_mem π ha
        have hπa_pow : (π a) ^ (p ^ (n / (k + 2))) = 1 := by
          have hsub := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexpQ) ⟨π a, hπa⟩
          exact congrArg Subtype.val hsub
        have ha_center : a ^ (p ^ (n / (k + 2))) ∈ Subgroup.center G := by
          refine hL_center ((QuotientGroup.eq_one_iff _).mp ?_)
          rw [← QuotientGroup.mk'_apply, map_pow]
          exact hπa_pow
        have hab_center : ⁅a, b⁆ ∈ Subgroup.center G := by
          refine hL_center ?_
          rw [← hS_eq]
          exact Subgroup.subset_closure ⟨a, ha, b, Subgroup.mem_top b, rfl⟩
        rw [pow_commutatorElement_left_of_mem_center hab_center,
          commutatorElement_eq_one_iff_mul_comm.mpr
            (Subgroup.mem_center_iff.mp ha_center b).symm]

/-- If $p$ is prime and $G$ is a group of order $p^n$ and nilpotency class $l \ge 2$ whose last
non-trivial lower central series term `(⊤ : Subgroup G).lowerCentralSeries (l - 1)` has order
strictly greater than $p^{\lfloor n / (l + 1) \rfloor}$, then that subgroup is not cyclic. -/
theorem not_isCyclic_lowerCentralSeries_of_lt_card {G : Type*} [Group G] {p n l : ℕ}
    (hp : p.Prime) (hl : 2 ≤ l) (hcl : Group.nilpotencyClass G = l)
    (hcard : Nat.card G = p ^ n)
    (hgt : p ^ (n / (l + 1)) < Nat.card ((⊤ : Subgroup G).lowerCentralSeries (l - 1))) :
    ¬ IsCyclic ((⊤ : Subgroup G).lowerCentralSeries (l - 1)) := by
  let L := (⊤ : Subgroup G).lowerCentralSeries (l - 1)
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L)
  have hzpow_top : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hcard_eq_ord : Nat.card L = orderOf g := by
    rw [← Nat.card_zpowers, hzpow_top]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  have hdvd : Nat.card L ∣ p ^ (n / (l + 1)) := by
    rw [hcard_eq_ord]
    exact dvd_trans (Monoid.order_dvd_exponent g)
      (exponent_lowerCentralSeries_dvd hp hl hcl hcard)
  exact hgt.not_ge (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)

/-- Sharpness witness on `DihedralGroup 4` ($p = 2$, $n = 3$, $l = 2$): the derived subgroup
`(⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1` has exponent
$2 = 2^{\lfloor 3 / (2 + 1) \rfloor}$, attaining equality in `exponent_lowerCentralSeries_dvd`. -/
theorem exponent_lowerCentralSeries_dihedralGroup_four :
    Monoid.exponent ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries (2 - 1)) =
      2 ^ (3 / (2 + 1)) := by
  let L := (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries (2 - 1)
  have hcl : Group.nilpotencyClass (DihedralGroup 4) = 2 :=
    IsPGroup.nilpotencyClass_dihedralGroup_four
  have hdvd : Monoid.exponent L ∣ 2 ^ (3 / (2 + 1)) :=
    exponent_lowerCentralSeries_dvd Nat.prime_two le_rfl hcl
      (by rw [DihedralGroup.nat_card]; decide)
  have hne : L ≠ ⊥ := lowerCentralSeries_pred_ne_bot (by decide) hcl
  have : Nontrivial L := L.nontrivial_iff_ne_bot.mpr hne
  have hgt : 1 < Monoid.exponent L := Monoid.one_lt_exponent
  have hle : Monoid.exponent L ≤ 2 := Nat.le_of_dvd (by decide) (by simpa using hdvd)
  change Monoid.exponent L = 2
  omega

end LowerCentralExponentBound

end Papers.arxiv_2201_05642

end
