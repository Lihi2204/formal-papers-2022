module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Connor Berson, Hoang Anh Just,
   "On Perfect Bases in Finite Abelian Groups", arXiv:2211.13675,
   https://arxiv.org/abs/2211.13675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13675.Defs
public import Papers.arxiv_2211_13675.RestrictedElemAbelian
public import Papers.arxiv_2211_13675.RestrictedNonElemAbelianSmall
public import Papers.arxiv_2211_13675.RestrictedNonElemAbelianCard16
public import Papers.arxiv_2211_13675.RestrictedNonElemAbelianZ4Sq
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.IntervalCases

/-!
# Proof of Theorem 3: Classification of Finite Abelian Groups with a Perfect Restricted 2-Basis

This module formalizes the non-elementary-abelian $2$-group analysis in Section 3 (lines 194–238)
and the complete classification **Theorem 3** (`\label{CoHo-3}`, lines 124–127) of B. Bajnok,
C. Berson, and H. A. Just, *On Perfect Bases in Finite Abelian Groups*, `arXiv:2211.13675`:

1. **The $2$-torsion subgroup $L = \{g \in G \mid 2g = 0\}$ (lines 196–199)**:
   - $L$ is an elementary abelian $2$-subgroup of $G$, so $|L| = 2^r$ for some $r \ge 0$ and
     $|L| \mid |G|$.
2. **Representation number $R(g) \in \{0, 1, 2, m\}$ and divisibility (lines 204–213)**:
   - For $2|G| = m^2 + m + 2$, neither $3$ nor $5$ ever divides $|G|$.
   - Every nonzero $g \in A - A$ has representation number $R(g) \in \{1, 2\}$ (since $R(g) \ge 3$
     forces $3g = 0$ with $g \ne 0$, contradicting $3 \nmid |G|$).
3. **Twins, awesum elements, and the union bound (lines 214–230)**:
   - Twin differences in $(A - A) \setminus \{0\}$ lie in $L \setminus \{0\}$ and are uniquely
     determined by each element of $L \setminus \{0\}$, giving $\beta \le |L| - 1$ twin pairs.
   - Each awesum element $a \in A$ ($2a \in 2\hat{\;}A$) yields two elements of $(A - A) \setminus
     \{0\}$ with $R(g) = 2$ and cannot lie in $(A - A) \cap A$, giving
     $|A - A| = m^2 - (m - 1) - \beta - 2\gamma$, $|(A - A) \cap A| \le m - \gamma$, and
     $$|(A - A) \cup A| \ge m^2 - 2m + 2 - |L|.$$
   - When $G$ is not an elementary abelian $2$-group, $|L| \le |G|/2$ forces $m \le 10$; since
     $3 \nmid |G|$, $5 \nmid |G|$, and $|G| = (m^2 + m + 2)/2$ is never a power of $2$ for
     $6 \le m \le 10$, we get $7|L| \le |G|$, forcing $m \le 5$.
4. **Theorem 3 (`\label{CoHo-3}`, lines 124–127)**:
   - A nontrivial finite abelian group $G$ has a perfect restricted $2$-basis if and only if
     $G \cong \mathbb{Z}_2$, $\mathbb{Z}_4$, $\mathbb{Z}_7$, $\mathbb{Z}_2^2$, $\mathbb{Z}_2^4$, or
     $\mathbb{Z}_2^2 \times \mathbb{Z}_4$.

## Main declarations

- `Papers.arxiv_2211_13675.twoTorsionSubgroup`: the $2$-torsion subgroup
  $L = \{g \in G \mid 2g = 0\}$.
- `Papers.arxiv_2211_13675.repCount`: the representation number
  $R(g) = \#\{(a, b) \in A^2 \mid a - b = g\}$.
- `Papers.arxiv_2211_13675.card_union_sub_self_ge`: the lower bound
  $|(A - A) \cup A| \ge m^2 - 2m + 2 - |L|$.
- `Papers.arxiv_2211_13675.not_isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff`:
  classification when $G$ is not an elementary abelian $2$-group.
- `Papers.arxiv_2211_13675.exists_isPerfectRestrictedAddBasis_two_iff`: **Theorem 3**.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2211_13675

section NonElemAbelian2

/-- The $2$-torsion subgroup $L = \{g \in G \mid 2g = 0\}$ of an additive abelian group
(Section 3, line 196). -/
def twoTorsionSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {g : G | 2 • g = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change 2 • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change 2 • a = 0 at ha
    change 2 • (-a) = 0
    simp [ha]

@[simp]
theorem mem_twoTorsionSubgroup_iff {G : Type*} [AddCommGroup G] {g : G} :
    g ∈ twoTorsionSubgroup G ↔ 2 • g = 0 :=
  Iff.rfl

/-- $L = \{g \in G \mid 2g = 0\}$ is an elementary abelian $2$-group. -/
theorem isElemAbelian2Group_twoTorsionSubgroup (G : Type*) [AddCommGroup G] :
    IsElemAbelian2Group (twoTorsionSubgroup G) := fun x ↦ Subtype.ext x.2

/-- In any finite additive abelian group $G$, $|L| = 2^r$ for some $r \in \mathbb{N}$
(Section 3, lines 197–199). -/
theorem exists_card_twoTorsionSubgroup_eq_two_pow (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ r : ℕ, Nat.card (twoTorsionSubgroup G) = 2 ^ r := by
  obtain ⟨r, ⟨iso⟩⟩ :=
    exists_addEquiv_fin_zmod_two_of_isElemAbelian2Group (isElemAbelian2Group_twoTorsionSubgroup G)
  refine ⟨r, ?_⟩
  have hc := Nat.card_congr iso.toEquiv
  rw [Nat.card_pi] at hc
  simpa [Nat.card_zmod] using hc

/-- If $G$ is not an elementary abelian $2$-group, then $2|L| \le |G|$ (Section 3, line 229). -/
theorem two_mul_card_twoTorsionSubgroup_le {G : Type*} [AddCommGroup G] [Finite G]
    (hnot2 : ¬ IsElemAbelian2Group G) :
    2 * Nat.card (twoTorsionSubgroup G) ≤ Nat.card G := by
  have hdvd : Nat.card (twoTorsionSubgroup G) ∣ Nat.card G :=
    ⟨(twoTorsionSubgroup G).index,
      (twoTorsionSubgroup G).index_mul_card.symm.trans (mul_comm _ _)⟩
  rcases hdvd with ⟨k, hk⟩
  have hpos : 0 < Nat.card (twoTorsionSubgroup G) := Nat.card_pos
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    have hG0 : Nat.card G = 0 := by simpa using hk
    exact Nat.ne_of_gt (Nat.card_pos (α := G)) hG0
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    have htop : twoTorsionSubgroup G = ⊤ :=
      AddSubgroup.eq_top_of_card_eq (twoTorsionSubgroup G) hk.symm
    refine hnot2 fun g ↦ ?_
    have hg : g ∈ twoTorsionSubgroup G := htop ▸ AddSubgroup.mem_top g
    exact hg
  have hk2 : 2 ≤ k := by omega
  nlinarith

/-- For any $m \in \mathbb{N}$, $3$ never divides $(m^2 + m + 2)/2$ (Section 3, line 212). -/
theorem three_not_dvd_of_two_mul_eq {m n : ℕ} (hn : 2 * n = m ^ 2 + m + 2) : ¬ (3 ∣ n) := by
  rintro ⟨q, rfl⟩
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : 3 ∣ m := Nat.dvd_of_mod_eq_zero h0
    ring_nf at hn; omega
  · obtain ⟨k, hk⟩ : 3 ∣ m - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hm : m = 3 * k + 1 := by omega
    rw [hm] at hn; ring_nf at hn; omega
  · obtain ⟨k, hk⟩ : 3 ∣ m - 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have hm : m = 3 * k + 2 := by omega
    rw [hm] at hn; ring_nf at hn; omega

/-- For any $m \in \mathbb{N}$, $5$ never divides $(m^2 + m + 2)/2$ (Section 3, line 229). -/
theorem five_not_dvd_of_two_mul_eq {m n : ℕ} (hn : 2 * n = m ^ 2 + m + 2) : ¬ (5 ∣ n) := by
  rintro ⟨q, rfl⟩
  have hmod : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4
  · obtain ⟨k, rfl⟩ : 5 ∣ m := Nat.dvd_of_mod_eq_zero h0
    ring_nf at hn; omega
  · obtain ⟨k, hk⟩ : 5 ∣ m - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hm : m = 5 * k + 1 := by omega
    rw [hm] at hn; ring_nf at hn; omega
  · obtain ⟨k, hk⟩ : 5 ∣ m - 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have hm : m = 5 * k + 2 := by omega
    rw [hm] at hn; ring_nf at hn; omega
  · obtain ⟨k, hk⟩ : 5 ∣ m - 3 := Nat.dvd_of_mod_eq_zero (by omega)
    have hm : m = 5 * k + 3 := by omega
    rw [hm] at hn; ring_nf at hn; omega
  · obtain ⟨k, hk⟩ : 5 ∣ m - 4 := Nat.dvd_of_mod_eq_zero (by omega)
    have hm : m = 5 * k + 4 := by omega
    rw [hm] at hn; ring_nf at hn; omega

/-- When $6 \le m \le 10$ and $G$ is not an elementary abelian $2$-group with
$2|G| = m^2 + m + 2$, we must have $7|L| \le |G|$ (Section 3, line 229). -/
theorem seven_mul_card_twoTorsionSubgroup_le {G : Type*} [AddCommGroup G] [Finite G]
    (hnot2 : ¬ IsElemAbelian2Group G) {m : ℕ} (hm6 : 6 ≤ m) (hm10 : m ≤ 10)
    (hn : 2 * Nat.card G = m ^ 2 + m + 2) :
    7 * Nat.card (twoTorsionSubgroup G) ≤ Nat.card G := by
  have hdvd : Nat.card (twoTorsionSubgroup G) ∣ Nat.card G :=
    ⟨(twoTorsionSubgroup G).index,
      (twoTorsionSubgroup G).index_mul_card.symm.trans (mul_comm _ _)⟩
  rcases hdvd with ⟨k, hk⟩
  obtain ⟨r, hr⟩ := exists_card_twoTorsionSubgroup_eq_two_pow G
  have h2le := two_mul_card_twoTorsionSubgroup_le hnot2
  have h3 := three_not_dvd_of_two_mul_eq hn
  have h5 := five_not_dvd_of_two_mul_eq hn
  have hk_ne3 : k ≠ 3 := fun h ↦ h3 ⟨Nat.card (twoTorsionSubgroup G), by rw [hk, h, mul_comm]⟩
  have hk_ne5 : k ≠ 5 := fun h ↦ h5 ⟨Nat.card (twoTorsionSubgroup G), by rw [hk, h, mul_comm]⟩
  have hk_ne6 : k ≠ 6 := fun h ↦
    h3 ⟨2 * Nat.card (twoTorsionSubgroup G), by rw [hk, h]; ring⟩
  have hk_ne2 : k ≠ 2 := by
    rintro rfl
    have hpow : Nat.card G = 2 ^ (r + 1) := by rw [hk, hr, pow_succ']; ring
    interval_cases m <;>
      · have hn_val : Nat.card G = 22 ∨ Nat.card G = 29 ∨ Nat.card G = 37 ∨
            Nat.card G = 46 ∨ Nat.card G = 56 := by omega
        have hr_le : r + 1 ≤ 6 := by
          by_contra hgt
          have : 2 ^ 7 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        interval_cases h : r + 1 <;> omega
  have hk_ne4 : k ≠ 4 := by
    rintro rfl
    have hpow : Nat.card G = 2 ^ (r + 2) := by rw [hk, hr, pow_add]; ring
    interval_cases m <;>
      · have hn_val : Nat.card G = 22 ∨ Nat.card G = 29 ∨ Nat.card G = 37 ∨
            Nat.card G = 46 ∨ Nat.card G = 56 := by omega
        have hr_le : r + 2 ≤ 6 := by
          by_contra hgt
          have : 2 ^ 7 ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        interval_cases h : r + 2 <;> omega
  have hk_ge7 : 7 ≤ k := by
    have : 2 ≤ k := by nlinarith [Nat.card_pos (α := twoTorsionSubgroup G)]
    omega
  nlinarith [Nat.card_pos (α := twoTorsionSubgroup G)]

/-- The representation number $R(g) = \#\{(a, b) \in A^2 \mid a - b = g\}$
(Section 3, line 204). -/
def repCount {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (g : G) : ℕ :=
  ((A ×ˢ A).filter fun p : G × G ↦ p.1 - p.2 = g).card

/-- $R(0) = |A|$ (Section 3, line 206). -/
theorem repCount_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    repCount A 0 = A.card := by
  have heq : ((A ×ˢ A).filter fun p : G × G ↦ p.1 - p.2 = 0) = A.image fun a ↦ (a, a) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq,
      sub_eq_zero]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩
      exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨hx, hx⟩, rfl⟩
  rw [repCount, heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]

/-- $R(g) > 0 \iff g \in A - A$ (Section 3, line 206). -/
theorem repCount_pos_iff_mem_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) :
    0 < repCount A g ↔ g ∈ A - A := by
  rw [repCount, Finset.card_pos, Finset.mem_sub]
  simp only [Finset.filter_nonempty_iff, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), ⟨ha, hb⟩, hab⟩

/-- If $A$ is a perfect restricted $2$-basis and $g = a_1 - a_2 = a_3 - a_4 \ne 0$ with
$(a_1, a_2) \ne (a_3, a_4)$, then $a_1 = a_4$ or $a_2 = a_3$ (Section 3, line 209). -/
private lemma eq_of_sub_eq_sub_ne {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : IsPerfectRestrictedAddBasis A 2)
    {a₁ a₂ a₃ a₄ : G} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hg : a₁ - a₂ ≠ 0) (heq : a₁ - a₂ = a₃ - a₄) (hne : (a₁, a₂) ≠ (a₃, a₄)) :
    a₁ = a₄ ∨ a₂ = a₃ := by
  classical
  by_contra hneither
  push Not at hneither
  have ha₁a₂ : a₁ ≠ a₂ := sub_ne_zero.mp hg
  have ha₃a₄ : a₃ ≠ a₄ := sub_ne_zero.mp (heq ▸ hg)
  have ha₁a₃ : a₁ ≠ a₃ := fun h ↦ hne (Prod.ext h (by
    rw [h] at heq
    exact sub_right_inj.mp heq))
  have hsum : a₁ + a₄ = a₂ + a₃ := by
    calc a₁ + a₄ = (a₁ - a₂) + a₂ + a₄ := by abel
      _ = (a₃ - a₄) + a₂ + a₄ := by rw [heq]
      _ = a₂ + a₃ := by abel
  have hS1 : ({a₁, a₄} : Finset G) ⊆ A :=
    Finset.insert_subset ha₁ (Finset.singleton_subset_iff.mpr ha₄)
  have hS2 : ({a₂, a₃} : Finset G) ⊆ A :=
    Finset.insert_subset ha₂ (Finset.singleton_subset_iff.mpr ha₃)
  have hSc1 : ({a₁, a₄} : Finset G).card ≤ 2 := by rw [Finset.card_pair hneither.1]
  have hSc2 : ({a₂, a₃} : Finset G).card ≤ 2 := by rw [Finset.card_pair hneither.2]
  have hu := (hA (a₁ + a₄)).unique
    (y₁ := ⟨{a₁, a₄}, hS1, hSc1⟩) (y₂ := ⟨{a₂, a₃}, hS2, hSc2⟩)
    (by dsimp only; rw [Finset.sum_pair hneither.1])
    (by dsimp only; rw [Finset.sum_pair hneither.2, hsum])
  have hset : ({a₁, a₄} : Finset G) = {a₂, a₃} := congrArg Subtype.val hu
  have hm : a₁ ∈ ({a₂, a₃} : Finset G) := hset ▸ Finset.mem_insert_self a₁ {a₄}
  rcases Finset.mem_insert.mp hm with h12 | hm'
  · exact ha₁a₂ h12
  · exact ha₁a₃ (Finset.mem_singleton.mp hm')

/-- Every nonzero $g \in G$ has representation number $R(g) \le 2$ when $A$ is a perfect
restricted $2$-basis (Section 3, lines 208–213). -/
theorem repCount_le_two_of_ne_zero {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A : Finset G} (hA : IsPerfectRestrictedAddBasis A 2) {g : G} (hg : g ≠ 0) :
    repCount A g ≤ 2 := by
  let _ := Fintype.ofFinite G
  by_contra hgt
  have h3 : 3 ≤ repCount A g := by omega
  let P := (A ×ˢ A).filter fun p : G × G ↦ p.1 - p.2 = g
  have hP2 : 2 < P.card := by change 2 < repCount A g; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hP2
  have hp₁' := Finset.mem_filter.mp hp₁
  have hp₂' := Finset.mem_filter.mp hp₂
  have hp₃' := Finset.mem_filter.mp hp₃
  have ha₁ : p₁.1 ∈ A := (Finset.mem_product.mp hp₁'.1).1
  have ha₂ : p₁.2 ∈ A := (Finset.mem_product.mp hp₁'.1).2
  have ha₃ : p₂.1 ∈ A := (Finset.mem_product.mp hp₂'.1).1
  have ha₄ : p₂.2 ∈ A := (Finset.mem_product.mp hp₂'.1).2
  have ha₅ : p₃.1 ∈ A := (Finset.mem_product.mp hp₃'.1).1
  have ha₆ : p₃.2 ∈ A := (Finset.mem_product.mp hp₃'.1).2
  have heq12 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := hp₁'.2.trans hp₂'.2.symm
  have heq13 : p₁.1 - p₁.2 = p₃.1 - p₃.2 := hp₁'.2.trans hp₃'.2.symm
  have heq23 : p₂.1 - p₂.2 = p₃.1 - p₃.2 := hp₂'.2.trans hp₃'.2.symm
  have hne1 : p₁.1 ≠ p₂.1 := fun h ↦ h12 (Prod.ext h (sub_right_inj.mp (h ▸ heq12)))
  have hne2 : p₁.1 ≠ p₃.1 := fun h ↦ h13 (Prod.ext h (sub_right_inj.mp (h ▸ heq13)))
  have hne3 : p₂.1 ≠ p₃.1 := fun h ↦ h23 (Prod.ext h (sub_right_inj.mp (h ▸ heq23)))
  have hne4 : p₁.2 ≠ p₂.2 := fun h ↦ h12 (Prod.ext (sub_left_inj.mp (h ▸ heq12)) h)
  have hne5 : p₁.2 ≠ p₃.2 := fun h ↦ h13 (Prod.ext (sub_left_inj.mp (h ▸ heq13)) h)
  have hne6 : p₂.2 ≠ p₃.2 := fun h ↦ h23 (Prod.ext (sub_left_inj.mp (h ▸ heq23)) h)
  have c12 := eq_of_sub_eq_sub_ne hA ha₁ ha₂ ha₃ ha₄ (hp₁'.2.symm ▸ hg) heq12 h12
  have c13 := eq_of_sub_eq_sub_ne hA ha₁ ha₂ ha₅ ha₆ (hp₁'.2.symm ▸ hg) heq13 h13
  have c23 := eq_of_sub_eq_sub_ne hA ha₃ ha₄ ha₅ ha₆ (hp₂'.2.symm ▸ hg) heq23 h23
  have h3g : 3 • g = 0 := by
    rcases c12 with h14 | h23'
    · have h25 : p₁.2 = p₃.1 := by
        rcases c13 with h16 | h25
        · exact absurd (h14.symm.trans h16) hne6
        · exact h25
      have h36 : p₂.1 = p₃.2 := by
        rcases c23 with h36 | h45
        · exact h36
        · exact absurd (h14.trans h45) hne2
      calc 3 • g = (p₁.1 - p₁.2) + (p₂.1 - p₂.2) + (p₃.1 - p₃.2) := by
            rw [hp₁'.2, hp₂'.2, hp₃'.2]; module
        _ = (p₁.1 - p₁.2) + (p₂.1 - p₁.1) + (p₁.2 - p₂.1) := by rw [← h14, ← h25, ← h36]
        _ = 0 := by abel
    · have h16 : p₁.1 = p₃.2 := by
        rcases c13 with h16 | h25
        · exact h16
        · exact absurd (h23'.symm.trans h25) hne3
      have h45 : p₂.2 = p₃.1 := by
        rcases c23 with h36 | h45
        · exact absurd (h23'.trans h36) hne5
        · exact h45
      calc 3 • g = (p₁.1 - p₁.2) + (p₂.1 - p₂.2) + (p₃.1 - p₃.2) := by
            rw [hp₁'.2, hp₂'.2, hp₃'.2]; module
        _ = (p₁.1 - p₁.2) + (p₁.2 - p₂.2) + (p₂.2 - p₁.1) := by rw [← h23', ← h16, ← h45]
        _ = 0 := by abel
  have hdvd3 : 3 ∣ addOrderOf g := by
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3g
    have hne1 : addOrderOf g ≠ 1 := fun h1 ↦ hg (by
      have := addOrderOf_nsmul_eq_zero g; rw [h1, one_nsmul] at this; exact this)
    exact (Nat.prime_three.dvd_iff_eq hne1).mp hd ▸ dvd_rfl
  have hdvdG : addOrderOf g ∣ Fintype.card G := addOrderOf_dvd_card
  have hcardG := hA.card_group_eq
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hcardG
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at hcardG
  have h2G : 2 * Fintype.card G = A.card ^ 2 + A.card + 2 := by
    have hch : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
      rw [Nat.choose_two_right]
      rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      · rw [hk]; have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
        have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by rw [hsub1]; ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
    have hA1 : 1 ≤ A.card := by
      by_contra h0
      have : A.card = 0 := by omega
      simp [this] at hcardG
      exact hg (Fintype.card_le_one_iff.mp (by omega) g 0)
    zify [hA1] at hch hcardG ⊢
    linarith
  exact three_not_dvd_of_two_mul_eq h2G (dvd_trans hdvd3 hdvdG)

/-- **The union lower bound (Section 3, lines 214–226)**:
if $A$ is a perfect restricted $2$-basis of size $m$ in a nontrivial finite abelian group $G$, then
$$|(A - A) \cup A| \ge m^2 - 2m + 2 - |L|.$$ -/
theorem card_union_sub_self_ge {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G]
    [DecidableEq G] {A : Finset G} (hA : IsPerfectRestrictedAddBasis A 2) :
    A.card ^ 2 + 2 ≤ ((A - A) ∪ A).card + 2 * A.card + Nat.card (twoTorsionSubgroup G) := by
  let _ := Fintype.ofFinite G
  let m := A.card
  let D := A - A
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    have hG := hA.card_group_eq
    simp [m, this, Finset.sum_range_succ] at hG
    have h1 : 1 < Fintype.card G := Fintype.one_lt_card
    omega
  have h0D : (0 : G) ∈ D := by
    rcases Finset.card_pos.mp hm_pos with ⟨a, haA⟩
    exact Finset.mem_sub.mpr ⟨a, haA, a, haA, sub_self a⟩
  let D₀ := D.erase 0
  let D₂ := D₀.filter fun g ↦ repCount A g = 2
  let D₁ := D₀.filter fun g ↦ repCount A g ≠ 2
  have hsum_pairs : ∑ g ∈ D, repCount A g = m ^ 2 := by
    have hpart : (A ×ˢ A).card = ∑ g ∈ D, repCount A g := by
      rw [Finset.card_eq_sum_card_image (fun p : G × G ↦ p.1 - p.2) (A ×ˢ A)]
      have himg : (A ×ˢ A).image (fun p : G × G ↦ p.1 - p.2) = D := by
        ext x
        simp only [D, Finset.mem_image, Finset.mem_product, Finset.mem_sub]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
        · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      rw [himg]
      rfl
    rw [← hpart, Finset.card_product, sq]
  have hD₁_val : ∀ g ∈ D₁, repCount A g = 1 := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hg0 : g ≠ 0 := (Finset.mem_erase.mp hg'.1).1
    have hpos : 0 < repCount A g :=
      (repCount_pos_iff_mem_sub A g).mpr (Finset.mem_of_mem_erase hg'.1)
    have hle : repCount A g ≤ 2 := repCount_le_two_of_ne_zero hA hg0
    omega
  have hD_card : D.card + (m - 1) + D₂.card = m ^ 2 := by
    have hsplit0 : ∑ g ∈ D, repCount A g = repCount A 0 + ∑ g ∈ D₀, repCount A g :=
      (Finset.add_sum_erase D (repCount A) h0D).symm
    have hsplit12 : ∑ g ∈ D₀, repCount A g =
        (∑ g ∈ D₂, repCount A g) + (∑ g ∈ D₁, repCount A g) :=
      (Finset.sum_filter_add_sum_filter_not D₀ (fun g ↦ repCount A g = 2) (repCount A)).symm
    have hsum2 : ∑ g ∈ D₂, repCount A g = 2 * D₂.card := by
      rw [Finset.sum_congr rfl (fun g hg ↦ (Finset.mem_filter.mp hg).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hsum1 : ∑ g ∈ D₁, repCount A g = D₁.card := by
      rw [Finset.sum_congr rfl hD₁_val, Finset.sum_const, smul_eq_mul, mul_one]
    have hD₀_c : D₂.card + D₁.card = D.card - 1 := by
      have hsc := (Finset.sum_filter_add_sum_filter_not D₀ (fun g ↦ repCount A g = 2)
        (fun _ : G ↦ (1 : ℕ))).symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsc
      rw [← hsc, Finset.card_erase_of_mem h0D]
    have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨0, h0D⟩
    rw [hsplit0, repCount_zero, hsplit12, hsum2, hsum1] at hsum_pairs
    omega
  let T : Finset G := D₀.filter fun g ↦ 2 • g = 0
  let W : Finset G := A.filter fun a ↦ ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ 2 • a = b + c
  have hT_bound : T.card + 1 ≤ Nat.card (twoTorsionSubgroup G) := by
    let _ : Fintype (twoTorsionSubgroup G) := Fintype.ofFinite _
    have hsub : insert 0 T ⊆ Finset.univ.filter fun g : G ↦ 2 • g = 0 := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgT
      · simp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hgT).2⟩
    have h0T : (0 : G) ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hLcard : (Finset.univ.filter fun g : G ↦ 2 • g = 0).card =
        Nat.card (twoTorsionSubgroup G) := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun g hg ↦ (⟨g, (Finset.mem_filter.mp hg).2⟩ : twoTorsionSubgroup G))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h0T, hLcard] at hle
    exact hle
  have hW_sub_non_inter : W ⊆ A \ (D ∩ A) := by
    intro a haW
    have ha' := Finset.mem_filter.mp haW
    rcases ha' with ⟨haA, b, hbA, c, hcA, hbc, h2a⟩
    rw [Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨haA, fun ⟨haD, _⟩ ↦ ?_⟩
    rcases Finset.mem_sub.mp haD with ⟨a', ha'A, a'', ha''A, hsub⟩
    have haa'' : a = a'' := by
      by_contra hne
      have hu := (hA a').unique
        (y₁ := ⟨{a, a''}, Finset.insert_subset haA (Finset.singleton_subset_iff.mpr ha''A),
          by rw [Finset.card_pair hne]⟩)
        (y₂ := ⟨{a'}, Finset.singleton_subset_iff.mpr ha'A, by simp⟩)
        (by dsimp only; rw [Finset.sum_pair hne]; abel_nf; rw [← hsub]; abel)
        (by dsimp only; rw [Finset.sum_singleton])
      have hcard_eq := congrArg (fun s ↦ s.1.card) hu
      dsimp only at hcard_eq
      rw [Finset.card_pair hne, Finset.card_singleton] at hcard_eq
      omega
    subst haa''
    have ha'2a : a' = 2 • a := by
      calc a' = (a' - a) + a := by abel
        _ = a + a := by rw [hsub]
        _ = 2 • a := (two_nsmul a).symm
    have hu := (hA a').unique
      (y₁ := ⟨{b, c}, Finset.insert_subset hbA (Finset.singleton_subset_iff.mpr hcA),
        by rw [Finset.card_pair hbc]⟩)
      (y₂ := ⟨{a'}, Finset.singleton_subset_iff.mpr ha'A, by simp⟩)
      (by dsimp only; rw [Finset.sum_pair hbc, ← h2a, ← ha'2a])
      (by dsimp only; rw [Finset.sum_singleton])
    have hcard_eq := congrArg (fun s ↦ s.1.card) hu
    dsimp only at hcard_eq
    rw [Finset.card_pair hbc, Finset.card_singleton] at hcard_eq
    omega
  have hDA_le : (D ∩ A).card + W.card ≤ m := by
    have hle := Finset.card_le_card hW_sub_non_inter
    have hsub_le : (D ∩ A).card ≤ m := Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right] at hle
    change W.card ≤ m - (D ∩ A).card at hle
    omega
  have hD₂_bound : D₂.card ≤ T.card + 2 * W.card := by
    have hdiff_sub : D₂ \ T ⊆ W.biUnion fun a ↦
        (A.filter fun b ↦ ∃ c ∈ A, b ≠ c ∧ 2 • a = b + c).image fun b ↦ a - b := by
      intro g hg
      rcases Finset.mem_sdiff.mp hg with ⟨hg2, hgT⟩
      have hg2' := Finset.mem_filter.mp hg2
      have hg0 : g ≠ 0 := (Finset.mem_erase.mp hg2'.1).1
      have h2g : 2 • g ≠ 0 := fun h ↦ hgT (Finset.mem_filter.mpr ⟨hg2'.1, h⟩)
      let P := (A ×ˢ A).filter fun p : G × G ↦ p.1 - p.2 = g
      have hP1 : 1 < P.card := by change 1 < repCount A g; rw [hg2'.2]; decide
      obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hP1
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp₂' := Finset.mem_filter.mp hp₂
      have ha₁ : p₁.1 ∈ A := (Finset.mem_product.mp hp₁'.1).1
      have ha₂ : p₁.2 ∈ A := (Finset.mem_product.mp hp₁'.1).2
      have ha₃ : p₂.1 ∈ A := (Finset.mem_product.mp hp₂'.1).1
      have ha₄ : p₂.2 ∈ A := (Finset.mem_product.mp hp₂'.1).2
      have heq12 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := hp₁'.2.trans hp₂'.2.symm
      rcases eq_of_sub_eq_sub_ne hA ha₁ ha₂ ha₃ ha₄ (hp₁'.2.symm ▸ hg0) heq12 hp12 with h14 | h23
      · have hne23 : p₁.2 ≠ p₂.1 := by
          intro h23
          apply h2g
          calc 2 • g = (p₁.1 - p₁.2) + (p₂.1 - p₂.2) := by
                rw [hp₁'.2, hp₂'.2, two_nsmul]
            _ = (p₁.1 - p₁.2) + (p₁.2 - p₁.1) := by rw [← h14, ← h23]
            _ = 0 := by abel
        have h2a : 2 • p₁.1 = p₁.2 + p₂.1 := by
          calc 2 • p₁.1 = (p₁.1 - p₁.2) + p₁.2 + p₁.1 := by module
            _ = (p₂.1 - p₂.2) + p₁.2 + p₁.1 := by rw [heq12]
            _ = p₁.2 + p₂.1 := by rw [← h14]; abel
        rw [Finset.mem_biUnion]
        refine ⟨p₁.1, Finset.mem_filter.mpr ⟨ha₁, p₁.2, ha₂, p₂.1, ha₃, hne23, h2a⟩, ?_⟩
        rw [Finset.mem_image]
        exact ⟨p₁.2, Finset.mem_filter.mpr ⟨ha₂, p₂.1, ha₃, hne23, h2a⟩, hp₁'.2⟩
      · have hne14 : p₁.1 ≠ p₂.2 := by
          intro h14
          apply h2g
          calc 2 • g = (p₁.1 - p₁.2) + (p₂.1 - p₂.2) := by
                rw [hp₁'.2, hp₂'.2, two_nsmul]
            _ = (p₁.1 - p₁.2) + (p₁.2 - p₁.1) := by rw [← h14, ← h23]
            _ = 0 := by abel
        have h2a : 2 • p₁.2 = p₁.1 + p₂.2 := by
          calc 2 • p₁.2 = p₁.1 - (p₁.1 - p₁.2) + p₁.2 := by module
            _ = p₁.1 - (p₂.1 - p₂.2) + p₁.2 := by rw [heq12]
            _ = p₁.1 + p₂.2 := by rw [← h23]; abel
        rw [Finset.mem_biUnion]
        refine ⟨p₁.2, Finset.mem_filter.mpr ⟨ha₂, p₁.1, ha₁, p₂.2, ha₄, hne14, h2a⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨p₂.2, Finset.mem_filter.mpr ⟨ha₄, p₁.1, ha₁, Ne.symm hne14,
          by rw [h2a, add_comm]⟩, ?_⟩
        calc p₁.2 - p₂.2 = p₂.1 - p₂.2 := by rw [h23]
          _ = p₁.1 - p₁.2 := heq12.symm
          _ = g := hp₁'.2
    have hfiber_le : ∀ a ∈ W,
        ((A.filter fun b ↦ ∃ c ∈ A, b ≠ c ∧ 2 • a = b + c).image fun b ↦ a - b).card ≤ 2 := by
      intro a haW
      rcases (Finset.mem_filter.mp haW).2 with ⟨b₀, hb₀A, c₀, hc₀A, hbc₀, h2a₀⟩
      have hsub2 : (A.filter fun b ↦ ∃ c ∈ A, b ≠ c ∧ 2 • a = b + c) ⊆ {b₀, c₀} := by
        intro b hb
        rcases (Finset.mem_filter.mp hb) with ⟨hbA, c, hcA, hbc, h2a⟩
        have hu := (hA (2 • a)).unique
          (y₁ := ⟨{b, c}, Finset.insert_subset hbA (Finset.singleton_subset_iff.mpr hcA),
            by rw [Finset.card_pair hbc]⟩)
          (y₂ := ⟨{b₀, c₀}, Finset.insert_subset hb₀A (Finset.singleton_subset_iff.mpr hc₀A),
            by rw [Finset.card_pair hbc₀]⟩)
          (by dsimp only; rw [Finset.sum_pair hbc, h2a])
          (by dsimp only; rw [Finset.sum_pair hbc₀, h2a₀])
        have hset : ({b, c} : Finset G) = {b₀, c₀} := congrArg Subtype.val hu
        exact hset ▸ Finset.mem_insert_self b {c}
      exact Finset.card_image_le.trans
        ((Finset.card_le_card hsub2).trans (Finset.card_insert_le b₀ {c₀}))
    have hT_sub : T ⊆ D₂ := by
      intro g hgT
      have hgT' := Finset.mem_filter.mp hgT
      have hg0 : g ≠ 0 := (Finset.mem_erase.mp hgT'.1).1
      have hgD : g ∈ D := Finset.mem_of_mem_erase hgT'.1
      rcases Finset.mem_sub.mp hgD with ⟨a, haA, b, hbA, rfl⟩
      have hab_ne : a ≠ b := sub_ne_zero.mp hg0
      have hba_eq : b - a = a - b := by
        have h2 : 2 • (a - b) = 0 := hgT'.2
        calc b - a = (a - b) - 2 • (a - b) := by module
          _ = a - b := by rw [h2, sub_zero]
      have hge2 : 2 ≤ repCount A (a - b) := by
        have hsubP : ({(a, b), (b, a)} : Finset (G × G)) ⊆
            (A ×ˢ A).filter fun p : G × G ↦ p.1 - p.2 = a - b := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hbA⟩, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbA, haA⟩, hba_eq⟩
        have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hab_ne (Prod.mk.inj h).1
        have hc := Finset.card_le_card hsubP
        rwa [Finset.card_pair hpair_ne] at hc
      have hle2 := repCount_le_two_of_ne_zero hA hg0
      exact Finset.mem_filter.mpr ⟨hgT'.1, by omega⟩
    have hdiff_c : D₂.card = T.card + (D₂ \ T).card :=
      (Finset.card_sdiff_add_card_eq_card hT_sub).symm.trans (add_comm _ _)
    have hbi := Finset.card_biUnion_le.trans
      (Finset.sum_le_sum hfiber_le)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hbi
    have hle_diff := (Finset.card_le_card hdiff_sub).trans hbi
    omega
  have hunion : (D ∪ A).card + (D ∩ A).card = D.card + m :=
    Finset.card_union_add_card_inter D A
  change m ^ 2 + 2 ≤ (D ∪ A).card + 2 * m + Nat.card (twoTorsionSubgroup G)
  omega

/-- Classification of nontrivial finite abelian groups that are **not** elementary abelian
$2$-groups and possess a perfect restricted $2$-basis (Section 3, lines 194–238):
$G$ has a perfect restricted $2$-basis if and only if $G \cong \mathbb{Z}_4$, $\mathbb{Z}_7$, or
$(\mathbb{Z}_2 \times \mathbb{Z}_2) \times \mathbb{Z}_4$. -/
theorem not_isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff
    {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G] (hnot2 : ¬ IsElemAbelian2Group G) :
    (∃ A : Finset G, IsPerfectRestrictedAddBasis A 2) ↔
      Nonempty (G ≃+ ZMod 4) ∨
      Nonempty (G ≃+ ZMod 7) ∨
      Nonempty (G ≃+ (ZMod 2 × ZMod 2) × ZMod 4) := by
  classical
  let _ := Fintype.ofFinite G
  have hG_gt1 : 1 < Fintype.card G := Fintype.one_lt_card
  constructor
  · rintro ⟨A, hA⟩
    have hcardG := hA.card_group_eq
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hcardG
    simp only [Nat.choose_zero_right, Nat.choose_one_right] at hcardG
    have h2G : 2 * Fintype.card G = A.card ^ 2 + A.card + 2 := by
      have hch : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
        rw [Nat.choose_two_right]
        rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]; have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
          rw [this, Nat.mul_div_cancel_left _ (by decide)]
        · rw [hk]; have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
          have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by rw [hsub1]; ring
          rw [this, Nat.mul_div_cancel_left _ (by decide)]
      have hA1 : 1 ≤ A.card := by
        by_contra h0
        have : A.card = 0 := by omega
        simp [this] at hcardG
        omega
      zify [hA1] at hch hcardG ⊢
      linarith
    have hunion := card_union_sub_self_ge hA
    rw [Nat.card_eq_fintype_card] at hunion
    have hunion_le : ((A - A) ∪ A).card ≤ Fintype.card G := Finset.card_le_univ _
    have hL2 := two_mul_card_twoTorsionSubgroup_le hnot2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hL2
    have hm10 : A.card ≤ 10 := by
      by_contra hgt10
      have hm11 : 11 ≤ A.card := by omega
      have hsq11 : 11 * A.card ≤ A.card ^ 2 := by nlinarith
      nlinarith
    have hm5 : A.card ≤ 5 := by
      by_contra hgt5
      have hm6 : 6 ≤ A.card := by omega
      have hL7 := seven_mul_card_twoTorsionSubgroup_le hnot2 hm6 hm10
        (by rw [Nat.card_eq_fintype_card]; exact h2G)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hL7
      have hsq6 : 6 * A.card ≤ A.card ^ 2 := by nlinarith
      nlinarith
    interval_cases hm : A.card
    · simp at h2G; omega
    · have hG2 : Nat.card G = 2 := by rw [Nat.card_eq_fintype_card]; omega
      exact absurd (isElemAbelian2Group_of_card_eq_two hG2) hnot2
    · have hG4 : Nat.card G = 4 := by rw [Nat.card_eq_fintype_card]; omega
      rcases addEquiv_zmod_four_or_elemAbelian2_of_card_eq_four hG4 with h4 | h2
      · exact Or.inl h4
      · exact absurd h2 hnot2
    · have hG7 : Nat.card G = 7 := by rw [Nat.card_eq_fintype_card]; omega
      exact Or.inr (Or.inl (addEquiv_zmod_of_card_prime (by decide : Nat.Prime 7) hG7))
    · have hG11 : Nat.card G = 11 := by rw [Nat.card_eq_fintype_card]; omega
      obtain ⟨iso⟩ := addEquiv_zmod_of_card_prime (by decide : Nat.Prime 11) hG11
      exact absurd ((exists_isPerfectRestrictedAddBasis_congr iso 2).mp ⟨A, hA⟩)
        not_exists_isPerfectRestrictedAddBasis_zmod_eleven
    · have hG16 : Nat.card G = 16 := by rw [Nat.card_eq_fintype_card]; omega
      rcases classification_card_sixteen hG16 with h2 | h16 | h28 | h44 | hok
      · exact absurd h2 hnot2
      · obtain ⟨iso⟩ := h16
        exact absurd ((exists_isPerfectRestrictedAddBasis_congr iso 2).mp ⟨A, hA⟩)
          not_exists_isPerfectRestrictedAddBasis_zmod_sixteen
      · obtain ⟨iso⟩ := h28
        exact absurd ((exists_isPerfectRestrictedAddBasis_congr iso 2).mp ⟨A, hA⟩)
          not_exists_isPerfectRestrictedAddBasis_zmod_two_prod_zmod_eight
      · obtain ⟨iso⟩ := h44
        exact absurd ((exists_isPerfectRestrictedAddBasis_congr iso 2).mp ⟨A, hA⟩)
          not_exists_isPerfectRestrictedAddBasis_zmod_four_sq
      · exact Or.inr (Or.inr hok)
  · intro h
    rcases h with h4 | h7 | h16
    · obtain ⟨e⟩ := h4
      exact (exists_isPerfectRestrictedAddBasis_congr e 2).mpr
        ⟨{1, 2}, isPerfectRestrictedAddBasis_zmod_four⟩
    · obtain ⟨e⟩ := h7
      exact (exists_isPerfectRestrictedAddBasis_congr e 2).mpr
        ⟨{1, 2, 4}, isPerfectRestrictedAddBasis_zmod_seven⟩
    · obtain ⟨e⟩ := h16
      exact (exists_isPerfectRestrictedAddBasis_congr e 2).mpr
        ⟨{((0, 0), 2), ((0, 0), 3), ((0, 1), 1), ((1, 0), 1), ((1, 1), 1)},
          isPerfectRestrictedAddBasis_zmod_two_sq_prod_zmod_four⟩

/-- **Theorem 3 (`\label{CoHo-3}`, Section 1, lines 124–127)**:
a nontrivial finite abelian group $G$ has a perfect restricted $2$-basis if and only if $G$ is
isomorphic to one of $\mathbb{Z}_2$, $\mathbb{Z}_4$, $\mathbb{Z}_7$, $\mathbb{Z}_2^2$,
$\mathbb{Z}_2^4$, or $\mathbb{Z}_2^2 \times \mathbb{Z}_4$. -/
theorem exists_isPerfectRestrictedAddBasis_two_iff {G : Type*} [AddCommGroup G] [Finite G]
    [Nontrivial G] :
    (∃ A : Finset G, IsPerfectRestrictedAddBasis A 2) ↔
      Nonempty (G ≃+ ZMod 2) ∨
      Nonempty (G ≃+ ZMod 4) ∨
      Nonempty (G ≃+ ZMod 7) ∨
      Nonempty (G ≃+ (ZMod 2 × ZMod 2)) ∨
      Nonempty (G ≃+ (Fin 4 → ZMod 2)) ∨
      Nonempty (G ≃+ (ZMod 2 × ZMod 2) × ZMod 4) := by
  by_cases h2 : IsElemAbelian2Group G
  · rw [isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff h2]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · intro h
      rcases h with h | h4 | h7 | h | h | h16
      · exact Or.inl h
      · obtain ⟨e⟩ := h4
        exfalso
        have h4' : IsElemAbelian2Group (ZMod 4) := (isElemAbelian2Group_congr e).mp h2
        have : (2 : ℕ) • (1 : ZMod 4) = 0 := h4' 1
        revert this; decide
      · obtain ⟨e⟩ := h7
        exfalso
        have h7' : IsElemAbelian2Group (ZMod 7) := (isElemAbelian2Group_congr e).mp h2
        have : (2 : ℕ) • (1 : ZMod 7) = 0 := h7' 1
        revert this; decide
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · obtain ⟨e⟩ := h16
        exfalso
        have h16' : IsElemAbelian2Group ((ZMod 2 × ZMod 2) × ZMod 4) :=
          (isElemAbelian2Group_congr e).mp h2
        have : (2 : ℕ) • (((0 : ZMod 2), (0 : ZMod 2)), (1 : ZMod 4)) = 0 := h16' _
        revert this; decide
  · rw [not_isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff h2]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · intro h
      rcases h with hz2 | h | h | h22 | h24 | h
      · obtain ⟨e⟩ := hz2
        exact absurd ((isElemAbelian2Group_congr e).mpr fun x ↦ by fin_cases x <;> decide) h2
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain ⟨e⟩ := h22
        exact absurd ((isElemAbelian2Group_congr e).mpr fun ⟨a, b⟩ ↦ by
          fin_cases a <;> fin_cases b <;> decide) h2
      · obtain ⟨e⟩ := h24
        exact absurd ((isElemAbelian2Group_congr e).mpr fun v ↦ by
          ext i; simp only [Pi.smul_apply, Pi.zero_apply]; decide +revert) h2
      · exact Or.inr (Or.inr h)

end NonElemAbelian2

end Papers.arxiv_2211_13675
