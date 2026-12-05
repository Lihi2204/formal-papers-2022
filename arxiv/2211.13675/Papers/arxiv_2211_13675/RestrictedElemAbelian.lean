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
public import Mathlib.Data.ZMod.Basic

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import PaperLib.NumberTheory.Diophantine.RamanujanNagell

/-!
# Perfect Restricted 2-Bases in Elementary Abelian 2-Groups

This module formalizes the elementary abelian $2$-group branch of Theorem 3 in Sections 1 and 3 of
B. Bajnok, C. Berson, and H. A. Just, *On Perfect Bases in Finite Abelian Groups*,
`arXiv:2211.13675`:

1. **Ramanujan–Nagell rank constraint**: if an elementary abelian $2$-group $G \cong \mathbb{Z}_2^r$
   ($r \ge 1$) has a perfect restricted $2$-basis of size $m$, then
   $2^r - 1 = \binom{m}{1} + \binom{m}{2} = \binom{m+1}{2}$, which by the Ramanujan–Nagell
   theorem (`Nat.mersenne_eq_choose_two_iff`) forces
   $(r, m) \in \{(1, 1), (2, 2), (4, 5), (12, 90)\}$.
2. **Explicit constructions for $r \in \{1, 2, 4\}$**:
   - $\{1\} \subset \mathbb{Z}_2$,
   - $\{(0, 1), (1, 0)\} \subset \mathbb{Z}_2^2$,
   - $\{e_1, e_2, e_3, e_4, e_1 + e_2 + e_3 + e_4\} \subset \mathbb{Z}_2^4$
   are verified to be perfect restricted $2$-bases.
3. **Impossibility for $\mathbb{Z}_2^{12}$**: any $90$-element subset $A \subset \mathbb{Z}_2^{12}$
   with $k$ elements having first coordinate $1$ generates $k + k(90 - k)$ elements with first
   coordinate $1$ in $0\hat{\;}A \cup 1\hat{\;}A \cup 2\hat{\;}A$, which can never equal
   $2^{11} = 2048$.

## Main declarations

- `Papers.arxiv_2211_13675.IsElemAbelian2Group`: predicate `∀ g : G, 2 • g = 0`.
- `Papers.arxiv_2211_13675.isPerfectRestrictedAddBasis_zmod_two`,
  `Papers.arxiv_2211_13675.isPerfectRestrictedAddBasis_zmod_two_prod`,
  `Papers.arxiv_2211_13675.isPerfectRestrictedAddBasis_fin_four_zmod_two`: explicit witnesses
  for $\mathbb{Z}_2$, $\mathbb{Z}_2^2$, and $\mathbb{Z}_2^4$.
- `Papers.arxiv_2211_13675.not_exists_isPerfectRestrictedAddBasis_fin_twelve_zmod_two`:
  non-existence in $\mathbb{Z}_2^{12}$.
- `Papers.arxiv_2211_13675.isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff`:
  complete classification for nontrivial finite elementary abelian $2$-groups.

## Source correspondence

- `main.tex`:
  - Section 1, lines 121–123: Ramanujan–Nagell reduction $2^{r+3} - 7 = (2m + 1)^2$.
  - Section 3, lines 183–193: witnesses in $\mathbb{Z}_2, \mathbb{Z}_2^2, \mathbb{Z}_2^4$ and parity
    impossibility in $\mathbb{Z}_2^{12}$.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2211_13675

section ElemAbelian2

/-- A finite additive abelian group $G$ is an *elementary abelian $2$-group* if $2g = 0$ for
every $g \in G$. -/
def IsElemAbelian2Group (G : Type*) [AddCommMonoid G] : Prop :=
  ∀ g : G, 2 • g = 0

/-- Definitional unfolding of `IsElemAbelian2Group`. -/
theorem isElemAbelian2Group_def (G : Type*) [AddCommMonoid G] :
    IsElemAbelian2Group G = (∀ g : G, 2 • g = 0) :=
  rfl

/-- Logical characterization of `IsElemAbelian2Group`. -/
@[simp]
theorem isElemAbelian2Group_iff {G : Type*} [AddCommMonoid G] :
    IsElemAbelian2Group G ↔ ∀ g : G, 2 • g = 0 :=
  Iff.rfl

/-- `IsElemAbelian2Group` is invariant under additive equivalence. -/
theorem isElemAbelian2Group_congr {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) : IsElemAbelian2Group G ↔ IsElemAbelian2Group H := by
  refine ⟨fun hG y ↦ ?_, fun hH x ↦ ?_⟩
  · have h := congrArg e (hG (e.symm y))
    simpa [map_nsmul] using h
  · have h := congrArg e.symm (hH (e x))
    simpa [map_nsmul] using h

/-- Structure theorem for finite elementary abelian $2$-groups: every finite elementary abelian
$2$-group $G$ is additively isomorphic to $\mathbb{Z}_2^r$ for some $r \in \mathbb{N}$. -/
theorem exists_addEquiv_fin_zmod_two_of_isElemAbelian2Group {G : Type*} [AddCommGroup G] [Finite G]
    (h2 : IsElemAbelian2Group G) :
    ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ZMod 2)) := by
  classical
  obtain ⟨ι, p, e, _, hp, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
  let _ := Fintype.ofFinite ι
  have hpe : ∀ i : ι, p i ^ e i = 2 := by
    intro i
    have h2pi : ∀ x : ∀ j, ZMod (p j ^ e j), 2 • x = 0 :=
      (isElemAbelian2Group_congr iso).mp h2
    have hcoord := congrFun (h2pi (Pi.single i 1)) i
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one] at hcoord
    have : NeZero (p i ^ e i) := ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
    have hdvd : p i ^ e i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p i ^ e i)).mp hcoord
    have hge : 2 ≤ p i ^ e i := by
      calc 2 ≤ p i := (hp i).two_le
        _ = p i ^ 1 := (pow_one _).symm
        _ ≤ p i ^ e i := Nat.pow_le_pow_right (hp i).pos (he i)
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge
  refine ⟨Fintype.card ι, ⟨iso.trans ?_⟩⟩
  let e1 : (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ _ : ι, ZMod 2) :=
    AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hpe i)).toAddEquiv
  let e2 : (∀ _ : ι, ZMod 2) ≃+ (Fin (Fintype.card ι) → ZMod 2) :=
    (RingEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ZMod 2) (Fintype.equivFin ι)).toAddEquiv
  exact e1.trans e2

private def finTwoProdAddEquiv : (Fin 2 → ZMod 2) ≃+ ZMod 2 × ZMod 2 where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl
  map_add' _ _ := rfl

/-- Explicit perfect restricted $2$-basis $\{1\}$ in $\mathbb{Z}_2$. -/
theorem isPerfectRestrictedAddBasis_zmod_two :
    IsPerfectRestrictedAddBasis ({(1 : ZMod 2)} : Finset (ZMod 2)) 2 := by
  decide

/-- Explicit perfect restricted $2$-basis $\{(0, 1), (1, 0)\}$ in $\mathbb{Z}_2^2$. -/
theorem isPerfectRestrictedAddBasis_zmod_two_prod :
    IsPerfectRestrictedAddBasis
      ({((0 : ZMod 2), (1 : ZMod 2)), ((1 : ZMod 2), (0 : ZMod 2))} :
        Finset (ZMod 2 × ZMod 2)) 2 := by
  decide

/-- Explicit perfect restricted $2$-basis
$\{(0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0), (1,1,1,1)\}$ in $\mathbb{Z}_2^4$. -/
theorem isPerfectRestrictedAddBasis_fin_four_zmod_two :
    IsPerfectRestrictedAddBasis
      ({Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, fun _ ↦ 1} :
        Finset (Fin 4 → ZMod 2)) 2 := by
  decide

private lemma zmod_two_eq_zero_of_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

/-- **Parity impossibility in $\mathbb{Z}_2^{12}$ (Section 3, lines 192–193)**:
$\mathbb{Z}_2^{12}$ has no perfect restricted $2$-basis. -/
theorem not_exists_isPerfectRestrictedAddBasis_fin_twelve_zmod_two :
    ¬ ∃ A : Finset (Fin 12 → ZMod 2), IsPerfectRestrictedAddBasis A 2 := by
  rintro ⟨A, hA⟩
  have hcardG := hA.card_group_eq
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hcardG
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at hcardG
  have hchoose2 : (A.card + 1).choose 2 = A.card + A.card.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have hmers : 2 ^ 12 - 1 = (A.card + 1).choose 2 := by omega
  have hAcard : A.card = 90 := by
    rcases Nat.mersenne_eq_choose_two_iff.mp hmers with
      ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h4, _⟩ | ⟨_, h91⟩
    · omega
    · omega
    · omega
    · omega
    · omega
  let A₁ : Finset (Fin 12 → ZMod 2) := A.filter fun v ↦ v 0 = 1
  let A₀ : Finset (Fin 12 → ZMod 2) := A.filter fun v ↦ v 0 ≠ 1
  have hA_split : A₁.card + A₀.card = 90 := by
    rw [Finset.card_filter_add_card_filter_not, hAcard]
  have hA₀_zero : ∀ v ∈ A₀, v 0 = 0 := fun v hv ↦
    zmod_two_eq_zero_of_ne_one (Finset.mem_filter.mp hv).2
  let H₁ : Finset (Fin 12 → ZMod 2) := Finset.univ.filter fun v ↦ v 0 = 1
  have hH₁_card : H₁.card = 2048 := by
    have heqv : H₁ ≃ (Fin 11 → ZMod 2) :=
      { toFun := fun v i ↦ v.1 i.succ
        invFun := fun w ↦ ⟨Fin.cons 1 w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
          ext i
          refine Fin.cases ?_ (fun j ↦ rfl) i
          exact ((Finset.mem_filter.mp hv).2).symm
        right_inv := fun w ↦ by
          ext i
          simp }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  let P₁ : Finset (Finset (Fin 12 → ZMod 2)) :=
    A.powerset.filter fun S ↦ S.card ≤ 2 ∧ (∑ x ∈ S, x) 0 = 1
  have hP₁_card : P₁.card = 2048 := by
    have heqv : P₁ ≃ H₁ :=
      { toFun := fun S ↦
          ⟨∑ x ∈ S.1, x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp S.2).2.2⟩⟩
        invFun := fun v ↦
          let S := (hA v.1).choose
          have hS := (hA v.1).choose_spec.1
          ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr S.2.1, S.2.2,
            by rw [hS]; exact (Finset.mem_filter.mp v.2).2⟩⟩
        left_inv := fun ⟨S, hS⟩ ↦ Subtype.ext <| by
          dsimp only
          have hS' := Finset.mem_filter.mp hS
          let p : { S : Finset (Fin 12 → ZMod 2) // S ⊆ A ∧ S.card ≤ 2 } :=
            ⟨S, Finset.mem_powerset.mp hS'.1, hS'.2.1⟩
          have hp := (hA (∑ x ∈ S, x)).choose_spec.1
          have hun : (hA (∑ x ∈ S, x)).choose = p :=
            (hA (∑ x ∈ S, x)).unique (y₁ := (hA (∑ x ∈ S, x)).choose) (y₂ := p) hp rfl
          exact congrArg Subtype.val hun
        right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (hA v).choose_spec.1 }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe, hH₁_card]
  let C₁ : Finset (Finset (Fin 12 → ZMod 2)) := A₁.image singleton
  let C₂ : Finset (Finset (Fin 12 → ZMod 2)) :=
    (A₁ ×ˢ A₀).image fun p ↦ {p.1, p.2}
  have hP₁_eq : P₁ = C₁ ∪ C₂ := by
    ext S
    simp only [P₁, C₁, C₂, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, A₁, A₀]
    constructor
    · rintro ⟨hSA, hSc, hsum0⟩
      rcases Nat.le_succ_iff.mp hSc with hle1 | hc2
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0] at hsum0
          simp at hsum0
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
          simp only [Finset.sum_singleton] at hsum0
          left
          exact ⟨a, ⟨Finset.singleton_subset_iff.mp hSA, hsum0⟩, rfl⟩
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
        have hsum_ab : a 0 + b 0 = 1 := by
          simpa [Finset.sum_pair hab] using hsum0
        have haA : a ∈ A := hSA (Finset.mem_insert_self a {b})
        have hbA : b ∈ A := hSA (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        right
        by_cases ha1 : a 0 = 1
        · have hb0 : b 0 = 0 := by
            rw [ha1] at hsum_ab
            exact zmod_two_eq_zero_of_ne_one fun hb1 ↦ by
              rw [hb1] at hsum_ab
              revert hsum_ab
              decide
          refine ⟨(a, b), ⟨⟨haA, ha1⟩, ⟨hbA, ?_⟩⟩, rfl⟩
          dsimp only
          rw [hb0]
          decide
        · have ha0 : a 0 = 0 := zmod_two_eq_zero_of_ne_one ha1
          have hb1 : b 0 = 1 := by
            rw [ha0, zero_add] at hsum_ab
            exact hsum_ab
          exact ⟨(b, a), ⟨⟨hbA, hb1⟩, ⟨haA, ha1⟩⟩, Finset.pair_comm b a⟩
    · rintro (⟨a, ⟨haA, ha0⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨⟨haA, ha0⟩, ⟨hbA, hb0⟩⟩, rfl⟩)
      · exact ⟨Finset.singleton_subset_iff.mpr haA, by simp, by simp [ha0]⟩
      · dsimp only at haA ha0 hbA hb0 ⊢
        have hab : a ≠ b := fun h ↦ hb0 (h ▸ ha0)
        refine ⟨Finset.insert_subset haA (Finset.singleton_subset_iff.mpr hbA),
          by rw [Finset.card_pair hab], ?_⟩
        rw [Finset.sum_pair hab, Pi.add_apply, ha0, zmod_two_eq_zero_of_ne_one hb0]
        decide
  have hC₁_card : C₁.card = A₁.card :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  have hC₂_card : C₂.card = A₁.card * A₀.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    dsimp only at heq
    have ha₁ : a₁ 0 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hb₁ : b₁ 0 ≠ 1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
    have ha₂ : a₂ 0 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    have hb₂ : b₂ 0 ≠ 1 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
    have ha₂_mem : a₂ ∈ ({a₁, b₁} : Finset (Fin 12 → ZMod 2)) :=
      heq ▸ Finset.mem_insert_self a₂ {b₂}
    have hb₂_mem : b₂ ∈ ({a₁, b₁} : Finset (Fin 12 → ZMod 2)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    rcases Finset.mem_insert.mp ha₂_mem with rfl | ha₂b₁
    · rcases Finset.mem_insert.mp hb₂_mem with rfl | hb₂b₁
      · exact absurd ha₂ hb₂
      · rw [Finset.mem_singleton.mp hb₂b₁]
    · exact absurd (Finset.mem_singleton.mp ha₂b₁ ▸ ha₂) hb₁
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨⟨x, y⟩, hxy, heq⟩
    have hx : x 0 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
    have hy : y 0 ≠ 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
    have hxy_ne : x ≠ y := fun h ↦ hy (h ▸ hx)
    have hcards := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_pair hxy_ne] at hcards
    omega
  rw [hP₁_eq, Finset.card_union_of_disjoint hdisj, hC₁_card, hC₂_card] at hP₁_card
  have hquad : A₁.card * (91 - A₁.card) = 2048 := by
    have hA₀_eq : A₀.card = 90 - A₁.card := by omega
    rw [hA₀_eq] at hP₁_card
    have hle90 : A₁.card ≤ 90 := by omega
    have hlin : A₁.card + A₁.card * (90 - A₁.card) = A₁.card * (91 - A₁.card) := by
      rcases Nat.exists_eq_add_of_le hle90 with ⟨d, hd⟩
      have hd1 : 90 - A₁.card = d := by omega
      have hd2 : 91 - A₁.card = d + 1 := by omega
      rw [hd1, hd2]
      ring
    omega
  have hle90 : A₁.card ≤ 90 := by omega
  interval_cases hA₁ : A₁.card <;> simp_all

/-- **Classification of elementary abelian $2$-groups with a perfect restricted $2$-basis**:
a nontrivial finite elementary abelian $2$-group $G$ has a perfect restricted $2$-basis if and
only if $G \cong \mathbb{Z}_2$, $G \cong \mathbb{Z}_2^2$, or $G \cong \mathbb{Z}_2^4$. -/
theorem isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff
    {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G] (h2 : IsElemAbelian2Group G) :
    (∃ A : Finset G, IsPerfectRestrictedAddBasis A 2) ↔
      Nonempty (G ≃+ ZMod 2) ∨ Nonempty (G ≃+ (ZMod 2 × ZMod 2)) ∨
        Nonempty (G ≃+ (Fin 4 → ZMod 2)) := by
  let _ := Fintype.ofFinite G
  obtain ⟨r, ⟨iso⟩⟩ := exists_addEquiv_fin_zmod_two_of_isElemAbelian2Group h2
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have hcard := Fintype.card_congr iso.toEquiv
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_zero] at hcard
    have h1 : 1 < Fintype.card G := Fintype.one_lt_card
    omega
  constructor
  · rintro ⟨A, hA⟩
    have hcardG := hA.card_group_eq
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hcardG
    simp only [Nat.choose_zero_right, Nat.choose_one_right] at hcardG
    have hchoose2 : (A.card + 1).choose 2 = A.card + A.card.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have hmers : 2 ^ r - 1 = (A.card + 1).choose 2 := by omega
    rcases Nat.mersenne_eq_choose_two_iff.mp hmers with
      ⟨hr0, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · omega
    · left
      exact ⟨iso.trans (AddEquiv.funUnique (Fin 1) (ZMod 2))⟩
    · right; left
      exact ⟨iso.trans finTwoProdAddEquiv⟩
    · right; right
      exact ⟨iso⟩
    · exfalso
      exact not_exists_isPerfectRestrictedAddBasis_fin_twelve_zmod_two
        ((exists_isPerfectRestrictedAddBasis_congr iso 2).mp ⟨A, hA⟩)
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact (exists_isPerfectRestrictedAddBasis_congr e 2).mpr
        ⟨{1}, isPerfectRestrictedAddBasis_zmod_two⟩
    · exact (exists_isPerfectRestrictedAddBasis_congr e 2).mpr
        ⟨{(0, 1), (1, 0)}, isPerfectRestrictedAddBasis_zmod_two_prod⟩
    · exact (exists_isPerfectRestrictedAddBasis_congr e 2).mpr
        ⟨{Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, fun _ ↦ 1},
          isPerfectRestrictedAddBasis_fin_four_zmod_two⟩

end ElemAbelian2

end Papers.arxiv_2211_13675
