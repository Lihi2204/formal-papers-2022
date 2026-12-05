module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import PaperLib.Combinatorics.BlockDesign.GroupRegularDesign

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Definitions and Elementary Structural Facts (`arXiv:2202.04588v1`, Sections 1–2)

Formalizes the foundational design-theoretic and finite abelian group predicates of Marco Buratti
and Anamari Nakić, *"Super-regular Steiner 2-designs"* (`arXiv:2202.04588v1`), together with all
Section 2 elementary necessary conditions under standard Lean axioms.

## Main declarations

- **Arithmetic & finite abelian groups**: `radical`, `IsSinglyEven`, `twoTorsionSubgroup`,
  `IsBinaryGroup`, `IsZeroSumGroup`, `exists_zeroSumGroup_of_not_isSinglyEven`.
- **Additivity & super-regularity predicates**: `IsSteinerTwoDesign`, `IsGroupAdditiveUnder`,
  `IsStronglyAdditiveOn`, `IsStrictlyAdditiveUnder`, `IsAlmostStrictlyAdditive`,
  `ExistsSuperRegularSteinerDesignUnder`, `ExistsSuperRegularSteinerDesign`,
  `ExistsStrictlyAdditiveSteinerDesign`, `isSuperRegular_affineLines`.
- **Section 2 results**:
  - `fact1_subgroup_units_zeroSum`: every nontrivial subgroup of `Fˣ` is
    zero-sum in a finite field `F`.
  - `fact2_not_isZeroSumGroup_iff_isBinaryGroup`: a finite abelian group fails
    to be zero-sum iff it is binary (`|I(G)| = 2`).
  - `prop_trivial_strictly_additive_iff`: the trivial `2-(k, k, 1)` design
    is strictly additive iff `k % 4 ≠ 2`.
  - `prop_strictly_additive_zeroSum_and_radical_dvd`: any strictly `G`-additive
    `2-(v, k, 1)` design forces `G` zero-sum and `radical v ∣ k`.
  - `cor_not_strictly_additive_singly_even`: no strictly additive
    `2-(v, k, 1)` design exists when `v % 4 = 2`.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v1`):
  - Section 1 (`L77-L206`): design definitions, additivity, strict/almost-strict/strong additivity,
    super-regularity, and `AG(n, q)` super-regularity.
  - Section 2 (`L274-L363`): , , , ,
    .

## Formalization Notes

None for Sections 1–2.
-/

public section

namespace Papers.arxiv_2202_04588

section ArithmeticAndGroupHelpers

/-- The radical `rad(n)` of a natural number `n`, defined as the product of its distinct prime
factors (`n.primeFactors.prod id`). -/
def radical (n : ℕ) : ℕ :=
  n.primeFactors.prod id

/-- Definitional unfolding of `radical`. -/
lemma radical_def (n : ℕ) : radical n = n.primeFactors.prod id := by
  rfl

/-- `radical 0 = 1`. -/
@[simp]
lemma radical_zero : radical 0 = 1 := by
  simp [radical_def]

/-- `radical 1 = 1`. -/
@[simp]
lemma radical_one : radical 1 = 1 := by
  simp [radical_def]

/-- `radical n` is always strictly positive. -/
lemma radical_pos (n : ℕ) : 0 < radical n := by
  rw [radical_def]
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

/-- `radical n` divides `n`. -/
lemma radical_dvd (n : ℕ) : radical n ∣ n := by
  rw [radical_def]
  exact Nat.prod_primeFactors_dvd n

/-- For a prime `p` and `0 < n`, `p ∣ radical n ↔ p ∣ n`. -/
lemma prime_dvd_radical_iff {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ∣ radical n ↔ p ∣ n := by
  rw [radical_def]
  constructor
  · intro h
    exact h.trans (Nat.prod_primeFactors_dvd n)
  · intro h
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, h, hn.ne'⟩)

private lemma finset_prod_dvd_of_forall_prime_dvd {n : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) : S.prod id ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have hp_info := hS p (Finset.mem_insert_self p S)
    have hS_info : ∀ q ∈ S, q.Prime ∧ q ∣ n := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hdvd_S : S.prod id ∣ n := ih hS_info
    have hcop : Nat.Coprime p (S.prod id) := by
      refine hp_info.1.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have hd_ex : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → p ∣ T.prod id → ∃ q ∈ T, p = q := by
        intro T hT hTd
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty] at hTd
          exact False.elim (hp_info.1.not_dvd_one hTd)
        | @insert q T hq ihT =>
          rw [Finset.prod_insert hq] at hTd
          rcases hp_info.1.dvd_mul.mp hTd with hpq | hpT
          · exact ⟨q, Finset.mem_insert_self q T,
              (Nat.prime_dvd_prime_iff_eq hp_info.1 (hT q (Finset.mem_insert_self q T))).mp hpq⟩
          · obtain ⟨r, hrT, hpr⟩ := ihT (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)) hpT
            exact ⟨r, Finset.mem_insert_of_mem hrT, hpr⟩
      obtain ⟨q, hqS, rfl⟩ := hd_ex S (fun q hq ↦ (hS_info q hq).1) hd
      exact hp hqS
    exact hcop.mul_dvd_of_dvd_of_dvd hp_info.2 hdvd_S

/-- For `0 < m`, `radical m ∣ n` iff every prime divisor of `m` divides `n`. -/
lemma radical_dvd_nat_iff {m n : ℕ} (hm : 0 < m) :
    radical m ∣ n ↔ ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n := by
  constructor
  · intro h p hp hpm
    exact (prime_dvd_radical_iff hp hm |>.mpr hpm).trans h
  · intro h
    rw [radical_def]
    exact finset_prod_dvd_of_forall_prime_dvd m.primeFactors fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp,
        h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩

/-- `radical m = radical n` when `0 < m`, `0 < n`, and `m, n` share the same prime factors. -/
lemma radical_eq_of_forall_prime_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∣ n)) : radical m = radical n :=
  Nat.dvd_antisymm
    ((radical_dvd_nat_iff hm).mpr fun p hp hpm ↦
      (prime_dvd_radical_iff hp hn).mpr ((h p hp).mp hpm))
    ((radical_dvd_nat_iff hn).mpr fun p hp hpn ↦
      (prime_dvd_radical_iff hp hm).mpr ((h p hp).mpr hpn))

/-- `radical (p ^ e) = p` when `p` is prime and `0 < e`. -/
lemma radical_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) : radical (p ^ e) = p := by
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  have heq : radical (p ^ e) = radical p :=
    radical_eq_of_forall_prime_dvd hpe hp.pos fun q hq ↦
      ⟨fun hqpe ↦ hq.dvd_of_dvd_pow hqpe, fun hqp ↦ hqp.trans (dvd_pow_self p he.ne')⟩
  rw [heq, radical_def, hp.primeFactors]
  simp

/-- For any finite field `F`, `radical (Fintype.card F) = ringChar F`. -/
lemma radical_card_finiteField (F : Type*) [Field F] [Fintype F] :
    radical (Fintype.card F) = ringChar F := by
  obtain ⟨p, _⟩ := CharP.exists F
  have hrc : ringChar F = p := ringChar.eq F p
  obtain ⟨e, hp_prime, hcard⟩ := FiniteField.card F p
  rw [hcard, hrc]
  exact radical_prime_pow hp_prime e.pos

/-- A natural number `n` is *singly even* (`IsSinglyEven`) when `n ≡ 2 [MOD 4]`. -/
def IsSinglyEven (n : ℕ) : Prop :=
  n % 4 = 2

/-- Definitional unfolding of `IsSinglyEven`. -/
lemma isSinglyEven_def (n : ℕ) : IsSinglyEven n = (n % 4 = 2) := by
  rfl

/-- Characterization of `IsSinglyEven`. -/
@[simp, grind =]
lemma isSinglyEven_iff {n : ℕ} : IsSinglyEven n ↔ n % 4 = 2 := by
  rfl

/-- `n` is singly even iff `n = 2 * (2 * m + 1)` for some `m : ℕ`. -/
lemma isSinglyEven_iff_exists {n : ℕ} : IsSinglyEven n ↔ ∃ m : ℕ, n = 2 * (2 * m + 1) := by
  rw [isSinglyEven_iff]
  constructor
  · intro h
    refine ⟨n / 4, ?_⟩
    omega
  · rintro ⟨m, rfl⟩
    omega

/-- The subgroup `I(G) = {g ∈ G | 2 • g = 0}` of elements of order dividing `2` in `G`. -/
def twoTorsionSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {g : G | 2 • g = 0}
  zero_mem' := smul_zero 2
  add_mem' {a b} ha hb := by
    change 2 • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change 2 • (-a) = 0
    rw [smul_neg, ha, neg_zero]

/-- Definitional unfolding of `twoTorsionSubgroup`. -/
lemma twoTorsionSubgroup_def (G : Type*) [AddCommGroup G] :
    (twoTorsionSubgroup G : Set G) = {g : G | 2 • g = 0} := by
  rfl

/-- Membership in `twoTorsionSubgroup G`: `g ∈ I(G) ↔ g + g = 0`. -/
@[simp, grind =]
lemma mem_twoTorsionSubgroup_iff {G : Type*} [AddCommGroup G] {g : G} :
    g ∈ twoTorsionSubgroup G ↔ g + g = 0 := by
  rw [← SetLike.mem_coe, twoTorsionSubgroup_def, Set.mem_ofPred_eq, two_smul]

/-- An abelian group `G` is *binary* (`IsBinaryGroup`) if `Nat.card (twoTorsionSubgroup G) = 2`,
equivalently `G` has exactly one involution. -/
def IsBinaryGroup (G : Type*) [AddCommGroup G] : Prop :=
  Nat.card (twoTorsionSubgroup G) = 2

/-- Definitional unfolding of `IsBinaryGroup`. -/
lemma isBinaryGroup_def (G : Type*) [AddCommGroup G] :
    IsBinaryGroup G = (Nat.card (twoTorsionSubgroup G) = 2) := by
  rfl

/-- Characterization of `IsBinaryGroup`. -/
@[simp, grind =]
lemma isBinaryGroup_iff {G : Type*} [AddCommGroup G] :
    IsBinaryGroup G ↔ Nat.card (twoTorsionSubgroup G) = 2 := by
  rfl

private lemma natCard_twoTorsionSubgroup_eq_card_filter {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidablePred (· ∈ twoTorsionSubgroup G)] :
    Nat.card (twoTorsionSubgroup G) =
      ((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)).card := by
  let _ := Fintype.ofFinite (twoTorsionSubgroup G)
  rw [Nat.card_eq_fintype_card]
  let eqv : twoTorsionSubgroup G ≃
      ↥((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)) :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
     fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr eqv, Fintype.card_coe]

/-- `G` is binary iff it has a unique involution (nonzero element `g` with `g + g = 0`). -/
theorem isBinaryGroup_iff_existsUnique_involution (G : Type*) [AddCommGroup G] [Finite G] :
    IsBinaryGroup G ↔ ∃! g : G, g ≠ 0 ∧ g + g = 0 := by
  classical
  let _ := Fintype.ofFinite G
  rw [isBinaryGroup_iff, natCard_twoTorsionSubgroup_eq_card_filter]
  constructor
  · intro h2
    have h0 : (0 : G) ∈ (Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (twoTorsionSubgroup G).zero_mem⟩
    have herase : (((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)).erase 0).card =
        1 := by
      rw [Finset.card_erase_of_mem h0, h2]
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp herase
    have hg_mem : g ∈ ((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)).erase 0 :=
      hg ▸ Finset.mem_singleton_self g
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_twoTorsionSubgroup_iff] at hg_mem
    refine ⟨g, hg_mem, fun y ⟨hy0, hy2⟩ ↦ ?_⟩
    have hy_mem : y ∈ ((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)).erase 0 :=
      Finset.mem_erase.mpr ⟨hy0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_twoTorsionSubgroup_iff.mpr hy2⟩⟩
    rw [hg, Finset.mem_singleton] at hy_mem
    exact hy_mem
  · rintro ⟨g, ⟨hg0, hg2⟩, huniq⟩
    have hfilt : ((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)) = {0, g} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_twoTorsionSubgroup_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx2
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr (huniq x ⟨hx0, hx2⟩)
      · rintro (rfl | rfl)
        · exact add_zero 0
        · exact hg2
    rw [hfilt, Finset.card_pair hg0.symm]

/-- A finite abelian group `G` is *zero-sum* (`IsZeroSumGroup`) if the sum of all its elements
equals `0`. -/
def IsZeroSumGroup (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  (∑ g : G, g) = 0

/-- Definitional unfolding of `IsZeroSumGroup`. -/
lemma isZeroSumGroup_def (G : Type*) [AddCommGroup G] [Fintype G] :
    IsZeroSumGroup G = ((∑ g : G, g) = 0) := by
  rfl

/-- Characterization of `IsZeroSumGroup`. -/
@[simp, grind =]
lemma isZeroSumGroup_iff {G : Type*} [AddCommGroup G] [Fintype G] :
    IsZeroSumGroup G ↔ (∑ g : G, g) = 0 := by
  rfl

/-- Transport of `IsZeroSumGroup` along an additive equivalence `e : G ≃+ H`. -/
theorem addEquiv_isZeroSumGroup_iff {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) :
    IsZeroSumGroup G ↔ IsZeroSumGroup H := by
  rw [isZeroSumGroup_iff, isZeroSumGroup_iff]
  have hsum : (∑ h : H, h) = e (∑ g : G, g) := by
    rw [map_sum]
    exact (Fintype.sum_equiv e (fun x ↦ e x) (fun y ↦ y) (fun _ ↦ rfl)).symm
  rw [hsum, map_eq_zero_iff e e.injective]

/-- Transport of `IsBinaryGroup` along an additive equivalence `e : G ≃+ H`. -/
theorem addEquiv_isBinaryGroup_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : IsBinaryGroup G ↔ IsBinaryGroup H := by
  rw [isBinaryGroup_iff, isBinaryGroup_iff]
  let eqv : twoTorsionSubgroup G ≃ twoTorsionSubgroup H :=
    { toFun := fun x ↦ ⟨e x.1, by
        rw [mem_twoTorsionSubgroup_iff, ← map_add, mem_twoTorsionSubgroup_iff.mp x.2, map_zero]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rw [mem_twoTorsionSubgroup_iff, ← map_add, mem_twoTorsionSubgroup_iff.mp y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [Nat.card_congr eqv]

end ArithmeticAndGroupHelpers

section DesignPredicates

/-- A *Steiner `2`-`(v, k, 1)` design* (`IsSteinerTwoDesign`) on a finite point type `V` is a
`(v, k, 1)`-BIBD satisfying the non-degeneracy standing convention `2 ≤ k ≤ v`. -/
def IsSteinerTwoDesign {V : Type*} [Fintype V] (ℬ : Finset (Finset V)) (v k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ v ∧ ℬ.IsBIBD v k 1

/-- Definitional unfolding of `IsSteinerTwoDesign`. -/
lemma isSteinerTwoDesign_def {V : Type*} [Fintype V] (ℬ : Finset (Finset V)) (v k : ℕ) :
    IsSteinerTwoDesign ℬ v k = (2 ≤ k ∧ k ≤ v ∧ ℬ.IsBIBD v k 1) := by
  rfl

/-- Characterization of `IsSteinerTwoDesign`. -/
@[simp, grind =]
lemma isSteinerTwoDesign_iff {V : Type*} [Fintype V] {ℬ : Finset (Finset V)} {v k : ℕ} :
    IsSteinerTwoDesign ℬ v k ↔ 2 ≤ k ∧ k ≤ v ∧ ℬ.IsBIBD v k 1 := by
  rfl

/-- Lower block-size bound `2 ≤ k` of a Steiner `2`-design. -/
lemma IsSteinerTwoDesign.two_le_k {V : Type*} [Fintype V] {ℬ : Finset (Finset V)} {v k : ℕ}
    (h : IsSteinerTwoDesign ℬ v k) : 2 ≤ k :=
  h.1

/-- Block-size upper bound `k ≤ v` of a Steiner `2`-design. -/
lemma IsSteinerTwoDesign.le_v {V : Type*} [Fintype V] {ℬ : Finset (Finset V)} {v k : ℕ}
    (h : IsSteinerTwoDesign ℬ v k) : k ≤ v :=
  h.2.1

/-- Underlying `(v, k, 1)`-BIBD property of a Steiner `2`-design. -/
lemma IsSteinerTwoDesign.isBIBD {V : Type*} [Fintype V] {ℬ : Finset (Finset V)} {v k : ℕ}
    (h : IsSteinerTwoDesign ℬ v k) : ℬ.IsBIBD v k 1 :=
  h.2.2

/-- Equivalence invariance of `IsSteinerTwoDesign`. -/
theorem equiv_isSteinerTwoDesign_map_iff {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    {ℬ : Finset (Finset V)} {v k : ℕ} :
    IsSteinerTwoDesign (ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) v k ↔
      IsSteinerTwoDesign ℬ v k := by
  rw [isSteinerTwoDesign_iff, isSteinerTwoDesign_iff, Equiv.isBIBD_map_iff]

/-- A finite block family `ℬ` on `V` is *`G`-additive* (`IsGroupAdditiveUnder`) if there exists
an injection `ι : V → G` making every block zero-sum in `G`. -/
def IsGroupAdditiveUnder (G : Type*) [AddCommGroup G] {V : Type*} (ℬ : Finset (Finset V)) :
    Prop :=
  ∃ ι : V → G, Function.Injective ι ∧ ∀ B ∈ ℬ, ∑ x ∈ B, ι x = 0

/-- Definitional unfolding of `IsGroupAdditiveUnder`. -/
lemma isGroupAdditiveUnder_def (G : Type*) [AddCommGroup G] {V : Type*} (ℬ : Finset (Finset V)) :
    IsGroupAdditiveUnder G ℬ =
      (∃ ι : V → G, Function.Injective ι ∧ ∀ B ∈ ℬ, ∑ x ∈ B, ι x = 0) := by
  rfl

/-- Characterization of `IsGroupAdditiveUnder`. -/
lemma isGroupAdditiveUnder_iff (G : Type*) [AddCommGroup G] {V : Type*} {ℬ : Finset (Finset V)} :
    IsGroupAdditiveUnder G ℬ ↔
      ∃ ι : V → G, Function.Injective ι ∧ ∀ B ∈ ℬ, ∑ x ∈ B, ι x = 0 := by
  rfl

/-- Every `G`-additive block family is `Finset.IsAdditiveDesign`. -/
theorem IsGroupAdditiveUnder.isAdditiveDesign {G V : Type*} [AddCommGroup G]
    {ℬ : Finset (Finset V)} (h : IsGroupAdditiveUnder G ℬ) : ℬ.IsAdditiveDesign := by
  rcases h with ⟨ι, hinj, hsum⟩
  exact Finset.IsAdditiveDesign.of_injective ι hinj hsum

/-- A family `ℬ` of `k`-subsets of `V ⊆ G` is *strongly `G`-additive* (`IsStronglyAdditiveOn`)
if `ℬ` consists precisely of all zero-sum `k`-subsets of `V`. -/
def IsStronglyAdditiveOn {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V : Finset G) (ℬ : Finset (Finset G)) (k : ℕ) : Prop :=
  ℬ = (V.powersetCard k).filter fun B ↦ ∑ x ∈ B, x = 0

/-- Definitional unfolding of `IsStronglyAdditiveOn`. -/
lemma isStronglyAdditiveOn_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V : Finset G) (ℬ : Finset (Finset G)) (k : ℕ) :
    IsStronglyAdditiveOn V ℬ k = (ℬ = (V.powersetCard k).filter fun B ↦ ∑ x ∈ B, x = 0) := by
  rfl

/-- Characterization of `IsStronglyAdditiveOn`. -/
@[simp, grind =]
lemma isStronglyAdditiveOn_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V : Finset G} {ℬ : Finset (Finset G)} {k : ℕ} :
    IsStronglyAdditiveOn V ℬ k ↔ ℬ = (V.powersetCard k).filter fun B ↦ ∑ x ∈ B, x = 0 := by
  rfl

/-- Every strongly `G`-additive family has zero-sum blocks. -/
theorem IsStronglyAdditiveOn.isZeroSumBlocks {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V : Finset G} {ℬ : Finset (Finset G)} {k : ℕ} (h : IsStronglyAdditiveOn V ℬ k) :
    ℬ.IsZeroSumBlocks := by
  rw [Finset.isZeroSumBlocks_iff]
  intro B hB
  rw [isStronglyAdditiveOn_iff.mp h, Finset.mem_filter] at hB
  exact hB.2

/-- A block family `ℬ` on `V` is *strictly `G`-additive* (`IsStrictlyAdditiveUnder`) if there
exists a bijection `e : V ≃ G` making every block zero-sum in `G`. -/
def IsStrictlyAdditiveUnder (G : Type*) [AddCommGroup G] {V : Type*} (ℬ : Finset (Finset V)) :
    Prop :=
  ∃ e : V ≃ G, ∀ B ∈ ℬ, ∑ x ∈ B, e x = 0

/-- Definitional unfolding of `IsStrictlyAdditiveUnder`. -/
lemma isStrictlyAdditiveUnder_def (G : Type*) [AddCommGroup G] {V : Type*}
    (ℬ : Finset (Finset V)) :
    IsStrictlyAdditiveUnder G ℬ = (∃ e : V ≃ G, ∀ B ∈ ℬ, ∑ x ∈ B, e x = 0) := by
  rfl

/-- Characterization of `IsStrictlyAdditiveUnder`. -/
lemma isStrictlyAdditiveUnder_iff (G : Type*) [AddCommGroup G] {V : Type*}
    {ℬ : Finset (Finset V)} :
    IsStrictlyAdditiveUnder G ℬ ↔ ∃ e : V ≃ G, ∀ B ∈ ℬ, ∑ x ∈ B, e x = 0 := by
  rfl

/-- Every strictly `G`-additive design is `Finset.IsStrictlyAdditiveDesign`. -/
theorem IsStrictlyAdditiveUnder.isStrictlyAdditiveDesign {G V : Type*} [AddCommGroup G]
    {ℬ : Finset (Finset V)} (h : IsStrictlyAdditiveUnder G ℬ) : ℬ.IsStrictlyAdditiveDesign := by
  rcases h with ⟨e, hsum⟩
  exact Finset.IsStrictlyAdditiveDesign.of_equiv e hsum

/-- Equivalence invariance of `IsStrictlyAdditiveUnder`. -/
theorem equiv_isStrictlyAdditiveUnder_map_iff {G V W : Type*} [AddCommGroup G] (f : V ≃ W)
    {ℬ : Finset (Finset V)} :
    IsStrictlyAdditiveUnder G (ℬ.map (Finset.mapEmbedding f.toEmbedding).toEmbedding) ↔
      IsStrictlyAdditiveUnder G ℬ := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨f.trans e, fun B hB ↦ ?_⟩
    have hmem : B.map f.toEmbedding ∈ ℬ.map (Finset.mapEmbedding f.toEmbedding).toEmbedding :=
      Finset.mem_map.mpr ⟨B, hB, rfl⟩
    have hs := he _ hmem
    rwa [Finset.sum_map] at hs
  · rintro ⟨e, he⟩
    refine ⟨f.symm.trans e, fun B' hB' ↦ ?_⟩
    rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
    change ∑ x ∈ B.map f.toEmbedding, e (f.symm x) = 0
    rw [Finset.sum_map]
    simpa using he B hB

/-- A block family `ℬ` on `V` is *almost strictly `G`-additive* (`IsAlmostStrictlyAdditive`) if
there exists a bijection `e : V ≃ {g : G // g ≠ 0}` making every block zero-sum in `G`. -/
def IsAlmostStrictlyAdditive (G : Type*) [AddCommGroup G] {V : Type*}
    (ℬ : Finset (Finset V)) : Prop :=
  ∃ e : V ≃ {g : G // g ≠ 0}, ∀ B ∈ ℬ, ∑ x ∈ B, (e x : G) = 0

/-- Definitional unfolding of `IsAlmostStrictlyAdditive`. -/
lemma isAlmostStrictlyAdditive_def (G : Type*) [AddCommGroup G] {V : Type*}
    (ℬ : Finset (Finset V)) :
    IsAlmostStrictlyAdditive G ℬ =
      (∃ e : V ≃ {g : G // g ≠ 0}, ∀ B ∈ ℬ, ∑ x ∈ B, (e x : G) = 0) := by
  rfl

/-- Characterization of `IsAlmostStrictlyAdditive`. -/
lemma isAlmostStrictlyAdditive_iff (G : Type*) [AddCommGroup G] {V : Type*}
    {ℬ : Finset (Finset V)} :
    IsAlmostStrictlyAdditive G ℬ ↔
      ∃ e : V ≃ {g : G // g ≠ 0}, ∀ B ∈ ℬ, ∑ x ∈ B, (e x : G) = 0 := by
  rfl

/-- Every almost strictly `G`-additive design is `G`-additive and `Finset.IsAdditiveDesign`. -/
theorem IsAlmostStrictlyAdditive.isGroupAdditiveUnder {G V : Type*} [AddCommGroup G]
    {ℬ : Finset (Finset V)} (h : IsAlmostStrictlyAdditive G ℬ) :
    IsGroupAdditiveUnder G ℬ := by
  rcases h with ⟨e, hsum⟩
  exact ⟨fun x ↦ (e x : G), fun x y hxy ↦ e.injective (Subtype.ext hxy), hsum⟩

/-- Existence of a `G`-super-regular Steiner `2`-`(v, k, 1)` design on a fixed group `G`. -/
def ExistsSuperRegularSteinerDesignUnder (G : Type*) [AddCommGroup G] [Fintype G]
    (v k : ℕ) : Prop :=
  ∃ ℬ : Finset (Finset G), IsSteinerTwoDesign ℬ v k ∧ ℬ.IsSuperRegular G

/-- Definitional unfolding of `ExistsSuperRegularSteinerDesignUnder`. -/
lemma existsSuperRegularSteinerDesignUnder_def (G : Type*) [AddCommGroup G] [Fintype G]
    (v k : ℕ) :
    ExistsSuperRegularSteinerDesignUnder G v k =
      (∃ ℬ : Finset (Finset G), IsSteinerTwoDesign ℬ v k ∧ ℬ.IsSuperRegular G) := by
  rfl

/-- Characterization of `ExistsSuperRegularSteinerDesignUnder`. -/
lemma existsSuperRegularSteinerDesignUnder_iff (G : Type*) [AddCommGroup G] [Fintype G]
    {v k : ℕ} :
    ExistsSuperRegularSteinerDesignUnder G v k ↔
      ∃ ℬ : Finset (Finset G), IsSteinerTwoDesign ℬ v k ∧ ℬ.IsSuperRegular G := by
  rfl

/-- Existence of a super-regular `2`-`(v, k, 1)` design for some finite abelian group `G`. -/
def ExistsSuperRegularSteinerDesign (v k : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
    ExistsSuperRegularSteinerDesignUnder G v k

/-- Definitional unfolding of `ExistsSuperRegularSteinerDesign`. -/
lemma existsSuperRegularSteinerDesign_def (v k : ℕ) :
    ExistsSuperRegularSteinerDesign v k =
      (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
        ExistsSuperRegularSteinerDesignUnder G v k) := by
  rfl

/-- Characterization of `ExistsSuperRegularSteinerDesign`. -/
lemma existsSuperRegularSteinerDesign_iff {v k : ℕ} :
    ExistsSuperRegularSteinerDesign v k ↔
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
        ExistsSuperRegularSteinerDesignUnder G v k := by
  rfl

/-- Existence of a strictly additive Steiner `2`-`(v, k, 1)` design. -/
def ExistsStrictlyAdditiveSteinerDesign (v k : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (ℬ : Finset (Finset G)),
    IsSteinerTwoDesign ℬ v k ∧ ℬ.IsZeroSumBlocks

/-- Definitional unfolding of `ExistsStrictlyAdditiveSteinerDesign`. -/
lemma existsStrictlyAdditiveSteinerDesign_def (v k : ℕ) :
    ExistsStrictlyAdditiveSteinerDesign v k =
      (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (ℬ : Finset (Finset G)),
        IsSteinerTwoDesign ℬ v k ∧ ℬ.IsZeroSumBlocks) := by
  rfl

/-- Characterization of `ExistsStrictlyAdditiveSteinerDesign`. -/
lemma existsStrictlyAdditiveSteinerDesign_iff {v k : ℕ} :
    ExistsStrictlyAdditiveSteinerDesign v k ↔
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (ℬ : Finset (Finset G)),
        IsSteinerTwoDesign ℬ v k ∧ ℬ.IsZeroSumBlocks := by
  rfl

/-- Transport of `ExistsSuperRegularSteinerDesignUnder` along `e : G ≃+ H`. -/
theorem addEquiv_existsSuperRegularSteinerDesignUnder_iff {G H : Type*} [AddCommGroup G]
    [Fintype G] [AddCommGroup H] [Fintype H] (e : G ≃+ H) {v k : ℕ} :
    ExistsSuperRegularSteinerDesignUnder G v k ↔ ExistsSuperRegularSteinerDesignUnder H v k := by
  classical
  constructor
  · rintro ⟨ℬ, hst, hsup⟩
    refine ⟨ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding, ?_, ?_⟩
    · exact (equiv_isSteinerTwoDesign_map_iff e.toEquiv).mpr hst
    · exact (AddEquiv.isSuperRegular_map_iff e).mpr hsup
  · rintro ⟨ℬ, hst, hsup⟩
    refine ⟨ℬ.map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding, ?_, ?_⟩
    · exact (equiv_isSteinerTwoDesign_map_iff e.symm.toEquiv).mpr hst
    · exact (AddEquiv.isSuperRegular_map_iff e.symm).mpr hsup

private structure TransferPoint (v : ℕ) where
  idx : Fin v
  deriving DecidableEq

/-- Any universe-polymorphic `ExistsSuperRegularSteinerDesignUnder G v k` gives
`ExistsSuperRegularSteinerDesign v k` by transferring `G` onto `TransferPoint v : Type`. -/
theorem existsSuperRegularSteinerDesign_of_group {G : Type*} [AddCommGroup G] [Fintype G]
    {v k : ℕ} (h : ExistsSuperRegularSteinerDesignUnder G v k) :
    ExistsSuperRegularSteinerDesign v k := by
  rcases h with ⟨ℬ, hst, hsup⟩
  have hcard : Fintype.card G = v := hst.isBIBD.card_ground
  let eFin : TransferPoint v ≃ Fin v :=
    ⟨TransferPoint.idx, TransferPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₀ : G ≃ TransferPoint v := (Fintype.equivFinOfCardEq hcard).trans eFin.symm
  let _ : Fintype (TransferPoint v) := Fintype.ofEquiv G e₀
  let instGrp : AddCommGroup (TransferPoint v) := e₀.symm.addCommGroup
  let e : G ≃+ TransferPoint v :=
    { toEquiv := e₀
      map_add' := fun x y ↦ by
        change e₀ (x + y) = e₀ (e₀.symm (e₀ x) + e₀.symm (e₀ y))
        rw [e₀.symm_apply_apply, e₀.symm_apply_apply] }
  exact ⟨TransferPoint v, instGrp, inferInstance,
    (addEquiv_existsSuperRegularSteinerDesignUnder_iff e).mp ⟨ℬ, hst, hsup⟩⟩

/-- Every super-regular Steiner `2`-design gives a strictly additive Steiner `2`-design. -/
theorem ExistsSuperRegularSteinerDesign.existsStrictlyAdditiveSteinerDesign {v k : ℕ}
    (h : ExistsSuperRegularSteinerDesign v k) : ExistsStrictlyAdditiveSteinerDesign v k := by
  rcases h with ⟨G, _, _, ℬ, hst, hsup⟩
  exact ⟨G, inferInstance, inferInstance, ℬ, hst, hsup.isZeroSumBlocks⟩

/-- The affine point-line family `Finset.affineLines F V` of `AG(n, q)` is `V`-regular. -/
theorem isGroupRegular_affineLines (F V : Type*) [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] [DecidableEq V] :
    (Finset.affineLines F V).IsGroupRegular V := by
  rw [Finset.isGroupRegular_iff]
  intro β hβ g
  rcases Finset.mem_affineLines_iff.mp hβ with ⟨a, v, hv, rfl⟩
  have himg : (Finset.affineLineFinset F a v).image (· + g) =
      Finset.affineLineFinset F (a + g) v := by
    ext x
    simp only [Finset.mem_image, Finset.mem_affineLineFinset_iff]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, by abel⟩
    · rintro ⟨t, rfl⟩
      exact ⟨a + t • v, ⟨t, rfl⟩, by abel⟩
  rw [himg]
  exact Finset.mem_affineLines_iff.mpr ⟨a + g, v, hv, rfl⟩

/-- When `2 < Fintype.card F` (`q ≥ 3`) and `1 ≤ Module.finrank F V`, `Finset.affineLines F V` is
a `V`-super-regular `(Fintype.card V, Fintype.card F, 1)`-BIBD. -/
theorem isSuperRegular_affineLines (F V : Type*) [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] [DecidableEq V] (hF : 2 < Fintype.card F)
    (hdim : 1 ≤ Module.finrank F V) :
    IsSteinerTwoDesign (Finset.affineLines F V) (Fintype.card V) (Fintype.card F) ∧
      (Finset.affineLines F V).IsSuperRegular V := by
  have hk_le : Fintype.card F ≤ Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V)]
    exact Nat.le_self_pow (by omega) _
  exact ⟨⟨by omega, hk_le, Finset.isBIBD_affineLines hdim⟩,
    Finset.isSuperRegular_iff.mpr ⟨isGroupRegular_affineLines F V,
      Finset.isZeroSumBlocks_affineLines hF⟩⟩

/-- For any finite field `F` of cardinality `q > 2` and `n ≥ 1`, there exists a super-regular
`2-(q^n, q, 1)` design (and in particular a `(Fin n → F)`-super-regular one). -/
theorem existsSuperRegularSteinerDesign_affineLines (F : Type*) [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) {n : ℕ} (hn : 1 ≤ n) :
    ExistsSuperRegularSteinerDesignUnder (Fin n → F) (Fintype.card F ^ n) (Fintype.card F) := by
  classical
  have hsr := isSuperRegular_affineLines F (Fin n → F) hF
    (by rw [Module.finrank_pi, Fintype.card_fin]; exact hn)
  rw [Fintype.card_fun, Fintype.card_fin] at hsr
  exact (existsSuperRegularSteinerDesignUnder_iff (Fin n → F)).mpr
    ⟨Finset.affineLines F (Fin n → F), hsr⟩

end DesignPredicates

section Section2ElementaryFacts

/-- **Fact 2.1**: Every nontrivial subgroup `B ≤ Fˣ` (`B ≠ ⊥`) of the
multiplicative group of a finite field `F` is zero-sum. -/
theorem fact1_subgroup_units_zeroSum {F : Type*} [Field F] [Fintype F]
    {B : Subgroup Fˣ} (hB : B ≠ ⊥) :
    ((by classical exact ∑ x : B, ((x : Fˣ) : F)) : F) = 0 := by
  classical
  convert FiniteField.sum_subgroup_units_eq_zero hB

private lemma sum_compl_twoTorsion_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidablePred (· ∈ twoTorsionSubgroup G)] :
    (∑ g ∈ (Finset.univ : Finset G).filter (fun g ↦ g ∉ twoTorsionSubgroup G), g) = 0 := by
  exact Finset.sum_involution
    (s := (Finset.univ : Finset G).filter (fun g ↦ g ∉ twoTorsionSubgroup G))
    (f := fun g : G ↦ g)
    (fun g _ ↦ -g)
    (fun g _ ↦ add_neg_cancel g)
    (fun g hg _ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_twoTorsionSubgroup_iff] at hg
      exact hg (by
        have h : g + g = -g + g := congrArg (· + g) heq.symm
        rwa [neg_add_cancel] at h))
    (fun g hg ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact fun hneg ↦ hg ((twoTorsionSubgroup G).neg_mem_iff.mp hneg))
    (fun _ _ ↦ neg_neg _)

private lemma sum_univ_eq_sum_twoTorsion {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidablePred (· ∈ twoTorsionSubgroup G)] :
    (∑ g : G, g) = ∑ g : twoTorsionSubgroup G, (g : G) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
    (p := fun g : G ↦ g ∈ twoTorsionSubgroup G) (f := fun g : G ↦ g)
  rw [sum_compl_twoTorsion_eq_zero, add_zero] at hsplit
  rw [← hsplit, ← Finset.sum_coe_sort]
  let e : twoTorsionSubgroup G ≃
      ↥((Finset.univ : Finset G).filter (fun g : G ↦ g ∈ twoTorsionSubgroup G)) :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
     fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Fintype.sum_equiv e (fun x : twoTorsionSubgroup G ↦ (x : G)) (fun y ↦ (y : G))
    (fun _ ↦ rfl)).symm

@[instance_reducible]
private def twoTorsionModuleZModTwo (G : Type*) [AddCommGroup G] :
    Module (ZMod 2) (twoTorsionSubgroup G) where
  smul a x := a.val • x
  one_smul x := by
    change (1 : ZMod 2).val • x = x
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [h1, one_smul]
  mul_smul a b x := by
    ext
    change ((a * b).val • x.1 : G) = (a.val • (b.val • x.1) : G)
    rw [← mul_smul, ZMod.val_mul]
    have hx2 : 2 • x.1 = 0 := (two_smul ℕ x.1).symm ▸ mem_twoTorsionSubgroup_iff.mp x.2
    have h2 : ∀ k : ℕ, (2 * k) • x.1 = 0 := fun k ↦ by
      rw [mul_comm, mul_smul, hx2, smul_zero]
    conv_rhs => rw [← Nat.div_add_mod (a.val * b.val) 2, add_smul, h2, zero_add]
  smul_zero a := smul_zero a.val
  smul_add a x y := smul_add a.val x y
  add_smul a b x := by
    ext
    change ((a + b).val • x.1 : G) = a.val • x.1 + b.val • x.1
    rw [← add_smul, ZMod.val_add]
    have hx2 : 2 • x.1 = 0 := (two_smul ℕ x.1).symm ▸ mem_twoTorsionSubgroup_iff.mp x.2
    have h2 : ∀ k : ℕ, (2 * k) • x.1 = 0 := fun k ↦ by
      rw [mul_comm, mul_smul, hx2, smul_zero]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 2, add_smul, h2, zero_add]
  zero_smul x := zero_smul ℕ x

private lemma sum_twoTorsion_eq_zero_of_two_lt_natCard {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidablePred (· ∈ twoTorsionSubgroup G)] (hcard : 2 < Nat.card (twoTorsionSubgroup G)) :
    (∑ g : twoTorsionSubgroup G, (g : G)) = 0 := by
  classical
  let _ : Module (ZMod 2) (twoTorsionSubgroup G) := twoTorsionModuleZModTwo G
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  set n := Module.finrank (ZMod 2) (twoTorsionSubgroup G)
  have hpow : 2 ^ n = Nat.card (twoTorsionSubgroup G) :=
    FiniteField.pow_finrank_eq_natCard 2 (twoTorsionSubgroup G)
  have hn2 : 2 ≤ n := by
    by_contra hn
    have hle : n ≤ 1 := by omega
    have hpow_le : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle
    omega
  have hn0 : n ≠ 0 := by omega
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hGal_fr : Module.finrank (ZMod 2) (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  let e : twoTorsionSubgroup G ≃ₗ[ZMod 2] GaloisField 2 n :=
    LinearEquiv.ofFinrankEq (twoTorsionSubgroup G) (GaloisField 2 n) hGal_fr.symm
  have hF_nontriv : 1 < Fintype.card (GaloisField 2 n)ˣ := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 n hn0]
    have h4 : 4 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn2)
    omega
  have htop_ne : (⊤ : Subgroup (GaloisField 2 n)ˣ) ≠ ⊥ := by
    rw [Subgroup.ne_bot_iff_exists_ne_one]
    have _ : Nontrivial (GaloisField 2 n)ˣ := Fintype.one_lt_card_iff_nontrivial.mp hF_nontriv
    obtain ⟨u, hu⟩ := exists_ne (1 : (GaloisField 2 n)ˣ)
    exact ⟨⟨u, Subgroup.mem_top u⟩, fun h ↦ hu (congrArg Subtype.val h)⟩
  have hsum_units : ∑ u : (GaloisField 2 n)ˣ, (u : GaloisField 2 n) = 0 := by
    have hsub := fact1_subgroup_units_zeroSum htop_ne
    have hsub' :
        ∑ x : (⊤ : Subgroup (GaloisField 2 n)ˣ), ((x : (GaloisField 2 n)ˣ) : GaloisField 2 n) =
          0 := by
      convert hsub
    let eqv : (⊤ : Subgroup (GaloisField 2 n)ˣ) ≃ (GaloisField 2 n)ˣ :=
      ⟨fun x ↦ x.1, fun u ↦ ⟨u, Subgroup.mem_top u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)).symm.trans hsub'
  have hsum_field : ∑ x : GaloisField 2 n, x = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun x : GaloisField 2 n ↦ x) (Finset.mem_univ 0),
      zero_add]
    let eqv : (GaloisField 2 n)ˣ ≃ ↥((Finset.univ : Finset (GaloisField 2 n)).erase 0) :=
      ⟨fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩⟩,
       fun x ↦ Units.mk0 x.1 (Finset.mem_erase.mp x.2).1,
       fun u ↦ Units.ext rfl, fun x ↦ Subtype.ext rfl⟩
    rw [← Finset.sum_coe_sort, ← Fintype.sum_equiv eqv
      (fun u : (GaloisField 2 n)ˣ ↦ (u : GaloisField 2 n)) (fun x ↦ (x : GaloisField 2 n))
      (fun _ ↦ rfl)]
    exact hsum_units
  have hsum_tors : ∑ g : twoTorsionSubgroup G, g = 0 := by
    apply e.injective
    rw [map_sum, map_zero]
    exact (Fintype.sum_equiv e.toEquiv (fun g ↦ e g) id (fun _ ↦ rfl)).trans hsum_field
  have hcoe : (∑ g : twoTorsionSubgroup G, (g : G)) =
      ((∑ g : twoTorsionSubgroup G, g : twoTorsionSubgroup G) : G) :=
    (map_sum (twoTorsionSubgroup G).subtype _ Finset.univ).symm
  exact hcoe.trans (congrArg Subtype.val hsum_tors)

/-- **Fact 2.2**: A finite abelian group `G` is not zero-sum if and only if
it is binary (`Nat.card (twoTorsionSubgroup G) = 2`). -/
theorem fact2_not_isZeroSumGroup_iff_isBinaryGroup (G : Type*) [AddCommGroup G] [Fintype G] :
    ¬ IsZeroSumGroup G ↔ IsBinaryGroup G := by
  classical
  rw [isZeroSumGroup_iff, isBinaryGroup_iff_existsUnique_involution, sum_univ_eq_sum_twoTorsion]
  have hcard_pos : 0 < Nat.card (twoTorsionSubgroup G) := Nat.card_pos
  have hnot_bin_iff : (¬ ∃! g : G, g ≠ 0 ∧ g + g = 0) ↔
      Nat.card (twoTorsionSubgroup G) = 1 ∨ 2 < Nat.card (twoTorsionSubgroup G) := by
    rw [← isBinaryGroup_iff_existsUnique_involution, isBinaryGroup_iff]
    omega
  constructor
  · intro hne
    by_contra hnot
    rcases hnot_bin_iff.mp hnot with h1 | hgt2
    · rw [Nat.card_eq_fintype_card] at h1
      have hzero : ∀ x : twoTorsionSubgroup G, (x : G) = 0 := fun x ↦
        congrArg Subtype.val (Fintype.card_le_one_iff.mp (le_of_eq h1) x 0)
      exact hne (Finset.sum_eq_zero fun x _ ↦ hzero x)
    · exact hne (sum_twoTorsion_eq_zero_of_two_lt_natCard hgt2)
  · rintro ⟨g, ⟨hg0, hg2⟩, huniq⟩
    have hfilt : ((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)) = {0, g} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_twoTorsionSubgroup_iff,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by_cases (fun h0 : x = 0 ↦ Or.inl h0) fun h0 ↦ Or.inr (huniq x ⟨h0, hx⟩),
        by rintro (rfl | rfl); exacts [add_zero 0, hg2]⟩
    let e : twoTorsionSubgroup G ≃
        ↥((Finset.univ : Finset G).filter (· ∈ twoTorsionSubgroup G)) :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
       fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsum_eq : (∑ x : twoTorsionSubgroup G, (x : G)) = g := by
      rw [Fintype.sum_equiv e (fun x : twoTorsionSubgroup G ↦ (x : G)) (fun y ↦ (y : G))
        (fun _ ↦ rfl), Finset.sum_coe_sort _ (fun x : G ↦ x), hfilt,
        Finset.sum_pair hg0.symm, zero_add]
    intro h0
    exact hg0 (hsum_eq.symm.trans h0)

/-- Positive equivalence form of Fact 2.2: `G` is zero-sum iff `G` is not binary. -/
theorem isZeroSumGroup_iff_not_isBinaryGroup (G : Type*) [AddCommGroup G] [Fintype G] :
    IsZeroSumGroup G ↔ ¬ IsBinaryGroup G :=
  ⟨fun h hbin ↦ (fact2_not_isZeroSumGroup_iff_isBinaryGroup G).mpr hbin h,
   fun hnot ↦ by_contra fun hzs ↦ hnot ((fact2_not_isZeroSumGroup_iff_isBinaryGroup G).mp hzs)⟩

/-- Every finite abelian group of odd order is not binary (has no involutions). -/
theorem not_isBinaryGroup_of_odd (G : Type*) [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : ¬ IsBinaryGroup G := by
  intro hbin
  rw [isBinaryGroup_iff] at hbin
  have hdvd : Nat.card (twoTorsionSubgroup G) ∣ Nat.card G :=
    Subgroup.card_subgroup_dvd_card (twoTorsionSubgroup G).toSubgroup
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  rw [hbin, hG] at hdvd
  rw [← Nat.not_even_iff_odd] at hodd
  exact hodd (even_iff_two_dvd.mpr hdvd)

/-- Every finite abelian group of singly even order is binary. -/
theorem isBinaryGroup_of_isSinglyEven (G : Type*) [AddCommGroup G] [Fintype G]
    (hsing : IsSinglyEven (Fintype.card G)) : IsBinaryGroup G := by
  rw [isSinglyEven_iff] at hsing
  have h2dvd : 2 ∣ Fintype.card G := by omega
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card 2 h2dvd
  have hne : g ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hg; omega
  have hg2 : g + g = 0 := by
    have hpow := addOrderOf_nsmul_eq_zero g
    rwa [hg, two_smul] at hpow
  have h2le : 2 ≤ Nat.card (twoTorsionSubgroup G) := by
    classical
    let _ := Fintype.ofFinite (twoTorsionSubgroup G)
    rw [Nat.card_eq_fintype_card]
    have hsub : ({(⟨0, (twoTorsionSubgroup G).zero_mem⟩ : twoTorsionSubgroup G),
        ⟨g, mem_twoTorsionSubgroup_iff.mpr hg2⟩} : Finset (twoTorsionSubgroup G)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hcard_pair : ({(⟨0, (twoTorsionSubgroup G).zero_mem⟩ : twoTorsionSubgroup G),
        ⟨g, mem_twoTorsionSubgroup_iff.mpr hg2⟩} : Finset (twoTorsionSubgroup G)).card = 2 :=
      Finset.card_pair (fun heq ↦ hne (congrArg Subtype.val heq).symm)
    simpa [hcard_pair] using Finset.card_le_card hsub
  have hdvd : Nat.card (twoTorsionSubgroup G) ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card (twoTorsionSubgroup G).toSubgroup
  let _ : Module (ZMod 2) (twoTorsionSubgroup G) := twoTorsionModuleZModTwo G
  have hpow : 2 ^ Module.finrank (ZMod 2) (twoTorsionSubgroup G) =
      Nat.card (twoTorsionSubgroup G) := FiniteField.pow_finrank_eq_natCard 2 (twoTorsionSubgroup G)
  set n := Module.finrank (ZMod 2) (twoTorsionSubgroup G)
  have hn1 : 1 ≤ n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    rw [← hpow, hn0, pow_zero] at h2le
    omega
  have hn_lt : n < 2 := by
    by_contra hn2
    have h4 : 4 ∣ 2 ^ n := by
      have hsub : 2 ^ 2 ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      simpa using hsub
    have h4G : 4 ∣ Fintype.card G := h4.trans (hpow ▸ hdvd)
    omega
  have hn_eq : n = 1 := by omega
  rw [isBinaryGroup_iff, ← hpow, hn_eq, pow_one]

/-- Every finite abelian group of singly even order is NOT zero-sum. -/
theorem not_isZeroSumGroup_of_isSinglyEven (G : Type*) [AddCommGroup G] [Fintype G]
    (hsing : IsSinglyEven (Fintype.card G)) : ¬ IsZeroSumGroup G :=
  (fact2_not_isZeroSumGroup_iff_isBinaryGroup G).mpr (isBinaryGroup_of_isSinglyEven G hsing)

/-- For every `k ≥ 1` with `¬ IsSinglyEven k` (`k % 4 ≠ 2`), there exists a finite abelian
zero-sum group `G` of order `k` annihilated by `k`. -/
theorem exists_zeroSumGroup_of_not_isSinglyEven {k : ℕ} (hk : 1 ≤ k) (hns : ¬ IsSinglyEven k) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      Fintype.card G = k ∧ IsZeroSumGroup G ∧ ∀ g : G, k • g = 0 := by
  rw [isSinglyEven_iff] at hns
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · have h4 : 4 ∣ k := by omega
    obtain ⟨q, rfl⟩ := h4
    have hq : 1 ≤ q := by omega
    have _ : NeZero q := ⟨by omega⟩
    refine ⟨ZMod 2 × ZMod 2 × ZMod q, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · simp only [Fintype.card_prod, ZMod.card]
      ring
    · rw [isZeroSumGroup_iff_not_isBinaryGroup, isBinaryGroup_iff_existsUnique_involution]
      rintro ⟨g, _, huniq⟩
      have h1 : ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod q) ≠ 0 ∧
          ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod q) + (1, 0, 0) = 0 :=
        ⟨by simp, by simp [CharTwo.add_self_eq_zero]⟩
      have h2 : ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod q) ≠ 0 ∧
          ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod q) + (0, 1, 0) = 0 :=
        ⟨by simp, by simp [CharTwo.add_self_eq_zero]⟩
      have heq := (huniq _ h1).trans (huniq _ h2).symm
      exact one_ne_zero (congrArg Prod.fst heq)
    · rintro ⟨a, b, c⟩
      have ha2 : (2 : ℕ) • a = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hb2 : (2 : ℕ) • b = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hcq : q • c = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have ha : (4 * q) • a = 0 := by
        rw [show 4 * q = (2 * q) * 2 by ring, mul_smul, ha2, smul_zero]
      have hb : (4 * q) • b = 0 := by
        rw [show 4 * q = (2 * q) * 2 by ring, mul_smul, hb2, smul_zero]
      have hc : (4 * q) • c = 0 := by
        rw [mul_smul, hcq, smul_zero]
      exact Prod.ext ha (Prod.ext hb hc)
  · have _ : NeZero k := ⟨by omega⟩
    refine ⟨ZMod k, inferInstance, inferInstance, ZMod.card k, ?_, fun g ↦ ?_⟩
    · rw [isZeroSumGroup_iff_not_isBinaryGroup]
      exact not_isBinaryGroup_of_odd (ZMod k) (by simpa [ZMod.card] using hodd)
    · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **Proposition 2.3**: For `2 ≤ k` and a point type `V` of size `k`, the
trivial `2-(k, k, 1)` design `{Finset.univ}` is strictly additive iff `k ≢ 2 [MOD 4]`. -/
theorem prop_trivial_strictly_additive_iff {V : Type*} [Fintype V] (k : ℕ) (hk : 2 ≤ k)
    (hV : Fintype.card V = k) :
    IsSteinerTwoDesign ({Finset.univ} : Finset (Finset V)) k k ∧
      (({Finset.univ} : Finset (Finset V)).IsStrictlyAdditiveDesign ↔ ¬ IsSinglyEven k) := by
  classical
  have hst : IsSteinerTwoDesign ({Finset.univ} : Finset (Finset V)) k k := by
    rw [isSteinerTwoDesign_iff, Finset.isBIBD_iff]
    refine ⟨hk, le_rfl, hV, Nat.zero_lt_one, ?_, fun T _ ↦ ?_⟩
    · intro β hβ
      rw [Finset.mem_singleton] at hβ
      subst hβ
      rw [Finset.card_univ, hV]
    · have hfilt : ({(Finset.univ : Finset V)} : Finset (Finset V)).filter (T ⊆ ·) =
          {Finset.univ} := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Finset.subset_univ T⟩⟩
      rw [hfilt, Finset.card_singleton]
  refine ⟨hst, ⟨fun hstr hsing ↦ ?_, fun hns ↦ ?_⟩⟩
  · rcases Finset.isStrictlyAdditiveDesign_iff.mp hstr with ⟨G, _, e, hsum⟩
    let _ : Fintype G := Fintype.ofEquiv V e
    have hGcard : Fintype.card G = k := (Fintype.card_congr e.symm).trans hV
    have hsumG : ∑ g : G, g = 0 := by
      have himg : (Finset.univ : Finset V).image e = Finset.univ :=
        Finset.image_univ_of_surjective e.surjective
      rw [← himg, Finset.sum_image (fun x _ y _ hxy ↦ e.injective hxy)]
      exact hsum Finset.univ (Finset.mem_singleton_self _)
    exact not_isZeroSumGroup_of_isSinglyEven G (hGcard ▸ hsing) hsumG
  · obtain ⟨G, _, _, hGcard, hzs, _⟩ := exists_zeroSumGroup_of_not_isSinglyEven (by omega) hns
    let e : V ≃ G := Fintype.equivOfCardEq (hV.trans hGcard.symm)
    refine Finset.IsStrictlyAdditiveDesign.of_equiv e fun β hβ ↦ ?_
    rw [Finset.mem_singleton] at hβ
    subst hβ
    rw [Fintype.sum_equiv e (fun x ↦ e x) (fun y ↦ y) (fun _ ↦ rfl)]
    exact hzs

private lemma mul_add_sum_pencil_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ℬ : Finset (Finset G)} {v k : ℕ} (hk2 : 2 ≤ k) (hkv : k ≤ v) (hℬ : ℬ.IsBIBD v k 1)
    (hzs : ℬ.IsZeroSumBlocks) (g : G) :
    let ℬg := ℬ.filter (g ∈ ·)
    ((ℬg.card : ℕ) - 1) • g + ∑ h : G, h = 0 := by
  intro ℬg
  have hsum0 : ∑ B ∈ ℬg, ∑ b ∈ B, b = 0 :=
    Finset.sum_eq_zero fun B hB ↦ hzs B (Finset.mem_filter.mp hB).1
  have hswap : (∑ B ∈ ℬg, ∑ b ∈ B, b) =
      ∑ x : G, ((ℬg.filter (x ∈ ·)).card : ℕ) • x := by
    calc
      ∑ B ∈ ℬg, ∑ b ∈ B, b
          = ∑ B ∈ ℬg, ∑ x : G, if x ∈ B then x else 0 := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ x : G, ∑ B ∈ ℬg, if x ∈ B then x else 0 := Finset.sum_comm
      _ = ∑ x : G, ((ℬg.filter (x ∈ ·)).card : ℕ) • x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const]
  have hfilt_g : ℬg.filter (g ∈ ·) = ℬg := Finset.filter_true_of_mem fun _ hB ↦
    (Finset.mem_filter.mp hB).2
  have hfilt_ne : ∀ x : G, x ≠ g → (ℬg.filter (x ∈ ·)).card = 1 := fun x hxg ↦ by
    have heq : ℬg.filter (x ∈ ·) = ℬ.filter ({x, g} ⊆ ·) := by
      ext B
      simp only [ℬg, Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      tauto
    rw [heq]
    exact hℬ.card_filter_subset_eq (Finset.card_pair hxg)
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset G)
    (fun x : G ↦ ((ℬg.filter (x ∈ ·)).card : ℕ) • x) (Finset.mem_univ g)
  have hsplit_univ := Finset.add_sum_erase (Finset.univ : Finset G)
    (fun x : G ↦ x) (Finset.mem_univ g)
  have herase : ∑ x ∈ Finset.univ.erase g, ((ℬg.filter (x ∈ ·)).card : ℕ) • x =
      ∑ x ∈ Finset.univ.erase g, x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hfilt_ne x (Finset.ne_of_mem_erase hx), one_smul]
  have hℬg_pos : 1 ≤ ℬg.card := by
    have hcard_eq : ℬg.card * (k - 1) = v - 1 := by
      simpa [mul_one, ℬg] using hℬ.card_filter_subset_mul_choose_eq (Finset.card_singleton g)
        (by omega : 1 ≤ 2)
    have hpos : 0 < ℬg.card * (k - 1) := by rw [hcard_eq]; omega
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
  rw [hswap, ← hsplit, hfilt_g, herase] at hsum0
  rw [← hsplit_univ]
  have h1 : (ℬg.card - 1 + 1) • g = (ℬg.card - 1) • g + g := by
    rw [add_smul, one_smul]
  rw [Nat.sub_add_cancel hℬg_pos] at h1
  calc
    (ℬg.card - 1) • g + (g + ∑ x ∈ Finset.univ.erase g, x)
        = ℬg.card • g + ∑ x ∈ Finset.univ.erase g, x := by
          rw [← add_assoc, ← h1]
    _ = 0 := hsum0

/-- **Proposition 2.4**: If `ℬ` is a `2-(v, k, 1)` Steiner design on a finite
abelian group `G` with zero-sum blocks (`ℬ.IsZeroSumBlocks`), then `G` is zero-sum,
`radical v ∣ k`, and `((v - 1) / (k - 1) - 1) • g = 0` for all `g : G`. -/
theorem prop_strictly_additive_zeroSum_and_radical_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    {ℬ : Finset (Finset G)} {v k : ℕ} (hst : IsSteinerTwoDesign ℬ v k) (hzs : ℬ.IsZeroSumBlocks) :
    IsZeroSumGroup G ∧ radical v ∣ k ∧
      ∀ g : G, ((v - 1) / (k - 1) - 1) • g = 0 := by
  classical
  have hk2 : 2 ≤ k := hst.two_le_k
  have hkv : k ≤ v := hst.le_v
  have hℬ : ℬ.IsBIBD v k 1 := hst.isBIBD
  have hr_eq : ∀ g : G, (ℬ.filter (g ∈ ·)).card = (v - 1) / (k - 1) := fun g ↦ by
    have hmul : (ℬ.filter (g ∈ ·)).card * (k - 1) = v - 1 := by
      simpa [mul_one] using hℬ.card_filter_subset_mul_choose_eq (Finset.card_singleton g)
        (by omega : 1 ≤ 2)
    have hk1pos : 0 < k - 1 := by omega
    exact (Nat.div_eq_of_eq_mul_left hk1pos hmul.symm).symm
  have hzero_sum : IsZeroSumGroup G := by
    have h0 := mul_add_sum_pencil_eq hk2 hkv hℬ hzs (0 : G)
    simpa [smul_zero] using h0
  have htors : ∀ g : G, ((v - 1) / (k - 1) - 1) • g = 0 := fun g ↦ by
    have hg := mul_add_sum_pencil_eq hk2 hkv hℬ hzs g
    dsimp only at hg
    rw [hzero_sum, add_zero, hr_eq g] at hg
    exact hg
  have hrad : radical v ∣ k := by
    rw [radical_dvd_nat_iff (by omega : 0 < v)]
    intro p hp hpdv
    have hpc : p ∣ Fintype.card G := hℬ.card_ground.symm ▸ hpdv
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card p hpc
    have hp_dvd_r : p ∣ (v - 1) / (k - 1) - 1 := by
      rw [← hg]
      exact addOrderOf_dvd_of_nsmul_eq_zero (htors g)
    have hr_pos : 1 ≤ (v - 1) / (k - 1) := by
      have hk1pos : 0 < k - 1 := by omega
      exact Nat.div_pos (by omega) hk1pos
    have hmul_r : ((v - 1) / (k - 1)) * (k - 1) = v - 1 := by
      have hmul : (ℬ.filter ((0 : G) ∈ ·)).card * (k - 1) = v - 1 := by
        simpa [mul_one] using hℬ.card_filter_subset_mul_choose_eq
          (Finset.card_singleton (0 : G)) (by omega : 1 ≤ 2)
      rwa [← hr_eq 0]
    have hvk_eq : ((v - 1) / (k - 1) - 1) * (k - 1) + k = v := by
      have h1 : ((v - 1) / (k - 1) - 1 + 1) * (k - 1) = v - 1 := by
        rwa [Nat.sub_add_cancel hr_pos]
      rw [add_mul, one_mul] at h1
      omega
    obtain ⟨m, hm⟩ := hp_dvd_r
    have hk_add : p * (m * (k - 1)) + k = v := by
      rw [← mul_assoc, ← hm]
      exact hvk_eq
    exact (Nat.dvd_add_right ⟨m * (k - 1), rfl⟩).mp (hk_add.symm ▸ hpdv)
  exact ⟨hzero_sum, hrad, htors⟩

/-- Generalization of Proposition 2.4 to arbitrary strictly `G`-additive Steiner `2`-designs
`(V, ℬ)` with `e : V ≃ G`. -/
theorem prop_strictly_additiveUnder_zeroSum_and_radical_dvd {G V : Type*} [AddCommGroup G]
    [Fintype G] [Fintype V] {ℬ : Finset (Finset V)} {v k : ℕ}
    (hst : IsSteinerTwoDesign ℬ v k) (e : V ≃ G) (he : ∀ B ∈ ℬ, ∑ x ∈ B, e x = 0) :
    IsZeroSumGroup G ∧ radical v ∣ k ∧
      ∀ g : G, ((v - 1) / (k - 1) - 1) • g = 0 := by
  classical
  let ℬ' : Finset (Finset G) := ℬ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hst' : IsSteinerTwoDesign ℬ' v k := (equiv_isSteinerTwoDesign_map_iff e).mpr hst
  have hzs' : ℬ'.IsZeroSumBlocks := by
    rw [Finset.isZeroSumBlocks_iff]
    intro B' hB'
    rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
    simpa [Finset.sum_map] using he B hB
  exact prop_strictly_additive_zeroSum_and_radical_dvd hst' hzs'

/-- **Corollary 2.5**: A strictly additive `2-(v, k, 1)` Steiner design
with `v` singly even (`v % 4 = 2`) cannot exist. -/
theorem cor_not_strictly_additive_singly_even {V : Type*} [Fintype V] {ℬ : Finset (Finset V)}
    {v k : ℕ} (hsing : IsSinglyEven v) (hst : IsSteinerTwoDesign ℬ v k) :
    ¬ ℬ.IsStrictlyAdditiveDesign := by
  intro hstr
  rcases Finset.isStrictlyAdditiveDesign_iff.mp hstr with ⟨G, _, e, he⟩
  classical
  let _ : Fintype G := Fintype.ofEquiv V e
  have hGcard : Fintype.card G = v := (Fintype.card_congr e.symm).trans hst.isBIBD.card_ground
  have hzs := (prop_strictly_additiveUnder_zeroSum_and_radical_dvd hst e he).1
  exact not_isZeroSumGroup_of_isSinglyEven G (hGcard ▸ hsing) hzs

end Section2ElementaryFacts

end Papers.arxiv_2202_04588
