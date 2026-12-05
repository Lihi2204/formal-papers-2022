module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06366.Defs
import Mathlib.GroupTheory.PGroup


/-!
# Idempotent Algebra for Subgroup and Cocyclic Idempotents

Multiplicative identities and orthogonality relations for subgroup averaging idempotents
$\widehat{H}$ and cocyclic idempotents $e_H$ in semisimple finite abelian group algebras
$\mathbb{F}G$, together with coefficient and prime-lift lattice utilities.

## Main declarations

- `natCard_subgroup_ne_zero`, `natCard_quotient_ne_zero`: nonvanishing of subgroup and quotient
  orders in $\mathbb{F}$ when $|G| \ne 0$ in $\mathbb{F}$.
- `subgroupIdem_eq_smul_sum`, `coeff_mul_subgroupIdem`, `coeff_subgroupIdem_mul`,
  `single_mul_subgroupIdem_of_mem`, `isMulCentral_subgroupIdem`: explicit sum form, left/right
  multiplication coefficient formulas, subgroup-element absorption, and centrality of $\widehat{H}$
  for normal subgroups.
- `isIdempotentElem_subgroupIdem`, `subgroupIdem_mul_subgroupIdem_of_le`,
  `subgroupIdem_mul_subgroupIdem`: idempotence of $\widehat{H}$, absorption under inclusion, and
  the join-product formula $\widehat{A}\widehat{B} = \widehat{A \sqcup B}$ in abelian group
  algebras.
- `cocyclicPrimeLift_sup`, `cocyclicPrimeLift_eq_sup_finset_sup`,
  `exists_prime_mem_index_primeFactors_cocyclicPrimeLift_le`: join compatibility and minimal
  prime-lift bounds for prime lifts $L(H, T)$.
- `cocyclicIdem_mul_subgroupIdem_primeLift`, `cocyclicIdem_mul_subgroupIdem_of_not_le`,
  `isIdempotentElem_cocyclicIdem`, `cocyclicIdem_mul_cocyclicIdem_of_ne`,
  `cocyclicIdem_eq_sub_of_isPGroup`: absorption of prime lifts and non-contained subgroups into
  $e_H$, idempotence of $e_H$, orthogonality $e_H e_K = 0$ for distinct $H \ne K$, and the
  $p$-group formula $e_H = \widehat{H} - \widehat{H^*}$.

## Source correspondence

- Formalizes the Section 2 preliminaries (`Sec:2`) on subgroup averaging idempotents
  $\widehat{H}$ and cocyclic idempotents $e_H$ in `main.tex`,
  establishing the idempotent and orthogonality identities cited from Proposition II.6 and
  Lemma II.7 of Ferraz–Guerreiro–Milies (`\cite{FGM}`).
-/

public section

namespace Papers.arxiv_2201_06366

section IdempotentAlgebra

/-- If `|G| ≠ 0` in `F`, then `|H| ≠ 0` in `F` for every subgroup `H ≤ G`. -/
theorem natCard_subgroup_ne_zero (F : Type*) {G : Type*} [Field F] [Group G]
    (H : Subgroup G) (hG : (Nat.card G : F) ≠ 0) : (Nat.card H : F) ≠ 0 := fun hH ↦
  hG (by obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card H; rw [hk, Nat.cast_mul, hH, zero_mul])

/-- If `|G| ≠ 0` in `F`, then `|G ⧸ H| ≠ 0` in `F` for every subgroup `H ≤ G`. -/
theorem natCard_quotient_ne_zero (F : Type*) {G : Type*} [Field F] [Group G]
    (H : Subgroup G) (hG : (Nat.card G : F) ≠ 0) : (Nat.card (G ⧸ H) : F) ≠ 0 := fun hQ ↦
  hG (by
    rw [← Subgroup.card_mul_index H, Subgroup.index_eq_card, Nat.cast_mul, hQ, mul_zero])

/-- Sum expansion $\widehat{T} = |T|^{-1} \sum_{t \in T} t$ in `MonoidAlgebra F G`. -/
theorem subgroupIdem_eq_smul_sum (F : Type*) {G : Type*} [Field F] [Group G]
    (T : Subgroup G) [Fintype T] :
    subgroupIdem F T = (Nat.card T : F)⁻¹ • ∑ t : T, MonoidAlgebra.single (t : G) 1 := by
  rw [subgroupIdem_def]
  have hfin : Fintype.ofFinite T = ‹Fintype T› := Subsingleton.elim _ _
  dsimp only
  rw [hfin, TauCeti.subgroupCharSum_def]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by simp [MonoidAlgebra.of_apply]

/-- Coefficient of `x * subgroupIdem F T` at `g` as the average of `x.coeff (g * t⁻¹)` over
`t ∈ T`. -/
theorem coeff_mul_subgroupIdem (F : Type*) {G : Type*} [Field F] [Group G]
    (x : MonoidAlgebra F G) (T : Subgroup G) [Fintype T] (g : G) :
    (x * subgroupIdem F T).coeff g =
      (Nat.card T : F)⁻¹ * ∑ t : T, x.coeff (g * (t : G)⁻¹) := by
  rw [subgroupIdem_eq_smul_sum, mul_smul_comm, Finset.mul_sum]
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply', MonoidAlgebra.coeff_mul_single_apply, mul_one]

/-- Coefficient of `subgroupIdem F T * x` at `g` as the average of `x.coeff (t⁻¹ * g)` over
`t ∈ T`. -/
theorem coeff_subgroupIdem_mul (F : Type*) {G : Type*} [Field F] [Group G]
    (T : Subgroup G) [Fintype T] (x : MonoidAlgebra F G) (g : G) :
    (subgroupIdem F T * x).coeff g =
      (Nat.card T : F)⁻¹ * ∑ t : T, x.coeff ((t : G)⁻¹ * g) := by
  rw [subgroupIdem_eq_smul_sum, smul_mul_assoc, Finset.sum_mul]
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply', MonoidAlgebra.coeff_single_mul_apply, one_mul]

/-- Multiplying `subgroupIdem F T` on the left by `t ∈ T` leaves `subgroupIdem F T` unchanged. -/
theorem single_mul_subgroupIdem_of_mem (F : Type*) {G : Type*} [Field F] [Group G] [Finite G]
    {T : Subgroup G} {t : G} (ht : t ∈ T) :
    MonoidAlgebra.single t (1 : F) * subgroupIdem F T = subgroupIdem F T := by
  let _ := Fintype.ofFinite T
  rw [subgroupIdem_def]
  dsimp only
  rw [mul_smul_comm, TauCeti.single_mul_subgroupCharSum (1 : G →* F) T ⟨t, ht⟩]
  simp

/-- For a normal subgroup `T` of a finite group `G`, `subgroupIdem F T` lies in the center of
`MonoidAlgebra F G`. -/
theorem isMulCentral_subgroupIdem (F : Type*) {G : Type*} [Field F] [Group G] [Finite G]
    (T : Subgroup G) [T.Normal] : IsMulCentral (subgroupIdem F T) := by
  let _ := Fintype.ofFinite T
  refine Semigroup.mem_center_iff.mpr fun x ↦ ?_
  ext g
  rw [coeff_subgroupIdem_mul, coeff_mul_subgroupIdem]
  congr 1
  let e : T ≃ T :=
    { toFun t := ⟨g⁻¹ * t.1 * g, ‹T.Normal›.conj_mem' t.1 t.2 g⟩
      invFun t := ⟨g * t.1 * g⁻¹, ‹T.Normal›.conj_mem t.1 t.2 g⟩
      left_inv t := Subtype.ext (by group)
      right_inv t := Subtype.ext (by group) }
  refine Fintype.sum_equiv e.symm _ _ fun t ↦ ?_
  have he : (e.symm t : G) = g * (t : G) * g⁻¹ := rfl
  rw [show ((e.symm t : T) : G)⁻¹ * g = g * (t : G)⁻¹ by rw [he]; group]

/-- If `T ≤ L` and `|T| ≠ 0` in `F`, then `subgroupIdem F L * subgroupIdem F T = subgroupIdem F L`.
-/
theorem subgroupIdem_mul_subgroupIdem_of_le (F : Type*) {G : Type*} [Field F] [Group G] [Finite G]
    {T L : Subgroup G} (hTL : T ≤ L) (hT : (Nat.card T : F) ≠ 0) :
    subgroupIdem F L * subgroupIdem F T = subgroupIdem F L := by
  classical
  let _ := Fintype.ofFinite T
  ext g
  rw [coeff_mul_subgroupIdem, subgroupIdem_coeff]
  split_ifs with hg
  · have hterm : ∀ t : T, (subgroupIdem F L).coeff (g * (t : G)⁻¹) = (Nat.card L : F)⁻¹ :=
      fun t ↦ by
        rw [subgroupIdem_coeff]
        simp [L.mul_mem hg (L.inv_mem (hTL t.2))]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
  · have hterm : ∀ t : T, (subgroupIdem F L).coeff (g * (t : G)⁻¹) = 0 := fun t ↦ by
      have hnot : g * (t : G)⁻¹ ∉ L := fun hm ↦ hg (by simpa using L.mul_mem hm (hTL t.2))
      rw [subgroupIdem_coeff]
      simp [hnot]
    simp [hterm]

private lemma card_inf_mul_card_sup {G : Type*} [CommGroup G] [Finite G] (A B : Subgroup G) :
    Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊔ B : Subgroup G) = Nat.card A * Nat.card B := by
  have hidx : B.index * A.index = (A ⊓ B).index * (A ⊔ B).index := by
    calc B.index * A.index = (B.relIndex (A ⊔ B) * (A ⊔ B).index) * A.index := by
          rw [Subgroup.relIndex_mul_index (le_sup_right : B ≤ A ⊔ B)]
      _ = (B.relIndex (A ⊔ B) * A.index) * (A ⊔ B).index := by ring
      _ = (A ⊓ B).index * (A ⊔ B).index := by
          rw [Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_left,
            Subgroup.relIndex_mul_index inf_le_left]
  refine Nat.mul_left_cancel (mul_pos (Nat.card_pos (α := G)) (Nat.card_pos (α := G))) ?_
  calc Nat.card G * Nat.card G *
        (Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊔ B : Subgroup G))
      = (Nat.card A * A.index) * (Nat.card B * B.index) *
          (Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊔ B : Subgroup G)) := by
          rw [Subgroup.card_mul_index A, Subgroup.card_mul_index B]
    _ = (Nat.card (A ⊓ B : Subgroup G) * (A ⊓ B).index) *
          (Nat.card (A ⊔ B : Subgroup G) * (A ⊔ B).index) * (Nat.card A * Nat.card B) := by
          linear_combination (Nat.card A * Nat.card B * Nat.card (A ⊓ B : Subgroup G) *
            Nat.card (A ⊔ B : Subgroup G)) * hidx
    _ = Nat.card G * Nat.card G * (Nat.card A * Nat.card B) := by
          rw [Subgroup.card_mul_index (A ⊓ B), Subgroup.card_mul_index (A ⊔ B)]

/-- For a finite subgroup $H \le G$ whose order is nonzero in $\mathbb{F}$, the subgroup
averaging element $\widehat{H}$ is idempotent. -/
theorem isIdempotentElem_subgroupIdem (F : Type*) {G : Type*} [Field F] [Group G]
    (H : Subgroup G) [Finite H] (hH : (Nat.card H : F) ≠ 0) :
    IsIdempotentElem (subgroupIdem F H) := by
  rw [IsIdempotentElem, subgroupIdem_def, smul_mul_smul_comm, TauCeti.subgroupCharSum_mul_self,
    ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_assoc, inv_mul_cancel₀ hH, mul_one]

/-- In a finite abelian group algebra $\mathbb{F}G$ with $|G| \ne 0$ in $\mathbb{F}$, the
product of two subgroup averaging idempotents satisfies $\widehat{A}\widehat{B} = \widehat{AB}$.
-/
theorem subgroupIdem_mul_subgroupIdem (F : Type*) {G : Type*} [Field F] [CommGroup G]
    [Finite G] (A B : Subgroup G) (hG : (Nat.card G : F) ≠ 0) :
    subgroupIdem F A * subgroupIdem F B = subgroupIdem F (A ⊔ B) := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite (A ⊓ B : Subgroup G)
  ext g
  rw [coeff_mul_subgroupIdem, subgroupIdem_coeff]
  rw [show (∑ b : B, (subgroupIdem F A).coeff (g * (b : G)⁻¹)) =
      (Nat.card A : F)⁻¹ *
        ((Finset.univ.filter (fun b : B ↦ g * (b : G)⁻¹ ∈ A)).card : F) from by
    simp_rw [subgroupIdem_coeff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]]
  split_ifs with hg
  · obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup.mp hg
    let e : {b : B // (x * y) * (b : G)⁻¹ ∈ A} ≃ (A ⊓ B : Subgroup G) :=
      { toFun b := ⟨y * (b.1 : G)⁻¹,
          (show x⁻¹ * ((x * y) * (b.1 : G)⁻¹) = y * (b.1 : G)⁻¹ by group) ▸
            A.mul_mem (A.inv_mem hx) b.2,
          B.mul_mem hy (B.inv_mem b.1.2)⟩
        invFun c := ⟨⟨(c.1 : G)⁻¹ * y, B.mul_mem (B.inv_mem c.2.2) hy⟩,
          (show (x * y) * ((c.1 : G)⁻¹ * y)⁻¹ = x * c.1 by group) ▸
            A.mul_mem hx c.2.1⟩
        left_inv b := Subtype.ext (Subtype.ext (by group))
        right_inv c := Subtype.ext (by group) }
    rw [show (Finset.univ.filter (fun b : B ↦ (x * y) * (b : G)⁻¹ ∈ A)).card =
        Nat.card (A ⊓ B : Subgroup G) from by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]; exact Fintype.card_congr e]
    have hmul : (Nat.card (A ⊓ B : Subgroup G) : F) * (Nat.card (A ⊔ B : Subgroup G) : F) =
        (Nat.card A : F) * (Nat.card B : F) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, card_inf_mul_card_sup]
    have hA0 : (Nat.card A : F) ≠ 0 := natCard_subgroup_ne_zero F A hG
    have hB0 : (Nat.card B : F) ≠ 0 := natCard_subgroup_ne_zero F B hG
    have hAB0 : (Nat.card (A ⊔ B : Subgroup G) : F) ≠ 0 := natCard_subgroup_ne_zero F (A ⊔ B) hG
    simp only [inv_eq_one_div]
    field_simp
    linear_combination hmul
  · have hemp : Finset.univ.filter (fun b : B ↦ g * (b : G)⁻¹ ∈ A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro b - hb
      exact hg (Subgroup.mem_sup.mpr
        ⟨g * (b : G)⁻¹, hb, b.1, b.2, inv_mul_cancel_right g b.1⟩)
    simp [hemp]

private lemma cocyclicPrimeLift_sup_of_primes (G : Type*) [CommGroup G] (H : Subgroup G)
    (T₁ T₂ : Finset ℕ) (hT₁ : ∀ p ∈ T₁, p.Prime) (hT₂ : ∀ p ∈ T₂, p.Prime) :
    cocyclicPrimeLift G H T₁ ⊔ cocyclicPrimeLift G H T₂ = cocyclicPrimeLift G H (T₁ ∪ T₂) := by
  apply le_antisymm
  · refine sup_le (fun g hg ↦ ?_) (fun g hg ↦ ?_) <;> rw [mem_cocyclicPrimeLift_iff] at hg ⊢
    · obtain ⟨k, hk⟩ := Finset.prod_dvd_prod_of_subset T₁ (T₁ ∪ T₂) (fun q : ℕ ↦ q)
        Finset.subset_union_left
      rw [hk, pow_mul]; exact H.pow_mem hg k
    · obtain ⟨k, hk⟩ := Finset.prod_dvd_prod_of_subset T₂ (T₁ ∪ T₂) (fun q : ℕ ↦ q)
        Finset.subset_union_right
      rw [hk, pow_mul]; exact H.pow_mem hg k
  · intro g hg; rw [mem_cocyclicPrimeLift_iff] at hg
    set A : ℕ := ∏ p ∈ T₂ \ T₁, p; set B : ℕ := ∏ p ∈ T₁ \ T₂, p
    have hcop : Nat.Coprime A B := Nat.Coprime.prod_left fun p hp ↦
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes (hT₂ p (Finset.mem_sdiff.mp hp).1)
          (hT₁ q (Finset.mem_sdiff.mp hq).1)).mpr
          (fun hpq ↦ (Finset.mem_sdiff.mp hq).2 (hpq ▸ (Finset.mem_sdiff.mp hp).1))
    have hbez : (1 : ℤ) = (A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B := by
      have h := Nat.gcd_eq_gcd_ab A B; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h
    have hA : g ^ A ∈ cocyclicPrimeLift G H T₁ := by
      rw [mem_cocyclicPrimeLift_iff, ← pow_mul,
        show A * ∏ p ∈ T₁, p = ∏ p ∈ T₁ ∪ T₂, p from by
          rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union,
            Finset.union_comm]]
      exact hg
    have hB : g ^ B ∈ cocyclicPrimeLift G H T₂ := by
      rw [mem_cocyclicPrimeLift_iff, ← pow_mul,
        show B * ∏ p ∈ T₂, p = ∏ p ∈ T₁ ∪ T₂, p from by
          rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]]
      exact hg
    rw [show g = (g ^ A) ^ Nat.gcdA A B * (g ^ B) ^ Nat.gcdB A B from by
      calc g = g ^ (1 : ℤ) := (zpow_one g).symm
        _ = (g ^ A) ^ Nat.gcdA A B * (g ^ B) ^ Nat.gcdB A B := by
            rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]]
    exact Subgroup.mul_mem_sup ((cocyclicPrimeLift G H T₁).zpow_mem hA _)
      ((cocyclicPrimeLift G H T₂).zpow_mem hB _)

/-- For a subgroup $H \le G$ of a finite abelian group with $G/H$ cyclic and two subsets
$T_1, T_2$ of prime factors of $[G : H]$, the prime lifts satisfy
$L(H, T_1) \sqcup L(H, T_2) = L(H, T_1 \cup T_2)$. -/
theorem cocyclicPrimeLift_sup (G : Type*) [CommGroup G] (H : Subgroup G)
    (hH : IsCyclic (G ⧸ H)) (T₁ T₂ : Finset ℕ) (hT₁ : T₁ ⊆ H.index.primeFactors)
    (hT₂ : T₂ ⊆ H.index.primeFactors) :
    cocyclicPrimeLift G H T₁ ⊔ cocyclicPrimeLift G H T₂ = cocyclicPrimeLift G H (T₁ ∪ T₂) :=
  have _ := hH
  cocyclicPrimeLift_sup_of_primes G H T₁ T₂
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors (hT₁ hp))
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors (hT₂ hp))

/-- Expresses `cocyclicPrimeLift G H T` as `H ⊔ ⨆ p ∈ T, cocyclicPrimeLift G H {p}` when every
element of `T` is prime. -/
theorem cocyclicPrimeLift_eq_sup_finset_sup (G : Type*) [CommGroup G] (H : Subgroup G)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    cocyclicPrimeLift G H T = H ⊔ T.sup fun p ↦ cocyclicPrimeLift G H {p} := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.sup_insert, ← sup_assoc, sup_comm H (cocyclicPrimeLift G H {p}),
      sup_assoc, ← ih (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)), ← Finset.singleton_union,
      cocyclicPrimeLift_sup_of_primes G H {p} S
        (fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ hT p (Finset.mem_insert_self p S))
        (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))]

/-- Multiplying the cocyclic idempotent $e_H$ by $\widehat{L(H, S)}$ for a subset $S$ of prime
factors of $[G : H]$ yields $e_H$ when $S = \emptyset$ and $0$ when $S \ne \emptyset$. -/
theorem cocyclicIdem_mul_subgroupIdem_primeLift (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (S : Finset ℕ)
    (hS : S ⊆ H.index.primeFactors) (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdem F G H * subgroupIdem F (cocyclicPrimeLift G H S) =
      if S = ∅ then cocyclicIdem F G H else 0 := by
  classical
  have hcyc : IsCyclic (G ⧸ H) := by
    rcases hH with hC | rfl
    · exact hC.isCyclic_quotient
    · have := QuotientGroup.subsingleton_quotient_top (G := G); exact isCyclic_of_subsingleton
  rw [cocyclicIdem_def, Finset.sum_mul, Finset.sum_congr rfl fun T hT ↦ by
    rw [smul_mul_assoc, subgroupIdem_mul_subgroupIdem F _ _ hG,
      cocyclicPrimeLift_sup G H hcyc T S (Finset.mem_powerset.mp hT) hS]]
  split_ifs with hS0
  · subst hS0
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.union_empty]
  · obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    have hpP : p ∈ H.index.primeFactors := hS hpS
    refine Finset.sum_involution
      (fun T _ ↦ if p ∈ T then T.erase p else insert p T) ?_ ?_ ?_ ?_
    · intro T _
      have hidem : subgroupIdem F (cocyclicPrimeLift G H
          ((if p ∈ T then T.erase p else insert p T) ∪ S)) =
          subgroupIdem F (cocyclicPrimeLift G H (T ∪ S)) := by
        congr 1; split_ifs with hpT
        · have hset : T.erase p ∪ S = T ∪ S := by
            ext q; simp only [Finset.mem_union, Finset.mem_erase]
            rcases eq_or_ne q p with rfl | hne
            · exact ⟨fun h ↦ h.elim (fun h' ↦ False.elim (h'.1 rfl)) Or.inr,
                fun _ ↦ Or.inr hpS⟩
            · simp [hne]
          rw [hset]
        · have hset : insert p T ∪ S = T ∪ S := by
            ext q; simp only [Finset.mem_union, Finset.mem_insert]
            rcases eq_or_ne q p with rfl | hne
            · exact ⟨fun _ ↦ Or.inr hpS, fun _ ↦ Or.inl (Or.inl rfl)⟩
            · simp [hne]
          rw [hset]
      by_cases hpT : p ∈ T
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨p, hpT⟩).ne'
        simp only [hpT, ↓reduceIte] at hidem ⊢
        rw [hidem, Finset.card_erase_of_mem hpT, hk, Nat.succ_sub_one, pow_succ, ← smul_smul]
        module
      · simp only [hpT, ↓reduceIte] at hidem ⊢
        rw [hidem, Finset.card_insert_of_notMem hpT, pow_succ, ← smul_smul]; module
    · intro T _; by_cases hpT : p ∈ T <;> simp [hpT]
    · intro T hT; rw [Finset.mem_powerset] at hT ⊢
      by_cases hpT : p ∈ T
      · simp only [hpT, ↓reduceIte]; exact (Finset.erase_subset p T).trans hT
      · simp only [hpT, ↓reduceIte]; exact Finset.insert_subset_iff.mpr ⟨hpP, hT⟩
    · intro T _; by_cases hpT : p ∈ T <;> simp [hpT]

/-- Every cocyclic idempotent $e_H$ ($H < G$ cocyclic or $H = G$) is idempotent. -/
theorem isIdempotentElem_cocyclicIdem (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0) :
    IsIdempotentElem (cocyclicIdem F G H) := by
  classical
  rw [IsIdempotentElem]; nth_rw 2 [cocyclicIdem_def]; rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun S hS ↦ by
    rw [mul_smul_comm,
      cocyclicIdem_mul_subgroupIdem_primeLift F G H hH S (Finset.mem_powerset.mp hS) hG,
      smul_ite, smul_zero]]
  rw [Finset.sum_ite_eq']
  simp

private lemma pow_eq_one_mem_zpowers_of_orderOf_eq {C : Type*} [CommGroup C] [Finite C]
    (hC : IsCyclic C) {p : ℕ} (hp : p.Prime) {x y : C} (hx : orderOf x = p)
    (hy : y ^ p = 1) : y ∈ Subgroup.zpowers x := by
  let _ := Fintype.ofFinite C
  obtain ⟨z, hz⟩ := hC.exists_generator; set n : ℕ := Nat.card C
  have hz_ord : orderOf z = n := orderOf_eq_card_of_forall_mem_zpowers hz
  obtain ⟨k, hk⟩ : p ∣ n := by
    have hdvd : p ∣ Fintype.card C := hx ▸ orderOf_dvd_card
    rwa [← Nat.card_eq_fintype_card] at hdvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, mul_zero] at hk
    exact Nat.ne_of_gt (Nat.card_pos (α := C)) hk
  have hzk_ord : orderOf (z ^ k) = p := by
    rw [orderOf_pow, hz_ord, hk, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hk_pos]
  have hmem_zk : ∀ u : C, u ^ p = 1 → u ∈ Subgroup.zpowers (z ^ k) := fun u hu ↦ by
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hz u)
    obtain ⟨a', rfl⟩ : (k : ℤ) ∣ a := Int.dvd_of_mul_dvd_mul_right
      (Int.natCast_ne_zero.mpr hp.ne_zero) (by
        rw [mul_comm (k : ℤ) (p : ℤ), ← Nat.cast_mul, ← hk, ← hz_ord]
        exact orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_mul, ha, zpow_natCast, hu]))
    exact Subgroup.mem_zpowers_iff.mpr
      ⟨a', by rw [← ha, ← zpow_natCast, ← zpow_mul, mul_comm (k : ℤ) a']⟩
  exact (Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (hmem_zk x (hx ▸ pow_orderOf_eq_one x)))
    (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hzk_ord])) ▸ hmem_zk y hy

/-- If $G/H$ is cyclic and $M \not\le H$, there exists a prime factor $p \mid [G : H]$ with
$L(H, \{p\}) \le M \sqcup H$. -/
theorem exists_prime_mem_index_primeFactors_cocyclicPrimeLift_le
    {G : Type*} [CommGroup G] [Finite G] {H M : Subgroup G}
    (hH : IsCyclic (G ⧸ H)) (hHM : ¬ M ≤ H) :
    ∃ p ∈ H.index.primeFactors, cocyclicPrimeLift G H {p} ≤ M ⊔ H := by
  let Q : Subgroup (G ⧸ H) := (M ⊔ H).map (QuotientGroup.mk' H)
  have hQ_ne : Q ≠ ⊥ := fun hbot ↦ hHM fun m hm ↦ by
    have hmQ : QuotientGroup.mk' H m ∈ Q := Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left hm)
    rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmQ
    exact hmQ
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd
    (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(Nat.card_pos (α := Q)).ne',
      fun h1 ↦ hQ_ne (Subgroup.card_eq_one.mp h1)⟩).ne'
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd.trans (by
    rw [Subgroup.index_eq_card]; exact Subgroup.card_subgroup_dvd_card Q), Nat.card_pos.ne'⟩,
    fun g hg ↦ ?_⟩
  rw [mem_cocyclicPrimeLift_iff, Finset.prod_singleton] at hg
  have _ : Fact p.Prime := ⟨hp⟩; let _ := Fintype.ofFinite Q
  obtain ⟨q, hq_ord⟩ :=
    exists_prime_orderOf_dvd_card (G := Q) p (by rw [← Nat.card_eq_fintype_card]; exact hp_dvd)
  rcases Subgroup.zpowers_le.mpr q.2 (pow_eq_one_mem_zpowers_of_orderOf_eq hH hp
    (Subgroup.orderOf_coe q ▸ hq_ord)
    (by
      change (QuotientGroup.mk' H g) ^ p = 1
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hg)) with
    ⟨x, hx, hxg⟩
  have hdiff : g * x⁻¹ ∈ H := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' H) (g * x⁻¹) = 1
    rw [map_mul, map_inv, hxg, mul_inv_cancel]
  simpa using Subgroup.mul_mem (M ⊔ H) (Subgroup.mem_sup_right hdiff) hx

/-- If `H` is cocyclic (or `⊤`) and `¬ L ≤ H`, then `cocyclicIdem F G H * subgroupIdem F L = 0`.
-/
theorem cocyclicIdem_mul_subgroupIdem_of_not_le (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] {H L : Subgroup G} (hH : IsCocyclic H ∨ H = ⊤) (hLH : ¬ L ≤ H)
    (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdem F G H * subgroupIdem F L = 0 := by
  have hcyc : IsCyclic (G ⧸ H) := by
    rcases hH with hC | rfl
    · exact hC.isCyclic_quotient
    · exact False.elim (hLH le_top)
  obtain ⟨p, hp_mem, hp_le⟩ :=
    exists_prime_mem_index_primeFactors_cocyclicPrimeLift_le hcyc hLH
  have hH_eq : subgroupIdem F H = subgroupIdem F (cocyclicPrimeLift G H ∅) := by
    congr 1; exact (cocyclicPrimeLift_empty G H).symm
  have hsup_eq : subgroupIdem F (L ⊔ H) =
      subgroupIdem F (cocyclicPrimeLift G H {p} ⊔ (L ⊔ H)) := by
    congr 1; exact (sup_of_le_right hp_le).symm
  calc cocyclicIdem F G H * subgroupIdem F L
      = (cocyclicIdem F G H * subgroupIdem F (cocyclicPrimeLift G H ∅)) *
          subgroupIdem F L := by
          rw [cocyclicIdem_mul_subgroupIdem_primeLift F G H hH ∅ (Finset.empty_subset _) hG]
          simp
    _ = cocyclicIdem F G H * subgroupIdem F (L ⊔ H) := by
          rw [← hH_eq, mul_assoc, subgroupIdem_mul_subgroupIdem F H L hG, sup_comm]
    _ = (cocyclicIdem F G H * subgroupIdem F (cocyclicPrimeLift G H {p})) *
          subgroupIdem F (L ⊔ H) := by
          rw [mul_assoc, subgroupIdem_mul_subgroupIdem F (cocyclicPrimeLift G H {p}) (L ⊔ H) hG,
            ← hsup_eq]
    _ = 0 := by
          rw [cocyclicIdem_mul_subgroupIdem_primeLift F G H hH {p}
            (Finset.singleton_subset_iff.mpr hp_mem) hG]; simp

/-- Distinct cocyclic (or whole-group) idempotents are orthogonal: $e_H e_K = 0$ for $H \ne K$. -/
theorem cocyclicIdem_mul_cocyclicIdem_of_ne (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    {H K : Subgroup G} (hH : IsCocyclic H ∨ H = ⊤) (hK : IsCocyclic K ∨ K = ⊤)
    (hHK : H ≠ K) (hG : (Nat.card G : F) ≠ 0) :
    cocyclicIdem F G H * cocyclicIdem F G K = 0 := by
  have haux : ∀ {A B : Subgroup G}, (IsCocyclic A ∨ A = ⊤) → ¬ B ≤ A →
      cocyclicIdem F G A * cocyclicIdem F G B = 0 := fun {A B} hA hBA ↦ by
    rw [cocyclicIdem_def F G B, Finset.mul_sum]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [mul_smul_comm, cocyclicIdem_mul_subgroupIdem_of_not_le F G hA
      (fun hle ↦ hBA ((le_cocyclicPrimeLift G B T).trans hle)) hG, smul_zero]
  by_cases hKH : K ≤ H
  · rw [mul_comm]; exact haux hK (fun hle ↦ hHK (le_antisymm hle hKH))
  · exact haux hH hKH

/-- For a cocyclic subgroup $H < G$ of a finite abelian $p$-group $G$ ($p$ prime), the cocyclic
idempotent satisfies $e_H = \widehat{H} - \widehat{H^*}$ (`main.tex`, lines 210–211). -/
theorem cocyclicIdem_eq_sub_of_isPGroup (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G} (hH : IsCocyclic H) :
    cocyclicIdem F G H = subgroupIdem F H - subgroupIdem F (cocyclicCover G p H) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := G ⧸ H)).mp (hG.to_quotient H)
  rw [← Subgroup.index_eq_card] at hk
  rcases k with - | r
  · rw [pow_zero] at hk
    exact False.elim (hH.ne_top (Subgroup.index_eq_one.mp hk))
  have hpow : ({p} : Finset ℕ).powerset = {∅, {p}} := by
    ext s; simp [Finset.subset_singleton_iff]
  rw [cocyclicIdem_def, hk, Nat.primeFactors_prime_pow (Nat.succ_ne_zero r) hp, hpow,
    Finset.sum_pair (Finset.singleton_ne_empty p).symm, Finset.card_empty, Finset.card_singleton,
    pow_zero, one_smul, pow_one, neg_one_smul, cocyclicPrimeLift_empty, ← cocyclicCover_def,
    sub_eq_add_neg]

end IdempotentAlgebra

end Papers.arxiv_2201_06366
