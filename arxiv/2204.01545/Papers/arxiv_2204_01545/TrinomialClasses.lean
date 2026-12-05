module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Vincenzo Pallozzi
   Lavorante, "A General Construction of Permutation Polynomials of $\Bbb F_{q^2}$",
   arXiv:2204.01545, https://arxiv.org/abs/2204.01545. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01545.TrinomialLemmas

/-!
# Four Classes of Permutation Trinomials (Section 4.2)

Formalization of Section 4.2 of Hou and Pallozzi Lavorante, *A General Construction of
Permutation Polynomials of $\mathbb{F}_{q^2}$*, under standard Lean axioms:

- **Section 4.2 (`isPermutation_trinomial_class1`, `isPermutation_trinomial_class2`,
  `isPermutation_trinomial_class3`, `IsClass4TableRow`, `trinomial_class4_normal_form`,
  `isPermutation_trinomial_class4_table`)**: the four explicit classes of permutation trinomials
  $X^r h(X^{q - 1})$ over $\mathbb{F}_{q^2}$ obtained from Theorem 2.3 and Section 4.1, including
  all six cases of Table 1 and their normal form modulo $X^{q^2 - 1} - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2204_01545

open Finset Polynomial FiniteField

/-! ### 1. Shared Column-Polynomial Membership and Arithmetic Helpers -/

section ClassHelpers

private lemma add_pow_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (x y : E) : (x + y) ^ q = x ^ q + y ^ q := by
  let _ : Fintype E := Fintype.ofFinite E
  have hp : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
  obtain ⟨n, hcard⟩ := FiniteField.card E (ringChar E)
  obtain ⟨k, _, hqk⟩ := (Nat.dvd_prime_pow hp.out).mp ⟨q, by
    rw [← sq, ← hq, Nat.card_eq_fintype_card, hcard.2]⟩
  rw [hqk]
  exact add_pow_char_pow x y (ringChar E) k

private def qFrobOfCardEqSq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) : E →+* E where
  toFun x := x ^ q
  map_one' := one_pow q
  map_mul' x y := mul_pow x y q
  map_zero' := zero_pow (by have := two_le_of_natCard_eq_sq hq; omega)
  map_add' x y := add_pow_of_natCard_eq_sq hq x y

private lemma add_one_mul_sub_one_eq {q : ℕ} (hq2 : 2 ≤ q) : (q + 1) * (q - 1) = q ^ 2 - 1 := by
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma div_mul_sub_one_eq {q d : ℕ} (hq2 : 2 ≤ q) (hd : d ∣ q + 1) :
    ((q + 1) / d) * (q - 1) = (q ^ 2 - 1) / d := by
  rw [← add_one_mul_sub_one_eq hq2, Nat.div_mul_right_comm hd]

private lemma half_mul_div_add_one {q d : ℕ} (hd : d ∣ q + 1) (h2d : 2 ∣ d) :
    (d / 2) * ((q + 1) / d) = (q + 1) / 2 := by
  apply Nat.mul_right_cancel (by decide : 0 < 2)
  calc (d / 2) * ((q + 1) / d) * 2 = (d / 2 * 2) * ((q + 1) / d) := by ring
    _ = d * ((q + 1) / d) := by rw [Nat.div_mul_cancel h2d]
    _ = q + 1 := by rw [mul_comm, Nat.div_mul_cancel hd]
    _ = (q + 1) / 2 * 2 := (Nat.div_mul_cancel (dvd_trans h2d hd)).symm

private lemma half_mul_div_sq_sub_one {q d : ℕ} (hq2 : 2 ≤ q) (hd : d ∣ q + 1) (h2d : 2 ∣ d) :
    (d / 2) * ((q ^ 2 - 1) / d) = (q ^ 2 - 1) / 2 := by
  have hd_q2 : d ∣ q ^ 2 - 1 := dvd_trans hd ⟨q - 1, (add_one_mul_sub_one_eq hq2).symm⟩
  apply Nat.mul_right_cancel (by decide : 0 < 2)
  calc (d / 2) * ((q ^ 2 - 1) / d) * 2 = (d / 2 * 2) * ((q ^ 2 - 1) / d) := by ring
    _ = d * ((q ^ 2 - 1) / d) := by rw [Nat.div_mul_cancel h2d]
    _ = q ^ 2 - 1 := by rw [mul_comm, Nat.div_mul_cancel hd_q2]
    _ = (q ^ 2 - 1) / 2 * 2 := (Nat.div_mul_cancel (dvd_trans h2d hd_q2)).symm

private lemma exists_primRoot_of_dvd_card_sub_one {E : Type*} [Field E] [Finite E] {m : ℕ}
    (hm0 : m ≠ 0) (hm : m ∣ Nat.card E - 1) : ∃ ζ : E, IsPrimitiveRoot ζ m := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard_pos : 1 < Nat.card E := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf (g : E) = Nat.card E - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hk_dvd : (Nat.card E - 1) / m ∣ Nat.card E - 1 := Nat.div_dvd_of_dvd hm
  have hk_div : (Nat.card E - 1) / ((Nat.card E - 1) / m) = m := Nat.div_div_self hm (by omega)
  have hk0 : (Nat.card E - 1) / m ≠ 0 := fun h0 ↦ by rw [h0] at hk_div; omega
  refine ⟨(g : E) ^ ((Nat.card E - 1) / m), ?_⟩
  have hpr := (IsPrimitiveRoot.iff_orderOf.mpr hord).pow_of_dvd hk0 hk_dvd
  rwa [hk_div] at hpr

private lemma exists_primRoot_of_dvd_add_one {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) : ∃ ε : E, IsPrimitiveRoot ε d :=
  exists_primRoot_of_dvd_card_sub_one (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)).ne'
    (dvd_trans hd (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq))

private lemma eps_pow_q_eq_inv {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) : ε ^ q = ε⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← pow_succ ε q, eps_pow_add_one hd hε])).symm

private lemma eps_zpow_eq_of_zmod {E : Type*} [Field E] [Finite E] {d : ℕ}
    {ε : E} (hε : IsPrimitiveRoot ε d) {a b : ℤ}
    (hab : (a : ZMod d) = (b : ZMod d)) : ε ^ a = ε ^ b :=
  eps_zpow_mod_d hε (by rw [Int.cast_sub, hab, sub_self])

private lemma zmod_intCast_eq_of_dvd {d : ℕ} {a b : ℤ} (hdvd : (d : ℤ) ∣ a - b) :
    (a : ZMod d) = (b : ZMod d) :=
  sub_eq_zero.mp (by rw [← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd)

private lemma natCast_q_mod_d {q d : ℕ} (hd : d ∣ q + 1) : ((q : ℤ) : ZMod d) = -1 := by
  rw [show (-1 : ZMod d) = ((-1 : ℤ) : ZMod d) from by push_cast; rfl]
  refine zmod_intCast_eq_of_dvd (a := (q : ℤ)) (b := -1) ?_
  rcases hd with ⟨m, hm⟩; refine ⟨m, ?_⟩
  have : (q : ℤ) + 1 = (d : ℤ) * (m : ℤ) := by exact_mod_cast hm
  linarith

private lemma cosetIndexPoly_trinomial_case2_comp {E : Type*} [CommRing E] {q d : ℕ}
    (hq2 : 2 ≤ q) (hd : d ∣ q + 1) {i₁ i₂ : Fin ((q + 1) / d)} (hi₁ : i₁.1 = 0)
    (hi₂ : 0 < i₂.1) {j₁ : Fin d} (hj₁ : 0 < j₁.1) (j₂ : Fin d) (a b : E) (r : ℕ) :
    cosetIndexPoly q d (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) =
      1 + C a * X ^ (j₁.1 * ((q + 1) / d)) + C b * X ^ (i₂.1 + j₂.1 * ((q + 1) / d)) ∧
    X ^ r * (cosetIndexPoly q d (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂)).comp (X ^ (q - 1)) =
      X ^ r * (1 + C a * X ^ (j₁.1 * ((q ^ 2 - 1) / d)) +
        C b * X ^ ((q - 1) * (i₂.1 + j₂.1 * ((q + 1) / d)))) := by
  have hi_ne : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ by
    have := congrArg (fun p : Fin ((q + 1) / d) × Fin d ↦ p.1.1) h; dsimp only at this; omega
  have hh := cosetIndexPoly_trinomialCoeffMatrix (fun h ↦ hj₁.ne' (congrArg Prod.snd h))
    (fun h ↦ hi₂.ne' (congrArg Prod.fst h)) hi_ne a b
  rw [hi₁, zero_add] at hh; refine ⟨hh, ?_⟩
  rw [hh, add_comp, add_comp, one_comp, mul_comp, mul_comp, C_comp, C_comp, X_pow_comp,
    X_pow_comp, ← pow_mul, ← pow_mul]
  congr 4; rw [mul_comm (q - 1), mul_assoc, div_mul_sub_one_eq hq2 hd]

private lemma const_mem_cosetPolyClass_zero {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    (σ : E →+* E) (k : ZMod d) {c lam : E} (hc : c ≠ 0) (hrev : σ c = lam * c) :
    (C c : E[X]) ∈ cosetPolyClass q d ε σ k 0 0 lam := by
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hm_pos : 0 < (q + 1) / d :=
    Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hmd; omega
  refine ⟨hm_pos, Or.inl rfl, ?_⟩; rw [ite_eq_left rfl]
  refine ⟨C_ne_zero.mpr hc, natDegree_C c, ?_, ?_⟩
  · ext n; rw [coeff_mapReverse, natDegree_C, coeff_C_mul]
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [hrev]
    · rw [ite_eq_right (by omega), coeff_C, ite_eq_right hn', mul_zero]
  · rw [isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k]
    intro x _; rw [eval_C]; exact hc

private lemma binomial_mem_cosetPolyClass_zero {E : Type*} [Field E] {q d : ℕ} (ε : E)
    (σ : E →+* E) (k : ZMod d) {i₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    {c₀ c₁ lam : E} (_hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hrev0 : σ c₁ = lam * c₀) (hrev1 : σ c₀ = lam * c₁)
    (hcop : IsCoprime (C c₀ + C c₁ * X ^ i₂ : E[X]) (X ^ ((q + 1) / d) - C (ε ^ k.val))) :
    (C c₀ + C c₁ * X ^ i₂ : E[X]) ∈ cosetPolyClass q d ε σ k i₂ 0 lam := by
  let L : E[X] := C c₀ + C c₁ * X ^ i₂
  have hdeg : L.natDegree = i₂ := by
    dsimp only [L]; rw [natDegree_add_eq_right_of_natDegree_lt (by
      rw [natDegree_C, natDegree_C_mul_X_pow i₂ c₁ hc₁]; exact hi₂_pos),
      natDegree_C_mul_X_pow i₂ c₁ hc₁]
  have hne : L ≠ 0 := fun h0 ↦ hi₂_pos.ne' (by rw [← hdeg, h0, natDegree_zero])
  refine ⟨by omega, Or.inl rfl, ?_⟩; rw [ite_eq_left rfl]
  refine ⟨hne, hdeg, ?_, hcop⟩
  ext n; rw [coeff_mapReverse, hdeg, coeff_C_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, hi₂_pos.ne', hi₂_pos.ne, ↓reduceIte,
      zero_add, add_zero, hrev0]
  · rcases eq_or_ne n i₂ with rfl | hni₂
    · rw [ite_eq_left le_rfl, Nat.sub_self]
      simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, hn0, hn0.symm, ↓reduceIte,
        add_zero, zero_add, hrev1]
    · rcases le_or_gt n i₂ with hle | hgt
      · rw [ite_eq_left hle]
        simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, hn0, hni₂,
          show i₂ - n ≠ 0 by omega, show i₂ - n ≠ i₂ by omega, ↓reduceIte, add_zero, map_zero,
          mul_zero]
      · rw [ite_eq_right hgt.not_ge]
        simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, hn0, hni₂, ↓reduceIte, add_zero,
          mul_zero]

private lemma trinomial_deg2_mem_cosetPolyClass_tau0 {E : Type*} [Field E] {q d : ℕ}
    (hm3 : (q + 1) / d = 3) {ε : E} {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    (k : ZMod d) {c₁ c₂ : E} (hc₂_pow : c₂ ^ (q + 1) = 1) (hc₁_rev : σ c₁ = c₂ ^ q * c₁)
    (hcop : IsCoprime (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) (X ^ 3 - C (ε ^ k.val))) :
    (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 0 (c₂ ^ q) := by
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.succ_ne_zero q)] at hc₂_pow; exact zero_ne_one hc₂_pow
  let L : E[X] := 1 + C c₁ * X + C c₂ * X ^ 2
  have hdeg : L.natDegree = 2 := by dsimp only [L]; rw [← pow_one X]; compute_degree!
  have hne : L ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  refine ⟨by omega, Or.inl rfl, ?_⟩; rw [ite_eq_left rfl]
  change L ∈ cosetPolyClassZero q d ε σ k 2 (c₂ ^ q)
  rw [mem_cosetPolyClassZero_iff, hm3]
  refine ⟨hne, hdeg, ?_, hcop⟩
  ext n; rw [coeff_mapReverse, hdeg, coeff_C_mul]; dsimp only [L]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [coeff_one, coeff_X, hσ]
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [coeff_one, hc₁_rev]
    · rcases eq_or_ne n 2 with rfl | hn2
      · simp [coeff_one, coeff_X, ← pow_succ, hc₂_pow]
      · rw [ite_eq_right (by omega)]; simp [coeff_one, coeff_X, hn0, hn1.symm, hn2]

private lemma trinomial_deg2_mem_cosetPolyClass_tau1 {E : Type*} [Field E] {q d : ℕ}
    (hm3 : (q + 1) / d = 3) {ε : E} {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    (k : ZMod d) {c₁ c₂ : E} (hc₁_pow : c₁ ^ (q + 1) = 1) (hc₂_ne : c₂ ≠ 0)
    (hc₂_rev : σ c₂ = c₁ ^ q * ε ^ k.val * c₂)
    (hcop : IsCoprime (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) (X ^ 3 - C (ε ^ k.val))) :
    (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 1 (c₁ ^ q) := by
  refine ⟨by omega, Or.inr ⟨by omega, by omega⟩, ?_⟩
  rw [ite_eq_right one_ne_zero, mem_cosetPolyClassPos_iff, hm3]
  let P : E[X] := 1 + C c₁ * X; let Q : E[X] := C c₂
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.succ_ne_zero q)] at hc₁_pow; exact zero_ne_one hc₁_pow
  have hPdeg : P.natDegree = 1 := by dsimp only [P]; rw [← pow_one X]; compute_degree!
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPdeg; omega
  refine ⟨hcop, P, Q, hP0, C_ne_zero.mpr hc₂_ne, ?_, hPdeg, ?_, natDegree_C c₂, ?_⟩
  · dsimp only [P, Q]; ring
  · ext n; rw [coeff_mapReverse, hPdeg, coeff_C_mul]; dsimp only [P]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [coeff_one, coeff_X, hσ]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [coeff_one, coeff_X, ← pow_succ, hc₁_pow]
      · rw [ite_eq_right (by omega)]; simp [coeff_one, coeff_X, hn0, hn1.symm]
  · ext n; rw [coeff_mapReverse, natDegree_C, coeff_C_mul]; dsimp only [Q]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hc₂_rev]
    · rw [ite_eq_right (by omega)]; simp [coeff_C, hn0]

private lemma trinomial_deg2_mem_cosetPolyClass_tau2 {E : Type*} [Field E] {q d : ℕ}
    (hm3 : (q + 1) / d = 3) {ε : E} (σ : E →+* E) (k : ZMod d) {c₁ c₂ : E}
    (hc₂_ne : c₂ ≠ 0) (hc₂_rev : σ c₂ = ε ^ k.val * c₁) (hc₁_rev : σ c₁ = ε ^ k.val * c₂)
    (hcop : IsCoprime (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) (X ^ 3 - C (ε ^ k.val))) :
    (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 2 1 := by
  refine ⟨by omega, Or.inr ⟨by omega, by omega⟩, ?_⟩
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), mem_cosetPolyClassPos_iff, hm3]
  let P : E[X] := 1; let Q : E[X] := C c₁ + C c₂ * X
  have hQdeg : Q.natDegree = 1 := by dsimp only [Q]; rw [← pow_one X]; compute_degree!
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQdeg; omega
  refine ⟨hcop, P, Q, one_ne_zero, hQ0, ?_, natDegree_one, ?_, hQdeg, ?_⟩
  · dsimp only [P, Q]; ring
  · dsimp only [P]; rw [← C_1, mapReverse_C, map_one, C_1, mul_one]
  · ext n; rw [coeff_mapReverse, hQdeg, coeff_C_mul, one_mul]; dsimp only [Q]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hc₂_rev]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [hc₁_rev]
      · rw [ite_eq_right (by omega)]; simp [coeff_C, coeff_X, hn0, hn1.symm]

private lemma mem_cosetOfUnity_of_pow_div_eq {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) (π_k : ZMod d) {lam_k : E}
    (hm : lam_k ^ ((q + 1) / d) = ε ^ π_k.val) : lam_k ∈ cosetOfUnity (q + 1) d ε π_k := by
  refine ⟨?_, hm⟩
  rw [← Nat.div_mul_cancel hd, pow_mul, hm, ← pow_mul, mul_comm π_k.val d, pow_mul,
    hε.pow_eq_one, one_pow]

private lemma eps_neg_zpow_mul_inv_eq {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) (j₂ : ℕ) (k : ZMod d) :
    ((ε ^ (j₂ * k.val)) ^ ((q + 1) / d))⁻¹ =
      ε ^ (-((j₂ : ℤ) * (k.val : ℤ) * (((q + 1) / d : ℕ) : ℤ))) := by
  have hε_ne : ε ≠ 0 := hε.ne_zero (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)).ne'
  rw [← pow_mul, ← zpow_natCast ε, ← zpow_neg]; push_cast; rfl

end ClassHelpers

/-! ### 2. Section 4.2: Four Classes of Permutation Trinomials -/

section FourClasses

/-- **Section 4.2, Class 1** (Case 2.1, Lemma 4.1 (ii)): under Class 1 parameters
($d \mid q + 1$, $0 < i_2 < (q + 1) / d$, $2 \mid d$, $0 \le j_2 < d$, $a^{q - 1} = -1$,
$((1 - a) / b)^{q + 1} = 1$, $\gcd(1 + a X^{(q+1)/2} + b X^{i_2 + j_2(q+1)/d}, X^{q+1} - 1) = 1$,
$\gcd(r, q - 1) = 1$, $\gcd(r - i_2, (q + 1) / d) = 1$,
$((1 + a)/(1 - a))^{(q+1)/d} = \varepsilon^v$, and
$k \mapsto (-j_2 (q+1)/d + r - i_2) k + \delta(k) v$ bijective on $\mathbb{Z} / d \mathbb{Z}$),
$X^r (1 + a X^{(q^2 - 1)/2} + b X^{(q - 1)(i_2 + j_2(q + 1)/d)})$ permutes $E$. -/
theorem isPermutation_trinomial_class1 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1)
    {ε : E} (hε : IsPrimitiveRoot ε d)
    {i₂ j₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    (h2d : 2 ∣ d) (hj₂_lt : j₂ < d)
    {a b : E} (_ha : a ≠ 0) (hb : b ≠ 0)
    (ha_q : a ^ (q - 1) = -1) (h1b : ((1 - a) / b) ^ (q + 1) = 1)
    (hcop_h : IsCoprime
      (1 + C a * X ^ ((q + 1) / 2) + C b * X ^ (i₂ + j₂ * ((q + 1) / d)) : E[X])
      (X ^ (q + 1) - 1))
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    (hcop_e : Int.gcd ((r : ℤ) - (i₂ : ℤ)) ((q + 1) / d) = 1)
    {v : ZMod d} (hv : ((1 + a) / (1 - a)) ^ ((q + 1) / d) = ε ^ v.val)
    (hbij : Function.Bijective
      (fun k : ZMod d ↦
        (-((j₂ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d)) + ((r : ZMod d) - (i₂ : ZMod d))) * k +
          (if k.val % 2 = 0 then (0 : ZMod d) else 1) * v)) :
    (X ^ r * (1 + C a * X ^ ((q ^ 2 - 1) / 2) +
      C b * X ^ ((q - 1) * (i₂ + j₂ * ((q + 1) / d))))).IsPermutation := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hm_pos : 0 < (q + 1) / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmd; omega
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq (odd_of_even_dvd_add_one hd h2d)
  have hε_half : ε ^ (d / 2) = -1 := eps_half_eq_neg_one hd_pos h2d hε
  have haq_neg : a ^ q = -a := by rw [show q = 1 + (q - 1) by omega, pow_add, pow_one, ha_q]; ring
  have h1_sub_ne : 1 - a ≠ 0 := fun h0 ↦ h2_ne (by
    have ha1 : a = 1 := (sub_eq_zero.mp h0).symm
    have h1 : (1 : E) = -1 := by simpa [ha1] using ha_q
    linear_combination h1)
  have h1_add_ne : 1 + a ≠ 0 := fun h0 ↦ h2_ne (by
    have ha1 : a = -1 := eq_neg_of_add_eq_zero_right h0
    have hq_even : Even (q - 1) := by
      obtain ⟨m, hm⟩ := odd_of_even_dvd_add_one hd h2d; exact ⟨m, by omega⟩
    rw [ha1, hq_even.neg_one_pow] at ha_q; linear_combination ha_q)
  let σ : E →+* E := qFrobOfCardEqSq hq
  have hσ : ∀ x : E, σ x = x ^ q := fun _ ↦ rfl
  obtain ⟨u, hu⟩ := exists_eps_pow_of_pow_eq_one hd_pos hε (by rw [← pow_mul, hmd, h1b])
  let j₁_fin : Fin d := ⟨d / 2, Nat.div_lt_self hd_pos (by decide)⟩
  have hj₁_pos : 0 < j₁_fin.1 := Nat.div_pos (Nat.le_of_dvd hd_pos h2d) (by decide)
  let A := trinomialCoeffMatrix q d a b ⟨0, hm_pos⟩ j₁_fin ⟨i₂, hi₂_lt⟩ ⟨j₂, hj₂_lt⟩
  obtain ⟨hh_eq, hcomp_eq⟩ := cosetIndexPoly_trinomial_case2_comp hq2 hd
    (i₁ := ⟨0, hm_pos⟩) (i₂ := ⟨i₂, hi₂_lt⟩) rfl hi₂_pos (j₁ := j₁_fin) hj₁_pos ⟨j₂, hj₂_lt⟩ a b r
  rw [half_mul_div_add_one hd h2d] at hh_eq; rw [half_mul_div_sq_sub_one hq2 hd h2d] at hcomp_eq
  have hcop_col :=
    (forall_isCoprime_cosetColPoly_iff_isCoprime_X_pow_add_one_sub_one hq hd hε A).mpr
      (by rwa [hh_eq])
  let π : ZMod d → ZMod d := fun k ↦
    -((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) +
      (if k.val % 2 = 0 then (0 : ZMod d) else 1) * v + u
  let lam : ZMod d → E := fun k ↦ (1 - a * (-1 : E) ^ k.val) / (b * ε ^ (j₂ * k.val))
  let L : ZMod d → E[X] := fun k ↦ C (1 + a * (-1 : E) ^ k.val) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂
  have hCk_eq (k : ZMod d) : cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ = L k := by
    rw [cosetColPoly_trinomialCoeffMatrix_case2 ε a b rfl hi₂_pos hj₁_pos ⟨j₂, hj₂_lt⟩
      ⟨k.val, val_lt_of_dvd_add_one hd k⟩]
    dsimp only [L, j₁_fin]; congr 3; rw [pow_mul, hε_half]
  rw [← hcomp_eq]
  refine ((isPermutation_cosetIndexPoly_iff hq hd hε hσ hr A).mpr
    ⟨fun _ ↦ 0, fun _ ↦ i₂, fun _ ↦ 0, π, lam, L, fun k ↦ ?_, hcop_r,
      fun _ ↦ by simpa using hcop_e, ?_⟩).1
  · have hlam_mem : lam k ∈ cosetOfUnity (q + 1) d ε (π k) := by
      refine mem_cosetOfUnity_of_pow_div_eq hd hε (π k) ?_
      dsimp only [lam, π]; rw [div_pow, mul_pow, div_eq_mul_inv, mul_inv,
        eps_neg_zpow_mul_inv_eq hd hε j₂ k]
      by_cases hk : k.val % 2 = 0
      · simp only [hk, ↓reduceIte, zero_mul, add_zero]
        have hk_even : (-1 : E) ^ k.val = 1 := by
          rcases Nat.dvd_of_mod_eq_zero hk with ⟨m, hm⟩; rw [hm, pow_mul, neg_one_sq, one_pow]
        have hu' : ((1 - a) ^ ((q + 1) / d)) * (b ^ ((q + 1) / d))⁻¹ = ε ^ u.val := by
          rw [← div_eq_mul_inv, ← div_pow]; exact hu
        rw [hk_even, mul_one, ← mul_assoc, hu', ← zpow_natCast ε u.val, mul_comm (ε ^ _),
          ← zpow_add₀ hε_ne, ← zpow_natCast ε]
        refine eps_zpow_eq_of_zmod hε ?_
        simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val]
        ring
      · simp only [hk, ↓reduceIte, one_mul]
        rw [(Nat.not_even_iff_odd.mp fun hev ↦ hk (Nat.even_iff.mp hev)).neg_one_pow,
          mul_neg, mul_one, sub_neg_eq_add]
        have huv' : (1 + a) ^ ((q + 1) / d) * (b ^ ((q + 1) / d))⁻¹ = ε ^ u.val * ε ^ v.val := by
          rw [← div_eq_mul_inv, ← div_pow,
            show (1 + a) / b = ((1 - a) / b) * ((1 + a) / (1 - a)) by field_simp [hb, h1_sub_ne],
            mul_pow, hu, hv]
        rw [← mul_assoc, huv', ← zpow_natCast ε u.val, ← zpow_natCast ε v.val,
          ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne, ← zpow_natCast ε]
        refine eps_zpow_eq_of_zmod hε ?_
        simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val]
        ring
    have hc₀_ne : 1 + a * (-1 : E) ^ k.val ≠ 0 := by
      rcases neg_one_pow_eq_or (R := E) k.val with h1 | hm1
      · rw [h1]; simpa using h1_add_ne
      · rw [hm1]; simpa [← sub_eq_add_neg] using h1_sub_ne
    have hL_mem : L k ∈ cosetPolyClass q d ε σ k i₂ 0 (lam k) := by
      have hcopL : IsCoprime (L k) (X ^ ((q + 1) / d) - C (ε ^ k.val)) := (hCk_eq k) ▸ hcop_col k
      have hq_eq_sub : (1 + a * (-1 : E) ^ k.val) ^ q = 1 - a * (-1 : E) ^ k.val := by
        rw [← hσ, map_add, map_one, map_mul, map_pow, map_neg, map_one, hσ a, haq_neg]; ring
      have hq_eq_add : (1 - a * (-1 : E) ^ k.val) ^ q = 1 + a * (-1 : E) ^ k.val := by
        rw [← hσ, map_sub, map_one, map_mul, map_pow, map_neg, map_one, hσ a, haq_neg]; ring
      have hq1_num : (1 - a * (-1 : E) ^ k.val) ^ (q + 1) = b ^ (q + 1) := by
        have h1 := hlam_mem.1; dsimp only [lam] at h1
        rw [div_pow, mul_pow, show (ε ^ (j₂ * k.val)) ^ (q + 1) = 1 by
          rw [← pow_mul, mul_comm (j₂ * k.val), pow_mul, eps_pow_add_one hd hε, one_pow],
          mul_one, div_eq_one_iff_eq (pow_ne_zero _ hb)] at h1
        exact h1
      refine binomial_mem_cosetPolyClass_zero ε σ k hi₂_pos hi₂_lt hc₀_ne
        (mul_ne_zero hb (pow_ne_zero _ hε_ne)) ?_ ?_ hcopL
      · dsimp only [lam]
        rw [hσ, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hb (pow_ne_zero _ hε_ne)),
          ← pow_succ (b * ε ^ (j₂ * k.val)) q, mul_pow,
          show (ε ^ (j₂ * k.val)) ^ (q + 1) = 1 by
            rw [← pow_mul, mul_comm (j₂ * k.val), pow_mul, eps_pow_add_one hd hε, one_pow],
          mul_one, ← hq1_num, pow_succ, hq_eq_add]; ring
      · dsimp only [lam]
        rw [hσ, hq_eq_sub, div_mul_cancel₀ _ (mul_ne_zero hb (pow_ne_zero _ hε_ne))]
    exact ⟨by simpa using hi₂_lt, hlam_mem, hL_mem, by simpa using hCk_eq k⟩
  · convert (Equiv.addRight u).bijective.comp hbij using 1
    funext k; dsimp only [Function.comp_apply, Equiv.coe_addRight, π]; push_cast; ring

/-- **Section 4.2, Class 2** (Case 2.2, Lemma 4.3 (i)): under Class 2 parameters ($d \mid q + 1$,
$0 < i_2 < (q + 1) / d$, $2 \mid d$, $0 \le j_2 < d$, $a = -1$,
$(2 / b)^{(q + 1) / d} = \varepsilon^\theta$,
$\gcd(1 - X^{(q + 1) / 2} + b X^{i_2 + j_2 (q + 1) / d}, X^{q + 1} - 1) = 1$,
$\gcd(r, q - 1) = 1$, $\gcd(r - i_2, (q + 1) / d) = \gcd(r - 2 i_2, (q + 1) / d) = 1$, and the
parity-piecewise map bijective on $\mathbb{Z} / d \mathbb{Z}$),
$X^r (1 - X^{(q^2 - 1)/2} + b X^{(q - 1)(i_2 + j_2(q + 1)/d)})$ permutes $E$. -/
theorem isPermutation_trinomial_class2 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1)
    {ε : E} (hε : IsPrimitiveRoot ε d)
    {i₂ j₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    (h2d : 2 ∣ d) (hj₂_lt : j₂ < d)
    {b : E} (hb : b ≠ 0)
    {θ : ZMod d} (hθ : ((2 : E) / b) ^ ((q + 1) / d) = ε ^ θ.val)
    (hcop_h : IsCoprime
      (1 - X ^ ((q + 1) / 2) + C b * X ^ (i₂ + j₂ * ((q + 1) / d)) : E[X])
      (X ^ (q + 1) - 1))
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    (hcop_e1 : Int.gcd ((r : ℤ) - (i₂ : ℤ)) ((q + 1) / d) = 1)
    (hcop_e2 : Int.gcd ((r : ℤ) - 2 * (i₂ : ℤ)) ((q + 1) / d) = 1)
    (hbij : Function.Bijective
      (fun k : ZMod d ↦
        if k.val % 2 = 0 then
          (-2 * (j₂ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d) +
            ((r : ZMod d) - 2 * (i₂ : ZMod d))) * k + 2 * θ
        else
          (-((j₂ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d)) +
            ((r : ZMod d) - (i₂ : ZMod d))) * k + θ)) :
    (X ^ r * (1 - X ^ ((q ^ 2 - 1) / 2) +
      C b * X ^ ((q - 1) * (i₂ + j₂ * ((q + 1) / d))))).IsPermutation := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hm_pos : 0 < (q + 1) / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmd; omega
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq (odd_of_even_dvd_add_one hd h2d)
  have hε_half : ε ^ (d / 2) = -1 := eps_half_eq_neg_one hd_pos h2d hε
  have h2q1 : (2 : E) ^ (q - 1) = 1 := mul_right_cancel₀ h2_ne (by
    rw [← pow_succ, show q - 1 + 1 = q by omega, one_mul,
      show (2 : E) = 1 + 1 by norm_num, add_pow_of_natCard_eq_sq hq, one_pow])
  have h2b_q1 : ((2 : E) / b) ^ (q + 1) = 1 := by
    rw [← hmd, pow_mul, hθ, ← pow_mul, mul_comm θ.val d, pow_mul, hε.pow_eq_one, one_pow]
  have hq_mod : ((q : ℤ) : ZMod d) = -1 := natCast_q_mod_d hd
  let σ : E →+* E := qFrobOfCardEqSq hq
  have hσ : ∀ x : E, σ x = x ^ q := fun _ ↦ rfl
  let j₁_fin : Fin d := ⟨d / 2, Nat.div_lt_self hd_pos (by decide)⟩
  have hj₁_pos : 0 < j₁_fin.1 := Nat.div_pos (Nat.le_of_dvd hd_pos h2d) (by decide)
  let A := trinomialCoeffMatrix q d (-1) b ⟨0, hm_pos⟩ j₁_fin ⟨i₂, hi₂_lt⟩ ⟨j₂, hj₂_lt⟩
  obtain ⟨hh_eq, hcomp_eq⟩ := cosetIndexPoly_trinomial_case2_comp hq2 hd
    (i₁ := ⟨0, hm_pos⟩) (i₂ := ⟨i₂, hi₂_lt⟩) rfl hi₂_pos (j₁ := j₁_fin) hj₁_pos
    ⟨j₂, hj₂_lt⟩ (-1) b r
  rw [half_mul_div_add_one hd h2d, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at hh_eq
  rw [half_mul_div_sq_sub_one hq2 hd h2d, map_neg, map_one, neg_one_mul,
    ← sub_eq_add_neg] at hcomp_eq
  have hcop_col :=
    (forall_isCoprime_cosetColPoly_iff_isCoprime_X_pow_add_one_sub_one hq hd hε A).mpr
      (by rwa [hh_eq])
  let s : ZMod d → ℕ := fun k ↦ if k.val % 2 = 0 then i₂ else 0
  let t : ZMod d → ℕ := fun k ↦ if k.val % 2 = 0 then 0 else i₂
  let π : ZMod d → ZMod d := fun k ↦
    if k.val % 2 = 0 then -2 * ((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + 2 * θ
    else -((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + θ
  let lam : ZMod d → E := fun k ↦
    if k.val % 2 = 0 then (b * ε ^ (j₂ * k.val)) ^ (q - 1) else (2 : E) / (b * ε ^ (j₂ * k.val))
  let L : ZMod d → E[X] := fun k ↦
    if k.val % 2 = 0 then C (b * ε ^ (j₂ * k.val))
    else C (2 : E) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂
  have hCk_eq (k : ZMod d) :
      cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ = X ^ s k * L k := by
    rw [cosetColPoly_trinomialCoeffMatrix_case2 ε (-1) b rfl hi₂_pos hj₁_pos ⟨j₂, hj₂_lt⟩
      ⟨k.val, val_lt_of_dvd_add_one hd k⟩]; dsimp only [j₁_fin, s, L]; rw [pow_mul, hε_half]
    split_ifs with hk
    · rcases Nat.dvd_of_mod_eq_zero hk with ⟨m, hm⟩
      rw [hm, pow_mul, neg_one_sq, one_pow, show (1 + -1 * (1 : E)) = 0 by ring, C_0, zero_add]
      ring
    · rw [(Nat.not_even_iff_odd.mp fun hev ↦ hk (Nat.even_iff.mp hev)).neg_one_pow,
        pow_zero, one_mul, show (1 + -1 * (-1 : E)) = 2 by ring]
  rw [← hcomp_eq]
  refine ((isPermutation_cosetIndexPoly_iff hq hd hε hσ hr A).mpr
    ⟨s, t, fun _ ↦ 0, π, lam, L, fun k ↦ ?_, hcop_r, fun k ↦ ?_, ?_⟩).1
  · by_cases hk : k.val % 2 = 0
    · have hlam_mem : lam k ∈ cosetOfUnity (q + 1) d ε (π k) := by
        refine mem_cosetOfUnity_of_pow_div_eq hd hε (π k) ?_
        simp only [lam, π, hk, ↓reduceIte]
        rw [← pow_mul _ (q - 1) ((q + 1) / d), q_sub_one_mul_div_eq hq2 hd, mul_pow,
          ← pow_mul ε, ← zpow_natCast ε (j₂ * k.val * ((q ^ 2 - 1) / d))]
        have hb_pow : b ^ ((q ^ 2 - 1) / d) = ε ^ (2 * (θ.val : ℤ)) := by
          have h1 := congrArg (fun z : E ↦ (z ^ (q - 1))⁻¹) hθ
          rw [div_pow, div_pow, ← pow_mul 2, mul_comm ((q + 1) / d) (q - 1), pow_mul 2, h2q1,
            one_pow, one_div, inv_inv, ← pow_mul b, mul_comm ((q + 1) / d) (q - 1),
            q_sub_one_mul_div_eq hq2 hd, eps_pow_sub_one_eq_zpow hq hd hε θ, ← zpow_neg] at h1
          convert h1 using 2; ring
        rw [hb_pow, ← zpow_add₀ hε_ne, ← zpow_natCast ε]
        refine eps_zpow_eq_of_zmod hε ?_
        rw [show ((q ^ 2 - 1) / d : ℕ) = (q - 1) * ((q + 1) / d) by
          rw [mul_comm, div_mul_sub_one_eq hq2 hd]]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
          ZMod.natCast_zmod_val]
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
          show (q : ZMod d) = -1 by simpa using hq_mod]
        ring
      have hL_mem : L k ∈ cosetPolyClass q d ε σ k (t k) 0 (lam k) := by
        simp only [t, L, lam, hk, ↓reduceIte]
        refine const_mem_cosetPolyClass_zero hq hd hε σ k (mul_ne_zero hb (pow_ne_zero _ hε_ne)) ?_
        rw [hσ, ← pow_succ _ (q - 1), show q - 1 + 1 = q by omega]
      exact ⟨by simp only [s, t, hk, ↓reduceIte]; omega, hlam_mem, hL_mem, hCk_eq k⟩
    · have hlam_mem : lam k ∈ cosetOfUnity (q + 1) d ε (π k) := by
        refine mem_cosetOfUnity_of_pow_div_eq hd hε (π k) ?_
        simp only [lam, π, hk, ↓reduceIte]
        rw [show (2 : E) / (b * ε ^ (j₂ * k.val)) = ((2 : E) / b) * (ε ^ (j₂ * k.val))⁻¹ by
            field_simp [hb, hε_ne],
          mul_pow, hθ, inv_pow, eps_neg_zpow_mul_inv_eq hd hε j₂ k,
          ← zpow_natCast ε θ.val, ← zpow_add₀ hε_ne, ← zpow_natCast ε]
        refine eps_zpow_eq_of_zmod hε ?_
        simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val]
        ring
      have hL_mem : L k ∈ cosetPolyClass q d ε σ k (t k) 0 (lam k) := by
        simp only [t, L, lam, hk, ↓reduceIte]
        have hLk_eq : C (2 : E) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ =
            cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ := by
          rw [hCk_eq k]; simp only [s, L, hk, ↓reduceIte, pow_zero, one_mul]
        refine binomial_mem_cosetPolyClass_zero ε σ k hi₂_pos hi₂_lt h2_ne
          (mul_ne_zero hb (pow_ne_zero _ hε_ne)) ?_ ?_ (hLk_eq ▸ hcop_col k)
        · rw [hσ, div_mul_eq_mul_div,
            eq_div_iff (mul_ne_zero hb (pow_ne_zero _ hε_ne)),
            ← pow_succ (b * ε ^ (j₂ * k.val)) q, mul_pow,
            show (ε ^ (j₂ * k.val)) ^ (q + 1) = 1 by
              rw [← pow_mul, mul_comm (j₂ * k.val), pow_mul, eps_pow_add_one hd hε, one_pow],
            mul_one]
          have hb_q1 : b ^ (q + 1) = (2 : E) ^ (q + 1) := by
            rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)] at h2b_q1; exact h2b_q1.symm
          rw [hb_q1, show q + 1 = 2 + (q - 1) by omega, pow_add, h2q1, mul_one, sq]
        · rw [hσ, show (2 : E) ^ q = 2 by
            rw [show q = 1 + (q - 1) by omega, pow_add, pow_one, h2q1, mul_one],
            div_mul_cancel₀ _ (mul_ne_zero hb (pow_ne_zero _ hε_ne))]
      exact ⟨by simp only [s, t, hk, ↓reduceIte]; omega, hlam_mem, hL_mem, hCk_eq k⟩
  · dsimp only [s, t]; split_ifs
    · push_cast; simpa [sub_eq_add_neg, add_assoc] using hcop_e2
    · push_cast; simpa using hcop_e1
  · convert hbij using 1; funext k; dsimp only [s, t, π]; split_ifs <;> (push_cast; ring)

/-- **Section 4.2, Class 3** (Case 2.2, Lemma 4.3 (ii)): under Class 3 parameters ($d \mid q + 1$,
$0 < i_2 < (q + 1) / d$, $3 \mid d$, $j_1 \in \{d / 3, 2 d / 3\}$, $0 \le j_2 < d$, $a = -1$,
$((1 - \varepsilon^{j_1}) / b)^{(q + 1) / d} = \varepsilon^\eta$,
$\gcd(1 - X^{j_1 (q + 1) / d} + b X^{i_2 + j_2 (q + 1) / d}, X^{q + 1} - 1) = 1$,
$\gcd(r, q - 1) = 1$, $\gcd(r - i_2, (q + 1) / d) = \gcd(r - 2 i_2, (q + 1) / d) = 1$, and the
mod-3 piecewise map bijective on $\mathbb{Z} / d \mathbb{Z}$),
$X^r (1 - X^{j_1 (q^2 - 1) / d} + b X^{(q - 1)(i_2 + j_2 (q + 1) / d)})$ permutes $E$. -/
theorem isPermutation_trinomial_class3 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1)
    {ε : E} (hε : IsPrimitiveRoot ε d)
    {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    (h3d : 3 ∣ d) (hj₁ : j₁ = d / 3 ∨ j₁ = 2 * d / 3) (hj₂_lt : j₂ < d)
    {b : E} (hb : b ≠ 0)
    {η : ZMod d} (hη : ((1 - ε ^ j₁) / b) ^ ((q + 1) / d) = ε ^ η.val)
    (hcop_h : IsCoprime
      (1 - X ^ (j₁ * ((q + 1) / d)) + C b * X ^ (i₂ + j₂ * ((q + 1) / d)) : E[X])
      (X ^ (q + 1) - 1))
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    (hcop_e1 : Int.gcd ((r : ℤ) - (i₂ : ℤ)) ((q + 1) / d) = 1)
    (hcop_e2 : Int.gcd ((r : ℤ) - 2 * (i₂ : ℤ)) ((q + 1) / d) = 1)
    (hbij : Function.Bijective
      (fun k : ZMod d ↦
        if k.val % 3 = 0 then
          (-2 * (j₂ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d) +
            ((r : ZMod d) - 2 * (i₂ : ZMod d))) * k -
            (j₁ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d) +
            (((q + 1) / Nat.gcd 2 d : ℕ) : ZMod d) + 2 * η
        else if k.val % 3 = 1 then
          (-((j₂ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d)) +
            ((r : ZMod d) - (i₂ : ZMod d))) * k -
            (j₁ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d) +
            (((q + 1) / Nat.gcd 2 d : ℕ) : ZMod d) + η
        else
          (-((j₂ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d)) +
            ((r : ZMod d) - (i₂ : ZMod d))) * k + η)) :
    (X ^ r * (1 - X ^ (j₁ * ((q ^ 2 - 1) / d)) +
      C b * X ^ ((q - 1) * (i₂ + j₂ * ((q + 1) / d))))).IsPermutation := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hm_pos : 0 < (q + 1) / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmd; omega
  have hj₁_pos : 0 < j₁ := by rcases h3d with ⟨m, rfl⟩; rcases hj₁ with rfl | rfl <;> omega
  have hj₁_lt : j₁ < d := by rcases h3d with ⟨m, rfl⟩; rcases hj₁ with rfl | rfl <;> omega
  have hq_mod : ((q : ℤ) : ZMod d) = -1 := natCast_q_mod_d hd
  let ω := ε ^ j₁
  have hω_cube : ω ^ 3 = 1 := by
    dsimp only [ω]; rw [← pow_mul]; rcases h3d with ⟨m, hm⟩; rcases hj₁ with rfl | rfl
    · rw [show d / 3 * 3 = d by omega]; exact hε.pow_eq_one
    · rw [show 2 * d / 3 * 3 = d * 2 by omega, pow_mul, hε.pow_eq_one, one_pow]
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd hj₁_pos (hε.dvd_of_pow_eq_one j₁ h1); omega
  have hω_ne0 : ω ≠ 0 := pow_ne_zero _ hε_ne
  have hω_inv : ω ^ 2 = ω⁻¹ :=
    mul_right_cancel₀ hω_ne0 (by rw [← pow_succ, hω_cube, inv_mul_cancel₀ hω_ne0])
  have hω_sq_ne1 : ω ^ 2 ≠ 1 := fun h1 ↦ hω_ne1 (by rw [hω_inv] at h1; exact inv_eq_one.mp h1)
  have hωq : ω ^ q = ω⁻¹ := by
    dsimp only [ω]; rw [← pow_mul, mul_comm j₁ q, pow_mul, eps_pow_q_eq_inv hd hε, inv_pow]
  have h1_sub_inv : 1 - ω⁻¹ = -ω⁻¹ * (1 - ω) := by
    calc 1 - ω⁻¹ = ω * ω⁻¹ - ω⁻¹ := by rw [mul_inv_cancel₀ hω_ne0]
      _ = -ω⁻¹ * (1 - ω) := by ring
  have h1b_q1 : ((1 - ω) / b) ^ (q + 1) = 1 := by
    dsimp only [ω]; rw [← hmd, pow_mul, hη, ← pow_mul, mul_comm η.val d, pow_mul,
      hε.pow_eq_one, one_pow]
  let σ : E →+* E := qFrobOfCardEqSq hq
  have hσ : ∀ x : E, σ x = x ^ q := fun _ ↦ rfl
  have hneg1_div := neg_one_pow_div_eq_eps hq hd hε
  let A := trinomialCoeffMatrix q d (-1) b ⟨0, hm_pos⟩ ⟨j₁, hj₁_lt⟩ ⟨i₂, hi₂_lt⟩ ⟨j₂, hj₂_lt⟩
  obtain ⟨hh_eq, hcomp_eq⟩ := cosetIndexPoly_trinomial_case2_comp hq2 hd
    (i₁ := ⟨0, hm_pos⟩) (i₂ := ⟨i₂, hi₂_lt⟩) rfl hi₂_pos (j₁ := ⟨j₁, hj₁_lt⟩) hj₁_pos
    ⟨j₂, hj₂_lt⟩ (-1) b r
  rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at hh_eq hcomp_eq
  have hcop_col :=
    (forall_isCoprime_cosetColPoly_iff_isCoprime_X_pow_add_one_sub_one hq hd hε A).mpr
      (by rwa [hh_eq])
  let s : ZMod d → ℕ := fun k ↦ if k.val % 3 = 0 then i₂ else 0
  let t : ZMod d → ℕ := fun k ↦ if k.val % 3 = 0 then 0 else i₂
  let π : ZMod d → ZMod d := fun k ↦
    if k.val % 3 = 0 then
      -(2 * (j₂ : ZMod d) * k + (j₁ : ZMod d)) * (((q + 1) / d : ℕ) : ZMod d) +
        2 * η + (((q + 1) / Nat.gcd 2 d : ℕ) : ZMod d)
    else if k.val % 3 = 1 then
      -((j₂ : ZMod d) * k + (j₁ : ZMod d)) * (((q + 1) / d : ℕ) : ZMod d) +
        η + (((q + 1) / Nat.gcd 2 d : ℕ) : ZMod d)
    else -((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + η
  let lam : ZMod d → E := fun k ↦
    if k.val % 3 = 0 then (b * ε ^ (j₂ * k.val)) ^ (q - 1)
    else (1 - ω ^ k.val) ^ q / (b * ε ^ (j₂ * k.val))
  let L : ZMod d → E[X] := fun k ↦
    if k.val % 3 = 0 then C (b * ε ^ (j₂ * k.val))
    else C (1 - ω ^ k.val) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂
  have hmod_pow (k : ZMod d) : ω ^ k.val = ω ^ (k.val % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k.val 3, pow_add, pow_mul, hω_cube, one_pow, one_mul]
  have hCk_eq (k : ZMod d) :
      cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ = X ^ s k * L k := by
    rw [cosetColPoly_trinomialCoeffMatrix_case2 ε (-1) b rfl hi₂_pos hj₁_pos ⟨j₂, hj₂_lt⟩
      ⟨k.val, val_lt_of_dvd_add_one hd k⟩, pow_mul]
    change C (1 + -1 * ω ^ k.val) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ = X ^ s k * L k
    dsimp only [s, L]; split_ifs with hk0
    · rw [hmod_pow, hk0, pow_zero, show (1 + -1 * (1 : E)) = 0 by ring, C_0, zero_add]; ring
    · rw [pow_zero, one_mul, show (1 + -1 * ω ^ k.val) = 1 - ω ^ k.val by ring]
  rw [← hcomp_eq]
  refine ((isPermutation_cosetIndexPoly_iff hq hd hε hσ hr A).mpr
    ⟨s, t, fun _ ↦ 0, π, lam, L, fun k ↦ ?_, hcop_r, fun k ↦ ?_, ?_⟩).1
  · have hlt3 : k.val % 3 < 3 := Nat.mod_lt _ (by decide)
    by_cases hk0 : k.val % 3 = 0
    · have hlam_mem : lam k ∈ cosetOfUnity (q + 1) d ε (π k) := by
        refine mem_cosetOfUnity_of_pow_div_eq hd hε (π k) ?_
        simp only [lam, π, hk0, ↓reduceIte]
        rw [← pow_mul _ (q - 1) ((q + 1) / d), q_sub_one_mul_div_eq hq2 hd, mul_pow,
          ← pow_mul ε, ← zpow_natCast ε (j₂ * k.val * ((q ^ 2 - 1) / d))]
        have h1_sub_ω_q : (1 - ω) ^ (q - 1) = -ω⁻¹ :=
          mul_right_cancel₀ (sub_ne_zero.mpr hω_ne1.symm) (by
            rw [← pow_succ, show q - 1 + 1 = q by omega, ← hσ, map_sub, map_one, hσ ω, hωq,
              h1_sub_inv])
        have hb_pow : b ^ ((q ^ 2 - 1) / d) =
            ε ^ (2 * (η.val : ℤ) + (((q + 1) / Nat.gcd 2 d : ℕ) : ℤ) -
              (j₁ : ℤ) * (((q + 1) / d : ℕ) : ℤ)) := by
          have h1 := congrArg (fun z : E ↦ z ^ (q - 1)) hη
          rw [div_pow, div_pow, show ε ^ j₁ = ω from rfl, ← pow_mul (1 - ω),
            mul_comm ((q + 1) / d) (q - 1), pow_mul (1 - ω), h1_sub_ω_q, ← pow_mul b,
            mul_comm ((q + 1) / d) (q - 1), q_sub_one_mul_div_eq hq2 hd,
            eps_pow_sub_one_eq_zpow hq hd hε η] at h1
          have h2 : (-ω⁻¹) ^ ((q + 1) / d) * ε ^ (2 * (η.val : ℤ)) = b ^ ((q ^ 2 - 1) / d) := by
            rw [(div_eq_iff (pow_ne_zero _ hb)).mp h1, mul_comm (ε ^ _), mul_assoc,
              ← zpow_add₀ hε_ne, show (-2 : ℤ) * ↑η.val + 2 * ↑η.val = 0 by ring, zpow_zero,
              mul_one]
          rw [neg_eq_neg_one_mul, mul_pow (-1 : E), inv_pow, hneg1_div] at h2
          dsimp only [ω] at h2
          rw [← pow_mul, ← zpow_natCast ε ((q + 1) / Nat.gcd 2 d),
            ← zpow_natCast ε (j₁ * ((q + 1) / d)), ← zpow_neg,
            ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne] at h2
          convert h2.symm using 2; push_cast; ring
        rw [hb_pow, ← zpow_add₀ hε_ne, ← zpow_natCast ε]
        refine eps_zpow_eq_of_zmod hε ?_
        rw [show ((q ^ 2 - 1) / d : ℕ) = (q - 1) * ((q + 1) / d) by
          rw [mul_comm, div_mul_sub_one_eq hq2 hd]]
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
          ZMod.natCast_zmod_val]
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
          show (q : ZMod d) = -1 by simpa using hq_mod]
        ring
      have hL_mem : L k ∈ cosetPolyClass q d ε σ k (t k) 0 (lam k) := by
        simp only [t, L, lam, hk0, ↓reduceIte]
        refine const_mem_cosetPolyClass_zero hq hd hε σ k (mul_ne_zero hb (pow_ne_zero _ hε_ne)) ?_
        rw [hσ, ← pow_succ _ (q - 1), show q - 1 + 1 = q by omega]
      exact ⟨by simp only [s, t, hk0, ↓reduceIte]; omega, hlam_mem, hL_mem, hCk_eq k⟩
    · have hc₀_ne : 1 - ω ^ k.val ≠ 0 := by
        rw [hmod_pow]; rcases (by omega : k.val % 3 = 1 ∨ k.val % 3 = 2) with h1 | h2
        · rw [h1, pow_one]; exact sub_ne_zero.mpr hω_ne1.symm
        · rw [h2]; exact sub_ne_zero.mpr hω_sq_ne1.symm
      have hlam_mem : lam k ∈ cosetOfUnity (q + 1) d ε (π k) := by
        refine mem_cosetOfUnity_of_pow_div_eq hd hε (π k) ?_
        simp only [lam, π, hk0, ↓reduceIte]
        rw [div_pow, mul_pow, div_eq_mul_inv, mul_inv, eps_neg_zpow_mul_inv_eq hd hε j₂ k]
        let ek : E := ε ^ (-((j₂ : ℤ) * (k.val : ℤ) * (((q + 1) / d : ℕ) : ℤ)))
        change _ = ε ^ (if k.val % 3 = 1 then _ else _ : ZMod d).val
        by_cases hk1 : k.val % 3 = 1
        · simp only [hk1, ↓reduceIte]
          have h1ω_q : (1 - ω) ^ q = (1 - ω) * (-ω⁻¹) := by
            calc (1 - ω) ^ q = 1 - ω ^ q := by rw [← hσ, map_sub, map_one, hσ ω]
              _ = 1 - ω⁻¹ := by rw [hωq]
              _ = (1 - ω) * (-ω⁻¹) := by rw [h1_sub_inv]; ring
          have hrearr1 :
              ((1 - ω) * -ω⁻¹) ^ ((q + 1) / d) * ((b ^ ((q + 1) / d))⁻¹ * ek) =
                ((1 - ω) / b) ^ ((q + 1) / d) * (-1 : E) ^ ((q + 1) / d) *
                  (ω ^ ((q + 1) / d))⁻¹ * ek := by
            rw [mul_pow, neg_eq_neg_one_mul, mul_pow (-1 : E), inv_pow, div_pow, div_eq_mul_inv]
            ring
          rw [hmod_pow, hk1, pow_one, h1ω_q]
          change _ * (_ * ek) = _
          rw [hrearr1, hη, hneg1_div]
          dsimp only [ω, ek]
          rw [← pow_mul, ← zpow_natCast ε η.val, ← zpow_natCast ε ((q + 1) / Nat.gcd 2 d),
            ← zpow_natCast ε (j₁ * ((q + 1) / d)), ← zpow_neg,
            ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne, ← zpow_natCast ε]
          refine eps_zpow_eq_of_zmod hε ?_
          simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
            ZMod.natCast_zmod_val]
          ring
        · simp only [hk1, ↓reduceIte]
          have h1ω2_q : (1 - ω⁻¹) ^ q = 1 - ω := by
            rw [← hσ, map_sub, map_one, map_inv₀, hσ ω, hωq, inv_inv]
          have hrearr2 :
              (1 - ω) ^ ((q + 1) / d) * ((b ^ ((q + 1) / d))⁻¹ * ek) =
                ((1 - ω) / b) ^ ((q + 1) / d) * ek := by
            rw [div_pow, div_eq_mul_inv]; ring
          rw [hmod_pow, show k.val % 3 = 2 by omega, hω_inv, h1ω2_q]
          change _ * (_ * ek) = _
          rw [hrearr2, hη]
          dsimp only [ek]
          rw [← zpow_natCast ε η.val, ← zpow_add₀ hε_ne, ← zpow_natCast ε]
          refine eps_zpow_eq_of_zmod hε ?_
          simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
            ZMod.natCast_zmod_val]
          ring
      have hL_mem : L k ∈ cosetPolyClass q d ε σ k (t k) 0 (lam k) := by
        simp only [t, L, lam, hk0, ↓reduceIte]
        have hLk_eq : C (1 - ω ^ k.val) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ =
            cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ := by
          rw [hCk_eq k]; simp only [s, L, hk0, ↓reduceIte, pow_zero, one_mul]
        refine binomial_mem_cosetPolyClass_zero ε σ k hi₂_pos hi₂_lt hc₀_ne
          (mul_ne_zero hb (pow_ne_zero _ hε_ne)) ?_ ?_ (hLk_eq ▸ hcop_col k)
        · rw [hσ, div_mul_eq_mul_div,
            eq_div_iff (mul_ne_zero hb (pow_ne_zero _ hε_ne)),
            ← pow_succ (b * ε ^ (j₂ * k.val)) q, mul_pow,
            show (ε ^ (j₂ * k.val)) ^ (q + 1) = 1 by
              rw [← pow_mul, mul_comm (j₂ * k.val), pow_mul, eps_pow_add_one hd hε, one_pow],
            mul_one, ← pow_succ (1 - ω ^ k.val) q]
          rw [hmod_pow]; rcases (by omega : k.val % 3 = 1 ∨ k.val % 3 = 2) with h1 | h2
          · rw [h1, pow_one]; rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)] at h1b_q1
            exact h1b_q1.symm
          · rw [h2, hω_inv, h1_sub_inv, mul_pow, neg_eq_neg_one_mul, mul_pow (-1 : E),
              inv_pow, ← pow_mul ε, mul_comm j₁, pow_mul ε (q + 1), eps_pow_add_one hd hε,
              one_pow, inv_one, mul_one, mul_comm, neg_one_pow_add_one hq, mul_one]
            rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)] at h1b_q1; exact h1b_q1.symm
        · rw [hσ, div_mul_cancel₀ _ (mul_ne_zero hb (pow_ne_zero _ hε_ne))]
      exact ⟨by simp only [s, t, hk0, ↓reduceIte]; omega, hlam_mem, hL_mem, hCk_eq k⟩
  · dsimp only [s, t]; split_ifs
    · push_cast; simpa [sub_eq_add_neg, add_assoc] using hcop_e2
    · push_cast; simpa using hcop_e1
  · convert hbij using 1; funext k; dsimp only [s, t, π]; split_ifs <;> (push_cast; ring)

/-- Predicate characterizing the 6 parameter rows of Table 1 (`\label{Tb-cls7}`, Section 4.2,
Class 4) for $q$, $r$, $a$, $b$, and $h(X) \in E[X]$. -/
def IsClass4TableRow {E : Type*} [Field E] (q r : ℕ) (a b : E) (h : E[X]) : Prop :=
  Nat.Coprime r (q - 1) ∧
    ((q % 18 = 5 ∧ r % 3 = 0 ∧ (a ^ 3 = 1 ∨ a ^ 3 = -1) ∧ b = -a⁻¹ ∧
        h = 1 + C a * X ^ ((q + 1) / 6) + C b * X ^ (5 * (q + 1) / 6)) ∨
     (q % 18 = 5 ∧ r % 3 = 1 ∧ a ^ 3 = -1 ∧ (b = a ^ 2 ∨ b = -a ^ 2) ∧
        h = 1 + C a * X ^ (2 * (q + 1) / 3) + C b * X ^ (5 * (q + 1) / 6)) ∨
     (q % 18 = 5 ∧ r % 3 = 2 ∧ b ^ 3 = -1 ∧ (a = b⁻¹ ∨ a = -b⁻¹) ∧
        h = 1 + C a * X ^ ((q + 1) / 6) + C b * X ^ ((q + 1) / 3)) ∨
     (q % 18 = 11 ∧ r % 3 = 0 ∧ (a ^ 3 = 1 ∨ a ^ 3 = -1) ∧ b = -a⁻¹ ∧
        h = 1 + C a * X ^ (5 * (q + 1) / 6) + C b * X ^ ((q + 1) / 6)) ∨
     (q % 18 = 11 ∧ r % 3 = 1 ∧ a ^ 3 = -1 ∧ (b = a ^ 2 ∨ b = -a ^ 2) ∧
        h = 1 + C a * X ^ ((q + 1) / 3) + C b * X ^ ((q + 1) / 6)) ∨
     (q % 18 = 11 ∧ r % 3 = 2 ∧ b ^ 3 = -1 ∧ (a = b⁻¹ ∨ a = -b⁻¹) ∧
        h = 1 + C a * X ^ (5 * (q + 1) / 6) + C b * X ^ (2 * (q + 1) / 3)))

/-- **Section 4.2, Class 4 (Normal Form)**: for any row $(q, r, a, b, h)$ in Table 1, letting
$m = (q^2 - 1) / 6$,
$X^r h(X^{q - 1}) \equiv u X^s (1 + c X^m - c^2 X^{2 m}) \pmod{X^{q^2 - 1} - 1}$
for some $u \neq 0$, $c^6 = 1$, and $s \in \mathbb{N}$ with $s \equiv 2 \pmod 3$ when
$q \equiv 5 \pmod{18}$ and $s \equiv 1 \pmod 3$ when $q \equiv 11 \pmod{18}$. -/
theorem trinomial_class4_normal_form {E : Type*} [Field E] {q r : ℕ} {a b : E} {h : E[X]}
    (hrow : IsClass4TableRow q r a b h) :
    ∃ (u c : E) (s : ℕ),
      u ≠ 0 ∧ c ^ 6 = 1 ∧
        (q % 18 = 5 → s % 3 = 2) ∧ (q % 18 = 11 → s % 3 = 1) ∧
        (X ^ (q ^ 2 - 1) - 1 : E[X]) ∣
          (X ^ r * h.comp (X ^ (q - 1)) -
            C u * X ^ s * (1 + C c * X ^ ((q ^ 2 - 1) / 6) -
              C (c ^ 2) * X ^ (2 * ((q ^ 2 - 1) / 6)))) := by
  classical
  rcases hrow with ⟨_, hcases⟩
  have hsix_cube {x : E} (hx : x ^ 3 = 1 ∨ x ^ 3 = -1) : x ^ 6 = 1 ∧ x ≠ 0 := by
    refine ⟨?_, fun h0 ↦ by rcases hx with h1 | hm1 <;> simp [h0] at *⟩
    rw [show x ^ 6 = (x ^ 3) ^ 2 by ring]
    rcases hx with h1 | hm1 <;> [rw [h1, one_pow]; (rw [hm1]; norm_num)]
  have hcomp_trinom (c₁ c₂ : E) (e₁ e₂ : ℕ) :
      X ^ r * (1 + C c₁ * X ^ e₁ + C c₂ * X ^ e₂ : E[X]).comp (X ^ (q - 1)) =
        X ^ r + C c₁ * X ^ (r + e₁ * (q - 1)) + C c₂ * X ^ (r + e₂ * (q - 1)) := by
    rw [add_comp, add_comp, one_comp, mul_comp, mul_comp, C_comp, C_comp, X_pow_comp,
      X_pow_comp, ← pow_mul, ← pow_mul]; ring
  have hnorm_expand (u c : E) (s m : ℕ) :
      C u * X ^ s * (1 + C c * X ^ m - C (c ^ 2) * X ^ (2 * m)) =
        C u * X ^ s + C (u * c) * X ^ (s + m) + C (-u * c ^ 2) * X ^ (s + 2 * m) := by
    rw [C_mul, C_mul, C_neg, pow_add, pow_add]; ring
  have hshift_mod (l : ℕ) (hq1 : q + 1 = 6 * l) (hq5 : 5 ≤ q) :
      0 < q ^ 2 - 1 ∧ (q ^ 2 - 1) / 6 = l * (q - 1) ∧
        (r + 6 * (l * (q - 1))) ≡ r [MOD (q ^ 2 - 1)] ∧
        (r + 7 * (l * (q - 1))) ≡ r + l * (q - 1) [MOD (q ^ 2 - 1)] := by
    have hq_gt : 1 < q ^ 2 := by nlinarith
    have hq_sq : q ^ 2 - 1 = 6 * (l * (q - 1)) := by
      have := add_one_mul_sub_one_eq (by omega : 2 ≤ q); rw [hq1] at this; linarith
    have hq_sq_z : ((q ^ 2 - 1 : ℕ) : ℤ) = 6 * ((l : ℤ) * ((q - 1 : ℕ) : ℤ)) := by
      exact_mod_cast hq_sq
    refine ⟨by omega, Nat.div_eq_of_eq_mul_left (by decide) (by linarith), ?_, ?_⟩
    · rw [Nat.modEq_iff_dvd]; refine ⟨-1, ?_⟩; push_cast; linarith
    · rw [Nat.modEq_iff_dvd]; refine ⟨-1, ?_⟩; push_cast; linarith
  have hmod3_5 (l : ℕ) (hq18 : q % 18 = 5) (hq1 : q + 1 = 6 * l) : (l * (q - 1)) % 3 = 1 := by
    rw [Nat.mul_mod, show l % 3 = 1 by omega, show (q - 1) % 3 = 1 by omega]
  have hmod3_11 (l : ℕ) (hq18 : q % 18 = 11) (hq1 : q + 1 = 6 * l) : (l * (q - 1)) % 3 = 2 := by
    rw [Nat.mul_mod, show l % 3 = 2 by omega, show (q - 1) % 3 = 1 by omega]
  rcases hcases with ⟨hq18, hr3, ha3, rfl, rfl⟩ | ⟨hq18, hr3, ha3, hb_pm, rfl⟩ |
      ⟨hq18, hr3, hb3, ha_pm, rfl⟩ | ⟨hq18, hr3, ha3, rfl, rfl⟩ |
      ⟨hq18, hr3, ha3, hb_pm, rfl⟩ | ⟨hq18, hr3, hb3, ha_pm, rfl⟩
  · obtain ⟨ha6, ha0⟩ := hsix_cube ha3; obtain ⟨l, hq1⟩ : 6 ∣ q + 1 := by omega
    obtain ⟨hm_pos, hm_eq, hmod6, hmod7⟩ := hshift_mod l hq1 (by omega)
    refine ⟨-a⁻¹, -a, r + 5 * (l * (q - 1)), neg_ne_zero.mpr (inv_ne_zero ha0),
      by rw [Even.neg_pow (by decide : Even 6), ha6],
      fun _ ↦ by have hm := hmod3_5 l hq18 hq1; rw [Nat.add_mod, Nat.mul_mod, hm]; omega,
      fun h11 ↦ by omega, ?_⟩
    rw [hcomp_trinom, hnorm_expand, hm_eq, show (q + 1) / 6 = l by omega,
      show 5 * (q + 1) / 6 = 5 * l by omega, show (-a⁻¹) * (-a) = 1 by field_simp [ha0],
      show -(-a⁻¹) * (-a) ^ 2 = a by field_simp [ha0], C_1, one_mul,
      show r + 5 * (l * (q - 1)) + l * (q - 1) = r + 6 * (l * (q - 1)) by ring,
      show r + 5 * (l * (q - 1)) + 2 * (l * (q - 1)) = r + 7 * (l * (q - 1)) by ring]
    convert dvd_add (X_pow_sub_one_dvd_X_pow_sub_of_modEq (E := E) hm_pos hmod6.symm)
      (dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_of_modEq (E := E) hm_pos hmod7.symm) (C a))
      using 1; ring
  · obtain ⟨ha6, ha0⟩ := hsix_cube (Or.inr ha3); obtain ⟨l, hq1⟩ : 6 ∣ q + 1 := by omega
    obtain ⟨hm_pos, hm_eq, hmod6, _⟩ := hshift_mod l hq1 (by omega)
    let c : E := if b = a ^ 2 then a else -a
    have hc_eq : a * c = b := by
      dsimp only [c]; split_ifs with hba
      · rw [← sq, hba]
      · rw [mul_neg, ← sq, (hb_pm.resolve_left hba).symm]
    refine ⟨a, c, r + 4 * (l * (q - 1)), ha0, by
      dsimp only [c]; split_ifs
      · exact ha6
      · rw [Even.neg_pow (by decide : Even 6), ha6],
      fun _ ↦ by have hm := hmod3_5 l hq18 hq1; rw [Nat.add_mod, Nat.mul_mod, hm]; omega,
      fun h11 ↦ by omega, ?_⟩
    rw [hcomp_trinom, hnorm_expand, hm_eq, show 2 * (q + 1) / 3 = 4 * l by omega,
      show 5 * (q + 1) / 6 = 5 * l by omega, hc_eq,
      show -a * c ^ 2 = 1 by
        dsimp only [c]; split_ifs <;>
        [rw [show -a * a ^ 2 = -(a ^ 3) by ring, ha3, neg_neg];
         rw [show -a * (-a) ^ 2 = -(a ^ 3) by ring, ha3, neg_neg]], C_1, one_mul,
      show r + 4 * (l * (q - 1)) + l * (q - 1) = r + 5 * (l * (q - 1)) by ring,
      show r + 4 * (l * (q - 1)) + 2 * (l * (q - 1)) = r + 6 * (l * (q - 1)) by ring]
    convert X_pow_sub_one_dvd_X_pow_sub_of_modEq (E := E) hm_pos hmod6.symm using 1; ring
  · obtain ⟨hb6, hb0⟩ := hsix_cube (Or.inr hb3); obtain ⟨l, hq1⟩ : 6 ∣ q + 1 := by omega
    obtain ⟨_, hm_eq, _, _⟩ := hshift_mod l hq1 (by omega)
    refine ⟨1, a, r, one_ne_zero, by
      rcases ha_pm with rfl | rfl
      · rw [inv_pow, hb6, inv_one]
      · rw [Even.neg_pow (by decide : Even 6), inv_pow, hb6, inv_one],
      fun _ ↦ hr3, fun h11 ↦ by omega, ?_⟩
    rw [hcomp_trinom, hnorm_expand, hm_eq, show (q + 1) / 6 = l by omega,
      show (q + 1) / 3 = 2 * l by omega, one_mul,
      show -(1 : E) * a ^ 2 = b by
        rcases ha_pm with rfl | rfl <;>
        exact mul_right_cancel₀ (pow_ne_zero 2 hb0) (by
          first
          | rw [show -(1 : E) * b⁻¹ ^ 2 * b ^ 2 = -(b⁻¹ * b) ^ 2 by ring,
              inv_mul_cancel₀ hb0, one_pow, ← pow_succ', hb3]
          | rw [show -(1 : E) * (-b⁻¹) ^ 2 * b ^ 2 = -(b⁻¹ * b) ^ 2 by ring,
              inv_mul_cancel₀ hb0, one_pow, ← pow_succ', hb3]), mul_assoc 2 l (q - 1)]; simp
  · obtain ⟨ha6, ha0⟩ := hsix_cube ha3; obtain ⟨l, hq1⟩ : 6 ∣ q + 1 := by omega
    obtain ⟨hm_pos, hm_eq, hmod6, hmod7⟩ := hshift_mod l hq1 (by omega)
    refine ⟨a, a⁻¹, r + 5 * (l * (q - 1)), ha0, by rw [inv_pow, ha6, inv_one],
      fun h5 ↦ by omega,
      fun _ ↦ by have hm := hmod3_11 l hq18 hq1; rw [Nat.add_mod, Nat.mul_mod, hm]; omega, ?_⟩
    rw [hcomp_trinom, hnorm_expand, hm_eq, show 5 * (q + 1) / 6 = 5 * l by omega,
      show (q + 1) / 6 = l by omega, mul_inv_cancel₀ ha0, C_1, one_mul,
      show -a * a⁻¹ ^ 2 = -a⁻¹ by field_simp [ha0],
      show r + 5 * (l * (q - 1)) + l * (q - 1) = r + 6 * (l * (q - 1)) by ring,
      show r + 5 * (l * (q - 1)) + 2 * (l * (q - 1)) = r + 7 * (l * (q - 1)) by ring]
    convert dvd_add (X_pow_sub_one_dvd_X_pow_sub_of_modEq (E := E) hm_pos hmod6.symm)
      (dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_of_modEq (E := E) hm_pos hmod7.symm)
        (C (-a⁻¹))) using 1; ring
  · obtain ⟨ha6, ha0⟩ := hsix_cube (Or.inr ha3); obtain ⟨l, hq1⟩ : 6 ∣ q + 1 := by omega
    obtain ⟨_, hm_eq, _, _⟩ := hshift_mod l hq1 (by omega)
    refine ⟨1, b, r, one_ne_zero, by
      rcases hb_pm with rfl | rfl
      · rw [← pow_mul, mul_comm 2 6, pow_mul, ha6, one_pow]
      · rw [Even.neg_pow (by decide : Even 6), ← pow_mul, mul_comm 2 6, pow_mul, ha6, one_pow],
      fun h5 ↦ by omega, fun _ ↦ hr3, ?_⟩
    rw [hcomp_trinom, hnorm_expand, hm_eq, show (q + 1) / 3 = 2 * l by omega,
      show (q + 1) / 6 = l by omega, one_mul,
      show -(1 : E) * b ^ 2 = a by
        rcases hb_pm with rfl | rfl <;>
        [rw [show -(1 : E) * (a ^ 2) ^ 2 = -(a ^ 3) * a by ring, ha3];
         rw [show -(1 : E) * (-a ^ 2) ^ 2 = -(a ^ 3) * a by ring, ha3]] <;> ring,
      mul_assoc 2 l (q - 1), C_1, one_mul,
      show X ^ r + C a * X ^ (r + 2 * (l * (q - 1))) + C b * X ^ (r + l * (q - 1)) -
        (X ^ r + C b * X ^ (r + l * (q - 1)) + C a * X ^ (r + 2 * (l * (q - 1)))) = 0 by ring]
    exact dvd_zero _
  · obtain ⟨hb6, hb0⟩ := hsix_cube (Or.inr hb3); obtain ⟨l, hq1⟩ : 6 ∣ q + 1 := by omega
    obtain ⟨hm_pos, hm_eq, hmod6, _⟩ := hshift_mod l hq1 (by omega)
    have ha2 : a ^ 2 = (b⁻¹) ^ 2 := by rcases ha_pm with rfl | rfl <;> ring
    refine ⟨b, a * b⁻¹, r + 4 * (l * (q - 1)), hb0, by
      rw [mul_pow, inv_pow, hb6, inv_one, mul_one]
      rcases ha_pm with rfl | rfl
      · rw [inv_pow, hb6, inv_one]
      · rw [Even.neg_pow (by decide : Even 6), inv_pow, hb6, inv_one],
      fun h5 ↦ by omega,
      fun _ ↦ by have hm := hmod3_11 l hq18 hq1; rw [Nat.add_mod, Nat.mul_mod, hm]; omega, ?_⟩
    rw [hcomp_trinom, hnorm_expand, hm_eq, show 5 * (q + 1) / 6 = 5 * l by omega,
      show 2 * (q + 1) / 3 = 4 * l by omega, show b * (a * b⁻¹) = a by field_simp [hb0],
      show -b * (a * b⁻¹) ^ 2 = 1 by
        refine mul_right_cancel₀ (pow_ne_zero 3 hb0) ?_
        calc -b * (a * b⁻¹) ^ 2 * b ^ 3 = -b * a ^ 2 * (b⁻¹) ^ 2 * b ^ 3 := by ring
          _ = -b * (b⁻¹) ^ 4 * b ^ 3 := by rw [ha2]; ring
          _ = -(b * b⁻¹) ^ 4 := by ring
          _ = 1 * b ^ 3 := by rw [mul_inv_cancel₀ hb0, one_pow, hb3]; ring, C_1, one_mul,
      show r + 4 * (l * (q - 1)) + l * (q - 1) = r + 5 * (l * (q - 1)) by ring,
      show r + 4 * (l * (q - 1)) + 2 * (l * (q - 1)) = r + 6 * (l * (q - 1)) by ring]
    convert X_pow_sub_one_dvd_X_pow_sub_of_modEq (E := E) hm_pos hmod6.symm using 1; ring

/-- **Section 4.2, Class 4** (Table 1 `\label{Tb-cls7}`, Case 3, Lemmas 4.8–4.10 & Remark 4.11):
for every parameter row $(q, r, a, b, h)$ in Table 1 with $\gcd(r, (q + 1) / 3) = 1$,
$X^r h(X^{q - 1})$ is a permutation polynomial of $E$. -/
theorem isPermutation_trinomial_class4_table {E : Type*} [Field E] [Finite E] {q r : ℕ}
    (hq : Nat.card E = q ^ 2) {a b : E} {h : E[X]}
    (hrow : IsClass4TableRow q r a b h) (hcop_rd : Nat.Coprime r ((q + 1) / 3)) :
    (X ^ r * h.comp (X ^ (q - 1))).IsPermutation := by
  let _ : Fintype E := Fintype.ofFinite E
  rcases hrow with ⟨hcop_r, hcases⟩
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hq6 : 6 ∣ q + 1 := by
    rcases hcases with ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨h11, _⟩ | ⟨h11, _⟩ | ⟨h11, _⟩ <;> omega
  let d := (q + 1) / 3
  have hd_def : d = (q + 1) / 3 := rfl
  have hd : d ∣ q + 1 := Nat.div_dvd_of_dvd (dvd_trans (by decide : 3 ∣ 6) hq6)
  have hm3 : (q + 1) / d = 3 :=
    Nat.div_div_self (dvd_trans (by decide : 3 ∣ 6) hq6) (Nat.succ_ne_zero q)
  have h2d : 2 ∣ d := by omega
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ε, hε⟩ := exists_primRoot_of_dvd_add_one hq hd
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq (odd_of_even_dvd_add_one hd h2d)
  have hε_half : ε ^ (d / 2) = -1 := eps_half_eq_neg_one hd_pos h2d hε
  let σ : E →+* E := qFrobOfCardEqSq hq
  have hσ : ∀ x : E, σ x = x ^ q := fun _ ↦ rfl
  have hex_j : ∃ (j₁ j₂ : ℕ) (ha : a ≠ 0) (hb : b ≠ 0),
      j₁ < d ∧ j₂ < d ∧ h = 1 + C a * X ^ (1 + j₁ * 3) + C b * X ^ (2 + j₂ * 3) ∧
      ((r % 3 = 0 ∧ (a ^ 3 = 1 ∨ a ^ 3 = -1) ∧ b = -a⁻¹ ∧
          2 * (j₁ : ℤ) - (j₂ : ℤ) ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d] ∧
          2 * (j₂ : ℤ) - (j₁ : ℤ) + 1 ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d]) ∨
       (r % 3 = 1 ∧ a ^ 3 = -1 ∧ (b = a ^ 2 ∨ b = -a ^ 2) ∧
          2 * (j₁ : ℤ) - (j₂ : ℤ) ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d] ∧
          (j₁ : ℤ) + (j₂ : ℤ) + 1 ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d]) ∨
       (r % 3 = 2 ∧ b ^ 3 = -1 ∧ (a = b⁻¹ ∨ a = -b⁻¹) ∧
          (j₁ : ℤ) + (j₂ : ℤ) + 1 ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d] ∧
          2 * (j₂ : ℤ) - (j₁ : ℤ) + 1 ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d])) := by
    have hne0_of_cube {x : E} (hx : x ^ 3 = 1 ∨ x ^ 3 = -1) : x ≠ 0 := fun h0 ↦ by
      rcases hx with h1 | hm1 <;> simp [h0] at *
    rcases hcases with ⟨hq5, hr3, ha3, rfl, rfl⟩ | ⟨hq5, hr3, ha3, hb_pm, rfl⟩ |
        ⟨hq5, hr3, hb3, ha_pm, rfl⟩ | ⟨hq11, hr3, ha3, rfl, rfl⟩ |
        ⟨hq11, hr3, ha3, hb_pm, rfl⟩ | ⟨hq11, hr3, hb3, ha_pm, rfl⟩
    · obtain ⟨m, hm_q⟩ : ∃ m, q = 18 * m + 5 := ⟨q / 18, by omega⟩
      have hd_m : d = 6 * m + 2 := by omega
      have ha0 := hne0_of_cube ha3
      refine ⟨m, 5 * m + 1, ha0, neg_ne_zero.mpr (inv_ne_zero ha0), by omega, by omega, ?_,
        Or.inl ⟨hr3, ha3, rfl,
          Int.modEq_iff_dvd.mpr ⟨1, by omega⟩, Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩⟩⟩
      rw [show (q + 1) / 6 = 1 + m * 3 by omega,
        show 5 * (q + 1) / 6 = 2 + (5 * m + 1) * 3 by omega]
    · obtain ⟨m, hm_q⟩ : ∃ m, q = 18 * m + 5 := ⟨q / 18, by omega⟩
      have hd_m : d = 6 * m + 2 := by omega
      have ha0 := hne0_of_cube (Or.inr ha3)
      have hb0 : b ≠ 0 := by rcases hb_pm with rfl | rfl <;> simp [ha0]
      refine ⟨4 * m + 1, 5 * m + 1, ha0, hb0, by omega, by omega, ?_,
        Or.inr (Or.inl ⟨hr3, ha3, hb_pm,
          Int.modEq_iff_dvd.mpr ⟨0, by omega⟩, Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩⟩)⟩
      rw [show 2 * (q + 1) / 3 = 1 + (4 * m + 1) * 3 by omega,
        show 5 * (q + 1) / 6 = 2 + (5 * m + 1) * 3 by omega]
    · obtain ⟨m, hm_q⟩ : ∃ m, q = 18 * m + 5 := ⟨q / 18, by omega⟩
      have hd_m : d = 6 * m + 2 := by omega
      have hb0 := hne0_of_cube (Or.inr hb3)
      have ha0 : a ≠ 0 := by rcases ha_pm with rfl | rfl <;> simp [hb0]
      refine ⟨m, 2 * m, ha0, hb0, by omega, by omega, ?_,
        Or.inr (Or.inr ⟨hr3, hb3, ha_pm,
          Int.modEq_iff_dvd.mpr ⟨0, by omega⟩, Int.modEq_iff_dvd.mpr ⟨0, by omega⟩⟩)⟩
      rw [show (q + 1) / 6 = 1 + m * 3 by omega, show (q + 1) / 3 = 2 + 2 * m * 3 by omega]
    · obtain ⟨m, hm_q⟩ : ∃ m, q = 18 * m + 11 := ⟨q / 18, by omega⟩
      have hd_m : d = 6 * m + 4 := by omega
      have ha0 := hne0_of_cube ha3
      refine ⟨5 * m + 3, m, ha0, neg_ne_zero.mpr (inv_ne_zero ha0), by omega, by omega, ?_,
        Or.inl ⟨hr3, ha3, rfl,
          Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩, Int.modEq_iff_dvd.mpr ⟨1, by omega⟩⟩⟩
      rw [show 5 * (q + 1) / 6 = 1 + (5 * m + 3) * 3 by omega,
        show (q + 1) / 6 = 2 + m * 3 by omega]
    · obtain ⟨m, hm_q⟩ : ∃ m, q = 18 * m + 11 := ⟨q / 18, by omega⟩
      have hd_m : d = 6 * m + 4 := by omega
      have ha0 := hne0_of_cube (Or.inr ha3)
      have hb0 : b ≠ 0 := by rcases hb_pm with rfl | rfl <;> simp [ha0]
      refine ⟨2 * m + 1, m, ha0, hb0, by omega, by omega, ?_,
        Or.inr (Or.inl ⟨hr3, ha3, hb_pm,
          Int.modEq_iff_dvd.mpr ⟨0, by omega⟩, Int.modEq_iff_dvd.mpr ⟨0, by omega⟩⟩)⟩
      rw [show (q + 1) / 3 = 1 + (2 * m + 1) * 3 by omega,
        show (q + 1) / 6 = 2 + m * 3 by omega]
    · obtain ⟨m, hm_q⟩ : ∃ m, q = 18 * m + 11 := ⟨q / 18, by omega⟩
      have hd_m : d = 6 * m + 4 := by omega
      have hb0 := hne0_of_cube (Or.inr hb3)
      have ha0 : a ≠ 0 := by rcases ha_pm with rfl | rfl <;> simp [hb0]
      refine ⟨5 * m + 3, 4 * m + 2, ha0, hb0, by omega, by omega, ?_,
        Or.inr (Or.inr ⟨hr3, hb3, ha_pm,
          Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩, Int.modEq_iff_dvd.mpr ⟨0, by omega⟩⟩)⟩
      rw [show 5 * (q + 1) / 6 = 1 + (5 * m + 3) * 3 by omega,
        show 2 * (q + 1) / 3 = 2 + (4 * m + 2) * 3 by omega]
  obtain ⟨j₁, j₂, ha0, hb0, hj₁, hj₂, hh_form, hrels⟩ := hex_j
  let A := trinomialCoeffMatrix q d a b ⟨1, by omega⟩ ⟨j₁, hj₁⟩ ⟨2, by omega⟩ ⟨j₂, hj₂⟩
  have hA_idx : cosetIndexPoly q d A = h := by
    dsimp only [A]
    rw [cosetIndexPoly_trinomialCoeffMatrix
      (fun h ↦ by have h' := congrArg Prod.fst h; dsimp only at h'; omega)
      (fun h ↦ by have h' := congrArg Prod.fst h; dsimp only at h'; omega)
      (fun h ↦ by
        have := congrArg (fun p : Fin ((q + 1) / d) × Fin d ↦ p.1.1) h; dsimp only at this; omega)
      a b]
    dsimp only; rw [hm3]; exact hh_form.symm
  have hcop_h : IsCoprime h (X ^ (q + 1) - 1 : E[X]) := by
    refine trinomial_case3_mixed_isCoprime hq hq6 (a := a) (b := b) h ?_
    rcases hcases with ⟨_, _, ha3, hb_eq, rfl⟩ | ⟨_, _, ha3, hb_pm, rfl⟩ |
        ⟨_, _, hb3, ha_pm, rfl⟩ | ⟨_, _, ha3, hb_eq, rfl⟩ |
        ⟨_, _, ha3, hb_pm, rfl⟩ | ⟨_, _, hb3, ha_pm, rfl⟩
    · exact Or.inr (Or.inl ⟨ha3, hb_eq, Or.inl rfl⟩)
    · exact Or.inl ⟨ha3, hb_pm, Or.inr rfl⟩
    · exact Or.inr (Or.inr ⟨hb3, ha_pm, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨ha3, hb_eq, Or.inr rfl⟩)
    · exact Or.inl ⟨ha3, hb_pm, Or.inl rfl⟩
    · exact Or.inr (Or.inr ⟨hb3, ha_pm, Or.inr rfl⟩)
  have hcop_col :=
    (forall_isCoprime_cosetColPoly_iff_isCoprime_X_pow_add_one_sub_one hq hd hε A).mpr
      (by rwa [hA_idx])
  have hCk_eq (k : ZMod d) :
      cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ =
        1 + C (a * ε ^ (j₁ * k.val)) * X + C (b * ε ^ (j₂ * k.val)) * X ^ 2 := by
    rw [cosetColPoly_trinomialCoeffMatrix_case3 ε a b (by decide : 0 < (1 : ℕ))
      (by decide : (1 : ℕ) < 2) ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ⟨k.val, val_lt_of_dvd_add_one hd k⟩, pow_one]
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    rw [hr0, Nat.coprime_zero_left] at hcop_r; omega
  have hcop_of_mod {m : ℕ} (hm : m % 3 ≠ 0) : Int.gcd (m : ℤ) 3 = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      fun ⟨c, hc⟩ ↦ hm (by rw [hc, Nat.mul_mod_right])).symm.gcd_eq_one
  have pow_q1_of_six {x : E} (hx6 : (x ^ 3) ^ 2 = 1) : x ^ (q + 1) = 1 := by
    rcases hq6 with ⟨m, hm⟩; rw [hm, show 6 * m = 3 * 2 * m by ring, pow_mul, pow_mul, hx6, one_pow]
  have zpow_sub_one_eq_sq {x : E} (hx0 : x ≠ 0) (hx6 : (x ^ 3) ^ 2 = 1) :
      x ^ (1 - (q : ℤ)) = x ^ 2 := by
    refine mul_right_cancel₀ (zpow_ne_zero (q - 1 : ℤ) hx0) ?_
    rw [← zpow_add₀ hx0, show (1 : ℤ) - (q : ℤ) + ((q : ℤ) - 1) = 0 by ring, zpow_zero,
      show (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_add,
      show 2 + (q - 1) = q + 1 by omega, pow_q1_of_six hx6]
  have zpow_q_eq_inv {x : E} (hx0 : x ≠ 0) (hx6 : (x ^ 3) ^ 2 = 1) : x ^ (q : ℤ) = x⁻¹ :=
    mul_right_cancel₀ hx0 (by
      rw [inv_mul_cancel₀ hx0, zpow_natCast, ← pow_succ, pow_q1_of_six hx6])
  have zpow_exp_id {x : E} (hx0 : x ≠ 0) (hx6 : (x ^ 3) ^ 2 = 1) :
      x ^ ((1 - (q : ℤ)) * (q : ℤ)) * x = x ^ q := by
    have hxq2 : x ^ ((q ^ 2 - 1 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, ← add_one_mul_sub_one_eq hq2, pow_mul, pow_q1_of_six hx6, one_pow]
    conv_lhs => rhs; rw [← zpow_one x]
    rw [← zpow_add₀ hx0,
      show (1 - (q : ℤ)) * (q : ℤ) + 1 = (q : ℤ) - ((q ^ 2 - 1 : ℕ) : ℤ) by
        zify [show 1 ≤ q ^ 2 by nlinarith]; ring,
      zpow_sub₀ hx0, hxq2, div_one, zpow_natCast]
  have zpow_cube_sub_one {x : E} (hx6 : (x ^ 3) ^ 2 = 1) : (x ^ (1 - (q : ℤ))) ^ 3 = 1 := by
    have h3 : (x ^ (1 - (q : ℤ))) ^ (3 : ℕ) = (x ^ 3) ^ (1 - (q : ℤ)) := by
      rw [← zpow_natCast (x ^ (1 - (q : ℤ))) 3, ← zpow_mul, mul_comm (1 - (q : ℤ)) ((3 : ℕ) : ℤ),
        zpow_mul, zpow_natCast]
    obtain ⟨m, hm⟩ : Even (q - 1) := by obtain ⟨c, hc⟩ := hq6; exact ⟨3 * c - 1, by omega⟩
    rw [h3, show (1 : ℤ) - (q : ℤ) = -((q - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      show q - 1 = 2 * m by omega, pow_mul, hx6, one_pow, inv_one]
  have zpow_q_mul {x : E} (z : ℤ) : (x ^ z) ^ q = x ^ (z * (q : ℤ)) := by
    rw [← zpow_natCast (x ^ z) q, ← zpow_mul]
  have hex_k (k : ZMod d) : ∃ (τ_k : ℕ) (π_k : ZMod d) (lam_k : E),
      lam_k ∈ cosetOfUnity (q + 1) d ε π_k ∧
      (1 + C (a * ε ^ (j₁ * k.val)) * X + C (b * ε ^ (j₂ * k.val)) * X ^ 2 : E[X]) ∈
        cosetPolyClass q d ε σ k 2 τ_k lam_k ∧
      Int.gcd ((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ)) 3 = 1 ∧
      π_k + (((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ) : ℤ) : ZMod d) * k =
        (r : ZMod d) * k := by
    set c₁ := a * ε ^ (j₁ * k.val); set c₂ := b * ε ^ (j₂ * k.val)
    have hcop_k : IsCoprime (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) (X ^ 3 - C (ε ^ k.val)) := by
      have h1 := hcop_col k; rw [hCk_eq k, hm3] at h1; exact h1
    have eps_half_rel {z : ℤ} (hz : z ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d]) :
        ε ^ (z * (k.val : ℤ)) = (-1 : E) ^ k.val := by
      have h1 : ε ^ (z * (k.val : ℤ)) = ε ^ (((d / 2 : ℕ) : ℤ) * (k.val : ℤ)) :=
        eps_zpow_eq_of_zmod hε (by
          rw [Int.cast_mul, Int.cast_mul, zmod_intCast_eq_of_dvd (Int.ModEq.dvd hz.symm)])
      rw [h1, zpow_mul, zpow_natCast ε (d / 2), hε_half, zpow_natCast]
    have make_tau0 (ha6 : (a ^ 3) ^ 2 = 1) (hb_a : b = a ^ 2 * (-1 : E) ^ k.val)
        (hrelA : 2 * (j₁ : ℤ) - (j₂ : ℤ) ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d])
        (h6j1 : (d : ℤ) ∣ 6 * (j₁ : ℤ) + 2) (hr_ne2 : r % 3 ≠ 2) :
        ∃ (τ_k : ℕ) (π_k : ZMod d) (lam_k : E),
          lam_k ∈ cosetOfUnity (q + 1) d ε π_k ∧
          (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 τ_k lam_k ∧
          Int.gcd ((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ)) 3 = 1 ∧
          π_k + (((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ) : ℤ) : ZMod d) * k =
            (r : ZMod d) * k := by
      have hb_rel : b = a ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ)) := by
        rw [zpow_sub_one_eq_sq ha0 ha6, eps_half_rel hrelA, hb_a]
      have hc₂_3 : c₂ ^ 3 = ε ^ (-2 * (k.val : ℤ)) := by
        dsimp only [c₂]; rw [mul_pow, hb_rel, mul_pow, zpow_cube_sub_one ha6, one_mul,
          ← zpow_natCast (ε ^ _) 3, ← zpow_natCast ε (j₂ * k.val), ← zpow_natCast (ε ^ _) 3,
          ← zpow_mul, ← zpow_mul, ← zpow_add₀ hε_ne]
        refine eps_zpow_eq_of_zmod hε (zmod_intCast_eq_of_dvd ?_)
        rcases h6j1 with ⟨c, hc⟩; refine ⟨c * (k.val : ℤ), ?_⟩; push_cast
        linear_combination (k.val : ℤ) * hc
      have hc₂_q1 : c₂ ^ (q + 1) = 1 := by
        have hc₂_3d : (c₂ ^ 3) ^ d = 1 := by
          rw [hc₂_3, ← zpow_natCast (ε ^ _) d, ← zpow_mul, mul_comm _ (d : ℤ), zpow_mul,
            zpow_natCast, hε.pow_eq_one, one_zpow]
        rw [show q + 1 = 3 * d by omega, pow_mul, hc₂_3d]
      let π_k : ZMod d := ((-6 * (j₁ : ℤ) * (k.val : ℤ) : ℤ) : ZMod d)
      have hlam_mem : c₂ ^ q ∈ cosetOfUnity (q + 1) d ε π_k := by
        refine mem_cosetOfUnity_of_pow_div_eq hd hε π_k ?_
        rw [hm3, ← pow_mul, mul_comm q 3, pow_mul, hc₂_3, zpow_q_mul, ← zpow_natCast ε π_k.val]
        refine eps_zpow_eq_of_zmod hε ?_
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; dsimp only [π_k]
        refine zmod_intCast_eq_of_dvd ?_
        rcases h6j1 with ⟨c1, hc1⟩; rcases hd with ⟨c2, hc2⟩
        have hq_z : (q : ℤ) + 1 = (d : ℤ) * (c2 : ℤ) := by exact_mod_cast hc2
        refine ⟨c1 * (k.val : ℤ) - 2 * (k.val : ℤ) * (c2 : ℤ), ?_⟩
        linear_combination (k.val : ℤ) * hc1 - 2 * (k.val : ℤ) * hq_z
      have hc₁_rev : σ c₁ = c₂ ^ q * c₁ := by
        dsimp only [c₁, c₂]; rw [hσ, mul_pow, mul_pow, hb_rel, mul_pow, zpow_q_mul, zpow_q_mul,
          ← zpow_natCast ε (j₁ * k.val), eps_zpow_pow_q hd hε _,
          ← zpow_natCast ε (j₂ * k.val), eps_zpow_pow_q hd hε _, ← zpow_natCast a q]
        calc a ^ (q : ℤ) * ε ^ (-((j₁ * k.val : ℕ) : ℤ))
            = (a ^ ((1 - (q : ℤ)) * (q : ℤ)) * a) * ε ^ (-((j₁ * k.val : ℕ) : ℤ)) := by
                rw [zpow_exp_id ha0 ha6, zpow_natCast]
          _ = a ^ ((1 - (q : ℤ)) * (q : ℤ)) * a *
                (ε ^ (((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ)) * (q : ℤ)) *
                  ε ^ (-((j₂ * k.val : ℕ) : ℤ)) * ε ^ ((j₁ * k.val : ℕ) : ℤ)) := by
                congr 1; rw [← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne]
                refine eps_zpow_eq_of_zmod hε (zmod_intCast_eq_of_dvd ?_)
                rcases hd with ⟨c2, hc2⟩
                have hq_z : (q : ℤ) + 1 = (d : ℤ) * (c2 : ℤ) := by exact_mod_cast hc2
                refine ⟨-(2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ) * (c2 : ℤ), ?_⟩
                push_cast; linear_combination -(2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ) * hq_z
          _ = _ := by ring
      have hcop_t : Int.gcd ((r : ℤ) - 2) 3 = 1 := by
        rcases eq_or_ne r 1 with rfl | hr1
        · decide
        · rw [show (r : ℤ) - 2 = ((r - 2 : ℕ) : ℤ) by omega]; exact hcop_of_mod (by omega)
      refine ⟨0, π_k, c₂ ^ q, hlam_mem,
        trinomial_deg2_mem_cosetPolyClass_tau0 hm3 hσ k hc₂_q1 hc₁_rev hcop_k,
        by simpa using hcop_t, ?_⟩
      dsimp only [π_k]; push_cast; rw [ZMod.natCast_zmod_val]
      have h6_zmod : ((6 * (j₁ : ℤ) + 2 : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h6j1
      push_cast at h6_zmod; linear_combination -(k : ZMod d) * h6_zmod
    have make_tau1 (hb6 : (b ^ 3) ^ 2 = 1) (ha_b : a = b ^ 2 * (-1 : E) ^ k.val)
        (hrelB : 2 * (j₂ : ℤ) - (j₁ : ℤ) + 1 ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d])
        (h6j2 : (d : ℤ) ∣ 6 * (j₂ : ℤ) + 4) (hr_ne1 : r % 3 ≠ 1) :
        ∃ (τ_k : ℕ) (π_k : ZMod d) (lam_k : E),
          lam_k ∈ cosetOfUnity (q + 1) d ε π_k ∧
          (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 τ_k lam_k ∧
          Int.gcd ((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ)) 3 = 1 ∧
          π_k + (((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ) : ℤ) : ZMod d) * k =
            (r : ZMod d) * k := by
      have ha_rel : a = b ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k.val : ℤ)) := by
        rw [zpow_sub_one_eq_sq hb0 hb6, eps_half_rel hrelB, ha_b]
      have hc₁_3 : c₁ ^ 3 = ε ^ (-(k.val : ℤ)) := by
        dsimp only [c₁]; rw [mul_pow, ha_rel, mul_pow, zpow_cube_sub_one hb6, one_mul,
          ← zpow_natCast (ε ^ _) 3, ← zpow_mul, ← zpow_natCast ε (j₁ * k.val),
          ← zpow_natCast (ε ^ _) 3, ← zpow_mul, ← zpow_add₀ hε_ne]
        refine eps_zpow_eq_of_zmod hε (zmod_intCast_eq_of_dvd ?_)
        rcases h6j2 with ⟨c, hc⟩; refine ⟨c * (k.val : ℤ), ?_⟩; push_cast
        linear_combination (k.val : ℤ) * hc
      have hc₁_q1 : c₁ ^ (q + 1) = 1 := by
        have hc₁_3d : (c₁ ^ 3) ^ d = 1 := by
          rw [hc₁_3, ← zpow_natCast (ε ^ _) d, ← zpow_mul, mul_comm _ (d : ℤ), zpow_mul,
            zpow_natCast, hε.pow_eq_one, one_zpow]
        rw [show q + 1 = 3 * d by omega, pow_mul, hc₁_3d]
      let π_k : ZMod d := ((-(2 * (j₂ : ℤ) + 1) * 3 * (k.val : ℤ) : ℤ) : ZMod d)
      have hlam_mem : c₁ ^ q ∈ cosetOfUnity (q + 1) d ε π_k := by
        refine mem_cosetOfUnity_of_pow_div_eq hd hε π_k ?_
        rw [hm3, ← pow_mul, mul_comm q 3, pow_mul, hc₁_3, zpow_q_mul, ← zpow_natCast ε π_k.val]
        refine eps_zpow_eq_of_zmod hε ?_
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; dsimp only [π_k]; push_cast
        have h6_zmod : ((6 * (j₂ : ℤ) + 4 : ℤ) : ZMod d) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h6j2
        have hq_zmod : ((q : ℤ) : ZMod d) = -1 := natCast_q_mod_d hd
        push_cast at h6_zmod hq_zmod
        linear_combination (k.val : ZMod d) * h6_zmod - (k.val : ZMod d) * hq_zmod
      have hc₂_rev : σ c₂ = c₁ ^ q * ε ^ k.val * c₂ := by
        have hc₁_q_inv : c₁ ^ q = c₁⁻¹ :=
          (inv_eq_of_mul_eq_one_left (by rw [← pow_succ c₁ q, hc₁_q1])).symm
        have hb_part : (b ^ (1 - (q : ℤ)))⁻¹ * b = b ^ (q : ℤ) := by
          rw [← zpow_neg, neg_sub]
          conv_lhs => rhs; rw [← zpow_one b]
          rw [← zpow_add₀ hb0, sub_add_cancel]
        have hε_part : (ε ^ ((2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k.val : ℤ)))⁻¹ *
            (ε ^ (j₁ * k.val))⁻¹ * ε ^ k.val * ε ^ (j₂ * k.val) =
            ε ^ (-((j₂ * k.val : ℕ) : ℤ)) := by
          rw [← zpow_natCast ε (j₁ * k.val), ← zpow_natCast ε k.val,
            ← zpow_natCast ε (j₂ * k.val), ← zpow_neg, ← zpow_neg,
            ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne]
          congr 1; push_cast; ring
        calc σ c₂ = b ^ (q : ℤ) * ε ^ (-((j₂ * k.val : ℕ) : ℤ)) := by
              dsimp only [c₂]
              rw [hσ, mul_pow, ← zpow_natCast b q, ← zpow_natCast ε (j₂ * k.val),
                eps_zpow_pow_q hd hε _]
          _ = ((b ^ (1 - (q : ℤ)))⁻¹ * b) *
                ((ε ^ ((2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k.val : ℤ)))⁻¹ *
                  (ε ^ (j₁ * k.val))⁻¹ * ε ^ k.val * ε ^ (j₂ * k.val)) := by
              rw [hb_part, hε_part]
          _ = c₁ ^ q * ε ^ k.val * c₂ := by
              rw [hc₁_q_inv]; dsimp only [c₁, c₂]; rw [ha_rel, mul_inv, mul_inv]; ring
      have hcop_t : Int.gcd ((r : ℤ) - 1) 3 = 1 := by
        rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega]; exact hcop_of_mod (by omega)
      refine ⟨1, π_k, c₁ ^ q, hlam_mem,
        trinomial_deg2_mem_cosetPolyClass_tau1 hm3 hσ k hc₁_q1
          (mul_ne_zero hb0 (pow_ne_zero _ hε_ne)) hc₂_rev hcop_k,
        by simpa [sub_eq_add_neg, add_assoc] using hcop_t, ?_⟩
      dsimp only [π_k]; push_cast; rw [ZMod.natCast_zmod_val]
      have h6_zmod : ((6 * (j₂ : ℤ) + 4 : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h6j2
      push_cast at h6_zmod; linear_combination -(k : ZMod d) * h6_zmod
    have make_tau2 (hb6 : (b ^ 3) ^ 2 = 1) (ha_b : a = b⁻¹ * (-1 : E) ^ k.val)
        (hrelSum : (j₁ : ℤ) + (j₂ : ℤ) + 1 ≡ ((d / 2 : ℕ) : ℤ) [ZMOD d])
        (hr_ne0 : r % 3 ≠ 0) :
        ∃ (τ_k : ℕ) (π_k : ZMod d) (lam_k : E),
          lam_k ∈ cosetOfUnity (q + 1) d ε π_k ∧
          (1 + C c₁ * X + C c₂ * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 τ_k lam_k ∧
          Int.gcd ((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ)) 3 = 1 ∧
          π_k + (((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ_k : ℤ) : ℤ) : ZMod d) * k =
            (r : ZMod d) * k := by
      have ha_rel : a = b ^ (q : ℤ) * ε ^ (-(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k.val : ℤ))) := by
        rw [zpow_q_eq_inv hb0 hb6, zpow_neg, eps_half_rel hrelSum, ha_b]
        rcases neg_one_pow_eq_or (R := E) k.val with hk | hk <;> rw [hk] <;> norm_num
      have hc₂_rev : σ c₂ = ε ^ k.val * c₁ := by
        dsimp only [c₁, c₂]; rw [hσ, mul_pow, ha_rel, ← zpow_natCast ε (j₂ * k.val),
          eps_zpow_pow_q hd hε _, ← zpow_natCast b q, ← zpow_natCast ε k.val,
          ← zpow_natCast ε (j₁ * k.val), mul_assoc (b ^ (q : ℤ)),
          mul_left_comm (ε ^ (k.val : ℤ)) (b ^ (q : ℤ)), ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne]
        congr 2; push_cast; ring
      have hc₁_rev : σ c₁ = ε ^ k.val * c₂ := by
        dsimp only [c₁, c₂]; rw [hσ, mul_pow, ha_rel, mul_pow, zpow_q_mul, zpow_q_mul,
          ← zpow_natCast ε (j₁ * k.val), eps_zpow_pow_q hd hε _, ← zpow_natCast ε k.val,
          ← zpow_natCast ε (j₂ * k.val), zpow_mul, zpow_natCast, zpow_natCast,
          pow_sq_eq_self hq b, mul_assoc, mul_left_comm (ε ^ (k.val : ℤ)) b,
          ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne]
        congr 1; refine eps_zpow_eq_of_zmod hε (zmod_intCast_eq_of_dvd ?_)
        rcases hd with ⟨c2, hc2⟩
        have hq_z : (q : ℤ) + 1 = (d : ℤ) * (c2 : ℤ) := by exact_mod_cast hc2
        refine ⟨-((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k.val : ℤ) * (c2 : ℤ), ?_⟩
        push_cast; linear_combination -((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k.val : ℤ) * hq_z
      refine ⟨2, 0, 1, ⟨one_pow _, by rw [ZMod.val_zero, pow_zero, one_pow]⟩,
        trinomial_deg2_mem_cosetPolyClass_tau2 hm3 σ k (mul_ne_zero hb0 (pow_ne_zero _ hε_ne))
          hc₂_rev hc₁_rev hcop_k,
        by simpa [sub_eq_add_neg, add_assoc] using hcop_of_mod hr_ne0, ?_⟩
      push_cast; ring
    have hsix_of_cube {x : E} (hx : x ^ 3 = 1 ∨ x ^ 3 = -1) : (x ^ 3) ^ 2 = 1 := by
      rcases hx with h1 | hm1 <;> [rw [h1, one_pow]; (rw [hm1]; norm_num)]
    have h2d_eq : 2 * ((d / 2 : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast Nat.mul_div_cancel' h2d
    rcases hrels with ⟨hr0, ha3, hb_eq, hrelA, hrelB⟩ |
        ⟨hr1, ha3, hb_pm, hrelA, hrelB⟩ | ⟨hr2, hb3, ha_pm, hrelA, hrelB⟩
    · have ha6 : (a ^ 3) ^ 2 = 1 := hsix_of_cube ha3
      have hb6 : (b ^ 3) ^ 2 = 1 := by
        rw [hb_eq, Odd.neg_pow (by decide : Odd 3), inv_pow,
          show (-(a ^ 3)⁻¹) ^ 2 = ((a ^ 3) ^ 2)⁻¹ by ring, ha6, inv_one]
      have h6j1 : (d : ℤ) ∣ 6 * (j₁ : ℤ) + 2 := by
        rcases Int.ModEq.dvd hrelA.symm with ⟨c1, hc1⟩
        rcases Int.ModEq.dvd hrelB.symm with ⟨c2, hc2⟩
        refine ⟨4 * c1 + 2 * c2 + 3, ?_⟩; linear_combination 4 * hc1 + 2 * hc2 + 3 * h2d_eq
      have h6j2 : (d : ℤ) ∣ 6 * (j₂ : ℤ) + 4 := by
        rcases Int.ModEq.dvd hrelA.symm with ⟨c1, hc1⟩
        rcases Int.ModEq.dvd hrelB.symm with ⟨c2, hc2⟩
        refine ⟨2 * c1 + 4 * c2 + 3, ?_⟩; linear_combination 2 * hc1 + 4 * hc2 + 3 * h2d_eq
      rcases ha3 with ha1 | ham1
      · rcases neg_one_pow_eq_or (R := E) k.val with hk1 | hkm1
        · refine make_tau1 hb6 ?_ hrelB h6j2 (by omega)
          rw [hk1, mul_one, hb_eq, neg_sq, inv_pow]
          exact mul_right_cancel₀ (pow_ne_zero 2 ha0) (by
            rw [inv_mul_cancel₀ (pow_ne_zero 2 ha0), ← pow_succ', ha1])
        · refine make_tau0 ha6 ?_ hrelA h6j1 (by omega)
          rw [hkm1, hb_eq]; exact mul_right_cancel₀ ha0 (by
            rw [neg_mul, inv_mul_cancel₀ ha0, show a ^ 2 * -1 * a = -(a ^ 3) by ring, ha1])
      · rcases neg_one_pow_eq_or (R := E) k.val with hk1 | hkm1
        · refine make_tau0 ha6 ?_ hrelA h6j1 (by omega)
          rw [hk1, mul_one, hb_eq]; exact mul_right_cancel₀ ha0 (by
            rw [neg_mul, inv_mul_cancel₀ ha0, show a ^ 2 * a = a ^ 3 by ring, ham1])
        · refine make_tau1 hb6 ?_ hrelB h6j2 (by omega)
          rw [hkm1, hb_eq, neg_sq, inv_pow]
          exact mul_right_cancel₀ (pow_ne_zero 2 ha0) (by
            rw [show (a ^ 2)⁻¹ * -1 * a ^ 2 = -(a ^ 2 * (a ^ 2)⁻¹) by ring,
              mul_inv_cancel₀ (pow_ne_zero 2 ha0), show a * a ^ 2 = a ^ 3 by ring, ham1])
    · have ha6 : (a ^ 3) ^ 2 = 1 := hsix_of_cube (Or.inr ha3)
      have hb6 : (b ^ 3) ^ 2 = 1 := by
        rcases hb_pm with rfl | rfl <;>
        [rw [show ((a ^ 2) ^ 3) ^ 2 = ((a ^ 3) ^ 2) ^ 2 by ring, ha6, one_pow];
         rw [show ((-a ^ 2) ^ 3) ^ 2 = ((a ^ 3) ^ 2) ^ 2 by ring, ha6, one_pow]]
      have h6j1 : (d : ℤ) ∣ 6 * (j₁ : ℤ) + 2 := by
        rcases Int.ModEq.dvd hrelA.symm with ⟨c1, hc1⟩
        rcases Int.ModEq.dvd hrelB.symm with ⟨c2, hc2⟩
        refine ⟨2 * c1 + 2 * c2 + 2, ?_⟩; linear_combination 2 * hc1 + 2 * hc2 + 2 * h2d_eq
      rcases hb_pm with rfl | rfl
      · rcases neg_one_pow_eq_or (R := E) k.val with hk1 | hkm1
        · refine make_tau0 ha6 (by rw [hk1, mul_one]) hrelA h6j1 (by omega)
        · refine make_tau2 hb6 ?_ hrelB (by omega)
          rw [hkm1]; exact mul_right_cancel₀ (pow_ne_zero 2 ha0) (by
            rw [show (a ^ 2)⁻¹ * -1 * a ^ 2 = -(a ^ 2 * (a ^ 2)⁻¹) by ring,
              mul_inv_cancel₀ (pow_ne_zero 2 ha0), show a * a ^ 2 = a ^ 3 by ring, ha3])
      · rcases neg_one_pow_eq_or (R := E) k.val with hk1 | hkm1
        · refine make_tau2 hb6 ?_ hrelB (by omega)
          rw [hk1, mul_one]; exact mul_right_cancel₀ (pow_ne_zero 2 ha0) (by
            rw [inv_neg, neg_mul, inv_mul_cancel₀ (pow_ne_zero 2 ha0), ← pow_succ', ha3])
        · refine make_tau0 ha6 (by rw [hkm1]; ring) hrelA h6j1 (by omega)
    · have hb6 : (b ^ 3) ^ 2 = 1 := hsix_of_cube (Or.inr hb3)
      have h6j2 : (d : ℤ) ∣ 6 * (j₂ : ℤ) + 4 := by
        rcases Int.ModEq.dvd hrelA.symm with ⟨c1, hc1⟩
        rcases Int.ModEq.dvd hrelB.symm with ⟨c2, hc2⟩
        refine ⟨2 * c1 + 2 * c2 + 2, ?_⟩; linear_combination 2 * hc1 + 2 * hc2 + 2 * h2d_eq
      rcases ha_pm with rfl | rfl
      · rcases neg_one_pow_eq_or (R := E) k.val with hk1 | hkm1
        · refine make_tau2 hb6 (by rw [hk1, mul_one]) hrelA (by omega)
        · refine make_tau1 hb6 ?_ hrelB h6j2 (by omega)
          rw [hkm1]; exact mul_right_cancel₀ hb0 (by
            rw [inv_mul_cancel₀ hb0, show b ^ 2 * -1 * b = -(b ^ 3) by ring, hb3, neg_neg])
      · rcases neg_one_pow_eq_or (R := E) k.val with hk1 | hkm1
        · refine make_tau1 hb6 ?_ hrelB h6j2 (by omega)
          rw [hk1, mul_one]; exact mul_right_cancel₀ hb0 (by
            rw [neg_mul, inv_mul_cancel₀ hb0, show b ^ 2 * b = b ^ 3 by ring, hb3])
        · refine make_tau2 hb6 (by rw [hkm1]; ring) hrelA (by omega)
  choose τ π lam hlam_all hLk_all hcop_all hπ_all using hex_k
  rw [← hA_idx]
  refine ((isPermutation_cosetIndexPoly_iff hq hd hε hσ hr A).mpr
    ⟨fun _ ↦ 0, fun _ ↦ 2, τ, π, lam,
      fun k ↦ 1 + C (a * ε ^ (j₁ * k.val)) * X + C (b * ε ^ (j₂ * k.val)) * X ^ 2,
      fun k ↦ ⟨by dsimp only; rw [hm3]; decide, hlam_all k, hLk_all k, by simpa using hCk_eq k⟩,
      hcop_r, fun k ↦ ?_, ?_⟩).1
  · have hm3_z : ((q : ℤ) + 1) / (d : ℤ) = 3 := by
      have h1 : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1, ← Int.natCast_ediv, hm3]; rfl
    rw [hm3_z]; exact hcop_all k
  · have heq : (fun k : ZMod d ↦
        π k + (((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 + (τ k : ℤ) : ℤ) : ZMod d) * k) =
        fun k : ZMod d ↦ (r : ZMod d) * k := funext hπ_all
    dsimp only; push_cast at heq ⊢; rw [heq]; have : NeZero d := ⟨hd_pos.ne'⟩
    have hcop_rd' : Nat.Coprime r d := by rw [hd_def]; exact hcop_rd
    exact (ZMod.unitOfCoprime r hcop_rd').mulLeft_bijective

end FourClasses

end Papers.arxiv_2204_01545
