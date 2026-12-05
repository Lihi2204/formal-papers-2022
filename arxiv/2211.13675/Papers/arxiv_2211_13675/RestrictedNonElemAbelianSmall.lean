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
public import Mathlib.Data.ZMod.Basic

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.OrderOfElement

/-!
# Small-Order Classification, Positive Witnesses, and $\mathbb{Z}_{11}$ Impossibility

This module formalizes the small-order abelian group classification ($|G| \in \{2, 4, 7, 11, 16\}$),
the three positive non-elementary-abelian witnesses ($\mathbb{Z}_4$, $\mathbb{Z}_7$, and
$(\mathbb{Z}_2 \times \mathbb{Z}_2) \times \mathbb{Z}_4$), and the non-existence of a perfect
restricted $2$-basis in $\mathbb{Z}_{11}$ from Section 3 (lines 231–237) of B. Bajnok, C. Berson,
and H. A. Just, *On Perfect Bases in Finite Abelian Groups*, `arXiv:2211.13675`.

## Main declarations

- `Papers.arxiv_2211_13675.isElemAbelian2Group_of_card_eq_two`
- `Papers.arxiv_2211_13675.addEquiv_zmod_four_or_elemAbelian2_of_card_eq_four`
- `Papers.arxiv_2211_13675.addEquiv_zmod_of_card_prime`
- `Papers.arxiv_2211_13675.classification_card_sixteen`
- `Papers.arxiv_2211_13675.isPerfectRestrictedAddBasis_zmod_four`,
  `Papers.arxiv_2211_13675.isPerfectRestrictedAddBasis_zmod_seven`,
  `Papers.arxiv_2211_13675.isPerfectRestrictedAddBasis_zmod_two_sq_prod_zmod_four`
- `Papers.arxiv_2211_13675.not_exists_isPerfectRestrictedAddBasis_zmod_eleven`

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2211_13675

section SmallGroups

/-- Every additive group of order $2$ is an elementary abelian $2$-group. -/
theorem isElemAbelian2Group_of_card_eq_two {G : Type*} [AddCommGroup G]
    (hcard : Nat.card G = 2) : IsElemAbelian2Group G := by
  intro g
  have hdvd : addOrderOf g ∣ 2 := hcard ▸ addOrderOf_dvd_natCard g
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

/-- Every finite additive abelian group of order $4$ is either isomorphic to $\mathbb{Z}_4$ or an
elementary abelian $2$-group. -/
theorem addEquiv_zmod_four_or_elemAbelian2_of_card_eq_four {G : Type*} [AddCommGroup G] [Finite G]
    (hcard : Nat.card G = 4) :
    Nonempty (G ≃+ ZMod 4) ∨ IsElemAbelian2Group G := by
  classical
  obtain ⟨ι, p, e, _, hp, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
  let _ := Fintype.ofFinite ι
  have hprod : ∏ i : ι, p i ^ e i = 4 := by
    have hc := Nat.card_congr iso.toEquiv
    rw [hcard, Nat.card_pi] at hc
    simpa [Nat.card_zmod] using hc.symm
  have hp2 : ∀ i : ι, p i = 2 := by
    intro i
    have hdvd1 : p i ∣ p i ^ e i := dvd_pow_self (p i) (by have := he i; omega)
    have hdvd2 : p i ^ e i ∣ 4 := hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdvd : p i ∣ 2 ^ 2 := dvd_trans hdvd1 hdvd2
    exact (Nat.prime_dvd_prime_iff_eq (hp i) Nat.prime_two).mp ((hp i).dvd_of_dvd_pow hdvd)
  have hsum : ∑ i : ι, e i = 2 := by
    have hpow : 2 ^ ∑ i : ι, e i = 2 ^ 2 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      calc ∏ i : ι, 2 ^ e i = ∏ i : ι, p i ^ e i :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hp2 i]
        _ = 4 := hprod
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  by_cases hall : ∀ i : ι, e i = 1
  · right
    refine (isElemAbelian2Group_congr iso.symm).mp fun x ↦ ?_
    ext i
    have hpe : p i ^ e i = 2 := by rw [hp2 i, hall i, pow_one]
    simp only [Pi.smul_apply, Pi.zero_apply]
    have h0 : (p i ^ e i) • (x i) = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact (congrArg (· • x i) hpe.symm).trans h0
  · left
    push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hei₀_ge : 2 ≤ e i₀ := by have := he i₀; omega
    have huniq : ∀ i : ι, i = i₀ := by
      intro i
      by_contra hne
      have hsub : ({i₀, i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle : e i₀ + e i ≤ ∑ j : ι, e j := by
        rw [← Finset.sum_pair (Ne.symm hne)]
        exact Finset.sum_le_sum_of_subset hsub
      have := he i
      omega
    let _ : Unique ι := ⟨⟨i₀⟩, huniq⟩
    have hpe0 : p default ^ e default = 4 := by
      rw [← hprod, Fintype.prod_unique]
    refine ⟨iso.trans ((AddEquiv.piUnique (fun i : ι ↦ ZMod (p i ^ e i))).trans ?_)⟩
    exact (ZMod.ringEquivCongr hpe0).toAddEquiv

/-- Every finite additive abelian group of prime order $p$ is isomorphic to $\mathbb{Z}_p$. -/
theorem addEquiv_zmod_of_card_prime {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : Nonempty (G ≃+ ZMod p) := by
  classical
  obtain ⟨ι, q, e, _, hq, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
  let _ := Fintype.ofFinite ι
  have hprod : ∏ i : ι, q i ^ e i = p := by
    have hc := Nat.card_congr iso.toEquiv
    rw [hcard, Nat.card_pi] at hc
    simpa [Nat.card_zmod] using hc.symm
  have hge2 : ∀ i : ι, 2 ≤ q i ^ e i := by
    intro i
    calc 2 ≤ q i := (hq i).two_le
      _ = q i ^ 1 := (pow_one _).symm
      _ ≤ q i ^ e i := Nat.pow_le_pow_right (hq i).pos (he i)
  have hne_empty : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at hprod
    exact hp.ne_one hprod.symm
  obtain ⟨i₀⟩ := hne_empty
  have huniq : ∀ i : ι, i = i₀ := by
    intro i
    by_contra hne
    have hsub : ({i₀, i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : ∏ j ∈ ({i₀, i} : Finset ι), q j ^ e j = q i₀ ^ e i₀ * q i ^ e i :=
      Finset.prod_pair (Ne.symm hne)
    have hdvd : q i₀ ^ e i₀ * q i ^ e i ∣ p := by
      rw [← hprod, ← hpair]
      exact Finset.prod_dvd_prod_of_subset ({i₀, i}) Finset.univ (fun j ↦ q j ^ e j) hsub
    have hle := Nat.le_of_dvd hp.pos hdvd
    have hgt : p < q i₀ ^ e i₀ * q i ^ e i := by
      have h1 : q i₀ ^ e i₀ = p := by
        have hd1 : q i₀ ^ e i₀ ∣ p := hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
        exact (hp.dvd_iff_eq (by have := hge2 i₀; omega)).mp hd1 |>.symm
      have h2 := hge2 i
      nlinarith [hp.two_le]
    omega
  let _ : Unique ι := ⟨⟨i₀⟩, huniq⟩
  have hqe0 : q default ^ e default = p := by
    rw [← hprod, Fintype.prod_unique]
  refine ⟨iso.trans ((AddEquiv.piUnique (fun i : ι ↦ ZMod (q i ^ e i))).trans ?_)⟩
  exact (ZMod.ringEquivCongr hqe0).toAddEquiv

/-- Every finite additive abelian group of order $16$ is either an elementary abelian $2$-group or
isomorphic to one of $\mathbb{Z}_{16}$, $\mathbb{Z}_2 \times \mathbb{Z}_8$,
$\mathbb{Z}_4 \times \mathbb{Z}_4$, or $(\mathbb{Z}_2 \times \mathbb{Z}_2) \times \mathbb{Z}_4$. -/
theorem classification_card_sixteen {G : Type*} [AddCommGroup G] [Finite G]
    (hcard : Nat.card G = 16) :
    IsElemAbelian2Group G ∨
      Nonempty (G ≃+ ZMod 16) ∨
      Nonempty (G ≃+ ZMod 2 × ZMod 8) ∨
      Nonempty (G ≃+ ZMod 4 × ZMod 4) ∨
      Nonempty (G ≃+ (ZMod 2 × ZMod 2) × ZMod 4) := by
  classical
  obtain ⟨ι, p, e, _, hp, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
  let _ := Fintype.ofFinite ι
  have hprod : ∏ i : ι, p i ^ e i = 16 := by
    have hc := Nat.card_congr iso.toEquiv
    rw [hcard, Nat.card_pi] at hc
    simpa [Nat.card_zmod] using hc.symm
  have hp2 : ∀ i : ι, p i = 2 := by
    intro i
    have hdvd1 : p i ∣ p i ^ e i := dvd_pow_self (p i) (by have := he i; omega)
    have hdvd2 : p i ^ e i ∣ 16 := hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdvd : p i ∣ 2 ^ 4 := dvd_trans hdvd1 hdvd2
    exact (Nat.prime_dvd_prime_iff_eq (hp i) Nat.prime_two).mp ((hp i).dvd_of_dvd_pow hdvd)
  have hsum : ∑ i : ι, e i = 4 := by
    have hpow : 2 ^ ∑ i : ι, e i = 2 ^ 4 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      calc ∏ i : ι, 2 ^ e i = ∏ i : ι, p i ^ e i :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hp2 i]
        _ = 16 := hprod
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  let n := Fintype.card ι
  let eqv := Fintype.equivFin ι
  let f : Fin n → ℕ := fun j ↦ e (eqv.symm j)
  have hf_pos : ∀ j : Fin n, 1 ≤ f j := fun j ↦ he (eqv.symm j)
  have hf_sum : ∑ j : Fin n, f j = 4 := by
    simpa [f] using (Equiv.sum_comp eqv.symm e).trans hsum
  have hn_le : n ≤ 4 := by
    calc n = ∑ _ : Fin n, 1 := by simp [n]
      _ ≤ ∑ j : Fin n, f j := Finset.sum_le_sum fun j _ ↦ hf_pos j
      _ = 4 := hf_sum
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hemp : IsEmpty (Fin n) := Fin.isEmpty_iff.mpr hn0
    simp at hf_sum
  let isoFin : G ≃+ ∀ j : Fin n, ZMod (2 ^ f j) :=
    iso.trans ((AddEquiv.piCongrRight fun i ↦
      (ZMod.ringEquivCongr (by rw [hp2 i]; simp [f])).toAddEquiv).trans
      ((RingEquiv.piCongrLeft (fun j : Fin n ↦ ZMod (2 ^ f j)) eqv).toAddEquiv))
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with hn1 | hn2 | hn3 | hn4
  · right; left
    let j0 : Fin n := ⟨0, by omega⟩
    let _ : Unique (Fin n) := ⟨⟨j0⟩, fun j ↦ Fin.ext (by have := j.2; omega)⟩
    have hf0 : 2 ^ f default = 16 := by
      have h1 : f default = 4 := by
        simpa [Finset.univ_unique] using hf_sum
      rw [h1]
      rfl
    exact ⟨isoFin.trans ((AddEquiv.piUnique _).trans (ZMod.ringEquivCongr hf0).toAddEquiv)⟩
  · right; right
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := fun h ↦ by
      have := congrArg Fin.val h; simp [j0, j1] at this
    have huniv2 : (Finset.univ : Finset (Fin n)) = {j0, j1} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := j.2
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    have hf_sum2 : f j0 + f j1 = 4 := by
      rw [← hf_sum, huniv2, Finset.sum_pair hj01]
    have h0 := hf_pos j0
    have h1 := hf_pos j1
    let iso2 : G ≃+ ZMod (2 ^ f j0) × ZMod (2 ^ f j1) :=
      isoFin.trans
        { toFun := fun v ↦ (v j0, v j1)
          invFun := fun p j ↦
            if h : j = j0 then h ▸ p.1
            else (Fin.ext (by have := j.2; have : j.val ≠ 0 := fun h0' ↦ h (Fin.ext h0'); omega) :
              j = j1) ▸ p.2
          left_inv := fun v ↦ by
            ext j
            have := j.2
            rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
            · have hj : j = j0 := Fin.ext h; subst hj; simp
            · have hj : j = j1 := Fin.ext h; subst hj; simp [hj01.symm]
          right_inv := fun ⟨_, _⟩ ↦ by simp [hj01.symm]
          map_add' := fun v w ↦ by
            ext <;> simp }
    rcases (by omega : (f j0 = 1 ∧ f j1 = 3) ∨ (f j0 = 2 ∧ f j1 = 2) ∨ (f j0 = 3 ∧ f j1 = 1)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have e0 : ZMod (2 ^ f j0) ≃+ ZMod 2 :=
        (ZMod.ringEquivCongr (by rw [ha]; rfl)).toAddEquiv
      have e1 : ZMod (2 ^ f j1) ≃+ ZMod 8 :=
        (ZMod.ringEquivCongr (by rw [hb]; rfl)).toAddEquiv
      exact ⟨iso2.trans (e0.prodCongr e1)⟩
    · right; left
      have e0 : ZMod (2 ^ f j0) ≃+ ZMod 4 :=
        (ZMod.ringEquivCongr (by rw [ha]; rfl)).toAddEquiv
      have e1 : ZMod (2 ^ f j1) ≃+ ZMod 4 :=
        (ZMod.ringEquivCongr (by rw [hb]; rfl)).toAddEquiv
      exact ⟨iso2.trans (e0.prodCongr e1)⟩
    · left
      have e0 : ZMod (2 ^ f j0) ≃+ ZMod 8 :=
        (ZMod.ringEquivCongr (by rw [ha]; rfl)).toAddEquiv
      have e1 : ZMod (2 ^ f j1) ≃+ ZMod 2 :=
        (ZMod.ringEquivCongr (by rw [hb]; rfl)).toAddEquiv
      exact ⟨iso2.trans ((e0.prodCongr e1).trans AddEquiv.prodComm)⟩
  · right; right; right; right
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    let j2 : Fin n := ⟨2, by omega⟩
    have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; simp [j0, j1] at this
    have hj02 : j0 ≠ j2 := fun h ↦ by have := congrArg Fin.val h; simp [j0, j2] at this
    have hj12 : j1 ≠ j2 := fun h ↦ by have := congrArg Fin.val h; simp [j1, j2] at this
    have huniv3 : (Finset.univ : Finset (Fin n)) = {j0, j1, j2} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := j.2
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    have hf_sum3 : f j0 + (f j1 + f j2) = 4 := by
      rw [← hf_sum, huniv3,
        Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_pair hj12]
    have h0 := hf_pos j0; have h1 := hf_pos j1; have h2 := hf_pos j2
    let iso3 : G ≃+ ZMod (2 ^ f j0) × ZMod (2 ^ f j1) × ZMod (2 ^ f j2) :=
      isoFin.trans
        { toFun := fun v ↦ (v j0, v j1, v j2)
          invFun := fun p j ↦
            if h0' : j = j0 then h0' ▸ p.1
            else if h1' : j = j1 then h1' ▸ p.2.1
            else (Fin.ext (by
              have := j.2
              have hv0 : j.val ≠ 0 := fun hv ↦ h0' (Fin.ext hv)
              have hv1 : j.val ≠ 1 := fun hv ↦ h1' (Fin.ext hv)
              omega) : j = j2) ▸ p.2.2
          left_inv := fun v ↦ by
            ext j
            have := j.2
            rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with h | h | h
            · have hj : j = j0 := Fin.ext h; subst hj; simp
            · have hj : j = j1 := Fin.ext h; subst hj; simp [hj01.symm]
            · have hj : j = j2 := Fin.ext h; subst hj; simp [hj02.symm, hj12.symm]
          right_inv := fun ⟨_, _, _⟩ ↦ by simp [hj01.symm, hj02.symm, hj12.symm]
          map_add' := fun v w ↦ by
            ext <;> simp }
    rcases (by omega : (f j0 = 2 ∧ f j1 = 1 ∧ f j2 = 1) ∨
        (f j0 = 1 ∧ f j1 = 2 ∧ f j2 = 1) ∨ (f j0 = 1 ∧ f j1 = 1 ∧ f j2 = 2)) with
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · let e0 : ZMod (2 ^ f j0) ≃+ ZMod 4 := (ZMod.ringEquivCongr (by rw [ha]; rfl)).toAddEquiv
      let e1 : ZMod (2 ^ f j1) ≃+ ZMod 2 := (ZMod.ringEquivCongr (by rw [hb]; rfl)).toAddEquiv
      let e2 : ZMod (2 ^ f j2) ≃+ ZMod 2 := (ZMod.ringEquivCongr (by rw [hc]; rfl)).toAddEquiv
      let psi : ZMod (2 ^ f j0) × ZMod (2 ^ f j1) × ZMod (2 ^ f j2) ≃+
          (ZMod 2 × ZMod 2) × ZMod 4 :=
        { toFun := fun v ↦ ((e1 v.2.1, e2 v.2.2), e0 v.1)
          invFun := fun p ↦ (e0.symm p.2, e1.symm p.1.1, e2.symm p.1.2)
          left_inv := fun ⟨_, _, _⟩ ↦ by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
          map_add' := fun _ _ ↦ by simp }
      exact ⟨iso3.trans psi⟩
    · let e0 : ZMod (2 ^ f j0) ≃+ ZMod 2 := (ZMod.ringEquivCongr (by rw [ha]; rfl)).toAddEquiv
      let e1 : ZMod (2 ^ f j1) ≃+ ZMod 4 := (ZMod.ringEquivCongr (by rw [hb]; rfl)).toAddEquiv
      let e2 : ZMod (2 ^ f j2) ≃+ ZMod 2 := (ZMod.ringEquivCongr (by rw [hc]; rfl)).toAddEquiv
      let psi : ZMod (2 ^ f j0) × ZMod (2 ^ f j1) × ZMod (2 ^ f j2) ≃+
          (ZMod 2 × ZMod 2) × ZMod 4 :=
        { toFun := fun v ↦ ((e0 v.1, e2 v.2.2), e1 v.2.1)
          invFun := fun p ↦ (e0.symm p.1.1, e1.symm p.2, e2.symm p.1.2)
          left_inv := fun ⟨_, _, _⟩ ↦ by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
          map_add' := fun _ _ ↦ by simp }
      exact ⟨iso3.trans psi⟩
    · let e0 : ZMod (2 ^ f j0) ≃+ ZMod 2 := (ZMod.ringEquivCongr (by rw [ha]; rfl)).toAddEquiv
      let e1 : ZMod (2 ^ f j1) ≃+ ZMod 2 := (ZMod.ringEquivCongr (by rw [hb]; rfl)).toAddEquiv
      let e2 : ZMod (2 ^ f j2) ≃+ ZMod 4 := (ZMod.ringEquivCongr (by rw [hc]; rfl)).toAddEquiv
      let psi : ZMod (2 ^ f j0) × ZMod (2 ^ f j1) × ZMod (2 ^ f j2) ≃+
          (ZMod 2 × ZMod 2) × ZMod 4 :=
        { toFun := fun v ↦ ((e0 v.1, e1 v.2.1), e2 v.2.2)
          invFun := fun p ↦ (e0.symm p.1.1, e1.symm p.1.2, e2.symm p.2)
          left_inv := fun ⟨_, _, _⟩ ↦ by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
          map_add' := fun _ _ ↦ by simp }
      exact ⟨iso3.trans psi⟩
  · left
    have hfj_eq1 : ∀ j : Fin n, f j = 1 := by
      intro j₀
      by_contra hne1
      have hge2 : 2 ≤ f j₀ := by have := hf_pos j₀; omega
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)
      have hrest : n - 1 ≤ ∑ j ∈ Finset.univ.erase j₀, f j := by
        calc n - 1 = (Finset.univ.erase j₀).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
          _ = ∑ _ ∈ Finset.univ.erase j₀, 1 := by simp
          _ ≤ ∑ j ∈ Finset.univ.erase j₀, f j := Finset.sum_le_sum fun j _ ↦ hf_pos j
      omega
    refine (isElemAbelian2Group_congr isoFin.symm).mp fun v ↦ ?_
    ext j
    simp only [Pi.smul_apply, Pi.zero_apply]
    have hf : 2 ^ f j = 2 := by rw [hfj_eq1 j]; rfl
    have h0' : (2 ^ f j) • v j = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact (congrArg (· • v j) hf.symm).trans h0'

/-- Explicit perfect restricted $2$-basis $\{1, 2\}$ in $\mathbb{Z}_4$ (Section 3, line 233). -/
theorem isPerfectRestrictedAddBasis_zmod_four :
    IsPerfectRestrictedAddBasis ({(1 : ZMod 4), (2 : ZMod 4)} : Finset (ZMod 4)) 2 := by
  decide

/-- Explicit perfect restricted $2$-basis $\{1, 2, 4\}$ in $\mathbb{Z}_7$ (Section 3, line 234). -/
theorem isPerfectRestrictedAddBasis_zmod_seven :
    IsPerfectRestrictedAddBasis
      ({(1 : ZMod 7), (2 : ZMod 7), (4 : ZMod 7)} : Finset (ZMod 7)) 2 := by
  decide

/-- Explicit perfect restricted $2$-basis
$\{(0, 0, 2), (0, 0, 3), (0, 1, 1), (1, 0, 1), (1, 1, 1)\}$ in
$(\mathbb{Z}_2 \times \mathbb{Z}_2) \times \mathbb{Z}_4$ (Section 3, line 235). -/
theorem isPerfectRestrictedAddBasis_zmod_two_sq_prod_zmod_four :
    IsPerfectRestrictedAddBasis
      ({(((0 : ZMod 2), (0 : ZMod 2)), (2 : ZMod 4)),
        (((0 : ZMod 2), (0 : ZMod 2)), (3 : ZMod 4)),
        (((0 : ZMod 2), (1 : ZMod 2)), (1 : ZMod 4)),
        (((1 : ZMod 2), (0 : ZMod 2)), (1 : ZMod 4)),
        (((1 : ZMod 2), (1 : ZMod 2)), (1 : ZMod 4))} :
        Finset ((ZMod 2 × ZMod 2) × ZMod 4)) 2 := by
  decide

private def sums4 {α : Type*} [Zero α] [Add α] (x0 x1 x2 x3 : α) : List α :=
  [0, x0, x1, x2, x3, x0 + x1, x0 + x2, x0 + x3, x1 + x2, x1 + x3, x2 + x3]

private lemma mem_sums4_of_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {x0 x1 x2 x3 : G} {S : Finset G} (hS : S ⊆ ({x0, x1, x2, x3} : Finset G))
    (hSc : S.card ≤ 2) :
    (∑ x ∈ S, x) ∈ sums4 x0 x1 x2 x3 := by
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    simp [sums4]
  · rcases Finset.card_eq_one.mp h1 with ⟨a, hSa⟩
    subst hSa
    rw [Finset.sum_singleton]
    have ha := hS (Finset.mem_singleton_self a)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [sums4]
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hSab⟩
    subst hSab
    rw [Finset.sum_pair hab]
    have ha := hS (Finset.mem_insert_self a {b})
    have hb := hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | (simp only [sums4, List.mem_cons, List.not_mem_nil, or_false];
         first | tauto | (rw [add_comm]; tauto))

private lemma nodup_sums4_of_isPerfectRestrictedAddBasis {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : Fintype.card G = 11) {x0 x1 x2 x3 : G}
    (hB : IsPerfectRestrictedAddBasis ({x0, x1, x2, x3} : Finset G) 2) :
    (sums4 x0 x1 x2 x3).Nodup := by
  let l := sums4 x0 x1 x2 x3
  have hlen : Fintype.card (Fin l.length) = Fintype.card G := by
    rw [Fintype.card_fin, hG]
    rfl
  have hsurj : Function.Surjective fun i : Fin l.length ↦ l[i] := by
    intro g
    rcases hB g with ⟨⟨S, hSA, hSc⟩, hsum, _⟩
    have hmem : g ∈ l := hsum ▸ mem_sums4_of_subset hSA hSc
    rcases List.mem_iff_get.mp hmem with ⟨i, hi⟩
    exact ⟨i, hi⟩
  have hinj : Function.Injective fun i : Fin l.length ↦ l[i] :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hlen⟩).1
  exact List.nodup_iff_injective_get.mpr hinj

private theorem zmod11_check :
    ∀ a : Fin 11, 1 < a.val →
      ∀ b : Fin 11, a.val < b.val →
        ∀ c : Fin 11, b.val < c.val →
          ¬ (sums4 (1 : ZMod 11) (a.val : ZMod 11) (b.val : ZMod 11) (c.val : ZMod 11)).Nodup := by
  decide

/-- Non-existence of a perfect restricted $2$-basis in $\mathbb{Z}_{11}$ (Section 3, line 237). -/
theorem not_exists_isPerfectRestrictedAddBasis_zmod_eleven :
    ¬ ∃ A : Finset (ZMod 11), IsPerfectRestrictedAddBasis A 2 := by
  rintro ⟨A, hA⟩
  have hcardG := hA.card_group_eq
  rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hcardG
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at hcardG
  have hAcard : A.card = 4 := by
    by_cases hle : A.card ≤ 5
    · interval_cases h : A.card <;> simp_all [Nat.choose]
    · have hmono : (5 : ℕ).choose 2 ≤ A.card.choose 2 := Nat.choose_mono 2 (by omega)
      have hc5 : (5 : ℕ).choose 2 = 10 := by decide
      omega
  have h0A : (0 : ZMod 11) ∉ A := hA.zero_notMem (by decide)
  obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have ha0 : a ≠ 0 := fun h ↦ h0A (h ▸ haA)
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  let u : (ZMod 11)ˣ := Units.mk0 a ha0
  let e : ZMod 11 ≃+ ZMod 11 := DistribMulAction.toAddEquiv (ZMod 11) u⁻¹
  have hB : IsPerfectRestrictedAddBasis (A.map e.toEquiv.toEmbedding) 2 := hA.addEquiv_congr e
  let B := A.map e.toEquiv.toEmbedding
  have hBcard : B.card = 4 := by simp [B, hAcard]
  have h0B : (0 : ZMod 11) ∉ B := hB.zero_notMem (by decide)
  have h1B : (1 : ZMod 11) ∈ B := by
    rw [Finset.mem_map]
    refine ⟨a, haA, ?_⟩
    simp only [Function.Embedding.coeFn_mk, e]
    exact inv_mul_cancel₀ ha0
  let toFin : ZMod 11 ↪ Fin 11 :=
    ⟨fun x ↦ ⟨x.val, x.val_lt⟩, fun x y h ↦ ZMod.val_injective 11 (congrArg Fin.val h)⟩
  let BFin : Finset (Fin 11) := B.map toFin
  have hBFin_card : BFin.card = 4 := by rw [Finset.card_map, hBcard]
  let l := BFin.sort (· ≤ ·)
  have hl_len : l.length = 4 := by rw [Finset.length_sort, hBFin_card]
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hl_nodup : l.Nodup := Finset.sort_nodup _ _
  match hm : l with
  | [x0, x1, x2, x3] =>
    have hBeq : B =
        ({(x0.val : ZMod 11), (x1.val : ZMod 11),
          (x2.val : ZMod 11), (x3.val : ZMod 11)} : Finset (ZMod 11)) := by
      ext z
      have hmem : z ∈ B ↔ toFin z ∈ BFin := (Finset.mem_map' toFin).symm
      rw [hmem, ← Finset.mem_sort (· ≤ ·)]
      change toFin z ∈ l ↔ _
      rw [hm]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · left; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 11 ↦ (u.val : ZMod 11)) h
        · right; left; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 11 ↦ (u.val : ZMod 11)) h
        · right; right; left; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 11 ↦ (u.val : ZMod 11)) h
        · right; right; right; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 11 ↦ (u.val : ZMod 11)) h
      · rintro (rfl | rfl | rfl | rfl)
        · left; exact Fin.ext (ZMod.val_natCast_of_lt x0.2)
        · right; left; exact Fin.ext (ZMod.val_natCast_of_lt x1.2)
        · right; right; left; exact Fin.ext (ZMod.val_natCast_of_lt x2.2)
        · right; right; right; exact Fin.ext (ZMod.val_natCast_of_lt x3.2)
    have h01 : x0.val < x1.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp hl_sorted).1 x1 (by simp))
      (fun h ↦ (List.nodup_cons.mp hl_nodup).1 (by simp [Fin.ext h]))
    have h12 : x1.val < x2.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).1 x2 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hl_nodup).2).1 (by simp [Fin.ext h]))
    have h23 : x2.val < x3.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).2).1
        x3 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hl_nodup).2).2).1 (by simp [Fin.ext h]))
    have hx0_pos : 0 < x0.val := by
      by_contra h0
      have hx00 : (x0.val : ZMod 11) = 0 := by
        have : x0.val = 0 := by omega
        rw [this]; rfl
      exact h0B (hBeq ▸ hx00 ▸ by simp)
    have hx0_one : x0.val = 1 := by
      have h1mem : (1 : ZMod 11) ∈
          ({(x0.val : ZMod 11), (x1.val : ZMod 11),
            (x2.val : ZMod 11), (x3.val : ZMod 11)} : Finset (ZMod 11)) := hBeq ▸ h1B
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
      rcases h1mem with h | h | h | h
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_one, ZMod.val_natCast_of_lt x0.2] at hv; exact hv.symm
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_one, ZMod.val_natCast_of_lt x1.2] at hv; omega
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_one, ZMod.val_natCast_of_lt x2.2] at hv; omega
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_one, ZMod.val_natCast_of_lt x3.2] at hv; omega
    have hBeq' : ({(1 : ZMod 11), (x1.val : ZMod 11), (x2.val : ZMod 11),
        (x3.val : ZMod 11)} : Finset (ZMod 11)) = B := by
      rw [hBeq, hx0_one]; simp
    change IsPerfectRestrictedAddBasis B 2 at hB
    have hnd := nodup_sums4_of_isPerfectRestrictedAddBasis
      (by decide : Fintype.card (ZMod 11) = 11) (hBeq' ▸ hB)
    exact zmod11_check x1 (hx0_one ▸ h01) x2 h12 x3 h23 hnd
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hl_len

end SmallGroups

end Papers.arxiv_2211_13675
