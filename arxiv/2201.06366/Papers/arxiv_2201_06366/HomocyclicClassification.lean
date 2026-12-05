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

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2201_06366.Defs

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality
import PaperLib.GroupTheory.Torsion.Homocyclic
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2201_06366.CocyclicCover
import Papers.arxiv_2201_06366.ElementaryAbelian
import Papers.arxiv_2201_06366.PrimaryCocyclic


/-!
# Homocyclic Classification of Cocyclic Subgroups

Equal-cardinality isomorphism of cocyclic subgroups in finite abelian homocyclic $p$-groups,
existence of equal-order non-isomorphic cocyclic pairs in non-homocyclic Sylow components, and
the isomorphism-class count characterization of finite abelian groups with homocyclic Sylow
subgroups.

## Main declarations

- `cocyclic_homocyclic_pGroup_card_eq`: in a homocyclic finite abelian $p$-group $P$, cocyclic
  subgroups $H, K \le P$ with $|H| = |K|$ are isomorphic.
- `exists_not_mulEquiv_cocyclic_of_not_isHomocyclic_pGroup`: a non-homocyclic finite abelian
  $p$-group $P$ contains two non-isomorphic cocyclic subgroups of equal order.
- `exists_not_mulEquiv_cocyclic_of_not_isHomocyclic`: if some Sylow $p$-subgroup of a finite
  abelian group $G$ is not homocyclic, then $G$ has two non-isomorphic cocyclic subgroups of the
  same order (Corollary 2.4(i) of `[AT]`).
- `nonempty_mulEquiv_iff_card_eq_of_isHomocyclic`: if every Sylow $p$-subgroup of a finite abelian
  group $G$ is homocyclic, then two cocyclic subgroups $H, K \le G$ are isomorphic iff $|H| = |K|$
  (Corollary 2.4(ii) of `[AT]`).
- `cocyclicIsoSetoid`: group-isomorphism setoid on $\{H \le G \mid \mathrm{IsCocyclic}\;H \lor H =
  \top\}$.
- `card_cocyclic_isoClasses_eq_card_divisors_exponent_iff`: the number of isomorphism classes of
  cocyclic-or-top subgroups of a finite abelian group $G$ equals the divisor count $\tau(\exp(G))$
  iff every Sylow $p$-subgroup of $G$ is homocyclic (Theorem 1.7 of `[AT]`).

## Source correspondence

- Formalizes Theorem 1.7 of `[AT]` (cited as Theorem 1.7 in Section 2, lines 278–280) and
  Corollary 2.4(i)–(ii) (`nonisoexist`, lines 283–289) in
  `main.tex` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_06366

private def multiplicativeFinPiAddEquiv {k n : ℕ} :
    Additive (Fin k → Multiplicative (ZMod n)) ≃+ (Fin k → ZMod n) where
  toFun x i := (x i).toAdd; invFun y i := Multiplicative.ofAdd (y i)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

private def mulEquivMultiplicativeAdditive (G : Type*) [Group G] :
    G ≃* Multiplicative (Additive G) where
  toFun x := Multiplicative.ofAdd (Additive.ofMul x)
  invFun y := Additive.toMul (Multiplicative.toAdd y)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

private def piCongrLeftAddEquiv {ι ι' : Type*} (M : Type*) [AddCommMonoid M] (e : ι ≃ ι') :
    (ι → M) ≃+ (ι' → M) :=
  { Equiv.piCongrLeft' (fun _ ↦ M) e with map_add' := fun _ _ ↦ rfl }

private theorem piCongrLeftAddEquiv_apply {ι ι' : Type*} (M : Type*) [AddCommMonoid M]
    (e : ι ≃ ι') (f : ι → M) (i : ι') :
    piCongrLeftAddEquiv M e f i = f (e.symm i) :=
  Equiv.piCongrLeft'_apply (fun _ ↦ M) e f i

private lemma exists_addAut_zmultiples_eq_of_isAddCyclic {p k m r : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hr : r ≤ m) (C : AddSubgroup (Fin k → ZMod (p ^ m)))
    (hC : IsAddCyclic C) (hcard : Nat.card C = p ^ r) :
    ∃ Φ : AddAut (Fin k → ZMod (p ^ m)),
      C.map Φ.toAddMonoidHom =
        AddSubgroup.zmultiples (Pi.single ⟨0, hk⟩ ((p ^ (m - r) : ℕ) : ZMod (p ^ m))) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨x, hxC⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq C).mp hC
  subst hxC; rw [Nat.card_zmultiples] at hcard
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hcard; subst hcard
    simp only [Nat.sub_zero, ZMod.natCast_self, Pi.single_zero,
      AddSubgroup.zmultiples_zero_eq_bot]
    exact ⟨AddEquiv.refl _, by simp⟩
  · have hpr_smul : (p ^ r) • x = 0 := hcard ▸ addOrderOf_nsmul_eq_zero x
    have hdvd_coord : ∀ i : Fin k, p ^ (m - r) ∣ (x i).val := fun i ↦ by
      have hi : (p ^ r) • x i = 0 := congrFun hpr_smul i
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (x i), ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff] at hi
      have hpm : p ^ m = p ^ r * p ^ (m - r) := by rw [← pow_add, Nat.add_sub_of_le hr]
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos r)).mp (hpm ▸ hi)
    let y : Fin k → ZMod (p ^ m) := fun i ↦ ((x i).val / p ^ (m - r) : ℕ)
    have hy_eq : (p ^ (m - r)) • y = x := by
      ext i; rw [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul,
        Nat.mul_div_cancel' (hdvd_coord i), ZMod.natCast_zmod_val]
    have hex_not_dvd : ∃ i₀ : Fin k, ¬ p ∣ (y i₀).val := by
      by_contra hall; push Not at hall
      have hkill : (p ^ (r - 1)) • x = 0 := by
        ext i; rw [← hy_eq, smul_smul, ← pow_add, show r - 1 + (m - r) = m - 1 by omega]
        obtain ⟨q, hq⟩ := hall i
        rw [Pi.smul_apply, nsmul_eq_mul, ← ZMod.natCast_zmod_val (y i), hq, ← Nat.cast_mul,
          ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, Pi.zero_apply]
      have hle := addOrderOf_le_of_nsmul_eq_zero (pow_pos hp.pos (r - 1)) hkill
      rw [hcard] at hle
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hr_pos Nat.zero_lt_one)).not_ge hle
    obtain ⟨i₀, hi₀⟩ := hex_not_dvd
    have hcop : Nat.Coprime (y i₀).val (p ^ m) :=
      (hp.coprime_iff_not_dvd.mpr hi₀).symm.pow_right m
    let u : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime (y i₀).val hcop
    let uinv : ZMod (p ^ m) := ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))
    have hu_mul : uinv * y i₀ = 1 := by
      have hu_val : (u : ZMod (p ^ m)) = y i₀ :=
        (ZMod.coe_unitOfCoprime (y i₀).val hcop).trans (ZMod.natCast_zmod_val (y i₀))
      rw [← hu_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    let L : (Fin k → ZMod (p ^ m)) ≃+ (Fin k → ZMod (p ^ m)) :=
      { toFun := fun z j ↦ if j = i₀ then uinv * z i₀ else z j - uinv * z i₀ * y j
        invFun := fun w j ↦ w i₀ * y j + if j = i₀ then 0 else w j
        left_inv := fun z ↦ funext fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; simp only [↓reduceIte, add_zero]; rw [mul_right_comm, hu_mul, one_mul]
          · simp only [hj, ↓reduceIte]; ring
        right_inv := fun w ↦ funext fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; simp only [↓reduceIte, add_zero]
            rw [← mul_assoc, mul_comm uinv, mul_assoc, hu_mul, mul_one]
          · simp only [hj, ↓reduceIte, add_zero]
            have h1 : uinv * (w i₀ * y i₀) * y j = w i₀ * y j := by
              calc uinv * (w i₀ * y i₀) * y j = w i₀ * (uinv * y i₀) * y j := by ring
                _ = w i₀ * y j := by rw [hu_mul, mul_one]
            rw [h1]; ring
        map_add' := fun z₁ z₂ ↦ funext fun j ↦ by
          by_cases hj : j = i₀ <;> simp [Pi.add_apply, hj] <;> ring }
    have hLy : L y = Pi.single i₀ 1 := by ext j; by_cases hj : j = i₀ <;> simp [L, hj, hu_mul]
    let Φ : AddAut (Fin k → ZMod (p ^ m)) :=
      L.trans (piCongrLeftAddEquiv (ZMod (p ^ m)) (Equiv.swap i₀ ⟨0, hk⟩))
    have hπ : piCongrLeftAddEquiv (ZMod (p ^ m)) (Equiv.swap i₀ ⟨0, hk⟩) (Pi.single i₀ 1) =
        Pi.single ⟨0, hk⟩ 1 := by
      ext j; rw [piCongrLeftAddEquiv_apply]
      by_cases hj : j = ⟨0, hk⟩ <;> simp [hj, Equiv.swap_apply_eq_iff]
    have hΦx : Φ x = Pi.single ⟨0, hk⟩ ((p ^ (m - r) : ℕ) : ZMod (p ^ m)) := by
      rw [← hy_eq, map_nsmul]
      change (p ^ (m - r)) •
        (piCongrLeftAddEquiv (ZMod (p ^ m)) (Equiv.swap i₀ ⟨0, hk⟩) (L y)) = _
      rw [hLy, hπ]; ext j; simp only [Pi.smul_apply, nsmul_eq_mul]
      by_cases hj : j = ⟨0, hk⟩ <;> simp [hj]
    exact ⟨Φ, by rw [AddMonoidHom.map_zmultiples, AddEquiv.coe_toAddMonoidHom, hΦx]⟩

private lemma natCard_quotient_eq_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hcard : Nat.card H = Nat.card K) :
    Nat.card (G ⧸ H) = Nat.card (G ⧸ K) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  rw [hcard] at h1; exact Nat.mul_right_cancel (Nat.card_pos (α := K)) (h1.symm.trans h2)

private lemma natCard_eq_of_natCard_quotient_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hcardQ : Nat.card (G ⧸ H) = Nat.card (G ⧸ K)) :
    Nat.card H = Nat.card K := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  rw [hcardQ] at h1; exact Nat.mul_left_cancel Nat.card_pos (h1.symm.trans h2)

/-- In a homocyclic finite abelian $p$-group $P$ ($p$ prime), any two cocyclic subgroups
$H, K \le P$ with $|H| = |K|$ are isomorphic. -/
theorem cocyclic_homocyclic_pGroup_card_eq {P : Type*} [CommGroup P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) (hHom : IsHomocyclic P)
    {H K : Subgroup P} (hH : IsCocyclic H) (hK : IsCocyclic K)
    (hcard : Nat.card H = Nat.card K) : Nonempty (H ≃* K) := by
  obtain ⟨m, hm⟩ := (isHomocyclic_iff_exists_hasConstantSocleHeight hp hP).mp hHom
  have hntP : Nontrivial (Additive P) := not_subsingleton_iff_nontrivial.mp fun hsub ↦
    have : Subsingleton P := hsub
    hH.ne_top (Subsingleton.elim H ⊤)
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact absurd (AddCommGroup.hasConstantSocleHeight_zero_iff.mp hm)
        (not_subsingleton_iff_nontrivial.mpr hntP)
    · exact hm_pos
  obtain ⟨k, hk_pos, ⟨E⟩⟩ := exists_fin_pi_zmod_addEquiv_of_hasConstantSocleHeight hp hm_pos hm
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨C₁, ⟨eC₁Q⟩, ⟨eQC₁⟩⟩ :=
    CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv H
  obtain ⟨C₂, ⟨eC₂Q⟩, ⟨eQC₂⟩⟩ :=
    CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv K
  obtain ⟨r, _, ⟨eQ₁⟩⟩ := (isCocyclic_iff_quotient_mulEquiv_zmod hp hP H).mp hH
  have hcardQ : Nat.card (P ⧸ H) = Nat.card (P ⧸ K) := natCard_quotient_eq_of_natCard_eq hcard
  have hcardC₁ : Nat.card C₁ = p ^ r := by
    rw [Nat.card_congr (eC₁Q.trans eQ₁).toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hcardC₂ : Nat.card C₂ = p ^ r := by
    rw [Nat.card_congr eC₂Q.toEquiv, ← hcardQ, Nat.card_congr eQ₁.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : IsCyclic (P ⧸ H) := hH.isCyclic_quotient
  have : IsCyclic (P ⧸ K) := hK.isCyclic_quotient
  have : IsCyclic C₁ := isCyclic_of_surjective eC₁Q.symm eC₁Q.symm.surjective
  have : IsCyclic C₂ := isCyclic_of_surjective eC₂Q.symm eC₂Q.symm.surjective
  have : IsAddCyclic (Additive C₁) := inferInstance
  have : IsAddCyclic (Additive C₂) := inferInstance
  have hr_le : r ≤ m := by
    have hpow_le : p ^ r ≤ p ^ m := by
      rw [← hcardC₁, ← IsCyclic.exponent_eq_card (α := C₁)]
      refine Nat.le_of_dvd (pow_pos hp.pos m)
        (dvd_trans (Monoid.exponent_submonoid_dvd C₁.toSubmonoid)
          (Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ Additive.ofMul.injective ?_))
      rw [ofMul_pow, ofMul_one]; exact hm.pow_nsmul_eq_zero (Additive.ofMul g)
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  let C₁A : AddSubgroup (Fin k → ZMod (p ^ m)) :=
    (Subgroup.toAddSubgroup' C₁).map E.toAddMonoidHom
  let C₂A : AddSubgroup (Fin k → ZMod (p ^ m)) :=
    (Subgroup.toAddSubgroup' C₂).map E.toAddMonoidHom
  have eCA (C : Subgroup P) :
      ((Subgroup.toAddSubgroup' C).map E.toAddMonoidHom) ≃+ Additive C :=
    (AddSubgroup.equivMapOfInjective (Subgroup.toAddSubgroup' C) E.toAddMonoidHom
      E.injective).symm.trans
      ({ toFun := fun x ↦ Additive.ofMul ⟨Additive.toMul x.1, x.2⟩
         invFun := fun y ↦ ⟨Additive.ofMul (Additive.toMul y).1, (Additive.toMul y).2⟩
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
         map_add' := fun _ _ ↦ rfl } : ↥(Subgroup.toAddSubgroup' C) ≃+ Additive C)
  obtain ⟨Φ₁, hΦ₁⟩ := exists_addAut_zmultiples_eq_of_isAddCyclic hp hk_pos hm_pos hr_le C₁A
    (isAddCyclic_of_surjective (eCA C₁).symm (eCA C₁).symm.surjective)
    ((Nat.card_congr (eCA C₁).toEquiv).trans hcardC₁)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_addAut_zmultiples_eq_of_isAddCyclic hp hk_pos hm_pos hr_le C₂A
    (isAddCyclic_of_surjective (eCA C₂).symm (eCA C₂).symm.surjective)
    ((Nat.card_congr (eCA C₂).toEquiv).trans hcardC₂)
  let ΨA := Φ₁.trans Φ₂.symm
  have hΨA : C₁A.map ΨA.toAddMonoidHom = C₂A := by
    ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]; constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : Φ₁ y ∈ C₁A.map Φ₁.toAddMonoidHom := ⟨y, hy, rfl⟩
      rw [hΦ₁, ← hΦ₂] at h1; rcases h1 with ⟨z, hz, hz_eq⟩
      exact (Φ₂.symm_apply_eq.mpr hz_eq.symm) ▸ hz
    · intro hx
      have h1 : Φ₂ x ∈ C₂A.map Φ₂.toAddMonoidHom := ⟨x, hx, rfl⟩
      rw [hΦ₂, ← hΦ₁] at h1; rcases h1 with ⟨y, hy, hy_eq⟩
      exact ⟨y, hy, Φ₂.symm_apply_eq.mpr hy_eq⟩
  let Ψ : MulAut P := (mulEquivMultiplicativeAdditive P).trans
    ((E.trans (ΨA.trans E.symm)).toMultiplicative.trans (mulEquivMultiplicativeAdditive P).symm)
  have hΨ_apply (g : P) : E (Additive.ofMul (Ψ g)) = ΨA (E (Additive.ofMul g)) :=
    E.apply_symm_apply _
  have hΨ : C₁.map Ψ.toMonoidHom = C₂ := by
    ext x; rw [Subgroup.mem_map]; constructor
    · rintro ⟨y, hy, rfl⟩
      have hmem : E (Additive.ofMul (Ψ y)) ∈ C₂A := by
        rw [hΨ_apply, ← hΨA]
        exact ⟨E (Additive.ofMul y), ⟨Additive.ofMul y, hy, rfl⟩, rfl⟩
      rcases hmem with ⟨z, hz, hz_eq⟩; exact E.injective hz_eq ▸ hz
    · intro hx
      have hxA : E (Additive.ofMul x) ∈ C₂A := ⟨Additive.ofMul x, hx, rfl⟩
      rw [← hΨA] at hxA; rcases hxA with ⟨w, ⟨y, hy, rfl⟩, hwy⟩
      refine ⟨Additive.toMul y, hy, Additive.ofMul.injective (E.injective ?_)⟩
      change E (Additive.ofMul (Ψ (Additive.toMul y))) = E (Additive.ofMul x)
      rw [hΨ_apply]; exact hwy
  exact ⟨eQC₁.symm.trans ((QuotientGroup.congr C₁ C₂ Ψ hΨ).trans eQC₂)⟩

/-- Any non-homocyclic finite abelian $p$-group $P$ ($p$ prime) contains two non-isomorphic
cocyclic subgroups $H, K \le P$ of the same order. -/
theorem exists_not_mulEquiv_cocyclic_of_not_isHomocyclic_pGroup {P : Type*} [CommGroup P]
    [Finite P] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) (hnot : ¬ IsHomocyclic P) :
    ∃ H K : Subgroup P, IsCocyclic H ∧ IsCocyclic K ∧
      ¬ Nonempty (H ≃* K) ∧ Nat.card H = Nat.card K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, q, e, hι, hq, he, ⟨E₀⟩⟩ :=
    AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv (Additive P)
  have hqp : ∀ i : ι, q i = p := fun i ↦ by
    have : NeZero (q i ^ e i) := ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
    let x : ∀ j : ι, ZMod (q j ^ e j) := Pi.single i 1
    obtain ⟨k, hk⟩ := hP (Additive.toMul (E₀.symm x))
    have hkx : p ^ k • x = 0 := by
      have h1 : Additive.toMul (E₀.symm (p ^ k • x)) = 1 := by rw [map_nsmul, toMul_nsmul, hk]
      have h2 : E₀.symm (p ^ k • x) = 0 := Additive.toMul.injective h1
      simpa using congrArg E₀ h2
    have hxi := congrFun hkx i
    simp only [x, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply,
      ZMod.natCast_eq_zero_iff] at hxi
    exact ((hp.dvd_iff_eq (hq i).ne_one).mp
      ((hq i).dvd_of_dvd_pow (dvd_trans (dvd_pow_self (q i) (he i).ne') hxi))).symm
  let E : Additive P ≃+ (∀ i : ι, ZMod (p ^ e i)) :=
    E₀.trans (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by rw [hqp i])).toAddEquiv)
  have hex_lt : ∃ i₁ i₂ : ι, e i₁ < e i₂ := by
    by_contra hnone; push Not at hnone
    have heq : ∀ i₁ i₂ : ι, e i₁ = e i₂ :=
      fun i₁ i₂ ↦ le_antisymm (hnone i₂ i₁) (hnone i₁ i₂)
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne; obtain ⟨k, ⟨eFin⟩⟩ := @Finite.exists_equiv_fin ι hι
      let E' : Additive P ≃+ (Fin k → ZMod (p ^ e i₀)) :=
        E.trans ((AddEquiv.piCongrRight fun i ↦
          (ZMod.ringEquivCongr (by rw [heq i i₀])).toAddEquiv).trans
          (piCongrLeftAddEquiv (ZMod (p ^ e i₀)) eFin))
      exact hnot ((isHomocyclic_iff P).mpr ⟨k, p ^ e i₀, pow_pos hp.pos _,
        ⟨(mulEquivMultiplicativeAdditive P).trans
          (E'.toMultiplicative.trans multiplicativeFinPiAddEquiv.symm.toMultiplicative)⟩⟩)
    · rw [not_nonempty_iff] at hne
      have : Subsingleton (∀ i : ι, ZMod (p ^ e i)) := inferInstance
      have : Subsingleton (Additive P) := E.injective.subsingleton
      have : Subsingleton P := Additive.ofMul.injective.subsingleton
      exact hnot ((isHomocyclic_iff P).mpr
        ⟨0, 1, Nat.one_pos, ⟨MulEquiv.ofBijective (1 : P →* (Fin 0 → Multiplicative (ZMod 1)))
          ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩⟩⟩)
  obtain ⟨i₁, i₂, hilt⟩ := hex_lt
  have he₁ : 0 < e i₁ := he i₁; have he₂_pos : 0 < e i₂ := he i₂
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  let φ (i : ι) : (∀ j : ι, ZMod (p ^ e j)) →+ ZMod p :=
    (ZMod.castHom (dvd_pow_self p (he i).ne') (ZMod p)).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom _ i)
  have hφ_surj (i : ι) : Function.Surjective (φ i) := fun z ↦
    ⟨Pi.single i (z.val : ZMod (p ^ e i)), by simp [φ]⟩
  let A₁ := (φ i₁).ker; let A₂ := (φ i₂).ker
  set k := e i₁ - 1
  let U : AddSubgroup (∀ j : ι, ZMod (p ^ e j)) := AddCommGroup.ulmSubgroup _ p k
  let U₁ : AddSubgroup (∀ j : ι, ZMod (p ^ e j)) :=
    (AddCommGroup.ulmSubgroup A₁ p k).map A₁.subtype
  let U₂ : AddSubgroup (∀ j : ι, ZMod (p ^ e j)) :=
    (AddCommGroup.ulmSubgroup A₂ p k).map A₂.subtype
  have hU_le (i : ι) : (AddCommGroup.ulmSubgroup (φ i).ker p k).map (φ i).ker.subtype ≤ U := by
    rintro x ⟨x', hx', rfl⟩
    rcases AddCommGroup.mem_ulmSubgroup_iff.mp hx' with ⟨⟨y, hy⟩, hx_soc⟩
    exact AddCommGroup.mem_ulmSubgroup_iff.mpr
      ⟨⟨y.1, congrArg Subtype.val hy⟩, congrArg Subtype.val hx_soc⟩
  have hU₁_lt : U₁ < U := by
    refine lt_of_le_of_ne (hU_le i₁) fun heq ↦ ?_
    let z : ∀ j : ι, ZMod (p ^ e j) := Pi.single i₁ ((p ^ k : ℕ) : ZMod (p ^ e i₁))
    have hzU : z ∈ U := AddCommGroup.mem_ulmSubgroup_iff.mpr
      ⟨⟨Pi.single i₁ 1, by
        ext j; by_cases hj : j = i₁
        · subst hj; simp [z, nsmul_eq_mul]
        · simp [z, hj]⟩, by
        ext j; by_cases hj : j = i₁
        · subst hj; simp only [z, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, Pi.zero_apply]
          rw [← Nat.cast_mul, ← pow_succ', show k + 1 = e j by dsimp [k]; omega,
            ZMod.natCast_self]
        · simp [z, hj]⟩
    rcases (heq ▸ hzU) with ⟨x', hx', hxz⟩
    rcases AddCommGroup.mem_ulmSubgroup_iff.mp hx' with ⟨⟨y, hyx⟩, _⟩
    have hy_ker : (ZMod.castHom (dvd_pow_self p (he i₁).ne') (ZMod p)) (y.1 i₁) = 0 := y.2
    have hp_dvd : p ∣ (y.1 i₁).val := by
      rw [← ZMod.natCast_zmod_val (y.1 i₁), map_natCast, ZMod.natCast_eq_zero_iff] at hy_ker
      exact hy_ker
    obtain ⟨q₀, hq₀⟩ := hp_dvd
    have h0 : z i₁ = 0 := by
      have h1 : p ^ k • y.1 i₁ = z i₁ := congrFun ((congrArg Subtype.val hyx).trans hxz) i₁
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (y.1 i₁), hq₀, ← Nat.cast_mul,
        ← mul_assoc, ← pow_succ, show k + 1 = e i₁ by dsimp [k]; omega,
        Nat.cast_mul, ZMod.natCast_self, zero_mul] at h1
      exact h1.symm
    have hlt : p ^ k < p ^ e i₁ := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt he₁ Nat.zero_lt_one)
    exact (fun h ↦ (Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos k) hlt)
      ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa [z] using h))) h0
  have hU₂_eq : U₂ = U := by
    refine le_antisymm (hU_le i₂) fun x hxU ↦ ?_
    rcases AddCommGroup.mem_ulmSubgroup_iff.mp hxU with ⟨⟨y, hy⟩, hpx⟩
    have hpx₂ : p • x i₂ = 0 := congrFun hpx i₂
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (x i₂), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at hpx₂
    have hdvd_x₂ : p ^ (e i₂ - 1) ∣ (x i₂).val := by
      have hdiv : p * p ^ (e i₂ - 1) ∣ p * (x i₂).val := by
        rwa [← pow_succ', Nat.sub_add_cancel he₂_pos]
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv
    obtain ⟨q₀, hq₀⟩ := hdvd_x₂
    have hx₂_ker : x ∈ A₂ := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e i₂ - 1 by omega)
      change (ZMod.castHom (dvd_pow_self p (he i₂).ne') (ZMod p)) (x i₂) = 0
      rw [← ZMod.natCast_zmod_val (x i₂), hq₀, hd, pow_add, pow_one, mul_assoc, Nat.cast_mul,
        map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hilt
    let w : ZMod (p ^ e i₂) := ((p ^ (d + 1) * q₀ : ℕ) : ZMod (p ^ e i₂))
    have hw_ker : (ZMod.castHom (dvd_pow_self p (he i₂).ne') (ZMod p)) w = 0 := by
      change (ZMod.castHom (dvd_pow_self p (he i₂).ne') (ZMod p))
        ((p ^ (d + 1) * q₀ : ℕ) : ZMod (p ^ e i₂)) = 0
      rw [map_natCast, pow_succ', mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hpw : p ^ k • w = x i₂ := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
        show k + (d + 1) = e i₂ - 1 by dsimp [k]; omega, ← hq₀, ZMod.natCast_zmod_val]
    let y' : ∀ j : ι, ZMod (p ^ e j) := Function.update y i₂ w
    have hy'_ker : y' ∈ A₂ := by
      rw [AddMonoidHom.mem_ker]; simpa [φ, y', Function.update_self] using hw_ker
    have hy'x : p ^ k • (⟨y', hy'_ker⟩ : A₂) = ⟨x, hx₂_ker⟩ := by
      ext j; by_cases hj : j = i₂
      · subst hj; change p ^ k • y' j = x j; simpa [y'] using hpw
      · change p ^ k • y' j = x j; simpa [y', hj] using congrFun hy j
    exact ⟨⟨x, hx₂_ker⟩,
      AddCommGroup.mem_ulmSubgroup_iff.mpr ⟨⟨⟨y', hy'_ker⟩, hy'x⟩, Subtype.ext hpx⟩, rfl⟩
  have hnot_add : IsEmpty (A₁ ≃+ A₂) := by
    refine ⟨fun iso ↦ ?_⟩
    have hcard₁ : Nat.card U₁ = Nat.card (AddCommGroup.ulmSubgroup A₁ p k) :=
      Nat.card_congr (AddSubgroup.equivMapOfInjective
        (AddCommGroup.ulmSubgroup A₁ p k) A₁.subtype A₁.subtype_injective).symm.toEquiv
    have hcard₂ : Nat.card U = Nat.card (AddCommGroup.ulmSubgroup A₂ p k) := by
      rw [← hU₂_eq]
      exact Nat.card_congr (AddSubgroup.equivMapOfInjective
        (AddCommGroup.ulmSubgroup A₂ p k) A₂.subtype A₂.subtype_injective).symm.toEquiv
    have hiso_ulm : Nat.card (AddCommGroup.ulmSubgroup A₁ p k) =
        Nat.card (AddCommGroup.ulmSubgroup A₂ p k) :=
      Nat.card_congr (AddEquiv.ulmSubgroupCongr iso p k).toEquiv
    have hlt_card : Nat.card U₁ < Nat.card U :=
      Nat.lt_of_le_of_ne (AddSubgroup.card_le_of_le hU₁_lt.le) fun heq ↦
        hU₁_lt.ne (AddSubgroup.eq_of_le_of_card_ge hU₁_lt.le heq.ge)
    omega
  let toSub (A : AddSubgroup (∀ j : ι, ZMod (p ^ e j))) : Subgroup P :=
    Subgroup.toAddSubgroup'.symm (A.comap E.toAddMonoidHom)
  have eSub (A : AddSubgroup (∀ j : ι, ZMod (p ^ e j))) : toSub A ≃* Multiplicative A :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨E (Additive.ofMul x.1), x.2⟩
      invFun := fun y ↦ ⟨Additive.toMul (E.symm (Additive.toMul y).1),
        by change E (Additive.ofMul (Additive.toMul (E.symm (Additive.toMul y).1))) ∈ A; simp⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Additive.toMul.injective (E.symm_apply_apply _))
      right_inv := fun y ↦ Multiplicative.toAdd.injective (Subtype.ext (E.apply_symm_apply _))
      map_mul' := fun x₁ x₂ ↦ Multiplicative.toAdd.injective (Subtype.ext (by
        change E (Additive.ofMul x₁.1 + Additive.ofMul x₂.1) =
          E (Additive.ofMul x₁.1) + E (Additive.ofMul x₂.1)
        exact E.map_add _ _)) }
  have eQuot (i : ι) : (P ⧸ toSub (φ i).ker) ≃* Multiplicative (ZMod p) := by
    let ψ : P →* Multiplicative (ZMod p) :=
      { toFun := fun x ↦ Multiplicative.ofAdd (φ i (E (Additive.ofMul x)))
        map_one' := by simp
        map_mul' := fun x y ↦ by
          change Multiplicative.ofAdd (φ i (E (Additive.ofMul x + Additive.ofMul y))) = _
          rw [map_add, map_add, ofAdd_add] }
    have hsurj : Function.Surjective ψ := fun z ↦ by
      obtain ⟨w, hw⟩ := hφ_surj i z.toAdd
      exact ⟨Additive.toMul (E.symm w), Multiplicative.toAdd.injective (by simp [ψ, hw])⟩
    have hker : ψ.ker = toSub (φ i).ker := by
      ext x; rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (φ i (E (Additive.ofMul x))) = 1 ↔
        E (Additive.ofMul x) ∈ (φ i).ker
      rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd, toAdd_one, AddMonoidHom.mem_ker]
    exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)
  have hcc (i : ι) : IsCocyclic (toSub (φ i).ker) := by
    refine isCocyclic_iff_of_comm.mpr
      ⟨fun htop ↦ ?_, isCyclic_of_surjective (eQuot i).symm (eQuot i).symm.surjective⟩
    have h1 : Nat.card (P ⧸ toSub (φ i).ker) = 1 :=
      htop ▸ Nat.card_eq_one_iff_unique.mpr
        ⟨QuotientGroup.subsingleton_quotient_top, inferInstance⟩
    rw [Nat.card_congr ((eQuot i).toEquiv.trans Multiplicative.toAdd), Nat.card_zmod] at h1
    exact hp.ne_one h1
  have hcard_eq : Nat.card (toSub A₁) = Nat.card (toSub A₂) := by
    have hq₁ : Nat.card (P ⧸ toSub A₁) = p := by
      rw [Nat.card_congr ((eQuot i₁).toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
    have hq₂ : Nat.card (P ⧸ toSub A₂) = p := by
      rw [Nat.card_congr ((eQuot i₂).toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
    exact natCard_eq_of_natCard_quotient_eq (hq₁.trans hq₂.symm)
  exact ⟨toSub A₁, toSub A₂, hcc i₁, hcc i₂,
    fun ⟨iso⟩ ↦ hnot_add.false ((eSub A₁).symm.trans (iso.trans (eSub A₂))).toAdditive, hcard_eq⟩

/-- **Corollary 2.4(i) of `[AT]`**: if a finite abelian group $G$ has a non-homocyclic Sylow
$p$-subgroup for some prime $p \mid |G|$, then $G$ has two non-isomorphic cocyclic subgroups of
the same order. -/
theorem exists_not_mulEquiv_cocyclic_of_not_isHomocyclic {G : Type*} [CommGroup G] [Finite G]
    (hnot : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ¬ IsHomocyclic (default : Sylow p G)) :
    ∃ H K : Subgroup G, IsCocyclic H ∧ IsCocyclic K ∧
      ¬ Nonempty (H ≃* K) ∧ Nat.card H = Nat.card K := by
  obtain ⟨p, hp, hdvd, hnotP⟩ := hnot
  rw [← isHomocyclic_primarySubgroup_iff_sylow p] at hnotP
  obtain ⟨Hp, Kp, hHp, hKp, hnot_iso, hcard_p⟩ :=
    exists_not_mulEquiv_cocyclic_of_not_isHomocyclic_pGroup
      hp (primarySubgroup_isPGroup G p) hnotP
  have hp_mem : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩
  let E := (primaryDecompositionMulEquiv G).symm
  let πp : G →* primarySubgroup G p :=
    (Pi.evalMonoidHom (fun q : (Nat.card G).primeFactors ↦ primarySubgroup G q.1)
      ⟨p, hp_mem⟩).comp E.toMonoidHom
  have hπp_surj : Function.Surjective πp :=
    (@Function.surjective_eval _
      (fun q : (Nat.card G).primeFactors ↦ primarySubgroup G q.1) _ ⟨p, hp_mem⟩).comp
      E.surjective
  let H := Hp.comap πp; let K := Kp.comap πp
  have hcc (L : Subgroup (primarySubgroup G p)) (hL : IsCocyclic L) :
      IsCocyclic (L.comap πp) := by
    have eQ := quotientComapMulEquiv πp hπp_surj L
    have hcycL : IsCyclic (primarySubgroup G p ⧸ L) := hL.isCyclic_quotient
    refine isCocyclic_iff_of_comm.mpr ⟨fun htop ↦ hL.ne_top ?_,
      isCyclic_of_surjective eQ.symm eQ.symm.surjective⟩
    have : Subsingleton (G ⧸ L.comap πp) := htop ▸ QuotientGroup.subsingleton_quotient_top
    exact (QuotientGroup.subsingleton_iff (N := L)).mp eQ.symm.injective.subsingleton
  have hxeq (z : primarySubgroup G p) : πp (z : G) = z := by
    change (primaryDecompositionMulEquiv G).symm (z : G) ⟨p, hp_mem⟩ = z
    rw [primaryDecompositionMulEquiv_symm_coe ⟨p, hp_mem⟩ z, Pi.mulSingle_eq_same]
  have hpart (L : Subgroup (primarySubgroup G p)) :
      Nonempty (primaryPart (L.comap πp) p ≃* L) := by
    refine ⟨{ toFun := fun x ↦ ⟨x.1, by
                have hx : πp (x.1 : G) ∈ L := (mem_primaryPart_iff (L.comap πp) p x.1).mp x.2
                rwa [hxeq x.1] at hx⟩
              invFun := fun y ↦ ⟨y.1, (mem_primaryPart_iff (L.comap πp) p y.1).mpr <| by
                change πp (y.1 : G) ∈ L; rw [hxeq y.1]; exact y.2⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }⟩
  have hcard_eq : Nat.card H = Nat.card K := by
    have hq₁ : Nat.card (G ⧸ H) = Nat.card (primarySubgroup G p ⧸ Hp) :=
      Nat.card_congr (quotientComapMulEquiv πp hπp_surj Hp).toEquiv
    have hq₂ : Nat.card (G ⧸ K) = Nat.card (primarySubgroup G p ⧸ Kp) :=
      Nat.card_congr (quotientComapMulEquiv πp hπp_surj Kp).toEquiv
    exact natCard_eq_of_natCard_quotient_eq
      (hq₁.trans ((natCard_quotient_eq_of_natCard_eq hcard_p).trans hq₂.symm))
  refine ⟨H, K, hcc Hp hHp, hcc Kp hKp, fun hiso ↦ ?_, hcard_eq⟩
  obtain ⟨eHK⟩ := (nonempty_mulEquiv_iff_forall_primaryPart H K).mp hiso p hp
  obtain ⟨eH⟩ := hpart Hp; obtain ⟨eK⟩ := hpart Kp
  exact hnot_iso ⟨eH.symm.trans (eHK.trans eK)⟩

/-- **Corollary 2.4(ii) of `[AT]`**: if every Sylow $p$-subgroup of a finite abelian group $G$ is
homocyclic, then two cocyclic subgroups $H, K \le G$ are isomorphic iff $|H| = |K|$. -/
theorem nonempty_mulEquiv_iff_card_eq_of_isHomocyclic {G : Type*} [CommGroup G] [Finite G]
    (hhom : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsHomocyclic (default : Sylow p G))
    {H K : Subgroup G} (hH : IsCocyclic H) (hK : IsCocyclic K) :
    Nonempty (H ≃* K) ↔ Nat.card H = Nat.card K := by
  refine ⟨fun ⟨e⟩ ↦ Nat.card_congr e.toEquiv, fun hcard ↦ ?_⟩
  rw [nonempty_mulEquiv_iff_forall_primaryPart]
  have hccH := (isCocyclic_iff_forall_primaryPart H).mp hH
  have hccK := (isCocyclic_iff_forall_primaryPart K).mp hK
  intro p hp
  by_cases hdvd : p ∣ Nat.card G
  · have hcard_p : Nat.card (primaryPart H p) = Nat.card (primaryPart K p) := by
      rw [natCard_primaryPart_eq H hp, natCard_primaryPart_eq K hp, hcard]
    rcases hccH.1 p hp with hHp | hHtop
    · have hK_ne : primaryPart K p ≠ ⊤ := fun hKtop ↦ by
        rw [hKtop, Subgroup.card_top] at hcard_p
        exact hHp.ne_top (Subgroup.eq_top_of_card_eq (primaryPart H p) hcard_p)
      exact cocyclic_homocyclic_pGroup_card_eq hp (primarySubgroup_isPGroup G p)
        ((isHomocyclic_primarySubgroup_iff_sylow p).mpr (hhom p hp hdvd))
        hHp ((hccK.1 p hp).resolve_right hK_ne) hcard_p
    · have hKtop : primaryPart K p = ⊤ := by
        rw [hHtop, Subgroup.card_top] at hcard_p
        exact Subgroup.eq_top_of_card_eq (primaryPart K p) hcard_p.symm
      rw [hHtop, hKtop]; exact ⟨MulEquiv.refl _⟩
  · have hnot : p ∉ (Nat.card G).primeFactors := fun h ↦ hdvd (Nat.dvd_of_mem_primeFactors h)
    rw [primaryPart_eq_top_of_notMem H hp hnot, primaryPart_eq_top_of_notMem K hp hnot]
    exact ⟨MulEquiv.refl _⟩

/-- Group-isomorphism equivalence relation on
$\{H \le G \mid \mathrm{IsCocyclic}\;H \lor H = \top\}$. -/
def cocyclicIsoSetoid (G : Type*) [Group G] :
    Setoid {H : Subgroup G // IsCocyclic H ∨ H = ⊤} where
  r H K := Nonempty (H.1 ≃* K.1)
  iseqv := ⟨fun H ↦ ⟨MulEquiv.refl H.1⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Definitional unfolding of `cocyclicIsoSetoid`. -/
theorem cocyclicIsoSetoid_def (G : Type*) [Group G] :
    cocyclicIsoSetoid G =
      { r := fun H K : {H : Subgroup G // IsCocyclic H ∨ H = ⊤} ↦ Nonempty (H.1 ≃* K.1)
        iseqv := ⟨fun H ↦ ⟨MulEquiv.refl H.1⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
          fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩ } := (rfl)

/-- Equivalence relation characterization for `cocyclicIsoSetoid`. -/
@[simp]
theorem cocyclicIsoSetoid_rel_iff {G : Type*} [Group G]
    (H K : {H : Subgroup G // IsCocyclic H ∨ H = ⊤}) :
    (cocyclicIsoSetoid G).r H K ↔ Nonempty (H.1 ≃* K.1) := Iff.rfl

private lemma exists_cocyclic_or_top_card_quotient_eq {G : Type*} [CommGroup G] [Finite G]
    {d : ℕ} (hd : d ∣ Monoid.exponent G) :
    ∃ H : Subgroup G, (IsCocyclic H ∨ H = ⊤) ∧ Nat.card (G ⧸ H) = d := by
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := G))
  have hexp_pos : 0 < Monoid.exponent G :=
    Monoid.exponent_pos_of_exists (Nat.card G) Nat.card_pos fun _ ↦ pow_card_eq_one'
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hexp_pos
  let C : Subgroup G := Subgroup.zpowers (g ^ (Monoid.exponent G / d))
  have hC_card : Nat.card C = d := by
    rw [Nat.card_zpowers, orderOf_pow' g (Nat.div_pos (Nat.le_of_dvd hexp_pos hd) hd_pos).ne',
      hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]
    exact Nat.div_div_self hd hexp_pos.ne'
  obtain ⟨H, _, ⟨eQ⟩⟩ := CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv C
  have hcard_Q : Nat.card (G ⧸ H) = d := (Nat.card_congr eQ.toEquiv).trans hC_card
  refine ⟨H, ?_, hcard_Q⟩
  rcases eq_or_ne d 1 with rfl | hd1
  · right
    exact (QuotientGroup.subsingleton_iff (N := H)).mp (Nat.card_eq_one_iff_unique.mp hcard_Q).1
  · left
    refine isCocyclic_iff_of_comm.mpr ⟨fun htop ↦ hd1 ?_,
      isCyclic_of_surjective eQ.symm eQ.symm.surjective⟩
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    have h1 : Nat.card (G ⧸ (⊤ : Subgroup G)) = 1 := Nat.card_unique
    rw [htop] at hcard_Q; exact hcard_Q.symm.trans h1

/-- **Theorem 1.7 of `[AT]`**: for a finite abelian group $G$, the number of isomorphism classes
of cocyclic-or-top subgroups $H \le G$ equals the divisor count of $\exp(G)$ iff every Sylow
$p$-subgroup of $G$ is homocyclic. -/
theorem card_cocyclic_isoClasses_eq_card_divisors_exponent_iff
    {G : Type*} [CommGroup G] [Finite G] :
    Nat.card (Quotient (cocyclicIsoSetoid G)) = (Monoid.exponent G).divisors.card ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsHomocyclic (default : Sylow p G) := by
  classical
  have hexp_pos : 0 < Monoid.exponent G :=
    Monoid.exponent_pos_of_exists (Nat.card G) Nat.card_pos fun _ ↦ pow_card_eq_one'
  have hdvd_exp : ∀ H : {H : Subgroup G // IsCocyclic H ∨ H = ⊤},
      Nat.card (G ⧸ H.1) ∈ (Monoid.exponent G).divisors := by
    rintro ⟨H, hH⟩; rw [Nat.mem_divisors]; refine ⟨?_, hexp_pos.ne'⟩
    have hcyc : IsCyclic (G ⧸ H) := by
      rcases hH with hcc | rfl
      · exact hcc.isCyclic_quotient
      · have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
        exact isCyclic_of_subsingleton
    obtain ⟨q, hq⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := G ⧸ H)).mp hcyc
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q; rw [← hq]
    exact dvd_trans (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one]))
      (Monoid.order_dvd_exponent x)
  let g : Quotient (cocyclicIsoSetoid G) → (Monoid.exponent G).divisors :=
    Quotient.lift (fun H ↦ ⟨Nat.card (G ⧸ H.1), hdvd_exp H⟩) fun H K ⟨e⟩ ↦
      Subtype.ext (natCard_quotient_eq_of_natCard_eq (Nat.card_congr e.toEquiv))
  have hg_surj : Function.Surjective g := by
    rintro ⟨d, hd⟩
    obtain ⟨H, hH, hcard⟩ := exists_cocyclic_or_top_card_quotient_eq (Nat.dvd_of_mem_divisors hd)
    exact ⟨Quotient.mk (cocyclicIsoSetoid G) ⟨H, hH⟩, Subtype.ext hcard⟩
  have : Fintype {H : Subgroup G // IsCocyclic H ∨ H = ⊤} := Fintype.ofFinite _
  have : Fintype (Quotient (cocyclicIsoSetoid G)) := Quotient.fintype (cocyclicIsoSetoid G)
  constructor
  · intro hcard; by_contra hnot; push Not at hnot
    obtain ⟨H, K, hH, hK, hnot_iso, hcard_eq⟩ :=
      exists_not_mulEquiv_cocyclic_of_not_isHomocyclic hnot
    let qH := Quotient.mk (cocyclicIsoSetoid G) ⟨H, Or.inl hH⟩
    let qK := Quotient.mk (cocyclicIsoSetoid G) ⟨K, Or.inl hK⟩
    have hq_ne : qH ≠ qK := fun h ↦ hnot_iso (Quotient.exact h)
    have hg_eq : g qH = g qK := Subtype.ext (natCard_quotient_eq_of_natCard_eq hcard_eq)
    have hlt := Fintype.card_lt_of_surjective_not_injective g hg_surj
      fun hinj ↦ hq_ne (hinj hg_eq)
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hlt
    exact hlt.ne' hcard
  · intro hhom
    have hg_inj : Function.Injective g := by
      refine Quotient.ind₂ fun ⟨H, hH⟩ ⟨K, hK⟩ hgk ↦ Quotient.sound ?_
      have hcard_eq : Nat.card H = Nat.card K :=
        natCard_eq_of_natCard_quotient_eq (congrArg Subtype.val hgk)
      by_cases hH_top : H = ⊤
      · subst hH_top
        have hK_top : K = ⊤ :=
          Subgroup.eq_top_of_card_eq K (hcard_eq.symm.trans Subgroup.card_top)
        subst hK_top; exact ⟨MulEquiv.refl _⟩
      · have hK_ne : K ≠ ⊤ := fun hK_top ↦ by
          rw [hK_top, Subgroup.card_top] at hcard_eq
          exact hH_top (Subgroup.eq_top_of_card_eq H hcard_eq)
        exact (nonempty_mulEquiv_iff_card_eq_of_isHomocyclic hhom
          (hH.resolve_right hH_top) (hK.resolve_right hK_ne)).mpr hcard_eq
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective ⟨hg_inj, hg_surj⟩, Fintype.card_coe]

end Papers.arxiv_2201_06366
