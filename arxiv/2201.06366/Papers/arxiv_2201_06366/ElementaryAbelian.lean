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

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.GroupTheory.Torsion.Homocyclic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Papers.arxiv_2201_06366.Defs

import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition


/-!
# Homocyclic and Elementary Abelian $p$-Groups

Characterization of finite homocyclic $p$-groups via constant socle height, $\mathrm{Aut}(G)$-
transitivity on non-identity elements of elementary abelian $p$-groups, closure of elementary
abelian $p$-groups under passing to character groups, and existence of nontrivial characters of
distinct orders for non-elementary abelian $p$-groups.

## Main declarations

- `exists_fin_pi_zmod_addEquiv_of_hasConstantSocleHeight`: finite product decomposition
  $(\mathbb{Z}/p^m\mathbb{Z})^k$ ($k \ge 1$) for a finite group of constant socle height $(p, m)$
  with $m \ge 1$.
- `isHomocyclic_iff_exists_hasConstantSocleHeight`: equivalence between `IsHomocyclic G` and
  existence of constant socle height on `Additive G` for a finite abelian $p$-group.
- `isHomocyclic_of_isElementaryAbelianPGroup`, `monoidHom_units_isElementaryAbelianPGroup`:
  homocyclicity of elementary abelian $p$-groups and closure under character groups `G →* Fˣ`
  using `Group.IsElementaryAbelianPGroup`.
- `exists_mulAut_apply_eq_of_isElementaryAbelianPGroup`: $\mathrm{Aut}(G)$-transitivity on
  $G \setminus \{1\}$ for elementary abelian $p$-groups.
- `exists_characters_different_order_of_not_isElementaryAbelianPGroup`: two nontrivial characters
  of distinct orders on any non-elementary finite abelian $p$-group over a splitting field.

## Source correspondence

- Structural prerequisites for Section 2 (`Sec:2`, Corollary `nonisoexist`) and Section 3
  (character-group duality, $\mathrm{Aut}(G)$-transitivity, and non-elementary $p$-group
  characters in `main.tex`).
-/

public section

namespace Papers.arxiv_2201_06366

open DirectSum

section HomocyclicAndElementaryAbelian

private def multiplicativeFinPiAddEquiv {k n : ℕ} :
    Additive (Fin k → Multiplicative (ZMod n)) ≃+ (Fin k → ZMod n) where
  toFun x i := (x i).toAdd
  invFun y i := Multiplicative.ofAdd (y i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def mulEquivMultiplicativeAdditive (G : Type*) [Group G] :
    G ≃* Multiplicative (Additive G) where
  toFun x := Multiplicative.ofAdd (Additive.ofMul x)
  invFun y := Additive.toMul (Multiplicative.toAdd y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def piCongrLeftAddEquiv {ι ι' : Type*} (M : Type*) [AddCommMonoid M] (e : ι ≃ ι') :
    (ι → M) ≃+ (ι' → M) :=
  { Equiv.piCongrLeft' (fun _ ↦ M) e with map_add' := fun _ _ ↦ rfl }

/-- A nontrivial finite abelian group of constant socle height $(p, m)$ with $p$ prime and
$m \ge 1$ is isomorphic to $(\mathbb{Z}/p^m\mathbb{Z})^k$ for some $k \ge 1$. -/
theorem exists_fin_pi_zmod_addEquiv_of_hasConstantSocleHeight {A : Type*} [AddCommGroup A]
    [Finite A] [Nontrivial A] {p m : ℕ} (hp : p.Prime) (hm_pos : 1 ≤ m)
    (hm : AddCommGroup.HasConstantSocleHeight A p m) :
    ∃ k : ℕ, 1 ≤ k ∧ Nonempty (A ≃+ (Fin k → ZMod (p ^ m))) := by
  classical
  obtain ⟨ι, _, ⟨e⟩⟩ := hm.exists_basis_addEquiv_directSum_zmod hp
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have h10 : (1 : ZMod (p ^ m)) ≠ 0 := fun h ↦
    (one_lt_pow₀ hp.one_lt (Nat.one_le_iff_ne_zero.mp hm_pos)).not_ge
      (Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 (p ^ m)).mp (by simpa using h)))
  have hinj : Function.Injective
      (fun i : ι ↦ DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i (1 : ZMod (p ^ m))) := by
    intro i j hij
    by_contra hne
    have h0 := DFunLike.congr_fun hij j
    rw [DirectSum.of_eq_of_ne (β := fun _ : ι ↦ ZMod (p ^ m)) i j 1 (Ne.symm hne),
      DirectSum.of_eq_same] at h0
    exact h10 h0.symm
  have : Finite (⨁ _ : ι, ZMod (p ^ m)) := Finite.of_equiv A e.symm.toEquiv
  have hfin_iota : Finite ι := Finite.of_injective _ hinj
  let _ := Fintype.ofFinite ι
  obtain ⟨k, ⟨eFin⟩⟩ := @Finite.exists_equiv_fin ι hfin_iota
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    have : IsEmpty ι := ⟨fun i ↦ (eFin i).elim0⟩
    have : Subsingleton (⨁ _ : ι, ZMod (p ^ m)) := inferInstance
    exact not_subsingleton_iff_nontrivial.mpr ‹Nontrivial A› e.symm.injective.subsingleton
  exact ⟨k, hk_pos, ⟨e.symm.trans ((DirectSum.addEquivProd (fun _ : ι ↦ ZMod (p ^ m))).trans
    (piCongrLeftAddEquiv (ZMod (p ^ m)) eFin))⟩⟩

/-- A finite abelian $p$-group $G$ ($p$ prime) is homocyclic iff `Additive G` has constant socle
height $(p, m)$ for some $m \in \mathbb{N}$. -/
theorem isHomocyclic_iff_exists_hasConstantSocleHeight {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsHomocyclic G ↔ ∃ m : ℕ, AddCommGroup.HasConstantSocleHeight (Additive G) p m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isHomocyclic_iff]
  constructor
  · rintro ⟨k, n, hn_pos, ⟨e⟩⟩
    by_cases hsub : Subsingleton G
    · have : Subsingleton (Additive G) := hsub
      exact ⟨0, AddCommGroup.hasConstantSocleHeight_of_subsingleton (Additive G) p 0⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have hk_ne : k ≠ 0 := by
        rintro rfl
        have : Subsingleton (Fin 0 → Multiplicative (ZMod n)) :=
          ⟨fun a b ↦ funext fun i ↦ i.elim0⟩
        exact not_subsingleton_iff_nontrivial.mpr hsub e.injective.subsingleton
      have hn_ne1 : n ≠ 1 := by
        rintro rfl
        have : Subsingleton (Multiplicative (ZMod 1)) :=
          ⟨fun a b ↦ Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
        have : Subsingleton (Fin k → Multiplicative (ZMod 1)) :=
          ⟨fun a b ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
        exact not_subsingleton_iff_nontrivial.mpr hsub e.injective.subsingleton
      have : NeZero n := ⟨hn_pos.ne'⟩
      obtain ⟨r, hr⟩ := (IsPGroup.iff_card (p := p) (G := G)).mp hG
      have hnk : n ^ k = p ^ r := by
        have h1 : Nat.card G = Nat.card (Fin k → Multiplicative (ZMod n)) :=
          Nat.card_congr e.toEquiv
        rw [hr, Nat.card_pi] at h1
        simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Finset.prod_const,
          Finset.card_fin] at h1
        exact h1.symm
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      obtain ⟨m, _, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp ⟨n ^ k', by rw [← hnk, hk', pow_succ']⟩
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hmz : m = 0 := by omega
        rw [hmz, pow_zero] at hm_eq
        exact hn_ne1 hm_eq
      subst hm_eq
      let eAdd : (⨁ _ : Fin k, ZMod (p ^ m)) ≃+ Additive G :=
        (DirectSum.addEquivProd (fun _ : Fin k ↦ ZMod (p ^ m))).trans
          (multiplicativeFinPiAddEquiv.symm.trans e.symm.toAdditive)
      exact ⟨m, (AddCommGroup.hasConstantSocleHeight_congr eAdd).mp
        (AddCommGroup.hasConstantSocleHeight_directSum_zmod_prime_pow (Fin k) hp hm_pos)⟩
  · rintro ⟨m, hm⟩
    by_cases hsub : Subsingleton G
    · exact ⟨0, 1, Nat.one_pos,
        ⟨MulEquiv.ofBijective (1 : G →* (Fin 0 → Multiplicative (ZMod 1)))
          ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩⟩⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have : Nontrivial (Additive G) := hsub
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact absurd (AddCommGroup.hasConstantSocleHeight_zero_iff.mp hm)
          (not_subsingleton_iff_nontrivial.mpr this)
      · obtain ⟨k, _, ⟨eProd⟩⟩ :=
          exists_fin_pi_zmod_addEquiv_of_hasConstantSocleHeight hp hm_pos hm
        exact ⟨k, p ^ m, pow_pos hp.pos m, ⟨(mulEquivMultiplicativeAdditive G).trans
          (eProd.toMultiplicative.trans multiplicativeFinPiAddEquiv.symm.toMultiplicative)⟩⟩

/-- Every finite elementary abelian $p$-group ($p$ prime) is homocyclic. -/
theorem isHomocyclic_of_isElementaryAbelianPGroup {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : Group.IsElementaryAbelianPGroup p G) : IsHomocyclic G := by
  rw [isHomocyclic_iff_exists_hasConstantSocleHeight hp (fun g ↦ ⟨1, by simpa using hG.2 g⟩)]
  exact ⟨1, (AddCommGroup.hasConstantSocleHeight_one_iff).mpr fun x ↦
    Additive.toMul.injective (by rw [toMul_nsmul, hG.2, toMul_zero])⟩

/-- The character group `G →* Fˣ` of an elementary abelian $p$-group is an elementary abelian
$p$-group. -/
theorem monoidHom_units_isElementaryAbelianPGroup {F G : Type*} [CommMonoid F] [Group G]
    {p : ℕ} (hG : Group.IsElementaryAbelianPGroup p G) :
    Group.IsElementaryAbelianPGroup p (G →* Fˣ) := by
  refine Group.isElementaryAbelianPGroup_iff.mpr ⟨inferInstance, fun χ ↦ ?_⟩
  ext1 g
  simp [← map_pow, hG.2 g]

/-- In an elementary abelian $p$-group $G$ ($p$ prime), any two non-identity elements $x, y \ne 1$
are mapped to each other by some $\varphi \in \mathrm{Aut}(G)$. -/
theorem exists_mulAut_apply_eq_of_isElementaryAbelianPGroup {G : Type*} [CommGroup G]
    {p : ℕ} (hp : p.Prime) (hG : Group.IsElementaryAbelianPGroup p G)
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ φ : MulAut G, φ x = y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have _ : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule fun a ↦
    Additive.toMul.injective (by rw [toMul_nsmul, hG.2, toMul_zero])
  let x' : Additive G := Additive.ofMul x
  let y' : Additive G := Additive.ofMul y
  have hx_ind : LinearIndepOn (ZMod p) id ({x'} : Set (Additive G)) :=
    (linearIndepOn_singleton_iff (ZMod p)).mpr fun h ↦ hx (Additive.ofMul.injective h)
  have hy_ind : LinearIndepOn (ZMod p) id ({y'} : Set (Additive G)) :=
    (linearIndepOn_singleton_iff (ZMod p)).mpr fun h ↦ hy (Additive.ofMul.injective h)
  let bx := Module.Basis.extend hx_ind
  let by_ := Module.Basis.extend hy_ind
  let ix : hx_ind.extend (Set.subset_univ _) :=
    ⟨x', hx_ind.subset_extend (Set.subset_univ _) (Set.mem_singleton x')⟩
  let iy : hy_ind.extend (Set.subset_univ _) :=
    ⟨y', hy_ind.subset_extend (Set.subset_univ _) (Set.mem_singleton y')⟩
  obtain ⟨e₀⟩ := Cardinal.eq.mp (bx.mk_eq_rank''.trans by_.mk_eq_rank''.symm)
  let L := bx.equiv by_ (e₀.trans (Equiv.swap (e₀ ix) iy))
  have hL : L x' = y' := by
    have hix : bx ix = x' := Module.Basis.extend_apply_self hx_ind ix
    have hiy : by_ iy = y' := Module.Basis.extend_apply_self hy_ind iy
    rw [← hix, bx.equiv_apply]
    simp [hiy]
  exact ⟨(mulEquivMultiplicativeAdditive G).trans
    (L.toAddEquiv.toMultiplicative.trans (mulEquivMultiplicativeAdditive G).symm),
    Additive.ofMul.injective hL⟩

/-- If a finite abelian $p$-group $G$ ($p$ prime) is not elementary abelian and $F$ has enough
$\exp(G)$-th roots of unity, then $G$ has two nontrivial characters of distinct orders. -/
theorem exists_characters_different_order_of_not_isElementaryAbelianPGroup
    {F G : Type*} [Field F] [CommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hnot : ¬ Group.IsElementaryAbelianPGroup p G)
    [HasEnoughRootsOfUnity F (Monoid.exponent G)] :
    ∃ χ₁ χ₂ : G →* Fˣ, χ₁ ≠ 1 ∧ χ₂ ≠ 1 ∧ orderOf χ₁ ≠ orderOf χ₂ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Group.isElementaryAbelianPGroup_iff] at hnot
  push Not at hnot
  obtain ⟨g₀, hg₀⟩ := hnot inferInstance
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := Subgroup.zpowers g₀)).mp
    (hG.to_subgroup (Subgroup.zpowers g₀))
  rw [Nat.card_zpowers] at hk
  have hk2 : 2 ≤ k := by
    by_contra hk_lt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [pow_zero, orderOf_eq_one_iff] at hk
      exact hg₀ (by simp [hk])
    · rw [pow_one] at hk
      exact hg₀ (hk ▸ pow_orderOf_eq_one g₀)
  let g : G := g₀ ^ (p ^ (k - 2))
  have hpow_eq : p ^ (k - 2) * p ^ 2 = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hk2]
  have hord_g : orderOf g = p ^ 2 := by
    rw [orderOf_pow' g₀ (pow_ne_zero _ hp.ne_zero), hk,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))]
    exact Nat.div_eq_of_eq_mul_left (pow_pos hp.pos (k - 2)) (by rw [← hpow_eq, mul_comm])
  let h : G := g ^ p
  have hord_h : orderOf h = p := by
    rw [orderOf_pow' g hp.ne_zero, hord_g, Nat.gcd_eq_right (dvd_pow_self p (by decide))]
    exact Nat.div_eq_of_eq_mul_left hp.pos (by ring)
  obtain ⟨E⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G F
  have hp1 := hp.one_lt
  refine ⟨E.symm g, E.symm h, ?_, ?_, ?_⟩
  · intro h1
    have hord1 : orderOf (E.symm g) = 1 := by simp [h1]
    rw [E.symm.orderOf_eq, hord_g] at hord1
    exact (one_lt_pow₀ hp1 (by decide)).ne' hord1
  · intro h1
    have hord1 : orderOf (E.symm h) = 1 := by simp [h1]
    rw [E.symm.orderOf_eq, hord_h] at hord1
    exact hp.ne_one hord1
  · rw [E.symm.orderOf_eq, E.symm.orderOf_eq, hord_g, hord_h]
    exact (lt_self_pow₀ hp1 (by decide)).ne'

end HomocyclicAndElementaryAbelian

end Papers.arxiv_2201_06366
