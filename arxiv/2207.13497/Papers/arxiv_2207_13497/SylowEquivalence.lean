module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Papers.arxiv_2207_13497.GroupTheory

/-!
# Abelian Sylow $p'$-Subgroups and Monomial Isotopism Reduction

Formalization of Lemma `\label{lem:zpsylow}` and Theorem `\label{thm:equivalence}` from
Section 3 of Faruk Göloğlu and Lukas Kölsch, *Counting the number of
non-isotopic Taniguchi semifields* (`arXiv:2207.13497`):

1. **Abelian Sylow $p'$-subgroups (`sylow_glProd_commutative`)**: for a Zsigmondy prime $p'$ of
   $(p, m)$ with $m \ge 2$, the $p'$-part of $|\mathrm{GL}_{2m}(\mathbb{F}_p)|$ is $|R|^2$, so
   the diagonal $p'$-torus $R \times R$ is a Sylow $p'$-subgroup of $\mathrm{GL}(F \times F)$, and
   all Sylow $p'$-subgroups of $\mathrm{GL}(F \times F)$ and $\mathrm{GL}(F \times F)^3$ are
   abelian.
2. **Sylow $p'$-subgroup criterion (`Lemma lem:zpsylow`, `isSylow_ZRSubgroup`)**: if
   $C_{q,\alpha,a,b}$ contains $Z^{(q)}$ as an index-$I$ subgroup with $p' \nmid I$, then
   $Z_R^{(q)}$ is a Sylow $p'$-subgroup of $\mathrm{Aut}(T(q, \alpha, a, b))$.
3. **Monomial isotopism reduction (`Theorem thm:equivalence`, `exists_monomial_isotopism`)**:
   under Condition `(C)`, any Albert isotopism between $T(q_1, \alpha, a, b)$ and
   $T(q_2, \alpha', a', b')$ can be adjusted by an autotopism of $T(q_1, \alpha, a, b)$ to an
   isotopism $(N, L, M)$ whose nonzero subfunctions of $L$ and $M$ are monomials of the same
   degree.

## Main declarations

- `card_glProd_eq_prod`, `sylow_gl_commutative`, `sylow_glProd_commutative`: order of
  $\mathrm{GL}(F \times F)$ and commutativity of Sylow $p'$-subgroups of $\mathrm{GL}(F \times F)$
  and $\mathrm{GL}(F \times F)^3$.
- `isSylow_ZRSubgroup`: $Z_R^{(q)}$ is a Sylow $p'$-subgroup of $\mathrm{Aut}(\mathbb{P})$ under
  Condition `(C)` (`Lemma lem:zpsylow`).
- `HasSameDegreeMonomialSubfns`, `exists_monomial_isotopism`: existence of a monomial-subfunction
  isotopism (`Theorem thm:equivalence`).

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Lemma `\label{lem:zpsylow}`: `sylow_glProd_commutative`, `isSylow_ZRSubgroup`.
  - Theorem `\label{thm:equivalence}`: `HasSameDegreeMonomialSubfns`,
    `exists_monomial_isotopism`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section SylowSubgroups

/-- Cardinality of `GL(F × F)` over `ZMod p` when `|F| = p ^ m`. -/
theorem card_gl_prod_eq_prod {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m) :
    Nat.card ((F × F) ≃ₗ[ZMod p] (F × F)) =
      ∏ i : Fin (2 * m), (p ^ (2 * m) - p ^ (i : ℕ)) := by
  have hfr_F : Module.finrank (ZMod p) F = m := by
    have hc : (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) F = p ^ m := by
      rw [← Module.card_eq_pow_finrank (K := ZMod p) (V := F), hcard]
    rw [ZMod.card] at hc
    exact Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt hc
  have hfr_FF : Module.finrank (ZMod p) (F × F) = 2 * m := by
    rw [Module.finrank_prod, hfr_F, two_mul]
  let b : Module.Basis (Fin (2 * m)) (ZMod p) (F × F) :=
    Module.finBasisOfFinrankEq (ZMod p) (F × F) hfr_FF
  let eb := Module.Basis.equivFun b
  let e₁ : ((F × F) ≃ₗ[ZMod p] (F × F)) ≃*
      ((Fin (2 * m) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * m) → ZMod p)) :=
    { toFun := fun g ↦ eb.symm.trans (g.trans eb)
      invFun := fun g ↦ eb.trans (g.trans eb.symm)
      left_inv := fun g ↦ LinearEquiv.ext fun x ↦ by simp
      right_inv := fun g ↦ LinearEquiv.ext fun x ↦ by simp
      map_mul' := fun g₁ g₂ ↦ LinearEquiv.ext fun x ↦ by simp }
  let e₂ : ((Fin (2 * m) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * m) → ZMod p)) ≃*
      Matrix.GeneralLinearGroup (Fin (2 * m)) (ZMod p) :=
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin (2 * m) → ZMod p)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm)
  rw [Nat.card_congr (e₁.trans e₂).toEquiv, Matrix.card_GL_field (𝔽 := ZMod p) (2 * m), ZMod.card]

private lemma zsigmondy_not_dvd_factor {p m p' j : ℕ} [Fact (Nat.Prime p)]
    (hzsig : Nat.IsZsigmondyPrime p m p') (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * m)
    (hjm : j ≠ m) (hj2m : j ≠ 2 * m) : ¬ p' ∣ (p ^ j - 1) := by
  intro hdvd
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · exact hzsig.not_dvd_of_lt (by omega) hlt hdvd
  · have hrm : 1 ≤ j - m ∧ j - m < m := by omega
    have hsplit : p ^ j - 1 = p ^ (j - m) * (p ^ m - 1) + (p ^ (j - m) - 1) := by
      have hp1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
      have hp2 : 1 ≤ p ^ (j - m) := Nat.one_le_pow (j - m) p (Fact.out : Nat.Prime p).pos
      have hmul : p ^ (j - m) * p ^ m = p ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hmul_z : (p : ℤ) ^ (j - m) * (p : ℤ) ^ m = (p : ℤ) ^ j := by exact_mod_cast hmul
      zify [hp1, hp2, show 1 ≤ p ^ j from Nat.one_le_pow j p (Fact.out : Nat.Prime p).pos]
      rw [← hmul_z]
      ring
    rw [hsplit] at hdvd
    have hdvd_rem : p' ∣ (p ^ (j - m) - 1) :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hzsig.dvd _)).mp hdvd
    exact hzsig.not_dvd_of_lt hrm.1 hrm.2 hdvd_rem

/-- Every Sylow `p'`-subgroup of `GL(F × F)` is commutative when `p'` is a Zsigmondy prime for
`(p, m)` with `2 ≤ m`. -/
theorem sylow_gl_commutative {p m p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hm2 : 2 ≤ m)
    (hzsig : Nat.IsZsigmondyPrime p m p') (Q : Sylow p' ((F × F) ≃ₗ[ZMod p] (F × F))) :
    ∀ g₁ g₂ : Q, g₁ * g₂ = g₂ * g₁ := by
  classical
  have : Finite ((F × F) ≃ₗ[ZMod p] (F × F)) :=
    Finite.of_injective (fun g : (F × F) ≃ₗ[ZMod p] (F × F) ↦ (g : (F × F) → (F × F)))
      DFunLike.coe_injective
  have hp'_gt2 : 2 < p' := hzsig.two_lt_of_two_le hm2
  have hp'_not_dvd_2 : ¬ p' ∣ 2 := by
    intro h2
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  have hp'_not_dvd_p : ¬ p' ∣ p := fun h ↦ hzsig.not_dvd_base h
  have hp'_not_dvd_add : ¬ p' ∣ (p ^ m + 1) := by
    intro hadd
    have hp1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
    have hdiff : p ^ m + 1 = (p ^ m - 1) + 2 := by omega
    rw [hdiff] at hadd
    exact hp'_not_dvd_2 ((Nat.dvd_add_right hzsig.dvd).mp hadd)
  let R := sylowUnits F p'
  have hR_card_mul : Nat.card R * R.index = p ^ m - 1 := by
    have h := Subgroup.card_mul_index R
    rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, hcard] at h
    exact h
  have hR_not_dvd_idx : ¬ p' ∣ R.index :=
    Sylow.not_dvd_index (Classical.arbitrary (Sylow p' Fˣ))
  let φ : (R × R) →* ((F × F) ≃ₗ[ZMod p] (F × F)) :=
    { toFun := fun rs ↦ diagLinearEquiv p F rs.1.1 rs.2.1
      map_one' := by ext ⟨x, y⟩ <;> simp
      map_mul' := fun rs₁ rs₂ ↦ by ext ⟨x, y⟩ <;> simp [mul_assoc] }
  have hφ_inj : Function.Injective φ := by
    intro ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩ h
    have h1 := congrArg (fun g ↦ (g (1, 0)).1) h
    have h2 := congrArg (fun g ↦ (g (0, 1)).2) h
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, diagLinearEquiv_apply, mul_one] at h1 h2
    exact Prod.ext (Subtype.ext (Units.ext h1)) (Subtype.ext (Units.ext h2))
  let D : Subgroup ((F × F) ≃ₗ[ZMod p] (F × F)) := φ.range
  have hD_card : Nat.card D = Nat.card R ^ 2 := by
    let eD : (R × R) ≃ D :=
      Equiv.ofBijective (fun x ↦ ⟨φ x, x, rfl⟩)
        ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    rw [← Nat.card_congr eD, Nat.card_prod, sq]
  have hGL_card : Nat.card ((F × F) ≃ₗ[ZMod p] (F × F)) =
      (p ^ m - 1) ^ 2 *
        ((p ^ m + 1) * ∏ i : Fin (2 * m),
          if i.val = 0 ∨ i.val = m then p ^ i.val else (p ^ (2 * m) - p ^ i.val)) := by
    rw [card_gl_prod_eq_prod F hcard]
    let i0 : Fin (2 * m) := ⟨0, by omega⟩
    let im : Fin (2 * m) := ⟨m, by omega⟩
    have h0 : i0 ∈ (Finset.univ : Finset (Fin (2 * m))) := Finset.mem_univ _
    have hm_mem : im ∈ (Finset.univ.erase i0) :=
      Finset.mem_erase.mpr ⟨by simp [i0, im]; omega, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ hm_mem]
    have hterm0 : p ^ (2 * m) - p ^ (0 : ℕ) = (p ^ m - 1) * (p ^ m + 1) := by
      have hp1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
      rw [pow_zero, two_mul, pow_add]
      zify [hp1, show 1 ≤ p ^ m * p ^ m from Nat.mul_pos hp1 hp1]
      ring
    have htermm : p ^ (2 * m) - p ^ m = p ^ m * (p ^ m - 1) := by
      have hp1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
      rw [two_mul, pow_add]
      zify [hp1, show p ^ m ≤ p ^ m * p ^ m from Nat.le_mul_self _]
      ring
    simp only [i0, im, hterm0, htermm]
    have hrest :
        (∏ x ∈ (Finset.univ.erase i0).erase im, (p ^ (2 * m) - p ^ x.val)) *
          (p ^ 0 * p ^ m) =
        ∏ i : Fin (2 * m),
          if i.val = 0 ∨ i.val = m then p ^ i.val else (p ^ (2 * m) - p ^ i.val) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin (2 * m))) _ h0,
        ← Finset.mul_prod_erase _ _ hm_mem]
      simp only [i0, im, true_or, ↓reduceIte, or_true]
      have hcongr :
          ∏ x ∈ (Finset.univ.erase i0).erase im,
            (if x.val = 0 ∨ x.val = m then p ^ x.val else (p ^ (2 * m) - p ^ x.val)) =
          ∏ x ∈ (Finset.univ.erase i0).erase im,
            (p ^ (2 * m) - p ^ x.val) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx1 : x ≠ im := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hne0 : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have hnem : x.val ≠ m := fun h ↦ hx1 (Fin.ext h)
        simp [hne0, hnem]
      rw [hcongr]
      ring
    rw [← hrest]
    ring
  have hD_not_dvd_idx : ¬ p' ∣ D.index := by
    have hmul_D : Nat.card D * D.index = Nat.card ((F × F) ≃ₗ[ZMod p] (F × F)) :=
      Subgroup.card_mul_index D
    rw [hD_card, hGL_card, ← hR_card_mul, mul_pow] at hmul_D
    have hR_pos : 0 < Nat.card R ^ 2 := pow_pos Nat.card_pos 2
    have hidx_eq : D.index = R.index ^ 2 *
        ((p ^ m + 1) * ∏ i : Fin (2 * m),
          if i.val = 0 ∨ i.val = m then p ^ i.val else (p ^ (2 * m) - p ^ i.val)) :=
      Nat.eq_of_mul_eq_mul_left hR_pos (by linear_combination hmul_D)
    rw [hidx_eq]
    intro hdvd
    rcases (Fact.out : Nat.Prime p').dvd_mul.mp hdvd with h1 | h2
    · exact hR_not_dvd_idx ((Fact.out : Nat.Prime p').dvd_of_dvd_pow h1)
    · rcases (Fact.out : Nat.Prime p').dvd_mul.mp h2 with h2a | h2b
      · exact hp'_not_dvd_add h2a
      · obtain ⟨i, _, hi_dvd⟩ :=
          Prime.exists_mem_finset_dvd (Fact.out : Nat.Prime p').prime h2b
        split_ifs at hi_dvd with h0m
        · exact hp'_not_dvd_p ((Fact.out : Nat.Prime p').dvd_of_dvd_pow hi_dvd)
        · push Not at h0m
          have hfac : p ^ (2 * m) - p ^ i.val = p ^ i.val * (p ^ (2 * m - i.val) - 1) := by
            have hp1 : 1 ≤ p ^ (2 * m - i.val) :=
              Nat.one_le_pow _ p (Fact.out : Nat.Prime p).pos
            have hmul : p ^ i.val * p ^ (2 * m - i.val) = p ^ (2 * m) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            have hmul_z : (p : ℤ) ^ i.val * (p : ℤ) ^ (2 * m - i.val) = (p : ℤ) ^ (2 * m) := by
              exact_mod_cast hmul
            zify [hp1, show p ^ i.val ≤ p ^ (2 * m) from
              Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos (by omega)]
            rw [← hmul_z]
            ring
          rw [hfac] at hi_dvd
          rcases (Fact.out : Nat.Prime p').dvd_mul.mp hi_dvd with ha | hb
          · exact hp'_not_dvd_p ((Fact.out : Nat.Prime p').dvd_of_dvd_pow ha)
          · exact zsigmondy_not_dvd_factor hzsig (by omega) (by omega)
              (by omega) (by omega) hb
  have hD_isPGroup : IsPGroup p' D := by
    have hR_pg : IsPGroup p' R := (Classical.arbitrary (Sylow p' Fˣ)).isPGroup
    obtain ⟨e, he⟩ := hR_pg.exists_card_eq
    refine IsPGroup.of_card (n := 2 * e) ?_
    rw [hD_card, he, ← pow_mul, mul_comm]
  let D_sylow : Sylow p' ((F × F) ≃ₗ[ZMod p] (F × F)) := hD_isPGroup.toSylow hD_not_dvd_idx
  obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
    (by rw [Sylow.orbit_eq_top D_sylow]; trivial :
      Q ∈ MulAction.orbit ((F × F) ≃ₗ[ZMod p] (F × F)) D_sylow)
  have hD_comm : ∀ x y : D, x * y = y * x := by
    rintro ⟨_, ⟨rs₁, rfl⟩⟩ ⟨_, ⟨rs₂, rfl⟩⟩
    ext ⟨x, y⟩ <;> simp [φ, mul_comm, mul_left_comm]
  intro g₁ g₂
  have hg₁ : u⁻¹ * g₁.1 * u ∈ D := by
    have hmem : (u⁻¹ • Q : Sylow p' _).toSubgroup = D := by
      rw [← hu, inv_smul_smul]; rfl
    rw [← hmem, Sylow.coe_subgroup_smul]
    exact ⟨g₁.1, g₁.2, by simp⟩
  have hg₂ : u⁻¹ * g₂.1 * u ∈ D := by
    have hmem : (u⁻¹ • Q : Sylow p' _).toSubgroup = D := by
      rw [← hu, inv_smul_smul]; rfl
    rw [← hmem, Sylow.coe_subgroup_smul]
    exact ⟨g₂.1, g₂.2, by simp⟩
  have hcomm := congrArg Subtype.val (hD_comm ⟨_, hg₁⟩ ⟨_, hg₂⟩)
  simp only [Subgroup.coe_mul] at hcomm
  have hconj_eq : u⁻¹ * (g₁.1 * g₂.1) * u = u⁻¹ * (g₂.1 * g₁.1) * u := by
    calc
      u⁻¹ * (g₁.1 * g₂.1) * u = (u⁻¹ * g₁.1 * u) * (u⁻¹ * g₂.1 * u) := by group
      _ = (u⁻¹ * g₂.1 * u) * (u⁻¹ * g₁.1 * u) := hcomm
      _ = u⁻¹ * (g₂.1 * g₁.1) * u := by group
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hconj_eq))

/-- Every Sylow `p'`-subgroup of `GL(F × F) × GL(F × F) × GL(F × F)` is commutative when `p'`
is a Zsigmondy prime for `(p, m)` with `2 ≤ m`. -/
theorem sylow_glProd_commutative {p m p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (hm2 : 2 ≤ m)
    (hzsig : Nat.IsZsigmondyPrime p m p')
    (U : Sylow p' (((F × F) ≃ₗ[ZMod p] (F × F)) ×
      ((F × F) ≃ₗ[ZMod p] (F × F)) × ((F × F) ≃ₗ[ZMod p] (F × F)))) :
    ∀ g₁ g₂ : U, g₁ * g₂ = g₂ * g₁ := by
  let GL2 := (F × F) ≃ₗ[ZMod p] (F × F)
  have : Finite GL2 :=
    Finite.of_injective (fun g : GL2 ↦ (g : (F × F) → (F × F))) DFunLike.coe_injective
  let Q : Sylow p' GL2 := Classical.arbitrary (Sylow p' GL2)
  let P3 : Subgroup (GL2 × GL2 × GL2) := (Q : Subgroup GL2).prod ((Q : Subgroup GL2).prod Q)
  have hP3_pg : IsPGroup p' P3 := by
    rw [IsPGroup.iff_orderOf]
    rintro ⟨⟨a, b, c⟩, ha, hb, hc⟩
    obtain ⟨k₁, hk₁⟩ := (IsPGroup.iff_orderOf.mp Q.isPGroup) ⟨a, ha⟩
    obtain ⟨k₂, hk₂⟩ := (IsPGroup.iff_orderOf.mp Q.isPGroup) ⟨b, hb⟩
    obtain ⟨k₃, hk₃⟩ := (IsPGroup.iff_orderOf.mp Q.isPGroup) ⟨c, hc⟩
    have ha' : a ^ (p' ^ k₁) = 1 := by
      have h1 : (⟨a, ha⟩ : Q) ^ (p' ^ k₁) = 1 := by rw [← hk₁, pow_orderOf_eq_one]
      exact congrArg Subtype.val h1
    have hb' : b ^ (p' ^ k₂) = 1 := by
      have h1 : (⟨b, hb⟩ : Q) ^ (p' ^ k₂) = 1 := by rw [← hk₂, pow_orderOf_eq_one]
      exact congrArg Subtype.val h1
    have hc' : c ^ (p' ^ k₃) = 1 := by
      have h1 : (⟨c, hc⟩ : Q) ^ (p' ^ k₃) = 1 := by rw [← hk₃, pow_orderOf_eq_one]
      exact congrArg Subtype.val h1
    have hdvd : orderOf (⟨(a, b, c), ha, hb, hc⟩ : P3) ∣ p' ^ (k₁ + k₂ + k₃) := by
      rw [orderOf_dvd_iff_pow_eq_one]
      refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp [pow_add, pow_mul, ha']
      · simp only [Subgroup.coe_pow, Prod.pow_def, OneMemClass.coe_one, Prod.snd_one, Prod.fst_one,
          pow_add, pow_mul]
        rw [← pow_mul (m := p' ^ k₁), mul_comm (p' ^ k₁), pow_mul, hb', one_pow, one_pow]
      · simp only [Subgroup.coe_pow, Prod.pow_def, OneMemClass.coe_one, Prod.snd_one,
          pow_add, pow_mul]
        rw [← pow_mul, ← pow_mul]
        have hexp : p' ^ k₁ * (p' ^ k₂ * p' ^ k₃) = p' ^ k₃ * (p' ^ k₁ * p' ^ k₂) := by ring
        rw [hexp, pow_mul, hc', one_pow]
    rcases (Nat.dvd_prime_pow (Fact.out : Nat.Prime p')).mp hdvd with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  have hP3_not_dvd : ¬ p' ∣ P3.index := by
    have hidx : P3.index = (Q : Subgroup GL2).index *
        ((Q : Subgroup GL2).index * (Q : Subgroup GL2).index) := by
      simp [P3, Subgroup.index_prod]
    rw [hidx]
    intro hdvd
    rcases (Fact.out : Nat.Prime p').dvd_mul.mp hdvd with h1 | h2
    · exact Sylow.not_dvd_index Q h1
    · rcases (Fact.out : Nat.Prime p').dvd_mul.mp h2 with h2a | h2b
      · exact Sylow.not_dvd_index Q h2a
      · exact Sylow.not_dvd_index Q h2b
  let P3_sylow : Sylow p' (GL2 × GL2 × GL2) := hP3_pg.toSylow hP3_not_dvd
  obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
    (by rw [Sylow.orbit_eq_top P3_sylow]; trivial :
      U ∈ MulAction.orbit (GL2 × GL2 × GL2) P3_sylow)
  have hP3_comm : ∀ x y : P3, x * y = y * x := by
    rintro ⟨⟨a₁, b₁, c₁⟩, ha₁, hb₁, hc₁⟩ ⟨⟨a₂, b₂, c₂⟩, ha₂, hb₂, hc₂⟩
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact congrArg Subtype.val (sylow_gl_commutative F hcard hm2 hzsig Q ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
    · exact congrArg Subtype.val (sylow_gl_commutative F hcard hm2 hzsig Q ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩)
    · exact congrArg Subtype.val (sylow_gl_commutative F hcard hm2 hzsig Q ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩)
  intro g₁ g₂
  have hg₁ : u⁻¹ * g₁.1 * u ∈ P3 := by
    have hmem : (u⁻¹ • U : Sylow p' _).toSubgroup = P3 := by
      rw [← hu, inv_smul_smul]; rfl
    rw [← hmem, Sylow.coe_subgroup_smul]
    exact ⟨g₁.1, g₁.2, by simp⟩
  have hg₂ : u⁻¹ * g₂.1 * u ∈ P3 := by
    have hmem : (u⁻¹ • U : Sylow p' _).toSubgroup = P3 := by
      rw [← hu, inv_smul_smul]; rfl
    rw [← hmem, Sylow.coe_subgroup_smul]
    exact ⟨g₂.1, g₂.2, by simp⟩
  have hcomm := congrArg Subtype.val (hP3_comm ⟨_, hg₁⟩ ⟨_, hg₂⟩)
  simp only [Subgroup.coe_mul] at hcomm
  have hconj_eq : u⁻¹ * (g₁.1 * g₂.1) * u = u⁻¹ * (g₂.1 * g₁.1) * u := by
    calc
      u⁻¹ * (g₁.1 * g₂.1) * u = (u⁻¹ * g₁.1 * u) * (u⁻¹ * g₂.1 * u) := by group
      _ = (u⁻¹ * g₂.1 * u) * (u⁻¹ * g₁.1 * u) := hcomm
      _ = u⁻¹ * (g₂.1 * g₁.1) * u := by group
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hconj_eq))

/-- `Lemma lem:zpsylow`: if `C_{q, α, a, b}` contains `Z^{(q)}` as an index-`I` subgroup with
`p' ∤ I`, then `Z_R^{(q)}` is a Sylow `p'`-subgroup of `Aut(T(q, α, a, b))`. -/
theorem isSylow_ZRSubgroup {p m k p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b : F}
    (hcard : Fintype.card F = p ^ m) (hm2 : 2 ≤ m)
    (hzsig : Nat.IsZsigmondyPrime p m p')
    (hC : ¬ p' ∣ (ZSubgroup (p := p) (k := k) α a b).relIndex (centralizerZR α a b p')) :
    ∃ T : Sylow p' (Autotopism (ZMod p) (TaniguchiMul F p k α a b)),
      (T : Subgroup (Autotopism (ZMod p) (TaniguchiMul F p k α a b))) =
        ZRSubgroup α a b p' := by
  have : Finite (TaniguchiMul F p k α a b ≃ₗ[ZMod p] TaniguchiMul F p k α a b) :=
    Finite.of_injective
      (fun g : TaniguchiMul F p k α a b ≃ₗ[ZMod p] TaniguchiMul F p k α a b ↦
        (g : TaniguchiMul F p k α a b → TaniguchiMul F p k α a b))
      DFunLike.coe_injective
  have : Finite (Autotopism (ZMod p) (TaniguchiMul F p k α a b)) :=
    Finite.of_injective Autotopism.toGLProd Autotopism.toGLProd_injective
  have hZR_pg : IsPGroup p' (ZRSubgroup (p := p) (k := k) α a b p') := by
    have hR_pg : IsPGroup p' (sylowUnits F p') :=
      (Classical.arbitrary (Sylow p' Fˣ)).isPGroup
    exact hR_pg.map (gammaHom α a b)
  obtain ⟨T, hZR_le_T⟩ := hZR_pg.exists_le_sylow
  let e : TaniguchiMul F p k α a b ≃ₗ[ZMod p] (F × F) :=
    TaniguchiMul.toProdLinearEquiv (ZMod p)
  let Φ : Autotopism (ZMod p) (TaniguchiMul F p k α a b) →*
      (((F × F) ≃ₗ[ZMod p] (F × F)) ×
        ((F × F) ≃ₗ[ZMod p] (F × F)) × ((F × F) ≃ₗ[ZMod p] (F × F))) :=
    { toFun := fun γ ↦ (e.symm.trans (γ.out.trans e),
        e.symm.trans (γ.left.trans e), e.symm.trans (γ.right.trans e))
      map_one' := by ext ⟨x, y⟩ <;> simp
      map_mul' := fun γ₁ γ₂ ↦ by ext ⟨x, y⟩ <;> simp }
  have hΦ_inj : Function.Injective Φ := by
    intro γ₁ γ₂ h
    rcases Prod.mk.inj h with ⟨hout, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hleft, hright⟩
    refine NonAssocRing.Isotopy.ext (LinearEquiv.ext fun z ↦ ?_)
      (LinearEquiv.ext fun z ↦ ?_) (LinearEquiv.ext fun z ↦ ?_)
    · have hz := DFunLike.congr_fun hleft (e z)
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hz
      exact e.injective hz
    · have hz := DFunLike.congr_fun hright (e z)
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hz
      exact e.injective hz
    · have hz := DFunLike.congr_fun hout (e z)
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hz
      exact e.injective hz
  obtain ⟨U, hTU⟩ := (T.isPGroup.map Φ).exists_le_sylow
  have hT_comm : ∀ x y : T, x * y = y * x := by
    intro x y
    have hxU : Φ x.1 ∈ U := hTU ⟨x.1, x.2, rfl⟩
    have hyU : Φ y.1 ∈ U := hTU ⟨y.1, y.2, rfl⟩
    have hcomm := congrArg Subtype.val
      (sylow_glProd_commutative F hcard hm2 hzsig U ⟨Φ x.1, hxU⟩ ⟨Φ y.1, hyU⟩)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← map_mul, ← map_mul] at hcomm
    exact Subtype.ext (hΦ_inj hcomm)
  have hT_le_C :
      (T : Subgroup (Autotopism (ZMod p) (TaniguchiMul F p k α a b))) ≤
        centralizerZR α a b p' := by
    intro t ht
    rw [centralizerZR_def, Subgroup.mem_centralizer_iff]
    intro z hz
    exact congrArg Subtype.val (hT_comm ⟨z, hZR_le_T hz⟩ ⟨t, ht⟩)
  have hZR_not_dvd_Z :
      ¬ p' ∣ (ZRSubgroup (p := p) (k := k) α a b p').relIndex (ZSubgroup α a b) := by
    have hmul1 : Nat.card (ZRSubgroup (p := p) (k := k) α a b p') *
        (ZRSubgroup (p := p) (k := k) α a b p').relIndex (ZSubgroup α a b) =
        Nat.card (ZSubgroup (p := p) (k := k) α a b) := by
      have hsub := Subgroup.card_mul_index
        ((ZRSubgroup (p := p) (k := k) α a b p').subgroupOf (ZSubgroup α a b))
      rwa [Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (ZRSubgroup_le_ZSubgroup α a b p')).toEquiv] at hsub
    have hcardZ : Nat.card (ZSubgroup (p := p) (k := k) α a b) = Nat.card Fˣ := by
      let eZ : Fˣ ≃ (ZSubgroup (p := p) (k := k) α a b) :=
        Equiv.ofBijective (fun r ↦ ⟨gammaHom α a b r, r, rfl⟩)
          ⟨fun x y h ↦ gammaHom_injective α a b (congrArg Subtype.val h),
           fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩
      exact (Nat.card_congr eZ).symm
    have hcardZR :
        Nat.card (ZRSubgroup (p := p) (k := k) α a b p') = Nat.card (sylowUnits F p') := by
      let eZR : (sylowUnits F p') ≃ (ZRSubgroup (p := p) (k := k) α a b p') :=
        Equiv.ofBijective (fun r ↦ ⟨gammaHom α a b r.1, r.1, r.2, rfl⟩)
          ⟨fun x y h ↦ Subtype.ext (gammaHom_injective α a b (congrArg Subtype.val h)),
           fun ⟨_, r, hr, hreq⟩ ↦ ⟨⟨r, hr⟩, Subtype.ext hreq⟩⟩
      exact (Nat.card_congr eZR).symm
    rw [hcardZR, hcardZ, ← Subgroup.card_mul_index (sylowUnits F p')] at hmul1
    have hrel : (ZRSubgroup (p := p) (k := k) α a b p').relIndex (ZSubgroup α a b) =
        (sylowUnits F p').index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul1
    rw [hrel]
    exact Sylow.not_dvd_index (Classical.arbitrary (Sylow p' Fˣ))
  have hZR_not_dvd_C :
      ¬ p' ∣ (ZRSubgroup (p := p) (k := k) α a b p').relIndex (centralizerZR α a b p') := by
    rw [← Subgroup.relIndex_mul_relIndex _ _ _
      (ZRSubgroup_le_ZSubgroup α a b p') (ZSubgroup_le_centralizerZR α a b p')]
    exact (Fact.out : Nat.Prime p').not_dvd_mul hZR_not_dvd_Z hC
  have hZR_not_dvd_T :
      ¬ p' ∣ (ZRSubgroup (p := p) (k := k) α a b p').relIndex (T : Subgroup _) := by
    have hprod := Subgroup.relIndex_mul_relIndex _ _ _ hZR_le_T hT_le_C
    intro hdvd
    exact hZR_not_dvd_C (hprod ▸ dvd_mul_of_dvd_left hdvd _)
  have hrel_one : (ZRSubgroup (p := p) (k := k) α a b p').relIndex (T : Subgroup _) = 1 := by
    obtain ⟨h, hh⟩ := T.isPGroup.exists_card_eq
    have hdvd_pow : (ZRSubgroup (p := p) (k := k) α a b p').relIndex (T : Subgroup _) ∣ p' ^ h := by
      rw [← hh]
      exact Subgroup.relIndex_dvd_card _ _
    rcases (Nat.dvd_prime_pow (Fact.out : Nat.Prime p')).mp hdvd_pow with ⟨a, _, ha⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simpa using ha
    · exfalso
      apply hZR_not_dvd_T
      rw [ha]
      exact dvd_pow_self p' ha_pos.ne'
  refine ⟨T, le_antisymm ?_ hZR_le_T⟩
  have hsub_top : (ZRSubgroup (p := p) (k := k) α a b p').subgroupOf (T : Subgroup _) = ⊤ :=
    Subgroup.index_eq_one.mp hrel_one
  intro t ht
  have hmem : (⟨t, ht⟩ : (T : Subgroup _)) ∈
      (ZRSubgroup (p := p) (k := k) α a b p').subgroupOf (T : Subgroup _) := by
    rw [hsub_top]; trivial
  exact hmem

end SylowSubgroups

/-! ### 4. Monomial Subfunction Isotopism Reduction (`Theorem thm:equivalence`) -/

section EquivalenceTheorem

/-- Predicate expressing that every nonzero subfunction of `L : (F × F) →ₗ[ZMod p] (F × F)` is a
monomial `x ↦ c * x ^ (p ^ t.val)` of the same Frobenius degree `t : Fin m`. -/
def HasSameDegreeMonomialSubfns {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [CharP F p] [Algebra (ZMod p) F] (L : (F × F) →ₗ[ZMod p] (F × F)) : Prop :=
  ∃ (c₁ c₂ c₃ c₄ : F) (t : Fin m),
    L = blockLinearMap (monomialLinearMap p F c₁ t.val) (monomialLinearMap p F c₂ t.val)
      (monomialLinearMap p F c₃ t.val) (monomialLinearMap p F c₄ t.val)

/-- `Theorem thm:equivalence`: if `P₁ = T(q₁, α, a, b)` and `P₂ = T(q₂, α', a', b')` are
Albert isotopic over `ZMod p` and Condition `(C)` holds for `P₁`, then there exists an
Albert isotopism `γ` from `P₁` to `P₂` whose `left` and `right` maps (transported to `F × F`)
have all nonzero subfunctions monomials of the same degree. -/
theorem exists_monomial_isotopism {p m k₁ k₂ p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    {α a b α' a' b' : F} (hcard : Fintype.card F = p ^ m) (hm2 : 2 ≤ m)
    (hzsig : Nat.IsZsigmondyPrime p m p')
    (hC : ¬ p' ∣ (ZSubgroup (p := p) (k := k₁) α a b).relIndex (centralizerZR α a b p'))
    (hiso : NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k₁ α a b)
      (TaniguchiMul F p k₂ α' a' b')) :
    ∃ γ : NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k₁ α a b)
      (TaniguchiMul F p k₂ α' a' b'),
      HasSameDegreeMonomialSubfns (p := p) (m := m) F
        ((TaniguchiMul.toProdLinearEquiv (ZMod p)).toLinearMap.comp
          (γ.left.toLinearMap.comp (TaniguchiMul.toProdLinearEquiv (ZMod p)).symm.toLinearMap)) ∧
      HasSameDegreeMonomialSubfns (p := p) (m := m) F
        ((TaniguchiMul.toProdLinearEquiv (ZMod p)).toLinearMap.comp
          (γ.right.toLinearMap.comp
            (TaniguchiMul.toProdLinearEquiv (ZMod p)).symm.toLinearMap)) := by
  have : Finite (TaniguchiMul F p k₁ α a b ≃ₗ[ZMod p] TaniguchiMul F p k₁ α a b) :=
    Finite.of_injective
      (fun g : TaniguchiMul F p k₁ α a b ≃ₗ[ZMod p] TaniguchiMul F p k₁ α a b ↦
        (g : TaniguchiMul F p k₁ α a b → TaniguchiMul F p k₁ α a b))
      DFunLike.coe_injective
  have : Finite (Autotopism (ZMod p) (TaniguchiMul F p k₁ α a b)) :=
    Finite.of_injective Autotopism.toGLProd Autotopism.toGLProd_injective
  obtain ⟨δ⟩ := hiso
  obtain ⟨T₁, hT₁⟩ := isSylow_ZRSubgroup (k := k₁) hcard hm2 hzsig hC
  have hZR₂_pg : IsPGroup p' (ZRSubgroup (p := p) (k := k₂) α' a' b' p') :=
    ((Classical.arbitrary (Sylow p' Fˣ)).isPGroup).map (gammaHom α' a' b')
  let Q₂_sub : Subgroup (Autotopism (ZMod p) (TaniguchiMul F p k₁ α a b)) :=
    (ZRSubgroup (p := p) (k := k₂) α' a' b' p').map (conjAutotopism δ).toMonoidHom
  have hQ₂_pg : IsPGroup p' Q₂_sub := hZR₂_pg.map (conjAutotopism δ).toMonoidHom
  obtain ⟨T₂, hQ₂_le_T₂⟩ := hQ₂_pg.exists_le_sylow
  have hQ₂_card : Nat.card Q₂_sub = Nat.card T₁ := by
    rw [hT₁, Subgroup.card_map_of_injective (conjAutotopism δ).injective,
      ZRSubgroup_def, ZRSubgroup_def,
      Subgroup.card_map_of_injective (gammaHom_injective α' a' b'),
      Subgroup.card_map_of_injective (gammaHom_injective α a b)]
  have hQ₂_eq_T₂ : (T₂ : Subgroup _) = Q₂_sub := by
    refine le_antisymm ?_ hQ₂_le_T₂
    have hidx : (Q₂_sub.subgroupOf (T₂ : Subgroup _)).index = 1 := by
      have hmul := Subgroup.card_mul_index (Q₂_sub.subgroupOf (T₂ : Subgroup _))
      have hsub_card : Nat.card (Q₂_sub.subgroupOf (T₂ : Subgroup _)) = Nat.card Q₂_sub :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ₂_le_T₂).toEquiv
      have hT_card : Nat.card T₂ = Nat.card T₁ := by
        obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
          (by rw [Sylow.orbit_eq_top T₁]; trivial :
            T₂ ∈ MulAction.orbit (Autotopism (ZMod p) (TaniguchiMul F p k₁ α a b)) T₁)
        rw [← hu, Sylow.coe_subgroup_smul]
        exact Subgroup.card_map_of_injective (MulAut.conj u).injective
      rw [hsub_card, hQ₂_card, ← hT_card] at hmul
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_one _).symm)
    have htop := Subgroup.index_eq_one.mp hidx
    intro x hx
    have hmem : (⟨x, hx⟩ : (T₂ : Subgroup _)) ∈ Q₂_sub.subgroupOf (T₂ : Subgroup _) := by
      rw [htop]; trivial
    exact hmem
  obtain ⟨lam, hlam⟩ := MulAction.mem_orbit_iff.mp
    (by rw [Sylow.orbit_eq_top T₁]; trivial :
      T₂ ∈ MulAction.orbit (Autotopism (ZMod p) (TaniguchiMul F p k₁ α a b)) T₁)
  let γ : NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k₁ α a b)
      (TaniguchiMul F p k₂ α' a' b') :=
    NonAssocRing.Isotopy.trans (lam : NonAssocRing.Isotopy _ _ _) δ
  let e := TaniguchiMul.toProdLinearEquiv (F := F) (p := p) (k := k₁) (α := α) (a := a) (b := b)
    (ZMod p)
  let e' := TaniguchiMul.toProdLinearEquiv (F := F) (p := p) (k := k₂) (α := α') (a := a')
    (b := b') (ZMod p)
  have hconj_ZR : ∀ r ∈ sylowUnits F p',
      ∃ s ∈ sylowUnits F p',
        (γ.trans (gammaAutotopism (k := k₂) α' a' b' r : NonAssocRing.Isotopy _ _ _)).trans
            γ.symm =
          (gammaAutotopism (k := k₁) α a b s : NonAssocRing.Isotopy _ _ _) := by
    intro r hr
    have hmem_Q₂ : conjAutotopism δ (gammaAutotopism α' a' b' r) ∈ Q₂_sub :=
      ⟨gammaAutotopism α' a' b' r, ⟨r, hr, rfl⟩, rfl⟩
    have hmem_T₂ : conjAutotopism δ (gammaAutotopism α' a' b' r) ∈ (T₂ : Subgroup _) := by
      rw [hQ₂_eq_T₂]; exact hmem_Q₂
    have hmem_smul : conjAutotopism δ (gammaAutotopism α' a' b' r) ∈
        (((lam • T₁ : Sylow p' _).toSubgroup : Subgroup _) : Set _) := by
      rw [hlam]; exact hmem_T₂
    rw [Sylow.coe_subgroup_smul] at hmem_smul
    rcases hmem_smul with ⟨z, hz, hz_eq⟩
    rw [hT₁] at hz
    rcases hz with ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    have h1 : lam * gammaAutotopism α a b s * lam⁻¹ =
        conjAutotopism δ (gammaAutotopism α' a' b' r) := by
      simpa [MulAut.conj_apply] using hz_eq
    have h2 : gammaAutotopism α a b s =
        lam⁻¹ * conjAutotopism δ (gammaAutotopism α' a' b' r) * lam := by
      rw [← h1]; group
    rw [h2]
    exact NonAssocRing.Isotopy.ext
      (LinearEquiv.ext fun w ↦ by simp [γ])
      (LinearEquiv.ext fun w ↦ by simp [γ])
      (LinearEquiv.ext fun w ↦ by simp [γ])
  have hmem_Q₂ : ∀ s ∈ sylowUnits F p', lam * gammaAutotopism α a b s * lam⁻¹ ∈ Q₂_sub := by
    intro s hs
    have hsub : ((lam • T₁ : Sylow p' _).toSubgroup : Subgroup _) = Q₂_sub := by
      rw [hlam, hQ₂_eq_T₂]
    have hmem_smul : lam * gammaAutotopism α a b s * lam⁻¹ ∈
        (((lam • T₁ : Sylow p' _).toSubgroup : Subgroup _) : Set _) := by
      rw [Sylow.coe_subgroup_smul]
      refine ⟨gammaAutotopism α a b s, ?_, by simp [MulAut.conj_apply]⟩
      rw [hT₁]; exact ⟨s, hs, rfl⟩
    rw [hsub] at hmem_smul
    exact hmem_smul
  refine ⟨γ, ?_, ?_⟩
  · let L_gl : (F × F) ≃ₗ[ZMod p] (F × F) := e.symm.trans (γ.left.trans e')
    have hL_norm : L_gl ∈ Subgroup.normalizer (SRSubgroup p F p') := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · rintro ⟨s, hs, rfl⟩
        rcases hmem_Q₂ s hs with ⟨_, ⟨r, hr, rfl⟩, hr_eq⟩
        refine ⟨r, hr, ?_⟩
        have h1 : lam * gammaAutotopism α a b s * lam⁻¹ =
            conjAutotopism δ (gammaAutotopism α' a' b' r) := by
          simpa [MulAut.conj_apply] using hr_eq.symm
        ext1 ⟨x, y⟩
        symm
        calc
          (L_gl * diagSameHom p F s * L_gl⁻¹) (x, y)
            = e' (δ.left ((lam * gammaAutotopism α a b s * lam⁻¹).left
                (δ.left.symm (e'.symm (x, y))))) := by
              simp only [mul_apply_eq_comp, L_gl, e, e', γ,
                autotopism_mul_left, autotopism_inv_left]
              rfl
          _ = e' (δ.left ((conjAutotopism δ (gammaAutotopism α' a' b' r)).left
                (δ.left.symm (e'.symm (x, y))))) := by
              rw [h1]
          _ = diagSameHom p F r (x, y) := by
              simp [e']
      · rintro ⟨r, hr, hr_eq⟩
        obtain ⟨s, hs, hs_eq⟩ := hconj_ZR r hr
        refine ⟨s, hs, ?_⟩
        have hh : h = L_gl⁻¹ * diagSameHom p F r * L_gl := by
          rw [hr_eq]; group
        ext1 ⟨x, y⟩
        symm
        calc
          h (x, y)
            = (L_gl⁻¹ * diagSameHom p F r * L_gl) (x, y) := by rw [hh]
          _ = e (((γ.trans (gammaAutotopism α' a' b' r)).trans γ.symm).left
                (e.symm (x, y))) := by
              simp only [mul_apply_eq_comp, L_gl, e, e']
              rfl
          _ = e ((gammaAutotopism α a b s).left (e.symm (x, y))) := by rw [hs_eq]
          _ = diagSameHom p F s (x, y) := by simp [e]
    obtain ⟨c₁, c₂, c₃, c₄, t, ht⟩ :=
      (mem_normalizer_SRSubgroup_iff hcard (by omega) hzsig L_gl).mp hL_norm
    exact ⟨c₁, c₂, c₃, c₄, t, ht⟩
  · let M_gl : (F × F) ≃ₗ[ZMod p] (F × F) := e.symm.trans (γ.right.trans e')
    have hM_norm : M_gl ∈ Subgroup.normalizer (SRSubgroup p F p') := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · rintro ⟨s, hs, rfl⟩
        rcases hmem_Q₂ s hs with ⟨_, ⟨r, hr, rfl⟩, hr_eq⟩
        refine ⟨r, hr, ?_⟩
        have h1 : lam * gammaAutotopism α a b s * lam⁻¹ =
            conjAutotopism δ (gammaAutotopism α' a' b' r) := by
          simpa [MulAut.conj_apply] using hr_eq.symm
        ext1 ⟨x, y⟩
        symm
        calc
          (M_gl * diagSameHom p F s * M_gl⁻¹) (x, y)
            = e' (δ.right ((lam * gammaAutotopism α a b s * lam⁻¹).right
                (δ.right.symm (e'.symm (x, y))))) := by
              simp only [mul_apply_eq_comp, M_gl, e, e', γ,
                autotopism_mul_right, autotopism_inv_right]
              rfl
          _ = e' (δ.right ((conjAutotopism δ (gammaAutotopism α' a' b' r)).right
                (δ.right.symm (e'.symm (x, y))))) := by
              rw [h1]
          _ = diagSameHom p F r (x, y) := by
              simp [e']
      · rintro ⟨r, hr, hr_eq⟩
        obtain ⟨s, hs, hs_eq⟩ := hconj_ZR r hr
        refine ⟨s, hs, ?_⟩
        have hh : h = M_gl⁻¹ * diagSameHom p F r * M_gl := by
          rw [hr_eq]; group
        ext1 ⟨x, y⟩
        symm
        calc
          h (x, y)
            = (M_gl⁻¹ * diagSameHom p F r * M_gl) (x, y) := by rw [hh]
          _ = e (((γ.trans (gammaAutotopism α' a' b' r)).trans γ.symm).right
                (e.symm (x, y))) := by
              simp only [mul_apply_eq_comp, M_gl, e, e']
              rfl
          _ = e ((gammaAutotopism α a b s).right (e.symm (x, y))) := by rw [hs_eq]
          _ = diagSameHom p F s (x, y) := by simp [e]
    obtain ⟨c₁, c₂, c₃, c₄, t, ht⟩ :=
      (mem_normalizer_SRSubgroup_iff hcard (by omega) hzsig M_gl).mp hM_norm
    exact ⟨c₁, c₂, c₃, c₄, t, ht⟩

end EquivalenceTheorem

end Papers.arxiv_2207_13497
