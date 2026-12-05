module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugba Pakel, Tugce Pekacar Calci, Sait
   Halicioglu, Abdullah Harmanci, Burcu Ungor, "The Natural partial order on modules",
   arXiv:2210.00456, https://arxiv.org/abs/2210.00456. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2210_00456.Defs

/-!
# Semigroup, Ring, Annihilator, and Regularity Foundations

Foundational theorems for *The Natural partial order on modules* (`arXiv:2210.00456`),
covering:
- Hartwig's plus and minus orders on semigroups and their partial-order structure on regular
  semigroups;
- Mitsch's natural partial order on semigroups and rings and Drazin's formulation;
- Zelmanowitz regularity on $R_R$ and $_R R$ vs. von Neumann regularity;
- Bridges between `leftAnnihilator`/`rightAnnihilator` and `PaperLib`'s
  `Ring.elemLeftAnnihilator`/`Ring.elemRightAnnihilator` and
  `Ring.leftAnnihilatorSubmodule`/`Ring.rightAnnihilatorSubmodule`;
- Three-way Mitsch equivalences, duo-ring and $1$-epi-retractability characterizations, and the
  trivial-idempotent classification of `MitJonRing`.
-/

public section

namespace Papers.arxiv_2210_00456

section SemigroupOrders

variable {𝒮 : Type*} [Semigroup 𝒮]

/-- Hartwig's plus order and minus order coincide on every semigroup $\mathcal{S}$. -/
theorem semigroupPlusLE_iff_semigroupMinusLE {a b : 𝒮} :
    semigroupPlusLE a b ↔ semigroupMinusLE a b := by
  rw [semigroupPlusLE_iff, semigroupMinusLE_iff]
  constructor
  · rintro ⟨p, hp, hpa, hap⟩
    exact ⟨p, hp.isInnerInverse_left, hpa, hap⟩
  · rintro ⟨y, hy, hya, hay⟩
    refine ⟨y * a * y, hy.isSemigroupInverse_mul_self, ?_, ?_⟩
    · calc
        y * a * y * a = y * (a * y * a) := by simp only [mul_assoc]
        _ = y * a := by rw [hy.eq]
        _ = y * (a * y * a) := by rw [hy.eq]
        _ = y * a * (y * a) := by simp only [mul_assoc]
        _ = y * a * (y * b) := by rw [hya]
        _ = y * a * y * b := (mul_assoc _ _ _).symm
    · calc
        a * (y * a * y) = a * y * a * y := by simp only [mul_assoc]
        _ = a * y := by rw [hy.eq]
        _ = a * y * a * y := by rw [hy.eq]
        _ = (a * y) * (a * y) := by simp only [mul_assoc]
        _ = (b * y) * (a * y) := by rw [hay]
        _ = b * (y * a * y) := by simp only [mul_assoc]

/-- Antisymmetry of Hartwig's minus order on any semigroup $\mathcal{S}$. -/
theorem semigroupMinusLE_antisymm {a b : 𝒮}
    (hab : semigroupMinusLE a b) (hba : semigroupMinusLE b a) : a = b := by
  rw [semigroupMinusLE_iff] at hab hba
  obtain ⟨y, hy, hya, _⟩ := hab
  obtain ⟨z, hz, _, hbz⟩ := hba
  calc
    a = a * y * a := hy.eq.symm
    _ = a * (y * a) := mul_assoc _ _ _
    _ = a * (y * b) := by rw [hya]
    _ = a * y * b := (mul_assoc _ _ _).symm
    _ = a * y * (b * z * b) := congrArg (a * y * ·) hz.eq.symm
    _ = a * (y * b) * z * b := by simp only [mul_assoc]
    _ = a * (y * a) * z * b := by rw [hya]
    _ = (a * y * a) * z * b := by simp only [mul_assoc]
    _ = a * z * b := by rw [hy.eq]
    _ = (b * z) * b := by rw [hbz]
    _ = b * z * b := rfl
    _ = b := hz.eq

/-- Transitivity of Hartwig's minus order on any semigroup $\mathcal{S}$. -/
theorem semigroupMinusLE_trans {a b c : 𝒮}
    (hab : semigroupMinusLE a b) (hbc : semigroupMinusLE b c) : semigroupMinusLE a c := by
  rw [semigroupMinusLE_iff] at hab hbc ⊢
  obtain ⟨y, hy, hya, hay⟩ := hab
  obtain ⟨z, hz, hzc, hcz⟩ := hbc
  have hazb : a * z * b = a := by
    calc
      a * z * b = (a * y * a) * z * b := by rw [hy.eq]
      _ = a * (y * a) * z * b := by simp only [mul_assoc]
      _ = a * (y * b) * z * b := by rw [hya]
      _ = a * y * (b * z * b) := by simp only [mul_assoc]
      _ = a * y * b := by rw [hz.eq]
      _ = a * (y * b) := mul_assoc _ _ _
      _ = a * (y * a) := by rw [hya]
      _ = a * y * a := (mul_assoc _ _ _).symm
      _ = a := hy.eq
  have hbza : b * z * a = a := by
    calc
      b * z * a = b * z * (a * y * a) := by rw [hy.eq]
      _ = b * z * (a * y) * a := by simp only [mul_assoc]
      _ = b * z * (b * y) * a := by rw [hay]
      _ = (b * z * b) * y * a := by simp only [mul_assoc]
      _ = b * y * a := by rw [hz.eq]
      _ = (a * y) * a := by rw [hay]
      _ = a := hy.eq
  have haza : a * z * a = a := by
    calc
      a * z * a = a * z * (b * y * a) := by rw [← hay, hy.eq]
      _ = (a * z * b) * y * a := by simp only [mul_assoc]
      _ = a * y * a := by rw [hazb]
      _ = a := hy.eq
  have hinner : IsInnerInverse a (z * a * z) := by
    rw [isInnerInverse_iff]
    calc
      a * (z * a * z) * a = (a * z * a) * z * a := by simp only [mul_assoc]
      _ = a := by rw [haza, haza]
  refine ⟨z * a * z, hinner, ?_, ?_⟩
  · calc
      (z * a * z) * a = z * (a * z * a) := by simp only [mul_assoc]
      _ = z * a := by rw [haza]
      _ = z * (a * z * b) := by rw [hazb]
      _ = z * a * (z * b) := by simp only [mul_assoc]
      _ = z * a * (z * c) := by rw [hzc]
      _ = (z * a * z) * c := by simp only [mul_assoc]
  · calc
      a * (z * a * z) = (a * z * a) * z := by simp only [mul_assoc]
      _ = a * z := by rw [haza]
      _ = (b * z * a) * z := by rw [hbza]
      _ = (b * z) * a * z := by simp only [mul_assoc]
      _ = (c * z) * a * z := by rw [hcz]
      _ = c * (z * a * z) := by simp only [mul_assoc]

end SemigroupOrders

/-- On any regular semigroup $\mathcal{S}$, Hartwig's minus order is a partial order. -/
theorem semigroupMinusLE_isPartialOrder (𝒮 : Type*) [Semigroup 𝒮]
    (hreg : Semigroup.IsRegular 𝒮) : IsPartialOrder 𝒮 semigroupMinusLE where
  refl a := by
    obtain ⟨y, hy⟩ := hreg a
    exact semigroupMinusLE_iff.mpr ⟨y, hy, rfl, rfl⟩
  trans _ _ _ := semigroupMinusLE_trans
  antisymm _ _ := semigroupMinusLE_antisymm

/-- On any regular semigroup $\mathcal{S}$, Hartwig's plus order is a partial order. -/
theorem semigroupPlusLE_isPartialOrder (𝒮 : Type*) [Semigroup 𝒮]
    (hreg : Semigroup.IsRegular 𝒮) : IsPartialOrder 𝒮 semigroupPlusLE where
  refl a := semigroupPlusLE_iff_semigroupMinusLE.mpr
    ((semigroupMinusLE_isPartialOrder 𝒮 hreg).refl a)
  trans _ _ _ hab hbc := semigroupPlusLE_iff_semigroupMinusLE.mpr
    (semigroupMinusLE_trans (semigroupPlusLE_iff_semigroupMinusLE.mp hab)
      (semigroupPlusLE_iff_semigroupMinusLE.mp hbc))
  antisymm _ _ hab hba := semigroupMinusLE_antisymm
    (semigroupPlusLE_iff_semigroupMinusLE.mp hab)
    (semigroupPlusLE_iff_semigroupMinusLE.mp hba)

section SemigroupMitschOrders

variable {𝒮 : Type*} [Semigroup 𝒮]

/-- Equivalent symmetric formulation of Mitsch's semigroup order: $x a = a$ together with
$a = x b = b y$ holds if and only if $x a = a$ and $a y = a$ both hold. -/
theorem semigroupMitschLE_iff_mul_right {a b : 𝒮} :
    semigroupMitschLE a b ↔
      ∃ x y : WithOne 𝒮,
        (a : WithOne 𝒮) = x * b ∧ (a : WithOne 𝒮) = b * y ∧ x * a = a ∧ a * y = a := by
  rw [semigroupMitschLE_iff]
  constructor
  · rintro ⟨x, y, hxb, hby, hxa⟩
    refine ⟨x, y, hxb, hby, hxa, ?_⟩
    calc
      (a : WithOne 𝒮) * y = (x * (b : WithOne 𝒮)) * y := by rw [← hxb]
      _ = x * ((b : WithOne 𝒮) * y) := mul_assoc _ _ _
      _ = x * (a : WithOne 𝒮) := by rw [← hby]
      _ = a := hxa
  · rintro ⟨x, y, hxb, hby, hxa, _⟩
    exact ⟨x, y, hxb, hby, hxa⟩

/-- When $\mathcal{S}$ is already a monoid ($\mathcal{S}^1 = \mathcal{S}$), `semigroupMitschLE`
agrees with the unital existential formulation over $\mathcal{S}$. -/
theorem semigroupMitschLE_iff_of_monoid {ℳ : Type*} [Monoid ℳ] {a b : ℳ} :
    semigroupMitschLE a b ↔ ∃ x y : ℳ, a = x * b ∧ a = b * y ∧ x * a = a := by
  rw [semigroupMitschLE_iff]
  constructor
  · rintro ⟨x, y, hxb, hby, hxa⟩
    induction x using WithOne.cases_on with
    | one =>
      induction y using WithOne.cases_on with
      | one =>
        exact ⟨1, 1, by simpa using WithOne.coe_inj.mp hxb,
          by simpa using WithOne.coe_inj.mp hby, one_mul a⟩
      | coe y₀ =>
        exact ⟨1, y₀, by simpa using WithOne.coe_inj.mp hxb,
          by simpa [← WithOne.coe_mul] using WithOne.coe_inj.mp hby, one_mul a⟩
    | coe x₀ =>
      induction y using WithOne.cases_on with
      | one =>
        exact ⟨x₀, 1, by simpa [← WithOne.coe_mul] using WithOne.coe_inj.mp hxb,
          by simpa using WithOne.coe_inj.mp hby,
          by simpa [← WithOne.coe_mul] using WithOne.coe_inj.mp hxa⟩
      | coe y₀ =>
        exact ⟨x₀, y₀, by simpa [← WithOne.coe_mul] using WithOne.coe_inj.mp hxb,
          by simpa [← WithOne.coe_mul] using WithOne.coe_inj.mp hby,
          by simpa [← WithOne.coe_mul] using WithOne.coe_inj.mp hxa⟩
  · rintro ⟨x, y, hxb, hby, hxa⟩
    exact ⟨x, y, by simpa [← WithOne.coe_mul] using congrArg WithOne.coe hxb,
      by simpa [← WithOne.coe_mul] using congrArg WithOne.coe hby,
      by simpa [← WithOne.coe_mul] using congrArg WithOne.coe hxa⟩

/-- Symmetric right-absorption formulation of Mitsch's order on a monoid $\mathcal{M}$. -/
theorem semigroupMitschLE_iff_mul_right_of_monoid {ℳ : Type*} [Monoid ℳ] {a b : ℳ} :
    semigroupMitschLE a b ↔ ∃ x y : ℳ, a = x * b ∧ a = b * y ∧ x * a = a ∧ a * y = a := by
  rw [semigroupMitschLE_iff_of_monoid]
  constructor
  · rintro ⟨x, y, hxb, hby, hxa⟩
    refine ⟨x, y, hxb, hby, hxa, ?_⟩
    calc
      a * y = (x * b) * y := by rw [← hxb]
      _ = x * (b * y) := mul_assoc _ _ _
      _ = x * a := by rw [← hby]
      _ = a := hxa
  · rintro ⟨x, y, hxb, hby, hxa, _⟩
    exact ⟨x, y, hxb, hby, hxa⟩

/-- Reflexivity of Mitsch's natural partial order on a semigroup $\mathcal{S}$. -/
@[refl]
theorem semigroupMitschLE_refl (a : 𝒮) : semigroupMitschLE a a := by
  rw [semigroupMitschLE_iff]
  exact ⟨1, 1, (one_mul _).symm, (mul_one _).symm, one_mul _⟩

/-- Antisymmetry of Mitsch's natural partial order on a semigroup $\mathcal{S}$. -/
theorem semigroupMitschLE_antisymm {a b : 𝒮}
    (hab : semigroupMitschLE a b) (hba : semigroupMitschLE b a) : a = b := by
  rw [semigroupMitschLE_iff] at hab hba
  obtain ⟨_, y₁, _, hby₁, _⟩ := hab
  obtain ⟨x₂, _, hx₂a, _, hx₂b⟩ := hba
  apply WithOne.coe_inj.mp
  calc
    (a : WithOne 𝒮) = (b : WithOne 𝒮) * y₁ := hby₁
    _ = (x₂ * (b : WithOne 𝒮)) * y₁ := congrArg (· * y₁) hx₂b.symm
    _ = x₂ * ((b : WithOne 𝒮) * y₁) := mul_assoc _ _ _
    _ = x₂ * (a : WithOne 𝒮) := by rw [← hby₁]
    _ = (b : WithOne 𝒮) := hx₂a.symm

/-- Transitivity of Mitsch's natural partial order on a semigroup $\mathcal{S}$. -/
theorem semigroupMitschLE_trans {a b c : 𝒮}
    (hab : semigroupMitschLE a b) (hbc : semigroupMitschLE b c) : semigroupMitschLE a c := by
  rw [semigroupMitschLE_iff] at hab hbc ⊢
  obtain ⟨x₁, y₁, hx₁b, hby₁, hx₁a⟩ := hab
  obtain ⟨x₂, y₂, hx₂c, hcy₂, hx₂b⟩ := hbc
  refine ⟨x₁ * x₂, y₂ * y₁, ?_, ?_, ?_⟩
  · calc
      (a : WithOne 𝒮) = x₁ * (b : WithOne 𝒮) := hx₁b
      _ = x₁ * (x₂ * (c : WithOne 𝒮)) := by rw [← hx₂c]
      _ = (x₁ * x₂) * (c : WithOne 𝒮) := (mul_assoc _ _ _).symm
  · calc
      (a : WithOne 𝒮) = (b : WithOne 𝒮) * y₁ := hby₁
      _ = ((c : WithOne 𝒮) * y₂) * y₁ := by rw [← hcy₂]
      _ = (c : WithOne 𝒮) * (y₂ * y₁) := mul_assoc _ _ _
  · calc
      (x₁ * x₂) * (a : WithOne 𝒮) = x₁ * (x₂ * ((b : WithOne 𝒮) * y₁)) := by
        rw [mul_assoc, ← hby₁]
      _ = x₁ * ((x₂ * (b : WithOne 𝒮)) * y₁) := by rw [← mul_assoc x₂ (b : WithOne 𝒮) y₁]
      _ = x₁ * ((b : WithOne 𝒮) * y₁) := by rw [hx₂b]
      _ = x₁ * (a : WithOne 𝒮) := by rw [← hby₁]
      _ = (a : WithOne 𝒮) := hx₁a

end SemigroupMitschOrders

/-- Mitsch's order `semigroupMitschLE` is a partial order on any semigroup $\mathcal{S}$. -/
theorem semigroupMitschLE_isPartialOrder (𝒮 : Type*) [Semigroup 𝒮] :
    IsPartialOrder 𝒮 semigroupMitschLE where
  refl := semigroupMitschLE_refl
  trans _ _ _ := semigroupMitschLE_trans
  antisymm _ _ := semigroupMitschLE_antisymm

/-- Explicit `PartialOrder` structure on a semigroup $\mathcal{S}$ given by
`semigroupMitschLE`. -/
@[expose, instance_reducible]
def semigroupMitschPartialOrder (𝒮 : Type*) [Semigroup 𝒮] : PartialOrder 𝒮 where
  le := semigroupMitschLE
  le_refl := semigroupMitschLE_refl
  le_trans _ _ _ := semigroupMitschLE_trans
  le_antisymm _ _ := semigroupMitschLE_antisymm

section RingMitschAndRegularity

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Reflexivity of the Mitsch order `ringMitschLE` on a ring $R$. -/
@[refl]
theorem ringMitschLE_refl (a : R) : ringMitschLE a a := by
  rw [ringMitschLE_iff]
  exact ⟨1, 1, (one_mul _).symm, (mul_one _).symm, (one_mul _).symm⟩

/-- Antisymmetry of the Mitsch order `ringMitschLE` on a ring $R$. -/
theorem ringMitschLE_antisymm {a b : R}
    (hab : ringMitschLE a b) (hba : ringMitschLE b a) : a = b := by
  rw [ringMitschLE_iff] at hab hba
  obtain ⟨_, y₁, _, hby₁, _⟩ := hab
  obtain ⟨x₂, _, hx₂a, _, hx₂b⟩ := hba
  calc
    a = b * y₁ := hby₁
    _ = (x₂ * b) * y₁ := congrArg (· * y₁) hx₂b
    _ = x₂ * (b * y₁) := mul_assoc _ _ _
    _ = x₂ * a := by rw [← hby₁]
    _ = b := hx₂a.symm

/-- Transitivity of the Mitsch order `ringMitschLE` on a ring $R$. -/
theorem ringMitschLE_trans {a b c : R}
    (hab : ringMitschLE a b) (hbc : ringMitschLE b c) : ringMitschLE a c := by
  rw [ringMitschLE_iff] at hab hbc ⊢
  obtain ⟨x₁, y₁, hx₁b, hby₁, hx₁a⟩ := hab
  obtain ⟨x₂, y₂, hx₂c, hcy₂, hx₂b⟩ := hbc
  refine ⟨x₁ * x₂, y₂ * y₁, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← hx₂c, ← hx₁b]
  · rw [← mul_assoc, ← hcy₂, ← hby₁]
  · calc
      a = x₁ * a := hx₁a
      _ = x₁ * (b * y₁) := by rw [← hby₁]
      _ = x₁ * ((x₂ * b) * y₁) := by rw [← hx₂b]
      _ = (x₁ * x₂) * (b * y₁) := by rw [mul_assoc, mul_assoc]
      _ = (x₁ * x₂) * a := by rw [← hby₁]

/-- Symmetric right-absorption form of the Mitsch order `ringMitschLE` on a ring $R$. -/
theorem ringMitschLE_iff_mul_right {a b : R} :
    ringMitschLE a b ↔ ∃ x y : R, a = x * b ∧ a = b * y ∧ a = x * a ∧ a = a * y := by
  rw [ringMitschLE_iff]
  constructor
  · rintro ⟨x, y, hxb, hby, hxa⟩
    refine ⟨x, y, hxb, hby, hxa, ?_⟩
    calc
      a = x * a := hxa
      _ = x * (b * y) := by rw [← hby]
      _ = (x * b) * y := (mul_assoc _ _ _).symm
      _ = a * y := by rw [← hxb]
  · rintro ⟨x, y, hxb, hby, hxa, _⟩
    exact ⟨x, y, hxb, hby, hxa⟩

/-- Drazin's definition agrees with `ringMitschLE` on every unital ring $R$. -/
theorem drazinRingMitschLE_iff_ringMitschLE {a b : R} :
    drazinRingMitschLE a b ↔ ringMitschLE a b := by
  rw [drazinRingMitschLE_def, ringMitschLE_iff]
  constructor
  · rintro (rfl | ⟨p, q, hpxy, hpya, haq, hqyb⟩)
    · exact ⟨1, 1, (one_mul _).symm, (mul_one _).symm, (one_mul _).symm⟩
    · exact ⟨p, q, hpya.symm, hqyb.symm ▸ haq, (hpxy.trans hpya).symm⟩
  · rintro ⟨x, y, hxb, hby, hxa⟩
    have haq : a = a * y := by
      calc
        a = x * a := hxa
        _ = x * (b * y) := by rw [← hby]
        _ = (x * b) * y := (mul_assoc _ _ _).symm
        _ = a * y := by rw [← hxb]
    exact Or.inr ⟨x, y, hxa.symm.trans hxb, hxb.symm, haq, haq.symm.trans hby⟩

/-- The Rickart minus order implies the ring Mitsch order on any ring $R$. -/
theorem rickartMinusLE_imp_ringMitschLE {a b : R} (h : rickartMinusLE a b) : ringMitschLE a b := by
  rw [rickartMinusLE_iff] at h
  obtain ⟨p, q, _, _, hl, hr, hpa, haq⟩ := h
  have h1p_mem : (1 - p) ∈ Ring.elemLeftAnnihilator a := by
    rw [hl]
    exact Submodule.subset_span rfl
  have h1q_mem : (1 - q) ∈ Ring.elemRightAnnihilator a := by
    rw [hr]
    exact Submodule.subset_span rfl
  rw [Ring.mem_leftAnnihilator_iff] at h1p_mem
  rw [Ring.mem_rightAnnihilator_iff] at h1q_mem
  have hpa_eq : a = p * a := by
    have h0 : a - p * a = 0 := by simpa [sub_mul] using h1p_mem
    exact sub_eq_zero.mp h0
  have haq_eq : a = a * q := by
    have h0 : a - a * q = 0 := by simpa [mul_sub] using h1q_mem
    exact sub_eq_zero.mp h0
  exact ringMitschLE_iff.mpr ⟨p, q, hpa_eq.trans hpa, haq_eq.trans haq, hpa_eq⟩

/-- An element $a \in R$ is von Neumann regular in $R$ if and only if it is Zelmanowitz regular
in the right $R$-module $R_R$. -/
theorem isVonNeumannRegularElem_iff_isZelmanowitzRegular_self (a : R) :
    IsVonNeumannRegularElem a ↔ IsZelmanowitzRegular R a := by
  rw [isVonNeumannRegularElem_iff, isZelmanowitzRegular_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨LinearMap.mulLeft Rᵐᵒᵖ y, ?_⟩
    change a * (y * a) = a
    rw [← mul_assoc]
    exact hy.eq
  · rintro ⟨φ, hφ⟩
    refine ⟨φ 1, ?_⟩
    have h1 : φ a = φ 1 * a := by
      calc
        φ a = φ (MulOpposite.op a • (1 : R)) := by simp
        _ = MulOpposite.op a • φ 1 := map_smul φ (MulOpposite.op a) 1
        _ = φ 1 * a := rfl
    change a * φ a = a at hφ
    rw [h1, ← mul_assoc] at hφ
    exact hφ

/-- An element $a \in R$ is von Neumann regular in $R$ if and only if there exists a left
$R$-linear map $\varphi : R \to_R R$ with $\varphi(a) a = a$. -/
theorem isVonNeumannRegularElem_iff_isZelmanowitzRegular_left (a : R) :
    IsVonNeumannRegularElem a ↔ ∃ φ : R →ₗ[R] R, φ a * a = a := by
  rw [isVonNeumannRegularElem_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨LinearMap.mulRight R y, ?_⟩
    exact hy.eq
  · rintro ⟨φ, hφ⟩
    refine ⟨φ 1, ?_⟩
    have h1 : φ a = a * φ 1 := by
      calc
        φ a = φ (a • (1 : R)) := by simp
        _ = a • φ 1 := map_smul φ a 1
        _ = a * φ 1 := smul_eq_mul a (φ 1)
    rwa [h1] at hφ

/-- Singleton right annihilators coincide with `rightAnnihilatorSet R {m}`. -/
theorem rightAnnihilator_eq_set_singleton (m : M) :
    rightAnnihilator R m = rightAnnihilatorSet R ({m} : Set M) := by
  ext r; simp

/-- Singleton left annihilators coincide with `leftAnnihilatorSet R {m}`. -/
theorem leftAnnihilator_eq_set_singleton (m : M) :
    leftAnnihilator R m = leftAnnihilatorSet R ({m} : Set M) := by
  ext f; simp

/-- For the regular right $R$-module $R_R$, `rightAnnihilator R m` equals
`Ring.elemRightAnnihilator m`. -/
theorem rightAnnihilator_self_eq (m : R) :
    rightAnnihilator R m = Ring.elemRightAnnihilator m := by
  ext r; simp [Ring.mem_rightAnnihilator_iff]

/-- For the regular right $R$-module $R_R$, `rightAnnihilator R m` equals
`Ring.rightAnnihilatorSubmodule Rᵐᵒᵖ m`. -/
theorem rightAnnihilator_self_eq_submodule (m : R) :
    rightAnnihilator R m = Ring.rightAnnihilatorSubmodule Rᵐᵒᵖ m := by
  rw [rightAnnihilator_self_eq, Ring.rightAnnihilatorSubmodule_op_eq_elemRightAnnihilator]

/-- For the regular right $R$-module $R_R$, $f \in l_S(m)$ iff $f(1) \in \mathrm{lann}_R(m)$. -/
theorem mem_leftAnnihilator_self_iff {m : R} {f : Module.End Rᵐᵒᵖ R} :
    f ∈ leftAnnihilator R m ↔ endOpSelfRingEquiv R f ∈ Ring.elemLeftAnnihilator m := by
  rw [mem_leftAnnihilator_iff, Ring.mem_leftAnnihilator_iff, end_apply_self]

/-- For the regular right $R$-module $R_R$, $f \in l_S(m)$ iff
$f(1) \in \mathrm{leftAnnihilatorSubmodule}\ R\ m$. -/
theorem mem_leftAnnihilator_self_submodule_iff {m : R} {f : Module.End Rᵐᵒᵖ R} :
    f ∈ leftAnnihilator R m ↔
      endOpSelfRingEquiv R f ∈ Ring.leftAnnihilatorSubmodule R m := by
  rw [mem_leftAnnihilator_self_iff, Ring.leftAnnihilatorSubmodule_self_eq_elemLeftAnnihilator]

/-- Equivalence of the three defining formulations of the Mitsch order on a right $R$-module $M$:
left endomorphism stability $m_1 = f(m_1)$, right scalar stability $m_1 = m_1 \cdot a$, and
both simultaneously. -/
theorem mitschdenklik_tfae (m₁ m₂ : M) :
    [∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = f m₁,
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = MulOpposite.op a • m₁,
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = f m₁ ∧ m₁ = MulOpposite.op a • m₁].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨f, a, hm₂a, hm₂f, hm₁f⟩
    refine ⟨f, a, hm₂a, hm₂f, ?_⟩
    calc
      m₁ = f m₁ := hm₁f
      _ = f (MulOpposite.op a • m₂) := by rw [hm₂a]
      _ = MulOpposite.op a • f m₂ := map_smul f (MulOpposite.op a) m₂
      _ = MulOpposite.op a • m₁ := by rw [← hm₂f]
  tfae_have 2 → 3 := by
    rintro ⟨f, a, hm₂a, hm₂f, hm₁a⟩
    refine ⟨f, a, hm₂a, hm₂f, ?_, hm₁a⟩
    calc
      m₁ = MulOpposite.op a • m₁ := hm₁a
      _ = MulOpposite.op a • f m₂ := by rw [hm₂f]
      _ = f (MulOpposite.op a • m₂) := (map_smul f (MulOpposite.op a) m₂).symm
      _ = f m₁ := by rw [← hm₂a]
  tfae_have 3 → 1 := by
    rintro ⟨f, a, hm₂a, hm₂f, hm₁f, _⟩
    exact ⟨f, a, hm₂a, hm₂f, hm₁f⟩
  tfae_finish

/-- Characterization of `mitschLE` using right scalar absorption $m_1 = m_1 \cdot a$. -/
theorem mitschLE_iff_mul_right {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = MulOpposite.op a • m₁ := by
  rw [mitschLE_iff]
  exact (mitschdenklik_tfae m₁ m₂).out 1 2

/-- Characterization of `mitschLE` exhibiting both $m_1 = f(m_1)$ and $m_1 = m_1 \cdot a$. -/
theorem mitschLE_iff_both {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = f m₁ ∧ m₁ = MulOpposite.op a • m₁ := by
  rw [mitschLE_iff]
  exact (mitschdenklik_tfae m₁ m₂).out 1 3

/-- For the regular right $R$-module $R_R$, `mitschLE` coincides with `ringMitschLE`. -/
theorem mitschLE_self_iff_ringMitschLE {a b : R} :
    mitschLE R a b ↔ ringMitschLE a b := by
  rw [mitschLE_iff, ringMitschLE_iff]
  constructor
  · rintro ⟨f, r, hbr, hfb, hfa⟩
    refine ⟨endOpSelfRingEquiv R f, r, ?_, hbr, ?_⟩
    · rw [← end_apply_self]; exact hfb
    · rw [← end_apply_self]; exact hfa
  · rintro ⟨x, y, hxb, hby, hxa⟩
    refine ⟨(endOpSelfRingEquiv R).symm x, y, hby, ?_, ?_⟩
    · simpa [endOpSelfRingEquiv_symm_apply] using hxb
    · simpa [endOpSelfRingEquiv_symm_apply] using hxa

/-- If $m_1 = m_2 \cdot a$, then $m_1 R \subseteq m_2 R$. -/
theorem span_right_le_of_mul_right {m₁ m₂ : M} {a : R}
    (ha : m₁ = MulOpposite.op a • m₂) :
    Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ≤ Submodule.span Rᵐᵒᵖ ({m₂} : Set M) := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨MulOpposite.op a, ha.symm⟩

/-- If $m_1 = f(m_2)$, then $S m_1 \subseteq S m_2$. -/
theorem span_end_le_of_end_apply {m₁ m₂ : M} {f : Module.End Rᵐᵒᵖ M}
    (hf : m₁ = f m₂) :
    Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M) ≤
      Submodule.span (Module.End Rᵐᵒᵖ M) ({m₂} : Set M) := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨f, hf.symm⟩

/-- If $m_1 \le_M m_2$, then the cyclic right $R$-submodule satisfies $m_1 R \subseteq m_2 R$. -/
theorem span_right_le_of_mitschLE {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ≤ Submodule.span Rᵐᵒᵖ ({m₂} : Set M) := by
  rw [mitschLE_iff] at h
  obtain ⟨_, _, hm₂a, _, _⟩ := h
  exact span_right_le_of_mul_right hm₂a

/-- If $m_1 \le_M m_2$, then the cyclic left $S$-submodule satisfies $S m_1 \subseteq S m_2$
for $S = \mathrm{End}_R(M)$. -/
theorem span_end_le_of_mitschLE {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M) ≤
      Submodule.span (Module.End Rᵐᵒᵖ M) ({m₂} : Set M) := by
  rw [mitschLE_iff] at h
  obtain ⟨_, _, _, hm₂f, _⟩ := h
  exact span_end_le_of_end_apply hm₂f

/-- Zero is the minimum element of $(M, \le_M)$: $0 \le_M m$ for every $m \in M$. -/
theorem mitschLE_zero_left (m : M) : mitschLE R (0 : M) m :=
  mitschLE_iff.mpr ⟨0, 0, by simp, by simp, by simp⟩

end RingMitschAndRegularity

/-- The Mitsch order `ringMitschLE` is a partial order on any ring $R$. -/
theorem ringMitschLE_isPartialOrder (R : Type*) [Ring R] :
    IsPartialOrder R ringMitschLE where
  refl := ringMitschLE_refl
  trans _ _ _ := ringMitschLE_trans
  antisymm _ _ := ringMitschLE_antisymm

/-- Explicit `PartialOrder` structure on a ring $R$ given by `ringMitschLE`. -/
@[expose, instance_reducible]
def ringMitschPartialOrder (R : Type*) [Ring R] : PartialOrder R where
  le := ringMitschLE
  le_refl := ringMitschLE_refl
  le_trans _ _ _ := ringMitschLE_trans
  le_antisymm _ _ := ringMitschLE_antisymm

section DuoAndEpiRetractable

/-- Characterization of `IsRightDuoRing` via principal-ideal inclusion $R a \subseteq a R$. -/
theorem isRightDuoRing_iff (R : Type*) [Ring R] :
    IsRightDuoRing R ↔ ∀ a b : R, ∃ c : R, a * b = b * c := by
  rw [isRightDuoRing_def, Module.isDuo_iff]
  constructor
  · intro h a b
    have hinv := h (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (LinearMap.mulLeft Rᵐᵒᵖ a)
    have hb : b ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) := Submodule.subset_span rfl
    have hab : a * b ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) := hinv hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hab
    exact ⟨c.unop, hc.symm⟩
  · intro h K f x hx
    rw [Submodule.mem_comap]
    obtain ⟨c, hc⟩ := h (f 1) x
    have hfx : f x = MulOpposite.op c • x := by
      rw [end_apply_self, endOpSelfRingEquiv_apply, hc]
      rfl
    rw [hfx]
    exact K.smul_mem (MulOpposite.op c) hx

/-- Characterization of `IsLeftDuoRing` via principal-ideal inclusion $a R \subseteq R a$. -/
theorem isLeftDuoRing_iff (R : Type*) [Ring R] :
    IsLeftDuoRing R ↔ ∀ a b : R, ∃ c : R, b * a = c * b := by
  rw [isLeftDuoRing_def, Module.isDuo_iff]
  constructor
  · intro h a b
    have hinv := h (Submodule.span R ({b} : Set R)) (LinearMap.mulRight R a)
    have hb : b ∈ Submodule.span R ({b} : Set R) := Submodule.subset_span rfl
    have hba : b * a ∈ Submodule.span R ({b} : Set R) := hinv hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hba
    exact ⟨c, hc.symm⟩
  · intro h K f x hx
    rw [Submodule.mem_comap]
    obtain ⟨c, hc⟩ := h (f 1) x
    have hfx : f x = c • x := by
      have h1 : f x = x * f 1 := by
        calc
          f x = f (x • (1 : R)) := by simp
          _ = x • f 1 := map_smul f x 1
          _ = x * f 1 := smul_eq_mul x (f 1)
      rw [h1, hc, smul_eq_mul]
    rw [hfx]
    exact K.smul_mem c hx

/-- Equivalently, $M$ is $1$-epi-retractable iff every cyclic submodule $m R$ equals the range of
some endomorphism $f \in \mathrm{End}_R(M)$. -/
theorem isOneEpiRetractable_iff_range (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsOneEpiRetractable R M ↔
      ∀ m : M, ∃ f : Module.End Rᵐᵒᵖ M, LinearMap.range f = Submodule.span Rᵐᵒᵖ ({m} : Set M) := by
  rw [isOneEpiRetractable_iff]
  constructor
  · intro h m
    obtain ⟨f, hf⟩ := h m
    refine ⟨(Submodule.span Rᵐᵒᵖ ({m} : Set M)).subtype.comp f, ?_⟩
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hf, Submodule.map_top,
      Submodule.range_subtype]
  · intro h m
    obtain ⟨f, hf⟩ := h m
    refine ⟨LinearMap.codRestrict (Submodule.span Rᵐᵒᵖ ({m} : Set M)) f
      (fun x ↦ hf ▸ LinearMap.mem_range_self f x), fun ⟨y, hy⟩ ↦ ?_⟩
    rw [← hf, LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩

/-- The regular right module $R_R$ over any ring $R$ is $1$-epi-retractable via left
multiplication maps $x \mapsto m x$. -/
theorem isOneEpiRetractable_self (R : Type*) [Ring R] : IsOneEpiRetractable R R := by
  rw [isOneEpiRetractable_iff_range]
  intro m
  refine ⟨LinearMap.mulLeft Rᵐᵒᵖ m, ?_⟩
  ext y
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨MulOpposite.op x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.unop, rfl⟩

end DuoAndEpiRetractable

section HigginsSemigroupIdempotents

namespace MitJonSemigroup

private def deg : MitJonSemigroup → ℕ
  | a n => n
  | b n => n
  | c n => n

private theorem deg_pos (x : MitJonSemigroup) : 0 < deg x := by
  cases x <;> exact PNat.pos _

private theorem deg_mul_self (x : MitJonSemigroup) : deg (x * x) = 2 * deg x := by
  cases x <;> simp [deg, two_mul]

private theorem mul_self_inj : Function.Injective (fun x : MitJonSemigroup ↦ x * x) := by
  intro x y h
  cases x with
  | a m =>
    cases y with
    | a n =>
      have h1 : m + m = n + n := by simpa using h
      have h2 : (m : ℕ) + (m : ℕ) = (n : ℕ) + (n : ℕ) := congrArg PNat.val h1
      exact congrArg a (PNat.eq (by omega))
    | b _ => simp at h
    | c _ => simp at h
  | b m =>
    cases y with
    | a _ => simp at h
    | b n =>
      have h1 : m + m = n + n := by simpa using h
      have h2 : (m : ℕ) + (m : ℕ) = (n : ℕ) + (n : ℕ) := congrArg PNat.val h1
      exact congrArg b (PNat.eq (by omega))
    | c _ => simp at h
  | c m =>
    cases y with
    | a _ => simp at h
    | b _ => simp at h
    | c n =>
      have h1 : m + m = n + n := by simpa using h
      have h2 : (m : ℕ) + (m : ℕ) = (n : ℕ) + (n : ℕ) := congrArg PNat.val h1
      exact congrArg c (PNat.eq (by omega))

end MitJonSemigroup

/-- Relation $a c = a$ in `MitJonSemigroup`. -/
theorem mitJonA_mul_mitJonC : mitJonA * mitJonC = mitJonA := rfl

/-- Relation $c b = a$ in `MitJonSemigroup`. -/
theorem mitJonC_mul_mitJonB : mitJonC * mitJonB = mitJonA := rfl

/-- Consequence $a b = a^2$ in `MitJonSemigroup`. -/
theorem mitJonA_mul_mitJonB : mitJonA * mitJonB = mitJonA * mitJonA := rfl

/-- `MitJonSemigroup` is idempotent-free. -/
theorem mitJonSemigroup_not_isIdempotentElem (x : MitJonSemigroup) :
    ¬ IsIdempotentElem x := by
  intro hx
  have hd : MitJonSemigroup.deg (x * x) = MitJonSemigroup.deg x :=
    congrArg MitJonSemigroup.deg hx
  rw [MitJonSemigroup.deg_mul_self] at hd
  have hpos := MitJonSemigroup.deg_pos x
  omega

private def withOneDeg : WithOne MitJonSemigroup → ℕ
  | 1 => 0
  | (x : MitJonSemigroup) => MitJonSemigroup.deg x

private theorem withOneDeg_mul_self_of_ne_one {m : WithOne MitJonSemigroup} (hm : m ≠ 1) :
    withOneDeg (m * m) = 2 * withOneDeg m ∧ 0 < withOneDeg m := by
  induction m with
  | one => exact False.elim (hm rfl)
  | coe x =>
    change withOneDeg ((x * x : MitJonSemigroup) : WithOne MitJonSemigroup) =
        2 * MitJonSemigroup.deg x ∧ 0 < MitJonSemigroup.deg x
    exact ⟨MitJonSemigroup.deg_mul_self x, MitJonSemigroup.deg_pos x⟩

private theorem withOne_mul_self_injective :
    Function.Injective (fun m : WithOne MitJonSemigroup ↦ m * m) := by
  intro m₁ m₂ h
  induction m₁ with
  | one =>
    induction m₂ with
    | one => rfl
    | coe x₂ =>
      change (1 : WithOne MitJonSemigroup) = ((x₂ * x₂ : MitJonSemigroup) : WithOne _) at h
      exact False.elim (WithOne.one_ne_coe h)
  | coe x₁ =>
    induction m₂ with
    | one =>
      change ((x₁ * x₁ : MitJonSemigroup) : WithOne _) = (1 : WithOne MitJonSemigroup) at h
      exact False.elim (WithOne.coe_ne_one h)
    | coe x₂ =>
      have hcoe : (x₁ * x₁ : MitJonSemigroup) = x₂ * x₂ := WithOne.coe_inj.mp h
      exact congrArg (WithOne.coe) (MitJonSemigroup.mul_self_inj hcoe)

private theorem mitJonRing_add_self (x : MitJonRing) : x + x = 0 := by
  ext m
  rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply, Finsupp.zero_apply]
  have hr : ∀ r : ZMod 2, r + r = 0 := by decide
  exact hr (x.coeff m)

private theorem mitJonRing_add_sq (x y : MitJonRing) :
    (x + y) * (x + y) = x * x + y * y := by
  calc
    (x + y) * (x + y) = x * x + (x * y + x * y) + y * y := by
      rw [add_mul, mul_add, mul_add, mul_comm y x]; abel
    _ = x * x + y * y := by rw [mitJonRing_add_self, add_zero]

private theorem mitJonRing_coeff_sq_mul_self (x : MitJonRing)
    (m : WithOne MitJonSemigroup) : (x * x).coeff (m * m) = x.coeff m := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z ihy ihz =>
    rw [mitJonRing_add_sq, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ihy, ihz]
  | single m' r =>
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hr : r * r = r := by revert r; decide
    have hsq : m' * m' = m * m ↔ m' = m := withOne_mul_self_injective.eq_iff
    simp [hsq, hr]

private theorem mitJonRing_eq_zero_of_isIdempotent_of_coeff_one_zero {s : MitJonRing}
    (hs : IsIdempotentElem s) (h1 : s.coeff 1 = 0) : s = 0 := by
  by_contra hne
  have hsupp : s.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    simpa [MonoidAlgebra.coeff_eq_zero] using hne)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s.coeff.support withOneDeg hsupp
  have hm1 : m ≠ 1 := by
    intro heq
    rw [heq, Finsupp.mem_support_iff] at hm
    exact hm h1
  have hcoeff_sq : s.coeff (m * m) = s.coeff m := by
    calc
      s.coeff (m * m) = (s * s).coeff (m * m) := by rw [hs.eq]
      _ = s.coeff m := mitJonRing_coeff_sq_mul_self s m
  have hmm : m * m ∈ s.coeff.support := by
    rw [Finsupp.mem_support_iff, hcoeff_sq]
    exact Finsupp.mem_support_iff.mp hm
  obtain ⟨hdeg, hpos⟩ := withOneDeg_mul_self_of_ne_one hm1
  have hle := hmax (m * m) hmm
  rw [hdeg] at hle
  omega

/-- The only idempotents in $\mathbb{Z}_2[C^1]$ (`MitJonRing`) are $0$ and $1$. -/
theorem mitJonRing_isIdempotentElem_iff {e : MitJonRing} :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  constructor
  · intro he
    let c₀ : ZMod 2 := e.coeff 1
    let s : MitJonRing := e.erase 1
    have hdec : MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s = e :=
      MonoidAlgebra.single_add_erase 1 e
    have hz2_sq : ∀ r : ZMod 2, r * r = r := by decide
    have hc₀ : c₀ * c₀ = c₀ := hz2_sq c₀
    have hsingle_sq : MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ *
        MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ =
        MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ := by
      rw [MonoidAlgebra.single_mul_single, mul_one, hc₀]
    have hsq : MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s * s =
        MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s := by
      calc
        MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s * s
            = MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ *
                MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s * s := by
              rw [hsingle_sq]
        _ = (MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s) *
              (MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s) :=
            (mitJonRing_add_sq _ _).symm
        _ = e * e := by rw [hdec]
        _ = e := he.eq
        _ = MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ + s := hdec.symm
    have hs_idem : IsIdempotentElem s := add_left_cancel hsq
    have hs1 : s.coeff 1 = 0 := by simp [s]
    have hs0 : s = 0 := mitJonRing_eq_zero_of_isIdempotent_of_coeff_one_zero hs_idem hs1
    have he_single : e = MonoidAlgebra.single (1 : WithOne MitJonSemigroup) c₀ := by
      rw [← hdec, hs0, add_zero]
    have hz2_cases : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases hz2_cases c₀ with hc | hc
    · left; rw [he_single, hc, MonoidAlgebra.single_zero]
    · right; rw [he_single, hc]; rfl
  · rintro (rfl | rfl)
    · exact zero_mul 0
    · exact one_mul 1

end HigginsSemigroupIdempotents

end Papers.arxiv_2210_00456
