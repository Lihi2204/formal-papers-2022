module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ameer Jaber, "On $\phi$-$\delta$-S-primary
   ideals of commutative rings", arXiv:2207.02065, https://arxiv.org/abs/2207.02065. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Papers.arxiv_2207_02065.Properties

import Mathlib.Tactic.Ring

/-!
# $\phi$-$\delta$-$S$-Primary Ideals in Direct Products of Rings

This module formalizes Section 4 of Ameer Jaber, *On $\phi$-$\delta$-$S$-primary ideals of
Commutative rings* (`arXiv:2207.02065`).

## Main declarations

* `prodExpansion`, `prodReduction`: product expansion $\hat{\delta}(I_1 \times I_2) =
  \delta_1(I_1) \times \delta_2(I_2)$ and product reduction $\hat{\phi}(I_1 \times I_2) =
  \phi_1(I_1) \times \phi_2(I_2)$ on $R_1 \times R_2$ (Section 4 definitions).
* `prod_top_isPhiDeltaSPrimary_iff`, `top_prod_isPhiDeltaSPrimary_iff`: characterization of
  $\hat{\phi}$-$\hat{\delta}$-$(S_1 \times S_2)$-primary ideals of the form $I_1 \times R_2$
  (and $R_1 \times I_2$) when $\phi_2(R_2) \neq R_2$ (Theorem 4.1).
* `prod_top_isPhiDeltaSPrimary_and_not_delta_iff`: characterization of
  $\hat{\phi}$-$\hat{\delta}$-$(S_1 \times S_2)$-primary ideals $I_1 \times R_2$ that are not
  $\hat{\delta}$-$(S_1 \times S_2)$-primary (Theorem 4.2).
* `prod_isPhiDeltaSPrimary_tfae`: equivalence between $\hat{\phi}$-$\hat{\delta}$-$S$-primary,
  the four componentwise cases, and $\hat{\delta}$-$S$-primary for $I = I_1 \times I_2$ with
  $I_i \neq \phi_i(I_i)$ (Theorem 4.3).
* `prod_isPhiDeltaSPrimary_and_not_delta_iff`: complete classification of
  $\hat{\phi}$-$\hat{\delta}$-$S$-primary ideals $I_1 \times I_2 \neq \hat{\phi}(I_1 \times I_2)$
  that are not $\hat{\delta}$-$S$-primary (Theorem 4.4).
* `prod_weakly_isDeltaSPrimary_and_not_delta_iff`: specialization to nonzero weakly
  $\hat{\delta}$-$S$-primary ideals of $R_1 \times R_2$ that are not $\hat{\delta}$-$S$-primary
  (Corollary 4.5).
* `prod_isPhiDeltaSPrimary_tfae_witness`, `prod_weakly_isDeltaSPrimary_witness`: unconditional
  non-degenerate joint-hypothesis witnesses for Theorems 4.3–4.4 and Corollary 4.5.

## Source correspondence

* `main.tex` (lines 322–371): product operators $\hat{\delta},
  \hat{\phi}$, Theorem 4.1 (`\label{4amr-11}`), Theorem 4.2 (`\label{4amr-12}`), Theorem 4.3
  (`\label{4amr-1}`), Theorem 4.4 (`\label{4amr-2}`), and Corollary 4.5.
-/

namespace Papers.arxiv_2207_02065

@[expose] public section

section ProductOperators

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

/-- Product expansion operator `δ̂` on `R₁ × R₂` sending `I ↦ δ₁(I.map fst) × δ₂(I.map snd)`,
satisfying `δ̂(I₁.prod I₂) = (δ₁ I₁).prod (δ₂ I₂)`. -/
def prodExpansion (δ₁ : IdealExpansion R₁) (δ₂ : IdealExpansion R₂) :
    IdealExpansion (R₁ × R₂) where
  toFun I := (δ₁ (I.map (RingHom.fst R₁ R₂))).prod (δ₂ (I.map (RingHom.snd R₁ R₂)))
  le_apply I := by
    conv_lhs => rw [Ideal.ideal_prod_eq I]
    exact Ideal.prod_mono (δ₁.le_apply _) (δ₂.le_apply _)
  monotone _ _ hIJ :=
    Ideal.prod_mono (δ₁.monotone (Ideal.map_mono hIJ)) (δ₂.monotone (Ideal.map_mono hIJ))

/-- Product reduction operator `φ̂` on `R₁ × R₂` sending `I ↦ φ₁(I.map fst) × φ₂(I.map snd)`,
satisfying `φ̂(I₁.prod I₂) = (φ₁ I₁).prod (φ₂ I₂)`. -/
def prodReduction (φ₁ : IdealReduction R₁) (φ₂ : IdealReduction R₂) :
    IdealReduction (R₁ × R₂) where
  toFun I := (φ₁ (I.map (RingHom.fst R₁ R₂))).prod (φ₂ (I.map (RingHom.snd R₁ R₂)))
  apply_le I := by
    calc (φ₁ (I.map (RingHom.fst R₁ R₂))).prod (φ₂ (I.map (RingHom.snd R₁ R₂)))
        ≤ (I.map (RingHom.fst R₁ R₂)).prod (I.map (RingHom.snd R₁ R₂)) :=
          Ideal.prod_mono (φ₁.apply_le _) (φ₂.apply_le _)
      _ = I := (Ideal.ideal_prod_eq I).symm
  monotone _ _ hIJ :=
    Ideal.prod_mono (φ₁.monotone (Ideal.map_mono hIJ)) (φ₂.monotone (Ideal.map_mono hIJ))

@[simp]
theorem prodExpansion_prod (δ₁ : IdealExpansion R₁) (δ₂ : IdealExpansion R₂)
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) :
    prodExpansion δ₁ δ₂ (I₁.prod I₂) = (δ₁ I₁).prod (δ₂ I₂) := by
  simp [prodExpansion, Ideal.map_fst_prod, Ideal.map_snd_prod]

@[simp]
theorem prodReduction_prod (φ₁ : IdealReduction R₁) (φ₂ : IdealReduction R₂)
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) :
    prodReduction φ₁ φ₂ (I₁.prod I₂) = (φ₁ I₁).prod (φ₂ I₂) := by
  simp [prodReduction, Ideal.map_fst_prod, Ideal.map_snd_prod]

private lemma mk_mem_prod {a : R₁} {b : R₂} {I₁ : Ideal R₁} {I₂ : Ideal R₂} :
    (a, b) ∈ I₁.prod I₂ ↔ a ∈ I₁ ∧ b ∈ I₂ :=
  Ideal.mem_prod I₁ I₂

private lemma mem_coe_prod {x : R₁ × R₂} {I₁ : Ideal R₁} {I₂ : Ideal R₂} :
    x ∈ ((I₁.prod I₂ : Ideal (R₁ × R₂)) : Set (R₁ × R₂)) ↔ x.1 ∈ I₁ ∧ x.2 ∈ I₂ :=
  Ideal.mem_prod I₁ I₂

private lemma prod_eq_top_iff {I₁ : Ideal R₁} {I₂ : Ideal R₂} :
    I₁.prod I₂ = ⊤ ↔ I₁ = ⊤ ∧ I₂ = ⊤ := by
  constructor
  · intro htop
    have h1 : (1 : R₁ × R₂) ∈ I₁.prod I₂ := htop ▸ Submodule.mem_top
    rw [Ideal.mem_prod] at h1
    exact ⟨Ideal.eq_top_of_isUnit_mem I₁ h1.1 isUnit_one,
      Ideal.eq_top_of_isUnit_mem I₂ h1.2 isUnit_one⟩
  · rintro ⟨rfl, rfl⟩
    ext ⟨x, y⟩
    simp

end ProductOperators

/-! ### Ideals of the Form $I_1 \times R_2$ (Theorems 4.1 and 4.2) -/

section TopFactor

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

/-- Theorem 4.1 (first factor): Let `φ₂(⊤) ≠ ⊤`. Then `I₁ × ⊤` is
`(prodReduction φ₁ φ₂)`-`(prodExpansion δ₁ δ₂)`-`(S₁.prod S₂)`-primary associated to `(s₁, s₂)`
if and only if `I₁` is `δ₁`-`S₁`-primary associated to `s₁` and `I₁ × ⊤` is
`(prodExpansion δ₁ δ₂)`-`(S₁.prod S₂)`-primary associated to `(s₁, s₂)`. -/
theorem prod_top_isPhiDeltaSPrimary_iff {φ₁ : IdealReduction R₁} {φ₂ : IdealReduction R₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂} {s₁ : R₁} {s₂ : R₂} {I₁ : Ideal R₁}
    (hφ₂ : φ₂ ⊤ ≠ ⊤) :
    IsPhiDeltaSPrimary (prodReduction φ₁ φ₂) (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (s₁, s₂) (I₁.prod ⊤) ↔
      IsDeltaSPrimary δ₁ S₁ s₁ I₁ ∧
        IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod ⊤) := by
  have h1_not_φ₂ : (1 : R₂) ∉ φ₂ ⊤ := fun h1 ↦
    hφ₂ (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  constructor
  · intro h
    have hI₁ : IsDeltaSPrimary δ₁ S₁ s₁ I₁ := by
      refine ⟨h.1.1, ?_, ?_, fun {a b} hab ↦ ?_⟩
      · intro htop
        exact h.2.1 (prod_eq_top_iff.mpr ⟨htop, rfl⟩)
      · rw [Set.disjoint_left]
        intro x hxI₁ hxS₁
        exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hxI₁, Submodule.mem_top⟩)
          ⟨hxS₁, h.1.2⟩
      · have hprod : ((a, (1 : R₂)) * (b, (1 : R₂))) ∈ I₁.prod (⊤ : Ideal R₂) := by
          simp [Ideal.mem_prod, hab]
        have hnot : ((a, (1 : R₂)) * (b, (1 : R₂))) ∉
            prodReduction φ₁ φ₂ (I₁.prod ⊤) := by
          rw [prodReduction_prod, Ideal.mem_prod]
          simp [h1_not_φ₂]
        rcases h.2.2.2 hprod hnot with ha | hb
        · rw [Ideal.mem_prod] at ha
          exact Or.inl ha.1
        · rw [prodExpansion_prod, Ideal.mem_prod] at hb
          exact Or.inr hb.1
    refine ⟨hI₁, h.1, h.2.1, h.2.2.1, fun {p q} hpq ↦ ?_⟩
    rw [Ideal.mem_prod] at hpq
    rcases hI₁.2.2.2 hpq.1 with ha | hb
    · left
      simp [Ideal.mem_prod, ha]
    · right
      rw [prodExpansion_prod, Ideal.mem_prod]
      exact ⟨hb, δ₂.le_apply ⊤ Submodule.mem_top⟩
  · rintro ⟨_, hδ⟩
    exact hδ.isPhiDeltaSPrimary (prodReduction φ₁ φ₂)

/-- Theorem 4.1 (second factor): Symmetric version for `⊤ × I₂` when `φ₁(⊤) ≠ ⊤`. -/
theorem top_prod_isPhiDeltaSPrimary_iff {φ₁ : IdealReduction R₁} {φ₂ : IdealReduction R₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂} {s₁ : R₁} {s₂ : R₂} {I₂ : Ideal R₂}
    (hφ₁ : φ₁ ⊤ ≠ ⊤) :
    IsPhiDeltaSPrimary (prodReduction φ₁ φ₂) (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (s₁, s₂) ((⊤ : Ideal R₁).prod I₂) ↔
      IsDeltaSPrimary δ₂ S₂ s₂ I₂ ∧
        IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) ((⊤ : Ideal R₁).prod I₂) := by
  have h1_not_φ₁ : (1 : R₁) ∉ φ₁ ⊤ := fun h1 ↦
    hφ₁ (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  constructor
  · intro h
    have hI₂ : IsDeltaSPrimary δ₂ S₂ s₂ I₂ := by
      refine ⟨h.1.2, ?_, ?_, fun {a b} hab ↦ ?_⟩
      · intro htop
        exact h.2.1 (prod_eq_top_iff.mpr ⟨rfl, htop⟩)
      · rw [Set.disjoint_left]
        intro x hxI₂ hxS₂
        exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨Submodule.mem_top, hxI₂⟩)
          ⟨h.1.1, hxS₂⟩
      · have hprod : (((1 : R₁), a) * ((1 : R₁), b)) ∈ (⊤ : Ideal R₁).prod I₂ := by
          simp [Ideal.mem_prod, hab]
        have hnot : (((1 : R₁), a) * ((1 : R₁), b)) ∉
            prodReduction φ₁ φ₂ ((⊤ : Ideal R₁).prod I₂) := by
          rw [prodReduction_prod, Ideal.mem_prod]
          simp [h1_not_φ₁]
        rcases h.2.2.2 hprod hnot with ha | hb
        · rw [Ideal.mem_prod] at ha
          exact Or.inl ha.2
        · rw [prodExpansion_prod, Ideal.mem_prod] at hb
          exact Or.inr hb.2
    refine ⟨hI₂, h.1, h.2.1, h.2.2.1, fun {p q} hpq ↦ ?_⟩
    rw [Ideal.mem_prod] at hpq
    rcases hI₂.2.2.2 hpq.2 with ha | hb
    · left
      simp [Ideal.mem_prod, ha]
    · right
      rw [prodExpansion_prod, Ideal.mem_prod]
      exact ⟨δ₁.le_apply ⊤ Submodule.mem_top, hb⟩
  · rintro ⟨_, hδ⟩
    exact hδ.isPhiDeltaSPrimary (prodReduction φ₁ φ₂)

/-- Theorem 4.2: `I₁ × ⊤` is `(prodReduction φ₁ φ₂)`-`(prodExpansion δ₁ δ₂)`-`(S₁.prod S₂)`-primary
associated to `(s₁, s₂)` and not `(prodExpansion δ₁ δ₂)`-`(S₁.prod S₂)`-primary if and only if
`φ₂(⊤) = ⊤`, `s₂ ∈ S₂`, and `I₁` is `φ₁`-`δ₁`-`S₁`-primary associated to `s₁` and not
`δ₁`-`S₁`-primary. -/
theorem prod_top_isPhiDeltaSPrimary_and_not_delta_iff {φ₁ : IdealReduction R₁}
    {φ₂ : IdealReduction R₂} {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂} {s₁ : R₁} {s₂ : R₂} {I₁ : Ideal R₁} :
    (IsPhiDeltaSPrimary (prodReduction φ₁ φ₂) (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (s₁, s₂) (I₁.prod ⊤) ∧
      ¬ IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod ⊤)) ↔
      φ₂ ⊤ = ⊤ ∧ s₂ ∈ S₂ ∧
        IsPhiDeltaSPrimary φ₁ δ₁ S₁ s₁ I₁ ∧ ¬ IsDeltaSPrimary δ₁ S₁ s₁ I₁ := by
  constructor
  · rintro ⟨h, hnot_δ⟩
    have hφ₂ : φ₂ ⊤ = ⊤ := by
      by_contra hne
      exact hnot_δ ((prod_top_isPhiDeltaSPrimary_iff hne).mp h).2
    have hI₁ : IsPhiDeltaSPrimary φ₁ δ₁ S₁ s₁ I₁ := by
      refine ⟨h.1.1, ?_, ?_, fun {a b} hab hnot ↦ ?_⟩
      · intro htop
        exact h.2.1 (prod_eq_top_iff.mpr ⟨htop, rfl⟩)
      · rw [Set.disjoint_left]
        intro x hxI₁ hxS₁
        exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hxI₁, Submodule.mem_top⟩)
          ⟨hxS₁, h.1.2⟩
      · have hprod : ((a, (1 : R₂)) * (b, (1 : R₂))) ∈ I₁.prod (⊤ : Ideal R₂) := by
          simp [Ideal.mem_prod, hab]
        have hnot' : ((a, (1 : R₂)) * (b, (1 : R₂))) ∉
            prodReduction φ₁ φ₂ (I₁.prod ⊤) := by
          rw [prodReduction_prod, Ideal.mem_prod]
          simp [hnot]
        rcases h.2.2.2 hprod hnot' with ha | hb
        · rw [Ideal.mem_prod] at ha
          exact Or.inl ha.1
        · rw [prodExpansion_prod, Ideal.mem_prod] at hb
          exact Or.inr hb.1
    have hnot_δ₁ : ¬ IsDeltaSPrimary δ₁ S₁ s₁ I₁ := by
      intro hδ₁
      apply hnot_δ
      refine ⟨h.1, h.2.1, h.2.2.1, fun {p q} hpq ↦ ?_⟩
      rw [Ideal.mem_prod] at hpq
      rcases hδ₁.2.2.2 hpq.1 with ha | hb
      · left
        simp [Ideal.mem_prod, ha]
      · right
        rw [prodExpansion_prod, Ideal.mem_prod]
        exact ⟨hb, δ₂.le_apply ⊤ Submodule.mem_top⟩
    exact ⟨hφ₂, h.1.2, hI₁, hnot_δ₁⟩
  · rintro ⟨hφ₂, hs₂, hI₁, hnot_δ₁⟩
    refine ⟨⟨⟨hI₁.1, hs₂⟩, ?_, ?_, fun {p q} hpq hnot ↦ ?_⟩, fun hδ ↦ hnot_δ₁ ?_⟩
    · intro htop
      exact hI₁.2.1 (prod_eq_top_iff.mp htop).1
    · rw [Set.disjoint_left]
      rintro ⟨x, y⟩ hxy ⟨hxS₁, _⟩
      rw [mem_coe_prod] at hxy
      exact Set.disjoint_left.mp hI₁.2.2.1 hxy.1 hxS₁
    · rw [Ideal.mem_prod] at hpq
      rw [prodReduction_prod, Ideal.mem_prod, hφ₂] at hnot
      have hpq₁ : p.1 * q.1 ∉ φ₁ I₁ := fun hmem ↦ hnot ⟨hmem, Submodule.mem_top⟩
      rcases hI₁.2.2.2 hpq.1 hpq₁ with ha | hb
      · left
        simp [Ideal.mem_prod, ha]
      · right
        rw [prodExpansion_prod, Ideal.mem_prod]
        exact ⟨hb, δ₂.le_apply ⊤ Submodule.mem_top⟩
    · refine ⟨hI₁.1, hI₁.2.1, hI₁.2.2.1, fun {a b} hab ↦ ?_⟩
      have hprod : ((a, (1 : R₂)) * (b, (1 : R₂))) ∈ I₁.prod (⊤ : Ideal R₂) := by
        simp [Ideal.mem_prod, hab]
      rcases hδ.2.2.2 hprod with ha | hb
      · rw [Ideal.mem_prod] at ha
        exact Or.inl ha.1
      · rw [prodExpansion_prod, Ideal.mem_prod] at hb
        exact Or.inr hb.1

end TopFactor

/-! ### General Product Ideals $I_1 \times I_2$ (Theorems 4.3–4.4, Corollary 4.5) -/

section GeneralProduct

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

/-- Theorem 4.3: Under the standing assumptions `Iᵢ ≠ φᵢ(Iᵢ) → Disjoint (φᵢ Iᵢ) Sᵢ` and
`¬ Disjoint (δᵢ Iᵢ) Sᵢ → (Iᵢ : Set Rᵢ) ∩ Sᵢ = (δᵢ Iᵢ : Set Rᵢ) ∩ Sᵢ`, for an ideal
`I = I₁ × I₂` with `I₁ ≠ φ₁(I₁)` and `I₂ ≠ φ₂(I₂)` (note that the paper's auxiliary
hypothesis `Iᵢ ≠ ⊤ → δᵢ(Iᵢ) ≠ ⊤` is not even needed), the following are equivalent:
(1) `I` is `φ̂`-`δ̂`-`S`-primary associated to `(s₁, s₂) ∈ S`;
(2) one of the four cases holds:
    * `I₁ = ⊤` and `I₂` is `δ₂`-`S₂`-primary associated to `s₂` (with `s₁ ∈ S₁`);
    * `I₂ = ⊤` and `I₁` is `δ₁`-`S₁`-primary associated to `s₁` (with `s₂ ∈ S₂`);
    * `s₂ ∈ I₂ ∩ S₂` and `I₁` is `δ₁`-`S₁`-primary associated to `s₁`;
    * `s₁ ∈ I₁ ∩ S₁` and `I₂` is `δ₂`-`S₂`-primary associated to `s₂`;
(3) `I` is `δ̂`-`S`-primary associated to `(s₁, s₂) ∈ S`. -/
theorem prod_isPhiDeltaSPrimary_tfae {φ₁ : IdealReduction R₁} {φ₂ : IdealReduction R₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂} {s₁ : R₁} {s₂ : R₂}
    {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (hne₁ : I₁ ≠ φ₁ I₁) (hne₂ : I₂ ≠ φ₂ I₂)
    (hφ_disj₁ : I₁ ≠ φ₁ I₁ → Disjoint (φ₁ I₁ : Set R₁) (S₁ : Set R₁))
    (hφ_disj₂ : I₂ ≠ φ₂ I₂ → Disjoint (φ₂ I₂ : Set R₂) (S₂ : Set R₂))
    (hδ_inter₁ : ¬ Disjoint (δ₁ I₁ : Set R₁) (S₁ : Set R₁) →
      (I₁ : Set R₁) ∩ (S₁ : Set R₁) = (δ₁ I₁ : Set R₁) ∩ (S₁ : Set R₁))
    (hδ_inter₂ : ¬ Disjoint (δ₂ I₂ : Set R₂) (S₂ : Set R₂) →
      (I₂ : Set R₂) ∩ (S₂ : Set R₂) = (δ₂ I₂ : Set R₂) ∩ (S₂ : Set R₂)) :
    List.TFAE [
      IsPhiDeltaSPrimary (prodReduction φ₁ φ₂) (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂),
      (s₁ ∈ S₁ ∧ I₁ = ⊤ ∧ IsDeltaSPrimary δ₂ S₂ s₂ I₂) ∨
        (s₂ ∈ S₂ ∧ I₂ = ⊤ ∧ IsDeltaSPrimary δ₁ S₁ s₁ I₁) ∨
        (s₂ ∈ I₂ ∧ s₂ ∈ S₂ ∧ IsDeltaSPrimary δ₁ S₁ s₁ I₁) ∨
        (s₁ ∈ I₁ ∧ s₁ ∈ S₁ ∧ IsDeltaSPrimary δ₂ S₂ s₂ I₂),
      IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂)
    ] := by
  have hS₁_inter_δ₁ : s₁ ∈ δ₁ I₁ → s₁ ∈ S₁ → s₁ ∈ I₁ := by
    intro hs₁δ hs₁S
    have hnot_disj : ¬ Disjoint (δ₁ I₁ : Set R₁) (S₁ : Set R₁) := fun hd ↦
      Set.disjoint_left.mp hd hs₁δ hs₁S
    have heq := hδ_inter₁ hnot_disj
    have hmem : s₁ ∈ (δ₁ I₁ : Set R₁) ∩ (S₁ : Set R₁) := ⟨hs₁δ, hs₁S⟩
    rw [← heq] at hmem
    exact hmem.1
  have hS₂_inter_δ₂ : s₂ ∈ δ₂ I₂ → s₂ ∈ S₂ → s₂ ∈ I₂ := by
    intro hs₂δ hs₂S
    have hnot_disj : ¬ Disjoint (δ₂ I₂ : Set R₂) (S₂ : Set R₂) := fun hd ↦
      Set.disjoint_left.mp hd hs₂δ hs₂S
    have heq := hδ_inter₂ hnot_disj
    have hmem : s₂ ∈ (δ₂ I₂ : Set R₂) ∩ (S₂ : Set R₂) := ⟨hs₂δ, hs₂S⟩
    rw [← heq] at hmem
    exact hmem.1
  tfae_have 1 → 2 := by
    intro h
    by_cases hI₁_top : I₁ = ⊤
    · subst hI₁_top
      have hφ₁ : φ₁ ⊤ ≠ ⊤ := fun heq ↦ hne₁ heq.symm
      exact Or.inl ⟨h.1.1, rfl, ((top_prod_isPhiDeltaSPrimary_iff hφ₁).mp h).1⟩
    · by_cases hI₂_top : I₂ = ⊤
      · subst hI₂_top
        have hφ₂ : φ₂ ⊤ ≠ ⊤ := fun heq ↦ hne₂ heq.symm
        exact Or.inr (Or.inl ⟨h.1.2, rfl, ((prod_top_isPhiDeltaSPrimary_iff hφ₂).mp h).1⟩)
      · obtain ⟨b, hbI₂, hbφ₂⟩ : ∃ b ∈ I₂, b ∉ φ₂ I₂ := by
          by_contra hall
          push Not at hall
          exact hne₂ (le_antisymm hall (φ₂.apply_le I₂))
        have hbranch : s₂ ∈ I₂ ∨ s₁ ∈ I₁ := by
          have hprod : (((0 : R₁), (1 : R₂)) * ((1 : R₁), b)) ∈ I₁.prod I₂ := by
            simp [Ideal.mem_prod, hbI₂]
          have hnot : (((0 : R₁), (1 : R₂)) * ((1 : R₁), b)) ∉
              prodReduction φ₁ φ₂ (I₁.prod I₂) := by
            rw [prodReduction_prod, Ideal.mem_prod]
            simp [hbφ₂]
          rcases h.2.2.2 hprod hnot with h1 | h2
          · rw [Ideal.mem_prod] at h1
            exact Or.inl (by simpa using h1.2)
          · rw [prodExpansion_prod, Ideal.mem_prod] at h2
            exact Or.inr (hS₁_inter_δ₁ (by simpa using h2.1) h.1.1)
        rcases hbranch with hs₂I₂ | hs₁I₁
        · right; right; left
          have hdisj₁ : Disjoint (I₁ : Set R₁) (S₁ : Set R₁) := by
            rw [Set.disjoint_left]
            intro x hxI₁ hxS₁
            exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hxI₁, hs₂I₂⟩) ⟨hxS₁, h.1.2⟩
          have hs₂_not_φ₂ : s₂ ∉ φ₂ I₂ := fun hmem ↦
            Set.disjoint_left.mp (hφ_disj₂ hne₂) hmem h.1.2
          refine ⟨hs₂I₂, h.1.2, h.1.1, hI₁_top, hdisj₁, fun {a b'} hab' ↦ ?_⟩
          have hprod : ((a, s₂) * (b', (1 : R₂))) ∈ I₁.prod I₂ := by
            simp [Ideal.mem_prod, hab', hs₂I₂]
          have hnot : ((a, s₂) * (b', (1 : R₂))) ∉ prodReduction φ₁ φ₂ (I₁.prod I₂) := by
            rw [prodReduction_prod, Ideal.mem_prod]
            simp [hs₂_not_φ₂]
          rcases h.2.2.2 hprod hnot with h1 | h2
          · rw [Ideal.mem_prod] at h1
            exact Or.inl h1.1
          · rw [prodExpansion_prod, Ideal.mem_prod] at h2
            exact Or.inr (by simpa using h2.1)
        · right; right; right
          have hdisj₂ : Disjoint (I₂ : Set R₂) (S₂ : Set R₂) := by
            rw [Set.disjoint_left]
            intro x hxI₂ hxS₂
            exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hs₁I₁, hxI₂⟩) ⟨h.1.1, hxS₂⟩
          have hs₁_not_φ₁ : s₁ ∉ φ₁ I₁ := fun hmem ↦
            Set.disjoint_left.mp (hφ_disj₁ hne₁) hmem h.1.1
          refine ⟨hs₁I₁, h.1.1, h.1.2, hI₂_top, hdisj₂, fun {a b'} hab' ↦ ?_⟩
          have hprod : ((s₁, a) * ((1 : R₁), b')) ∈ I₁.prod I₂ := by
            simp [Ideal.mem_prod, hab', hs₁I₁]
          have hnot : ((s₁, a) * ((1 : R₁), b')) ∉ prodReduction φ₁ φ₂ (I₁.prod I₂) := by
            rw [prodReduction_prod, Ideal.mem_prod]
            simp [hs₁_not_φ₁]
          rcases h.2.2.2 hprod hnot with h1 | h2
          · rw [Ideal.mem_prod] at h1
            exact Or.inl h1.2
          · rw [prodExpansion_prod, Ideal.mem_prod] at h2
            exact Or.inr (by simpa using h2.2)
  tfae_have 2 → 3 := by
    rintro (⟨hs₁, rfl, hI₂⟩ | ⟨hs₂, rfl, hI₁⟩ | ⟨hs₂I₂, hs₂S₂, hI₁⟩ | ⟨hs₁I₁, hs₁S₁, hI₂⟩)
    · refine ⟨⟨hs₁, hI₂.1⟩, fun htop ↦ hI₂.2.1 (prod_eq_top_iff.mp htop).2, ?_, fun {p q} hpq ↦ ?_⟩
      · rw [Set.disjoint_left]
        rintro ⟨x, y⟩ hxy ⟨_, hyS₂⟩
        rw [mem_coe_prod] at hxy
        exact Set.disjoint_left.mp hI₂.2.2.1 hxy.2 hyS₂
      · rw [Ideal.mem_prod] at hpq
        rcases hI₂.2.2.2 hpq.2 with ha | hb
        · left
          simp [Ideal.mem_prod, ha]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨δ₁.le_apply ⊤ Submodule.mem_top, hb⟩
    · refine ⟨⟨hI₁.1, hs₂⟩, fun htop ↦ hI₁.2.1 (prod_eq_top_iff.mp htop).1, ?_, fun {p q} hpq ↦ ?_⟩
      · rw [Set.disjoint_left]
        rintro ⟨x, y⟩ hxy ⟨hxS₁, _⟩
        rw [mem_coe_prod] at hxy
        exact Set.disjoint_left.mp hI₁.2.2.1 hxy.1 hxS₁
      · rw [Ideal.mem_prod] at hpq
        rcases hI₁.2.2.2 hpq.1 with ha | hb
        · left
          simp [Ideal.mem_prod, ha]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨hb, δ₂.le_apply ⊤ Submodule.mem_top⟩
    · refine ⟨⟨hI₁.1, hs₂S₂⟩, fun htop ↦ hI₁.2.1 (prod_eq_top_iff.mp htop).1, ?_,
        fun {p q} hpq ↦ ?_⟩
      · rw [Set.disjoint_left]
        rintro ⟨x, y⟩ hxy ⟨hxS₁, _⟩
        rw [mem_coe_prod] at hxy
        exact Set.disjoint_left.mp hI₁.2.2.1 hxy.1 hxS₁
      · rw [Ideal.mem_prod] at hpq
        rcases hI₁.2.2.2 hpq.1 with ha | hb
        · left
          simp [Ideal.mem_prod, ha, I₂.mul_mem_right p.2 hs₂I₂]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨hb, δ₂.le_apply I₂ (I₂.mul_mem_right q.2 hs₂I₂)⟩
    · refine ⟨⟨hs₁S₁, hI₂.1⟩, fun htop ↦ hI₂.2.1 (prod_eq_top_iff.mp htop).2, ?_,
        fun {p q} hpq ↦ ?_⟩
      · rw [Set.disjoint_left]
        rintro ⟨x, y⟩ hxy ⟨_, hyS₂⟩
        rw [mem_coe_prod] at hxy
        exact Set.disjoint_left.mp hI₂.2.2.1 hxy.2 hyS₂
      · rw [Ideal.mem_prod] at hpq
        rcases hI₂.2.2.2 hpq.2 with ha | hb
        · left
          simp [Ideal.mem_prod, ha, I₁.mul_mem_right p.1 hs₁I₁]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨δ₁.le_apply I₁ (I₁.mul_mem_right q.1 hs₁I₁), hb⟩
  tfae_have 3 → 1 := fun hδ ↦ hδ.isPhiDeltaSPrimary (prodReduction φ₁ φ₂)
  tfae_finish

/-- Theorem 4.4: Under the standing assumptions of Theorem 4.3, for an ideal `I = I₁ × I₂` with
`I ≠ φ̂(I)` (properness `I ≠ ⊤` follows from both sides, and `Iᵢ ≠ ⊤ → δᵢ(Iᵢ) ≠ ⊤` is not
needed), `I` is `φ̂`-`δ̂`-`S`-primary associated to `(s₁, s₂) ∈ S` and not `δ̂`-`S`-primary if
and only if either:
(1) `φ₁(I₁) < I₁ < ⊤`, `I₁` is `φ₁`-`δ₁`-`S₁`-primary associated to `s₁` and not `δ₁`-`S₁`-primary,
    and `I₂ = φ₂(I₂)` with `s₂ ∈ S₂ ∩ φ₂(I₂)`; or
(2) `φ₂(I₂) < I₂ < ⊤`, `I₂` is `φ₂`-`δ₂`-`S₂`-primary associated to `s₂` and not `δ₂`-`S₂`-primary,
    and `I₁ = φ₁(I₁)` with `s₁ ∈ S₁ ∩ φ₁(I₁)`. -/
theorem prod_isPhiDeltaSPrimary_and_not_delta_iff {φ₁ : IdealReduction R₁} {φ₂ : IdealReduction R₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂} {s₁ : R₁} {s₂ : R₂}
    {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (hI_ne_φ : I₁.prod I₂ ≠ prodReduction φ₁ φ₂ (I₁.prod I₂))
    (hφ_disj₁ : I₁ ≠ φ₁ I₁ → Disjoint (φ₁ I₁ : Set R₁) (S₁ : Set R₁))
    (hφ_disj₂ : I₂ ≠ φ₂ I₂ → Disjoint (φ₂ I₂ : Set R₂) (S₂ : Set R₂))
    (hδ_inter₁ : ¬ Disjoint (δ₁ I₁ : Set R₁) (S₁ : Set R₁) →
      (I₁ : Set R₁) ∩ (S₁ : Set R₁) = (δ₁ I₁ : Set R₁) ∩ (S₁ : Set R₁))
    (hδ_inter₂ : ¬ Disjoint (δ₂ I₂ : Set R₂) (S₂ : Set R₂) →
      (I₂ : Set R₂) ∩ (S₂ : Set R₂) = (δ₂ I₂ : Set R₂) ∩ (S₂ : Set R₂)) :
    (IsPhiDeltaSPrimary (prodReduction φ₁ φ₂) (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂) ∧
      ¬ IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂)) ↔
      (φ₁ I₁ < I₁ ∧ I₁ ≠ ⊤ ∧ IsPhiDeltaSPrimary φ₁ δ₁ S₁ s₁ I₁ ∧ ¬ IsDeltaSPrimary δ₁ S₁ s₁ I₁ ∧
        I₂ = φ₂ I₂ ∧ s₂ ∈ S₂ ∧ s₂ ∈ φ₂ I₂) ∨
      (φ₂ I₂ < I₂ ∧ I₂ ≠ ⊤ ∧ IsPhiDeltaSPrimary φ₂ δ₂ S₂ s₂ I₂ ∧ ¬ IsDeltaSPrimary δ₂ S₂ s₂ I₂ ∧
        I₁ = φ₁ I₁ ∧ s₁ ∈ S₁ ∧ s₁ ∈ φ₁ I₁) := by
  have hS₁_inter_δ₁ : s₁ ∈ δ₁ I₁ → s₁ ∈ S₁ → s₁ ∈ I₁ := by
    intro hs₁δ hs₁S
    have hnot_disj : ¬ Disjoint (δ₁ I₁ : Set R₁) (S₁ : Set R₁) := fun hd ↦
      Set.disjoint_left.mp hd hs₁δ hs₁S
    have heq := hδ_inter₁ hnot_disj
    have hmem : s₁ ∈ (δ₁ I₁ : Set R₁) ∩ (S₁ : Set R₁) := ⟨hs₁δ, hs₁S⟩
    rw [← heq] at hmem
    exact hmem.1
  have hS₂_inter_δ₂ : s₂ ∈ δ₂ I₂ → s₂ ∈ S₂ → s₂ ∈ I₂ := by
    intro hs₂δ hs₂S
    have hnot_disj : ¬ Disjoint (δ₂ I₂ : Set R₂) (S₂ : Set R₂) := fun hd ↦
      Set.disjoint_left.mp hd hs₂δ hs₂S
    have heq := hδ_inter₂ hnot_disj
    have hmem : s₂ ∈ (δ₂ I₂ : Set R₂) ∩ (S₂ : Set R₂) := ⟨hs₂δ, hs₂S⟩
    rw [← heq] at hmem
    exact hmem.1
  constructor
  · rintro ⟨h, hnot_δ⟩
    have hor_eq : I₁ = φ₁ I₁ ∨ I₂ = φ₂ I₂ := by
      by_contra hboth
      push Not at hboth
      exact hnot_δ (((prod_isPhiDeltaSPrimary_tfae hboth.1 hboth.2 hφ_disj₁ hφ_disj₂
        hδ_inter₁ hδ_inter₂).out 1 3).mp h)
    rcases hor_eq with hI₁_eq | hI₂_eq
    · right
      have hne₂ : I₂ ≠ φ₂ I₂ := fun h2 ↦ hI_ne_φ (by rw [prodReduction_prod, ← hI₁_eq, ← h2])
      obtain ⟨b, hbI₂, hbφ₂⟩ : ∃ b ∈ I₂, b ∉ φ₂ I₂ := by
        by_contra hall
        push Not at hall
        exact hne₂ (le_antisymm hall (φ₂.apply_le I₂))
      have hbranch : s₁ ∈ I₁ ∨ s₂ ∈ I₂ := by
        have hprod : (((0 : R₁), (1 : R₂)) * ((1 : R₁), b)) ∈ I₁.prod I₂ := by
          simp [Ideal.mem_prod, hbI₂]
        have hnot : (((0 : R₁), (1 : R₂)) * ((1 : R₁), b)) ∉
            prodReduction φ₁ φ₂ (I₁.prod I₂) := by
          rw [prodReduction_prod, Ideal.mem_prod]
          simp [hbφ₂]
        rcases h.2.2.2 hprod hnot with h1 | h2
        · rw [Ideal.mem_prod] at h1
          exact Or.inr (by simpa using h1.2)
        · rw [prodExpansion_prod, Ideal.mem_prod] at h2
          exact Or.inl (hS₁_inter_δ₁ (by simpa using h2.1) h.1.1)
      rcases hbranch with hs₁I₁ | hs₂I₂
      · have hs₁φ₁ : s₁ ∈ φ₁ I₁ := hI₁_eq ▸ hs₁I₁
        have hI₂_top : I₂ ≠ ⊤ := fun htop ↦
          Set.disjoint_left.mp h.2.2.1
            (mk_mem_prod.mpr ⟨hs₁I₁, htop ▸ Submodule.mem_top⟩) ⟨h.1.1, h.1.2⟩
        have hdisj₂ : Disjoint (I₂ : Set R₂) (S₂ : Set R₂) := by
          rw [Set.disjoint_left]
          intro y hyI₂ hyS₂
          exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hs₁I₁, hyI₂⟩) ⟨h.1.1, hyS₂⟩
        have hI₂_prim : IsPhiDeltaSPrimary φ₂ δ₂ S₂ s₂ I₂ := by
          refine ⟨h.1.2, hI₂_top, hdisj₂, fun {a b'} hab' hnot ↦ ?_⟩
          have hprod : (((1 : R₁), a) * ((0 : R₁), b')) ∈ I₁.prod I₂ := by
            simp [Ideal.mem_prod, hab']
          have hnot' : (((1 : R₁), a) * ((0 : R₁), b')) ∉
              prodReduction φ₁ φ₂ (I₁.prod I₂) := by
            rw [prodReduction_prod, Ideal.mem_prod]
            simp [hnot]
          rcases h.2.2.2 hprod hnot' with h1 | h2
          · rw [Ideal.mem_prod] at h1
            exact Or.inl h1.2
          · rw [prodExpansion_prod, Ideal.mem_prod] at h2
            exact Or.inr (by simpa using h2.2)
        have hnot_δ₂ : ¬ IsDeltaSPrimary δ₂ S₂ s₂ I₂ := by
          intro hδ₂
          apply hnot_δ
          refine ⟨h.1, h.2.1, h.2.2.1, fun {p q} hpq ↦ ?_⟩
          rw [Ideal.mem_prod] at hpq
          rcases hδ₂.2.2.2 hpq.2 with ha | hb
          · left
            simp [Ideal.mem_prod, ha, I₁.mul_mem_right p.1 hs₁I₁]
          · right
            rw [prodExpansion_prod, Ideal.mem_prod]
            exact ⟨δ₁.le_apply I₁ (I₁.mul_mem_right q.1 hs₁I₁), hb⟩
        exact ⟨lt_of_le_of_ne (φ₂.apply_le I₂) hne₂.symm, hI₂_top, hI₂_prim, hnot_δ₂,
          hI₁_eq, h.1.1, hs₁φ₁⟩
      · exfalso
        apply hnot_δ
        have hdisj₁ : Disjoint (I₁ : Set R₁) (S₁ : Set R₁) := by
          rw [Set.disjoint_left]
          intro x hxI₁ hxS₁
          exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hxI₁, hs₂I₂⟩) ⟨hxS₁, h.1.2⟩
        have hI₁_top : I₁ ≠ ⊤ := fun htop ↦
          Set.disjoint_left.mp hdisj₁ (htop ▸ Submodule.mem_top) h.1.1
        have hδ₁ : IsDeltaSPrimary δ₁ S₁ s₁ I₁ := by
          refine ⟨h.1.1, hI₁_top, hdisj₁, fun {a b'} hab' ↦ ?_⟩
          have hprod : ((a, (1 : R₂)) * (b', b)) ∈ I₁.prod I₂ := by
            simp [Ideal.mem_prod, hab', hbI₂]
          have hnot : ((a, (1 : R₂)) * (b', b)) ∉ prodReduction φ₁ φ₂ (I₁.prod I₂) := by
            rw [prodReduction_prod, Ideal.mem_prod]
            simp [hbφ₂]
          rcases h.2.2.2 hprod hnot with h1 | h2
          · rw [Ideal.mem_prod] at h1
            exact Or.inl h1.1
          · rw [prodExpansion_prod, Ideal.mem_prod] at h2
            exact Or.inr h2.1
        refine ⟨h.1, h.2.1, h.2.2.1, fun {p q} hpq ↦ ?_⟩
        rw [Ideal.mem_prod] at hpq
        rcases hδ₁.2.2.2 hpq.1 with ha | hb
        · left
          simp [Ideal.mem_prod, ha, I₂.mul_mem_right p.2 hs₂I₂]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨hb, δ₂.le_apply I₂ (I₂.mul_mem_right q.2 hs₂I₂)⟩
    · left
      have hne₁ : I₁ ≠ φ₁ I₁ := fun h1 ↦ hI_ne_φ (by rw [prodReduction_prod, ← h1, ← hI₂_eq])
      obtain ⟨b, hbI₁, hbφ₁⟩ : ∃ b ∈ I₁, b ∉ φ₁ I₁ := by
        by_contra hall
        push Not at hall
        exact hne₁ (le_antisymm hall (φ₁.apply_le I₁))
      have hbranch : s₂ ∈ I₂ ∨ s₁ ∈ I₁ := by
        have hprod : (((1 : R₁), (0 : R₂)) * (b, (1 : R₂))) ∈ I₁.prod I₂ := by
          simp [Ideal.mem_prod, hbI₁]
        have hnot : (((1 : R₁), (0 : R₂)) * (b, (1 : R₂))) ∉
            prodReduction φ₁ φ₂ (I₁.prod I₂) := by
          rw [prodReduction_prod, Ideal.mem_prod]
          simp [hbφ₁]
        rcases h.2.2.2 hprod hnot with h1 | h2
        · rw [Ideal.mem_prod] at h1
          exact Or.inr (by simpa using h1.1)
        · rw [prodExpansion_prod, Ideal.mem_prod] at h2
          exact Or.inl (hS₂_inter_δ₂ (by simpa using h2.2) h.1.2)
      rcases hbranch with hs₂I₂ | hs₁I₁
      · have hs₂φ₂ : s₂ ∈ φ₂ I₂ := hI₂_eq ▸ hs₂I₂
        have hI₁_top : I₁ ≠ ⊤ := fun htop ↦
          Set.disjoint_left.mp h.2.2.1
            (mk_mem_prod.mpr ⟨htop ▸ Submodule.mem_top, hs₂I₂⟩) ⟨h.1.1, h.1.2⟩
        have hdisj₁ : Disjoint (I₁ : Set R₁) (S₁ : Set R₁) := by
          rw [Set.disjoint_left]
          intro x hxI₁ hxS₁
          exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hxI₁, hs₂I₂⟩) ⟨hxS₁, h.1.2⟩
        have hI₁_prim : IsPhiDeltaSPrimary φ₁ δ₁ S₁ s₁ I₁ := by
          refine ⟨h.1.1, hI₁_top, hdisj₁, fun {a b'} hab' hnot ↦ ?_⟩
          have hprod : ((a, (1 : R₂)) * (b', (0 : R₂))) ∈ I₁.prod I₂ := by
            simp [Ideal.mem_prod, hab']
          have hnot' : ((a, (1 : R₂)) * (b', (0 : R₂))) ∉
              prodReduction φ₁ φ₂ (I₁.prod I₂) := by
            rw [prodReduction_prod, Ideal.mem_prod]
            simp [hnot]
          rcases h.2.2.2 hprod hnot' with h1 | h2
          · rw [Ideal.mem_prod] at h1
            exact Or.inl h1.1
          · rw [prodExpansion_prod, Ideal.mem_prod] at h2
            exact Or.inr (by simpa using h2.1)
        have hnot_δ₁ : ¬ IsDeltaSPrimary δ₁ S₁ s₁ I₁ := by
          intro hδ₁
          apply hnot_δ
          refine ⟨h.1, h.2.1, h.2.2.1, fun {p q} hpq ↦ ?_⟩
          rw [Ideal.mem_prod] at hpq
          rcases hδ₁.2.2.2 hpq.1 with ha | hb
          · left
            simp [Ideal.mem_prod, ha, I₂.mul_mem_right p.2 hs₂I₂]
          · right
            rw [prodExpansion_prod, Ideal.mem_prod]
            exact ⟨hb, δ₂.le_apply I₂ (I₂.mul_mem_right q.2 hs₂I₂)⟩
        exact ⟨lt_of_le_of_ne (φ₁.apply_le I₁) hne₁.symm, hI₁_top, hI₁_prim, hnot_δ₁,
          hI₂_eq, h.1.2, hs₂φ₂⟩
      · exfalso
        apply hnot_δ
        have hdisj₂ : Disjoint (I₂ : Set R₂) (S₂ : Set R₂) := by
          rw [Set.disjoint_left]
          intro y hyI₂ hyS₂
          exact Set.disjoint_left.mp h.2.2.1 (mk_mem_prod.mpr ⟨hs₁I₁, hyI₂⟩) ⟨h.1.1, hyS₂⟩
        have hI₂_top : I₂ ≠ ⊤ := fun htop ↦
          Set.disjoint_left.mp hdisj₂ (htop ▸ Submodule.mem_top) h.1.2
        have hδ₂ : IsDeltaSPrimary δ₂ S₂ s₂ I₂ := by
          refine ⟨h.1.2, hI₂_top, hdisj₂, fun {a b'} hab' ↦ ?_⟩
          have hprod : (((1 : R₁), a) * (b, b')) ∈ I₁.prod I₂ := by
            simp [Ideal.mem_prod, hab', hbI₁]
          have hnot : (((1 : R₁), a) * (b, b')) ∉ prodReduction φ₁ φ₂ (I₁.prod I₂) := by
            rw [prodReduction_prod, Ideal.mem_prod]
            simp [hbφ₁]
          rcases h.2.2.2 hprod hnot with h1 | h2
          · rw [Ideal.mem_prod] at h1
            exact Or.inl h1.2
          · rw [prodExpansion_prod, Ideal.mem_prod] at h2
            exact Or.inr h2.2
        refine ⟨h.1, h.2.1, h.2.2.1, fun {p q} hpq ↦ ?_⟩
        rw [Ideal.mem_prod] at hpq
        rcases hδ₂.2.2.2 hpq.2 with ha | hb
        · left
          simp [Ideal.mem_prod, ha, I₁.mul_mem_right p.1 hs₁I₁]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨δ₁.le_apply I₁ (I₁.mul_mem_right q.1 hs₁I₁), hb⟩
  · rintro (⟨_, hI₁_top, hI₁_prim, hnot_δ₁, hI₂_eq, hs₂S₂, hs₂φ₂⟩ |
      ⟨_, hI₂_top, hI₂_prim, hnot_δ₂, hI₁_eq, hs₁S₁, hs₁φ₁⟩)
    · have hs₂I₂ : s₂ ∈ I₂ := hI₂_eq ▸ hs₂φ₂
      refine ⟨⟨⟨hI₁_prim.1, hs₂S₂⟩, fun htop ↦ hI₁_top (prod_eq_top_iff.mp htop).1, ?_,
          fun {p q} hpq hnot ↦ ?_⟩, fun hδ ↦ hnot_δ₁ ?_⟩
      · rw [Set.disjoint_left]
        rintro ⟨x, y⟩ hxy ⟨hxS₁, _⟩
        rw [mem_coe_prod] at hxy
        exact Set.disjoint_left.mp hI₁_prim.2.2.1 hxy.1 hxS₁
      · rw [Ideal.mem_prod] at hpq
        rw [prodReduction_prod, Ideal.mem_prod, ← hI₂_eq] at hnot
        have hpq₁ : p.1 * q.1 ∉ φ₁ I₁ := fun hmem ↦ hnot ⟨hmem, hpq.2⟩
        rcases hI₁_prim.2.2.2 hpq.1 hpq₁ with ha | hb
        · left
          simp [Ideal.mem_prod, ha, I₂.mul_mem_right p.2 hs₂I₂]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨hb, δ₂.le_apply I₂ (I₂.mul_mem_right q.2 hs₂I₂)⟩
      · refine ⟨hI₁_prim.1, hI₁_top, hI₁_prim.2.2.1, fun {a b} hab ↦ ?_⟩
        have hprod : ((a, s₂) * (b, (1 : R₂))) ∈ I₁.prod I₂ := by
          simp [Ideal.mem_prod, hab, hs₂I₂]
        rcases hδ.2.2.2 hprod with ha | hb
        · rw [Ideal.mem_prod] at ha
          exact Or.inl ha.1
        · rw [prodExpansion_prod, Ideal.mem_prod] at hb
          exact Or.inr hb.1
    · have hs₁I₁ : s₁ ∈ I₁ := hI₁_eq ▸ hs₁φ₁
      refine ⟨⟨⟨hs₁S₁, hI₂_prim.1⟩, fun htop ↦ hI₂_top (prod_eq_top_iff.mp htop).2, ?_,
          fun {p q} hpq hnot ↦ ?_⟩, fun hδ ↦ hnot_δ₂ ?_⟩
      · rw [Set.disjoint_left]
        rintro ⟨x, y⟩ hxy ⟨_, hyS₂⟩
        rw [mem_coe_prod] at hxy
        exact Set.disjoint_left.mp hI₂_prim.2.2.1 hxy.2 hyS₂
      · rw [Ideal.mem_prod] at hpq
        rw [prodReduction_prod, Ideal.mem_prod, ← hI₁_eq] at hnot
        have hpq₂ : p.2 * q.2 ∉ φ₂ I₂ := fun hmem ↦ hnot ⟨hpq.1, hmem⟩
        rcases hI₂_prim.2.2.2 hpq.2 hpq₂ with ha | hb
        · left
          simp [Ideal.mem_prod, ha, I₁.mul_mem_right p.1 hs₁I₁]
        · right
          rw [prodExpansion_prod, Ideal.mem_prod]
          exact ⟨δ₁.le_apply I₁ (I₁.mul_mem_right q.1 hs₁I₁), hb⟩
      · refine ⟨hI₂_prim.1, hI₂_top, hI₂_prim.2.2.1, fun {a b} hab ↦ ?_⟩
        have hprod : ((s₁, a) * ((1 : R₁), b)) ∈ I₁.prod I₂ := by
          simp [Ideal.mem_prod, hab, hs₁I₁]
        rcases hδ.2.2.2 hprod with ha | hb
        · rw [Ideal.mem_prod] at ha
          exact Or.inl ha.2
        · rw [prodExpansion_prod, Ideal.mem_prod] at hb
          exact Or.inr hb.2

/-- Corollary 4.5: Let `I = I₁ × I₂` be a nonzero ideal of `R₁ × R₂` satisfying the standing
assumptions of Theorem 4.4 (`Iᵢ ≠ ⊥ → (0 : Rᵢ) ∉ Sᵢ` and
`¬ Disjoint (δᵢ Iᵢ) Sᵢ → (Iᵢ : Set Rᵢ) ∩ Sᵢ = (δᵢ Iᵢ : Set Rᵢ) ∩ Sᵢ`; properness `I ≠ ⊤`
follows from both sides, and `Iᵢ ≠ ⊤ → δᵢ(Iᵢ) ≠ ⊤` is not needed). Then `I` is weakly
`(prodExpansion δ₁ δ₂)`-`(S₁.prod S₂)`-primary associated to `(s₁, s₂) ∈ S₁.prod S₂` and not
`(prodExpansion δ₁ δ₂)`-`(S₁.prod S₂)`-primary if and only if either:
(1) `I₁ ≠ ⊥`, `I₁ ≠ ⊤`, `I₁` is weakly `δ₁`-`S₁`-primary associated to `s₁` and not
    `δ₁`-`S₁`-primary, `I₂ = ⊥`, and `s₂ = 0` (`s₂ ∈ S₂`); or
(2) `I₂ ≠ ⊥`, `I₂ ≠ ⊤`, `I₂` is weakly `δ₂`-`S₂`-primary associated to `s₂` and not
    `δ₂`-`S₂`-primary, `I₁ = ⊥`, and `s₁ = 0` (`s₁ ∈ S₁`). -/
theorem prod_weakly_isDeltaSPrimary_and_not_delta_iff
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂} {s₁ : R₁} {s₂ : R₂}
    {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (hI_ne_bot : I₁.prod I₂ ≠ ⊥)
    (h0₁ : I₁ ≠ ⊥ → (0 : R₁) ∉ S₁)
    (h0₂ : I₂ ≠ ⊥ → (0 : R₂) ∉ S₂)
    (hδ_inter₁ : ¬ Disjoint (δ₁ I₁ : Set R₁) (S₁ : Set R₁) →
      (I₁ : Set R₁) ∩ (S₁ : Set R₁) = (δ₁ I₁ : Set R₁) ∩ (S₁ : Set R₁))
    (hδ_inter₂ : ¬ Disjoint (δ₂ I₂ : Set R₂) (S₂ : Set R₂) →
      (I₂ : Set R₂) ∩ (S₂ : Set R₂) = (δ₂ I₂ : Set R₂) ∩ (S₂ : Set R₂)) :
    (IsPhiDeltaSPrimary botReduction (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂) ∧
      ¬ IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂)) ↔
      (I₁ ≠ ⊥ ∧ I₁ ≠ ⊤ ∧ IsPhiDeltaSPrimary botReduction δ₁ S₁ s₁ I₁ ∧
        ¬ IsDeltaSPrimary δ₁ S₁ s₁ I₁ ∧ I₂ = ⊥ ∧ s₂ ∈ S₂ ∧ s₂ = 0) ∨
      (I₂ ≠ ⊥ ∧ I₂ ≠ ⊤ ∧ IsPhiDeltaSPrimary botReduction δ₂ S₂ s₂ I₂ ∧
        ¬ IsDeltaSPrimary δ₂ S₂ s₂ I₂ ∧ I₁ = ⊥ ∧ s₁ ∈ S₁ ∧ s₁ = 0) := by
  have hbot_eq : (botReduction (I₁.prod I₂) : Ideal (R₁ × R₂)) =
      prodReduction (botReduction (R := R₁)) (botReduction (R := R₂)) (I₁.prod I₂) := by
    ext ⟨x, y⟩
    simp [botReduction_apply, prodReduction_prod]
  have hI_ne_φ : I₁.prod I₂ ≠
      prodReduction (botReduction (R := R₁)) (botReduction (R := R₂)) (I₁.prod I₂) := by
    rw [← hbot_eq, botReduction_apply]
    exact hI_ne_bot
  have hdisj₁ : I₁ ≠ botReduction I₁ → Disjoint (botReduction I₁ : Set R₁) (S₁ : Set R₁) := by
    intro hne
    rw [botReduction_apply] at hne ⊢
    rw [Set.disjoint_left]
    intro x hx hxS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact h0₁ hne hxS
  have hdisj₂ : I₂ ≠ botReduction I₂ → Disjoint (botReduction I₂ : Set R₂) (S₂ : Set R₂) := by
    intro hne
    rw [botReduction_apply] at hne ⊢
    rw [Set.disjoint_left]
    intro x hx hxS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact h0₂ hne hxS
  have h4 := prod_isPhiDeltaSPrimary_and_not_delta_iff
    (φ₁ := botReduction (R := R₁)) (φ₂ := botReduction (R := R₂))
    (δ₁ := δ₁) (δ₂ := δ₂) (S₁ := S₁) (S₂ := S₂) (s₁ := s₁) (s₂ := s₂) (I₁ := I₁) (I₂ := I₂)
    hI_ne_φ hdisj₁ hdisj₂ hδ_inter₁ hδ_inter₂
  have hcongr : (IsPhiDeltaSPrimary botReduction (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂) ∧
      ¬ IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂)) ↔
      (IsPhiDeltaSPrimary (prodReduction (botReduction (R := R₁)) (botReduction (R := R₂)))
          (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂) ∧
        ¬ IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (s₁, s₂) (I₁.prod I₂)) := by
    constructor <;> rintro ⟨h1, h2⟩ <;>
      refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun {p q} hpq hnot ↦ ?_⟩, h2⟩
    · rw [← hbot_eq] at hnot
      exact h1.2.2.2 hpq hnot
    · rw [hbot_eq] at hnot
      exact h1.2.2.2 hpq hnot
  rw [hcongr, h4]
  simp only [botReduction_apply, bot_lt_iff_ne_bot, Submodule.mem_bot]

end GeneralProduct

/-! ### Unconditional Non-Degenerate Witnesses for Theorems 4.3–4.4 and Corollary 4.5 -/

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 4.3
(`prod_isPhiDeltaSPrimary_tfae`): on `R₁ = ZMod 12` and `R₂ = ZMod 12` with `I₁ = ⟨4⟩`,
`I₂ = ⟨3⟩`, `S₁ = {1}` (`⊥`), `S₂ = Submonoid.closure {3} = {1, 3, 9}`, `(s₁, s₂) = (1, 3)`,
`φ₁ = φ₂ = botReduction`, `δ₁ = radicalExpansion`, and `δ₂ = idExpansion`, all standing and
non-degeneracy hypotheses hold (`I₁, I₂ ∉ {⊥, ⊤}`, `0 ∉ S₁`, `0 ∉ S₂`), and all three
equivalent conditions of Theorem 4.3 hold via `3 ∈ I₂ ∩ S₂` and `example_2_6_1`. -/
theorem prod_isPhiDeltaSPrimary_tfae_witness :
    let I₁ : Ideal (ZMod 12) := Ideal.span {(4 : ZMod 12)}
    let I₂ : Ideal (ZMod 12) := Ideal.span {(3 : ZMod 12)}
    let S₁ : Submonoid (ZMod 12) := ⊥
    let S₂ : Submonoid (ZMod 12) := Submonoid.closure {(3 : ZMod 12)}
    let φ₁ : IdealReduction (ZMod 12) := botReduction
    let φ₂ : IdealReduction (ZMod 12) := botReduction
    let δ₁ : IdealExpansion (ZMod 12) := radicalExpansion
    let δ₂ : IdealExpansion (ZMod 12) := idExpansion
    I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ I₁ ≠ ⊤ ∧ I₂ ≠ ⊤ ∧
      (0 : ZMod 12) ∉ S₁ ∧ (0 : ZMod 12) ∉ S₂ ∧
      I₁ ≠ φ₁ I₁ ∧ I₂ ≠ φ₂ I₂ ∧
      (I₁ ≠ φ₁ I₁ → Disjoint (φ₁ I₁ : Set (ZMod 12)) (S₁ : Set (ZMod 12))) ∧
      (I₂ ≠ φ₂ I₂ → Disjoint (φ₂ I₂ : Set (ZMod 12)) (S₂ : Set (ZMod 12))) ∧
      (¬ Disjoint (δ₁ I₁ : Set (ZMod 12)) (S₁ : Set (ZMod 12)) →
        (I₁ : Set (ZMod 12)) ∩ (S₁ : Set (ZMod 12)) =
          (δ₁ I₁ : Set (ZMod 12)) ∩ (S₁ : Set (ZMod 12))) ∧
      (¬ Disjoint (δ₂ I₂ : Set (ZMod 12)) (S₂ : Set (ZMod 12)) →
        (I₂ : Set (ZMod 12)) ∩ (S₂ : Set (ZMod 12)) =
          (δ₂ I₂ : Set (ZMod 12)) ∩ (S₂ : Set (ZMod 12))) ∧
      ((3 : ZMod 12) ∈ I₂ ∧ (3 : ZMod 12) ∈ S₂ ∧ IsDeltaSPrimary δ₁ S₁ 1 I₁) ∧
      IsPhiDeltaSPrimary (prodReduction φ₁ φ₂) (prodExpansion δ₁ δ₂)
        (S₁.prod S₂) (1, 3) (I₁.prod I₂) ∧
      IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂) (1, 3) (I₁.prod I₂) := by
  intro I₁ I₂ S₁ S₂ φ₁ φ₂ δ₁ δ₂
  have hex1 : IsDeltaSPrimary δ₁ S₁ 1 I₁ := example_2_6_1.1
  have hI₁_ne_bot : I₁ ≠ ⊥ := by
    intro hbot
    have h4 : (4 : ZMod 12) ∈ I₁ := Ideal.subset_span (Set.mem_singleton 4)
    rw [hbot, Submodule.mem_bot] at h4
    revert h4
    decide
  have hI₂_ne_bot : I₂ ≠ ⊥ := by
    intro hbot
    have h3 : (3 : ZMod 12) ∈ I₂ := Ideal.subset_span (Set.mem_singleton 3)
    rw [hbot, Submodule.mem_bot] at h3
    revert h3
    decide
  have hI₁_ne_top : I₁ ≠ ⊤ := hex1.2.1
  have hI₂_ne_top : I₂ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 12) ∈ I₂ := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨k, hk⟩
    exact absurd hk (by decide +revert)
  have h0_not_S₁ : (0 : ZMod 12) ∉ S₁ := by
    intro h0
    rw [Submonoid.mem_bot] at h0
    revert h0
    decide
  have hS₂_mem : ∀ x : ZMod 12, x ∈ S₂ → x = 1 ∨ x = 3 ∨ x = 9 := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      simp only [Set.mem_singleton_iff] at hy
      exact Or.inr (Or.inl hy)
    | one => exact Or.inl rfl
    | mul a b _ _ ha hb =>
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
  have h0_not_S₂ : (0 : ZMod 12) ∉ S₂ := by
    intro h0
    rcases hS₂_mem 0 h0 with h | h | h <;> revert h <;> decide
  have hne₁ : I₁ ≠ φ₁ I₁ := by
    rw [botReduction_apply]
    exact hI₁_ne_bot
  have hne₂ : I₂ ≠ φ₂ I₂ := by
    rw [botReduction_apply]
    exact hI₂_ne_bot
  have hφ_disj₁ : I₁ ≠ φ₁ I₁ → Disjoint (φ₁ I₁ : Set (ZMod 12)) (S₁ : Set (ZMod 12)) := by
    intro _
    rw [botReduction_apply, Set.disjoint_left]
    intro x hx hxS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact h0_not_S₁ hxS
  have hφ_disj₂ : I₂ ≠ φ₂ I₂ → Disjoint (φ₂ I₂ : Set (ZMod 12)) (S₂ : Set (ZMod 12)) := by
    intro _
    rw [botReduction_apply, Set.disjoint_left]
    intro x hx hxS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact h0_not_S₂ hxS
  have hδ_inter₁ : ¬ Disjoint (δ₁ I₁ : Set (ZMod 12)) (S₁ : Set (ZMod 12)) →
      (I₁ : Set (ZMod 12)) ∩ (S₁ : Set (ZMod 12)) =
        (δ₁ I₁ : Set (ZMod 12)) ∩ (S₁ : Set (ZMod 12)) := by
    intro hnot_disj
    exfalso
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨x, hx_rad, hxS₁⟩ := hnot_disj
    rw [SetLike.mem_coe, Submonoid.mem_bot] at hxS₁
    subst hxS₁
    rw [SetLike.mem_coe, radicalExpansion_apply] at hx_rad
    exact hI₁_ne_top (Ideal.radical_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ hx_rad isUnit_one))
  have hδ_inter₂ : ¬ Disjoint (δ₂ I₂ : Set (ZMod 12)) (S₂ : Set (ZMod 12)) →
      (I₂ : Set (ZMod 12)) ∩ (S₂ : Set (ZMod 12)) =
        (δ₂ I₂ : Set (ZMod 12)) ∩ (S₂ : Set (ZMod 12)) :=
    fun _ ↦ rfl
  have hcase3 : (3 : ZMod 12) ∈ I₂ ∧ (3 : ZMod 12) ∈ S₂ ∧ IsDeltaSPrimary δ₁ S₁ 1 I₁ :=
    ⟨Ideal.subset_span (Set.mem_singleton 3), Submonoid.subset_closure (Set.mem_singleton 3), hex1⟩
  have htfae := prod_isPhiDeltaSPrimary_tfae (s₁ := (1 : ZMod 12)) (s₂ := (3 : ZMod 12))
    hne₁ hne₂ hφ_disj₁ hφ_disj₂ hδ_inter₁ hδ_inter₂
  refine ⟨hI₁_ne_bot, hI₂_ne_bot, hI₁_ne_top, hI₂_ne_top, h0_not_S₁, h0_not_S₂,
    hne₁, hne₂, hφ_disj₁, hφ_disj₂, hδ_inter₁, hδ_inter₂, hcase3,
    (htfae.out 2 1).mp (Or.inr (Or.inr (Or.inl hcase3))),
    (htfae.out 2 3).mp (Or.inr (Or.inr (Or.inl hcase3)))⟩

private lemma mem_tsze_span_inr_iff (x : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) :
    x ∈ Ideal.span {TrivSqZeroExt.inr ((1 : ZMod 2), (0 : ZMod 2))} ↔
      x.fst = 0 ∧ x.snd.2 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · rintro ⟨hfst, hsnd2⟩
    refine ⟨TrivSqZeroExt.inl x.snd.1, ?_⟩
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_)
    · simp [hfst]
    · simp
    · simp [hsnd2]

private lemma zmod2_prod_branch {r₁ u₁ v₁ r₂ u₂ v₂ : ZMod 2}
    (h1 : r₁ * r₂ = 0) (h2 : r₁ * v₂ + r₂ * v₁ = 0) (h3 : r₁ * u₂ + r₂ * u₁ ≠ 0) :
    (r₁ = 0 ∧ v₁ = 0) ∨ (r₂ = 0 ∧ v₂ = 0) := by
  revert r₁ u₁ v₁ r₂ u₂ v₂ h1 h2 h3
  decide

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 4.4 and Corollary 4.5:
on `R₁ = TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` and `R₂ = ZMod 2` with
`I₁ = Ideal.span {TrivSqZeroExt.inr (1, 0)}`, `I₂ = ⊥`, `S₁ = ⊥`, `S₂ = ⊤`, `(s₁, s₂) = (1, 0)`,
and `δ₁ = δ₂ = idExpansion`, all standing and non-degeneracy hypotheses hold (`I₁ × I₂ ≠ ⊥`,
`I₁ ∉ {⊥, ⊤}`, `0 ∉ S₁`), and both sides of Theorem 4.4 and Corollary 4.5 hold: `I₁ × I₂` is
weakly `id`-`S`-primary associated to `(1, 0)` and not `id`-`S`-primary associated to `(1, 0)`. -/
theorem prod_weakly_isDeltaSPrimary_witness :
    let R₁ := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)
    let I₁ : Ideal R₁ := Ideal.span {TrivSqZeroExt.inr ((1 : ZMod 2), (0 : ZMod 2))}
    let I₂ : Ideal (ZMod 2) := ⊥
    let S₁ : Submonoid R₁ := ⊥
    let S₂ : Submonoid (ZMod 2) := ⊤
    let δ₁ : IdealExpansion R₁ := idExpansion
    let δ₂ : IdealExpansion (ZMod 2) := idExpansion
    I₁.prod I₂ ≠ ⊥ ∧ I₁ ≠ ⊥ ∧ I₁ ≠ ⊤ ∧ (0 : R₁) ∉ S₁ ∧
      (I₁ ≠ ⊥ → (0 : R₁) ∉ S₁) ∧
      (I₂ ≠ ⊥ → (0 : ZMod 2) ∉ S₂) ∧
      (¬ Disjoint (δ₁ I₁ : Set R₁) (S₁ : Set R₁) →
        (I₁ : Set R₁) ∩ (S₁ : Set R₁) = (δ₁ I₁ : Set R₁) ∩ (S₁ : Set R₁)) ∧
      (¬ Disjoint (δ₂ I₂ : Set (ZMod 2)) (S₂ : Set (ZMod 2)) →
        (I₂ : Set (ZMod 2)) ∩ (S₂ : Set (ZMod 2)) =
          (δ₂ I₂ : Set (ZMod 2)) ∩ (S₂ : Set (ZMod 2))) ∧
      (I₁ ≠ ⊥ ∧ I₁ ≠ ⊤ ∧ IsPhiDeltaSPrimary botReduction δ₁ S₁ 1 I₁ ∧
        ¬ IsDeltaSPrimary δ₁ S₁ 1 I₁ ∧ I₂ = ⊥ ∧ (0 : ZMod 2) ∈ S₂ ∧ (0 : ZMod 2) = 0) ∧
      (IsPhiDeltaSPrimary botReduction (prodExpansion δ₁ δ₂) (S₁.prod S₂)
          ((1 : R₁), (0 : ZMod 2)) (I₁.prod I₂) ∧
        ¬ IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂)
          ((1 : R₁), (0 : ZMod 2)) (I₁.prod I₂)) ∧
      (IsPhiDeltaSPrimary (prodReduction botReduction botReduction) (prodExpansion δ₁ δ₂)
          (S₁.prod S₂) ((1 : R₁), (0 : ZMod 2)) (I₁.prod I₂) ∧
        ¬ IsDeltaSPrimary (prodExpansion δ₁ δ₂) (S₁.prod S₂)
          ((1 : R₁), (0 : ZMod 2)) (I₁.prod I₂)) := by
  intro R₁ I₁ I₂ S₁ S₂ δ₁ δ₂
  let e₁ : R₁ := TrivSqZeroExt.inr ((1 : ZMod 2), (0 : ZMod 2))
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 : e₁.snd.1 = (0 : R₁).snd.1 := congrArg (fun x : R₁ ↦ x.snd.1) h0
    have h1' : (1 : ZMod 2) = 0 := h1
    revert h1'
    decide
  have hI₁_ne_bot : I₁ ≠ ⊥ := by
    intro hbot
    have he₁ : e₁ ∈ I₁ := Ideal.subset_span (Set.mem_singleton e₁)
    rw [hbot, Submodule.mem_bot] at he₁
    exact he₁_ne he₁
  have hprod_ne_bot : I₁.prod I₂ ≠ ⊥ := by
    intro hbot
    have hmem : (e₁, (0 : ZMod 2)) ∈ I₁.prod I₂ :=
      (Ideal.mem_prod I₁ I₂).mpr ⟨Ideal.subset_span (Set.mem_singleton e₁), Submodule.zero_mem I₂⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact he₁_ne (congrArg Prod.fst hmem)
  have hI₁_ne_top : I₁ ≠ ⊤ := by
    intro htop
    have h1 : (1 : R₁) ∈ I₁ := htop ▸ Submodule.mem_top
    rw [mem_tsze_span_inr_iff] at h1
    have h1' : (1 : ZMod 2) = 0 := h1.1
    revert h1'
    decide
  have h0_not_S₁ : (0 : R₁) ∉ S₁ := by
    intro h0
    rw [Submonoid.mem_bot] at h0
    have h1 : (0 : R₁).fst = (1 : R₁).fst := congrArg TrivSqZeroExt.fst h0
    have h1' : (0 : ZMod 2) = 1 := h1
    revert h1'
    decide
  have hI₁_disj : Disjoint (I₁ : Set R₁) (S₁ : Set R₁) := by
    rw [Set.disjoint_left]
    intro x hxI hxS
    rw [SetLike.mem_coe, Submonoid.mem_bot] at hxS
    subst hxS
    exact hI₁_ne_top (Ideal.eq_top_of_isUnit_mem I₁ hxI isUnit_one)
  have hI₁_weak : IsPhiDeltaSPrimary botReduction δ₁ S₁ 1 I₁ := by
    refine ⟨Submonoid.one_mem S₁, hI₁_ne_top, hI₁_disj, fun {a b} hab hnot ↦ ?_⟩
    rw [botReduction_apply, Submodule.mem_bot] at hnot
    rw [idExpansion_apply, one_mul, mem_tsze_span_inr_iff]
    rw [one_mul, mem_tsze_span_inr_iff]
    rw [mem_tsze_span_inr_iff, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul] at hab
    have h1 : a.fst * b.fst = 0 := hab.1
    have h2 : a.fst * b.snd.2 + b.fst * a.snd.2 = 0 := by
      simpa [add_comm] using hab.2
    have h3 : a.fst * b.snd.1 + b.fst * a.snd.1 ≠ 0 := by
      intro hzero
      apply hnot
      refine TrivSqZeroExt.ext h1 (Prod.ext ?_ ?_)
      · rw [TrivSqZeroExt.snd_mul]
        simpa [add_comm] using hzero
      · rw [TrivSqZeroExt.snd_mul]
        simpa [add_comm] using h2
    exact zmod2_prod_branch h1 h2 h3
  have hI₁_not_delta : ¬ IsDeltaSPrimary δ₁ S₁ 1 I₁ := by
    rintro ⟨_, _, _, hprim⟩
    let e₂ : R₁ := TrivSqZeroExt.inr ((0 : ZMod 2), (1 : ZMod 2))
    have hab : e₂ * e₂ ∈ I₁ := by
      rw [TrivSqZeroExt.inr_mul_inr]
      exact I₁.zero_mem
    rcases hprim hab with ha | hb
    · rw [one_mul, mem_tsze_span_inr_iff] at ha
      have h1 : (1 : ZMod 2) = 0 := ha.2
      revert h1
      decide
    · rw [idExpansion_apply, one_mul, mem_tsze_span_inr_iff] at hb
      have h1 : (1 : ZMod 2) = 0 := hb.2
      revert h1
      decide
  have h0₁ : I₁ ≠ ⊥ → (0 : R₁) ∉ S₁ := fun _ ↦ h0_not_S₁
  have h0₂ : I₂ ≠ ⊥ → (0 : ZMod 2) ∉ S₂ := fun h ↦ absurd rfl h
  have hδ_inter₁ : ¬ Disjoint (δ₁ I₁ : Set R₁) (S₁ : Set R₁) →
      (I₁ : Set R₁) ∩ (S₁ : Set R₁) = (δ₁ I₁ : Set R₁) ∩ (S₁ : Set R₁) :=
    fun _ ↦ rfl
  have hδ_inter₂ : ¬ Disjoint (δ₂ I₂ : Set (ZMod 2)) (S₂ : Set (ZMod 2)) →
      (I₂ : Set (ZMod 2)) ∩ (S₂ : Set (ZMod 2)) =
        (δ₂ I₂ : Set (ZMod 2)) ∩ (S₂ : Set (ZMod 2)) :=
    fun _ ↦ rfl
  have hrhs5 : I₁ ≠ ⊥ ∧ I₁ ≠ ⊤ ∧ IsPhiDeltaSPrimary botReduction δ₁ S₁ 1 I₁ ∧
      ¬ IsDeltaSPrimary δ₁ S₁ 1 I₁ ∧ I₂ = ⊥ ∧ (0 : ZMod 2) ∈ S₂ ∧ (0 : ZMod 2) = 0 :=
    ⟨hI₁_ne_bot, hI₁_ne_top, hI₁_weak, hI₁_not_delta, rfl, Submonoid.mem_top 0, rfl⟩
  have hlhs5 :=
    (prod_weakly_isDeltaSPrimary_and_not_delta_iff
      hprod_ne_bot h0₁ h0₂ hδ_inter₁ hδ_inter₂).mpr (Or.inl hrhs5)
  have hI_ne_φ : I₁.prod I₂ ≠
      prodReduction (botReduction (R := R₁)) (botReduction (R := ZMod 2)) (I₁.prod I₂) := by
    intro heq
    have hmem : (e₁, (0 : ZMod 2)) ∈ I₁.prod I₂ :=
      (Ideal.mem_prod I₁ I₂).mpr ⟨Ideal.subset_span (Set.mem_singleton e₁), Submodule.zero_mem I₂⟩
    rw [heq, prodReduction_prod, botReduction_apply, Ideal.mem_prod, Submodule.mem_bot] at hmem
    exact he₁_ne hmem.1
  have hφ_disj₁ : I₁ ≠ botReduction I₁ → Disjoint (botReduction I₁ : Set R₁) (S₁ : Set R₁) := by
    intro _
    rw [botReduction_apply, Set.disjoint_left]
    intro x hx hxS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact h0_not_S₁ hxS
  have hφ_disj₂ : I₂ ≠ botReduction I₂ →
      Disjoint (botReduction I₂ : Set (ZMod 2)) (S₂ : Set (ZMod 2)) :=
    fun h ↦ absurd rfl h
  have hrhs4 : botReduction I₁ < I₁ ∧ I₁ ≠ ⊤ ∧ IsPhiDeltaSPrimary botReduction δ₁ S₁ 1 I₁ ∧
      ¬ IsDeltaSPrimary δ₁ S₁ 1 I₁ ∧ I₂ = botReduction I₂ ∧
      (0 : ZMod 2) ∈ S₂ ∧ (0 : ZMod 2) ∈ botReduction I₂ :=
    ⟨bot_lt_iff_ne_bot.mpr hI₁_ne_bot, hI₁_ne_top, hI₁_weak, hI₁_not_delta, rfl,
      Submonoid.mem_top 0, Submodule.zero_mem _⟩
  have hlhs4 :=
    (prod_isPhiDeltaSPrimary_and_not_delta_iff
      hI_ne_φ hφ_disj₁ hφ_disj₂ hδ_inter₁ hδ_inter₂).mpr (Or.inl hrhs4)
  exact ⟨hprod_ne_bot, hI₁_ne_bot, hI₁_ne_top, h0_not_S₁, h0₁, h0₂,
    hδ_inter₁, hδ_inter₂, hrhs5, hlhs5, hlhs4⟩

end Witnesses

end

end Papers.arxiv_2207_02065
