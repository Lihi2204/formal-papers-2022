module

/- Source paper attribution (adapted work): Taras Radul, "Some remarks on characterization of
t-normed integrals on compacta", arXiv:2208.07152 (https://arxiv.org/abs/2208.07152).
Copyright © 2022 Taras Radul, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5 of
CC BY 4.0). Modified/adapted as an AI-generated Lean 4 formalization; no endorsement by the
author or arXiv is implied. -/

public import Papers.arxiv_2208_07152.Basic

/-!
# $(\vee, \cdot)$-Subspaces and Idempotent Hahn–Banach Extension (`arXiv:2208.07152`)

This module formalizes algebraic identities for `constMul` and `ContinuousMap.const` on
$C(X, I)$, the $(\vee, \cdot)$-subspace adjunction
`Papers.«arxiv-2208.07152».SupMulSubspace.adjoin` (Definition 2), the Section 3 partial idempotent
Hahn–Banach extension theorem `Papers.«arxiv-2208.07152».exists_extension_supMulSubspace` and
`Papers.«arxiv-2208.07152».exists_inClassT1_extension_supMulSubspace` (`\label{hb1}`), and the
witness `Papers.«arxiv-2208.07152».exists_extension_supMulSubspace_witness_unitInterval`.

## Source correspondence

From `main.tex`:

- Definition 2 (`line 169`, adjunction): `Papers.«arxiv-2208.07152».SupMulSubspace.adjoin`,
  `Papers.«arxiv-2208.07152».SupMulSubspace.adjoin_def`,
  `Papers.«arxiv-2208.07152».SupMulSubspace.mem_adjoin_iff`,
  `Papers.«arxiv-2208.07152».SupMulSubspace.le_adjoin`,
  `Papers.«arxiv-2208.07152».SupMulSubspace.mem_adjoin`,
  `Papers.«arxiv-2208.07152».SupMulSubspace.const_sup_constMul_mem_adjoin`,
  `Papers.«arxiv-2208.07152».SupMulSubspace.mem_adjoin_of_mem`
- Theorem `\label{hb1}` (`lines 176–198`):
  `Papers.«arxiv-2208.07152».exists_extension_supMulSubspace`,
  `Papers.«arxiv-2208.07152».inClassT1_product_iff`,
  `Papers.«arxiv-2208.07152».exists_inClassT1_extension_supMulSubspace`
-/

public section

namespace Papers.arxiv_2208_07152

open Set TopologicalSpace unitInterval
open scoped Topology unitInterval

/-! ### Algebraic helpers for `constMul` and `ContinuousMap.const` -/

section AlgebraicHelpers

variable {X : Type*} [TopologicalSpace X]

@[simp, grind =] lemma constMul_one (φ : C(X, I)) : constMul 1 φ = φ := by ext x; simp

@[simp, grind =] lemma constMul_zero (φ : C(X, I)) :
    constMul 0 φ = ContinuousMap.const X 0 := by ext x; simp

@[simp, grind =] lemma constMul_const (c d : I) :
    constMul c (ContinuousMap.const X d) = ContinuousMap.const X (c * d) := by ext x; simp

@[simp, grind =] lemma constMul_sup (c : I) (φ ψ : C(X, I)) :
    constMul c (φ ⊔ ψ) = constMul c φ ⊔ constMul c ψ := by
  ext x
  change (c : ℝ) * max (φ x : ℝ) (ψ x : ℝ) = max (c * φ x : ℝ) (c * ψ x : ℝ)
  rw [mul_max_of_nonneg _ _ (nonneg c)]

lemma constMul_assoc (c d : I) (φ : C(X, I)) :
    constMul c (constMul d φ) = constMul (c * d) φ := by ext x; simp [mul_assoc]

lemma const_sup_const (c d : I) :
    ContinuousMap.const X c ⊔ ContinuousMap.const X d = ContinuousMap.const X (c ⊔ d) := by
  ext x; simp

lemma const_zero_sup (φ : C(X, I)) :
    ContinuousMap.const X 0 ⊔ φ = φ := by
  ext x; change max (0 : ℝ) (φ x : ℝ) = φ x; exact max_eq_right (nonneg (φ x))

end AlgebraicHelpers

/-! ### Adjunction to $(\vee, \cdot)$-subspaces of $C(X, I)$ -/

namespace SupMulSubspace

variable {X : Type*} [TopologicalSpace X]

/-- The $(\vee, \cdot)$-subspace obtained by adjoining $\varphi \in C(X, I)$ to $A$, with carrier
$\{d_X \vee (c_X \cdot \varphi) \mid d, c \in [0, 1]\} \cup A$. -/
@[expose] def adjoin (A : SupMulSubspace X) (φ : C(X, I)) : SupMulSubspace X where
  carrier := {f : C(X, I) | ∃ d c : I, f = ContinuousMap.const X d ⊔ constMul c φ} ∪ A
  const_mem' c := Or.inr (A.const_mem c)
  const_sup_mem' c₀ _ hψ := by
    rcases hψ with ⟨d, c, rfl⟩ | hψA
    · exact Or.inl ⟨c₀ ⊔ d, c, by rw [← sup_assoc, const_sup_const]⟩
    · exact Or.inr (A.const_sup_mem c₀ hψA)
  constMul_mem' c₀ _ hψ := by
    rcases hψ with ⟨d, c, rfl⟩ | hψA
    · exact Or.inl ⟨c₀ * d, c₀ * c, by rw [constMul_sup, constMul_const, constMul_assoc]⟩
    · exact Or.inr (A.constMul_mem c₀ hψA)

/-- Carrier characterization of `SupMulSubspace.adjoin`. -/
lemma adjoin_def (A : SupMulSubspace X) (φ : C(X, I)) :
    (A.adjoin φ : Set C(X, I)) =
      {f : C(X, I) | ∃ d c : I, f = ContinuousMap.const X d ⊔ constMul c φ} ∪ A := rfl

/-- Membership characterization for `SupMulSubspace.adjoin`. -/
lemma mem_adjoin_iff {A : SupMulSubspace X} {φ f : C(X, I)} :
    f ∈ A.adjoin φ ↔ (∃ d c : I, f = ContinuousMap.const X d ⊔ constMul c φ) ∨ f ∈ A := Iff.rfl

/-- Any $(\vee, \cdot)$-subspace $A$ is contained in `A.adjoin φ`. -/
lemma le_adjoin (A : SupMulSubspace X) (φ : C(X, I)) : A ≤ A.adjoin φ :=
  fun _ hψ ↦ Or.inr hψ

/-- The adjoined function $\varphi$ belongs to `A.adjoin φ`. -/
@[simp] lemma mem_adjoin (A : SupMulSubspace X) (φ : C(X, I)) : φ ∈ A.adjoin φ :=
  Or.inl ⟨0, 1, by rw [constMul_one, const_zero_sup]⟩

/-- Every element of the form $d_X \vee (c_X \cdot \varphi)$ belongs to `A.adjoin φ`. -/
lemma const_sup_constMul_mem_adjoin (A : SupMulSubspace X) (φ : C(X, I)) (d c : I) :
    ContinuousMap.const X d ⊔ constMul c φ ∈ A.adjoin φ :=
  Or.inl ⟨d, c, rfl⟩

/-- Any element of $A$ belongs to `A.adjoin φ`. -/
lemma mem_adjoin_of_mem {A : SupMulSubspace X} {φ ψ : C(X, I)} (hψ : ψ ∈ A) :
    ψ ∈ A.adjoin φ :=
  A.le_adjoin φ hψ

end SupMulSubspace

/-! ### Idempotent Hahn–Banach extension theorem -/

section HahnBanachExtension

private structure SupMulExtension (X : Type*) [TopologicalSpace X] where
  subspace : SupMulSubspace X
  toFun : subspace → I
  mono : ∀ ⦃φ ψ : subspace⦄, (φ : C(X, I)) ≤ ψ → toFun φ ≤ toFun ψ
  mul_hom : ∀ (c : I) (ψ : subspace),
    toFun ⟨constMul c ψ, subspace.constMul_mem c ψ.2⟩ = c * toFun ψ
  join_hom : ∀ (c : I) (ψ : subspace),
    toFun ⟨ContinuousMap.const X c ⊔ ψ, subspace.const_sup_mem c ψ.2⟩ = c ⊔ toFun ψ

private def supMulExtensionLe {X : Type*} [TopologicalSpace X]
    (E₁ E₂ : SupMulExtension X) : Prop :=
  ∃ h : E₁.subspace ≤ E₂.subspace,
    ∀ (ψ : C(X, I)) (hψ : ψ ∈ E₁.subspace), E₂.toFun ⟨ψ, h hψ⟩ = E₁.toFun ⟨ψ, hψ⟩

private instance instPartialOrderSupMulExtension (X : Type*) [TopologicalSpace X] :
    PartialOrder (SupMulExtension X) where
  le := supMulExtensionLe
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun ψ hψ ↦ (h₂₃.2 ψ (h₁₂.1 hψ)).trans (h₁₂.2 ψ hψ)⟩
  le_antisymm E₁ E₂ h₁₂ h₂₁ := by
    have hsub : E₁.subspace = E₂.subspace := le_antisymm h₁₂.1 h₂₁.1
    cases E₁; cases E₂; dsimp at hsub; subst hsub
    congr; funext ⟨ψ, hψ⟩; exact (h₁₂.2 ψ hψ).symm

private lemma supMulExtension_le_subspace {X : Type*} [TopologicalSpace X]
    {E₁ E₂ : SupMulExtension X} (h : E₁ ≤ E₂) : E₁.subspace ≤ E₂.subspace := h.1

private lemma supMulExtension_le_apply {X : Type*} [TopologicalSpace X]
    {E₁ E₂ : SupMulExtension X} (h : E₁ ≤ E₂) {ψ : C(X, I)} (hψ : ψ ∈ E₁.subspace) :
    E₂.toFun ⟨ψ, h.1 hψ⟩ = E₁.toFun ⟨ψ, hψ⟩ := h.2 ψ hψ

private lemma map_const_of_supMul {X : Type*} [TopologicalSpace X]
    {A : SupMulSubspace X} {μ : A → I}
    (hmul : ∀ (c : I) (ψ : A), μ ⟨constMul c ψ, A.constMul_mem c ψ.2⟩ = c * μ ψ)
    (hjoin : ∀ (c : I) (ψ : A),
      μ ⟨ContinuousMap.const X c ⊔ ψ, A.const_sup_mem c ψ.2⟩ = c ⊔ μ ψ)
    (c : I) : μ ⟨ContinuousMap.const X c, A.const_mem c⟩ = c := by
  have hz : μ ⟨ContinuousMap.const X 0, A.const_mem 0⟩ = 0 := by
    have h0 := hmul 0 ⟨ContinuousMap.const X 0, A.const_mem 0⟩
    have hsub : (⟨constMul 0 (ContinuousMap.const X (0 : I)),
        A.constMul_mem 0 (A.const_mem 0)⟩ : A) = ⟨ContinuousMap.const X 0, A.const_mem 0⟩ :=
      Subtype.ext (constMul_zero _)
    rw [hsub, zero_mul] at h0; exact h0
  have h1 := hjoin c ⟨ContinuousMap.const X 0, A.const_mem 0⟩
  have hsup : ContinuousMap.const X c ⊔ ContinuousMap.const X (0 : I) =
      ContinuousMap.const X c := by
    rw [const_sup_const, sup_eq_left.mpr nonneg']
  have hsub : (⟨ContinuousMap.const X c ⊔ ContinuousMap.const X 0,
      A.const_sup_mem c (A.const_mem 0)⟩ : A) = ⟨ContinuousMap.const X c, A.const_mem c⟩ :=
    Subtype.ext hsup
  rw [hsub, hz, sup_eq_left.mpr nonneg'] at h1; exact h1

private lemma map_one_of_supMul {X : Type*} [TopologicalSpace X]
    {A : SupMulSubspace X} {μ : A → I}
    (hmul : ∀ (c : I) (ψ : A), μ ⟨constMul c ψ, A.constMul_mem c ψ.2⟩ = c * μ ψ)
    (hjoin : ∀ (c : I) (ψ : A),
      μ ⟨ContinuousMap.const X c ⊔ ψ, A.const_sup_mem c ψ.2⟩ = c ⊔ μ ψ) :
    μ ⟨1, A.one_mem⟩ = 1 := map_const_of_supMul hmul hjoin 1

private lemma nonempty_of_supMul {X : Type*} [TopologicalSpace X]
    {A : SupMulSubspace X} {μ : A → I}
    (hmul : ∀ (c : I) (ψ : A), μ ⟨constMul c ψ, A.constMul_mem c ψ.2⟩ = c * μ ψ)
    (hjoin : ∀ (c : I) (ψ : A),
      μ ⟨ContinuousMap.const X c ⊔ ψ, A.const_sup_mem c ψ.2⟩ = c ⊔ μ ψ) :
    Nonempty X := by
  by_contra hne; rw [not_nonempty_iff] at hne
  have h01 : (⟨ContinuousMap.const X 0, A.const_mem 0⟩ : A) =
      ⟨ContinuousMap.const X 1, A.const_mem 1⟩ := Subtype.ext (by ext x; exact isEmptyElim x)
  have h0 := map_const_of_supMul hmul hjoin 0
  rw [h01, map_const_of_supMul hmul hjoin 1] at h0
  exact zero_ne_one h0.symm

private def extValSet {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) : Set ℝ :=
  {r : ℝ | ∃ (c : I) (ψ : E.subspace), 0 < (c : ℝ) ∧ constMul c φ ≤ ψ ∧
    r = (E.toFun ψ : ℝ) / c}

private lemma extValSet_nonempty {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) : (extValSet E φ).Nonempty := by
  refine ⟨1, 1, ⟨1, E.subspace.one_mem⟩, zero_lt_one, ?_, ?_⟩
  · rw [constMul_one]; exact fun _ ↦ le_one'
  · rw [map_one_of_supMul E.mul_hom E.join_hom]; norm_num

private lemma extValSet_bddBelow {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) : BddBelow (extValSet E φ) :=
  ⟨0, fun _ ⟨_, _, hc, _, hr⟩ ↦ hr ▸ div_nonneg (nonneg _) hc.le⟩

private noncomputable def extVal {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) : I :=
  ⟨sInf (extValSet E φ),
    le_csInf (extValSet_nonempty E φ) (fun _ ⟨_, _, hc, _, hr⟩ ↦ hr ▸ div_nonneg (nonneg _) hc.le),
    csInf_le (extValSet_bddBelow E φ) ⟨1, ⟨1, E.subspace.one_mem⟩, zero_lt_one,
      by rw [constMul_one]; exact fun _ ↦ le_one',
      by rw [map_one_of_supMul E.mul_hom E.join_hom]; norm_num⟩⟩

private lemma mul_extVal_le {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) {c : I} {ψ : E.subspace}
    (hle : constMul c φ ≤ ψ) : c * extVal E φ ≤ E.toFun ψ := by
  rcases eq_or_lt_of_le (nonneg' (t := c)) with hc0 | hcpos
  · rw [← hc0, zero_mul]; exact nonneg'
  · have hc_real : 0 < (c : ℝ) := hcpos
    have hinf : (extVal E φ : ℝ) ≤ (E.toFun ψ : ℝ) / c :=
      csInf_le (extValSet_bddBelow E φ) ⟨c, ψ, hc_real, hle, rfl⟩
    rw [← Subtype.coe_le_coe]
    change (c : ℝ) * (extVal E φ : ℝ) ≤ E.toFun ψ
    rw [mul_comm]; exact (le_div_iff₀ hc_real).mp hinf

private lemma adjoinStep_mono_gen {X : Type*} [TopologicalSpace X] [Nonempty X]
    (E : SupMulExtension X) (φ : C(X, I)) {d₁ c₁ d₂ c₂ : I}
    (hle : ContinuousMap.const X d₁ ⊔ constMul c₁ φ ≤
      ContinuousMap.const X d₂ ⊔ constMul c₂ φ) :
    d₁ ⊔ (c₁ * extVal E φ) ≤ d₂ ⊔ (c₂ * extVal E φ) := by
  refine sup_le ?_ ?_
  · rcases le_or_gt d₁ d₂ with hd | hd
    · exact hd.trans le_sup_left
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      have hd₁_le : ∀ x : X, d₁ ≤ c₂ * φ x :=
        fun x ↦ (le_sup_iff.mp (le_sup_left.trans (hle x))).resolve_left hd.not_ge
      have hc₂_pos : 0 < (c₂ : ℝ) := lt_of_le_of_lt (nonneg d₂)
        (hd.trans_le ((hd₁_le x₀ : (d₁ : ℝ) ≤ c₂ * φ x₀).trans
          (mul_le_of_le_one_right (nonneg c₂) (le_one _))))
      have hdiv_le : (d₁ : ℝ) / c₂ ≤ (extVal E φ : ℝ) := by
        refine le_csInf (extValSet_nonempty E φ) ?_
        rintro _ ⟨s, ξ, hs_pos, hφξ, rfl⟩
        rw [div_le_div_iff₀ hc₂_pos hs_pos]
        have hfun : (⟨ContinuousMap.const X (s * d₁), E.subspace.const_mem (s * d₁)⟩ :
            E.subspace) ≤ ⟨constMul c₂ ξ, E.subspace.constMul_mem c₂ ξ.2⟩ := fun x ↦ by
          change (s : ℝ) * d₁ ≤ c₂ * ((ξ : C(X, I)) x)
          calc (s : ℝ) * d₁ ≤ s * (c₂ * φ x) := mul_le_mul_of_nonneg_left (hd₁_le x) (nonneg s)
            _ = c₂ * (s * φ x) := by ring
            _ ≤ c₂ * ((ξ : C(X, I)) x) := mul_le_mul_of_nonneg_left (hφξ x) (nonneg c₂)
        have hm := E.mono hfun
        rw [map_const_of_supMul E.mul_hom E.join_hom, E.mul_hom] at hm
        change (s : ℝ) * d₁ ≤ c₂ * E.toFun ξ at hm
        linarith
      exact le_sup_of_le_right (by rw [mul_comm]; exact (div_le_iff₀ hc₂_pos).mp hdiv_le)
  · rcases le_or_gt c₁ c₂ with hc | hc
    · exact le_sup_of_le_right (mul_le_mul_of_nonneg_right hc (nonneg _))
    · have hle_const : constMul c₁ φ ≤
          (⟨ContinuousMap.const X d₂, E.subspace.const_mem d₂⟩ : E.subspace) := fun x ↦ by
        rcases eq_or_lt_of_le (nonneg' (t := φ x)) with h0 | hpos
        · change (c₁ : ℝ) * φ x ≤ d₂
          have h0r : (φ x : ℝ) = 0 := Subtype.coe_inj.mpr h0.symm
          rw [h0r, mul_zero]; exact nonneg d₂
        · exact (le_sup_iff.mp (le_sup_right.trans (hle x))).resolve_right
            (mul_lt_mul_of_pos_right hc (Subtype.coe_lt_coe.mpr hpos)).not_ge
      have hbound := mul_extVal_le E φ hle_const
      rw [map_const_of_supMul E.mul_hom E.join_hom] at hbound
      exact hbound.trans le_sup_left

private lemma adjoinStep_mono_left {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) {d c : I} {ψ : E.subspace}
    (hle : ContinuousMap.const X d ⊔ constMul c φ ≤ ψ) :
    d ⊔ (c * extVal E φ) ≤ E.toFun ψ := by
  refine sup_le ?_ (mul_extVal_le E φ (le_sup_right.trans hle))
  have hm := E.mono (φ := ⟨ContinuousMap.const X d, E.subspace.const_mem d⟩) (ψ := ψ)
    (le_sup_left.trans hle)
  rwa [map_const_of_supMul E.mul_hom E.join_hom] at hm

private lemma adjoinStep_mono_right {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) {ψ : E.subspace} {d c : I}
    (hle : (ψ : C(X, I)) ≤ ContinuousMap.const X d ⊔ constMul c φ) :
    E.toFun ψ ≤ d ⊔ (c * extVal E φ) := by
  rcases eq_or_lt_of_le (nonneg' (t := c)) with hc0 | hcpos
  · have hψd : ψ ≤ (⟨ContinuousMap.const X d, E.subspace.const_mem d⟩ : E.subspace) := fun x ↦ by
      have hx := hle x
      change ((ψ : C(X, I)) x) ≤ d ⊔ (c * φ x) at hx
      rwa [← hc0, zero_mul, sup_eq_left.mpr nonneg'] at hx
    have hm := E.mono hψd
    rw [map_const_of_supMul E.mul_hom E.join_hom] at hm
    simpa [← hc0] using hm
  · by_contra! hlt
    have hd_lt : d < E.toFun ψ := le_sup_left.trans_lt hlt
    have hc_real : 0 < (c : ℝ) := hcpos
    have hinf_lt : (extVal E φ : ℝ) < (E.toFun ψ : ℝ) / c :=
      (lt_div_iff₀ hc_real).mpr (by rw [mul_comm]; exact le_sup_right.trans_lt hlt)
    obtain ⟨_, ⟨s, ξ, hs_pos, hφξ, rfl⟩, hratio⟩ :=
      (csInf_lt_iff (extValSet_bddBelow E φ) (extValSet_nonempty E φ)).mp hinf_lt
    rcases le_or_gt s c with hsc | hcs
    · let q : I := ⟨(s : ℝ) / c, div_nonneg hs_pos.le hc_real.le, (div_le_one hc_real).mpr hsc⟩
      have hq_pos : 0 < (q : ℝ) := div_pos hs_pos hc_real
      let ψ' : E.subspace := ⟨constMul q ψ, E.subspace.constMul_mem q ψ.2⟩
      have hμψ' : (E.toFun ψ' : ℝ) = (s : ℝ) / c * E.toFun ψ := by rw [E.mul_hom]; rfl
      have hξ_lt : E.toFun ξ < E.toFun ψ' := by
        rw [← Subtype.coe_lt_coe, hμψ']
        have hmul := mul_lt_mul_of_pos_right hratio hs_pos
        rw [div_mul_cancel₀ _ hs_pos.ne'] at hmul
        linarith [show (E.toFun ψ : ℝ) / c * s = s / c * E.toFun ψ by ring]
      have hqd_lt : q * d < E.toFun ψ' := by
        rw [← Subtype.coe_lt_coe, E.mul_hom]; exact mul_lt_mul_of_pos_left hd_lt hq_pos
      let comb : E.subspace :=
        ⟨ContinuousMap.const X (q * d) ⊔ ξ, E.subspace.const_sup_mem (q * d) ξ.2⟩
      have hsup_lt : E.toFun comb < E.toFun ψ' := by
        rw [E.join_hom]; exact sup_lt_iff.mpr ⟨hqd_lt, hξ_lt⟩
      have hle' : ψ' ≤ comb := fun x ↦ by
        change (q : ℝ) * ((ψ : C(X, I)) x) ≤ max (q * d : ℝ) ((ξ : C(X, I)) x)
        have hqx : (q : ℝ) * ((ψ : C(X, I)) x) ≤ q * max (d : ℝ) (c * φ x) :=
          mul_le_mul_of_nonneg_left (hle x) hq_pos.le
        rw [mul_max_of_nonneg _ _ hq_pos.le] at hqx
        have hqc : (q : ℝ) * (c * φ x) ≤ (ξ : C(X, I)) x := calc
          (q : ℝ) * (c * φ x) = ((s : ℝ) / c * c) * φ x := by dsimp [q]; ring
          _ = (s : ℝ) * φ x := by rw [div_mul_cancel₀ _ hc_real.ne']
          _ ≤ (ξ : C(X, I)) x := hφξ x
        exact hqx.trans (max_le_max le_rfl hqc)
      exact (E.mono hle').not_gt hsup_lt
    · let q : I := ⟨(c : ℝ) / s, div_nonneg hc_real.le hs_pos.le,
        (div_le_one hs_pos).mpr hcs.le⟩
      let ξ' : E.subspace := ⟨constMul q ξ, E.subspace.constMul_mem q ξ.2⟩
      have hμξ' : (E.toFun ξ' : ℝ) = (c : ℝ) / s * E.toFun ξ := by rw [E.mul_hom]; rfl
      have hξ'_lt : E.toFun ξ' < E.toFun ψ := by
        rw [← Subtype.coe_lt_coe, hμξ']
        have hmul := mul_lt_mul_of_pos_right hratio hc_real
        rw [div_mul_cancel₀ _ hc_real.ne'] at hmul
        linarith [show (E.toFun ξ : ℝ) / s * c = c / s * E.toFun ξ by ring]
      let comb : E.subspace := ⟨ContinuousMap.const X d ⊔ ξ', E.subspace.const_sup_mem d ξ'.2⟩
      have hsup_lt : E.toFun comb < E.toFun ψ := by
        rw [E.join_hom]; exact sup_lt_iff.mpr ⟨hd_lt, hξ'_lt⟩
      have hle' : ψ ≤ comb := fun x ↦ by
        change ((ψ : C(X, I)) x : ℝ) ≤ max (d : ℝ) (q * ((ξ : C(X, I)) x))
        have hlex : ((ψ : C(X, I)) x : ℝ) ≤ max (d : ℝ) (c * φ x) := hle x
        have hcφ : (c : ℝ) * φ x ≤ q * ((ξ : C(X, I)) x) := calc
          (c : ℝ) * φ x = ((c : ℝ) / s * s) * φ x := by rw [div_mul_cancel₀ _ hs_pos.ne']
          _ = q * ((s : ℝ) * φ x) := by dsimp [q]; ring
          _ ≤ q * ((ξ : C(X, I)) x) := mul_le_mul_of_nonneg_left (hφξ x) (nonneg q)
        exact hlex.trans (max_le_max le_rfl hcφ)
      exact (E.mono hle').not_gt hsup_lt

private noncomputable def adjoinFun {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) (f : E.subspace.adjoin φ) : I := by
  classical
  exact if hf : (f : C(X, I)) ∈ E.subspace then E.toFun ⟨f, hf⟩
  else
    (f.2.resolve_right hf).choose ⊔ ((f.2.resolve_right hf).choose_spec.choose * extVal E φ)

private lemma adjoinFun_of_mem {X : Type*} [TopologicalSpace X]
    (E : SupMulExtension X) (φ : C(X, I)) (f : E.subspace.adjoin φ)
    (hf : (f : C(X, I)) ∈ E.subspace) : adjoinFun E φ f = E.toFun ⟨f, hf⟩ := by
  classical dsimp only [adjoinFun]; split_ifs; rfl

private lemma adjoinFun_eq_const_sup_constMul {X : Type*} [TopologicalSpace X] [Nonempty X]
    (E : SupMulExtension X) (φ : C(X, I)) (f : E.subspace.adjoin φ) {d c : I}
    (hf : (f : C(X, I)) = ContinuousMap.const X d ⊔ constMul c φ) :
    adjoinFun E φ f = d ⊔ (c * extVal E φ) := by
  classical
  by_cases hmem : (f : C(X, I)) ∈ E.subspace
  · rw [adjoinFun_of_mem E φ f hmem]
    exact le_antisymm (adjoinStep_mono_right E φ hf.le) (adjoinStep_mono_left E φ hf.symm.le)
  · dsimp only [adjoinFun]; split_ifs
    have heq : ContinuousMap.const X (f.2.resolve_right hmem).choose ⊔
        constMul (f.2.resolve_right hmem).choose_spec.choose φ =
        ContinuousMap.const X d ⊔ constMul c φ :=
      (f.2.resolve_right hmem).choose_spec.choose_spec.symm.trans hf
    exact le_antisymm (adjoinStep_mono_gen E φ heq.le) (adjoinStep_mono_gen E φ heq.symm.le)

private noncomputable def adjoinExtension {X : Type*} [TopologicalSpace X] [Nonempty X]
    (E : SupMulExtension X) (φ : C(X, I)) : SupMulExtension X where
  subspace := E.subspace.adjoin φ
  toFun := adjoinFun E φ
  mono f₁ f₂ hle := by
    rcases f₁.2 with ⟨d₁, c₁, hf₁⟩ | hf₁
    · rw [adjoinFun_eq_const_sup_constMul E φ f₁ hf₁]
      rcases f₂.2 with ⟨d₂, c₂, hf₂⟩ | hf₂
      · rw [adjoinFun_eq_const_sup_constMul E φ f₂ hf₂]
        exact adjoinStep_mono_gen E φ (hf₁ ▸ hf₂ ▸ hle)
      · rw [adjoinFun_of_mem E φ f₂ hf₂]
        exact adjoinStep_mono_left E φ (ψ := ⟨f₂, hf₂⟩) (hf₁ ▸ hle)
    · rw [adjoinFun_of_mem E φ f₁ hf₁]
      rcases f₂.2 with ⟨d₂, c₂, hf₂⟩ | hf₂
      · rw [adjoinFun_eq_const_sup_constMul E φ f₂ hf₂]
        exact adjoinStep_mono_right E φ (ψ := ⟨f₁, hf₁⟩) (hf₂ ▸ hle)
      · rw [adjoinFun_of_mem E φ f₂ hf₂]
        exact E.mono (φ := ⟨f₁, hf₁⟩) (ψ := ⟨f₂, hf₂⟩) hle
  mul_hom c₀ ψ := by
    let ψ' : E.subspace.adjoin φ :=
      ⟨constMul c₀ ψ, (E.subspace.adjoin φ).constMul_mem c₀ ψ.2⟩
    rcases ψ.2 with ⟨d, c, hψ⟩ | hψ
    · have hψ' : (ψ' : C(X, I)) = ContinuousMap.const X (c₀ * d) ⊔ constMul (c₀ * c) φ := by
        change constMul c₀ (ψ : C(X, I)) = _
        rw [hψ, constMul_sup, constMul_const, constMul_assoc]
      rw [adjoinFun_eq_const_sup_constMul E φ ψ' hψ', adjoinFun_eq_const_sup_constMul E φ ψ hψ]
      apply Subtype.ext
      change max ((c₀ : ℝ) * d) ((c₀ * c) * extVal E φ) = c₀ * max (d : ℝ) (c * extVal E φ)
      rw [mul_max_of_nonneg _ _ (nonneg c₀), mul_assoc]
    · rw [adjoinFun_of_mem E φ ψ' (E.subspace.constMul_mem c₀ hψ), adjoinFun_of_mem E φ ψ hψ]
      exact E.mul_hom c₀ ⟨ψ, hψ⟩
  join_hom c₀ ψ := by
    let ψ' : E.subspace.adjoin φ :=
      ⟨ContinuousMap.const X c₀ ⊔ ψ, (E.subspace.adjoin φ).const_sup_mem c₀ ψ.2⟩
    rcases ψ.2 with ⟨d, c, hψ⟩ | hψ
    · have hψ' : (ψ' : C(X, I)) = ContinuousMap.const X (c₀ ⊔ d) ⊔ constMul c φ := by
        change ContinuousMap.const X c₀ ⊔ ψ = _
        rw [hψ, ← sup_assoc, const_sup_const]
      rw [adjoinFun_eq_const_sup_constMul E φ ψ' hψ',
        adjoinFun_eq_const_sup_constMul E φ ψ hψ, sup_assoc]
    · rw [adjoinFun_of_mem E φ ψ' (E.subspace.const_sup_mem c₀ hψ), adjoinFun_of_mem E φ ψ hψ]
      exact E.join_hom c₀ ⟨ψ, hψ⟩

private lemma le_adjoinExtension {X : Type*} [TopologicalSpace X] [Nonempty X]
    (E : SupMulExtension X) (φ : C(X, I)) : E ≤ adjoinExtension E φ :=
  ⟨E.subspace.le_adjoin φ,
    fun ψ hψ ↦ adjoinFun_of_mem E φ ⟨ψ, E.subspace.mem_adjoin_of_mem hψ⟩ hψ⟩

private noncomputable def chainUpperBound {X : Type*} [TopologicalSpace X]
    (c : Set (SupMulExtension X)) (hc : IsChain (· ≤ ·) c) (hc_ne : c.Nonempty) :
    SupMulExtension X := by
  classical
  let B : SupMulSubspace X :=
    { carrier := ⋃ E ∈ c, (E.subspace : Set C(X, I))
      const_mem' := fun a ↦ let ⟨E, hEc⟩ := hc_ne; mem_biUnion hEc (E.subspace.const_mem a)
      const_sup_mem' := fun a _ hψ ↦ by
        rcases mem_iUnion₂.mp hψ with ⟨E, hEc, hψE⟩
        exact mem_biUnion hEc (E.subspace.const_sup_mem a hψE)
      constMul_mem' := fun a _ hψ ↦ by
        rcases mem_iUnion₂.mp hψ with ⟨E, hEc, hψE⟩
        exact mem_biUnion hEc (E.subspace.constMul_mem a hψE) }
  let f : B → I := fun ψ ↦
    (mem_iUnion₂.mp ψ.2).choose.toFun ⟨ψ, (mem_iUnion₂.mp ψ.2).choose_spec.2⟩
  have hf_eq : ∀ (E : SupMulExtension X) (_ : E ∈ c) (ψ : B) (hψE : (ψ : C(X, I)) ∈ E.subspace),
      f ψ = E.toFun ⟨ψ, hψE⟩ := by
    intro E hEc ψ hψE
    dsimp only [f]
    rcases hc.total (mem_iUnion₂.mp ψ.2).choose_spec.1 hEc with hle | hle
    · exact (supMulExtension_le_apply hle (mem_iUnion₂.mp ψ.2).choose_spec.2).symm
    · exact supMulExtension_le_apply hle hψE
  refine ⟨B, f, ?_, ?_, ?_⟩
  · intro ψ₁ ψ₂ hle
    rcases mem_iUnion₂.mp ψ₁.2 with ⟨E₁, hE₁c, hψ₁E⟩
    rcases mem_iUnion₂.mp ψ₂.2 with ⟨E₂, hE₂c, hψ₂E⟩
    rcases hc.total hE₁c hE₂c with hE₁₂ | hE₂₁
    · rw [hf_eq E₂ hE₂c ψ₁ (supMulExtension_le_subspace hE₁₂ hψ₁E), hf_eq E₂ hE₂c ψ₂ hψ₂E]
      exact E₂.mono hle
    · rw [hf_eq E₁ hE₁c ψ₁ hψ₁E, hf_eq E₁ hE₁c ψ₂ (supMulExtension_le_subspace hE₂₁ hψ₂E)]
      exact E₁.mono hle
  · intro a ψ
    rcases mem_iUnion₂.mp ψ.2 with ⟨E, hEc, hψE⟩
    rw [hf_eq E hEc ⟨constMul a ψ, B.constMul_mem a ψ.2⟩ (E.subspace.constMul_mem a hψE),
      hf_eq E hEc ψ hψE]
    exact E.mul_hom a ⟨ψ, hψE⟩
  · intro a ψ
    rcases mem_iUnion₂.mp ψ.2 with ⟨E, hEc, hψE⟩
    rw [hf_eq E hEc ⟨ContinuousMap.const X a ⊔ ψ, B.const_sup_mem a ψ.2⟩
        (E.subspace.const_sup_mem a hψE), hf_eq E hEc ψ hψE]
    exact E.join_hom a ⟨ψ, hψE⟩

private lemma le_chainUpperBound {X : Type*} [TopologicalSpace X]
    (c : Set (SupMulExtension X)) (hc : IsChain (· ≤ ·) c) (hc_ne : c.Nonempty)
    {z : SupMulExtension X} (hz : z ∈ c) : z ≤ chainUpperBound c hc hc_ne := by
  refine ⟨fun φ hφ ↦ mem_biUnion hz hφ, fun φ hφ ↦ ?_⟩
  dsimp only [chainUpperBound]
  have hmem : φ ∈ ⋃ E ∈ c, (E.subspace : Set C(X, I)) := mem_biUnion hz hφ
  rcases hc.total (mem_iUnion₂.mp hmem).choose_spec.1 hz with hle | hle
  · exact (supMulExtension_le_apply hle (mem_iUnion₂.mp hmem).choose_spec.2).symm
  · exact supMulExtension_le_apply hle hφ

/-- Idempotent Hahn–Banach extension theorem: every monotone, $\cdot$-homogeneous, and
$\vee$-homogeneous functional $\mu : A \to [0, 1]$ on a $(\vee, \cdot)$-subspace $A \subseteq
C(X, I)$ extends to a monotone, $\cdot$-homogeneous, and $\vee$-homogeneous functional
$\mu_1 : C(X, I) \to [0, 1]$. -/
theorem exists_extension_supMulSubspace {X : Type*} [TopologicalSpace X]
    (A : SupMulSubspace X) (μ : A → I)
    (hmono : ∀ ⦃φ ψ : A⦄, (φ : C(X, I)) ≤ ψ → μ φ ≤ μ ψ)
    (hmul : ∀ (c : I) (ψ : A), μ ⟨constMul c ψ, A.constMul_mem c ψ.2⟩ = c * μ ψ)
    (hjoin : ∀ (c : I) (ψ : A),
      μ ⟨ContinuousMap.const X c ⊔ ψ, A.const_sup_mem c ψ.2⟩ = c ⊔ μ ψ) :
    ∃ μ₁ : C(X, I) → I,
      Monotone μ₁ ∧ IsMulHomogeneous μ₁ ∧ IsJoinHomogeneous μ₁ ∧ ∀ ψ : A, μ₁ ψ = μ ψ := by
  have : Nonempty X := nonempty_of_supMul hmul hjoin
  let E₀ : SupMulExtension X := ⟨A, μ, hmono, hmul, hjoin⟩
  let S : Set (SupMulExtension X) := {E | E₀ ≤ E}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc
    rcases c.eq_empty_or_nonempty with rfl | hc_ne
    · exact ⟨E₀, (le_rfl : E₀ ≤ E₀), fun _ hz ↦ False.elim hz⟩
    · let ub := chainUpperBound c hc hc_ne
      have hub_ge : ∀ z ∈ c, z ≤ ub := fun z hz ↦ le_chainUpperBound c hc hc_ne hz
      rcases hc_ne with ⟨E₁, hE₁c⟩
      exact ⟨ub, (hcS hE₁c).trans (hub_ge E₁ hE₁c), hub_ge⟩
  obtain ⟨M, hE₀M, hMmax⟩ := zorn_le₀ S hchain
  have hfull : ∀ φ : C(X, I), φ ∈ M.subspace := by
    intro φ; by_contra hnot
    let M' := adjoinExtension M φ
    have hMM' : M ≤ M' := le_adjoinExtension M φ
    exact hnot (supMulExtension_le_subspace (hMmax (hE₀M.trans hMM') hMM')
      (M.subspace.mem_adjoin φ))
  refine ⟨fun φ ↦ M.toFun ⟨φ, hfull φ⟩, fun _ _ hφψ ↦ M.mono hφψ,
    fun c φ ↦ M.mul_hom c ⟨φ, hfull φ⟩, fun c φ ↦ M.join_hom c ⟨φ, hfull φ⟩,
    fun ψ ↦ supMulExtension_le_apply hE₀M ψ.2⟩

/-- Characterization of $\mathcal{T}_1^\cdot(X)$ in terms of monotonicity, $\vee$-homogeneity,
and $\cdot$-homogeneity. -/
lemma inClassT1_product_iff {X : Type*} [TopologicalSpace X] {μ : C(X, I) → I} :
    InClassT1 TNorm.product TNorm.continuous_product μ ↔
      Monotone μ ∧ IsJoinHomogeneous μ ∧ IsMulHomogeneous μ := by
  rw [inClassT1_iff, isTHomogeneous_product_iff]

/-- Extension theorem stated directly in terms of membership in $\mathcal{T}_1^\cdot(X)$. -/
theorem exists_inClassT1_extension_supMulSubspace {X : Type*} [TopologicalSpace X]
    (A : SupMulSubspace X) (μ : A → I)
    (hmono : ∀ ⦃φ ψ : A⦄, (φ : C(X, I)) ≤ ψ → μ φ ≤ μ ψ)
    (hmul : ∀ (c : I) (ψ : A), μ ⟨constMul c ψ, A.constMul_mem c ψ.2⟩ = c * μ ψ)
    (hjoin : ∀ (c : I) (ψ : A),
      μ ⟨ContinuousMap.const X c ⊔ ψ, A.const_sup_mem c ψ.2⟩ = c ⊔ μ ψ) :
    ∃ μ₁ : C(X, I) → I,
      InClassT1 TNorm.product TNorm.continuous_product μ₁ ∧ ∀ ψ : A, μ₁ ψ = μ ψ := by
  obtain ⟨μ₁, hmo, hmu, hjo, hext⟩ := exists_extension_supMulSubspace A μ hmono hmul hjoin
  exact ⟨μ₁, inClassT1_product_iff.mpr ⟨hmo, hjo, hmu⟩, hext⟩

end HahnBanachExtension

/-! ### Non-vacuity witness on `unitInterval` -/

section NonVacuity

private def constSubspace (X : Type*) [TopologicalSpace X] : SupMulSubspace X where
  carrier := {f : C(X, I) | ∃ c : I, f = ContinuousMap.const X c}
  const_mem' c := ⟨c, rfl⟩
  const_sup_mem' c₀ _ := by rintro ⟨c, rfl⟩; exact ⟨c₀ ⊔ c, (const_sup_const c₀ c).symm⟩
  constMul_mem' c₀ _ := by rintro ⟨c, rfl⟩; exact ⟨c₀ * c, (constMul_const c₀ c).symm⟩

/-- Concrete non-vacuity witness on `unitInterval` for `exists_extension_supMulSubspace`:
adjoining `ContinuousMap.id I` to the constant subspace yields a nontrivial proper
$(\vee, \cdot)$-subspace of $C(I, I)$ on which evaluation at $1$ is monotone, $\cdot$-homogeneous,
and $\vee$-homogeneous and admits an extension to $C(I, I)$. -/
theorem exists_extension_supMulSubspace_witness_unitInterval :
    ∃ (A : SupMulSubspace I) (μ : A → I),
      Nontrivial A ∧
      (∃ f : C(I, I), f ∉ A) ∧
      (∀ ⦃φ ψ : A⦄, (φ : C(I, I)) ≤ ψ → μ φ ≤ μ ψ) ∧
      (∀ (c : I) (ψ : A), μ ⟨constMul c ψ, A.constMul_mem c ψ.2⟩ = c * μ ψ) ∧
      (∀ (c : I) (ψ : A),
        μ ⟨ContinuousMap.const I c ⊔ ψ, A.const_sup_mem c ψ.2⟩ = c ⊔ μ ψ) ∧
      (∃ φ₁ φ₂ : A, μ φ₁ ≠ μ φ₂) ∧
      (∃ μ₁ : C(I, I) → I,
        Monotone μ₁ ∧ IsMulHomogeneous μ₁ ∧ IsJoinHomogeneous μ₁ ∧ ∀ ψ : A, μ₁ ψ = μ ψ) := by
  let A : SupMulSubspace I := (constSubspace I).adjoin (ContinuousMap.id I)
  let μ : A → I := fun ψ ↦ (ψ : C(I, I)) 1
  have hmono : ∀ ⦃φ ψ : A⦄, (φ : C(I, I)) ≤ ψ → μ φ ≤ μ ψ := fun _ _ h ↦ h 1
  have hmul : ∀ (c : I) (ψ : A), μ ⟨constMul c ψ, A.constMul_mem c ψ.2⟩ = c * μ ψ :=
    fun _ _ ↦ rfl
  have hjoin : ∀ (c : I) (ψ : A),
      μ ⟨ContinuousMap.const I c ⊔ ψ, A.const_sup_mem c ψ.2⟩ = c ⊔ μ ψ :=
    fun _ _ ↦ rfl
  have hid : ContinuousMap.id I ∈ A := (constSubspace I).mem_adjoin (ContinuousMap.id I)
  have hnt : Nontrivial A := ⟨⟨⟨ContinuousMap.const I 0, A.const_mem 0⟩,
    ⟨ContinuousMap.id I, hid⟩, fun h ↦ zero_ne_one (DFunLike.congr_fun (congrArg Subtype.val h) 1)⟩⟩
  let g : C(I, I) := ⟨fun x ↦ ⟨1 - x, sub_nonneg.mpr (le_one x), sub_le_self 1 (nonneg x)⟩,
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _⟩
  have hg : g ∉ A := by
    rw [SupMulSubspace.mem_adjoin_iff]
    rintro (⟨d, c, h⟩ | ⟨d, h⟩)
    · have h1 := DFunLike.congr_fun h 1
      have h0 := DFunLike.congr_fun h 0
      dsimp only [g] at h1 h0
      simp only [ContinuousMap.coe_mk, ContinuousMap.sup_apply, ContinuousMap.const_apply,
        constMul_apply, ContinuousMap.id_apply, mul_one, mul_zero] at h1 h0
      have hg1 : (⟨1 - ((1 : I) : ℝ), sub_nonneg.mpr (le_one _),
          sub_le_self 1 (nonneg _)⟩ : I) = 0 := Subtype.ext (by simp)
      have hg0 : (⟨1 - ((0 : I) : ℝ), sub_nonneg.mpr (le_one _),
          sub_le_self 1 (nonneg _)⟩ : I) = 1 := Subtype.ext (by simp)
      rw [hg1] at h1; rw [hg0] at h0
      have hd0 : d = 0 := le_antisymm (le_sup_left.trans h1.symm.le) nonneg'
      rw [hd0, sup_idem] at h0
      exact one_ne_zero h0
    · have h1 := congrArg Subtype.val (DFunLike.congr_fun h 1)
      have h0 := congrArg Subtype.val (DFunLike.congr_fun h 0)
      dsimp only [g] at h1 h0
      simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, Set.Icc.coe_one,
        Set.Icc.coe_zero, sub_self, sub_zero] at h1 h0
      exact one_ne_zero (h0.trans h1.symm)
  exact ⟨A, μ, hnt, ⟨g, hg⟩, hmono, hmul, hjoin,
    ⟨⟨ContinuousMap.const I 0, A.const_mem 0⟩, ⟨ContinuousMap.id I, hid⟩, zero_ne_one⟩,
    exists_extension_supMulSubspace A μ hmono hmul hjoin⟩

end NonVacuity

end Papers.arxiv_2208_07152
