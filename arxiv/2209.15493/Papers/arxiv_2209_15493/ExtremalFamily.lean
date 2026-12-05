module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Goorevitch, Ron Holzman, "Rainbow
   triangles in families of triangles", arXiv:2209.15493, https://arxiv.org/abs/2209.15493.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15493.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Isomorphisms and the Extremal Family $\mathcal{T}^*_n$

Formalization of triangle-family isomorphisms and the extremal rainbow-triangle-free family
$\mathcal{T}^*_n$ from Goorevitch and Holzman, *Rainbow triangles in families of triangles*
(`arXiv:2209.15493`, Sections 1 and 2).

## Main declarations

* `Papers.arxiv_2209_15493.TriangleFamilyIso`: vertex bijections preserving triangle
  membership (`refl`, `symm`, `trans`, `card_eq`, `isRainbowTriangleFree_iff`).
* `Papers.arxiv_2209_15493.IsExtremalFamily`: structural characterization of families
  consisting of `n / 4` disjoint pairs in `B` joined to every vertex of `A` (`#A = #B = n / 2`),
  proved triangle-forming, rainbow-triangle-free, of cardinality `n^2 / 8` (with `4 ∣ n`), and
  preserved under `TriangleFamilyIso`.
* `Papers.arxiv_2209_15493.extremalFamily`: canonical realization $\mathcal{T}^*_n$ on `Fin n`
  for `4 ∣ n`, together with `isExtremalFamily_iff_nonempty_iso`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.15493`):
* Section 1 & Figure 1 (`main.tex:81-91`): `extremalFamily`,
  `card_extremalFamily`, `isRainbowTriangleFree_extremalFamily`.
* Section 2 (`main.tex:171, 174-177`): `IsExtremalFamily`, `TriangleFamilyIso`,
  `IsExtremalFamily.four_dvd_card`, `isExtremalFamily_iff_nonempty_iso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_15493

open Finset

/-- An isomorphism between two families of triangles `𝒯₁` on `V` and `𝒯₂` on `W` is a vertex
bijection `V ≃ W` preserving triangle membership. -/
structure TriangleFamilyIso {V W : Type*} (𝒯₁ : Finset (Finset V))
    (𝒯₂ : Finset (Finset W)) extends V ≃ W where
  /-- A triangle `t` belongs to `𝒯₁` if and only if its image under `toEquiv` belongs to `𝒯₂`. -/
  map_mem_iff' : ∀ t : Finset V, t ∈ 𝒯₁ ↔ t.map toEquiv.toEmbedding ∈ 𝒯₂

namespace TriangleFamilyIso

/-- Identity isomorphism of a triangle family. -/
def refl {V : Type*} (𝒯 : Finset (Finset V)) : TriangleFamilyIso 𝒯 𝒯 where
  toEquiv := Equiv.refl V
  map_mem_iff' t := by simp

/-- Inverse of a triangle-family isomorphism. -/
def symm {V W : Type*} {𝒯₁ : Finset (Finset V)} {𝒯₂ : Finset (Finset W)}
    (e : TriangleFamilyIso 𝒯₁ 𝒯₂) : TriangleFamilyIso 𝒯₂ 𝒯₁ where
  toEquiv := e.toEquiv.symm
  map_mem_iff' t := by
    rw [e.map_mem_iff' (t.map e.toEquiv.symm.toEmbedding)]
    simp [Finset.map_map]

/-- Composition of triangle-family isomorphisms. -/
def trans {V W U : Type*} {𝒯₁ : Finset (Finset V)} {𝒯₂ : Finset (Finset W)}
    {𝒯₃ : Finset (Finset U)} (e₁ : TriangleFamilyIso 𝒯₁ 𝒯₂)
    (e₂ : TriangleFamilyIso 𝒯₂ 𝒯₃) : TriangleFamilyIso 𝒯₁ 𝒯₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mem_iff' t := by
    rw [e₁.map_mem_iff', e₂.map_mem_iff']
    simp [Finset.map_map]

/-- Applying the underlying bijection of `e : TriangleFamilyIso 𝒯₁ 𝒯₂` to a vertex. -/
instance {V W : Type*} {𝒯₁ : Finset (Finset V)} {𝒯₂ : Finset (Finset W)} :
    CoeFun (TriangleFamilyIso 𝒯₁ 𝒯₂) (fun _ ↦ V → W) :=
  ⟨fun e ↦ e.toEquiv⟩

@[simp]
theorem map_mem_iff {V W : Type*} {𝒯₁ : Finset (Finset V)} {𝒯₂ : Finset (Finset W)}
    (e : TriangleFamilyIso 𝒯₁ 𝒯₂) (t : Finset V) :
    t.map e.toEquiv.toEmbedding ∈ 𝒯₂ ↔ t ∈ 𝒯₁ :=
  (e.map_mem_iff' t).symm

/-- Isomorphic triangle families have the same cardinality. -/
theorem card_eq {V W : Type*} {𝒯₁ : Finset (Finset V)} {𝒯₂ : Finset (Finset W)}
    (e : TriangleFamilyIso 𝒯₁ 𝒯₂) : 𝒯₁.card = 𝒯₂.card := by
  refine Finset.card_bij (fun t _ ↦ t.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro t ht; exact (e.map_mem_iff t).mpr ht
  · intro t₁ _ t₂ _ h; exact Finset.map_injective _ h
  · intro t ht
    refine ⟨t.map e.toEquiv.symm.toEmbedding, (e.symm.map_mem_iff t).mpr ht, ?_⟩
    simp [Finset.map_map]

private lemma hasRainbowTriangle_of_iso {U X : Type*} {ℱ₁ : Finset (Finset U)}
    {ℱ₂ : Finset (Finset X)} (φ : TriangleFamilyIso ℱ₁ ℱ₂) (h : HasRainbowTriangle ℱ₁) :
    HasRainbowTriangle ℱ₂ := by
  rw [hasRainbowTriangle_def] at h ⊢
  rcases h with ⟨a, b, c, hab, hac, hbc, t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23,
    ha1, hb1, ha2, hc2, hb3, hc3⟩
  refine ⟨φ a, φ b, φ c, φ.toEquiv.injective.ne hab, φ.toEquiv.injective.ne hac,
    φ.toEquiv.injective.ne hbc,
    t₁.map φ.toEquiv.toEmbedding, (φ.map_mem_iff t₁).mpr ht₁,
    t₂.map φ.toEquiv.toEmbedding, (φ.map_mem_iff t₂).mpr ht₂,
    t₃.map φ.toEquiv.toEmbedding, (φ.map_mem_iff t₃).mpr ht₃,
    fun h ↦ h12 (Finset.map_injective _ h),
    fun h ↦ h13 (Finset.map_injective _ h),
    fun h ↦ h23 (Finset.map_injective _ h),
    Finset.mem_map_of_mem _ ha1, Finset.mem_map_of_mem _ hb1,
    Finset.mem_map_of_mem _ ha2, Finset.mem_map_of_mem _ hc2,
    Finset.mem_map_of_mem _ hb3, Finset.mem_map_of_mem _ hc3⟩

/-- Rainbow-triangle freeness is preserved under `TriangleFamilyIso`. -/
theorem isRainbowTriangleFree_iff {V W : Type*} {𝒯₁ : Finset (Finset V)}
    {𝒯₂ : Finset (Finset W)} (e : TriangleFamilyIso 𝒯₁ 𝒯₂) :
    IsRainbowTriangleFree 𝒯₁ ↔ IsRainbowTriangleFree 𝒯₂ := by
  rw [Papers.arxiv_2209_15493.isRainbowTriangleFree_iff,
    Papers.arxiv_2209_15493.isRainbowTriangleFree_iff]
  exact ⟨fun h1 h2 ↦ h1 (hasRainbowTriangle_of_iso e.symm h2),
    fun h2 h1 ↦ h2 (hasRainbowTriangle_of_iso e h1)⟩

end TriangleFamilyIso

/-- Structural predicate for the extremal family $\mathcal{T}^*_n$: the vertex set splits as
`A ⊔ B` with `#A = #B`, `B` is partitioned into a matching `M` of disjoint pairs, and `𝒯`
consists of all triangles `{a} ∪ p` for `a ∈ A` and `p ∈ M`. -/
def IsExtremalFamily {V : Type*} (𝒯 : Finset (Finset V)) : Prop :=
  ∃ (A B : Finset V) (M : Finset (Finset V)),
    Disjoint A B ∧ (∀ x : V, x ∈ A ∨ x ∈ B) ∧ A.card = B.card ∧
    (∀ p ∈ M, p.card = 2 ∧ p ⊆ B) ∧
    (M : Set (Finset V)).Pairwise Disjoint ∧
    (∀ b ∈ B, ∃ p ∈ M, b ∈ p) ∧
    (∀ t : Finset V, t ∈ 𝒯 ↔ ∃ a ∈ A, ∃ p ∈ M, ∀ x, x ∈ t ↔ x = a ∨ x ∈ p)

theorem isExtremalFamily_def {V : Type*} (𝒯 : Finset (Finset V)) :
    IsExtremalFamily 𝒯 =
      (∃ (A B : Finset V) (M : Finset (Finset V)),
        Disjoint A B ∧ (∀ x : V, x ∈ A ∨ x ∈ B) ∧ A.card = B.card ∧
        (∀ p ∈ M, p.card = 2 ∧ p ⊆ B) ∧
        (M : Set (Finset V)).Pairwise Disjoint ∧
        (∀ b ∈ B, ∃ p ∈ M, b ∈ p) ∧
        (∀ t : Finset V, t ∈ 𝒯 ↔ ∃ a ∈ A, ∃ p ∈ M, ∀ x, x ∈ t ↔ x = a ∨ x ∈ p)) := by
  unfold IsExtremalFamily; rfl

/-- Every extremal family consists of 3-element vertex sets. -/
theorem IsExtremalFamily.isTriangleFamily {V : Type*} {𝒯 : Finset (Finset V)}
    (h𝒯 : IsExtremalFamily 𝒯) : IsTriangleFamily 𝒯 := by
  classical
  rcases h𝒯 with ⟨A, B, M, hAB, _, _, hM2, _, _, hmem⟩
  rw [isTriangleFamily_iff]
  intro t ht
  rcases (hmem t).mp ht with ⟨a, haA, p, hpM, htx⟩
  have ha_not_p : a ∉ p := fun hap ↦
    Finset.disjoint_left.mp hAB haA ((hM2 p hpM).2 hap)
  have ht_eq : t = insert a p := by
    ext x; simp [htx]
  rw [ht_eq, Finset.card_insert_of_notMem ha_not_p, (hM2 p hpM).1]

/-- Every extremal family is rainbow-triangle-free. -/
theorem IsExtremalFamily.isRainbowTriangleFree {V : Type*} {𝒯 : Finset (Finset V)}
    (h𝒯 : IsExtremalFamily 𝒯) : IsRainbowTriangleFree 𝒯 := by
  classical
  rcases h𝒯 with ⟨A, B, M, hAB, hcov, _, hM2, hMdisj, _, hmem⟩
  rw [isRainbowTriangleFree_iff, hasRainbowTriangle_def]
  rintro ⟨a, b, c, hab, hac, hbc, t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23,
    ha1, hb1, ha2, hc2, hb3, hc3⟩
  have hpair_B : ∀ {t : Finset V} {x y : V}, t ∈ 𝒯 → x ≠ y → x ∈ t → y ∈ t →
      x ∈ B → y ∈ B → ∃ p ∈ M, x ∈ p ∧ y ∈ p := by
    intro t x y ht _ hx hy hxB hyB
    rcases (hmem t).mp ht with ⟨a₀, ha₀A, p₀, hp₀M, htx⟩
    have hx_p : x ∈ p₀ := ((htx x).mp hx).resolve_left fun h ↦
      Finset.disjoint_left.mp hAB (h ▸ ha₀A) hxB
    have hy_p : y ∈ p₀ := ((htx y).mp hy).resolve_left fun h ↦
      Finset.disjoint_left.mp hAB (h ▸ ha₀A) hyB
    exact ⟨p₀, hp₀M, hx_p, hy_p⟩
  have hEdge_A_count : ∀ {t : Finset V} {x y : V}, t ∈ 𝒯 → x ≠ y → x ∈ t → y ∈ t →
      ¬ (x ∈ A ∧ y ∈ A) := by
    intro t x y ht hxy hx hy ⟨hxA, hyA⟩
    rcases (hmem t).mp ht with ⟨_, _, p₀, hp₀M, htx⟩
    rcases (htx x).mp hx with rfl | hxp
    · rcases (htx y).mp hy with hy_eq | hyp
      · exact hxy hy_eq.symm
      · exact Finset.disjoint_left.mp hAB hyA ((hM2 p₀ hp₀M).2 hyp)
    · exact Finset.disjoint_left.mp hAB hxA ((hM2 p₀ hp₀M).2 hxp)
  have hnot_all_B : ¬ (a ∈ B ∧ b ∈ B ∧ c ∈ B) := by
    rintro ⟨haB, hbB, hcB⟩
    obtain ⟨q₁, hq₁, ha_q1, hb_q1⟩ := hpair_B ht₁ hab ha1 hb1 haB hbB
    obtain ⟨q₂, hq₂, ha_q2, hc_q2⟩ := hpair_B ht₂ hac ha2 hc2 haB hcB
    have hq12 : q₁ = q₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hMdisj hq₁ hq₂ hne) ha_q1 ha_q2
    subst hq12
    have hq_sub : ({a, b, c} : Finset V) ⊆ q₁ :=
      Finset.insert_subset ha_q1
        (Finset.insert_subset hb_q1 (Finset.singleton_subset_iff.mpr hc_q2))
    have hcard3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    have hle := Finset.card_le_card hq_sub
    rw [hcard3, (hM2 q₁ hq₁).1] at hle
    omega
  have hone_A :
      (a ∈ A ∧ b ∈ B ∧ c ∈ B) ∨ (b ∈ A ∧ a ∈ B ∧ c ∈ B) ∨ (c ∈ A ∧ a ∈ B ∧ b ∈ B) := by
    rcases hcov a with haA | haB <;> rcases hcov b with hbA | hbB <;>
      rcases hcov c with hcA | hcB
    · exact absurd ⟨haA, hbA⟩ (hEdge_A_count ht₁ hab ha1 hb1)
    · exact absurd ⟨haA, hbA⟩ (hEdge_A_count ht₁ hab ha1 hb1)
    · exact absurd ⟨haA, hcA⟩ (hEdge_A_count ht₂ hac ha2 hc2)
    · exact Or.inl ⟨haA, hbB, hcB⟩
    · exact absurd ⟨hbA, hcA⟩ (hEdge_A_count ht₃ hbc hb3 hc3)
    · exact Or.inr (Or.inl ⟨hbA, haB, hcB⟩)
    · exact Or.inr (Or.inr ⟨hcA, haB, hbB⟩)
    · exact absurd ⟨haB, hbB, hcB⟩ hnot_all_B
  have huniq_tri : ∀ {x y z : V} {s₁ s₂ : Finset V},
      s₁ ∈ 𝒯 → s₂ ∈ 𝒯 → x ∈ A → y ∈ B → z ∈ B → y ≠ z →
      x ∈ s₁ → y ∈ s₁ → x ∈ s₂ → z ∈ s₂ →
      (∃ p ∈ M, y ∈ p ∧ z ∈ p) → s₁ = s₂ := by
    intro x y z s₁ s₂ hs₁ hs₂ hxA hyB hzB _ hxs1 hys1 hxs2 hzs2 ⟨p, hpM, hyp, hzp⟩
    rcases (hmem s₁).mp hs₁ with ⟨ax₁, hax₁A, q₁, hq₁M, hs₁x⟩
    rcases (hmem s₂).mp hs₂ with ⟨ax₂, hax₂A, q₂, hq₂M, hs₂x⟩
    have hx_eq1 : x = ax₁ := ((hs₁x x).mp hxs1).resolve_right fun h ↦
      Finset.disjoint_left.mp hAB hxA ((hM2 q₁ hq₁M).2 h)
    have hx_eq2 : x = ax₂ := ((hs₂x x).mp hxs2).resolve_right fun h ↦
      Finset.disjoint_left.mp hAB hxA ((hM2 q₂ hq₂M).2 h)
    have hy_q1 : y ∈ q₁ := ((hs₁x y).mp hys1).resolve_left fun h ↦
      Finset.disjoint_left.mp hAB (h ▸ hax₁A) hyB
    have hz_q2 : z ∈ q₂ := ((hs₂x z).mp hzs2).resolve_left fun h ↦
      Finset.disjoint_left.mp hAB (h ▸ hax₂A) hzB
    have hq1p : q₁ = p := by
      by_contra hne
      exact Finset.disjoint_left.mp (hMdisj hq₁M hpM hne) hy_q1 hyp
    have hq2p : q₂ = p := by
      by_contra hne
      exact Finset.disjoint_left.mp (hMdisj hq₂M hpM hne) hz_q2 hzp
    ext w
    rw [hs₁x w, hs₂x w, ← hx_eq1, ← hx_eq2, hq1p, hq2p]
  rcases hone_A with ⟨haA, hbB, hcB⟩ | ⟨hbA, haB, hcB⟩ | ⟨hcA, haB, hbB⟩
  · exact h12 (huniq_tri ht₁ ht₂ haA hbB hcB hbc ha1 hb1 ha2 hc2
      (hpair_B ht₃ hbc hb3 hc3 hbB hcB))
  · exact h13 (huniq_tri ht₁ ht₃ hbA haB hcB hac hb1 ha1 hb3 hc3
      (hpair_B ht₂ hac ha2 hc2 haB hcB))
  · exact h23 (huniq_tri ht₂ ht₃ hcA haB hbB hab hc2 ha2 hc3 hb3
      (hpair_B ht₁ hab ha1 hb1 haB hbB))

/-- Any vertex set carrying an extremal family has cardinality divisible by `4`. -/
theorem IsExtremalFamily.four_dvd_card {V : Type*} [Fintype V] {𝒯 : Finset (Finset V)}
    (h𝒯 : IsExtremalFamily 𝒯) : 4 ∣ Fintype.card V := by
  classical
  rcases h𝒯 with ⟨A, B, M, hAB, hcov, hABcard, hM2, hMdisj, hBcov, _⟩
  have hB_eq : B = M.biUnion (fun p ↦ p) := by
    ext b
    simp only [Finset.mem_biUnion]
    exact ⟨fun hb ↦ hBcov b hb, fun ⟨p, hpM, hbp⟩ ↦ (hM2 p hpM).2 hbp⟩
  have hB_card : B.card = 2 * M.card := by
    rw [hB_eq, Finset.card_biUnion (fun p hp q hq hpq ↦ hMdisj hp hq hpq)]
    calc ∑ p ∈ M, p.card = ∑ _p ∈ M, 2 := Finset.sum_congr rfl fun p hp ↦ (hM2 p hp).1
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hV_eq : A ∪ B = Finset.univ := by ext x; simp [hcov x]
  have hV_card : Fintype.card V = A.card + B.card := by
    rw [← Finset.card_univ, ← hV_eq, Finset.card_union_of_disjoint hAB]
  refine ⟨M.card, ?_⟩
  omega

/-- Every extremal family on `n` vertices contains `n^2 / 8` triangles (`8 * |𝒯| = n^2`). -/
theorem IsExtremalFamily.card_eq {V : Type*} [Fintype V] {𝒯 : Finset (Finset V)}
    (h𝒯 : IsExtremalFamily 𝒯) : 8 * 𝒯.card = (Fintype.card V) ^ 2 := by
  classical
  rcases h𝒯 with ⟨A, B, M, hAB, hcov, hABcard, hM2, hMdisj, hBcov, hmem⟩
  have hB_eq : B = M.biUnion (fun p ↦ p) := by
    ext b
    simp only [Finset.mem_biUnion]
    exact ⟨fun hb ↦ hBcov b hb, fun ⟨p, hpM, hbp⟩ ↦ (hM2 p hpM).2 hbp⟩
  have hB_card : B.card = 2 * M.card := by
    rw [hB_eq, Finset.card_biUnion (fun p hp q hq hpq ↦ hMdisj hp hq hpq)]
    calc ∑ p ∈ M, p.card = ∑ _p ∈ M, 2 := Finset.sum_congr rfl fun p hp ↦ (hM2 p hp).1
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hV_eq : A ∪ B = Finset.univ := by ext x; simp [hcov x]
  have hV_card : Fintype.card V = 4 * M.card := by
    have := Finset.card_union_of_disjoint hAB
    rw [hV_eq, Finset.card_univ] at this
    omega
  have h𝒯_eq : 𝒯 = (A ×ˢ M).image (fun am ↦ insert am.1 am.2) := by
    ext t
    rw [hmem t, Finset.mem_image]
    constructor
    · rintro ⟨a, haA, p, hpM, htx⟩
      refine ⟨(a, p), Finset.mem_product.mpr ⟨haA, hpM⟩, ?_⟩
      ext x; simp [htx, eq_comm]
    · rintro ⟨⟨a, p⟩, hap, rfl⟩
      rw [Finset.mem_product] at hap
      exact ⟨a, hap.1, p, hap.2, fun x ↦ by simp⟩
  have hinj : Set.InjOn (fun am : V × Finset V ↦ insert am.1 am.2) ↑(A ×ˢ M) := by
    rintro ⟨a₁, p₁⟩ h₁ ⟨a₂, p₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have ha₁B : a₁ ∉ p₁ := fun h ↦ Finset.disjoint_left.mp hAB h₁.1 ((hM2 p₁ h₁.2).2 h)
    have ha₂B : a₂ ∉ p₂ := fun h ↦ Finset.disjoint_left.mp hAB h₂.1 ((hM2 p₂ h₂.2).2 h)
    have ha_eq : a₁ = a₂ := by
      have ha₁_in : a₁ ∈ insert a₂ p₂ := heq ▸ Finset.mem_insert_self a₁ p₁
      rcases Finset.mem_insert.mp ha₁_in with rfl | ha₁_p₂
      · rfl
      · exfalso; exact Finset.disjoint_left.mp hAB h₁.1 ((hM2 p₂ h₂.2).2 ha₁_p₂)
    subst ha_eq
    have hp_eq : p₁ = p₂ := by
      have := congrArg (fun s ↦ Finset.erase s a₁) heq
      simpa [Finset.erase_insert ha₁B, Finset.erase_insert ha₂B] using this
    exact Prod.ext rfl hp_eq
  have h𝒯_card : 𝒯.card = A.card * M.card := by
    rw [h𝒯_eq, Finset.card_image_of_injOn hinj, Finset.card_product]
  rw [h𝒯_card, hV_card, hABcard, hB_card]
  ring

/-- Canonical construction of the extremal family $\mathcal{T}^*_n$ on `Fin n` (for `4 ∣ n`,
splitting `Fin n` into `n / 2` vertices in the first block and `n / 4` consecutive pairs in the
second block; `∅` when `¬ 4 ∣ n`). -/
def extremalFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  if _h : 4 ∣ n then
    let k := n / 4
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < 2 * k)
    let M : Finset (Finset (Fin n)) :=
      Finset.univ.image (fun j : Fin k ↦
        ({⟨2 * k + 2 * j.1, by omega⟩, ⟨2 * k + 2 * j.1 + 1, by omega⟩} : Finset (Fin n)))
    (A ×ˢ M).image (fun am ↦ insert am.1 am.2)
  else ∅

/-- When `4 ∣ n`, `extremalFamily n` satisfies `IsExtremalFamily`. -/
theorem isExtremalFamily_extremalFamily {n : ℕ} (hn : 4 ∣ n) :
    IsExtremalFamily (extremalFamily n) := by
  let k := n / 4
  have hn_eq : n = 4 * k := by omega
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < 2 * k)
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 2 * k ≤ i.1)
  let pairFn : Fin k → Finset (Fin n) := fun j ↦
    {⟨2 * k + 2 * j.1, by omega⟩, ⟨2 * k + 2 * j.1 + 1, by omega⟩}
  let M : Finset (Finset (Fin n)) := Finset.univ.image pairFn
  refine ⟨A, B, M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  · intro x
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_or_ge x.1 (2 * k)
  · have hA_card : A.card = 2 * k := by
      let f : Fin (2 * k) ↪ Fin n :=
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ by
          have := congrArg Fin.val h
          dsimp only at this
          exact Fin.ext this⟩
      have hA_eq : A = (Finset.univ : Finset (Fin (2 * k))).map f := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
        · rintro ⟨i, hi⟩
          have hiv : i.1 = x.1 := congrArg Fin.val hi
          omega
      rw [hA_eq, Finset.card_map, Finset.card_fin]
    have hB_card : B.card = 2 * k := by
      let f : Fin (2 * k) ↪ Fin n :=
        ⟨fun i ↦ ⟨2 * k + i.1, by omega⟩, fun i j h ↦ by
          have := congrArg Fin.val h
          dsimp only at this
          exact Fin.ext (by omega)⟩
      have hB_eq : B = (Finset.univ : Finset (Fin (2 * k))).map f := by
        ext x
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hx
          refine ⟨⟨x.1 - 2 * k, by omega⟩, Fin.ext ?_⟩
          change 2 * k + (x.1 - 2 * k) = x.1; omega
        · rintro ⟨i, hi⟩
          have hiv : 2 * k + i.1 = x.1 := congrArg Fin.val hi
          omega
      rw [hB_eq, Finset.card_map, Finset.card_fin]
    rw [hA_card, hB_card]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_pair]
      intro h; simp only [Fin.ext_iff] at h; omega
    · intro x hx
      simp only [pairFn, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · simp
      · simp; omega
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, rfl⟩
    have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg pairFn h)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [pairFn, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx₁ hx₂
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂ <;> apply hj <;>
      exact Fin.ext (by omega)
  · intro b hb
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨pairFn ⟨(b.1 - 2 * k) / 2, by omega⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [pairFn, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  · intro t
    simp only [extremalFamily, hn, ↓reduceDIte, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, p⟩, ⟨haA, j, rfl⟩, rfl⟩
      exact ⟨a, haA, pairFn j, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun x ↦ by simp [pairFn, k]⟩
    · rintro ⟨a, haA, p, hpM, htx⟩
      rcases Finset.mem_image.mp hpM with ⟨j, _, rfl⟩
      refine ⟨(a, pairFn j), ⟨haA, j, rfl⟩, ?_⟩
      ext x; simp [pairFn, htx, eq_comm]

/-- For every `n : ℕ`, `extremalFamily n` is a triangle family. -/
theorem isTriangleFamily_extremalFamily (n : ℕ) :
    IsTriangleFamily (extremalFamily n) := by
  by_cases hn : 4 ∣ n
  · exact (isExtremalFamily_extremalFamily hn).isTriangleFamily
  · simp [extremalFamily, hn]

/-- For every `n : ℕ`, `extremalFamily n` is rainbow-triangle-free. -/
theorem isRainbowTriangleFree_extremalFamily (n : ℕ) :
    IsRainbowTriangleFree (extremalFamily n) := by
  by_cases hn : 4 ∣ n
  · exact (isExtremalFamily_extremalFamily hn).isRainbowTriangleFree
  · rw [isRainbowTriangleFree_iff, hasRainbowTriangle_def]
    simp [extremalFamily, hn]

/-- When `4 ∣ n`, `extremalFamily n` has cardinality `n^2 / 8` (`8 * card = n^2`). -/
theorem card_extremalFamily {n : ℕ} (hn : 4 ∣ n) :
    8 * (extremalFamily n).card = n ^ 2 ∧ (extremalFamily n).card = n ^ 2 / 8 := by
  have h8 := (isExtremalFamily_extremalFamily hn).card_eq
  rw [Fintype.card_fin] at h8
  exact ⟨h8, by omega⟩

/-- Pulling back `IsExtremalFamily` along a `TriangleFamilyIso`. -/
theorem IsExtremalFamily.of_iso {V W : Type*}
    {𝒯₁ : Finset (Finset V)} {𝒯₂ : Finset (Finset W)}
    (e : TriangleFamilyIso 𝒯₁ 𝒯₂) (h𝒯₂ : IsExtremalFamily 𝒯₂) :
    IsExtremalFamily 𝒯₁ := by
  classical
  rcases h𝒯₂ with ⟨A₂, B₂, M₂, hAB₂, hcov₂, hABcard₂, hM2₂, hMdisj₂, hBcov₂, hmem₂⟩
  let inv : W ↪ V := e.toEquiv.symm.toEmbedding
  let A₁ : Finset V := A₂.map inv
  let B₁ : Finset V := B₂.map inv
  let M₁ : Finset (Finset V) := M₂.image (Finset.map inv)
  refine ⟨A₁, B₁, M₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨y₂, hy₂, heq⟩
    have hy : y₁ = y₂ := inv.injective heq.symm
    subst hy
    exact Finset.disjoint_left.mp hAB₂ hy₁ hy₂
  · intro x
    rcases hcov₂ (e x) with hA | hB
    · left; exact Finset.mem_map.mpr ⟨e x, hA, e.toEquiv.symm_apply_apply x⟩
    · right; exact Finset.mem_map.mpr ⟨e x, hB, e.toEquiv.symm_apply_apply x⟩
  · simp [A₁, B₁, hABcard₂]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_map, (hM2₂ q hq).1]
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hyq, rfl⟩
      exact Finset.mem_map_of_mem _ ((hM2₂ q hq).2 hyq)
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, rfl⟩
    have hqne : q₁ ≠ q₂ := fun h ↦ hne (congrArg (Finset.map inv) h)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨y₂, hy₂, heq⟩
    have hy : y₁ = y₂ := inv.injective heq.symm
    subst hy
    exact Finset.disjoint_left.mp (hMdisj₂ hq₁ hq₂ hqne) hy₁ hy₂
  · intro b hb
    rcases Finset.mem_map.mp hb with ⟨y, hyB, rfl⟩
    rcases hBcov₂ y hyB with ⟨q, hqM, hyq⟩
    exact ⟨q.map inv, Finset.mem_image_of_mem _ hqM, Finset.mem_map_of_mem _ hyq⟩
  · intro t
    rw [← e.map_mem_iff t, hmem₂ (t.map e.toEquiv.toEmbedding)]
    constructor
    · rintro ⟨a₂, ha₂, q, hqM, htx⟩
      refine ⟨inv a₂, Finset.mem_map_of_mem _ ha₂, q.map inv,
        Finset.mem_image_of_mem _ hqM, fun x ↦ ?_⟩
      have hmap : t.map e.toEquiv.toEmbedding = insert a₂ q := by
        rw [Finset.ext_iff]
        intro y
        rw [htx y, Finset.mem_insert]
      have ht_eq : t = insert (inv a₂) (q.map inv) := by
        apply Finset.map_injective e.toEquiv.toEmbedding
        rw [hmap, Finset.map_insert, Finset.map_map]
        have hcomp : (inv.trans e.toEquiv.toEmbedding) = Function.Embedding.refl W := by
          ext y; simp [inv]
        rw [Equiv.toEmbedding_apply, show e (inv a₂) = a₂ by simp [inv], hcomp, Finset.map_refl]
      simp [ht_eq]
    · rintro ⟨a₁, ha₁, p, hpM, htx⟩
      rcases Finset.mem_map.mp ha₁ with ⟨a₂, ha₂, rfl⟩
      rcases Finset.mem_image.mp hpM with ⟨q, hqM, rfl⟩
      refine ⟨a₂, ha₂, q, hqM, fun y ↦ ?_⟩
      have ht_eq : t = insert (inv a₂) (q.map inv) := by
        ext x; simp [htx x]
      rw [ht_eq, Finset.map_insert, Finset.map_map]
      have hcomp : (inv.trans e.toEquiv.toEmbedding) = Function.Embedding.refl W := by
        ext w; simp [inv]
      rw [Equiv.toEmbedding_apply, show e (inv a₂) = a₂ by simp [inv], hcomp, Finset.map_refl]
      simp

/-- When `4 ∣ |V|`, a triangle family `𝒯` on `V` is an extremal family iff it is isomorphic to
`extremalFamily |V|`. -/
theorem isExtremalFamily_iff_nonempty_iso {V : Type*} [Fintype V] {𝒯 : Finset (Finset V)}
    (h4 : 4 ∣ Fintype.card V) :
    IsExtremalFamily 𝒯 ↔ Nonempty (TriangleFamilyIso 𝒯 (extremalFamily (Fintype.card V))) := by
  classical
  constructor
  · intro h𝒯
    rcases h𝒯 with ⟨A, B, M, hAB, hcov, hABcard, hM2, hMdisj, hBcov, hmem⟩
    let k := M.card
    have hB_eq : B = M.biUnion (fun p ↦ p) := by
      ext b
      simp only [Finset.mem_biUnion]
      exact ⟨fun hb ↦ hBcov b hb, fun ⟨p, hpM, hbp⟩ ↦ (hM2 p hpM).2 hbp⟩
    have hB_card : B.card = 2 * k := by
      rw [hB_eq, Finset.card_biUnion (fun p hp q hq hpq ↦ hMdisj hp hq hpq)]
      calc ∑ p ∈ M, p.card = ∑ _p ∈ M, 2 := Finset.sum_congr rfl fun p hp ↦ (hM2 p hp).1
        _ = 2 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hV_eq : A ∪ B = Finset.univ := by ext x; simp [hcov x]
    have hV_card : Fintype.card V = 4 * k := by
      have := Finset.card_union_of_disjoint hAB
      rw [hV_eq, Finset.card_univ] at this
      omega
    have hk_eq : Fintype.card V / 4 = k := by omega
    let eA : A ≃ Fin (2 * k) := A.equivFinOfCardEq (by omega)
    let eM : M ≃ Fin k := M.equivFinOfCardEq rfl
    let ePair : ∀ p : M, p.1 ≃ Fin 2 := fun p ↦ p.1.equivFinOfCardEq (hM2 p.1 p.2).1
    let hpair_sum : (Σ p : M, p.1) ≃ B :=
      { toFun := fun ⟨p, x⟩ ↦ ⟨x.1, (hM2 p.1 p.2).2 x.2⟩
        invFun := fun b ↦
          let p := Classical.choose (hBcov b.1 b.2)
          let hp := Classical.choose_spec (hBcov b.1 b.2)
          ⟨⟨p, hp.1⟩, ⟨b.1, hp.2⟩⟩
        left_inv := by
          rintro ⟨⟨p, hpM⟩, ⟨x, hxp⟩⟩
          have hxB : x ∈ B := (hM2 p hpM).2 hxp
          have hspec := Classical.choose_spec (hBcov x hxB)
          set q := Classical.choose (hBcov x hxB)
          have hpq : q = p := by
            by_contra hne
            exact Finset.disjoint_left.mp (hMdisj hspec.1 hpM hne) hspec.2 hxp
          subst hpq
          rfl
        right_inv := by intro ⟨b, hb⟩; rfl }
    let eProd : (Σ _ : Fin k, Fin 2) ≃ Fin (2 * k) :=
      { toFun := fun ⟨j, i⟩ ↦ ⟨2 * j.1 + i.1, by omega⟩
        invFun := fun r ↦ ⟨⟨r.1 / 2, by omega⟩, ⟨r.1 % 2, by omega⟩⟩
        left_inv := by rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩; ext <;> simp <;> omega
        right_inv := by intro ⟨r, hr⟩; ext; simp; omega }
    let eB : B ≃ Fin (2 * k) :=
      hpair_sum.symm.trans ((Equiv.sigmaCongr eM ePair).trans eProd)
    let eAB_sum : V ≃ A ⊕ B :=
      { toFun := fun v ↦ if hv : v ∈ A then Sum.inl ⟨v, hv⟩
          else Sum.inr ⟨v, (hcov v).resolve_left hv⟩
        invFun := fun s ↦ s.elim Subtype.val Subtype.val
        left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
        right_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩)
          · simp [hv]
          · have hvA : v ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hv
            simp [hvA] }
    let eSumFin : Fin (2 * k) ⊕ Fin (2 * k) ≃ Fin (Fintype.card V) :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨2 * k + i.1, by omega⟩)
        invFun := fun r ↦ if hr : r.1 < 2 * k then Sum.inl ⟨r.1, hr⟩
          else Sum.inr ⟨r.1 - 2 * k, by omega⟩
        left_inv := by
          rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · simp [hi]
          · have hnot : ¬ (2 * k + i < 2 * k) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
            omega
        right_inv := by
          intro ⟨r, hr⟩
          by_cases hr' : r < 2 * k
          · simp [hr']
          · simp [hr']; omega }
    let eV : V ≃ Fin (Fintype.card V) := eAB_sum.trans ((Equiv.sumCongr eA eB).trans eSumFin)
    have heV_A : ∀ v : V, (eV v).1 < 2 * k ↔ v ∈ A := by
      intro v
      by_cases hv : v ∈ A
      · have hlt : (eV v).1 < 2 * k := by
          simp only [eV, Equiv.trans_apply, eAB_sum, Equiv.coe_fn_mk, hv, ↓reduceDIte,
            Equiv.sumCongr_apply, Sum.map_inl, eSumFin, Sum.elim_inl]
          exact (eA ⟨v, hv⟩).2
        exact ⟨fun _ ↦ hv, fun _ ↦ hlt⟩
      · have hge : ¬ (eV v).1 < 2 * k := by
          simp only [eV, Equiv.trans_apply, eAB_sum, Equiv.coe_fn_mk, hv, ↓reduceDIte,
            Equiv.sumCongr_apply, Sum.map_inr, eSumFin, Sum.elim_inr]
          omega
        exact ⟨fun h ↦ absurd h hge, fun h ↦ absurd h hv⟩
    have heV_pair : ∀ p : M, p.1.map eV.toEmbedding =
        ({⟨2 * k + 2 * (eM p).1, by omega⟩, ⟨2 * k + 2 * (eM p).1 + 1, by omega⟩} :
          Finset (Fin (Fintype.card V))) := by
      intro ⟨p, hpM⟩
      ext r
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxp, rfl⟩
        have hxB : x ∈ B := (hM2 p hpM).2 hxp
        have hxA : x ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hxB
        have h_eq : hpair_sum.symm ⟨x, hxB⟩ = ⟨⟨p, hpM⟩, ⟨x, hxp⟩⟩ := by
          rw [Equiv.symm_apply_eq]; rfl
        have h_eB : eB ⟨x, hxB⟩ = ⟨2 * (eM ⟨p, hpM⟩).1 + (ePair ⟨p, hpM⟩ ⟨x, hxp⟩).1,
            by omega⟩ := by
          simp only [eB, Equiv.trans_apply, h_eq, eProd, Equiv.coe_fn_mk]
          rfl
        have hi := (ePair ⟨p, hpM⟩ ⟨x, hxp⟩).2
        have h_val : eV x = ⟨2 * k + (2 * (eM ⟨p, hpM⟩).1 + (ePair ⟨p, hpM⟩ ⟨x, hxp⟩).1),
            by omega⟩ := by
          simp only [eV, Equiv.trans_apply, eAB_sum, Equiv.coe_fn_mk, hxA, ↓reduceDIte,
            Equiv.sumCongr_apply, Sum.map_inr, eSumFin, Sum.elim_inr]
          rw [h_eB]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | h1
        · have hi0 : (ePair ⟨p, hpM⟩ ⟨x, hxp⟩).1 = 0 := by omega
          left; ext; simp [h_val, hi0]
        · have hi1 : (ePair ⟨p, hpM⟩ ⟨x, hxp⟩).1 = 1 := by omega
          right; ext; simp [h_val, hi1, add_assoc]
      · rintro (rfl | rfl)
        · let y := (ePair ⟨p, hpM⟩).symm ⟨0, by decide⟩
          refine ⟨y.1, y.2, ?_⟩
          have hyB : y.1 ∈ B := (hM2 p hpM).2 y.2
          have hyA : y.1 ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hyB
          have h_eq : hpair_sum.symm ⟨y.1, hyB⟩ = ⟨⟨p, hpM⟩, y⟩ := by
            rw [Equiv.symm_apply_eq]; rfl
          have hy0 : (ePair ⟨p, hpM⟩ y).1 = 0 := by simp [y]
          have h_eB : eB ⟨y.1, hyB⟩ = ⟨2 * (eM ⟨p, hpM⟩).1 + 0, by omega⟩ := by
            have hsig : (eM.sigmaCongr ePair) (hpair_sum.symm ⟨y.1, hyB⟩) =
                (⟨eM ⟨p, hpM⟩, ePair ⟨p, hpM⟩ y⟩ : Σ _ : Fin k, Fin 2) := by
              rw [h_eq]; rfl
            change eProd ((eM.sigmaCongr ePair) (hpair_sum.symm ⟨y.1, hyB⟩)) = _
            rw [hsig]
            ext; dsimp [eProd]; rw [hy0]; simp
          simp only [eV, Equiv.trans_apply, eAB_sum, Equiv.coe_fn_mk, hyA, ↓reduceDIte,
            Equiv.sumCongr_apply, Sum.map_inr, eSumFin, Sum.elim_inr, h_eB]
          ext; simp
        · let y := (ePair ⟨p, hpM⟩).symm ⟨1, by decide⟩
          refine ⟨y.1, y.2, ?_⟩
          have hyB : y.1 ∈ B := (hM2 p hpM).2 y.2
          have hyA : y.1 ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hyB
          have h_eq : hpair_sum.symm ⟨y.1, hyB⟩ = ⟨⟨p, hpM⟩, y⟩ := by
            rw [Equiv.symm_apply_eq]; rfl
          have hy1 : (ePair ⟨p, hpM⟩ y).1 = 1 := by simp [y]
          have h_eB : eB ⟨y.1, hyB⟩ = ⟨2 * (eM ⟨p, hpM⟩).1 + 1, by omega⟩ := by
            have hsig : (eM.sigmaCongr ePair) (hpair_sum.symm ⟨y.1, hyB⟩) =
                (⟨eM ⟨p, hpM⟩, ePair ⟨p, hpM⟩ y⟩ : Σ _ : Fin k, Fin 2) := by
              rw [h_eq]; rfl
            change eProd ((eM.sigmaCongr ePair) (hpair_sum.symm ⟨y.1, hyB⟩)) = _
            rw [hsig]
            ext; dsimp [eProd]; rw [hy1]
          simp only [eV, Equiv.trans_apply, eAB_sum, Equiv.coe_fn_mk, hyA, ↓reduceDIte,
            Equiv.sumCongr_apply, Sum.map_inr, eSumFin, Sum.elim_inr, h_eB]
          ext; simp [add_assoc]
    refine ⟨⟨eV, fun t ↦ ?_⟩⟩
    rw [hmem t]
    simp only [extremalFamily, h4, ↓reduceDIte, hk_eq, Finset.mem_image, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, haA, p, hpM, htx⟩
      have ht_eq : t = insert a p := by ext x; simp [htx, eq_comm]
      refine ⟨(eV a, p.map eV.toEmbedding),
        ⟨(heV_A a).mpr haA, ⟨(eM ⟨p, hpM⟩).cast hk_eq.symm, ?_⟩⟩, ?_⟩
      · simpa [Fin.cast] using (heV_pair ⟨p, hpM⟩).symm
      · rw [ht_eq, Finset.map_insert, Equiv.toEmbedding_apply]
    · rintro ⟨⟨a', q⟩, ⟨ha', j, rfl⟩, hmap⟩
      let a := eV.symm a'
      let p := eM.symm (j.cast hk_eq)
      have haA : a ∈ A := (heV_A a).mp (by simpa [a] using ha')
      have hp_eq : p.1.map eV.toEmbedding =
          ({⟨2 * k + 2 * j.1, by omega⟩, ⟨2 * k + 2 * j.1 + 1, by omega⟩} :
            Finset (Fin (Fintype.card V))) := by
        simpa [p] using heV_pair p
      have hmap_eq : t.map eV.toEmbedding = (insert a p.1).map eV.toEmbedding := by
        rw [Finset.map_insert, Equiv.toEmbedding_apply, Equiv.apply_symm_apply, hp_eq, hmap]
      have ht_eq : t = insert a p.1 := Finset.map_injective _ hmap_eq
      exact ⟨a, haA, p.1, p.2, fun x ↦ by simp [ht_eq]⟩
  · rintro ⟨e⟩
    exact IsExtremalFamily.of_iso e (isExtremalFamily_extremalFamily h4)

/-- Non-vacuity witness on `8` vertices: `extremalFamily 8` has `8` triangles and satisfies
`IsTriangleFamily`, `IsRainbowTriangleFree`, and `IsExtremalFamily`. -/
theorem extremalFamily_eight_spec :
    (extremalFamily 8).card = 8 ∧
    IsTriangleFamily (extremalFamily 8) ∧
    IsRainbowTriangleFree (extremalFamily 8) ∧
    IsExtremalFamily (extremalFamily 8) := by
  have h4 : 4 ∣ 8 := by decide
  refine ⟨?_, isTriangleFamily_extremalFamily 8, isRainbowTriangleFree_extremalFamily 8,
    isExtremalFamily_extremalFamily h4⟩
  have hc := (card_extremalFamily h4).2
  omega

end Papers.arxiv_2209_15493
