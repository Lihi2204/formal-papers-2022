module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, "Tight Heffter arrays from
   finite fields", arXiv:2210.16672, https://arxiv.org/abs/2210.16672. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16672.Preliminaries

/-!
# Factorization Characterization of Rank-One Heffter Arrays

Formalizes Section 3 of Marco Buratti, *"Tight Heffter arrays from finite fields"*
(`arXiv:2210.16672`, `main.tex:258-320`):

- Subset factorizations in multiplicative and additive groups (`IsMulFactorization`,
  `IsAddFactorization`, `IsMulFactor`, `IsAddFactor`) and factors of a rank-one Heffter array
  (`IsFactorsOf`).
- **Proposition 3.1** (, `main.tex:270-291`): Equivalence between the existence of a
  rank-one $H(m,n)$ over $\mathbb{F}_{2mn+1}$ and a multiplicative factorization $V = X \cdot Y$ of
  a half-set $V$ into zero-sum subsets $X, Y \subseteq \mathbb{F}_q^*$ of sizes $m$ and $n$
  (`rankOneHeffterArray_of_factorization`, `factorization_of_rankOneHeffterArray`,
  `proposition_3_1_characterization`).
- **Corollary 3.2** (, , `main.tex:302-312, 201-203`): For an
  admissible pair $(m,n)$ with $m, n$ odd and coprime, $C^{2n}$ and $C^{2m}$ are the factors of a
  rank-one $H(m,n)$ (`corollary_3_2_factors`), explicitly realized by
  $A_{i,j} = r^{2ni + 2mj}$ (`perfectHeffterMatrix`).
-/

public section

namespace Papers.arxiv_2210_16672

open Finset
open scoped Pointwise

section Factorizations

/-- A subset `S` of a multiplicative group `G` is *factorized* into the product `X · Y`
(`main.tex:260-262`) if every product `x * y` (`x ∈ X, y ∈ Y`) lies in `S` and every element
`s ∈ S` has a unique representation `s = x * y` with `x ∈ X` and `y ∈ Y`. -/
def IsMulFactorization {G : Type*} [Group G] (S X Y : Finset G) : Prop :=
  (∀ x ∈ X, ∀ y ∈ Y, x * y ∈ S) ∧
    ∀ s ∈ S, ∃! p : G × G, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = s

/-- Definitional unfolding of `IsMulFactorization`. -/
lemma isMulFactorization_def {G : Type*} [Group G] (S X Y : Finset G) :
    IsMulFactorization S X Y ↔
      (∀ x ∈ X, ∀ y ∈ Y, x * y ∈ S) ∧
        ∀ s ∈ S, ∃! p : G × G, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = s :=
  Iff.rfl

/-- Simp characterization of `IsMulFactorization`. -/
@[simp]
lemma isMulFactorization_iff {G : Type*} [Group G] {S X Y : Finset G} :
    IsMulFactorization S X Y ↔
      (∀ x ∈ X, ∀ y ∈ Y, x * y ∈ S) ∧
        ∀ s ∈ S, ∃! p : G × G, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = s :=
  Iff.rfl

/-- A subset `X` is a *multiplicative factor* of `S` (`main.tex:263-264`) if there exists `Y` such
that `IsMulFactorization S X Y`. -/
def IsMulFactor {G : Type*} [Group G] (S X : Finset G) : Prop :=
  ∃ Y : Finset G, IsMulFactorization S X Y

/-- Additive counterpart of `IsMulFactorization` (`main.tex:260-262`): `S = X + Y` with unique
representations. -/
def IsAddFactorization {G : Type*} [AddGroup G] (S X Y : Finset G) : Prop :=
  (∀ x ∈ X, ∀ y ∈ Y, x + y ∈ S) ∧
    ∀ s ∈ S, ∃! p : G × G, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 = s

/-- A subset `X` is an *additive factor* of `S` (`main.tex:263-264`). -/
def IsAddFactor {G : Type*} [AddGroup G] (S X : Finset G) : Prop :=
  ∃ Y : Finset G, IsAddFactorization S X Y

/-- In a multiplicative factorization `IsMulFactorization S X Y`, we have `X * Y = S` and
`#S = #X * #Y`, and conversely. -/
theorem isMulFactorization_iff_mul_eq_and_card {G : Type*} [Group G] [DecidableEq G]
    {S X Y : Finset G} :
    IsMulFactorization S X Y ↔ X * Y = S ∧ #S = #X * #Y := by
  have himg_mul : (X ×ˢ Y).image (fun p : G × G ↦ p.1 * p.2) = X * Y := by
    ext s
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_mul]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  constructor
  · rintro ⟨hmem, huniq⟩
    have hmul : X * Y = S := by
      ext s
      simp only [Finset.mem_mul]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact hmem x hx y hy
      · intro hs
        rcases (huniq s hs).exists with ⟨⟨x, y⟩, hx, hy, hxy⟩
        exact ⟨x, hx, y, hy, hxy⟩
    have hinj : Set.InjOn (fun p : G × G ↦ p.1 * p.2) (X ×ˢ Y : Finset (G × G)) := by
      rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      have hs : x₁ * y₁ ∈ S := hmem x₁ h₁.1 y₁ h₁.2
      exact (huniq (x₁ * y₁) hs).unique ⟨h₁.1, h₁.2, rfl⟩ ⟨h₂.1, h₂.2, heq.symm⟩
    have hcard : #S = #X * #Y := by
      rw [← hmul, ← himg_mul, Finset.card_image_of_injOn hinj, Finset.card_product]
    exact ⟨hmul, hcard⟩
  · rintro ⟨hmul, hcard⟩
    have hcard_eq : #((X ×ˢ Y).image (fun p : G × G ↦ p.1 * p.2)) = #(X ×ˢ Y) := by
      rw [himg_mul, hmul, hcard, Finset.card_product]
    have hinj := Finset.injOn_of_card_image_eq hcard_eq
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      rw [← hmul]
      exact Finset.mul_mem_mul hx hy
    · intro s hs
      rw [← hmul] at hs
      rcases Finset.mem_mul.mp hs with ⟨x, hx, y, hy, rfl⟩
      refine ⟨(x, y), ⟨hx, hy, rfl⟩, ?_⟩
      rintro ⟨x', y'⟩ ⟨hx', hy', hxy'⟩
      exact hinj (Finset.mem_product.mpr ⟨hx', hy'⟩) (Finset.mem_product.mpr ⟨hx, hy⟩) hxy'

/-- Uniqueness of factor representation from `IsMulFactorization`. -/
lemma IsMulFactorization.mul_inj {G : Type*} [Group G] {S X Y : Finset G}
    (h : IsMulFactorization S X Y) {x₁ x₂ y₁ y₂ : G}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (heq : x₁ * y₁ = x₂ * y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hs : x₁ * y₁ ∈ S := h.1 x₁ hx₁ y₁ hy₁
  have hp : (x₁, y₁) = (x₂, y₂) :=
    (h.2 (x₁ * y₁) hs).unique ⟨hx₁, hy₁, rfl⟩ ⟨hx₂, hy₂, heq.symm⟩
  exact Prod.ext_iff.mp hp

/-- Two subsets `X, Y : Finset Fqˣ` are the *factors* of an $m \times n$ matrix `A` over `Fq`
(`main.tex:293-294`) if there exist enumerations `x : Fin m ≃ X` and `y : Fin n ≃ Y` such that
`A i j = (x i : Fq) * (y j : Fq)` for all `i, j`. -/
def IsFactorsOf {m n : ℕ} {Fq : Type*} [Field Fq] (A : Matrix (Fin m) (Fin n) Fq)
    (X Y : Finset Fqˣ) : Prop :=
  ∃ (x : Fin m ≃ X) (y : Fin n ≃ Y), ∀ i j, A i j = ((x i : Fqˣ) : Fq) * ((y j : Fqˣ) : Fq)

/-- Definitional unfolding of `IsFactorsOf`. -/
lemma isFactorsOf_def {m n : ℕ} {Fq : Type*} [Field Fq] (A : Matrix (Fin m) (Fin n) Fq)
    (X Y : Finset Fqˣ) :
    IsFactorsOf A X Y ↔
      ∃ (x : Fin m ≃ X) (y : Fin n ≃ Y),
        ∀ i j, A i j = ((x i : Fqˣ) : Fq) * ((y j : Fqˣ) : Fq) :=
  Iff.rfl

/-- Simp characterization of `IsFactorsOf`. -/
@[simp]
lemma isFactorsOf_iff {m n : ℕ} {Fq : Type*} [Field Fq] {A : Matrix (Fin m) (Fin n) Fq}
    {X Y : Finset Fqˣ} :
    IsFactorsOf A X Y ↔
      ∃ (x : Fin m ≃ X) (y : Fin n ≃ Y),
        ∀ i j, A i j = ((x i : Fqˣ) : Fq) * ((y j : Fqˣ) : Fq) :=
  Iff.rfl

/-- If `X` and `Y` are factors of `A : Matrix (Fin m) (Fin n) Fq`, then `#X = m` and `#Y = n`. -/
lemma IsFactorsOf.card_eq {m n : ℕ} {Fq : Type*} [Field Fq] {A : Matrix (Fin m) (Fin n) Fq}
    {X Y : Finset Fqˣ} (h : IsFactorsOf A X Y) : #X = m ∧ #Y = n := by
  rcases h with ⟨x, y, _⟩
  have hx : Fintype.card (Fin m) = Fintype.card X := Fintype.card_congr x
  have hy : Fintype.card (Fin n) = Fintype.card Y := Fintype.card_congr y
  rw [Fintype.card_fin, Fintype.card_coe] at hx hy
  exact ⟨hx.symm, hy.symm⟩

/-- Constructive backward direction of **Proposition 3.1** (, `main.tex:282-291`):
given a half-set `unitsToField V` factorized as `V = X · Y` with `X, Y ⊆ Fqˣ` zero-sum of sizes
`m, n`, any enumerations `x : Fin m ≃ X` and `y : Fin n ≃ Y` produce a rank-one $H(m,n)$ with
factors `X, Y` and entry set `unitsToField V`. -/
theorem rankOneHeffterArray_of_factorization {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hq : Fintype.card Fq = 2 * m * n + 1)
    {V X Y : Finset Fqˣ} (hV : BlockDesign.IsGroupHalfSet (unitsToField V))
    (hX_sum : IsZeroSumSet (unitsToField X)) (hY_sum : IsZeroSumSet (unitsToField Y))
    (hfac : IsMulFactorization V X Y) (x : Fin m ≃ X) (y : Fin n ≃ Y) :
    let A : Matrix (Fin m) (Fin n) Fq := fun i j ↦ ((x i : Fqˣ) : Fq) * ((y j : Fqˣ) : Fq)
    IsRankOneHeffterArray A ∧ IsFactorsOf A X Y ∧ matrixEntries A = unitsToField V := by
  intro A
  have hent : matrixEntries A = unitsToField V := by
    ext z
    simp only [mem_matrixEntries_iff, mem_unitsToField_iff]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨(x i : Fqˣ) * (y j : Fqˣ), hfac.1 (x i).1 (x i).2 (y j).1 (y j).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rcases (hfac.2 v hv).exists with ⟨⟨a, b⟩, ha, hb, hab⟩
      refine ⟨x.symm ⟨a, ha⟩, y.symm ⟨b, hb⟩, ?_⟩
      change ((x (x.symm ⟨a, ha⟩) : Fqˣ) : Fq) * ((y (y.symm ⟨b, hb⟩) : Fqˣ) : Fq) = (v : Fq)
      simp only [Equiv.apply_symm_apply, ← Units.val_mul, hab]
  have hrow : ∀ i : Fin m, ∑ j : Fin n, A i j = 0 := by
    intro i
    change ∑ j : Fin n, ((x i : Fqˣ) : Fq) * ((y j : Fqˣ) : Fq) = 0
    rw [← Finset.mul_sum]
    have hsumY : ∑ j : Fin n, ((y j : Fqˣ) : Fq) = ∑ b ∈ Y, (b : Fq) := by
      rw [← Finset.sum_coe_sort Y (fun b : Fqˣ ↦ (b : Fq))]
      exact Fintype.sum_equiv y (fun j ↦ ((y j : Fqˣ) : Fq)) (fun b ↦ ((b : Fqˣ) : Fq))
        (fun _ ↦ rfl)
    rw [hsumY, ← sum_unitsToField, isZeroSumSet_iff.mp hY_sum, mul_zero]
  have hcol : ∀ j : Fin n, ∑ i : Fin m, A i j = 0 := by
    intro j
    change ∑ i : Fin m, ((x i : Fqˣ) : Fq) * ((y j : Fqˣ) : Fq) = 0
    rw [← Finset.sum_mul]
    have hsumX : ∑ i : Fin m, ((x i : Fqˣ) : Fq) = ∑ a ∈ X, (a : Fq) := by
      rw [← Finset.sum_coe_sort X (fun a : Fqˣ ↦ (a : Fq))]
      exact Fintype.sum_equiv x (fun i ↦ ((x i : Fqˣ) : Fq)) (fun a ↦ ((a : Fqˣ) : Fq))
        (fun _ ↦ rfl)
    rw [hsumX, ← sum_unitsToField, isZeroSumSet_iff.mp hX_sum, zero_mul]
  have htight : IsTightHeffterArray A :=
    isTightHeffterArray_iff.mpr ⟨hq, hent ▸ hV, hrow, hcol⟩
  have hgt : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hmn_pos : 0 < m * n := by
    rw [hq, mul_assoc] at hgt
    omega
  have hm : 0 < m := Nat.pos_of_mul_pos_right hmn_pos
  have hn : 0 < n := Nat.pos_of_mul_pos_left hmn_pos
  have hrank : IsRankOneMatrix A := by
    rw [isRankOneMatrix_iff_outerProduct]
    refine ⟨fun i ↦ ((x i : Fqˣ) : Fq), fun j ↦ ((y j : Fqˣ) : Fq), ?_, ?_, fun _ _ ↦ rfl⟩
    · intro hx0
      have := congr_fun hx0 ⟨0, hm⟩
      exact (x ⟨0, hm⟩ : Fqˣ).ne_zero this
    · intro hy0
      have := congr_fun hy0 ⟨0, hn⟩
      exact (y ⟨0, hn⟩ : Fqˣ).ne_zero this
  exact ⟨isRankOneHeffterArray_iff.mpr ⟨htight, hrank⟩, ⟨x, y, fun _ _ ↦ rfl⟩, hent⟩

/-- Forward direction of **Proposition 3.1** (, `main.tex:276-281`): every rank-one
$H(m,n)$ over $\mathbb{F}_q$ yields zero-sum factors `X, Y ⊆ Fqˣ` of sizes `m, n` whose product is
a factorization of the half-set of entries of `A`. -/
theorem factorization_of_rankOneHeffterArray {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {A : Matrix (Fin m) (Fin n) Fq} (hA : IsRankOneHeffterArray A) :
    ∃ V X Y : Finset Fqˣ,
      unitsToField V = matrixEntries A ∧
      BlockDesign.IsGroupHalfSet (unitsToField V) ∧
      #X = m ∧ #Y = n ∧
      IsZeroSumSet (unitsToField X) ∧ IsZeroSumSet (unitsToField Y) ∧
      IsMulFactorization V X Y ∧ IsFactorsOf A X Y := by
  have hAtight : IsTightHeffterArray A := (isRankOneHeffterArray_iff.mp hA).1
  rcases hA.exists_unit_factors with ⟨x, y, hxy⟩
  let X : Finset Fqˣ := (Finset.univ : Finset (Fin m)).image x
  let Y : Finset Fqˣ := (Finset.univ : Finset (Fin n)).image y
  let V : Finset Fqˣ := X * Y
  have hX_card : #X = m := by
    rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ, Fintype.card_fin]
  have hY_card : #Y = n := by
    rw [Finset.card_image_of_injective _ y.injective, Finset.card_univ, Fintype.card_fin]
  have hV_eq : unitsToField V = matrixEntries A := by
    ext z
    simp only [V, X, Y, mem_unitsToField_iff, Finset.mem_mul, Finset.mem_image,
      Finset.mem_univ, true_and, mem_matrixEntries_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, j, by rw [hxy i j, Units.val_mul]⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨x i * y j, ⟨x i, ⟨i, rfl⟩, y j, ⟨j, rfl⟩, rfl⟩, by rw [hxy i j, Units.val_mul]⟩
  have hV_half : BlockDesign.IsGroupHalfSet (unitsToField V) := by
    rw [hV_eq]
    exact hAtight.isGroupHalfSet
  have hV_card : #V = m * n := by
    rw [← card_unitsToField, hV_eq, hAtight.card_matrixEntries]
  have hfac : IsMulFactorization V X Y :=
    isMulFactorization_iff_mul_eq_and_card.mpr ⟨rfl, by rw [hV_card, hX_card, hY_card]⟩
  have hadm := isAdmissiblePair_iff.mp hAtight.isAdmissiblePair
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hX_sum : IsZeroSumSet (unitsToField X) := by
    rw [isZeroSumSet_iff, sum_unitsToField, Finset.sum_image (fun _ _ _ _ h ↦ x.injective h)]
    have hcol := hAtight.col_sum_eq_zero ⟨0, hn⟩
    simp_rw [hxy] at hcol
    rw [← Finset.sum_mul] at hcol
    exact (mul_eq_zero.mp hcol).resolve_right (y ⟨0, hn⟩).ne_zero
  have hY_sum : IsZeroSumSet (unitsToField Y) := by
    rw [isZeroSumSet_iff, sum_unitsToField, Finset.sum_image (fun _ _ _ _ h ↦ y.injective h)]
    have hrow := hAtight.row_sum_eq_zero ⟨0, hm⟩
    simp_rw [hxy] at hrow
    rw [← Finset.mul_sum] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (x ⟨0, hm⟩).ne_zero
  let ex : Fin m ≃ X := Equiv.ofBijective (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (mem_univ i)⟩)
    ⟨fun _ _ h ↦ x.injective (congr_arg Subtype.val h), fun ⟨u, hu⟩ ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩⟩
  let ey : Fin n ≃ Y := Equiv.ofBijective (fun j ↦ ⟨y j, Finset.mem_image_of_mem y (mem_univ j)⟩)
    ⟨fun _ _ h ↦ y.injective (congr_arg Subtype.val h), fun ⟨u, hu⟩ ↦ by
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩⟩
  exact ⟨V, X, Y, hV_eq, hV_half, hX_card, hY_card, hX_sum, hY_sum, hfac, ⟨ex, ey, hxy⟩⟩

/-- **Proposition 3.1** (, `main.tex:270-291`): Let $q = 2mn + 1$ be a prime power.
There exists a rank-one $H(m,n)$ over $\mathbb{F}_q$ if and only if there is a half-set of
$\mathbb{F}_q$ admitting a multiplicative factorization into two zero-sum subsets of
$\mathbb{F}_q^*$ of sizes $m$ and $n$. -/
theorem proposition_3_1_characterization {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hq : Fintype.card Fq = 2 * m * n + 1) :
    (∃ A : Matrix (Fin m) (Fin n) Fq, IsRankOneHeffterArray A) ↔
      ∃ V X Y : Finset Fqˣ,
        BlockDesign.IsGroupHalfSet (unitsToField V) ∧
        #X = m ∧ #Y = n ∧
        IsZeroSumSet (unitsToField X) ∧ IsZeroSumSet (unitsToField Y) ∧
        IsMulFactorization V X Y := by
  constructor
  · rintro ⟨A, hA⟩
    rcases factorization_of_rankOneHeffterArray hA with
      ⟨V, X, Y, _, hV, hX, hY, hXs, hYs, hfac, _⟩
    exact ⟨V, X, Y, hV, hX, hY, hXs, hYs, hfac⟩
  · rintro ⟨V, X, Y, hV, hX, hY, hXs, hYs, hfac⟩
    have hx_equiv : Nonempty (Fin m ≃ X) := by
      rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hX]
    have hy_equiv : Nonempty (Fin n ≃ Y) := by
      rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hY]
    rcases hx_equiv with ⟨ex⟩
    rcases hy_equiv with ⟨ey⟩
    exact ⟨_, (rankOneHeffterArray_of_factorization hq hV hXs hYs hfac ex ey).1⟩

/-- The explicit $m \times n$ array $[r^{2ni + 2mj}]$ over $\mathbb{F}_{2mn+1}$ (`main.tex:202`,
Corollary 3.2). -/
def perfectHeffterMatrix {Fq : Type*} [Field Fq] (r : Fqˣ) (m n : ℕ) :
    Matrix (Fin m) (Fin n) Fq :=
  fun i j ↦ ((r ^ (2 * n * i.1 + 2 * m * j.1) : Fqˣ) : Fq)

/-- Entry formula for `perfectHeffterMatrix`. -/
@[simp]
lemma perfectHeffterMatrix_apply {Fq : Type*} [Field Fq] (r : Fqˣ) (m n : ℕ)
    (i : Fin m) (j : Fin n) :
    perfectHeffterMatrix r m n i j = ((r ^ (2 * n * i.1 + 2 * m * j.1) : Fqˣ) : Fq) := by
  rfl

/-- **Corollary 3.2** (, , `main.tex:302-312, 201-203`): If $(m,n)$
is an admissible pair with $m, n$ odd and coprime and $r$ is a primitive element of
$\mathbb{F}_{2mn+1}^*$, then `perfectHeffterMatrix r m n` is a rank-one $H(m,n)$ with factors
$C^{2n}$ and $C^{2m}$. -/
theorem corollary_3_2_factors {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hadm : IsAdmissiblePair m n) (hm_odd : Odd m) (hn_odd : Odd n) (hcop : Nat.Coprime m n)
    (hq : Fintype.card Fq = 2 * m * n + 1) {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) :
    IsRankOneHeffterArray (perfectHeffterMatrix r m n) ∧
      IsFactorsOf (perfectHeffterMatrix r m n)
        (cyclotomicClassUnits r (2 * n) 0) (cyclotomicClassUnits r (2 * m) 0) := by
  have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hadm
  have hqm : Fintype.card Fq = m * (2 * n) + 1 := by rw [hq]; ring
  have hqn : Fintype.card Fq = n * (2 * m) + 1 := by rw [hq]; ring
  have hq2 : Fintype.card Fq = 2 * (m * n) + 1 := by rw [hq]; ring
  have hq2' : Fintype.card Fq = (m * n) * 2 + 1 := by rw [hq]; ring
  let X := cyclotomicClassUnits r (2 * n) 0
  let Y := cyclotomicClassUnits r (2 * m) 0
  let V := cyclotomicClassUnits r 2 0
  have hord_r : orderOf r = 2 * m * n := by
    rw [orderOf_eq_card_of_zpowers_eq_top hr, natCard_units_eq, hq]
    omega
  have hX_card : #X = m := card_cyclotomicClassUnits hqm r 0
  have hY_card : #Y = n := card_cyclotomicClassUnits hqn r 0
  have hV_card : #V = m * n := card_cyclotomicClassUnits hq2' r 0
  have hX_ne : cyclotomicSubgroup Fq (2 * n) ≠ ⊥ := by
    intro hbot
    have hcard := natCard_cyclotomicSubgroup hqm
    rw [hbot, Subgroup.card_bot] at hcard
    omega
  have hY_ne : cyclotomicSubgroup Fq (2 * m) ≠ ⊥ := by
    intro hbot
    have hcard := natCard_cyclotomicSubgroup hqn
    rw [hbot, Subgroup.card_bot] at hcard
    omega
  have hX_sum : IsZeroSumSet (unitsToField X) :=
    lemma_2_1_i hX_ne (isUnionOfCosets_cyclotomicClassUnits r (2 * n) 0)
  have hY_sum : IsZeroSumSet (unitsToField Y) :=
    lemma_2_1_i hY_ne (isUnionOfCosets_cyclotomicClassUnits r (2 * m) 0)
  have hV_eq_cls : unitsToField V = cyclotomicClass r 2 0 := by
    ext z
    simp [V]
  have hV_half : BlockDesign.IsGroupHalfSet (unitsToField V) := by
    rw [hV_eq_cls]
    exact lemma_2_1_ii_prime_halfSet hq2 (hm_odd.mul hn_odd) hr
  have hsup : cyclotomicSubgroup Fq (2 * n) ⊔ cyclotomicSubgroup Fq (2 * m) =
      cyclotomicSubgroup Fq 2 := by
    apply subgroup_eq_cyclotomicSubgroup_of_natCard hq2'
    rw [(lemma_2_1_iii _ _).2, natCard_cyclotomicSubgroup hqm, natCard_cyclotomicSubgroup hqn,
      hcop.lcm_eq_mul]
  have hXY_eq : X * Y = V := by
    ext u
    have hset := (lemma_2_1_iii (cyclotomicSubgroup Fq (2 * n)) (cyclotomicSubgroup Fq (2 * m))).1
    rw [hsup] at hset
    simp only [X, Y, V, Finset.mem_mul, mem_cyclotomicClassUnits_zero_iff]
    change (∃ a ∈ (cyclotomicSubgroup Fq (2 * n) : Set Fqˣ),
      ∃ b ∈ (cyclotomicSubgroup Fq (2 * m) : Set Fqˣ), a * b = u) ↔
      u ∈ (cyclotomicSubgroup Fq 2 : Set Fqˣ)
    rw [← hset]
    rfl
  have hfac : IsMulFactorization V X Y :=
    isMulFactorization_iff_mul_eq_and_card.mpr ⟨hXY_eq, by rw [hV_card, hX_card, hY_card]⟩
  have hx_mem : ∀ i : Fin m, r ^ (2 * n * i.1) ∈ X := by
    intro i
    rw [mem_cyclotomicClassUnits_zero_iff, mem_cyclotomicSubgroup_iff]
    exact ⟨r ^ i.1, by rw [← pow_mul, mul_comm]⟩
  have hy_mem : ∀ j : Fin n, r ^ (2 * m * j.1) ∈ Y := by
    intro j
    rw [mem_cyclotomicClassUnits_zero_iff, mem_cyclotomicSubgroup_iff]
    exact ⟨r ^ j.1, by rw [← pow_mul, mul_comm]⟩
  have hx_inj : Function.Injective (fun i : Fin m ↦ (⟨r ^ (2 * n * i.1), hx_mem i⟩ : X)) := by
    intro i₁ i₂ heq
    have hpow : r ^ (2 * n * i₁.1) = r ^ (2 * n * i₂.1) := congr_arg Subtype.val heq
    have hmod := pow_inj_mod.mp hpow
    rw [hord_r] at hmod
    have h1 : 2 * n * i₁.1 < 2 * m * n := by nlinarith [i₁.2, hn2]
    have h2 : 2 * n * i₂.1 < 2 * m * n := by nlinarith [i₂.2, hn2]
    have heq' : 2 * n * i₁.1 = 2 * n * i₂.1 := by
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    have hn_pos : 0 < 2 * n := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn_pos heq')
  have hy_inj : Function.Injective (fun j : Fin n ↦ (⟨r ^ (2 * m * j.1), hy_mem j⟩ : Y)) := by
    intro j₁ j₂ heq
    have hpow : r ^ (2 * m * j₁.1) = r ^ (2 * m * j₂.1) := congr_arg Subtype.val heq
    have hmod := pow_inj_mod.mp hpow
    rw [hord_r] at hmod
    have h1 : 2 * m * j₁.1 < 2 * m * n := by nlinarith [j₁.2, hm2]
    have h2 : 2 * m * j₂.1 < 2 * m * n := by nlinarith [j₂.2, hm2]
    have heq' : 2 * m * j₁.1 = 2 * m * j₂.1 := by
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    have hm_pos : 0 < 2 * m := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos heq')
  have hx_bij : Function.Bijective (fun i : Fin m ↦ (⟨r ^ (2 * n * i.1), hx_mem i⟩ : X)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hx_inj, by
      rw [Fintype.card_fin, Fintype.card_coe, hX_card]⟩
  have hy_bij : Function.Bijective (fun j : Fin n ↦ (⟨r ^ (2 * m * j.1), hy_mem j⟩ : Y)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hy_inj, by
      rw [Fintype.card_fin, Fintype.card_coe, hY_card]⟩
  let ex : Fin m ≃ X := Equiv.ofBijective _ hx_bij
  let ey : Fin n ≃ Y := Equiv.ofBijective _ hy_bij
  have hres := rankOneHeffterArray_of_factorization hq hV_half hX_sum hY_sum hfac ex ey
  have hmat : (fun i j ↦ ((ex i : Fqˣ) : Fq) * ((ey j : Fqˣ) : Fq)) =
      perfectHeffterMatrix r m n := by
    ext i j
    simp only [ex, ey, Equiv.ofBijective_apply, perfectHeffterMatrix, ← Units.val_mul, pow_add]
  rw [hmat] at hres
  exact ⟨hres.1, hres.2.1⟩

end Factorizations

end Papers.arxiv_2210_16672
