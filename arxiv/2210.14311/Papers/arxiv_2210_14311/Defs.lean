module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.Ramsey.PolyPiecewiseSyndetic
public import PaperLib.Combinatorics.Ramsey.RadoTheorem
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2210_14311.PolyEval

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Ramsey Families, Piecewise Syndeticity, and Rado/Tree Classes for `arxiv-2210.14311`

This module formalizes the core Section 1–2 infrastructure for Matt Bowen's paper *Composite Ramsey
theorems via trees*: Ramsey predicates and Tychonoff compactness, identification of `PolySpace 0`
with `ℕ+`, non-piecewise-syndeticity of `x_n * ℙ_n` for `n ≥ 1`, finite-partition regularity
(`lemma_tech`), the polynomial van der Waerden theorem with simultaneous denominator clearing and
injective avoidance (`pvd_ambient` and `pvd`), linear and geometric Rado systems, abstract linear
and geometric Ramsey systems, and the inductive tree class `InTreeClass` ($\mathbb{T}$).

## Main declarations

- `Papers.«arxiv-2210.14311».IsRamseyOn`, `Papers.«arxiv-2210.14311».IsNatRamsey`,
  `Papers.«arxiv-2210.14311».IsPolyRamsey`, `Papers.«arxiv-2210.14311».IsFinsetRamseyOn`,
  `Papers.«arxiv-2210.14311».IsFinsetRamseyOn.exists_finset_ramsey`: Ramsey predicates and
  Tychonoff compactness principle.
- `Papers.«arxiv-2210.14311».polySpaceZeroEquiv`, `Papers.«arxiv-2210.14311».evalIntAmbient`:
  canonical equivalence `ℕ+ ≃ PolySpace 0` and integer-polynomial evaluation in `PolyAmbient n`.
- `Papers.«arxiv-2210.14311».isAddPiecewiseSyndeticSet_infinite`,
  `Papers.«arxiv-2210.14311».not_isAddPiecewiseSyndeticSet_varX_mul`,
  `Papers.«arxiv-2210.14311».lemma_tech`, `Papers.«arxiv-2210.14311».pvd_ambient`,
  `Papers.«arxiv-2210.14311».pvd`: piecewise-syndetic infinitude, failure for `x_{n+1} * ℙ_{n+1}`,
  Lemma 2.3, and Theorem 2.4.
- `Papers.«arxiv-2210.14311».RadoSystem`, `Papers.«arxiv-2210.14311».IsGeomRamseySystem`,
  `Papers.«arxiv-2210.14311».IsLinearRamseySystem`, `Papers.«arxiv-2210.14311».IntZeroPoly`,
  `Papers.«arxiv-2210.14311».compositeFamily`, `Papers.«arxiv-2210.14311».InTreeTower`,
  `Papers.«arxiv-2210.14311».composeNatFamily`, `Papers.«arxiv-2210.14311».InTreeClass`: Rado
  systems, linear/geometric Ramsey systems, and the inductive tree class $\mathbb{T}$.

## Source correspondence

- `main.tex` (`arXiv:2210.14311`):
  - Section 1 (`thm:main` setup): `IsNatRamsey`, `RadoSystem`, `composeNatFamily`, `InTreeClass`.
  - Section 2.2 (`subsection poly`): `not_isAddPiecewiseSyndeticSet_varX_mul`, `lemma_tech`
    (Lemma 2.3), `pvd` (Theorem 2.4).
  - Section 2.3 (`subs family`, `def ramsey`): `IsPolyRamsey`, `IsGeomRamseySystem`,
    `IsLinearRamseySystem`.

## Formalization notes

- `thm:main` (`main_formatted.tex`, Theorem 1.2): `IntZeroPoly` records the repaired condition
  `p.eval 0 = 0` on integral polynomials in point (2) of the inductive definition of $\mathbb{T}$.
  See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-! ### 1. Ramsey predicates and Tychonoff compactness -/

/-- A family `ℬ` of subsets of `α` is Ramsey if every finite coloring of `α` admits a
monochromatic member `B ∈ ℬ`. -/
def IsRamseyOn {α : Type*} (ℬ : Set (Set α)) : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ c : α → Fin r, ∃ B ∈ ℬ, ∃ col : Fin r, ∀ x ∈ B, c x = col

lemma isRamseyOn_def {α : Type*} (ℬ : Set (Set α)) :
    IsRamseyOn ℬ =
      (∀ (r : ℕ), 1 ≤ r → ∀ c : α → Fin r, ∃ B ∈ ℬ, ∃ col : Fin r, ∀ x ∈ B, c x = col) := by
  rfl

/-- A family `ℬ ⊆ 𝒫(ℕ+)` is Ramsey (Definition 1.1 of the paper). -/
abbrev IsNatRamsey (ℬ : Set (Set ℕ+)) : Prop := IsRamseyOn ℬ

/-- A family `ℬ ⊆ 𝒫(PolySpace n)` is `ℙ_n`-Ramsey (Definition 2.5 of the paper). -/
abbrev IsPolyRamsey (n : ℕ) (ℬ : Set (Set (PolySpace n))) : Prop := IsRamseyOn ℬ

/-- A family `ℬ` of finite subsets of `α` is Ramsey if every finite coloring of `α` admits a
monochromatic `B ∈ ℬ`. -/
def IsFinsetRamseyOn {α : Type*} (ℬ : Set (Finset α)) : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ c : α → Fin r, ∃ B ∈ ℬ, ∃ col : Fin r, ∀ x ∈ B, c x = col

lemma isFinsetRamseyOn_def {α : Type*} (ℬ : Set (Finset α)) :
    IsFinsetRamseyOn ℬ =
      (∀ (r : ℕ), 1 ≤ r → ∀ c : α → Fin r, ∃ B ∈ ℬ, ∃ col : Fin r, ∀ x ∈ B, c x = col) := by
  rfl

/-- Compactness principle for finite Ramsey families: if `ℬ` is Ramsey, then for every `r ≥ 1`
there is a finite subset `P : Finset α` whose `r`-colorings always contain a monochromatic `B ∈ ℬ`
with `B ⊆ P`. -/
theorem IsFinsetRamseyOn.exists_finset_ramsey {α : Type*} {ℬ : Set (Finset α)}
    (hℬ : IsFinsetRamseyOn ℬ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ P : Finset α, ∀ c : α → Fin r, ∃ B ∈ ℬ, B ⊆ P ∧ ∃ col : Fin r, ∀ x ∈ B, c x = col := by
  classical
  by_contra hnone
  push Not at hnone
  let _ : TopologicalSpace (Fin r) := ⊥
  have _ : DiscreteTopology (Fin r) := ⟨rfl⟩
  have _ : CompactSpace (α → Fin r) := Pi.compactSpace
  let Bad : Finset α → Set (α → Fin r) := fun P ↦
    {c : α → Fin r | ∀ B ∈ P.powerset, B ∈ ℬ → ¬ ∃ col : Fin r, ∀ x ∈ B, c x = col}
  have hBad_closed : ∀ P : Finset α, IsClosed (Bad P) := by
    intro P
    have hEq : Bad P = ⋂ B ∈ P.powerset, ⋂ (_ : B ∈ ℬ), ⋂ col : Fin r,
        {c : α → Fin r | ¬ ∀ x ∈ B, c x = col} := by
      ext c
      simp [Bad]
    rw [hEq]
    refine isClosed_biInter fun B _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun col ↦ ?_
    have hopen : IsOpen {c : α → Fin r | ∀ x ∈ B, c x = col} := by
      have hEq2 : {c : α → Fin r | ∀ x ∈ B, c x = col} =
          ⋂ x ∈ B, (fun c : α → Fin r ↦ c x) ⁻¹' {col} := by
        ext c
        simp
      rw [hEq2]
      exact B.finite_toSet.isOpen_biInter fun x _ ↦
        (isOpen_discrete {col}).preimage (continuous_apply x)
    exact hopen.isClosed_compl
  have hBad_fip : ∀ t : Finset (Finset α), (Set.univ ∩ ⋂ P ∈ t, Bad P).Nonempty := by
    intro t
    let U : Finset α := t.biUnion id
    obtain ⟨c, hc⟩ := hnone U
    refine ⟨c, Set.mem_univ c, Set.mem_iInter₂.mpr fun P hPt B hBP hBℬ ⟨col, hcol⟩ ↦ ?_⟩
    obtain ⟨x, hxB, hxne⟩ := hc B hBℬ
      ((Finset.mem_powerset.mp hBP).trans (Finset.subset_biUnion_of_mem id hPt)) col
    exact hxne (hcol x hxB)
  obtain ⟨c, _, hc⟩ := isCompact_univ.inter_iInter_nonempty Bad hBad_closed hBad_fip
  obtain ⟨B, hBℬ, col, hcol⟩ := hℬ r hr c
  exact Set.mem_iInter.mp hc B B (Finset.mem_powerset.mpr Finset.Subset.rfl) hBℬ ⟨col, hcol⟩

/-- Finite-coloring formulation of `exists_finset_ramsey` restricting colorings to `P → Fin r`. -/
theorem IsFinsetRamseyOn.exists_finset_ramsey_subtype {α : Type*} {ℬ : Set (Finset α)}
    (hℬ : IsFinsetRamseyOn ℬ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ P : Finset α, ∀ c : P → Fin r,
      ∃ B ∈ ℬ, ∃ hBP : B ⊆ P, ∃ col : Fin r, ∀ (x : α) (hx : x ∈ B), c ⟨x, hBP hx⟩ = col := by
  classical
  obtain ⟨P, hP⟩ := hℬ.exists_finset_ramsey hr
  refine ⟨P, fun c ↦ ?_⟩
  let cExt : α → Fin r := fun x ↦ if hx : x ∈ P then c ⟨x, hx⟩ else ⟨0, hr⟩
  obtain ⟨B, hBℬ, hBP, col, hcol⟩ := hP cExt
  refine ⟨B, hBℬ, hBP, col, fun x hx ↦ ?_⟩
  simpa only [cExt, hBP hx, ↓reduceDIte] using hcol x hx

/-- Equivalence between Ramseyness of a finite-subset family and its compact finitary version. -/
theorem isFinsetRamseyOn_iff_compact {α : Type*} (ℬ : Set (Finset α)) :
    IsFinsetRamseyOn ℬ ↔
      ∀ (r : ℕ), 1 ≤ r → ∃ P : Finset α,
        ∀ c : α → Fin r, ∃ B ∈ ℬ, B ⊆ P ∧ ∃ col : Fin r, ∀ x ∈ B, c x = col :=
  ⟨fun h _ hr ↦ h.exists_finset_ramsey hr, fun h r hr c ↦ by
    obtain ⟨P, hP⟩ := h r hr
    obtain ⟨B, hB, _, col, hcol⟩ := hP c
    exact ⟨B, hB, col, hcol⟩⟩

/-! ### 2. `PolySpace 0 ≃ ℕ+`, evaluation, infinitude, and Polynomial van der Waerden -/

/-- Canonical bijection between positive integers `ℕ+` and `PolySpace 0`. -/
def polySpaceZeroEquiv : ℕ+ ≃ PolySpace 0 where
  toFun k := ⟨ambientIntEquiv.symm (k : ℤ), by
    rw [isPosPoly_zero_iff, ambientIntEquiv_apply_symm]
    exact Int.natCast_pos.mpr k.pos⟩
  invFun z := ⟨(ambientIntEquiv z.1).toNat, by
    have hz := (isPosPoly_zero_iff z.1).mp z.2
    omega⟩
  left_inv k := PNat.coe_injective (by
    change (ambientIntEquiv (ambientIntEquiv.symm (k : ℤ))).toNat = (k : ℕ)
    rw [ambientIntEquiv_apply_symm]
    exact Int.toNat_natCast k)
  right_inv z := Subtype.ext (ambientIntEquiv.injective (by
    have hz := (isPosPoly_zero_iff z.1).mp z.2
    change ambientIntEquiv (ambientIntEquiv.symm (((ambientIntEquiv z.1).toNat : ℕ) : ℤ)) =
      ambientIntEquiv z.1
    rw [ambientIntEquiv_apply_symm, Int.toNat_of_nonneg hz.le]))

@[simp]
lemma polySpaceZeroEquiv_coe (k : ℕ+) :
    ambientIntEquiv (polySpaceZeroEquiv k).1 = (k : ℤ) := by
  change ambientIntEquiv (ambientIntEquiv.symm (k : ℤ)) = (k : ℤ)
  exact ambientIntEquiv_apply_symm (k : ℤ)

@[simp]
lemma polySpaceZeroEquiv_symm_coe (z : PolySpace 0) :
    ((polySpaceZeroEquiv.symm z : ℕ+) : ℤ) = ambientIntEquiv z.1 := by
  have hz := (isPosPoly_zero_iff z.1).mp z.2
  change ((ambientIntEquiv z.1).toNat : ℤ) = ambientIntEquiv z.1
  omega

@[simp]
lemma polySpaceZeroEquiv_add (a b : ℕ+) :
    polySpaceZeroEquiv (a + b) = polySpaceZeroEquiv a + polySpaceZeroEquiv b := by
  apply Subtype.ext
  apply ambientIntEquiv.injective
  simp [map_add]

@[simp]
lemma polySpaceZeroEquiv_mul (a b : ℕ+) :
    polySpaceZeroEquiv (a * b) = polySpaceZeroEquiv a * polySpaceZeroEquiv b := by
  apply Subtype.ext
  apply ambientIntEquiv.injective
  simp [ambientIntEquiv_mul]

lemma polySpaceZeroEquiv_ambientToFrac (k : ℕ+) :
    ambientToFrac 0 (polySpaceZeroEquiv k).1 = ((k : ℕ) : PolyFrac 0) := by
  rw [ambientToFrac_zero, polySpaceZeroEquiv_coe, Int.cast_natCast]

/-- Evaluate a zero-constant integral polynomial `p` at `d : PolySpace n` inside `PolyAmbient n`. -/
def evalIntAmbient {n : ℕ} (p : Polynomial ℤ) (d : PolySpace n) : PolyAmbient n :=
  ∑ j ∈ p.support, if hj : 0 < j then (p.coeff j) • posPow d.1 ⟨j, hj⟩ else 0

lemma evalIntAmbient_def {n : ℕ} (p : Polynomial ℤ) (d : PolySpace n) :
    evalIntAmbient p d =
      ∑ j ∈ p.support, if hj : 0 < j then (p.coeff j) • posPow d.1 ⟨j, hj⟩ else 0 := by
  rfl

lemma evalIntAmbient_zero_coe (p : Polynomial ℤ) (hp0 : p.eval 0 = 0) (k : ℕ+) :
    ambientIntEquiv (evalIntAmbient p (polySpaceZeroEquiv k)) = p.eval (k : ℤ) := by
  rw [evalIntAmbient_def, map_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjpos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hp0
    exact Polynomial.mem_support_iff.mp hj hp0
  have hpow : ∀ m : ℕ+,
      ambientIntEquiv (posPow (polySpaceZeroEquiv k).1 m) = (k : ℤ) ^ (m : ℕ) := by
    intro m
    induction m using PNat.recOn with
    | one => simp
    | succ m ih =>
      rw [posPow_succ, ambientIntEquiv_mul, ih, polySpaceZeroEquiv_coe, PNat.add_coe,
        PNat.one_coe, pow_succ]
  simp only [hjpos, ↓reduceDIte, map_zsmul, hpow ⟨j, hjpos⟩, PNat.mk_coe, zsmul_eq_mul]
  rfl

lemma evalFrac_embedIntPoly_eq {n : ℕ} (p : Polynomial ℤ) (hp0 : p.eval 0 = 0)
    (d : PolySpace n) :
    evalFrac (embedIntPoly n p hp0) d.1 = ambientToFrac n (evalIntAmbient p d) :=
  evalFrac_embedIntPoly n p hp0 d.1

lemma evalFrac_compAmbient_embedIntPoly {n : ℕ} (p : Polynomial ℤ) (hp0 : p.eval 0 = 0)
    (b : PolySpace (n + 1)) {d b' : PolySpace n}
    (hb : evalFrac b.1 d.1 = ambientToFrac n b'.1) :
    evalFrac (compAmbient (embedIntPoly n p hp0) b.1) d.1 =
      ambientToFrac n (evalIntAmbient p b') := by
  rw [evalFrac_compAmbient, hb, ← evalFrac_def]
  exact evalFrac_embedIntPoly_eq p hp0 b'

/-- Every `PolySpace n` is nonempty. -/
instance (n : ℕ) : Nonempty (PolySpace n) :=
  match n with
  | 0 => ⟨polySpaceZeroEquiv 1⟩
  | k + 1 => ⟨varXPos k⟩

/-- Multiplication by a fixed element of `PolySpace n` is injective on `PolySpace n`. -/
theorem mul_right_injective_polySpace {n : ℕ} (c : PolySpace n) :
    Function.Injective (fun x : PolySpace n ↦ c * x) := by
  intro x₁ x₂ hx
  apply Subtype.ext
  apply ambientToFrac_injective n
  have hfrac := congrArg (fun z : PolySpace n ↦ ambientToFrac n z.1) hx
  simp only [polySpace_coe_mul, map_mul] at hfrac
  exact mul_left_cancel₀ c.2.isPosFrac_ambientToFrac.ne_zero hfrac

/-- Positive-integer `nsmul` on `PolySpace n` is injective in the multiplier. -/
theorem nsmul_pnat_injective_polySpace {n : ℕ} (d : PolySpace n) :
    Function.Injective (fun k : ℕ+ ↦ smulPos k d) := by
  intro k₁ k₂ hk
  apply PNat.coe_injective
  have hfrac := congrArg (fun z : PolySpace n ↦ ambientToFrac n z.1) hk
  simp only [smulPos_coe, map_nsmul, nsmul_eq_mul] at hfrac
  have hnat : ((k₁ : ℕ) : PolyFrac n) = ((k₂ : ℕ) : PolyFrac n) :=
    mul_right_cancel₀ d.2.isPosFrac_ambientToFrac.ne_zero hfrac
  exact polyFrac_natCast_injective n hnat

private lemma isAddThickSet_addEquiv_iff {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    (e : S ≃+ T) {U : Set S} :
    Set.IsAddThickSet (e '' U) ↔ Set.IsAddThickSet U := by
  classical
  simp only [Set.isAddThickSet_iff]
  constructor
  · intro hU F
    obtain ⟨s, hs⟩ := hU (F.image e)
    refine ⟨e.symm s, fun t htF ↦ ?_⟩
    obtain ⟨u, huU, huEq⟩ := hs (e t) (Finset.mem_image_of_mem e htF)
    have hval : t + e.symm s = u := by
      apply e.injective
      rw [map_add, e.apply_symm_apply, huEq]
    exact hval ▸ huU
  · intro hU F
    obtain ⟨s, hs⟩ := hU (F.image e.symm)
    refine ⟨e s, fun t htF ↦ ?_⟩
    refine ⟨e.symm t + s, hs (e.symm t) (Finset.mem_image_of_mem e.symm htF), ?_⟩
    rw [map_add, e.apply_symm_apply]

private lemma isAddPiecewiseSyndeticSet_addEquiv_iff {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    (e : S ≃+ T) {A : Set S} :
    Set.IsAddPiecewiseSyndeticSet (e '' A) ↔ Set.IsAddPiecewiseSyndeticSet A := by
  classical
  simp only [Set.isAddPiecewiseSyndeticSet_iff]
  constructor
  · rintro ⟨G, ⟨g₀, hg₀⟩, hT⟩
    refine ⟨G.image e.symm, ⟨e.symm g₀, Finset.mem_image_of_mem e.symm hg₀⟩, ?_⟩
    have hEq : (⋃ t ∈ G.image e.symm, Set.leftAddPreimageSet t A) =
        e.symm '' (⋃ g ∈ G, Set.leftAddPreimageSet g (e '' A)) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_image, Set.mem_leftAddPreimageSet_iff, Set.mem_image]
      constructor
      · rintro ⟨t, ⟨g, hgG, rfl⟩, hx⟩
        refine ⟨e x, ⟨g, hgG, e.symm g + x, hx, ?_⟩, e.symm_apply_apply x⟩
        rw [map_add, e.apply_symm_apply]
      · rintro ⟨y, ⟨g, hgG, a, haA, hga⟩, rfl⟩
        refine ⟨e.symm g, ⟨g, hgG, rfl⟩, ?_⟩
        have ha_eq : e.symm g + e.symm y = a := by
          apply e.injective
          rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hga]
        exact ha_eq ▸ haA
    rw [hEq]
    exact (isAddThickSet_addEquiv_iff e.symm).mpr hT
  · rintro ⟨G, ⟨g₀, hg₀⟩, hT⟩
    refine ⟨G.image e, ⟨e g₀, Finset.mem_image_of_mem e hg₀⟩, ?_⟩
    have hEq : (⋃ g ∈ G.image e, Set.leftAddPreimageSet g (e '' A)) =
        e '' (⋃ t ∈ G, Set.leftAddPreimageSet t A) := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_image, Set.mem_leftAddPreimageSet_iff, Set.mem_image]
      constructor
      · rintro ⟨g, ⟨t, htG, rfl⟩, a, haA, hga⟩
        refine ⟨e.symm y, ⟨t, htG, ?_⟩, e.apply_symm_apply y⟩
        have ha_eq : t + e.symm y = a := by
          apply e.injective
          rw [map_add, e.apply_symm_apply, hga]
        exact ha_eq ▸ haA
      · rintro ⟨x, ⟨t, htG, hx⟩, rfl⟩
        exact ⟨e t, ⟨t, htG, rfl⟩, t + x, hx, map_add e t x⟩
    rw [hEq]
    exact (isAddThickSet_addEquiv_iff e).mpr hT

/-- Every additively piecewise syndetic subset of `PolySpace n` is infinite. -/
theorem isAddPiecewiseSyndeticSet_infinite {n : ℕ} {A : Set (PolySpace n)}
    (hA : Set.IsAddPiecewiseSyndeticSet A) : A.Infinite := by
  classical
  intro hAfin
  have hImg : Set.IsAddPiecewiseSyndeticSet ((polySpaceAddEquiv n) '' A) :=
    (isAddPiecewiseSyndeticSet_addEquiv_iff (polySpaceAddEquiv n)).mpr hA
  have hAmb : Set.IsAddPiecewiseSyndeticSet (Subtype.val '' A) := by
    have hEq : (Subtype.val : posAddSubsemigroup n → PolyAmbient n) ''
        ((polySpaceAddEquiv n) '' A) = Subtype.val '' A := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, (polySpaceAddEquiv_coe a).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨polySpaceAddEquiv n a, ⟨a, ha, rfl⟩, polySpaceAddEquiv_coe a⟩
    rw [← hEq]
    exact (Set.isAddPiecewiseSyndeticSet_image_val_iff
      (isAddThickSet_posAddSubsemigroup n)).mpr hImg
  rw [Set.isAddPiecewiseSyndeticSet_iff] at hAmb
  obtain ⟨G, _, hT⟩ := hAmb
  let B : Finset (PolyAmbient n) := hAfin.toFinset.image Subtype.val
  let Tbound : Finset (PolyAmbient n) := (G ×ˢ B).image fun gb ↦ gb.2 - gb.1
  have hTsub : (⋃ g ∈ G, Set.leftAddPreimageSet g (Subtype.val '' A)) ⊆
      (Tbound : Set (PolyAmbient n)) := by
    intro s hs
    obtain ⟨g, hgG, a, haA, hgs⟩ := Set.mem_iUnion₂.mp hs
    refine Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(g, a.1), Finset.mem_product.mpr ⟨hgG, ?_⟩, ?_⟩)
    · exact Finset.mem_image_of_mem Subtype.val (hAfin.mem_toFinset.mpr haA)
    · dsimp only; rw [hgs]; abel
  let d₀ : PolySpace n := Classical.arbitrary (PolySpace n)
  let N : ℕ := Tbound.card + 1
  let F : Finset (PolyAmbient n) :=
    (Finset.range N).image fun k ↦ (smulPos ⟨k + 1, Nat.succ_pos k⟩ d₀).1
  have hFcard : F.card = N := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range N
    · intro i j hij
      have h1 : smulPos ⟨i + 1, Nat.succ_pos i⟩ d₀ = smulPos ⟨j + 1, Nat.succ_pos j⟩ d₀ :=
        Subtype.ext hij
      have h2 := congrArg PNat.val (nsmul_pnat_injective_polySpace d₀ h1)
      simpa using h2
  obtain ⟨s, hs⟩ := (Set.isAddThickSet_iff.mp hT) F
  let Fshift : Finset (PolyAmbient n) := F.image (· + s)
  have hFshift_sub : Fshift ⊆ Tbound := fun y hy ↦ by
    obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hy
    exact hTsub (hs t htF)
  have hFshift_card : Fshift.card = F.card :=
    Finset.card_image_of_injective F (add_left_injective s)
  have hle : N ≤ Tbound.card := by
    rw [← hFcard, ← hFshift_card]
    exact Finset.card_le_card hFshift_sub
  omega

/-- For `n ≥ 1`, `x_n * ℙ_n` is not additively piecewise syndetic in `ℙ_n` (Section 2.2 remark). -/
theorem not_isAddPiecewiseSyndeticSet_varX_mul (n : ℕ) :
    ¬ Set.IsAddPiecewiseSyndeticSet
      {p : PolySpace (n + 1) | ∃ q : PolySpace (n + 1), p = varXPos n * q} := by
  classical
  intro hPS
  rw [Set.isAddPiecewiseSyndeticSet_iff] at hPS
  obtain ⟨G, _, hT⟩ := hPS
  let A : Set (PolySpace (n + 1)) :=
    {p : PolySpace (n + 1) | ∃ q : PolySpace (n + 1), p = varXPos n * q}
  have hcoeff1_A : ∀ p ∈ A, (toPoly p.1).coeff 1 = 0 := by
    rintro p ⟨q, rfl⟩
    rw [polySpace_coe_mul, map_mul, varXPos_coe, toPoly_varX, Polynomial.coeff_X_mul,
      coeff_zero_toPoly]
  let F : Finset (PolySpace (n + 1)) :=
    (Finset.range (G.card + 1)).image fun k ↦ smulPos k.succPNat (varXPos n)
  obtain ⟨s, hs⟩ := (Set.isAddThickSet_iff.mp hT) F
  have hpick : ∀ k : ℕ, k ∈ Finset.range (G.card + 1) → ∃ g ∈ G,
      (toPoly (g + smulPos k.succPNat (varXPos n) + s).1).coeff 1 = 0 := by
    intro k hk
    have hmem := hs (smulPos k.succPNat (varXPos n))
      (Finset.mem_image_of_mem _ hk)
    obtain ⟨g, hgG, hgs⟩ := Set.mem_iUnion₂.mp hmem
    rw [Set.mem_leftAddPreimageSet_iff] at hgs
    refine ⟨g, hgG, ?_⟩
    simpa only [add_assoc] using hcoeff1_A _ hgs
  let g : ℕ → PolySpace (n + 1) := fun k ↦
    if hk : k ∈ Finset.range (G.card + 1) then (hpick k hk).choose else varXPos n
  have hgG : ∀ k ∈ Finset.range (G.card + 1), g k ∈ G := fun k hk ↦ by
    simp only [g, hk, ↓reduceDIte]
    exact (hpick k hk).choose_spec.1
  have hgcoeff : ∀ k ∈ Finset.range (G.card + 1),
      (toPoly (g k + smulPos k.succPNat (varXPos n) + s).1).coeff 1 = 0 :=
    fun k hk ↦ by
      simp only [g, hk, ↓reduceDIte]
      exact (hpick k hk).choose_spec.2
  have hnot_inj : ¬ Set.InjOn g (Finset.range (G.card + 1) : Set ℕ) := by
    intro hinj
    have hcard : (Finset.range (G.card + 1)).card ≤ G.card :=
      Finset.card_le_card_of_injOn g (fun k hk ↦ hgG k hk) hinj
    rw [Finset.card_range] at hcard
    omega
  simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnot_inj
  obtain ⟨k₁, hk₁, k₂, hk₂, hgeq, hkne⟩ := hnot_inj
  have hc1 := hgcoeff k₁ hk₁
  have hc2 := hgcoeff k₂ hk₂
  rw [hgeq] at hc1
  have hsmul_coeff : ∀ (u v : PolySpace (n + 1)) (k : ℕ),
      (toPoly (u + smulPos k.succPNat (varXPos n) + v).1).coeff 1 =
        (toPoly u.1).coeff 1 + ((k + 1 : ℕ) : PolyFrac n) + (toPoly v.1).coeff 1 := by
    intro u v k
    rw [polySpace_coe_add, polySpace_coe_add, smulPos_coe, varXPos_coe, map_add, map_add,
      map_nsmul, toPoly_varX, nsmul_eq_mul, ← Polynomial.C_eq_natCast, Polynomial.coeff_add,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  rw [hsmul_coeff (g k₂) s k₁] at hc1
  rw [hsmul_coeff (g k₂) s k₂] at hc2
  have hfrac : ((k₁ + 1 : ℕ) : PolyFrac n) = ((k₂ + 1 : ℕ) : PolyFrac n) := by
    linear_combination hc1 - hc2
  have hnat : k₁ + 1 = k₂ + 1 := polyFrac_natCast_injective n hfrac
  exact hkne (by omega)

/-- **Lemma 2.3 (`lemma tech`)**: if `A ⊆ PolySpace n` is additively piecewise syndetic and covered
by finitely many sets `C i` (`i ∈ I`), then `A ∩ C i` is additively piecewise syndetic for some
`i ∈ I`. -/
theorem lemma_tech {n : ℕ} {ι : Type*} {A : Set (PolySpace n)}
    (hA : Set.IsAddPiecewiseSyndeticSet A) {I : Finset ι} {C : ι → Set (PolySpace n)}
    (hcov : A ⊆ ⋃ i ∈ I, C i) :
    ∃ i ∈ I, Set.IsAddPiecewiseSyndeticSet (A ∩ C i) :=
  PaperLib.Set.IsAddPiecewiseSyndeticSet.exists_mem_inter_isAddPiecewiseSyndeticSet hA hcov

/-- Generalized Theorem 2.4 (`pvd_ambient_ne_one`): like `pvd_ambient`, and additionally ensures
`ambientToFrac n (w p) ≠ 1` for every `p ∈ P`. -/
theorem pvd_ambient_ne_one {n : ℕ} (P : Finset (PolyAmbient (n + 1)))
    {A : Set (PolySpace n)} (hA : Set.IsAddPiecewiseSyndeticSet A)
    (Avoid : Finset (PolySpace n)) :
    ∃ (d : PolySpace n) (w : PolyAmbient (n + 1) → PolyAmbient n),
      d ∉ Avoid ∧
      Set.InjOn (fun p ↦ evalFrac p d.1) (P : Set (PolyAmbient (n + 1))) ∧
      (∀ p ∈ P, evalFrac p d.1 = ambientToFrac n (w p) ∧ (IsPosPoly p → IsPosPoly (w p))) ∧
      (∀ p ∈ P, ambientToFrac n (w p) ≠ 1) ∧
      Set.IsAddPiecewiseSyndeticSet
        (A ∩ ⋂ p ∈ P, {a : PolySpace n | ∃ b ∈ A, b.1 = a.1 + w p}) := by
  classical
  obtain ⟨v₀, w₀, _, hclear⟩ := exists_clearEval_finset n P
  obtain ⟨R₀, hR₀⟩ := exists_scale_avoid_evalFrac_inj_ne_one n P (Avoid.image Subtype.val) v₀
  let D : ℕ := (P.biUnion fun p ↦ (toPoly p).support).sup id
  let ι : Type := {p : PolyAmbient (n + 1) // p ∈ P} × Fin (D + 1)
  let vec : PolyAmbient (n + 1) → ι → Polynomial ℤ := fun p i ↦
    if i.1.1 = p ∧ 0 < i.2.1 ∧ i.2.1 ∈ (toPoly p).support then Polynomial.X ^ i.2.1 else 0
  let F : Finset (ι → Polynomial ℤ) := P.image vec
  have hF0 : ∀ q ∈ F, ∀ i : ι, (q i).eval 0 = 0 := by
    intro q hq i
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [vec]
    split_ifs with hi
    · rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.ne_of_gt hi.2.1)]
    · simp
  let v : ι → PolyAmbient n := fun i ↦ w₀ i.1.1 i.2.1
  let A' : Set (posAddSubsemigroup n) := (polySpaceAddEquiv n) '' A
  have hA' : Set.IsAddPiecewiseSyndeticSet A' :=
    (isAddPiecewiseSyndeticSet_addEquiv_iff (polySpaceAddEquiv n)).mpr hA
  obtain ⟨k, hk1, hk_avoid, hk_PS⟩ :=
    hA'.exists_poly_shift_notMem_of_addSubsemigroup (isAddThickSet_posAddSubsemigroup n) F hF0 v
      (Finset.Iio (R₀ : ℕ))
  let kP : ℕ+ := ⟨k, hk1⟩
  have hk_ge : R₀ ≤ kP := by
    change (R₀ : ℕ) ≤ k
    by_contra hlt
    exact hk_avoid (Finset.mem_Iio.mpr (by omega))
  obtain ⟨hd_avoid, hinj, hne_one⟩ := hR₀ kP hk_ge
  let d : PolySpace n := smulPos kP v₀
  let w : PolyAmbient (n + 1) → PolyAmbient n := fun p ↦
    ∑ j ∈ (toPoly p).support, ((k : ℕ) ^ j) • w₀ p j
  have hd_notMem : d ∉ Avoid := fun hdA ↦
    hd_avoid (Finset.mem_image.mpr ⟨d, hdA, smulPos_coe kP v₀⟩)
  have hsum_eq : ∀ p ∈ P,
      (∑ i : ι, ((vec p i).eval (k : ℤ)) • v i) = w p := by
    intro p hp
    have hpi_supp : ∀ j ∈ (toPoly p).support, j < D + 1 := by
      intro j hj
      have hle : j ≤ D := Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨p, hp, hj⟩)
      omega
    have hsplit : (∑ i : ι, ((vec p i).eval (k : ℤ)) • v i) =
        ∑ q : {q : PolyAmbient (n + 1) // q ∈ P},
          ∑ j : Fin (D + 1), ((vec p (q, j)).eval (k : ℤ)) • v (q, j) :=
      Fintype.sum_prod_type _
    rw [hsplit, Finset.sum_eq_single ⟨p, hp⟩]
    · simp only [vec, v, true_and]
      have hfin : (∑ j : Fin (D + 1),
          ((if 0 < j.1 ∧ j.1 ∈ (toPoly p).support then (Polynomial.X ^ j.1 : Polynomial ℤ)
            else 0).eval (k : ℤ)) • w₀ p j.1) =
          ∑ j ∈ Finset.range (D + 1),
            if j ∈ (toPoly p).support then ((k : ℕ) ^ j) • w₀ p j else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦
          ((if 0 < j ∧ j ∈ (toPoly p).support then (Polynomial.X ^ j : Polynomial ℤ)
            else 0).eval (k : ℤ)) • w₀ p j) (D + 1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ (toPoly p).support
        · have hj0 : 0 < j := by
            by_contra h0
            have hjeq : j = 0 := by omega
            exact Polynomial.mem_support_iff.mp hj (hjeq ▸ coeff_zero_toPoly p)
          simp only [hj0, hj, and_self, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X,
            ← Nat.cast_pow, natCast_zsmul]
        · simp [hj]
      rw [hfin, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun j _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun hj ↦ hpi_supp j hj
    · intro q _ hqp
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : q.1 ≠ p := fun heq ↦ hqp (Subtype.ext heq)
      simp [vec, hne]
    · intro hnot
      exact absurd (Finset.mem_univ (⟨p, hp⟩ : {q : PolyAmbient (n + 1) // q ∈ P})) hnot
  have heq_set : (polySpaceAddEquiv n) '' (A ∩ ⋂ p ∈ P,
      {a : PolySpace n | ∃ b ∈ A, b.1 = a.1 + w p}) =
      A' ∩ ⋂ q ∈ F, {a : posAddSubsemigroup n |
        (a : PolyAmbient n) + ∑ i, ((q i).eval (k : ℤ)) • v i ∈ Subtype.val '' A'} := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ⟨haA, haP⟩, rfl⟩
      refine ⟨⟨a, haA, rfl⟩, fun q hq ↦ ?_⟩
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨b, hbA, hbeq⟩ := haP p hpP
      refine ⟨polySpaceAddEquiv n b, ⟨b, hbA, rfl⟩, ?_⟩
      rw [hsum_eq p hpP]
      simp only [polySpaceAddEquiv_coe]
      exact hbeq
    · rintro ⟨⟨a, haA, rfl⟩, haF⟩
      refine ⟨a, ⟨haA, fun p hpP ↦ ?_⟩, rfl⟩
      have hmem := haF (vec p) (Finset.mem_image_of_mem vec hpP)
      obtain ⟨u, ⟨b, hbA, rfl⟩, hbeq⟩ := hmem
      refine ⟨b, hbA, ?_⟩
      rw [hsum_eq p hpP] at hbeq
      simp only [polySpaceAddEquiv_coe] at hbeq
      exact hbeq
  have hPS_out : Set.IsAddPiecewiseSyndeticSet
      (A ∩ ⋂ p ∈ P, {a : PolySpace n | ∃ b ∈ A, b.1 = a.1 + w p}) := by
    rw [← isAddPiecewiseSyndeticSet_addEquiv_iff (polySpaceAddEquiv n), heq_set]
    exact hk_PS
  have hclear' : ∀ p ∈ P,
      evalFrac p d.1 = ambientToFrac n (w p) ∧ (IsPosPoly p → IsPosPoly (w p)) := by
    intro p hp
    have hcl := hclear p hp kP
    have hkP : (kP : ℕ) = k := rfl
    rw [← smulPos_coe kP v₀, hkP] at hcl
    exact hcl
  refine ⟨d, w, hd_notMem, ?_, hclear', fun p hp ↦ ?_, hPS_out⟩
  · simpa only [d, smulPos_coe] using hinj
  · rw [← (hclear' p hp).1]
    simpa only [d, smulPos_coe] using hne_one p hp

/-- Generalized Theorem 2.4 (`pvd_ambient`): for finite `P ⊂ PolyAmbient (n + 1)`, additively
piecewise syndetic `A ⊆ PolySpace n`, and finite `Avoid ⊂ PolySpace n`, there exist
`d ∈ PolySpace n` outside `Avoid` and evaluated offsets `w p : PolyAmbient n` (`IsPosPoly (w p)`
whenever `IsPosPoly p`) such that `evalFrac · d` is injective on `P`,
`evalFrac p d = ambientToFrac n (w p)`, and
`A ∩ ⋂ p ∈ P, {a | ∃ b ∈ A, b.1 = a.1 + w p}` is additively piecewise syndetic. -/
theorem pvd_ambient {n : ℕ} (P : Finset (PolyAmbient (n + 1)))
    {A : Set (PolySpace n)} (hA : Set.IsAddPiecewiseSyndeticSet A)
    (Avoid : Finset (PolySpace n)) :
    ∃ (d : PolySpace n) (w : PolyAmbient (n + 1) → PolyAmbient n),
      d ∉ Avoid ∧
      Set.InjOn (fun p ↦ evalFrac p d.1) (P : Set (PolyAmbient (n + 1))) ∧
      (∀ p ∈ P, evalFrac p d.1 = ambientToFrac n (w p) ∧ (IsPosPoly p → IsPosPoly (w p))) ∧
      Set.IsAddPiecewiseSyndeticSet
        (A ∩ ⋂ p ∈ P, {a : PolySpace n | ∃ b ∈ A, b.1 = a.1 + w p}) := by
  obtain ⟨d, w, hd, hinj, hclear, _, hPS⟩ := pvd_ambient_ne_one P hA Avoid
  exact ⟨d, w, hd, hinj, hclear, hPS⟩

/-- **Theorem 2.4 (`pvd`)**: piecewise-syndetic polynomial van der Waerden theorem in `ℙ_n`. -/
theorem pvd {n : ℕ} (P : Finset (PolySpace (n + 1))) {A : Set (PolySpace n)}
    (hA : Set.IsAddPiecewiseSyndeticSet A) :
    ∃ (d : PolySpace n) (evalP : PolySpace (n + 1) → PolySpace n),
      (∀ p ∈ P, evalFrac p.1 d.1 = ambientToFrac n (evalP p).1) ∧
      Set.IsAddPiecewiseSyndeticSet (A ∩ ⋂ p ∈ P, Set.leftAddPreimageSet (evalP p) A) := by
  classical
  let P_amb : Finset (PolyAmbient (n + 1)) := P.image Subtype.val
  obtain ⟨d, w, _, _, hclear, hPS⟩ := pvd_ambient P_amb hA ∅
  let evalP : PolySpace (n + 1) → PolySpace n := fun p ↦
    if hp : p ∈ P then ⟨w p.1, (hclear p.1 (Finset.mem_image_of_mem Subtype.val hp)).2 p.2⟩
    else Classical.arbitrary (PolySpace n)
  refine ⟨d, evalP, fun p hp ↦ ?_, ?_⟩
  · simpa only [evalP, hp, ↓reduceDIte] using
      (hclear p.1 (Finset.mem_image_of_mem Subtype.val hp)).1
  · refine hPS.mono ?_
    intro a ⟨haA, haP⟩
    refine ⟨haA, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    obtain ⟨b, hbA, hbeq⟩ := Set.mem_iInter₂.mp haP p.1 (Finset.mem_image_of_mem Subtype.val hp)
    rw [Set.mem_leftAddPreimageSet_iff]
    have hsub : evalP p + a = b := Subtype.ext (by
      simp only [evalP, hp, ↓reduceDIte, polySpace_coe_add]
      rw [add_comm, ← hbeq])
    exact hsub ▸ hbA

/-! ### 3. Linear and geometric Rado systems, abstract Ramsey systems, and `InTreeClass` -/

section RadoAndTree

/-- A finite homogeneous linear system `A * x = 0` satisfying Rado's columns condition. -/
structure RadoSystem where
  /-- Number of linear equations (rows). -/
  rows : ℕ
  /-- Number of variables (columns). -/
  cols : ℕ
  [colsNonempty : Nonempty (Fin cols)]
  /-- Integer coefficient matrix of the homogeneous system. -/
  mat : Matrix (Fin rows) (Fin cols) ℤ
  colsCond : (mat.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition

attribute [local instance] RadoSystem.colsNonempty

namespace RadoSystem

/-- Linear Rado configurations in `ℕ+` generated by a `RadoSystem`. -/
def linearNatSet (S : RadoSystem) : Set (Finset ℕ+) :=
  {B : Finset ℕ+ | ∃ x : Fin S.cols → ℕ+,
    S.mat.mulVec (fun j ↦ (x j : ℤ)) = 0 ∧ B = Finset.univ.image x}

lemma mem_linearNatSet_iff (S : RadoSystem) {B : Finset ℕ+} :
    B ∈ S.linearNatSet ↔ ∃ x : Fin S.cols → ℕ+,
      S.mat.mulVec (fun j ↦ (x j : ℤ)) = 0 ∧ B = Finset.univ.image x := by rfl

/-- Linear Rado configurations in `PolySpace n` generated by a `RadoSystem`. -/
def linearPolySet (S : RadoSystem) (n : ℕ) : Set (Finset (PolySpace n)) :=
  {B : Finset (PolySpace n) | ∃ y : Fin S.cols → PolySpace n,
    (∀ i : Fin S.rows, ∑ j : Fin S.cols, S.mat i j • (y j).1 = 0) ∧
    (B : Set (PolySpace n)) = Set.range y}

lemma mem_linearPolySet_iff (S : RadoSystem) {n : ℕ} {B : Finset (PolySpace n)} :
    B ∈ S.linearPolySet n ↔ ∃ y : Fin S.cols → PolySpace n,
      (∀ i : Fin S.rows, ∑ j : Fin S.cols, S.mat i j • (y j).1 = 0) ∧
      (B : Set (PolySpace n)) = Set.range y := by rfl

/-- Every element of `PolySpace (n + 1)` has `ambientToFrac (n + 1) p.1 ≠ 1`. -/
lemma ambientToFrac_succ_ne_one {n : ℕ} (p : PolySpace (n + 1)) :
    ambientToFrac (n + 1) p.1 ≠ 1 := by
  intro h1
  let ev₂ : Polynomial (PolyFrac n) →+* PolyFrac (n + 1) :=
    Polynomial.eval₂RingHom (embedFrac n)
      (algebraMap (PolyBase (n + 1)) (PolyFrac (n + 1)) (MvPolynomial.X 0))
  have hpoly : toPoly p.1 = 1 := by
    apply eval₂_embedFrac_injective n
    change ev₂ (toPoly p.1) = ev₂ 1
    rw [map_one]
    exact (ambientToFrac_succ n p.1).symm.trans h1
  have hc := congrArg (fun r : Polynomial (PolyFrac n) ↦ r.coeff 0) hpoly
  simp [coeff_zero_toPoly] at hc

/-- At level `0`, `ambientToFrac 0 z.1 ≠ 1` iff `1 < polySpaceZeroEquiv.symm z`. -/
lemma ambientToFrac_zero_ne_one_iff (z : PolySpace 0) :
    ambientToFrac 0 z.1 ≠ 1 ↔ 1 < polySpaceZeroEquiv.symm z := by
  have hz : z = polySpaceZeroEquiv (polySpaceZeroEquiv.symm z) :=
    (polySpaceZeroEquiv.apply_symm_apply z).symm
  conv_lhs => rw [hz, polySpaceZeroEquiv_ambientToFrac]
  constructor
  · intro hne
    by_contra hle
    have h1 : (polySpaceZeroEquiv.symm z : ℕ) = 1 := by
      have hp : 1 ≤ (polySpaceZeroEquiv.symm z : ℕ) := (polySpaceZeroEquiv.symm z).pos
      have hle' : ¬ 1 < (polySpaceZeroEquiv.symm z : ℕ) := hle
      omega
    exact hne (by simp [h1])
  · intro hlt heq
    have h1 : ((polySpaceZeroEquiv.symm z : ℕ) : PolyFrac 0) = ((1 : ℕ) : PolyFrac 0) := by
      simpa using heq
    have hnat : (polySpaceZeroEquiv.symm z : ℕ) = 1 := polyFrac_natCast_injective 0 h1
    have hlt' : 1 < (polySpaceZeroEquiv.symm z : ℕ) := hlt
    omega

/-- Geometric (multiplicative) Rado configurations in `ℕ+` generated by a `RadoSystem`,
excluding the multiplicative identity `1` (matching `n ↦ 2^n` for `n ∈ ℕ+`). -/
def geomNatSet (S : RadoSystem) : Set (Finset ℕ+) :=
  {B : Finset ℕ+ | ∃ x : Fin S.cols → ℕ+,
    (∀ j : Fin S.cols, 1 < x j) ∧
    (∀ i : Fin S.rows,
      ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < S.mat i j), x j ^ (S.mat i j).natAbs =
        ∏ j ∈ Finset.univ.filter (fun j ↦ S.mat i j < 0), x j ^ (S.mat i j).natAbs) ∧
    B = Finset.univ.image x}

lemma mem_geomNatSet_iff (S : RadoSystem) {B : Finset ℕ+} :
    B ∈ S.geomNatSet ↔ ∃ x : Fin S.cols → ℕ+,
      (∀ j : Fin S.cols, 1 < x j) ∧
      (∀ i : Fin S.rows,
        ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < S.mat i j), x j ^ (S.mat i j).natAbs =
          ∏ j ∈ Finset.univ.filter (fun j ↦ S.mat i j < 0), x j ^ (S.mat i j).natAbs) ∧
      B = Finset.univ.image x := by rfl

/-- Geometric (multiplicative) Rado tuple predicate in `PolySpace n` generated by a `RadoSystem`,
excluding the multiplicative identity `1`. -/
def geomTuplePred (S : RadoSystem) (n : ℕ) (t : Fin S.cols → PolySpace n) : Prop :=
  (∀ j : Fin S.cols, ambientToFrac n (t j).1 ≠ 1) ∧
  ∀ i : Fin S.rows, ∏ j : Fin S.cols, (ambientToFrac n (t j).1) ^ S.mat i j = 1

lemma geomTuplePred_iff (S : RadoSystem) {n : ℕ} {t : Fin S.cols → PolySpace n} :
    S.geomTuplePred n t ↔
      (∀ j : Fin S.cols, ambientToFrac n (t j).1 ≠ 1) ∧
      ∀ i : Fin S.rows, ∏ j : Fin S.cols, (ambientToFrac n (t j).1) ^ S.mat i j = 1 := by rfl

/-- Geometric Rado configurations in `PolySpace n` as finite subsets. -/
def geomPolySet (S : RadoSystem) (n : ℕ) : Set (Finset (PolySpace n)) :=
  {B : Finset (PolySpace n) | ∃ t : Fin S.cols → PolySpace n,
    S.geomTuplePred n t ∧ (B : Set (PolySpace n)) = Set.range t}

lemma mem_geomPolySet_iff (S : RadoSystem) {n : ℕ} {B : Finset (PolySpace n)} :
    B ∈ S.geomPolySet n ↔ ∃ t : Fin S.cols → PolySpace n,
      S.geomTuplePred n t ∧ (B : Set (PolySpace n)) = Set.range t := by rfl

theorem linearPolySet_zero_iff (S : RadoSystem) (B : Finset (PolySpace 0)) :
    B ∈ S.linearPolySet 0 ↔ B.image polySpaceZeroEquiv.symm ∈ S.linearNatSet := by
  classical
  constructor
  · rintro ⟨y, hy, hyB⟩
    refine ⟨fun j ↦ polySpaceZeroEquiv.symm (y j), ?_, ?_⟩
    · ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hi := congrArg ambientIntEquiv (hy i)
      simp only [map_sum, map_zsmul, zsmul_eq_mul, map_zero, polySpaceZeroEquiv_symm_coe] at hi ⊢
      exact hi
    · ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hzB, rfl⟩
        have hzR : z ∈ Set.range y := hyB ▸ Finset.mem_coe.mpr hzB
        obtain ⟨j, hj⟩ := hzR
        exact ⟨j, congrArg polySpaceZeroEquiv.symm hj⟩
      · rintro ⟨j, rfl⟩
        have hyj : y j ∈ B := Finset.mem_coe.mp (hyB ▸ Set.mem_range_self j)
        exact ⟨y j, hyj, rfl⟩
  · rintro ⟨x, hx, hxEq⟩
    refine ⟨fun j ↦ polySpaceZeroEquiv (x j), fun i ↦ ?_, ?_⟩
    · apply ambientIntEquiv.injective
      simp only [map_sum, map_zsmul, zsmul_eq_mul, polySpaceZeroEquiv_coe, map_zero]
      exact congrFun hx i
    · ext z
      simp only [Finset.mem_coe, Set.mem_range]
      constructor
      · intro hzB
        have hzIm : polySpaceZeroEquiv.symm z ∈ B.image polySpaceZeroEquiv.symm :=
          Finset.mem_image_of_mem _ hzB
        rw [hxEq] at hzIm
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzIm
        exact ⟨j, polySpaceZeroEquiv.symm.injective (by simpa using hj)⟩
      · rintro ⟨j, rfl⟩
        have hjIm : x j ∈ B.image polySpaceZeroEquiv.symm := by
          rw [hxEq]
          exact Finset.mem_image_of_mem x (Finset.mem_univ j)
        obtain ⟨w, hwB, hw⟩ := Finset.mem_image.mp hjIm
        have hw' : w = polySpaceZeroEquiv (x j) := by
          apply polySpaceZeroEquiv.symm.injective
          simpa using hw
        exact hw' ▸ hwB

private lemma prod_zpow_eq_one_iff_natAbs {n : ℕ} (S : RadoSystem) (y : Fin S.cols → PolySpace n)
    (i : Fin S.rows) :
    (∏ j : Fin S.cols, (ambientToFrac n (y j).1) ^ S.mat i j = 1) ↔
      ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < S.mat i j),
          (ambientToFrac n (y j).1) ^ (S.mat i j).natAbs =
        ∏ j ∈ Finset.univ.filter (fun j ↦ S.mat i j < 0),
          (ambientToFrac n (y j).1) ^ (S.mat i j).natAbs := by
  let posF := Finset.univ.filter fun j : Fin S.cols ↦ 0 < S.mat i j
  let negF := Finset.univ.filter fun j : Fin S.cols ↦ S.mat i j < 0
  let zeroF := Finset.univ.filter fun j : Fin S.cols ↦ S.mat i j = 0
  have hsplit : (Finset.univ : Finset (Fin S.cols)) = posF ∪ (negF ∪ zeroF) := by
    ext j
    simp only [posF, negF, zeroF, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    omega
  have hdisj1 : Disjoint posF (negF ∪ zeroF) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    simp only [posF, negF, zeroF, Finset.mem_union, Finset.mem_filter] at ha hb
    omega
  have hdisj2 : Disjoint negF zeroF := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    simp only [negF, zeroF, Finset.mem_filter] at ha hb
    omega
  have hprod : (∏ j : Fin S.cols, (ambientToFrac n (y j).1) ^ S.mat i j) =
      (∏ j ∈ posF, (ambientToFrac n (y j).1) ^ (S.mat i j).natAbs) *
        (∏ j ∈ negF, (ambientToFrac n (y j).1) ^ (S.mat i j).natAbs)⁻¹ := by
    conv_lhs => rw [hsplit, Finset.prod_union hdisj1, Finset.prod_union hdisj2]
    have hp1 : (∏ j ∈ posF, (ambientToFrac n (y j).1) ^ S.mat i j) =
        ∏ j ∈ posF, (ambientToFrac n (y j).1) ^ (S.mat i j).natAbs := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjpos : 0 < S.mat i j := (Finset.mem_filter.mp hj).2
      rw [← zpow_natCast, Int.natAbs_of_nonneg hjpos.le]
    have hp2 : (∏ j ∈ negF, (ambientToFrac n (y j).1) ^ S.mat i j) =
        (∏ j ∈ negF, (ambientToFrac n (y j).1) ^ (S.mat i j).natAbs)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjneg : S.mat i j < 0 := (Finset.mem_filter.mp hj).2
      have hsub : S.mat i j = -((S.mat i j).natAbs : ℤ) := by omega
      conv_lhs => rw [hsub, zpow_neg, zpow_natCast]
    have hp3 : (∏ j ∈ zeroF, (ambientToFrac n (y j).1) ^ S.mat i j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj0 : S.mat i j = 0 := (Finset.mem_filter.mp hj).2
      simp [hj0]
    rw [hp1, hp2, hp3, mul_one]
  have hne : (∏ j ∈ negF, (ambientToFrac n (y j).1) ^ (S.mat i j).natAbs) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact pow_ne_zero _ (y j).2.isPosFrac_ambientToFrac.ne_zero
  rw [hprod, mul_inv_eq_one₀ hne]

theorem geomPolySet_zero_iff (S : RadoSystem) (B : Finset (PolySpace 0)) :
    B ∈ S.geomPolySet 0 ↔ B.image polySpaceZeroEquiv.symm ∈ S.geomNatSet := by
  classical
  constructor
  · rintro ⟨y, ⟨hy_ne, hy⟩, hyB⟩
    refine ⟨fun j ↦ polySpaceZeroEquiv.symm (y j),
      fun j ↦ (ambientToFrac_zero_ne_one_iff (y j)).mp (hy_ne j), fun i ↦ ?_, ?_⟩
    · have hi := (prod_zpow_eq_one_iff_natAbs S y i).mp (hy i)
      have hcast : ∀ U : Finset (Fin S.cols),
          (∏ j ∈ U, (ambientToFrac 0 (y j).1) ^ (S.mat i j).natAbs) =
            (((∏ j ∈ U, polySpaceZeroEquiv.symm (y j) ^ (S.mat i j).natAbs : ℕ+) : ℕ) :
              PolyFrac 0) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | @insert j U hjU ih =>
          rw [Finset.prod_insert hjU, Finset.prod_insert hjU, ih]
          have hyj : y j = polySpaceZeroEquiv (polySpaceZeroEquiv.symm (y j)) :=
            (polySpaceZeroEquiv.apply_symm_apply (y j)).symm
          conv_lhs => arg 1; arg 1; arg 2; arg 1; rw [hyj]
          rw [polySpaceZeroEquiv_ambientToFrac]
          simp only [PNat.mul_coe, PNat.pow_coe, Nat.cast_mul, Nat.cast_pow]
      rw [hcast, hcast] at hi
      exact PNat.coe_injective (polyFrac_natCast_injective 0 hi)
    · ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hzB, rfl⟩
        have hzR : z ∈ Set.range y := hyB ▸ Finset.mem_coe.mpr hzB
        obtain ⟨j, hj⟩ := hzR
        exact ⟨j, congrArg polySpaceZeroEquiv.symm hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨y j, Finset.mem_coe.mp (hyB ▸ Set.mem_range_self j), rfl⟩
  · rintro ⟨x, hx_gt, hx, hxEq⟩
    refine ⟨fun j ↦ polySpaceZeroEquiv (x j), ⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · rw [ambientToFrac_zero_ne_one_iff, polySpaceZeroEquiv.symm_apply_apply]
      exact hx_gt j
    · rw [prod_zpow_eq_one_iff_natAbs]
      have hcast : ∀ U : Finset (Fin S.cols),
          (∏ j ∈ U, (ambientToFrac 0 (polySpaceZeroEquiv (x j)).1) ^ (S.mat i j).natAbs) =
            (((∏ j ∈ U, x j ^ (S.mat i j).natAbs : ℕ+) : ℕ) : PolyFrac 0) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | @insert j U hjU ih =>
          rw [Finset.prod_insert hjU, Finset.prod_insert hjU, ih, polySpaceZeroEquiv_ambientToFrac]
          simp only [PNat.mul_coe, PNat.pow_coe, Nat.cast_mul, Nat.cast_pow]
      rw [hcast, hcast, hx i]
    · ext z
      simp only [Finset.mem_coe, Set.mem_range]
      constructor
      · intro hzB
        have hzIm : polySpaceZeroEquiv.symm z ∈ B.image polySpaceZeroEquiv.symm :=
          Finset.mem_image_of_mem _ hzB
        rw [hxEq] at hzIm
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzIm
        exact ⟨j, polySpaceZeroEquiv.symm.injective (by simpa using hj)⟩
      · rintro ⟨j, rfl⟩
        have hjIm : x j ∈ B.image polySpaceZeroEquiv.symm := by
          rw [hxEq]
          exact Finset.mem_image_of_mem x (Finset.mem_univ j)
        obtain ⟨w, hwB, hw⟩ := Finset.mem_image.mp hjIm
        have hw' : w = polySpaceZeroEquiv (x j) := by
          apply polySpaceZeroEquiv.symm.injective
          simpa using hw
        exact hw' ▸ hwB

/-- `S.linearPolySet` is Ramsey on `PolySpace (n + 1)`. -/
theorem linearPolySet_ramsey_succ (S : RadoSystem) (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (c : PolySpace (n + 1) → Fin r) :
    ∃ B ∈ S.linearPolySet (n + 1), ∃ col : Fin r, ∀ p ∈ B, c p = col := by
  classical
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hpr : S.mat.IsPartitionRegular :=
    Matrix.IsPartitionRegular.of_satisfiesColumnsCondition S.colsCond
  obtain ⟨col, x, hx_col, hx_sol⟩ :=
    hpr.exists_mono_mulVec_eq_zero (fun k : ℕ+ ↦ c (smulPos k (varXPos n)))
  refine ⟨Finset.univ.image (fun j ↦ smulPos (x j) (varXPos n)),
    ⟨fun j ↦ smulPos (x j) (varXPos n), fun i ↦ ?_, by ext z; simp⟩, col, ?_⟩
  · have hi := congrFun hx_sol i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    have hsum : (∑ j : Fin S.cols, S.mat i j • (smulPos (x j) (varXPos n)).1) =
        (∑ j : Fin S.cols, S.mat i j * (x j : ℤ)) • (varX n) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smulPos_coe, varXPos_coe, ← natCast_zsmul, smul_smul]
    rw [hsum, hi, zero_zsmul]
  · intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact hx_col j

/-- `S.linearPolySet n` is closed under scaling by any `c : PolySpace n`. -/
theorem linearPolySet_smul (S : RadoSystem) {n : ℕ} [DecidableEq (PolySpace n)]
    (c : PolySpace n) {B : Finset (PolySpace n)}
    (hB : B ∈ S.linearPolySet n) : B.image (c * ·) ∈ S.linearPolySet n := by
  obtain ⟨y, hy, hyB⟩ := hB
  refine ⟨fun j ↦ c * y j, fun i ↦ ?_, ?_⟩
  · have hsum : (∑ j : Fin S.cols, S.mat i j • (c * y j).1) =
        c.1 * ∑ j : Fin S.cols, S.mat i j • (y j).1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [polySpace_coe_mul, mul_smul_comm]
    rw [hsum, hy i, mul_zero]
  · ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨w, hwB, rfl⟩
      obtain ⟨j, hj⟩ := hyB ▸ Finset.mem_coe.mpr hwB
      exact ⟨j, congrArg (c * ·) hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨y j, Finset.mem_coe.mp (hyB ▸ Set.mem_range_self j), rfl⟩

/-- `S.linearPolySet` is preserved by evaluation at `d : PolySpace n`. -/
theorem linearPolySet_eval (S : RadoSystem) {n : ℕ} [DecidableEq (PolySpace n)]
    {B : Finset (PolySpace (n + 1))}
    (hB : B ∈ S.linearPolySet (n + 1)) {d : PolySpace n} {f : PolySpace (n + 1) → PolySpace n}
    (hf : ∀ b ∈ B, evalFrac b.1 d.1 = ambientToFrac n (f b).1) :
    B.image f ∈ S.linearPolySet n := by
  obtain ⟨y, hy, hyB⟩ := hB
  refine ⟨fun j ↦ f (y j), fun i ↦ ?_, ?_⟩
  · apply ambientToFrac_injective n
    rw [map_sum, map_zero]
    have hLHS : (∑ j : Fin S.cols, ambientToFrac n (S.mat i j • (f (y j)).1)) =
        ∑ j : Fin S.cols, S.mat i j • evalFrac (y j).1 d.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, hf (y j) (Finset.mem_coe.mp (hyB ▸ Set.mem_range_self j))]
    have hRHS : evalFracHom d.1 (∑ j : Fin S.cols, S.mat i j • (y j).1) =
        ∑ j : Fin S.cols, S.mat i j • evalFrac (y j).1 d.1 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, evalFracHom_apply]
    rw [hLHS, ← hRHS, hy i, map_zero]
  · ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨w, hwB, rfl⟩
      obtain ⟨j, hj⟩ := hyB ▸ Finset.mem_coe.mpr hwB
      exact ⟨j, congrArg f hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨y j, Finset.mem_coe.mp (hyB ▸ Set.mem_range_self j), rfl⟩

private lemma prod_zpow_eq_zpow_sum {ι : Type*} {K : Type*} [Field K] {g : K} (hg : g ≠ 0)
    (s : Finset ι) (f : ι → ℤ) :
    (∏ j ∈ s, g ^ f j) = g ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.sum_insert hjs, ih, zpow_add₀ hg]

/-- `S.geomTuplePred` is Ramsey on `PolySpace (n + 1)`. -/
theorem geomTuplePred_ramsey_succ (S : RadoSystem) (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (c : PolySpace (n + 1) → Fin r) :
    ∃ t : Fin S.cols → PolySpace (n + 1),
      S.geomTuplePred (n + 1) t ∧ ∃ col : Fin r, ∀ j : Fin S.cols, c (t j) = col := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hpr : S.mat.IsPartitionRegular :=
    Matrix.IsPartitionRegular.of_satisfiesColumnsCondition S.colsCond
  let g : PolySpace (n + 1) := varXPos n
  obtain ⟨col, x, hx_col, hx_sol⟩ := hpr.exists_mono_mulVec_eq_zero (fun k : ℕ+ ↦ c (powPos g k))
  refine ⟨fun j ↦ powPos g (x j), ⟨fun j ↦ ambientToFrac_succ_ne_one (powPos g (x j)),
    fun i ↦ ?_⟩, col, hx_col⟩
  have hpow_frac : ∀ k : ℕ+,
      ambientToFrac (n + 1) (powPos g k).1 = (ambientToFrac (n + 1) g.1) ^ (k : ℕ) := by
    intro k
    induction k using PNat.recOn with
    | one => simp
    | succ k ih =>
      rw [powPos_coe, posPow_succ, map_mul, ← powPos_coe g k, ih, PNat.add_coe, PNat.one_coe,
        pow_succ]
  have hprod : (∏ j : Fin S.cols, (ambientToFrac (n + 1) (powPos g (x j)).1) ^ S.mat i j) =
      (ambientToFrac (n + 1) g.1) ^ (∑ j : Fin S.cols, (x j : ℤ) * S.mat i j) := by
    rw [← prod_zpow_eq_zpow_sum g.2.isPosFrac_ambientToFrac.ne_zero Finset.univ
      (fun j ↦ (x j : ℤ) * S.mat i j)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hpow_frac (x j), ← zpow_natCast, ← zpow_mul]
  have hsum : (∑ j : Fin S.cols, (x j : ℤ) * S.mat i j) = 0 := by
    have hi := congrFun hx_sol i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    simpa only [mul_comm] using hi
  rw [hprod, hsum, zpow_zero]

private lemma field_mul_zpow {K : Type*} [Field K] (a b : K) (k : ℤ) :
    (a * b) ^ k = a ^ k * b ^ k := by
  cases k with
  | ofNat m => simp [mul_pow]
  | negSucc m => simp [mul_pow, mul_comm]

/-- `S.geomTuplePred` is closed under componentwise multiplication in `PolySpace n`. -/
theorem geomTuplePred_mul (S : RadoSystem) {n : ℕ} {t₁ t₂ : Fin S.cols → PolySpace n}
    (ht₁ : S.geomTuplePred n t₁) (ht₂ : S.geomTuplePred n t₂) :
    S.geomTuplePred n (fun j ↦ t₁ j * t₂ j) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · cases n with
    | zero =>
      rw [ambientToFrac_zero_ne_one_iff]
      have h1 : 1 < (polySpaceZeroEquiv.symm (t₁ j) : ℕ) :=
        (ambientToFrac_zero_ne_one_iff (t₁ j)).mp (ht₁.1 j)
      have h2 : 1 < (polySpaceZeroEquiv.symm (t₂ j) : ℕ) :=
        (ambientToFrac_zero_ne_one_iff (t₂ j)).mp (ht₂.1 j)
      have hmul : polySpaceZeroEquiv.symm (t₁ j * t₂ j) =
          polySpaceZeroEquiv.symm (t₁ j) * polySpaceZeroEquiv.symm (t₂ j) := by
        apply polySpaceZeroEquiv.injective; simp [polySpaceZeroEquiv_mul]
      rw [hmul]
      change 1 < (polySpaceZeroEquiv.symm (t₁ j) : ℕ) * (polySpaceZeroEquiv.symm (t₂ j) : ℕ)
      nlinarith
    | succ m => exact ambientToFrac_succ_ne_one (t₁ j * t₂ j)
  · have hEq : (∏ j : Fin S.cols, (ambientToFrac n (t₁ j * t₂ j).1) ^ S.mat i j) =
        (∏ j : Fin S.cols, (ambientToFrac n (t₁ j).1) ^ S.mat i j) *
          (∏ j : Fin S.cols, (ambientToFrac n (t₂ j).1) ^ S.mat i j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [polySpace_coe_mul, map_mul, field_mul_zpow]
    rw [hEq, ht₁.2 i, ht₂.2 i, mul_one]

/-- `S.geomTuplePred` is preserved by evaluation at `d : PolySpace n` avoiding `1`. -/
theorem geomTuplePred_eval (S : RadoSystem) {n : ℕ} {t : Fin S.cols → PolySpace (n + 1)}
    (ht : S.geomTuplePred (n + 1) t) {d : PolySpace n} {t' : Fin S.cols → PolySpace n}
    (hf : ∀ j : Fin S.cols, evalFrac (t j).1 d.1 = ambientToFrac n (t' j).1)
    (ht'_ne : ∀ j : Fin S.cols, ambientToFrac n (t' j).1 ≠ 1) :
    S.geomTuplePred n t' := by
  refine ⟨ht'_ne, fun i ↦ ?_⟩
  rw [prod_zpow_eq_one_iff_natAbs]
  have hi := (prod_zpow_eq_one_iff_natAbs S t i).mp (ht.2 i)
  let ev₂ : Polynomial (PolyFrac n) →+* PolyFrac (n + 1) :=
    Polynomial.eval₂RingHom (embedFrac n)
      (algebraMap (PolyBase (n + 1)) (PolyFrac (n + 1)) (MvPolynomial.X 0))
  have hev₂_toPoly : ∀ p : PolyAmbient (n + 1), ev₂ (toPoly p) = ambientToFrac (n + 1) p :=
    fun p ↦ (ambientToFrac_succ n p).symm
  let posF := Finset.univ.filter fun j : Fin S.cols ↦ 0 < S.mat i j
  let negF := Finset.univ.filter fun j : Fin S.cols ↦ S.mat i j < 0
  have hpoly : (∏ j ∈ posF, (toPoly (t j).1) ^ (S.mat i j).natAbs) =
      ∏ j ∈ negF, (toPoly (t j).1) ^ (S.mat i j).natAbs := by
    apply eval₂_embedFrac_injective n
    change ev₂ (∏ j ∈ posF, (toPoly (t j).1) ^ (S.mat i j).natAbs) =
      ev₂ (∏ j ∈ negF, (toPoly (t j).1) ^ (S.mat i j).natAbs)
    rw [map_prod, map_prod]
    simp only [map_pow, hev₂_toPoly]
    exact hi
  let ev : Polynomial (PolyFrac n) →+* PolyFrac n := Polynomial.evalRingHom (ambientToFrac n d.1)
  have hev := congrArg ev hpoly
  rw [map_prod, map_prod] at hev
  simp only [map_pow] at hev
  have hpos : (∏ j ∈ posF, (ambientToFrac n (t' j).1) ^ (S.mat i j).natAbs) =
      ∏ j ∈ posF, (ev (toPoly (t j).1)) ^ (S.mat i j).natAbs := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (ambientToFrac n (t' j).1) ^ _ = ((toPoly (t j).1).eval (ambientToFrac n d.1)) ^ _
    rw [← evalFrac_def, hf j]
  have hneg : (∏ j ∈ negF, (ambientToFrac n (t' j).1) ^ (S.mat i j).natAbs) =
      ∏ j ∈ negF, (ev (toPoly (t j).1)) ^ (S.mat i j).natAbs := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (ambientToFrac n (t' j).1) ^ _ = ((toPoly (t j).1).eval (ambientToFrac n d.1)) ^ _
    rw [← evalFrac_def, hf j]
  rw [hpos, hneg]
  exact hev

end RadoSystem

/-- Abstract geometric Ramsey system across levels `n : ℕ` (Section 2.3 `def ramsey`). -/
structure IsGeomRamseySystem (ι : Type*) (ℬ : ∀ n : ℕ, Set (ι → PolySpace n)) : Prop where
  ramsey_succ : ∀ n r, 1 ≤ r → ∀ c : PolySpace (n + 1) → Fin r,
    ∃ b ∈ ℬ (n + 1), ∃ col : Fin r, ∀ i : ι, c (b i) = col
  mul_mem : ∀ n {b c : ι → PolySpace n}, b ∈ ℬ n → c ∈ ℬ n → (fun i ↦ b i * c i) ∈ ℬ n
  eval_mem : ∀ n {b : ι → PolySpace (n + 1)} {d : PolySpace n} {b' : ι → PolySpace n},
    b ∈ ℬ (n + 1) → (∀ i : ι, evalFrac (b i).1 d.1 = ambientToFrac n (b' i).1) →
    (∀ i : ι, ambientToFrac n (b' i).1 ≠ 1) → b' ∈ ℬ n

/-- Abstract linear Ramsey system across levels `n : ℕ` (Section 2.3 `def ramsey`). -/
structure IsLinearRamseySystem (ℬ : ∀ n : ℕ, Set (Finset (PolySpace n))) : Prop where
  ramsey_succ : ∀ n r, 1 ≤ r → ∀ c : PolySpace (n + 1) → Fin r,
    ∃ B ∈ ℬ (n + 1), ∃ col : Fin r, ∀ p ∈ B, c p = col
  smul_mem : ∀ n [DecidableEq (PolySpace n)] (c : PolySpace n) {B : Finset (PolySpace n)},
    B ∈ ℬ n → B.image (c * ·) ∈ ℬ n
  eval_mem : ∀ n [DecidableEq (PolySpace n)] {B : Finset (PolySpace (n + 1))} {d : PolySpace n}
    {f : PolySpace (n + 1) → PolySpace n},
    B ∈ ℬ (n + 1) → (∀ b ∈ B, evalFrac b.1 d.1 = ambientToFrac n (f b).1) → B.image f ∈ ℬ n

/-- Every `RadoSystem` induces an `IsGeomRamseySystem`. -/
theorem RadoSystem.isGeomRamseySystem (S : RadoSystem) :
    IsGeomRamseySystem (Fin S.cols) (fun n ↦ {t | S.geomTuplePred n t}) where
  ramsey_succ := fun n _ hr c ↦ S.geomTuplePred_ramsey_succ n hr c
  mul_mem := fun _ _ _ hb hc ↦ S.geomTuplePred_mul hb hc
  eval_mem := fun _ _ _ _ hb hf hne ↦ S.geomTuplePred_eval hb hf hne

/-- Every `RadoSystem` induces an `IsLinearRamseySystem`. -/
theorem RadoSystem.isLinearRamseySystem (S : RadoSystem) :
    IsLinearRamseySystem S.linearPolySet where
  ramsey_succ := fun n _ hr c ↦ S.linearPolySet_ramsey_succ n hr c
  smul_mem := fun _ _ c _ hB ↦ S.linearPolySet_smul c hB
  eval_mem := fun _ _ _ _ _ hB hf ↦ S.linearPolySet_eval hB hf

/-- Integral polynomials vanishing at `0` (repaired polynomial hypothesis for `thm:main`). -/
abbrev IntZeroPoly : Type := {p : Polynomial ℤ // p.eval 0 = 0}

/-- Construct the finite set `{x, x * b, x + p(b)}` in `PolySpace n` given a positivity guard. -/
def composeFinset {n : ℕ} (X B : Finset (PolySpace n))
    (P : Finset IntZeroPoly)
    (hpos : ∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b)) :
    Finset (PolySpace n) := by
  classical
  exact (X ∪ (X ×ˢ B).image (fun xb ↦ xb.1 * xb.2)) ∪
    (((X ×ˢ B) ×ˢ P).attach.image fun u ↦
      have hu := Finset.mem_product.mp u.2
      have hxb := Finset.mem_product.mp hu.1
      ⟨u.1.1.1.1 + evalIntAmbient u.1.2.1 u.1.1.2,
        hpos u.1.1.1 hxb.1 u.1.1.2 hxb.2 u.1.2 hu.2⟩)

lemma mem_composeFinset_self {n : ℕ}
    {X B : Finset (PolySpace n)} {P : Finset IntZeroPoly}
    {hpos : ∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b)}
    {x : PolySpace n} (hx : x ∈ X) :
    x ∈ composeFinset X B P hpos := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

lemma mem_composeFinset_mul {n : ℕ}
    {X B : Finset (PolySpace n)} {P : Finset IntZeroPoly}
    {hpos : ∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b)}
    {x b : PolySpace n} (hx : x ∈ X) (hb : b ∈ B) :
    x * b ∈ composeFinset X B P hpos := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, hb⟩, rfl⟩))

lemma mem_composeFinset_add {n : ℕ}
    {X B : Finset (PolySpace n)} {P : Finset IntZeroPoly}
    {hpos : ∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b)}
    {x b : PolySpace n} {p : IntZeroPoly} (hx : x ∈ X) (hb : b ∈ B) (hp : p ∈ P) :
    (⟨x.1 + evalIntAmbient p.1 b, hpos x hx b hb p hp⟩ : PolySpace n) ∈
      composeFinset X B P hpos := by
  classical
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
  refine ⟨⟨((x, b), p), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hb⟩, hp⟩⟩,
    Finset.mem_attach _ _, rfl⟩

lemma coe_composeFinset {n : ℕ}
    (X B : Finset (PolySpace n)) (P : Finset IntZeroPoly)
    (hpos : ∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b)) :
    (composeFinset X B P hpos : Set (PolySpace n)) =
      (X : Set (PolySpace n)) ∪ {y : PolySpace n | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
        {y : PolySpace n | ∃ x ∈ X, ∃ b ∈ B, ∃ p ∈ P, y.1 = x.1 + evalIntAmbient p.1 b} := by
  classical
  ext y
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · rcases Finset.mem_union.mp hy1 with hyX | hyXB
      · left; left; exact hyX
      · left; right
        obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hyXB
        obtain ⟨hx, hb⟩ := Finset.mem_product.mp hxb
        exact ⟨xb.1, hx, xb.2, hb, rfl⟩
    · right
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy2
      have hu := Finset.mem_product.mp u.2
      have hxb := Finset.mem_product.mp hu.1
      exact ⟨u.1.1.1, hxb.1, u.1.1.2, hxb.2, u.1.2, hu.2, rfl⟩
  · rintro ((hy | ⟨x, hx, b, hb, rfl⟩) | ⟨x, hx, b, hb, p, hp, hyEq⟩)
    · exact mem_composeFinset_self hy
    · exact mem_composeFinset_mul hx hb
    · have hySub : y = ⟨x.1 + evalIntAmbient p.1 b, hpos x hx b hb p hp⟩ := Subtype.ext hyEq
      exact hySub ▸ mem_composeFinset_add hx hb hp

/-- Level-indexed composite family `{ {x, x * b, x + p(b)} : |X| = k, B ∈ ℬ n }`
on `PolySpace n`. -/
def compositeFamily (k : ℕ+) (P : Finset IntZeroPoly)
    (ℬ : ∀ n : ℕ, Set (Finset (PolySpace n))) : ∀ n : ℕ, Set (Finset (PolySpace n)) :=
  fun n ↦ {S : Finset (PolySpace n) | ∃ (X B : Finset (PolySpace n)),
    X.card = (k : ℕ) ∧ B ∈ ℬ n ∧
    (∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b)) ∧
    (S : Set (PolySpace n)) =
      (X : Set (PolySpace n)) ∪ {y : PolySpace n | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
        {y : PolySpace n | ∃ x ∈ X, ∃ b ∈ B, ∃ p ∈ P, y.1 = x.1 + evalIntAmbient p.1 b}}

lemma mem_compositeFamily_iff {k : ℕ+} {P : Finset IntZeroPoly}
    {ℬ : ∀ n : ℕ, Set (Finset (PolySpace n))} {n : ℕ} {S : Finset (PolySpace n)} :
    S ∈ compositeFamily k P ℬ n ↔ ∃ (X B : Finset (PolySpace n)),
      X.card = (k : ℕ) ∧ B ∈ ℬ n ∧
      (∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b)) ∧
      (S : Set (PolySpace n)) =
        (X : Set (PolySpace n)) ∪ {y : PolySpace n | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
          {y : PolySpace n | ∃ x ∈ X, ∃ b ∈ B, ∃ p ∈ P, y.1 = x.1 + evalIntAmbient p.1 b} :=
  Iff.rfl

/-- Inductive collection of level-indexed towers generated by Rado families and composites. -/
inductive InTreeTower : (∀ n : ℕ, Set (Finset (PolySpace n))) → Prop
  | linearRado (S : RadoSystem) : InTreeTower S.linearPolySet
  | geomRado (S : RadoSystem) : InTreeTower S.geomPolySet
  | step {𝒯 : ∀ n : ℕ, Set (Finset (PolySpace n))} (h𝒯 : InTreeTower 𝒯)
      (k : ℕ+) (P : Finset IntZeroPoly) :
      InTreeTower (compositeFamily k P 𝒯)

/-- Composite operation on families of subsets of `ℕ+` from point (2) of Theorem 1.2. -/
def composeNatFamily (k : ℕ+) (P : Finset IntZeroPoly) (ℬ : Set (Set ℕ+)) : Set (Set ℕ+) :=
  {S : Set ℕ+ | ∃ (X : Finset ℕ+) (A : Set ℕ+),
    X.card = (k : ℕ) ∧ A ∈ ℬ ∧
    (∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P, 0 < (x : ℤ) + p.1.eval (a : ℤ)) ∧
    S = (X : Set ℕ+) ∪ {y : ℕ+ | ∃ x ∈ X, ∃ a ∈ A, y = x * a} ∪
      {y : ℕ+ | ∃ x ∈ X, ∃ a ∈ A, ∃ p ∈ P, (y : ℤ) = (x : ℤ) + p.1.eval (a : ℤ)}}

lemma mem_composeNatFamily_iff {k : ℕ+} {P : Finset IntZeroPoly} {ℬ : Set (Set ℕ+)}
    {S : Set ℕ+} :
    S ∈ composeNatFamily k P ℬ ↔ ∃ (X : Finset ℕ+) (A : Set ℕ+),
      X.card = (k : ℕ) ∧ A ∈ ℬ ∧
      (∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P, 0 < (x : ℤ) + p.1.eval (a : ℤ)) ∧
      S = (X : Set ℕ+) ∪ {y : ℕ+ | ∃ x ∈ X, ∃ a ∈ A, y = x * a} ∪
        {y : ℕ+ | ∃ x ∈ X, ∃ a ∈ A, ∃ p ∈ P, (y : ℤ) = (x : ℤ) + p.1.eval (a : ℤ)} :=
  Iff.rfl

/-- The tree class `InTreeClass` ($\mathbb{T}$) of families of subsets of `ℕ+` (Theorem 1.2). -/
def InTreeClass (ℬ : Set (Set ℕ+)) : Prop :=
  ∃ 𝒯, InTreeTower 𝒯 ∧
    ℬ = {B : Set ℕ+ | ∃ B₀ ∈ 𝒯 0, B = (polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0)))}

lemma inTreeClass_iff {ℬ : Set (Set ℕ+)} :
    InTreeClass ℬ ↔ ∃ 𝒯, InTreeTower 𝒯 ∧
      ℬ = {B : Set ℕ+ | ∃ B₀ ∈ 𝒯 0, B = (polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0)))} :=
  Iff.rfl

private lemma polySpaceZeroEquiv_symm_mul (a b : PolySpace 0) :
    polySpaceZeroEquiv.symm (a * b) =
      polySpaceZeroEquiv.symm a * polySpaceZeroEquiv.symm b := by
  apply polySpaceZeroEquiv.injective
  simp only [polySpaceZeroEquiv_mul, Equiv.apply_symm_apply]

private lemma zero_level_evalIntAmbient_coe (p : IntZeroPoly) (b : PolySpace 0) :
    ambientIntEquiv (evalIntAmbient p.1 b) =
      p.1.eval ((polySpaceZeroEquiv.symm b : ℕ+) : ℤ) := by
  have hb : b = polySpaceZeroEquiv (polySpaceZeroEquiv.symm b) :=
    (polySpaceZeroEquiv.apply_symm_apply b).symm
  conv_lhs => rw [hb]
  exact evalIntAmbient_zero_coe p.1 p.2 (polySpaceZeroEquiv.symm b)

private lemma zero_level_compositeFamily_eq (k : ℕ+) (P : Finset IntZeroPoly)
    (𝒯 : ∀ n : ℕ, Set (Finset (PolySpace n))) :
    {B : Set ℕ+ | ∃ B₀ ∈ compositeFamily k P 𝒯 0,
      B = polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0))} =
      composeNatFamily k P {B : Set ℕ+ | ∃ B₀ ∈ 𝒯 0,
        B = polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0))} := by
  classical
  ext S
  simp only [composeNatFamily, compositeFamily, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S₀, ⟨X₀, B₀, hX₀card, hB₀, hpos₀, hS₀Eq⟩, rfl⟩
    let X : Finset ℕ+ := X₀.image polySpaceZeroEquiv.symm
    let A : Set ℕ+ := polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0))
    have hXcard : X.card = (k : ℕ) := by
      rw [Finset.card_image_of_injective _ polySpaceZeroEquiv.symm.injective, hX₀card]
    have hpos : ∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P, 0 < (x : ℤ) + p.1.eval (a : ℤ) := by
      rintro x hx a ⟨b, hb, rfl⟩ p hp
      obtain ⟨x₀, hx₀, hx₀Eq⟩ := Finset.mem_image.mp hx
      have h0 := (isPosPoly_zero_iff (x₀.1 + evalIntAmbient p.1 b)).mp (hpos₀ x₀ hx₀ b hb p hp)
      rw [map_add, ← polySpaceZeroEquiv_symm_coe x₀, hx₀Eq, zero_level_evalIntAmbient_coe p b]
        at h0
      exact h0
    refine ⟨X, A, hXcard, ⟨B₀, hB₀, rfl⟩, hpos, ?_⟩
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzS : z ∈ (S₀ : Set (PolySpace 0)) := Finset.mem_coe.mpr hz
      rw [hS₀Eq] at hzS
      rcases hzS with (hzX | ⟨x, hx, b, hb, rfl⟩) | ⟨x, hx, b, hb, p, hp, hzEq⟩
      · left; left; exact Finset.mem_image_of_mem _ hzX
      · left; right
        exact ⟨polySpaceZeroEquiv.symm x, Finset.mem_image_of_mem _ hx,
          polySpaceZeroEquiv.symm b, ⟨b, hb, rfl⟩, polySpaceZeroEquiv_symm_mul x b⟩
      · right
        refine ⟨polySpaceZeroEquiv.symm x, Finset.mem_image_of_mem _ hx,
          polySpaceZeroEquiv.symm b, ⟨b, hb, rfl⟩, p, hp, ?_⟩
        rw [polySpaceZeroEquiv_symm_coe, hzEq, map_add, ← polySpaceZeroEquiv_symm_coe x,
          zero_level_evalIntAmbient_coe p b]
    · rintro ((hy | ⟨x, hx, a, ⟨b, hb, rfl⟩, rfl⟩) | ⟨x, hx, a, ⟨b, hb, rfl⟩, p, hp, hyEq⟩)
      · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x₀, Finset.mem_coe.mp (hS₀Eq ▸ Set.mem_union_left _ (Set.mem_union_left _ hx₀)),
          rfl⟩
      · obtain ⟨x₀, hx₀, hx₀Eq⟩ := Finset.mem_image.mp hx
        have hmem : x₀ * b ∈ (S₀ : Set (PolySpace 0)) :=
          hS₀Eq ▸ Set.mem_union_left _ (Set.mem_union_right _ ⟨x₀, hx₀, b, hb, rfl⟩)
        refine ⟨x₀ * b, Finset.mem_coe.mp hmem, ?_⟩
        rw [polySpaceZeroEquiv_symm_mul, hx₀Eq]
      · obtain ⟨x₀, hx₀, hx₀Eq⟩ := Finset.mem_image.mp hx
        let z : PolySpace 0 := ⟨x₀.1 + evalIntAmbient p.1 b, hpos₀ x₀ hx₀ b hb p hp⟩
        have hmem : z ∈ (S₀ : Set (PolySpace 0)) :=
          hS₀Eq ▸ Set.mem_union_right _ ⟨x₀, hx₀, b, hb, p, hp, rfl⟩
        refine ⟨z, Finset.mem_coe.mp hmem, ?_⟩
        apply PNat.coe_injective
        have hZ : (((polySpaceZeroEquiv.symm z : ℕ+) : ℕ) : ℤ) = ((y : ℕ) : ℤ) := by
          rw [polySpaceZeroEquiv_symm_coe, map_add, ← polySpaceZeroEquiv_symm_coe x₀, hx₀Eq,
            zero_level_evalIntAmbient_coe p b, hyEq]
        omega
  · rintro ⟨X, A, hXcard, ⟨B₀, hB₀, rfl⟩, hpos, rfl⟩
    let X₀ : Finset (PolySpace 0) := X.image polySpaceZeroEquiv
    have hX₀card : X₀.card = (k : ℕ) := by
      rw [Finset.card_image_of_injective _ polySpaceZeroEquiv.injective, hXcard]
    have hpos₀ : ∀ x ∈ X₀, ∀ b ∈ B₀, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b) := by
      intro x hx b hb p hp
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      rw [isPosPoly_zero_iff, map_add, polySpaceZeroEquiv_coe,
        zero_level_evalIntAmbient_coe p b]
      exact hpos x' hx' (polySpaceZeroEquiv.symm b) ⟨b, hb, rfl⟩ p hp
    refine ⟨composeFinset X₀ B₀ P hpos₀,
      ⟨X₀, B₀, hX₀card, hB₀, hpos₀, coe_composeFinset X₀ B₀ P hpos₀⟩, ?_⟩
    ext y
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ((hy | ⟨x, hx, a, ⟨b, hb, rfl⟩, rfl⟩) | ⟨x, hx, a, ⟨b, hb, rfl⟩, p, hp, hyEq⟩)
      · refine ⟨polySpaceZeroEquiv y, mem_composeFinset_self (Finset.mem_image_of_mem _ hy),
          polySpaceZeroEquiv.symm_apply_apply y⟩
      · refine ⟨polySpaceZeroEquiv x * b,
          mem_composeFinset_mul (Finset.mem_image_of_mem _ hx) hb, ?_⟩
        rw [polySpaceZeroEquiv_symm_mul, polySpaceZeroEquiv.symm_apply_apply]
      · refine ⟨⟨(polySpaceZeroEquiv x).1 + evalIntAmbient p.1 b,
          hpos₀ (polySpaceZeroEquiv x) (Finset.mem_image_of_mem _ hx) b hb p hp⟩,
          mem_composeFinset_add (Finset.mem_image_of_mem _ hx) hb hp, ?_⟩
        apply PNat.coe_injective
        have hZ : (((polySpaceZeroEquiv.symm ⟨(polySpaceZeroEquiv x).1 + evalIntAmbient p.1 b,
            hpos₀ (polySpaceZeroEquiv x) (Finset.mem_image_of_mem _ hx) b hb p hp⟩ : ℕ+) :
            ℕ) : ℤ) = ((y : ℕ) : ℤ) := by
          rw [polySpaceZeroEquiv_symm_coe, map_add, polySpaceZeroEquiv_coe,
            zero_level_evalIntAmbient_coe p b, hyEq]
        omega
    · rintro ⟨z, hz, rfl⟩
      have hzS : z ∈ (composeFinset X₀ B₀ P hpos₀ : Set (PolySpace 0)) := Finset.mem_coe.mpr hz
      rw [coe_composeFinset] at hzS
      rcases hzS with (hzX | ⟨x, hx, b, hb, rfl⟩) | ⟨x, hx, b, hb, p, hp, hzEq⟩
      · left; left
        obtain ⟨x, hx', hxEq⟩ := Finset.mem_image.mp hzX
        simpa [← hxEq] using hx'
      · left; right
        obtain ⟨x', hx', hxEq⟩ := Finset.mem_image.mp hx
        refine ⟨x', hx', polySpaceZeroEquiv.symm b, ⟨b, hb, rfl⟩, ?_⟩
        rw [polySpaceZeroEquiv_symm_mul, ← hxEq, polySpaceZeroEquiv.symm_apply_apply]
      · right
        obtain ⟨x', hx', hxEq⟩ := Finset.mem_image.mp hx
        refine ⟨x', hx', polySpaceZeroEquiv.symm b, ⟨b, hb, rfl⟩, p, hp, ?_⟩
        rw [polySpaceZeroEquiv_symm_coe, hzEq, map_add, ← hxEq, polySpaceZeroEquiv_coe,
          zero_level_evalIntAmbient_coe p b]

theorem inTreeClass_linearRado (S : RadoSystem) :
    InTreeClass {B : Set ℕ+ | ∃ B₀ ∈ S.linearNatSet, B = (B₀ : Set ℕ+)} := by
  classical
  refine ⟨S.linearPolySet, InTreeTower.linearRado S, ?_⟩
  ext B
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B₀, hB₀, rfl⟩
    refine ⟨B₀.image polySpaceZeroEquiv, (S.linearPolySet_zero_iff _).mpr ?_, ?_⟩
    · simpa [Finset.image_image] using hB₀
    · ext x
      simp
  · rintro ⟨B₀, hB₀, rfl⟩
    exact ⟨B₀.image polySpaceZeroEquiv.symm, (S.linearPolySet_zero_iff _).mp hB₀, by simp⟩

theorem inTreeClass_geomRado (S : RadoSystem) :
    InTreeClass {B : Set ℕ+ | ∃ B₀ ∈ S.geomNatSet, B = (B₀ : Set ℕ+)} := by
  classical
  refine ⟨S.geomPolySet, InTreeTower.geomRado S, ?_⟩
  ext B
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B₀, hB₀, rfl⟩
    refine ⟨B₀.image polySpaceZeroEquiv, (S.geomPolySet_zero_iff _).mpr ?_, ?_⟩
    · simpa [Finset.image_image] using hB₀
    · ext x
      simp
  · rintro ⟨B₀, hB₀, rfl⟩
    exact ⟨B₀.image polySpaceZeroEquiv.symm, (S.geomPolySet_zero_iff _).mp hB₀, by simp⟩

theorem inTreeClass_step {ℬ : Set (Set ℕ+)} (hℬ : InTreeClass ℬ) (k : ℕ+)
    (P : Finset IntZeroPoly) :
    InTreeClass (composeNatFamily k P ℬ) := by
  rcases hℬ with ⟨𝒯, h𝒯, rfl⟩
  exact ⟨compositeFamily k P 𝒯, InTreeTower.step h𝒯 k P,
    (zero_level_compositeFamily_eq k P 𝒯).symm⟩

/-- `InTreeClass` is the smallest collection closed under linear/geometric Rado families and
composite steps. -/
theorem inTreeClass_minimal (𝒲 : Set (Set (Set ℕ+)))
    (hLin : ∀ S : RadoSystem, {B : Set ℕ+ | ∃ B₀ ∈ S.linearNatSet, B = (B₀ : Set ℕ+)} ∈ 𝒲)
    (hGeom : ∀ S : RadoSystem, {B : Set ℕ+ | ∃ B₀ ∈ S.geomNatSet, B = (B₀ : Set ℕ+)} ∈ 𝒲)
    (hStep : ∀ {ℬ : Set (Set ℕ+)}, ℬ ∈ 𝒲 → ∀ k P, composeNatFamily k P ℬ ∈ 𝒲) :
    ∀ {ℬ : Set (Set ℕ+)}, InTreeClass ℬ → ℬ ∈ 𝒲 := by
  classical
  rintro ℬ ⟨𝒯, h𝒯, rfl⟩
  induction h𝒯 with
  | linearRado S =>
    have hEq : {B : Set ℕ+ | ∃ B₀ ∈ S.linearPolySet 0,
        B = polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0))} =
        {B : Set ℕ+ | ∃ B₀ ∈ S.linearNatSet, B = (B₀ : Set ℕ+)} := by
      ext B
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨B₀, hB₀, rfl⟩
        exact ⟨B₀.image polySpaceZeroEquiv.symm, (S.linearPolySet_zero_iff _).mp hB₀, by simp⟩
      · rintro ⟨B₀, hB₀, rfl⟩
        refine ⟨B₀.image polySpaceZeroEquiv, (S.linearPolySet_zero_iff _).mpr ?_, by simp⟩
        simpa [Finset.image_image] using hB₀
    rw [hEq]
    exact hLin S
  | geomRado S =>
    have hEq : {B : Set ℕ+ | ∃ B₀ ∈ S.geomPolySet 0,
        B = polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0))} =
        {B : Set ℕ+ | ∃ B₀ ∈ S.geomNatSet, B = (B₀ : Set ℕ+)} := by
      ext B
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨B₀, hB₀, rfl⟩
        exact ⟨B₀.image polySpaceZeroEquiv.symm, (S.geomPolySet_zero_iff _).mp hB₀, by simp⟩
      · rintro ⟨B₀, hB₀, rfl⟩
        refine ⟨B₀.image polySpaceZeroEquiv, (S.geomPolySet_zero_iff _).mpr ?_, by simp⟩
        simpa [Finset.image_image] using hB₀
    rw [hEq]
    exact hGeom S
  | @step 𝒯' _ k P ih =>
    rw [zero_level_compositeFamily_eq k P 𝒯']
    exact hStep ih k P

end RadoAndTree

end

end

end Papers.arxiv_2210_14311
