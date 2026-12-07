module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.Basic
public import PaperLib.LinearAlgebra.QuadraticForm.BinaryType
public import PaperLib.LinearAlgebra.QuadraticForm.WittCharTwo
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Prod

import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Orthogonal 3-Transposition Groups over $\mathbb{F}_2$: Transvections, Witt Extension, Generation

This module develops the structural foundations for the orthogonal groups $O_{2k}^+(2)$ and
$O_{2k+2}^-(2)$ over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ from Sections 2–3 of `arXiv:2203.10801`:

1. Orthogonal transvections `orthTransvectionF2` and `orthTransvectionSetF2`, commutation via
   polar orthogonality (`commute_orthTransvectionF2_iff`), and vector chains `IsOrthChainF2`.
2. Characteristic-two Witt chain extension (`exists_extend_orthF2Chain`, Lemma 4 / `main`).
3. Transvection generation for $O_{2k+2}^-(2)$ (`k ≥ 0`,
   `closure_orthTransvectionSetF2_stdMinusZMod2`)
   and $O_{2k}^+(2)$ (`k = 1` and `k ≥ 3`, `closure_orthTransvectionSetF2_stdPlusZMod2`), yielding
   their 3-transposition group structures (`isThreeTranspositionGroup_orthPlusF2`,
   `isThreeTranspositionGroup_orthMinusF2`), together with Dieudonné's index-`2` generation
   exception for $O_4^+(2)$ (`closure_orthTransvectionSetF2_stdPlusZMod2_four_ne_top`).

## Main declarations

- `Papers.arxiv_2203_10801.orthTransvectionF2`, `Papers.arxiv_2203_10801.orthTransvectionSetF2`
- `Papers.arxiv_2203_10801.IsOrthChainF2`, `Papers.arxiv_2203_10801.exists_extend_orthF2Chain`
- `Papers.arxiv_2203_10801.closure_orthTransvectionSetF2_stdMinusZMod2`
- `Papers.arxiv_2203_10801.closure_orthTransvectionSetF2_stdPlusZMod2`
- `Papers.arxiv_2203_10801.closure_orthTransvectionSetF2_stdPlusZMod2_four_ne_top`
- `Papers.arxiv_2203_10801.isThreeTranspositionGroup_orthPlusF2`
- `Papers.arxiv_2203_10801.isThreeTranspositionGroup_orthMinusF2`

## Source correspondence

- `main.tex`:
  - Section 2 orthogonal $\mathbb{F}_2$ transvections & generation (lines 88–90):
    `orthTransvectionF2`, `orthTransvectionSetF2`, `commute_orthTransvectionF2_iff`,
    `closure_orthTransvectionSetF2_stdPlusZMod2`, `closure_orthTransvectionSetF2_stdMinusZMod2`.
  - Lemma 4 (`main`, lines 117–122, orthogonal $\mathbb{F}_2$ case): `exists_extend_orthF2Chain`.

## Formalization Notes

- `main.tex:88–89`: in characteristic `2`, orthogonal transvections generate $O_{2k}^\epsilon(2)$
  for all $(2k, \epsilon) \ne (4, +)$, whereas for $O_4^+(2)$ the `6` orthogonal transvections
  generate an index-`2` subgroup (`closure_orthTransvectionSetF2_stdPlusZMod2_four_ne_top`,
  Dieudonné's theorem). In `O_4^+(2)` the symmetric embedding bound $\varphi(O_4^+(2)) = 3$ still
  follows directly from `symEmbedBound_eq_of_closure_laws`.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace Papers.arxiv_2203_10801

section OrthTransvectionF2

private lemma fact_prime_two_orth : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_orth

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a; exacts [Or.inl rfl, Or.inr rfl]

lemma eq_one_of_ne_zero_zmod2 {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (zmod2_cases a).resolve_left h

private lemma add_self_vec_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]

private lemma sub_vec_eq_add_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u v : V) :
    u - v = u + v := by
  rw [sub_eq_add_neg, ← neg_one_smul (ZMod 2) v, show (-1 : ZMod 2) = 1 from rfl, one_smul]

lemma orth_quad_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (g : orthogonalGroup Q) (v : V) :
    Q ((g : V ≃ₗ[ZMod 2] V) v) = Q v :=
  map_app_of_mem_orthogonalGroup g.2 v

lemma orth_polar_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (g : orthogonalGroup Q) (u v : V) :
    Q.polarBilin ((g : V ≃ₗ[ZMod 2] V) u) ((g : V ≃ₗ[ZMod 2] V) v) = Q.polarBilin u v := by
  rw [polarBilin_apply_apply, polar_apply_of_mem_orthogonalGroup g.2, ← polarBilin_apply_apply]

/-- The orthogonal transvection `t(v) : w ↦ w + (v, w) v` in `orthogonalGroup Q` along an
anisotropic vector `v : V` (`Q v = 1`) over `ZMod 2`. -/
noncomputable def orthTransvectionF2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (v : V) (hv : Q v = 1) : orthogonalGroup Q :=
  let _ : Invertible (Q v) := invertibleOne.copy (Q v) hv
  reflectionOrthogonal Q v

/-- The set `D` of all orthogonal transvections `t(v)` along anisotropic vectors (`Q v = 1`)
in `orthogonalGroup Q` over `ZMod 2`. -/
@[expose] def orthTransvectionSetF2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) : Set (orthogonalGroup Q) :=
  {g | ∃ (v : V) (hv : Q v = 1), g = orthTransvectionF2 Q v hv}

/-- Explicit definition of `orthTransvectionSetF2`. -/
theorem orthTransvectionSetF2_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) :
    orthTransvectionSetF2 Q = {g | ∃ (v : V) (hv : Q v = 1), g = orthTransvectionF2 Q v hv} := rfl

/-- Membership characterization for `orthTransvectionSetF2`. -/
@[simp, grind =] theorem mem_orthTransvectionSetF2_iff {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) (g : orthogonalGroup Q) :
    g ∈ orthTransvectionSetF2 Q ↔ ∃ (v : V) (hv : Q v = 1), g = orthTransvectionF2 Q v hv :=
  Iff.rfl

/-- Action of `orthTransvectionF2 Q v hv` on a vector `w : V`: `t(v)(w) = w + (v, w) v`. -/
@[simp, grind =]
theorem orthTransvectionF2_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (v : V) (hv : Q v = 1) (w : V) :
    (orthTransvectionF2 Q v hv : V ≃ₗ[ZMod 2] V) w = w + Q.polarBilin v w • v := by
  let _ : Invertible (Q v) := invertibleOne.copy (Q v) hv
  have hinv : ⅟(Q v) = 1 := invOf_eq_right_inv (by rw [hv, mul_one])
  change (reflectionOrthogonal Q v : V ≃ₗ[ZMod 2] V) w = w + Q.polarBilin v w • v
  rw [coe_reflectionOrthogonal, reflection_apply, sub_vec_eq_add_zmod2,
    polarBilin_apply_apply, hinv, one_mul]

/-- Every orthogonal transvection `orthTransvectionF2 Q v hv` has exact order `2` when
`Q.polarBilin` is nondegenerate. -/
theorem orderOf_orthTransvectionF2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    (v : V) (hv : Q v = 1) : orderOf (orthTransvectionF2 Q v hv) = 2 := by
  let _ : Invertible (Q v) := invertibleOne.copy (Q v) hv
  exact QuadraticForm.orderOf_reflectionOrthogonal_of_zmod2 hQ v

/-- Under polar nondegeneracy over `ZMod 2`, `orthTransvectionF2 Q v hv = orthTransvectionF2 Q u hu`
if and only if `v = u`. -/
theorem orthTransvectionF2_eq_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    (v u : V) (hv : Q v = 1) (hu : Q u = 1) :
    orthTransvectionF2 Q v hv = orthTransvectionF2 Q u hu ↔ v = u := by
  let _ : Invertible (Q v) := invertibleOne.copy (Q v) hv
  let _ : Invertible (Q u) := invertibleOne.copy (Q u) hu
  exact QuadraticForm.reflectionOrthogonal_eq_iff_of_zmod2 hQ v u

/-- Two orthogonal transvections over `ZMod 2` commute if and only if their center vectors are
polar-orthogonal. -/
theorem commute_orthTransvectionF2_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (v u : V) (hv : Q v = 1) (hu : Q u = 1) :
    Commute (orthTransvectionF2 Q v hv) (orthTransvectionF2 Q u hu) ↔ Q.polarBilin v u = 0 := by
  let _ : Invertible (Q v) := invertibleOne.copy (Q v) hv
  let _ : Invertible (Q u) := invertibleOne.copy (Q u) hu
  exact QuadraticForm.commute_reflectionOrthogonal_iff_of_zmod2 Q v u

/-- The product of any two orthogonal transvections over `ZMod 2` has order `1`, `2`, or `3`. -/
theorem orderOf_orthTransvectionF2_mul_pos_and_le_three {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) (v u : V) (hv : Q v = 1) (hu : Q u = 1) :
    0 < orderOf (orthTransvectionF2 Q v hv * orthTransvectionF2 Q u hu) ∧
      orderOf (orthTransvectionF2 Q v hv * orthTransvectionF2 Q u hu) ≤ 3 := by
  let _ : Invertible (Q v) := invertibleOne.copy (Q v) hv
  let _ : Invertible (Q u) := invertibleOne.copy (Q u) hu
  exact QuadraticForm.orderOf_reflectionOrthogonal_mul_pos_and_le_three_of_zmod2 v u

/-- The set `orthTransvectionSetF2 Q` is invariant under conjugation by `orthogonalGroup Q`. -/
theorem conj_mem_orthTransvectionSetF2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (g : orthogonalGroup Q) {d : orthogonalGroup Q}
    (hd : d ∈ orthTransvectionSetF2 Q) : g * d * g⁻¹ ∈ orthTransvectionSetF2 Q := by
  obtain ⟨v, hv, rfl⟩ := hd
  let _ : Invertible (Q v) := invertibleOne.copy (Q v) hv
  have hgv : Q ((g : V ≃ₗ[ZMod 2] V) v) = 1 := (orth_quad_eq g v).trans hv
  let _ : Invertible (Q ((g : V ≃ₗ[ZMod 2] V) v)) := invertibleOne.copy (Q _) hgv
  exact ⟨(g : V ≃ₗ[ZMod 2] V) v, hgv, mul_reflectionOrthogonal_mul_inv Q g v⟩

/-- An isometric equivalence `e : Q₁.IsometryEquiv Q₂` induces a
`PaperLib.Group.TranspositionMulEquiv`
between `(O(Q₁), orthTransvectionSetF2 Q₁)` and `(O(Q₂), orthTransvectionSetF2 Q₂)`. -/
noncomputable def transpositionMulEquivOfIsometryEquiv {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {Q₁ : QuadraticForm (ZMod 2) V₁} {Q₂ : QuadraticForm (ZMod 2) V₂}
    (e : Q₁.IsometryEquiv Q₂) :
    PaperLib.Group.TranspositionMulEquiv (orthogonalGroup Q₁) (orthTransvectionSetF2 Q₁)
      (orthogonalGroup Q₂) (orthTransvectionSetF2 Q₂) where
  toMulEquiv := e.orthogonalGroupCongr
  map_set' := by
    ext d₂; constructor
    · rintro ⟨d₁, ⟨v, hv, rfl⟩, rfl⟩
      let _ : Invertible (Q₁ v) := invertibleOne.copy (Q₁ v) hv
      have hev : Q₂ (e v) = 1 := (e.map_app v).trans hv
      let _ : Invertible (Q₂ (e v)) := invertibleOne.copy (Q₂ (e v)) hev
      exact ⟨e v, hev, orthogonalGroupCongr_reflectionOrthogonal e v⟩
    · rintro ⟨w, hw, rfl⟩
      have hew : Q₁ (e.symm w) = 1 := (e.symm.map_app w).trans hw
      let _ : Invertible (Q₁ (e.symm w)) := invertibleOne.copy (Q₁ (e.symm w)) hew
      have heew : Q₂ (e (e.symm w)) = 1 := (e.map_app _).trans hew
      let _ : Invertible (Q₂ (e (e.symm w))) := invertibleOne.copy _ heew
      refine ⟨orthTransvectionF2 Q₁ (e.symm w) hew, ⟨e.symm w, hew, rfl⟩,
        (orthogonalGroupCongr_reflectionOrthogonal e (e.symm w)).trans ?_⟩
      refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
      change (orthTransvectionF2 Q₂ (e (e.symm w)) heew : V₂ ≃ₗ[ZMod 2] V₂) x =
        (orthTransvectionF2 Q₂ w hw : V₂ ≃ₗ[ZMod 2] V₂) x
      rw [orthTransvectionF2_apply, orthTransvectionF2_apply, e.apply_symm_apply w]

/-- If `D : Set G` consists of conjugation-invariant involutions whose pairwise products have
orders in `{1, 2, 3}`, then `PaperLib.Group.symEmbedBound G D = m + 1` whenever a chain of length
`m` exists in `D` and no chain of length `m + 1` exists (even when `Subgroup.closure D ≠ ⊤`). -/
theorem symEmbedBound_eq_of_closure_laws {G : Type*} [Group G] {D : Set G}
    (hord : ∀ d ∈ D, orderOf d = 2)
    (hconj : ∀ g : G, ∀ d ∈ D, g * d * g⁻¹ ∈ D)
    (hmul : ∀ d₁ ∈ D, ∀ d₂ ∈ D, 0 < orderOf (d₁ * d₂) ∧ orderOf (d₁ * d₂) ≤ 3)
    {m : ℕ} (hex : ∃ c : Fin m → G, PaperLib.Group.IsTranspositionChain D c)
    (hno : ∀ c : Fin (m + 1) → G, ¬ PaperLib.Group.IsTranspositionChain D c) :
    PaperLib.Group.symEmbedBound G D = m + 1 := by
  let H := Subgroup.closure D; let DH : Set H := Subtype.val ⁻¹' D
  have hH3 : PaperLib.Group.IsThreeTranspositionGroup H DH := by
    refine ⟨le_rfl, fun d hd ↦ (Subgroup.orderOf_coe d).symm.trans (hord d.1 hd),
      fun g d hd ↦ hconj g.1 d.1 hd, ?_,
      fun d₁ hd₁ d₂ hd₂ ↦ by
        rw [← Subgroup.orderOf_coe, Subgroup.coe_mul]; exact hmul _ hd₁ _ hd₂⟩
    rw [eq_top_iff]; rintro ⟨x, hxH⟩ _
    have hx_mem : x ∈ (Subgroup.closure DH).map H.subtype := by
      rw [MonoidHom.map_closure, show H.subtype '' DH = D by
        ext y; simp only [Set.mem_image, Subgroup.coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hyD⟩ ↦ hyD, fun hyD ↦ ⟨Subgroup.subset_closure hyD, hyD⟩⟩]; exact hxH
    obtain ⟨⟨y, hyH⟩, hy_cl, hyx⟩ := Subgroup.mem_map.mp hx_mem
    rwa [← (Subtype.ext hyx : (⟨y, hyH⟩ : H) = ⟨x, hxH⟩)]
  obtain ⟨c, hc⟩ := hex
  let cH : Fin m → H := fun i ↦ ⟨c i, Subgroup.subset_closure (hc.1 i)⟩
  have hcH : PaperLib.Group.IsTranspositionChain DH cH :=
    ⟨fun i ↦ hc.1 i, fun _ _ h ↦ hc.2.1 (congrArg Subtype.val h), fun i j hij ↦ by
      rw [← hc.2.2 i j hij]; exact ⟨fun h ↦ h.map H.subtype, fun h ↦ by ext1; simpa using h.eq⟩⟩
  have hnoH : ∀ c' : Fin (m + 1) → H, ¬ PaperLib.Group.IsTranspositionChain DH c' := fun c' hc' ↦
    hno (fun i ↦ (c' i).1) ⟨fun i ↦ hc'.1 i, fun _ _ h ↦ hc'.2.1 (Subtype.ext h), fun i j hij ↦ by
      rw [← hc'.2.2 i j hij]; exact ⟨fun h ↦ by ext1; simpa using h.eq, fun h ↦ h.map H.subtype⟩⟩
  have hset_eq :
      {n : ℕ | ∃ ψ : Equiv.Perm (Fin n) →* G,
        Function.Injective ψ ∧ ∀ τ : Equiv.Perm (Fin n), τ.IsSwap → ψ τ ∈ D} =
      {n : ℕ | ∃ ψ : Equiv.Perm (Fin n) →* H,
        Function.Injective ψ ∧ ∀ τ : Equiv.Perm (Fin n), τ.IsSwap → ψ τ ∈ DH} := by
    ext n; constructor
    · rintro ⟨ψ, hinj, hswaps⟩
      have hrange : ∀ σ : Equiv.Perm (Fin n), ψ σ ∈ H := fun σ ↦ by
        have hle : Subgroup.closure {τ : Equiv.Perm (Fin n) | τ.IsSwap} ≤ H.comap ψ :=
          (Subgroup.closure_le _).mpr fun τ hτ ↦ Subgroup.subset_closure (hswaps τ hτ)
        rw [Equiv.Perm.closure_isSwap, top_le_iff] at hle
        change σ ∈ H.comap ψ; rw [hle]; trivial
      exact ⟨ψ.codRestrict H hrange, fun _ _ hab ↦ hinj (congrArg Subtype.val hab), hswaps⟩
    · rintro ⟨ψ, hinj, hswaps⟩
      exact ⟨H.subtype.comp ψ, H.subtype_injective.comp hinj, hswaps⟩
  rw [PaperLib.Group.symEmbedBound_def G D, hset_eq, ← PaperLib.Group.symEmbedBound_def H DH]
  exact symEmbedBound_eq_of_chain_bounds hH3 ⟨cH, hcH⟩ hnoH

/-- A sequence of anisotropic vectors `v : Fin m → V` over `ZMod 2` forms a vector chain if
`Q (v i) = 1`, `v` is injective, and distinct entries satisfy `Q.polarBilin (v i) (v j) = 1`
precisely when `|i - j| = 1`. -/
@[expose] def IsOrthChainF2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) {m : ℕ} (v : Fin m → V) : Prop :=
  (∀ i, Q (v i) = 1) ∧ Function.Injective v ∧
    (∀ i j : Fin m, i ≠ j →
      (Q.polarBilin (v i) (v j) = 0 ↔ (i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)))

/-- Explicit definition of `IsOrthChainF2`. -/
theorem isOrthChainF2_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) {m : ℕ} (v : Fin m → V) :
    IsOrthChainF2 Q v =
      ((∀ i, Q (v i) = 1) ∧ Function.Injective v ∧
        (∀ i j : Fin m, i ≠ j →
          (Q.polarBilin (v i) (v j) = 0 ↔ (i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)))) := rfl

/-- Characterization of `IsOrthChainF2`. -/
@[simp, grind =] theorem isOrthChainF2_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) {m : ℕ} (v : Fin m → V) :
    IsOrthChainF2 Q v ↔
      (∀ i, Q (v i) = 1) ∧ Function.Injective v ∧
        (∀ i j : Fin m, i ≠ j →
          (Q.polarBilin (v i) (v j) = 0 ↔ (i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1))) := Iff.rfl

/-- Equivalence between `PaperLib.Group.IsTranspositionChain` on `orthTransvectionSetF2 Q` and
`IsOrthChainF2 Q` when `Q.polarBilin` is nondegenerate. -/
theorem isTranspositionChain_orthF2_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    {m : ℕ} (v : Fin m → V) (hv : ∀ i, Q (v i) = 1) :
    PaperLib.Group.IsTranspositionChain (orthTransvectionSetF2 Q)
      (fun i ↦ orthTransvectionF2 Q (v i) (hv i)) ↔ IsOrthChainF2 Q v := by
  simp only [PaperLib.Group.isTranspositionChain_iff, IsOrthChainF2]
  refine ⟨fun ⟨_, hinj, hadj⟩ ↦
      ⟨hv, fun i j h ↦ hinj ((orthTransvectionF2_eq_iff hQ _ _ _ _).mpr h), fun i j hij ↦ ?_⟩,
    fun ⟨_, hinj, hadj⟩ ↦ ⟨fun i ↦ ⟨v i, hv i, rfl⟩,
      fun i j h ↦ hinj ((orthTransvectionF2_eq_iff hQ _ _ _ _).mp h), fun i j hij ↦ ?_⟩⟩
  · rw [← commute_orthTransvectionF2_iff Q (v i) (v j) (hv i) (hv j)]; exact hadj i j hij
  · rw [commute_orthTransvectionF2_iff]; exact hadj i j hij

/-- Extracting underlying anisotropic vectors from a transposition chain in
`orthTransvectionSetF2 Q`. -/
theorem exists_vectors_of_isTranspositionChain_orthF2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    {m : ℕ} {c : Fin m → orthogonalGroup Q}
    (hc : PaperLib.Group.IsTranspositionChain (orthTransvectionSetF2 Q) c) :
    ∃ v : Fin m → V, IsOrthChainF2 Q v ∧
      ∀ i, ∃ hv : Q (v i) = 1, c i = orthTransvectionF2 Q (v i) (hv) := by
  choose v hv hcv using hc.1
  refine ⟨v, (isTranspositionChain_orthF2_iff hQ v hv).mp ?_, fun i ↦ ⟨hv i, hcv i⟩⟩
  convert hc using 1; exact funext fun i ↦ (hcv i).symm

/-- **Lemma 4 (`main`) in characteristic `2`**: in a finite-dimensional quadratic space `(V, Q)`
over `ZMod 2` with nondegenerate polar form, any linearly independent vector chain `v : Fin m → V`
of anisotropic vectors (`Q (v i) = 1`) extends to a vector chain of any achievable length `n`
(`m ≤ n`). -/
theorem exists_extend_orthF2Chain {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {m n : ℕ} (hmn : m ≤ n)
    {v : Fin m → V} (hv_chain : IsOrthChainF2 Q v) (hv_li : LinearIndependent (ZMod 2) v)
    {w : Fin n → V} (hw_chain : IsOrthChainF2 Q w) :
    ∃ v' : Fin n → V, IsOrthChainF2 Q v' ∧
      ∀ i : Fin m, v' ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = v i := by
  by_cases hmeq : m = n
  · refine ⟨fun j ↦ v ⟨j.1, hmeq ▸ j.2⟩,
      ⟨fun j ↦ hv_chain.1 _, fun _ _ hij ↦ Fin.ext (Fin.mk.inj (hv_chain.2.1 hij)),
       fun _ _ hij ↦ hv_chain.2.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))⟩, fun _ ↦ rfl⟩
  have hmlt : m < n := Nat.lt_of_le_of_ne hmn hmeq
  let w_init : Fin m → V := fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
  have hw_init_li : LinearIndependent (ZMod 2) w_init := by
    let idx (k : Fin (m + 1)) : Fin n := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt hmlt)⟩
    refine linearIndependent_of_bilinChain Q.polarBilin (fun k ↦ w (idx k))
      (fun i j hij ↦ (hw_chain.2.2 _ _ (fun h ↦ by
        have := Fin.mk.inj h; change i.1 = j.1 at this; omega)).mpr
        ⟨by simp [idx]; omega, by simp [idx]; omega⟩)
      (fun i h0 ↦ by
        have hadj := ((hw_chain.2.2 _ _ (fun h ↦ by
          have := Fin.mk.inj h; change i.castSucc.1 = i.succ.1 at this; simp at this)).mp h0).1
        simp [idx] at hadj)
  let S : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range w_init)
  let bw : Module.Basis (Fin m) (ZMod 2) S := Module.Basis.span hw_init_li
  let f : S →ₗ[ZMod 2] V := bw.constr (ZMod 2) v
  have hf_w (i : Fin m) : f (bw i) = v i := bw.constr_basis (ZMod 2) v i
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    have h0 : ∑ i : Fin m, bw.repr x i • v i = 0 := by
      have hfx : f x = ∑ i : Fin m, bw.repr x i • v i := by
        conv_lhs => rw [← bw.sum_repr x]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hf_w]
      exact hfx.symm.trans hx
    rw [← bw.sum_repr x]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [linearIndependent_iff'.mp hv_li Finset.univ (bw.repr x) h0 i (Finset.mem_univ i),
        zero_smul]
  have hf_Q : ∀ x : S, Q (f x) = Q x := by
    intro x; have hbw_coe (i : Fin m) : (bw i : V) = w_init i :=
      congrArg Subtype.val (Module.Basis.span_apply hw_init_li i)
    have hQ_span : ∀ (s : Finset (Fin m)) (c : Fin m → ZMod 2),
        Q (∑ i ∈ s, c i • v i) = Q (∑ i ∈ s, c i • w_init i) := by
      intro s c; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add Q,
          QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
          hv_chain.1 a, hw_chain.1 _, ih, ← polarBilin_apply_apply, ← polarBilin_apply_apply,
          map_sum (Q.polarBilin (c a • v a)), map_sum (Q.polarBilin (c a • w_init a))]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]; congr 2
        have hia' : (⟨a.1, Nat.lt_of_lt_of_le a.2 hmn⟩ : Fin n) ≠
            ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ := fun h ↦ hia (Fin.ext (Fin.mk.inj h))
        rcases zmod2_cases (Q.polarBilin (v a) (v i)) with hb | hb
        · rw [hb]; exact ((hw_chain.2.2 _ _ hia').mpr ((hv_chain.2.2 a i hia).mp hb)).symm
        · rw [hb]; by_contra hne1
          have h0 := (hv_chain.2.2 a i hia).mpr ((hw_chain.2.2 _ _ hia').mp
            ((zmod2_cases _).resolve_right (Ne.symm hne1)))
          rw [hb] at h0; exact one_ne_zero h0
    have hleft : f x = ∑ i : Fin m, bw.repr x i • v i := by
      conv_lhs => rw [← bw.sum_repr x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hf_w]
    have hright : (x : V) = ∑ i : Fin m, bw.repr x i • w_init i := by
      conv_lhs => rw [← bw.sum_repr x]
      rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Submodule.coe_smul, hbw_coe]
    rw [hleft, hright]; exact hQ_span Finset.univ (bw.repr x)
  obtain ⟨Φ, hΦ⟩ := QuadraticForm.exists_orthogonalGroup_extend_of_charTwo hQ f hf_inj hf_Q
  let v' : Fin n → V := fun j ↦ (Φ : V ≃ₗ[ZMod 2] V) (w j)
  refine ⟨v', ⟨fun j ↦ (orth_quad_eq Φ (w j)).trans (hw_chain.1 j),
    fun _ _ hij ↦ hw_chain.2.1 ((Φ : V ≃ₗ[ZMod 2] V).injective hij), fun i j hij ↦ ?_⟩,
    fun i ↦ ?_⟩
  · change Q.polarBilin (v' i) (v' j) = 0 ↔ _; rw [orth_polar_eq Φ]; exact hw_chain.2.2 i j hij
  · have hbw_coe : (bw i : V) = w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ :=
      congrArg Subtype.val (Module.Basis.span_apply hw_init_li i)
    dsimp only [v']; rw [← hbw_coe, hΦ (bw i), hf_w]

lemma isOrthChainF2_snoc {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} {n : ℕ} {c : Fin n → V} (hc : IsOrthChainF2 Q c)
    {w : V} (hwQ : Q w = 1) (hw_ne : ∀ i : Fin n, c i ≠ w)
    (hwB : ∀ i : Fin n, Q.polarBilin (c i) w = if i.1 + 1 = n then 1 else 0) :
    IsOrthChainF2 Q (Fin.snoc c w) := by
  refine ⟨Fin.lastCases (by simpa using hwQ) (fun i ↦ by simpa using hc.1 i), ?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij.symm (hw_ne j')
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd hij (hw_ne i')
    · simp only [Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hc.2.1 hij)
  · have hlast : ∀ i : Fin n, Q.polarBilin (c i) w = 0 ↔ i.1 + 1 ≠ n ∧ n + 1 ≠ i.1 := fun i ↦ by
      rw [hwB i]; split_ifs with h1
      · exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h1 h.1⟩
      · exact ⟨fun _ ↦ ⟨h1, by omega⟩, fun _ ↦ rfl⟩
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · exact absurd rfl hij
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc,
        polarBilin_apply_apply, polar_comm Q w (c j')]
      simpa [polarBilin_apply_apply, and_comm] using hlast j'
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last] using hlast i'
    · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using
        hc.2.2 i' j' fun h ↦ hij (congrArg Fin.castSucc h)

end OrthTransvectionF2

section ReflectionGenerationF2

lemma eq_vec2_zmod2 (v : Fin 2 → ZMod 2) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

lemma eq_vec4_zmod2 (v : Fin 4 → ZMod 2) : v = ![v 0, v 1, v 2, v 3] := by
  ext i; fin_cases i <;> rfl

lemma polarBilin_prod_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (Q₁ : QuadraticForm (ZMod 2) V₁) (Q₂ : QuadraticForm (ZMod 2) V₂) (x₁ y₁ : V₁) (x₂ y₂ : V₂) :
    (Q₁.prod Q₂).polarBilin (x₁, x₂) (y₁, y₂) = Q₁.polarBilin x₁ y₁ + Q₂.polarBilin x₂ y₂ := by
  change (Q₁ (x₁ + y₁) + Q₂ (x₂ + y₂) - (Q₁ x₁ + Q₂ x₂) - (Q₁ y₁ + Q₂ y₂)) =
    (Q₁ (x₁ + y₁) - Q₁ x₁ - Q₁ y₁) + (Q₂ (x₂ + y₂) - Q₂ x₂ - Q₂ y₂); ring

/-- Associativity isometry equivalence `((Q₁.prod Q₂).prod Q₃) ≃q (Q₁.prod (Q₂.prod Q₃))`. -/
def prodAssocEquiv {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] [AddCommGroup V₃] [Module (ZMod 2) V₃]
    {Q₁ : QuadraticForm (ZMod 2) V₁} {Q₂ : QuadraticForm (ZMod 2) V₂}
    {Q₃ : QuadraticForm (ZMod 2) V₃} :
    ((Q₁.prod Q₂).prod Q₃).IsometryEquiv (Q₁.prod (Q₂.prod Q₃)) :=
  IsometryEquiv.prodAssoc Q₁ Q₂ Q₃

theorem equivOfIso {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {Q₁ : QuadraticForm (ZMod 2) V₁} {Q₂ : QuadraticForm (ZMod 2) V₂}
    (e : Q₁.IsometryEquiv Q₂) : Q₁.Equivalent Q₂ := ⟨e⟩

private lemma eq_of_sq_eq_one_and_mul_eq_one {G : Type*} [Group G] {r g : G}
    (hr2 : r ^ 2 = 1) (hrg : r * g = 1) : g = r := by
  calc g = 1 * g := (one_mul g).symm
    _ = r ^ 2 * g := by rw [hr2]
    _ = r * (r * g) := by rw [_root_.sq, mul_assoc]
    _ = r := by rw [hrg, mul_one]

private lemma closure_orthTransvectionSetF2_of_isometryEquiv {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {Q₁ : QuadraticForm (ZMod 2) V₁} {Q₂ : QuadraticForm (ZMod 2) V₂}
    (e : Q₁.IsometryEquiv Q₂) (h : Subgroup.closure (orthTransvectionSetF2 Q₁) = ⊤) :
    Subgroup.closure (orthTransvectionSetF2 Q₂) = ⊤ := by
  let te := transpositionMulEquivOfIsometryEquiv e
  rw [← te.map_set', ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, h,
    Subgroup.map_top_of_surjective _ te.toMulEquiv.surjective]

/-- `O_2^+(2)` (`stdPlusZMod2 1`) is generated by its unique orthogonal transvection `t(1, 1)`. -/
theorem closure_orthTransvectionSetF2_stdPlusZMod2_one :
    Subgroup.closure (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 1)) = ⊤ := by
  rw [eq_top_iff]; intro g _
  let V2 := Fin 2 → ZMod 2; let Q := QuadraticForm.stdPlusZMod2 1
  let coeL (k : orthogonalGroup Q) : V2 ≃ₗ[ZMod 2] V2 := k
  let r := orthTransvectionF2 Q ![1, 1] (by decide)
  have hr : r ∈ Subgroup.closure (orthTransvectionSetF2 Q) :=
    Subgroup.subset_closure ⟨![1, 1], by decide, rfl⟩
  have hg11 : coeL g ![1, 1] = ![1, 1] := by
    have hQv : Q (coeL g ![1, 1]) = 1 := (orth_quad_eq g ![1, 1]).trans (by decide)
    obtain ⟨a, b, hab⟩ : ∃ a b, coeL g ![1, 1] = ![a, b] := ⟨_, _, eq_vec2_zmod2 _⟩
    rw [hab] at hQv ⊢; rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    all_goals first | exact absurd hQv (by decide) | rfl
  have heq_of (g' : orthogonalGroup Q) (h10 : coeL g' ![1, 0] = ![1, 0])
      (h11 : coeL g' ![1, 1] = ![1, 1]) : g' = 1 := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    have hx : x = (x 0 + x 1) • (![1, 0] : V2) + x 1 • (![1, 1] : V2) := by
      ext i; fin_cases i <;> simp [add_assoc, add_self_vec_zmod2]
    rw [hx, map_add, map_smul, map_smul, h10, h11]
    ext i; fin_cases i <;> simp [add_assoc, add_self_vec_zmod2]
  have hQu : Q (coeL g ![1, 0]) = 0 := (orth_quad_eq g ![1, 0]).trans (by decide)
  have hu0 : coeL g ![1, 0] ≠ 0 := fun h ↦ by
    have h0 := congrFun ((coeL g).injective (h.trans (map_zero _).symm)) 0; exact one_ne_zero h0
  obtain ⟨a, b, hab⟩ : ∃ a b, coeL g ![1, 0] = ![a, b] := ⟨_, _, eq_vec2_zmod2 _⟩
  rw [hab] at hQu hu0
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · exact absurd (by decide : (![0, 0] : V2) = 0) hu0
  · have hrg : r * g = 1 := heq_of _
      (by change coeL r (coeL g ![1, 0]) = ![1, 0]; rw [hab, orthTransvectionF2_apply]; decide)
      (by change coeL r (coeL g ![1, 1]) = ![1, 1]; rw [hg11, orthTransvectionF2_apply]; decide)
    have hr2 : r ^ 2 = 1 := by
      rw [← pow_orderOf_eq_one r,
        orderOf_orthTransvectionF2 (QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate 1)
          ![1, 1] (by decide)]
    rwa [eq_of_sq_eq_one_and_mul_eq_one hr2 hrg]
  · rw [heq_of g hab hg11]; exact one_mem _
  · exact absurd hQu (by decide)

/-- `O_2^-(2)` (`stdMinusZMod2 0`) is generated by its three orthogonal transvections. -/
theorem closure_orthTransvectionSetF2_stdMinusZMod2_zero :
    Subgroup.closure (orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 0)) = ⊤ := by
  rw [eq_top_iff]; intro g _
  let V2 := Fin 2 → ZMod 2; let Q := QuadraticForm.stdMinusZMod2 0
  let coeL (k : orthogonalGroup Q) : V2 ≃ₗ[ZMod 2] V2 := k
  let H := Subgroup.closure (orthTransvectionSetF2 Q)
  let r₁ := orthTransvectionF2 Q ![1, 0] (by decide)
  let r₂ := orthTransvectionF2 Q ![0, 1] (by decide)
  let r₃ := orthTransvectionF2 Q ![1, 1] (by decide)
  have hr₁ : r₁ ∈ H := Subgroup.subset_closure ⟨![1, 0], by decide, rfl⟩
  have hr₂ : r₂ ∈ H := Subgroup.subset_closure ⟨![0, 1], by decide, rfl⟩
  have hr₃ : r₃ ∈ H := Subgroup.subset_closure ⟨![1, 1], by decide, rfl⟩
  have hQ1 : ∀ v : V2, Q v = 1 → v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
    intro v hv; obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨_, _, eq_vec2_zmod2 v⟩
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    all_goals first | exact absurd hv (by decide) | simp
  have hstep1 : ∃ h₁ ∈ H, coeL (h₁ * g) ![1, 0] = ![1, 0] := by
    rcases hQ1 _ ((orth_quad_eq g ![1, 0]).trans (by decide)) with h10 | h01 | h11
    · exact ⟨1, one_mem H, by simpa using h10⟩
    · refine ⟨r₃, hr₃, ?_⟩
      change coeL r₃ (coeL g ![1, 0]) = ![1, 0]; rw [h01, orthTransvectionF2_apply]; decide
    · refine ⟨r₂, hr₂, ?_⟩
      change coeL r₂ (coeL g ![1, 0]) = ![1, 0]; rw [h11, orthTransvectionF2_apply]; decide
  obtain ⟨h₁, hh₁, hg₁_10⟩ := hstep1; let g₁ := h₁ * g
  have hBv : Q.polarBilin ![1, 0] (coeL g₁ ![0, 1]) = 1 := by
    have h := orth_polar_eq g₁ ![1, 0] ![0, 1]; rw [hg₁_10] at h; exact h.trans (by decide)
  have heq_of (g' : orthogonalGroup Q) (h10 : coeL g' ![1, 0] = ![1, 0])
      (h01 : coeL g' ![0, 1] = ![0, 1]) : g' = 1 := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    have hx : x = x 0 • (![1, 0] : V2) + x 1 • (![0, 1] : V2) := by ext i; fin_cases i <;> simp
    rw [hx, map_add, map_smul, map_smul, h10, h01]; ext i; fin_cases i <;> simp
  have hg₁_mem : g₁ ∈ H := by
    rcases hQ1 _ ((orth_quad_eq g₁ ![0, 1]).trans (by decide)) with h10 | h01 | h11
    · rw [h10] at hBv; exact absurd hBv (by decide)
    · rw [heq_of g₁ hg₁_10 h01]; exact one_mem H
    · have hr₁g₁ : r₁ * g₁ = 1 := heq_of _
        (by
          change coeL r₁ (coeL g₁ ![1, 0]) = ![1, 0]
          rw [hg₁_10, orthTransvectionF2_apply]; decide)
        (by
          change coeL r₁ (coeL g₁ ![0, 1]) = ![0, 1]
          rw [h11, orthTransvectionF2_apply]; decide)
      have hr₁_sq : r₁ ^ 2 = 1 := by
        rw [← pow_orderOf_eq_one r₁,
          orderOf_orthTransvectionF2 (QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate 0)
            ![1, 0] (by decide)]
      rwa [eq_of_sq_eq_one_and_mul_eq_one hr₁_sq hr₁g₁]
  have hg_eq : g = h₁⁻¹ * g₁ := by simp [g₁, ← mul_assoc]
  rw [hg_eq]; exact mul_mem (inv_mem hh₁) hg₁_mem

private lemma orthogonal_span_pair_compl {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {x y : V} (hxy : Q.polarBilin x y = 1) :
    let S := Submodule.span (ZMod 2) ({x, y} : Set V)
    IsCompl S (LinearMap.BilinForm.orthogonal Q.polarBilin S) ∧
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin S)).polarBilin.Nondegenerate ∧
      Module.finrank (ZMod 2) (LinearMap.BilinForm.orthogonal Q.polarBilin S) + 2 =
        Module.finrank (ZMod 2) V := by
  intro S
  have hB_alt := QuadraticForm.isAlt_polarBilin Q
  have hyx : Q.polarBilin y x = 1 := by
    rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply, hxy]
  have hcompl : IsCompl S (LinearMap.BilinForm.orthogonal Q.polarBilin S) := by
    refine (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hB_alt.isRefl).mp <|
      (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (hB_alt.isRefl.domRestrict S)).mpr
        fun z hz ↦ ?_
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp z.2
    have ha : a = 0 := by
      have hy : Q.polarBilin z y = 0 := hz ⟨y, Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩⟩
      rw [← hab, map_add, LinearMap.add_apply, LinearMap.map_smul₂, LinearMap.map_smul₂,
        smul_eq_mul, smul_eq_mul, hxy, hB_alt y, mul_one, mul_zero, add_zero] at hy
      exact hy
    have hb : b = 0 := by
      have hx : Q.polarBilin z x = 0 := hz ⟨x, Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩⟩
      rw [← hab, map_add, LinearMap.add_apply, LinearMap.map_smul₂, LinearMap.map_smul₂,
        smul_eq_mul, smul_eq_mul, hB_alt x, hyx, mul_zero, mul_one, zero_add] at hx
      exact hx
    exact Subtype.ext (by simp [← hab, ha, hb])
  refine ⟨hcompl, ?_, LinearMap.BilinForm.IsAlt.finrank_orthogonal_span_pair_add_two hB_alt hyx⟩
  rw [show (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin S)).polarBilin =
    LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.BilinForm.orthogonal Q.polarBilin S) from
      LinearMap.BilinForm.ext fun _ _ ↦ rfl]
  exact LinearMap.BilinForm.IsAlt.restrict_nondegenerate_orthogonal_span_pair hB_alt hyx hQ

private theorem closure_orthTransvectionSetF2_prod_plane_eq_top
    {Q₀ : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2)}
    (hQ₀_cases : Q₀ = QuadraticForm.stdMinusZMod2 0 ∨ Q₀ = QuadraticForm.stdPlusZMod2 1)
    {V₁ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁] [FiniteDimensional (ZMod 2) V₁]
    {Q₁ : QuadraticForm (ZMod 2) V₁} (hQ₁_nd : Q₁.polarBilin.Nondegenerate)
    (hgen₁ : Subgroup.closure (orthTransvectionSetF2 Q₁) = ⊤)
    (hdim₁ : 4 ≤ Module.finrank (ZMod 2) V₁) :
    Subgroup.closure (orthTransvectionSetF2 (Q₀.prod Q₁)) = ⊤ := by
  let W := (Fin 2 → ZMod 2) × V₁; let Q := Q₀.prod Q₁
  let coeL (k : orthogonalGroup Q) : W ≃ₗ[ZMod 2] W := k
  let H := Subgroup.closure (orthTransvectionSetF2 Q)
  have hB_alt := QuadraticForm.isAlt_polarBilin Q
  have hB_symm (u v : W) : Q.polarBilin u v = Q.polarBilin v u := by
    rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
  have hQ₀_nd : Q₀.polarBilin.Nondegenerate := by
    rcases hQ₀_cases with rfl | rfl
    · exact QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate 0
    · exact QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate 1
  have hQ_nd : Q.polarBilin.Nondegenerate :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB_alt.isRefl).mpr fun x hx ↦ Prod.ext
      (hQ₀_nd.1 x.1 fun p ↦ by
        have h0 := hx (p, 0); rw [polarBilin_prod_apply, map_zero, add_zero] at h0; exact h0)
      (hQ₁_nd.1 x.2 fun v ↦ by
        have h0 := hx (0, v); rw [polarBilin_prod_apply, map_zero] at h0; simpa using h0)
  have htrans1 :
      ∀ {x z : W}, Q x = 1 → Q z = 1 → Q.polarBilin x z = 1 → ∃ h ∈ H, coeL h x = z := by
    intro x z hx hz hBxz
    have hQxz : Q (x + z) = 1 := by
      rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, hx, hz, hBxz]; decide
    refine ⟨orthTransvectionF2 Q (x + z) hQxz, Subgroup.subset_closure ⟨x + z, hQxz, rfl⟩, ?_⟩
    rw [orthTransvectionF2_apply, show Q.polarBilin (x + z) x = 1 by
      rw [map_add, LinearMap.add_apply, hB_alt x, zero_add, hB_symm, hBxz],
      one_smul, ← add_assoc, add_self_vec_zmod2 x, zero_add]
  have htrans : ∀ {x y : W}, Q x = 1 → Q y = 1 → ∃ h ∈ H, coeL h x = y := by
    intro x y hx hy; by_cases hxy : x = y
    · exact ⟨1, one_mem H, by rw [hxy]; rfl⟩
    rcases zmod2_cases (Q.polarBilin x y) with hBxy | hBxy
    · have hex_pair : ∀ u : W, u ≠ 0 → ∃ w : W, Q.polarBilin u w = 1 := fun u hu0 ↦ by
        obtain ⟨w, hw⟩ : ∃ w, Q.polarBilin u w ≠ 0 := by
          by_contra h; push Not at h; exact hu0 (hQ_nd.1 u h)
        exact ⟨w, eq_one_of_ne_zero_zmod2 hw⟩
      obtain ⟨b, hb⟩ := hex_pair x fun h ↦ by simp [h] at hx
      obtain ⟨c, hc⟩ := hex_pair y fun h ↦ by simp [h] at hy
      obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, Q.polarBilin x w₀ = 1 ∧ Q.polarBilin y w₀ = 1 := by
        rcases zmod2_cases (Q.polarBilin y b) with hyb | hyb
        · rcases zmod2_cases (Q.polarBilin x c) with hxc | hxc
          · exact ⟨b + c, by rw [map_add (Q.polarBilin x), hb, hxc, add_zero],
              by rw [map_add (Q.polarBilin y), hyb, hc, zero_add]⟩
          · exact ⟨c, hxc, hc⟩
        · exact ⟨b, hb, hyb⟩
      have hmid : ∃ z : W, Q z = 1 ∧ Q.polarBilin x z = 1 ∧ Q.polarBilin y z = 1 := by
        rcases zmod2_cases (Q w₀) with hQw₀ | hQw₀
        · let U : Submodule (ZMod 2) W :=
            LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span (ZMod 2) {x, w₀})
          obtain ⟨_, hU_nd, hU_dim0⟩ := orthogonal_span_pair_compl hQ_nd hw₀.1
          change Module.finrank (ZMod 2) U + 2 =
            Module.finrank (ZMod 2) ((Fin 2 → ZMod 2) × V₁) at hU_dim0
          have hU_dim : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V₁ := by
            simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hU_dim0; omega
          let u : W := y + x
          have huU : u ∈ U := by
            intro p hp
            obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
            simp [show Q.polarBilin x u = 0 by rw [map_add, hBxy, hB_alt x, add_zero],
              show Q.polarBilin w₀ u = 0 by
                rw [map_add, hB_symm w₀ y, hB_symm w₀ x, hw₀.1, hw₀.2]
                exact CharTwo.add_self_eq_zero _]
          let uU : U := ⟨u, huU⟩
          obtain ⟨u'₀, hu'₀⟩ : ∃ u'₀ : U, (Q.restrict U).polarBilin uU u'₀ ≠ 0 := by
            by_contra h; push Not at h
            have h0 : u = 0 := congrArg Subtype.val (hU_nd.1 uU h)
            exact hxy (by
              have h' := congrArg (· + x) h0
              dsimp only [u] at h'
              rw [add_assoc, add_self_vec_zmod2, add_zero, zero_add] at h'; exact h'.symm)
          let u'U : U := ((Q.restrict U).polarBilin uU u'₀)⁻¹ • u'₀
          have huu' : (Q.restrict U).polarBilin uU u'U = 1 := by
            rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu'₀]
          obtain ⟨_, hU'_nd, hU'_dim0⟩ := orthogonal_span_pair_compl hU_nd huu'
          let U' := LinearMap.BilinForm.orthogonal (Q.restrict U).polarBilin
            (Submodule.span (ZMod 2) {uU, u'U})
          change Module.finrank (ZMod 2) U' + 2 = Module.finrank (ZMod 2) U at hU'_dim0
          have hU'_dim : 2 ≤ Module.finrank (ZMod 2) U' := by omega
          let _ : Nontrivial U' :=
            Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hU'_dim)
          obtain ⟨vU', hvU'Q⟩ :=
            QuadraticForm.exists_anisotropic_of_polarBilin_nondegenerate hU'_nd
          have hv1 : Q vU'.1.1 = 1 := eq_one_of_ne_zero_zmod2 hvU'Q
          have hv_orth : vU'.1.1 ∈ U := vU'.1.2
          have huv : Q.polarBilin u vU'.1.1 = 0 :=
            vU'.2 uU (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
          refine ⟨w₀ + vU'.1.1, ?_, ?_, ?_⟩
          · rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, hQw₀, hv1,
              hv_orth w₀ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩), zero_add, add_zero]
          · rw [map_add, hw₀.1,
              hv_orth x (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩), add_zero]
          · have hyxu : y = x + u := by
              dsimp only [u]
              rw [add_comm y x, ← add_assoc, add_self_vec_zmod2, zero_add]
            rw [map_add, hw₀.2, hyxu, LinearMap.map_add₂,
              hv_orth x (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩), huv, add_zero, add_zero]
        · exact ⟨w₀, hQw₀, hw₀.1, hw₀.2⟩
      obtain ⟨z, hzQ, hxz, hyz⟩ := hmid
      obtain ⟨h₁, hh₁, hh₁_eq⟩ := htrans1 hx hzQ hxz
      obtain ⟨h₂, hh₂, hh₂_eq⟩ := htrans1 hzQ hy ((hB_symm z y).trans hyz)
      refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, ?_⟩
      change coeL h₂ (coeL h₁ x) = y
      rw [hh₁_eq, hh₂_eq]
    · exact htrans1 hx hy hBxy
  rw [eq_top_iff]; intro g _
  obtain ⟨a₀, b₀, ha₀, hBa₀b₀⟩ :
      ∃ a₀ b₀ : Fin 2 → ZMod 2, Q₀ a₀ = 1 ∧ Q₀.polarBilin a₀ b₀ = 1 := by
    rcases hQ₀_cases with rfl | rfl
    · exact ⟨![1, 0], ![0, 1], by decide, by decide⟩
    · exact ⟨![1, 1], ![0, 1], by decide, by decide⟩
  let e₀ : W := (a₀, 0); let f₀ : W := (b₀, 0)
  have hQe₀ : Q e₀ = 1 := by change Q₀ a₀ + Q₁ 0 = 1; rw [ha₀, map_zero, add_zero]
  have hBe₀f₀ : Q.polarBilin e₀ f₀ = 1 := by rw [polarBilin_prod_apply]; simp [hBa₀b₀]
  obtain ⟨h₁, hh₁, hh₁_e₀⟩ := htrans ((orth_quad_eq g e₀).trans hQe₀) hQe₀
  let g₁ := h₁ * g
  have hg₁_e₀ : coeL g₁ e₀ = e₀ := hh₁_e₀
  let f₁ := coeL g₁ f₀
  have hBf₀ : Q₀.polarBilin a₀ (f₁.1 + b₀) = 0 := by
    have h1 : Q.polarBilin e₀ (coeL g₁ f₀) = 1 := by
      have h := orth_polar_eq g₁ e₀ f₀; rw [hg₁_e₀] at h; exact h.trans hBe₀f₀
    have h2 : Q₀.polarBilin a₀ f₁.1 = 1 := by
      have h3 : Q.polarBilin e₀ (coeL g₁ f₀) = Q₀.polarBilin a₀ f₁.1 := by
        rw [polarBilin_prod_apply]; simp [f₁]
      exact h3.symm.trans h1
    rw [map_add, h2, hBa₀b₀]; exact CharTwo.add_self_eq_zero _
  obtain ⟨c, hc⟩ : ∃ c : ZMod 2, f₁.1 = b₀ + c • a₀ := by
    have ha₀_ne : a₀ ≠ 0 := fun h ↦ by simp [h] at ha₀
    have hker : LinearMap.ker (Q₀.polarBilin a₀) = ZMod 2 ∙ a₀ := by
      refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_).symm
      · exact Set.singleton_subset_iff.mpr
          (LinearMap.mem_ker.mpr (QuadraticForm.isAlt_polarBilin Q₀ a₀))
      · rw [finrank_span_singleton ha₀_ne]
        have hrn := LinearMap.finrank_range_add_finrank_ker (Q₀.polarBilin a₀)
        have htop : LinearMap.range (Q₀.polarBilin a₀) = ⊤ := eq_top_iff.mpr fun r _ ↦
          ⟨r • b₀, by rw [map_smul, smul_eq_mul, hBa₀b₀, mul_one]⟩
        rw [htop, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
        omega
    have hmem : f₁.1 + b₀ ∈ ZMod 2 ∙ a₀ := hker ▸ LinearMap.mem_ker.mpr hBf₀
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, by
      have hc' := congrArg (· + b₀) hc
      rw [add_assoc, add_self_vec_zmod2, add_zero, add_comm] at hc'; exact hc'.symm⟩
  let w : W := (0, f₁.2)
  have hf₁_decomp : f₁ = f₀ + c • e₀ + w := by
    refine Prod.ext ?_ ?_
    · change f₁.1 = b₀ + c • a₀ + 0; rw [hc, add_zero]
    · change f₁.2 = (0 : V₁) + c • 0 + f₁.2; simp
  have hQw : Q w = 0 := by
    have hQf₁ : Q f₁ = Q f₀ := orth_quad_eq g₁ f₀
    have hQf₀c : Q (f₀ + c • e₀) = Q f₀ := by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hQe₀, smul_eq_mul,
        ← polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul, hB_symm f₀ e₀, hBe₀f₀,
        mul_one]
      rcases zmod2_cases c with rfl | rfl
      · simp
      · rw [mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hBf₀w : Q.polarBilin (f₀ + c • e₀) w = 0 := by
      rw [polarBilin_prod_apply]
      change Q₀.polarBilin (b₀ + c • a₀) 0 + Q₁.polarBilin ((0 : V₁) + c • 0) f₁.2 = 0
      simp
    rw [hf₁_decomp, QuadraticMap.map_add Q, ← polarBilin_apply_apply, hQf₀c, hBf₀w,
      add_zero] at hQf₁
    exact add_left_cancel (hQf₁.trans (add_zero (Q f₀)).symm)
  let z : W := e₀ + w
  have hQz : Q z = 1 := by
    rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, hQe₀, hQw,
      show Q.polarBilin e₀ w = 0 by rw [polarBilin_prod_apply]; simp, add_zero, add_zero]
  have hBze₀ : Q.polarBilin z e₀ = 0 := by
    rw [map_add, LinearMap.add_apply, hB_alt e₀, zero_add, polarBilin_prod_apply]; simp
  have hBzf₀ : Q.polarBilin z f₀ = 1 := by
    rw [map_add, LinearMap.add_apply, hBe₀f₀, polarBilin_prod_apply]; simp
  have hBzw : Q.polarBilin z w = 0 := by
    rw [map_add, LinearMap.add_apply, hB_alt w, add_zero, polarBilin_prod_apply]; simp
  have hfix_plane : ∃ h₂ ∈ H, coeL (h₂ * g₁) e₀ = e₀ ∧ coeL (h₂ * g₁) f₀ = f₀ := by
    rcases zmod2_cases c with rfl | rfl
    · refine ⟨orthTransvectionF2 Q z hQz * orthTransvectionF2 Q e₀ hQe₀,
        mul_mem (Subgroup.subset_closure ⟨z, hQz, rfl⟩) (Subgroup.subset_closure ⟨e₀, hQe₀, rfl⟩),
        ?_, ?_⟩
      · change (orthTransvectionF2 Q z hQz : W ≃ₗ[ZMod 2] W)
          ((orthTransvectionF2 Q e₀ hQe₀ : W ≃ₗ[ZMod 2] W) (coeL g₁ e₀)) = e₀
        rw [hg₁_e₀, orthTransvectionF2_apply Q e₀ hQe₀ e₀, hB_alt e₀, zero_smul, add_zero,
          orthTransvectionF2_apply Q z hQz e₀, hBze₀, zero_smul, add_zero]
      · have hBe₀f₁ : Q.polarBilin e₀ f₁ = 1 := by
          rw [hf₁_decomp, zero_smul, add_zero, map_add, hBe₀f₀, polarBilin_prod_apply]
          simp
        have hBzf₁ : Q.polarBilin z f₁ = 1 := by
          rw [hf₁_decomp, zero_smul, add_zero, map_add, hBzf₀, hBzw, add_zero]
        change (orthTransvectionF2 Q z hQz : W ≃ₗ[ZMod 2] W)
          ((orthTransvectionF2 Q e₀ hQe₀ : W ≃ₗ[ZMod 2] W) f₁) = f₀
        rw [orthTransvectionF2_apply Q e₀ hQe₀ f₁, orthTransvectionF2_apply Q z hQz,
          hBe₀f₁, one_smul, map_add, hBzf₁, hBze₀, add_zero, one_smul,
          hf₁_decomp, zero_smul, add_zero]
        change f₀ + w + e₀ + (e₀ + w) = f₀
        abel_nf; simp [two_smul, add_self_vec_zmod2]
    · refine ⟨orthTransvectionF2 Q z hQz, Subgroup.subset_closure ⟨z, hQz, rfl⟩, ?_, ?_⟩
      · change (orthTransvectionF2 Q z hQz : W ≃ₗ[ZMod 2] W) (coeL g₁ e₀) = e₀
        rw [hg₁_e₀, orthTransvectionF2_apply Q z hQz e₀, hBze₀, zero_smul, add_zero]
      · have hBzf₁ : Q.polarBilin z f₁ = 1 := by
          rw [hf₁_decomp, one_smul, map_add, map_add, hBzf₀, hBze₀, add_zero, hBzw, add_zero]
        change (orthTransvectionF2 Q z hQz : W ≃ₗ[ZMod 2] W) f₁ = f₀
        rw [orthTransvectionF2_apply Q z hQz f₁, hBzf₁, one_smul, hf₁_decomp, one_smul]
        change f₀ + e₀ + w + (e₀ + w) = f₀
        abel_nf; simp [two_smul, add_self_vec_zmod2]
  obtain ⟨h₂, hh₂, hg₂_e₀, hg₂_f₀⟩ := hfix_plane; let g₂ := h₂ * g₁
  have hg₂_fst : ∀ p : Fin 2 → ZMod 2, coeL g₂ (p, 0) = (p, 0) := by
    intro p; have hli₀ : LinearIndependent (ZMod 2) ![a₀, b₀] := by
      rw [LinearIndependent.pair_iff]; intro r s hrs; refine ⟨?_, ?_⟩
      · simpa [map_add, map_smul, smul_eq_mul, hBa₀b₀, (QuadraticForm.isAlt_polarBilin Q₀) b₀]
          using congrArg (Q₀.polarBilin · b₀) hrs
      · simpa [map_add, map_smul, smul_eq_mul, hBa₀b₀, (QuadraticForm.isAlt_polarBilin Q₀) a₀]
          using congrArg (Q₀.polarBilin a₀ ·) hrs
    have hsp₀ : Submodule.span (ZMod 2) ({a₀, b₀} : Set (Fin 2 → ZMod 2)) = ⊤ := by
      rw [show ({a₀, b₀} : Set (Fin 2 → ZMod 2)) = Set.range ![a₀, b₀] by
        ext v
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hli₀, Fintype.card_fin, Module.finrank_fin_fun]
    have hp_mem : p ∈ Submodule.span (ZMod 2) ({a₀, b₀} : Set (Fin 2 → ZMod 2)) :=
      hsp₀ ▸ Submodule.mem_top
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hp_mem
    have hp_prod : (r • a₀ + s • b₀, (0 : V₁)) = r • e₀ + s • f₀ := by
      refine Prod.ext rfl ?_
      change (0 : V₁) = r • 0 + s • 0; simp
    rw [hp_prod, map_add, map_smul, map_smul, hg₂_e₀, hg₂_f₀]
  have hg₂_snd : ∀ v : V₁, (coeL g₂ (0, v)).1 = 0 := by
    intro v; refine hQ₀_nd.1 _ fun p ↦ ?_
    have hp : Q.polarBilin (p, 0) (coeL g₂ (0, v)) = Q.polarBilin (p, 0) (0, v) := by
      have h := orth_polar_eq g₂ (p, 0) (0, v); rwa [hg₂_fst p] at h
    rw [polarBilin_prod_apply, polarBilin_prod_apply] at hp
    simp only [map_zero, LinearMap.zero_apply, add_zero] at hp
    rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply] at hp; exact hp
  let g₁'Lin : V₁ →ₗ[ZMod 2] V₁ :=
    { toFun := fun v ↦ (coeL g₂ (0, v)).2
      map_add' := fun u v ↦ by
        rw [show ((0 : Fin 2 → ZMod 2), u + v) = (0, u) + (0, v) by simp, map_add]; rfl
      map_smul' := fun r v ↦ by
        rw [show ((0 : Fin 2 → ZMod 2), r • v) = r • (0, v) by simp, map_smul]; rfl }
  have hg₁'_Q : ∀ v : V₁, Q₁ (g₁'Lin v) = Q₁ v := fun v ↦ by
    have h := orth_quad_eq g₂ (0, v)
    change Q₀ (coeL g₂ (0, v)).1 + Q₁ (g₁'Lin v) = Q₀ 0 + Q₁ v at h
    rwa [hg₂_snd v, map_zero, zero_add, zero_add] at h
  have hg₁'_inj : Function.Injective g₁'Lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    refine hQ₁_nd.1 v fun u ↦ ?_
    have hp : Q₁.polarBilin (g₁'Lin v) (g₁'Lin u) = Q₁.polarBilin v u := by
      simp only [polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hg₁'_Q]
    rw [← hp, LinearMap.mem_ker.mp hv, map_zero, LinearMap.zero_apply]
  let g₁' : orthogonalGroup Q₁ :=
    ⟨LinearEquiv.ofBijective g₁'Lin ⟨hg₁'_inj, LinearMap.injective_iff_surjective.mp hg₁'_inj⟩,
     mem_orthogonalGroup_iff.mpr fun v ↦ hg₁'_Q v⟩
  have hlift_mem : ∀ k : orthogonalGroup Q₁, orthogonalGroupProd Q₀ Q₁ (1, k) ∈ H := by
    intro k
    have hk : k ∈ Subgroup.closure (orthTransvectionSetF2 Q₁) := hgen₁ ▸ Subgroup.mem_top k
    induction hk using Subgroup.closure_induction with
    | mem d hd =>
      obtain ⟨v, hv, rfl⟩ := hd; have hQv : Q (0, v) = 1 := by simp [Q, hv]
      have heq_t : orthogonalGroupProd Q₀ Q₁ (1, orthTransvectionF2 Q₁ v hv) =
          orthTransvectionF2 Q (0, v) hQv := by
        refine Subtype.ext (LinearEquiv.ext fun ⟨p, w⟩ ↦ ?_)
        rw [orthTransvectionF2_apply, orthogonalGroupProd_apply]; ext i
        · change p i = p i + Q.polarBilin (0, v) (p, w) * 0; simp
        · change (orthTransvectionF2 Q₁ v hv : V₁ ≃ₗ[ZMod 2] V₁) w =
            w + Q.polarBilin (0, v) (p, w) • v
          rw [orthTransvectionF2_apply, polarBilin_prod_apply]; simp
      rw [heq_t]; exact Subgroup.subset_closure ⟨(0, v), hQv, rfl⟩
    | one => change orthogonalGroupProd Q₀ Q₁ 1 ∈ H; rw [map_one]; exact one_mem H
    | mul a b _ _ iha ihb =>
      rw [show ((1 : orthogonalGroup Q₀), a * b) = (1, a) * (1, b) by simp, map_mul]
      exact mul_mem iha ihb
    | inv a _ iha =>
      rw [show ((1 : orthogonalGroup Q₀), a⁻¹) = (1, a)⁻¹ by simp, map_inv]; exact inv_mem iha
  have hg₂_eq : g₂ = orthogonalGroupProd Q₀ Q₁ (1, g₁') := by
    refine Subtype.ext (LinearEquiv.ext fun ⟨p, v⟩ ↦ ?_)
    have h1 : coeL g₂ (p, v) = (p, 0) + coeL g₂ (0, v) := by
      rw [show (p, v) = (p, 0) + (0, v) by simp, map_add, hg₂_fst p]
    change coeL g₂ (p, v) = coeL (orthogonalGroupProd Q₀ Q₁ (1, g₁')) (p, v)
    rw [h1, orthogonalGroupProd_apply]; ext i
    · change (p + (coeL g₂ (0, v)).1) i = p i; rw [hg₂_snd v, add_zero]
    · change (0 : V₁) + (coeL g₂ (0, v)).2 = (coeL g₂ (0, v)).2; exact zero_add _
  have hg_eq : g = h₁⁻¹ * (h₂⁻¹ * g₂) := by simp [g₂, g₁, ← mul_assoc]
  rw [hg_eq]; exact mul_mem (inv_mem hh₁) (mul_mem (inv_mem hh₂) (hg₂_eq ▸ hlift_mem g₁'))

/-- Linear equivalence splitting off the first two coordinates of `Fin (2 * k + 2) → ZMod 2`. -/
def splitHeadTwoEquiv (k : ℕ) :
    (Fin (2 * k + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) × (Fin (2 * k) → ZMod 2) where
  toFun x := (![x ⟨0, by omega⟩, x ⟨1, by omega⟩], fun j ↦ x ⟨j.1 + 2, by omega⟩)
  invFun p i := if hi : i.1 < 2 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 2, by omega⟩
  map_add' _ _ := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  map_smul' _ _ := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  left_inv x := funext fun i ↦ by
    dsimp; split_ifs with hi
    · interval_cases h : i.1 <;> exact congrArg x (Fin.ext h.symm)
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) (funext fun j ↦ by dsimp; simp)

/-- Isometry equivalence splitting `stdMinusZMod2 k` into `stdMinusZMod2 0 ⊕ stdPlusZMod2 k`. -/
def isometryEquivStdMinusProd (k : ℕ) :
    (QuadraticForm.stdMinusZMod2 k).IsometryEquiv
      ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 k)) where
  toLinearEquiv := splitHeadTwoEquiv k
  map_app' x := by
    change QuadraticForm.stdMinusZMod2 0 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩] +
      QuadraticForm.stdPlusZMod2 k (fun j ↦ x ⟨j.1 + 2, by omega⟩) = QuadraticForm.stdMinusZMod2 k x
    simp [QuadraticForm.stdMinusZMod2_apply, QuadraticForm.stdPlusZMod2_apply]

/-- Isometry equivalence splitting `stdPlusZMod2 (k + 1)` into `stdPlusZMod2 1 ⊕ stdPlusZMod2 k`. -/
def isometryEquivStdPlusSucc (k : ℕ) :
    (QuadraticForm.stdPlusZMod2 (k + 1)).IsometryEquiv
      ((QuadraticForm.stdPlusZMod2 1).prod (QuadraticForm.stdPlusZMod2 k)) where
  toLinearEquiv := splitHeadTwoEquiv k
  map_app' x := by
    change QuadraticForm.stdPlusZMod2 1 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩] +
      QuadraticForm.stdPlusZMod2 k (fun j ↦ x ⟨j.1 + 2, by omega⟩) =
      QuadraticForm.stdPlusZMod2 (k + 1) x
    rw [QuadraticForm.stdPlusZMod2_apply, QuadraticForm.stdPlusZMod2_apply,
      QuadraticForm.stdPlusZMod2_apply, Fin.sum_univ_one, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact congrArg₂ (· * ·) (congrArg x (Fin.ext (by dsimp; omega)))
      (congrArg x (Fin.ext (by dsimp; omega)))

lemma closure_orthTransvectionSetF2_stdMinusZMod2_one :
    Subgroup.closure (orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 1)) = ⊤ := by
  let V4 := Fin 4 → ZMod 2; let Q := QuadraticForm.stdMinusZMod2 1
  let coeL (k : orthogonalGroup Q) : V4 ≃ₗ[ZMod 2] V4 := k
  let H := Subgroup.closure (orthTransvectionSetF2 Q)
  let r (v : V4) (hv : Q v = 1) : orthogonalGroup Q := orthTransvectionF2 Q v hv
  have hr_mem (v : V4) (hv : Q v = 1) : r v hv ∈ H := Subgroup.subset_closure ⟨v, hv, rfl⟩
  have hr_apply (v w : V4) (hv : Q v = 1) : coeL (r v hv) w = w + Q.polarBilin v w • v :=
    orthTransvectionF2_apply Q v hv w
  have coe_mul_apply (a b : orthogonalGroup Q) (x : V4) : coeL (a * b) x = coeL a (coeL b x) := rfl
  have hQ1 : ∀ v : V4, Q v = 1 →
      v = ![1, 0, 0, 0] ∨ v = ![0, 1, 0, 0] ∨ v = ![1, 1, 0, 0] ∨
      v = ![1, 0, 1, 0] ∨ v = ![0, 1, 1, 0] ∨ v = ![1, 1, 1, 0] ∨
      v = ![1, 0, 0, 1] ∨ v = ![0, 1, 0, 1] ∨ v = ![1, 1, 0, 1] ∨ v = ![0, 0, 1, 1] := by
    intro v hv
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = ![a, b, c, d] := ⟨_, _, _, _, eq_vec4_zmod2 v⟩
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl
    all_goals first | exact absurd hv (by decide) | simp
  rw [eq_top_iff]; intro g _
  have htrans1 : ∀ u : V4, Q u = 1 → ∃ h ∈ H, coeL h u = ![1, 0, 0, 0] := by
    intro u hu; rcases hQ1 u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, one_mem H, rfl⟩
    · refine ⟨r ![1, 1, 0, 0] (by decide), hr_mem _ _, ?_⟩; rw [hr_apply]; decide
    · refine ⟨r ![0, 1, 0, 0] (by decide), hr_mem _ _, ?_⟩; rw [hr_apply]; decide
    · refine ⟨r ![1, 1, 0, 0] (by decide) * r ![1, 1, 1, 0] (by decide),
        mul_mem (hr_mem _ _) (hr_mem _ _), ?_⟩; rw [coe_mul_apply, hr_apply, hr_apply]; decide
    · refine ⟨r ![1, 1, 1, 0] (by decide), hr_mem _ _, ?_⟩; rw [hr_apply]; decide
    · refine ⟨r ![0, 1, 1, 0] (by decide), hr_mem _ _, ?_⟩; rw [hr_apply]; decide
    · refine ⟨r ![1, 1, 0, 0] (by decide) * r ![1, 1, 0, 1] (by decide),
        mul_mem (hr_mem _ _) (hr_mem _ _), ?_⟩; rw [coe_mul_apply, hr_apply, hr_apply]; decide
    · refine ⟨r ![1, 1, 0, 1] (by decide), hr_mem _ _, ?_⟩; rw [hr_apply]; decide
    · refine ⟨r ![0, 1, 0, 1] (by decide), hr_mem _ _, ?_⟩; rw [hr_apply]; decide
    · refine ⟨r ![1, 1, 1, 0] (by decide) * r ![0, 1, 0, 1] (by decide),
        mul_mem (hr_mem _ _) (hr_mem _ _), ?_⟩; rw [coe_mul_apply, hr_apply, hr_apply]; decide
  obtain ⟨h₁, hh₁, hh₁_eq⟩ := htrans1 _ ((orth_quad_eq g ![1, 0, 0, 0]).trans (by decide))
  let g₁ := h₁ * g
  have hg₁_0 : coeL g₁ ![1, 0, 0, 0] = ![1, 0, 0, 0] := (coe_mul_apply h₁ g _).trans hh₁_eq
  let v₁ := coeL g₁ ![0, 1, 0, 0]
  have hBv₁ : Q.polarBilin ![1, 0, 0, 0] v₁ = 1 := by
    have h := orth_polar_eq g₁ ![1, 0, 0, 0] ![0, 1, 0, 0]
    rw [hg₁_0] at h; exact h.trans (by decide)
  have hstep2 : ∃ h₂ ∈ H, coeL (h₂ * g₁) ![1, 0, 0, 0] = ![1, 0, 0, 0] ∧
      coeL (h₂ * g₁) ![0, 1, 0, 0] = ![0, 1, 0, 0] := by
    rcases hQ1 v₁ ((orth_quad_eq g₁ ![0, 1, 0, 0]).trans (by decide)) with
      h | h | h | h | h | h | h | h | h | h
    · rw [h] at hBv₁; exact absurd hBv₁ (by decide)
    · exact ⟨1, one_mem H, by simpa using hg₁_0, by simpa using h⟩
    · refine ⟨r ![1, 0, 0, 0] (by decide), hr_mem _ _, ?_, ?_⟩
      · rw [coe_mul_apply, hg₁_0, hr_apply]; decide
      · change coeL (r _ _) v₁ = _; rw [h, hr_apply]; decide
    · rw [h] at hBv₁; exact absurd hBv₁ (by decide)
    · refine ⟨r ![1, 0, 0, 0] (by decide) * r ![1, 0, 1, 0] (by decide),
        mul_mem (hr_mem _ _) (hr_mem _ _), ?_, ?_⟩
      · rw [coe_mul_apply, coe_mul_apply, hg₁_0, hr_apply, hr_apply]; decide
      · change coeL _ (coeL _ v₁) = _; rw [h, hr_apply, hr_apply]; decide
    · refine ⟨r ![1, 0, 1, 0] (by decide), hr_mem _ _, ?_, ?_⟩
      · rw [coe_mul_apply, hg₁_0, hr_apply]; decide
      · change coeL (r _ _) v₁ = _; rw [h, hr_apply]; decide
    · rw [h] at hBv₁; exact absurd hBv₁ (by decide)
    · refine ⟨r ![1, 0, 0, 0] (by decide) * r ![1, 0, 0, 1] (by decide),
        mul_mem (hr_mem _ _) (hr_mem _ _), ?_, ?_⟩
      · rw [coe_mul_apply, coe_mul_apply, hg₁_0, hr_apply, hr_apply]; decide
      · change coeL _ (coeL _ v₁) = _; rw [h, hr_apply, hr_apply]; decide
    · refine ⟨r ![1, 0, 0, 1] (by decide), hr_mem _ _, ?_, ?_⟩
      · rw [coe_mul_apply, hg₁_0, hr_apply]; decide
      · change coeL (r _ _) v₁ = _; rw [h, hr_apply]; decide
    · rw [h] at hBv₁; exact absurd hBv₁ (by decide)
  obtain ⟨h₂, hh₂, hg₂_0, hg₂_1⟩ := hstep2; let g₂ := h₂ * g₁
  have hfix3 : ∃ h₃ ∈ H, coeL (h₃ * g₂) ![1, 0, 0, 0] = ![1, 0, 0, 0] ∧
      coeL (h₃ * g₂) ![0, 1, 0, 0] = ![0, 1, 0, 0] ∧
      coeL (h₃ * g₂) ![0, 0, 1, 0] = ![0, 0, 1, 0] := by
    have h1 := orth_quad_eq g₂ ![0, 0, 1, 0]
    have hB02 : Q.polarBilin ![1, 0, 0, 0] (coeL g₂ ![0, 0, 1, 0]) = 0 := by
      have h := orth_polar_eq g₂ ![1, 0, 0, 0] ![0, 0, 1, 0]
      rw [hg₂_0] at h; exact h.trans (by decide)
    have hB12 : Q.polarBilin ![0, 1, 0, 0] (coeL g₂ ![0, 0, 1, 0]) = 0 := by
      have h := orth_polar_eq g₂ ![0, 1, 0, 0] ![0, 0, 1, 0]
      rw [hg₂_1] at h; exact h.trans (by decide)
    have hw₂0 : coeL g₂ ![0, 0, 1, 0] ≠ 0 := fun h ↦ by
      have h0 := congrFun ((coeL g₂).injective (h.trans (map_zero _).symm)) 2; exact one_ne_zero h0
    obtain ⟨a, b, c, d, habcd⟩ : ∃ a b c d, coeL g₂ ![0, 0, 1, 0] = ![a, b, c, d] :=
      ⟨_, _, _, _, eq_vec4_zmod2 _⟩
    rw [habcd] at h1 hB02 hB12 hw₂0
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl
    all_goals first
      | exact absurd (by decide : (![0, 0, 0, 0] : V4) = 0) hw₂0 | exact absurd h1 (by decide)
      | exact absurd hB02 (by decide) | exact absurd hB12 (by decide)
      | exact ⟨1, one_mem H, by simpa using hg₂_0, by simpa using hg₂_1, by simpa using habcd⟩
      | (refine ⟨r ![0, 0, 1, 1] (by decide), hr_mem _ _, ?_, ?_, ?_⟩
         · rw [coe_mul_apply, hg₂_0, hr_apply]; decide
         · rw [coe_mul_apply, hg₂_1, hr_apply]; decide
         · rw [coe_mul_apply, habcd, hr_apply]; decide)
  obtain ⟨h₃, hh₃, hg₃_0, hg₃_1, hg₃_2⟩ := hfix3; let g₃ := h₃ * g₂
  have hg₃_one : g₃ = 1 := by
    have hQ3 := orth_quad_eq g₃ ![0, 0, 0, 1]
    have hB03 : Q.polarBilin ![1, 0, 0, 0] (coeL g₃ ![0, 0, 0, 1]) = 0 := by
      have h := orth_polar_eq g₃ ![1, 0, 0, 0] ![0, 0, 0, 1]
      rw [hg₃_0] at h; exact h.trans (by decide)
    have hB13 : Q.polarBilin ![0, 1, 0, 0] (coeL g₃ ![0, 0, 0, 1]) = 0 := by
      have h := orth_polar_eq g₃ ![0, 1, 0, 0] ![0, 0, 0, 1]
      rw [hg₃_1] at h; exact h.trans (by decide)
    have hB23 : Q.polarBilin ![0, 0, 1, 0] (coeL g₃ ![0, 0, 0, 1]) = 1 := by
      have h := orth_polar_eq g₃ ![0, 0, 1, 0] ![0, 0, 0, 1]
      rw [hg₃_2] at h; exact h.trans (by decide)
    have hw₃ : coeL g₃ ![0, 0, 0, 1] = ![0, 0, 0, 1] := by
      obtain ⟨a, b, c, d, habcd⟩ : ∃ a b c d, coeL g₃ ![0, 0, 0, 1] = ![a, b, c, d] :=
        ⟨_, _, _, _, eq_vec4_zmod2 _⟩
      rw [habcd] at hQ3 hB03 hB13 hB23 ⊢
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl
      all_goals first
        | exact absurd hQ3 (by decide) | exact absurd hB03 (by decide)
        | exact absurd hB13 (by decide) | exact absurd hB23 (by decide) | rfl
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    have hx : x = x 0 • (![1, 0, 0, 0] : V4) + x 1 • ![0, 1, 0, 0] +
        x 2 • ![0, 0, 1, 0] + x 3 • ![0, 0, 0, 1] := by ext i; fin_cases i <;> simp
    rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hg₃_0, hg₃_1, hg₃_2, hw₃]; ext i; fin_cases i <;> simp
  have hg_eq : g = h₁⁻¹ * (h₂⁻¹ * (h₃⁻¹ * g₃)) := by simp [g₃, g₂, g₁, ← mul_assoc]
  rw [hg_eq, hg₃_one]; simp only [mul_one]
  exact mul_mem (inv_mem hh₁) (mul_mem (inv_mem hh₂) (inv_mem hh₃))

/-- For every `k : ℕ`, `O_{2k+2}^-(2)` (`stdMinusZMod2 k`) is generated by orthogonal
transvections along anisotropic vectors. -/
theorem closure_orthTransvectionSetF2_stdMinusZMod2 (k : ℕ) :
    Subgroup.closure (orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 k)) = ⊤ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact closure_orthTransvectionSetF2_stdMinusZMod2_zero
    · exact closure_orthTransvectionSetF2_stdMinusZMod2_one
    · obtain ⟨e⟩ : (QuadraticForm.stdMinusZMod2 (k + 2)).Equivalent
          ((QuadraticForm.stdPlusZMod2 1).prod (QuadraticForm.stdMinusZMod2 (k + 1))) :=
        (QuadraticMap.Equivalent.trans ⟨isometryEquivStdMinusProd (k + 2)⟩
          ((QuadraticMap.Equivalent.refl _).prod ⟨isometryEquivStdPlusSucc (k + 1)⟩)).trans
          (QuadraticMap.Equivalent.trans ⟨IsometryEquiv.prodLeftComm _ _ _⟩
            ((QuadraticMap.Equivalent.refl _).prod ⟨(isometryEquivStdMinusProd (k + 1)).symm⟩))
      exact closure_orthTransvectionSetF2_of_isometryEquiv e.symm
        (closure_orthTransvectionSetF2_prod_plane_eq_top (Or.inr rfl)
          (QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate (k + 1))
          (ih (k + 1) (by omega)) (by simp))

/-- For every `3 ≤ k`, `O_{2k}^+(2)` (`stdPlusZMod2 k`) is generated by orthogonal
transvections along anisotropic vectors. -/
theorem closure_orthTransvectionSetF2_stdPlusZMod2 {k : ℕ} (hk : 3 ≤ k) :
    Subgroup.closure (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 k)) = ⊤ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hgt
    · obtain ⟨e⟩ : ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdMinusZMod2 1)).Equivalent
          (QuadraticForm.stdPlusZMod2 3) :=
        ((((QuadraticMap.Equivalent.refl _).prod ⟨isometryEquivStdMinusProd 1⟩).trans
          ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩).trans
          (QuadraticForm.equivalent_stdMinusZero_prod_self.prod
            (QuadraticMap.Equivalent.refl _))).trans <|
          (((QuadraticMap.Equivalent.prod ⟨isometryEquivStdPlusSucc 1⟩
              (QuadraticMap.Equivalent.refl _)).trans
            ⟨IsometryEquiv.prodAssoc _ _ _⟩).trans
            ((QuadraticMap.Equivalent.refl _).prod ⟨(isometryEquivStdPlusSucc 1).symm⟩)).trans
            ⟨(isometryEquivStdPlusSucc 2).symm⟩
      exact closure_orthTransvectionSetF2_of_isometryEquiv e
        (closure_orthTransvectionSetF2_prod_plane_eq_top (Or.inl rfl)
          (QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate 1)
          closure_orthTransvectionSetF2_stdMinusZMod2_one (by simp))
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact closure_orthTransvectionSetF2_of_isometryEquiv (isometryEquivStdPlusSucc m).symm
        (closure_orthTransvectionSetF2_prod_plane_eq_top (Or.inr rfl)
          (QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate m)
          (ih m (by omega) (by omega)) (by simp; omega))

private theorem isThreeTranspositionGroup_orthF2_of_closure {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    (hcl : Subgroup.closure (orthTransvectionSetF2 Q) = ⊤) :
    PaperLib.Group.IsThreeTranspositionGroup (orthogonalGroup Q) (orthTransvectionSetF2 Q) :=
  ⟨le_rfl, fun _ ⟨v, hv, h⟩ ↦ h ▸ orderOf_orthTransvectionF2 hQ v hv,
    fun g _ hd ↦ conj_mem_orthTransvectionSetF2 Q g hd, hcl,
    fun _ ⟨v, hv, h₁⟩ _ ⟨u, hu, h₂⟩ ↦
      h₁ ▸ h₂ ▸ orderOf_orthTransvectionF2_mul_pos_and_le_three Q v u hv hu⟩

/-- `(O_2^+(2), orthTransvectionSetF2 (stdPlusZMod2 1))` is a `3`-transposition group. -/
theorem isThreeTranspositionGroup_orthPlusF2_two :
    PaperLib.Group.IsThreeTranspositionGroup (orthogonalGroup (QuadraticForm.stdPlusZMod2 1))
      (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 1)) :=
  isThreeTranspositionGroup_orthF2_of_closure
    (QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate 1)
    closure_orthTransvectionSetF2_stdPlusZMod2_one

/-- `(O_{2k}^+(2), orthTransvectionSetF2 (stdPlusZMod2 k))` is a `3`-transposition group for
every `3 ≤ k` (`n = 2k ≥ 6`). -/
theorem isThreeTranspositionGroup_orthPlusF2 {k : ℕ} (hk : 3 ≤ k) :
    PaperLib.Group.IsThreeTranspositionGroup (orthogonalGroup (QuadraticForm.stdPlusZMod2 k))
      (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 k)) :=
  isThreeTranspositionGroup_orthF2_of_closure
    (QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate k)
    (closure_orthTransvectionSetF2_stdPlusZMod2 hk)

/-- **Dieudonné exception for $O_4^+(2)$**: the `6` orthogonal transvections of
`QuadraticForm.stdPlusZMod2 2` generate a proper index-`2` subgroup of `O_4^+(2)` (swapping the two
rulings of the Klein quadric). -/
theorem closure_orthTransvectionSetF2_stdPlusZMod2_four_ne_top :
    Subgroup.closure (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 2)) ≠ ⊤ := by
  let V4 := Fin 4 → ZMod 2; let Q := QuadraticForm.stdPlusZMod2 2
  let coeL (k : orthogonalGroup Q) : V4 ≃ₗ[ZMod 2] V4 := k
  let grid : Fin 3 × Fin 3 → V4
    | (0, 0) => ![1, 0, 0, 0] | (0, 1) => ![0, 0, 1, 0] | (0, 2) => ![1, 0, 1, 0]
    | (1, 0) => ![0, 0, 0, 1] | (1, 1) => ![0, 1, 0, 0] | (1, 2) => ![0, 1, 0, 1]
    | (2, 0) => ![1, 0, 0, 1] | (2, 1) => ![0, 1, 1, 0] | (2, 2) => ![1, 1, 1, 1]
  let idxL (x : V4) : Fin 3 :=
    if x 1 == 0 && x 3 == 0 then 0 else if x 0 == 0 && x 2 == 0 then 1 else 2
  let idxM (x : V4) : Fin 3 :=
    if x 1 == 0 && x 2 == 0 then 0 else if x 0 == 0 && x 3 == 0 then 1 else 2
  let even3 (p : Fin 3 → Fin 3) : Bool :=
    (p 0 == 0 && p 1 == 1 && p 2 == 2) ||
    (p 0 == 1 && p 1 == 2 && p 2 == 0) ||
    (p 0 == 2 && p 1 == 0 && p 2 == 1)
  let P (g : orthogonalGroup Q) : Prop :=
    ∃ (swaps : Bool) (p₁ p₂ : Fin 3 → Fin 3),
      even3 p₁ = even3 p₂ ∧
      ∀ (i j : Fin 3), coeL g (grid (i, j)) =
        grid (if swaps then (p₂ j, p₁ i) else (p₁ i, p₂ j))
  have hinv_preserve : ∀ g ∈ Subgroup.closure (orthTransvectionSetF2 Q), P g := by
    intro g hg; induction hg using Subgroup.closure_induction with
    | mem d hd =>
      obtain ⟨v, hv, rfl⟩ := hd; dsimp only [Q] at hv
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = ![a, b, c, d] := ⟨_, _, _, _, eq_vec4_zmod2 v⟩
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl
      all_goals first | exact absurd hv (by decide) |
        (refine ⟨true,
          fun i ↦ idxM (coeL (orthTransvectionF2 Q _ hv) (grid (i, 0))),
          fun j ↦ idxL (coeL (orthTransvectionF2 Q _ hv) (grid (0, j))),
          ?_, fun i j ↦ ?_⟩
         · simp only [coeL, orthTransvectionF2_apply, Q]; decide
         · fin_cases i <;> fin_cases j <;> simp only [coeL, orthTransvectionF2_apply, Q] <;>
             ext r <;> fin_cases r <;> decide)
    | one =>
      exact ⟨false, id, id, rfl, fun i j ↦ by simp [coeL, grid]⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨sa, pa1, pa2, heva, hga⟩ := iha
      obtain ⟨sb, pb1, pb2, hevb, hgb⟩ := ihb
      have hinj_of : ∀ {c : orthogonalGroup Q} {s : Bool} {u₁ u₂ : Fin 3 → Fin 3},
          (∀ i j, coeL c (grid (i, j)) = grid (if s then (u₂ j, u₁ i) else (u₁ i, u₂ j))) →
          Function.Injective u₁ ∧ Function.Injective u₂ := by
        intro c s u₁ u₂ hc; constructor
        · intro i₁ i₂ hi; have h1 := hc i₁ 0; have h2 := hc i₂ 0
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, hi] at h1 h2
          · have h0 := c.1.injective (h1.trans h2.symm)
            fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd h0 (by decide)
          · have h0 := c.1.injective (h1.trans h2.symm)
            fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd h0 (by decide)
        · intro j₁ j₂ hj; have h1 := hc 0 j₁; have h2 := hc 0 j₂
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, hj] at h1 h2
          · have h0 := c.1.injective (h1.trans h2.symm)
            fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h0 (by decide)
          · have h0 := c.1.injective (h1.trans h2.symm)
            fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h0 (by decide)
      obtain ⟨hpa1, hpa2⟩ := hinj_of hga
      obtain ⟨hpb1, hpb2⟩ := hinj_of hgb
      let even3t : Fin 3 × Fin 3 × Fin 3 → Bool
        | (x, y, z) => (x == 0 && y == 1 && z == 2) ||
            (x == 1 && y == 2 && z == 0) || (x == 2 && y == 0 && z == 1)
      have hp_aux : ∀ f g : Fin 3 × Fin 3 × Fin 3,
          f.1 ≠ f.2.1 → f.1 ≠ f.2.2 → f.2.1 ≠ f.2.2 →
          g.1 ≠ g.2.1 → g.1 ≠ g.2.2 → g.2.1 ≠ g.2.2 →
          even3t (
            (![f.1, f.2.1, f.2.2] : Fin 3 → Fin 3) ((![g.1, g.2.1, g.2.2] : Fin 3 → Fin 3) 0),
            (![f.1, f.2.1, f.2.2] : Fin 3 → Fin 3) ((![g.1, g.2.1, g.2.2] : Fin 3 → Fin 3) 1),
            (![f.1, f.2.1, f.2.2] : Fin 3 → Fin 3) ((![g.1, g.2.1, g.2.2] : Fin 3 → Fin 3) 2)) =
          (even3t f == even3t g) := by decide
      have heven_comp : ∀ {f₁ f₂ g₁ g₂ : Fin 3 → Fin 3},
          Function.Injective f₁ → Function.Injective f₂ →
          Function.Injective g₁ → Function.Injective g₂ →
          even3 f₁ = even3 f₂ → even3 g₁ = even3 g₂ →
          even3 (f₁ ∘ g₁) = even3 (f₂ ∘ g₂) := by
        intro f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ hf hg
        have h1 := hp_aux (f₁ 0, f₁ 1, f₁ 2) (g₁ 0, g₁ 1, g₁ 2)
          (hf₁.ne (by decide)) (hf₁.ne (by decide)) (hf₁.ne (by decide))
          (hg₁.ne (by decide)) (hg₁.ne (by decide)) (hg₁.ne (by decide))
        have h2 := hp_aux (f₂ 0, f₂ 1, f₂ 2) (g₂ 0, g₂ 1, g₂ 2)
          (hf₂.ne (by decide)) (hf₂.ne (by decide)) (hf₂.ne (by decide))
          (hg₂.ne (by decide)) (hg₂.ne (by decide)) (hg₂.ne (by decide))
        have hf1_eq : f₁ = ![f₁ 0, f₁ 1, f₁ 2] := by ext i; fin_cases i <;> rfl
        have hf2_eq : f₂ = ![f₂ 0, f₂ 1, f₂ 2] := by ext i; fin_cases i <;> rfl
        have hg1_eq : g₁ = ![g₁ 0, g₁ 1, g₁ 2] := by ext i; fin_cases i <;> rfl
        have hg2_eq : g₂ = ![g₂ 0, g₂ 1, g₂ 2] := by ext i; fin_cases i <;> rfl
        rw [← hf1_eq, ← hg1_eq] at h1; rw [← hf2_eq, ← hg2_eq] at h2
        change even3t (f₁ (g₁ 0), f₁ (g₁ 1), f₁ (g₁ 2)) = even3t (f₂ (g₂ 0), f₂ (g₂ 1), f₂ (g₂ 2))
        rw [h1, h2, show even3t (f₁ 0, f₁ 1, f₁ 2) = even3 f₁ from rfl,
          show even3t (f₂ 0, f₂ 1, f₂ 2) = even3 f₂ from rfl,
          show even3t (g₁ 0, g₁ 1, g₁ 2) = even3 g₁ from rfl,
          show even3t (g₂ 0, g₂ 1, g₂ 2) = even3 g₂ from rfl, hf, hg]
      cases sa <;> cases sb
      · refine ⟨false, pa1 ∘ pb1, pa2 ∘ pb2, heven_comp hpa1 hpa2 hpb1 hpb2 heva hevb,
          fun i j ↦ ?_⟩
        change coeL a (coeL b (grid (i, j))) = _; simp [hga, hgb]
      · refine ⟨true, pa2 ∘ pb1, pa1 ∘ pb2,
          heven_comp hpa2 hpa1 hpb1 hpb2 heva.symm hevb, fun i j ↦ ?_⟩
        change coeL a (coeL b (grid (i, j))) = _; simp [hga, hgb]
      · refine ⟨true, pa1 ∘ pb1, pa2 ∘ pb2, heven_comp hpa1 hpa2 hpb1 hpb2 heva hevb,
          fun i j ↦ ?_⟩
        change coeL a (coeL b (grid (i, j))) = _; simp [hga, hgb]
      · refine ⟨false, pa2 ∘ pb1, pa1 ∘ pb2,
          heven_comp hpa2 hpa1 hpb1 hpb2 heva.symm hevb, fun i j ↦ ?_⟩
        change coeL a (coeL b (grid (i, j))) = _; simp [hga, hgb]
    | inv a _ iha =>
      obtain ⟨sa, pa1, pa2, heva, hga⟩ := iha
      have hinj1 : Function.Injective pa1 := by
        intro i₁ i₂ hi; have h1 := hga i₁ 0; have h2 := hga i₂ 0
        cases sa <;> simp only [Bool.false_eq_true, ↓reduceIte, hi] at h1 h2
        · have h0 := a.1.injective (h1.trans h2.symm)
          fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd h0 (by decide)
        · have h0 := a.1.injective (h1.trans h2.symm)
          fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd h0 (by decide)
      have hinj2 : Function.Injective pa2 := by
        intro j₁ j₂ hj; have h1 := hga 0 j₁; have h2 := hga 0 j₂
        cases sa <;> simp only [Bool.false_eq_true, ↓reduceIte, hj] at h1 h2
        · have h0 := a.1.injective (h1.trans h2.symm)
          fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h0 (by decide)
        · have h0 := a.1.injective (h1.trans h2.symm)
          fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h0 (by decide)
      let even3t : Fin 3 × Fin 3 × Fin 3 → Bool
        | (x, y, z) => (x == 0 && y == 1 && z == 2) ||
            (x == 1 && y == 2 && z == 0) || (x == 2 && y == 0 && z == 1)
      have hsurj_aux : ∀ x : Fin 3 × Fin 3 × Fin 3,
          x.1 ≠ x.2.1 → x.1 ≠ x.2.2 → x.2.1 ≠ x.2.2 →
          ∃ y : Fin 3 × Fin 3 × Fin 3,
            (∀ i : Fin 3, (![y.1, y.2.1, y.2.2] : Fin 3 → Fin 3) (![x.1, x.2.1, x.2.2] i) = i) ∧
            (∀ j : Fin 3, (![x.1, x.2.1, x.2.2] : Fin 3 → Fin 3) (![y.1, y.2.1, y.2.2] j) = j) := by
        decide
      have hev_inv_aux : ∀ x y : Fin 3 × Fin 3 × Fin 3,
          (∀ i : Fin 3, (![y.1, y.2.1, y.2.2] : Fin 3 → Fin 3) (![x.1, x.2.1, x.2.2] i) = i) →
          even3t y = even3t x := by decide
      have hsurj (f : Fin 3 → Fin 3) (hf : Function.Injective f) : ∃ g : Fin 3 → Fin 3,
          (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ even3 g = even3 f := by
        obtain ⟨y, hyl, hyr⟩ := hsurj_aux (f 0, f 1, f 2)
          (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
        have hf_eq : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
        refine ⟨![y.1, y.2.1, y.2.2], ?_, ?_, ?_⟩
        · intro i; rw [hf_eq]; exact hyl i
        · intro j; rw [hf_eq]; exact hyr j
        · exact hev_inv_aux (f 0, f 1, f 2) y hyl
      obtain ⟨qa1, _, hqa1_r, hev_qa1⟩ := hsurj pa1 hinj1
      obtain ⟨qa2, _, hqa2_r, hev_qa2⟩ := hsurj pa2 hinj2
      have hinv_a (x : V4) : (a : V4 ≃ₗ[ZMod 2] V4) (coeL a⁻¹ x) = x := a.1.apply_symm_apply x
      cases sa
      · refine ⟨false, qa1, qa2, ?_, fun i j ↦ ?_⟩
        · rw [hev_qa1, hev_qa2, heva]
        · apply a.1.injective; rw [hinv_a, hga]; simp [hqa1_r, hqa2_r]
      · refine ⟨true, qa2, qa1, ?_, fun i j ↦ ?_⟩
        · rw [hev_qa2, hev_qa1, heva.symm]
        · apply a.1.injective; rw [hinv_a, hga]; simp [hqa1_r, hqa2_r]
  let σLin : V4 ≃ₗ[ZMod 2] V4 :=
    { toFun := fun x ↦ ![x 2, x 3, x 0, x 1]
      invFun := fun x ↦ ![x 2, x 3, x 0, x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  let σ : orthogonalGroup Q := ⟨σLin, mem_orthogonalGroup_iff.mpr fun x ↦ by
    change Q ![x 2, x 3, x 0, x 1] = Q x
    simp only [Q, QuadraticForm.stdPlusZMod2_apply, Fin.sum_univ_two]; dsimp; ring⟩
  intro htop
  obtain ⟨sw, p₁, p₂, hev, hgrid⟩ := hinv_preserve σ (htop ▸ Subgroup.mem_top σ)
  have hgrid_inj : ∀ a b c d : Fin 3, grid (a, b) = grid (c, d) → a = c ∧ b = d := by decide
  have h00 := hgrid 0 0; have h01 := hgrid 0 1; have h10 := hgrid 1 0
  have h20 := hgrid 2 0; have h02 := hgrid 0 2
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h20 h02
  · obtain ⟨hp1_0, hp2_0⟩ := hgrid_inj _ _ 0 1 (h00.symm.trans (by decide))
    obtain ⟨hp1_1, _⟩ := hgrid_inj _ _ 1 1 (h10.symm.trans (by decide))
    obtain ⟨hp1_2, _⟩ := hgrid_inj _ _ 2 1 (h20.symm.trans (by decide))
    obtain ⟨_, hp2_1⟩ := hgrid_inj _ _ 0 0 (h01.symm.trans (by decide))
    obtain ⟨_, hp2_2⟩ := hgrid_inj _ _ 0 2 (h02.symm.trans (by decide))
    simp only [even3, hp1_0, hp1_1, hp1_2, hp2_0, hp2_1, hp2_2] at hev; exact absurd hev (by decide)
  · obtain ⟨hp2_0, _⟩ := hgrid_inj _ _ 0 1 (h00.symm.trans (by decide))
    obtain ⟨hp2_0', _⟩ := hgrid_inj _ _ 1 1 (h10.symm.trans (by decide))
    rw [hp2_0] at hp2_0'; exact absurd hp2_0' (by decide)

/-- For every `k : ℕ` (including `k = 0` for $O_2^-(2)$ and all `1 ≤ k`),
`(O_{2k+2}^-(2), orthTransvectionSetF2 (stdMinusZMod2 k))` is a `3`-transposition group. -/
theorem isThreeTranspositionGroup_orthMinusF2 (k : ℕ) :
    PaperLib.Group.IsThreeTranspositionGroup (orthogonalGroup (QuadraticForm.stdMinusZMod2 k))
      (orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 k)) :=
  isThreeTranspositionGroup_orthF2_of_closure
    (QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate k)
    (closure_orthTransvectionSetF2_stdMinusZMod2 k)

end ReflectionGenerationF2

end Papers.arxiv_2203_10801
