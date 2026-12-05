module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_08180.Defs
public import Papers.arxiv_2211_08180.ModelsAndSystems
public import Papers.arxiv_2211_08180.Systems
public import Papers.arxiv_2211_08180.VectorIsometries

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.LinearSet.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Divisible Linear Rank Metric Codes: Negative Answers and Open Problems

This module formalizes Section 5 (Negative answers to Question 1.1) and Section 6 (Conclusions and
open problems) of Olga Polverino, Paolo Santonastaso, John Sheekey, and Ferdinando Zullo,
*"Divisible Linear Rank Metric Codes"*, `arXiv:2211.08180` (IEEE Transactions on Information
Theory, 2023), under standard Lean axioms:

1. **Proposition 5.1 (`\label{prop:no2dim}`, `eq:weight2dim`, `main.tex:723-737`)**:
   - `prodSubmodule`: the `F`-subspace `S₁ × S₂ ⊆ Fin 2 → E` associated with a field tower
     `F ≤ M ≤ E`, an `F`-subspace `S₁ ≤ M`, and an `M`-subspace `S₂ ≤ E`, together with its
     API (`prodSubmodule_def`, `mem_prodSubmodule_iff`, `finrank_prodSubmodule`).
   - `no2dim_line_weight_mem`: every `E`-line `E ∙ w` meets `prodSubmodule F M E S₁ S₂` in an
     `F`-dimension belonging to `{0, e, g * e}` when `dim_F S₁ = e` and `dim_F S₂ = g * e`.
2. **Erratum counterexample for the un-repaired Corollary 5.2 (`errata_cor52_counterexample`)**:
   - The printed hypothesis in `main.tex:742` omits `t ∣ g * e`. For `(t, g, e, ℓ) = (3, 1, 2, 1)`
     over `F = ZMod 2` (`E = GaloisField 2 3`, length `4`), all printed conditions hold yet **no**
     `2`-dimensional non-degenerate `2`-divisible vector rank metric code exists in
     `Fin 4 → GaloisField 2 3` (`9 * (2 ^ 2 - 1) = 27 ≠ 2 ^ 4 - 1 = 15`).
3. **Repaired Corollary 5.2 (`exists_nondegenerate_divisible_vectorCode_not_arising`)** and
   non-vacuity witness (`cor52_witness_3_3_2_3`):
   - Adding `htdvd : t ∣ g * e`, constructs `E / F` of degree `t * ℓ` and a non-degenerate
     `e`-divisible `[e + g * e, 2, e]_{E/F}` vector rank metric code `C` whose nonzero weights lie
     in `{e + g * e, g * e, e}` and which cannot arise from any rank metric code (vector or matrix
     up to equivalence) over any extension `K / F` of degree `e`.
4. **Section 6 Open Problems (`main.tex:756-770`)**:
   - **Open Question 6.1**: asks whether there are further parameter regimes where
     `QuestionOneOne` has a positive answer.
   - **Open Question 6.2 (`OpenQuestionSixTwo`, `main.tex:762-764`)**: formalizes the question of
     whether there exist `e`-divisible linear rank metric codes in `Fin n → E` with `e ∣ [E : F]`
     that do not arise (even up to equivalence) from a degree-`e` extension `K / F`.
   - **Open Question 6.3**: asks how the linearity (maximum field of linearity) of a `q`-system
     relates to the ambient matrix space in which the corresponding code can be embedded.

## Main declarations

* `Papers.arxiv_2211_08180.prodSubmodule`, `Papers.arxiv_2211_08180.finrank_prodSubmodule`,
  `Papers.arxiv_2211_08180.no2dim_line_weight_mem`
* `Papers.arxiv_2211_08180.errata_cor52_counterexample`
* `Papers.arxiv_2211_08180.exists_nondegenerate_divisible_vectorCode_not_arising`,
  `Papers.arxiv_2211_08180.cor52_witness_3_3_2_3`,
  `Papers.arxiv_2211_08180.cor52_not_questionOneOne_3_3_2_3`
* `Papers.arxiv_2211_08180.OpenQuestionSixTwo`,
  `Papers.arxiv_2211_08180.openQuestionSixTwo_def`,
  `Papers.arxiv_2211_08180.openQuestionSixTwo_iff`

## Source correspondence

* `main.tex` (`arXiv:2211.08180`, Sections 5–6, lines 719–770):
  * Proposition 5.1 (`\label{prop:no2dim}`, `main.tex:723-737`):
    `prodSubmodule`, `finrank_prodSubmodule`, `no2dim_line_weight_mem`.
  * Corollary 5.2 (`main.tex:741-747`): `errata_cor52_counterexample`,
    `exists_nondegenerate_divisible_vectorCode_not_arising`, `cor52_witness_3_3_2_3`,
    `cor52_not_questionOneOne_3_3_2_3`.
  * Section 6 Open Problems (`main.tex:756-770`): `OpenQuestionSixTwo`, `openQuestionSixTwo_def`,
    `openQuestionSixTwo_iff`.
-/

public section

namespace Papers.arxiv_2211_08180

/-! ### 1. Section 5 — Proposition 5.1 (`\label{prop:no2dim}`, `main.tex:723-737`) -/

section PropNo2Dim

/-- Given a field tower `F ≤ M ≤ E`, an `F`-subspace `S₁ ≤ M`, and an `M`-subspace `S₂ ≤ E`,
`prodSubmodule F M E S₁ S₂` is the `F`-subspace `{w : Fin 2 → E | w 0 ∈ S₁ ∧ w 1 ∈ S₂}`
(`main.tex:726`). -/
def prodSubmodule (F M E : Type*) [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    (S₁ : Submodule F M) (S₂ : Submodule M E) : Submodule F (Fin 2 → E) where
  carrier := {w : Fin 2 → E | w 0 ∈ algebraMap M E '' (S₁ : Set M) ∧ w 1 ∈ S₂}
  add_mem' {u v} hu hv := by
    obtain ⟨m₁, hm₁, hm₁_eq⟩ := hu.1
    obtain ⟨m₂, hm₂, hm₂_eq⟩ := hv.1
    refine ⟨⟨m₁ + m₂, S₁.add_mem hm₁ hm₂, ?_⟩, S₂.add_mem hu.2 hv.2⟩
    simp only [Pi.add_apply, map_add, hm₁_eq, hm₂_eq]
  zero_mem' := ⟨⟨0, S₁.zero_mem, map_zero _⟩, S₂.zero_mem⟩
  smul_mem' c {w} hw := by
    obtain ⟨m, hm, hm_eq⟩ := hw.1
    refine ⟨⟨c • m, S₁.smul_mem c hm, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, Algebra.smul_def, map_mul, hm_eq]
      rw [IsScalarTower.algebraMap_apply F M E c]
    · simp only [Pi.smul_apply]
      rw [← algebraMap_smul M c (w 1)]
      exact S₂.smul_mem (algebraMap F M c) hw.2

theorem prodSubmodule_def (F M E : Type*) [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    (S₁ : Submodule F M) (S₂ : Submodule M E) :
    (prodSubmodule F M E S₁ S₂ : Set (Fin 2 → E)) =
      {w : Fin 2 → E | w 0 ∈ algebraMap M E '' (S₁ : Set M) ∧ w 1 ∈ S₂} := by
  rfl

@[simp, grind =]
theorem mem_prodSubmodule_iff {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {S₁ : Submodule F M} {S₂ : Submodule M E} {w : Fin 2 → E} :
    w ∈ prodSubmodule F M E S₁ S₂ ↔
      w 0 ∈ algebraMap M E '' (S₁ : Set M) ∧ w 1 ∈ S₂ := by
  rfl

private lemma finiteDimensional_mid_of_tower {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    [FiniteDimensional F E] : FiniteDimensional F M :=
  Module.Finite.of_injective (IsScalarTower.toAlgHom F M E).toLinearMap (RingHom.injective _)

/-- Dimension formula for `prodSubmodule`: when `E / F` is finite-dimensional,
`dim_F(prodSubmodule F M E S₁ S₂) = dim_F S₁ + dim_F(S₂|_F)` (`main.tex:726`). -/
theorem finrank_prodSubmodule {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    [FiniteDimensional F E] (S₁ : Submodule F M) (S₂ : Submodule M E) :
    Module.finrank F ↥(prodSubmodule F M E S₁ S₂) =
      Module.finrank F S₁ + Module.finrank F ↥(S₂.restrictScalars F) := by
  have _ : FiniteDimensional F M := finiteDimensional_mid_of_tower (F := F) (M := M) (E := E)
  let φ : (↥S₁ × ↥(S₂.restrictScalars F)) →ₗ[F] ↥(prodSubmodule F M E S₁ S₂) :=
    { toFun := fun p ↦ ⟨![algebraMap M E p.1.1, p.2.1],
        mem_prodSubmodule_iff.mpr ⟨⟨p.1.1, p.1.2, rfl⟩, p.2.2⟩⟩
      map_add' := fun p q ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      map_smul' := fun c p ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i
        · simp [Algebra.smul_def, IsScalarTower.algebraMap_apply F M E c]
        · simp) }
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hv : ![algebraMap M E p.1.1, p.2.1] = ![algebraMap M E q.1.1, q.2.1] :=
      congrArg Subtype.val hpq
    have h1 : p.1 = q.1 :=
      Subtype.ext ((algebraMap M E).injective (by simpa using congrFun hv 0))
    have h2 : p.2 = q.2 := Subtype.ext (by simpa using congrFun hv 1)
    exact Prod.ext h1 h2
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    rw [mem_prodSubmodule_iff] at hw
    obtain ⟨m, hm, hm0⟩ := hw.1
    refine ⟨(⟨m, hm⟩, ⟨w 1, hw.2⟩), Subtype.ext (funext fun i ↦ ?_)⟩
    fin_cases i
    · exact hm0
    · rfl
  rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq]
  exact Module.finrank_prod

private lemma finrank_prodSubmodule_inf_snd_line {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    (S₁ : Submodule F M) (S₂ : Submodule M E) :
    Module.finrank F
        ↥(prodSubmodule F M E S₁ S₂ ⊓
          (Submodule.span E ({![(0 : E), (1 : E)]} : Set (Fin 2 → E))).restrictScalars F) =
      Module.finrank F ↥(S₂.restrictScalars F) := by
  let e₂ : Fin 2 → E := ![0, 1]
  let U := prodSubmodule F M E S₁ S₂
  let L₂ := (Submodule.span E {e₂}).restrictScalars F
  have hmem : ∀ y : ↥(S₂.restrictScalars F), y.1 • e₂ ∈ U ⊓ L₂ := by
    intro y
    refine ⟨mem_prodSubmodule_iff.mpr ⟨⟨0, S₁.zero_mem, by simp [e₂]⟩, ?_⟩, ?_⟩
    · have hy1 : (y.1 • e₂) 1 = y.1 := by simp [e₂]
      rw [hy1]
      exact y.2
    · exact Submodule.smul_mem (Submodule.span E {e₂}) y.1
        (Submodule.subset_span (Set.mem_singleton e₂))
  let φ : ↥(S₂.restrictScalars F) →ₗ[F] ↥(U ⊓ L₂) :=
    { toFun := fun y ↦ ⟨y.1 • e₂, hmem y⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (add_smul y₁.1 y₂.1 e₂)
      map_smul' := fun c y ↦ Subtype.ext (funext fun i ↦ by
        simp [Algebra.smul_def, mul_assoc]) }
  have hinj : Function.Injective φ := fun y₁ y₂ h ↦ Subtype.ext (by
    have h1 := congrFun (congrArg Subtype.val h) 1
    simpa [φ, e₂] using h1)
  have hsurj : Function.Surjective φ := by
    rintro ⟨v, hvU, hvL⟩
    change v ∈ Submodule.span E {e₂} at hvL
    rw [Submodule.mem_span_singleton] at hvL
    obtain ⟨c, rfl⟩ := hvL
    have hc : c ∈ S₂ := by
      have hv1 := (mem_prodSubmodule_iff.mp hvU).2
      simpa [e₂] using hv1
    exact ⟨⟨c, hc⟩, rfl⟩
  exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq.symm

/-- **Proposition 5.1** (`\label{prop:no2dim}`, `main.tex:723-737`):
for any finite-dimensional field tower `F ≤ M ≤ E`, `S₁ : Submodule F M` of `F`-dimension `e`,
and `S₂ : Submodule M E` of `F`-dimension `g * e`, every `E`-line `E ∙ w` meets
`prodSubmodule F M E S₁ S₂` in `F`-dimension `0`, `e`, or `g * e`. -/
theorem no2dim_line_weight_mem {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E] [FiniteDimensional F E]
    {e g : ℕ} {S₁ : Submodule F M} {S₂ : Submodule M E}
    (hS₁ : Module.finrank F S₁ = e)
    (hS₂ : Module.finrank F (S₂.restrictScalars F) = g * e)
    (w : Fin 2 → E) :
    Module.finrank F
        ↥(prodSubmodule F M E S₁ S₂ ⊓ (Submodule.span E {w}).restrictScalars F) ∈
      ({0, e, g * e} : Set ℕ) := by
  have _ : FiniteDimensional F M := finiteDimensional_mid_of_tower (F := F) (M := M) (E := E)
  let U := prodSubmodule F M E S₁ S₂
  let L := (Submodule.span E {w}).restrictScalars F
  let e₂ : Fin 2 → E := ![0, 1]
  let L₂ := (Submodule.span E {e₂}).restrictScalars F
  have hdimU : Module.finrank F U = e + g * e := by
    rw [finrank_prodSubmodule, hS₁, hS₂]
  have hdimL₂ : Module.finrank F ↥(U ⊓ L₂) = g * e := by
    rw [finrank_prodSubmodule_inf_snd_line, hS₂]
  by_cases hbot : U ⊓ L = ⊥
  · rw [hbot, finrank_bot]
    simp
  · obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨huU, huL⟩ := hu_mem
    have hspan_uw : Submodule.span E {u} = Submodule.span E {w} := by
      change u ∈ Submodule.span E {w} at huL
      rw [Submodule.mem_span_singleton] at huL
      obtain ⟨a, ha⟩ := huL
      have ha0 : a ≠ 0 := fun h ↦ hu_ne (by rw [← ha, h, zero_smul])
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        exact ⟨a, ha⟩
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        exact ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
    have hL_eq : L = (Submodule.span E {u}).restrictScalars F := by
      dsimp only [L]
      rw [hspan_uw]
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu_ne (funext fun i ↦ by fin_cases i <;> assumption)
      have hue : u = u 1 • e₂ := funext fun i ↦ by fin_cases i <;> simp [e₂, hu0]
      have hspan_e2 : Submodule.span E {u} = Submodule.span E {e₂} := by
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          exact ⟨u 1, hue.symm⟩
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          refine ⟨(u 1)⁻¹, ?_⟩
          ext i
          fin_cases i <;> simp [e₂, hu0, inv_mul_cancel₀ hu1]
      have hUL : U ⊓ L = U ⊓ L₂ := by rw [hL_eq, hspan_e2]
      rw [hUL, hdimL₂]
      simp
    · obtain ⟨⟨m₀, hm₀S₁, hm₀_eq⟩, hu1S₂⟩ := mem_prodSubmodule_iff.mp huU
      have hm₀_ne : m₀ ≠ 0 := fun h ↦ hu0 (by rw [← hm₀_eq, h, map_zero])
      let ψ : S₁ →ₗ[F] ↥(U ⊓ L) :=
        { toFun := fun l ↦ ⟨(algebraMap M E (l.1 / m₀)) • u, by
            refine ⟨mem_prodSubmodule_iff.mpr ⟨⟨l.1, l.2, ?_⟩, ?_⟩, ?_⟩
            · simp only [Pi.smul_apply, smul_eq_mul, ← hm₀_eq, ← map_mul,
                div_mul_cancel₀ _ hm₀_ne]
            · simp only [Pi.smul_apply, smul_eq_mul]
              rw [← Algebra.smul_def]
              exact S₂.smul_mem (l.1 / m₀) hu1S₂
            · rw [hL_eq]
              change (algebraMap M E (l.1 / m₀)) • u ∈ Submodule.span E {u}
              rw [Submodule.mem_span_singleton]
              exact ⟨algebraMap M E (l.1 / m₀), rfl⟩⟩
          map_add' := fun l₁ l₂ ↦ Subtype.ext (by
            simp only [Submodule.coe_add, add_div, map_add, add_smul])
          map_smul' := fun c l ↦ Subtype.ext (by
            have hsm : (c • l).1 = algebraMap F M c * l.1 := Algebra.smul_def c l.1
            have hdiv : (algebraMap F M c * l.1) / m₀ = algebraMap F M c * (l.1 / m₀) :=
              mul_div_assoc _ _ _
            change (algebraMap M E ((c • l).1 / m₀)) • u = c • ((algebraMap M E (l.1 / m₀)) • u)
            rw [hsm, hdiv, map_mul, ← IsScalarTower.algebraMap_apply F M E c, mul_smul,
              ← algebraMap_smul E c]) }
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro l hl
        have h0 := congrFun (congrArg Subtype.val hl) 0
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ← hm₀_eq,
          ← map_mul, div_mul_cancel₀ _ hm₀_ne, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
        exact Subtype.ext ((algebraMap M E).injective (h0.trans (map_zero _).symm))
      have hge_e : e ≤ Module.finrank F ↥(U ⊓ L) := by
        rw [← hS₁]
        exact LinearMap.finrank_le_finrank_of_injective hψ_inj
      have hdisj : (U ⊓ L) ⊓ (U ⊓ L₂) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro z ⟨⟨_, hzL⟩, ⟨_, hzL₂⟩⟩
        rw [hL_eq] at hzL
        change z ∈ Submodule.span E {u} at hzL
        change z ∈ Submodule.span E {e₂} at hzL₂
        rw [Submodule.mem_span_singleton] at hzL hzL₂
        obtain ⟨a, rfl⟩ := hzL
        obtain ⟨b, hb⟩ := hzL₂
        have hb0 := congrFun hb 0
        simp only [Pi.smul_apply, smul_eq_mul, e₂, Matrix.cons_val_zero, mul_zero] at hb0
        have ha0 : a = 0 := (mul_eq_zero.mp hb0.symm).resolve_right hu0
        rw [ha0, zero_smul]
      have hsup_le : (U ⊓ L) ⊔ (U ⊓ L₂) ≤ U := sup_le inf_le_left inf_le_left
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ L) (U ⊓ L₂)
      have hle_U : Module.finrank F ↥((U ⊓ L) ⊔ (U ⊓ L₂)) ≤ Module.finrank F U :=
        Submodule.finrank_mono hsup_le
      rw [hdisj, finrank_bot, add_zero, hdimL₂] at hgrass
      have hle_e : Module.finrank F ↥(U ⊓ L) ≤ e := by omega
      have heq_e : Module.finrank F ↥(U ⊓ L) = e := by omega
      rw [heq_e]
      simp

end PropNo2Dim

/-! ### 2. Erratum Counterexample for Un-Repaired Corollary 5.2 -/

section ErrataCounterexample

/-- **Erratum counterexample for the un-repaired Corollary 5.2** (`main.tex:741-744`):
the printed statement requires only positive integers `t, g, e, ℓ` with `e < t`, `g * e ≤ ℓ * t`,
and `¬ e ∣ t * ℓ`, omitting the divisibility condition `t ∣ g * e`. At
`(t, g, e, ℓ) = (3, 1, 2, 1)` over `F = ZMod 2`, all printed conditions hold
(`1 ≤ 3, 1 ≤ 1, 1 ≤ 2, 1 ≤ 1, 2 < 3, 1 * 2 ≤ 1 * 3`, `¬ 2 ∣ 3 * 1`), yet **no** `2`-dimensional
non-degenerate `2`-divisible vector rank metric code exists in `Fin 4 → GaloisField 2 3`. -/
theorem errata_cor52_counterexample :
    ¬ ∃ C : TauCeti.LinearCode (GaloisField 2 3) (Fin 4),
      Module.finrank (GaloisField 2 3) C = 2 ∧
      IsNondegenerateVectorCode (ZMod 2) C ∧
      IsDivisibleVectorCode (ZMod 2) 2 C := by
  rintro ⟨C, hdimC, hndC, hdivC⟩
  let F := ZMod 2
  let E := GaloisField 2 3
  obtain ⟨G₀, hG₀, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  let G : Matrix (Fin 2) (Fin 4) E := G₀.submatrix (finCongr hdimC).symm id
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
    have hrange : Set.range G.row = Set.range G₀.row := by
      ext v
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨(finCongr hdimC).symm r, rfl⟩
      · rintro ⟨r, rfl⟩; refine ⟨finCongr hdimC r, by ext j; simp [G]⟩
    rw [hrange, ← Matrix.generatedBy_eq_span_rows]
    exact (TauCeti.LinearCode.isGeneratorMatrix_def C G₀).mp hG₀
  have hli : LinearIndependent F G.col := hndC.linearIndependent_col hG
  let U : Submodule F (Fin 2 → E) := colSpanOfMatrix F G
  have hdimU : Module.finrank F U = 4 := finrank_colSpanOfMatrix_eq F G hli
  have hdimE : Module.finrank F E = 3 := GaloisField.finrank 2 (by decide)
  have _ : Finite E := inferInstance
  have _ : Finite (Fin 2 → E) := Pi.finite
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hdimV : Module.finrank F (Fin 2 → E) = 6 := by
    rw [← Module.finrank_mul_finrank F E (Fin 2 → E), hdimE, Module.finrank_fin_fun]
  have hwt_const : ∀ P : Projectivization E (Fin 2 → E),
      Projectivization.linearSetWeight E U P = 2 := by
    intro P
    induction P using Projectivization.ind with | h y hy =>
    let x : Fin 2 → E := ![-y 1, y 0]
    have hx_ne : x ≠ 0 := fun hx0 ↦ hy (funext fun i ↦ by
      fin_cases i
      · simpa [x] using congrFun hx0 1
      · have h1 := congrFun hx0 0
        simpa [x] using neg_eq_zero.mp (by simpa [x] using h1))
    let Hx : Submodule E (Fin 2 → E) :=
      (Submodule.span E {x}).orthogonalBilin (LinearMap.dotProductBilinForm E 2)
    have hle_Hx : E ∙ y ≤ Hx := by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonalBilin]
      intro z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [LinearMap.dotProductBilinForm_apply, smul_dotProduct, smul_eq_mul]
      have hdot : dotProduct x y = 0 := by
        simp [dotProduct, Fin.sum_univ_two, x]
        ring
      rw [hdot, mul_zero]
    have hsum_orth := LinearMap.finrank_orthogonalBilin_add_finrank_eq
      (E := E) (V := Fin 2 → E) (ρ := RingHom.id E) Function.surjective_id
      (LinearMap.nondegenerate_dotProductBilinForm E 2) (Submodule.span E {x})
    change Module.finrank E Hx + Module.finrank E (Submodule.span E {x}) =
      Module.finrank E (Fin 2 → E) at hsum_orth
    rw [finrank_span_singleton hx_ne, Module.finrank_fin_fun] at hsum_orth
    have hHx_eq : E ∙ y = Hx :=
      Submodule.eq_of_le_of_finrank_eq hle_Hx (by rw [finrank_span_singleton hy]; omega)
    have hdimHx : Module.finrank F (Hx.restrictScalars F) = 3 := by
      change Module.finrank F ↥Hx = 3
      rw [← Module.finrank_mul_finrank F E ↥Hx, hdimE]
      omega
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (Hx.restrictScalars F)
    have hsup_le : Module.finrank F ↥(U ⊔ Hx.restrictScalars F) ≤ 6 := by
      rw [← hdimV]
      exact Submodule.finrank_le _
    have hinf_le : Module.finrank F ↥(U ⊓ Hx.restrictScalars F) ≤ 3 :=
      (Submodule.finrank_mono inf_le_right).trans_eq hdimHx
    rw [hdimU, hdimHx] at hgrass
    have hw_eq := randrianarisoa_weight_formula hli x
    change RankMetric.vectorRankWeight F (Matrix.vecMul x G) +
      Module.finrank F ↥(U ⊓ Hx.restrictScalars F) = 4 at hw_eq
    have hmemC : Matrix.vecMul x G ∈ C :=
      (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG).2 x
    have hdvd : 2 ∣ RankMetric.vectorRankWeight F (Matrix.vecMul x G) :=
      isDivisibleVectorCode_iff.mp hdivC _ hmemC
    have hdim_two : Module.finrank F ↥(U ⊓ Hx.restrictScalars F) = 2 := by
      rcases hdvd with ⟨k, hk⟩
      rw [hk] at hw_eq
      omega
    rw [Projectivization.linearSetWeight_mk, hHx_eq, inf_comm]
    exact hdim_two
  have hcardP : Nat.card (Projectivization E (Fin 2 → E)) = 9 := by
    rw [Projectivization.card_of_finrank E (Fin 2 → E) (Module.finrank_fin_fun E)]
    have hcardE : Nat.card E = 8 := by
      rw [GaloisField.card 2 3 (by decide)]
      decide
    rw [hcardE]
    decide
  have _ : Finite (Projectivization E (Fin 2 → E)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardP]; decide)
  let _ : Fintype (Projectivization E (Fin 2 → E)) := Fintype.ofFinite _
  let _ : Fintype (Projectivization.linearSet E U) := Fintype.ofFinite _
  have huniv : Projectivization.linearSet E U = Set.univ := by
    ext P
    simp only [Set.mem_univ, iff_true]
    rw [← Projectivization.linearSetWeight_pos_iff_mem_linearSet U P, hwt_const P]
    decide
  have htoFinset : (Projectivization.linearSet E U).toFinset = Finset.univ := by
    ext P
    simp [huniv]
  have hsum := Projectivization.sum_pow_linearSetWeight_sub_one (E := E) U
  rw [htoFinset] at hsum
  simp_rw [hwt_const] at hsum
  have hcardF : Nat.card F = 2 := Nat.card_zmod 2
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcardP,
    hcardF, hdimU] at hsum
  norm_num at hsum

end ErrataCounterexample

/-! ### 3. Section 5 — Repaired Corollary 5.2 and Non-Vacuity Witness -/

section RepairedCor52

private lemma exists_submodule_containing_one {F V : Type*} [Field F] [Field V] [Algebra F V]
    [FiniteDimensional F V] {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ Module.finrank F V) :
    ∃ S : Submodule F V, Module.finrank F S = d ∧ (1 : V) ∈ S := by
  let a : Submodule F V := F ∙ (1 : V)
  have ha_dim : Module.finrank F a = 1 := finrank_span_singleton one_ne_zero
  obtain ⟨S, hS_dim, hS_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq a a le_rfl
    (by omega : d - 1 ≤ Module.finrank F V - Module.finrank F a)
  refine ⟨S, by omega, ?_⟩
  have ha_le : a ≤ S := inf_eq_right.mp hS_inf
  exact ha_le (Submodule.mem_span_singleton_self (1 : V))

/-- **Corollary 5.2 (Repaired with `t ∣ g * e`, `main.tex:741-747`)**:
let `F` be a finite field and let `t, g, e, ℓ` be positive integers with `e < t`, `g * e ≤ ℓ * t`,
`t ∣ g * e`, and `¬ e ∣ t * ℓ`. Then there exist a finite extension `E / F` of degree `t * ℓ` and
a non-degenerate `e`-divisible `[e + g * e, 2, e]_{E/F}` vector rank metric code `C` (with every
nonzero codeword having `F`-rank weight in `{e + g * e, g * e, e}`) which cannot arise from any
rank metric vector code or equivalent matrix code over any extension `K / F` of degree `e`. -/
theorem exists_nondegenerate_divisible_vectorCode_not_arising.{u, v}
    {F : Type u} [Field F] [Finite F] {t g e ℓ : ℕ}
    (ht : 1 ≤ t) (hg : 1 ≤ g) (he : 1 ≤ e) (hℓ : 1 ≤ ℓ)
    (het : e < t) (hge : g * e ≤ ℓ * t) (htdvd : t ∣ g * e) (hndvd : ¬ e ∣ t * ℓ) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E),
      Finite E ∧
      Module.finrank F E = t * ℓ ∧
      ∃ C : TauCeti.LinearCode E (Fin (e + g * e)),
        IsVectorRankCodeParams F 2 e C ∧
        IsNondegenerateVectorCode F C ∧
        IsDivisibleVectorCode F e C ∧
        (∀ v ∈ C, v ≠ 0 →
          RankMetric.vectorRankWeight F v ∈ ({e + g * e, g * e, e} : Set ℕ)) ∧
        ∀ (K : Type v) [Field K] [Algebra F K], Module.finrank F K = e →
          (¬ ∃ (_ : Algebra K E), ArisesFromExtensionVectorCode F K C) ∧
          ∀ (bF : Module.Basis (Fin (t * ℓ)) F E)
            (C' : Submodule F (Matrix (Fin (t * ℓ)) (Fin (e + g * e)) F)),
            AreEquivMatrixCodes
              ((C.restrictScalars F).map
                (RankMetric.basisCoordMatrixLinearEquiv bF).toLinearMap) C' →
            ¬ ArisesFromExtensionMatrixCode K C' := by
  let p : ℕ := ringChar F
  have hp_prime : p.Prime := CharP.char_is_prime F p
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : CharP F p := ringChar.of_eq rfl
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have _ : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
  let r : ℕ := Module.finrank (ZMod p) F
  have hr_pos : 0 < r := Module.finrank_pos
  have hrtℓ_ne : r * t * ℓ ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hr_pos.ne' (by omega)) (by omega)
  let E₀ := GaloisField p (r * t * ℓ)
  have hE₀_fin : Module.finrank (ZMod p) E₀ = r * t * ℓ := GaloisField.finrank p hrtℓ_ne
  obtain ⟨φ₀⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E₀)
    ⟨t * ℓ, by rw [hE₀_fin]; ring⟩
  let E : Type u := ULift.{u} E₀
  let φ : F →+* E := (ULift.ringEquiv (R := E₀)).symm.toRingHom.comp φ₀.toRingHom
  let _ : Algebra F E := φ.toAlgebra
  have hfinE : Finite E := Equiv.ulift.finite_iff.mpr inferInstance
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hcardE : Nat.card E = p ^ (r * t * ℓ) := by
    rw [Nat.card_congr Equiv.ulift, GaloisField.card p (r * t * ℓ) hrtℓ_ne]
  have hcardF : Nat.card F = p ^ r := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hdegE : Module.finrank F E = t * ℓ := by
    have hE := Module.natCard_eq_pow_finrank (K := F) (V := E)
    rw [hcardE, hcardF, ← pow_mul] at hE
    have heq := Nat.pow_right_injective hp_prime.two_le hE
    exact Nat.eq_of_mul_eq_mul_left hr_pos (by linarith)
  let M : IntermediateField F E := IntermediateField.frobeniusPow F E t
  have ht_dvd_deg : t ∣ Module.finrank F E := ⟨ℓ, hdegE⟩
  have hM_fin : Module.finrank F M = t := IntermediateField.finrank_frobeniusPow_of_dvd ht_dvd_deg
  have hME_fin : Module.finrank M E = ℓ := by
    have hmul := Module.finrank_mul_finrank F M E
    rw [hM_fin, hdegE] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) hmul
  have _ : FiniteDimensional F M := finiteDimensional_mid_of_tower (F := F) (M := M) (E := E)
  have _ : FiniteDimensional M E := Module.Finite.of_finite
  obtain ⟨S₁, hS₁_dim, hS₁_one⟩ :=
    exists_submodule_containing_one (F := F) (V := M) he (by omega : e ≤ Module.finrank F M)
  let d₂ : ℕ := (g * e) / t
  have hd₂_mul : d₂ * t = g * e := Nat.div_mul_cancel htdvd
  have hd₂_pos : 1 ≤ d₂ := by
    by_contra h0
    have hz : d₂ = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hz, zero_mul] at hd₂_mul
    have hge_pos : 1 ≤ g * e := Nat.mul_pos hg he
    omega
  have hd₂_le : d₂ ≤ Module.finrank M E := by
    rw [hME_fin]
    exact Nat.le_of_mul_le_mul_right (hd₂_mul.symm ▸ hge) (by omega)
  obtain ⟨S₂, hS₂_Mdim, hS₂_one⟩ :=
    exists_submodule_containing_one (F := M) (V := E) hd₂_pos hd₂_le
  have hS₂_Fdim : Module.finrank F (S₂.restrictScalars F) = g * e := by
    let _ : IsScalarTower F M S₂ := ⟨fun a m x ↦ Subtype.ext (smul_assoc a m x.1)⟩
    change Module.finrank F ↥S₂ = g * e
    rw [← Module.finrank_mul_finrank F M ↥S₂, hM_fin, hS₂_Mdim, mul_comm, hd₂_mul]
  let U := prodSubmodule F M E S₁ S₂
  have hdimU : Module.finrank F U = e + g * e := by
    rw [finrank_prodSubmodule, hS₁_dim, hS₂_Fdim]
  have hspanU : Submodule.span E (U : Set (Fin 2 → E)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let e₀ : Fin 2 → E := ![1, 0]
    let e₁ : Fin 2 → E := ![0, 1]
    have he₀U : e₀ ∈ U :=
      mem_prodSubmodule_iff.mpr ⟨⟨1, hS₁_one, map_one _⟩, S₂.zero_mem⟩
    have he₁U : e₁ ∈ U :=
      mem_prodSubmodule_iff.mpr ⟨⟨0, S₁.zero_mem, map_zero _⟩, hS₂_one⟩
    have hv : v = v 0 • e₀ + v 1 • e₁ := funext fun i ↦ by fin_cases i <;> simp [e₀, e₁]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span he₀U))
      (Submodule.smul_mem _ _ (Submodule.subset_span he₁U))
  have _ : Module.Finite F U := FiniteDimensional.finiteDimensional_submodule U
  have hminDist : qSystemMinDist F U = e := by
    obtain ⟨H₁, hH₁_dim, hH₁_eq⟩ := exists_hyperplane_finrank_inf_eq (by omega : 1 ≤ 2) U
    have hH₁_one : Module.finrank E H₁ = 1 := by omega
    have hH₁_ne : H₁ ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hH₁_one; omega
    obtain ⟨w₁, hw₁_mem, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH₁_ne
    have hH₁_span : H₁ = Submodule.span E {w₁} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem))
        (by rw [finrank_span_singleton hw₁_ne, hH₁_one])).symm
    have hmem1 := no2dim_line_weight_mem hS₁_dim hS₂_Fdim w₁
    rw [← hH₁_span] at hmem1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1
    have hge_le : e ≤ g * e := Nat.le_mul_of_pos_left e hg
    have hle_ge : Module.finrank F ↥(U ⊓ H₁.restrictScalars F) ≤ g * e := by
      rcases hmem1 with h0 | heq | hge_eq
      · rw [h0]; omega
      · rw [heq]; exact hge_le
      · rw [hge_eq]
    have he₂_ne : (![(0 : E), (1 : E)] : Fin 2 → E) ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : E) ≠ 0) (by simpa using congrFun h0 1)
    have hH₂_dim : Module.finrank E (Submodule.span E {![(0 : E), (1 : E)]}) + 1 = 2 := by
      rw [finrank_span_singleton he₂_ne]
    have hle2 := qSystemMinDist_le_sub_finrank_inf U hH₂_dim
    rw [finrank_prodSubmodule_inf_snd_line, hS₂_Fdim, hdimU] at hle2
    omega
  have hU_sys : IsQSystem F (e + g * e) 2 e U :=
    isQSystem_iff.mpr ⟨hdimU, hspanU, hminDist⟩
  obtain ⟨C, hParams, hnd, hwt_formula⟩ :=
    exists_vectorCode_of_isQSystem (by omega : 1 ≤ 2) hU_sys
  have hwt_mem : ∀ v ∈ C, v ≠ 0 →
      RankMetric.vectorRankWeight F v ∈ ({e + g * e, g * e, e} : Set ℕ) := by
    intro v hv hv0
    obtain ⟨x, hx_wt⟩ := hwt_formula v hv
    have hx_ne : x ≠ 0 := by
      intro h0
      subst h0
      have horth : (Submodule.span E ({(0 : Fin 2 → E)} : Set (Fin 2 → E))).orthogonalBilin
          (LinearMap.dotProductBilinForm E 2) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        rw [Submodule.mem_orthogonalBilin]
        intro z hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [LinearMap.dotProductBilinForm_apply, smul_dotProduct, zero_dotProduct, smul_zero]
      rw [horth, Submodule.restrictScalars_top, inf_top_eq, hdimU, Nat.sub_self] at hx_wt
      exact hv0 ((vectorRankWeight_eq_zero_iff (F := F) v).mp hx_wt)
    let Hx := (Submodule.span E {x}).orthogonalBilin (LinearMap.dotProductBilinForm E 2)
    have hHx_dim : Module.finrank E Hx = 1 := by
      have hsum := LinearMap.finrank_orthogonalBilin_add_finrank_eq
        (E := E) (V := Fin 2 → E) (ρ := RingHom.id E) Function.surjective_id
        (LinearMap.nondegenerate_dotProductBilinForm E 2) (Submodule.span E {x})
      change Module.finrank E Hx + Module.finrank E (Submodule.span E {x}) =
        Module.finrank E (Fin 2 → E) at hsum
      rw [finrank_span_singleton hx_ne, Module.finrank_fin_fun] at hsum
      omega
    have hHx_ne : Hx ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hHx_dim; omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHx_ne
    have hHx_span : Hx = Submodule.span E {w} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
        (by rw [finrank_span_singleton hw_ne, hHx_dim])).symm
    have hmem := no2dim_line_weight_mem hS₁_dim hS₂_Fdim w
    rw [← hHx_span] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | he_eq | hge_eq
    · rw [h0, Nat.sub_zero] at hx_wt; rw [hx_wt]; simp
    · rw [he_eq, Nat.add_sub_cancel_left] at hx_wt; rw [hx_wt]; simp
    · rw [hge_eq, Nat.add_sub_cancel] at hx_wt; rw [hx_wt]; simp
  have hdiv : IsDivisibleVectorCode F e C := by
    rw [isDivisibleVectorCode_iff]
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hmem := hwt_mem v hv hv0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2 | h3
      · rw [h1]; exact dvd_add dvd_rfl (dvd_mul_left e g)
      · rw [h2]; exact dvd_mul_left e g
      · rw [h3]
  refine ⟨E, inferInstance, inferInstance, hfinE, hdegE, C, hParams, hnd, hdiv, hwt_mem, ?_⟩
  intro K _ _ hK
  refine ⟨?_, ?_⟩
  · rintro ⟨_, har⟩
    have hdvd := (arisesFromExtensionVectorCode_dvd_and_divisible har).1
    rw [hK, hdegE] at hdvd
    exact hndvd hdvd
  · intro bF C' heq har
    have hdvd := (arisesFromExtensionMatrixCode_dvd_and_divisible har).1
    rw [hK] at hdvd
    exact hndvd hdvd

/-- Explicit non-vacuity witness for `exists_nondegenerate_divisible_vectorCode_not_arising` over
`F = ZMod 2` at `(t, g, e, ℓ) = (3, 3, 2, 3)`. -/
theorem cor52_witness_3_3_2_3.{v} :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E),
      Finite E ∧
      Module.finrank (ZMod 2) E = 3 * 3 ∧
      ∃ C : TauCeti.LinearCode E (Fin (2 + 3 * 2)),
        IsVectorRankCodeParams (ZMod 2) 2 2 C ∧
        IsNondegenerateVectorCode (ZMod 2) C ∧
        IsDivisibleVectorCode (ZMod 2) 2 C ∧
        (∀ v ∈ C, v ≠ 0 →
          RankMetric.vectorRankWeight (ZMod 2) v ∈ ({2 + 3 * 2, 3 * 2, 2} : Set ℕ)) ∧
        ∀ (K : Type v) [Field K] [Algebra (ZMod 2) K], Module.finrank (ZMod 2) K = 2 →
          (¬ ∃ (_ : Algebra K E), ArisesFromExtensionVectorCode (ZMod 2) K C) ∧
          ∀ (bF : Module.Basis (Fin (3 * 3)) (ZMod 2) E)
            (C' : Submodule (ZMod 2) (Matrix (Fin (3 * 3)) (Fin (2 + 3 * 2)) (ZMod 2))),
            AreEquivMatrixCodes
              ((C.restrictScalars (ZMod 2)).map
                (RankMetric.basisCoordMatrixLinearEquiv bF).toLinearMap) C' →
            ¬ ArisesFromExtensionMatrixCode K C' :=
  exists_nondegenerate_divisible_vectorCode_not_arising
    (F := ZMod 2) (t := 3) (g := 3) (e := 2) (ℓ := 3)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Explicit negative answer to `QuestionOneOne` (`\label{question}`, `main.tex:173-179`) derived
from `cor52_witness_3_3_2_3` (`F = ZMod 2`, `[E : F] = 9`, `[K : F] = 2`, `n = 8`, `e = 2`). -/
theorem cor52_not_questionOneOne_3_3_2_3 :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E),
      ¬ QuestionOneOne (ZMod 2) E (GaloisField 2 2) (3 * 3) (2 + 3 * 2) 2 := by
  obtain ⟨E, _, _, hfinE, hdegE, C, _, _, hdiv, _, hnot⟩ := cor52_witness_3_3_2_3.{0}
  have _ : FiniteDimensional (ZMod 2) E := Module.Finite.of_finite
  have hKdeg : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
    have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by norm_num)
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)
    rw [hcard, Nat.card_zmod] at hpow
    exact (Nat.pow_right_injective (by norm_num) hpow).symm
  let bF : Module.Basis (Fin (3 * 3)) (ZMod 2) E :=
    (Module.finBasis (ZMod 2) E).reindex (finCongr hdegE)
  let Cmat : Submodule (ZMod 2) (Matrix (Fin (3 * 3)) (Fin (2 + 3 * 2)) (ZMod 2)) :=
    (C.restrictScalars (ZMod 2)).map (RankMetric.basisCoordMatrixLinearEquiv bF).toLinearMap
  have hlin : IsFqMLinearMatrixCode E Cmat :=
    isFqMLinearMatrixCode_map_basisCoordMatrix bF C
  have hmatDiv : IsDivisibleMatrixCode 2 Cmat := by
    rw [isDivisibleMatrixCode_iff]
    rintro M ⟨v, hvC, rfl⟩
    change 2 ∣ (RankMetric.basisCoordMatrixLinearEquiv bF v).rank
    rw [RankMetric.basisCoordMatrixLinearEquiv_apply, RankMetric.rank_basisCoordMatrix]
    exact isDivisibleVectorCode_iff.mp hdiv v hvC
  refine ⟨E, inferInstance, inferInstance, fun hQ ↦ ?_⟩
  obtain ⟨C', hequiv, har⟩ :=
    (questionOneOne_iff.mp hQ) inferInstance (by decide) (by decide) (by decide)
      hdegE hKdeg Cmat hlin hmatDiv
  exact (hnot (GaloisField 2 2) hKdeg).2 bF C' hequiv har

end RepairedCor52

/-! ### 4. Section 6 — Conclusions and Open Problems (`main.tex:756-770`) -/

section OpenProblems

/-- **Open Question 6.2** (`main.tex:365, 762-764`): asks whether, for positive integers
`n, e ≥ 1` with `e ∣ [E : F]` and `e ∣ n`, there exists an `e`-divisible `E`-linear vector rank
metric code `C : TauCeti.LinearCode E (Fin n)` which does not arise (even up to code equivalence)
from a rank metric code over any degree-`e` extension `K / F`.

*Note on the remaining open questions of Section 6 (`main.tex:756-770`):*
* **Open Question 6.1** (`main.tex:756-758`) asks for additional parameter regimes `(m, n, e)`
  beyond `m ∣ n` (Section 4) in which `QuestionOneOne` admits a positive
  answer.
* **Open Question 6.3** (`main.tex:768-770`) asks how the linearity (maximum field of linearity)
  of a `q`-system relates to the ambient matrix space in which the corresponding rank metric code
  can be embedded. -/
def OpenQuestionSixTwo.{u, v, w} (F : Type u) (E : Type v) [Field F] [Field E]
    [Algebra F E] (n e : ℕ) : Prop :=
  Finite F ∧ Finite E ∧ 1 ≤ n ∧ 1 ≤ e ∧ e ∣ Module.finrank F E ∧ e ∣ n ∧
    ∃ C : TauCeti.LinearCode E (Fin n),
      IsDivisibleVectorCode F e C ∧
      ∀ C' : TauCeti.LinearCode E (Fin n), AreEquivVectorCodes F C C' →
        ∀ (K : Type w) [Field K] [Algebra F K], Module.finrank F K = e →
          ¬ ∃ (_ : Algebra K E), ArisesFromExtensionVectorCode F K C'

theorem openQuestionSixTwo_def.{u, v, w} (F : Type u) (E : Type v) [Field F] [Field E]
    [Algebra F E] (n e : ℕ) :
    OpenQuestionSixTwo.{u, v, w} F E n e =
      (Finite F ∧ Finite E ∧ 1 ≤ n ∧ 1 ≤ e ∧ e ∣ Module.finrank F E ∧ e ∣ n ∧
        ∃ C : TauCeti.LinearCode E (Fin n),
          IsDivisibleVectorCode F e C ∧
          ∀ C' : TauCeti.LinearCode E (Fin n), AreEquivVectorCodes F C C' →
            ∀ (K : Type w) [Field K] [Algebra F K], Module.finrank F K = e →
              ¬ ∃ (_ : Algebra K E), ArisesFromExtensionVectorCode F K C') := by
  rfl

@[simp, grind =]
theorem openQuestionSixTwo_iff.{u, v, w} {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] {n e : ℕ} :
    OpenQuestionSixTwo.{u, v, w} F E n e ↔
      (Finite F ∧ Finite E ∧ 1 ≤ n ∧ 1 ≤ e ∧ e ∣ Module.finrank F E ∧ e ∣ n ∧
        ∃ C : TauCeti.LinearCode E (Fin n),
          IsDivisibleVectorCode F e C ∧
          ∀ C' : TauCeti.LinearCode E (Fin n), AreEquivVectorCodes F C C' →
            ∀ (K : Type w) [Field K] [Algebra F K], Module.finrank F K = e →
              ¬ ∃ (_ : Algebra K E), ArisesFromExtensionVectorCode F K C') := by
  rfl

end OpenProblems

end Papers.arxiv_2211_08180
