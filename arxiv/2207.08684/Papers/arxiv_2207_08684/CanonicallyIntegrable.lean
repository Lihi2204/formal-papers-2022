module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v1, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.CanonicalAbsCut
public import Papers.arxiv_2207_08684.SimpleFunction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Canonically Integrable Functions: Lebesgue's Series Theorem and `PreIntegrationSpace` Structure

This module completes the formalization of Section 10 (through Theorem `thm: pre-2.18`) of Petrakis
and Zeuner, *Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure
theory*: full subsets `IsFullSubset`, the pointwise series domain `lebSeriesDom` and predicative
Lebesgue's series theorem (`thm: Leb`), finite-sum approximation (`cor: pre-2.15`), the complete
pre-integration space `canonPreIntegrationSpace` on `CanonRep L` (`thm: pre-2.18`), and a
counterexample showing that `(X, I₁, Λ₁, ∫)` also fails the unrepaired `(PIS_5)` condition
(`canon_unrepaired_pis5_false`).

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.IsFullSubset`,
  `Papers.arxiv_2207_08684.BishopMeasure.isFullSubset_def`
- `Papers.arxiv_2207_08684.BishopMeasure.pnatPairEquiv`
- `Papers.arxiv_2207_08684.BishopMeasure.lebSeriesDom`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebSeriesDomElt`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebSeriesDom_toFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebSeriesDom_toFun_eq`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebSeriesDom_summable_abs`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebSeriesDom_summable`
- `Papers.arxiv_2207_08684.BishopMeasure.lebesgue_series_exists`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebesgue_series_isFull`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebesgue_series_toFun_eq`,
  `Papers.arxiv_2207_08684.BishopMeasure.lebesgue_series_tendsto`
- `Papers.arxiv_2207_08684.BishopMeasure.canon_finSum_embed_approx_tendsto`,
  `Papers.arxiv_2207_08684.BishopMeasure.canon_finSum_approx_tendsto`
- `Papers.arxiv_2207_08684.BishopMeasure.canonPreIntegrationSpace` (plus `@[simp]` accessors
  `_family`, `_integral`,
  `_smulOp`, `_addOp`, `_absOp`, `_cutOneOp`)
- `Papers.arxiv_2207_08684.BishopMeasure.canon_not_unrepairedPIS5_of_not`,
  `Papers.arxiv_2207_08684.BishopMeasure.canon_unrepaired_pis5_false`

## Source correspondence

`main.tex` (Section 10, lines 4013–4169):
- Fullness predicate (lines 4017–4018): `IsFullSubset`.
- `\label{thm: Leb}` (lines 4022–4146): `lebSeriesDom`, `lebesgue_series_exists`,
  `lebesgue_series_isFull`, `lebesgue_series_toFun_eq`, `lebesgue_series_tendsto`.
- `\label{cor: pre-2.15}` (lines 4151–4153): `canon_finSum_embed_approx_tendsto`,
  `canon_finSum_approx_tendsto`.
- `\label{thm: pre-2.18}` (lines 4167–4169): `canonPreIntegrationSpace`.

## Formalization notes

- **Formalization Note 3 (repaired `(PIS_5)`)**: Theorem `thm: pre-2.18` holds under the repaired
  `PreIntegrationSpace.pis5` requiring `(family.partialFun (κ n)).IsNonneg`. Under the literal
  unrepaired `PreIntegrationSpace.UnrepairedPIS5` (omitting non-negativity of `κ`), we prove
  `canon_not_unrepairedPIS5_of_not` showing that `canonPreIntegrationSpace L` fails
  `UnrepairedPIS5` whenever `L` does, yielding `canon_unrepaired_pis5_false` over
  `simplePreIntegrationSpace fin2CountingPreMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v v'

/-! ### 1. Pairing, Double-Sum Helpers, Full Subsets, and `lebSeriesDom` -/

section SeriesDomAndHelpers

/-- Equivalence `ℕ+ × ℕ+ ≃ ℕ+` induced by Cantor pairing `Nat.pairEquiv`. -/
def pnatPairEquiv : ℕ+ × ℕ+ ≃ ℕ+ :=
  (Equiv.prodCongr natEquivPNat.symm natEquivPNat.symm).trans (Nat.pairEquiv.trans natEquivPNat)

private lemma summable_two_neg_pnat : Summable fun n : ℕ+ ↦ (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [← natEquivPNat.summable_iff]
  have hfun : (fun x : ℕ ↦ (2 : ℝ) ^ (-((natEquivPNat x : ℕ+) : ℤ))) =
      fun x : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x := by
    funext x; rw [pnat_coe_natEquivPNat]; push_cast
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_neg_one, one_div, inv_pow]
    ring
  change Summable fun x : ℕ ↦ (2 : ℝ) ^ (-((natEquivPNat x : ℕ+) : ℤ))
  rw [hfun]; exact summable_geometric_two.mul_left (1 / 2)

private lemma tsum_two_neg_pnat_le_one : ∑' n : ℕ+, (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
  rw [← natEquivPNat.tsum_eq]
  have hfun : (fun x : ℕ ↦ (2 : ℝ) ^ (-((natEquivPNat x : ℕ+) : ℤ))) =
      fun x : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x := by
    funext x; rw [pnat_coe_natEquivPNat]; push_cast
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_neg_one, one_div, inv_pow]
    ring
  change ∑' x : ℕ, (2 : ℝ) ^ (-((natEquivPNat x : ℕ+) : ℤ)) ≤ 1
  rw [hfun, tsum_mul_left, tsum_geometric_two]; norm_num

private lemma summable_two_neg_add_pnat (p : ℕ+) :
    ∑' n : ℕ+, (2 : ℝ) ^ (-((n + p : ℕ+) : ℤ)) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
  have hfun : (fun n : ℕ+ ↦ (2 : ℝ) ^ (-((n + p : ℕ+) : ℤ))) =
      fun n : ℕ+ ↦ (2 : ℝ) ^ (-(p : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
    funext n; rw [PNat.add_coe]; push_cast
    rw [neg_add, zpow_add₀ (by norm_num)]; ring
  rw [hfun, tsum_mul_left]
  exact mul_le_of_le_one_right (zpow_nonneg (by norm_num) _) tsum_two_neg_pnat_le_one

private lemma abs_tsum_le_tsum_abs {ι : Type*} {f : ι → ℝ} (hf : Summable fun i ↦ |f i|) :
    |∑' i : ι, f i| ≤ ∑' i : ι, |f i| := by
  have hf0 : Summable f := hf.of_abs
  have hneg : -∑' i : ι, |f i| ≤ ∑' i : ι, f i := by
    rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun i ↦ neg_abs_le (f i)) hf.neg hf0
  exact abs_le.mpr ⟨hneg, Summable.tsum_le_tsum (fun i ↦ le_abs_self (f i)) hf0 hf⟩

private lemma abs_min_sub_min_le (x y c : ℝ) : |min x c - min y c| ≤ |x - y| := by
  have h1 : ∀ a b : ℝ, min a c - min b c ≤ |a - b| := fun a b ↦ by
    have h : min a c ≤ min (b + |a - b|) (c + |a - b|) :=
      le_min (le_trans (min_le_left _ _) (by linarith [le_abs_self (a - b)]))
        (le_trans (min_le_right _ _) (by linarith [abs_nonneg (a - b)]))
    rw [min_add_add_right] at h; linarith
  have h2 := h1 y x; rw [abs_sub_comm] at h2; exact abs_le.mpr ⟨by linarith, h1 x y⟩

private lemma abs_abs_sub_abs_le (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| :=
  abs_abs_sub_abs_le_abs_sub x y

private lemma pnat_tendsto_coe_atTop :
    Filter.Tendsto (fun K : ℕ+ ↦ (K : ℕ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨Nat.succPNat b, fun K (hK : (Nat.succPNat b : ℕ) ≤ (K : ℕ)) ↦ by
      rw [Nat.succPNat_coe] at hK; omega⟩

private lemma summable_sum_iff {α₁ α₂ : Type*} {f : α₁ ⊕ α₂ → ℝ} :
    Summable f ↔ Summable (fun a ↦ f (Sum.inl a)) ∧ Summable (fun b ↦ f (Sum.inr b)) :=
  ⟨fun h ↦ ⟨h.comp_injective Sum.inl_injective, h.comp_injective Sum.inr_injective⟩,
   fun h ↦ ⟨_, h.1.hasSum.sum h.2.hasSum⟩⟩

private lemma tsum_sum_split {α₁ α₂ : Type*} {f : α₁ ⊕ α₂ → ℝ}
    (hl : Summable fun a ↦ f (Sum.inl a)) (hr : Summable fun b ↦ f (Sum.inr b)) :
    ∑' z : α₁ ⊕ α₂, f z = (∑' a : α₁, f (Sum.inl a)) + ∑' b : α₂, f (Sum.inr b) := by
  rw [← (hl.hasSum.sum hr.hasSum).tsum_eq]

private lemma sum_pair_tsum_left {f : ℕ+ → ℝ} (e : ℕ+ ⊕ (ℕ+ × ℕ+) ≃ ℕ+) (hf : Summable f) :
    ∑' n : ℕ+, f n = (∑' k : ℕ+, f (e (Sum.inl k))) +
      ∑' m : ℕ+, ∑' k : ℕ+, f (e (Sum.inr (m, k))) := by
  rw [← e.tsum_eq f]
  have he : Summable fun z : ℕ+ ⊕ (ℕ+ × ℕ+) ↦ f (e z) := e.summable_iff.mpr hf
  obtain ⟨hl, hr⟩ := summable_sum_iff.mp he
  rw [tsum_sum_split hl hr, hr.tsum_prod]

private lemma sum_pair_tsum_right {f : ℕ+ → ℝ} (e : (ℕ+ × ℕ+) ⊕ ℕ+ ≃ ℕ+) (hf : Summable f) :
    ∑' n : ℕ+, f n = (∑' n : ℕ+, ∑' k : ℕ+, f (e (Sum.inl (n, k)))) +
      ∑' m : ℕ+, f (e (Sum.inr m)) := by
  rw [← e.tsum_eq f]
  have he : Summable fun z : (ℕ+ × ℕ+) ⊕ ℕ+ ↦ f (e z) := e.summable_iff.mpr hf
  obtain ⟨hl, hr⟩ := summable_sum_iff.mp he
  rw [tsum_sum_split hl hr, hl.tsum_prod]

private lemma pnat_rec_aux {P : ℕ+ → Prop} (h1 : P 1) (hs : ∀ k : ℕ+, P k → P (k + 1)) (K : ℕ+) :
    P K := by
  have h : ∀ n : ℕ, P (natEquivPNat n) := fun n ↦ by
    induction n with
    | zero => rw [natEquivPNat_zero]; exact h1
    | succ n ih =>
      have hn : natEquivPNat (n + 1) = natEquivPNat n + 1 :=
        PNat.coe_inj.mp (by rw [PNat.add_coe, PNat.one_coe, pnat_coe_natEquivPNat,
          pnat_coe_natEquivPNat])
      rw [hn]; exact hs (natEquivPNat n) ih
  have hKe : natEquivPNat ((K : ℕ) - 1) = K :=
    PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat]; exact Nat.sub_add_cancel K.pos)
  rw [← hKe]; exact h ((K : ℕ) - 1)

variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Predicative notion of a full subset `A ⊆ X`: `A` contains `canonDom L α` for some
`α : CanonRep L` (`\exists \alpha \in I_1, \nu_0(\alpha) \subseteq A`). -/
def IsFullSubset (L : PreIntegrationSpace.{uᵢ, u, v} X I) (A : BishopSubset.{u, v'} X) : Prop :=
  ∃ α : CanonRep L, SubsetLE (canonDom L α) A

/-- Definitional unfolding of `IsFullSubset`. -/
lemma isFullSubset_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (A : BishopSubset.{u, v'} X) :
    IsFullSubset L A ↔ ∃ α : CanonRep L, SubsetLE (canonDom L α) A := Iff.rfl

/-- The pointwise series domain `A = { x ∈ ⋂_n ν₀(Γ_n) | ∑_n |g_{Γ_n}(x)| ∈ ℝ }` in
Lebesgue's series theorem (`thm: Leb`). -/
noncomputable def lebSeriesDom (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L) :
    BishopSubset.{u, v} X where
  Carrier := { Φ : (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).Carrier //
    Summable fun n : ℕ+ ↦ |(canonPartialFun L (Γ n)).toFun (Φ.1 n)| }
  setoid := Setoid.comap
    (fun Φ : { Φ : (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).Carrier //
      Summable fun n : ℕ+ ↦ |(canonPartialFun L (Γ n)).toFun (Φ.1 n)| } ↦
      (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).toFun Φ.1)
    inferInstance
  toFun Φ := (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).toFun Φ.1
  map_equiv h := h
  inj_of_equiv h := h

/-- Component domain element extraction for `(lebSeriesDom L Γ).Carrier`. -/
def lebSeriesDomElt (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L)
    (Φ : (lebSeriesDom L Γ).Carrier) (n : ℕ+) : (canonDom L (Γ n)).Carrier :=
  Φ.1.1 n

/-- Evaluation of `(lebSeriesDom L Γ).toFun` at index `1`. -/
@[simp, grind =] lemma lebSeriesDom_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (Φ : (lebSeriesDom L Γ).Carrier) :
    (lebSeriesDom L Γ).toFun Φ = (canonDom L (Γ 1)).toFun (lebSeriesDomElt L Γ Φ 1) := rfl

/-- Image equivalence between `(lebSeriesDom L Γ).toFun Φ` and the `n`-th component. -/
lemma lebSeriesDom_toFun_eq (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L)
    (Φ : (lebSeriesDom L Γ).Carrier) (n : ℕ+) :
    (lebSeriesDom L Γ).toFun Φ ≈ (canonDom L (Γ n)).toFun (lebSeriesDomElt L Γ Φ n) :=
  Φ.1.2 1 n

/-- Absolute pointwise summability for every element of `(lebSeriesDom L Γ).Carrier`. -/
lemma lebSeriesDom_summable_abs (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L)
    (Φ : (lebSeriesDom L Γ).Carrier) :
    Summable fun n : ℕ+ ↦ |(canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ Φ n)| :=
  Φ.2

/-- Pointwise summability for every element of `(lebSeriesDom L Γ).Carrier`. -/
lemma lebSeriesDom_summable (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L)
    (Φ : (lebSeriesDom L Γ).Carrier) :
    Summable fun n : ℕ+ ↦ (canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ Φ n) :=
  Φ.2.of_abs

end SeriesDomAndHelpers

/-! ### 2. Lebesgue's Series Theorem (`thm: Leb`) and Corollary (`cor: pre-2.15`) -/

section LebesgueSeriesTheorem
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

private lemma canonPsi_double_summable (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (hsum : Summable fun n : ℕ+ ↦ canonIntegral L (canonAbs L (Γ n))) :
    Summable fun p : ℕ+ × ℕ+ ↦ L.integral (L.absOp (canonPsi L (Γ p.1) p.1 p.2)) := by
  refine (summable_prod_of_nonneg (fun p ↦
      integral_nonneg_of_isNonneg L (L.isNonneg_absOp _))).mpr
    ⟨fun n ↦ (canonPsi L (Γ n) n).summable_abs, ?_⟩
  exact Summable.of_nonneg_of_le
    (fun n ↦ tsum_nonneg fun k ↦ integral_nonneg_of_isNonneg L (L.isNonneg_absOp _))
    (fun n ↦ canonPsi_sum_abs_le L (Γ n) n) (summable_two_neg_pnat.add hsum)

/-- First part of Lebesgue's series theorem (`thm: Leb`): if `∑_n ∫ |Γ_n| < ∞`, then there exists
`α : CanonRep L` with `canonDom L α ⊆ lebSeriesDom L Γ` (so `lebSeriesDom L Γ` is full) and
`g_α(x) = ∑_n g_{Γ_n}(x)` on `canonDom L α`. -/
theorem lebesgue_series_exists (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (hsum : Summable fun n : ℕ+ ↦ canonIntegral L (canonAbs L (Γ n))) :
    ∃ (α : CanonRep L) (e : SubsetEmbedding (canonDom L α) (lebSeriesDom L Γ)),
      ∀ Φ : (canonDom L α).Carrier,
        (canonPartialFun L α).toFun Φ =
          ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ (e Φ) n) := by
  let β : ℕ+ → CanonRep L := fun n ↦ canonPsi L (Γ n) n
  let seqα : ℕ+ → I := fun m ↦ β (pnatPairEquiv.symm m).1 (pnatPairEquiv.symm m).2
  let α : CanonRep L :=
    ⟨seqα, pnatPairEquiv.summable_iff.mp ((canonPsi_double_summable L Γ hsum).congr fun p ↦ by
      dsimp only [Function.comp_def, seqα, β]; rw [pnatPairEquiv.symm_apply_apply p])⟩
  have hα_pair : ∀ n k : ℕ+, α (pnatPairEquiv (n, k)) = β n k := fun n k ↦ by
    have hcon : ∀ p : ℕ+ × ℕ+, p = (n, k) → β p.1 p.2 = β n k := by rintro p rfl; rfl
    exact hcon _ (pnatPairEquiv.symm_apply_apply (n, k))
  have hΦ_mk : ∀ Φ : (canonDom L α).Carrier,
      ∃ (Φβ : ∀ n : ℕ+, (canonDom L (β n)).Carrier)
        (ΦΓ : ∀ n : ℕ+, (canonDom L (Γ n)).Carrier),
        (∀ n : ℕ+, (canonDom L (β n)).toFun (Φβ n) ≈ (canonDom L α).toFun Φ) ∧
        (∀ n : ℕ+, (canonDom L (Γ n)).toFun (ΦΓ n) ≈ (canonDom L α).toFun Φ) ∧
        (∀ n : ℕ+, (canonPartialFun L (Γ n)).toFun (ΦΓ n) =
          (canonPartialFun L (β n)).toFun (Φβ n)) ∧
        (Summable fun n : ℕ+ ↦ |(canonPartialFun L (Γ n)).toFun (ΦΓ n)|) ∧
        (canonPartialFun L α).toFun Φ =
          ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (ΦΓ n) := by
    intro Φ
    have hprod_abs : Summable fun p : ℕ+ × ℕ+ ↦
        |L.family.apply (β p.1 p.2)
          (domCast L (hα_pair p.1 p.2) (canonDomElt L Φ (pnatPairEquiv p)))| := by
      refine (pnatPairEquiv.summable_iff.mpr (canonDom_summable_abs L α Φ)).congr fun p ↦ ?_
      dsimp only [Function.comp_def]; rw [domCast_apply]
    have hprod : Summable fun p : ℕ+ × ℕ+ ↦
        L.family.apply (β p.1 p.2)
          (domCast L (hα_pair p.1 p.2) (canonDomElt L Φ (pnatPairEquiv p))) :=
      hprod_abs.of_abs
    have hrow : ∀ n : ℕ+, ∃ Ψ : (canonDom L (β n)).Carrier,
        (canonDom L (β n)).toFun Ψ ≈ (canonDom L α).toFun Φ ∧
        ∀ k : ℕ+, canonDomElt L Ψ k =
          domCast L (hα_pair n k) (canonDomElt L Φ (pnatPairEquiv (n, k))) := fun n ↦
      canonDomMk_spec L (β n)
        (fun k ↦ domCast L (hα_pair n k) (canonDomElt L Φ (pnatPairEquiv (n, k))))
        (fun k ↦ by rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L α Φ _))
        (hprod_abs.prod_factor n)
    let Φβ : ∀ n : ℕ+, (canonDom L (β n)).Carrier := fun n ↦ Classical.choose (hrow n)
    have hΦβ_dom : ∀ n, (canonDom L (β n)).toFun (Φβ n) ≈ (canonDom L α).toFun Φ :=
      fun n ↦ (Classical.choose_spec (hrow n)).1
    have hΦβ_elt : ∀ n k, canonDomElt L (Φβ n) k =
        domCast L (hα_pair n k) (canonDomElt L Φ (pnatPairEquiv (n, k))) :=
      fun n k ↦ (Classical.choose_spec (hrow n)).2 k
    have hΦΓ_ex : ∀ n : ℕ+, ∃ Ψ : (canonDom L (Γ n)).Carrier,
        (canonDom L (Γ n)).toFun Ψ ≈ (canonDom L (β n)).toFun (Φβ n) ∧
        (canonPartialFun L (Γ n)).toFun Ψ = (canonPartialFun L (β n)).toFun (Φβ n) := by
      intro n
      rcases (canonPsi_dom_equiv L (Γ n) n).1 with ⟨emb⟩
      exact ⟨emb (Φβ n), emb.comm (Φβ n),
        (canonPsi_toFun_eq L (Γ n) n (Setoid.symm (emb.comm (Φβ n)))).symm⟩
    let ΦΓ : ∀ n : ℕ+, (canonDom L (Γ n)).Carrier := fun n ↦ Classical.choose (hΦΓ_ex n)
    have hΦΓ_dom : ∀ n, (canonDom L (Γ n)).toFun (ΦΓ n) ≈ (canonDom L α).toFun Φ :=
      fun n ↦ Setoid.trans (Classical.choose_spec (hΦΓ_ex n)).1 (hΦβ_dom n)
    have hΦΓ_val : ∀ n, (canonPartialFun L (Γ n)).toFun (ΦΓ n) =
        (canonPartialFun L (β n)).toFun (Φβ n) :=
      fun n ↦ (Classical.choose_spec (hΦΓ_ex n)).2
    have hrow_sum : ∀ n : ℕ+, (canonPartialFun L (β n)).toFun (Φβ n) =
        ∑' k : ℕ+, L.family.apply (β n k)
          (domCast L (hα_pair n k) (canonDomElt L Φ (pnatPairEquiv (n, k)))) := fun n ↦ by
      rw [canonPartialFun_toFun]; exact tsum_congr fun k ↦ by rw [hΦβ_elt n k]
    have hsum_Γ : Summable fun n : ℕ+ ↦ |(canonPartialFun L (Γ n)).toFun (ΦΓ n)| := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hprod_abs.prod
      rw [hΦΓ_val n, hrow_sum n]
      exact abs_tsum_le_tsum_abs (hprod_abs.prod_factor n)
    have htot : (canonPartialFun L α).toFun Φ =
        ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (ΦΓ n) := by
      rw [canonPartialFun_toFun, ← pnatPairEquiv.tsum_eq
        (fun m ↦ L.family.apply (α m) (canonDomElt L Φ m))]
      have heq : (fun p : ℕ+ × ℕ+ ↦ L.family.apply (α (pnatPairEquiv p))
            (canonDomElt L Φ (pnatPairEquiv p))) =
          fun p : ℕ+ × ℕ+ ↦ L.family.apply (β p.1 p.2)
            (domCast L (hα_pair p.1 p.2) (canonDomElt L Φ (pnatPairEquiv p))) := by
        funext p; exact (domCast_apply L (hα_pair p.1 p.2) _).symm
      rw [heq, hprod.tsum_prod]
      exact tsum_congr fun n ↦ by rw [hΦΓ_val n, hrow_sum n]
    exact ⟨Φβ, ΦΓ, hΦβ_dom, hΦΓ_dom, hΦΓ_val, hsum_Γ, htot⟩
  let e : SubsetEmbedding (canonDom L α) (lebSeriesDom L Γ) :=
    ⟨fun Φ ↦
      ⟨⟨fun n ↦ (Classical.choose (Classical.choose_spec (hΦ_mk Φ))) n,
        fun m n ↦ Setoid.trans
          ((Classical.choose_spec (Classical.choose_spec (hΦ_mk Φ))).2.1 m)
          (Setoid.symm ((Classical.choose_spec (Classical.choose_spec (hΦ_mk Φ))).2.1 n))⟩,
       (Classical.choose_spec (Classical.choose_spec (hΦ_mk Φ))).2.2.2.1⟩,
     fun Φ ↦ (Classical.choose_spec (Classical.choose_spec (hΦ_mk Φ))).2.1 1⟩
  refine ⟨α, e, fun Φ ↦ ?_⟩
  exact (Classical.choose_spec (Classical.choose_spec (hΦ_mk Φ))).2.2.2.2

/-- `lebSeriesDom L Γ` is a full subset of `X` whenever `∑_n ∫ |Γ_n| < ∞`. -/
theorem lebesgue_series_isFull (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (hsum : Summable fun n : ℕ+ ↦ canonIntegral L (canonAbs L (Γ n))) :
    IsFullSubset L (lebSeriesDom L Γ) := by
  obtain ⟨α, e, _⟩ := lebesgue_series_exists L Γ hsum
  exact ⟨α, ⟨e⟩⟩

/-- Pointwise series agreement on arbitrary aligned points of `canonDom L α` and
`lebSeriesDom L Γ`. -/
lemma lebesgue_series_toFun_eq (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L)
    (α : CanonRep L) (e : SubsetEmbedding (canonDom L α) (lebSeriesDom L Γ))
    (he : ∀ Φ : (canonDom L α).Carrier, (canonPartialFun L α).toFun Φ =
      ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ (e Φ) n))
    {Φ : (canonDom L α).Carrier} {Ψ : (lebSeriesDom L Γ).Carrier}
    (hdom : (canonDom L α).toFun Φ ≈ (lebSeriesDom L Γ).toFun Ψ) :
    (canonPartialFun L α).toFun Φ =
      ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ Ψ n) := by
  rw [he Φ]
  refine tsum_congr fun n ↦ ?_
  exact toFun_eq_of_equiv (PartialFun.equiv_refl _)
    (Setoid.trans (Setoid.symm (lebSeriesDom_toFun_eq L Γ (e Φ) n))
      (Setoid.trans (e.comm Φ) (Setoid.trans hdom (lebSeriesDom_toFun_eq L Γ Ψ n))))

private lemma lebesgue_series_tendsto_delta_nonneg (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (α : CanonRep L) (e : SubsetEmbedding (canonDom L α) (lebSeriesDom L Γ))
    (he : ∀ Φ : (canonDom L α).Carrier, (canonPartialFun L α).toFun Φ =
      ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ (e Φ) n))
    (N : ℕ+) (eδ : ℕ+ ⊕ (ℕ+ × ℕ+) ≃ ℕ+) (δ : CanonRep L)
    (hδ_inl : ∀ k : ℕ+,
      δ (eδ (Sum.inl k)) = L.smulOp (-1) (canonAbs L (canonSub L α (canonFinSum L Γ N)) k))
    (hδ_inr : ∀ m k : ℕ+,
      δ (eδ (Sum.inr (m, k))) = L.absOp (canonPsi L (Γ (pnatShift N m)) (pnatShift N m) k)) :
    (canonPartialFun L δ).IsNonneg := by
  let γ := canonAbs L (canonSub L α (canonFinSum L Γ N))
  let β : ℕ+ → CanonRep L := fun n ↦ canonPsi L (Γ n) n
  intro (Θ' : (canonPartialFun L δ).dom.Carrier)
  let Θ : (canonDom L δ).Carrier := Θ'
  have hsum_e : Summable fun z : ℕ+ ⊕ (ℕ+ × ℕ+) ↦
      |L.family.apply (δ (eδ z)) (canonDomElt L Θ (eδ z))| :=
    (eδ.summable_iff.mpr (canonDom_summable_abs L δ Θ)).congr fun _ ↦ rfl
  obtain ⟨hsL_abs, hsR_abs⟩ := summable_sum_iff.mp hsum_e
  have hγ_pt : ∃ Φγ : (canonDom L γ).Carrier,
      (canonDom L γ).toFun Φγ ≈ (canonDom L δ).toFun Θ ∧
      (canonPartialFun L γ).toFun Φγ =
        - ∑' k : ℕ+, L.family.apply (δ (eδ (Sum.inl k))) (canonDomElt L Θ (eδ (Sum.inl k))) := by
    have hstep : ∀ k : ℕ+, ∃ u : (L.family.domFamily.subset (γ k)).Carrier,
        (L.family.domFamily.subset (γ k)).toFun u ≈ (canonDom L δ).toFun Θ ∧
        L.family.apply (δ (eδ (Sum.inl k))) (canonDomElt L Θ (eδ (Sum.inl k))) =
          - L.family.apply (γ k) u := fun k ↦ by
      obtain ⟨u, hu, hval⟩ := exists_of_smulOp_pt L (-1)
        (domCast L (hδ_inl k) (canonDomElt L Θ (eδ (Sum.inl k))))
      refine ⟨u, Setoid.trans hu ?_, ?_⟩
      · rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L δ Θ _)
      · rw [← domCast_apply L (hδ_inl k) _, hval, neg_one_mul]
    let seq : ∀ k, (L.family.domFamily.subset (γ k)).Carrier := fun k ↦ Classical.choose (hstep k)
    have hseq_dom : ∀ k, (L.family.domFamily.subset (γ k)).toFun (seq k) ≈
        (canonDom L δ).toFun Θ := fun k ↦ (Classical.choose_spec (hstep k)).1
    have hseq_val : ∀ k, L.family.apply (γ k) (seq k) =
        - L.family.apply (δ (eδ (Sum.inl k))) (canonDomElt L Θ (eδ (Sum.inl k))) :=
      fun k ↦ by linarith only [(Classical.choose_spec (hstep k)).2]
    obtain ⟨Φγ, hΦγ_dom, hΦγ_elt⟩ := canonDomMk_spec L γ seq hseq_dom
      (hsL_abs.congr fun k ↦ by rw [hseq_val k, abs_neg])
    refine ⟨Φγ, hΦγ_dom, ?_⟩
    rw [canonPartialFun_toFun, tsum_congr (fun k ↦ by rw [hΦγ_elt k, hseq_val k]), tsum_neg]
  obtain ⟨Φγ, hΦγ_dom, hΦγ_val⟩ := hγ_pt
  have hβ_pt : ∀ m : ℕ+, ∃ Φβ : (canonDom L (β (pnatShift N m))).Carrier,
      (canonDom L (β (pnatShift N m))).toFun Φβ ≈ (canonDom L δ).toFun Θ ∧
      ∑' k : ℕ+, L.family.apply (δ (eδ (Sum.inr (m, k))))
          (canonDomElt L Θ (eδ (Sum.inr (m, k)))) =
        ∑' k : ℕ+, |L.family.apply (β (pnatShift N m) k) (canonDomElt L Φβ k)| := by
    intro m
    have hstep : ∀ k : ℕ+,
        ∃ u : (L.family.domFamily.subset (β (pnatShift N m) k)).Carrier,
          (L.family.domFamily.subset (β (pnatShift N m) k)).toFun u ≈ (canonDom L δ).toFun Θ ∧
          L.family.apply (δ (eδ (Sum.inr (m, k)))) (canonDomElt L Θ (eδ (Sum.inr (m, k)))) =
            |L.family.apply (β (pnatShift N m) k) u| := fun k ↦ by
      obtain ⟨u, hu, hval⟩ := exists_of_absOp_pt L
        (domCast L (hδ_inr m k) (canonDomElt L Θ (eδ (Sum.inr (m, k)))))
      refine ⟨u, Setoid.trans hu ?_, ?_⟩
      · rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L δ Θ _)
      · rw [← domCast_apply L (hδ_inr m k) _, hval]
    let seq : ∀ k, (L.family.domFamily.subset (β (pnatShift N m) k)).Carrier :=
      fun k ↦ Classical.choose (hstep k)
    have hseq_dom : ∀ k, (L.family.domFamily.subset (β (pnatShift N m) k)).toFun (seq k) ≈
        (canonDom L δ).toFun Θ := fun k ↦ (Classical.choose_spec (hstep k)).1
    have hseq_val : ∀ k, |L.family.apply (β (pnatShift N m) k) (seq k)| =
        L.family.apply (δ (eδ (Sum.inr (m, k)))) (canonDomElt L Θ (eδ (Sum.inr (m, k)))) :=
      fun k ↦ (Classical.choose_spec (hstep k)).2.symm
    have hm_abs : Summable fun k : ℕ+ ↦ |L.family.apply (β (pnatShift N m) k) (seq k)| :=
      (hsR_abs.prod_factor m).congr fun k ↦ by rw [← hseq_val k, abs_abs]
    obtain ⟨Φβ, hΦβ_dom, hΦβ_elt⟩ := canonDomMk_spec L (β (pnatShift N m)) seq hseq_dom hm_abs
    exact ⟨Φβ, hΦβ_dom, tsum_congr fun k ↦ by rw [hΦβ_elt k, hseq_val k]⟩
  let Φβ : ∀ m : ℕ+, (canonDom L (β (pnatShift N m))).Carrier := fun m ↦ Classical.choose (hβ_pt m)
  have hΦβ_dom : ∀ m, (canonDom L (β (pnatShift N m))).toFun (Φβ m) ≈ (canonDom L δ).toFun Θ :=
    fun m ↦ (Classical.choose_spec (hβ_pt m)).1
  have hΦβ_val : ∀ m, ∑' k : ℕ+, L.family.apply (δ (eδ (Sum.inr (m, k))))
        (canonDomElt L Θ (eδ (Sum.inr (m, k)))) =
      ∑' k : ℕ+, |L.family.apply (β (pnatShift N m) k) (canonDomElt L (Φβ m) k)| :=
    fun m ↦ (Classical.choose_spec (hβ_pt m)).2
  obtain ⟨Φsub, hΦsub_dom, hΦsub_val⟩ :=
    exists_eq_of_le (canonPartialFun_canonAbs_equiv L (canonSub L α (canonFinSum L Γ N))).1 Φγ
  obtain ⟨p, hp_dom, hp_val⟩ :=
    exists_eq_of_le (canonPartialFun_canonSub_equiv L α (canonFinSum L Γ N)).1 Φsub
  have hΦα_dom : (canonDom L α).toFun p.1.1 ≈ (canonDom L δ).toFun Θ :=
    Setoid.trans hp_dom (Setoid.trans hΦsub_dom hΦγ_dom)
  have hΦS_dom : (canonDom L (canonFinSum L Γ N)).toFun p.1.2 ≈ (canonDom L δ).toFun Θ :=
    Setoid.trans (Setoid.symm p.2) hΦα_dom
  have hΦS_split := pnat_tsum_shift_N (N : ℕ) (lebSeriesDom_summable L Γ (e p.1.1))
  obtain ⟨Ψ', val', hΨ', hsum'⟩ := canonPartialFun_canonFinSum_extract L Γ N p.1.2
  have hprefix : (canonPartialFun L (canonFinSum L Γ N)).toFun p.1.2 =
      ∑ j ∈ Finset.range (N : ℕ),
        (canonPartialFun L (Γ (natEquivPNat j))).toFun
          (lebSeriesDomElt L Γ (e p.1.1) (natEquivPNat j)) := by
    rw [hsum']; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : (natEquivPNat j : ℕ) ≤ (N : ℕ) := by
      rw [pnat_coe_natEquivPNat]; exact Finset.mem_range.mp hj
    rw [(hΨ' _ hjm).2]
    exact toFun_eq_of_equiv (PartialFun.equiv_refl _)
      (Setoid.trans (hΨ' _ hjm).1 (Setoid.trans hΦS_dom (Setoid.trans (Setoid.symm hΦα_dom)
        (Setoid.trans (Setoid.symm (e.comm p.1.1)) (lebSeriesDom_toFun_eq L Γ (e p.1.1) _)))))
  have hdiff_eq : (canonPartialFun L α).toFun p.1.1 -
      (canonPartialFun L (canonFinSum L Γ N)).toFun p.1.2 =
      ∑' m : ℕ+, (canonPartialFun L (Γ (pnatShift N m))).toFun
        (lebSeriesDomElt L Γ (e p.1.1) (pnatShift N m)) := by
    rw [he p.1.1, hprefix]; linarith only [hΦS_split]
  have htail_match : ∀ m : ℕ+,
      (canonPartialFun L (Γ (pnatShift N m))).toFun
        (lebSeriesDomElt L Γ (e p.1.1) (pnatShift N m)) =
      (canonPartialFun L (β (pnatShift N m))).toFun (Φβ m) := fun m ↦ by
    refine (canonPsi_toFun_eq L (Γ (pnatShift N m)) (pnatShift N m) ?_).symm
    exact Setoid.trans (hΦβ_dom m) (Setoid.trans (Setoid.symm hΦα_dom)
      (Setoid.trans (Setoid.symm (e.comm p.1.1)) (lebSeriesDom_toFun_eq L Γ (e p.1.1) _)))
  have htail_abs_summ : Summable fun m : ℕ+ ↦
      ∑' k : ℕ+, |L.family.apply (β (pnatShift N m) k) (canonDomElt L (Φβ m) k)| := by
    refine hsR_abs.prod.congr fun m ↦ ?_
    rw [← hΦβ_val m]
    exact tsum_congr fun k ↦ abs_of_nonneg (by
      have hnn := L.isNonneg_absOp (β (pnatShift N m) k)
        (domCast L (hδ_inr m k) (canonDomElt L Θ (eδ (Sum.inr (m, k)))))
      simpa only [PreIntegrationSpace.partialFun_toFun, domCast_apply] using hnn)
  have hγ_le_tail : (canonPartialFun L γ).toFun Φγ ≤ ∑' m : ℕ+, ∑' k : ℕ+,
      |L.family.apply (β (pnatShift N m) k) (canonDomElt L (Φβ m) k)| := by
    have hs_tail : Summable fun m : ℕ+ ↦ |(canonPartialFun L (β (pnatShift N m))).toFun (Φβ m)| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun m ↦ by
          rw [canonPartialFun_toFun]
          exact abs_tsum_le_tsum_abs (canonDom_summable_abs L _ (Φβ m)))
        htail_abs_summ
    have hle1 : |(canonPartialFun L α).toFun p.1.1 -
        (canonPartialFun L (canonFinSum L Γ N)).toFun p.1.2| ≤
        ∑' m : ℕ+, |(canonPartialFun L (β (pnatShift N m))).toFun (Φβ m)| := by
      rw [hdiff_eq, tsum_congr htail_match]; exact abs_tsum_le_tsum_abs hs_tail
    have hle2 : ∑' m : ℕ+, |(canonPartialFun L (β (pnatShift N m))).toFun (Φβ m)| ≤
        ∑' m : ℕ+, ∑' k : ℕ+,
          |L.family.apply (β (pnatShift N m) k) (canonDomElt L (Φβ m) k)| :=
      Summable.tsum_le_tsum
        (fun m ↦ by
          rw [canonPartialFun_toFun]
          exact abs_tsum_le_tsum_abs (canonDom_summable_abs L _ (Φβ m)))
        hs_tail htail_abs_summ
    change (canonPartialFun L γ).toFun Φγ ≤ _
    rw [← hΦsub_val, pAbs_toFun, ← hp_val, pSub_toFun]
    exact le_trans hle1 hle2
  have hδ_split : (canonPartialFun L δ).toFun Θ = - (canonPartialFun L γ).toFun Φγ +
      ∑' m : ℕ+, ∑' k : ℕ+,
        |L.family.apply (β (pnatShift N m) k) (canonDomElt L (Φβ m) k)| := by
    nth_rw 1 [canonPartialFun_toFun]
    rw [sum_pair_tsum_left (f := fun n ↦ L.family.apply (δ n) (canonDomElt L Θ n)) eδ
      (canonDom_summable L δ Θ), tsum_congr hΦβ_val, hΦγ_val]
    ring
  change 0 ≤ (canonPartialFun L δ).toFun Θ; rw [hδ_split]; linarith only [hγ_le_tail]

private lemma lebesgue_series_tendsto_bound (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (hsum : Summable fun n : ℕ+ ↦ canonIntegral L (canonAbs L (Γ n)))
    (α : CanonRep L) (e : SubsetEmbedding (canonDom L α) (lebSeriesDom L Γ))
    (he : ∀ Φ : (canonDom L α).Carrier, (canonPartialFun L α).toFun Φ =
      ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ (e Φ) n))
    (N : ℕ+) :
    0 ≤ canonIntegral L (canonAbs L (canonSub L α (canonFinSum L Γ N))) ∧
      canonIntegral L (canonAbs L (canonSub L α (canonFinSum L Γ N))) ≤
        ∑' m : ℕ+, ((2 : ℝ) ^ (-((pnatShift N m : ℕ+) : ℤ)) +
          canonIntegral L (canonAbs L (Γ (pnatShift N m)))) := by
  let β : ℕ+ → CanonRep L := fun n ↦ canonPsi L (Γ n) n
  let eδ : ℕ+ ⊕ (ℕ+ × ℕ+) ≃ ℕ+ := (Equiv.sumCongr (Equiv.refl ℕ+) pnatPairEquiv).trans pnatSumEquiv
  let γ := canonAbs L (canonSub L α (canonFinSum L Γ N))
  have hγ_nonneg : 0 ≤ canonIntegral L γ := by
    refine canonIntegral_nonneg_of_isNonneg L fun Φ ↦ ?_
    obtain ⟨Φ', _, hval⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L _).1 Φ
    rw [← hval, pAbs_toFun]; exact abs_nonneg _
  let raw : ℕ+ ⊕ (ℕ+ × ℕ+) → I
    | Sum.inl k => L.smulOp (-1) (γ k)
    | Sum.inr (m, k) => L.absOp (β (pnatShift N m) k)
  have hraw_abs : Summable fun z : ℕ+ ⊕ (ℕ+ × ℕ+) ↦ L.integral (L.absOp (raw z)) := by
    refine summable_sum_iff.mpr ⟨?_, ?_⟩
    · simpa [raw, integral_absOp_smulOp] using γ.summable_abs
    · have hprod0 : Summable fun q : ℕ+ × ℕ+ ↦
          L.integral (L.absOp (β (pnatShift N q.1) q.2)) := by
        refine (summable_prod_of_nonneg (fun q ↦
            integral_nonneg_of_isNonneg L (L.isNonneg_absOp _))).mpr
          ⟨fun m ↦ (β (pnatShift N m)).summable_abs, ?_⟩
        exact Summable.of_nonneg_of_le
          (fun m ↦ tsum_nonneg fun k ↦ integral_nonneg_of_isNonneg L (L.isNonneg_absOp _))
          (fun m ↦ canonPsi_sum_abs_le L (Γ (pnatShift N m)) (pnatShift N m))
          ((pnat_summable_shift_iff N _).mpr (summable_two_neg_pnat.add hsum))
      refine hprod0.congr fun q ↦ ?_
      have heqv : L.absOp (L.absOp (β (pnatShift N q.1) q.2)) ≈
          L.absOp (β (pnatShift N q.1) q.2) := by
        refine L.isSet_inj_equiv (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis3 _))
          (PartialFun.equiv_trans ?_ (L.pis3 _)))
        refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun u ↦ ?_, fun u ↦ ?_⟩
        · obtain ⟨v, hv, hval⟩ := exists_of_absOp_pt L u
          refine ⟨v, hv, ?_⟩
          change |L.family.apply _ v| = |L.family.apply (L.absOp _) u|
          rw [hval, abs_of_nonneg (abs_nonneg _)]
        · obtain ⟨v, hv, hval⟩ := exists_absOp_pt L u
          refine ⟨v, hv, ?_⟩
          change |L.family.apply (L.absOp _) v| = |L.family.apply _ u|
          rw [hval, abs_of_nonneg (abs_nonneg _)]
      exact (L.integral_congr heqv).symm
  let δ : CanonRep L := ⟨fun n ↦ raw (eδ.symm n),
    eδ.summable_iff.mp (hraw_abs.congr fun z ↦ by
      dsimp only [Function.comp_def]; rw [eδ.symm_apply_apply])⟩
  have hδ_inl : ∀ k : ℕ+, δ (eδ (Sum.inl k)) = L.smulOp (-1) (γ k) := fun k ↦ by
    have hcon : ∀ z, raw (eδ.symm (eδ z)) = raw z := fun z ↦ by rw [eδ.symm_apply_apply]
    exact hcon (Sum.inl k)
  have hδ_inr : ∀ m k : ℕ+, δ (eδ (Sum.inr (m, k))) = L.absOp (β (pnatShift N m) k) :=
    fun m k ↦ by
      have hcon : ∀ z, raw (eδ.symm (eδ z)) = raw z := fun z ↦ by rw [eδ.symm_apply_apply]
      exact hcon (Sum.inr (m, k))
  have hδ_int : 0 ≤ canonIntegral L δ := canonIntegral_nonneg_of_isNonneg L
    (lebesgue_series_tendsto_delta_nonneg L Γ α e he N eδ δ hδ_inl hδ_inr)
  have hδ_eval : canonIntegral L δ = - canonIntegral L γ +
      ∑' m : ℕ+, ∑' k : ℕ+, L.integral (L.absOp (β (pnatShift N m) k)) := by
    rw [canonIntegral_def,
      sum_pair_tsum_left (f := fun n ↦ L.integral (δ n)) eδ (canonRep_summable_integral L δ)]
    have hL_eq : ∑' k : ℕ+, L.integral (δ (eδ (Sum.inl k))) = - canonIntegral L γ := by
      rw [canonIntegral_def, ← tsum_neg]
      refine tsum_congr fun k ↦ by rw [hδ_inl k, L.pis1_int]; ring
    have hR_eq : ∑' m : ℕ+, ∑' k : ℕ+, L.integral (δ (eδ (Sum.inr (m, k)))) =
        ∑' m : ℕ+, ∑' k : ℕ+, L.integral (L.absOp (β (pnatShift N m) k)) :=
      tsum_congr fun m ↦ tsum_congr fun k ↦ by rw [hδ_inr m k]
    rw [hL_eq, hR_eq]
  have hsum_tail_β : Summable fun m : ℕ+ ↦
      ∑' k : ℕ+, L.integral (L.absOp (β (pnatShift N m) k)) :=
    Summable.of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun k ↦ integral_nonneg_of_isNonneg L (L.isNonneg_absOp _))
      (fun m ↦ canonPsi_sum_abs_le L (Γ (pnatShift N m)) (pnatShift N m))
      ((pnat_summable_shift_iff N _).mpr (summable_two_neg_pnat.add hsum))
  have hle : ∑' m : ℕ+, ∑' k : ℕ+, L.integral (L.absOp (β (pnatShift N m) k)) ≤
      ∑' m : ℕ+, ((2 : ℝ) ^ (-((pnatShift N m : ℕ+) : ℤ)) +
        canonIntegral L (canonAbs L (Γ (pnatShift N m)))) :=
    Summable.tsum_le_tsum (fun m ↦ canonPsi_sum_abs_le L (Γ (pnatShift N m)) (pnatShift N m))
      hsum_tail_β ((pnat_summable_shift_iff N _).mpr (summable_two_neg_pnat.add hsum))
  exact ⟨hγ_nonneg, by linarith only [hδ_int, hδ_eval, hle]⟩

/-- Second part of Lebesgue's series theorem (`thm: Leb`): if `∑_n ∫ |Γ_n| < ∞` and `α` satisfies
`canonDom L α ⊆ lebSeriesDom L Γ` and `g_α = ∑_n g_{Γ_n}` on `canonDom L α`, then
`∫ |α - ∑_{n=1}^N Γ_n| → 0` as `N → ∞`. -/
theorem lebesgue_series_tendsto (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (hsum : Summable fun n : ℕ+ ↦ canonIntegral L (canonAbs L (Γ n)))
    (α : CanonRep L) (e : SubsetEmbedding (canonDom L α) (lebSeriesDom L Γ))
    (he : ∀ Φ : (canonDom L α).Carrier, (canonPartialFun L α).toFun Φ =
      ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (lebSeriesDomElt L Γ (e Φ) n)) :
    Filter.Tendsto
      (fun N : ℕ+ ↦ canonIntegral L (canonAbs L (canonSub L α (canonFinSum L Γ N))))
      Filter.atTop (nhds 0) := by
  have hbound := lebesgue_series_tendsto_bound L Γ hsum α e he
  have htail_lim : Filter.Tendsto
      (fun N : ℕ+ ↦ ∑' m : ℕ+, ((2 : ℝ) ^ (-((pnatShift N m : ℕ+) : ℤ)) +
        canonIntegral L (canonAbs L (Γ (pnatShift N m)))))
      Filter.atTop (nhds 0) :=
    (pnat_tendsto_shift (fun n : ℕ+ ↦ (2 : ℝ) ^ (-(n : ℤ)) +
      canonIntegral L (canonAbs L (Γ n)))).comp pnat_tendsto_coe_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun N : ℕ+ ↦ canonIntegral L (canonAbs L (canonSub L α (canonFinSum L Γ N))))
    tendsto_const_nhds htail_lim (fun N ↦ (hbound N).1) (fun N ↦ (hbound N).2)

/-- Corollary (`cor: pre-2.15`), `canonEmbed` sequence form: for every `α : CanonRep L`,
`∫ |α - ∑_{n=1}^N h(α_n)| → 0` as `N → ∞`. -/
theorem canon_finSum_embed_approx_tendsto (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) :
    Filter.Tendsto
      (fun N : ℕ+ ↦
        canonIntegral L (canonAbs L (canonSub L α (canonFinSum L (fun n ↦ canonEmbed L (α n)) N))))
      Filter.atTop (nhds 0) := by
  let Γ : ℕ+ → CanonRep L := fun n ↦ canonEmbed L (α n)
  have hsum : Summable fun n : ℕ+ ↦ canonIntegral L (canonAbs L (Γ n)) := by
    refine α.summable_abs.congr fun n ↦ ?_
    rw [canonIntegral_congr L (Setoid.symm (canonEmbed_absOp_equiv L (α n))),
      canonIntegral_canonEmbed]; rfl
  have hΦ_ex : ∀ (Φ : (canonDom L α).Carrier) (n : ℕ+),
      ∃ Ψ : (canonDom L (Γ n)).Carrier,
        (canonDom L (Γ n)).toFun Ψ ≈ (canonDom L α).toFun Φ ∧
        (canonPartialFun L (Γ n)).toFun Ψ = L.family.apply (α n) (canonDomElt L Φ n) := by
    intro Φ n
    obtain ⟨Ψ, hΨ_dom, hΨ_val⟩ :=
      exists_eq_of_le (canonPartialFun_canonEmbed_equiv L (α n)).2 (canonDomElt L Φ n)
    exact ⟨Ψ, Setoid.trans hΨ_dom (Setoid.symm (canonDom_toFun_eq L α Φ n)), hΨ_val⟩
  let e : SubsetEmbedding (canonDom L α) (lebSeriesDom L Γ) :=
    ⟨fun Φ ↦
      ⟨⟨fun n ↦ Classical.choose (hΦ_ex Φ n), fun m n ↦ Setoid.trans
          (Classical.choose_spec (hΦ_ex Φ m)).1
          (Setoid.symm (Classical.choose_spec (hΦ_ex Φ n)).1)⟩,
       (canonDom_summable_abs L α Φ).congr fun n ↦ by
         have h2 := (Classical.choose_spec (hΦ_ex Φ n)).2
         exact congrArg abs h2.symm⟩,
     fun Φ ↦ (Classical.choose_spec (hΦ_ex Φ 1)).1⟩
  refine lebesgue_series_tendsto L Γ hsum α e fun Φ ↦ ?_
  rw [canonPartialFun_toFun]
  exact tsum_congr fun n ↦ by
    change L.family.apply (α n) (canonDomElt L Φ n) =
      (canonPartialFun L (Γ n)).toFun (Classical.choose (hΦ_ex Φ n))
    exact ((Classical.choose_spec (hΦ_ex Φ n)).2).symm

/-- Corollary (`cor: pre-2.15`), single `finSum` form: for every `α : CanonRep L`,
`∫ |α - h(finSum L α N)| → 0` as `N → ∞`. -/
theorem canon_finSum_approx_tendsto (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    Filter.Tendsto
      (fun N : ℕ+ ↦ canonIntegral L (canonAbs L (canonSub L α (canonEmbed L (finSum L α N)))))
      Filter.atTop (nhds 0) := by
  have heqv : ∀ N : ℕ+, canonFinSum L (fun n ↦ canonEmbed L (α n)) N ≈
      canonEmbed L (finSum L α N) := by
    intro N; refine pnat_rec_aux (P := fun N ↦ canonFinSum L (fun n ↦ canonEmbed L (α n)) N ≈
        canonEmbed L (finSum L α N)) ?_ ?_ N
    · rw [canonFinSum_one, finSum_one]
    · intro k ih
      rw [canonFinSum_add_one, finSum_add_one]
      exact Setoid.trans (canonAdd_congr L ih (Setoid.refl _))
        (Setoid.symm (canonEmbed_addOp_equiv L (finSum L α k) (α (k + 1))))
  refine (canon_finSum_embed_approx_tendsto L α).congr fun N ↦ ?_
  exact canonIntegral_congr L (canonAbs_congr L (canonSub_congr L (Setoid.refl α) (heqv N)))

end LebesgueSeriesTheorem

/-! ### 3. Pre-Integration Space on `CanonRep L` (`thm: pre-2.18`) and Repaired `(PIS_5)` -/

section CanonPreIntegrationSpace
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

private lemma canonAbs_equiv_of_isNonneg (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    {α : CanonRep L} (hα : (canonPartialFun L α).IsNonneg) : canonAbs L α ≈ α := by
  rw [canonRep_equiv_iff]
  refine PartialFun.equiv_trans (canonPartialFun_canonAbs_equiv L α)
    ⟨partialFun_real_le_iff.mpr fun Φ ↦ ⟨Φ, Setoid.refl _, ?_⟩,
     partialFun_real_le_iff.mpr fun Φ ↦ ⟨Φ, Setoid.refl _, ?_⟩⟩
  · change (canonPartialFun L α).toFun Φ = |(canonPartialFun L α).toFun Φ|
    exact (abs_of_nonneg (hα Φ)).symm
  · change |(canonPartialFun L α).toFun Φ| = (canonPartialFun L α).toFun Φ
    exact abs_of_nonneg (hα Φ)

private lemma canonCutOp_canonEmbed_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    {r : ℝ} (hr : 0 < r) (i : I) :
    canonCutOp L r (canonEmbed L i) ≈ canonEmbed L (L.cutOp r i) := by
  rw [canonRep_equiv_iff]
  exact PartialFun.equiv_trans (canonPartialFun_canonCutOp_equiv L hr (canonEmbed L i))
    (PartialFun.equiv_trans
      (pMinConst_congr r (canonPartialFun_canonEmbed_equiv L i))
      (PartialFun.equiv_trans (L.pis_cutOp_fun i hr)
        (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L (L.cutOp r i)))))

private lemma canonIntegral_abs_cutOp_sub_le (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    {r : ℝ} (hr : 0 < r) (α₁ α₂ : CanonRep L) :
    canonIntegral L (canonAbs L (canonSub L (canonCutOp L r α₁) (canonCutOp L r α₂))) ≤
      canonIntegral L (canonAbs L (canonSub L α₁ α₂)) := by
  refine canonIntegral_le_of_le L fun p ↦ ?_
  obtain ⟨Φs, hΦs_dom, hΦs_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L _).1 p.1.1
  obtain ⟨q, hq_dom, hq_val⟩ := exists_eq_of_le (canonPartialFun_canonSub_equiv L _ _).1 Φs
  obtain ⟨c₁, hc₁_dom, hc₁_val⟩ :=
    exists_eq_of_le (canonPartialFun_canonCutOp_equiv L hr α₁).1 q.1.1
  obtain ⟨c₂, hc₂_dom, hc₂_val⟩ :=
    exists_eq_of_le (canonPartialFun_canonCutOp_equiv L hr α₂).1 q.1.2
  obtain ⟨Ψs, hΨs_dom, hΨs_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L _).1 p.1.2
  obtain ⟨q', hq'_dom, hq'_val⟩ := exists_eq_of_le (canonPartialFun_canonSub_equiv L α₁ α₂).1 Ψs
  have heq1 : (canonPartialFun L α₁).toFun c₁.1.1 = (canonPartialFun L α₁).toFun q'.1.1 :=
    toFun_eq_of_equiv (PartialFun.equiv_refl _)
      (Setoid.trans hc₁_dom (Setoid.trans hq_dom (Setoid.trans hΦs_dom
        (Setoid.trans p.2 (Setoid.trans (Setoid.symm hΨs_dom) (Setoid.symm hq'_dom))))))
  have heq2 : (canonPartialFun L α₂).toFun c₂.1.1 = (canonPartialFun L α₂).toFun q'.1.2 :=
    toFun_eq_of_equiv (PartialFun.equiv_refl _)
      (Setoid.trans hc₂_dom (Setoid.trans (Setoid.symm q.2) (Setoid.trans hq_dom
        (Setoid.trans hΦs_dom (Setoid.trans p.2 (Setoid.trans (Setoid.symm hΨs_dom)
          (Setoid.trans (Setoid.symm hq'_dom) q'.2)))))))
  rw [← hΦs_val, pAbs_toFun, ← hq_val, pSub_toFun, ← hc₁_val, ← hc₂_val,
    pMinConst_toFun, pMinConst_toFun, ← hΨs_val, pAbs_toFun, ← hq'_val, pSub_toFun,
    heq1, heq2]
  exact abs_min_sub_min_le _ _ r

private lemma canonIntegral_abs_abs_sub_le (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α₁ α₂ : CanonRep L) :
    canonIntegral L (canonAbs L (canonSub L (canonAbs L α₁) (canonAbs L α₂))) ≤
      canonIntegral L (canonAbs L (canonSub L α₁ α₂)) := by
  refine canonIntegral_le_of_le L fun p ↦ ?_
  obtain ⟨Φs, hΦs_dom, hΦs_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L _).1 p.1.1
  obtain ⟨q, hq_dom, hq_val⟩ := exists_eq_of_le (canonPartialFun_canonSub_equiv L _ _).1 Φs
  obtain ⟨a₁, ha₁_dom, ha₁_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L α₁).1 q.1.1
  obtain ⟨a₂, ha₂_dom, ha₂_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L α₂).1 q.1.2
  obtain ⟨Ψs, hΨs_dom, hΨs_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L _).1 p.1.2
  obtain ⟨q', hq'_dom, hq'_val⟩ := exists_eq_of_le (canonPartialFun_canonSub_equiv L α₁ α₂).1 Ψs
  have heq1 : (canonPartialFun L α₁).toFun a₁ = (canonPartialFun L α₁).toFun q'.1.1 :=
    toFun_eq_of_equiv (PartialFun.equiv_refl _)
      (Setoid.trans ha₁_dom (Setoid.trans hq_dom (Setoid.trans hΦs_dom
        (Setoid.trans p.2 (Setoid.trans (Setoid.symm hΨs_dom) (Setoid.symm hq'_dom))))))
  have heq2 : (canonPartialFun L α₂).toFun a₂ = (canonPartialFun L α₂).toFun q'.1.2 :=
    toFun_eq_of_equiv (PartialFun.equiv_refl _)
      (Setoid.trans ha₂_dom (Setoid.trans (Setoid.symm q.2) (Setoid.trans hq_dom
        (Setoid.trans hΦs_dom (Setoid.trans p.2 (Setoid.trans (Setoid.symm hΨs_dom)
          (Setoid.trans (Setoid.symm hq'_dom) q'.2)))))))
  rw [← hΦs_val, pAbs_toFun, ← hq_val, pSub_toFun, ← ha₁_val, ← ha₂_val,
    pAbs_toFun, pAbs_toFun, ← hΨs_val, pAbs_toFun, ← hq'_val, pSub_toFun, heq1, heq2]
  exact abs_abs_sub_abs_le _ _

private def cDomCast (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L} (h : α = β)
    (Φ : (canonDom L α).Carrier) : (canonDom L β).Carrier := h ▸ Φ

private lemma cDomCast_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (h : α = β) (Φ : (canonDom L α).Carrier) :
    (canonDom L β).toFun (cDomCast L h Φ) = (canonDom L α).toFun Φ := by subst h; rfl

private lemma cDomCast_apply (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (h : α = β) (Φ : (canonDom L α).Carrier) :
    (canonPartialFun L β).toFun (cDomCast L h Φ) = (canonPartialFun L α).toFun Φ := by
  subst h; rfl

private lemma canon_pis5_nonneg_step (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) (hα_nonneg : (canonPartialFun L α).IsNonneg) (Γ : ℕ+ → CanonRep L)
    (p N : ℕ+) (e₀ : (ℕ+ × ℕ+) ⊕ ℕ+ ≃ ℕ+) (κ₀ : ℕ+ → I)
    (hκ₀_inl : ∀ n k : ℕ+, κ₀ (e₀ (Sum.inl (n, k))) = L.absOp (canonPsi L (Γ n) (n + p) k))
    (hκ₀_inr : ∀ m : ℕ+, κ₀ (e₀ (Sum.inr m)) = L.absOp (α (pnatShift N m)))
    (Φ₀ : ((L.family.subseq κ₀).domFamily.interiorInter 1).Carrier)
    (u₀ : (L.family.domFamily.subset (L.absOp (finSum L α N))).Carrier)
    (hΦ₀u₀ : ((L.family.subseq κ₀).domFamily.interiorInter 1).toFun Φ₀ ≈
      (L.family.domFamily.subset (L.absOp (finSum L α N))).toFun u₀)
    (s' : ℝ) (hs'_sum : HasSum (fun r : ℕ+ ↦ L.family.apply (κ₀ r) (Φ₀.1 r)) s')
    (hs'_lt : s' < L.family.apply (L.absOp (finSum L α N)) u₀) :
    ∃ (Φ : (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).Carrier)
      (u : (canonDom L α).Carrier),
      (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).toFun Φ ≈
        (canonDom L α).toFun u ∧
      ∃ s : ℝ, HasSum (fun n : ℕ+ ↦ (canonPartialFun L (Γ n)).toFun (Φ.1 n)) s ∧
        s < (canonPartialFun L α).toFun u := by
  let β : ℕ+ → CanonRep L := fun n ↦ canonPsi L (Γ n) (n + p)
  obtain ⟨u, hu_dom, hu_val⟩ := exists_of_absOp_pt L u₀
  have htail_pt : ∀ m : ℕ+, ∃ w : (L.family.domFamily.subset (α (pnatShift N m))).Carrier,
      (L.family.domFamily.subset (α (pnatShift N m))).toFun w ≈
        (L.family.domFamily.subset (κ₀ (e₀ (Sum.inr m)))).toFun (Φ₀.1 (e₀ (Sum.inr m))) ∧
      L.family.apply (κ₀ (e₀ (Sum.inr m))) (Φ₀.1 (e₀ (Sum.inr m))) =
        |L.family.apply (α (pnatShift N m)) w| := fun m ↦ by
    let v0 : (L.family.domFamily.subset (κ₀ (e₀ (Sum.inr m)))).Carrier := Φ₀.1 (e₀ (Sum.inr m))
    obtain ⟨w, hw, hval⟩ := exists_of_absOp_pt L (domCast L (hκ₀_inr m) v0)
    exact ⟨w, Setoid.trans hw (by rw [domCast_toFun]),
      by rw [← domCast_apply L (hκ₀_inr m) v0, hval]⟩
  let Φ_tail : ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).Carrier :=
    ⟨fun m ↦ Classical.choose (htail_pt m), fun m₁ m₂ ↦
      Setoid.trans (Classical.choose_spec (htail_pt m₁)).1
        (Setoid.trans (Φ₀.2 _ _) (Setoid.symm (Classical.choose_spec (htail_pt m₂)).1))⟩
  have halign : (L.family.domFamily.subset (finSum L α N)).toFun u ≈
      ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).toFun Φ_tail :=
    Setoid.trans hu_dom (Setoid.trans (Setoid.symm hΦ₀u₀)
      (Setoid.trans (Φ₀.2 1 _) (Setoid.symm (Classical.choose_spec (htail_pt 1)).1)))
  obtain ⟨Ψ_α, hΨ_eq, hΨ_pre, hΨ_shift⟩ := patchTail_exists L α N u Φ_tail halign
  have hs'_e : Summable fun z : (ℕ+ × ℕ+) ⊕ ℕ+ ↦
      L.family.apply (κ₀ (e₀ z)) (Φ₀.1 (e₀ z)) :=
    (e₀.summable_iff.mpr hs'_sum.summable).congr fun _ ↦ rfl
  have htail_abs_eq : ∀ m : ℕ+,
      |L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m))| =
        L.family.apply (κ₀ (e₀ (Sum.inr m))) (Φ₀.1 (e₀ (Sum.inr m))) := fun m ↦ by
    rw [hΨ_shift m]; exact (Classical.choose_spec (htail_pt m)).2.symm
  obtain ⟨hs'_L, hs'_R⟩ := summable_sum_iff.mp hs'_e
  have hsum_α_abs : Summable fun n : ℕ+ ↦ |L.family.apply (α n) (interElt L Ψ_α n)| :=
    (pnat_summable_shift_iff N _).mp (hs'_R.congr fun m ↦ (htail_abs_eq m).symm)
  let Θ : (canonDom L α).Carrier := ⟨Ψ_α, hsum_α_abs⟩
  have hΘ_u : (canonDom L α).toFun Θ ≈ (L.family.domFamily.subset (finSum L α N)).toFun u := hΨ_eq
  have hβ_pt : ∀ n : ℕ+, ∃ Φβ : (canonDom L (β n)).Carrier,
      (canonDom L (β n)).toFun Φβ ≈ (canonDom L α).toFun Θ ∧
      ∑' k : ℕ+, |L.family.apply (β n k) (canonDomElt L Φβ k)| =
        ∑' k : ℕ+, L.family.apply (κ₀ (e₀ (Sum.inl (n, k)))) (Φ₀.1 (e₀ (Sum.inl (n, k)))) := by
    intro n
    have hstep : ∀ k : ℕ+, ∃ w : (L.family.domFamily.subset (β n k)).Carrier,
        (L.family.domFamily.subset (β n k)).toFun w ≈ (canonDom L α).toFun Θ ∧
        L.family.apply (κ₀ (e₀ (Sum.inl (n, k)))) (Φ₀.1 (e₀ (Sum.inl (n, k)))) =
          |L.family.apply (β n k) w| := fun k ↦ by
      let v0 : (L.family.domFamily.subset (κ₀ (e₀ (Sum.inl (n, k))))).Carrier :=
        Φ₀.1 (e₀ (Sum.inl (n, k)))
      obtain ⟨w, hw, hval⟩ := exists_of_absOp_pt L (domCast L (hκ₀_inl n k) v0)
      refine ⟨w, Setoid.trans hw ?_, by rw [← domCast_apply L (hκ₀_inl n k) v0, hval]⟩
      rw [domCast_toFun]
      exact Setoid.trans (Φ₀.2 _ 1) (Setoid.trans hΦ₀u₀ (Setoid.trans (Setoid.symm hu_dom)
        (Setoid.symm hΘ_u)))
    let seq : ∀ k, (L.family.domFamily.subset (β n k)).Carrier := fun k ↦ Classical.choose (hstep k)
    have hseq_dom : ∀ k, (L.family.domFamily.subset (β n k)).toFun (seq k) ≈
        (canonDom L α).toFun Θ := fun k ↦ (Classical.choose_spec (hstep k)).1
    have hseq_val : ∀ k, |L.family.apply (β n k) (seq k)| =
        L.family.apply (κ₀ (e₀ (Sum.inl (n, k)))) (Φ₀.1 (e₀ (Sum.inl (n, k)))) :=
      fun k ↦ (Classical.choose_spec (hstep k)).2.symm
    obtain ⟨Φβ, hΦβ_dom, hΦβ_elt⟩ := canonDomMk_spec L (β n) seq hseq_dom
      ((hs'_L.prod_factor n).congr fun k ↦ (hseq_val k).symm)
    exact ⟨Φβ, hΦβ_dom, tsum_congr fun k ↦ by rw [hΦβ_elt k, hseq_val k]⟩
  have hΓ_pt : ∀ n : ℕ+, ∃ ΦΓ : (canonDom L (Γ n)).Carrier,
      (canonDom L (Γ n)).toFun ΦΓ ≈ (canonDom L α).toFun Θ ∧
      |(canonPartialFun L (Γ n)).toFun ΦΓ| ≤
        ∑' k : ℕ+, L.family.apply (κ₀ (e₀ (Sum.inl (n, k)))) (Φ₀.1 (e₀ (Sum.inl (n, k)))) := by
    intro n
    obtain ⟨Φβ, hΦβ_dom, hΦβ_sum⟩ := hβ_pt n
    rcases (canonPsi_dom_equiv L (Γ n) (n + p)).1 with ⟨emb⟩
    refine ⟨emb Φβ, Setoid.trans (emb.comm Φβ) hΦβ_dom, ?_⟩
    have hval := (canonPsi_toFun_eq L (Γ n) (n + p) (Setoid.symm (emb.comm Φβ))).symm
    change (canonPartialFun L (Γ n)).toFun (emb Φβ) = (canonPartialFun L (β n)).toFun Φβ at hval
    rw [hval, canonPartialFun_toFun, ← hΦβ_sum]
    exact abs_tsum_le_tsum_abs (canonDom_summable_abs L (β n) Φβ)
  let ΦΓ : ∀ n : ℕ+, (canonDom L (Γ n)).Carrier := fun n ↦ Classical.choose (hΓ_pt n)
  have hΦΓ_dom : ∀ n, (canonDom L (Γ n)).toFun (ΦΓ n) ≈ (canonDom L α).toFun Θ :=
    fun n ↦ (Classical.choose_spec (hΓ_pt n)).1
  have hΦΓ_le : ∀ n, |(canonPartialFun L (Γ n)).toFun (ΦΓ n)| ≤
      ∑' k : ℕ+, L.family.apply (κ₀ (e₀ (Sum.inl (n, k)))) (Φ₀.1 (e₀ (Sum.inl (n, k)))) :=
    fun n ↦ (Classical.choose_spec (hΓ_pt n)).2
  let Φ : (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).Carrier :=
    ⟨ΦΓ, fun m n ↦ Setoid.trans (hΦΓ_dom m) (Setoid.symm (hΦΓ_dom n))⟩
  have hs'_split : s' =
      (∑' n : ℕ+, ∑' k : ℕ+, L.family.apply (κ₀ (e₀ (Sum.inl (n, k))))
        (Φ₀.1 (e₀ (Sum.inl (n, k))))) +
      ∑' m : ℕ+, L.family.apply (κ₀ (e₀ (Sum.inr m))) (Φ₀.1 (e₀ (Sum.inr m))) := by
    rw [← hs'_sum.tsum_eq]
    exact sum_pair_tsum_right (f := fun r ↦ L.family.apply (κ₀ r) (Φ₀.1 r)) e₀ hs'_sum.summable
  have hΓ_summ : Summable fun n : ℕ+ ↦ (canonPartialFun L (Γ n)).toFun (Φ.1 n) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hΦΓ_le hs'_L.prod).of_abs
  have hΓ_sum_lt : ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (Φ.1 n) <
      (canonPartialFun L α).toFun Θ := by
    have h1 : ∑' n : ℕ+, (canonPartialFun L (Γ n)).toFun (Φ.1 n) ≤
        ∑' n : ℕ+, ∑' k : ℕ+, L.family.apply (κ₀ (e₀ (Sum.inl (n, k))))
          (Φ₀.1 (e₀ (Sum.inl (n, k)))) :=
      Summable.tsum_le_tsum (fun n ↦ le_trans (le_abs_self _) (hΦΓ_le n)) hΓ_summ hs'_L.prod
    have hΘ_split : (canonPartialFun L α).toFun Θ =
        L.family.apply (finSum L α N) u +
          ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m)) := by
      rw [canonPartialFun_toFun]
      have h := pnat_tsum_shift_N (N : ℕ) (canonDom_summable L α Θ)
      change ∑' n : ℕ+, L.family.apply (α n) (canonDomElt L Θ n) =
        (∑ k ∈ Finset.range (N : ℕ),
          L.family.apply (α (natEquivPNat k)) (interElt L Ψ_α (natEquivPNat k))) +
        ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m)) at h
      rw [h, hΨ_pre]
    have h2 : |L.family.apply (finSum L α N) u| -
        ∑' m : ℕ+, |L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m))| ≤
        |(canonPartialFun L α).toFun Θ| := by
      have htail_abs_sum : Summable fun m : ℕ+ ↦
          |L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m))| :=
        (pnat_summable_shift_iff N _).mpr hsum_α_abs
      have htri : |L.family.apply (finSum L α N) u| ≤
          |(canonPartialFun L α).toFun Θ| +
            |∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m))| := by
        have hre : L.family.apply (finSum L α N) u = (canonPartialFun L α).toFun Θ -
            ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m)) := by
          linarith only [hΘ_split]
        rw [hre]; exact abs_sub _ _
      linarith only [htri, abs_tsum_le_tsum_abs htail_abs_sum]
    rw [hu_val, hs'_split] at hs'_lt
    have hR_eq : ∑' m : ℕ+, L.family.apply (κ₀ (e₀ (Sum.inr m))) (Φ₀.1 (e₀ (Sum.inr m))) =
        ∑' m : ℕ+, |L.family.apply (α (pnatShift N m)) (interElt L Ψ_α (pnatShift N m))| :=
      tsum_congr fun m ↦ (htail_abs_eq m).symm
    linarith only [h1, h2, hs'_lt, hR_eq, abs_of_nonneg (hα_nonneg Θ)]
  exact ⟨Φ, Θ, hΦΓ_dom 1, _, hΓ_summ.hasSum, hΓ_sum_lt⟩

private lemma canon_pis5_nonneg (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) (hα_nonneg : (canonPartialFun L α).IsNonneg) (Γ : ℕ+ → CanonRep L)
    (hnonneg : ∀ n : ℕ+, (canonPartialFun L (Γ n)).IsNonneg)
    (l : ℝ) (hl : HasSum (fun n : ℕ+ ↦ canonIntegral L (Γ n)) l) (hlt : l < canonIntegral L α) :
    ∃ (Φ : (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).Carrier)
      (u : (canonDom L α).Carrier),
      (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).toFun Φ ≈
        (canonDom L α).toFun u ∧
      ∃ s : ℝ, HasSum (fun n : ℕ+ ↦ (canonPartialFun L (Γ n)).toFun (Φ.1 n)) s ∧
        s < (canonPartialFun L α).toFun u := by
  let ε : ℝ := (canonIntegral L α - l) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hp_ex : ∃ p : ℕ+, (2 : ℝ) ^ (-(p : ℤ)) < ε := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (ht.eventually (Metric.ball_mem_nhds 0 hε))
    refine ⟨natEquivPNat n₀, ?_⟩
    have h1 := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at h1
    have heq : (2 : ℝ) ^ (-((natEquivPNat n₀ : ℕ+) : ℤ)) < (1 / 2) ^ n₀ := by
      rw [pnat_coe_natEquivPNat]; push_cast
      rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_neg_one, one_div, inv_pow]
      have hpos : (0 : ℝ) < (2 ^ n₀)⁻¹ := by positivity
      linarith
    exact lt_trans heq h1
  obtain ⟨p, hp⟩ := hp_ex
  let β : ℕ+ → CanonRep L := fun n ↦ canonPsi L (Γ n) (n + p)
  have hΓ_abs : ∀ n : ℕ+, canonIntegral L (canonAbs L (Γ n)) = canonIntegral L (Γ n) :=
    fun n ↦ canonIntegral_congr L (canonAbs_equiv_of_isNonneg L (hnonneg n))
  have hβ_sum : ∀ n : ℕ+, ∑' k : ℕ+, L.integral (L.absOp (β n k)) <
      (2 : ℝ) ^ (-((n + p : ℕ+) : ℤ)) + canonIntegral L (Γ n) := fun n ↦ by
    have h := canonPsi_sum_abs_lt L (Γ n) (n + p); rwa [hΓ_abs n] at h
  have hα_abs : canonIntegral L (canonAbs L α) = canonIntegral L α :=
    canonIntegral_congr L (canonAbs_equiv_of_isNonneg L hα_nonneg)
  have hN1_ev : ∀ᶠ N : ℕ+ in Filter.atTop,
      canonIntegral L α - ε < L.integral (L.absOp (finSum L α N)) := by
    have hlim := canonIntegral_canonAbs_eq_tendsto L α
    rw [hα_abs] at hlim
    exact hlim.eventually (Ioi_mem_nhds (by linarith : canonIntegral L α - ε < canonIntegral L α))
  have hN2_ev : ∀ᶠ N : ℕ+ in Filter.atTop,
      ∑' m : ℕ+, L.integral (L.absOp (α (pnatShift N m))) < ε :=
    ((pnat_tendsto_shift (fun k : ℕ+ ↦ L.integral (L.absOp (α k)))).comp
      pnat_tendsto_coe_atTop).eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN1, hN2⟩ := (hN1_ev.and hN2_ev).exists
  let e₀ : (ℕ+ × ℕ+) ⊕ ℕ+ ≃ ℕ+ := (Equiv.sumCongr pnatPairEquiv (Equiv.refl ℕ+)).trans pnatSumEquiv
  let κ₀_raw : (ℕ+ × ℕ+) ⊕ ℕ+ → I
    | Sum.inl (n, k) => L.absOp (β n k)
    | Sum.inr m => L.absOp (α (pnatShift N m))
  let κ₀ : ℕ+ → I := fun r ↦ κ₀_raw (e₀.symm r)
  let j₀ : I := L.absOp (finSum L α N)
  have hκ₀_nonneg : ∀ r : ℕ+, (L.partialFun (κ₀ r)).IsNonneg := fun r ↦ by
    dsimp only [κ₀]; rcases e₀.symm r with ⟨n, k⟩ | m <;> exact L.isNonneg_absOp _
  have h2 : Summable fun n : ℕ+ ↦ (2 : ℝ) ^ (-((n + p : ℕ+) : ℤ)) :=
    summable_two_neg_pnat.of_nonneg_of_le (fun _ ↦ zpow_nonneg (by norm_num) _) fun n ↦ by
      have hn : -(n : ℤ) ≥ -((n + p : ℕ+) : ℤ) := by rw [PNat.add_coe]; push_cast; omega
      exact zpow_le_zpow_right₀ (by norm_num) hn
  have hβ_double : Summable fun q : ℕ+ × ℕ+ ↦ L.integral (L.absOp (β q.1 q.2)) :=
    (summable_prod_of_nonneg (fun _ ↦
        integral_nonneg_of_isNonneg L (L.isNonneg_absOp _))).mpr
      ⟨fun n ↦ (β n).summable_abs, Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ integral_nonneg_of_isNonneg L (L.isNonneg_absOp _))
        (fun n ↦ le_of_lt (hβ_sum n)) (h2.add hl.summable)⟩
  have hκ₀_sum : Summable fun r : ℕ+ ↦ L.integral (κ₀ r) := by
    refine e₀.summable_iff.mp (summable_sum_iff.mpr ⟨?_, ?_⟩)
    · exact hβ_double.congr fun q ↦ by
        dsimp only [Function.comp_def, κ₀]; rw [e₀.symm_apply_apply]
    · exact ((pnat_summable_shift_iff N _).mpr α.summable_abs).congr fun m ↦ by
        dsimp only [Function.comp_def, κ₀]; rw [e₀.symm_apply_apply, CanonRep.seq_eq_coe]
  have hκ₀_inl : ∀ n k : ℕ+, κ₀ (e₀ (Sum.inl (n, k))) = L.absOp (β n k) := fun n k ↦ by
    have hcon : ∀ z, κ₀_raw (e₀.symm (e₀ z)) = κ₀_raw z := fun z ↦ by rw [e₀.symm_apply_apply]
    exact hcon (Sum.inl (n, k))
  have hκ₀_inr : ∀ m : ℕ+, κ₀ (e₀ (Sum.inr m)) = L.absOp (α (pnatShift N m)) := fun m ↦ by
    have hcon : ∀ z, κ₀_raw (e₀.symm (e₀ z)) = κ₀_raw z := fun z ↦ by rw [e₀.symm_apply_apply]
    exact hcon (Sum.inr m)
  have hκ₀_le : ∑' r : ℕ+, L.integral (κ₀ r) < L.integral j₀ := by
    rw [sum_pair_tsum_right (f := fun r ↦ L.integral (κ₀ r)) e₀ hκ₀_sum]
    have hL_eq : ∑' n : ℕ+, ∑' k : ℕ+, L.integral (κ₀ (e₀ (Sum.inl (n, k)))) =
        ∑' n : ℕ+, ∑' k : ℕ+, L.integral (L.absOp (β n k)) :=
      tsum_congr fun n ↦ tsum_congr fun k ↦ by rw [hκ₀_inl n k]
    have hR_eq : ∑' m : ℕ+, L.integral (κ₀ (e₀ (Sum.inr m))) =
        ∑' m : ℕ+, L.integral (L.absOp (α (pnatShift N m))) :=
      tsum_congr fun m ↦ by rw [hκ₀_inr m]
    have hL_bd : ∑' n : ℕ+, ∑' k : ℕ+, L.integral (L.absOp (β n k)) ≤
        (2 : ℝ) ^ (-(p : ℤ)) + l := by
      have hle := Summable.tsum_le_tsum (fun n ↦ le_of_lt (hβ_sum n)) hβ_double.prod
        (h2.add hl.summable)
      rw [h2.tsum_add hl.summable, hl.tsum_eq] at hle
      linarith only [hle, summable_two_neg_add_pnat p]
    rw [hL_eq, hR_eq]
    have hε_eq : ε = (canonIntegral L α - l) / 4 := rfl
    change canonIntegral L α - ε < L.integral j₀ at hN1
    linarith only [hL_bd, hN1, hN2, hp, hε_eq, hε]
  obtain ⟨Φ₀, u₀, hΦ₀u₀, s', hs'_sum, hs'_lt⟩ :=
    L.pis5 j₀ κ₀ hκ₀_nonneg _ hκ₀_sum.hasSum hκ₀_le
  exact canon_pis5_nonneg_step L α hα_nonneg Γ p N e₀ κ₀ hκ₀_inl hκ₀_inr Φ₀ u₀ hΦ₀u₀ s'
    hs'_sum hs'_lt

private lemma canon_pis5 (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) (Γ : ℕ+ → CanonRep L)
    (hnonneg : ∀ n : ℕ+, ((canonPartialFunFamily L).partialFun (Γ n)).IsNonneg)
    (l : ℝ) (hl : HasSum (fun n : ℕ+ ↦ canonIntegral L (Γ n)) l) (hlt : l < canonIntegral L α) :
    ∃ (Φ : (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).Carrier)
      (u : (canonDom L α).Carrier),
      (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).toFun Φ ≈
        (canonDom L α).toFun u ∧
      ∃ s : ℝ, HasSum (fun n : ℕ+ ↦ (canonPartialFun L (Γ n)).toFun (Φ.1 n)) s ∧
        s < (canonPartialFun L α).toFun u := by
  have hnonneg' : ∀ n : ℕ+, (canonPartialFun L (Γ n)).IsNonneg := fun n ↦ by
    simpa only [canonPartialFunFamily_partialFun] using hnonneg n
  let α' := canonAdd L (canonAbs L α) α
  let Γ' : ℕ+ → CanonRep L := fun n ↦ if n = 1 then canonAbs L α else Γ (n - 1)
  have hα'_nonneg : (canonPartialFun L α').IsNonneg := fun Φ ↦ by
    obtain ⟨p, _, hp_val⟩ := exists_eq_of_le (canonPartialFun_canonAdd_equiv L (canonAbs L α) α).1 Φ
    obtain ⟨u, hu_dom, hu_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L α).1 p.1.1
    have hu_eq : (canonPartialFun L α).toFun u = (canonPartialFun L α).toFun p.1.2 :=
      toFun_eq_of_equiv (PartialFun.equiv_refl _) (Setoid.trans hu_dom p.2)
    change 0 ≤ (canonPartialFun L α').toFun Φ
    rw [← hp_val, pAdd_toFun, ← hu_val, pAbs_toFun, hu_eq]
    linarith only [neg_le_abs ((canonPartialFun L α).toFun p.1.2)]
  have hΓ'_nonneg : ∀ n : ℕ+, (canonPartialFun L (Γ' n)).IsNonneg := fun n ↦ by
    dsimp only [Γ']; split_ifs
    · exact (PartialFun.isNonneg_congr (canonPartialFun_canonAbs_equiv L α)).mpr
        (pAbs_isNonneg (canonPartialFun L α))
    · exact hnonneg' _
  have hl' : HasSum (fun n : ℕ+ ↦ canonIntegral L (Γ' n))
      (canonIntegral L (canonAbs L α) + l) := by
    refine (pnat_hasSum_shift_iff 1).mp ?_
    rw [Finset.sum_range_one, natEquivPNat_zero]
    have h1 : Γ' 1 = canonAbs L α := by simp [Γ']
    have hs : ∀ m : ℕ+, Γ' (pnatShift 1 m) = Γ m := fun m ↦ by
      have hm : pnatShift 1 m = m + 1 :=
        PNat.coe_inj.mp (by rw [pnatShift_coe, PNat.add_coe, PNat.one_coe]; omega)
      simp [Γ', hm, pnat_add_one_ne_one m]
    have hsub : canonIntegral L (canonAbs L α) + l - canonIntegral L (Γ' 1) = l := by
      rw [h1]; ring
    rw [hsub]
    exact hl.congr_fun fun m ↦ by rw [hs m]
  have hlt' : canonIntegral L (canonAbs L α) + l < canonIntegral L α' := by
    dsimp only [α']; rw [canonIntegral_canonAdd]; linarith only [hlt]
  obtain ⟨Φ', u', hΦ'u', s', hs'_sum, hs'_lt⟩ :=
    canon_pis5_nonneg L α' hα'_nonneg Γ' hΓ'_nonneg _ hl' hlt'
  obtain ⟨p, hp_dom, hp_val⟩ :=
    exists_eq_of_le (canonPartialFun_canonAdd_equiv L (canonAbs L α) α).1 u'
  obtain ⟨u_abs, hu_abs_dom, hu_abs_val⟩ :=
    exists_eq_of_le (canonPartialFun_canonAbs_equiv L α).1 p.1.1
  have hu_eq : (canonPartialFun L α).toFun u_abs = (canonPartialFun L α).toFun p.1.2 :=
    toFun_eq_of_equiv (PartialFun.equiv_refl _) (Setoid.trans hu_abs_dom p.2)
  have hΓ'_1 : Γ' 1 = canonAbs L α := by simp [Γ']
  have hΓ'_s : ∀ n : ℕ+, Γ' (n + 1) = Γ n := fun n ↦ by
    simp [Γ', pnat_add_one_ne_one n]
  let ΦΓ : ∀ n : ℕ+, (canonDom L (Γ n)).Carrier := fun n ↦
    cDomCast L (hΓ'_s n) (Φ'.1 (n + 1))
  have hΦΓ_dom : ∀ n : ℕ+, (canonDom L (Γ n)).toFun (ΦΓ n) ≈ (canonDom L α).toFun p.1.2 :=
    fun n ↦ by
      let wn : (canonDom L (Γ' (n + 1))).Carrier := Φ'.1 (n + 1)
      change (canonDom L (Γ n)).toFun (cDomCast L (hΓ'_s n) wn) ≈ _
      rw [cDomCast_toFun]
      exact Setoid.trans (Φ'.2 (n + 1) 1) (Setoid.trans hΦ'u'
        (Setoid.trans (Setoid.symm hp_dom) p.2))
  let Φ : (((canonPartialFunFamily L).subseq Γ).domFamily.interiorInter 1).Carrier :=
    ⟨ΦΓ, fun m n ↦ Setoid.trans (hΦΓ_dom m) (Setoid.symm (hΦΓ_dom n))⟩
  have h1_val :
      (canonPartialFun L (Γ' 1)).toFun (Φ'.1 1) = |(canonPartialFun L α).toFun p.1.2| := by
    let v1 : (canonDom L (Γ' 1)).Carrier := Φ'.1 1
    have h1eq : (canonPartialFun L (Γ' 1)).toFun v1 =
        (canonPartialFun L (canonAbs L α)).toFun p.1.1 := by
      rw [← cDomCast_apply L hΓ'_1 v1]
      refine toFun_eq_of_equiv (PartialFun.equiv_refl _) ?_
      change (canonDom L (canonAbs L α)).toFun (cDomCast L hΓ'_1 v1) ≈
        (canonDom L (canonAbs L α)).toFun p.1.1
      rw [cDomCast_toFun]
      exact Setoid.trans (Φ'.2 1 1) (Setoid.trans hΦ'u' (Setoid.symm hp_dom))
    change (canonPartialFun L (Γ' 1)).toFun v1 = _
    rw [h1eq, ← hu_abs_val, pAbs_toFun, hu_eq]
  have htail_sum : HasSum (fun n : ℕ+ ↦ (canonPartialFun L (Γ n)).toFun (Φ.1 n))
      (s' - |(canonPartialFun L α).toFun p.1.2|) := by
    have hsh := (pnat_hasSum_shift_iff 1).mpr hs'_sum
    rw [Finset.sum_range_one, natEquivPNat_zero, h1_val] at hsh
    refine hsh.congr_fun fun n ↦ ?_
    have hn : pnatShift 1 n = n + 1 :=
      PNat.coe_inj.mp (by rw [pnatShift_coe, PNat.add_coe, PNat.one_coe]; omega)
    have hcon : ∀ (m : ℕ+), m = n + 1 →
        (canonPartialFun L (Γ' m)).toFun (Φ'.1 m) =
          (canonPartialFun L (Γ' (n + 1))).toFun (Φ'.1 (n + 1)) := by
      rintro m rfl; rfl
    let wn : (canonDom L (Γ' (n + 1))).Carrier := Φ'.1 (n + 1)
    change (canonPartialFun L (Γ n)).toFun (cDomCast L (hΓ'_s n) wn) = _
    rw [cDomCast_apply]; exact (hcon (pnatShift 1 n) hn).symm
  have hlt_u : s' - |(canonPartialFun L α).toFun p.1.2| < (canonPartialFun L α).toFun p.1.2 := by
    have hα'_val : (canonPartialFun L α').toFun u' =
        |(canonPartialFun L α).toFun p.1.2| + (canonPartialFun L α).toFun p.1.2 := by
      rw [← hp_val, pAdd_toFun, ← hu_abs_val, pAbs_toFun, hu_eq]
    linarith only [hs'_lt, hα'_val]
  exact ⟨Φ, p.1.2, hΦΓ_dom 1, _, htail_sum, hlt_u⟩

private lemma canon_pis7 (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ canonIntegral L (canonSmul L (n : ℝ) (canonCutOne L (canonSmul L (n : ℝ)⁻¹ α))))
      Filter.atTop (nhds (canonIntegral L α)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((canon_finSum_approx_tendsto L α).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3)))
  let i : I := finSum L α N₀
  have happrox : canonIntegral L (canonAbs L (canonSub L α (canonEmbed L i))) < ε / 3 := by
    have hb := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero] at hb
    exact lt_of_le_of_lt (le_abs_self _) hb
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((L.pis7_tendsto i).eventually
      (Metric.ball_mem_nhds (L.integral i) (by positivity : 0 < ε / 3)))
  refine ⟨M, fun n hn ↦ ?_⟩
  have hcut_eq : canonSmul L (n : ℝ) (canonCutOne L (canonSmul L (n : ℝ)⁻¹ α)) =
      canonCutOp L (n : ℝ) α := rfl
  rw [hcut_eq, Real.dist_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : |canonIntegral L (canonCutOp L (n : ℝ) α) -
      canonIntegral L (canonCutOp L (n : ℝ) (canonEmbed L i))| < ε / 3 := by
    rw [← canonIntegral_canonSub]
    exact lt_of_le_of_lt (abs_canonIntegral_le_canonIntegral_abs L _)
      (lt_of_le_of_lt (canonIntegral_abs_cutOp_sub_le L hn_pos α (canonEmbed L i)) happrox)
  have h2 : |canonIntegral L (canonCutOp L (n : ℝ) (canonEmbed L i)) - L.integral i| < ε / 3 := by
    rw [canonIntegral_congr L (canonCutOp_canonEmbed_equiv L hn_pos i), canonIntegral_canonEmbed]
    have hm := hM n hn; rwa [Real.dist_eq] at hm
  have h3 : |L.integral i - canonIntegral L α| < ε / 3 := by
    rw [← canonIntegral_canonEmbed L i, abs_sub_comm, ← canonIntegral_canonSub]
    exact lt_of_le_of_lt (abs_canonIntegral_le_canonIntegral_abs L _) happrox
  have htri := abs_sub_le (canonIntegral L (canonCutOp L (n : ℝ) α))
    (canonIntegral L (canonCutOp L (n : ℝ) (canonEmbed L i))) (canonIntegral L α)
  have htri2 := abs_sub_le (canonIntegral L (canonCutOp L (n : ℝ) (canonEmbed L i)))
    (L.integral i) (canonIntegral L α)
  linarith only [h1, h2, h3, htri, htri2]

private lemma canon_pis8 (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ canonIntegral L
        (canonSmul L (n : ℝ)⁻¹ (canonCutOne L (canonSmul L (n : ℝ) (canonAbs L α)))))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((canon_finSum_approx_tendsto L α).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3)))
  let i : I := finSum L α N₀
  have happrox : canonIntegral L (canonAbs L (canonSub L α (canonEmbed L i))) < ε / 3 := by
    have hb := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero] at hb
    exact lt_of_le_of_lt (le_abs_self _) hb
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((L.pis8_tendsto i).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 2)))
  have hM_lt : L.integral (L.cutOp (M : ℝ)⁻¹ (L.absOp i)) < ε / 2 := by
    have hb := hM M le_rfl
    rw [Real.dist_eq, sub_zero] at hb
    exact lt_of_le_of_lt (le_abs_self _) hb
  refine ⟨M, fun n hn ↦ ?_⟩
  have hcut_eq : canonSmul L (n : ℝ)⁻¹ (canonCutOne L (canonSmul L (n : ℝ) (canonAbs L α))) =
      canonCutOp L (n : ℝ)⁻¹ (canonAbs L α) := by
    rw [canonCutOp_def, inv_inv]
  rw [hcut_eq, Real.dist_eq, sub_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr n.pos)
  have hM_pos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr M.pos)
  have hinv_le : (n : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr M.pos) (Nat.cast_le.mpr hn)
  have hnonneg : 0 ≤ canonIntegral L (canonCutOp L (n : ℝ)⁻¹ (canonAbs L α)) := by
    refine canonIntegral_nonneg_of_isNonneg L fun Φ ↦ ?_
    obtain ⟨p, _, hp_val⟩ := exists_eq_of_le (canonPartialFun_canonCutOp_equiv L hn_pos _).1 Φ
    obtain ⟨u, _, hu_val⟩ := exists_eq_of_le (canonPartialFun_canonAbs_equiv L α).1 p.1.1
    rw [← hp_val, pMinConst_toFun, ← hu_val, pAbs_toFun]
    exact le_min (abs_nonneg _) hn_pos.le
  have hmono : canonIntegral L (canonCutOp L (n : ℝ)⁻¹ (canonAbs L α)) ≤
      canonIntegral L (canonCutOp L (M : ℝ)⁻¹ (canonAbs L α)) := by
    refine canonIntegral_le_of_le L fun q ↦ ?_
    obtain ⟨p₁, hp₁_dom, hp₁_val⟩ :=
      exists_eq_of_le (canonPartialFun_canonCutOp_equiv L hn_pos _).1 q.1.1
    obtain ⟨p₂, hp₂_dom, hp₂_val⟩ :=
      exists_eq_of_le (canonPartialFun_canonCutOp_equiv L hM_pos _).1 q.1.2
    have heq : (canonPartialFun L (canonAbs L α)).toFun p₁.1.1 =
        (canonPartialFun L (canonAbs L α)).toFun p₂.1.1 :=
      toFun_eq_of_equiv (PartialFun.equiv_refl _)
        (Setoid.trans hp₁_dom (Setoid.trans q.2 (Setoid.symm hp₂_dom)))
    rw [← hp₁_val, ← hp₂_val, pMinConst_toFun, pMinConst_toFun, heq]
    exact min_le_min le_rfl hinv_le
  have hdiff : canonIntegral L (canonCutOp L (M : ℝ)⁻¹ (canonAbs L α)) -
      canonIntegral L (canonCutOp L (M : ℝ)⁻¹ (canonAbs L (canonEmbed L i))) < ε / 3 := by
    have h1 := le_trans (le_abs_self _) (abs_canonIntegral_le_canonIntegral_abs L
      (canonSub L (canonCutOp L (M : ℝ)⁻¹ (canonAbs L α))
        (canonCutOp L (M : ℝ)⁻¹ (canonAbs L (canonEmbed L i)))))
    rw [canonIntegral_canonSub] at h1
    exact lt_of_le_of_lt (le_trans h1
      (le_trans (canonIntegral_abs_cutOp_sub_le L hM_pos (canonAbs L α)
          (canonAbs L (canonEmbed L i)))
        (canonIntegral_abs_abs_sub_le L α (canonEmbed L i)))) happrox
  have hEmbed_eq : canonIntegral L (canonCutOp L (M : ℝ)⁻¹ (canonAbs L (canonEmbed L i))) =
      L.integral (L.cutOp (M : ℝ)⁻¹ (L.absOp i)) := by
    have heqv : canonCutOp L (M : ℝ)⁻¹ (canonAbs L (canonEmbed L i)) ≈
        canonEmbed L (L.cutOp (M : ℝ)⁻¹ (L.absOp i)) :=
      Setoid.trans (canonCutOp_congr L (M : ℝ)⁻¹ (Setoid.symm (canonEmbed_absOp_equiv L i)))
        (canonCutOp_canonEmbed_equiv L hM_pos (L.absOp i))
    rw [canonIntegral_congr L heqv, canonIntegral_canonEmbed]
  rw [abs_of_nonneg hnonneg]
  linarith only [hmono, hdiff, hEmbed_eq, hM_lt, hε]

/-- Theorem (`thm: pre-2.18`): for any pre-integration space `L = (X, I, Λ, ∫)`, the canonical
representations `(X, CanonRep L, canonPartialFunFamily L, canonIntegral L)` form a
pre-integration space. -/
noncomputable def canonPreIntegrationSpace (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    @PreIntegrationSpace.{uᵢ, u, v} X (CanonRep L) _ _ (canonSetoid L) _ where
  family := canonPartialFunFamily L
  isSE := canonPartialFunFamily_isStronglyExtensional L
  isSet := canonPartialFunFamily_isPartialFunSet L
  smulOp := canonSmul L
  addOp := canonAdd L
  absOp := canonAbs L
  cutOneOp := canonCutOne L
  integral := canonIntegral L
  integral_congr h := canonIntegral_congr L h
  pis1_fun α a := PartialFun.equiv_symm (canonPartialFun_canonSmul_equiv L a α)
  pis1_int α a := canonIntegral_canonSmul L a α
  pis2_fun α β := PartialFun.equiv_symm (canonPartialFun_canonAdd_equiv L α β)
  pis2_int α β := canonIntegral_canonAdd L α β
  pis3 α := PartialFun.equiv_symm (canonPartialFun_canonAbs_equiv L α)
  pis4 α := PartialFun.equiv_symm (canonPartialFun_canonCutOne_equiv L α)
  pis5 := by exact canon_pis5 L
  pis6 := ⟨canonEmbed L (Classical.choose L.pis6),
    by rw [canonIntegral_canonEmbed]; exact Classical.choose_spec L.pis6⟩
  pis7 := by exact canon_pis7 L
  pis8 := by exact canon_pis8 L

@[simp] lemma canonPreIntegrationSpace_family (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPreIntegrationSpace L).family = canonPartialFunFamily L := rfl

@[simp] lemma canonPreIntegrationSpace_integral (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPreIntegrationSpace L).integral = canonIntegral L := rfl

@[simp] lemma canonPreIntegrationSpace_smulOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPreIntegrationSpace L).smulOp = canonSmul L := rfl

@[simp] lemma canonPreIntegrationSpace_addOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPreIntegrationSpace L).addOp = canonAdd L := rfl

@[simp] lemma canonPreIntegrationSpace_absOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPreIntegrationSpace L).absOp = canonAbs L := rfl

@[simp] lemma canonPreIntegrationSpace_cutOneOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPreIntegrationSpace L).cutOneOp = canonCutOne L := rfl

/-- Formalization Note 3 transfer lemma: if `L` fails `PreIntegrationSpace.UnrepairedPIS5`, then
`canonPreIntegrationSpace L` also fails `PreIntegrationSpace.UnrepairedPIS5`. -/
theorem canon_not_unrepairedPIS5_of_not (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (h : ¬ L.UnrepairedPIS5) : ¬ (canonPreIntegrationSpace L).UnrepairedPIS5 := by
  intro hcanon
  apply h
  rw [PreIntegrationSpace.unrepairedPIS5_iff] at hcanon ⊢
  intro i κ l hl hlt
  have hl' : HasSeriesSum (fun n : ℕ+ ↦ canonIntegral L (canonEmbed L (κ n))) l :=
    hl.congr_fun fun n ↦ canonIntegral_canonEmbed L (κ n)
  have hlt' : l < canonIntegral L (canonEmbed L i) := by
    rwa [canonIntegral_canonEmbed]
  obtain ⟨Φ, u, hΦu, s, hs_sum, hs_lt⟩ :=
    hcanon (canonEmbed L i) (fun n ↦ canonEmbed L (κ n)) l hl' hlt'
  have hκ_pt : ∀ n : ℕ+, ∃ v : (L.family.domFamily.subset (κ n)).Carrier,
      (L.family.domFamily.subset (κ n)).toFun v ≈ (canonDom L (canonEmbed L (κ n))).toFun (Φ.1 n) ∧
      L.family.apply (κ n) v = (canonPartialFun L (canonEmbed L (κ n))).toFun (Φ.1 n) := fun n ↦
    exists_eq_of_le (canonPartialFun_canonEmbed_equiv L (κ n)).1 (Φ.1 n)
  obtain ⟨u', hu'_dom, hu'_val⟩ := exists_eq_of_le (canonPartialFun_canonEmbed_equiv L i).1 u
  let Ψ : ((L.family.subseq κ).domFamily.interiorInter 1).Carrier :=
    ⟨fun n ↦ Classical.choose (hκ_pt n), fun m n ↦
      Setoid.trans (Classical.choose_spec (hκ_pt m)).1
        (Setoid.trans (Φ.2 m n) (Setoid.symm (Classical.choose_spec (hκ_pt n)).1))⟩
  have hΨu' : ((L.family.subseq κ).domFamily.interiorInter 1).toFun Ψ ≈
      (L.family.domFamily.subset i).toFun u' :=
    Setoid.trans (Classical.choose_spec (hκ_pt 1)).1
      (Setoid.trans hΦu (Setoid.symm hu'_dom))
  refine ⟨Ψ, u', hΨu', s, hs_sum.congr_fun fun n ↦ ?_, ?_⟩
  · change L.family.apply (κ n) (Classical.choose (hκ_pt n)) =
      (canonPartialFun L (canonEmbed L (κ n))).toFun (Φ.1 n)
    exact (Classical.choose_spec (hκ_pt n)).2
  · change s < (L.partialFun i).toFun u'
    rw [hu'_val]; exact hs_lt

end CanonPreIntegrationSpace

section Fin2CanonCounterexample

/-- Local equality setoid on `Fin 2` for the canonical `(PIS_5)` counterexample. -/
local instance instSetoidFin2Canon : Setoid (Fin 2) := eqSetoid (Fin 2)
/-- Local detachable inequality on `Fin 2` for the canonical `(PIS_5)` counterexample. -/
local instance instInequalityFin2Canon : Inequality (Fin 2) := detachableInequality (Fin 2)
/-- Local equality setoid on `SetoidHom (Fin 2) Bool` for the canonical `(PIS_5)` counterexample. -/
local instance instSetoidFin2BoolHomCanon : Setoid (SetoidHom (Fin 2) Bool) :=
  eqSetoid (SetoidHom (Fin 2) Bool)
/-- Local simple-function index setoid over `fin2CountingPreMeasure`. -/
noncomputable local instance instSetoidFin2SimpleFunCanon :
    Setoid (SimpleFun (SetoidHom (Fin 2) Bool)) :=
  simpleIndexSetoid fin2CountingPreMeasure.family

/-- Formalization Note 3 counterexample: over `simplePreIntegrationSpace fin2CountingPreMeasure`,
the canonical extension `canonPreIntegrationSpace` fails the literal unrepaired condition
`PreIntegrationSpace.UnrepairedPIS5`. -/
theorem canon_unrepaired_pis5_false :
    ¬ @PreIntegrationSpace.UnrepairedPIS5 (Fin 2)
        (CanonRep (simplePreIntegrationSpace fin2CountingPreMeasure)) _ _
        (canonSetoid (simplePreIntegrationSpace fin2CountingPreMeasure)) _
        (canonPreIntegrationSpace (simplePreIntegrationSpace fin2CountingPreMeasure)) :=
  canon_not_unrepairedPIS5_of_not (simplePreIntegrationSpace fin2CountingPreMeasure)
    simple_unrepaired_pis5_false

end Fin2CanonCounterexample

end Papers.arxiv_2207_08684.BishopMeasure

