module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Categorical 3-Point Interactions and Dyadic/Triadic Distributions

This module develops the foundational definitions and structural lemmas for Section 4.3 (Table 4)
of `infoPaper_for_arxiv.tex` (Abel Jansma, *"Higher-Order Interactions and Their Duals Reveal
Synergy and Logical Dependence beyond Shannon-Information"*, `arXiv:2205.04440v2`,
*Entropy* 2023):

- **Categorical 3-point interactions and antisymmetry**: `catInteraction3`, conditional
  representation `catInteraction3_cond`, antisymmetry under coordinate-value swaps
  (`catInteraction3_swap_fst`, `catInteraction3_swap_snd`, `catInteraction3_swap_thd`), vanishing
  of the unrestricted sum `sum_catInteraction3_unrestricted_eq_zero`, and the symmetrized
  216-term sum `symCatInteraction3` over ordered pairs `x₀ < x₁`, `y₀ < y₁`, `z₀ < z₁`.
- **Dyadic and triadic distributions on `Fin 3 → Fin 4`**: binary bit decomposition `fin4ToBits`,
  support predicates and 8-element support finsets (`isDyadicState`, `dyadicSupportFinset`,
  `isTriadicState`, `triadicSupportFinset`), noiseless distributions `dyadicPMF` and `triadicPMF`,
  and `ε`-regularized noisy distributions `noisyDyadicPMF` and `noisyTriadicPMF`.

## Main declarations

- `Papers.«arxiv-2205.04440».catInteraction3`, `Papers.«arxiv-2205.04440».catInteraction3_def`,
  `Papers.«arxiv-2205.04440».condRestZero`, `Papers.«arxiv-2205.04440».condRestZero_def`,
  `Papers.«arxiv-2205.04440».catInteraction3_cond`,
  `Papers.«arxiv-2205.04440».catInteraction3_swap_fst`,
  `Papers.«arxiv-2205.04440».catInteraction3_swap_snd`,
  `Papers.«arxiv-2205.04440».catInteraction3_swap_thd`,
  `Papers.«arxiv-2205.04440».sum_catInteraction3_unrestricted_eq_zero`,
  `Papers.«arxiv-2205.04440».symCatInteraction3`,
  `Papers.«arxiv-2205.04440».symCatInteraction3_def`,
  `Papers.«arxiv-2205.04440».card_orderedTriples_fin4`.
- `Papers.«arxiv-2205.04440».fin4ToBits`, `Papers.«arxiv-2205.04440».fin4ToBits_def`,
  `Papers.«arxiv-2205.04440».isDyadicState`, `Papers.«arxiv-2205.04440».isDyadicState_def`,
  `Papers.«arxiv-2205.04440».dyadicSupportFinset`,
  `Papers.«arxiv-2205.04440».dyadicSupportFinset_def`,
  `Papers.«arxiv-2205.04440».dyadicSupportFinset_eq`,
  `Papers.«arxiv-2205.04440».dyadicSupportFinset_card`,
  `Papers.«arxiv-2205.04440».isTriadicState`, `Papers.«arxiv-2205.04440».isTriadicState_def`,
  `Papers.«arxiv-2205.04440».triadicSupportFinset`,
  `Papers.«arxiv-2205.04440».triadicSupportFinset_def`,
  `Papers.«arxiv-2205.04440».triadicSupportFinset_eq`,
  `Papers.«arxiv-2205.04440».triadicSupportFinset_card`,
  `Papers.«arxiv-2205.04440».dyadicPMF`, `Papers.«arxiv-2205.04440».triadicPMF`,
  `Papers.«arxiv-2205.04440».noisyDyadicPMF`, `Papers.«arxiv-2205.04440».noisyTriadicPMF`.

## Source correspondence

In `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`, *Entropy* 2023):
- Section 4.3: `catInteraction3`, `catInteraction3_def`, `catInteraction3_cond`,
  `catInteraction3_swap_fst`, `catInteraction3_swap_snd`, `catInteraction3_swap_thd`,
  `sum_catInteraction3_unrestricted_eq_zero`, `symCatInteraction3`, `symCatInteraction3_def`.
- Section 4.3, Table 4: `fin4ToBits`, `isDyadicState`, `dyadicSupportFinset`,
  `dyadicSupportFinset_eq`, `isTriadicState`, `triadicSupportFinset`, `triadicSupportFinset_eq`,
  `dyadicPMF`, `triadicPMF`, `noisyDyadicPMF`, `noisyTriadicPMF`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset

namespace Papers.arxiv_2205_04440

/-! ### 1. Categorical 3-point interactions and antisymmetry -/

section CategoricalInteraction3

/-- Categorical 3-point model-free interaction on a product state space `ι → α` with baseline
value `0 : α`, given by the 8-term log-ratio with remaining variables `m ∉ {i, j, k}` fixed to
`0`. -/
def catInteraction3 {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j k : ι) (x₀ x₁ y₀ y₁ z₀ z₁ : α) : ℝ :=
  let st (a b c : α) : ι → α :=
    Function.update (Function.update (Function.update (fun _ : ι ↦ (0 : α)) k c) j b) i a
  Real.log
    (((p (st x₁ y₁ z₁)).toReal * (p (st x₁ y₀ z₀)).toReal *
        (p (st x₀ y₁ z₀)).toReal * (p (st x₀ y₀ z₁)).toReal) /
      ((p (st x₀ y₀ z₀)).toReal * (p (st x₀ y₁ z₁)).toReal *
        (p (st x₁ y₀ z₁)).toReal * (p (st x₁ y₁ z₀)).toReal))

/-- Definitional unfolding of `catInteraction3`. -/
theorem catInteraction3_def {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j k : ι) (x₀ x₁ y₀ y₁ z₀ z₁ : α) :
    catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁ =
      Real.log
        (((p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₁)).toReal *
          (p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₁)).toReal *
          (p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₀)).toReal *
          (p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₀)).toReal) /
         ((p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₀)).toReal *
          (p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₀)).toReal *
          (p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₁)).toReal *
          (p (Function.update (Function.update (Function.update
            (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₁)).toReal)) :=
  rfl

/-- Conditional distribution obtained by conditioning `p : PMF (ι → α)` on setting all
coordinates outside `τ` to `0`, given positivity at the all-zero state. -/
def condRestZero {ι α : Type*} [Zero α] (p : PMF (ι → α)) (τ : Finset ι)
    (h0 : 0 < (p (fun _ ↦ 0)).toReal) : PMF (ι → α) :=
  p.filter {x : ι → α | ∀ m ∉ τ, x m = 0}
    ⟨fun _ ↦ 0, fun _ _ ↦ rfl,
      (PMF.mem_support_iff p _).2 (ENNReal.toReal_pos_iff.1 h0).1.ne'⟩

/-- Definitional unfolding of `condRestZero`. -/
theorem condRestZero_def {ι α : Type*} [Zero α] (p : PMF (ι → α)) (τ : Finset ι)
    (h0 : 0 < (p (fun _ ↦ 0)).toReal) :
    condRestZero p τ h0 =
      p.filter {x : ι → α | ∀ m ∉ τ, x m = 0}
        ⟨fun _ ↦ 0, fun _ _ ↦ rfl,
          (PMF.mem_support_iff p _).2 (ENNReal.toReal_pos_iff.1 h0).1.ne'⟩ :=
  rfl

private lemma condRestZero_toReal_mul {ι α : Type*} [Zero α] (p : PMF (ι → α)) (τ : Finset ι)
    (h0 : 0 < (p (fun _ ↦ 0)).toReal) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : ι → α, (∀ m ∉ τ, x m = 0) →
        (condRestZero p τ h0 x).toReal = (p x).toReal * c := by
  classical
  let s : Set (ι → α) := {y | ∀ m ∉ τ, y m = 0}
  let Z : ENNReal := ∑' y, s.indicator p y
  have hZ0 : Z ≠ 0 := by
    intro hZ
    have hzero : s.indicator p (fun _ ↦ 0) = 0 := tsum_eq_zero_iff.1 hZ _
    have hmem : (fun _ : ι ↦ (0 : α)) ∈ s := fun _ _ ↦ rfl
    rw [Set.indicator_of_mem hmem] at hzero
    exact (ENNReal.toReal_pos_iff.1 h0).1.ne' hzero
  have hZtop : Z ≠ ⊤ := p.tsum_coe_indicator_ne_top s
  have hinv0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZtop
  have hinvtop : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ0
  refine ⟨(Z⁻¹).toReal, ENNReal.toReal_pos hinv0 hinvtop, fun x hx ↦ ?_⟩
  rw [condRestZero_def, PMF.filter_apply]
  change (s.indicator p x * Z⁻¹).toReal = (p x).toReal * (Z⁻¹).toReal
  rw [Set.indicator_of_mem hx, ENNReal.toReal_mul]

/-- Conditional probability 8-term log-ratio formula for `catInteraction3`. -/
theorem catInteraction3_cond {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j k : ι) (x₀ x₁ y₀ y₁ z₀ z₁ : α) (h0 : 0 < (p (fun _ ↦ 0)).toReal) :
    let q := condRestZero p {i, j, k} h0
    let st (a b c : α) : ι → α :=
      Function.update (Function.update (Function.update (fun _ : ι ↦ (0 : α)) k c) j b) i a
    catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁ =
      Real.log
        (((q (st x₁ y₁ z₁)).toReal / (q (st x₀ y₀ z₀)).toReal) *
          ((q (st x₁ y₀ z₀)).toReal / (q (st x₀ y₁ z₁)).toReal) *
          ((q (st x₀ y₁ z₀)).toReal / (q (st x₁ y₀ z₁)).toReal) *
          ((q (st x₀ y₀ z₁)).toReal / (q (st x₁ y₁ z₀)).toReal)) := by
  intro q st
  obtain ⟨c, hc, hq⟩ := condRestZero_toReal_mul p {i, j, k} h0
  have hrest : ∀ a b c' : α, ∀ m ∉ ({i, j, k} : Finset ι), st a b c' m = 0 := by
    intro a b c' m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [st, hm.1, hm.2.1, hm.2.2]
  rw [catInteraction3_def]
  change Real.log _ =
    Real.log
      (((q (st x₁ y₁ z₁)).toReal / (q (st x₀ y₀ z₀)).toReal) *
        ((q (st x₁ y₀ z₀)).toReal / (q (st x₀ y₁ z₁)).toReal) *
        ((q (st x₀ y₁ z₀)).toReal / (q (st x₁ y₀ z₁)).toReal) *
        ((q (st x₀ y₀ z₁)).toReal / (q (st x₁ y₁ z₀)).toReal))
  rw [hq _ (hrest x₁ y₁ z₁), hq _ (hrest x₀ y₀ z₀), hq _ (hrest x₁ y₀ z₀),
    hq _ (hrest x₀ y₁ z₁), hq _ (hrest x₀ y₁ z₀), hq _ (hrest x₁ y₀ z₁),
    hq _ (hrest x₀ y₀ z₁), hq _ (hrest x₁ y₁ z₀),
    mul_div_mul_right _ _ hc.ne', mul_div_mul_right _ _ hc.ne',
    mul_div_mul_right _ _ hc.ne', mul_div_mul_right _ _ hc.ne']
  congr 1
  ring

private lemma log_four_prod_div_swap {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (hc : c₁ * c₂ * c₃ * c₄ = b₁ * b₂ * b₃ * b₄)
    (hd : d₁ * d₂ * d₃ * d₄ = a₁ * a₂ * a₃ * a₄) :
    Real.log ((a₁ * a₂ * a₃ * a₄) / (b₁ * b₂ * b₃ * b₄)) =
      -Real.log ((c₁ * c₂ * c₃ * c₄) / (d₁ * d₂ * d₃ * d₄)) := by
  have ha : 0 < a₁ * a₂ * a₃ * a₄ := mul_pos (mul_pos (mul_pos ha₁ ha₂) ha₃) ha₄
  have hb : 0 < b₁ * b₂ * b₃ * b₄ := mul_pos (mul_pos (mul_pos hb₁ hb₂) hb₃) hb₄
  rw [hc, hd, Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
  ring

/-- Antisymmetry of `catInteraction3` under swapping `x₀` and `x₁`. -/
theorem catInteraction3_swap_fst {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j k : ι) (x₀ x₁ y₀ y₁ z₀ z₁ : α)
    (h111 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₁)).toReal)
    (h100 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₁)).toReal)
    (h010 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₀)).toReal)
    (h001 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₀)).toReal)
    (h000 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₀)).toReal)
    (h011 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₀)).toReal)
    (h101 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₁)).toReal)
    (h110 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₁)).toReal) :
    catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁ =
      -catInteraction3 p i j k x₁ x₀ y₀ y₁ z₀ z₁ := by
  rw [catInteraction3_def, catInteraction3_def]
  exact log_four_prod_div_swap h111 h100 h010 h001 h000 h011 h101 h110 (by ring) (by ring)

/-- Antisymmetry of `catInteraction3` under swapping `y₀` and `y₁`. -/
theorem catInteraction3_swap_snd {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j k : ι) (x₀ x₁ y₀ y₁ z₀ z₁ : α)
    (h111 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₁)).toReal)
    (h100 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₁)).toReal)
    (h010 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₀)).toReal)
    (h001 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₀)).toReal)
    (h000 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₀)).toReal)
    (h011 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₀)).toReal)
    (h101 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₁)).toReal)
    (h110 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₁)).toReal) :
    catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁ =
      -catInteraction3 p i j k x₀ x₁ y₁ y₀ z₀ z₁ := by
  rw [catInteraction3_def, catInteraction3_def]
  exact log_four_prod_div_swap h111 h100 h010 h001 h000 h011 h101 h110 (by ring) (by ring)

/-- Antisymmetry of `catInteraction3` under swapping `z₀` and `z₁`. -/
theorem catInteraction3_swap_thd {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j k : ι) (x₀ x₁ y₀ y₁ z₀ z₁ : α)
    (h111 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₁)).toReal)
    (h100 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₁)).toReal)
    (h010 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₀)).toReal)
    (h001 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₀)).toReal)
    (h000 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₀) i x₀)).toReal)
    (h011 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₁) i x₀)).toReal)
    (h101 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₁) j y₀) i x₁)).toReal)
    (h110 : 0 < (p (Function.update (Function.update (Function.update
      (fun _ : ι ↦ (0 : α)) k z₀) j y₁) i x₁)).toReal) :
    catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁ =
      -catInteraction3 p i j k x₀ x₁ y₀ y₁ z₁ z₀ := by
  rw [catInteraction3_def, catInteraction3_def]
  exact log_four_prod_div_swap h111 h100 h010 h001 h000 h011 h101 h110 (by ring) (by ring)

/-- Summing `catInteraction3` over all unrestricted endpoint tuples `(x₀, x₁, y₀, y₁, z₀, z₁)`
vanishes identically under positivity. -/
theorem sum_catInteraction3_unrestricted_eq_zero {ι α : Type*} [DecidableEq ι] [Fintype α]
    [Zero α] (p : PMF (ι → α)) (i j k : ι) (hp : ∀ s : ι → α, 0 < (p s).toReal) :
    ∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : α, ∑ y₁ : α, ∑ z₀ : α, ∑ z₁ : α,
      catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁ = 0 := by
  have hinner : ∀ x₀ x₁ y₀ y₁ : α,
      (∑ z₀ : α, ∑ z₁ : α, catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁) = 0 := by
    intro x₀ x₁ y₀ y₁
    have hneg :
        (∑ z₀ : α, ∑ z₁ : α, catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁) =
          -(∑ z₀ : α, ∑ z₁ : α, catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁) := by
      calc
        (∑ z₀ : α, ∑ z₁ : α, catInteraction3 p i j k x₀ x₁ y₀ y₁ z₀ z₁)
          = ∑ z₀ : α, ∑ z₁ : α, -catInteraction3 p i j k x₀ x₁ y₀ y₁ z₁ z₀ :=
            Finset.sum_congr rfl fun z₀ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
              catInteraction3_swap_thd p i j k x₀ x₁ y₀ y₁ z₀ z₁
                (hp _) (hp _) (hp _) (hp _) (hp _) (hp _) (hp _) (hp _)
        _ = -(∑ z₀ : α, ∑ z₁ : α, catInteraction3 p i j k x₀ x₁ y₀ y₁ z₁ z₀) := by
            simp_rw [Finset.sum_neg_distrib]
        _ = -(∑ z₁ : α, ∑ z₀ : α, catInteraction3 p i j k x₀ x₁ y₀ y₁ z₁ z₀) := by
            rw [Finset.sum_comm]
    linarith
  simp_rw [hinner, Finset.sum_const_zero]

/-- Symmetrized categorical 3-point interaction on `Fin 3 → Fin 4`, summing
`catInteraction3 p 0 1 2 x₀ x₁ y₀ y₁ z₀ z₁` over all ordered pairs `x₀ < x₁`, `y₀ < y₁`,
`z₀ < z₁`. -/
def symCatInteraction3 (p : PMF (Fin 3 → Fin 4)) : ℝ :=
  ∑ x₀ : Fin 4, ∑ x₁ ∈ Finset.Ioi x₀,
    ∑ y₀ : Fin 4, ∑ y₁ ∈ Finset.Ioi y₀,
      ∑ z₀ : Fin 4, ∑ z₁ ∈ Finset.Ioi z₀,
        catInteraction3 p 0 1 2 x₀ x₁ y₀ y₁ z₀ z₁

/-- Definitional unfolding of `symCatInteraction3`. -/
theorem symCatInteraction3_def (p : PMF (Fin 3 → Fin 4)) :
    symCatInteraction3 p =
      ∑ x₀ : Fin 4, ∑ x₁ ∈ Finset.Ioi x₀,
        ∑ y₀ : Fin 4, ∑ y₁ ∈ Finset.Ioi y₀,
          ∑ z₀ : Fin 4, ∑ z₁ ∈ Finset.Ioi z₀,
            catInteraction3 p 0 1 2 x₀ x₁ y₀ y₁ z₀ z₁ :=
  rfl

/-- There are `6^3 = 216` ordered endpoint triples `(x₀ < x₁, y₀ < y₁, z₀ < z₁)` in `Fin 4`. -/
theorem card_orderedTriples_fin4 :
    (∑ x₀ : Fin 4, ∑ _x₁ ∈ Finset.Ioi x₀,
      ∑ y₀ : Fin 4, ∑ _y₁ ∈ Finset.Ioi y₀,
        ∑ z₀ : Fin 4, (Finset.Ioi z₀).card) = 216 := by
  decide

end CategoricalInteraction3

/-! ### 2. Dyadic and triadic distributions on `Fin 3 → Fin 4` -/

section DyadicTriadicDistributions

/-- Binary bit decomposition of `Fin 4`:
`0 ↦ (false, false)`, `1 ↦ (false, true)`, `2 ↦ (true, false)`, `3 ↦ (true, true)`. -/
def fin4ToBits (a : Fin 4) : Bool × Bool :=
  (decide (a.val / 2 = 1), decide (a.val % 2 = 1))

/-- Definitional unfolding of `fin4ToBits`. -/
theorem fin4ToBits_def (a : Fin 4) :
    fin4ToBits a = (decide (a.val / 2 = 1), decide (a.val % 2 = 1)) :=
  rfl

@[simp] theorem fin4ToBits_zero : fin4ToBits 0 = (false, false) := rfl
@[simp] theorem fin4ToBits_one : fin4ToBits 1 = (false, true) := rfl
@[simp] theorem fin4ToBits_two : fin4ToBits 2 = (true, false) := rfl
@[simp] theorem fin4ToBits_three : fin4ToBits 3 = (true, true) := rfl

/-- Inverse map from `Bool × Bool` to `Fin 4`. -/
def bitsToFin4 (b : Bool × Bool) : Fin 4 :=
  ⟨(if b.1 then 2 else 0) + (if b.2 then 1 else 0), by cases b.1 <;> cases b.2 <;> decide⟩

/-- Definitional unfolding of `bitsToFin4`. -/
theorem bitsToFin4_def (b : Bool × Bool) :
    bitsToFin4 b =
      ⟨(if b.1 then 2 else 0) + (if b.2 then 1 else 0), by cases b.1 <;> cases b.2 <;> decide⟩ :=
  rfl

/-- Boolean predicate characterizing the 8 legal states of the dyadic distribution on
`Fin 3 → Fin 4` via the pairwise bit rules `X₀ = Y₁ ∧ Y₀ = Z₁ ∧ Z₀ = X₁`. -/
def isDyadicState (x : Fin 3 → Fin 4) : Bool :=
  let bx := fin4ToBits (x 0)
  let by_ := fin4ToBits (x 1)
  let bz := fin4ToBits (x 2)
  (bx.1 == by_.2) && (by_.1 == bz.2) && (bz.1 == bx.2)

/-- Definitional unfolding of `isDyadicState`. -/
theorem isDyadicState_def (x : Fin 3 → Fin 4) :
    isDyadicState x =
      ((fin4ToBits (x 0)).1 == (fin4ToBits (x 1)).2 &&
        ((fin4ToBits (x 1)).1 == (fin4ToBits (x 2)).2) &&
        ((fin4ToBits (x 2)).1 == (fin4ToBits (x 0)).2)) :=
  rfl

/-- The 8-element support finset of the dyadic distribution on `Fin 3 → Fin 4`. -/
def dyadicSupportFinset : Finset (Fin 3 → Fin 4) :=
  Finset.univ.filter fun x ↦ isDyadicState x = true

/-- Definitional unfolding of `dyadicSupportFinset`. -/
theorem dyadicSupportFinset_def :
    dyadicSupportFinset = Finset.univ.filter fun x ↦ isDyadicState x = true :=
  rfl

/-- Explicit enumeration of `dyadicSupportFinset`. -/
theorem dyadicSupportFinset_eq :
    dyadicSupportFinset =
      {![0, 0, 0], ![0, 2, 1], ![1, 0, 2], ![1, 2, 3],
       ![2, 1, 0], ![2, 3, 1], ![3, 1, 2], ![3, 3, 3]} := by
  decide

@[simp]
theorem mem_dyadicSupportFinset {x : Fin 3 → Fin 4} :
    x ∈ dyadicSupportFinset ↔ isDyadicState x = true := by
  simp [dyadicSupportFinset_def]

/-- Cardinality of `dyadicSupportFinset`. -/
theorem dyadicSupportFinset_card : dyadicSupportFinset.card = 8 := by decide

/-- Boolean predicate characterizing the 8 legal states of the triadic distribution on
`Fin 3 → Fin 4` via the triplet bit rules
`(X₀ != (Y₀ != Z₀)) == false ∧ X₁ == Y₁ ∧ Y₁ == Z₁`. -/
def isTriadicState (x : Fin 3 → Fin 4) : Bool :=
  let bx := fin4ToBits (x 0)
  let by_ := fin4ToBits (x 1)
  let bz := fin4ToBits (x 2)
  ((bx.1 != (by_.1 != bz.1)) == false) && (bx.2 == by_.2) && (by_.2 == bz.2)

/-- Definitional unfolding of `isTriadicState`. -/
theorem isTriadicState_def (x : Fin 3 → Fin 4) :
    isTriadicState x =
      ((((fin4ToBits (x 0)).1 != ((fin4ToBits (x 1)).1 != (fin4ToBits (x 2)).1)) == false) &&
        ((fin4ToBits (x 0)).2 == (fin4ToBits (x 1)).2) &&
        ((fin4ToBits (x 1)).2 == (fin4ToBits (x 2)).2)) :=
  rfl

/-- The 8-element support finset of the triadic distribution on `Fin 3 → Fin 4`. -/
def triadicSupportFinset : Finset (Fin 3 → Fin 4) :=
  Finset.univ.filter fun x ↦ isTriadicState x = true

/-- Definitional unfolding of `triadicSupportFinset`. -/
theorem triadicSupportFinset_def :
    triadicSupportFinset = Finset.univ.filter fun x ↦ isTriadicState x = true :=
  rfl

/-- Explicit enumeration of `triadicSupportFinset`. -/
theorem triadicSupportFinset_eq :
    triadicSupportFinset =
      {![0, 0, 0], ![1, 1, 1], ![0, 2, 2], ![1, 3, 3],
       ![2, 0, 2], ![3, 1, 3], ![2, 2, 0], ![3, 3, 1]} := by
  decide

@[simp]
theorem mem_triadicSupportFinset {x : Fin 3 → Fin 4} :
    x ∈ triadicSupportFinset ↔ isTriadicState x = true := by
  simp [triadicSupportFinset_def]

/-- Cardinality of `triadicSupportFinset`. -/
theorem triadicSupportFinset_card : triadicSupportFinset.card = 8 := by decide

theorem uniformEight_sum_eq_one (legal : (Fin 3 → Fin 4) → Bool)
    (hcard : (Finset.univ.filter fun x ↦ legal x = true).card = 8) :
    (∑ x : Fin 3 → Fin 4, if legal x then (1 / 8 : ℝ≥0∞) else 0) = 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem noisyEight_sum_eq_one (legal : (Fin 3 → Fin 4) → Bool)
    (hcard : (Finset.univ.filter fun x ↦ legal x = true).card = 8)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) :
    (∑ x : Fin 3 → Fin 4, ENNReal.ofReal (if legal x then (1 - 56 * ε) / 8 else ε)) = 1 := by
  have hp_nn : 0 ≤ (1 - 56 * ε) / 8 := by linarith
  have h_nn : ∀ x : Fin 3 → Fin 4,
      0 ≤ (if legal x then (1 - 56 * ε) / 8 else ε) := fun x ↦ by
    split_ifs <;> assumption
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ h_nn x)]
  have hsplit :
      (∑ x : Fin 3 → Fin 4, if legal x then (1 - 56 * ε) / 8 else ε) =
        (∑ _x ∈ Finset.univ.filter (fun x ↦ legal x = true), (1 - 56 * ε) / 8) +
          ∑ _x ∈ Finset.univ.filter (fun x ↦ ¬ legal x = true), ε := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ legal x = true)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_left (Finset.mem_filter.mp hx).2]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_right (Finset.mem_filter.mp hx).2]
  have hcomp_card :
      (Finset.univ.filter (fun x : Fin 3 → Fin 4 ↦ ¬ legal x = true)).card = 56 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 → Fin 4))) (p := fun x ↦ legal x = true)
    have huniv : (Finset.univ : Finset (Fin 3 → Fin 4)).card = 64 := by decide
    omega
  rw [hsplit, Finset.sum_const, hcard, Finset.sum_const, hcomp_card,
    nsmul_eq_mul, nsmul_eq_mul]
  have hsum1 : ((8 : ℕ) : ℝ) * ((1 - 56 * ε) / 8) + ((56 : ℕ) : ℝ) * ε = 1 := by
    norm_num
    ring
  rw [hsum1, ENNReal.ofReal_one]

/-- Noiseless dyadic probability mass function on `Fin 3 → Fin 4` (uniform `1 / 8` on the 8 legal
dyadic states and `0` elsewhere). -/
def dyadicPMF : PMF (Fin 3 → Fin 4) :=
  PMF.ofFintype (fun x ↦ if isDyadicState x then (1 / 8 : ℝ≥0∞) else 0)
    (uniformEight_sum_eq_one isDyadicState dyadicSupportFinset_card)

@[simp, grind =]
theorem dyadicPMF_apply (x : Fin 3 → Fin 4) :
    dyadicPMF x = if isDyadicState x then 1 / 8 else 0 := rfl

@[grind =]
theorem dyadicPMF_toReal (x : Fin 3 → Fin 4) :
    (dyadicPMF x).toReal = if isDyadicState x then 1 / 8 else 0 := by
  rw [dyadicPMF_apply]
  split_ifs <;> simp

/-- Noiseless triadic probability mass function on `Fin 3 → Fin 4` (uniform `1 / 8` on the 8 legal
triadic states and `0` elsewhere). -/
def triadicPMF : PMF (Fin 3 → Fin 4) :=
  PMF.ofFintype (fun x ↦ if isTriadicState x then (1 / 8 : ℝ≥0∞) else 0)
    (uniformEight_sum_eq_one isTriadicState triadicSupportFinset_card)

@[simp, grind =]
theorem triadicPMF_apply (x : Fin 3 → Fin 4) :
    triadicPMF x = if isTriadicState x then 1 / 8 else 0 := rfl

@[grind =]
theorem triadicPMF_toReal (x : Fin 3 → Fin 4) :
    (triadicPMF x).toReal = if isTriadicState x then 1 / 8 else 0 := by
  rw [triadicPMF_apply]
  split_ifs <;> simp

/-- `ε`-regularized noisy dyadic probability mass function on `Fin 3 → Fin 4`, assigning
`(1 - 56 * ε) / 8` to the 8 legal dyadic states and `ε` to the 56 remaining states. -/
def noisyDyadicPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) : PMF (Fin 3 → Fin 4) :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (if isDyadicState x then (1 - 56 * ε) / 8 else ε))
    (noisyEight_sum_eq_one isDyadicState dyadicSupportFinset_card ε hε0 hε1)

@[simp, grind =]
theorem noisyDyadicPMF_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (x : Fin 3 → Fin 4) :
    noisyDyadicPMF ε hε0 hε1 x =
      ENNReal.ofReal (if isDyadicState x then (1 - 56 * ε) / 8 else ε) := rfl

@[grind =]
theorem noisyDyadicPMF_toReal (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (x : Fin 3 → Fin 4) :
    (noisyDyadicPMF ε hε0 hε1 x).toReal =
      if isDyadicState x then (1 - 56 * ε) / 8 else ε := by
  rw [noisyDyadicPMF_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (by linarith)
  · exact ENNReal.toReal_ofReal hε0

/-- `ε`-regularized noisy triadic probability mass function on `Fin 3 → Fin 4`, assigning
`(1 - 56 * ε) / 8` to the 8 legal triadic states and `ε` to the 56 remaining states. -/
def noisyTriadicPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1) : PMF (Fin 3 → Fin 4) :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (if isTriadicState x then (1 - 56 * ε) / 8 else ε))
    (noisyEight_sum_eq_one isTriadicState triadicSupportFinset_card ε hε0 hε1)

@[simp, grind =]
theorem noisyTriadicPMF_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (x : Fin 3 → Fin 4) :
    noisyTriadicPMF ε hε0 hε1 x =
      ENNReal.ofReal (if isTriadicState x then (1 - 56 * ε) / 8 else ε) := rfl

@[grind =]
theorem noisyTriadicPMF_toReal (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : 56 * ε ≤ 1)
    (x : Fin 3 → Fin 4) :
    (noisyTriadicPMF ε hε0 hε1 x).toReal =
      if isTriadicState x then (1 - 56 * ε) / 8 else ε := by
  rw [noisyTriadicPMF_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (by linarith)
  · exact ENNReal.toReal_ofReal hε0

end DyadicTriadicDistributions

end Papers.arxiv_2205_04440

end
