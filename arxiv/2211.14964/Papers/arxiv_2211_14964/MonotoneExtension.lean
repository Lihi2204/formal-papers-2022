module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14964.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Data.EReal.Operations

/-!
# `I`-Integrals, Monotone Closure `T₁`, and Upper/Lower Daniell Integrals

This module formalizes Definition 3.3, Section 3.1 (`Extending the I-integral`), and the core
upper/lower integral definitions of Section 3.2 of Adriaan de Clercq, *The Daniell Integral:
Integration without measure* (`arXiv:2211.14964v1`), under standard Lean axioms:

* `I`-integrals (`IsIIntegral`) and their elementary linearity, monotonicity, and finite-top
  replacement properties on an extended vector lattice `T₀`.
* The monotone closure `T₁` (`seqIncClass`), comparison and uniqueness of limits (`lemma_Dprime`,
  `lemma_limit`, `cor_well_def`), the extended functional `I₁` (`seqIntegral`), monotone closure
  of `T₁` and `I₁` (`lemma_incr_closed`), and subadditivity/homogeneity/modularity of `I₁`.
* Upper and lower Daniell integrals (`upperIntegral`, `lowerIntegral`), the class `ℒ` of
  Daniell-integrable functions (`integrableClass`), and the induced Daniell integral
  (`daniellIntegral`), together with agreement on `T₀`.

## Main declarations

* `Papers.«arxiv-2211.14964».IsIIntegral`
* `Papers.«arxiv-2211.14964».seqIncClass`, `Papers.«arxiv-2211.14964».seqIntegral`
* `Papers.«arxiv-2211.14964».lemma_Dprime`, `Papers.«arxiv-2211.14964».lemma_limit`,
  `Papers.«arxiv-2211.14964».cor_well_def`, `Papers.«arxiv-2211.14964».lemma_incr_closed`
* `Papers.«arxiv-2211.14964».upperIntegral`, `Papers.«arxiv-2211.14964».lowerIntegral`,
  `Papers.«arxiv-2211.14964».integrableClass`, `Papers.«arxiv-2211.14964».daniellIntegral`

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 935–1127,
  1274–1276): `\label{def:I_Integral}`, `\label{definition:Tinc}`, `\label{lemma:Dprime}`,
  `\label{lemma:limit}`, `\label{cor:well_def}`, `\label{definition:seqi}`,
  `\label{lemma:incr_closed}`, `\label{def:upper_lower}`, `\label{def:D-Integral}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Set
open scoped Topology

/-! ### `I`-integrals on `T₀` -/

/-- An *`I`-integral* on an extended vector lattice `T₀` is a real-valued functional `I : T₀ → ℝ`
satisfying linearity (D1), decreasing order continuity at zero (D2), and positivity (D3). -/
structure IsIIntegral {X : Type*} (T₀ : Set (X → EReal)) (I : T₀ → ℝ) : Prop where
  /-- (D1) Linearity under real linear combinations in `T₀`. -/
  map_linComb : ∀ (α β : ℝ) (x y : T₀)
    (h : fnAdd (fnSMul α x.1) (fnSMul β y.1) ∈ T₀),
    I ⟨fnAdd (fnSMul α x.1) (fnSMul β y.1), h⟩ = α * I x + β * I y
  /-- (D2) Order continuity at zero for decreasing sequences `(x_n) ↘ 0` in `T₀`. -/
  tendsto_zero_of_dec : ∀ (u : ℕ → T₀),
    TendstoDec (fun n ↦ (u n).1) 0 → Tendsto (fun n ↦ I (u n)) atTop (𝓝 0)
  /-- (D3) Nonnegativity on nonnegative functions in `T₀`. -/
  nonneg : ∀ (x : T₀), 0 ≤ x.1 → 0 ≤ I x

namespace IsIIntegral

variable {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}

theorem map_zero (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) :
    I ⟨0, hT₀.zero_mem⟩ = 0 := by
  have h := hI.map_linComb 0 0 ⟨0, hT₀.zero_mem⟩ ⟨0, hT₀.zero_mem⟩ (by simpa using hT₀.zero_mem)
  have heq : (⟨fnAdd (fnSMul 0 (0 : X → EReal)) (fnSMul 0 0),
      by simpa using hT₀.zero_mem⟩ : T₀) = ⟨0, hT₀.zero_mem⟩ := by
    ext t; simp
  rw [heq] at h
  linarith

theorem map_add (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x y : T₀) :
    I ⟨fnAdd x.1 y.1, hT₀.add_mem x.2 y.2⟩ = I x + I y := by
  have h := hI.map_linComb 1 1 x y (by simpa using hT₀.add_mem x.2 y.2)
  have heq : (⟨fnAdd (fnSMul 1 x.1) (fnSMul 1 y.1),
      by simpa using hT₀.add_mem x.2 y.2⟩ : T₀) = ⟨fnAdd x.1 y.1, hT₀.add_mem x.2 y.2⟩ := by
    ext t; simp
  rw [heq] at h
  linarith

theorem map_smul (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (c : ℝ) (x : T₀) :
    I ⟨fnSMul c x.1, hT₀.smul_mem c x.2⟩ = c * I x := by
  have h := hI.map_linComb c 0 x ⟨0, hT₀.zero_mem⟩ (by simpa using hT₀.smul_mem c x.2)
  have heq : (⟨fnAdd (fnSMul c x.1) (fnSMul 0 0),
      by simpa using hT₀.smul_mem c x.2⟩ : T₀) = ⟨fnSMul c x.1, hT₀.smul_mem c x.2⟩ := by
    ext t; simp
  rw [heq] at h
  linarith

theorem map_neg (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : T₀) :
    I ⟨-x.1, hT₀.neg_mem x.2⟩ = -I x := by
  have h := hI.map_smul hT₀ (-1) x
  have heq : (⟨fnSMul (-1) x.1, hT₀.smul_mem (-1) x.2⟩ : T₀) = ⟨-x.1, hT₀.neg_mem x.2⟩ := by
    ext t; simp
  rw [heq] at h
  linarith

theorem map_sub (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x y : T₀) :
    I ⟨fnSub x.1 y.1, hT₀.sub_mem x.2 y.2⟩ = I x - I y := by
  have h := hI.map_linComb 1 (-1) x y (by
    simpa [fnSub_eq_fnAdd_neg, neg_one_fnSMul] using hT₀.sub_mem x.2 y.2)
  have heq : (⟨fnAdd (fnSMul 1 x.1) (fnSMul (-1) y.1),
      by simpa [fnSub_eq_fnAdd_neg, neg_one_fnSMul] using hT₀.sub_mem x.2 y.2⟩ : T₀) =
      ⟨fnSub x.1 y.1, hT₀.sub_mem x.2 y.2⟩ := by
    ext t; simp [erealSub_def]
  rw [heq] at h
  linarith

theorem map_finPart (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : T₀) :
    I ⟨finPart x.1, hT₀.finPart_mem x.2⟩ = I x := by
  have heq : (⟨finPart x.1, hT₀.finPart_mem x.2⟩ : T₀) =
      ⟨fnSub (fnSMul 2 x.1) x.1, hT₀.sub_mem (hT₀.smul_mem 2 x.2) x.2⟩ :=
    Subtype.ext (finPart_def x.1)
  rw [heq, hI.map_sub hT₀ ⟨fnSMul 2 x.1, hT₀.smul_mem 2 x.2⟩ x, hI.map_smul hT₀ 2 x]
  ring

/-- Monotonicity of an `I`-integral on `T₀`. -/
theorem mono (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) {x y : T₀}
    (hxy : x.1 ≤ y.1) : I x ≤ I y := by
  have hsub : 0 ≤ I ⟨fnSub y.1 x.1, hT₀.sub_mem y.2 x.2⟩ :=
    hI.nonneg _ (fnSub_nonneg_of_le hxy)
  rw [hI.map_sub hT₀] at hsub
  linarith

theorem abs_le (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : T₀) :
    |I x| ≤ I ⟨fnAbs x.1, hT₀.abs_mem x.2⟩ := by
  refine _root_.abs_le.mpr ⟨?_, hI.mono hT₀ (le_fnAbs_self x.1)⟩
  have h := hI.mono hT₀ (x := ⟨-x.1, hT₀.neg_mem x.2⟩) (y := ⟨fnAbs x.1, hT₀.abs_mem x.2⟩)
    (neg_le_fnAbs_self x.1)
  rw [hI.map_neg hT₀] at h
  linarith

/-- For any nonnegative `w ∈ T₀`, the infinite-part indicator `w - (2w - w) ∈ T₀` equals `⊤` where
`w = ⊤` and `0` elsewhere, and has `I`-integral `0`. -/
theorem exists_infPart_zero_integral (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (w : T₀) (hw : 0 ≤ w.1) :
    ∃ p : T₀, (∀ t, p.1 t = if w.1 t = ⊤ then ⊤ else 0) ∧ I p = 0 := by
  let fp : T₀ := ⟨finPart w.1, hT₀.finPart_mem w.2⟩
  refine ⟨⟨fnSub w.1 fp.1, hT₀.sub_mem w.2 fp.2⟩, fun t ↦ ?_, ?_⟩
  · simp only [fp, fnSub_apply, finPart_apply_eq_coe]
    have hwt : 0 ≤ w.1 t := hw t
    induction h : w.1 t with
    | bot => exact absurd hwt (by simp [h])
    | coe r => simp [EReal.coe_ne_top]
    | top => simp
  · rw [hI.map_sub hT₀ w fp, hI.map_finPart hT₀ w, sub_self]

/-- Every `h ∈ T₀` admits `h' ∈ T₀` with `h' ≤ h`, `∀ t, h' t ≠ ⊤`, and `I h' = I h`. -/
theorem exists_le_ne_top_integral_eq (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (h : T₀) :
    ∃ h' : T₀, h'.1 ≤ h.1 ∧ (∀ t, h'.1 t ≠ ⊤) ∧ I h' = I h := by
  let hPos : T₀ := ⟨h.1 ⊔ 0, hT₀.sup_mem h.2 hT₀.zero_mem⟩
  obtain ⟨p, hp, hpI⟩ := hI.exists_infPart_zero_integral hT₀ hPos (fun _ ↦ le_sup_right)
  refine ⟨⟨fnSub h.1 p.1, hT₀.sub_mem h.2 p.2⟩, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · have hpt : 0 ≤ p.1 t := by rw [hp t]; split_ifs <;> simp
    simpa [fnSub_apply] using erealSub_le_erealSub (le_rfl : h.1 t ≤ h.1 t) hpt
  · simp only [fnSub_apply, hp t]
    induction hht : h.1 t with
    | bot =>
      have : hPos.1 t ≠ ⊤ := by simp [hPos, hht]
      simp [this]
    | coe r =>
      have : hPos.1 t ≠ ⊤ := by simp [hPos, hht, ← EReal.coe_zero, ← ereal_coe_max]
      simp [this, EReal.coe_ne_top]
    | top =>
      have : hPos.1 t = ⊤ := by simp [hPos, hht]
      simp [this]
  · rw [hI.map_sub hT₀ h p, hpI, sub_zero]

end IsIIntegral

/-! ### Extending the `I`-integral to `T₁` -/

/-- The monotone closure `T₁` of `T₀`, consisting of pointwise limits of increasing sequences in
`T₀`. -/
def seqIncClass {X : Type*} (T₀ : Set (X → EReal)) : Set (X → EReal) :=
  {x | ∃ u : ℕ → T₀, TendstoInc (fun n ↦ (u n).1) x}

theorem seqIncClass_def {X : Type*} (T₀ : Set (X → EReal)) :
    seqIncClass T₀ = {x | ∃ u : ℕ → T₀, TendstoInc (fun n ↦ (u n).1) x} := by rfl

@[simp, grind =] theorem mem_seqIncClass_iff {X : Type*} {T₀ : Set (X → EReal)}
    {x : X → EReal} :
    x ∈ seqIncClass T₀ ↔ ∃ u : ℕ → T₀, TendstoInc (fun n ↦ (u n).1) x := by rfl

theorem subset_seqIncClass {X : Type*} (T₀ : Set (X → EReal)) :
    T₀ ⊆ seqIncClass T₀ :=
  fun x hx ↦ ⟨fun _ ↦ ⟨x, hx⟩, tendstoInc_const x⟩

theorem seqIncClass_sup_mem {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) {x y : X → EReal}
    (hx : x ∈ seqIncClass T₀) (hy : y ∈ seqIncClass T₀) :
    x ⊔ y ∈ seqIncClass T₀ := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨fun n ↦ ⟨(u n).1 ⊔ (v n).1, hT₀.sup_mem (u n).2 (v n).2⟩, hu.sup hv⟩

theorem seqIncClass_inf_mem {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) {x y : X → EReal}
    (hx : x ∈ seqIncClass T₀) (hy : y ∈ seqIncClass T₀) :
    x ⊓ y ∈ seqIncClass T₀ := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨fun n ↦ ⟨(u n).1 ⊓ (v n).1, hT₀.inf_mem (u n).2 (v n).2⟩, hu.inf hv⟩

theorem seqIncClass_smul_mem_of_nonneg {X : Type*} {T₀ : Set (X → EReal)}
    (hT₀ : IsExtendedVectorLattice T₀) {c : ℝ} (hc : 0 ≤ c) {x : X → EReal}
    (hx : x ∈ seqIncClass T₀) :
    fnSMul c x ∈ seqIncClass T₀ := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨fun n ↦ ⟨fnSMul c (u n).1, hT₀.smul_mem c (u n).2⟩, hu.fnSMul_of_nonneg hc⟩

/-- If `(x_n)` is an increasing sequence in `T₀` with limit `x` and `h ∈ T₀` satisfies `h ≤ x`,
then `I h ≤ ⨆ n, (I (x_n) : EReal)`. -/
theorem lemma_Dprime {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} (u : ℕ → T₀) (hu : TendstoInc (fun n ↦ (u n).1) x)
    (h : T₀) (hhx : h.1 ≤ x) :
    (I h : EReal) ≤ ⨆ n : ℕ, (I (u n) : EReal) := by
  obtain ⟨h', hh'le, hh'top, hh'I⟩ := hI.exists_le_ne_top_integral_eq hT₀ h
  rw [← hh'I]
  have hh'x : h'.1 ≤ x := hh'le.trans hhx
  let g : ℕ → T₀ := fun n ↦ ⟨(u n).1 ⊓ h'.1, hT₀.inf_mem (u n).2 h'.2⟩
  have hg_inc : TendstoInc (fun n ↦ (g n).1) h'.1 := by
    simpa [g, inf_eq_right.mpr hh'x] using hu.inf (tendstoInc_const h'.1)
  let d : ℕ → T₀ := fun n ↦ ⟨fnSub h'.1 (g n).1, hT₀.sub_mem h'.2 (g n).2⟩
  have hd_dec : TendstoDec (fun n ↦ (d n).1) 0 := by
    refine ⟨fun m n hmn ↦ fnSub_mono le_rfl (hg_inc.1 hmn), fun t ↦ ?_⟩
    induction hh't : h'.1 t with
    | bot =>
      have hgt : ∀ n, (g n).1 t = ⊥ := fun n ↦ by simp [g, hh't]
      simp [d, hh't, hgt]
    | coe r =>
      have hlim : Tendsto (fun n ↦ (g n).1 t) atTop (𝓝 (r : EReal)) := hh't ▸ hg_inc.2 t
      have hneg : Tendsto (fun n ↦ -((g n).1 t)) atTop (𝓝 (-(r : EReal))) :=
        (continuous_neg.tendsto _).comp hlim
      have hsub : Tendsto (fun n ↦ (r : EReal) + -((g n).1 t)) atTop
          (𝓝 ((r : EReal) + -(r : EReal))) :=
        tendsto_ereal_add tendsto_const_nhds hneg (.inl (EReal.coe_ne_top r))
          (.inl (EReal.coe_ne_bot r))
      have hzero : (r : EReal) + -(r : EReal) = 0 := by
        rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      rw [hzero] at hsub
      refine hsub.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [d, hh't, erealSub_def, erealAdd_coe_left]
    | top => exact absurd hh't (hh'top t)
  have hId := hI.tendsto_zero_of_dec d hd_dec
  have hId_eq : (fun n ↦ I (d n)) = fun n ↦ I h' - I (g n) :=
    funext fun n ↦ hI.map_sub hT₀ h' (g n)
  rw [hId_eq] at hId
  have hIg_tendsto : Tendsto (fun n ↦ I (g n)) atTop (𝓝 (I h')) := by
    have hdiff := (tendsto_const_nhds (x := I h')).sub hId
    simpa using hdiff
  have hIg_coe : Tendsto (fun n ↦ (I (g n) : EReal)) atTop (𝓝 (I h' : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp hIg_tendsto
  refine le_of_tendsto hIg_coe (Eventually.of_forall fun n ↦ ?_)
  exact (EReal.coe_le_coe_iff.mpr (hI.mono hT₀ (by simp [g]))).trans
    (le_iSup (fun k ↦ (I (u k) : EReal)) n)

/-- Monotonicity of limits along increasing sequences in `T₀`. -/
theorem lemma_limit {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x y : X → EReal} (u v : ℕ → T₀)
    (hu : TendstoInc (fun n ↦ (u n).1) x) (hv : TendstoInc (fun n ↦ (v n).1) y)
    (hyx : y ≤ x) :
    (⨆ n : ℕ, (I (v n) : EReal)) ≤ ⨆ n : ℕ, (I (u n) : EReal) :=
  iSup_le fun m ↦ lemma_Dprime hT₀ hI u hu (v m) ((hv.le_limit m).trans hyx)

/-- Uniqueness of the limit of `I` along any two increasing sequences in `T₀` with the same
pointwise limit. -/
theorem cor_well_def {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} (u v : ℕ → T₀)
    (hu : TendstoInc (fun n ↦ (u n).1) x) (hv : TendstoInc (fun n ↦ (v n).1) x) :
    (⨆ n : ℕ, (I (u n) : EReal)) = ⨆ n : ℕ, (I (v n) : EReal) :=
  le_antisymm (lemma_limit hT₀ hI v u hv hu le_rfl) (lemma_limit hT₀ hI u v hu hv le_rfl)

/-- Extension `I₁ : T₁ → EReal` of an `I`-integral `I` to `T₁ = seqIncClass T₀`. -/
def seqIntegral {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : seqIncClass T₀) : EReal :=
  ⨆ n : ℕ, (I ((mem_seqIncClass_iff.mp x.2).choose n) : EReal)

theorem seqIntegral_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : seqIncClass T₀) :
    seqIntegral I x = ⨆ n : ℕ, (I ((mem_seqIncClass_iff.mp x.2).choose n) : EReal) := by rfl

theorem seqIntegral_eq_iSup {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x : seqIncClass T₀) (u : ℕ → T₀) (hu : TendstoInc (fun n ↦ (u n).1) x.1) :
    seqIntegral I x = ⨆ n : ℕ, (I (u n) : EReal) :=
  cor_well_def hT₀ hI (mem_seqIncClass_iff.mp x.2).choose u
    (mem_seqIncClass_iff.mp x.2).choose_spec hu

theorem tendsto_seqIntegral {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (x : seqIncClass T₀) (u : ℕ → T₀) (hu : TendstoInc (fun n ↦ (u n).1) x.1) :
    Tendsto (fun n ↦ (I (u n) : EReal)) atTop (𝓝 (seqIntegral I x)) := by
  rw [seqIntegral_eq_iSup hT₀ hI x u hu]
  exact tendsto_atTop_iSup fun m n hmn ↦ EReal.coe_le_coe_iff.mpr (hI.mono hT₀ (hu.1 hmn))

@[simp] theorem seqIntegral_ne_bot {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : seqIncClass T₀) : seqIntegral I x ≠ ⊥ := by
  intro h
  have h0 : (I ((mem_seqIncClass_iff.mp x.2).choose 0) : EReal) ≤ ⊥ :=
    h ▸ le_iSup (fun n ↦ (I ((mem_seqIncClass_iff.mp x.2).choose n) : EReal)) 0
  exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)

@[simp] theorem seqIntegral_of_mem {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : T₀) :
    seqIntegral I ⟨x.1, subset_seqIncClass T₀ x.2⟩ = (I x : EReal) := by
  rw [seqIntegral_eq_iSup hT₀ hI _ (fun _ ↦ x) (tendstoInc_const x.1), ciSup_const]

theorem seqIntegral_mono {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x y : seqIncClass T₀} (hxy : x.1 ≤ y.1) :
    seqIntegral I x ≤ seqIntegral I y :=
  lemma_limit hT₀ hI (mem_seqIncClass_iff.mp y.2).choose (mem_seqIncClass_iff.mp x.2).choose
    (mem_seqIncClass_iff.mp y.2).choose_spec (mem_seqIncClass_iff.mp x.2).choose_spec hxy

/-- Monotone closure of `T₁` and continuity of `I₁` along increasing sequences in `T₁`. -/
theorem lemma_incr_closed {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} (u : ℕ → seqIncClass T₀) (hu : TendstoInc (fun n ↦ (u n).1) x) :
    ∃ hx : x ∈ seqIncClass T₀,
      seqIntegral I ⟨x, hx⟩ = ⨆ n : ℕ, seqIntegral I (u n) ∧
        Tendsto (fun n ↦ seqIntegral I (u n)) atTop (𝓝 (seqIntegral I ⟨x, hx⟩)) := by
  choose v hv using fun r : ℕ ↦ mem_seqIncClass_iff.mp (u r).2
  let S : ℕ → Finset (ℕ × ℕ) := fun n ↦ Finset.Iic n ×ˢ Finset.Iic n
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ ⟨(0, 0), by simp [S]⟩
  let g : ℕ → T₀ := fun n ↦
    ⟨(S n).sup' (hS_ne n) (fun p ↦ (v p.1 p.2).1),
      hT₀.finsetSup'_mem (hS_ne n) fun p _ ↦ (v p.1 p.2).2⟩
  have hg_mono : Monotone fun n ↦ (g n).1 := by
    intro m n hmn t
    refine Finset.sup'_mono (fun p ↦ (v p.1 p.2).1) ?_ (hS_ne m) t
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans hmn, hp.2.trans hmn⟩
  have hg_le_u : ∀ n, (g n).1 ≤ (u n).1 := by
    intro n t
    simp only [g, Finset.sup'_apply]
    refine (Finset.sup'_le_iff (hS_ne n) _).2 fun p hp ↦ ?_
    simp only [S, Finset.mem_product, Finset.mem_Iic] at hp
    exact ((hv p.1).le_limit p.2 t).trans (hu.1 hp.1 t)
  have hg_eq : (⨆ n, (g n).1) = x := by
    obtain ⟨_, rfl⟩ := tendstoInc_iff_iSup_eq.mp hu
    refine le_antisymm (iSup_le fun n ↦ (hg_le_u n).trans (le_iSup (fun k ↦ (u k).1) n)) ?_
    refine iSup_le fun r ↦ ?_
    obtain ⟨_, hvr⟩ := tendstoInc_iff_iSup_eq.mp (hv r)
    rw [← hvr]
    refine iSup_le fun k ↦ ?_
    refine le_trans ?_ (le_iSup (fun n ↦ (g n).1) (max r k))
    intro t
    simp only [g, Finset.sup'_apply]
    exact Finset.le_sup' (fun p : ℕ × ℕ ↦ (v p.1 p.2).1 t)
      (by simp [S] : (r, k) ∈ S (max r k))
  have hg_inc : TendstoInc (fun n ↦ (g n).1) x := tendstoInc_iff_iSup_eq.mpr ⟨hg_mono, hg_eq⟩
  have hsup : seqIntegral I ⟨x, ⟨g, hg_inc⟩⟩ = ⨆ n, seqIntegral I (u n) := by
    rw [seqIntegral_eq_iSup hT₀ hI ⟨x, ⟨g, hg_inc⟩⟩ g hg_inc]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ?_
      have hle : (I (g n) : EReal) ≤ seqIntegral I (u n) := by
        rw [← seqIntegral_of_mem hT₀ hI (g n)]
        exact seqIntegral_mono hT₀ hI (hg_le_u n)
      exact hle.trans (le_iSup (fun k ↦ seqIntegral I (u k)) n)
    · refine iSup_le fun r ↦ ?_
      rw [seqIntegral_eq_iSup hT₀ hI (u r) (v r) (hv r)]
      refine iSup_le fun k ↦ ?_
      have hle : (v r k).1 ≤ (g (max r k)).1 := fun t ↦ by
        simp only [g, Finset.sup'_apply]
        exact Finset.le_sup' (fun p : ℕ × ℕ ↦ (v p.1 p.2).1 t)
          (by simp [S] : (r, k) ∈ S (max r k))
      exact (EReal.coe_le_coe_iff.mpr (hI.mono hT₀ hle)).trans
        (le_iSup (fun n ↦ (I (g n) : EReal)) (max r k))
  refine ⟨⟨g, hg_inc⟩, hsup, ?_⟩
  rw [hsup]
  exact tendsto_atTop_iSup fun m n hmn ↦ seqIntegral_mono hT₀ hI (hu.1 hmn)

/-- Every `φ ∈ T₁` admits `ψ ∈ T₁` with `φ ≤ ψ`, `ψ` bounded away from `⊥` via its witnessing
sequence in `T₀`, and `I₁ ψ = I₁ φ`. -/
theorem exists_seqIncClass_ne_bot_eq {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (φ : seqIncClass T₀) :
    ∃ (u : ℕ → T₀) (ψ : seqIncClass T₀),
      TendstoInc (fun n ↦ (u n).1) ψ.1 ∧ (∀ t, (u 0).1 t ≠ ⊥) ∧
        φ.1 ≤ ψ.1 ∧ seqIntegral I ψ = seqIntegral I φ := by
  let v := (mem_seqIncClass_iff.mp φ.2).choose
  have hv : TendstoInc (fun n ↦ (v n).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
  let w : T₀ := ⟨(-(v 0).1) ⊔ 0, hT₀.sup_mem (hT₀.neg_mem (v 0).2) hT₀.zero_mem⟩
  obtain ⟨p, hp, hpI⟩ := hI.exists_infPart_zero_integral hT₀ w (fun _ ↦ le_sup_right)
  let u : ℕ → T₀ := fun n ↦ ⟨fnAdd (v n).1 p.1, hT₀.add_mem (v n).2 p.2⟩
  have hu_mono : Monotone fun n ↦ (u n).1 :=
    fun m n hmn ↦ fnAdd_mono (hv.1 hmn) le_rfl
  let ψf : X → EReal := ⨆ n, (u n).1
  have hu_inc : TendstoInc (fun n ↦ (u n).1) ψf := tendstoInc_iff_iSup_eq.mpr ⟨hu_mono, rfl⟩
  let ψ : seqIncClass T₀ := ⟨ψf, ⟨u, hu_inc⟩⟩
  refine ⟨u, ψ, hu_inc, fun t ↦ ?_, ?_, ?_⟩
  · simp only [u, fnAdd_apply, hp t]
    induction hvt : (v 0).1 t with
    | bot =>
      have : w.1 t = ⊤ := by simp [w, hvt]
      simp [this]
    | coe r =>
      have : w.1 t ≠ ⊤ := by simp [w, hvt, ← EReal.coe_neg, ← EReal.coe_zero, ← ereal_coe_max]
      simp [this, EReal.coe_ne_bot]
    | top =>
      have : w.1 t ≠ ⊤ := by simp [w, hvt]
      simp [this]
  · obtain ⟨_, hφeq⟩ := tendstoInc_iff_iSup_eq.mp hv
    rw [← hφeq]
    refine iSup_le fun n ↦ (?_ : (v n).1 ≤ (u n).1).trans (le_iSup (fun k ↦ (u k).1) n)
    intro t
    have hpt : 0 ≤ p.1 t := by rw [hp t]; split_ifs <;> simp
    simpa [u, fnAdd_apply] using erealAdd_le_erealAdd (le_rfl : (v n).1 t ≤ (v n).1 t) hpt
  · rw [seqIntegral_eq_iSup hT₀ hI ψ u hu_inc, seqIntegral_eq_iSup hT₀ hI φ v hv]
    congr 1; ext n
    rw [hI.map_add hT₀ (v n) p, hpI, add_zero]

/-- For any `φ₁, φ₂ ∈ T₁`, there exists `ψ ∈ T₁` with `fnAdd φ₁ φ₂ ≤ ψ` and
`I₁ ψ = I₁ φ₁ + I₁ φ₂`. -/
theorem exists_seqIncClass_ge_fnAdd_integral_eq {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (φ₁ φ₂ : seqIncClass T₀) :
    ∃ ψ : seqIncClass T₀,
      fnAdd φ₁.1 φ₂.1 ≤ ψ.1 ∧ seqIntegral I ψ = seqIntegral I φ₁ + seqIntegral I φ₂ := by
  obtain ⟨u₁, ψ₁, hu₁, hub₁, hle₁, hI₁⟩ := exists_seqIncClass_ne_bot_eq hT₀ hI φ₁
  obtain ⟨u₂, ψ₂, hu₂, hub₂, hle₂, hI₂⟩ := exists_seqIncClass_ne_bot_eq hT₀ hI φ₂
  let u : ℕ → T₀ := fun n ↦ ⟨fnAdd (u₁ n).1 (u₂ n).1, hT₀.add_mem (u₁ n).2 (u₂ n).2⟩
  have hu : TendstoInc (fun n ↦ (u n).1) (fnAdd ψ₁.1 ψ₂.1) :=
    hu₁.fnAdd_of_ne_bot hu₂ hub₁ hub₂
  let ψ : seqIncClass T₀ := ⟨fnAdd ψ₁.1 ψ₂.1, ⟨u, hu⟩⟩
  refine ⟨ψ, fnAdd_mono hle₁ hle₂, ?_⟩
  have hlim₁ := tendsto_seqIntegral hT₀ hI ψ₁ u₁ hu₁
  have hlim₂ := tendsto_seqIntegral hT₀ hI ψ₂ u₂ hu₂
  have hlim := tendsto_seqIntegral hT₀ hI ψ u hu
  have hsum : (fun n ↦ (I (u n) : EReal)) = fun n ↦ (I (u₁ n) : EReal) + (I (u₂ n) : EReal) := by
    ext n; simp [u, hI.map_add hT₀, EReal.coe_add]
  rw [hsum] at hlim
  have hlim' := tendsto_ereal_add hlim₁ hlim₂ (.inr (seqIntegral_ne_bot I ψ₂))
    (.inl (seqIntegral_ne_bot I ψ₁))
  rw [tendsto_nhds_unique hlim hlim', hI₁, hI₂]

/-- When `φ₁, φ₂ ∈ T₁` are finite-bottomed on their witnessing sequences (in particular whenever
`T₀` is real-valued), `fnAdd φ₁ φ₂ ∈ T₁` and `I₁ (fnAdd φ₁ φ₂) = I₁ φ₁ + I₁ φ₂`. -/
theorem seqIntegral_fnAdd_of_ne_bot {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {φ₁ φ₂ : seqIncClass T₀} {u₁ u₂ : ℕ → T₀}
    (hu₁ : TendstoInc (fun n ↦ (u₁ n).1) φ₁.1) (hu₂ : TendstoInc (fun n ↦ (u₂ n).1) φ₂.1)
    (hb₁ : ∀ t, (u₁ 0).1 t ≠ ⊥) (hb₂ : ∀ t, (u₂ 0).1 t ≠ ⊥) :
    ∃ h : fnAdd φ₁.1 φ₂.1 ∈ seqIncClass T₀,
      seqIntegral I ⟨fnAdd φ₁.1 φ₂.1, h⟩ = seqIntegral I φ₁ + seqIntegral I φ₂ := by
  let u : ℕ → T₀ := fun n ↦ ⟨fnAdd (u₁ n).1 (u₂ n).1, hT₀.add_mem (u₁ n).2 (u₂ n).2⟩
  have hu : TendstoInc (fun n ↦ (u n).1) (fnAdd φ₁.1 φ₂.1) := hu₁.fnAdd_of_ne_bot hu₂ hb₁ hb₂
  refine ⟨⟨u, hu⟩, ?_⟩
  have hlim₁ := tendsto_seqIntegral hT₀ hI φ₁ u₁ hu₁
  have hlim₂ := tendsto_seqIntegral hT₀ hI φ₂ u₂ hu₂
  have hlim := tendsto_seqIntegral hT₀ hI ⟨fnAdd φ₁.1 φ₂.1, ⟨u, hu⟩⟩ u hu
  have hsum : (fun n ↦ (I (u n) : EReal)) = fun n ↦ (I (u₁ n) : EReal) + (I (u₂ n) : EReal) := by
    ext n; simp [u, hI.map_add hT₀, EReal.coe_add]
  rw [hsum] at hlim
  exact tendsto_nhds_unique hlim
    (tendsto_ereal_add hlim₁ hlim₂ (.inr (seqIntegral_ne_bot I φ₂))
      (.inl (seqIntegral_ne_bot I φ₁)))

theorem seqIntegral_smul_of_nonneg {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {c : ℝ} (hc : 0 ≤ c) (φ : seqIncClass T₀) :
    seqIntegral I ⟨fnSMul c φ.1, seqIncClass_smul_mem_of_nonneg hT₀ hc φ.2⟩ =
      (c : EReal) * seqIntegral I φ := by
  rcases hc.eq_or_lt with rfl | hpos
  · have heq : (⟨fnSMul 0 φ.1, seqIncClass_smul_mem_of_nonneg hT₀ le_rfl φ.2⟩ : seqIncClass T₀) =
        ⟨0, subset_seqIncClass T₀ hT₀.zero_mem⟩ := by
      ext t; simp
    rw [heq, seqIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀]
    simp
  · let u := (mem_seqIncClass_iff.mp φ.2).choose
    have hu : TendstoInc (fun n ↦ (u n).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
    let cu : ℕ → T₀ := fun n ↦ ⟨fnSMul c (u n).1, hT₀.smul_mem c (u n).2⟩
    have hcu : TendstoInc (fun n ↦ (cu n).1) (fnSMul c φ.1) := hu.fnSMul_of_nonneg hc
    rw [seqIntegral_eq_iSup hT₀ hI _ cu hcu, seqIntegral_eq_iSup hT₀ hI φ u hu]
    simp_rw [cu, hI.map_smul hT₀ c]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ?_
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (le_iSup (fun k ↦ (I (u k) : EReal)) n)
        (EReal.coe_nonneg.mpr hc)
    · have hinv : (0 : ℝ) < c⁻¹ := inv_pos.mpr hpos
      suffices (⨆ k, (I (u k) : EReal)) ≤
          ((c⁻¹ : ℝ) : EReal) * ⨆ n, ((c * I (u n) : ℝ) : EReal) by
        have hmul := mul_le_mul_of_nonneg_left this (EReal.coe_nonneg.mpr hc)
        rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hpos.ne', EReal.coe_one, one_mul]
          at hmul
      refine iSup_le fun k ↦ ?_
      have hk := mul_le_mul_of_nonneg_left
        (le_iSup (fun n ↦ ((c * I (u n) : ℝ) : EReal)) k) (EReal.coe_nonneg.mpr hinv.le)
      rwa [EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hpos.ne',
        EReal.coe_one, one_mul] at hk

theorem seqIntegral_sup_add_seqIntegral_inf {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (φ₁ φ₂ : seqIncClass T₀) :
    seqIntegral I ⟨φ₁.1 ⊔ φ₂.1, seqIncClass_sup_mem hT₀ φ₁.2 φ₂.2⟩ +
      seqIntegral I ⟨φ₁.1 ⊓ φ₂.1, seqIncClass_inf_mem hT₀ φ₁.2 φ₂.2⟩ =
        seqIntegral I φ₁ + seqIntegral I φ₂ := by
  let u₁ := (mem_seqIncClass_iff.mp φ₁.2).choose
  have hu₁ := (mem_seqIncClass_iff.mp φ₁.2).choose_spec
  let u₂ := (mem_seqIncClass_iff.mp φ₂.2).choose
  have hu₂ := (mem_seqIncClass_iff.mp φ₂.2).choose_spec
  let usup : ℕ → T₀ := fun n ↦ ⟨(u₁ n).1 ⊔ (u₂ n).1, hT₀.sup_mem (u₁ n).2 (u₂ n).2⟩
  let uinf : ℕ → T₀ := fun n ↦ ⟨(u₁ n).1 ⊓ (u₂ n).1, hT₀.inf_mem (u₁ n).2 (u₂ n).2⟩
  have hlsup := tendsto_seqIntegral hT₀ hI
    ⟨φ₁.1 ⊔ φ₂.1, seqIncClass_sup_mem hT₀ φ₁.2 φ₂.2⟩ usup (hu₁.sup hu₂)
  have hlinf := tendsto_seqIntegral hT₀ hI
    ⟨φ₁.1 ⊓ φ₂.1, seqIncClass_inf_mem hT₀ φ₁.2 φ₂.2⟩ uinf (hu₁.inf hu₂)
  have hl₁ := tendsto_seqIntegral hT₀ hI φ₁ u₁ hu₁
  have hl₂ := tendsto_seqIntegral hT₀ hI φ₂ u₂ hu₂
  have haddL := tendsto_ereal_add hlsup hlinf (.inr (seqIntegral_ne_bot I _))
    (.inl (seqIntegral_ne_bot I _))
  have haddR := tendsto_ereal_add hl₁ hl₂ (.inr (seqIntegral_ne_bot I φ₂))
    (.inl (seqIntegral_ne_bot I φ₁))
  have hterm : (fun n ↦ (I (usup n) : EReal) + (I (uinf n) : EReal)) =
      fun n ↦ (I (u₁ n) : EReal) + (I (u₂ n) : EReal) := by
    ext n
    simp only [← EReal.coe_add]
    congr 1
    rw [← hI.map_add hT₀ (usup n) (uinf n), ← hI.map_add hT₀ (u₁ n) (u₂ n)]
    congr 1
    exact Subtype.ext (fnAdd_sup_inf (u₁ n).1 (u₂ n).1)
  rw [hterm] at haddL
  exact tendsto_nhds_unique haddL haddR

/-! ### Upper/lower integrals, `ℒ`, and the Daniell integral -/

/-- The Daniell upper integral `\overline{I}(x) = \inf \{ I₁(φ) : x ≤ φ, φ ∈ T₁ \}`. -/
def upperIntegral {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) : EReal :=
  sInf {v : EReal | ∃ φ : seqIncClass T₀, x ≤ φ.1 ∧ v = seqIntegral I φ}

theorem upperIntegral_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) :
    upperIntegral I x =
      sInf {v : EReal | ∃ φ : seqIncClass T₀, x ≤ φ.1 ∧ v = seqIntegral I φ} := by rfl

/-- The Daniell lower integral `\underline{I}(x) = -\overline{I}(-x)`. -/
def lowerIntegral {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) : EReal :=
  -upperIntegral I (-x)

theorem lowerIntegral_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) :
    lowerIntegral I x = -upperIntegral I (-x) := by rfl

@[simp] theorem lowerIntegral_neg {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) :
    lowerIntegral I (-x) = -upperIntegral I x := by
  simp [lowerIntegral]

@[simp] theorem neg_lowerIntegral {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) :
    -lowerIntegral I x = upperIntegral I (-x) := by
  simp [lowerIntegral]

/-- The class `ℒ` of `I`-integrable extended-real functions on `X`. -/
def integrableClass {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) : Set (X → EReal) :=
  {x | lowerIntegral I x = upperIntegral I x ∧
    upperIntegral I x ≠ ⊥ ∧ upperIntegral I x ≠ ⊤}

theorem integrableClass_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) :
    integrableClass I =
      {x | lowerIntegral I x = upperIntegral I x ∧
        upperIntegral I x ≠ ⊥ ∧ upperIntegral I x ≠ ⊤} := by rfl

@[simp, grind =] theorem mem_integrableClass_iff {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} {x : X → EReal} :
    x ∈ integrableClass I ↔
      lowerIntegral I x = upperIntegral I x ∧
        upperIntegral I x ≠ ⊥ ∧ upperIntegral I x ≠ ⊤ := by rfl

/-- The *Daniell integral* `\int : ℒ → ℝ` induced by `I` on `T₀`. -/
def daniellIntegral {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : integrableClass I) : ℝ :=
  (upperIntegral I x.1).toReal

theorem daniellIntegral_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : integrableClass I) :
    daniellIntegral I x = (upperIntegral I x.1).toReal := by rfl

@[simp] theorem coe_daniellIntegral_eq_upperIntegral {X : Type*} {T₀ : Set (X → EReal)}
    (I : T₀ → ℝ) (x : integrableClass I) :
    (daniellIntegral I x : EReal) = upperIntegral I x.1 := by
  obtain ⟨_, hbot, htop⟩ := mem_integrableClass_iff.mp x.2
  exact EReal.coe_toReal htop hbot

theorem coe_daniellIntegral_eq_lowerIntegral {X : Type*} {T₀ : Set (X → EReal)}
    (I : T₀ → ℝ) (x : integrableClass I) :
    (daniellIntegral I x : EReal) = lowerIntegral I x.1 := by
  rw [coe_daniellIntegral_eq_upperIntegral, (mem_integrableClass_iff.mp x.2).1]

theorem upperIntegral_le_seqIntegral {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    {x : X → EReal} (φ : seqIncClass T₀) (h : x ≤ φ.1) :
    upperIntegral I x ≤ seqIntegral I φ :=
  sInf_le ⟨φ, h, rfl⟩

theorem le_upperIntegral_iff {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    {x : X → EReal} {v : EReal} :
    v ≤ upperIntegral I x ↔ ∀ φ : seqIncClass T₀, x ≤ φ.1 → v ≤ seqIntegral I φ := by
  rw [upperIntegral_def, le_sInf_iff]
  constructor
  · intro h φ hφ; exact h _ ⟨φ, hφ, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩; exact h φ hφ

/-- On `T₁`, the upper integral agrees with `I₁`. -/
@[simp] theorem upperIntegral_of_mem_seqIncClass {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : seqIncClass T₀) :
    upperIntegral I x.1 = seqIntegral I x :=
  le_antisymm (upperIntegral_le_seqIntegral I x le_rfl)
    (le_upperIntegral_iff.mpr fun _ hφ ↦ seqIntegral_mono hT₀ hI hφ)

/-- On `T₀`, the upper integral agrees with `I`. -/
@[simp] theorem upperIntegral_of_mem {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : T₀) :
    upperIntegral I x.1 = (I x : EReal) := by
  rw [← seqIntegral_of_mem hT₀ hI x]
  exact upperIntegral_of_mem_seqIncClass hT₀ hI ⟨x.1, subset_seqIncClass T₀ x.2⟩

/-- On `T₀`, the lower integral agrees with `I`. -/
@[simp] theorem lowerIntegral_of_mem {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : T₀) :
    lowerIntegral I x.1 = (I x : EReal) := by
  rw [lowerIntegral_def, upperIntegral_of_mem hT₀ hI ⟨-x.1, hT₀.neg_mem x.2⟩,
    hI.map_neg hT₀ x, EReal.coe_neg, neg_neg]

/-- Every element of `T₀` is Daniell-integrable (`T₀ ⊆ ℒ`). -/
theorem subset_integrableClass {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) :
    T₀ ⊆ integrableClass I := by
  intro x hx
  rw [mem_integrableClass_iff, upperIntegral_of_mem hT₀ hI ⟨x, hx⟩,
    lowerIntegral_of_mem hT₀ hI ⟨x, hx⟩]
  exact ⟨rfl, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- The Daniell integral extends `I` on `T₀`. -/
@[simp] theorem daniellIntegral_of_mem {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) (x : T₀) :
    daniellIntegral I ⟨x.1, subset_integrableClass hT₀ hI x.2⟩ = I x := by
  simp [daniellIntegral, upperIntegral_of_mem hT₀ hI x]

@[simp] theorem daniellIntegral_zero {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) :
    daniellIntegral I ⟨0, subset_integrableClass hT₀ hI hT₀.zero_mem⟩ = 0 := by
  rw [daniellIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀]

end Papers.arxiv_2211_14964
