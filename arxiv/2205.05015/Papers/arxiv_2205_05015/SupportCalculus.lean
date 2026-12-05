module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Goseling, Milan Lopuhaä-Zwakenberg,
   "Robust Optimization for Local Differential Privacy", arXiv:2205.05015 (v1),
   https://arxiv.org/abs/2205.05015. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelIntrinsic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Support Calculus

Fenchel conjugate and support-function calculus rules for `arXiv:2205.05015` (Appendix C),
stated on canonical `TauCeti`, `PaperLib`, and `Mathlib` carriers under standard Lean axioms:

1. **Constant shift (`fenchelConjugate_add_const_piDot`, `fenchelConjugate_sub_const_piDot`)**:
   `(f + C)* = f* - C` and `(f - C)* = f* + C` under `TauCeti.piDotPairing`.
2. **Cartesian product and probability simplex (`prodFunctionSet`, `supportFun_prod`,
   `supportFun_stdSimplex_eq_sup'`)**: support function of a product set and maximum-coordinate
   representation of the support function of `ProbabilityTheory.IsProbDist`.
3. **Intersection (`supportFun_inter_le_add`, `exists_supportFun_inter_eq_add`)**: weak duality and
   strong infimal-convolution attainment under convex relative-interior qualification via
   `Convex.fenchel_rockafellar_duality_piDotPairing_intrinsicInterior`.
4. **Sum-of-convex-constraints sublevel sets (`sublevelSet`, `sumSublevelDualTerm`,
   `supportFun_sublevelSet_le`, `exists_supportFun_sublevelSet_eq`)**: weak duality and Slater-
   qualified strong duality via a 1D convex slope argument.

The inverse-weighted $\ell_2$ norm and its Fenchel conjugate (Lemma `lem:apphstar`) live in
`Papers/arxiv_2205_05015/InvWeightedSqrt.lean`.
-/

public section

namespace Papers.arxiv_2205_05015

open Set
open scoped BigOperators

private lemma coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-! ### 1. Constant shift for Fenchel conjugates -/

section ConstantShift

/-- Constant shift rule for the coordinate Fenchel conjugate: `(f + C)* = f* - C`. -/
theorem fenchelConjugate_add_const_piDot {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → EReal) (C : ℝ) (v : ι → ℝ) :
    TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (fun x ↦ f x + (C : EReal)) v =
      TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) f v - (C : EReal) :=
  TauCeti.fenchelConjugate_add_const (TauCeti.piDotPairing ι) f C v

/-- Subtracting a real constant adds that constant to the coordinate Fenchel conjugate. -/
theorem fenchelConjugate_sub_const_piDot {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → EReal) (C : ℝ) (v : ι → ℝ) :
    TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (fun x ↦ f x - (C : EReal)) v =
      TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) f v + (C : EReal) := by
  have h := TauCeti.fenchelConjugate_add_const (TauCeti.piDotPairing ι) f (-C) v
  simpa [sub_eq_add_neg, EReal.coe_neg] using h

end ConstantShift

/-! ### 2. Cartesian product and probability simplex support functions -/

section ProductAndSimplex

/-- Cartesian product of two coordinate function sets `A ⊆ (ι₁ → ℝ)` and `B ⊆ (ι₂ → ℝ)`
embedded into `ι₁ ⊕ ι₂ → ℝ`. -/
def prodFunctionSet {ι₁ ι₂ : Type*} (A : Set (ι₁ → ℝ)) (B : Set (ι₂ → ℝ)) :
    Set (ι₁ ⊕ ι₂ → ℝ) :=
  {p : ι₁ ⊕ ι₂ → ℝ | (fun i ↦ p (Sum.inl i)) ∈ A ∧ (fun j ↦ p (Sum.inr j)) ∈ B}

/-- Definitional formula for `prodFunctionSet`. -/
theorem prodFunctionSet_def {ι₁ ι₂ : Type*} (A : Set (ι₁ → ℝ)) (B : Set (ι₂ → ℝ)) :
    prodFunctionSet A B =
      {p : ι₁ ⊕ ι₂ → ℝ | (fun i ↦ p (Sum.inl i)) ∈ A ∧ (fun j ↦ p (Sum.inr j)) ∈ B} :=
  (rfl)

/-- Membership characterization for `prodFunctionSet`. -/
@[simp, grind =]
theorem mem_prodFunctionSet_iff {ι₁ ι₂ : Type*} {A : Set (ι₁ → ℝ)} {B : Set (ι₂ → ℝ)}
    {p : ι₁ ⊕ ι₂ → ℝ} :
    p ∈ prodFunctionSet A B ↔ (fun i ↦ p (Sum.inl i)) ∈ A ∧ (fun j ↦ p (Sum.inr j)) ∈ B :=
  (Iff.rfl)

/-- Nonemptiness of a product function set from nonemptiness of its factors. -/
theorem prodFunctionSet_nonempty {ι₁ ι₂ : Type*} {A : Set (ι₁ → ℝ)} {B : Set (ι₂ → ℝ)}
    (hA : A.Nonempty) (hB : B.Nonempty) : (prodFunctionSet A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  exact ⟨Sum.elim a b, by simp [ha, hb]⟩

/-- Convexity of a product function set from convexity of its factors. -/
theorem convex_prodFunctionSet {ι₁ ι₂ : Type*} {A : Set (ι₁ → ℝ)} {B : Set (ι₂ → ℝ)}
    (hA : Convex ℝ A) (hB : Convex ℝ B) : Convex ℝ (prodFunctionSet A B) := by
  intro p hp q hq a b ha hb hab
  rw [mem_prodFunctionSet_iff] at hp hq ⊢
  exact ⟨hA hp.1 hq.1 ha hb hab, hB hp.2 hq.2 ha hb hab⟩

private lemma piDotPairing_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p : ι₁ ⊕ ι₂ → ℝ) (v₁ : ι₁ → ℝ) (v₂ : ι₂ → ℝ) :
    TauCeti.piDotPairing (ι₁ ⊕ ι₂) p (Sum.elim v₁ v₂) =
      TauCeti.piDotPairing ι₁ (fun i ↦ p (Sum.inl i)) v₁ +
        TauCeti.piDotPairing ι₂ (fun j ↦ p (Sum.inr j)) v₂ := by
  simp [TauCeti.piDotPairing_apply, Fintype.sum_sum_type]

/-- Support function of a nonempty Cartesian product equals the sum of the factor support
functions. -/
theorem supportFun_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Set (ι₁ → ℝ)} {B : Set (ι₂ → ℝ)} (hA : A.Nonempty) (hB : B.Nonempty)
    (v₁ : ι₁ → ℝ) (v₂ : ι₂ → ℝ) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (ι₁ ⊕ ι₂))
        (prodFunctionSet A B) (Sum.elim v₁ v₂) =
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι₁) A v₁ +
        VariationalAnalysis.supportFun (TauCeti.piDotPairing ι₂) B v₂ := by
  set sAB := VariationalAnalysis.supportFun (TauCeti.piDotPairing (ι₁ ⊕ ι₂))
    (prodFunctionSet A B) (Sum.elim v₁ v₂)
  set sA := VariationalAnalysis.supportFun (TauCeti.piDotPairing ι₁) A v₁
  set sB := VariationalAnalysis.supportFun (TauCeti.piDotPairing ι₂) B v₂
  refine le_antisymm ?_ ?_
  · refine (VariationalAnalysis.supportFun_le_iff _).2 fun p hp ↦ ?_
    rw [mem_prodFunctionSet_iff] at hp
    rw [piDotPairing_sum_elim, EReal.coe_add]
    exact add_le_add (VariationalAnalysis.le_supportFun _ hp.1 v₁)
      (VariationalAnalysis.le_supportFun _ hp.2 v₂)
  · by_cases htop : sAB = ⊤
    · rw [htop]; exact le_top
    obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
    obtain ⟨p₀, hp₀⟩ := prodFunctionSet_nonempty ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
    have hsAB_bot : sAB ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VariationalAnalysis.le_supportFun _ hp₀ _)
    have hsA_bot : sA ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VariationalAnalysis.le_supportFun _ ha₀ _)
    have hsB_bot : sB ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VariationalAnalysis.le_supportFun _ hb₀ _)
    have hpair_le : ∀ x ∈ A, ∀ y ∈ B,
        TauCeti.piDotPairing ι₁ x v₁ + TauCeti.piDotPairing ι₂ y v₂ ≤
          sAB.toReal := fun x hx y hy ↦ by
      have hmem : Sum.elim x y ∈ prodFunctionSet A B := by simp [hx, hy]
      have hle : (TauCeti.piDotPairing (ι₁ ⊕ ι₂) (Sum.elim x y) (Sum.elim v₁ v₂) : EReal) ≤ sAB :=
        VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (ι₁ ⊕ ι₂)) hmem (Sum.elim v₁ v₂)
      rw [piDotPairing_sum_elim] at hle
      change ((TauCeti.piDotPairing ι₁ x v₁ + TauCeti.piDotPairing ι₂ y v₂ : ℝ) : EReal) ≤ sAB
        at hle
      rw [← EReal.coe_toReal htop hsAB_bot, EReal.coe_le_coe_iff] at hle
      exact hle
    have hsA_le : sA ≤ ((sAB.toReal - TauCeti.piDotPairing ι₂ b₀ v₂ : ℝ) : EReal) :=
      (VariationalAnalysis.supportFun_le_iff _).2 fun x hx ↦
        EReal.coe_le_coe_iff.2 (by linarith [hpair_le x hx b₀ hb₀])
    have hsA_top : sA ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsA_le
    have hsB_le : sB ≤ ((sAB.toReal - sA.toReal : ℝ) : EReal) :=
      (VariationalAnalysis.supportFun_le_iff _).2 fun y hy ↦ by
        have hxy : sA ≤ ((sAB.toReal - TauCeti.piDotPairing ι₂ y v₂ : ℝ) : EReal) :=
          (VariationalAnalysis.supportFun_le_iff _).2 fun x hx ↦
            EReal.coe_le_coe_iff.2 (by linarith [hpair_le x hx y hy])
        rw [← EReal.coe_toReal hsA_top hsA_bot, EReal.coe_le_coe_iff] at hxy
        exact EReal.coe_le_coe_iff.2 (by linarith)
    have hsB_top : sB ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsB_le
    rw [← EReal.coe_toReal hsA_top hsA_bot, ← EReal.coe_toReal hsB_top hsB_bot,
      ← EReal.coe_toReal htop hsAB_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hsB_top hsB_bot, EReal.coe_le_coe_iff] at hsB_le
    linarith

/-- Support function of the standard probability simplex `{p | ProbabilityTheory.IsProbDist p}`
equals the maximum coordinate of `w`. -/
theorem supportFun_stdSimplex_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing ι)
        {p : ι → ℝ | ProbabilityTheory.IsProbDist p} w =
      ((Finset.univ.sup' Finset.univ_nonempty w : ℝ) : EReal) := by
  classical
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  refine le_antisymm ?_ ?_
  · refine (VariationalAnalysis.supportFun_le_iff _).2 fun p hp ↦ ?_
    rw [Set.mem_ofPred_eq] at hp
    rw [EReal.coe_le_coe_iff, TauCeti.piDotPairing_apply]
    calc
      ∑ i : ι, p i * w i ≤ ∑ i : ι, p i * M :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ i)) (hp.nonneg i)
      _ = (∑ i : ι, p i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hp.sum_eq_one, one_mul]
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    let p₀ : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hp₀ : p₀ ∈ {p : ι → ℝ | ProbabilityTheory.IsProbDist p} :=
      ProbabilityTheory.isProbDist_ite_eq i₀
    have hval : TauCeti.piDotPairing ι p₀ w = M := by
      simp only [p₀, TauCeti.piDotPairing_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hi₀.symm
    calc
      (M : EReal) = (TauCeti.piDotPairing ι p₀ w : EReal) := by rw [hval]
      _ ≤ VariationalAnalysis.supportFun (TauCeti.piDotPairing ι)
            {p : ι → ℝ | ProbabilityTheory.IsProbDist p} w :=
        VariationalAnalysis.le_supportFun _ hp₀ w

end ProductAndSimplex

/-! ### 3. Support function of an intersection of convex sets -/

section Intersection

/-- Weak duality for the support function of an intersection:
`supportFun (A ∩ B) v ≤ supportFun A t + supportFun B w` whenever `t + w = v`. -/
theorem supportFun_inter_le_add {ι : Type*} [Fintype ι] (A B : Set (ι → ℝ))
    {t w v : ι → ℝ} (htw : t + w = v) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (A ∩ B) v ≤
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A t +
        VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) B w := by
  refine (VariationalAnalysis.supportFun_le_iff _).2 fun x hx ↦ ?_
  have hlin : TauCeti.piDotPairing ι x v =
      TauCeti.piDotPairing ι x t + TauCeti.piDotPairing ι x w := by
    rw [← htw, map_add]
  rw [hlin, EReal.coe_add]
  exact add_le_add (VariationalAnalysis.le_supportFun _ hx.1 t)
    (VariationalAnalysis.le_supportFun _ hx.2 w)

/-- Strong duality for the support function of an intersection of convex sets whose intrinsic
interiors meet. -/
theorem exists_supportFun_inter_eq_add {ι : Type*} [Fintype ι] {A B : Set (ι → ℝ)}
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hri : (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B).Nonempty) (v : ι → ℝ) :
    ∃ t w : ι → ℝ, t + w = v ∧
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (A ∩ B) v =
        VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A t +
          VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) B w := by
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hri
  have hx₀AB : x₀ ∈ A ∩ B := ⟨intrinsicInterior_subset hx₀A, intrinsicInterior_subset hx₀B⟩
  set sAB := VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (A ∩ B) v
  by_cases htop : sAB = ⊤
  · exact ⟨v, 0, add_zero v,
      le_antisymm (supportFun_inter_le_add A B (add_zero v)) (by rw [htop]; exact le_top)⟩
  have hsAB_bot : sAB ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VariationalAnalysis.le_supportFun _ hx₀AB v)
  let f : (ι → ℝ) → EReal := VariationalAnalysis.charIndicator A
  let g : (ι → ℝ) → EReal :=
    fun x ↦ VariationalAnalysis.charIndicator B x - (TauCeti.piDotPairing ι x v : EReal)
  have hf_conv : Convex ℝ {p : (ι → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hA
  have hg_conv : Convex ℝ {q : (ι → ℝ) × ℝ | g q.1 ≤ (q.2 : EReal)} := by
    let L : ((ι → ℝ) × ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ) :=
      { toFun q := (q.1, q.2 + TauCeti.piDotPairing ι q.1 v)
        map_add' q₁ q₂ := by ext <;> simp [map_add]; ring
        map_smul' r q := by ext <;> simp [map_smul, smul_eq_mul]; ring }
    have hpre : {q : (ι → ℝ) × ℝ | g q.1 ≤ (q.2 : EReal)} =
        L ⁻¹' {p : (ι → ℝ) × ℝ | VariationalAnalysis.charIndicator B p.1 ≤ (p.2 : EReal)} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, L, LinearMap.coe_mk, AddHom.coe_mk, g]
      by_cases hq : q.1 ∈ B
      · simp only [VariationalAnalysis.charIndicator_of_mem hq, zero_sub, ← EReal.coe_neg,
          EReal.coe_le_coe_iff, EReal.coe_nonneg]
        constructor <;> intro <;> linarith
      · simp [hq]
    rw [hpre]
    exact (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hB).linear_preimage L
  have hf_bot : ∀ x, f x ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot A
  have hg_bot : ∀ w, g w ≠ ⊥ := fun w ↦ by
    by_cases hw : w ∈ B <;> simp [g, hw, ← EReal.coe_neg]
  have hqual : (intrinsicInterior ℝ {x : ι → ℝ | f x ≠ ⊤} ∩
      intrinsicInterior ℝ {x : ι → ℝ | g x ≠ ⊤}).Nonempty := by
    have hdom_g : {x : ι → ℝ | g x ≠ ⊤} = B := by
      ext x; by_cases hx : x ∈ B <;> simp [g, hx, ← EReal.coe_neg]
    rw [VariationalAnalysis.setOf_charIndicator_ne_top A, hdom_g]
    exact ⟨x₀, hx₀A, hx₀B⟩
  have hμ_eq : (⨅ x : ι → ℝ, (f x + g x)) = -sAB := by
    refine le_antisymm ?_ ?_
    · have hS_le : sAB ≤ -(⨅ x : ι → ℝ, (f x + g x)) :=
        (VariationalAnalysis.supportFun_le_iff _).2 fun x hx ↦ by
          have hfx : f x + g x = (-(TauCeti.piDotPairing ι x v) : EReal) := by
            simp [f, g, hx.1, hx.2, ← EReal.coe_neg]
          have hle := iInf_le (fun y ↦ f y + g y) x
          rw [hfx, EReal.le_neg] at hle
          simpa [← EReal.coe_neg] using hle
      exact EReal.le_neg_of_le_neg hS_le
    · refine le_iInf fun x ↦ ?_
      by_cases hxA : x ∈ A
      · by_cases hxB : x ∈ B
        · have hfx : f x + g x = -(TauCeti.piDotPairing ι x v : EReal) := by
            simp [f, g, hxA, hxB, ← EReal.coe_neg]
          rw [hfx]
          exact EReal.neg_le_neg_iff.2
            (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing ι) (And.intro hxA hxB) v)
        · have htop_x : f x + g x = ⊤ := by simp [f, g, hxA, hxB]
          rw [htop_x]; exact le_top
      · have htop_x : f x + g x = ⊤ := by
          simp only [f, VariationalAnalysis.charIndicator_of_notMem hxA]
          exact EReal.top_add_of_ne_bot (hg_bot x)
        rw [htop_x]; exact le_top
  have hμ_bot : (⨅ x : ι → ℝ, (f x + g x)) ≠ ⊥ := by
    rw [hμ_eq]; simpa [EReal.neg_eq_bot_iff] using htop
  obtain ⟨-, ⟨t, hft_top, hgt_top, hgap⟩, -⟩ :=
    Convex.fenchel_rockafellar_duality_piDotPairing_intrinsicInterior
      hf_conv hg_conv hf_bot hg_bot hqual hμ_bot
  have hft_eq : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) f t =
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A t := by
    simp [f, VariationalAnalysis.fenchelConjugate_charIndicator]
  have hgt_eq : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) g (-t) =
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) B (v - t) := by
    rw [TauCeti.fenchelConjugate_apply, VariationalAnalysis.supportFun_apply]
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
    · by_cases hx : x ∈ B
      · have hval : (TauCeti.piDotPairing ι x (-t) : EReal) - g x =
            (TauCeti.piDotPairing ι x (v - t) : EReal) := by
          simp only [g, VariationalAnalysis.charIndicator_of_mem hx, zero_sub, map_neg, map_sub,
            EReal.coe_neg, EReal.coe_sub]
          rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub,
            EReal.coe_eq_coe_iff]
          ring
        rw [hval]
        exact le_biSup (fun z ↦ (TauCeti.piDotPairing ι z (v - t) : EReal)) hx
      · have hbot : (TauCeti.piDotPairing ι x (-t) : EReal) - g x = ⊥ := by simp [g, hx]
        rw [hbot]; exact bot_le
    · refine le_iSup_of_le x ?_
      simp only [g, VariationalAnalysis.charIndicator_of_mem hx, zero_sub, map_neg, map_sub,
        EReal.coe_neg, EReal.coe_sub]
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
  rw [hft_eq, hgt_eq, hμ_eq] at hgap
  rw [hft_eq] at hft_top; rw [hgt_eq] at hgt_top
  set sA := VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A t
  set sB := VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) B (v - t)
  have hsA_bot : sA ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (VariationalAnalysis.le_supportFun _ (intrinsicInterior_subset hx₀A) t)
  have hsB_bot : sB ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (VariationalAnalysis.le_supportFun _ (intrinsicInterior_subset hx₀B) (v - t))
  refine ⟨t, v - t, add_sub_cancel t v, ?_⟩
  change sAB = sA + sB
  rw [← EReal.coe_toReal htop hsAB_bot, ← EReal.coe_toReal hft_top hsA_bot,
    ← EReal.coe_toReal hgt_top hsB_bot] at hgap ⊢
  rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hgap
  rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
  linarith

end Intersection

/-! ### 4. Support function of a sum-of-convex-constraints sublevel set -/

section SublevelSum

/-- Sublevel set `{(x_j) | (∀ j, x_j ∈ D j) ∧ ∑ j, h j (x_j) ≤ 0}` in `κ × ι → ℝ`. -/
def sublevelSet {κ ι : Type*} [Fintype κ] (D : κ → Set (ι → ℝ)) (h : κ → (ι → ℝ) → ℝ) :
    Set (κ × ι → ℝ) :=
  {x : κ × ι → ℝ | (∀ j, (fun i ↦ x (j, i)) ∈ D j) ∧ ∑ j : κ, h j (fun i ↦ x (j, i)) ≤ 0}

/-- Definitional formula for `sublevelSet`. -/
theorem sublevelSet_def {κ ι : Type*} [Fintype κ] (D : κ → Set (ι → ℝ))
    (h : κ → (ι → ℝ) → ℝ) :
    sublevelSet D h =
      {x : κ × ι → ℝ | (∀ j, (fun i ↦ x (j, i)) ∈ D j) ∧ ∑ j : κ, h j (fun i ↦ x (j, i)) ≤ 0} :=
  (rfl)

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {κ ι : Type*} [Fintype κ] {D : κ → Set (ι → ℝ)}
    {h : κ → (ι → ℝ) → ℝ} {x : κ × ι → ℝ} :
    x ∈ sublevelSet D h ↔
      (∀ j, (fun i ↦ x (j, i)) ∈ D j) ∧ ∑ j : κ, h j (fun i ↦ x (j, i)) ≤ 0 :=
  (Iff.rfl)

/-- Dual objective at multiplier `c ≥ 0` for the support function of a sum-of-convex-constraints
sublevel set, handling both `c = 0` and `c > 0`. -/
noncomputable def sumSublevelDualTerm {κ ι : Type*} [Fintype κ] [Fintype ι]
    (D : κ → Set (ι → ℝ)) (h : κ → (ι → ℝ) → ℝ) (v : κ → ι → ℝ) (c : ℝ) : EReal := by
  classical
  exact if c = 0 then
      ∑ j : κ, VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (D j) (v j)
    else (c : EReal) * ∑ j : κ,
      ⨆ x ∈ D j, ((TauCeti.piDotPairing ι x (c⁻¹ • v j) - h j x : ℝ) : EReal)

/-- Definitional formula for `sumSublevelDualTerm`. -/
theorem sumSublevelDualTerm_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (D : κ → Set (ι → ℝ)) (h : κ → (ι → ℝ) → ℝ) (v : κ → ι → ℝ) :
    sumSublevelDualTerm D h v = by
      classical
      exact fun c ↦ if c = 0 then
          ∑ j : κ, VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (D j) (v j)
        else (c : EReal) * ∑ j : κ,
          ⨆ x ∈ D j, ((TauCeti.piDotPairing ι x (c⁻¹ • v j) - h j x : ℝ) : EReal) :=
  (rfl)

/-- Pointwise evaluation formula for `sumSublevelDualTerm`. -/
theorem sumSublevelDualTerm_apply {κ ι : Type*} [Fintype κ] [Fintype ι]
    (D : κ → Set (ι → ℝ)) (h : κ → (ι → ℝ) → ℝ) (v : κ → ι → ℝ) (c : ℝ) :
    sumSublevelDualTerm D h v c = by
      classical
      exact if c = 0 then
          ∑ j : κ, VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (D j) (v j)
        else (c : EReal) * ∑ j : κ,
          ⨆ x ∈ D j, ((TauCeti.piDotPairing ι x (c⁻¹ • v j) - h j x : ℝ) : EReal) :=
  (rfl)

/-- Evaluation of `sumSublevelDualTerm` at `c = 0`. -/
@[simp, grind =]
theorem sumSublevelDualTerm_zero {κ ι : Type*} [Fintype κ] [Fintype ι]
    (D : κ → Set (ι → ℝ)) (h : κ → (ι → ℝ) → ℝ) (v : κ → ι → ℝ) :
    sumSublevelDualTerm D h v 0 =
      ∑ j : κ, VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (D j) (v j) := by
  classical
  rw [sumSublevelDualTerm_apply]
  exact ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0

/-- Evaluation of `sumSublevelDualTerm` at `c > 0`. -/
theorem sumSublevelDualTerm_of_pos {κ ι : Type*} [Fintype κ] [Fintype ι]
    (D : κ → Set (ι → ℝ)) (h : κ → (ι → ℝ) → ℝ) (v : κ → ι → ℝ) {c : ℝ} (hc : 0 < c) :
    sumSublevelDualTerm D h v c =
      (c : EReal) * ∑ j : κ,
        ⨆ x ∈ D j, ((TauCeti.piDotPairing ι x (c⁻¹ • v j) - h j x : ℝ) : EReal) := by
  classical
  rw [sumSublevelDualTerm_apply]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc.ne'

private lemma piDotPairing_prod_uncurry {κ ι : Type*} [Fintype κ] [Fintype ι]
    (x : κ × ι → ℝ) (v : κ → ι → ℝ) :
    TauCeti.piDotPairing (κ × ι) x (Function.uncurry v) =
      ∑ j : κ, TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (v j) := by
  simp [TauCeti.piDotPairing_apply, Fintype.sum_prod_type]

/-- Weak duality for the support function of a sum-of-convex-constraints sublevel set. -/
theorem supportFun_sublevelSet_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    (D : κ → Set (ι → ℝ)) (h : κ → (ι → ℝ) → ℝ) (v : κ → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (κ × ι))
        (sublevelSet D h) (Function.uncurry v) ≤
      sumSublevelDualTerm D h v c := by
  refine (VariationalAnalysis.supportFun_le_iff _).2 fun x hx ↦ ?_
  rw [mem_sublevelSet_iff] at hx
  rcases hx with ⟨hxD, hxh⟩
  rw [piDotPairing_prod_uncurry]
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [sumSublevelDualTerm_zero, coe_finset_sum]
    exact Finset.sum_le_sum fun j _ ↦ VariationalAnalysis.le_supportFun _ (hxD j) (v j)
  · rw [sumSublevelDualTerm_of_pos D h v hcpos]
    have hsum_le :
        ((∑ j : κ, (c⁻¹ * TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (v j) -
            h j (fun i ↦ x (j, i))) : ℝ) : EReal) ≤
          ∑ j : κ, ⨆ z ∈ D j,
            ((TauCeti.piDotPairing ι z (c⁻¹ • v j) - h j z : ℝ) : EReal) := by
      rw [coe_finset_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hterm : TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (c⁻¹ • v j) -
          h j (fun i ↦ x (j, i)) =
          c⁻¹ * TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (v j) - h j (fun i ↦ x (j, i)) := by
        rw [map_smul, smul_eq_mul]
      rw [← hterm]
      exact le_biSup (fun z ↦ ((TauCeti.piDotPairing ι z (c⁻¹ • v j) - h j z : ℝ) : EReal))
        (hxD j)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (EReal.coe_nonneg.2 hcpos.le)
    have hleft :
        ((∑ j : κ, TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (v j) : ℝ) : EReal) ≤
          (c : EReal) *
            ((∑ j : κ, (c⁻¹ * TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (v j) -
              h j (fun i ↦ x (j, i))) : ℝ) : EReal) := by
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hcalc : c * ∑ j : κ, (c⁻¹ * TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (v j) -
          h j (fun i ↦ x (j, i))) =
          ∑ j : κ, TauCeti.piDotPairing ι (fun i ↦ x (j, i)) (v j) -
            c * ∑ j : κ, h j (fun i ↦ x (j, i)) := by
        simp only [Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul,
          Finset.sum_sub_distrib]
      rw [hcalc]
      nlinarith
    exact hleft.trans hmul

private lemma sum_biSup_coe_le {κ α : Type*} [Fintype κ] (D : κ → Set α)
    (hD : ∀ j, (D j).Nonempty) (F : κ → α → ℝ) (M : ℝ)
    (hM : ∀ x : κ → α, (∀ j, x j ∈ D j) → ∑ j : κ, F j (x j) ≤ M) :
    ∑ j : κ, (⨆ y ∈ D j, (F j y : EReal)) ≤ (M : EReal) := by
  classical
  by_cases hκ : IsEmpty κ
  · have h0 : 0 ≤ M := by
      simpa using hM (fun j ↦ False.elim (hκ.false j)) (fun j ↦ False.elim (hκ.false j))
    simp [h0]
  have hne : Nonempty κ := not_isEmpty_iff.1 hκ
  let x₀ : κ → α := fun j ↦ (hD j).some
  have hx₀ : ∀ j, x₀ j ∈ D j := fun j ↦ (hD j).some_mem
  let s : κ → ℝ := fun j ↦ sSup (F j '' D j)
  have hbdd : ∀ j, BddAbove (F j '' D j) := fun j ↦
    ⟨M - ∑ k ∈ Finset.univ.erase j, F k (x₀ k), by
      rintro _ ⟨y, hy, rfl⟩
      have hupd : ∀ k, Function.update x₀ j y k ∈ D k := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using hy
        · simp [Function.update_of_ne hkj, hx₀ k]
      have hle := hM (Function.update x₀ j y) hupd
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ F k (Function.update x₀ j y k))
        (Finset.mem_univ j), Function.update_self] at hle
      have hrest : ∑ k ∈ Finset.univ.erase j, F k (Function.update x₀ j y k) =
          ∑ k ∈ Finset.univ.erase j, F k (x₀ k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      linarith⟩
  have hsum_s : ∑ j : κ, s j ≤ M := by
    by_contra! hgt
    set ε : ℝ := (∑ j : κ, s j - M) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    set n : ℝ := (Fintype.card κ : ℝ)
    have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
    have hex : ∀ j, ∃ y ∈ D j, s j - ε / n < F j y := fun j ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hygt⟩ :=
        exists_lt_of_lt_csSup ((hD j).image (F j)) (by linarith [div_pos hε hn] :
          s j - ε / n < sSup (F j '' D j))
      exact ⟨y, hy, hygt⟩
    choose y hyD hygt using hex
    have hsum_y : ∑ j : κ, (s j - ε / n) < ∑ j : κ, F j (y j) :=
      Finset.sum_lt_sum (fun j _ ↦ (hygt j).le) ⟨Classical.arbitrary κ, Finset.mem_univ _, hygt _⟩
    have hsum_left : ∑ j : κ, (s j - ε / n) = ∑ j : κ, s j - ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change ∑ j : κ, s j - n * (ε / n) = ∑ j : κ, s j - ε
      rw [mul_div_cancel₀ _ hn.ne']
    have hyM := hM y hyD
    dsimp [ε] at hsum_left
    linarith
  calc
    ∑ j : κ, (⨆ y ∈ D j, (F j y : EReal)) ≤ ∑ j : κ, (s j : EReal) :=
      Finset.sum_le_sum fun j _ ↦ iSup₂_le fun y hy ↦
        EReal.coe_le_coe_iff.2 (le_csSup (hbdd j) ⟨y, hy, rfl⟩)
    _ = ((∑ j : κ, s j : ℝ) : EReal) := (coe_finset_sum _ _).symm
    _ ≤ (M : EReal) := EReal.coe_le_coe_iff.2 hsum_s

/-- Strong duality for the support function of a sum-of-convex-constraints sublevel set under
Slater's condition. -/
theorem exists_supportFun_sublevelSet_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    {D : κ → Set (ι → ℝ)} {h : κ → (ι → ℝ) → ℝ}
    (hD : ∀ j, Convex ℝ (D j)) (hh : ∀ j, ConvexOn ℝ (D j) (h j))
    (hslater : ∃ x₀ : κ → ι → ℝ, (∀ j, x₀ j ∈ D j) ∧ ∑ j : κ, h j (x₀ j) < 0)
    (v : κ → ι → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (κ × ι))
          (sublevelSet D h) (Function.uncurry v) =
        sumSublevelDualTerm D h v c := by
  classical
  obtain ⟨x₀, hx₀D, hx₀h⟩ := hslater
  set supVal := VariationalAnalysis.supportFun (TauCeti.piDotPairing (κ × ι))
    (sublevelSet D h) (Function.uncurry v)
  have hx₀_mem : Function.uncurry x₀ ∈ sublevelSet D h := (mem_sublevelSet_iff).2 ⟨hx₀D, hx₀h.le⟩
  have hsup_bot : supVal ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VariationalAnalysis.le_supportFun _ hx₀_mem _)
  by_cases hsup_top : supVal = ⊤
  · exact ⟨0, le_rfl,
      le_antisymm (supportFun_sublevelSet_le D h v le_rfl) (by rw [hsup_top]; exact le_top)⟩
  let φ : ℝ → EReal := fun r ↦
    ⨅ x : κ → ι → ℝ, if (∀ j, x j ∈ D j) ∧ ∑ j : κ, h j (x j) ≤ r then
      ((-(∑ j : κ, TauCeti.piDotPairing ι (x j) (v j)) : ℝ) : EReal) else ⊤
  have hφ_le_of : ∀ {r : ℝ} {x : κ → ι → ℝ}, (∀ j, x j ∈ D j) → ∑ j : κ, h j (x j) ≤ r →
      φ r ≤ ((-(∑ j : κ, TauCeti.piDotPairing ι (x j) (v j)) : ℝ) : EReal) :=
    fun {r x} hxD hxh ↦
      le_trans (iInf_le _ x) (ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hxD, hxh⟩ hnot).le
  have hφ0_eq : φ 0 = -supVal := by
    refine le_antisymm ?_ ?_
    · have hle : supVal ≤ -φ 0 := (VariationalAnalysis.supportFun_le_iff _).2 fun y hy ↦ by
        rw [mem_sublevelSet_iff] at hy
        rw [piDotPairing_prod_uncurry, EReal.le_neg]
        simpa [← EReal.coe_neg] using hφ_le_of hy.1 hy.2
      exact EReal.le_neg_of_le_neg hle
    · refine le_iInf fun x ↦ ?_
      by_cases hx : (∀ j, x j ∈ D j) ∧ ∑ j : κ, h j (x j) ≤ 0
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot]
        have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (κ × ι))
          ((mem_sublevelSet_iff (D := D) (h := h) (x := Function.uncurry x)).2 hx)
          (Function.uncurry v)
        rw [piDotPairing_prod_uncurry] at hle
        exact EReal.neg_le_neg_iff.2 hle
      · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hx]; exact le_top
  have hφ0_top : φ 0 ≠ ⊤ := by rw [hφ0_eq]; simpa using hsup_bot
  have hφ0_bot : φ 0 ≠ ⊥ := by rw [hφ0_eq]; simpa using hsup_top
  have hφ_anti : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → φ r₂ ≤ φ r₁ := fun {r₁ r₂} hr ↦
    iInf_mono fun x ↦ by
      by_cases hx₁ : (∀ j, x j ∈ D j) ∧ ∑ j : κ, h j (x j) ≤ r₁
      · have hx₂ : (∀ j, x j ∈ D j) ∧ ∑ j : κ, h j (x j) ≤ r₂ := ⟨hx₁.1, hx₁.2.trans hr⟩
        simp [hx₁, hx₂]
      · simp [hx₁]
  set η : ℝ := -(∑ j : κ, h j (x₀ j))
  have hη : 0 < η := by dsimp [η]; linarith
  have hφ_ne_bot : ∀ r : ℝ, φ r ≠ ⊥ := fun r ↦ by
    rcases le_or_gt r 0 with hr | hr
    · exact ne_bot_of_le_ne_bot hφ0_bot (hφ_anti hr)
    · set θ : ℝ := η / (η + r)
      have hθ0 : 0 < θ := div_pos hη (by linarith)
      have h1θ : 0 < 1 - θ := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
      have hcomb_r : (1 - θ) * (-η) + θ * r = 0 := by
        dsimp [θ]; field_simp [show η + r ≠ 0 by linarith]; ring
      let B₀ : ℝ := ((φ 0).toReal + (1 - θ) * ∑ j : κ, TauCeti.piDotPairing ι (x₀ j) (v j)) / θ
      refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot B₀) (le_iInf fun x ↦ ?_)
      by_cases hx : (∀ j, x j ∈ D j) ∧ ∑ j : κ, h j (x j) ≤ r
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot, EReal.coe_le_coe_iff]
        let y : κ → ι → ℝ := fun j ↦ (1 - θ) • x₀ j + θ • x j
        have hyD : ∀ j, y j ∈ D j := fun j ↦
          hD j (hx₀D j) (hx.1 j) h1θ.le hθ0.le (sub_add_cancel 1 θ)
        have hyh : ∑ j : κ, h j (y j) ≤ 0 := by
          have hconv : ∀ j, h j (y j) ≤ (1 - θ) * h j (x₀ j) + θ * h j (x j) := fun j ↦ by
            simpa [y, smul_eq_mul] using
              (hh j).2 (hx₀D j) (hx.1 j) h1θ.le hθ0.le (sub_add_cancel 1 θ)
          have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hconv j
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
          have hη_eq : ∑ j : κ, h j (x₀ j) = -η := by dsimp [η]; ring
          rw [hη_eq] at hsum
          have hr_mul := mul_le_mul_of_nonneg_left hx.2 hθ0.le
          linarith
        have hy_le := hφ_le_of hyD hyh
        rw [← EReal.coe_toReal hφ0_top hφ0_bot, EReal.coe_le_coe_iff] at hy_le
        have hlin : ∑ j : κ, TauCeti.piDotPairing ι (y j) (v j) =
            (1 - θ) * ∑ j : κ, TauCeti.piDotPairing ι (x₀ j) (v j) +
              θ * ∑ j : κ, TauCeti.piDotPairing ι (x j) (v j) := by
          simp only [y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
        rw [hlin] at hy_le
        dsimp [B₀]; rw [div_le_iff₀ hθ0]; linarith
      · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hx]; exact le_top
  have hφ_neg_eta : φ (-η) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hφ_le_of hx₀D (by dsimp [η]; linarith))
  let ψ : ℝ → ℝ := fun r ↦ (φ r).toReal
  have hψ_conv : ∀ {r₁ r₂ a b : ℝ}, φ r₁ ≠ ⊤ → φ r₂ ≠ ⊤ → 0 ≤ a → 0 ≤ b → a + b = 1 →
      φ (a * r₁ + b * r₂) ≠ ⊤ ∧ ψ (a * r₁ + b * r₂) ≤ a * ψ r₁ + b * ψ r₂ := by
    intro r₁ r₂ a b hr₁ hr₂ ha hb hab
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hr₂]
    rcases eq_or_lt_of_le hb with rfl | _
    · have ha1 : a = 1 := by linarith
      subst ha1; simp [hr₁]
    have hbound : ∀ ε : ℝ, 0 < ε →
        φ (a * r₁ + b * r₂) ≤ ((a * ψ r₁ + b * ψ r₂ + ε : ℝ) : EReal) := fun ε hε ↦ by
      have hlt₁ : φ r₁ < ((ψ r₁ + ε : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hr₁ (hφ_ne_bot r₁), EReal.coe_lt_coe_iff]; linarith
      have hlt₂ : φ r₂ < ((ψ r₂ + ε : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hr₂ (hφ_ne_bot r₂), EReal.coe_lt_coe_iff]; linarith
      obtain ⟨x₁, hx₁_lt⟩ := iInf_lt_iff.1 hlt₁
      obtain ⟨x₂, hx₂_lt⟩ := iInf_lt_iff.1 hlt₂
      have hx₁_cond : (∀ j, x₁ j ∈ D j) ∧ ∑ j : κ, h j (x₁ j) ≤ r₁ := by
        by_contra hnot
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot] at hx₁_lt
        exact not_lt_of_ge (le_top : ((ψ r₁ + ε : ℝ) : EReal) ≤ ⊤) hx₁_lt
      have hx₂_cond : (∀ j, x₂ j ∈ D j) ∧ ∑ j : κ, h j (x₂ j) ≤ r₂ := by
        by_contra hnot
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot] at hx₂_lt
        exact not_lt_of_ge (le_top : ((ψ r₂ + ε : ℝ) : EReal) ≤ ⊤) hx₂_lt
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx₁_cond hnot, EReal.coe_lt_coe_iff] at hx₁_lt
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx₂_cond hnot, EReal.coe_lt_coe_iff] at hx₂_lt
      let x : κ → ι → ℝ := fun j ↦ a • x₁ j + b • x₂ j
      have hxD : ∀ j, x j ∈ D j := fun j ↦ hD j (hx₁_cond.1 j) (hx₂_cond.1 j) ha hb hab
      have hxh : ∑ j : κ, h j (x j) ≤ a * r₁ + b * r₂ := by
        have hconv : ∀ j, h j (x j) ≤ a * h j (x₁ j) + b * h j (x₂ j) := fun j ↦ by
          simpa [x, smul_eq_mul] using (hh j).2 (hx₁_cond.1 j) (hx₂_cond.1 j) ha hb hab
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hconv j
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        nlinarith [hx₁_cond.2, hx₂_cond.2]
      have hlin : ∑ j : κ, TauCeti.piDotPairing ι (x j) (v j) =
          a * ∑ j : κ, TauCeti.piDotPairing ι (x₁ j) (v j) +
            b * ∑ j : κ, TauCeti.piDotPairing ι (x₂ j) (v j) := by
        simp only [x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
      refine (hφ_le_of hxD hxh).trans (EReal.coe_le_coe_iff.2 ?_)
      rw [hlin]; nlinarith
    have htop_c : φ (a * r₁ + b * r₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound 1 zero_lt_one)
    refine ⟨htop_c, ?_⟩
    by_contra! hgt
    have hle := hbound ((ψ (a * r₁ + b * r₂) - (a * ψ r₁ + b * ψ r₂)) / 2) (by linarith)
    rw [← EReal.coe_toReal htop_c (hφ_ne_bot _), EReal.coe_le_coe_iff] at hle
    linarith
  have hφ_pos_top : ∀ {r : ℝ}, 0 ≤ r → φ r ≠ ⊤ := fun {r} hr ↦
    ne_top_of_le_ne_top hφ0_top (hφ_anti hr)
  have hslope_le : ∀ {r₁ r₂ : ℝ}, r₁ < 0 → φ r₁ ≠ ⊤ → 0 < r₂ →
      (ψ r₁ - ψ 0) / r₁ ≤ (ψ r₂ - ψ 0) / r₂ := fun {r₁ r₂} hr₁ htop₁ hr₂ ↦ by
    have hden : 0 < r₂ - r₁ := by linarith
    have hconv := (hψ_conv htop₁ (hφ_pos_top hr₂.le) (div_nonneg hr₂.le hden.le)
      (div_nonneg (neg_nonneg.2 hr₁.le) hden.le)
      (by rw [← add_div, div_eq_one_iff_eq hden.ne']; ring)).2
    have hcomb : r₂ / (r₂ - r₁) * r₁ + (-r₁) / (r₂ - r₁) * r₂ = 0 := by
      field_simp [hden.ne']; ring
    rw [hcomb] at hconv
    have hmul : (r₂ - r₁) * ψ 0 ≤ r₂ * ψ r₁ - r₁ * ψ r₂ := by
      have h1 := mul_le_mul_of_nonneg_left hconv hden.le
      have h2 : (r₂ - r₁) * (r₂ / (r₂ - r₁) * ψ r₁ + (-r₁) / (r₂ - r₁) * ψ r₂) =
          r₂ * ψ r₁ - r₁ * ψ r₂ := by field_simp [hden.ne']; ring
      linarith
    rw [div_le_iff_of_neg hr₁, div_mul_eq_mul_div, div_le_iff₀ hr₂]
    linarith
  let S : Set ℝ := {s : ℝ | ∃ r : ℝ, r < 0 ∧ φ r ≠ ⊤ ∧ s = (ψ r - ψ 0) / r}
  have hS_ne : S.Nonempty := ⟨(ψ (-η) - ψ 0) / (-η), -η, by linarith, hφ_neg_eta, rfl⟩
  have hS_bdd : BddAbove S := ⟨(ψ 1 - ψ 0) / 1, by
    rintro _ ⟨r, hr, htop_r, rfl⟩; exact hslope_le hr htop_r zero_lt_one⟩
  set s : ℝ := sSup S
  set c : ℝ := -s
  have hψ1_le : ψ 1 ≤ ψ 0 := by
    have hle := hφ_anti (zero_le_one : (0 : ℝ) ≤ 1)
    rw [← EReal.coe_toReal (hφ_pos_top zero_le_one) (hφ_ne_bot 1),
      ← EReal.coe_toReal hφ0_top hφ0_bot, EReal.coe_le_coe_iff] at hle
    exact hle
  have hs_nonpos : s ≤ 0 := by
    have hs_le1 : s ≤ (ψ 1 - ψ 0) / 1 := csSup_le hS_ne fun _ ⟨r, hr, htop_r, hr_eq⟩ ↦ by
      rw [hr_eq]; exact hslope_le hr htop_r zero_lt_one
    linarith
  have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
  have hline : ∀ r : ℝ, φ r ≠ ⊤ → ψ 0 ≤ ψ r + c * r := fun r htop_r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hmul := mul_le_mul_of_nonpos_right (le_csSup hS_bdd ⟨r, hr, htop_r, rfl⟩) hr.le
      rw [div_mul_cancel₀ _ hr.ne] at hmul; dsimp [c]; linarith
    · linarith
    · have hs_le : s ≤ (ψ r - ψ 0) / r := csSup_le hS_ne fun _ ⟨r₁, hr₁, htop₁, hr₁_eq⟩ ↦ by
        rw [hr₁_eq]; exact hslope_le hr₁ htop₁ hr
      have hmul := mul_le_mul_of_nonneg_right hs_le hr.le
      rw [div_mul_cancel₀ _ hr.ne'] at hmul; dsimp [c]; linarith
  have hψ0_eq : ψ 0 = -supVal.toReal := by
    have h0 : φ 0 = ((-supVal.toReal : ℝ) : EReal) := by
      rw [hφ0_eq, ← EReal.coe_toReal hsup_top hsup_bot, ← EReal.coe_neg, EReal.toReal_coe]
    dsimp [ψ]; rw [h0, EReal.toReal_coe]
  have hmain_bound : ∀ x : κ → ι → ℝ, (∀ j, x j ∈ D j) →
      ∑ j : κ, (TauCeti.piDotPairing ι (x j) (v j) - c * h j (x j)) ≤ supVal.toReal := by
    intro x hxD
    set r : ℝ := ∑ j : κ, h j (x j)
    have hφr_le := hφ_le_of hxD (le_refl r)
    have hφr_top : φ r ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hφr_le
    rw [← EReal.coe_toReal hφr_top (hφ_ne_bot r), EReal.coe_le_coe_iff] at hφr_le
    have hstep := hline r hφr_top
    rw [hψ0_eq] at hstep
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  refine ⟨c, hc_nonneg, le_antisymm (supportFun_sublevelSet_le D h v hc_nonneg) ?_⟩
  rcases eq_or_lt_of_le hc_nonneg with h0 | hcpos
  · rw [← h0, sumSublevelDualTerm_zero]
    have hbound' : ∀ x : κ → ι → ℝ, (∀ j, x j ∈ D j) →
        ∑ j : κ, TauCeti.piDotPairing ι (x j) (v j) ≤ supVal.toReal := fun x hxD ↦ by
      simpa [← h0] using hmain_bound x hxD
    have hsum := sum_biSup_coe_le D (fun j ↦ ⟨x₀ j, hx₀D j⟩)
      (fun j z ↦ TauCeti.piDotPairing ι z (v j)) supVal.toReal hbound'
    calc
      ∑ j : κ, VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) (D j) (v j)
          = ∑ j : κ, ⨆ z ∈ D j, (TauCeti.piDotPairing ι z (v j) : EReal) :=
        Finset.sum_congr rfl fun j _ ↦ VariationalAnalysis.supportFun_apply _ _ _
      _ ≤ (supVal.toReal : EReal) := hsum
      _ = supVal := EReal.coe_toReal hsup_top hsup_bot
  · rw [sumSublevelDualTerm_of_pos D h v hcpos]
    have hbound' : ∀ x : κ → ι → ℝ, (∀ j, x j ∈ D j) →
        ∑ j : κ, (TauCeti.piDotPairing ι (x j) (c⁻¹ • v j) - h j (x j)) ≤
          c⁻¹ * supVal.toReal := fun x hxD ↦ by
      have hcalc : ∑ j : κ, (TauCeti.piDotPairing ι (x j) (c⁻¹ • v j) - h j (x j)) =
          c⁻¹ * ∑ j : κ, (TauCeti.piDotPairing ι (x j) (v j) - c * h j (x j)) := by
        simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hcpos.ne', one_mul]
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left (hmain_bound x hxD) (inv_nonneg.2 hcpos.le)
    have hsum := sum_biSup_coe_le D (fun j ↦ ⟨x₀ j, hx₀D j⟩)
      (fun j z ↦ TauCeti.piDotPairing ι z (c⁻¹ • v j) - h j z) (c⁻¹ * supVal.toReal) hbound'
    have hmul := mul_le_mul_of_nonneg_left hsum (EReal.coe_nonneg.2 hcpos.le)
    have hrhs : (c : EReal) * ((c⁻¹ * supVal.toReal : ℝ) : EReal) = supVal := by
      rw [← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul,
        EReal.coe_toReal hsup_top hsup_bot]
    exact hmul.trans_eq hrhs

end SublevelSum

end Papers.arxiv_2205_05015
