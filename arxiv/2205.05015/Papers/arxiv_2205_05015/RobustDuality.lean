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

public import PaperLib.Optimization.VariationalAnalysis.ConcaveRobust
public import Papers.arxiv_2205_05015.Model
public import Papers.arxiv_2205_05015.SupportCalculus

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Robust Optimization Fenchel Duality and Utility Conjugate

Formalization of Section `\ref{sec:robustopt}`, Lemma `\ref{lem:EDstar}`, equation
`\eqref{eq:robuti2}`, and Appendix B of Goseling and Lopuhaä-Zwakenberg (`arXiv:2205.05015v1`):

1. **Robust constraint Fenchel duality (`robustConstraint_iff_exists_concaveConjugate_le`,
   `forall_le_of_exists_concaveConjugate_le`)**: equivalence of `∀ a ∈ A ∩ domA, h a ≤ 0` and
   `∃ v, supportFun A v ≤ concaveConjugate h domA v` for convex `A` and concave `h` on `domA`
   under intrinsic-interior qualification via
   `Convex.fenchel_rockafellar_duality_piDotPairing_intrinsicInterior`, plus unconditional weak
   duality.
2. **Affine concave conjugate (`concaveConjugate_affine_univ`)**: closed-form concave conjugate of
   an affine function `a ↦ ⟪a, b⟫ + c` on `ι → ℝ` (Appendix B).
3. **Distortion excess conjugate and robust utility dual (`distortionExcess`,
   `concaveConjugate_distortionExcess`, `forall_expectedDistortion_le_iff_supportFun_le`)**:
   closed form of `E_{D*}(v, P_{Y|SU})` (Lemma `\ref{lem:EDstar}`) and support-function
   reformulation `\eqref{eq:robuti2}` of the robust expected-distortion constraint.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_05015

section RobustConstraintDuality

private lemma injective_flip_piDotPairing (ι : Type*) [Fintype ι] :
    Function.Injective (TauCeti.piDotPairing ι).flip := by
  classical
  intro v₁ v₂ hv
  ext i
  have hi := DFunLike.congr_fun hv (Pi.single i 1)
  simpa [LinearMap.flip_apply, TauCeti.piDotPairing_apply, Pi.single_apply] using hi

private lemma ereal_le_sub_coe_iff {x y : EReal} {c : ℝ} :
    x ≤ y - (c : EReal) ↔ x + (c : EReal) ≤ y := by
  cases x <;> cases y <;> simp [← EReal.coe_sub, ← EReal.coe_add, le_sub_iff_add_le]

private lemma ereal_sub_coe_le_iff {x y : EReal} {c : ℝ} :
    x - (c : EReal) ≤ y ↔ x ≤ y + (c : EReal) := by
  cases x <;> cases y <;> simp [← EReal.coe_sub, ← EReal.coe_add]

/-- Weak duality for a robust constraint: existence of `v` with
`supportFun A v ≤ concaveConjugate h domA v` implies `∀ a ∈ A ∩ domA, h a ≤ 0`. -/
theorem forall_le_of_exists_concaveConjugate_le
    {ι : Type*} [Fintype ι] {A domA : Set (ι → ℝ)} {h : (ι → ℝ) → ℝ}
    (hex : ∃ v : ι → ℝ,
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A v ≤
        VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι) h domA v) :
    ∀ a ∈ A ∩ domA, h a ≤ 0 := by
  obtain ⟨v, hv⟩ := hex
  intro a ⟨haA, haDom⟩
  have h1 : (TauCeti.piDotPairing ι a v : EReal) ≤
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A v :=
    VariationalAnalysis.le_supportFun (TauCeti.piDotPairing ι) haA v
  have h2 : VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι) h domA v ≤
      ((TauCeti.piDotPairing ι a v - h a : ℝ) : EReal) :=
    VariationalAnalysis.concaveConjugate_le (TauCeti.piDotPairing ι) h haDom v
  have h3 := (h1.trans hv).trans h2
  rw [EReal.coe_le_coe_iff] at h3
  linarith

/-- Fenchel duality for robust constraints (`\ref{th:rc_dual}`): for convex `A`, concave
`h` on `domA`, and `(intrinsicInterior ℝ A ∩ intrinsicInterior ℝ domA).Nonempty`,
`∀ a ∈ A ∩ domA, h a ≤ 0` holds iff `∃ v, supportFun A v ≤ concaveConjugate h domA v`. -/
theorem robustConstraint_iff_exists_concaveConjugate_le
    {ι : Type*} [Fintype ι] {A domA : Set (ι → ℝ)} {h : (ι → ℝ) → ℝ}
    (hA : Convex ℝ A) (hh : ConcaveOn ℝ domA h)
    (hri : (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ domA).Nonempty) :
    (∀ a ∈ A ∩ domA, h a ≤ 0) ↔
      ∃ v : ι → ℝ,
        VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A v ≤
          VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι) h domA v := by
  classical
  refine ⟨fun hle ↦ ?_, forall_le_of_exists_concaveConjugate_le⟩
  let f : (ι → ℝ) → EReal := VariationalAnalysis.charIndicator A
  let g : (ι → ℝ) → EReal := fun y ↦ ((-h y : ℝ) : EReal) + TauCeti.erealIndicator domA y
  have hf_bot : ∀ x, f x ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot A
  have hg_bot : ∀ y, g y ≠ ⊥ := fun y ↦ by
    by_cases hy : y ∈ domA <;>
      simp [g, hy, TauCeti.erealIndicator_of_mem, TauCeti.erealIndicator_of_notMem]
  have hf_conv : Convex ℝ {p : (ι → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hA
  have hg_conv : Convex ℝ {q : (ι → ℝ) × ℝ | g q.1 ≤ (q.2 : EReal)} := by
    have hg_ite : g = fun y ↦ if y ∈ domA then ((-h y : ℝ) : EReal) else ⊤ := funext fun y ↦ by
      by_cases hy : y ∈ domA <;>
        simp [g, hy, TauCeti.erealIndicator_of_mem, TauCeti.erealIndicator_of_notMem]
    rw [hg_ite]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.1 hh.neg
  have hdom_f : {x : ι → ℝ | f x ≠ ⊤} = A := VariationalAnalysis.setOf_charIndicator_ne_top A
  have hdom_g : {y : ι → ℝ | g y ≠ ⊤} = domA := by
    ext y
    by_cases hy : y ∈ domA <;>
      simp [g, hy, TauCeti.erealIndicator_of_mem, TauCeti.erealIndicator_of_notMem]
  have hnonneg : (0 : EReal) ≤ ⨅ x : ι → ℝ, (f x + g x) := by
    rw [le_iInf_iff]
    intro x
    by_cases hxA : x ∈ A
    · by_cases hxDom : x ∈ domA
      · simp only [f, g, VariationalAnalysis.charIndicator_of_mem hxA,
          TauCeti.erealIndicator_of_mem hxDom, zero_add, add_zero]
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith [hle x ⟨hxA, hxDom⟩]
      · simp [f, g, VariationalAnalysis.charIndicator_of_mem hxA,
          TauCeti.erealIndicator_of_notMem hxDom]
    · simp [f, VariationalAnalysis.charIndicator_of_notMem hxA,
        EReal.top_add_of_ne_bot (hg_bot x)]
  have hμ_bot : (⨅ x : ι → ℝ, (f x + g x)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hnonneg
  obtain ⟨_, ⟨v, hvf, hvg, hgap⟩, -⟩ :=
    Convex.fenchel_rockafellar_duality_piDotPairing_intrinsicInterior
      hf_conv hg_conv hf_bot hg_bot (by rwa [hdom_f, hdom_g]) hμ_bot
  obtain ⟨x₀, hx₀A_int, hx₀Dom_int⟩ := hri
  have hfx₀ : f x₀ ≠ ⊤ := by
    simp [f, VariationalAnalysis.charIndicator_of_mem (intrinsicInterior_subset hx₀A_int)]
  have hgx₀ : g x₀ ≠ ⊤ := by
    simp [g, TauCeti.erealIndicator_of_mem (intrinsicInterior_subset hx₀Dom_int)]
  have hvf_bot : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) f v ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (TauCeti.piDotPairing ι) hfx₀ v
  have hvg_bot : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) g (-v) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (TauCeti.piDotPairing ι) hgx₀ (-v)
  have hsum_le : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) f v +
      TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) g (-v) ≤ 0 := by
    rw [hgap] at hnonneg
    rw [← EReal.coe_toReal hvf hvf_bot, ← EReal.coe_toReal hvg hvg_bot] at hnonneg ⊢
    rw [← EReal.coe_zero, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hnonneg
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith
  have hfv_eq : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) f v =
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ι) A v :=
    congrFun (VariationalAnalysis.fenchelConjugate_charIndicator (TauCeti.piDotPairing ι) A) v
  have hgv_eq : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) g (-v) =
      -VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι) h domA v :=
    (VariationalAnalysis.neg_concaveConjugate_eq_fenchelConjugate
      (TauCeti.piDotPairing ι) h domA v).symm
  refine ⟨v, ?_⟩
  rw [hfv_eq] at hsum_le hvf hvf_bot
  rw [hgv_eq] at hsum_le hvg hvg_bot
  have hc_bot : VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι) h domA v ≠ ⊥ := by
    intro hbot; rw [hbot, EReal.neg_bot] at hvg; exact hvg rfl
  have hc_top : VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι) h domA v ≠ ⊤ := by
    intro htop; rw [htop, EReal.neg_top] at hvg_bot; exact hvg_bot rfl
  rw [← EReal.coe_toReal hvf hvf_bot, ← EReal.coe_toReal hc_top hc_bot] at hsum_le ⊢
  rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsum_le
  rw [EReal.coe_le_coe_iff]
  linarith

end RobustConstraintDuality

section AffineConjugate

/-- Concave conjugate of an affine function `a ↦ ⟪a, b⟫ + c` on `Set.univ` (Appendix B):
it equals `-c` when `v = b` and `⊥` otherwise. -/
theorem concaveConjugate_affine_univ
    {ι : Type*} [Fintype ι] (b : ι → ℝ) (c : ℝ) (v : ι → ℝ) :
    VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι)
        (fun a ↦ TauCeti.piDotPairing ι a b + c) Set.univ v =
      if v = b then ((-c : ℝ) : EReal) else ⊥ := by
  classical
  have hshift :
      VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι)
          (fun a ↦ TauCeti.piDotPairing ι a b + c) Set.univ v =
        VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι)
          (fun a ↦ TauCeti.piDotPairing ι a b) Set.univ v - (c : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ereal_le_sub_coe_iff, VariationalAnalysis.le_concaveConjugate_iff]
      intro a _
      have hle : VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι)
            (fun y ↦ TauCeti.piDotPairing ι y b + c) Set.univ v ≤
          ((TauCeti.piDotPairing ι a v - (TauCeti.piDotPairing ι a b + c) : ℝ) : EReal) :=
        VariationalAnalysis.concaveConjugate_le (TauCeti.piDotPairing ι) _ (Set.mem_univ a) v
      have hrew : ((TauCeti.piDotPairing ι a v - (TauCeti.piDotPairing ι a b + c) : ℝ) : EReal) +
            (c : EReal) =
          ((TauCeti.piDotPairing ι a v - TauCeti.piDotPairing ι a b : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      exact hrew ▸ add_le_add_left hle (c : EReal)
    · rw [VariationalAnalysis.le_concaveConjugate_iff]
      intro a _
      rw [ereal_sub_coe_le_iff]
      have hle : VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι)
            (fun y ↦ TauCeti.piDotPairing ι y b) Set.univ v ≤
          ((TauCeti.piDotPairing ι a v - TauCeti.piDotPairing ι a b : ℝ) : EReal) :=
        VariationalAnalysis.concaveConjugate_le (TauCeti.piDotPairing ι) _ (Set.mem_univ a) v
      have hrew : ((TauCeti.piDotPairing ι a v - (TauCeti.piDotPairing ι a b + c) : ℝ) : EReal) +
            (c : EReal) =
          ((TauCeti.piDotPairing ι a v - TauCeti.piDotPairing ι a b : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      exact hrew.symm ▸ hle
  rw [hshift]
  have hlin := VariationalAnalysis.concaveConjugate_linear_univ
    (TauCeti.piDotPairing ι) (injective_flip_piDotPairing ι) b v
  by_cases hvb : v = b
  · subst hvb
    rw [hlin.2]
    simp [← EReal.coe_neg]
  · simp only [hvb, ↓reduceIte]
    have hbot : VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing ι)
        (fun a ↦ TauCeti.piDotPairing ι a b) Set.univ v = ⊥ := by
      by_contra hne
      exact hvb (hlin.1.mp hne)
    rw [hbot]
    exact EReal.bot_sub _

end AffineConjugate

section DistortionConjugate

variable {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y]

/-- Excess expected distortion `E_D(P, P_Y) = expectedDistortion d P P_Y - D` (`\ref{lem:EDstar}`).
-/
noncomputable def distortionExcess (d : U → Y → ℝ) (P : S × U → ℝ)
    (P_Y : S × U → Y → ℝ) (D : ℝ) : ℝ :=
  expectedDistortion d P P_Y - D

/-- Unfolding formula for `distortionExcess`. -/
theorem distortionExcess_def (d : U → Y → ℝ) (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    distortionExcess d P P_Y D = expectedDistortion d P P_Y - D := by rfl

/-- Pointwise evaluation of `distortionExcess`. -/
@[simp, grind =]
theorem distortionExcess_apply (d : U → Y → ℝ) (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    distortionExcess d P P_Y D = expectedDistortion d P P_Y - D := by rfl

/-- Partial concave conjugate `E_{D*}(v, P_{Y|SU})` of the distortion excess (`\ref{lem:EDstar}`):
it equals `D` when `v (s, u) = ∑ y, P_Y (s, u) y * d u y` for all `s, u`, and `⊥` (`-∞`)
otherwise. -/
theorem concaveConjugate_distortionExcess (d : U → Y → ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ)
    (v : S × U → ℝ) :
    VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing (S × U))
        (fun P ↦ distortionExcess d P P_Y D) Set.univ v =
      if v = fun p ↦ ∑ y : Y, P_Y p y * d p.2 y then (D : EReal) else ⊥ := by
  let b : S × U → ℝ := fun p ↦ ∑ y : Y, P_Y p y * d p.2 y
  have hfn : (fun P : S × U → ℝ ↦ distortionExcess d P P_Y D) =
      fun P ↦ TauCeti.piDotPairing (S × U) P b + (-D) := by
    ext P
    rw [distortionExcess_apply, expectedDistortion_eq_sum_prod, TauCeti.piDotPairing_apply]
    dsimp [b]
    ring
  rw [hfn, concaveConjugate_affine_univ]
  simp [b]

/-- Dual support-function characterization `\eqref{eq:robuti2}` of the robust expected-distortion
constraint `∀ P ∈ F, expectedDistortion d P P_Y ≤ D` on a convex uncertainty set `F` with
nonempty intrinsic interior. -/
theorem forall_expectedDistortion_le_iff_supportFun_le
    {F : Set (S × U → ℝ)} (hF : Convex ℝ F) (hri : (intrinsicInterior ℝ F).Nonempty)
    (d : U → Y → ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    (∀ P ∈ F, expectedDistortion d P P_Y ≤ D) ↔
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U)) F
        (fun p ↦ ∑ y : Y, P_Y p y * d p.2 y) ≤ (D : EReal) := by
  have hconc : ConcaveOn ℝ Set.univ (fun P : S × U → ℝ ↦ distortionExcess d P P_Y D) := by
    refine ⟨convex_univ, fun P₁ _ P₂ _ a b _ _ hab ↦ ?_⟩
    simp only [distortionExcess_apply, expectedDistortion_eq_sum_prod, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hD : (a + b) * D = D := by rw [hab, one_mul]
    linarith
  obtain ⟨P₀, hP₀⟩ := hri
  have hP₀_univ : P₀ ∈ intrinsicInterior ℝ (Set.univ : Set (S × U → ℝ)) :=
    mem_intrinsicInterior.mpr
      ⟨⟨P₀, subset_affineSpan ℝ _ (Set.mem_univ P₀)⟩,
        by rw [Set.preimage_univ, interior_univ]; exact Set.mem_univ _, rfl⟩
  have hri' :
      (intrinsicInterior ℝ F ∩ intrinsicInterior ℝ (Set.univ : Set (S × U → ℝ))).Nonempty :=
    ⟨P₀, hP₀, hP₀_univ⟩
  have hdual := robustConstraint_iff_exists_concaveConjugate_le hF hconc hri'
  simp only [Set.inter_univ, distortionExcess_apply, sub_nonpos] at hdual
  rw [hdual]
  let b : S × U → ℝ := fun p ↦ ∑ y : Y, P_Y p y * d p.2 y
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hle ↦ ⟨b, ?_⟩⟩
  · have hv' :
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U)) F v ≤
          VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing (S × U))
            (fun P ↦ distortionExcess d P P_Y D) Set.univ v := hv
    rw [concaveConjugate_distortionExcess] at hv'
    by_cases hvb : v = b
    · simpa [hvb, b] using hv'
    · simp only [show v ≠ fun p ↦ ∑ y : Y, P_Y p y * d p.2 y from hvb, ↓reduceIte] at hv'
      have hs_bot : VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U)) F v ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
          (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (S × U))
            (intrinsicInterior_subset hP₀) v)
      exact absurd (le_bot_iff.mp hv') hs_bot
  · change VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U)) F b ≤
        VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing (S × U))
          (fun P ↦ distortionExcess d P P_Y D) Set.univ b
    rw [concaveConjugate_distortionExcess]
    simp only [b, ↓reduceIte]
    exact hle

end DistortionConjugate

end Papers.arxiv_2205_05015
