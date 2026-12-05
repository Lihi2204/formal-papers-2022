module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Pavel Gumenyuk, "Shearing
   maps and a Runge map of the unit ball which does not embed into a Loewner chain with range
   $\mathbb C^n$", arXiv:2202.00483, https://arxiv.org/abs/2202.00483. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00483.Defs

import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Papers.arxiv_2202_00483.Osgood
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Loewner Chains, Transition Mappings, and Differential Growth Bounds on $S^0(\mathbb{B}^n)$

This module formalizes under standard Lean axioms the automorphism group properties of
$A_0(\mathbb{C}^n)$, the transition mappings $v_{s, t} = f_t^{-1} \circ f_s$ of a Loewner chain,
one-step Schwarz--Pick estimates, Pfaltzgraff distortion, uniform step continuity, and the
differential growth bound on $S^0(\mathbb{B}^n)$ from the work of Filippo Bracci and Pavel
Gumenyuk (`arXiv:2202.00483v1`).

## Main declarations

* `Papers.arxiv_2202_00483.isHolomorphicAutomorphism_of_mem_classA0`,
  `Papers.arxiv_2202_00483.surjInv_mem_classA0`,
  `Papers.arxiv_2202_00483.mem_entireCompSet_classA0_iff`: group structure of $A_0(\mathbb{C}^n)$
  and inverse-composition characterization of $A_0(\mathbb{C}^n) \circ \mathcal{F}$.
* `Papers.arxiv_2202_00483.IsLoewnerChain.transitionMap`,
  `Papers.arxiv_2202_00483.IsLoewnerChain.apply_transitionMap`,
  `Papers.arxiv_2202_00483.IsLoewnerChain.transitionMap_trans`,
  `Papers.arxiv_2202_00483.IsLoewnerChain.pfaltzgraff_distortion_transitionMap`,
  `Papers.arxiv_2202_00483.IsLoewnerChain.norm_transitionMap_sub_le`: transition mappings
  $v_{s, t} = f_t^{-1} \circ f_s : \mathbb{B}^n \to \mathbb{B}^n$ of a Loewner chain, semigroup
  law, Schwarz--Pick bounds, Pfaltzgraff distortion, and uniform step continuity.
* `Papers.arxiv_2202_00483.norm_apply_le_of_mem_classS0`,
  `Papers.arxiv_2202_00483.norm_fderiv_le_of_mapsTo_unitBall`,
  `Papers.arxiv_2202_00483.norm_differential_smul_le_of_mem_classS0`,
  `Papers.arxiv_2202_00483.norm_differential_le_of_mem_classS0`: growth estimate on
  $S^0(\mathbb{B}^n)$, Kobayashi--Schwarz--Pick operator-norm bound for ball self-maps, and upper
  bound $\|df(z)\| \le (1 + \sqrt{r})^2 / (1 - r)^3$ on $\|z\| \le r$ for $f \in S^0(\mathbb{B}^n)$.

## Source correspondence

* Section 1 (`main.tex`, lines 88–95, 111–139, 177–183): $A_0(\mathbb{C}^n)$ automorphism group
  properties, transition mappings of Loewner chains, and Proposition 1.6.
* Section 3 (`main.tex`, lines 329–356): proof of Proposition 1.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00483

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace NNReal

/-! ### 1. Holomorphic Automorphisms and $A_0(\mathbb{C}^n)$ Characterization -/

/-- A map $\psi : \mathbb{C}^n \to \mathbb{C}^n$ is a holomorphic automorphism of $\mathbb{C}^n$ if
and only if it is entire and bijective. -/
theorem isHolomorphicAutomorphism_iff_differentiable_and_bijective {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsHolomorphicAutomorphism ψ ↔ Differentiable ℂ ψ ∧ Function.Bijective ψ := by
  rw [isHolomorphicAutomorphism_iff, isBiholomorphicOn_univ_iff_differentiable_and_bijective]

/-- Every holomorphic automorphism of $\mathbb{C}^n$ is entire. -/
theorem IsHolomorphicAutomorphism.differentiable {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hψ : IsHolomorphicAutomorphism ψ) :
    Differentiable ℂ ψ :=
  (isHolomorphicAutomorphism_iff_differentiable_and_bijective.mp hψ).1

/-- Every holomorphic automorphism of $\mathbb{C}^n$ is bijective. -/
theorem IsHolomorphicAutomorphism.bijective {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hψ : IsHolomorphicAutomorphism ψ) :
    Function.Bijective ψ :=
  (isHolomorphicAutomorphism_iff_differentiable_and_bijective.mp hψ).2

/-- Every mapping $\varphi \in A_0(\mathbb{C}^n)$ is a holomorphic automorphism of
$\mathbb{C}^n$. -/
theorem isHolomorphicAutomorphism_of_mem_classA0 {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hφ : φ ∈ classA0 n) :
    IsHolomorphicAutomorphism φ := by
  obtain ⟨⟨hφ_diff, hφ_inj, -, -⟩, hφ_surj⟩ := mem_classA0_iff.mp hφ
  exact isHolomorphicAutomorphism_iff_differentiable_and_bijective.mpr
    ⟨hφ_diff, ⟨hφ_inj, hφ_surj⟩⟩

/-- Composition of two mappings in $U_0(\mathbb{C}^n)$ belongs to $U_0(\mathbb{C}^n)$. -/
theorem comp_mem_classU0 {n : ℕ}
    {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (h₁ : φ₁ ∈ classU0 n) (h₂ : φ₂ ∈ classU0 n) : (φ₁ ∘ φ₂) ∈ classU0 n := by
  obtain ⟨hd₁, hinj₁, h0₁, hfd₁⟩ := mem_classU0_iff.mp h₁
  obtain ⟨hd₂, hinj₂, h0₂, hfd₂⟩ := mem_classU0_iff.mp h₂
  refine ⟨hd₁.comp hd₂, hinj₁.comp hinj₂, by simp [h0₂, h0₁], ?_⟩
  have hchain : HasFDerivAt (φ₁ ∘ φ₂) ((fderiv ℂ φ₁ (φ₂ 0)).comp (fderiv ℂ φ₂ 0)) 0 :=
    (hd₁ (φ₂ 0)).hasFDerivAt.comp 0 (hd₂ 0).hasFDerivAt
  rw [hchain.fderiv, h0₂, hfd₁, hfd₂, ContinuousLinearMap.id_comp]

/-- Composition of two mappings in $A_0(\mathbb{C}^n)$ belongs to $A_0(\mathbb{C}^n)$. -/
theorem comp_mem_classA0 {n : ℕ}
    {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (h₁ : φ₁ ∈ classA0 n) (h₂ : φ₂ ∈ classA0 n) : (φ₁ ∘ φ₂) ∈ classA0 n :=
  ⟨comp_mem_classU0 h₁.1 h₂.1, h₁.2.comp h₂.2⟩

/-- For every $\varphi \in A_0(\mathbb{C}^n)$, its inverse `Function.surjInv hφ.2` is a two-sided
inverse of $\varphi$ and also belongs to $A_0(\mathbb{C}^n)$. -/
theorem surjInv_mem_classA0 {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hφ : φ ∈ classA0 n) :
    Function.surjInv hφ.2 ∈ classA0 n ∧
      Function.LeftInverse (Function.surjInv hφ.2) φ ∧
      Function.RightInverse (Function.surjInv hφ.2) φ := by
  let ψ := Function.surjInv hφ.2
  obtain ⟨⟨hφ_diff, hφ_inj, hφ0, hφ_d0⟩, hφ_surj⟩ := hφ
  have hright : Function.RightInverse ψ φ := Function.rightInverse_surjInv hφ_surj
  have hleft : Function.LeftInverse ψ φ := fun z ↦ hφ_inj (hright (φ z))
  have hbihol : Complex.IsBiholomorphicOn φ Set.univ Set.univ :=
    isHolomorphicAutomorphism_of_mem_classA0 ⟨⟨hφ_diff, hφ_inj, hφ0, hφ_d0⟩, hφ_surj⟩
  obtain ⟨-, -, g, hg_diff, hg_left, -⟩ := Complex.isBiholomorphicOn_iff.mp hbihol
  have hg_eq : g = ψ := funext fun w ↦ by
    calc g w = g (φ (ψ w)) := congrArg g (hright w).symm
      _ = ψ w := hg_left trivial
  have hψ_diff : Differentiable ℂ ψ := hg_eq ▸ differentiableOn_univ.mp hg_diff
  have hψ_inj : Function.Injective ψ := hright.injective
  have hψ_surj : Function.Surjective ψ := hleft.surjective
  have hψ0 : ψ 0 = 0 := by calc ψ 0 = ψ (φ 0) := congrArg ψ hφ0.symm
    _ = 0 := hleft 0
  have hψ_d0 : fderiv ℂ ψ 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
    have hcomp : HasFDerivAt (ψ ∘ φ) ((fderiv ℂ ψ (φ 0)).comp (fderiv ℂ φ 0)) 0 :=
      (hψ_diff (φ 0)).hasFDerivAt.comp 0 (hφ_diff 0).hasFDerivAt
    have heq : ψ ∘ φ = _root_.id := funext hleft
    rw [heq] at hcomp
    have hid := hcomp.unique (hasFDerivAt_id 0)
    rwa [hφ0, hφ_d0, ContinuousLinearMap.comp_id] at hid
  exact ⟨⟨⟨hψ_diff, hψ_inj, hψ0, hψ_d0⟩, hψ_surj⟩, hleft, hright⟩

/-- Characterization of $A_0(\mathbb{C}^n) \circ \mathcal{F}$ via left composition with the inverse
automorphism $\Phi^{-1} \in A_0(\mathbb{C}^n)$: $h \in A_0(\mathbb{C}^n) \circ \mathcal{F}$ if and
only if there exist mutually inverse normalized automorphisms $\Phi, \Psi \in A_0(\mathbb{C}^n)$
such that $\Psi \circ h \in \mathcal{F}$. -/
theorem mem_entireCompSet_classA0_iff {n : ℕ}
    {ℱ : Set (HolomorphicBallMap n)} {h : HolomorphicBallMap n} :
    h ∈ entireCompSet (classA0 n) ℱ ↔
      ∃ (Φ Ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)),
        Φ ∈ classA0 n ∧ Ψ ∈ classA0 n ∧
        Function.LeftInverse Ψ Φ ∧ Function.RightInverse Ψ Φ ∧
        ∃ hΨ : Differentiable ℂ Ψ, HolomorphicBallMap.compEntire Ψ hΨ h ∈ ℱ := by
  constructor
  · rintro ⟨Φ, hΦ, f, hf, heq⟩
    obtain ⟨hΨ_A0, hleft, hright⟩ := surjInv_mem_classA0 hΦ
    let Ψ := Function.surjInv hΦ.2
    have hΨ_diff : Differentiable ℂ Ψ := hΨ_A0.1.1
    refine ⟨Φ, Ψ, hΦ, hΨ_A0, hleft, hright, hΨ_diff, ?_⟩
    have hcomp_eq : HolomorphicBallMap.compEntire Ψ hΨ_diff h = f := by
      refine HolomorphicBallMap.ext fun z ↦ ?_
      rw [HolomorphicBallMap.compEntire_apply, heq z]
      exact hleft (f z)
    rwa [hcomp_eq]
  · rintro ⟨Φ, Ψ, hΦ, -, -, hright, hΨ_diff, hmem⟩
    refine ⟨Φ, hΦ, HolomorphicBallMap.compEntire Ψ hΨ_diff h, hmem, fun z ↦ ?_⟩
    rw [HolomorphicBallMap.compEntire_apply, hright (h z)]

/-! ### 2. Transition Mappings $v_{s, t} = f_t^{-1} \circ f_s$ of a Loewner Chain -/

/-- Every injective holomorphic ball map `f` has open range `Set.range f`, and `f.extend` is
biholomorphic from `unitBall n` onto `Set.range f`. -/
theorem isBiholomorphicOn_extend_of_injective {n : ℕ} {f : HolomorphicBallMap n}
    (hf : Function.Injective f) :
    Complex.IsBiholomorphicOn f.extend (unitBall n) (Set.range f) ∧ IsOpen (Set.range f) := by
  have hinj : Set.InjOn f.extend (unitBall n) := f.injOn_extend_iff_injective.mpr hf
  rw [f.range_eq_image_extend]
  exact ⟨isBiholomorphicOn_of_injOn (isOpen_unitBall n) f.differentiableOn_extend' hinj,
    isOpen_image_of_injOn (isOpen_unitBall n) f.differentiableOn_extend' hinj⟩

/-- Every mapping $f \in S(\mathbb{B}^n)$ has open range $f(\mathbb{B}^n) \subseteq \mathbb{C}^n$.
-/
theorem isOpen_range_of_mem_classS {n : ℕ} {f : HolomorphicBallMap n} (hf : f ∈ classS n) :
    IsOpen (Set.range f) :=
  (isBiholomorphicOn_extend_of_injective hf.1).2

/-- At every time $t \ge 0$, the slice $f_t$ of a Loewner chain is injective on $\mathbb{B}^n$. -/
theorem IsLoewnerChain.injective {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) (t : ℝ≥0) : Function.Injective (f t) := by
  intro z w hzw
  have hS := (hf.1 t).1
  apply hS
  rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply, hzw]

/-- At every time $t \ge 0$, the slice $f_t$ of a Loewner chain fixes the origin. -/
theorem IsLoewnerChain.apply_originBall {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) (t : ℝ≥0) : f t (originBall n) = 0 := by
  have h0 : (Real.exp (-(t : ℝ)) • f t) (originBall n) = 0 := (hf.1 t).2.1
  rw [HolomorphicBallMap.smul_real_apply] at h0
  exact (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'

/-- At every time $t \ge 0$, the differential of $f_t$ at the origin is $e^t \mathrm{Id}$. -/
theorem IsLoewnerChain.differential_zero {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) (t : ℝ≥0) :
    (f t).differential 0 =
      (Real.exp (t : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
  have hd : (Real.exp (-(t : ℝ)) • f t).differential 0 =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := (hf.1 t).2.2
  rw [HolomorphicBallMap.differential_smul_real _ _ (zero_mem_unitBall n)] at hd
  have hmul := congrArg (fun L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) ↦
    Real.exp (t : ℝ) • L) hd
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at hmul
  rw [hmul]
  ext v i
  exact Complex.real_smul

/-- Every slice $f_t(\mathbb{B}^n)$ of a Loewner chain is an open subset of $\mathbb{C}^n$. -/
theorem IsLoewnerChain.isOpen_range {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) (t : ℝ≥0) : IsOpen (Set.range (f t)) :=
  (isBiholomorphicOn_extend_of_injective (hf.injective t)).2

/-- The holomorphic transition mapping $v_{s, t} = f_t^{-1} \circ f_s \in H(\mathbb{B}^n)$
associated with a Loewner chain $(f_t)_{t \ge 0}$ for $0 \le s \le t$. -/
noncomputable def IsLoewnerChain.transitionMap {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) : HolomorphicBallMap n := by
  classical
  let hbihol := (isBiholomorphicOn_extend_of_injective (hf.injective t)).1
  let g := Classical.choose (Complex.isBiholomorphicOn_iff.mp hbihol).2.2
  have hg_spec := Classical.choose_spec (Complex.isBiholomorphicOn_iff.mp hbihol).2.2
  have hmaps_fs : MapsTo (f s).extend (unitBall n) (Set.range (f t)) := fun z hz ↦ by
    rw [(f s).extend_of_mem hz]
    exact hf.2 hst ⟨⟨z, hz⟩, rfl⟩
  exact HolomorphicBallMap.ofDifferentiableOn (g ∘ (f s).extend)
    (hg_spec.1.comp (f s).differentiableOn_extend' hmaps_fs)

/-- The transition mapping $v_{s, t}$ maps every point of $\mathbb{B}^n$ into $\mathbb{B}^n$. -/
theorem IsLoewnerChain.transitionMap_mem_unitBall {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) (z : unitBall n) :
    hf.transitionMap hst z ∈ unitBall n := by
  classical
  let hbihol := (isBiholomorphicOn_extend_of_injective (hf.injective t)).1
  let g := Classical.choose (Complex.isBiholomorphicOn_iff.mp hbihol).2.2
  have hg_spec := Classical.choose_spec (Complex.isBiholomorphicOn_iff.mp hbihol).2.2
  change g ((f s).extend z.1) ∈ unitBall n
  rw [(f s).extend_coe z]
  obtain ⟨w, hw⟩ := hf.2 hst ⟨z, rfl⟩
  rw [← hw, ← (f t).extend_coe w]
  have hleft : g ((f t).extend w.1) = w.1 := hg_spec.2.1 w.2
  rw [hleft]
  exact w.2

/-- Fundamental intertwining relation $f_t(v_{s, t}(z)) = f_s(z)$ for $0 \le s \le t$ and
$z \in \mathbb{B}^n$. -/
@[simp]
theorem IsLoewnerChain.apply_transitionMap {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) (z : unitBall n) :
    f t ⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩ = f s z := by
  classical
  let hbihol := (isBiholomorphicOn_extend_of_injective (hf.injective t)).1
  let g := Classical.choose (Complex.isBiholomorphicOn_iff.mp hbihol).2.2
  have hg_spec := Classical.choose_spec (Complex.isBiholomorphicOn_iff.mp hbihol).2.2
  rw [← (f t).extend_of_mem (hf.transitionMap_mem_unitBall hst z)]
  change (f t).extend (g ((f s).extend z.1)) = f s z
  rw [(f s).extend_coe z]
  exact hg_spec.2.2 (hf.2 hst ⟨z, rfl⟩)

/-- Unique characterization of $v_{s, t}(z)$ by $f_s(z) = f_t(w)$ for $z, w \in \mathbb{B}^n$. -/
theorem IsLoewnerChain.transitionMap_eq_iff {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) {z w : unitBall n} :
    hf.transitionMap hst z = w.1 ↔ f s z = f t w := by
  constructor
  · intro heq
    have hsub : (⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩ : unitBall n) = w :=
      Subtype.ext heq
    rw [← hf.apply_transitionMap hst z, hsub]
  · intro heq
    have h1 : f t ⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩ = f t w := by
      rw [hf.apply_transitionMap hst z, heq]
    exact congrArg Subtype.val (hf.injective t h1)

/-- Each transition mapping $v_{s, t}$ ($s \le t$) is injective on $\mathbb{B}^n$. -/
theorem IsLoewnerChain.injective_transitionMap {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) :
    Function.Injective (hf.transitionMap hst) := by
  intro z₁ z₂ heq
  have hsub : (⟨hf.transitionMap hst z₁, hf.transitionMap_mem_unitBall hst z₁⟩ : unitBall n) =
      ⟨hf.transitionMap hst z₂, hf.transitionMap_mem_unitBall hst z₂⟩ := Subtype.ext heq
  apply hf.injective s
  rw [← hf.apply_transitionMap hst z₁, ← hf.apply_transitionMap hst z₂, hsub]

/-- Each transition mapping $v_{s, t}$ fixes the origin. -/
@[simp]
theorem IsLoewnerChain.transitionMap_originBall {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) :
    hf.transitionMap hst (originBall n) = 0 := by
  change hf.transitionMap hst (originBall n) = (originBall n).1
  rw [hf.transitionMap_eq_iff hst, hf.apply_originBall s, hf.apply_originBall t]

/-- Reflexivity $v_{s, s} = \mathrm{Id}_{\mathbb{B}^n}$ of transition mappings. -/
@[simp]
theorem IsLoewnerChain.transitionMap_refl {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) (s : ℝ≥0) :
    hf.transitionMap (le_refl s) = HolomorphicBallMap.id n :=
  HolomorphicBallMap.ext fun _ ↦ (hf.transitionMap_eq_iff (le_refl s)).mpr rfl

/-- Semigroup law $v_{s, u} = v_{t, u} \circ v_{s, t}$ for $0 \le s \le t \le u$. -/
theorem IsLoewnerChain.transitionMap_trans {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) (z : unitBall n) :
    hf.transitionMap (hst.trans htu) z =
      hf.transitionMap htu ⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩ := by
  let w₁ : unitBall n := ⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩
  let w₂ : unitBall n := ⟨hf.transitionMap htu w₁, hf.transitionMap_mem_unitBall htu w₁⟩
  change hf.transitionMap (hst.trans htu) z = w₂.1
  rw [hf.transitionMap_eq_iff (hst.trans htu)]
  calc f s z = f t w₁ := (hf.apply_transitionMap hst z).symm
    _ = f u w₂ := (hf.apply_transitionMap htu w₁).symm

/-- The differential of $v_{s, t}$ at the origin is $e^{-(t - s)} \mathrm{Id}$. -/
theorem IsLoewnerChain.differential_transitionMap_originBall {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) :
    (hf.transitionMap hst).differential (originBall n) =
      (Real.exp (-((t : ℝ) - (s : ℝ))) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
  let v := hf.transitionMap hst
  have hv0 : v.extend 0 = 0 := by
    rw [v.extend_of_mem (zero_mem_unitBall n)]
    exact hf.transitionMap_originBall hst
  have hev : ((f t).extend ∘ v.extend) =ᶠ[𝓝 (0 : EuclideanSpace ℂ (Fin n))] (f s).extend := by
    filter_upwards [(isOpen_unitBall n).mem_nhds (zero_mem_unitBall n)] with w hw
    simp only [Function.comp_apply, v.extend_of_mem hw, (f s).extend_of_mem hw]
    rw [(f t).extend_of_mem (hf.transitionMap_mem_unitBall hst ⟨w, hw⟩)]
    exact hf.apply_transitionMap hst ⟨w, hw⟩
  have hv0_mem : v.extend 0 ∈ unitBall n := by
    rw [hv0]; exact zero_mem_unitBall n
  have hcomp : HasFDerivAt ((f t).extend ∘ v.extend)
      (((f t).differential (v.extend 0)).comp (v.differential 0)) 0 :=
    ((f t).hasFDerivAt_extend hv0_mem).comp 0
      (v.hasFDerivAt_extend (zero_mem_unitBall n))
  have heq_fd : ((f t).differential (v.extend 0)).comp (v.differential 0) =
      (f s).differential 0 :=
    (hcomp.congr_of_eventuallyEq hev.symm).unique ((f s).hasFDerivAt_extend (zero_mem_unitBall n))
  rw [hv0, hf.differential_zero t, hf.differential_zero s] at heq_fd
  change v.differential 0 = _
  ext x i
  have hx := DFunLike.congr_fun heq_fd x
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hx ⊢
  have hmul := congrArg (fun y : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-(t : ℝ)) : ℂ) • y) hx
  rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at hmul
  have hexp : -(t : ℝ) + (s : ℝ) = -((t : ℝ) - (s : ℝ)) := by ring
  rw [hexp] at hmul
  exact congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦ w.ofLp i) hmul

/-! ### 3. Schwarz–Pick Bounds, Step Continuity, and Pfaltzgraff Distortion -/

/-- **Radial Schwarz bound** on the Euclidean unit ball: any holomorphic self-map of
$\mathbb{B}^n$ fixing the origin satisfies $\|v(z)\| \le \|z\|$ for all $z \in \mathbb{B}^n$. -/
theorem norm_le_of_mapsTo_unitBall {n : ℕ}
    {v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hv : DifferentiableOn ℂ v (unitBall n))
    (hmaps : MapsTo v (unitBall n) (unitBall n))
    (hv0 : v 0 = 0) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖v z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball hv (hmaps.mono_right ball_subset_closedBall) hv0
    (mem_unitBall_iff.mp hz)

/-- Radial Schwarz bound $\|v_{s, t}(z)\| \le \|z\|$ for transition mappings of a Loewner chain. -/
theorem IsLoewnerChain.norm_transitionMap_le {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) (z : unitBall n) :
    ‖hf.transitionMap hst z‖ ≤ ‖(z : EuclideanSpace ℂ (Fin n))‖ := by
  have hmaps : MapsTo (hf.transitionMap hst).extend (unitBall n) (unitBall n) := fun w hw ↦ by
    rw [(hf.transitionMap hst).extend_of_mem hw]
    exact hf.transitionMap_mem_unitBall hst ⟨w, hw⟩
  have hv0 : (hf.transitionMap hst).extend 0 = 0 := by
    rw [(hf.transitionMap hst).extend_of_mem (zero_mem_unitBall n)]
    exact hf.transitionMap_originBall hst
  simpa [(hf.transitionMap hst).extend_coe z] using
    norm_le_of_mapsTo_unitBall (hf.transitionMap hst).differentiableOn_extend' hmaps hv0 z.2

private lemma mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hle : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1) (hg0 : ‖g 0‖ < 1) :
    MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro ζ hζ
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (hle ζ hζ) fun heq ↦ ?_
  have hmax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) ζ :=
    isMaxOn_iff.mpr fun w hw ↦ (hle w hw).trans_eq heq.symm
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg hζ hmax (mem_ball_self zero_lt_one)
  have h0 : ‖g 0‖ = ‖g ζ‖ := hconst
  linarith [h0, heq]

/-- **One-step sharpened Schwarz–Pick bound** on $\mathbb{B}^n$: if $v : \mathbb{B}^n \to
\mathbb{B}^n$ is holomorphic with $v(0) = 0$ and $dv(0) = c \, \mathrm{Id}$ for $c \in (0, 1]$,
then $\|v(z)\| \le \|z\| (c + \|z\|) / (1 + c \|z\|)$ for all $z \in \mathbb{B}^n$. -/
theorem norm_le_mul_add_div_one_add_mul_of_mapsTo_unitBall {n : ℕ}
    {v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hv : DifferentiableOn ℂ v (unitBall n))
    (hmaps : MapsTo v (unitBall n) (unitBall n))
    (hv0 : v 0 = 0) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hvd0 : fderiv ℂ v 0 = (c : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖v z‖ ≤ ‖z‖ * (c + ‖z‖) / (1 + c * ‖z‖) := by
  rcases hc with ⟨hc_pos, hc_le⟩
  by_cases hz0 : z = 0
  · simp [hz0, hv0]
  by_cases hvz0 : v z = 0
  · rw [hvz0, norm_zero]
    have hr_nn : 0 ≤ ‖z‖ := norm_nonneg z
    positivity
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_unitBall_iff.mp hz
  rcases hc_le.eq_or_lt with rfl | hc_lt
  · have hrad := norm_le_of_mapsTo_unitBall hv hmaps hv0 hz
    have hden : 1 + 1 * r ≠ 0 := by linarith
    have heq : r * (1 + r) / (1 + 1 * r) = r := by field_simp [hden]
    rwa [heq]
  · let u₁ : EuclideanSpace ℂ (Fin n) := ((r : ℂ)⁻¹) • z
    let u₂ : EuclideanSpace ℂ (Fin n) := ((‖v z‖ : ℂ)⁻¹) • v z
    have hvz_pos : 0 < ‖v z‖ := norm_pos_iff.mpr hvz0
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        inv_mul_cancel₀ hr_pos.ne']
    have hu₂_norm : ‖u₂‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvz_pos.le,
        inv_mul_cancel₀ hvz_pos.ne']
    have hru₁ : (r : ℂ) • u₁ = z := by
      dsimp only [u₁]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
    have hu₂_vz : ⟪u₂, v z⟫_ℂ = (‖v z‖ : ℂ) := by
      dsimp only [u₂]
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
      have hne : (‖v z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvz_pos.ne'
      field_simp [hne]
      rfl
    let φ : ℂ → ℂ := fun ζ ↦ ⟪u₂, v (ζ • u₁)⟫_ℂ
    have hline_maps : MapsTo (fun ζ : ℂ ↦ ζ • u₁) (ball (0 : ℂ) 1) (unitBall n) := fun ζ hζ ↦ by
      rw [mem_unitBall_iff, norm_smul, hu₁_norm, mul_one]
      exact mem_ball_zero_iff.mp hζ
    have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
      (innerSL ℂ u₂).differentiable.comp_differentiableOn
        (hv.comp (differentiable_id.smul_const u₁).differentiableOn hline_maps)
    have hφ0 : φ 0 = 0 := by simp [φ, hv0]
    have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := fun ζ hζ ↦ by
      rw [hφ0, mem_closedBall_zero_iff]
      calc ‖⟪u₂, v (ζ • u₁)⟫_ℂ‖ ≤ ‖u₂‖ * ‖v (ζ • u₁)‖ := norm_inner_le_norm _ _
        _ = ‖v (ζ • u₁)‖ := by rw [hu₂_norm, one_mul]
        _ ≤ 1 := (mem_unitBall_iff.mp (hmaps (hline_maps hζ))).le
    have hφ_deriv0 : deriv φ 0 = (c : ℂ) * ⟪u₂, u₁⟫_ℂ := by
      have hv_at0 : HasFDerivAt v ((c : ℂ) • ContinuousLinearMap.id ℂ _) ((0 : ℂ) • u₁) := by
        rw [zero_smul]
        exact hvd0 ▸ (hv.differentiableAt ((isOpen_unitBall n).mem_nhds
          (zero_mem_unitBall n))).hasFDerivAt
      have hline0 : HasDerivAt (fun ζ : ℂ ↦ ζ • u₁) u₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const u₁
      have hcomp := (innerSL ℂ u₂).hasFDerivAt.comp_hasDerivAt 0
        (hv_at0.comp_hasDerivAt 0 hline0)
      have hfun : (⇑(innerSL ℂ u₂) ∘ v ∘ fun ζ : ℂ ↦ ζ • u₁) = φ := by
        ext ζ; simp [φ]
      rw [hfun] at hcomp
      simpa [innerSL_apply_apply, inner_smul_right] using hcomp.deriv
    let g : ℂ → ℂ := dslope φ 0
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
        hφ_diff
    have hg_le : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ by
      simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hφ_diff hφ_maps hζ
    let a : ℂ := g 0
    let b : ℝ := ‖a‖
    have ha_eq : a = (c : ℂ) * ⟪u₂, u₁⟫_ℂ := by simp [a, g, dslope_same, hφ_deriv0]
    have hb_le_c : b ≤ c := by
      rw [show b = ‖(c : ℂ) * ⟪u₂, u₁⟫_ℂ‖ from congrArg norm ha_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      have hcs : ‖⟪u₂, u₁⟫_ℂ‖ ≤ 1 := by
        calc ‖⟪u₂, u₁⟫_ℂ‖ ≤ ‖u₂‖ * ‖u₁‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [hu₂_norm, hu₁_norm, mul_one]
      exact mul_le_of_le_one_right hc_pos.le hcs
    have hb_lt : b < 1 := hb_le_c.trans_lt hc_lt
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one hg_diff hg_le hb_lt
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps hr_ball
      (mem_ball_self zero_lt_one)
    rw [TauCeti.pseudoHyperbolicExpr_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] at hsp
    have hden_pos : 0 < ‖1 - conj a * g r‖ :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hg_le r hr_ball) hb_lt
    have hsp' : ‖g r - a‖ ≤ r * ‖1 - conj a * g r‖ := (div_le_iff₀ hden_pos).mp hsp
    have hsq_le : ‖g r - a‖ ^ 2 ≤ r ^ 2 * ‖1 - conj a * g r‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hsp' 2
      rwa [mul_pow] at h1
    let x : ℝ := ‖v z‖ / r
    have hx_pos : 0 < x := div_pos hvz_pos hr_pos
    have hgr_eq : g r = (x : ℂ) := by
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [show g r = dslope φ 0 r from rfl, dslope_of_ne _ hr_ne, slope_def_module, sub_zero,
        hφ0, sub_zero, smul_eq_mul]
      have hφr : φ r = (‖v z‖ : ℂ) := by simp [φ, hru₁, hu₂_vz]
      rw [hφr]
      push_cast [x]
      ring
    have hx_le_one : x ≤ 1 := by
      have := hg_le r hr_ball
      rwa [hgr_eq, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at this
    have hnorm_num : ‖(x : ℂ) - a‖ ^ 2 = x ^ 2 - 2 * (conj a * (x : ℂ)).re + b ^ 2 := by
      have h := norm_sub_sq (𝕜 := ℂ) (x : ℂ) a
      have hre : RCLike.re ⟪(x : ℂ), a⟫_ℂ = (conj a * (x : ℂ)).re := by
        have hin : ⟪(x : ℂ), a⟫_ℂ = conj (conj a * (x : ℂ)) := by
          rw [RCLike.inner_apply, map_mul, Complex.conj_conj]
        rw [RCLike.re_to_complex, hin, Complex.conj_re]
      rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le, hre] at h
      exact h
    have hnorm_den : ‖(1 : ℂ) - conj a * (x : ℂ)‖ ^ 2 =
        1 - 2 * (conj a * (x : ℂ)).re + b ^ 2 * x ^ 2 := by
      have h := norm_sub_sq (𝕜 := ℂ) (1 : ℂ) (conj a * (x : ℂ))
      have h1 : RCLike.re ⟪(1 : ℂ), conj a * (x : ℂ)⟫_ℂ = (conj a * (x : ℂ)).re := by simp
      have h2 : ‖conj a * (x : ℂ)‖ ^ 2 = b ^ 2 * x ^ 2 := by
        rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, mul_pow]
      rw [norm_one, one_pow, h1, h2] at h
      exact h
    rw [hgr_eq, hnorm_num, hnorm_den] at hsq_le
    have hre_le : (conj a * (x : ℂ)).re ≤ b * x := by
      calc (conj a * (x : ℂ)).re ≤ ‖conj a * (x : ℂ)‖ := Complex.re_le_norm _
        _ = b * x := by
          rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have h1_sub_r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hquad_re :
        (1 - r ^ 2 * b ^ 2) * x ^ 2 - 2 * (1 - r ^ 2) * (conj a * (x : ℂ)).re +
          (b ^ 2 - r ^ 2) ≤ 0 := by
      linarith
    have hquad_bx :
        (1 - r ^ 2 * b ^ 2) * x ^ 2 - 2 * (1 - r ^ 2) * (b * x) + (b ^ 2 - r ^ 2) ≤ 0 := by
      have hsub : 2 * (1 - r ^ 2) * (conj a * (x : ℂ)).re ≤ 2 * (1 - r ^ 2) * (b * x) :=
        mul_le_mul_of_nonneg_left hre_le (by linarith)
      linarith
    have hprod_nonpos :
        ((1 + b * r) * x - (b + r)) * ((1 - b * r) * x - (b - r)) ≤ 0 := by
      have hid : ((1 + b * r) * x - (b + r)) * ((1 - b * r) * x - (b - r)) =
          (1 - r ^ 2 * b ^ 2) * x ^ 2 - 2 * (1 - r ^ 2) * (b * x) + (b ^ 2 - r ^ 2) := by ring
      linarith
    have hdiff_AB :
        ((1 - b * r) * x - (b - r)) - ((1 + b * r) * x - (b + r)) =
          2 * r * (1 - b * x) := by ring
    have h1_bx : 0 < 1 - b * x := by nlinarith [norm_nonneg a]
    have hA_nonpos : (1 + b * r) * x - (b + r) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hB_pos : 0 < (1 - b * r) * x - (b - r) := by nlinarith
      nlinarith [mul_pos hpos hB_pos]
    have h1_br : 0 < 1 + b * r := by positivity
    have h1_cr : 0 < 1 + c * r := by positivity
    have hx_le_b : x ≤ (b + r) / (1 + b * r) := (le_div_iff₀ h1_br).mpr (by linarith)
    have hmono : (b + r) / (1 + b * r) ≤ (c + r) / (1 + c * r) := by
      rw [div_le_div_iff₀ h1_br h1_cr]
      have hid : (c + r) * (1 + b * r) - (b + r) * (1 + c * r) =
          (c - b) * (1 - r ^ 2) := by ring
      have hnn : 0 ≤ (c - b) * (1 - r ^ 2) := mul_nonneg (sub_nonneg.mpr hb_le_c) h1_sub_r2.le
      linarith
    have hrx : ‖v z‖ = r * x := by dsimp [x]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
    rw [hrx, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hx_le_b.trans hmono) hr_pos.le

/-- One-step sharpened Schwarz–Pick bound for transition mappings $v_{s, t}$ ($s \le t$). -/
theorem IsLoewnerChain.norm_transitionMap_le_mul_add_div {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t)
    (z : unitBall n) :
    ‖hf.transitionMap hst z‖ ≤
      ‖(z : EuclideanSpace ℂ (Fin n))‖ *
        (Real.exp (-((t : ℝ) - (s : ℝ))) + ‖(z : EuclideanSpace ℂ (Fin n))‖) /
        (1 + Real.exp (-((t : ℝ) - (s : ℝ))) * ‖(z : EuclideanSpace ℂ (Fin n))‖) := by
  let v := hf.transitionMap hst
  have hmaps : MapsTo v.extend (unitBall n) (unitBall n) := fun w hw ↦ by
    rw [v.extend_of_mem hw]; exact hf.transitionMap_mem_unitBall hst ⟨w, hw⟩
  have hv0 : v.extend 0 = 0 := by
    rw [v.extend_of_mem (zero_mem_unitBall n)]; exact hf.transitionMap_originBall hst
  have hc : Real.exp (-((t : ℝ) - (s : ℝ))) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [NNReal.coe_le_coe.mpr hst])⟩
  simpa [v.extend_coe z] using
    norm_le_mul_add_div_one_add_mul_of_mapsTo_unitBall v.differentiableOn_extend' hmaps hv0 hc
      (hf.differential_transitionMap_originBall hst) z.2

private lemma koebeKernel_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    r₁ / (1 - r₁) ^ 2 ≤ r₂ / (1 - r₂) ^ 2 := by
  have hd₁ : 0 < (1 - r₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hd₂ : 0 < (1 - r₂) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hid : r₂ * (1 - r₁) ^ 2 - r₁ * (1 - r₂) ^ 2 = (r₂ - r₁) * (1 - r₁ * r₂) := by ring
  have hprod : r₁ * r₂ < 1 := by nlinarith
  nlinarith

private lemma koebeKernel_step_le {r r' c : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hr' : 0 ≤ r') (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hstep : r' ≤ r * (c + r) / (1 + c * r)) :
    r' / (1 - r') ^ 2 ≤ (c + (1 - c) ^ 2 / 4) * (r / (1 - r) ^ 2) := by
  rcases hc with ⟨hc_pos, hc_le⟩
  have h1_cr : 0 < 1 + c * r := by positivity
  let u : ℝ := r * (c + r) / (1 + c * r)
  have hu_lt : u < 1 := by
    rw [div_lt_one h1_cr]
    nlinarith
  have hmono : r' / (1 - r') ^ 2 ≤ u / (1 - u) ^ 2 := koebeKernel_mono hr' hstep hu_lt
  have h1_r : 1 - r ≠ 0 := by linarith
  have h1_add_r : 1 + r ≠ 0 := by linarith
  have hu_id : u / (1 - u) ^ 2 = ((c + r) * (1 + c * r) / (1 + r) ^ 2) * (r / (1 - r) ^ 2) := by
    dsimp only [u]
    have h1_u : 1 - r * (c + r) / (1 + c * r) = (1 - r) * (1 + r) / (1 + c * r) := by
      field_simp [h1_cr.ne']; ring
    rw [h1_u]
    field_simp [h1_cr.ne', h1_r, h1_add_r]
  have hfac_le : (c + r) * (1 + c * r) / (1 + r) ^ 2 ≤ c + (1 - c) ^ 2 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + r))]
    have hid : (c + (1 - c) ^ 2 / 4) * (1 + r) ^ 2 - (c + r) * (1 + c * r) =
        (1 - c) ^ 2 * (1 - r) ^ 2 / 4 := by ring
    nlinarith [sq_nonneg ((1 - c) * (1 - r))]
  calc r' / (1 - r') ^ 2 ≤ u / (1 - u) ^ 2 := hmono
    _ = ((c + r) * (1 + c * r) / (1 + r) ^ 2) * (r / (1 - r) ^ 2) := hu_id
    _ ≤ (c + (1 - c) ^ 2 / 4) * (r / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_right hfac_le (div_nonneg hr (sq_nonneg _))

private lemma exp_neg_step_factor_le {x Δ : ℝ} (hx0 : 0 ≤ x) (hxΔ : x ≤ Δ) :
    Real.exp (-x) + (1 - Real.exp (-x)) ^ 2 / 4 ≤
      Real.exp (-x + Real.exp Δ * x ^ 2 / 4) := by
  have h1_sub_nn : 0 ≤ 1 - Real.exp (-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1_sub_le : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have hsq_le : (1 - Real.exp (-x)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h1_sub_nn h1_sub_le 2
  have hexp_le : Real.exp x ≤ Real.exp Δ := Real.exp_le_exp.mpr hxΔ
  have hprod_le : Real.exp x * (1 - Real.exp (-x)) ^ 2 / 4 ≤ Real.exp Δ * x ^ 2 / 4 := by
    have := mul_le_mul hexp_le hsq_le (sq_nonneg _) (Real.exp_pos Δ).le
    linarith
  have hfac : Real.exp (-x) + (1 - Real.exp (-x)) ^ 2 / 4 =
      Real.exp (-x) * (1 + Real.exp x * (1 - Real.exp (-x)) ^ 2 / 4) := by
    have he0 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-x) + (1 - Real.exp (-x)) ^ 2 / 4
        = Real.exp (-x) * 1 + (Real.exp (-x) * Real.exp x) * (1 - Real.exp (-x)) ^ 2 / 4 := by
          rw [mul_one, he0, one_mul]
      _ = Real.exp (-x) * (1 + Real.exp x * (1 - Real.exp (-x)) ^ 2 / 4) := by ring
  calc Real.exp (-x) + (1 - Real.exp (-x)) ^ 2 / 4
      = Real.exp (-x) * (1 + Real.exp x * (1 - Real.exp (-x)) ^ 2 / 4) := hfac
    _ ≤ Real.exp (-x) * (1 + Real.exp Δ * x ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (-x) * Real.exp (Real.exp Δ * x ^ 2 / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (Real.exp Δ * x ^ 2 / 4)]
    _ = Real.exp (-x + Real.exp Δ * x ^ 2 / 4) := (Real.exp_add _ _).symm

/-- **Pfaltzgraff distortion inequality** for the transition mappings $v_{s, t}$ ($0 \le s \le t$)
of a Loewner chain $(f_t)_{t \ge 0}$:
$$
\frac{\|v_{s, t}(z)\|}{(1 - \|v_{s, t}(z)\|)^2}
\le e^{-(t - s)} \frac{\|z\|}{(1 - \|z\|)^2}, \qquad z \in \mathbb{B}^n.
$$ -/
theorem IsLoewnerChain.pfaltzgraff_distortion_transitionMap {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t)
    (z : unitBall n) :
    ‖hf.transitionMap hst z‖ / (1 - ‖hf.transitionMap hst z‖) ^ 2 ≤
      Real.exp (-((t : ℝ) - (s : ℝ))) *
        (‖(z : EuclideanSpace ℂ (Fin n))‖ / (1 - ‖(z : EuclideanSpace ℂ (Fin n))‖) ^ 2) := by
  let Δ : ℝ := (t : ℝ) - (s : ℝ)
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  let Kz : ℝ := ‖(z : EuclideanSpace ℂ (Fin n))‖ / (1 - ‖(z : EuclideanSpace ℂ (Fin n))‖) ^ 2
  have hN_bound : ∀ N : ℕ, 1 ≤ N →
      ‖hf.transitionMap hst z‖ / (1 - ‖hf.transitionMap hst z‖) ^ 2 ≤
        Real.exp (-Δ + Real.exp Δ * Δ ^ 2 / (4 * (N : ℝ))) * Kz := by
    intro N hN
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
    let h_step : ℝ := Δ / (N : ℝ)
    have hh_nn : 0 ≤ h_step := div_nonneg hΔ_nn hN_pos.le
    have hh_le_Δ : h_step ≤ Δ := div_le_self hΔ_nn (by exact_mod_cast hN)
    let τ : ℕ → ℝ≥0 := fun k ↦ ⟨(s : ℝ) + (k : ℝ) * h_step, by positivity⟩
    have hτ_coe : ∀ k : ℕ, ((τ k : ℝ≥0) : ℝ) = (s : ℝ) + (k : ℝ) * h_step := fun _ ↦ rfl
    have hτ0 : τ 0 = s := by ext; rw [hτ_coe]; simp
    have hτN : τ N = t := by
      ext
      rw [hτ_coe]
      dsimp only [h_step]
      rw [mul_div_cancel₀ Δ hN_pos.ne']
      dsimp only [Δ]
      ring
    have hs_le_τ : ∀ k : ℕ, s ≤ τ k := fun k ↦ by
      rw [← NNReal.coe_le_coe, hτ_coe]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_nn)
    have hτ_mono : ∀ k : ℕ, τ k ≤ τ (k + 1) := fun k ↦ by
      rw [← NNReal.coe_le_coe, hτ_coe, hτ_coe, Nat.cast_add, Nat.cast_one]
      linarith
    let α : ℝ := -h_step + Real.exp Δ * h_step ^ 2 / 4
    have hind : ∀ k : ℕ,
        ‖hf.transitionMap (hs_le_τ k) z‖ / (1 - ‖hf.transitionMap (hs_le_τ k) z‖) ^ 2 ≤
          Real.exp ((k : ℝ) * α) * Kz := by
      intro k
      induction k with
      | zero =>
        have h0 : hf.transitionMap (hs_le_τ 0) z = z.1 := by
          have hst0 : ∀ (u : ℝ≥0) (hu : s ≤ u), u = s → hf.transitionMap hu z = z.1 := by
            rintro u hu rfl
            simp
          exact hst0 (τ 0) (hs_le_τ 0) hτ0
        rw [h0, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      | succ k ih =>
        let wk : unitBall n :=
          ⟨hf.transitionMap (hs_le_τ k) z, hf.transitionMap_mem_unitBall (hs_le_τ k) z⟩
        have htrans : hf.transitionMap (hs_le_τ (k + 1)) z =
            hf.transitionMap (hτ_mono k) wk :=
          hf.transitionMap_trans (hs_le_τ k) (hτ_mono k) z
        rw [htrans]
        have hdiff_τ : ((τ (k + 1) : ℝ) - (τ k : ℝ)) = h_step := by
          rw [hτ_coe, hτ_coe, Nat.cast_add, Nat.cast_one]; ring
        have hone := hf.norm_transitionMap_le_mul_add_div (hτ_mono k) wk
        rw [hdiff_τ] at hone
        have hc_mem : Real.exp (-h_step) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
        have hkoebe := koebeKernel_step_le (norm_nonneg wk.1) (mem_unitBall_iff.mp wk.2)
          (norm_nonneg _) hc_mem hone
        have hexp_step := exp_neg_step_factor_le hh_nn hh_le_Δ
        calc ‖hf.transitionMap (hτ_mono k) wk‖ / (1 - ‖hf.transitionMap (hτ_mono k) wk‖) ^ 2
            ≤ (Real.exp (-h_step) + (1 - Real.exp (-h_step)) ^ 2 / 4) *
                (‖wk.1‖ / (1 - ‖wk.1‖) ^ 2) := hkoebe
          _ ≤ Real.exp α * (‖wk.1‖ / (1 - ‖wk.1‖) ^ 2) :=
              mul_le_mul_of_nonneg_right hexp_step (div_nonneg (norm_nonneg _) (sq_nonneg _))
          _ ≤ Real.exp α * (Real.exp ((k : ℝ) * α) * Kz) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos α).le
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * α) * Kz := by
              rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
              congr 2; ring
    have hN_spec := hind N
    have hτN_eq : hf.transitionMap (hs_le_τ N) z = hf.transitionMap hst z := by
      have : ∀ (u : ℝ≥0) (hu : s ≤ u), u = t → hf.transitionMap hu z = hf.transitionMap hst z := by
        rintro u hu rfl; rfl
      exact this (τ N) (hs_le_τ N) hτN
    have hexp_eq : (N : ℝ) * α = -Δ + Real.exp Δ * Δ ^ 2 / (4 * (N : ℝ)) := by
      dsimp only [α, h_step]
      field_simp [hN_pos.ne']
    rwa [hτN_eq, hexp_eq] at hN_spec
  have htend : Tendsto
      (fun k : ℕ ↦ Real.exp (-Δ + Real.exp Δ * Δ ^ 2 / (4 * ((k + 1 : ℕ) : ℝ))) * Kz)
      atTop (𝓝 (Real.exp (-Δ) * Kz)) := by
    have hdiv : Tendsto (fun k : ℕ ↦ Real.exp Δ * Δ ^ 2 / (4 * ((k + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have harg : Tendsto (fun k : ℕ ↦ -Δ + Real.exp Δ * Δ ^ 2 / (4 * ((k + 1 : ℕ) : ℝ)))
        atTop (𝓝 (-Δ)) := by
      simpa using hdiv.const_add (-Δ)
    exact (Real.continuous_exp.tendsto (-Δ) |>.comp harg).mul_const Kz
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hN_bound (k + 1) (Nat.succ_pos k))

/-- **Uniform step bound** on $\mathbb{B}^n$: if $v : \mathbb{B}^n \to \mathbb{B}^n$ is holomorphic
with $v(0) = 0$ and $dv(0) = c \, \mathrm{Id}$ for $c \in (0, 1]$, then
$$
\|v(z) - z\| \le \|z\| \sqrt{\frac{6(1 - c)}{1 - \|z\|}}, \qquad z \in \mathbb{B}^n.
$$ -/
theorem norm_sub_id_le_mul_sqrt_of_mapsTo_unitBall {n : ℕ}
    {v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hv : DifferentiableOn ℂ v (unitBall n))
    (hmaps : MapsTo v (unitBall n) (unitBall n))
    (hv0 : v 0 = 0) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hvd0 : fderiv ℂ v 0 = (c : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖v z - z‖ ≤ ‖z‖ * Real.sqrt (6 * (1 - c) / (1 - ‖z‖)) := by
  rcases hc with ⟨hc_pos, hc_le⟩
  by_cases hz0 : z = 0
  · simp [hz0, hv0]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_unitBall_iff.mp hz
  have h1_r : 0 < 1 - r := sub_pos.mpr hr_lt
  let u₁ : EuclideanSpace ℂ (Fin n) := ((r : ℂ)⁻¹) • z
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      inv_mul_cancel₀ hr_pos.ne']
  have hru₁ : (r : ℂ) • u₁ = z := by
    dsimp only [u₁]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
  let ψ : ℂ → ℂ := fun ζ ↦ ⟪u₁, v (ζ • u₁)⟫_ℂ
  have hline_maps : MapsTo (fun ζ : ℂ ↦ ζ • u₁) (ball (0 : ℂ) 1) (unitBall n) := fun ζ hζ ↦ by
    rw [mem_unitBall_iff, norm_smul, hu₁_norm, mul_one]; exact mem_ball_zero_iff.mp hζ
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    (innerSL ℂ u₁).differentiable.comp_differentiableOn
      (hv.comp (differentiable_id.smul_const u₁).differentiableOn hline_maps)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hv0]
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (closedBall (ψ 0) 1) := fun ζ hζ ↦ by
    rw [hψ0, mem_closedBall_zero_iff]
    calc ‖⟪u₁, v (ζ • u₁)⟫_ℂ‖ ≤ ‖u₁‖ * ‖v (ζ • u₁)‖ := norm_inner_le_norm _ _
      _ = ‖v (ζ • u₁)‖ := by rw [hu₁_norm, one_mul]
      _ ≤ 1 := (mem_unitBall_iff.mp (hmaps (hline_maps hζ))).le
  have hψ_deriv0 : deriv ψ 0 = (c : ℂ) := by
    have hv_at0 : HasFDerivAt v ((c : ℂ) • ContinuousLinearMap.id ℂ _) ((0 : ℂ) • u₁) := by
      rw [zero_smul]
      exact hvd0 ▸ (hv.differentiableAt ((isOpen_unitBall n).mem_nhds
        (zero_mem_unitBall n))).hasFDerivAt
    have hline0 : HasDerivAt (fun ζ : ℂ ↦ ζ • u₁) u₁ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const u₁
    have hcomp := (innerSL ℂ u₁).hasFDerivAt.comp_hasDerivAt 0
      (hv_at0.comp_hasDerivAt 0 hline0)
    have hfun : (⇑(innerSL ℂ u₁) ∘ v ∘ fun ζ : ℂ ↦ ζ • u₁) = ψ := by
      ext ζ; simp [ψ]
    rw [hfun] at hcomp
    have hd : deriv ψ 0 = (c : ℂ) * ⟪u₁, u₁⟫_ℂ := by
      simpa [innerSL_apply_apply, inner_smul_right] using hcomp.deriv
    have hu₁_inner : ⟪u₁, u₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu₁_norm]; simp
    rw [hd, hu₁_inner, mul_one]
  let g : ℂ → ℂ := dslope ψ 0
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      hψ_diff
  have hg_le : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ by
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hψ_diff hψ_maps hζ
  have hg0 : g 0 = (c : ℂ) := by simp [g, dslope_same, hψ_deriv0]
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  have hinner_zvz : (⟪z, v z⟫_ℂ).re = r ^ 2 * (g r).re := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hgr_mul : (r : ℂ) * g r = ⟪u₁, v z⟫_ℂ := by
      rw [show g r = dslope ψ 0 r from rfl, dslope_of_ne _ hr_ne, slope_def_module, sub_zero,
        hψ0, sub_zero, smul_eq_mul, mul_inv_cancel_left₀ hr_ne]
      simp [ψ, hru₁]
    have hzvz : ⟪z, v z⟫_ℂ = ((r ^ 2 : ℝ) : ℂ) * g r := by
      calc ⟪z, v z⟫_ℂ = ⟪(r : ℂ) • u₁, v z⟫_ℂ := by rw [hru₁]
        _ = (r : ℂ) * ⟪u₁, v z⟫_ℂ := by rw [inner_smul_left, Complex.conj_ofReal]
        _ = (r : ℂ) * ((r : ℂ) * g r) := by rw [hgr_mul]
        _ = ((r ^ 2 : ℝ) : ℂ) * g r := by push_cast; ring
    rw [hzvz, Complex.re_ofReal_mul]
  have hnorm_sub_sq : ‖v z - z‖ ^ 2 = ‖v z‖ ^ 2 - 2 * r ^ 2 * (g r).re + r ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
    change ‖z‖ ^ 2 - 2 * (⟪z, v z⟫_ℂ).re + ‖v z‖ ^ 2 = _
    rw [hinner_zvz]
    dsimp only [r]
    ring
  have hvz_le_r : ‖v z‖ ≤ r := norm_le_of_mapsTo_unitBall hv hmaps hv0 hz
  have hvz_sq_le : ‖v z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvz_le_r 2
  rcases hc_le.eq_or_lt with rfl | hc_lt
  · have hg0_norm : ‖g 0‖ = 1 := by simp [hg0]
    have hmax0 : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) 0 :=
      isMaxOn_iff.mpr fun w hw ↦ (hg_le w hw).trans_eq hg0_norm.symm
    have hgr_norm : ‖g r‖ = 1 :=
      (Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hg_diff (mem_ball_self zero_lt_one) hmax0 hr_ball).trans hg0_norm
    have hgr_add_norm : ‖g r + 1‖ = 2 := by
      have hg0_add : ‖g 0 + 1‖ = 2 := by rw [hg0]; norm_num
      have hmax_add : IsMaxOn (norm ∘ fun w ↦ g w + 1) (ball (0 : ℂ) 1) 0 :=
        isMaxOn_iff.mpr fun w hw ↦ by
          change ‖g w + 1‖ ≤ ‖g 0 + 1‖
          rw [hg0_add]
          calc ‖g w + 1‖ ≤ ‖g w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ 1 + 1 := add_le_add (hg_le w hw) (by simp)
            _ = 2 := by norm_num
      exact (Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (hg_diff.add_const 1)
        (mem_ball_self zero_lt_one) hmax_add hr_ball).trans hg0_add
    have hgr_re : (g r).re = 1 := by
      have hsq := norm_add_sq (𝕜 := ℂ) (g r) 1
      have hre1 : RCLike.re ⟪g r, (1 : ℂ)⟫_ℂ = (g r).re := by
        have hin : ⟪g r, (1 : ℂ)⟫_ℂ = conj (g r) * 1 := by rw [RCLike.inner_apply, mul_comm]
        rw [RCLike.re_to_complex, hin, mul_one, Complex.conj_re]
      rw [hgr_add_norm, hgr_norm, norm_one, hre1] at hsq
      linarith
    have hsq0 : ‖v z - z‖ ^ 2 ≤ 0 := by rw [hnorm_sub_sq, hgr_re]; linarith
    have h0 : ‖v z - z‖ = 0 := by nlinarith [norm_nonneg (v z - z)]
    rw [h0]
    positivity
  · have hg0_lt : ‖g 0‖ < 1 := by
      rw [hg0, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]; exact hc_lt
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one hg_diff hg_le hg0_lt
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps hr_ball
      (mem_ball_self zero_lt_one)
    rw [TauCeti.pseudoHyperbolicExpr_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, hg0,
      Complex.conj_ofReal] at hsp
    have hc_norm_lt : ‖(c : ℂ)‖ < 1 := by
      rwa [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hden_pos : 0 < ‖1 - (c : ℂ) * g r‖ := by
      simpa [Complex.conj_ofReal] using
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hg_le r hr_ball)
          hc_norm_lt
    have hsp' : ‖g r - (c : ℂ)‖ ≤ r * ‖1 - (c : ℂ) * g r‖ := (div_le_iff₀ hden_pos).mp hsp
    have hden_tri : ‖1 - (c : ℂ) * g r‖ ≤ 2 * (1 - c) + ‖g r - (c : ℂ)‖ := by
      have hid : (1 : ℂ) - (c : ℂ) * g r =
          ((1 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * ((c : ℂ) - g r) := by push_cast; ring
      have h1_c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
      calc ‖1 - (c : ℂ) * g r‖
          = ‖((1 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * ((c : ℂ) - g r)‖ := congrArg norm hid
        _ ≤ ‖((1 - c ^ 2 : ℝ) : ℂ)‖ + ‖(c : ℂ) * ((c : ℂ) - g r)‖ := norm_add_le _ _
        _ = (1 - c ^ 2) + c * ‖g r - (c : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg h1_c2, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hc_pos.le, norm_sub_rev]
        _ ≤ 2 * (1 - c) + ‖g r - (c : ℂ)‖ := by
            have h1 : 1 - c ^ 2 ≤ 2 * (1 - c) := by nlinarith
            have h2 : c * ‖g r - (c : ℂ)‖ ≤ 1 * ‖g r - (c : ℂ)‖ :=
              mul_le_mul_of_nonneg_right hc_lt.le (norm_nonneg _)
            linarith
    have hdiff_le : ‖g r - (c : ℂ)‖ ≤ 2 * (1 - c) / (1 - r) := by
      rw [le_div_iff₀ h1_r]
      have hmul : r * ‖1 - (c : ℂ) * g r‖ ≤ 2 * (1 - c) + r * ‖g r - (c : ℂ)‖ := by
        have h1 := mul_le_mul_of_nonneg_left hden_tri hr_pos.le
        have h2 : r * (2 * (1 - c)) ≤ 1 * (2 * (1 - c)) :=
          mul_le_mul_of_nonneg_right hr_lt.le (by linarith)
        linarith
      linarith
    have hre_sub : c - (g r).re ≤ ‖g r - (c : ℂ)‖ := by
      have h : (((c : ℂ) - g r)).re ≤ ‖(c : ℂ) - g r‖ := Complex.re_le_norm _
      simpa [norm_sub_rev] using h
    have hsq_bound : ‖v z - z‖ ^ 2 ≤ (r * Real.sqrt (6 * (1 - c) / (1 - r))) ^ 2 := by
      have h1_c_div : 1 - c ≤ (1 - c) / (1 - r) := by
        rw [le_div_iff₀ h1_r]; nlinarith
      have hrad_nn : 0 ≤ 6 * (1 - c) / (1 - r) := div_nonneg (by linarith) h1_r.le
      rw [mul_pow, Real.sq_sqrt hrad_nn]
      calc ‖v z - z‖ ^ 2 = ‖v z‖ ^ 2 - 2 * r ^ 2 * (g r).re + r ^ 2 := hnorm_sub_sq
        _ ≤ r ^ 2 - 2 * r ^ 2 * (c - ‖g r - (c : ℂ)‖) + r ^ 2 := by nlinarith
        _ = 2 * r ^ 2 * ((1 - c) + ‖g r - (c : ℂ)‖) := by ring
        _ ≤ 2 * r ^ 2 * ((1 - c) / (1 - r) + 2 * (1 - c) / (1 - r)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1_c_div hdiff_le) (by positivity)
        _ = r ^ 2 * (6 * (1 - c) / (1 - r)) := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound

/-- Uniform step bound for transition mappings $v_{s, t}$ ($0 \le s \le t$) of a Loewner chain:
$\|v_{s, t}(z) - z\| \le \|z\| \sqrt{6(1 - e^{-(t - s)}) / (1 - \|z\|)}$. -/
theorem IsLoewnerChain.norm_transitionMap_sub_le {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t)
    (z : unitBall n) :
    ‖hf.transitionMap hst z - (z : EuclideanSpace ℂ (Fin n))‖ ≤
      ‖(z : EuclideanSpace ℂ (Fin n))‖ *
        Real.sqrt (6 * (1 - Real.exp (-((t : ℝ) - (s : ℝ)))) /
          (1 - ‖(z : EuclideanSpace ℂ (Fin n))‖)) := by
  let v := hf.transitionMap hst
  have hmaps : MapsTo v.extend (unitBall n) (unitBall n) := fun w hw ↦ by
    rw [v.extend_of_mem hw]; exact hf.transitionMap_mem_unitBall hst ⟨w, hw⟩
  have hv0 : v.extend 0 = 0 := by
    rw [v.extend_of_mem (zero_mem_unitBall n)]; exact hf.transitionMap_originBall hst
  have hc : Real.exp (-((t : ℝ) - (s : ℝ))) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [NNReal.coe_le_coe.mpr hst])⟩
  simpa [v.extend_coe z] using
    norm_sub_id_le_mul_sqrt_of_mapsTo_unitBall v.differentiableOn_extend' hmaps hv0 hc
      (hf.differential_transitionMap_originBall hst) z.2

/-! ### 4. Growth Bound and Differential Growth Estimate on $S^0(\mathbb{B}^n)$ -/

/-- **Growth theorem on $S^0(\mathbb{B}^n)$**: every $f_0 \in S^0(\mathbb{B}^n)$ satisfies
$\|f_0(z)\| \le \|z\| / (1 - \|z\|)^2$ for all $z \in \mathbb{B}^n$. -/
theorem norm_apply_le_of_mem_classS0 {n : ℕ} {f₀ : HolomorphicBallMap n}
    (hf₀ : f₀ ∈ classS0 n) (z : unitBall n) :
    ‖f₀ z‖ ≤ ‖(z : EuclideanSpace ℂ (Fin n))‖ /
      (1 - ‖(z : EuclideanSpace ℂ (Fin n))‖) ^ 2 := by
  obtain ⟨-, f, ⟨hf_chain, hf_norm⟩, rfl⟩ := hf₀
  obtain ⟨M₀, hM₀⟩ := hf_norm.exists_norm_le_on_closedBall (r := 1 / 2) (by norm_num)
  let M : ℝ := max M₀ 0
  let C : ℝ := 4 * (M + 1 / 2) / (1 / 2) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  let Kz : ℝ := ‖(z : EuclideanSpace ℂ (Fin n))‖ / (1 - ‖(z : EuclideanSpace ℂ (Fin n))‖) ^ 2
  have hKz_nn : 0 ≤ Kz := div_nonneg (norm_nonneg _) (sq_nonneg _)
  have hquad : ∀ (t : ℝ≥0) {w : EuclideanSpace ℂ (Fin n)},
      w ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 4) →
      ‖(Real.exp (-(t : ℝ)) • f t).extend w‖ ≤ ‖w‖ + C * ‖w‖ ^ 2 := by
    intro t w hw
    let ht := Real.exp (-(t : ℝ)) • f t
    have hht_S : ht ∈ classS n := hf_chain.1 t
    have hht0 : ht.extend 0 = 0 := by
      rw [ht.extend_of_mem (zero_mem_unitBall n)]; exact hht_S.2.1
    have hw' : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ((1 / 2 : ℝ) / 2) := by
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]; exact hw
    have hsub := norm_sub_id_le_mul_sq_of_norm_le (R := 1) (r := 1 / 2) (M := M)
      (by norm_num) (by norm_num) ht.differentiableOn_extend' hht0 hht_S.2.2
      (fun u hu ↦ (hM₀ ht ⟨t, rfl⟩ u hu).trans (le_max_left M₀ 0)) w hw'
    calc ‖ht.extend w‖ = ‖(ht.extend w - w) + w‖ := by congr 1; abel
      _ ≤ ‖ht.extend w - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 4 * (M + 1 / 2) / (1 / 2) ^ 2 * ‖w‖ ^ 2 + ‖w‖ := by linarith [hsub]
      _ = ‖w‖ + C * ‖w‖ ^ 2 := by dsimp [C]; ring
  have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hev_small : ∀ᶠ k : ℕ in atTop, Real.exp (-(k : ℝ)) * Kz < 1 / 4 := by
    have h0 : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ)) * Kz) atTop (𝓝 0) := by
      simpa using hexp0.mul_const Kz
    exact h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_le : ∀ᶠ k : ℕ in atTop,
      ‖f 0 z‖ ≤ Kz + C * Kz ^ 2 * Real.exp (-(k : ℝ)) := by
    filter_upwards [hev_small] with k hk
    let t : ℝ≥0 := (k : ℝ≥0)
    have ht_coe : (t : ℝ) = (k : ℝ) := rfl
    have h0t : (0 : ℝ≥0) ≤ t := Nat.cast_nonneg k
    let wt : unitBall n :=
      ⟨hf_chain.transitionMap h0t z, hf_chain.transitionMap_mem_unitBall h0t z⟩
    have hpf := hf_chain.pfaltzgraff_distortion_transitionMap h0t z
    rw [NNReal.coe_zero, sub_zero, ht_coe] at hpf
    have h1_wt : (1 - ‖wt.1‖) ^ 2 ≤ 1 := by
      have hlt : ‖wt.1‖ < 1 := mem_unitBall_iff.mp wt.2
      nlinarith [norm_nonneg wt.1]
    have hwt_le : ‖wt.1‖ ≤ Real.exp (-(k : ℝ)) * Kz := by
      have h1_pos : 0 < (1 - ‖wt.1‖) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (mem_unitBall_iff.mp wt.2))
      have hle_div : ‖wt.1‖ ≤ ‖wt.1‖ / (1 - ‖wt.1‖) ^ 2 := by
        rw [le_div_iff₀ h1_pos]; nlinarith [norm_nonneg wt.1]
      exact hle_div.trans hpf
    have hwt_cb : wt.1 ∈ closedBall 0 (1 / 4) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hf0_eq : f 0 z = Real.exp (k : ℝ) • (Real.exp (-(t : ℝ)) • f t).extend wt.1 := by
      rw [(Real.exp (-(t : ℝ)) • f t).extend_coe wt, HolomorphicBallMap.smul_real_apply,
        smul_smul, ht_coe, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      exact (hf_chain.apply_transitionMap h0t z).symm
    have hnorm_f0 : ‖f 0 z‖ = Real.exp (k : ℝ) * ‖(Real.exp (-(t : ℝ)) • f t).extend wt.1‖ := by
      rw [hf0_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hquad_wt := hquad t hwt_cb
    have hsq_wt : ‖wt.1‖ ^ 2 ≤ (Real.exp (-(k : ℝ)) * Kz) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hwt_le 2
    calc ‖f 0 z‖
        ≤ Real.exp (k : ℝ) * (Real.exp (-(k : ℝ)) * Kz + C * (Real.exp (-(k : ℝ)) * Kz) ^ 2) := by
          rw [hnorm_f0]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
      _ = (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) * Kz +
            C * Kz ^ 2 * ((Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) * Real.exp (-(k : ℝ))) := by
          ring
      _ = Kz + C * Kz ^ 2 * Real.exp (-(k : ℝ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]
  have hrhs_tend : Tendsto (fun k : ℕ ↦ Kz + C * Kz ^ 2 * Real.exp (-(k : ℝ))) atTop (𝓝 Kz) := by
    simpa using (hexp0.const_mul (C * Kz ^ 2)).const_add Kz
  exact ge_of_tendsto hrhs_tend hev_le

/-- **Schwarz–Pick operator-norm inequality on $\mathbb{B}^n$**: every holomorphic self-map
$F : \mathbb{B}^n \to \mathbb{B}^n$ satisfies $\|dF(\zeta)\| \le 1 / (1 - \|\zeta\|^2)$ at every
$\zeta \in \mathbb{B}^n$. -/
theorem norm_fderiv_le_of_mapsTo_unitBall {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : DifferentiableOn ℂ F (unitBall n))
    (hmaps : MapsTo F (unitBall n) (unitBall n))
    {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ζ ∈ unitBall n) :
    ‖fderiv ℂ F ζ‖ ≤ 1 / (1 - ‖ζ‖ ^ 2) := by
  have hζ_lt : ‖ζ‖ < 1 := mem_unitBall_iff.mp hζ
  have h1_ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let w := F ζ
  have hw_ball : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := hmaps hζ
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
  have h1_w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  let u := fderiv ℂ F ζ v
  have hlow : ‖u‖ ≤ Complex.kobayashiMetric (ball 0 1) w u := by
    rw [Complex.kobayashiMetric_ball_zero_one hw_ball u, le_div_iff₀ h1_w]
    refine Real.le_sqrt_of_sq_le ?_
    have hid : ((1 - ‖w‖ ^ 2) * ‖u‖ ^ 2 + ‖⟪w, u⟫_ℂ‖ ^ 2) - (‖u‖ * (1 - ‖w‖ ^ 2)) ^ 2 =
        (1 - ‖w‖ ^ 2) * ‖w‖ ^ 2 * ‖u‖ ^ 2 + ‖⟪w, u⟫_ℂ‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖u‖, sq_nonneg ‖⟪w, u⟫_ℂ‖]
  have hcomp := Complex.kobayashiMetric_comp_le isOpen_ball hζ hF hmaps v
  have hupp := Complex.kobayashiMetric_ball_le (a := (0 : EuclideanSpace ℂ (Fin n)))
    zero_lt_one hζ v
  rw [one_mul, one_pow, sub_zero] at hupp
  calc ‖u‖ ≤ Complex.kobayashiMetric (ball 0 1) w u := hlow
    _ ≤ Complex.kobayashiMetric (ball 0 1) ζ v := hcomp
    _ ≤ ‖v‖ / (1 - ‖ζ‖ ^ 2) := hupp
    _ = 1 / (1 - ‖ζ‖ ^ 2) * ‖v‖ := by ring

/-- Radial scaling estimate for the differential of $f \in S^0(\mathbb{B}^n)$: for every
$\rho \in (0, 1)$ and $\zeta \in \mathbb{B}^n$,
$$
\|df(\rho \zeta)\| \le \frac{1}{(1 - \rho)^2 (1 - \|\zeta\|^2)}.
$$ -/
theorem norm_differential_smul_le_of_mem_classS0 {n : ℕ}
    {f : HolomorphicBallMap n} (hf : f ∈ classS0 n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (ζ : unitBall n) :
    ‖f.differential ((ρ : ℂ) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ≤
      1 / ((1 - ρ) ^ 2 * (1 - ‖(ζ : EuclideanSpace ℂ (Fin n))‖ ^ 2)) := by
  rcases hρ with ⟨hρ_pos, hρ_lt⟩
  have h1_ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hscale_maps : MapsTo (fun w : EuclideanSpace ℂ (Fin n) ↦ (ρ : ℂ) • w)
      (unitBall n) (unitBall n) := fun w hw ↦ by
    rw [mem_unitBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    nlinarith [mem_unitBall_iff.mp hw, norm_nonneg w]
  let c_scale : ℝ := ρ⁻¹ * (1 - ρ) ^ 2
  have hc_pos : 0 < c_scale := by positivity
  let F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun w ↦ (c_scale : ℂ) • f.extend ((ρ : ℂ) • w)
  have hF_diff : DifferentiableOn ℂ F (unitBall n) :=
    (f.differentiableOn_extend'.comp (differentiable_id.const_smul (ρ : ℂ)).differentiableOn
      hscale_maps).const_smul (c_scale : ℂ)
  have hF_maps : MapsTo F (unitBall n) (unitBall n) := fun w hw ↦ by
    rw [mem_unitBall_iff]
    by_cases hw0 : w = 0
    · subst hw0
      have hf0 : f.extend 0 = 0 := by
        rw [f.extend_of_mem (zero_mem_unitBall n)]; exact hf.1.2.1
      simp [F, hf0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < 1 := mem_unitBall_iff.mp hw
      have hρw_mem : (ρ : ℂ) • w ∈ unitBall n := hscale_maps hw
      have hnorm_ρw : ‖(ρ : ℂ) • w‖ = ρ * ‖w‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      have hgrowth := norm_apply_le_of_mem_classS0 hf ⟨(ρ : ℂ) • w, hρw_mem⟩
      rw [← f.extend_of_mem hρw_mem, hnorm_ρw] at hgrowth
      have h1_ρw : 0 < 1 - ρ * ‖w‖ := by nlinarith
      have hden_lt : (1 - ρ) ^ 2 < (1 - ρ * ‖w‖) ^ 2 :=
        pow_lt_pow_left₀ (by nlinarith) h1_ρ.le two_ne_zero
      calc ‖F w‖ = c_scale * ‖f.extend ((ρ : ℂ) • w)‖ := by
            simp only [F, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        _ ≤ (ρ⁻¹ * (1 - ρ) ^ 2) * (ρ * ‖w‖ / (1 - ρ * ‖w‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hgrowth hc_pos.le
        _ = ‖w‖ * ((1 - ρ) ^ 2 / (1 - ρ * ‖w‖) ^ 2) := by
            field_simp [hρ_pos.ne', h1_ρw.ne']
        _ < 1 * 1 := by
            have hdiv_lt : (1 - ρ) ^ 2 / (1 - ρ * ‖w‖) ^ 2 < 1 :=
              (div_lt_one (sq_pos_of_pos h1_ρw)).mpr hden_lt
            nlinarith [div_nonneg (sq_nonneg (1 - ρ)) (sq_nonneg (1 - ρ * ‖w‖))]
        _ = 1 := mul_one 1
  have hF_has : HasFDerivAt F
      ((((1 - ρ) ^ 2 : ℝ) : ℂ) • f.differential ((ρ : ℂ) • ζ.1)) ζ.1 := by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ (ρ : ℂ) • w)
        ((ρ : ℂ) • ContinuousLinearMap.id ℂ _) ζ.1 :=
      (hasFDerivAt_id ζ.1).const_smul (ρ : ℂ)
    have h2 : HasFDerivAt f.extend (f.differential ((ρ : ℂ) • ζ.1)) ((ρ : ℂ) • ζ.1) :=
      f.hasFDerivAt_extend (hscale_maps ζ.2)
    refine ((h2.comp ζ.1 h1).const_smul (c_scale : ℂ)).congr_fderiv ?_
    ext v i
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_smul, PiLp.smul_apply, smul_eq_mul]
    have hmul : (c_scale : ℂ) * (ρ : ℂ) = (((1 - ρ) ^ 2 : ℝ) : ℂ) := by
      dsimp [c_scale]; push_cast; field_simp [hρ_pos.ne']
    rw [hmul]
  have hsp := norm_fderiv_le_of_mapsTo_unitBall hF_diff hF_maps ζ.2
  rw [hF_has.fderiv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg (1 - ρ))] at hsp
  have h1_ζ : 0 < 1 - ‖ζ.1‖ ^ 2 := by nlinarith [mem_unitBall_iff.mp ζ.2, norm_nonneg ζ.1]
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos h1_ρ) h1_ζ)]
  have hsp' := (le_div_iff₀ h1_ζ).mp hsp
  linarith

/-- **Differential growth estimate on $S^0(\mathbb{B}^n)$**: for every $f \in S^0(\mathbb{B}^n)$,
every $r \in (0, 1)$, and every $z \in \mathbb{B}^n$ with $\|z\| \le r$,
$$
\|df(z)\| \le \frac{(1 + \sqrt{r})^2}{(1 - r)^3}.
$$ -/
theorem norm_differential_le_of_mem_classS0 {n : ℕ}
    {f : HolomorphicBallMap n} (hf : f ∈ classS0 n)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (z : unitBall n) (hz : ‖(z : EuclideanSpace ℂ (Fin n))‖ ≤ r) :
    ‖f.differential z‖ ≤ (1 + Real.sqrt r) ^ 2 / (1 - r) ^ 3 := by
  rcases hr with ⟨hr_pos, hr_lt⟩
  let ρ : ℝ := Real.sqrt r
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr_pos
  have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hρ_lt : ρ < 1 := by nlinarith
  let ζ_vec : EuclideanSpace ℂ (Fin n) := ((ρ⁻¹ : ℝ) : ℂ) • z.1
  have hζ_norm_le : ‖ζ_vec‖ ≤ ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    calc ρ⁻¹ * ‖z.1‖ ≤ ρ⁻¹ * r := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hρ_pos.le)
      _ = ρ := by rw [← hρ_sq]; field_simp [hρ_pos.ne']
  let ζ : unitBall n := ⟨ζ_vec, mem_unitBall_iff.mpr (hζ_norm_le.trans_lt hρ_lt)⟩
  have hρζ : (ρ : ℂ) • ζ.1 = z.1 := by
    dsimp only [ζ, ζ_vec]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ_pos.ne', Complex.ofReal_one, one_smul]
  have hstep := norm_differential_smul_le_of_mem_classS0 hf ⟨hρ_pos, hρ_lt⟩ ζ
  rw [hρζ] at hstep
  have h1_r : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1_ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have h1_ζ : 1 - r ≤ 1 - ‖ζ.1‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg ζ.1) hζ_norm_le 2
    linarith
  have hmono : 1 / ((1 - ρ) ^ 2 * (1 - ‖ζ.1‖ ^ 2)) ≤ 1 / ((1 - ρ) ^ 2 * (1 - r)) :=
    one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos h1_ρ) h1_r)
      (mul_le_mul_of_nonneg_left h1_ζ (sq_nonneg _))
  have hid : 1 / ((1 - ρ) ^ 2 * (1 - r)) = (1 + ρ) ^ 2 / (1 - r) ^ 3 := by
    have hfac : 1 - r = (1 - ρ) * (1 + ρ) := by rw [← hρ_sq]; ring
    have h1_add_ρ : 0 < 1 + ρ := by positivity
    rw [hfac]
    field_simp [h1_ρ.ne', h1_add_ρ.ne']
  exact hstep.trans (hmono.trans_eq hid)

end Papers.arxiv_2202_00483
