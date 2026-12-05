module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ameer Jaber, "On $\phi$-$\delta$-S-primary
   ideals of commutative rings", arXiv:2207.02065, https://arxiv.org/abs/2207.02065. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2207_02065.Properties

import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-!
# $(\phi,\delta)$-$(\psi,\gamma)$-Ring Homomorphisms and Twin Zeros

This module formalizes Section 3 of Ameer Jaber, *On $\phi$-$\delta$-$S$-primary ideals of
Commutative rings* (`arXiv:2207.02065`).

## Main declarations

* `IsPhiDeltaHom`: $(\delta,\phi)$-$(\gamma,\psi)$-homomorphism structure requiring
  $\delta(f^{-1}(J)) = f^{-1}(\gamma(J))$ and $\phi(f^{-1}(J)) = f^{-1}(\psi(J))$ for all
  ideals $J$ of $Y$ (Section 3 definition).
* `IsPhiDeltaHom.map_expansion_and_reduction`: image commutation $\gamma(f(I)) = f(\delta(I))$
  and $\psi(f(I)) = f(\phi(I))$ for surjective $f$ and ideals $I \supseteq \ker(f)$ (Remark 3.1).
* `IsPhiDeltaHom.comap_isPhiDeltaSPrimary`, `IsPhiDeltaHom.map_isPhiDeltaSPrimary`: contraction
  and pushforward of $\phi$-$\delta$-$S$-primary ideals along
  $(\delta,\phi)$-$(\gamma,\psi)$-epimorphisms (Theorem 3.2).
* `IsPhiDeltaHom.idealCorrespondence`: bijection between $\phi$-$\delta$-$S$-primary ideals of
  $X$ containing $\ker(f)$ and $\psi$-$\gamma$-$f(S)$-primary ideals of $Y$ (Theorem 3.3).
* `quotientExpansion`, `quotientReduction`, `quotient_mk_isPhiDeltaHom`,
  `isPhiDeltaSPrimary_iff_quotient`, `isPhiDeltaSPrimary_iff_weakly_quotient_reduction`:
  induced expansion and reduction functions on $R/J$ and reduction to weakly
  $\gamma$-$\bar{S}$-primary ideals in $R/\phi(I)$ (Theorem 3.4).
* `IsTwinZero`, `IsTwinZero.radical_eq`, `IsPhiDeltaHom.isTwinZero_map_iff`,
  `isTwinZero_quotient_iff`, `IsTwinZero.span_singleton_mul_le`: $\phi$-$\delta$-$S$-twin zeros,
  radical equality $\sqrt{I} = \sqrt{\phi(I)}$, invariance under epimorphisms and quotients, and
  annihilation $aI \le \phi(I)$, $bI \le \phi(I)$ (Definition 3.5, Theorem 3.6, Lemma 3.7,
  Corollary 3.8, and Theorem 3.9).
* `IsTwinZeroFreeOn`, `IsTwinZeroFree`, `isTwinZeroFree_iff`: $\phi$-$\delta$-$S$-twin-zero-free
  ideals and their ideal-product characterization (Definition 3.10 and Theorem 3.11).
* `isPhiDeltaHom_isTwinZero_witness`: joint non-vacuity witness for `IsPhiDeltaHom`,
  `IsTwinZero`, and `IsTwinZeroFree` on a non-injective epimorphism and nonzero ideals.

## Source correspondence

* `main.tex` (lines 251–321):
  $(\delta,\phi)$-$(\gamma,\psi)$-homomorphism, Remark 3.1, Theorem 3.2 (`\label{3amr-1}`),
  Theorem 3.3, Theorem 3.4 (`\label{3amr-2}`), Definition 3.5, Theorem 3.6,
  Lemma 3.7 (`\label{3amr-3}`), Corollary 3.8, Theorem 3.9, Definition 3.10, and
  Theorem 3.11 (`\label{3amr-4}`).
-/

namespace Papers.arxiv_2207_02065

@[expose] public section

/-! ### $(\delta,\phi)$-$(\gamma,\psi)$-Homomorphisms (Remark 3.1, Theorems 3.2–3.4) -/

section Homomorphisms

variable {X Y : Type*} [CommRing X] [CommRing Y]

/-- A ring homomorphism `f : X →+* Y` is a `(δ, φ)-(γ, ψ)`-homomorphism if `δ(f⁻¹(J)) = f⁻¹(γ(J))`
and `φ(f⁻¹(J)) = f⁻¹(ψ(J))` for every ideal `J` of `Y`. -/
structure IsPhiDeltaHom (φ : IdealReduction X) (δ : IdealExpansion X)
    (ψ : IdealReduction Y) (γ : IdealExpansion Y) (f : X →+* Y) : Prop where
  comap_expansion : ∀ J : Ideal Y, δ (J.comap f) = (γ J).comap f
  comap_reduction : ∀ J : Ideal Y, φ (J.comap f) = (ψ J).comap f

/-- Remark 3.1(2): If `f : X →+* Y` is a surjective `(δ, φ)-(γ, ψ)`-homomorphism and `I` is an
ideal of `X` containing `RingHom.ker f`, then `γ(I.map f) = (δ I).map f` and
`ψ(I.map f) = (φ I).map f`. -/
theorem IsPhiDeltaHom.map_expansion_and_reduction {φ : IdealReduction X} {δ : IdealExpansion X}
    {ψ : IdealReduction Y} {γ : IdealExpansion Y} {f : X →+* Y}
    (hf : IsPhiDeltaHom φ δ ψ γ f) (hsurj : Function.Surjective f)
    {I : Ideal X} (hker : RingHom.ker f ≤ I) :
    γ (I.map f) = (δ I).map f ∧ ψ (I.map f) = (φ I).map f := by
  have hcomap : (I.map f).comap f = I := by
    rw [Ideal.comap_map_of_surjective f hsurj I]
    exact sup_of_le_left hker
  refine ⟨?_, ?_⟩
  · have h1 : δ I = (γ (I.map f)).comap f := by
      calc δ I = δ ((I.map f).comap f) := by rw [hcomap]
        _ = (γ (I.map f)).comap f := hf.comap_expansion (I.map f)
    calc γ (I.map f) = ((γ (I.map f)).comap f).map f :=
          (Ideal.map_comap_of_surjective f hsurj (γ (I.map f))).symm
      _ = (δ I).map f := by rw [← h1]
  · have h2 : φ I = (ψ (I.map f)).comap f := by
      calc φ I = φ ((I.map f).comap f) := by rw [hcomap]
        _ = (ψ (I.map f)).comap f := hf.comap_reduction (I.map f)
    calc ψ (I.map f) = ((ψ (I.map f)).comap f).map f :=
          (Ideal.map_comap_of_surjective f hsurj (ψ (I.map f))).symm
      _ = (φ I).map f := by rw [← h2]

/-- Theorem 3.2(1): Let `f : X →+* Y` be a `(δ, φ)-(γ, ψ)`-homomorphism and `s ∈ S`. If `J` is a
`ψ`-`γ`-`f(S)`-primary ideal of `Y` associated to `f(s)`, then `f⁻¹(J)` is a
`φ`-`δ`-`S`-primary ideal of `X` associated to `s`. -/
theorem IsPhiDeltaHom.comap_isPhiDeltaSPrimary {φ : IdealReduction X} {δ : IdealExpansion X}
    {ψ : IdealReduction Y} {γ : IdealExpansion Y} {f : X →+* Y}
    (hf : IsPhiDeltaHom φ δ ψ γ f) {S : Submonoid X} {s : X} (hs : s ∈ S) {J : Ideal Y}
    (hJ : IsPhiDeltaSPrimary ψ γ (S.map f) (f s) J) :
    IsPhiDeltaSPrimary φ δ S s (J.comap f) := by
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro htop
    have : (1 : X) ∈ J.comap f := htop ▸ Submodule.mem_top
    rw [Ideal.mem_comap, map_one] at this
    exact hJ.2.1 (Ideal.eq_top_of_isUnit_mem J this isUnit_one)
  · rw [Set.disjoint_left]
    intro x hxJ hxS
    rw [SetLike.mem_coe, Ideal.mem_comap] at hxJ
    exact Set.disjoint_left.mp hJ.2.2.1 hxJ ⟨x, hxS, rfl⟩
  · intro a b hab hnot
    rw [Ideal.mem_comap, map_mul] at hab
    rw [hf.comap_reduction J, Ideal.mem_comap, map_mul] at hnot
    rcases hJ.2.2.2 hab hnot with ha | hb
    · left
      rw [Ideal.mem_comap, map_mul]
      exact ha
    · right
      rw [hf.comap_expansion J, Ideal.mem_comap, map_mul]
      exact hb

/-- Theorem 3.2(2): Let `f : X →+* Y` be a surjective `(δ, φ)-(γ, ψ)`-homomorphism and `I` a
`φ`-`δ`-`S`-primary ideal of `X` associated to `s ∈ S` containing `RingHom.ker f`. Then `f(I)` is
a `ψ`-`γ`-`f(S)`-primary ideal of `Y` associated to `f(s) ∈ f(S)`. -/
theorem IsPhiDeltaHom.map_isPhiDeltaSPrimary {φ : IdealReduction X} {δ : IdealExpansion X}
    {ψ : IdealReduction Y} {γ : IdealExpansion Y} {f : X →+* Y}
    (hf : IsPhiDeltaHom φ δ ψ γ f) (hsurj : Function.Surjective f)
    {S : Submonoid X} {s : X} {I : Ideal X} (hker : RingHom.ker f ≤ I)
    (hI : IsPhiDeltaSPrimary φ δ S s I) :
    IsPhiDeltaSPrimary ψ γ (S.map f) (f s) (I.map f) := by
  have hcomap : (I.map f).comap f = I := by
    rw [Ideal.comap_map_of_surjective f hsurj I]
    exact sup_of_le_left hker
  obtain ⟨hγ_map, hψ_map⟩ := hf.map_expansion_and_reduction hsurj hker
  refine ⟨⟨s, hI.1, rfl⟩, ?_, ?_, ?_⟩
  · intro htop
    apply hI.2.1
    rw [← hcomap, htop]
    rfl
  · rw [Set.disjoint_left]
    rintro y hyI ⟨t, htS, rfl⟩
    have htI : t ∈ I := hcomap ▸ hyI
    exact Set.disjoint_left.mp hI.2.2.1 htI htS
  · intro x y hxy hnot
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    have hab : a * b ∈ I := by
      rw [← hcomap, Ideal.mem_comap, map_mul]
      exact hxy
    have hab_not_φ : a * b ∉ φ I := fun hmem ↦ by
      apply hnot
      rw [hψ_map, ← map_mul]
      exact Ideal.mem_map_of_mem f hmem
    rcases hI.2.2.2 hab hab_not_φ with ha | hb
    · left
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f ha
    · right
      rw [hγ_map, ← map_mul]
      exact Ideal.mem_map_of_mem f hb

/-- Theorem 3.3 (Correspondence Theorem): Let `f : X →+* Y` be a surjective
`(δ, φ)-(γ, ψ)`-homomorphism and `s ∈ S`. Then `I ↦ I.map f` and `J ↦ J.comap f` form a
bijection between the `φ`-`δ`-`S`-primary ideals of `X` associated to `s` containing
`RingHom.ker f` and the `ψ`-`γ`-`f(S)`-primary ideals of `Y` associated to `f(s)`. -/
def IsPhiDeltaHom.idealCorrespondence {φ : IdealReduction X} {δ : IdealExpansion X}
    {ψ : IdealReduction Y} {γ : IdealExpansion Y} {f : X →+* Y}
    (hf : IsPhiDeltaHom φ δ ψ γ f) (hsurj : Function.Surjective f)
    {S : Submonoid X} {s : X} (hs : s ∈ S) :
    {I : Ideal X // RingHom.ker f ≤ I ∧ IsPhiDeltaSPrimary φ δ S s I} ≃
      {J : Ideal Y // IsPhiDeltaSPrimary ψ γ (S.map f) (f s) J} where
  toFun I := ⟨I.1.map f, hf.map_isPhiDeltaSPrimary hsurj I.2.1 I.2.2⟩
  invFun J := ⟨J.1.comap f,
    fun x hx ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
      exact J.1.zero_mem,
    hf.comap_isPhiDeltaSPrimary hs J.2⟩
  left_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Ideal.comap_map_of_surjective f hsurj I.1]
    exact sup_of_le_left I.2.1
  right_inv J := by
    apply Subtype.ext
    dsimp only
    exact Ideal.map_comap_of_surjective f hsurj J.1

end Homomorphisms

/-! ### Induced Quotient Operators and Reduction to Weakly Primary Ideals (Theorem 3.4) -/

section Quotients

variable {R : Type*} [CommRing R]

/-- The expansion function on `R ⧸ J` induced by `δ` via `K ↦ (δ (K.comap mk)).map mk`. -/
def quotientExpansion (δ : IdealExpansion R) (J : Ideal R) : IdealExpansion (R ⧸ J) where
  toFun K := (δ (K.comap (Ideal.Quotient.mk J))).map (Ideal.Quotient.mk J)
  le_apply K := by
    calc K = (K.comap (Ideal.Quotient.mk J)).map (Ideal.Quotient.mk J) :=
          (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective K).symm
      _ ≤ (δ (K.comap (Ideal.Quotient.mk J))).map (Ideal.Quotient.mk J) :=
          Ideal.map_mono (δ.le_apply _)
  monotone _ _ hKL := Ideal.map_mono (δ.monotone (Ideal.comap_mono hKL))

/-- The reduction function on `R ⧸ J` induced by `φ` via `K ↦ (φ (K.comap mk)).map mk`. -/
def quotientReduction (φ : IdealReduction R) (J : Ideal R) : IdealReduction (R ⧸ J) where
  toFun K := (φ (K.comap (Ideal.Quotient.mk J))).map (Ideal.Quotient.mk J)
  apply_le K := by
    calc (φ (K.comap (Ideal.Quotient.mk J))).map (Ideal.Quotient.mk J)
        ≤ (K.comap (Ideal.Quotient.mk J)).map (Ideal.Quotient.mk J) :=
          Ideal.map_mono (φ.apply_le _)
      _ = K := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective K
  monotone _ _ hKL := Ideal.map_mono (φ.monotone (Ideal.comap_mono hKL))

@[simp]
theorem quotientExpansion_apply (δ : IdealExpansion R) (J : Ideal R) (K : Ideal (R ⧸ J)) :
    quotientExpansion δ J K = (δ (K.comap (Ideal.Quotient.mk J))).map (Ideal.Quotient.mk J) :=
  rfl

@[simp]
theorem quotientReduction_apply (φ : IdealReduction R) (J : Ideal R) (K : Ideal (R ⧸ J)) :
    quotientReduction φ J K = (φ (K.comap (Ideal.Quotient.mk J))).map (Ideal.Quotient.mk J) :=
  rfl

/-- Theorem 3.4(1): If `φ(J) = J`, then the canonical quotient map `Ideal.Quotient.mk J` is a
`(δ, φ)-(quotientExpansion δ J, quotientReduction φ J)`-epimorphism. -/
theorem quotient_mk_isPhiDeltaHom {φ : IdealReduction R} {δ : IdealExpansion R}
    {J : Ideal R} (hJ : φ J = J) :
    IsPhiDeltaHom φ δ (quotientReduction φ J) (quotientExpansion δ J) (Ideal.Quotient.mk J) := by
  have hker : Ideal.comap (Ideal.Quotient.mk J) ⊥ = J := Ideal.mk_ker
  refine ⟨fun K ↦ ?_, fun K ↦ ?_⟩
  · rw [quotientExpansion_apply, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker]
    have hJ_le : J ≤ δ (K.comap (Ideal.Quotient.mk J)) := by
      calc J = (⊥ : Ideal (R ⧸ J)).comap (Ideal.Quotient.mk J) := hker.symm
        _ ≤ K.comap (Ideal.Quotient.mk J) := Ideal.comap_mono bot_le
        _ ≤ δ (K.comap (Ideal.Quotient.mk J)) := δ.le_apply _
    exact (sup_of_le_left hJ_le).symm
  · rw [quotientReduction_apply, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker]
    have hJ_le : J ≤ φ (K.comap (Ideal.Quotient.mk J)) := by
      calc J = φ J := hJ.symm
        _ = φ ((⊥ : Ideal (R ⧸ J)).comap (Ideal.Quotient.mk J)) := by rw [hker]
        _ ≤ φ (K.comap (Ideal.Quotient.mk J)) := φ.monotone (Ideal.comap_mono bot_le)
    exact (sup_of_le_left hJ_le).symm

/-- Theorem 3.4(2): Let `J` be an ideal of `R` with `φ(J) = J` and `J ≤ I`, and let `s ∈ S`.
Then `I` is `φ`-`δ`-`S`-primary associated to `s` if and only if `I / J` is
`(quotientReduction φ J)`-`(quotientExpansion δ J)`-`S̄`-primary associated to `s̄`. -/
theorem isPhiDeltaSPrimary_iff_quotient {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} (hs : s ∈ S) {J I : Ideal R} (hJ : φ J = J) (hJI : J ≤ I) :
    IsPhiDeltaSPrimary φ δ S s I ↔
      IsPhiDeltaSPrimary (quotientReduction φ J) (quotientExpansion δ J)
        (S.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J s) (I.map (Ideal.Quotient.mk J)) := by
  have hf := quotient_mk_isPhiDeltaHom (δ := δ) hJ
  have hker_eq : Ideal.comap (Ideal.Quotient.mk J) ⊥ = J := Ideal.mk_ker
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ I := by
    change Ideal.comap (Ideal.Quotient.mk J) ⊥ ≤ I
    rwa [hker_eq]
  refine ⟨hf.map_isPhiDeltaSPrimary Ideal.Quotient.mk_surjective hker, fun hmap ↦ ?_⟩
  have hcomap := hf.comap_isPhiDeltaSPrimary hs hmap
  have heq : (I.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = I := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective I, hker_eq]
    exact sup_of_le_left hJI
  rwa [heq] at hcomap

/-- Theorem 3.4(3): Let `I` be an ideal of `R` such that `φ(φ(I)) = φ(I)`, and `s ∈ S`. Then `I` is
`φ`-`δ`-`S`-primary associated to `s` if and only if `I / φ(I)` is weakly
`(quotientExpansion δ (φ I))`-`S̄`-primary associated to `s̄`. -/
theorem isPhiDeltaSPrimary_iff_weakly_quotient_reduction {φ : IdealReduction R}
    {δ : IdealExpansion R} {S : Submonoid R} {s : R} (hs : s ∈ S) {I : Ideal R}
    (hφ_idem : φ (φ I) = φ I) :
    IsPhiDeltaSPrimary φ δ S s I ↔
      IsPhiDeltaSPrimary botReduction (quotientExpansion δ (φ I))
        (S.map (Ideal.Quotient.mk (φ I))) (Ideal.Quotient.mk (φ I) s)
        (I.map (Ideal.Quotient.mk (φ I))) := by
  rw [isPhiDeltaSPrimary_iff_quotient hs hφ_idem (φ.apply_le I)]
  have hker_eq : Ideal.comap (Ideal.Quotient.mk (φ I)) ⊥ = φ I := Ideal.mk_ker
  have hbot : quotientReduction φ (φ I) (I.map (Ideal.Quotient.mk (φ I))) =
      botReduction (I.map (Ideal.Quotient.mk (φ I))) := by
    rw [quotientReduction_apply, botReduction_apply,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective I, hker_eq,
      sup_of_le_left (φ.apply_le I), Ideal.map_quotient_self]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, fun {a b} hab hnot ↦ ?_⟩
  · rw [← hbot] at hnot
    exact h4 hab hnot
  · rw [hbot] at hnot
    exact h4 hab hnot

end Quotients

/-! ### Twin Zeros and Twin-Zero-Free Ideals (Definition 3.5, Theorems 3.6–3.11) -/

section TwinZeros

variable {R : Type*} [CommRing R]

/-- Definition 3.5: A pair `(a, b) ∈ R × R` is a `φ`-`δ`-`S`-twin zero of `I` (associated to
`s ∈ S`) if `I` is `φ`-`δ`-`S`-primary associated to `s` and not `δ`-`S`-primary associated to `s`,
and `a * b ∈ φ I`, `s * a ∉ I`, and `s * b ∉ δ I`. -/
def IsTwinZero (φ : IdealReduction R) (δ : IdealExpansion R) (S : Submonoid R)
    (s : R) (I : Ideal R) (a b : R) : Prop :=
  IsPhiDeltaSPrimary φ δ S s I ∧ ¬ IsDeltaSPrimary δ S s I ∧
    a * b ∈ φ I ∧ s * a ∉ I ∧ s * b ∉ δ I

/-- Theorem 3.6: If `I` is a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S` possessing a
`φ`-`δ`-`S`-twin zero `(a, b)`, then `√I = √(φ(I))`. -/
theorem IsTwinZero.radical_eq {φ : IdealReduction R} {δ : IdealExpansion R} {S : Submonoid R}
    {s : R} {I : Ideal R} {a b : R} (htz : IsTwinZero φ δ S s I a b) :
    I.radical = (φ I).radical := by
  have hI2 : I ^ 2 ≤ φ I := htz.1.pow_two_le_of_not_isDeltaSPrimary htz.2.1
  refine le_antisymm ?_ (Ideal.radical_mono (φ.apply_le I))
  intro x ⟨n, hxn⟩
  refine ⟨2 * n, ?_⟩
  rw [pow_mul']
  apply hI2
  rw [sq, sq]
  exact Ideal.mul_mem_mul hxn hxn

/-- Lemma 3.7: Let `f : X →+* Y` be a surjective `(δ, φ)-(γ, ψ)`-homomorphism and `I` an ideal of
`X` containing `RingHom.ker f`, with `s ∈ S`. For `a, b ∈ X`, `(a, b)` is a `φ`-`δ`-`S`-twin zero
of `I` if and only if `(f(a), f(b))` is a `ψ`-`γ`-`f(S)`-twin zero of `f(I)`. -/
theorem IsPhiDeltaHom.isTwinZero_map_iff {X Y : Type*} [CommRing X] [CommRing Y]
    {φ : IdealReduction X} {δ : IdealExpansion X}
    {ψ : IdealReduction Y} {γ : IdealExpansion Y} {f : X →+* Y}
    (hf : IsPhiDeltaHom φ δ ψ γ f) (hsurj : Function.Surjective f)
    {S : Submonoid X} {s : X} (hs : s ∈ S) {I : Ideal X} (hker : RingHom.ker f ≤ I) (a b : X) :
    IsTwinZero φ δ S s I a b ↔ IsTwinZero ψ γ (S.map f) (f s) (I.map f) (f a) (f b) := by
  have hcomap : (I.map f).comap f = I := by
    rw [Ideal.comap_map_of_surjective f hsurj I]
    exact sup_of_le_left hker
  obtain ⟨hγ_map, hψ_map⟩ := hf.map_expansion_and_reduction hsurj hker
  have hδ_iff : IsDeltaSPrimary δ S s I ↔ IsDeltaSPrimary γ (S.map f) (f s) (I.map f) := by
    constructor
    · intro hδ
      refine ⟨⟨s, hδ.1, rfl⟩, ?_, ?_, fun {x y} hxy ↦ ?_⟩
      · intro htop
        apply hδ.2.1
        rw [← hcomap, htop]
        rfl
      · rw [Set.disjoint_left]
        rintro y hyI ⟨t, htS, rfl⟩
        exact Set.disjoint_left.mp hδ.2.2.1 (hcomap ▸ hyI) htS
      · obtain ⟨u, rfl⟩ := hsurj x
        obtain ⟨v, rfl⟩ := hsurj y
        have huv : u * v ∈ I := by
          rw [← hcomap, Ideal.mem_comap, map_mul]
          exact hxy
        rcases hδ.2.2.2 huv with hu | hv
        · left
          rw [← map_mul]
          exact Ideal.mem_map_of_mem f hu
        · right
          rw [hγ_map, ← map_mul]
          exact Ideal.mem_map_of_mem f hv
    · intro hγ
      refine ⟨hs, ?_, ?_, fun {u v} huv ↦ ?_⟩
      · intro htop
        have : (1 : X) ∈ I := htop ▸ Submodule.mem_top
        have h1 : (1 : Y) ∈ I.map f := map_one f ▸ Ideal.mem_map_of_mem f this
        exact hγ.2.1 (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      · rw [Set.disjoint_left]
        intro u huI huS
        exact Set.disjoint_left.mp hγ.2.2.1 (Ideal.mem_map_of_mem f huI) ⟨u, huS, rfl⟩
      · have hfuv : f u * f v ∈ I.map f := by
          rw [← map_mul]
          exact Ideal.mem_map_of_mem f huv
        rcases hγ.2.2.2 hfuv with hfu | hfv
        · left
          rw [← hcomap, Ideal.mem_comap, map_mul]
          exact hfu
        · right
          rw [← hcomap, hf.comap_expansion, Ideal.mem_comap, map_mul]
          exact hfv
  constructor
  · rintro ⟨hI, hnot_δ, hab, hsa, hsb⟩
    refine ⟨hf.map_isPhiDeltaSPrimary hsurj hker hI, fun hγ ↦ hnot_δ (hδ_iff.mpr hγ), ?_, ?_, ?_⟩
    · rw [hψ_map, ← map_mul]
      exact Ideal.mem_map_of_mem f hab
    · intro hmem
      apply hsa
      rw [← hcomap, Ideal.mem_comap, map_mul]
      exact hmem
    · intro hmem
      apply hsb
      have hcomap_δ : ((δ I).map f).comap f = δ I := by
        rw [← hγ_map, ← hf.comap_expansion, hcomap]
      rw [← hcomap_δ, Ideal.mem_comap, map_mul, ← hγ_map]
      exact hmem
  · rintro ⟨hIf, hnot_γ, hab, hsa, hsb⟩
    have hI' := hf.comap_isPhiDeltaSPrimary hs hIf
    rw [hcomap] at hI'
    refine ⟨hI', fun hδ ↦ hnot_γ (hδ_iff.mp hδ), ?_, ?_, ?_⟩
    · rw [← hcomap, hf.comap_reduction, Ideal.mem_comap, map_mul]
      exact hab
    · intro hmem
      apply hsa
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f hmem
    · intro hmem
      apply hsb
      rw [hγ_map, ← map_mul]
      exact Ideal.mem_map_of_mem f hmem

/-- Corollary 3.8(1): If `φ(J) = J` and `J ≤ I`, with `s ∈ S`, then `(a, b)` is a
`φ`-`δ`-`S`-twin zero of `I` if and only if `(a + J, b + J)` is a
`(quotientReduction φ J)`-`(quotientExpansion δ J)`-`S̄`-twin zero of `I / J`. -/
theorem isTwinZero_quotient_iff {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} (hs : s ∈ S) {J I : Ideal R} (hJ : φ J = J) (hJI : J ≤ I)
    (a b : R) :
    IsTwinZero φ δ S s I a b ↔
      IsTwinZero (quotientReduction φ J) (quotientExpansion δ J)
        (S.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J s) (I.map (Ideal.Quotient.mk J))
        (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b) := by
  have hf := quotient_mk_isPhiDeltaHom (δ := δ) hJ
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ I := by
    change Ideal.comap (Ideal.Quotient.mk J) ⊥ ≤ I
    have hker_eq : Ideal.comap (Ideal.Quotient.mk J) ⊥ = J := Ideal.mk_ker
    rwa [hker_eq]
  exact hf.isTwinZero_map_iff Ideal.Quotient.mk_surjective hs hker a b

/-- Corollary 3.8(2): If `φ(φ(I)) = φ(I)` and `s ∈ S`, then `(a, b)` is a `φ`-`δ`-`S`-twin zero
of `I` if and only if `(a + φ(I), b + φ(I))` is a weakly
`(quotientExpansion δ (φ I))`-`S̄`-twin zero of `I / φ(I)`. -/
theorem isTwinZero_quotient_reduction_iff {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} (hs : s ∈ S) {I : Ideal R} (hφ_idem : φ (φ I) = φ I) (a b : R) :
    IsTwinZero φ δ S s I a b ↔
      IsTwinZero botReduction (quotientExpansion δ (φ I))
        (S.map (Ideal.Quotient.mk (φ I))) (Ideal.Quotient.mk (φ I) s)
        (I.map (Ideal.Quotient.mk (φ I)))
        (Ideal.Quotient.mk (φ I) a) (Ideal.Quotient.mk (φ I) b) := by
  rw [isTwinZero_quotient_iff hs hφ_idem (φ.apply_le I) a b]
  have hker_eq : Ideal.comap (Ideal.Quotient.mk (φ I)) ⊥ = φ I := Ideal.mk_ker
  have hbot : quotientReduction φ (φ I) (I.map (Ideal.Quotient.mk (φ I))) =
      botReduction (I.map (Ideal.Quotient.mk (φ I))) := by
    rw [quotientReduction_apply, botReduction_apply,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective I, hker_eq,
      sup_of_le_left (φ.apply_le I), Ideal.map_quotient_self]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩
  · refine ⟨(isPhiDeltaSPrimary_iff_weakly_quotient_reduction hs hφ_idem).mp
      ((isPhiDeltaSPrimary_iff_quotient hs hφ_idem (φ.apply_le I)).mpr h1),
      fun hδ ↦ h2 ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun {x y} hxy ↦ hδ.2.2.2 hxy⟩, ?_, h4, h5⟩
    rwa [← hbot]
  · refine ⟨(isPhiDeltaSPrimary_iff_quotient hs hφ_idem (φ.apply_le I)).mp
      ((isPhiDeltaSPrimary_iff_weakly_quotient_reduction hs hφ_idem).mpr h1),
      fun hδ ↦ h2 ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun {x y} hxy ↦ hδ.2.2.2 hxy⟩, ?_, h4, h5⟩
    rwa [hbot]

/-- Theorem 3.9: If `I` is a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S` possessing a
`φ`-`δ`-`S`-twin zero `(a, b)`, then `Ideal.span {a} * I ≤ φ(I)`, `Ideal.span {b} * I ≤ φ(I)`,
and `√I = √(φ(I))`. -/
theorem IsTwinZero.span_singleton_mul_le {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I : Ideal R} {a b : R} (htz : IsTwinZero φ δ S s I a b) :
    Ideal.span {a} * I ≤ φ I ∧ Ideal.span {b} * I ≤ φ I ∧ I.radical = (φ I).radical := by
  rcases htz with ⟨hI, hnot_δ, hab, hsa, hsb⟩
  have h20 := ((isPhiDeltaSPrimary_iff_colon_subset_colon_s hI.1 hI.2.1 hI.2.2.1).out 1 2).mp hI
  have h21 :=
    ((isPhiDeltaSPrimary_iff_colon_subset_colon_delta_s hI.1 hI.2.1 hI.2.2.1).out 1 2).mp hI
  have hb_not_δs : b ∉ (δ I).colon {s} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hsb
  have ha_not_Is : a ∉ I.colon {s} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hsa
  have hIb_eq : I.colon {b} = (φ I).colon {b} :=
    (h20 b hb_not_δs).resolve_left fun hle ↦ ha_not_Is (hle (Submodule.mem_colon_singleton.mpr
      (φ.apply_le I hab)))
  have hIa_eq : I.colon {a} = (φ I).colon {a} :=
    (h21 a ha_not_Is).resolve_left fun hle ↦ hb_not_δs (hle (by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact φ.apply_le I hab))
  refine ⟨?_, ?_, IsTwinZero.radical_eq ⟨hI, hnot_δ, hab, hsa, hsb⟩⟩
  · rw [Ideal.mul_le]
    intro x hx y hyI
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    have hy_colon : y ∈ I.colon {a} := Ideal.le_colon hyI
    rw [hIa_eq, Submodule.mem_colon_singleton, smul_eq_mul] at hy_colon
    have : a * r * y = r * (y * a) := by ring
    rw [this]
    exact (φ I).mul_mem_left r hy_colon
  · rw [Ideal.mul_le]
    intro x hx y hyI
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    have hy_colon : y ∈ I.colon {b} := Ideal.le_colon hyI
    rw [hIb_eq, Submodule.mem_colon_singleton, smul_eq_mul] at hy_colon
    have : b * r * y = r * (y * b) := by ring
    rw [this]
    exact (φ I).mul_mem_left r hy_colon

/-- Definition 3.10(1): An ideal `I` is `φ`-`δ`-`S`-twin-zero-free with respect to `A, B` if no
`(a, b) ∈ A × B` is a `φ`-`δ`-`S`-twin zero of `I`. -/
def IsTwinZeroFreeOn (φ : IdealReduction R) (δ : IdealExpansion R) (S : Submonoid R)
    (s : R) (I A B : Ideal R) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ IsTwinZero φ δ S s I a b

/-- Definition 3.10(2): An ideal `I` is `φ`-`δ`-`S`-twin-zero-free (associated to `s ∈ S`) if for
all ideals `A, B` of `R` with `A * B ≤ I` and `¬ A * B ≤ φ(I)`, `I` is `φ`-`δ`-`S`-twin-zero-free
with respect to `A, B`. -/
def IsTwinZeroFree (φ : IdealReduction R) (δ : IdealExpansion R) (S : Submonoid R)
    (s : R) (I : Ideal R) : Prop :=
  ∀ A B : Ideal R, A * B ≤ I → ¬ A * B ≤ φ I → IsTwinZeroFreeOn φ δ S s I A B

/-- Theorem 3.11: Let `I` be a `φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S`. Then `I` is
`φ`-`δ`-`S`-twin-zero-free if and only if for all ideals `A, B` of `R` with `A * B ≤ I` and
`¬ A * B ≤ φ(I)`, either `Ideal.span {s} * A ≤ I` or `Ideal.span {s} * B ≤ δ(I)`. -/
theorem isTwinZeroFree_iff {φ : IdealReduction R} {δ : IdealExpansion R} {S : Submonoid R}
    {s : R} {I : Ideal R} (hI : IsPhiDeltaSPrimary φ δ S s I) :
    IsTwinZeroFree φ δ S s I ↔
      ∀ A B : Ideal R, A * B ≤ I → ¬ A * B ≤ φ I →
        Ideal.span {s} * A ≤ I ∨ Ideal.span {s} * B ≤ δ I := by
  constructor
  · intro hfree A B hAB hAB_not
    by_cases hsB : Ideal.span {s} * B ≤ δ I
    · exact Or.inr hsB
    · left
      rw [Ideal.mul_le] at hsB ⊢
      push Not at hsB
      obtain ⟨x, hx, b, hbB, hxb⟩ := hsB
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      have hsb : s * b ∉ δ I := fun hmem ↦ by
        apply hxb
        have : s * r * b = r * (s * b) := by ring
        rw [this]
        exact (δ I).mul_mem_left r hmem
      intro y hy a haA
      rw [Ideal.mem_span_singleton] at hy
      obtain ⟨r', rfl⟩ := hy
      have hsa : s * a ∈ I := by
        by_cases hab_φ : a * b ∈ φ I
        · by_contra hsa_not
          apply hfree A B hAB hAB_not a haA b hbB
          refine ⟨hI, fun hδ ↦ ?_, hab_φ, hsa_not, hsb⟩
          rcases hδ.2.2.2 (hAB (Ideal.mul_mem_mul haA hbB)) with h1 | h2
          · exact hsa_not h1
          · exact hsb h2
        · exact (hI.2.2.2 (hAB (Ideal.mul_mem_mul haA hbB)) hab_φ).resolve_right hsb
      have : s * r' * a = r' * (s * a) := by ring
      rw [this]
      exact I.mul_mem_left r' hsa
  · intro hprod A B hAB hAB_not a haA b hbB htz
    rcases htz with ⟨_, _, _, hsa, hsb⟩
    rcases hprod A B hAB hAB_not with hsA | hsB
    · apply hsa
      apply hsA
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton s)) haA
    · apply hsb
      apply hsB
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton s)) hbB

end TwinZeros

/-! ### Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for `IsPhiDeltaHom` (Theorems 3.2–3.3),
`IsTwinZero` (Theorems 3.6 and 3.9, Lemma 3.7), and `IsTwinZeroFree` (Theorem 3.11), realized by
the canonical surjection `ZMod 24 →+* ZMod 12`, `I = ⟨12⟩`, `J = ⟨4⟩`, `φ(K) = K ⊓ I`, `δ = √·`,
`ψ = ⊥`, `γ = √·`, `S = {1, 5}`, and `s = 5`. -/
theorem isPhiDeltaHom_isTwinZero_witness :
    ∃ (φ : IdealReduction (ZMod 24)) (δ : IdealExpansion (ZMod 24))
      (ψ : IdealReduction (ZMod 12)) (γ : IdealExpansion (ZMod 12))
      (f : ZMod 24 →+* ZMod 12) (S : Submonoid (ZMod 24))
      (I J : Ideal (ZMod 24)),
      IsPhiDeltaHom φ δ ψ γ f ∧
      Function.Surjective f ∧
      RingHom.ker f ≠ ⊥ ∧
      RingHom.ker f ≤ I ∧
      I ≠ ⊥ ∧
      IsTwinZero φ δ S 5 I 3 4 ∧
      RingHom.ker f ≤ J ∧
      J ≠ ⊥ ∧
      J ≠ ⊤ ∧
      IsPhiDeltaSPrimary φ δ S 5 J ∧
      IsTwinZeroFree φ δ S 5 J ∧
      ∃ A B : Ideal (ZMod 24), A * B ≤ J ∧ ¬ A * B ≤ φ J := by
  let f : ZMod 24 →+* ZMod 12 := ZMod.castHom (by decide : 12 ∣ 24) (ZMod 12)
  let I : Ideal (ZMod 24) := Ideal.span {(12 : ZMod 24)}
  let J : Ideal (ZMod 24) := Ideal.span {(4 : ZMod 24)}
  let φ : IdealReduction (ZMod 24) :=
    { toFun := fun K ↦ K ⊓ I
      apply_le := fun _ ↦ inf_le_left
      monotone := fun _ _ hKL ↦ inf_le_inf_right I hKL }
  let δ : IdealExpansion (ZMod 24) := radicalExpansion
  let ψ : IdealReduction (ZMod 12) := botReduction
  let γ : IdealExpansion (ZMod 12) := radicalExpansion
  let S : Submonoid (ZMod 24) := Submonoid.closure {(5 : ZMod 24)}
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(y.val : ZMod 24), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hker_eq : RingHom.ker f = I := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hxval : (x.val : ZMod 24) = x := ZMod.natCast_zmod_val x
    have hfx : f x = (x.val : ZMod 12) := by
      conv_lhs => rw [← hxval]
      exact map_natCast f x.val
    rw [hfx, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(k : ZMod 24), ?_⟩
      rw [← hxval, hk, Nat.cast_mul]
      norm_num
    · rintro ⟨q, rfl⟩
      have h12v : (12 : ZMod 24).val = 12 := by decide
      rw [ZMod.val_mul, h12v, Nat.dvd_iff_mod_eq_zero]
      omega
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have h12 : (12 : ZMod 24) ∈ (⊥ : Ideal (ZMod 24)) :=
      hbot ▸ Ideal.subset_span (Set.mem_singleton (12 : ZMod 24))
    rw [Submodule.mem_bot] at h12
    revert h12
    decide
  have hker_ne_bot : RingHom.ker f ≠ ⊥ := by
    rw [hker_eq]
    exact hI_ne_bot
  have hker_le_I : RingHom.ker f ≤ I := by
    rw [hker_eq]
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 24) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨q, hq⟩
    have hval := congr_arg ZMod.val hq
    have h1v : (1 : ZMod 24).val = 1 := by decide
    have h12v : (12 : ZMod 24).val = 12 := by decide
    rw [h1v, ZMod.val_mul, h12v] at hval
    omega
  have hhom : IsPhiDeltaHom φ δ ψ γ f := by
    refine ⟨fun K ↦ ?_, fun K ↦ ?_⟩
    · simp only [δ, γ, radicalExpansion_apply, Ideal.comap_radical]
    · dsimp only [φ, ψ, botReduction_apply]
      have hbot_ker : (⊥ : Ideal (ZMod 12)).comap f = I := hker_eq
      rw [hbot_ker]
      exact inf_of_le_right (hbot_ker ▸ Ideal.comap_mono bot_le)
  have h5S : (5 : ZMod 24) ∈ S := Submonoid.subset_closure (Set.mem_singleton 5)
  have hS_subset : ∀ x : ZMod 24, x ∈ S → x = 1 ∨ x = 5 := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      simp only [Set.mem_singleton_iff] at hy
      exact Or.inr hy
    | one => exact Or.inl rfl
    | mul a b _ _ ha hb =>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have hI_disj : Disjoint (I : Set (ZMod 24)) (S : Set (ZMod 24)) := by
    rw [Set.disjoint_left]
    intro x hxI hxS
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hxI
    rcases hxI with ⟨q, rfl⟩
    have hval : (12 * q).val % 2 = 0 := by
      have h12v : (12 : ZMod 24).val = 12 := by decide
      rw [ZMod.val_mul, h12v]
      omega
    rcases hS_subset (12 * q) hxS with h | h <;> rw [h] at hval <;> revert hval <;> decide
  have hI_prim : IsPhiDeltaSPrimary φ δ S 5 I := by
    refine ⟨h5S, hI_ne_top, hI_disj, fun {a b} hab hnot ↦ ?_⟩
    exfalso
    exact hnot ⟨hab, hab⟩
  have h34_I : (3 : ZMod 24) * 4 ∈ I := by
    rw [Ideal.mem_span_singleton]
    exact ⟨1, by decide⟩
  have h34_φ : (3 : ZMod 24) * 4 ∈ φ I := ⟨h34_I, h34_I⟩
  have h53_not : (5 : ZMod 24) * 3 ∉ I := by
    rw [Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hval := congr_arg ZMod.val hq
    have h53v : ((5 : ZMod 24) * 3).val = 15 := by decide
    have h12v : (12 : ZMod 24).val = 12 := by decide
    rw [h53v, ZMod.val_mul, h12v] at hval
    omega
  have h54_not : (5 : ZMod 24) * 4 ∉ δ I := by
    dsimp only [δ, radicalExpansion_apply]
    rw [Ideal.mem_radical_iff]
    rintro ⟨n, hn⟩
    rw [Ideal.mem_span_singleton] at hn
    rcases hn with ⟨q, hq⟩
    have hval := congr_arg ZMod.val hq
    have h12v : (12 : ZMod 24).val = 12 := by decide
    rw [ZMod.val_mul, h12v] at hval
    have hmod : (((5 : ZMod 24) * 4) ^ n).val % 3 = 0 := by omega
    have hpow : ∀ k : ℕ, ((5 : ZMod 24) * 4) ^ (k + 1) = 20 ∨
        ((5 : ZMod 24) * 4) ^ (k + 1) = 16 ∨ ((5 : ZMod 24) * 4) ^ (k + 1) = 8 := by
      intro k
      induction k with
      | zero => exact Or.inl (by decide)
      | succ k ih =>
        rw [pow_succ]
        rcases ih with h | h | h <;> rw [h] <;> decide
    cases n with
    | zero =>
      rw [pow_zero] at hmod
      revert hmod
      decide
    | succ k =>
      rcases hpow k with h | h | h <;> rw [h] at hmod <;> revert hmod <;> decide
  have hnot_δ_I : ¬ IsDeltaSPrimary δ S 5 I := by
    rintro ⟨_, _, _, hprim⟩
    rcases hprim h34_I with h1 | h2
    · exact h53_not h1
    · exact h54_not h2
  have htz : IsTwinZero φ δ S 5 I 3 4 := ⟨hI_prim, hnot_δ_I, h34_φ, h53_not, h54_not⟩
  have hker_le_J : RingHom.ker f ≤ J := by
    rw [hker_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨3, by decide⟩
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    have h4 : (4 : ZMod 24) ∈ (⊥ : Ideal (ZMod 24)) :=
      hbot ▸ Ideal.subset_span (Set.mem_singleton (4 : ZMod 24))
    rw [Submodule.mem_bot] at h4
    revert h4
    decide
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 24) ∈ J := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨q, hq⟩
    have hval := congr_arg ZMod.val hq
    have h1v : (1 : ZMod 24).val = 1 := by decide
    have h4v : (4 : ZMod 24).val = 4 := by decide
    rw [h1v, ZMod.val_mul, h4v] at hval
    omega
  have hJ_disj : Disjoint (J : Set (ZMod 24)) (S : Set (ZMod 24)) := by
    rw [Set.disjoint_left]
    intro x hxJ hxS
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hxJ
    rcases hxJ with ⟨q, rfl⟩
    have hval : (4 * q).val % 2 = 0 := by
      have h4v : (4 : ZMod 24).val = 4 := by decide
      rw [ZMod.val_mul, h4v]
      omega
    rcases hS_subset (4 * q) hxS with h | h <;> rw [h] at hval <;> revert hval <;> decide
  have hJ_delta : IsDeltaSPrimary δ S 5 J := by
    refine ⟨h5S, hJ_ne_top, hJ_disj, fun {a b} hab ↦ ?_⟩
    rw [Ideal.mem_span_singleton] at hab
    rcases hab with ⟨q, hq⟩
    have hval := congr_arg ZMod.val hq
    have h4v : (4 : ZMod 24).val = 4 := by decide
    rw [ZMod.val_mul, ZMod.val_mul, h4v] at hval
    have hab4 : (a.val * b.val) % 4 = 0 := by omega
    by_cases ha4 : a.val % 4 = 0
    · left
      apply J.mul_mem_left 5
      rw [Ideal.mem_span_singleton]
      refine ⟨((a.val / 4 : ℕ) : ZMod 24), ?_⟩
      apply ZMod.val_injective
      have halt : a.val < 24 := ZMod.val_lt a
      rw [ZMod.val_mul, h4v, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · right
      dsimp only [δ, radicalExpansion_apply]
      rw [Ideal.mem_radical_iff]
      refine ⟨2, ?_⟩
      rw [Ideal.mem_span_singleton]
      have hb2 : b.val % 2 = 0 := by
        by_contra hb_odd
        have ha_cases : a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 := by omega
        have hb_cases : b.val % 4 = 1 ∨ b.val % 4 = 3 := by omega
        rw [Nat.mul_mod] at hab4
        rcases ha_cases with ha1 | ha2 | ha3 <;> rcases hb_cases with hb1 | hb3
        · rw [ha1, hb1] at hab4; revert hab4; decide
        · rw [ha1, hb3] at hab4; revert hab4; decide
        · rw [ha2, hb1] at hab4; revert hab4; decide
        · rw [ha2, hb3] at hab4; revert hab4; decide
        · rw [ha3, hb1] at hab4; revert hab4; decide
        · rw [ha3, hb3] at hab4; revert hab4; decide
      have hb_eq : b = 2 * ((b.val / 2 : ℕ) : ZMod 24) := by
        apply ZMod.val_injective
        have h2v : (2 : ZMod 24).val = 2 := by decide
        have hblt : b.val < 24 := ZMod.val_lt b
        rw [ZMod.val_mul, h2v, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨25 * ((b.val / 2 : ℕ) : ZMod 24) ^ 2, ?_⟩
      conv_lhs => rw [hb_eq]
      ring
  have hJ_prim : IsPhiDeltaSPrimary φ δ S 5 J :=
    ⟨hJ_delta.1, hJ_delta.2.1, hJ_delta.2.2.1, fun hab _ ↦ hJ_delta.2.2.2 hab⟩
  have hJ_free : IsTwinZeroFree φ δ S 5 J :=
    fun _ _ _ _ _ _ _ _ htzJ ↦ htzJ.2.1 hJ_delta
  have hJ_nonvac : ∃ A B : Ideal (ZMod 24), A * B ≤ J ∧ ¬ A * B ≤ φ J := by
    refine ⟨Ideal.span {(2 : ZMod 24)}, Ideal.span {(2 : ZMod 24)}, ?_, ?_⟩
    · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
        Ideal.mem_span_singleton]
      exact ⟨1, by decide⟩
    · intro hle
      have h4_mem : (4 : ZMod 24) ∈ Ideal.span {(2 : ZMod 24)} * Ideal.span {(2 : ZMod 24)} := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
        exact ⟨1, by decide⟩
      have h4_I : (4 : ZMod 24) ∈ I := (hle h4_mem).2
      rw [Ideal.mem_span_singleton] at h4_I
      rcases h4_I with ⟨q, hq⟩
      have hval := congr_arg ZMod.val hq
      have h4v : (4 : ZMod 24).val = 4 := by decide
      have h12v : (12 : ZMod 24).val = 12 := by decide
      rw [h4v, ZMod.val_mul, h12v] at hval
      omega
  exact ⟨φ, δ, ψ, γ, f, S, I, J, hhom, hsurj, hker_ne_bot, hker_le_I, hI_ne_bot, htz,
    hker_le_J, hJ_ne_bot, hJ_ne_top, hJ_prim, hJ_free, hJ_nonvac⟩

end NonVacuityWitness

end

end Papers.arxiv_2207_02065
