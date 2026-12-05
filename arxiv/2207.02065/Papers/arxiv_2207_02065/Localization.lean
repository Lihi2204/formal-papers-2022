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
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Saturation
public import Papers.arxiv_2207_02065.Properties

import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collapse Criteria, Submonoid Saturation, and Localization Behavior

This module formalizes Propositions 2.27–2.32, Theorem 2.33, and Example 2.34 from Section 2 of
Ameer Jaber, *On $\phi$-$\delta$-$S$-primary ideals of Commutative rings* (`arXiv:2207.02065`).

## Main declarations

* `forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff`: characterization of when every
  $\phi$-$\delta$-$S$-primary ideal of $R$ is $\delta$-primary, assuming $\phi(\phi(P)) = \phi(P)$
  (Proposition 2.27).
* `forall_isWeaklySPrime_imp_isPrime_iff`, `forall_isWeaklySPrimary_imp_isPrimary_iff`:
  specializations to weakly $S$-prime and weakly $S$-primary ideals (Corollaries 2.28 and 2.29).
* `IsPhiDeltaSPrimary.of_le_submonoid`, `IsPhiDeltaSPrimary.of_exists_mul_mem`,
  `isPhiDeltaSPrimaryAny_iff_saturation`: behavior under multiplicative-subset extensions
  $S_1 \le S_2$ and invariance under saturation $S^*$ (Remark 2.30, Proposition 2.31, and
  Proposition 2.32).
* `localization_isPhiDeltaSPrimary_tfae`, `localization_isPhiDeltaSPrimary_tfae_witness`: four-way
  equivalence relating $\phi$-$\delta$-$S$-primary ideals $I$, colon ideals $(I : s)$, and
  localized ideals $S^{-1}I$ in `Localization S` (Theorem 2.33) and an unconditional witness on
  $\mathbb{Z}$.
* `example_2_34`: counterexample in $\mathbb{Z}/24\mathbb{Z}$ showing that when
  $(\phi(P) : s) \neq \phi(P)$, $P$ can be $\phi$-$\delta$-$S$-primary associated to $s$ without
  $(P : s)$ being $\phi$-$\delta$-primary (Example 2.34).

## Source correspondence

* `main.tex` (lines 191–250): Proposition 2.27 (`\label{2amr-7}`),
  Corollary 2.28, Corollary 2.29, Remark 2.30, Proposition 2.31 (`\label{2amr-8}`),
  Proposition 2.32, Theorem 2.33, and Example 2.34.

## Formalization notes

* In Proposition 2.27(2), $\phi(I)$ is restricted to ideals $I$ with $\phi(I) \ne R$ and
  $\phi(I) \cap S = \emptyset$ (at $I = R$ with $\phi = \mathrm{id}$, $\phi(R) = R$ is not proper).
* In Corollary 2.29(2), `{0}` being $\delta_1$-primary means `(⊥ : Ideal R).IsPrimary` rather than
  `IsDomain R` (see `Papers/arxiv_2207_02065/Errata.lean`).
* In Theorem 2.33, the commutation assumptions $\phi(I : s) = (\phi(I) : s)$ and
  $\delta(I : s) = (\delta(I) : s)$ are stated at $s$ rather than all $a \in R$ (since
  $\phi(I : 0) = (\phi(I) : 0)$ forces $\phi(R) = R$ and hence $\phi(I) = I$).
-/

namespace Papers.arxiv_2207_02065

@[expose] public section

/-! ### Collapse to $\delta$-Primary Ideals (Proposition 2.27, Corollaries 2.28–2.29) -/

section CollapseCriteria

variable {R : Type*} [CommRing R]

/-- Proposition 2.27 (with properness/disjointness guard on `φ(I)`): Let `φ` be a reduction
function on `R` such that `φ(φ(P)) = φ(P)` for every ideal `P` of `R`. Then every
`φ`-`δ`-`S`-primary ideal of `R` is `δ`-primary if and only if:
(i) for every ideal `I` of `R` with `φ(I) ≠ ⊤` and `Disjoint (φ(I)) S`, `φ(I)` is `δ`-primary; and
(ii) every `δ`-`S`-primary ideal of `R` is `δ`-primary. -/
theorem forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff {φ : IdealReduction R}
    {δ : IdealExpansion R} {S : Submonoid R} (hφ_idem : ∀ P : Ideal R, φ (φ P) = φ P) :
    (∀ I : Ideal R, IsPhiDeltaSPrimaryAny φ δ S I → IsDeltaPrimary δ I) ↔
      (∀ I : Ideal R, φ I ≠ ⊤ → Disjoint (φ I : Set R) (S : Set R) → IsDeltaPrimary δ (φ I)) ∧
      (∀ I : Ideal R, IsDeltaSPrimaryAny δ S I → IsDeltaPrimary δ I) := by
  constructor
  · intro h1
    refine ⟨fun I hφ_top hφ_disj ↦
      h1 (φ I) ⟨1, S.one_mem, hφ_top, hφ_disj, fun {a b} hab hnot ↦ ?_⟩,
      fun I ⟨s, hsI⟩ ↦ h1 I ⟨s, hsI.isPhiDeltaSPrimary φ⟩⟩
    rw [hφ_idem I] at hnot
    exact False.elim (hnot hab)
  · rintro ⟨hφ_prim, hδ_prim⟩ I ⟨s, hsI⟩
    have hδI : IsDeltaSPrimary δ S s I := by
      refine ⟨hsI.1, hsI.2.1, hsI.2.2.1, fun {a b} hab ↦ ?_⟩
      by_cases hab_φ : a * b ∈ φ I
      · have hφ_top : φ I ≠ ⊤ := fun htop ↦
          hsI.2.1 (top_le_iff.mp (htop ▸ φ.apply_le I))
        have hφ_dp : IsDeltaPrimary δ (φ I) :=
          hφ_prim I hφ_top (hsI.2.2.1.mono_left (φ.apply_le I))
        rcases hφ_dp.2.2.2 hab_φ with ha | hb
        · rw [one_mul] at ha
          exact Or.inl (Ideal.mul_mem_left I s (φ.apply_le I ha))
        · rw [one_mul] at hb
          exact Or.inr (Ideal.mul_mem_left (δ I) s (δ.monotone (φ.apply_le I) hb))
      · exact hsI.2.2.2 hab hab_φ
    exact hδ_prim I ⟨s, hδI⟩

/-- Corollary 2.28: Suppose `Disjoint (⊥ : Ideal R) S`. Then every weakly `S`-prime ideal of `R`
is prime if and only if `R` is an integral domain and every `S`-prime ideal of `R` is prime. -/
theorem forall_isWeaklySPrime_imp_isPrime_iff {S : Submonoid R}
    (h0 : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R)) :
    (∀ I : Ideal R, IsPhiDeltaSPrimaryAny botReduction idExpansion S I → I.IsPrime) ↔
      IsDomain R ∧ (∀ I : Ideal R, IsDeltaSPrimaryAny idExpansion S I → I.IsPrime) := by
  have hbot_iff : ∀ I : Ideal R, IsDeltaPrimary idExpansion I ↔ I.IsPrime := by
    intro I
    refine ⟨fun ⟨_, htop, _, hprim⟩ ↦ ⟨htop, fun {a b} hab ↦ ?_⟩,
      fun hp ↦ ⟨Submonoid.one_mem ⊥, hp.ne_top, ?_, fun {a b} hab ↦ ?_⟩⟩
    · simpa using hprim hab
    · rw [Set.disjoint_left]
      intro x hxI hx1
      rw [SetLike.mem_coe, Submonoid.mem_bot] at hx1
      subst hx1
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem I hxI isUnit_one)
    · simpa using hp.mem_or_mem hab
  have hiff := forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff
    (φ := botReduction (R := R)) (δ := idExpansion) (S := S) (fun _ ↦ rfl)
  simp only [hbot_iff] at hiff
  rw [hiff]
  constructor
  · rintro ⟨hbot, hS⟩
    have hbot_prime : (⊥ : Ideal R).IsPrime := hbot ⊥ (by
      intro htop
      rw [botReduction_apply] at htop
      have : (1 : R) ∈ (⊥ : Ideal R) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at this
      exact Set.disjoint_left.mp h0 (by simp) (this ▸ S.one_mem)) (by simpa using h0)
    have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ hbot_prime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by rw [← h01]; exact Submodule.zero_mem _))⟩⟩
    have hnz : NoZeroDivisors R := {
      eq_zero_or_eq_zero_of_mul_eq_zero := fun {a b} hab ↦ by
        have hmem : a * b ∈ (⊥ : Ideal R) := (Submodule.mem_bot R).mpr hab
        rcases hbot_prime.mem_or_mem hmem with ha | hb
        · exact Or.inl ((Submodule.mem_bot R).mp ha)
        · exact Or.inr ((Submodule.mem_bot R).mp hb)
    }
    exact ⟨@NoZeroDivisors.to_isDomain R _ hnt hnz, hS⟩
  · rintro ⟨hdom, hS⟩
    have hbot_prime : (⊥ : Ideal R).IsPrime := by
      refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
      · have : (1 : R) ∈ (⊥ : Ideal R) := htop ▸ Submodule.mem_top
        rw [Submodule.mem_bot] at this
        exact zero_ne_one this.symm
      · simp only [Submodule.mem_bot, mul_eq_zero] at hab ⊢
        exact hab
    exact ⟨fun _ _ _ ↦ hbot_prime, hS⟩

/-- Corollary 2.29 (repaired): Suppose `Disjoint (⊥ : Ideal R) S`. Then every weakly `S`-primary
ideal of `R` is primary if and only if `(⊥ : Ideal R)` is primary and every `S`-primary ideal of
`R` is primary. (In particular, `IsDomain R` is sufficient for the reverse implication.) -/
theorem forall_isWeaklySPrimary_imp_isPrimary_iff {S : Submonoid R}
    (h0 : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R)) :
    (∀ I : Ideal R, IsPhiDeltaSPrimaryAny botReduction radicalExpansion S I → I.IsPrimary) ↔
      (⊥ : Ideal R).IsPrimary ∧
        (∀ I : Ideal R, IsDeltaSPrimaryAny radicalExpansion S I → I.IsPrimary) := by
  have hrad_iff : ∀ I : Ideal R, IsDeltaPrimary radicalExpansion I ↔ I.IsPrimary := by
    intro I
    rw [Ideal.isPrimary_iff]
    refine ⟨fun ⟨_, htop, _, hprim⟩ ↦ ⟨htop, fun {a b} hab ↦ ?_⟩,
      fun ⟨htop, hp⟩ ↦ ⟨Submonoid.one_mem ⊥, htop, ?_, fun {a b} hab ↦ ?_⟩⟩
    · simpa using hprim hab
    · rw [Set.disjoint_left]
      intro x hxI hx1
      rw [SetLike.mem_coe, Submonoid.mem_bot] at hx1
      subst hx1
      exact htop (Ideal.eq_top_of_isUnit_mem I hxI isUnit_one)
    · simpa using hp hab
  have hiff := forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff
    (φ := botReduction (R := R)) (δ := radicalExpansion) (S := S) (fun _ ↦ rfl)
  simp only [hrad_iff] at hiff
  rw [hiff]
  constructor
  · rintro ⟨hbot, hS⟩
    refine ⟨hbot ⊥ (fun htop ↦ ?_) (by simpa using h0), hS⟩
    rw [botReduction_apply] at htop
    have : (1 : R) ∈ (⊥ : Ideal R) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at this
    exact Set.disjoint_left.mp h0 (by simp) (this ▸ S.one_mem)
  · rintro ⟨hbot, hS⟩
    exact ⟨fun _ _ _ ↦ hbot, hS⟩

end CollapseCriteria

/-! ### Multiplicative Subset Extensions and Saturation (Remark 2.30, Propositions 2.31–2.32) -/

section Saturation

variable {R : Type*} [CommRing R]

/-- Remark 2.30: If `S₁ ≤ S₂` are multiplicative subsets of `R` and `I` is disjoint from `S₂`,
then any `φ`-`δ`-`S₁`-primary ideal of `R` associated to `s ∈ S₁` is `φ`-`δ`-`S₂`-primary
associated to `s ∈ S₂`. -/
lemma IsPhiDeltaSPrimary.of_le_submonoid {φ : IdealReduction R} {δ : IdealExpansion R}
    {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂) {s : R} {I : Ideal R}
    (hI : IsPhiDeltaSPrimary φ δ S₁ s I) (hdisj₂ : Disjoint (I : Set R) (S₂ : Set R)) :
    IsPhiDeltaSPrimary φ δ S₂ s I :=
  ⟨hS hI.1, hI.2.1, hdisj₂, hI.2.2.2⟩

/-- Proposition 2.31: Let `S₁ ≤ S₂` be multiplicative subsets of `R` such that for every
`s ∈ S₂` there exists `t ∈ S₂` with `s * t ∈ S₁`. If `I` is `φ`-`δ`-`S₂`-primary associated
to `s ∈ S₂`, then `I` is `φ`-`δ`-`S₁`-primary associated to `s * t ∈ S₁`. -/
theorem IsPhiDeltaSPrimary.of_exists_mul_mem {φ : IdealReduction R} {δ : IdealExpansion R}
    {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂)
    (hdiv : ∀ s ∈ S₂, ∃ t ∈ S₂, s * t ∈ S₁)
    {s : R} {I : Ideal R} (hI : IsPhiDeltaSPrimary φ δ S₂ s I) :
    ∃ t ∈ S₂, IsPhiDeltaSPrimary φ δ S₁ (s * t) I := by
  obtain ⟨t, ht₂, hst₁⟩ := hdiv s hI.1
  refine ⟨t, ht₂, hst₁, hI.2.1, hI.2.2.1.mono_right (SetLike.coe_subset_coe.mpr hS), ?_⟩
  intro a b hab hnot
  rcases hI.2.2.2 hab hnot with ha | hb
  · left
    have : s * t * a = t * (s * a) := by ring
    rw [this]
    exact I.mul_mem_left t ha
  · right
    have : s * t * b = t * (s * b) := by ring
    rw [this]
    exact (δ I).mul_mem_left t hb

/-- Proposition 2.32: An ideal `I` of `R` is `φ`-`δ`-`S`-primary (for some `s ∈ S`) if and only
if `I` is `φ`-`δ`-`S*`-primary (for some `s' ∈ S*`), where `S* = S.saturation` is the saturation
of `S`. -/
theorem isPhiDeltaSPrimaryAny_iff_saturation {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {I : Ideal R} :
    IsPhiDeltaSPrimaryAny φ δ S I ↔ IsPhiDeltaSPrimaryAny φ δ S.saturation.toSubmonoid I := by
  have hle : S ≤ S.saturation.toSubmonoid := Submonoid.le_toSubmonoid_saturation
  constructor
  · rintro ⟨s, hsI⟩
    have hdisj_sat : Disjoint (I : Set R) (S.saturation.toSubmonoid : Set R) := by
      rw [Set.disjoint_left]
      intro r hrI hrSat
      change r ∈ S.saturation at hrSat
      rw [IsLocalization.mem_saturation_iff_isUnit_algebraMap S (Localization S)] at hrSat
      obtain ⟨u, hu⟩ := hrSat
      obtain ⟨⟨a, x⟩, hax⟩ := IsLocalization.mk'_surjective S (u.inv : Localization S)
      have hprod : IsLocalization.mk' (Localization S) (r * a) x =
          IsLocalization.mk' (Localization S) 1 (1 : S) := by
        rw [← one_mul x, IsLocalization.mk'_mul, IsLocalization.mk'_one, ← hu]
        dsimp only at hax
        rw [hax, u.val_inv, IsLocalization.mk'_one, map_one]
      rcases (IsLocalization.eq_iff_exists S (Localization S)).mp
        ((IsLocalization.mk'_eq_iff_eq).mp hprod) with ⟨t, ht⟩
      simp only [OneMemClass.coe_one, mul_one, one_mul] at ht
      have hmemI : (t : R) * (r * a) ∈ I :=
        I.mul_mem_left (t : R) (I.mul_mem_right a hrI)
      rw [ht] at hmemI
      exact Set.disjoint_left.mp hsI.2.2.1 hmemI (S.mul_mem t.2 x.2)
    exact ⟨s, hsI.of_le_submonoid hle hdisj_sat⟩
  · rintro ⟨s, hsI⟩
    have hdiv : ∀ r ∈ S.saturation.toSubmonoid, ∃ r' ∈ S.saturation.toSubmonoid, r * r' ∈ S := by
      intro r hrSat
      change r ∈ S.saturation at hrSat
      rw [IsLocalization.mem_saturation_iff_isUnit_algebraMap S (Localization S)] at hrSat
      obtain ⟨u, hu⟩ := hrSat
      obtain ⟨⟨a, x⟩, hax⟩ := IsLocalization.mk'_surjective S (u.inv : Localization S)
      have hprod : IsLocalization.mk' (Localization S) (r * a) x =
          IsLocalization.mk' (Localization S) 1 (1 : S) := by
        rw [← one_mul x, IsLocalization.mk'_mul, IsLocalization.mk'_one, ← hu]
        dsimp only at hax
        rw [hax, u.val_inv, IsLocalization.mk'_one, map_one]
      rcases (IsLocalization.eq_iff_exists S (Localization S)).mp
        ((IsLocalization.mk'_eq_iff_eq).mp hprod) with ⟨t, ht⟩
      simp only [OneMemClass.coe_one, mul_one, one_mul] at ht
      refine ⟨(t : R) * a, ?_, ?_⟩
      · change (t : R) * a ∈ S.saturation
        rw [IsLocalization.mem_saturation_iff_isUnit_algebraMap S (Localization S)]
        have hunit : IsUnit (algebraMap R (Localization S) ((t : R) * x)) :=
          IsLocalization.map_units (Localization S) (t * x)
        have hfac : algebraMap R (Localization S) ((t : R) * x) =
            algebraMap R (Localization S) ((t : R) * a) * algebraMap R (Localization S) r := by
          rw [← map_mul, ← ht]
          ring_nf
        rw [hfac] at hunit
        exact isUnit_of_mul_isUnit_left hunit
      · have hrr' : r * ((t : R) * a) = (t : R) * x := by
          rw [← ht]
          ring
        rw [hrr']
        exact S.mul_mem t.2 x.2
    obtain ⟨t, _, hstI⟩ := hsI.of_exists_mul_mem hle hdiv
    exact ⟨s * t, hstI⟩

end Saturation

/-! ### Localization Equivalence and Counterexample (Theorem 2.33, Example 2.34) -/

section LocalizationEquiv

variable {R : Type*} [CommRing R]

/-- Theorem 2.33: Let `S` be a multiplicative subset of `R`, `s ∈ S`, and `I` a proper ideal of
`R` disjoint from `S`. Suppose `δ_S` and `φ_S` are expansion and reduction functions on
`Localization S` commuting with extension along `f = algebraMap R (Localization S)` on `I`,
`φ(I)`, and `δ(I)`, such that:
* `φ(I : s) = (φ(I) : s)` and `δ(I : s) = (δ(I) : s)`;
* `δ((I.map f).comap f) = ((δ I).map f).comap f`;
* `φ(I) = (φ(I) : s)` and `(φ(I) : t) ≤ (φ(I) : s)` for all `t ∈ S`;
* `I.map f ≠ ⊤ → δ_S (I.map f) ≠ ⊤`.
Then the following are equivalent:
(1) `I` is `φ`-`δ`-`S`-primary associated to `s`;
(2) `(I : s)` is `φ`-`δ`-primary;
(3) `I.map f` is `φ_S`-`δ_S`-primary and `(I : t) ≤ (I : s)` for all `t ∈ S`;
(4) `I.map f` is `φ_S`-`δ_S`-primary and `(I.map f).comap f = (I : s)`. -/
theorem localization_isPhiDeltaSPrimary_tfae {φ : IdealReduction R} {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} (hs : s ∈ S) {I : Ideal R}
    (htop : I ≠ ⊤) (hdisj : Disjoint (I : Set R) (S : Set R))
    {φ_S : IdealReduction (Localization S)} {δ_S : IdealExpansion (Localization S)}
    (hφ_S_I : φ_S (I.map (algebraMap R (Localization S))) =
      (φ I).map (algebraMap R (Localization S)))
    (hδ_S_I : δ_S (I.map (algebraMap R (Localization S))) =
      (δ I).map (algebraMap R (Localization S)))
    (hφ_colon : φ (I.colon {s}) = (φ I).colon {s})
    (hδ_colon : δ (I.colon {s}) = (δ I).colon {s})
    (hδ_comap : δ ((I.map (algebraMap R (Localization S))).comap (algebraMap R (Localization S))) =
      ((δ I).map (algebraMap R (Localization S))).comap (algebraMap R (Localization S)))
    (hφ_s : φ I = (φ I).colon {s})
    (hφ_t : ∀ t ∈ S, (φ I).colon {t} ≤ (φ I).colon {s})
    (hδ_S_top : I.map (algebraMap R (Localization S)) ≠ ⊤ →
      δ_S (I.map (algebraMap R (Localization S))) ≠ ⊤) :
    let f := algebraMap R (Localization S)
    List.TFAE [
      IsPhiDeltaSPrimary φ δ S s I,
      IsPhiDeltaPrimary φ δ (I.colon {s}),
      IsPhiDeltaPrimary φ_S δ_S (I.map f) ∧ ∀ t ∈ S, I.colon {t} ≤ I.colon {s},
      IsPhiDeltaPrimary φ_S δ_S (I.map f) ∧ (I.map f).comap f = I.colon {s}
    ] := by
  intro f
  have hmap_ne_top : I.map f ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint S (Localization S) I).mpr hdisj.symm
  have hδ_disj : Disjoint ((δ I : Ideal R) : Set R) (S : Set R) := by
    refine ((IsLocalization.map_algebraMap_ne_top_iff_disjoint S (Localization S) (δ I)).mp
      ?_).symm
    rw [← hδ_S_I]
    exact hδ_S_top hmap_ne_top
  have hφ_Is_eq : φ (I.colon {s}) = φ I := by
    rw [hφ_colon, ← hφ_s]
  tfae_have 1 → 2 := by
    intro hI
    refine ⟨Submonoid.one_mem ⊥, ?_, ?_, fun {a b} hab hnot ↦ ?_⟩
    · intro htop_s
      have : (1 : R) ∈ I.colon {s} := htop_s ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at this
      exact Set.disjoint_left.mp hdisj this hs
    · rw [Set.disjoint_left]
      intro x hx hx1
      rw [SetLike.mem_coe, Submonoid.mem_bot] at hx1
      subst hx1
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at hx
      exact Set.disjoint_left.mp hdisj hx hs
    · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hab
      rw [hφ_Is_eq] at hnot
      have hab_not_φ : (s * a) * b ∉ φ I := fun hmem ↦ by
        apply hnot
        have : (a * b) * s ∈ φ I := by
          have heq : (a * b) * s = (s * a) * b := by ring
          rwa [heq]
        have : a * b ∈ (φ I).colon {s} := Submodule.mem_colon_singleton.mpr this
        rwa [← hφ_s] at this
      have hab_I : (s * a) * b ∈ I := by
        have heq : (s * a) * b = (a * b) * s := by ring
        rwa [heq]
      rcases hI.2.2.2 hab_I hab_not_φ with hsa | hsb
      · left
        rw [one_mul, Submodule.mem_colon_singleton, smul_eq_mul]
        by_cases hφ_a : a * s ^ 2 ∈ φ I
        · have hmem_colon : s * a ∈ (φ I).colon {s} := by
            rw [Submodule.mem_colon_singleton, smul_eq_mul]
            have heq : (s * a) * s = a * s ^ 2 := by ring
            rwa [heq]
          rw [← hφ_s] at hmem_colon
          have hsa_I : s * a ∈ I := φ.apply_le I hmem_colon
          rwa [mul_comm]
        · have has2_I : a * s ^ 2 ∈ I := by
            have heq : a * s ^ 2 = s * (s * a) := by ring
            rwa [heq]
          rcases hI.2.2.2 has2_I hφ_a with hsa' | hs3
          · rwa [mul_comm]
          · exfalso
            exact Set.disjoint_left.mp hδ_disj hs3 (S.mul_mem hs (S.pow_mem hs 2))
      · right
        rw [one_mul, hδ_colon, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact hsb
  tfae_have 2 → 3 := by
    intro hIs
    refine ⟨⟨Submonoid.one_mem ⊥, hmap_ne_top, ?_, fun {x y} hxy hnot ↦ ?_⟩, fun t htS ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro z hz hz1
      rw [SetLike.mem_coe, Submonoid.mem_bot] at hz1
      subst hz1
      exact hmap_ne_top (Ideal.eq_top_of_isUnit_mem _ hz isUnit_one)
    · obtain ⟨⟨a, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective S x
      obtain ⟨⟨b, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective S y
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_mem_map_algebraMap_iff] at hxy
      obtain ⟨t, htS, htI⟩ := hxy
      have htab_not_φ : t * (a * b) ∉ φ I := by
        intro hmem
        apply hnot
        rw [hφ_S_I, ← IsLocalization.mk'_mul]
        have hmk_eq : IsLocalization.mk' (Localization S) (a * b) (s₁ * s₂) =
            IsLocalization.mk' (Localization S) (t * (a * b)) (⟨t, htS⟩ * (s₁ * s₂)) := by
          calc IsLocalization.mk' (Localization S) (a * b) (s₁ * s₂)
              = IsLocalization.mk' (Localization S) (a * b) (1 : S) *
                  IsLocalization.mk' (Localization S) 1 (s₁ * s₂) := by
                rw [← IsLocalization.mk'_mul, mul_one, one_mul]
            _ = IsLocalization.mk' (Localization S) (t * (a * b)) ⟨t, htS⟩ *
                  IsLocalization.mk' (Localization S) 1 (s₁ * s₂) := by
                rw [IsLocalization.mk'_one, ← IsLocalization.mk'_mul_cancel_left (a * b) ⟨t, htS⟩]
            _ = IsLocalization.mk' (Localization S) (t * (a * b)) (⟨t, htS⟩ * (s₁ * s₂)) := by
                rw [← IsLocalization.mk'_mul, mul_one]
        rw [hmk_eq, IsLocalization.mk'_mem_map_algebraMap_iff]
        exact ⟨1, S.one_mem, by simpa using hmem⟩
      have htab_Is : (t * a) * b ∈ I.colon {s} := by
        apply Ideal.le_colon
        rwa [mul_assoc]
      have htab_not_φIs : (t * a) * b ∉ φ (I.colon {s}) := by
        rw [hφ_Is_eq, mul_assoc]
        exact htab_not_φ
      rcases hIs.2.2.2 htab_Is htab_not_φIs with hta | hb
      · left
        rw [one_mul] at hta ⊢
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hta
        rw [IsLocalization.mk'_mem_map_algebraMap_iff]
        refine ⟨s * t, S.mul_mem hs htS, ?_⟩
        have heq : s * t * a = t * a * s := by ring
        rwa [heq]
      · right
        rw [one_mul] at hb ⊢
        rw [hδ_colon, Submodule.mem_colon_singleton, smul_eq_mul] at hb
        rw [hδ_S_I, IsLocalization.mk'_mem_map_algebraMap_iff]
        refine ⟨s, hs, ?_⟩
        rwa [mul_comm]
    · intro a ha
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha ⊢
      by_cases ha_φt : a ∈ (φ I).colon {t}
      · have ha_φs : a ∈ (φ I).colon {s} := hφ_t t htS ha_φt
        rw [← hφ_s] at ha_φs
        exact I.mul_mem_right s (φ.apply_le I ha_φs)
      · rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha_φt
        have hat_Is : a * t ∈ I.colon {s} := Ideal.le_colon ha
        have hat_not_φIs : a * t ∉ φ (I.colon {s}) := by
          rw [hφ_Is_eq]
          exact ha_φt
        rcases hIs.2.2.2 hat_Is hat_not_φIs with ha_s | ht_δ
        · rw [one_mul, Submodule.mem_colon_singleton, smul_eq_mul] at ha_s
          exact ha_s
        · exfalso
          rw [one_mul, hδ_colon, Submodule.mem_colon_singleton, smul_eq_mul] at ht_δ
          exact Set.disjoint_left.mp hδ_disj ht_δ (S.mul_mem htS hs)
  tfae_have 3 → 4 := by
    rintro ⟨hmap_prim, hcol_le⟩
    refine ⟨hmap_prim, le_antisymm ?_ ?_⟩
    · intro a ha
      dsimp only [f] at ha
      rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff S] at ha
      obtain ⟨t, htS, htI⟩ := ha
      have hat : a ∈ I.colon {t} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact htI
      exact hcol_le t htS hat
    · intro a ha
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at ha
      dsimp only [f]
      rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff S]
      exact ⟨s, hs, ha⟩
  tfae_have 4 → 1 := by
    rintro ⟨hmap_prim, hcomap_eq⟩
    refine ⟨hs, htop, hdisj, fun {a b} hab hnot ↦ ?_⟩
    have hfab : f a * f b ∈ I.map f := by
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f hab
    have hfab_not : f a * f b ∉ φ_S (I.map f) := by
      intro hmem
      apply hnot
      rw [hφ_S_I, ← map_mul, ← Ideal.mem_comap] at hmem
      dsimp only [f] at hmem
      rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff S] at hmem
      obtain ⟨t, htS, htφ⟩ := hmem
      have hab_φt : a * b ∈ (φ I).colon {t} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact htφ
      have hab_φs : a * b ∈ (φ I).colon {s} := hφ_t t htS hab_φt
      rwa [← hφ_s] at hab_φs
    rcases hmap_prim.2.2.2 hfab hfab_not with hfa | hfb
    · left
      rw [one_mul, ← Ideal.mem_comap, hcomap_eq,
        Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hfa
      exact hfa
    · right
      rw [one_mul, hδ_S_I, ← Ideal.mem_comap, ← hδ_comap, hcomap_eq, hδ_colon,
        Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hfb
      exact hfb
  tfae_finish

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.33
(`localization_isPhiDeltaSPrimary_tfae`) on `R = ℤ`, `S = Submonoid.powers (2 : ℤ)`, `s = 2`,
`I = Ideal.span {(6 : ℤ)}`, `φ = botReduction`, `δ = idExpansion`, `φ_S = botReduction`, and
`δ_S = idExpansion`. -/
theorem localization_isPhiDeltaSPrimary_tfae_witness :
    let S : Submonoid ℤ := Submonoid.powers (2 : ℤ)
    let s : ℤ := 2
    let I : Ideal ℤ := Ideal.span {(6 : ℤ)}
    let φ : IdealReduction ℤ := botReduction
    let δ : IdealExpansion ℤ := idExpansion
    let φ_S : IdealReduction (Localization S) := botReduction
    let δ_S : IdealExpansion (Localization S) := idExpansion
    let f := algebraMap ℤ (Localization S)
    s ∈ S ∧
      I ≠ ⊥ ∧
      φ I ≠ I ∧
      I ≠ ⊤ ∧
      Disjoint (I : Set ℤ) (S : Set ℤ) ∧
      φ_S (I.map f) = (φ I).map f ∧
      δ_S (I.map f) = (δ I).map f ∧
      φ (I.colon {s}) = (φ I).colon {s} ∧
      δ (I.colon {s}) = (δ I).colon {s} ∧
      δ ((I.map f).comap f) = ((δ I).map f).comap f ∧
      φ I = (φ I).colon {s} ∧
      (∀ t ∈ S, (φ I).colon {t} ≤ (φ I).colon {s}) ∧
      (I.map f ≠ ⊤ → δ_S (I.map f) ≠ ⊤) ∧
      IsPhiDeltaSPrimary φ δ S s I := by
  intro S s I φ δ φ_S δ_S f
  have hs : s ∈ S := ⟨1, pow_one 2⟩
  have hbot : I ≠ ⊥ := by
    intro h
    have h6 : (6 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span rfl
    rw [Submodule.mem_bot] at h6
    omega
  have hφ_ne : φ I ≠ I := by
    intro h
    rw [botReduction_apply] at h
    exact hbot h.symm
  have htop : I ≠ ⊤ := by
    intro h
    have h1 : (1 : ℤ) ∈ I := h ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨k, hk⟩
    omega
  have hdisj : Disjoint (I : Set ℤ) (S : Set ℤ) := by
    rw [Set.disjoint_left]
    intro x hxI hxS
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hxI
    rcases hxS with ⟨k, rfl⟩
    rcases hxI with ⟨q, hq⟩
    have h2k : ∀ m : ℕ, (2 : ℤ) ^ m % 3 = 1 ∨ (2 : ℤ) ^ m % 3 = 2 := by
      intro m
      induction m with
      | zero => left; norm_num
      | succ m ih =>
        rw [pow_succ, Int.mul_emod]
        rcases ih with h | h <;> rw [h] <;> norm_num
    have hmod : ((2 : ℤ) ^ k) % 3 = 0 := by
      dsimp only at hq
      rw [hq]
      omega
    rcases h2k k with h | h <;> rw [h] at hmod <;> norm_num at hmod
  have hbot_colon : ∀ t : ℤ, t ≠ 0 → (⊥ : Ideal ℤ).colon {t} = ⊥ := by
    intro t ht
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_eq_zero] at hx
    exact (Submodule.mem_bot ℤ).mpr (hx.resolve_right ht)
  refine ⟨hs, hbot, hφ_ne, htop, hdisj, ?_, rfl, ?_, rfl, rfl, ?_, ?_, id, ?_⟩
  · simp [φ_S, φ]
  · rw [botReduction_apply, botReduction_apply, hbot_colon 2 (by norm_num)]
  · rw [botReduction_apply, hbot_colon 2 (by norm_num)]
  · intro t htS
    rcases htS with ⟨k, rfl⟩
    rw [botReduction_apply, hbot_colon ((2 : ℤ) ^ k) (pow_ne_zero k (by norm_num))]
    exact bot_le
  · refine ⟨hs, htop, hdisj, fun {a b} hab _ ↦ ?_⟩
    have hmem_span : ∀ x : ℤ, x ∈ I ↔ ∃ k : ℤ, x = 6 * k :=
      fun x ↦ Ideal.mem_span_singleton
    rw [hmem_span] at hab
    rcases hab with ⟨q, hq⟩
    have hmod : (a * b) % 3 = 0 := by rw [hq]; omega
    rw [Int.mul_emod] at hmod
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact Or.inl ((hmem_span _).mpr ⟨a / 3, by dsimp [s]; omega⟩)
    · exact Or.inl ((hmem_span _).mpr ⟨a / 3, by dsimp [s]; omega⟩)
    · exact Or.inl ((hmem_span _).mpr ⟨a / 3, by dsimp [s]; omega⟩)
    · exact Or.inr (by
        rw [idExpansion_apply]
        exact (hmem_span _).mpr ⟨b / 3, by dsimp [s]; omega⟩)
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · exact Or.inr (by
        rw [idExpansion_apply]
        exact (hmem_span _).mpr ⟨b / 3, by dsimp [s]; omega⟩)
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega

/-- Example 2.34: In `R = ℤ/24ℤ` with `S = {1, 4, 16}`, `s = 4`, `P = ⊥`, `φ = botReduction`, and
`δ = idExpansion`, we have `Disjoint P S`, `(φ(P) : s) ≠ φ(P)`, and `P` is
`φ`-`δ`-`S`-primary associated to `s`, whereas `(P : s) = ⟨6⟩` is not `φ`-`δ`-primary (since
`2 * 3 = 6 ∈ (P : s) \ φ(P : s)` with `2 ∉ (P : s)` and `3 ∉ (P : s)`). -/
theorem example_2_34 :
    let S : Submonoid (ZMod 24) := {
      carrier := {x : ZMod 24 | x = 1 ∨ x = 4 ∨ x = 16}
      one_mem' := by decide
      mul_mem' := by decide
    }
    let P : Ideal (ZMod 24) := ⊥
    Disjoint (P : Set (ZMod 24)) (S : Set (ZMod 24)) ∧
      ((botReduction P).colon {(4 : ZMod 24)} ≠ botReduction P) ∧
      IsPhiDeltaSPrimary botReduction idExpansion S 4 P ∧
      ¬ IsPhiDeltaPrimary botReduction idExpansion (P.colon {(4 : ZMod 24)}) := by
  intro S P
  have hdisj : Disjoint (P : Set (ZMod 24)) (S : Set (ZMod 24)) := by
    rw [Set.disjoint_left]
    intro x hxP hxS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hxP
    subst hxP
    change (0 : ZMod 24) = 1 ∨ (0 : ZMod 24) = 4 ∨ (0 : ZMod 24) = 16 at hxS
    revert hxS
    decide
  have hbot_ne : P ≠ ⊤ := by
    intro htop
    have : (1 : ZMod 24) ∈ P := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at this
    revert this
    decide
  refine ⟨hdisj, ?_, ?_, ?_⟩
  · intro heq
    have h6 : (6 : ZMod 24) ∈ (botReduction P).colon {(4 : ZMod 24)} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, botReduction_apply, Submodule.mem_bot]
      decide
    rw [heq, botReduction_apply, Submodule.mem_bot] at h6
    revert h6
    decide
  · refine ⟨Or.inr (Or.inl rfl), hbot_ne, hdisj, fun {a b} hab hnot ↦ ?_⟩
    exact False.elim (hnot hab)
  · rintro ⟨_, _, _, hprim⟩
    have h23 : (2 : ZMod 24) * 3 ∈ P.colon {(4 : ZMod 24)} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
      decide
    have h23_not : (2 : ZMod 24) * 3 ∉ botReduction (P.colon {(4 : ZMod 24)}) := by
      rw [botReduction_apply, Submodule.mem_bot]
      decide
    rcases hprim h23 h23_not with h2 | h3
    · rw [one_mul, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at h2
      revert h2
      decide
    · rw [one_mul, idExpansion_apply, Submodule.mem_colon_singleton, smul_eq_mul,
        Submodule.mem_bot] at h3
      revert h3
      decide

end LocalizationEquiv

end

end Papers.arxiv_2207_02065
