module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmelo A. Finocchiaro, Amartya Goswami,
   Dario Spirito, "Distinguished classes of ideal spaces and their topological properties",
   arXiv:2209.12960, https://arxiv.org/abs/2209.12960, DOI:
   https://doi.org/10.1080/00927872.2022.2141767. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2209_12960.IdealSpaces

import PaperLib.RingTheory.KrullDimension.Product
import PaperLib.RingTheory.Localization.TotalFractions
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.NonLocalRing
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Sobriety of the Space of Primary Ideals and Product Classification

This module formalizes the topological structure and sobriety classification of the space
`Papers.arxiv_2209_12960.prmSet R` of primary ideals endowed with the subspace coarse lower
topology:

- Non-irreducibility of `Papers.arxiv_2209_12960.prmSet R` for non-local zero-dimensional
  commutative rings (`Papers.arxiv_2209_12960.not_isIrreducible_prmSet_of_krullDimLE_zero`,
  `Papers.arxiv_2209_12960.not_isIrreducible_prmSet_of_ringKrullDim_eq_zero`,
  `Papers.arxiv_2209_12960.not_irreducibleSpace_prmSet_of_ringKrullDim_eq_zero`).
- Canonical quotient homeomorphism `Papers.arxiv_2209_12960.prmSetQuotientHomeomorph` and
  sobriety of `prmSet R` for zero-dimensional rings and one-dimensional integral domains
  (`Papers.arxiv_2209_12960.isPrimary_map_of_surjective`,
  `Papers.arxiv_2209_12960.prmSetQuotientHomeomorph`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_krullDimLE_zero`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_ringKrullDim_eq_zero`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_isDomain_of_ringKrullDim_eq_one`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_zero_dim_or_one_dim_domain`).
- Canonical localization homeomorphism `Papers.arxiv_2209_12960.prmSetLocalizationHomeomorph`
  at a maximal ideal and local preservation of sobriety
  (`Papers.arxiv_2209_12960.isPrimary_map_localization_of_disjoint`,
  `Papers.arxiv_2209_12960.prmSetLocalizationHomeomorph`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_localization_atPrime`).
- Characterization of sobriety over Noetherian local rings via `prmSet R = prpSet R`
  (`Papers.arxiv_2209_12960.quasiSober_prmSet_iff_eq_prpSet`), the Krull-dimension upper bound
  `ringKrullDim R ≤ 1` (`Papers.arxiv_2209_12960.ringKrullDim_le_one_of_quasiSober_prmSet`),
  and the integral-domain consequences in dimension `1`
  (`Papers.arxiv_2209_12960.isDomain_of_quasiSober_prmSet_of_isLocalRing`,
  `Papers.arxiv_2209_12960.isDomain_of_quasiSober_prmSet_of_existsUnique_minimalPrimes`).
- Canonical finite-product homeomorphism `Papers.arxiv_2209_12960.prmSetPiHomeomorphSigma` and
  the Noetherian classification characterizing sobriety of `prmSet R` via finite direct products of
  zero-dimensional rings and one-dimensional integral domains
  (`Papers.arxiv_2209_12960.existsUnique_single_one_notMem_of_isPrimary`,
  `Papers.arxiv_2209_12960.ker_evalRingHom_le_of_single_one_notMem`,
  `Papers.arxiv_2209_12960.prmSetPiHomeomorphSigma`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_exists_ringEquiv_pi`).

## Main declarations

- `Papers.arxiv_2209_12960.not_isIrreducible_prmSet_of_krullDimLE_zero`,
  `Papers.arxiv_2209_12960.not_isIrreducible_prmSet_of_ringKrullDim_eq_zero`,
  `Papers.arxiv_2209_12960.not_irreducibleSpace_prmSet_of_ringKrullDim_eq_zero`
- `Papers.arxiv_2209_12960.isPrimary_map_of_surjective`,
  `Papers.arxiv_2209_12960.prmSetQuotientHomeomorph`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_krullDimLE_zero`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_ringKrullDim_eq_zero`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_isDomain_of_ringKrullDim_eq_one`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_of_zero_dim_or_one_dim_domain`
- `Papers.arxiv_2209_12960.isPrimary_map_localization_of_disjoint`,
  `Papers.arxiv_2209_12960.prmSetLocalizationHomeomorph`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_localization_atPrime`
- `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_eq_prpSet`,
  `Papers.arxiv_2209_12960.ringKrullDim_le_one_of_quasiSober_prmSet`,
  `Papers.arxiv_2209_12960.isDomain_of_quasiSober_prmSet_of_isLocalRing`,
  `Papers.arxiv_2209_12960.isDomain_of_quasiSober_prmSet_of_existsUnique_minimalPrimes`
- `Papers.arxiv_2209_12960.existsUnique_single_one_notMem_of_isPrimary`,
  `Papers.arxiv_2209_12960.ker_evalRingHom_le_of_single_one_notMem`,
  `Papers.arxiv_2209_12960.prmSetPiHomeomorphSigma`,
  `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_exists_ringEquiv_pi`

## Source correspondence

- `ideal_spectral_spaces.tex` (`arXiv:2209.12960v2`, Section 4.5):
  - Lemma `\label{primary-dim0-irrid}`:
    `Papers.arxiv_2209_12960.not_isIrreducible_prmSet_of_krullDimLE_zero`,
    `Papers.arxiv_2209_12960.not_isIrreducible_prmSet_of_ringKrullDim_eq_zero`,
    `Papers.arxiv_2209_12960.not_irreducibleSpace_prmSet_of_ringKrullDim_eq_zero`
  - Proposition `\label{sober-dim1}`:
    `Papers.arxiv_2209_12960.prmSetQuotientHomeomorph`,
    `Papers.arxiv_2209_12960.quasiSober_prmSet_of_krullDimLE_zero`,
    `Papers.arxiv_2209_12960.quasiSober_prmSet_of_ringKrullDim_eq_zero`,
    `Papers.arxiv_2209_12960.quasiSober_prmSet_of_isDomain_of_ringKrullDim_eq_one`,
    `Papers.arxiv_2209_12960.quasiSober_prmSet_of_zero_dim_or_one_dim_domain`
  - Lemma `\label{prm-localization}`:
    `Papers.arxiv_2209_12960.prmSetLocalizationHomeomorph`,
    `Papers.arxiv_2209_12960.quasiSober_prmSet_localization_atPrime`
  - Proposition `\label{prm-sober-local}`:
    `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_eq_prpSet`
  - Corollary `\label{dim0-1}`:
    `Papers.arxiv_2209_12960.ringKrullDim_le_one_of_quasiSober_prmSet`
  - Corollary `\label{prm-domain1}`:
    `Papers.arxiv_2209_12960.isDomain_of_quasiSober_prmSet_of_isLocalRing`
  - Corollary `\label{prm-domain2}`:
    `Papers.arxiv_2209_12960.isDomain_of_quasiSober_prmSet_of_existsUnique_minimalPrimes`
  - Final classification theorem (`(1) ↔ (3)`):
    `Papers.arxiv_2209_12960.prmSetPiHomeomorphSigma`,
    `Papers.arxiv_2209_12960.quasiSober_prmSet_iff_exists_ringEquiv_pi`

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2209_12960

open Set TopologicalSpace Topology Function
open scoped Papers.arxiv_2209_12960

section ZeroDimIrreducibility

private lemma exists_pow_eq_pow_succ_mul_of_krullDimLE_zero {R : Type*} [CommRing R]
    [Ring.KrullDimLE 0 R] (a : R) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ r : R, a ^ n = a ^ (n + 1) * r := by
  let M : Submonoid R :=
    { carrier := {z : R | ∃ (k : ℕ) (r : R), z = a ^ k * (1 - a * r)}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, r₁, rfl⟩ ⟨k₂, r₂, rfl⟩
        exact ⟨k₁ + k₂, r₁ + r₂ - a * r₁ * r₂, by ring⟩ }
  have h0 : (0 : R) ∈ M := by
    by_contra h0not
    have hdisj_bot : Disjoint ((⊥ : Ideal R) : Set R) (M : Set R) := by
      rw [Set.disjoint_left]
      intro z hzbot hzM
      have hz0 : z = 0 := by simpa using hzbot
      exact h0not (hz0 ▸ hzM)
    obtain ⟨p, hp, _, hdisj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) M hdisj_bot
    have hp_max : p.IsMaximal := hp.isMaximal'
    have ha_mem : a ∈ M := ⟨1, 0, by simp⟩
    have ha_not_p : a ∉ p := Set.disjoint_right.mp hdisj ha_mem
    obtain ⟨y, z, hzp, hyz⟩ := hp_max.exists_inv ha_not_p
    have hzM : z ∈ M := ⟨0, y, by rw [pow_zero, one_mul, ← hyz]; ring⟩
    exact Set.disjoint_right.mp hdisj hzM hzp
  obtain ⟨k, r, hkr⟩ := h0
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), r, ?_⟩
  have hmul : a * (a ^ k * (1 - a * r)) = 0 := by rw [← hkr, mul_zero]
  linear_combination hmul

private lemma pow_eq_pow_add_mul_pow {R : Type*} [CommRing R] {a r : R} {n : ℕ}
    (h : a ^ n = a ^ (n + 1) * r) :
    ∀ j : ℕ, a ^ n = a ^ (n + j) * r ^ j
  | 0 => by simp
  | j + 1 => by
    calc a ^ n = a ^ (n + j) * r ^ j := pow_eq_pow_add_mul_pow h j
      _ = a ^ j * a ^ n * r ^ j := by ring
      _ = a ^ j * (a ^ (n + 1) * r) * r ^ j := by rw [h]
      _ = a ^ (n + (j + 1)) * r ^ (j + 1) := by ring

private lemma notMem_of_idempotent_notMem_of_isPrimary {R : Type*} [CommRing R] {Q : Ideal R}
    (hQ : Q.IsPrimary) {e : R} (he : e * e = e) (heQ : e ∉ Q) : 1 - e ∈ Q := by
  have hprod : (1 - e) * e = 0 := by linear_combination -he
  rcases (Ideal.isPrimary_iff.mp hQ).2 (hprod.symm ▸ Q.zero_mem) with h1e | ⟨m, hm⟩
  · exact h1e
  · cases m with
    | zero =>
      rw [pow_zero] at hm
      exact (hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr hm)).elim
    | succ m =>
      have he_pow : ∀ k : ℕ, e ^ (k + 1) = e := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, he]
      rw [he_pow m] at hm
      exact (heQ hm).elim

/-- If `R` is a commutative ring of Krull dimension at most `0` that is not local, then the subset
`Ideal.prmSet R` of primary ideals is not irreducible in `WithLower (Ideal R)`. -/
theorem not_isIrreducible_prmSet_of_krullDimLE_zero {R : Type*} [CommRing R]
    [Ring.KrullDimLE 0 R] (h : ¬ IsLocalRing R) : ¬ IsIrreducible (prmSet R) := by
  intro hirr
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · obtain ⟨q, hq⟩ := hirr.nonempty
    exact (mem_prmSet_iff.mp hq).ne_top (Subsingleton.elim _ _)
  · obtain ⟨m₁, m₂, hm₁, hm₂, hne⟩ := (IsLocalRing.not_isLocalRing_tfae.out 1 3).mp h
    have hnot_le : ¬ m₁ ≤ m₂ := fun hle ↦ hne (hm₁.eq_of_le hm₂.ne_top hle)
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    obtain ⟨a, ham₁, ham₂⟩ := hnot_le
    obtain ⟨n, hn, r, han⟩ := exists_pow_eq_pow_succ_mul_of_krullDimLE_zero a
    let e : R := a ^ n * r ^ n
    have han_e : a ^ n = a ^ n * e := by
      have hnn := pow_eq_pow_add_mul_pow han n
      simpa only [pow_add, mul_assoc, e] using hnn
    have he_idem : e * e = e := by
      calc e * e = (a ^ n * e) * r ^ n := by simp only [e]; ring
        _ = a ^ n * r ^ n := by rw [← han_e]
        _ = e := rfl
    have he_m₁ : e ∈ m₁ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      change a ^ (k + 1) * r ^ (k + 1) ∈ m₁
      rw [show a ^ (k + 1) * r ^ (k + 1) = (a ^ k * r ^ (k + 1)) * a by ring]
      exact m₁.mul_mem_left _ ham₁
    have h1e_not_m₁ : 1 - e ∉ m₁ := fun h1e ↦
      hm₁.ne_top ((Ideal.eq_top_iff_one m₁).mpr (by simpa using m₁.add_mem he_m₁ h1e))
    have han_not_m₂ : a ^ n ∉ m₂ := mt (hm₂.isPrime.mem_of_pow_mem n) ham₂
    have h1e_m₂ : 1 - e ∈ m₂ := by
      have hmul0 : a ^ n * (1 - e) = 0 := by linear_combination han_e
      exact (hm₂.isPrime.mem_or_mem (hmul0.symm ▸ m₂.zero_mem)).resolve_left han_not_m₂
    have he_not_m₂ : e ∉ m₂ := fun hem₂ ↦
      hm₂.ne_top ((Ideal.eq_top_iff_one m₂).mpr (by simpa using m₂.add_mem hem₂ h1e_m₂))
    let U₁ : Set (WithLower (Ideal R)) := {I | e ∉ WithLower.ofLower I}
    let U₂ : Set (WithLower (Ideal R)) := {I | 1 - e ∉ WithLower.ofLower I}
    obtain ⟨q, hq, hq₁, hq₂⟩ := hirr.isPreirreducible U₁ U₂
      (isOpen_notMem_withLower e) (isOpen_notMem_withLower (1 - e))
      ⟨WithLower.toLower m₂, hm₂.isPrime.isPrimary, he_not_m₂⟩
      ⟨WithLower.toLower m₁, hm₁.isPrime.isPrimary, h1e_not_m₁⟩
    exact hq₂ (notMem_of_idempotent_notMem_of_isPrimary (mem_prmSet_iff.mp hq) he_idem hq₁)

/-- If `R` is a zero-dimensional commutative ring that is not local, then `Ideal.prmSet R` is not
irreducible in `WithLower (Ideal R)`. -/
theorem not_isIrreducible_prmSet_of_ringKrullDim_eq_zero {R : Type*} [CommRing R]
    (hdim : ringKrullDim R = 0) (h : ¬ IsLocalRing R) : ¬ IsIrreducible (prmSet R) := by
  have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hdim.le
  exact not_isIrreducible_prmSet_of_krullDimLE_zero h

/-- If `R` is a zero-dimensional commutative ring that is not local, then the space
`Ideal.prmSet R` of primary ideals is not an irreducible topological space. -/
theorem not_irreducibleSpace_prmSet_of_ringKrullDim_eq_zero {R : Type*} [CommRing R]
    (hdim : ringKrullDim R = 0) (h : ¬ IsLocalRing R) : ¬ IrreducibleSpace (prmSet R) := by
  intro hirr
  have himg : IsIrreducible (((↑) : prmSet R → WithLower (Ideal R)) '' Set.univ) :=
    (IrreducibleSpace.isIrreducible_univ (prmSet R)).image _ continuous_subtype_val.continuousOn
  rw [Subtype.coe_image_univ] at himg
  exact not_isIrreducible_prmSet_of_ringKrullDim_eq_zero hdim h himg

end ZeroDimIrreducibility

section QuotientAndDimOneSobriety

variable {R : Type*} [CommRing R]

/-- The image of a primary ideal containing the kernel of a surjective ring homomorphism is
primary. -/
theorem isPrimary_map_of_surjective {T : Type*} [CommRing T] {Q : Ideal R} (hQ : Q.IsPrimary)
    {f : R →+* T} (hf : Surjective f) (hker : RingHom.ker f ≤ Q) :
    (Ideal.map f Q).IsPrimary := by
  have hcomap : Ideal.comap f (Ideal.map f Q) = Q := by
    rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  rw [Ideal.isPrimary_iff] at hQ ⊢
  refine ⟨fun htop ↦ hQ.1 (by rw [← hcomap, htop, Ideal.comap_top]), fun {x y} hxy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  have hab : a * b ∈ Q := by
    rw [← hcomap, Ideal.mem_comap, map_mul]
    exact hxy
  rcases hQ.2 hab with ha | ⟨n, hn⟩
  · exact Or.inl (Ideal.mem_map_of_mem f ha)
  · exact Or.inr ⟨n, by rw [← map_pow]; exact Ideal.mem_map_of_mem f hn⟩

/-- Canonical homeomorphism between the subspace of primary ideals of `R` containing an ideal `a`
and the space `prmSet (R ⧸ a)` of primary ideals of `R ⧸ a`. -/
def prmSetQuotientHomeomorph (a : Ideal R) :
    {q : prmSet R // WithLower.toLower a ≤ q.1} ≃ₜ prmSet (R ⧸ a) where
  toFun q := ⟨WithLower.toLower (Ideal.map (Ideal.Quotient.mk a) (WithLower.ofLower q.1.1)),
    mem_prmSet_iff.mpr <| isPrimary_map_of_surjective (mem_prmSet_iff.mp q.1.2)
      Ideal.Quotient.mk_surjective ((Ideal.mk_ker (I := a)).trans_le q.2)⟩
  invFun q := ⟨⟨WithLower.toLower (Ideal.comap (Ideal.Quotient.mk a) (WithLower.ofLower q.1)),
    mem_prmSet_iff.mpr <| (mem_prmSet_iff.mp q.2).comap (Ideal.Quotient.mk a)⟩,
    (Ideal.mk_ker (I := a)).symm.le.trans
      (Ideal.comap_mono (bot_le : ⊥ ≤ WithLower.ofLower q.1))⟩
  left_inv q := by
    ext1
    ext1
    apply WithLower.ofLower.injective
    change Ideal.comap (Ideal.Quotient.mk a)
      (Ideal.map (Ideal.Quotient.mk a) (WithLower.ofLower q.1.1)) = WithLower.ofLower q.1.1
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr q.2]
  right_inv q := by
    ext1
    apply WithLower.ofLower.injective
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk a) Ideal.Quotient.mk_surjective _
  continuous_toFun := by
    rw [IsInducing.subtypeVal.continuous_iff]
    rw [Topology.IsLower.topology_eq (WithLower (Ideal (R ⧸ a))), Topology.lower,
      continuous_generateFrom_iff]
    rintro _ ⟨b, rfl⟩
    have hpre : (Subtype.val ∘ fun q : {q : prmSet R // WithLower.toLower a ≤ q.1} ↦
        (⟨WithLower.toLower (Ideal.map (Ideal.Quotient.mk a) (WithLower.ofLower q.1.1)),
          mem_prmSet_iff.mpr <|
            isPrimary_map_of_surjective (mem_prmSet_iff.mp q.1.2) Ideal.Quotient.mk_surjective
              ((Ideal.mk_ker (I := a)).trans_le q.2)⟩ : prmSet (R ⧸ a))) ⁻¹' (Ici b)ᶜ =
        ((fun q : {q : prmSet R // WithLower.toLower a ≤ q.1} ↦ q.1.1) ⁻¹'
          (Ici (WithLower.toLower
            (Ideal.comap (Ideal.Quotient.mk a) (WithLower.ofLower b))))ᶜ) := by
      ext q
      simp only [comp_apply, mem_preimage, mem_compl_iff, mem_Ici]
      refine not_congr ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · have h1 : Ideal.comap (Ideal.Quotient.mk a) (WithLower.ofLower b) ≤
            Ideal.comap (Ideal.Quotient.mk a)
              (Ideal.map (Ideal.Quotient.mk a) (WithLower.ofLower q.1.1)) :=
          Ideal.comap_mono hle
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr q.2] at h1
        exact h1
      · calc WithLower.ofLower b = Ideal.map (Ideal.Quotient.mk a)
              (Ideal.comap (Ideal.Quotient.mk a) (WithLower.ofLower b)) :=
            (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
          _ ≤ Ideal.map (Ideal.Quotient.mk a) (WithLower.ofLower q.1.1) := Ideal.map_mono hle
    rw [hpre]
    exact (isClosed_Ici_withLower _).isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [Topology.IsLower.topology_eq (WithLower (Ideal R)), Topology.lower,
      continuous_generateFrom_iff]
    rintro _ ⟨b, rfl⟩
    have hpre : (fun q : prmSet (R ⧸ a) ↦
        WithLower.toLower (Ideal.comap (Ideal.Quotient.mk a) (WithLower.ofLower q.1))) ⁻¹'
          (Ici b)ᶜ =
        (((↑) : prmSet (R ⧸ a) → WithLower (Ideal (R ⧸ a))) ⁻¹'
          (Ici (WithLower.toLower (Ideal.map (Ideal.Quotient.mk a) (WithLower.ofLower b))))ᶜ) := by
      ext q
      simp only [mem_preimage, mem_compl_iff, mem_Ici]
      exact not_congr Ideal.map_le_iff_le_comap.symm
    rw [hpre]
    exact (isClosed_Ici_withLower _).isOpen_compl.preimage continuous_subtype_val

@[simp]
theorem prmSetQuotientHomeomorph_apply (a : Ideal R)
    (q : {q : prmSet R // WithLower.toLower a ≤ q.1}) :
    (prmSetQuotientHomeomorph a q).1 =
      WithLower.toLower (Ideal.map (Ideal.Quotient.mk a) (WithLower.ofLower q.1.1)) :=
  rfl

@[simp]
theorem prmSetQuotientHomeomorph_symm_apply (a : Ideal R) (q : prmSet (R ⧸ a)) :
    ((prmSetQuotientHomeomorph a).symm q).1.1 =
      WithLower.toLower (Ideal.comap (Ideal.Quotient.mk a) (WithLower.ofLower q.1)) :=
  rfl

private lemma isPrimary_of_krullDimLE_zero_quotient_of_isIrreducible {a : Ideal R}
    [Ring.KrullDimLE 0 (R ⧸ a)]
    (hirr : IsIrreducible (((↑) : prmSet R → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower a))) :
    a.IsPrimary := by
  by_contra hnot_prm
  have hnot_loc : ¬ IsLocalRing (R ⧸ a) := by
    intro hloc
    have hbot_ne : (⊥ : Ideal (R ⧸ a)) ≠ ⊤ := bot_ne_top
    have hrad : (⊥ : Ideal (R ⧸ a)).radical = IsLocalRing.maximalIdeal (R ⧸ a) :=
      Ring.KrullDimLE.radical_eq_maximalIdeal ⊥ hbot_ne
    have hbot_prm : (⊥ : Ideal (R ⧸ a)).IsPrimary :=
      Ideal.isPrimary_of_isMaximal_radical (by
        rw [hrad]
        exact IsLocalRing.maximalIdeal.isMaximal (R ⧸ a))
    have ha_eq : a = (⊥ : Ideal (R ⧸ a)).comap (Ideal.Quotient.mk a) := by
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hnot_prm (ha_eq ▸ hbot_prm.comap (Ideal.Quotient.mk a))
  have : IrreducibleSpace {q : prmSet R // WithLower.toLower a ≤ q.1} :=
    isIrreducible_iff_irreducibleSpace.mp hirr
  have hquot_irr : IsIrreducible (prmSet (R ⧸ a)) := by
    let f : {q : prmSet R // WithLower.toLower a ≤ q.1} → WithLower (Ideal (R ⧸ a)) :=
      Subtype.val ∘ prmSetQuotientHomeomorph a
    have hf : Continuous f := continuous_subtype_val.comp (prmSetQuotientHomeomorph a).continuous
    have himg : f '' Set.univ = prmSet (R ⧸ a) := by
      rw [Set.image_comp, Set.image_univ, (prmSetQuotientHomeomorph a).surjective.range_eq,
        Subtype.coe_image_univ]
    rw [← himg]
    exact (IrreducibleSpace.isIrreducible_univ _).image f hf.continuousOn
  exact not_isIrreducible_prmSet_of_krullDimLE_zero hnot_loc hquot_irr

/-- For every commutative ring `R` of Krull dimension at most `0`, the space `prmSet R` of
primary ideals is quasi-sober. -/
theorem quasiSober_prmSet_of_krullDimLE_zero [Ring.KrullDimLE 0 R] :
    QuasiSober (prmSet R) := by
  rw [quasiSober_iff_specRadical_mem]
  intro a hirr
  have : Ring.KrullDimLE 0 (R ⧸ a) :=
    Ring.krullDimLE_iff.mpr
      ((ringKrullDim_quotient_le a).trans (Ring.krullDimLE_iff.mp inferInstance))
  have ha : a.IsPrimary :=
    isPrimary_of_krullDimLE_zero_quotient_of_isIrreducible hirr
  have ha_mem : WithLower.toLower a ∈ prmSet R := mem_prmSet_iff.mpr ha
  rwa [specRadical_eq_self ha_mem]

/-- For every zero-dimensional commutative ring `R`, the space `prmSet R` of primary ideals
is quasi-sober. -/
theorem quasiSober_prmSet_of_ringKrullDim_eq_zero (h : ringKrullDim R = 0) :
    QuasiSober (prmSet R) := by
  have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h.le
  exact quasiSober_prmSet_of_krullDimLE_zero

/-- For every one-dimensional integral domain `R`, the space `prmSet R` of primary ideals is
quasi-sober. -/
theorem quasiSober_prmSet_of_isDomain_of_ringKrullDim_eq_one [IsDomain R]
    (h : ringKrullDim R = 1) : QuasiSober (prmSet R) := by
  rw [quasiSober_iff_specRadical_mem]
  intro a hirr
  by_cases ha_bot : a = ⊥
  · subst ha_bot
    have hbot : WithLower.toLower (⊥ : Ideal R) ∈ prmSet R := Ideal.isPrime_bot.isPrimary
    rwa [specRadical_eq_self hbot]
  · obtain ⟨s, hsa, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha_bot
    have hs_min : ∀ p ∈ minimalPrimes R, s ∉ p := by
      intro p hp hsp
      have hp_bot : p ≤ ⊥ := hp.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le
      have hs_bot : s ∈ (⊥ : Ideal R) := hp_bot hsp
      rw [Submodule.mem_bot] at hs_bot
      exact hs0 hs_bot
    have hpinch : ringKrullDim (R ⧸ Ideal.span ({s} : Set R)) + 1 ≤ 1 :=
      (Ideal.ringKrullDim_quotient_span_singleton_add_one_le_of_forall_minimalPrimes_notMem
        hs_min).trans_eq h
    have hs_le_zero : ringKrullDim (R ⧸ Ideal.span ({s} : Set R)) ≤ 0 := by
      cases hd : ringKrullDim (R ⧸ Ideal.span ({s} : Set R)) with
      | bot => exact bot_le
      | coe d =>
        rw [hd] at hpinch
        cases d with
        | top => exact absurd hpinch (by decide)
        | coe k =>
          norm_cast at hpinch ⊢
          omega
    have ha_le_s : ringKrullDim (R ⧸ a) ≤ ringKrullDim (R ⧸ Ideal.span ({s} : Set R)) := by
      have hinf : Ideal.span ({s} : Set R) ⊓ a = Ideal.span ({s} : Set R) :=
        inf_eq_left.mpr ((Ideal.span_singleton_le_iff_mem a).mpr hsa)
      have hmax := ringKrullDim_quotient_inf (Ideal.span ({s} : Set R)) a
      rw [hinf] at hmax
      exact le_trans (le_max_right _ _) hmax.symm.le
    have : Ring.KrullDimLE 0 (R ⧸ a) := Ring.krullDimLE_iff.mpr (ha_le_s.trans hs_le_zero)
    have ha_prm : a.IsPrimary :=
      isPrimary_of_krullDimLE_zero_quotient_of_isIrreducible hirr
    have ha_mem : WithLower.toLower a ∈ prmSet R := mem_prmSet_iff.mpr ha_prm
    rwa [specRadical_eq_self ha_mem]

/-- If `R` is either a zero-dimensional commutative ring or a one-dimensional integral domain, then
the space `prmSet R` of primary ideals is quasi-sober. -/
theorem quasiSober_prmSet_of_zero_dim_or_one_dim_domain
    (h : ringKrullDim R = 0 ∨ (IsDomain R ∧ ringKrullDim R = 1)) :
    QuasiSober (prmSet R) := by
  rcases h with h0 | ⟨hdom, h1⟩
  · exact quasiSober_prmSet_of_ringKrullDim_eq_zero h0
  · exact @quasiSober_prmSet_of_isDomain_of_ringKrullDim_eq_one R _ hdom h1

end QuotientAndDimOneSobriety

section LocalizationSobriety

variable {R : Type*} [CommRing R]

/-- In a localization `S` of `R` at a submonoid `M`, the extension of any primary ideal `Q` of `R`
disjoint from `M` is primary in `S`. -/
theorem isPrimary_map_localization_of_disjoint {M : Submonoid R} (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] {Q : Ideal R} (hQ : Q.IsPrimary)
    (hM : Disjoint (M : Set R) Q) :
    (Ideal.map (algebraMap R S) Q).IsPrimary := by
  have hunder : (Ideal.map (algebraMap R S) Q).under R = Q :=
    IsLocalization.under_map_of_isPrimary_disjoint M S hQ hM
  rw [Ideal.isPrimary_iff]
  refine ⟨fun htop ↦ hQ.ne_top (by rw [← hunder, htop]; rfl), fun {x y} hxy ↦ ?_⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M x
  obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq M y
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_mem_iff] at hxy
  have hab : a * b ∈ Q := hunder ▸ hxy
  rcases (Ideal.isPrimary_iff.mp hQ).2 hab with ha | ⟨n, hn⟩
  · exact Or.inl (IsLocalization.mk'_mem_iff.mpr (Ideal.mem_map_of_mem _ ha))
  · refine Or.inr ⟨n, ?_⟩
    rw [← IsLocalization.mk'_pow, IsLocalization.mk'_mem_iff]
    exact Ideal.mem_map_of_mem _ hn

/-- Canonical homeomorphism between `prmSet (Localization.AtPrime m)` at a maximal ideal `m`
of `R` and the subspace of primary ideals of `R` contained in `m`. -/
def prmSetLocalizationHomeomorph (m : Ideal R) [m.IsMaximal] :
    prmSet (Localization.AtPrime m) ≃ₜ {q : prmSet R // WithLower.ofLower q.1 ≤ m} where
  toFun q := ⟨⟨WithLower.toLower ((WithLower.ofLower q.1).under R),
    mem_prmSet_iff.mpr <| (mem_prmSet_iff.mp q.2).comap (algebraMap R (Localization.AtPrime m))⟩,
    by
      intro x hx
      by_contra hxm
      have hdisj := (IsLocalization.disjoint_under_iff m.primeCompl (Localization.AtPrime m)
        (WithLower.ofLower q.1)).mpr (mem_prmSet_iff.mp q.2).ne_top
      exact Set.disjoint_left.mp hdisj hxm hx⟩
  invFun q := ⟨WithLower.toLower (Ideal.map (algebraMap R (Localization.AtPrime m))
      (WithLower.ofLower q.1.1)),
    mem_prmSet_iff.mpr <|
      isPrimary_map_localization_of_disjoint (Localization.AtPrime m) (mem_prmSet_iff.mp q.1.2)
        (Set.disjoint_left.mpr fun _ (hxm : _ ∈ m.primeCompl) hxq ↦ hxm (q.2 hxq))⟩
  left_inv q := by
    ext1
    apply WithLower.ofLower.injective
    exact IsLocalization.map_under m.primeCompl (Localization.AtPrime m) (WithLower.ofLower q.1)
  right_inv q := by
    ext1
    ext1
    apply WithLower.ofLower.injective
    exact IsLocalization.under_map_of_isPrimary_disjoint m.primeCompl (Localization.AtPrime m)
      (mem_prmSet_iff.mp q.1.2)
      (Set.disjoint_left.mpr fun _ (hxm : _ ∈ m.primeCompl) hxq ↦ hxm (q.2 hxq))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [Topology.IsLower.topology_eq (WithLower (Ideal R)), Topology.lower,
      continuous_generateFrom_iff]
    rintro _ ⟨b, rfl⟩
    have hpre : (fun q : prmSet (Localization.AtPrime m) ↦
        WithLower.toLower ((WithLower.ofLower q.1).under R)) ⁻¹' (Ici b)ᶜ =
        (((↑) : prmSet (Localization.AtPrime m) → WithLower (Ideal (Localization.AtPrime m))) ⁻¹'
          (Ici (WithLower.toLower
            (Ideal.map (algebraMap R (Localization.AtPrime m)) (WithLower.ofLower b))))ᶜ) := by
      ext q
      simp only [mem_preimage, mem_compl_iff, mem_Ici]
      exact not_congr Ideal.map_le_iff_le_comap.symm
    rw [hpre]
    exact (isClosed_Ici_withLower _).isOpen_compl.preimage continuous_subtype_val
  continuous_invFun := by
    rw [IsInducing.subtypeVal.continuous_iff]
    rw [Topology.IsLower.topology_eq (WithLower (Ideal (Localization.AtPrime m))), Topology.lower,
      continuous_generateFrom_iff]
    rintro _ ⟨b, rfl⟩
    have hpre : (Subtype.val ∘ fun q : {q : prmSet R // WithLower.ofLower q.1 ≤ m} ↦
        (⟨WithLower.toLower (Ideal.map (algebraMap R (Localization.AtPrime m))
            (WithLower.ofLower q.1.1)),
          mem_prmSet_iff.mpr <|
            isPrimary_map_localization_of_disjoint (Localization.AtPrime m)
              (mem_prmSet_iff.mp q.1.2)
              (Set.disjoint_left.mpr fun _ (hxm : _ ∈ m.primeCompl) hxq ↦ hxm (q.2 hxq))⟩ :
          prmSet (Localization.AtPrime m))) ⁻¹' (Ici b)ᶜ =
        ((fun q : {q : prmSet R // WithLower.ofLower q.1 ≤ m} ↦ q.1.1) ⁻¹'
          (Ici (WithLower.toLower ((WithLower.ofLower b).under R)))ᶜ) := by
      ext q
      simp only [comp_apply, mem_preimage, mem_compl_iff, mem_Ici]
      refine not_congr ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · have h1 : (WithLower.ofLower b).under R ≤
            (Ideal.map (algebraMap R (Localization.AtPrime m))
              (WithLower.ofLower q.1.1)).under R :=
          Ideal.comap_mono hle
        rwa [IsLocalization.under_map_of_isPrimary_disjoint m.primeCompl (Localization.AtPrime m)
          (mem_prmSet_iff.mp q.1.2)
          (Set.disjoint_left.mpr fun _ (hxm : _ ∈ m.primeCompl) hxq ↦ hxm (q.2 hxq))] at h1
      · calc WithLower.ofLower b = Ideal.map (algebraMap R (Localization.AtPrime m))
              ((WithLower.ofLower b).under R) :=
            (IsLocalization.map_under m.primeCompl (Localization.AtPrime m) _).symm
          _ ≤ Ideal.map (algebraMap R (Localization.AtPrime m)) (WithLower.ofLower q.1.1) :=
            Ideal.map_mono hle
    rw [hpre]
    exact (isClosed_Ici_withLower _).isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_subtype_val)

@[simp]
theorem prmSetLocalizationHomeomorph_apply (m : Ideal R) [m.IsMaximal]
    (q : prmSet (Localization.AtPrime m)) :
    (prmSetLocalizationHomeomorph m q).1.1 =
      WithLower.toLower ((WithLower.ofLower q.1).under R) :=
  rfl

@[simp]
theorem prmSetLocalizationHomeomorph_symm_apply (m : Ideal R) [m.IsMaximal]
    (q : {q : prmSet R // WithLower.ofLower q.1 ≤ m}) :
    ((prmSetLocalizationHomeomorph m).symm q).1 =
      WithLower.toLower
        (Ideal.map (algebraMap R (Localization.AtPrime m)) (WithLower.ofLower q.1.1)) :=
  rfl

/-- If the space `Ideal.prmSet R` of primary ideals of `R` is quasi-sober, then
`Ideal.prmSet (Localization.AtPrime m)` is quasi-sober for every maximal ideal `m` of `R`. -/
theorem quasiSober_prmSet_localization_atPrime (h : QuasiSober (prmSet R)) (m : Ideal R)
    [m.IsMaximal] : QuasiSober (prmSet (Localization.AtPrime m)) := by
  let Y : Set (prmSet R) := {q : prmSet R | WithLower.ofLower q.1 ≤ m}
  have hY : QuasiSober Y := by
    refine ⟨fun {S} hSirr hScl ↦ ?_⟩
    let Γ : Set (prmSet R) := closure (((↑) : Y → prmSet R) '' S)
    have hΓirr : IsIrreducible Γ :=
      (hSirr.image _ continuous_subtype_val.continuousOn).closure
    obtain ⟨a₀, ha₀⟩ := @QuasiSober.sober _ _ h _ hΓirr isClosed_closure
    obtain ⟨s₀, hs₀⟩ := hSirr.nonempty
    have hs₀_mem : (s₀ : prmSet R) ∈ closure ({a₀} : Set (prmSet R)) := by
      rw [ha₀.def]
      exact subset_closure ⟨s₀, hs₀, rfl⟩
    have ha₀_le : WithLower.ofLower a₀.1 ≤ WithLower.ofLower s₀.1.1 :=
      withLower_specializes_iff.mp
        ((subtype_specializes_iff a₀ s₀.1).mp (specializes_iff_mem_closure.mpr hs₀_mem))
    let g : Y := ⟨a₀, ha₀_le.trans s₀.2⟩
    refine ⟨g, isGenericPoint_def.mpr ?_⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton, ha₀.def,
      ← IsInducing.subtypeVal.closure_eq_preimage_closure_image, hScl.closure_eq]
  exact (prmSetLocalizationHomeomorph m).isClosedEmbedding.quasiSober

end LocalizationSobriety

section NoetherianLocalAndDimension

private lemma isDomain_of_bot_isPrime {A : Type*} [CommRing A] (hbot : (⊥ : Ideal A).IsPrime) :
    IsDomain A := by
  have hnt : Nontrivial A :=
    nontrivial_of_ne 0 1 fun h01 ↦
      hbot.ne_top ((Ideal.eq_top_iff_one ⊥).mpr (h01 ▸ (⊥ : Ideal A).zero_mem))
  have hnz : NoZeroDivisors A :=
    ⟨fun {a b} hab ↦
      (hbot.mem_or_mem (hab.symm ▸ (⊥ : Ideal A).zero_mem)).imp
        (fun ha ↦ by rwa [Submodule.mem_bot] at ha)
        (fun hb ↦ by rwa [Submodule.mem_bot] at hb)⟩
  exact {}

/-- Over a Noetherian local commutative ring `R`, the space `Ideal.prmSet R` of primary ideals is
quasi-sober if and only if every proper ideal of `R` is primary (`prmSet R = prpSet R`). -/
theorem quasiSober_prmSet_iff_eq_prpSet {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : QuasiSober (prmSet R) ↔ prmSet R = prpSet R := by
  constructor
  · intro hsober
    refine Subset.antisymm (fun I hI ↦ (mem_prmSet_iff.mp hI).ne_top) fun I hI ↦ ?_
    let i : Ideal R := WithLower.ofLower I
    have hi : i ≠ ⊤ := mem_prpSet_iff.mp hI
    let n : Ideal R := IsLocalRing.maximalIdeal R
    let Z : Set (WithLower (Ideal R)) := Set.range fun k : ℕ ↦ WithLower.toLower (n ^ (k + 1) ⊔ i)
    have hZ_sub : Z ⊆ prmSet R := by
      rintro _ ⟨k, rfl⟩
      rw [mem_prmSet_iff]
      have hrad : (n ^ (k + 1) ⊔ i).radical = n := by
        refine le_antisymm ?_ fun x hxn ↦ ⟨k + 1, Ideal.mem_sup_left (Ideal.pow_mem_pow hxn _)⟩
        rw [(IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical_le_iff]
        exact sup_le (Ideal.pow_le_self (Nat.succ_ne_zero k)) (IsLocalRing.le_maximalIdeal hi)
      refine Ideal.isPrimary_of_isMaximal_radical ?_
      change (n ^ (k + 1) ⊔ i).radical.IsMaximal
      rw [hrad]
      exact IsLocalRing.maximalIdeal.isMaximal R
    have hZ_ne : Z.Nonempty := ⟨WithLower.toLower (n ^ 1 ⊔ i), 0, rfl⟩
    have hZ_chain : IsChain (· ⤳ ·) Z := by
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _
      rcases le_total k₁ k₂ with hle | hle
      · right
        change WithLower.toLower (n ^ (k₂ + 1) ⊔ i) ⤳ WithLower.toLower (n ^ (k₁ + 1) ⊔ i)
        rw [withLower_specializes_iff]
        exact sup_le_sup_right (Ideal.pow_le_pow_right (Nat.succ_le_succ hle)) i
      · left
        change WithLower.toLower (n ^ (k₁ + 1) ⊔ i) ⤳ WithLower.toLower (n ^ (k₂ + 1) ⊔ i)
        rw [withLower_specializes_iff]
        exact sup_le_sup_right (Ideal.pow_le_pow_right (Nat.succ_le_succ hle)) i
    have hiInf : (⨅ k : ℕ, (n ^ (k + 1) ⊔ i)) = i := by
      refine le_antisymm (fun x hx ↦ ?_) (le_iInf fun _ ↦ le_sup_right)
      have : Nontrivial (R ⧸ i) := Ideal.Quotient.nontrivial_iff.mpr hi
      have : IsLocalRing (R ⧸ i) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk i) Ideal.Quotient.mk_surjective
      let nbar : Ideal (R ⧸ i) := Ideal.map (Ideal.Quotient.mk i) n
      have hnbar_ne : nbar ≠ ⊤ := by
        intro htop
        have hcomap : Ideal.comap (Ideal.Quotient.mk i) nbar = n := by
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
            sup_eq_left.mpr (IsLocalRing.le_maximalIdeal hi)]
        have hn_top : n = ⊤ := by rw [← hcomap, htop, Ideal.comap_top]
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hn_top
      have hkrull := Ideal.iInf_pow_eq_bot_of_isLocalRing nbar hnbar_ne
      have hxbar : Ideal.Quotient.mk i x ∈ ⨅ m : ℕ, nbar ^ m := by
        rw [Ideal.mem_iInf]
        intro m
        cases m with
        | zero => simp [Ideal.one_eq_top]
        | succ k =>
          have hxk : x ∈ n ^ (k + 1) ⊔ i := (Ideal.mem_iInf.mp hx) k
          have hmap : Ideal.Quotient.mk i x ∈
              Ideal.map (Ideal.Quotient.mk i) (n ^ (k + 1) ⊔ i) :=
            Ideal.mem_map_of_mem _ hxk
          have hi_map : Ideal.map (Ideal.Quotient.mk i) i = ⊥ := by
            rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
          rwa [Ideal.map_sup, Ideal.map_pow, hi_map, sup_bot_eq] at hmap
      rw [hkrull, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hxbar
      exact hxbar
    have hglb : IsSpecGLB Z (WithLower.toLower i) := by
      rw [isSpecGLB_iff]
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rintro _ ⟨k, rfl⟩
        rw [withLower_specializes_iff]
        exact le_sup_right
      · rw [withLower_specializes_iff, ← hiInf]
        refine le_iInf fun k ↦ ?_
        exact withLower_specializes_iff.mp (hu _ ⟨k, rfl⟩)
    exact spectralSpace_mem_of_isSpecGLB_of_isChain_of_quasiSober hZ_sub hZ_ne hZ_chain hsober hglb
  · intro heq
    rw [heq]
    exact quasiSober_prpSet

private lemma mem_span_singleton_mul_iff {A : Type*} [CommRing A] (y : A) (p : Ideal A) (z : A) :
    z ∈ Ideal.span ({y} : Set A) * p ↔ ∃ x ∈ p, z = y * x := by
  constructor
  · intro hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      exact ⟨r * b, p.mul_mem_left r hb, by ring⟩
    · rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
      exact ⟨x₁ + x₂, p.add_mem hx₁ hx₂, by ring⟩
  · rintro ⟨x, hx, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) hx

private lemma eq_bot_of_lt_maximalIdeal_of_prmSet_eq_prpSet {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (hA : prmSet A = prpSet A) {p : Ideal A}
    (hp : p.IsPrime) (hp_lt : p < IsLocalRing.maximalIdeal A) : p = ⊥ := by
  let m : Ideal A := IsLocalRing.maximalIdeal A
  have hnot_le : ¬ m ≤ p := not_le_of_gt hp_lt
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨y, hym, hynot_p⟩ := hnot_le
  have hbot_prm : (⊥ : Ideal A).IsPrimary := by
    have hmem : WithLower.toLower (⊥ : Ideal A) ∈ prpSet A := bot_ne_top
    rw [← hA, mem_prmSet_iff] at hmem
    exact hmem
  have hy_reg : ∀ z : A, z * y = 0 → z = 0 := by
    intro z hzy
    rcases (Ideal.isPrimary_iff.mp hbot_prm).2 (hzy.symm ▸ (⊥ : Ideal A).zero_mem) with hz | ⟨k, hk⟩
    · rwa [Submodule.mem_bot] at hz
    · rw [Submodule.mem_bot] at hk
      cases k with
      | zero => exact absurd (pow_zero y ▸ hk) one_ne_zero
      | succ k => exact (hynot_p (hp.mem_of_pow_mem (k + 1) (hk ▸ p.zero_mem))).elim
  let I : Ideal A := Ideal.span ({y} : Set A) * p
  have hI_le_m : I ≤ m :=
    Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem m).mpr hym)
  have hI_ne_top : I ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_unique (htop ▸ hI_le_m))
  have hI_prm : I.IsPrimary := by
    have hmem : WithLower.toLower I ∈ prpSet A := hI_ne_top
    rw [← hA, mem_prmSet_iff] at hmem
    exact hmem
  have hy_not_rad : y ∉ I.radical := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      rw [pow_zero] at hk
      exact hI_ne_top ((Ideal.eq_top_iff_one I).mpr hk)
    | succ j =>
      obtain ⟨w, hwp, hyw⟩ := (mem_span_singleton_mul_iff y p (y ^ (j + 1))).mp hk
      have hsub : (y ^ j - w) * y = 0 := by
        calc (y ^ j - w) * y = y ^ (j + 1) - y * w := by ring
          _ = 0 := sub_eq_zero.mpr hyw
      have hyj : y ^ j = w := sub_eq_zero.mp (hy_reg _ hsub)
      have hyjp : y ^ j ∈ p := hyj ▸ hwp
      cases j with
      | zero =>
        rw [pow_zero] at hyjp
        exact hp.ne_top ((Ideal.eq_top_iff_one p).mpr hyjp)
      | succ j =>
        exact hynot_p (hp.mem_of_pow_mem (j + 1) hyjp)
  have hp_le_smul : p ≤ m • p := by
    intro x hxp
    have hxy : x * y ∈ I := by
      rw [mul_comm]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) hxp
    have hxI : x ∈ I := ((Ideal.isPrimary_iff.mp hI_prm).2 hxy).resolve_right hy_not_rad
    have hI_le : I ≤ m • p := by
      rw [smul_eq_mul]
      exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem m).mpr hym)
    exact hI_le hxI
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson m p (IsNoetherian.noetherian p) hp_le_smul
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).symm.le

private lemma ringKrullDim_le_one_of_prmSet_eq_prpSet {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (hA : prmSet A = prpSet A) :
    ringKrullDim A ≤ 1 := by
  rw [ringKrullDim, Order.krullDim_le_one_iff]
  intro q
  by_cases hqm : q.asIdeal = IsLocalRing.maximalIdeal A
  · right
    intro y _
    change y.asIdeal ≤ q.asIdeal
    rw [hqm]
    exact IsLocalRing.le_maximalIdeal y.isPrime.ne_top
  · left
    have hq_lt : q.asIdeal < IsLocalRing.maximalIdeal A :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal q.isPrime.ne_top) hqm
    have hq_bot : q.asIdeal = ⊥ :=
      eq_bot_of_lt_maximalIdeal_of_prmSet_eq_prpSet hA q.isPrime hq_lt
    intro y _
    change q.asIdeal ≤ y.asIdeal
    rw [hq_bot]
    exact bot_le

/-- If `R` is a Noetherian commutative ring such that `Ideal.prmSet R` is quasi-sober, then
`ringKrullDim R ≤ 1`. -/
theorem ringKrullDim_le_one_of_quasiSober_prmSet {R : Type*} [CommRing R] [IsNoetherianRing R]
    (h : QuasiSober (prmSet R)) : ringKrullDim R ≤ 1 := by
  rw [ringKrullDim_eq_iSup_localization_maximal R]
  refine iSup₂_le fun m hm ↦ ?_
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
  have hsober_m : QuasiSober (prmSet (Localization.AtPrime m)) :=
    quasiSober_prmSet_localization_atPrime h m
  exact ringKrullDim_le_one_of_prmSet_eq_prpSet (quasiSober_prmSet_iff_eq_prpSet.mp hsober_m)

/-- A one-dimensional Noetherian local commutative ring whose space `Ideal.prmSet R` of primary
ideals is quasi-sober is an integral domain. -/
theorem isDomain_of_quasiSober_prmSet_of_isLocalRing {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdim : ringKrullDim R = 1)
    (h : QuasiSober (prmSet R)) : IsDomain R := by
  have hprp : prmSet R = prpSet R := quasiSober_prmSet_iff_eq_prpSet.mp h
  have h1le : 1 ≤ Order.krullDim (PrimeSpectrum R) := hdim.symm.le
  obtain ⟨p₀, p₁, hp_lt⟩ := Order.one_le_krullDim_iff.mp h1le
  have hp₀_lt_m : p₀.asIdeal < IsLocalRing.maximalIdeal R :=
    lt_of_lt_of_le hp_lt (IsLocalRing.le_maximalIdeal p₁.isPrime.ne_top)
  have hp₀_bot : p₀.asIdeal = ⊥ :=
    eq_bot_of_lt_maximalIdeal_of_prmSet_eq_prpSet hprp p₀.isPrime hp₀_lt_m
  exact isDomain_of_bot_isPrime (hp₀_bot ▸ p₀.isPrime)

/-- A one-dimensional Noetherian commutative ring with a unique minimal prime ideal whose space
`Ideal.prmSet R` of primary ideals is quasi-sober is an integral domain. -/
theorem isDomain_of_quasiSober_prmSet_of_existsUnique_minimalPrimes {R : Type*} [CommRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) (hmin : ∃! p : Ideal R, p ∈ minimalPrimes R)
    (h : QuasiSober (prmSet R)) : IsDomain R := by
  obtain ⟨p, hp, hp_uniq⟩ := hmin
  have hp_prime : p.IsPrime := hp.1.1
  have hp_le_all : ∀ q : Ideal R, q.IsPrime → p ≤ q := by
    intro q hq
    obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le (J := q) bot_le
    exact (hp_uniq r hr) ▸ hrq
  have hp_not_max : ¬ p.IsMaximal := by
    intro hp_max
    have : Subsingleton (PrimeSpectrum R) :=
      ⟨fun q₁ q₂ ↦ PrimeSpectrum.ext <|
        (hp_max.eq_of_le q₁.isPrime.ne_top (hp_le_all q₁.asIdeal q₁.isPrime)).symm.trans
          (hp_max.eq_of_le q₂.isPrime.ne_top (hp_le_all q₂.asIdeal q₂.isPrime))⟩
    have hle0 : ringKrullDim R ≤ 0 := Order.krullDim_nonpos_of_subsingleton
    rw [hdim] at hle0
    exact absurd hle0 (by decide)
  have hp_eq_bot : p = ⊥ := by
    refine le_antisymm (fun x hxp ↦ ?_) bot_le
    rw [Submodule.mem_bot]
    let ann : Ideal R := Submodule.colon (⊥ : Ideal R) ({x} : Set R)
    have hann_top : ann = ⊤ := by
      by_contra hann_ne
      obtain ⟨m, hm, hann_m⟩ := Ideal.exists_le_maximal ann hann_ne
      have hp_le_m : p ≤ m := hp_le_all m hm.isPrime
      have hp_lt_m : p < m := lt_of_le_of_ne hp_le_m fun heq ↦ hp_not_max (heq ▸ hm)
      have : IsNoetherianRing (Localization.AtPrime m) :=
        IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
      have hdim_m_le : ringKrullDim (Localization.AtPrime m) ≤ 1 := by
        rw [← hdim, ringKrullDim_eq_iSup_localization_maximal R]
        exact le_iSup₂ (f := fun (m : Ideal R) (_ : m.IsMaximal) ↦
          ringKrullDim (Localization.AtPrime m)) m hm
      have hdim_m_ge : 1 ≤ ringKrullDim (Localization.AtPrime m) := by
        let e := (IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime m) m).symm
        let z₀ : Set.Iic (⟨m, hm.isPrime⟩ : PrimeSpectrum R) := ⟨⟨p, hp_prime⟩, hp_le_m⟩
        let z₁ : Set.Iic (⟨m, hm.isPrime⟩ : PrimeSpectrum R) :=
          ⟨⟨m, hm.isPrime⟩, Set.mem_Iic.mpr le_rfl⟩
        have hz_lt : e z₀ < e z₁ := e.lt_iff_lt.mpr hp_lt_m
        exact Order.one_le_krullDim_iff.mpr ⟨e z₀, e z₁, hz_lt⟩
      have hdim_m : ringKrullDim (Localization.AtPrime m) = 1 :=
        le_antisymm hdim_m_le hdim_m_ge
      have hdom_m : IsDomain (Localization.AtPrime m) :=
        isDomain_of_quasiSober_prmSet_of_isLocalRing hdim_m
          (quasiSober_prmSet_localization_atPrime h m)
      have hbot_comap_prime :
          ((⊥ : Ideal (Localization.AtPrime m)).comap
            (algebraMap R (Localization.AtPrime m))).IsPrime :=
        Ideal.isPrime_bot.comap (algebraMap R (Localization.AtPrime m))
      have hx_mem_bot : algebraMap R (Localization.AtPrime m) x ∈
          (⊥ : Ideal (Localization.AtPrime m)) :=
        hp_le_all _ hbot_comap_prime hxp
      rw [Submodule.mem_bot] at hx_mem_bot
      obtain ⟨⟨s, hsm⟩, hsx⟩ :=
        (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) x).mp hx_mem_bot
      have hs_ann : s ∈ ann := by
        change s ∈ Submodule.colon (⊥ : Ideal R) ({x} : Set R)
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
        exact hsx
      exact hsm (hann_m hs_ann)
    have h1 : (1 : R) ∈ ann := hann_top ▸ Submodule.mem_top
    change (1 : R) ∈ Submodule.colon (⊥ : Ideal R) ({x} : Set R) at h1
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul] at h1
    exact h1
  exact isDomain_of_bot_isPrime (hp_eq_bot ▸ hp_prime)

end NoetherianLocalAndDimension

section DirectProductClassification

private lemma sum_single_one {n : ℕ} (S : Fin n → Type u) [∀ i, CommRing (S i)] :
    (∑ i : Fin n, Pi.single i (1 : S i)) = 1 := by
  ext k
  simp [Finset.sum_apply]

private lemma single_one_mul_self {n : ℕ} (S : Fin n → Type u) [∀ i, CommRing (S i)]
    (i : Fin n) :
    Pi.single i (1 : S i) * Pi.single i (1 : S i) = Pi.single i (1 : S i) := by
  ext k
  by_cases hik : k = i
  · subst hik
    simp
  · simp [Pi.single_eq_of_ne hik]

private lemma single_one_mul_of_ne {n : ℕ} (S : Fin n → Type u) [∀ i, CommRing (S i)]
    {i j : Fin n} (hij : i ≠ j) :
    Pi.single i (1 : S i) * Pi.single j (1 : S j) = 0 := by
  ext k
  by_cases hik : k = i
  · subst hik
    simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne hik]

/-- In a finite direct product `∀ i : Fin n, S i` of commutative rings, every primary ideal omits
the `i`-th basis idempotent `Pi.single i 1` for a unique index `i : Fin n`. -/
theorem existsUnique_single_one_notMem_of_isPrimary {n : ℕ} {S : Fin n → Type u}
    [∀ i, CommRing (S i)] {Q : Ideal (∀ i, S i)} (hQ : Q.IsPrimary) :
    ∃! i : Fin n, Pi.single i (1 : S i) ∉ Q := by
  have hex : ∃ i : Fin n, Pi.single i (1 : S i) ∉ Q := by
    by_contra! hall
    have h1 : (1 : ∀ i, S i) ∈ Q := by
      rw [← sum_single_one S]
      exact Q.sum_mem fun i _ ↦ hall i
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  have hprod : Pi.single j (1 : S j) * Pi.single i (1 : S i) = 0 :=
    single_one_mul_of_ne S hji
  rcases (Ideal.isPrimary_iff.mp hQ).2 (hprod.symm ▸ Q.zero_mem) with hjQ | ⟨m, hm⟩
  · exact hj hjQ
  · cases m with
    | zero =>
      rw [pow_zero] at hm
      exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr hm)
    | succ m =>
      have hpow : ∀ k : ℕ, Pi.single i (1 : S i) ^ (k + 1) = Pi.single i (1 : S i) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, single_one_mul_self]
      rw [hpow m] at hm
      exact hi hm

/-- In a finite direct product `∀ i : Fin n, S i` of commutative rings, if a primary ideal `Q`
omits `Pi.single i 1`, then `Q` contains the kernel of the `i`-th coordinate projection. -/
theorem ker_evalRingHom_le_of_single_one_notMem {n : ℕ} {S : Fin n → Type u} [∀ i, CommRing (S i)]
    {Q : Ideal (∀ i, S i)} (hQ : Q.IsPrimary) {i : Fin n}
    (hi : Pi.single i (1 : S i) ∉ Q) :
    RingHom.ker (Pi.evalRingHom S i) ≤ Q := by
  have huniq := existsUnique_single_one_notMem_of_isPrimary hQ
  intro y hy
  rw [RingHom.mem_ker, Pi.evalRingHom_apply] at hy
  have hy_sum : y = ∑ j : Fin n, y * Pi.single j (1 : S j) := by
    rw [← Finset.mul_sum, sum_single_one, mul_one]
  rw [hy_sum]
  refine Q.sum_mem fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    have hyi : y * Pi.single j (1 : S j) = 0 := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp [hy]
      · simp [Pi.single_eq_of_ne hkj]
    rw [hyi]
    exact Q.zero_mem
  · have hjQ : Pi.single j (1 : S j) ∈ Q := by
      by_contra hjnot
      exact hji (huniq.unique hjnot hi)
    exact Q.mul_mem_left y hjQ

/-- Canonical homeomorphism between the space of primary ideals of a finite direct product
`∀ i : Fin n, S i` and the disjoint union `Σ i : Fin n, Ideal.prmSet (S i)`. -/
noncomputable def prmSetPiHomeomorphSigma (n : ℕ) (S : Fin n → Type u) [∀ i, CommRing (S i)] :
    prmSet (∀ i, S i) ≃ₜ Σ i, prmSet (S i) where
  toFun q :=
    let i := (existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)).choose
    let hi := (existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)).choose_spec.1
    ⟨i, ⟨WithLower.toLower (Ideal.map (Pi.evalRingHom S i) (WithLower.ofLower q.1)),
      mem_prmSet_iff.mpr <|
        isPrimary_map_of_surjective (mem_prmSet_iff.mp q.2)
          (fun x ↦ ⟨Pi.single i x, Pi.single_eq_same i x⟩)
          (ker_evalRingHom_le_of_single_one_notMem (mem_prmSet_iff.mp q.2) hi)⟩⟩
  invFun x :=
    ⟨WithLower.toLower (Ideal.comap (Pi.evalRingHom S x.1) (WithLower.ofLower x.2.1)),
      mem_prmSet_iff.mpr <| (mem_prmSet_iff.mp x.2.2).comap (Pi.evalRingHom S x.1)⟩
  left_inv q := by
    ext1
    apply WithLower.ofLower.injective
    let i := (existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)).choose
    let hi := (existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)).choose_spec.1
    change Ideal.comap (Pi.evalRingHom S i)
      (Ideal.map (Pi.evalRingHom S i) (WithLower.ofLower q.1)) = WithLower.ofLower q.1
    rw [Ideal.comap_map_of_surjective _ (fun x ↦ ⟨Pi.single i x, Pi.single_eq_same i x⟩),
      ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (ker_evalRingHom_le_of_single_one_notMem (mem_prmSet_iff.mp q.2) hi)]
  right_inv := by
    rintro ⟨i, q⟩
    have hi_not : Pi.single i (1 : S i) ∉
        Ideal.comap (Pi.evalRingHom S i) (WithLower.ofLower q.1) := by
      rw [Ideal.mem_comap, Pi.evalRingHom_apply, Pi.single_eq_same]
      exact fun h1 ↦ (mem_prmSet_iff.mp q.2).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hQ : (Ideal.comap (Pi.evalRingHom S i) (WithLower.ofLower q.1)).IsPrimary :=
      (mem_prmSet_iff.mp q.2).comap (Pi.evalRingHom S i)
    have hi_eq : (existsUnique_single_one_notMem_of_isPrimary hQ).choose = i :=
      (existsUnique_single_one_notMem_of_isPrimary hQ).unique
        (existsUnique_single_one_notMem_of_isPrimary hQ).choose_spec.1 hi_not
    have hgen : ∀ (k : Fin n) (hk : Pi.single k (1 : S k) ∉
        Ideal.comap (Pi.evalRingHom S i) (WithLower.ofLower q.1)), k = i →
        (⟨k, ⟨WithLower.toLower (Ideal.map (Pi.evalRingHom S k)
            (Ideal.comap (Pi.evalRingHom S i) (WithLower.ofLower q.1))),
          mem_prmSet_iff.mpr <|
            isPrimary_map_of_surjective hQ (fun x ↦ ⟨Pi.single k x, Pi.single_eq_same k x⟩)
              (ker_evalRingHom_le_of_single_one_notMem hQ hk)⟩⟩ : Σ m, prmSet (S m)) =
          ⟨i, q⟩ := by
      rintro k _ rfl
      congr 1
      ext1
      apply WithLower.ofLower.injective
      exact Ideal.map_comap_of_surjective (Pi.evalRingHom S k)
        (fun x ↦ ⟨Pi.single k x, Pi.single_eq_same k x⟩) _
    exact hgen _ (existsUnique_single_one_notMem_of_isPrimary hQ).choose_spec.1 hi_eq
  continuous_toFun := by
    have hmap_cont : ∀ i : Fin n,
        Continuous (fun I : WithLower (Ideal (∀ j, S j)) ↦
          WithLower.toLower (Ideal.map (Pi.evalRingHom S i) (WithLower.ofLower I))) := by
      intro i
      rw [Topology.IsLower.topology_eq (WithLower (Ideal (S i))), Topology.lower,
        continuous_generateFrom_iff]
      rintro _ ⟨b, rfl⟩
      have hpre : (fun I : WithLower (Ideal (∀ j, S j)) ↦
          WithLower.toLower (Ideal.map (Pi.evalRingHom S i) (WithLower.ofLower I))) ⁻¹' (Ici b)ᶜ =
          (Ici (WithLower.toLower
            (Ideal.span (Pi.single i '' ((WithLower.ofLower b : Ideal (S i)) : Set (S i))))))ᶜ := by
        ext I
        simp only [mem_preimage, mem_compl_iff, mem_Ici]
        refine not_congr ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
        · change Ideal.span _ ≤ WithLower.ofLower I
          rw [Ideal.span_le]
          rintro _ ⟨x, hxb, rfl⟩
          have hx_map : x ∈ Ideal.map (Pi.evalRingHom S i) (WithLower.ofLower I) := hle hxb
          obtain ⟨y, hyI, rfl⟩ :=
            (Ideal.mem_map_iff_of_surjective _
              (fun z ↦ ⟨Pi.single i z, Pi.single_eq_same i z⟩)).mp hx_map
          have hsingle : Pi.single i (Pi.evalRingHom S i y) = y * Pi.single i (1 : S i) := by
            ext k
            by_cases hki : k = i
            · subst hki
              simp
            · simp [Pi.single_eq_of_ne hki]
          rw [hsingle]
          exact (WithLower.ofLower I).mul_mem_right _ hyI
        · intro x hxb
          have hsingle : Pi.single i x ∈ WithLower.ofLower I :=
            hle (Ideal.subset_span ⟨x, hxb, rfl⟩)
          have heval : Pi.evalRingHom S i (Pi.single i x) = x := Pi.single_eq_same i x
          exact heval ▸ Ideal.mem_map_of_mem (Pi.evalRingHom S i) hsingle
      rw [hpre]
      exact (isClosed_Ici_withLower _).isOpen_compl
    rw [continuous_def]
    intro U hUo
    rw [isOpen_sigma_iff] at hUo
    choose V hVo hVeq using fun i ↦ isOpen_induced_iff.mp (hUo i)
    have hpre_eq : (fun q : prmSet (∀ j, S j) ↦
        (⟨(existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)).choose,
          ⟨WithLower.toLower (Ideal.map
              (Pi.evalRingHom S
                (existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)).choose)
              (WithLower.ofLower q.1)),
            mem_prmSet_iff.mpr <|
              isPrimary_map_of_surjective (mem_prmSet_iff.mp q.2)
                (fun x ↦ ⟨Pi.single _ x, Pi.single_eq_same _ x⟩)
                (ker_evalRingHom_le_of_single_one_notMem (mem_prmSet_iff.mp q.2)
                  (existsUnique_single_one_notMem_of_isPrimary
                    (mem_prmSet_iff.mp q.2)).choose_spec.1)⟩⟩ : Σ i, prmSet (S i))) ⁻¹' U =
        ⋃ i : Fin n,
          (((↑) : prmSet (∀ j, S j) → WithLower (Ideal (∀ j, S j))) ⁻¹'
            ({I | Pi.single i (1 : S i) ∉ WithLower.ofLower I} ∩
              (fun I ↦ WithLower.toLower
                (Ideal.map (Pi.evalRingHom S i) (WithLower.ofLower I))) ⁻¹' V i)) := by
      ext q
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      let huniq := existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)
      constructor
      · intro hqU
        refine ⟨huniq.choose, huniq.choose_spec.1, ?_⟩
        have hmem_pre : (⟨WithLower.toLower
            (Ideal.map (Pi.evalRingHom S huniq.choose) (WithLower.ofLower q.1)),
            mem_prmSet_iff.mpr <|
              isPrimary_map_of_surjective (mem_prmSet_iff.mp q.2)
                (fun x ↦ ⟨Pi.single _ x, Pi.single_eq_same _ x⟩)
                (ker_evalRingHom_le_of_single_one_notMem (mem_prmSet_iff.mp q.2)
                  huniq.choose_spec.1)⟩ :
            prmSet (S huniq.choose)) ∈ Sigma.mk huniq.choose ⁻¹' U := hqU
        rw [← hVeq huniq.choose] at hmem_pre
        exact hmem_pre
      · rintro ⟨i, hi_not, hVi⟩
        have hi_eq : huniq.choose = i := huniq.unique huniq.choose_spec.1 hi_not
        cases hi_eq
        have hmem_pre : (⟨WithLower.toLower
            (Ideal.map (Pi.evalRingHom S huniq.choose) (WithLower.ofLower q.1)),
            mem_prmSet_iff.mpr <|
              isPrimary_map_of_surjective (mem_prmSet_iff.mp q.2)
                (fun x ↦ ⟨Pi.single _ x, Pi.single_eq_same _ x⟩)
                (ker_evalRingHom_le_of_single_one_notMem (mem_prmSet_iff.mp q.2)
                  huniq.choose_spec.1)⟩ :
            prmSet (S huniq.choose)) ∈ Subtype.val ⁻¹' V huniq.choose := hVi
        rw [hVeq huniq.choose] at hmem_pre
        exact hmem_pre
    rw [hpre_eq]
    exact isOpen_iUnion fun i ↦
      ((isOpen_notMem_withLower _).inter ((hVo i).preimage (hmap_cont i))).preimage
        continuous_subtype_val
  continuous_invFun := by
    rw [continuous_sigma_iff]
    intro i
    rw [IsInducing.subtypeVal.continuous_iff]
    rw [Topology.IsLower.topology_eq (WithLower (Ideal (∀ j, S j))), Topology.lower,
      continuous_generateFrom_iff]
    rintro _ ⟨b, rfl⟩
    have hpre : (Subtype.val ∘ fun q : prmSet (S i) ↦
        (⟨WithLower.toLower (Ideal.comap (Pi.evalRingHom S i) (WithLower.ofLower q.1)),
          mem_prmSet_iff.mpr <| (mem_prmSet_iff.mp q.2).comap (Pi.evalRingHom S i)⟩ :
          prmSet (∀ j, S j))) ⁻¹' (Ici b)ᶜ =
        (((↑) : prmSet (S i) → WithLower (Ideal (S i))) ⁻¹'
          (Ici (WithLower.toLower (Ideal.map (Pi.evalRingHom S i) (WithLower.ofLower b))))ᶜ) := by
      ext q
      simp only [comp_apply, mem_preimage, mem_compl_iff, mem_Ici]
      exact not_congr Ideal.map_le_iff_le_comap.symm
    rw [hpre]
    exact (isClosed_Ici_withLower _).isOpen_compl.preimage continuous_subtype_val

/-- For a primary ideal `q` of `∀ i : Fin n, S i`, the component index
`(prmSetPiHomeomorphSigma n S q).1` is the unique coordinate whose basis idempotent
`Pi.single i 1` does not belong to `q`. -/
theorem prmSetPiHomeomorphSigma_fst_notMem (n : ℕ) (S : Fin n → Type u) [∀ i, CommRing (S i)]
    (q : prmSet (∀ i, S i)) :
    Pi.single (prmSetPiHomeomorphSigma n S q).1 (1 : S (prmSetPiHomeomorphSigma n S q).1) ∉
      WithLower.ofLower q.1 :=
  (existsUnique_single_one_notMem_of_isPrimary (mem_prmSet_iff.mp q.2)).choose_spec.1

@[simp]
theorem prmSetPiHomeomorphSigma_snd_apply (n : ℕ) (S : Fin n → Type u) [∀ i, CommRing (S i)]
    (q : prmSet (∀ i, S i)) :
    (prmSetPiHomeomorphSigma n S q).2.1 =
      WithLower.toLower
        (Ideal.map (Pi.evalRingHom S (prmSetPiHomeomorphSigma n S q).1)
          (WithLower.ofLower q.1)) :=
  rfl

@[simp]
theorem prmSetPiHomeomorphSigma_symm_apply (n : ℕ) (S : Fin n → Type u) [∀ i, CommRing (S i)]
    (x : Σ i, prmSet (S i)) :
    ((prmSetPiHomeomorphSigma n S).symm x).1 =
      WithLower.toLower (Ideal.comap (Pi.evalRingHom S x.1) (WithLower.ofLower x.2.1)) :=
  rfl

private lemma continuous_prmSet_comap_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) :
    Continuous (fun q : prmSet R₁ ↦
      (⟨WithLower.toLower ((WithLower.ofLower q.1).comap e.symm.toRingHom),
        mem_prmSet_iff.mpr <| (mem_prmSet_iff.mp q.2).comap e.symm.toRingHom⟩ : prmSet R₂)) := by
  refine Continuous.subtype_mk ?_ _
  rw [Topology.IsLower.topology_eq (WithLower (Ideal R₂)), Topology.lower,
    continuous_generateFrom_iff]
  rintro _ ⟨b, rfl⟩
  have hpre : (fun q : prmSet R₁ ↦
      WithLower.toLower ((WithLower.ofLower q.1).comap e.symm.toRingHom)) ⁻¹' (Ici b)ᶜ =
      (((↑) : prmSet R₁ → WithLower (Ideal R₁)) ⁻¹'
        (Ici (WithLower.toLower ((WithLower.ofLower b).comap e.toRingHom)))ᶜ) := by
    ext q
    simp only [mem_preimage, mem_compl_iff, mem_Ici]
    change ¬ (WithLower.ofLower b ≤ (WithLower.ofLower q.1).comap e.symm.toRingHom) ↔
      ¬ ((WithLower.ofLower b).comap e.toRingHom ≤ WithLower.ofLower q.1)
    refine not_congr ⟨fun hle x hx ↦ ?_, fun hle x hx ↦ ?_⟩
    · rw [Ideal.mem_comap] at hx
      have h2 : e x ∈ (WithLower.ofLower q.1).comap e.symm.toRingHom := hle hx
      rw [Ideal.mem_comap] at h2
      simpa using h2
    · rw [Ideal.mem_comap]
      apply hle
      rw [Ideal.mem_comap]
      simpa using hx
  rw [hpre]
  exact (isClosed_Ici_withLower _).isOpen_compl.preimage continuous_subtype_val

private def prmSetHomeomorphOfRingEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) : prmSet R₁ ≃ₜ prmSet R₂ where
  toFun q := ⟨WithLower.toLower ((WithLower.ofLower q.1).comap e.symm.toRingHom),
    mem_prmSet_iff.mpr <| (mem_prmSet_iff.mp q.2).comap e.symm.toRingHom⟩
  invFun q := ⟨WithLower.toLower ((WithLower.ofLower q.1).comap e.toRingHom),
    mem_prmSet_iff.mpr <| (mem_prmSet_iff.mp q.2).comap e.toRingHom⟩
  left_inv q := by
    ext1
    apply WithLower.ofLower.injective
    ext x
    change x ∈ Ideal.comap e.toRingHom (Ideal.comap e.symm.toRingHom (WithLower.ofLower q.1)) ↔
      x ∈ WithLower.ofLower q.1
    rw [Ideal.mem_comap, Ideal.mem_comap]
    simp
  right_inv q := by
    ext1
    apply WithLower.ofLower.injective
    ext x
    change x ∈ Ideal.comap e.symm.toRingHom (Ideal.comap e.toRingHom (WithLower.ofLower q.1)) ↔
      x ∈ WithLower.ofLower q.1
    rw [Ideal.mem_comap, Ideal.mem_comap]
    simp
  continuous_toFun := continuous_prmSet_comap_ringEquiv e
  continuous_invFun := continuous_prmSet_comap_ringEquiv e.symm

private lemma biInf_le_prod_of_pairwise_isCoprime {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Ideal R)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) :
    (⨅ i ∈ s, f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : Ideal R) = ⊤ := Ideal.one_eq_top
    rw [Finset.prod_empty, h1]
    exact le_top
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.prod_insert ha]
    have hcop_prod : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hs : (⨅ i ∈ s, f i) ≤ ∏ i ∈ s, f i :=
      ih fun i hi j hj hij ↦
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    refine (inf_le_inf_left (f a) hs).trans ?_
    obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop_prod
    intro x ⟨hxa, hxs⟩
    have hx_eq : x = u * x + x * v := by linear_combination -x * huv
    rw [hx_eq]
    exact Submodule.add_mem _ (Ideal.mul_mem_mul hu hxs) (Ideal.mul_mem_mul hxa hv)

private lemma prod_le_biInf_ideal {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Ideal R) :
    (∏ i ∈ s, f i) ≤ ⨅ i ∈ s, f i := by
  classical
  refine le_iInf₂ fun i hi ↦ ?_
  rw [← Finset.mul_prod_erase s f hi]
  exact Ideal.mul_le_inf.trans inf_le_left

private lemma ringKrullDim_eq_zero_or_eq_one_of_le_one {A : Type*} [CommRing A] [Nontrivial A]
    (hle : ringKrullDim A ≤ 1) : ringKrullDim A = 0 ∨ ringKrullDim A = 1 := by
  have hnonneg : 0 ≤ ringKrullDim A := ringKrullDim_nonneg_of_nontrivial
  cases hd : ringKrullDim A with
  | bot =>
    rw [hd] at hnonneg
    exact absurd hnonneg (by decide)
  | coe d =>
    rw [hd] at hle
    cases d with
    | top => exact absurd hle (by decide)
    | coe k =>
      norm_cast at hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

private lemma isCoprime_of_mem_minimalPrimes_of_quasiSober_prmSet {R : Type*} [CommRing R]
    [IsNoetherianRing R] (hsober : QuasiSober (prmSet R)) {p₁ p₂ : Ideal R}
    (hp₁ : p₁ ∈ minimalPrimes R) (hp₂ : p₂ ∈ minimalPrimes R) (hne : p₁ ≠ p₂) :
    IsCoprime p₁ p₂ := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne_top
  obtain ⟨m, hm, hsup_m⟩ := Ideal.exists_le_maximal (p₁ ⊔ p₂) hne_top
  have hp₁_m : p₁ ≤ m := le_sup_left.trans hsup_m
  have hp₂_m : p₂ ≤ m := le_sup_right.trans hsup_m
  have hp₁_prime : p₁.IsPrime := hp₁.1.1
  have hp₂_prime : p₂.IsPrime := hp₂.1.1
  have hp₁_ne_m : p₁ ≠ m := fun heq ↦
    hne (le_antisymm (heq ▸ hp₂_m) (hp₁.2 ⟨hp₂_prime, bot_le⟩ (heq ▸ hp₂_m))).symm
  have hp₂_ne_m : p₂ ≠ m := fun heq ↦
    hne (le_antisymm (hp₂.2 ⟨hp₁_prime, bot_le⟩ (heq ▸ hp₁_m)) (heq ▸ hp₁_m)).symm
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
  have hprp_m : prmSet (Localization.AtPrime m) = prpSet (Localization.AtPrime m) :=
    quasiSober_prmSet_iff_eq_prpSet.mp (quasiSober_prmSet_localization_atPrime hsober m)
  let q₁ : Ideal (Localization.AtPrime m) :=
    Ideal.map (algebraMap R (Localization.AtPrime m)) p₁
  let q₂ : Ideal (Localization.AtPrime m) :=
    Ideal.map (algebraMap R (Localization.AtPrime m)) p₂
  have hdisj₁ : Disjoint (m.primeCompl : Set R) p₁ :=
    Set.disjoint_left.mpr fun _ hxm hxp ↦ hxm (hp₁_m hxp)
  have hdisj₂ : Disjoint (m.primeCompl : Set R) p₂ :=
    Set.disjoint_left.mpr fun _ hxm hxp ↦ hxm (hp₂_m hxp)
  have hq₁_prime : q₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ p₁ hp₁_prime hdisj₁
  have hq₂_prime : q₂.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ p₂ hp₂_prime hdisj₂
  have hq₁_under : q₁.under R = p₁ :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl _ hp₁_prime hdisj₁
  have hq₂_under : q₂.under R = p₂ :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl _ hp₂_prime hdisj₂
  have hq₁_lt : q₁ < IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq₁_prime.ne_top) fun heq ↦
      hp₁_ne_m ?_
    rw [← hq₁_under, heq, Localization.AtPrime.under_maximalIdeal]
  have hq₂_lt : q₂ < IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq₂_prime.ne_top) fun heq ↦
      hp₂_ne_m ?_
    rw [← hq₂_under, heq, Localization.AtPrime.under_maximalIdeal]
  have hq₁_bot : q₁ = ⊥ :=
    eq_bot_of_lt_maximalIdeal_of_prmSet_eq_prpSet hprp_m hq₁_prime hq₁_lt
  have hq₂_bot : q₂ = ⊥ :=
    eq_bot_of_lt_maximalIdeal_of_prmSet_eq_prpSet hprp_m hq₂_prime hq₂_lt
  exact hne (by rw [← hq₁_under, hq₁_bot, ← hq₂_bot, hq₂_under])

private lemma existsUnique_minimalPrimes_quotient_pow {R : Type*} [CommRing R] {p : Ideal R}
    (hp : p.IsPrime) {h : ℕ} (hh : h ≠ 0) :
    ∃! q : Ideal (R ⧸ p ^ h), q ∈ minimalPrimes (R ⧸ p ^ h) := by
  have hmin_pow : (p ^ h).minimalPrimes = {p} := by
    ext q
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hq
      have hq_prime : q.IsPrime := hq.1.1
      have hp_le_q : p ≤ q := fun x hx ↦
        hq_prime.mem_of_pow_mem h (hq.1.2 (Ideal.pow_mem_pow hx h))
      exact le_antisymm (hq.2 ⟨hp, Ideal.pow_le_self hh⟩ hp_le_q) hp_le_q
    · rintro rfl
      refine ⟨⟨hp, Ideal.pow_le_self hh⟩, fun q hq _ x hx ↦ ?_⟩
      exact hq.1.mem_of_pow_mem h (hq.2 (Ideal.pow_mem_pow hx h))
  have hmem_p : p ∈ (p ^ h).minimalPrimes := by simp [hmin_pow]
  rw [Ideal.minimalPrimes_eq_comap] at hmem_p
  obtain ⟨q₁, hq₁, hq₁_eq⟩ := hmem_p
  refine ⟨q₁, hq₁, fun q₂ hq₂ ↦ ?_⟩
  apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk (p ^ h))
    Ideal.Quotient.mk_surjective
  have hmem₂ : Ideal.comap (Ideal.Quotient.mk (p ^ h)) q₂ ∈ (p ^ h).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨q₂, hq₂, rfl⟩
  rw [hmin_pow, Set.mem_singleton_iff] at hmem₂
  exact hmem₂.trans hq₁_eq.symm

/-- For a Noetherian commutative ring `R`, the space `Ideal.prmSet R` of primary ideals is
quasi-sober if and only if `R` is isomorphic to a finite direct product of zero-dimensional
commutative rings and one-dimensional integral domains. -/
theorem quasiSober_prmSet_iff_exists_ringEquiv_pi {R : Type u} [CommRing R] [IsNoetherianRing R] :
    QuasiSober (prmSet R) ↔
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, CommRing (S i)),
        Nonempty (R ≃+* ∀ i, S i) ∧
          ∀ i, ringKrullDim (S i) = 0 ∨ (IsDomain (S i) ∧ ringKrullDim (S i) = 1) := by
  constructor
  · intro hsober
    have hdim_le : ringKrullDim R ≤ 1 := ringKrullDim_le_one_of_quasiSober_prmSet hsober
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · refine ⟨0, fun _ ↦ R, inferInstance, ⟨?_⟩, fun i ↦ i.elim0⟩
      exact
        { toFun := fun _ _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
    · rcases ringKrullDim_eq_zero_or_eq_one_of_le_one hdim_le with hdim0 | hdim1
      · refine ⟨1, fun _ ↦ R, inferInstance, ⟨(RingEquiv.piUnique fun _ : Fin 1 ↦ R).symm⟩,
          fun _ ↦ Or.inl hdim0⟩
      · have : Finite (minimalPrimes R) :=
          (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
        obtain ⟨n, ⟨efin⟩⟩ := Finite.exists_equiv_fin (minimalPrimes R)
        let p : Fin n → Ideal R := fun i ↦ (efin.symm i).1
        have hp_min : ∀ i, p i ∈ minimalPrimes R := fun i ↦ (efin.symm i).2
        have hp_prime : ∀ i, (p i).IsPrime := fun i ↦ (hp_min i).1.1
        have hp_inj : Injective p := fun i j hij ↦ efin.symm.injective (Subtype.ext hij)
        have hp_cop : Pairwise (IsCoprime on p) := fun i j hij ↦
          isCoprime_of_mem_minimalPrimes_of_quasiSober_prmSet hsober (hp_min i) (hp_min j)
            (hp_inj.ne hij)
        obtain ⟨k, hnil_k⟩ := IsNoetherianRing.isNilpotent_nilradical R
        let h : ℕ := k + 1
        have hh_ne : h ≠ 0 := Nat.succ_ne_zero k
        have hnil_h : nilradical R ^ h = ⊥ := by
          rw [pow_succ, hnil_k, zero_mul, Ideal.zero_eq_bot]
        have hcop_pow : Pairwise (IsCoprime on fun i ↦ p i ^ h) :=
          fun i j hij ↦ (hp_cop hij).pow
        have hiInf_p : (⨅ i : Fin n, p i) = nilradical R := by
          rw [nilradical, ← Ideal.sInf_minimalPrimes, sInf_eq_iInf']
          exact efin.symm.iInf_comp (g := fun q : minimalPrimes R ↦ q.1)
        have hiInf_pow : (⨅ i : Fin n, p i ^ h) = ⊥ := by
          rw [← le_bot_iff]
          have h1 : (⨅ i : Fin n, p i ^ h) ≤ ∏ i ∈ (Finset.univ : Finset (Fin n)), p i ^ h := by
            simpa using biInf_le_prod_of_pairwise_isCoprime Finset.univ (fun i ↦ p i ^ h)
              (fun i _ j _ hij ↦ hcop_pow hij)
          have h2 : (∏ i ∈ (Finset.univ : Finset (Fin n)), p i ^ h) =
              (∏ i ∈ (Finset.univ : Finset (Fin n)), p i) ^ h :=
            Finset.prod_pow Finset.univ h p
          have h3 : (∏ i ∈ (Finset.univ : Finset (Fin n)), p i) ≤ ⨅ i : Fin n, p i := by
            simpa using prod_le_biInf_ideal (Finset.univ : Finset (Fin n)) p
          calc (⨅ i : Fin n, p i ^ h) ≤ (∏ i ∈ Finset.univ, p i) ^ h := h2 ▸ h1
            _ ≤ (⨅ i : Fin n, p i) ^ h := Ideal.pow_right_mono h3 h
            _ = nilradical R ^ h := by rw [hiInf_p]
            _ = ⊥ := hnil_h
        let S : Fin n → Type u := fun i ↦ R ⧸ p i ^ h
        let eRing : R ≃+* ∀ i, S i :=
          (RingEquiv.quotientBot R).symm.trans <|
            (Ideal.quotEquivOfEq hiInf_pow.symm).trans <|
              Ideal.quotientInfRingEquivPiQuotient (fun i ↦ p i ^ h) hcop_pow
        refine ⟨n, S, inferInstance, ⟨eRing⟩, fun i ↦ ?_⟩
        have hp_pow_ne_top : p i ^ h ≠ ⊤ := fun htop ↦
          (hp_prime i).ne_top (top_unique (htop ▸ Ideal.pow_le_self hh_ne))
        have : Nontrivial (S i) := Ideal.Quotient.nontrivial_iff.mpr hp_pow_ne_top
        have hSi_le : ringKrullDim (S i) ≤ 1 := hdim1 ▸ ringKrullDim_quotient_le (p i ^ h)
        rcases ringKrullDim_eq_zero_or_eq_one_of_le_one hSi_le with h0 | h1
        · exact Or.inl h0
        · refine Or.inr ⟨?_, h1⟩
          have hcl_sub : IsClosed {q : prmSet R | WithLower.toLower (p i ^ h) ≤ q.1} :=
            (isClosed_Ici_withLower (p i ^ h)).preimage continuous_subtype_val
          have : QuasiSober {q : prmSet R // WithLower.toLower (p i ^ h) ≤ q.1} :=
            hcl_sub.isClosedEmbedding_subtypeVal.quasiSober
          have hsober_Si : QuasiSober (prmSet (S i)) :=
            (prmSetQuotientHomeomorph (p i ^ h)).symm.isClosedEmbedding.quasiSober
          exact isDomain_of_quasiSober_prmSet_of_existsUnique_minimalPrimes h1
            (existsUnique_minimalPrimes_quotient_pow (hp_prime i) hh_ne) hsober_Si
  · rintro ⟨n, S, hCR, ⟨e⟩, hS⟩
    have : ∀ i, QuasiSober (prmSet (S i)) :=
      fun i ↦ quasiSober_prmSet_of_zero_dim_or_one_dim_domain (hS i)
    have : QuasiSober (Σ i, prmSet (S i)) := quasiSober_sigma
    let hHomeo : prmSet R ≃ₜ Σ i, prmSet (S i) :=
      (prmSetHomeomorphOfRingEquiv e).trans (prmSetPiHomeomorphSigma n S)
    exact hHomeo.isClosedEmbedding.quasiSober

end DirectProductClassification

end Papers.arxiv_2209_12960
