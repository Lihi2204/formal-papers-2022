module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2211_14339.ProjectiveSpace

import PaperLib.Combinatorics.FiniteFieldIncidence.DennistonArc
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14339.DesignBounds
import Papers.arxiv_2211_14339.Probabilistic
import Papers.arxiv_2211_14339.SymmetricMatching

/-!
# Polarity Cocliques and Edge Domination Bounds for Desarguesian Projective Planes

Formalizes the four-case polarity-coclique lower bound for the standard orthogonal polarity on
`PG(2, q)` (`q = p ^ h`, `p` prime, `1 ≤ h`), the resulting uniform equinumerous incidence-free
pair lower bound for every finite field, and the two-sided asymptotic edge-domination bounds for
`PG(2, q)` with `101 ≤ q`.

## Main declarations

- `Papers.arxiv_2211_14339.polarityCocliqueConst`: the leading coefficient `c(p, h)` taking
  values `1`, `1 / √2`, `1 / 2`, and `19 / 100` according to `p = 2` vs `p ≠ 2` and the parity of
  `h`.
- `Papers.arxiv_2211_14339.exists_polarityCoclique_projPlane`: for every finite field `F` of
  order `q = p ^ h` (`p` prime, `1 ≤ h`), constructs a polarity coclique `C` for
  `projPolarity F 2` of size at least `polarityCocliqueConst p h * q * √q - q`.
- `Papers.arxiv_2211_14339.exists_equinumerous_incidenceFree_projPlane_uniform`: uniform
  equinumerous incidence-free pair of size at least `(19 / 100) * q * √q` in `PG(2, F)` for every
  finite field `F`.
- `Papers.arxiv_2211_14339.edgeDominationNumber_projPlane_bounds`: for `q = p ^ h ≥ 101`,
  proves `q ^ 2 - q * √q + q ≤ γ_e(PG(2, q)) ≤ q ^ 2 - c * q * √q + 2 * q + 1`.
- `Papers.arxiv_2211_14339.edgeDominationNumber_projPlane_zmod101_witness`: concrete
  non-vacuity instantiation of `edgeDominationNumber_projPlane_bounds` on `PG(2, 101)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.14339v1`), Section 6.1:
- `\label{cocliquepolaritygraph}` (`lines 687-700`): `polarityCocliqueConst`,
  `exists_polarityCoclique_projPlane` (proved unconditionally via characteristic-two isotropic
  trace subspaces, quadratic subfield unit-order cosets, and primitive-element power-basis
  coordinates).
- `\label{corprojplane}` (`lines 702-709`): `edgeDominationNumber_projPlane_bounds` (with explicit
  `+ 2 * q + 1` upper-bound error term from `v - |C| = (q ^ 2 + q + 1) - (c * q * √q - q)`),
  `edgeDominationNumber_projPlane_zmod101_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration

/-! ### Leading Constant and Finite-Field Helpers -/

/-- Leading constant `c(p, h)` for polarity cocliques in `PG(2, p ^ h)`: `1` when `p = 2` and `h`
is even, `1 / √2` when `p = 2` and `h` is odd, `1 / 2` when `p ≠ 2` and `h` is even, and `19 / 100`
when `p ≠ 2` and `h` is odd. -/
noncomputable def polarityCocliqueConst (p h : ℕ) : ℝ :=
  if p = 2 then
    if Even h then 1 else 1 / Real.sqrt 2
  else
    if Even h then 1 / 2 else 19 / 100

/-- Definitional unfolding of `polarityCocliqueConst`. -/
lemma polarityCocliqueConst_def (p h : ℕ) :
    polarityCocliqueConst p h =
      if p = 2 then
        if Even h then 1 else 1 / Real.sqrt 2
      else
        if Even h then 1 / 2 else 19 / 100 := rfl

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p h : ℕ}
    (hp : p.Prime) (hF : Fintype.card F = p ^ h) : CharP F p := by
  obtain ⟨r, hr_char, m, hr_prime, hcard⟩ := FiniteField.card' F
  have hpow : r ^ (m : ℕ) = p ^ h := hcard.symm.trans hF
  have hdvd : r ∣ p ^ h := hpow ▸ dvd_pow_self r m.pos.ne'
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp (hr_prime.dvd_of_dvd_pow hdvd)
  exact hrp ▸ hr_char

private lemma finrank_zmod_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p h : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) F] (hF : Fintype.card F = p ^ h) :
    Module.finrank (ZMod p) F = h := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  rw [ZMod.card, hF] at hcard
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm

private lemma mk_fin3_last_one_ne_zero {F : Type*} [Field F] (x y : F) :
    (![x, y, 1] : Fin 3 → F) ≠ 0 := fun h0 ↦
  one_ne_zero (congrFun h0 2)

private lemma mk_fin3_last_one_inj {F : Type*} [Field F] :
    Function.Injective (fun p : F × F ↦
      Projectivization.mk F ![p.1, p.2, 1] (mk_fin3_last_one_ne_zero p.1 p.2)) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp heq
  have hc2 : (c : F) * 1 = 1 := congrFun hc 2
  have hc1 : (c : F) = 1 := by simpa only [mul_one] using hc2
  have hx : x₂ = x₁ := by
    have h0 : (c : F) * x₂ = x₁ := congrFun hc 0
    simpa [hc1] using h0
  have hy : y₂ = y₁ := by
    have h1 : (c : F) * y₂ = y₁ := congrFun hc 1
    simpa [hc1] using h1
  exact Prod.ext hx.symm hy.symm

/-! ### Cases 1 & 2: Characteristic Two (`p = 2`, Even and Odd Exponents) -/

section CharTwoCoclique

private lemma charTwo_quad_mul_identity {F : Type*} [Field F] [CharP F 2]
    (θ a b X Y : F) (hdot : a * X + b * Y + 1 = 0) :
    (a ^ 2 + θ * a * b + b ^ 2) * (X ^ 2 + θ * X * Y + Y ^ 2) =
      1 + (a * Y + b * X) ^ 2 + θ * (a * Y + b * X) + θ ^ 2 * ((b * Y) ^ 2 + b * Y) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  linear_combination
    ((a * X + b * Y - 1) + θ * (a * Y + b * X) + θ ^ 2 * b * Y) * hdot -
    (2 * a * b * X * Y + θ * (a * Y + b * X) + θ ^ 2 * b * Y * (b * Y + 1)) * h2

private lemma charTwo_trace_orth_eq_one {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {θ : F} (hθ0 : θ ≠ 0) (hθtr : Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2) = 1)
    {a b X Y : F} (hdot : a * X + b * Y + 1 = 0) :
    Algebra.trace (ZMod 2) F
      (θ⁻¹ ^ 2 * (a ^ 2 + θ * a * b + b ^ 2) * (X ^ 2 + θ * X * Y + Y ^ 2)) = 1 := by
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hQ := charTwo_quad_mul_identity θ a b X Y hdot
  have hrew : θ⁻¹ ^ 2 * (a ^ 2 + θ * a * b + b ^ 2) * (X ^ 2 + θ * X * Y + Y ^ 2) =
      θ⁻¹ ^ 2 + (((a * Y + b * X) * θ⁻¹) ^ 2 + (a * Y + b * X) * θ⁻¹) +
        ((b * Y) ^ 2 + b * Y) := by
    rw [mul_assoc, hQ]
    field_simp [hθ0]
    ring
  rw [hrew, map_add, map_add, map_add, map_add, hθtr, FiniteFieldIncidence.trace_sq_zmod_two,
    FiniteFieldIncidence.trace_sq_zmod_two, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
    add_zero, add_zero]

private lemma exists_isotropic_subspace_charTwo {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {h : ℕ} (hh : 1 ≤ h) (hdim : Module.finrank (ZMod 2) F = h)
    {θ : F} (hθ0 : θ ≠ 0) :
    ∃ A : Submodule (ZMod 2) F,
      Module.finrank (ZMod 2) A = (if Even h then h / 2 else (h - 1) / 2) ∧
        ∀ z ∈ A, ∀ w ∈ A, Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2 * z * w) = 0 := by
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let B : F →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ (ZMod 2) (fun z w ↦ Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2 * z * w))
      (fun z₁ z₂ w ↦ by rw [mul_add, add_mul, map_add])
      (fun c z w ↦ by
        have hc : θ⁻¹ ^ 2 * (c • z) * w = c • (θ⁻¹ ^ 2 * z * w) := by
          rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [hc, map_smul, smul_eq_mul])
      (fun z w₁ w₂ ↦ by rw [mul_add, map_add])
      (fun c z w ↦ by
        have hc : θ⁻¹ ^ 2 * z * (c • w) = c • (θ⁻¹ ^ 2 * z * w) := by
          rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [hc, map_smul, smul_eq_mul])
  have hB_symm : ∀ z w : F, B z w = B w z := fun z w ↦ by
    change Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2 * z * w) =
      Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2 * w * z)
    rw [show θ⁻¹ ^ 2 * z * w = θ⁻¹ ^ 2 * w * z by ring]
  have hB_diag : ∀ z : F, B z z = B θ z := fun z ↦ by
    change Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2 * z * z) =
      Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2 * θ * z)
    rw [show θ⁻¹ ^ 2 * z * z = (θ⁻¹ * z) ^ 2 by ring, FiniteFieldIncidence.trace_sq_zmod_two,
      show θ⁻¹ ^ 2 * θ * z = θ⁻¹ * z by field_simp [hθ0]]
  have hB_θθ : B θ θ = (h : ZMod 2) := by
    change Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2 * θ * θ) = (h : ZMod 2)
    have h1 : θ⁻¹ ^ 2 * θ * θ = algebraMap (ZMod 2) F 1 := by
      rw [map_one]; field_simp [hθ0]
    rw [h1, Algebra.trace_algebraMap, hdim, nsmul_eq_mul, mul_one]
  let orth : Submodule (ZMod 2) F → Submodule (ZMod 2) F := fun S ↦
    LinearMap.ker (LinearMap.mk₂ (ZMod 2) (fun (z : F) (s : S) ↦ B s.1 z)
      (fun z₁ z₂ s ↦ by simp) (fun c z s ↦ by simp)
      (fun z s₁ s₂ ↦ by simp) (fun c z s ↦ by simp))
  have hmem_orth : ∀ (S : Submodule (ZMod 2) F) (z : F),
      z ∈ orth S ↔ ∀ s ∈ S, B s z = 0 := fun S z ↦ by
    simp only [orth, LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall]
    rfl
  have hfinrank_orth : ∀ S : Submodule (ZMod 2) F,
      h ≤ Module.finrank (ZMod 2) (orth S) + Module.finrank (ZMod 2) S := fun S ↦ by
    let Φ : F →ₗ[ZMod 2] (S →ₗ[ZMod 2] ZMod 2) :=
      LinearMap.mk₂ (ZMod 2) (fun (z : F) (s : S) ↦ B s.1 z)
        (fun z₁ z₂ s ↦ by simp) (fun c z s ↦ by simp)
        (fun z s₁ s₂ ↦ by simp) (fun c z s ↦ by simp)
    have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    have hle_dual : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ Module.finrank (ZMod 2) S :=
      (Submodule.finrank_le _).trans_eq (Subspace.dual_finrank_eq (K := ZMod 2) (V := S))
    rw [hdim] at hrank
    change h ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ) + Module.finrank (ZMod 2) S
    omega
  have hiso_step : ∀ (A : Submodule (ZMod 2) F) (v : F),
      (∀ x ∈ A, ∀ y ∈ A, B x y = 0) → (∀ x ∈ A, B x v = 0) → B v v = 0 →
      ∀ x ∈ A ⊔ Submodule.span (ZMod 2) {v}, ∀ y ∈ A ⊔ Submodule.span (ZMod 2) {v},
        B x y = 0 := by
    intro A v hA hAv hvv x hx y hy
    obtain ⟨a₁, ha₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a₂, ha₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hA a₁ ha₁ a₂ ha₂,
      hAv a₁ ha₁, hB_symm v a₂, hAv a₂ ha₂, hvv, smul_zero, add_zero]
  by_cases heven : Even h
  · simp only [heven, ↓reduceIte]
    obtain ⟨k, hk⟩ := heven
    have hk1 : 1 ≤ k := by omega
    have hB0 : B θ θ = 0 := by
      rw [hB_θθ, hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_mul]
    have hbuild : ∀ j : ℕ, 1 ≤ j → j ≤ k →
        ∃ A : Submodule (ZMod 2) F, θ ∈ A ∧ Module.finrank (ZMod 2) A = j ∧
          ∀ z ∈ A, ∀ w ∈ A, B z w = 0 := by
      intro j hj1
      induction j with
      | zero => omega
      | succ j ih =>
        intro hjk
        rcases eq_or_ne j 0 with rfl | hj0
        · refine ⟨Submodule.span (ZMod 2) {θ}, Submodule.subset_span rfl,
            finrank_span_singleton hθ0, fun z hz w hw ↦ ?_⟩
          obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hz
          obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hw
          simp [hB0]
        · obtain ⟨A, hθA, hAdim, hAiso⟩ := ih (by omega) (by omega)
          have horth := hfinrank_orth A
          have hnotle : ¬ orth A ≤ A := fun hle ↦ by
            have := Submodule.finrank_mono hle
            omega
          obtain ⟨v, hv_orth, hv_notA⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
          have hAv : ∀ x ∈ A, B x v = 0 := (hmem_orth A v).mp hv_orth
          have hvv : B v v = 0 := (hB_diag v).trans (hAv θ hθA)
          refine ⟨A ⊔ Submodule.span (ZMod 2) {v}, Submodule.mem_sup_left hθA, ?_,
            hiso_step A v hAiso hAv hvv⟩
          rw [Submodule.finrank_sup_span_singleton hv_notA, hAdim]
    obtain ⟨A, -, hAdim, hAiso⟩ := hbuild k hk1 le_rfl
    exact ⟨A, by rw [hAdim, hk]; omega, hAiso⟩
  · simp only [heven, ↓reduceIte]
    have hodd : Odd h := Nat.not_even_iff_odd.mp heven
    obtain ⟨k, hk⟩ := hodd
    have hbuild : ∀ j : ℕ, j ≤ k →
        ∃ A : Submodule (ZMod 2) F, (∀ x ∈ A, B θ x = 0) ∧ Module.finrank (ZMod 2) A = j ∧
          ∀ z ∈ A, ∀ w ∈ A, B z w = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨⊥, fun x hx ↦ by rw [show x = 0 by simpa using hx, map_zero], finrank_bot _ _,
          fun z hz _ _ ↦ by
            rw [show z = 0 by simpa using hz, map_zero, LinearMap.zero_apply]⟩
      | succ j ih =>
        intro hjk
        obtain ⟨A, hAθ, hAdim, hAiso⟩ := ih (by omega)
        let S : Submodule (ZMod 2) F := A ⊔ Submodule.span (ZMod 2) {θ}
        have hSdim : Module.finrank (ZMod 2) S ≤ j + 1 := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {θ})
          have hsp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {θ}) = 1 :=
            finrank_span_singleton hθ0
          rw [hAdim, hsp] at hsup
          change Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {θ}) ≤ j + 1
          omega
        have horth := hfinrank_orth S
        have hnotle : ¬ orth S ≤ A := fun hle ↦ by
          have := Submodule.finrank_mono hle
          omega
        obtain ⟨v, hv_orth, hv_notA⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
        have hSv : ∀ x ∈ S, B x v = 0 := (hmem_orth S v).mp hv_orth
        have hθv : B θ v = 0 := hSv θ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        have hAv : ∀ x ∈ A, B x v = 0 := fun x hx ↦ hSv x (Submodule.mem_sup_left hx)
        have hvv : B v v = 0 := (hB_diag v).trans hθv
        refine ⟨A ⊔ Submodule.span (ZMod 2) {v}, ?_, ?_, hiso_step A v hAiso hAv hvv⟩
        · intro x hx
          obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
          simp [hAθ a ha, hθv]
        · rw [Submodule.finrank_sup_span_singleton hv_notA, hAdim]
    obtain ⟨A, -, hAdim, hAiso⟩ := hbuild k le_rfl
    exact ⟨A, by rw [hAdim, hk]; omega, hAiso⟩

private lemma exists_polarityCoclique_charTwo {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (hh : 1 ≤ h) (hF : Fintype.card F = 2 ^ h) :
    ∃ C : Finset (ProjPoint F 2),
      IsPolarityCoclique (projPolarity F 2 (by decide)) (C : Set (ProjPoint F 2)) ∧
        C.card = (2 ^ (if Even h then h / 2 else (h - 1) / 2) - 1) * Fintype.card F +
          2 ^ (if Even h then h / 2 else (h - 1) / 2) := by
  classical
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hF
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hdim : Module.finrank (ZMod 2) F = h := finrank_zmod_of_card_eq_prime_pow hF
  obtain ⟨η, hη⟩ := FiniteFieldIncidence.exists_trace_eq_one_zmod_two F
  have hη0 : η ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hη, h0, map_zero])
  obtain ⟨θ, hθ_eq⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).surjective η⁻¹
  have hθsq : θ ^ 2 = η⁻¹ := by
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using hθ_eq
  have hθ0 : θ ≠ 0 := fun h0 ↦ inv_ne_zero hη0 (by rw [← hθsq, h0]; norm_num)
  have hθinv_sq : θ⁻¹ ^ 2 = η := by rw [inv_pow, hθsq, inv_inv]
  have hθtr : Algebra.trace (ZMod 2) F (θ⁻¹ ^ 2) = 1 := hθinv_sq ▸ hη
  obtain ⟨A, hAdim, hAiso⟩ := exists_isotropic_subspace_charTwo hh hdim hθ0
  let pts : Finset (F × F) := Finset.univ.filter fun p ↦ p.1 ^ 2 + θ * p.1 * p.2 + p.2 ^ 2 ∈ A
  let C : Finset (ProjPoint F 2) :=
    pts.image fun p ↦ Projectivization.mk F ![p.1, p.2, 1] (mk_fin3_last_one_ne_zero p.1 p.2)
  refine ⟨C, ?_, ?_⟩
  · intro P hP Q hQ hadj
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP)
    obtain ⟨⟨X, Y⟩, hXY, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ)
    have habA : a ^ 2 + θ * a * b + b ^ 2 ∈ A := (Finset.mem_filter.mp hab).2
    have hXYA : X ^ 2 + θ * X * Y + Y ^ 2 ∈ A := (Finset.mem_filter.mp hXY).2
    rw [polarityAdj_projPolarity_iff (by decide : 1 ≤ 2)] at hadj
    have hdot : a * X + b * Y + 1 = 0 := by
      simpa [Fin.sum_univ_three] using hadj
    have htr1 := charTwo_trace_orth_eq_one hθ0 hθtr hdot
    have htr0 := hAiso _ habA _ hXYA
    rw [htr0] at htr1
    exact zero_ne_one htr1
  · rw [Finset.card_image_of_injective _ mk_fin3_last_one_inj]
    have hpts_card : pts.card = Nat.card (FiniteFieldIncidence.dennistonAffineSet η A) := by
      let e : { p : F × F // p ∈ pts } ≃ FiniteFieldIncidence.dennistonAffineSet η A :=
        { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
            ⟨(x, θ * y), by
              rw [FiniteFieldIncidence.mem_dennistonAffineSet_iff,
                FiniteFieldIncidence.dennistonQuadForm_apply, ← hθinv_sq]
              have hrew : x ^ 2 + x * (θ * y) + θ⁻¹ ^ 2 * (θ * y) ^ 2 =
                  x ^ 2 + θ * x * y + y ^ 2 := by
                field_simp [hθ0]
              rw [hrew]
              exact (Finset.mem_filter.mp hxy).2⟩
          invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
            ⟨(x, θ⁻¹ * y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [FiniteFieldIncidence.mem_dennistonAffineSet_iff,
                FiniteFieldIncidence.dennistonQuadForm_apply, ← hθinv_sq] at hxy
              have hrew : x ^ 2 + θ * x * (θ⁻¹ * y) + (θ⁻¹ * y) ^ 2 =
                  x ^ 2 + x * y + θ⁻¹ ^ 2 * y ^ 2 := by
                field_simp [hθ0]
              rwa [hrew]⟩⟩
          left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (by simp [hθ0]))
          right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (by simp [hθ0])) }
      rw [← Fintype.card_coe, Fintype.card_congr e, Nat.card_eq_fintype_card]
    have hAcard : Nat.card A = 2 ^ (if Even h then h / 2 else (h - 1) / 2) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A), Nat.card_zmod, hAdim]
    rw [hpts_card, FiniteFieldIncidence.natCard_dennistonAffineSet hη A, hAcard,
      Nat.card_eq_fintype_card]

end CharTwoCoclique

/-! ### Case 3: Odd Characteristic, Even Exponent (`p ≠ 2`, `h` Even) -/

section OddCharEvenExpCoclique

private lemma exists_polarityCoclique_oddChar_evenExp {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hF : Fintype.card F = p ^ (2 * k)) :
    ∃ C : Finset (ProjPoint F 2),
      IsPolarityCoclique (projPolarity F 2 (by decide)) (C : Set (ProjPoint F 2)) ∧
        C.card = (p ^ k + 1) * ((p ^ k - 1) / 2) * (p ^ k - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_card_eq_prime_pow hp hF
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hdim : Module.finrank (ZMod p) F = 2 * k := finrank_zmod_of_card_eq_prime_pow hF
  set r : ℕ := p ^ k
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := le_trans hp3 (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk)
  have hr_odd : Odd r := (hp.odd_of_ne_two hp2).pow
  have hq_eq : Fintype.card F = r ^ 2 := by
    rw [hF, show 2 * k = k * 2 by ring, pow_mul]
  let K : IntermediateField (ZMod p) F := IntermediateField.frobeniusPow (ZMod p) F k
  have hk_dvd : k ∣ Module.finrank (ZMod p) F := ⟨2, by omega⟩
  have hK_card : Nat.card K = r := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hk_dvd, Nat.card_zmod]
  have hmem_K : ∀ x : F, x ∈ K ↔ x ^ r = x := fun x ↦ by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = r ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hq_eq]
  have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    zify [show 1 ≤ r ^ 2 by nlinarith, show 1 ≤ r by omega]; ring
  let ζ : Fˣ := g ^ (r - 1)
  have hord_ζ : orderOf ζ = r + 1 := by
    rw [orderOf_pow, hord_g, hfac, Nat.gcd_eq_right (dvd_mul_right (r - 1) (r + 1)),
      Nat.mul_div_cancel_left (r + 1) (by omega)]
  let J : Finset ℕ := Finset.Icc 1 ((r - 1) / 2)
  let A : Finset ℕ := Finset.range (r - 1)
  let S₂ : Finset F := (J ×ˢ A).image fun ja ↦ ((g ^ (ja.1 + ja.2 * (r + 1)) : Fˣ) : F)
  have hS₂_inj : Set.InjOn (fun ja : ℕ × ℕ ↦ ((g ^ (ja.1 + ja.2 * (r + 1)) : Fˣ) : F))
      ((J ×ˢ A : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨j₁, a₁⟩ h₁ ⟨j₂, a₂⟩ h₂ heq
    have h₁' := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    have h₂' := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have hj₁ := Finset.mem_Icc.mp h₁'.1
    have ha₁ := Finset.mem_range.mp h₁'.2
    have hj₂ := Finset.mem_Icc.mp h₂'.1
    have ha₂ := Finset.mem_range.mp h₂'.2
    dsimp only at hj₁ ha₁ hj₂ ha₂
    have hlt₁ : j₁ + a₁ * (r + 1) < orderOf g := by
      rw [hord_g, hfac]
      have h1 : (a₁ + 1) * (r + 1) ≤ (r - 1) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : j₁ < r + 1 := by omega
      nlinarith
    have hlt₂ : j₂ + a₂ * (r + 1) < orderOf g := by
      rw [hord_g, hfac]
      have h1 : (a₂ + 1) * (r + 1) ≤ (r - 1) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : j₂ < r + 1 := by omega
      nlinarith
    have hpow_eq : g ^ (j₁ + a₁ * (r + 1)) = g ^ (j₂ + a₂ * (r + 1)) := Units.ext heq
    have hexp : j₁ + a₁ * (r + 1) = j₂ + a₂ * (r + 1) :=
      pow_injOn_Iio_orderOf hlt₁ hlt₂ hpow_eq
    have hmod : j₁ = j₂ := by
      have hm := congrArg (· % (r + 1)) hexp
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      exact hm
    have hdiv : a₁ = a₂ := by nlinarith
    exact Prod.ext hmod hdiv
  have hS₂_card : S₂.card = ((r - 1) / 2) * (r - 1) := by
    rw [Finset.card_image_of_injOn hS₂_inj, Finset.card_product, Nat.card_Icc,
      Finset.card_range]
    congr 1
  have hS₂_not_K : ∀ z ∈ S₂, ∀ w ∈ S₂, z * w ∉ K := by
    intro z hz w hw hzwK
    obtain ⟨⟨j₁, a₁⟩, h₁, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨j₂, a₂⟩, h₂, rfl⟩ := Finset.mem_image.mp hw
    have hj₁ := Finset.mem_Icc.mp (Finset.mem_product.mp h₁).1
    have hj₂ := Finset.mem_Icc.mp (Finset.mem_product.mp h₂).1
    dsimp only at hj₁ hj₂
    have hpow_r : (((g ^ (j₁ + a₁ * (r + 1)) : Fˣ) : F) *
        ((g ^ (j₂ + a₂ * (r + 1)) : Fˣ) : F)) ^ (r - 1) = 1 := by
      have hrK := (hmem_K _).mp hzwK
      have hne : ((g ^ (j₁ + a₁ * (r + 1)) : Fˣ) : F) *
          ((g ^ (j₂ + a₂ * (r + 1)) : Fˣ) : F) ≠ 0 :=
        mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
      have h1 : (((g ^ (j₁ + a₁ * (r + 1)) : Fˣ) : F) *
          ((g ^ (j₂ + a₂ * (r + 1)) : Fˣ) : F)) ^ (r - 1) *
          (((g ^ (j₁ + a₁ * (r + 1)) : Fˣ) : F) *
            ((g ^ (j₂ + a₂ * (r + 1)) : Fˣ) : F)) =
          1 * (((g ^ (j₁ + a₁ * (r + 1)) : Fˣ) : F) *
            ((g ^ (j₂ + a₂ * (r + 1)) : Fˣ) : F)) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), hrK, one_mul]
      exact mul_right_cancel₀ hne h1
    have hζ_one : ζ ^ (j₁ + j₂) = 1 := by
      apply Units.ext
      have hga : ∀ a : ℕ, (g ^ (a * (r + 1))) ^ (r - 1) = 1 := fun a ↦ by
        rw [← pow_mul, show a * (r + 1) * (r - 1) = (r ^ 2 - 1) * a by rw [hfac]; ring,
          pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
      have hunit : (g ^ (j₁ + a₁ * (r + 1)) * g ^ (j₂ + a₂ * (r + 1))) ^ (r - 1) =
          ζ ^ (j₁ + j₂) := by
        rw [mul_pow, pow_add, pow_add, mul_pow, mul_pow, hga a₁, hga a₂, mul_one, mul_one,
          ← pow_mul, ← pow_mul, mul_comm j₁, mul_comm j₂, pow_mul, pow_mul, ← pow_add]
      simpa only [← Units.val_mul, ← Units.val_pow_eq_pow_val, hunit, Units.val_one] using hpow_r
    have hdvd : orderOf ζ ∣ j₁ + j₂ := orderOf_dvd_of_pow_eq_one hζ_one
    have hle : r + 1 ≤ j₁ + j₂ := hord_ζ ▸ Nat.le_of_dvd (by omega) hdvd
    omega
  let Kfin : Finset F := Finset.univ.filter (· ∈ K)
  have hKfin_card : Kfin.card = r := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hK_card]
  let R₁ : Finset (F × F) := insert (0, 1) (Kfin.image fun t ↦ (1, t))
  have hR₁_card : R₁.card = r + 1 := by
    have hnot : ((0 : F), (1 : F)) ∉ Kfin.image (fun t ↦ ((1 : F), t)) := by
      intro hmem
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hmem
      exact one_ne_zero (congrArg Prod.fst ht)
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), hKfin_card]
  have hR₁_mem_K : ∀ p ∈ R₁, p.1 ∈ K ∧ p.2 ∈ K := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · exact ⟨K.zero_mem, K.one_mem⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨K.one_mem, (Finset.mem_filter.mp ht).2⟩
  have hR₁_ne : ∀ p ∈ R₁, p.1 = 0 ∧ p.2 = 1 ∨ p.1 = 1 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hmem
      exact Or.inr rfl
  let mkPt : (F × F) × F → ProjPoint F 2 := fun q ↦
    if h : (![q.1.1, q.1.2, q.2] : Fin 3 → F) ≠ 0 then
      Projectivization.mk F ![q.1.1, q.1.2, q.2] h
    else
      Projectivization.mk F ![0, 0, 1] (mk_fin3_last_one_ne_zero 0 0)
  have hvec_ne : ∀ q ∈ R₁ ×ˢ S₂, (![q.1.1, q.1.2, q.2] : Fin 3 → F) ≠ 0 := by
    rintro ⟨⟨x₀, x₁⟩, z⟩ hq h0
    obtain ⟨⟨j, a⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hq).2
    exact (g ^ (j + a * (r + 1))).ne_zero (by simpa using congrFun h0 2)
  have hmkPt_inj : Set.InjOn mkPt ((R₁ ×ˢ S₂ : Finset ((F × F) × F)) : Set ((F × F) × F)) := by
    rintro ⟨⟨x₀, x₁⟩, z⟩ h₁ ⟨⟨y₀, y₁⟩, w⟩ h₂ heq
    have h₁' := Finset.mem_coe.mp h₁
    have h₂' := Finset.mem_coe.mp h₂
    have hv₁ : (![x₀, x₁, z] : Fin 3 → F) ≠ 0 := hvec_ne _ h₁'
    have hv₂ : (![y₀, y₁, w] : Fin 3 → F) ≠ 0 := hvec_ne _ h₂'
    dsimp only [mkPt] at heq
    rw [dite_eq_left_of_eq_true (eq_true hv₁), dite_eq_left_of_eq_true (eq_true hv₂)] at heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ hv₁ hv₂).mp heq
    have hc0 : (c : F) * y₀ = x₀ := congrFun hc 0
    have hc1 : (c : F) * y₁ = x₁ := congrFun hc 1
    have hc2 : (c : F) * w = z := congrFun hc 2
    have hcx : (c : F) = 1 := by
      rcases hR₁_ne (x₀, x₁) (Finset.mem_product.mp h₁').1 with ⟨rfl, rfl⟩ | rfl
      · rcases hR₁_ne (y₀, y₁) (Finset.mem_product.mp h₂').1 with ⟨rfl, rfl⟩ | rfl
        · simpa using hc1
        · simp at hc0
      · rcases hR₁_ne (y₀, y₁) (Finset.mem_product.mp h₂').1 with ⟨rfl, rfl⟩ | rfl
        · simp at hc0
        · simpa using hc0
    rw [hcx, one_mul] at hc0 hc1 hc2
    exact Prod.ext (Prod.ext hc0.symm hc1.symm) hc2.symm
  let C : Finset (ProjPoint F 2) := (R₁ ×ˢ S₂).image mkPt
  refine ⟨C, ?_, ?_⟩
  · intro P hP Q hQ hadj
    obtain ⟨⟨⟨x₀, x₁⟩, z⟩, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP)
    obtain ⟨⟨⟨y₀, y₁⟩, w⟩, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ)
    have hv₁ : (![x₀, x₁, z] : Fin 3 → F) ≠ 0 := hvec_ne _ h₁
    have hv₂ : (![y₀, y₁, w] : Fin 3 → F) ≠ 0 := hvec_ne _ h₂
    dsimp only [mkPt] at hadj
    rw [dite_eq_left_of_eq_true (eq_true hv₁), dite_eq_left_of_eq_true (eq_true hv₂)] at hadj
    rw [polarityAdj_projPolarity_iff (by decide : 1 ≤ 2)] at hadj
    have hdot : x₀ * y₀ + x₁ * y₁ + z * w = 0 := by
      simpa [Fin.sum_univ_three] using hadj
    have hzw : z * w = -(x₀ * y₀ + x₁ * y₁) := eq_neg_of_add_eq_zero_right hdot
    have hxK := hR₁_mem_K (x₀, x₁) (Finset.mem_product.mp h₁).1
    have hyK := hR₁_mem_K (y₀, y₁) (Finset.mem_product.mp h₂).1
    have hmem : z * w ∈ K := hzw ▸ K.neg_mem (K.add_mem (K.mul_mem hxK.1 hyK.1)
      (K.mul_mem hxK.2 hyK.2))
    exact hS₂_not_K z (Finset.mem_product.mp h₁).2 w (Finset.mem_product.mp h₂).2 hmem
  · rw [Finset.card_image_of_injOn hmkPt_inj, Finset.card_product, hR₁_card, hS₂_card, mul_assoc]

end OddCharEvenExpCoclique

/-! ### Case 4: Odd Characteristic, Odd Exponent (`p ≠ 2`, `h` Odd) -/

section OddCharOddExpCoclique

private lemma exists_sq_add_sq_eq_neg_one {F : Type*} [Field F] [Finite F] :
    ∃ a b : F, a ^ 2 + b ^ 2 = -1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let S₁ : Finset F := Finset.univ.image fun x : F ↦ x ^ 2
  let S₂ : Finset F := Finset.univ.image fun y : F ↦ -1 - y ^ 2
  have hS₂_card : S₂.card = S₁.card := by
    have heq : S₂ = S₁.image fun z : F ↦ -1 - z := by
      ext z
      simp only [S₂, S₁, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y ^ 2, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hu⟩ ↦ ⟨y, hu⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun u v huv ↦ by linear_combination -huv)]
  have h0S₁ : (0 : F) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hsum_fib : Fintype.card F =
      ∑ s ∈ S₁, (Finset.univ.filter fun x : F ↦ x ^ 2 = s).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_image (fun x : F ↦ x ^ 2) Finset.univ
  have hfib0 : (Finset.univ.filter fun x : F ↦ x ^ 2 = (0 : F)).card = 1 := by
    have : (Finset.univ.filter fun x : F ↦ x ^ 2 = (0 : F)) = {0} := by
      ext x; simp
    rw [this, Finset.card_singleton]
  have hfib_le : ∀ s ∈ S₁, (Finset.univ.filter fun x : F ↦ x ^ 2 = s).card ≤ 2 := by
    intro s hs
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hs
    have hsub : (Finset.univ.filter fun x : F ↦ x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} := by
      intro x hx
      have hx' : x ^ 2 = x₀ ^ 2 := (Finset.mem_filter.mp hx).2
      have hfac : (x - x₀) * (x + x₀) = 0 := by linear_combination hx'
      rcases mul_eq_zero.mp hfac with h1 | h2'
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2'))
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hcard_le : Fintype.card F ≤ 1 + 2 * (S₁.card - 1) := by
    rw [hsum_fib, ← Finset.add_sum_erase S₁ _ h0S₁, hfib0]
    have hle : ∑ s ∈ S₁.erase 0, (Finset.univ.filter fun x : F ↦ x ^ 2 = s).card ≤
        ∑ _s ∈ S₁.erase 0, 2 :=
      Finset.sum_le_sum fun s hs ↦ hfib_le s (Finset.mem_of_mem_erase hs)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0S₁, mul_comm] at hle
    exact Nat.add_le_add_left hle 1
  have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0S₁⟩
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hu : (S₁ ∪ S₂).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hS₂_card] at hu
    omega
  obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hz₂
  exact ⟨a, b, by linear_combination -hb⟩

private def hyperboloidMap {F : Type*} [Field F] (a b : F) :
    (Fin 3 → F) →ₗ[F] (Fin 3 → F) where
  toFun u := u 0 • ![a, b, 1] + u 1 • ![-b, a, 0] + u 2 • ![-(a / 2), -(b / 2), 1 / 2]
  map_add' u v := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i; fin_cases i <;> simp <;> ring

private lemma hyperboloidMap_dot {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b : F} (hab : a ^ 2 + b ^ 2 = -1) (u w : Fin 3 → F) :
    ∑ i : Fin 3, hyperboloidMap a b u i * hyperboloidMap a b w i =
      u 0 * w 2 + u 2 * w 0 - u 1 * w 1 := by
  simp [Fin.sum_univ_three, hyperboloidMap]
  field_simp [h2]
  linear_combination (4 * u 0 * w 0 - 2 * u 0 * w 2 + 4 * u 1 * w 1 - 2 * u 2 * w 0 + u 2 * w 2) *
    hab

private lemma hyperboloidMap_injective {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b : F} (hab : a ^ 2 + b ^ 2 = -1) :
    Function.Injective (hyperboloidMap a b) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hdot : ∀ w : Fin 3 → F, u 0 * w 2 + u 2 * w 0 - u 1 * w 1 = 0 := fun w ↦ by
    rw [← hyperboloidMap_dot h2 hab u w, hu]
    simp
  have h2' : u 2 = 0 := by simpa using hdot ![1, 0, 0]
  have h1' : u 1 = 0 := by
    have := hdot ![0, 1, 0]
    simpa using this
  have h0' : u 0 = 0 := by simpa using hdot ![0, 0, 1]
  ext i
  fin_cases i <;> simp [h0', h1', h2']

private lemma odd_prime_19_100_nat_ineq {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p) :
    361 * p ^ 3 ≤
      10000 * ((Nat.sqrt (p / 3) + 1) * ((p - 1) / 2 - (Nat.sqrt (p / 3)) ^ 2 / 2)) ^ 2 := by
  set M : ℕ := Nat.sqrt (p / 3)
  have hM_le : M ^ 2 ≤ p / 3 := by simpa only [sq] using Nat.sqrt_le (p / 3)
  have hM_gt : p / 3 < (M + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (p / 3)
  have h3M_le : 3 * M ^ 2 ≤ p := by omega
  have hp_lt : p < 3 * (M + 1) ^ 2 := by omega
  by_cases hbig : 118 ≤ p
  · have h6M_le : 6 * (M ^ 2 / 2) ≤ p := by omega
    have hp_le : p ≤ 3 * (M + 1) ^ 2 := by omega
    obtain ⟨t, ht⟩ := hp_odd
    have hsub_ge : 2 * p - 3 ≤ 6 * ((p - 1) / 2 - M ^ 2 / 2) := by omega
    have hsq_ge : (2 * p - 3) ^ 2 ≤ 36 * ((p - 1) / 2 - M ^ 2 / 2) ^ 2 := by
      have h := Nat.mul_le_mul hsub_ge hsub_ge
      nlinarith
    have hprod_ge : p * (2 * p - 3) ^ 2 ≤
        108 * ((M + 1) * ((p - 1) / 2 - M ^ 2 / 2)) ^ 2 := by
      have h := Nat.mul_le_mul hp_le hsq_ge
      nlinarith
    have hpoly : 108 * 361 * p ^ 2 ≤ 10000 * (2 * p - 3) ^ 2 := by
      have h3 : 3 ≤ 2 * p := by omega
      zify [h3]
      nlinarith
    have hmul : 108 * (361 * p ^ 3) ≤
        108 * (10000 * ((M + 1) * ((p - 1) / 2 - M ^ 2 / 2)) ^ 2) := by
      have h1 : 108 * 361 * p ^ 2 * p ≤ 10000 * (2 * p - 3) ^ 2 * p :=
        Nat.mul_le_mul_right p hpoly
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 108)
  · obtain ⟨t, ht⟩ := hp_odd
    have hdiv : (p - 1) / 2 = t := by omega
    have hM_ge1 : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      rw [hM0] at hp_lt
      omega
    have hM_le6 : M ≤ 6 := by
      by_contra h7
      have hM7 : 7 ≤ M := by omega
      have : 49 ≤ M ^ 2 := by nlinarith
      omega
    have hM_cases : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 := by omega
    rcases hM_cases with hM | hM | hM | hM | hM | hM <;> rw [hM] at h3M_le hp_lt ⊢ <;>
      rw [hdiv] <;> simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd, Nat.sub_zero]
    · have hp_le : p ≤ 11 := by omega
      zify
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega)
        (mul_nonneg (show (0 : ℤ) ≤ p - 3 by omega) (show (0 : ℤ) ≤ 11 - p by omega)),
        sq_nonneg ((p : ℤ) - 5)]
    · have hp_ge : 13 ≤ p := by omega
      have hp_le : p ≤ 25 := by omega
      have h2t : 2 ≤ t := by omega
      zify [h2t]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega)
        (mul_nonneg (show (0 : ℤ) ≤ p - 13 by omega) (show (0 : ℤ) ≤ 25 - p by omega)),
        sq_nonneg (2 * 8782 * (p : ℤ) - 107675)]
    · have hp_ge : 27 ≤ p := by omega
      have hp_le : p ≤ 47 := by omega
      have h4t : 4 ≤ t := by omega
      zify [h4t]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega)
        (mul_nonneg (show (0 : ℤ) ≤ p - 27 by omega) (show (0 : ℤ) ≤ 47 - p by omega)),
        sq_nonneg (2 * 13286 * (p : ℤ) - 261891)]
    · have hp_ge : 49 ≤ p := by omega
      have hp_le : p ≤ 73 := by omega
      have h8t : 8 ≤ t := by omega
      zify [h8t]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega)
        (mul_nonneg (show (0 : ℤ) ≤ p - 49 by omega) (show (0 : ℤ) ≤ 73 - p by omega)),
        sq_nonneg (2 * 18458 * (p : ℤ) - 833703)]
    · have hp_ge : 75 ≤ p := by omega
      have hp_le : p ≤ 107 := by omega
      have h12t : 12 ≤ t := by omega
      zify [h12t]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega)
        (mul_nonneg (show (0 : ℤ) ≤ p - 75 by omega) (show (0 : ℤ) ≤ 107 - p by omega)),
        sq_nonneg (2 * 24298 * (p : ℤ) - 1602975)]
    · have hp_ge : 109 ≤ p := by omega
      have hp_le : p ≤ 117 := by omega
      have h18t : 18 ≤ t := by omega
      zify [h18t]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega)
        (mul_nonneg (show (0 : ℤ) ≤ p - 109 by omega) (show (0 : ℤ) ≤ 117 - p by omega)),
        sq_nonneg (2 * 40914 * (p : ℤ) - 4461167)]

private lemma exists_polarityCoclique_oddChar_oddExp {F : Type*} [Field F] [Fintype F]
    {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hF : Fintype.card F = p ^ (2 * m + 1)) :
    ∃ C : Finset (ProjPoint F 2),
      IsPolarityCoclique (projPolarity F 2 (by decide)) (C : Set (ProjPoint F 2)) ∧
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) ≤
          (C.card : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_card_eq_prime_pow hp hF
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hdim : Module.finrank (ZMod p) F = 2 * m + 1 := finrank_zmod_of_card_eq_prime_pow hF
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h2F : (2 : F) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h20
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_neg_one (F := F)
  let T := hyperboloidMap a b
  have hT_inj : Function.Injective T := hyperboloidMap_injective h2F hab
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let ω : F := (g : F)
  have hadj_top : Algebra.adjoin (ZMod p) ({ω} : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · exact hx0 ▸ Subalgebra.zero_mem _
    · obtain ⟨k, hk⟩ := hg (Units.mk0 x hx0)
      have hpos : (0 : ℤ) < (orderOf g : ℤ) := Nat.cast_pos.mpr (orderOf_pos g)
      have hmod_nn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k hpos.ne'
      have hpow_g : g ^ (k % (orderOf g : ℤ)).toNat = Units.mk0 x hx0 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, zpow_mod_orderOf]
        exact hk
      have hx_eq : x = ω ^ (k % (orderOf g : ℤ)).toNat := by
        simpa only [ω, Units.val_pow_eq_pow_val, Units.val_mk0] using
          (congrArg Units.val hpow_g).symm
      rw [hx_eq]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
  let pb : PowerBasis (ZMod p) F :=
    PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite (ZMod p) ω) hadj_top
  have hpb_dim : pb.dim = 2 * m + 1 := by rw [← pb.finrank, hdim]
  have hpb_gen : pb.gen = ω := PowerBasis.ofAdjoinEqTop_gen _ _
  let e : Module.Basis (Fin (2 * m + 1)) (ZMod p) F := pb.basis.reindex (finCongr hpb_dim)
  have he_pow : ∀ i : Fin (2 * m + 1), e i = ω ^ (i : ℕ) := fun i ↦ by
    simp only [e, Module.Basis.reindex_apply, PowerBasis.coe_basis, hpb_gen, finCongr_symm,
      finCongr_apply, Fin.val_cast]
  set M : ℕ := Nat.sqrt (p / 3)
  have hMsq_le : M ^ 2 ≤ p / 3 := by simpa only [sq] using Nat.sqrt_le (p / 3)
  have hM_lt_p : M < p := by
    by_cases hM0 : M = 0
    · omega
    · have : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
      omega
  let Xcoeff : Finset (Fin (m + 1) → ZMod p) :=
    Finset.univ.filter fun c ↦ (c (Fin.last m)).val ≤ M
  let Ycoeff : Finset (Fin (2 * m + 1) → ZMod p) :=
    Finset.univ.filter fun d ↦
      M ^ 2 / 2 < (d (Fin.last (2 * m))).val ∧ (d (Fin.last (2 * m))).val ≤ (p - 1) / 2
  let evalX : (Fin (m + 1) → ZMod p) → F := fun c ↦
    ∑ i : Fin (m + 1), c i • ω ^ (i : ℕ)
  let evalY : (Fin (2 * m + 1) → ZMod p) → F := fun d ↦
    ∑ i : Fin (2 * m + 1), d i • ω ^ (i : ℕ)
  have hevalX_repr : ∀ (c : Fin (m + 1) → ZMod p) (i : Fin (m + 1)),
      e.repr (evalX c) ⟨i.1, by omega⟩ = c i := fun c i ↦ by
    have hsum : evalX c = ∑ j : Fin (m + 1), c j • e ⟨j.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [he_pow]
    change e.coord ⟨i.1, by omega⟩ (evalX c) = c i
    rw [hsum, map_sum, Finset.sum_eq_single i]
    · simp [Module.Basis.coord_apply]
    · intro j _ hji
      have hne : (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨i.1, by omega⟩ :=
        fun h ↦ hji (Fin.ext (Fin.mk.inj h))
      simp [Module.Basis.coord_apply, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hevalX_inj : Function.Injective evalX := fun c₁ c₂ h ↦ funext fun i ↦ by
    rw [← hevalX_repr c₁ i, ← hevalX_repr c₂ i, h]
  have hevalY_repr : ∀ (d : Fin (2 * m + 1) → ZMod p) (i : Fin (2 * m + 1)),
      e.repr (evalY d) i = d i := fun d i ↦ by
    have hsum : evalY d = ∑ j : Fin (2 * m + 1), d j • e j := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [he_pow]
    change e.coord i (evalY d) = d i
    rw [hsum, map_sum, Finset.sum_eq_single i]
    · simp [Module.Basis.coord_apply]
    · intro j _ hji; simp [Module.Basis.coord_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hevalY_inj : Function.Injective evalY := fun d₁ d₂ h ↦ funext fun i ↦ by
    rw [← hevalY_repr d₁ i, ← hevalY_repr d₂ i, h]
  have hmul_repr : ∀ (c c' : Fin (m + 1) → ZMod p),
      e.repr (evalX c * evalX c') (Fin.last (2 * m)) = c (Fin.last m) * c' (Fin.last m) := by
    intro c c'
    have hprod : evalX c * evalX c' =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (c i * c' j) • e ⟨i.1 + j.1, by omega⟩ := by
      dsimp only [evalX]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [he_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, pow_add]
      ring
    change e.coord (Fin.last (2 * m)) (evalX c * evalX c') = c (Fin.last m) * c' (Fin.last m)
    rw [hprod, map_sum, Finset.sum_eq_single (Fin.last m)]
    · rw [map_sum, Finset.sum_eq_single (Fin.last m)]
      · have hlast : (⟨(Fin.last m).1 + (Fin.last m).1, by omega⟩ : Fin (2 * m + 1)) =
            Fin.last (2 * m) := by ext; simp; omega
        rw [hlast]
        simp [Module.Basis.coord_apply]
      · intro j _ hj
        have hne : (⟨m + j.1, by have := j.2; omega⟩ : Fin (2 * m + 1)) ≠ Fin.last (2 * m) := by
          intro heq
          apply hj
          have hv : m + j.1 = 2 * m := by
            simpa only [Fin.val_last] using congrArg (Fin.val : Fin (2 * m + 1) → ℕ) heq
          exact Fin.ext (by simp only [Fin.val_last]; omega)
        simp [Module.Basis.coord_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (⟨i.1 + j.1, by omega⟩ : Fin (2 * m + 1)) ≠ Fin.last (2 * m) := by
        intro heq
        apply hi
        have hv : i.1 + j.1 = 2 * m := by
          simpa only [Fin.val_last] using congrArg (Fin.val : Fin (2 * m + 1) → ℕ) heq
        have hi_lt := i.2
        have hj_lt := j.2
        exact Fin.ext (by simp only [Fin.val_last]; omega)
      simp [Module.Basis.coord_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hT_ne : ∀ x y : F, T ![1, x, y] ≠ 0 := fun x y h0 ↦
    one_ne_zero (congrFun (hT_inj (h0.trans (map_zero T).symm)) 0)
  let mkPt : (Fin (m + 1) → ZMod p) × (Fin (2 * m + 1) → ZMod p) → ProjPoint F 2 := fun cd ↦
    Projectivization.mk F (T ![1, evalX cd.1, evalY cd.2]) (hT_ne (evalX cd.1) (evalY cd.2))
  have hmkPt_inj : Function.Injective mkPt := by
    rintro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ heq
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp heq
    have hlin : T ((u : F) • ![1, evalX c₂, evalY d₂]) = T ![1, evalX c₁, evalY d₁] := by
      rw [map_smul]; exact hu
    have hvec : (u : F) • ![1, evalX c₂, evalY d₂] = ![1, evalX c₁, evalY d₁] := hT_inj hlin
    have hu1 : (u : F) = 1 := by simpa using congrFun hvec 0
    have hx : evalX c₂ = evalX c₁ := by simpa [hu1] using congrFun hvec 1
    have hy : evalY d₂ = evalY d₁ := by simpa [hu1] using congrFun hvec 2
    exact Prod.ext (hevalX_inj hx.symm) (hevalY_inj hy.symm)
  let C : Finset (ProjPoint F 2) := (Xcoeff ×ˢ Ycoeff).image mkPt
  refine ⟨C, ?_, ?_⟩
  · intro P hP Q hQ hadj
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP)
    obtain ⟨⟨c', d'⟩, hcd', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ)
    rw [polarityAdj_projPolarity_iff (by decide : 1 ≤ 2),
      hyperboloidMap_dot h2F hab] at hadj
    have hxy : evalY d + evalY d' = evalX c * evalX c' := by
      have h' : 1 * evalY d' + evalY d * 1 - evalX c * evalX c' = 0 := by simpa using hadj
      linear_combination h'
    have hcoord := congrArg (fun v ↦ e.repr v (Fin.last (2 * m))) hxy
    rw [map_add, Finsupp.coe_add, Pi.add_apply, hevalY_repr, hevalY_repr, hmul_repr] at hcoord
    have hc := (Finset.mem_filter.mp (Finset.mem_product.mp hcd).1).2
    have hc' := (Finset.mem_filter.mp (Finset.mem_product.mp hcd').1).2
    have hd := (Finset.mem_filter.mp (Finset.mem_product.mp hcd).2).2
    have hd' := (Finset.mem_filter.mp (Finset.mem_product.mp hcd').2).2
    dsimp only at hc hc' hd hd'
    have hmul_lt : (c (Fin.last m)).val * (c' (Fin.last m)).val < p := by
      have : (c (Fin.last m)).val * (c' (Fin.last m)).val ≤ M ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hc hc'
      omega
    have hmul_val : (c (Fin.last m) * c' (Fin.last m)).val ≤ M ^ 2 := by
      rw [ZMod.val_mul, Nat.mod_eq_of_lt hmul_lt, sq]
      exact Nat.mul_le_mul hc hc'
    have hadd_lt : (d (Fin.last (2 * m))).val + (d' (Fin.last (2 * m))).val < p := by
      obtain ⟨t, ht⟩ := hp_odd
      omega
    have hadd_val : M ^ 2 + 1 ≤ (d (Fin.last (2 * m)) + d' (Fin.last (2 * m))).val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt hadd_lt]
      omega
    have hval_eq := congrArg ZMod.val hcoord
    omega
  · have hX_card : Xcoeff.card = p ^ m * (M + 1) := by
      let eX : { c : Fin (m + 1) → ZMod p // c ∈ Xcoeff } ≃
          (Fin m → ZMod p) × Fin (M + 1) :=
        { toFun := fun ⟨c, hc⟩ ↦
            (Fin.init c, ⟨(c (Fin.last m)).val, Nat.lt_succ_of_le (Finset.mem_filter.mp hc).2⟩)
          invFun := fun ⟨c₀, r⟩ ↦
            ⟨Fin.snoc c₀ (r.1 : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Fin.snoc_last, ZMod.val_natCast,
                Nat.mod_eq_of_lt (show r.1 < p by have := r.2; omega)]
              exact Nat.lt_succ_iff.mp r.2⟩⟩
          left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (by
            have hlast : (((c (Fin.last m)).val : ℕ) : ZMod p) = c (Fin.last m) :=
              ZMod.natCast_zmod_val _
            simp only [hlast, Fin.snoc_init_self])
          right_inv := fun ⟨c₀, r⟩ ↦ by
            refine Prod.ext ?_ (Fin.ext ?_)
            · exact Fin.init_snoc (α := fun _ ↦ ZMod p) (r.1 : ZMod p) c₀
            · dsimp only
              rw [Fin.snoc_last, ZMod.val_natCast,
                Nat.mod_eq_of_lt (show r.1 < p by have := r.2; omega)] }
      rw [← Fintype.card_coe, Fintype.card_congr eX, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ZMod.card]
    have hY_card : Ycoeff.card = p ^ (2 * m) * ((p - 1) / 2 - M ^ 2 / 2) := by
      let eY : { d : Fin (2 * m + 1) → ZMod p // d ∈ Ycoeff } ≃
          (Fin (2 * m) → ZMod p) × { k : ℕ // k ∈ Finset.Ioc (M ^ 2 / 2) ((p - 1) / 2) } :=
        { toFun := fun ⟨d, hd⟩ ↦
            (Fin.init d, ⟨(d (Fin.last (2 * m))).val,
              Finset.mem_Ioc.mpr (Finset.mem_filter.mp hd).2⟩)
          invFun := fun ⟨d₀, r⟩ ↦
            ⟨Fin.snoc d₀ (r.1 : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hr := Finset.mem_Ioc.mp r.2
              rw [Fin.snoc_last, ZMod.val_natCast,
                Nat.mod_eq_of_lt (show r.1 < p by omega)]
              exact hr⟩⟩
          left_inv := fun ⟨d, _⟩ ↦ Subtype.ext (by
            have hlast : (((d (Fin.last (2 * m))).val : ℕ) : ZMod p) = d (Fin.last (2 * m)) :=
              ZMod.natCast_zmod_val _
            simp only [hlast, Fin.snoc_init_self])
          right_inv := fun ⟨d₀, r⟩ ↦ by
            refine Prod.ext ?_ (Subtype.ext ?_)
            · exact Fin.init_snoc (α := fun _ ↦ ZMod p) (r.1 : ZMod p) d₀
            · dsimp only
              have hr := Finset.mem_Ioc.mp r.2
              rw [Fin.snoc_last, ZMod.val_natCast,
                Nat.mod_eq_of_lt (show r.1 < p by omega)] }
      rw [← Fintype.card_coe, Fintype.card_congr eY, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, Nat.card_Ioc, ZMod.card]
    have hC_card : C.card = p ^ (3 * m) * ((M + 1) * ((p - 1) / 2 - M ^ 2 / 2)) := by
      rw [Finset.card_image_of_injective _ hmkPt_inj, Finset.card_product, hX_card, hY_card]
      have hpow : p ^ m * p ^ (2 * m) = p ^ (3 * m) := by rw [← pow_add]; congr 1; omega
      calc p ^ m * (M + 1) * (p ^ (2 * m) * ((p - 1) / 2 - M ^ 2 / 2))
          = (p ^ m * p ^ (2 * m)) * ((M + 1) * ((p - 1) / 2 - M ^ 2 / 2)) := by ring
        _ = p ^ (3 * m) * ((M + 1) * ((p - 1) / 2 - M ^ 2 / 2)) := by rw [hpow]
    have hineq_nat := odd_prime_19_100_nat_ineq hp3 hp_odd
    have hineq_real : (19 / 100 : ℝ) * (p : ℝ) * Real.sqrt (p : ℝ) ≤
        (((M + 1) * ((p - 1) / 2 - M ^ 2 / 2) : ℕ) : ℝ) := by
      have hsq : ((19 / 100 : ℝ) * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 ≤
          ((((M + 1) * ((p - 1) / 2 - M ^ 2 / 2) : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        have hcast : (361 : ℝ) * (p : ℝ) ^ 3 ≤
            (10000 : ℝ) * ((((M + 1) * ((p - 1) / 2 - M ^ 2 / 2) : ℕ) : ℝ)) ^ 2 := by
          exact_mod_cast hineq_nat
        linarith
      nlinarith [sq_nonneg (((M + 1) * ((p - 1) / 2 - M ^ 2 / 2) : ℕ) : ℝ),
        Real.sqrt_nonneg (p : ℝ)]
    have hsqrt_F : Real.sqrt (Fintype.card F : ℝ) = (p : ℝ) ^ m * Real.sqrt (p : ℝ) := by
      rw [hF]
      push_cast
      rw [pow_succ, show (p : ℝ) ^ (2 * m) = ((p : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hq_sqrt : (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) =
        (p : ℝ) ^ (3 * m) * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [hsqrt_F, hF]
      push_cast
      rw [pow_succ, show 3 * m = 2 * m + m by omega, pow_add]
      ring
    rw [hC_card, Nat.cast_mul, Nat.cast_pow, mul_assoc (19 / 100 : ℝ), hq_sqrt]
    have hmul := mul_le_mul_of_nonneg_left hineq_real (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (3 * m))
    linarith

end OddCharOddExpCoclique

/-! ### Main Polarity Coclique Theorem, Uniform Bound, and Projective-Plane Edge Domination -/

section MainProjectivePlaneBounds

private lemma exists_polarityCoclique_both_bounds {F : Type*} [Field F] [Fintype F]
    {p h : ℕ} (hp : p.Prime) (hh : 1 ≤ h) (hF : Fintype.card F = p ^ h) :
    ∃ C : Finset (ProjPoint F 2),
      IsPolarityCoclique (projPolarity F 2 (by decide)) (C : Set (ProjPoint F 2)) ∧
        polarityCocliqueConst p h * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) -
            (Fintype.card F : ℝ) ≤ (C.card : ℝ) ∧
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) ≤
          (C.card : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨C, hCiso, hCcard⟩ := exists_polarityCoclique_charTwo hh hF
    refine ⟨C, hCiso, ?_, ?_⟩
    · by_cases heven : Even h
      · simp only [polarityCocliqueConst_def, heven, ↓reduceIte]
        simp only [heven, ↓reduceIte] at hCcard
        obtain ⟨k, hk⟩ := heven
        have hdiv : h / 2 = k := by omega
        have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (2 : ℝ) ^ k := by
          rw [hF, hk, show k + k = k * 2 by ring]
          push_cast
          rw [pow_mul, Real.sqrt_sq (by positivity)]
        rw [hCcard, hdiv, hsqrt]
        push_cast [Nat.cast_sub hpow_ge]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        linarith
      · simp only [polarityCocliqueConst_def, heven, ↓reduceIte]
        simp only [heven, ↓reduceIte] at hCcard
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven
        have hdiv : (h - 1) / 2 = k := by omega
        have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (2 : ℝ) ^ k * Real.sqrt 2 := by
          rw [hF, hk]
          push_cast
          rw [pow_succ, show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm],
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [hCcard, hdiv, hsqrt]
        push_cast [Nat.cast_sub hpow_ge]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsimp : 1 / Real.sqrt 2 * (Fintype.card F : ℝ) * ((2 : ℝ) ^ k * Real.sqrt 2) =
            (2 : ℝ) ^ k * (Fintype.card F : ℝ) := by
          field_simp [hs2]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        linarith
    · by_cases heven : Even h
      · simp only [heven, ↓reduceIte] at hCcard
        obtain ⟨k, hk⟩ := heven
        have hdiv : h / 2 = k := by omega
        have hk1 : 1 ≤ k := by omega
        have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast (by
            simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hk1)
        have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (2 : ℝ) ^ k := by
          rw [hF, hk, show k + k = k * 2 by ring]
          push_cast
          rw [pow_mul, Real.sqrt_sq (by positivity)]
        rw [hCcard, hdiv, hsqrt]
        push_cast [Nat.cast_sub hpow_ge]
        have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
        nlinarith
      · simp only [heven, ↓reduceIte] at hCcard
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven
        have hdiv : (h - 1) / 2 = k := by omega
        have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (2 : ℝ) ^ k * Real.sqrt 2 := by
          rw [hF, hk]
          push_cast
          rw [pow_succ, show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm],
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [hCcard, hdiv, hsqrt]
        push_cast [Nat.cast_sub hpow_ge]
        rcases eq_or_ne k 0 with rfl | hk0
        · have hF2 : (Fintype.card F : ℝ) = 2 := by rw [hF, hk]; norm_num
          rw [hF2]
          have hs2 : Real.sqrt 2 < 2 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          nlinarith
        · have hk1 : 1 ≤ k := by omega
          have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast (by
              simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hk1)
          have hs2 : Real.sqrt 2 < 2 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
          have h1 : (2 : ℝ) ^ k * Real.sqrt 2 ≤ 2 * (2 : ℝ) ^ k := by nlinarith
          have h2 : (19 / 100 : ℝ) * (Fintype.card F : ℝ) * ((2 : ℝ) ^ k * Real.sqrt 2) ≤
              (19 / 100 : ℝ) * (Fintype.card F : ℝ) * (2 * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          nlinarith
  · by_cases heven : Even h
    · obtain ⟨k, hk⟩ := heven
      have hk1 : 1 ≤ k := by omega
      have hF' : Fintype.card F = p ^ (2 * k) := by rw [hF, hk, two_mul]
      obtain ⟨C, hCiso, hCcard⟩ := exists_polarityCoclique_oddChar_evenExp hp hp2 hk1 hF'
      set r : ℕ := p ^ k
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hr3 : 3 ≤ r := le_trans hp3 (by
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk1)
      have hr_odd : Odd r := (hp.odd_of_ne_two hp2).pow
      have h2div : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨t, ht⟩ := hr_odd; omega
      have hC_real : (C.card : ℝ) = ((r : ℝ) + 1) * (((r : ℝ) - 1) / 2) * ((r : ℝ) - 1) := by
        rw [hCcard]
        have hdiv_real : (((r - 1) / 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 := by
          have hcast : ((2 * ((r - 1) / 2) : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by
            exact_mod_cast h2div
          push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hcast
          linarith
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
        rw [hdiv_real]
      have hq_r : (Fintype.card F : ℝ) = (r : ℝ) ^ 2 := by
        rw [hF', show 2 * k = k * 2 by ring, pow_mul]
        simp only [r, Nat.cast_pow]
      have hsqrt_r : Real.sqrt (Fintype.card F : ℝ) = (r : ℝ) := by
        rw [hq_r, Real.sqrt_sq (Nat.cast_nonneg r)]
      have hr3_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      refine ⟨C, hCiso, ?_, ?_⟩
      · have heven' : Even h := ⟨k, hk⟩
        simp only [polarityCocliqueConst_def, hp2, heven', ↓reduceIte]
        rw [hC_real, hsqrt_r, hq_r]
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
      · rw [hC_real, hsqrt_r, hq_r]
        nlinarith [sq_nonneg ((r : ℝ) - 3)]
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
      have hF' : Fintype.card F = p ^ (2 * m + 1) := by rw [hF, hm]
      obtain ⟨C, hCiso, hCbound⟩ := exists_polarityCoclique_oddChar_oddExp hp hp2 hF'
      refine ⟨C, hCiso, ?_, hCbound⟩
      simp only [polarityCocliqueConst_def, hp2, heven, ↓reduceIte]
      linarith [show (0 : ℝ) ≤ (Fintype.card F : ℝ) from Nat.cast_nonneg _]

/-- **Polarity coclique lower bound in `PG(2, q)`**: for every finite field `F` of cardinality
`q = p ^ h` (`p` prime, `1 ≤ h`), the standard orthogonal polarity on `PG(2, F)` admits a polarity
coclique `C` of size at least `polarityCocliqueConst p h * q * √q - q`. -/
theorem exists_polarityCoclique_projPlane {F : Type*} [Field F] [Fintype F] {p h : ℕ}
    (hp : p.Prime) (hh : 1 ≤ h) (hF : Fintype.card F = p ^ h) :
    ∃ C : Finset (ProjPoint F 2),
      IsPolarityCoclique (projPolarity F 2 (by decide)) (C : Set (ProjPoint F 2)) ∧
        polarityCocliqueConst p h * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) -
            (Fintype.card F : ℝ) ≤ (C.card : ℝ) := by
  obtain ⟨C, hCiso, h1, -⟩ := exists_polarityCoclique_both_bounds hp hh hF
  exact ⟨C, hCiso, h1⟩

/-- **Uniform equinumerous incidence-free lower bound in `PG(2, q)`**: for every finite field `F`
of cardinality `q`, `PG(2, F)` admits an equinumerous incidence-free pair `(X, Y)` of points and
lines with `|X| ≥ (19 / 100) * q * √q`. -/
theorem exists_equinumerous_incidenceFree_projPlane_uniform {F : Type*} [Field F] [Fintype F] :
    ∃ (X : Finset (ProjPoint F 2)) (Y : Finset (ProjSubspace F 2 1)),
      IsEquinumerousIncidenceFree X Y ∧
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) ≤
          (X.card : ℝ) := by
  obtain ⟨p, _, h, hp, hF⟩ := FiniteField.card' F
  obtain ⟨C, hCiso, -, h19⟩ := exists_polarityCoclique_both_bounds hp h.pos hF
  exact ⟨C, C.image fun pt ↦ Dual.ofDual ((projPolarity F 2 (by decide)).pointEquiv pt),
    isEquinumerousIncidenceFree_of_polarity_coclique hCiso, h19⟩

/-- **Two-sided edge domination bounds for `PG(2, q)` (`101 ≤ q`)**: for every finite field `F` of
order `q = p ^ h ≥ 101` (`p` prime, `1 ≤ h`), the edge domination number of `PG(2, F)` satisfies
`q ^ 2 - q * √q + q ≤ γ_e(PG(2, q)) ≤ q ^ 2 - polarityCocliqueConst p h * q * √q + 2 * q + 1`. -/
theorem edgeDominationNumber_projPlane_bounds {F : Type*} [Field F] [Fintype F] {p h : ℕ}
    (hp : p.Prime) (hh : 1 ≤ h) (hF : Fintype.card F = p ^ h) (hq : 101 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ≤
      (edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) : ℝ) ∧
    (edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) : ℝ) ≤
      (Fintype.card F : ℝ) ^ 2 -
        polarityCocliqueConst p h * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) +
        2 * (Fintype.card F : ℝ) + 1 := by
  let _ : Fintype (ProjPoint F 2) := Fintype.ofFinite _
  set q : ℕ := Fintype.card F
  have hP : Fintype.card (ProjPoint F 2) = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_projPoint_two, Nat.card_eq_fintype_card]
  have hL : Fintype.card (ProjSubspace F 2 1) = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_projLine, Nat.card_eq_fintype_card]
  have hbd : IsBlockDesign (ProjPoint F 2) (ProjSubspace F 2 1) (q + 1) 1 := by
    have hinst := instIsBlockDesignProjLine F
    rwa [Nat.card_eq_fintype_card] at hinst
  constructor
  · have hlow := edgeDominationNumber_ge_of_projective_plane
      (P := ProjPoint F 2) (L := ProjSubspace F 2 1) (n := q) hP hL (by omega)
    have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      calc Real.sqrt (q : ℝ)
          ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (q : ℝ) := Real.sqrt_sq (Nat.cast_nonneg q)
    linarith
  · obtain ⟨C, hCiso, hCbound⟩ := exists_polarityCoclique_projPlane hp hh hF
    have hC_le_max : C.card ≤ maxEquinumerousIncidenceFree (ProjPoint F 2) (ProjSubspace F 2 1) :=
      card_le_maxEquinumerousIncidenceFree_of_isPolarityCoclique hCiso
    have hmax_le : maxEquinumerousIncidenceFree (ProjPoint F 2) (ProjSubspace F 2 1) ≤
        Fintype.card (ProjPoint F 2) := maxEquinumerousIncidenceFree_le_card_points _ _
    have heq := edgeDominationNumber_eq_card_sub_maxEquinumerousIncidenceFree
      (P := ProjPoint F 2) (L := ProjSubspace F 2 1) (k := q + 1) (lam := 1)
      (hP.trans hL.symm) le_rfl (by omega)
    have hle_nat : edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) ≤
        Fintype.card (ProjPoint F 2) - C.card := by
      change (leviGraph (ProjPoint F 2) (ProjSubspace F 2 1)).edgeDominationNumber ≤ _
      rw [heq]
      omega
    have hle_real : (edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) : ℝ) ≤
        (Fintype.card (ProjPoint F 2) : ℝ) - (C.card : ℝ) := by
      have hcast : (edgeDominationNumber (ProjPoint F 2) (ProjSubspace F 2 1) : ℝ) ≤
          ((Fintype.card (ProjPoint F 2) - C.card : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      rwa [Nat.cast_sub (hC_le_max.trans hmax_le)] at hcast
    have hP_real : (Fintype.card (ProjPoint F 2) : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by
      exact_mod_cast hP
    linarith

/-- Concrete non-vacuity witness for `edgeDominationNumber_projPlane_bounds` on `PG(2, 101)`. -/
theorem edgeDominationNumber_projPlane_zmod101_witness :
    have _ : Fact (Nat.Prime 101) := ⟨by decide⟩
    (101 : ℝ) ^ 2 - (101 : ℝ) * Real.sqrt 101 + 101 ≤
      (edgeDominationNumber (ProjPoint (ZMod 101) 2) (ProjSubspace (ZMod 101) 2 1) : ℝ) ∧
    (edgeDominationNumber (ProjPoint (ZMod 101) 2) (ProjSubspace (ZMod 101) 2 1) : ℝ) ≤
      (101 : ℝ) ^ 2 - (19 / 100 : ℝ) * (101 : ℝ) * Real.sqrt 101 + 2 * 101 + 1 := by
  let _ : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hp : Nat.Prime 101 := Fact.out
  have hcard : Fintype.card (ZMod 101) = 101 ^ 1 := by simp [ZMod.card]
  have h := edgeDominationNumber_projPlane_bounds (F := ZMod 101) (p := 101) (h := 1)
    hp le_rfl hcard (by simp [ZMod.card])
  simpa [ZMod.card, polarityCocliqueConst] using h

end MainProjectivePlaneBounds

end Papers.arxiv_2211_14339

end
