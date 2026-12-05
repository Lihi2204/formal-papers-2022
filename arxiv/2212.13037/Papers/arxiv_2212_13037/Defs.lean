module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.CyclicSpread
public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import PaperLib.LinearAlgebra.LinearSet.MinimumSize

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Core Definitions and Canonical Carriers for Linear Sets on $\mathrm{PG}(1, q^n)$

Foundational definitions for formalizing Wei Tang and Yue Zhou, *Equivalence and automorphism groups
of two families of maximum scattered linear sets* (`arXiv:2212.13037`), stated directly on
canonical `Mathlib` and `PaperLib` carriers:

1. **Finite-field Frobenius restriction & lifting**: periodicity of `x ↦ x ^ (Nat.card F ^ k)` on a
   finite extension `E / F` (`pow_natCard_pow_of_mod_eq`), restriction of `RingAut E` to `F` and to
   `IntermediateField.frobeniusPow F E d`, lifting `RingAut (frobeniusPow F E d)` to `RingAut E`,
   and norm power formulas for `Algebra.norm (IntermediateField.frobeniusPow F E m)`.
2. **$q$-polynomials and adjoints**: $F$-linear maps `qPolyEval F c` associated with coefficient
   vectors `c : Fin (Module.finrank F E) → E`, their adjoint coefficients `qAdjointCoeffs F c`,
   and trace adjointness `trace_mul_qPolyEval_eq`.
3. **Graph subspaces, linear sets, and slope sets**: `graphSubmodule F f`, `qLinearSet E f`,
   `slopeSet f`, and the dictionary to `Projectivization.linearSet` and `IsHScattered`.

## Main declarations

* `Papers.arxiv_2212_13037.restrictBaseRingAut`,
  `Papers.arxiv_2212_13037.restrictFrobeniusPowRingAut`,
  `Papers.arxiv_2212_13037.exists_ringAut_restrict_eq`
* `Papers.arxiv_2212_13037.qPolyEval`, `Papers.arxiv_2212_13037.qCoeffs`,
  `Papers.arxiv_2212_13037.qAdjointCoeffs`, `Papers.arxiv_2212_13037.conjRingAut`
* `Papers.arxiv_2212_13037.graphSubmodule`, `Papers.arxiv_2212_13037.qLinearSet`,
  `Papers.arxiv_2212_13037.slopeSet`, `Papers.arxiv_2212_13037.IsScatteredLinearMap`

## Source correspondence

Citing `main.tex` (Sections 1 and 2, `arXiv:2212.13037`):

* Lines 90--105, 137--156: linear sets $L_f \subseteq \mathrm{PG}(1, q^n)$, graph subspaces $U_f$,
  and adjoint $q$-polynomials $\hat{f}$.

## Formalization Notes

None (definitions module).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2212_13037

/-! ### 1. Finite-Field Frobenius Periodicity, Restriction, Lifting, and Norms -/

section FiniteFieldHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- In a finite field extension `E / F`, `x ^ (Nat.card F ^ Module.finrank F E) = x`. -/
@[simp]
theorem pow_natCard_pow_finrank (x : E) :
    x ^ (Nat.card F ^ Module.finrank F E) = x := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Fintype E := Fintype.ofFinite E
  rw [← Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card,
    FiniteField.pow_card]

/-- Frobenius periodicity modulo `n = Module.finrank F E`: `x ^ (Nat.card F ^ k) =
x ^ (Nat.card F ^ (k % Module.finrank F E))` for every `k : ℕ`. -/
theorem pow_natCard_pow_mod (k : ℕ) (x : E) :
    x ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ (k % Module.finrank F E)) := by
  set n := Module.finrank F E
  have hmul : ∀ m : ℕ, x ^ (Nat.card F ^ (m * n)) = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, pow_mul, pow_natCard_pow_finrank, ih]
  calc
    x ^ (Nat.card F ^ k)
      = x ^ (Nat.card F ^ (k / n * n + k % n)) := by rw [Nat.div_add_mod' k n]
    _ = (x ^ (Nat.card F ^ (k / n * n))) ^ (Nat.card F ^ (k % n)) := by
        rw [pow_add, pow_mul]
    _ = x ^ (Nat.card F ^ (k % n)) := by rw [hmul (k / n)]

/-- `x ^ (Nat.card F ^ k)` equals `x ^ (Nat.card F ^ k')` whenever `k ≡ k' [MOD finrank F E]`. -/
theorem pow_natCard_pow_of_mod_eq {k k' : ℕ}
    (h : k % Module.finrank F E = k' % Module.finrank F E) (x : E) :
    x ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k') := by
  rw [pow_natCard_pow_mod, h, ← pow_natCard_pow_mod]

omit [Finite E] in
/-- Every `τ : RingAut E` maps elements of `IntermediateField.frobeniusPow F E d` back into
`IntermediateField.frobeniusPow F E d`. -/
theorem ringAut_mem_frobeniusPow [Finite F] {d : ℕ} (τ : RingAut E) {x : E}
    (hx : x ∈ IntermediateField.frobeniusPow F E d) :
    τ x ∈ IntermediateField.frobeniusPow F E d := by
  rw [IntermediateField.mem_frobeniusPow] at hx ⊢
  rw [← map_pow, hx]

private lemma exists_base_preimage_ringAut (τ : RingAut E) (c : F) :
    ∃ d : F, algebraMap F E d = τ (algebraMap F E c) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hpow : (τ (algebraMap F E c)) ^ Nat.card F = τ (algebraMap F E c) := by
    rw [← map_pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hmem : τ (algebraMap F E c) ∈ (⊥ : IntermediateField F E) := by
    rw [← IntermediateField.frobeniusPow_one (K := F) (L := E),
      IntermediateField.mem_frobeniusPow, pow_one]
    exact hpow
  exact IntermediateField.mem_bot.mp hmem

variable (F E) in
/-- Restricting `τ : RingAut E` to the ground field `F` via `⊥ : IntermediateField F E`. -/
noncomputable def restrictBaseRingAut (τ : RingAut E) : RingAut F where
  toFun c := (exists_base_preimage_ringAut τ c).choose
  invFun c := (exists_base_preimage_ringAut τ.symm c).choose
  left_inv c := (algebraMap F E).injective <| by
    rw [(exists_base_preimage_ringAut τ.symm _).choose_spec,
      (exists_base_preimage_ringAut τ c).choose_spec, τ.symm_apply_apply]
  right_inv c := (algebraMap F E).injective <| by
    rw [(exists_base_preimage_ringAut τ _).choose_spec,
      (exists_base_preimage_ringAut τ.symm c).choose_spec, τ.apply_symm_apply]
  map_mul' c₁ c₂ := (algebraMap F E).injective <| by
    have h12 := (exists_base_preimage_ringAut τ (c₁ * c₂)).choose_spec
    have h1 := (exists_base_preimage_ringAut τ c₁).choose_spec
    have h2 := (exists_base_preimage_ringAut τ c₂).choose_spec
    calc
      algebraMap F E (exists_base_preimage_ringAut τ (c₁ * c₂)).choose
        = τ (algebraMap F E (c₁ * c₂)) := h12
      _ = τ (algebraMap F E c₁) * τ (algebraMap F E c₂) := by rw [map_mul, map_mul]
      _ = algebraMap F E
            ((exists_base_preimage_ringAut τ c₁).choose *
              (exists_base_preimage_ringAut τ c₂).choose) := by
          rw [map_mul, h1, h2]
  map_add' c₁ c₂ := (algebraMap F E).injective <| by
    have h12 := (exists_base_preimage_ringAut τ (c₁ + c₂)).choose_spec
    have h1 := (exists_base_preimage_ringAut τ c₁).choose_spec
    have h2 := (exists_base_preimage_ringAut τ c₂).choose_spec
    calc
      algebraMap F E (exists_base_preimage_ringAut τ (c₁ + c₂)).choose
        = τ (algebraMap F E (c₁ + c₂)) := h12
      _ = τ (algebraMap F E c₁) + τ (algebraMap F E c₂) := by rw [map_add, map_add]
      _ = algebraMap F E
            ((exists_base_preimage_ringAut τ c₁).choose +
              (exists_base_preimage_ringAut τ c₂).choose) := by
          rw [map_add, h1, h2]

/-- `restrictBaseRingAut F E τ` satisfies `algebraMap F E (restrictBaseRingAut F E τ c) =
τ (algebraMap F E c)`. -/
@[simp]
theorem algebraMap_restrictBaseRingAut (τ : RingAut E) (c : F) :
    algebraMap F E (restrictBaseRingAut F E τ c) = τ (algebraMap F E c) :=
  (exists_base_preimage_ringAut τ c).choose_spec

/-- Restricting the inverse `τ.symm` recovers `(restrictBaseRingAut F E τ).symm`. -/
@[simp]
theorem restrictBaseRingAut_symm (τ : RingAut E) :
    restrictBaseRingAut F E τ.symm = (restrictBaseRingAut F E τ).symm := by
  ext c
  apply (algebraMap F E).injective
  apply τ.injective
  rw [algebraMap_restrictBaseRingAut, τ.apply_symm_apply, ← algebraMap_restrictBaseRingAut,
    RingEquiv.apply_symm_apply]

/-- Restricting `τ : RingAut E` to `IntermediateField.frobeniusPow F E d`. -/
@[expose]
def restrictFrobeniusPowRingAut [Finite F] (d : ℕ) (τ : RingAut E) :
    RingAut (IntermediateField.frobeniusPow F E d) where
  toFun y := ⟨τ y.1, ringAut_mem_frobeniusPow τ y.2⟩
  invFun y := ⟨τ.symm y.1, ringAut_mem_frobeniusPow τ.symm y.2⟩
  left_inv y := Subtype.ext (τ.symm_apply_apply y.1)
  right_inv y := Subtype.ext (τ.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul τ _ _)
  map_add' _ _ := Subtype.ext (map_add τ _ _)

omit [Finite E] in
/-- Coercion evaluation of `restrictFrobeniusPowRingAut`. -/
@[simp]
theorem coe_restrictFrobeniusPowRingAut [Finite F] (d : ℕ) (τ : RingAut E)
    (y : IntermediateField.frobeniusPow F E d) :
    (restrictFrobeniusPowRingAut (F := F) d τ y : E) = τ (y : E) := rfl

private lemma ringAut_eq_frobenius_pow_of_charP {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (σ : RingAut K) :
    ∃ k : ℕ, ∀ x : K, σ x = x ^ (p ^ k) := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let _ : Fintype (ZMod p) := inferInstance
  let _ : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  let σAlg : K ≃ₐ[ZMod p] K :=
    { toRingEquiv := σ
      commutes' := fun r ↦ by
        obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective r
        change σ (algebraMap (ZMod p) K (n : ZMod p)) = algebraMap (ZMod p) K (n : ZMod p)
        rw [map_natCast, map_natCast] }
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).2 σAlg
  refine ⟨k.1, fun x ↦ ?_⟩
  have h1 : σ x = (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ k.1) x := by
    have := DFunLike.congr_fun hk x
    exact this.symm
  rw [h1, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card.symm, Nat.card_zmod]

/-- Any automorphism `σ : RingAut (IntermediateField.frobeniusPow F E d)` lifts to a
`τ : RingAut E` restricting to `σ`. -/
theorem exists_ringAut_restrict_eq [Finite F] (d : ℕ)
    (σ : RingAut (IntermediateField.frobeniusPow F E d)) :
    ∃ τ : RingAut E, restrictFrobeniusPowRingAut (F := F) d τ = σ := by
  let K := IntermediateField.frobeniusPow F E d
  let p := ringChar E
  have _ : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  have _ : CharP E p := ringChar.charP E
  have _ : CharP K p := ⟨fun n ↦ by
    rw [← K.subtype.injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff E p]⟩
  obtain ⟨k, hk⟩ := ringAut_eq_frobenius_pow_of_charP p σ
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  let _ : Fintype (ZMod p) := inferInstance
  let _ : Algebra.IsAlgebraic (ZMod p) E := Algebra.IsAlgebraic.of_finite (ZMod p) E
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E ^ k
  refine ⟨φ.toRingEquiv, ?_⟩
  ext x
  change (φ (x : E)) = (σ x : E)
  have hφ : φ (x : E) = (x : E) ^ (p ^ k) := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card.symm, Nat.card_zmod]
  rw [hφ, hk x, IntermediateField.coe_pow]

/-- For `Module.finrank F E = 2 * m` (`0 < m`), the relative norm down to
`K = IntermediateField.frobeniusPow F E m` embeds into `E` as `x ↦ x ^ (Nat.card F ^ m + 1)`. -/
theorem algebraMap_norm_frobeniusPow_half [Finite F] {m : ℕ} (hm : 0 < m)
    (hn : Module.finrank F E = 2 * m) (x : E) :
    algebraMap (IntermediateField.frobeniusPow F E m) E
      (Algebra.norm (IntermediateField.frobeniusPow F E m) x) =
      x ^ (Nat.card F ^ m + 1) := by
  let K := IntermediateField.frobeniusPow F E m
  have hdvd : m ∣ Module.finrank F E := ⟨2, by rw [hn, mul_comm]⟩
  have hfinK : Module.finrank F K = m := IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  have hfinE : Module.finrank K E = 2 := by
    have hmul := Module.finrank_mul_finrank F K E
    rw [hfinK, hn, mul_comm 2 m] at hmul
    exact Nat.eq_of_mul_eq_mul_left hm hmul
  have hcardK : Nat.card K = Nat.card F ^ m :=
    IntermediateField.natCard_frobeniusPow_of_dvd hdvd
  rw [FiniteField.algebraMap_norm_eq_pow_sum, hfinE, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, hcardK, add_comm]

/-- For `Module.finrank F E = 2 * m` (`0 < m`), `Algebra.norm (frobeniusPow F E m) x = 1` iff
`x ^ (Nat.card F ^ m + 1) = 1`. -/
theorem norm_frobeniusPow_half_eq_one_iff [Finite F] {m : ℕ} (hm : 0 < m)
    (hn : Module.finrank F E = 2 * m) (x : E) :
    Algebra.norm (IntermediateField.frobeniusPow F E m) x = 1 ↔
      x ^ (Nat.card F ^ m + 1) = 1 := by
  rw [← (algebraMap (IntermediateField.frobeniusPow F E m) E).injective.eq_iff, map_one,
    algebraMap_norm_frobeniusPow_half hm hn]

/-- Multiplicative Hilbert's Theorem 90 on `E / frobeniusPow F E m` (`[E : F] = 2 * m`):
`x ^ (q^m + 1) = 1` iff `∃ u : Eˣ, (u : E) ^ (q^m - 1) = x`. -/
theorem pow_add_one_eq_one_iff_exists_units_pow_sub_one [Finite F] {m : ℕ} (hm : 0 < m)
    (hn : Module.finrank F E = 2 * m) (x : E) :
    x ^ (Nat.card F ^ m + 1) = 1 ↔ ∃ u : Eˣ, (u : E) ^ (Nat.card F ^ m - 1) = x := by
  let K := IntermediateField.frobeniusPow F E m
  have hdvd : m ∣ Module.finrank F E := ⟨2, by rw [hn, mul_comm]⟩
  have hcardK : Nat.card K = Nat.card F ^ m :=
    IntermediateField.natCard_frobeniusPow_of_dvd hdvd
  rw [← norm_frobeniusPow_half_eq_one_iff hm hn,
    FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one, hcardK]

/-- For any finite extension `E / F` and exponent `m`, `(-1 : E) ^ (Nat.card F ^ m + 1) = 1`. -/
theorem neg_one_pow_natCard_pow_add_one (m : ℕ) :
    (-1 : E) ^ (Nat.card F ^ m + 1) = 1 := by
  by_cases h2 : (2 : E) = 0
  · have h11 : (1 : E) + 1 = 0 := by rwa [one_add_one_eq_two]
    have hneg : (-1 : E) = 1 := neg_eq_iff_add_eq_zero.mpr h11
    rw [hneg, one_pow]
  · let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    let _ : Fintype F := Fintype.ofFinite F
    set p := ringChar F
    have hp : Nat.Prime p := CharP.char_is_prime F p
    have h0 : ((p : ℕ) : F) = 0 := CharP.cast_eq_zero F p
    have hchar : p ≠ 2 := by
      intro hc
      have h0E := congrArg (algebraMap F E) h0
      rw [map_natCast, map_zero, hc] at h0E
      exact h2 (by simpa using h0E)
    have hpod : Odd p := hp.odd_of_ne_two hchar
    obtain ⟨k, _, hcard⟩ := FiniteField.card F p
    have hoddF : Odd (Nat.card F) := by
      rw [Nat.card_eq_fintype_card, hcard]
      exact hpod.pow
    have heven : Even (Nat.card F ^ m + 1) := (hoddF.pow).add_odd odd_one
    exact heven.neg_one_pow

end FiniteFieldHelpers

/-! ### 2. $q$-Polynomials, Unique Coefficients, and Adjoint $q$-Polynomials -/

section QPolynomials

variable (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] [Finite E]

/-- The $F$-linear map $E \to_F E$ defined by $q$-polynomial coefficients
`c : Fin (Module.finrank F E) → E`: $x \mapsto \sum_i c_i x^{|F|^i}$. -/
@[expose]
noncomputable def qPolyEval (c : Fin (Module.finrank F E) → E) : E →ₗ[F] E where
  toFun x := ∑ i : Fin (Module.finrank F E), c i * x ^ (Nat.card F ^ i.1)
  map_add' x y := by
    have hq : ∀ i : ℕ, (x + y) ^ (Nat.card F ^ i) =
        x ^ (Nat.card F ^ i) + y ^ (Nat.card F ^ i) := by
      intro i
      rw [← Projectivization.qFrob_iterate_apply F E i (x + y),
        ← Projectivization.qFrob_iterate_apply F E i x,
        ← Projectivization.qFrob_iterate_apply F E i y,
        ← AlgEquiv.coe_pow, map_add, AlgEquiv.coe_pow]
    simp_rw [hq, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : (algebraMap F E a) ^ (Nat.card F ^ i.1) = algebraMap F E a := by
      rw [← Projectivization.qFrob_iterate_apply F E i.1 (algebraMap F E a),
        ← AlgEquiv.coe_pow, AlgEquiv.commutes]
    rw [mul_pow, ha]
    ring

/-- Unfolding of `qPolyEval`. -/
theorem qPolyEval_def (c : Fin (Module.finrank F E) → E) :
    (qPolyEval F c : E → E) =
      fun x ↦ ∑ i : Fin (Module.finrank F E), c i * x ^ (Nat.card F ^ i.1) := rfl

/-- Evaluation formula for `qPolyEval`. -/
@[simp]
theorem qPolyEval_apply (c : Fin (Module.finrank F E) → E) (x : E) :
    qPolyEval F c x = ∑ i : Fin (Module.finrank F E), c i * x ^ (Nat.card F ^ i.1) := rfl

/-- Linearity of `qPolyEval` in the coefficient vector `c`. -/
@[simp]
theorem qPolyEval_add (c₁ c₂ : Fin (Module.finrank F E) → E) :
    qPolyEval F (c₁ + c₂) = qPolyEval F c₁ + qPolyEval F c₂ := by
  ext x
  simp [add_mul, Finset.sum_add_distrib]

/-- Scalar multiplication of `qPolyEval` by `a : E` corresponds to scaling coefficients. -/
@[simp]
theorem qPolyEval_smul (a : E) (c : Fin (Module.finrank F E) → E) :
    qPolyEval F (fun i ↦ a * c i) = a • qPolyEval F c := by
  ext x
  simp [Finset.mul_sum, mul_assoc]

/-- Injectivity of `qPolyEval F`: two coefficient vectors in `Fin (Module.finrank F E) → E` yield
the same map on `E` iff they are equal. -/
theorem qPolyEval_injective : Function.Injective (qPolyEval F (E := E)) := by
  intro c₁ c₂ h
  obtain ⟨a, _, ha_uniq⟩ := LinearMap.existsUnique_coeff_sum_pow_natCard (qPolyEval F c₁)
  have h1 := ha_uniq c₁ fun _ ↦ rfl
  have h2 := ha_uniq c₂ fun x ↦ DFunLike.congr_fun h x
  exact h1.trans h2.symm

/-- `qPolyEval F c₁ = qPolyEval F c₂ ↔ c₁ = c₂`. -/
@[simp]
theorem qPolyEval_eq_iff (c₁ c₂ : Fin (Module.finrank F E) → E) :
    qPolyEval F c₁ = qPolyEval F c₂ ↔ c₁ = c₂ :=
  (qPolyEval_injective F).eq_iff

/-- Every $F$-linear map `f : E →ₗ[F] E` has a unique $q$-polynomial coefficient vector. -/
noncomputable def qCoeffs (f : E →ₗ[F] E) : Fin (Module.finrank F E) → E :=
  (LinearMap.existsUnique_coeff_sum_pow_natCard f).choose

/-- Characterization of `qCoeffs f`. -/
@[simp]
theorem qPolyEval_qCoeffs (f : E →ₗ[F] E) : qPolyEval F (qCoeffs F f) = f := by
  ext x
  exact ((LinearMap.existsUnique_coeff_sum_pow_natCard f).choose_spec.1 x).symm

/-- `qCoeffs F (qPolyEval F c) = c`. -/
@[simp]
theorem qCoeffs_qPolyEval (c : Fin (Module.finrank F E) → E) :
    qCoeffs F (qPolyEval F c) = c :=
  (qPolyEval_injective F) (qPolyEval_qCoeffs F (qPolyEval F c))

/-- Adjoint coefficient vector $\hat{c}_i = c_{-i}^{|F|^i}$ for the trace pairing on `E / F`. -/
@[expose]
noncomputable def qAdjointCoeffs
    (c : Fin (Module.finrank F E) → E) : Fin (Module.finrank F E) → E :=
  have _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
  fun i ↦ c (-i) ^ (Nat.card F ^ i.1)

/-- Definition unfolding of `qAdjointCoeffs`. -/
theorem qAdjointCoeffs_def (c : Fin (Module.finrank F E) → E) :
    qAdjointCoeffs F c =
      have _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
      fun i ↦ c (-i) ^ (Nat.card F ^ i.1) := rfl

/-- Evaluation of `qAdjointCoeffs F c` at index `i`. -/
theorem qAdjointCoeffs_apply (c : Fin (Module.finrank F E) → E) (i : Fin (Module.finrank F E)) :
    let _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
    qAdjointCoeffs F c i = c (-i) ^ (Nat.card F ^ i.1) := rfl

/-- `qAdjointCoeffs` is an involution. -/
@[simp]
theorem qAdjointCoeffs_qAdjointCoeffs (c : Fin (Module.finrank F E) → E) :
    qAdjointCoeffs F (qAdjointCoeffs F c) = c := by
  have _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
  ext i
  rw [qAdjointCoeffs_apply, qAdjointCoeffs_apply, neg_neg, ← pow_mul, ← pow_add]
  by_cases hi : i.1 = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp
  · have hneg : (-i).1 = Module.finrank F E - i.1 := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.sub_add_cancel (le_of_lt i.2), pow_natCard_pow_finrank]

/-- Frobenius trace invariance: `Algebra.trace F E (x ^ Nat.card F) = Algebra.trace F E x`. -/
theorem trace_pow_natCard (x : E) :
    Algebra.trace F E (x ^ Nat.card F) = Algebra.trace F E x := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Fintype E := Fintype.ofFinite E
  apply (algebraMap F E).injective
  simp only [FiniteField.algebraMap_trace_eq_sum_pow]
  have hterm : ∀ k : ℕ, (x ^ Nat.card F) ^ Nat.card F ^ k = x ^ Nat.card F ^ (k + 1) := by
    intro k
    rw [← pow_mul, ← pow_succ']
  simp_rw [hterm]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := F) (M := E)).ne'
  rw [hk, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one]
  have hlast : x ^ Nat.card F ^ (k + 1) = x := by
    rw [← Nat.succ_eq_add_one, ← hk, pow_natCard_pow_finrank]
  rw [hlast, add_comm]

/-- Iterated Frobenius trace invariance: `Algebra.trace F E (x ^ (Nat.card F ^ k)) =
Algebra.trace F E x`. -/
theorem trace_pow_natCard_pow (k : ℕ) (x : E) :
    Algebra.trace F E (x ^ (Nat.card F ^ k)) = Algebra.trace F E x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, trace_pow_natCard, ih]

/-- Adjointness of `qAdjointCoeffs`:
`Algebra.trace F E (y * qPolyEval F c z) =`
`Algebra.trace F E (z * qPolyEval F (qAdjointCoeffs F c) y)`. -/
theorem trace_mul_qPolyEval_eq (c : Fin (Module.finrank F E) → E) (y z : E) :
    Algebra.trace F E (y * qPolyEval F c z) =
      Algebra.trace F E (z * qPolyEval F (qAdjointCoeffs F c) y) := by
  have _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
  rw [qPolyEval_apply, qPolyEval_apply, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
  refine (Finset.sum_equiv (Equiv.neg (Fin (Module.finrank F E)))
    (by intro i; simp) fun i _ ↦ ?_).symm
  simp only [Equiv.neg_apply, qAdjointCoeffs_apply]
  by_cases hi : i.1 = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp only [neg_zero, Fin.val_zero, pow_zero, pow_one]
    congr 1
    ring
  · have hneg : (-i).1 = Module.finrank F E - i.1 := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    have htr := trace_pow_natCard_pow (F := F) i.1 (y * (c (-i) * z ^ (Nat.card F ^ (-i).1)))
    rw [← htr]
    congr 1
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_add,
      hneg, Nat.sub_add_cancel (le_of_lt i.2), pow_natCard_pow_finrank]
    ring

/-- Composition of `τ : RingAut E` with `qPolyEval F c`: `τ (qPolyEval F c x) =
qPolyEval F (τ ∘ c) (τ x)`. -/
theorem ringAut_qPolyEval (τ : RingAut E) (c : Fin (Module.finrank F E) → E) (x : E) :
    τ (qPolyEval F c x) = qPolyEval F (fun i ↦ τ (c i)) (τ x) := by
  rw [qPolyEval_apply, qPolyEval_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow]

/-- Conjugation of an $F$-linear map `f : E →ₗ[F] E` by `τ : RingAut E`: `x ↦ τ (f (τ.symm x))`.
-/
@[expose]
noncomputable def conjRingAut (τ : RingAut E) (f : E →ₗ[F] E) : E →ₗ[F] E where
  toFun x := τ (f (τ.symm x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, Algebra.smul_def]
    have ha : algebraMap F E a = τ (algebraMap F E ((restrictBaseRingAut F E τ).symm a)) := by
      rw [← restrictBaseRingAut_symm, algebraMap_restrictBaseRingAut]
      simp [RingEquiv.apply_symm_apply]
    have hsymm : τ.symm (algebraMap F E a * x) =
        ((restrictBaseRingAut F E τ).symm a) • τ.symm x := by
      rw [ha, map_mul, τ.symm_apply_apply, Algebra.smul_def]
    rw [hsymm, f.map_smul, Algebra.smul_def, map_mul, ← algebraMap_restrictBaseRingAut,
      RingEquiv.apply_symm_apply]

/-- Evaluation formula for `conjRingAut`. -/
@[simp]
theorem conjRingAut_apply (τ : RingAut E) (f : E →ₗ[F] E) (x : E) :
    conjRingAut F τ f x = τ (f (τ.symm x)) := rfl

/-- Conjugating `qPolyEval F c` by `τ : RingAut E` applies `τ` entrywise to coefficients `c`. -/
@[simp]
theorem conjRingAut_qPolyEval (τ : RingAut E) (c : Fin (Module.finrank F E) → E) :
    conjRingAut F τ (qPolyEval F c) = qPolyEval F (fun i ↦ τ (c i)) := by
  ext x
  rw [conjRingAut_apply, ringAut_qPolyEval, τ.apply_symm_apply]

end QPolynomials

/-! ### 3. Graph Subspaces, Linear Sets, and Slope Sets on $\mathrm{PG}(1, E)$ -/

section LinearSets

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- Graph $F$-subspace $U_f = \{(x, f(x)) : x \in E\} \le E^2$ (`Fin 2 → E`), obtained by pushing
forward `LinearMap.graph f` along `(LinearEquiv.finTwoArrow E E).symm`. -/
@[expose]
def graphSubmodule (f : E →ₗ[F] E) : Submodule F (Fin 2 → E) :=
  (LinearMap.graph f).map ((LinearEquiv.finTwoArrow E E).symm.restrictScalars F).toLinearMap

/-- Definitional unfolding of `graphSubmodule`. -/
theorem graphSubmodule_def (f : E →ₗ[F] E) :
    graphSubmodule F f =
      (LinearMap.graph f).map ((LinearEquiv.finTwoArrow E E).symm.restrictScalars F).toLinearMap :=
  rfl

/-- Membership characterization for `graphSubmodule F f`. -/
@[simp]
theorem mem_graphSubmodule_iff (f : E →ₗ[F] E) (v : Fin 2 → E) :
    v ∈ graphSubmodule F f ↔ v 1 = f (v 0) := by
  rw [graphSubmodule_def, Submodule.mem_map]
  refine ⟨?_, fun hv ↦ ⟨(v 0, v 1), (LinearMap.mem_graph_iff f _).mpr hv, ?_⟩⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact (LinearMap.mem_graph_iff f (x, y)).mp hxy
  · ext i
    fin_cases i <;> rfl

/-- Dimension of `graphSubmodule F f` over `F` equals `Module.finrank F E`. -/
theorem finrank_graphSubmodule (f : E →ₗ[F] E) :
    Module.finrank F (graphSubmodule F f) = Module.finrank F E := by
  rw [graphSubmodule_def, LinearEquiv.finrank_map_eq, Projectivization.finrank_linearMap_graph]

variable (E) in
/-- Linear set $L_f = L_{U_f} \subseteq \mathbb{P}_E(E^2)$ associated with an $F$-linear map
`f : E →ₗ[F] E`, defined directly via canonical `Projectivization.linearSet`. -/
@[expose]
def qLinearSet (f : E →ₗ[F] E) : Set (ℙ E (Fin 2 → E)) :=
  Projectivization.linearSet E (graphSubmodule F f)

/-- Definitional unfolding of `qLinearSet`. -/
theorem qLinearSet_def (f : E →ₗ[F] E) :
    qLinearSet E f = Projectivization.linearSet E (graphSubmodule F f) := rfl

/-- Equivalence connecting `qLinearSet E f` to `Projectivization.linearSet E (LinearMap.graph f)`
via `LinearEquiv.finTwoArrow`. -/
theorem mapEquiv_finTwoArrow_qLinearSet (f : E →ₗ[F] E) :
    Projectivization.mapEquiv (LinearEquiv.finTwoArrow E E) '' qLinearSet E f =
      Projectivization.linearSet E (LinearMap.graph f) := by
  rw [qLinearSet_def, Projectivization.linearSet_map_linearEquiv, graphSubmodule_def,
    ← Submodule.map_comp]
  have hcomp :
      ((LinearEquiv.finTwoArrow E E).restrictScalars F).toLinearMap.comp
        ((LinearEquiv.finTwoArrow E E).symm.restrictScalars F).toLinearMap =
        LinearMap.id := by
    ext p <;> rfl
  rw [hcomp, Submodule.map_id]

/-- The point at infinity `[(0, 1)]` never belongs to `qLinearSet E f`. -/
theorem mk_zero_one_notMem_qLinearSet (f : E →ₗ[F] E) :
    Projectivization.mk E (![0, 1] : Fin 2 → E) (by simp) ∉ qLinearSet E f := by
  intro h
  have h1 : Projectivization.mapEquiv (LinearEquiv.finTwoArrow E E)
      (Projectivization.mk E (![0, 1] : Fin 2 → E) (by simp)) ∈
      Projectivization.linearSet E (LinearMap.graph f) :=
    (mapEquiv_finTwoArrow_qLinearSet f) ▸ Set.mem_image_of_mem _ h
  rw [Projectivization.mapEquiv_mk] at h1
  have heq : Projectivization.mk E (LinearEquiv.finTwoArrow E E ![0, 1]) (by simp) =
      Projectivization.mk E ((0 : E), (1 : E)) (by simp) := by
    congr 1
  rw [heq] at h1
  exact Projectivization.mk_zero_one_notMem_linearSet_graph f h1

/-- Slope set $\{f(x) / x : x \in E^\times\} \subseteq E$ associated with $f : E \to_F E$. -/
@[expose]
def slopeSet (f : E →ₗ[F] E) : Set E :=
  {d : E | ∃ x : E, x ≠ 0 ∧ f x / x = d}

/-- Membership characterization of `slopeSet f`. -/
@[simp]
theorem mem_slopeSet_iff (f : E →ₗ[F] E) (d : E) :
    d ∈ slopeSet f ↔ ∃ x : E, x ≠ 0 ∧ f x / x = d := Iff.rfl

/-- `![1, d]` defines a point in `qLinearSet E f` iff `d ∈ slopeSet f`. -/
@[simp]
theorem mk_one_mem_qLinearSet_iff (f : E →ₗ[F] E) (d : E) :
    Projectivization.mk E (![1, d] : Fin 2 → E) (by simp) ∈ qLinearSet E f ↔
      d ∈ slopeSet f := by
  have himg :
      Projectivization.mk E (![1, d] : Fin 2 → E) (by simp) ∈ qLinearSet E f ↔
        Projectivization.mk E ((1 : E), d) (by simp) ∈
          Projectivization.linearSet E (LinearMap.graph f) := by
    rw [← mapEquiv_finTwoArrow_qLinearSet f]
    constructor
    · intro h
      refine ⟨Projectivization.mk E ![1, d] (by simp), h, ?_⟩
      rw [Projectivization.mapEquiv_mk]
      congr 1
    · rintro ⟨p, hp, hpe⟩
      have hmk : Projectivization.mapEquiv (LinearEquiv.finTwoArrow E E)
          (Projectivization.mk E (![1, d] : Fin 2 → E) (by simp)) =
          Projectivization.mk E ((1 : E), d) (by simp) := by
        rw [Projectivization.mapEquiv_mk]
        congr 1
      rw [← hmk] at hpe
      exact (Projectivization.mapEquiv (LinearEquiv.finTwoArrow E E)).injective hpe ▸ hp
  rw [himg, Projectivization.mk_one_mem_linearSet_graph_iff, mem_slopeSet_iff]

/-- Every point of `qLinearSet E f` has the form `[!(1, d)]` for some `d ∈ slopeSet f`. -/
theorem eq_mk_one_of_mem_qLinearSet {f : E →ₗ[F] E} {P : ℙ E (Fin 2 → E)}
    (hP : P ∈ qLinearSet E f) :
    ∃ d ∈ slopeSet f, P = Projectivization.mk E (![1, d] : Fin 2 → E) (by simp) := by
  obtain ⟨v, hv, hv0, rfl⟩ := (Projectivization.mem_linearSet_iff).mp hP
  have hv0_0 : v 0 ≠ 0 := by
    intro hz
    have hv1 : v 1 ≠ 0 := by
      intro hz1
      apply hv0
      ext i
      fin_cases i <;> assumption
    have hinf : Projectivization.mk E v hv0 =
        Projectivization.mk E (![0, 1] : Fin 2 → E) (by simp) := by
      rw [Projectivization.mk_eq_mk_iff' E v ![0, 1] hv0 (by simp)]
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i <;> simp [hz]
    exact mk_zero_one_notMem_qLinearSet f (hinf ▸ ⟨v, hv, hv0, rfl⟩)
  have h1 : v 1 = f (v 0) := (mem_graphSubmodule_iff f v).mp hv
  refine ⟨f (v 0) / v 0, ⟨v 0, hv0_0, rfl⟩, ?_⟩
  rw [Projectivization.mk_eq_mk_iff' E v ![1, f (v 0) / v 0] hv0 (by simp)]
  refine ⟨v 0, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp [h1, mul_div_cancel₀ _ hv0_0]

/-- Equality of linear sets `qLinearSet E f = qLinearSet E g` is equivalent to equality of
slope sets `slopeSet f = slopeSet g`. -/
theorem qLinearSet_eq_iff_slopeSet_eq (f g : E →ₗ[F] E) :
    qLinearSet E f = qLinearSet E g ↔ slopeSet f = slopeSet g := by
  constructor
  · intro h
    ext d
    simp only [← mk_one_mem_qLinearSet_iff (E := E), h]
  · intro h
    ext P
    constructor
    · intro hP
      obtain ⟨d, _, rfl⟩ := eq_mk_one_of_mem_qLinearSet hP
      rw [mk_one_mem_qLinearSet_iff]
      have hP' : d ∈ slopeSet f := (mk_one_mem_qLinearSet_iff f d).mp hP
      rwa [← h]
    · intro hP
      obtain ⟨d, _, rfl⟩ := eq_mk_one_of_mem_qLinearSet hP
      rw [mk_one_mem_qLinearSet_iff]
      have hP' : d ∈ slopeSet g := (mk_one_mem_qLinearSet_iff g d).mp hP
      rwa [h]

/-- Weight dictionary for `qLinearSet E f`: the point `![1, d]` has weight
$\dim_F \ker(f - d \cdot \mathrm{id})$. -/
theorem linearSetWeight_graphSubmodule_mk_one (f : E →ₗ[F] E) (d : E) :
    Projectivization.linearSetWeight E (graphSubmodule F f)
        (Projectivization.mk E (![1, d] : Fin 2 → E) (by simp)) =
      Module.finrank F (LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E))) := by
  have h := Projectivization.linearSetWeight_map_linearEquiv (LinearEquiv.finTwoArrow E E)
    (graphSubmodule F f) (Projectivization.mk E (![1, d] : Fin 2 → E) (by simp))
  have hsub : (graphSubmodule F f).map
      ((LinearEquiv.finTwoArrow E E).restrictScalars F).toLinearMap = LinearMap.graph f := by
    rw [graphSubmodule_def, ← Submodule.map_comp]
    have hcomp :
        ((LinearEquiv.finTwoArrow E E).restrictScalars F).toLinearMap.comp
          ((LinearEquiv.finTwoArrow E E).symm.restrictScalars F).toLinearMap =
          LinearMap.id := by
      ext p <;> rfl
    rw [hcomp, Submodule.map_id]
  have hpt : Projectivization.mapEquiv (LinearEquiv.finTwoArrow E E)
      (Projectivization.mk E (![1, d] : Fin 2 → E) (by simp)) =
      Projectivization.mk E ((1 : E), d) (by simp) := by
    rw [Projectivization.mapEquiv_mk]
    congr 1
  rw [hsub, hpt, Projectivization.linearSetWeight_graph_mk_one] at h
  exact h.symm

variable (F) in
/-- `f : E →ₗ[F] E` is scattered (`IsHScattered E 1 (graphSubmodule F f)`). -/
@[expose]
def IsScatteredLinearMap (f : E →ₗ[F] E) : Prop :=
  Projectivization.IsHScattered E 1 (graphSubmodule F f)

/-- Definitional unfolding of `IsScatteredLinearMap`. -/
theorem isScatteredLinearMap_def (f : E →ₗ[F] E) :
    IsScatteredLinearMap F f = Projectivization.IsHScattered E 1 (graphSubmodule F f) := rfl

end LinearSets

end Papers.arxiv_2212_13037
