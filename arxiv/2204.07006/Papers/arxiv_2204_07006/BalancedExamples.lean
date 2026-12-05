module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Brochard, "Independent sequences
   and freeness criteria", arXiv:2204.07006, https://arxiv.org/abs/2204.07006, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.001. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07006.AugPolyHelpers
public import Papers.arxiv_2204_07006.TorsionRatio

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.LocalRing.Module

/-!
# Example 4.15: Necessity of $\mathfrak{m}_A^2 = 0$ for Special-Fiber Freeness Lifting

Formalization of Example 4.15 (,
`balanced.tex:1082–1085`) of Sylvain Brochard, *Independent sequences and freeness criteria*
(`arXiv:2204.07006`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07006.Ex415LitBaseIdeal`, `Papers.arxiv_2204_07006.Ex415LitRingIdeal`,
  `Papers.arxiv_2204_07006.literal_example_4_15_maximalIdeal_sq_zero`: proof that the literal
  ideal $I_A = (x, y, z)^2 + (y, z)^2 + (xz)$ collapses to $(x, y, z)^2$, yielding
  $\mathfrak{m}_A^2 = 0$ and preventing $(x, y, z) \mapsto (u^2, uv, v^2)$ from factoring into
  $k[u, v] \⧸ ((u, v)^6 + (v^2, uv)^2)$.
* `Papers.arxiv_2204_07006.Ex415Base`, `Papers.arxiv_2204_07006.Ex415Ring`,
  `Papers.arxiv_2204_07006.Ex415Module`, `Papers.arxiv_2204_07006.repaired_example_4_15`:
  repaired counterexample $A = k[X] \⧸ (X^3) \to B = k[U] \⧸ (U^3)$ ($X \mapsto U^2$) and
  $M = B \⧸ (U^2)$, proving $\mathfrak{m}_A^2 \ne 0$, $t_A(M) = t_A(B) = 1$, freeness of
  $M \⧸ \mathfrak{m}_A M$ over $B \⧸ \mathfrak{m}_A B$, and non-freeness of $M$ over $B$.

## Source correspondence

* Example 4.15 (, `balanced.tex:1082–1085`):
  `literal_example_4_15_maximalIdeal_sq_zero`, `repaired_example_4_15`.

## Formalization Notes

* In Example 4.15 (`balanced.tex:1082–1085`), the literal ideal
  $I_A = (x, y, z)^2 + (y, z)^2 + (xz)$ equals $(x, y, z)^2$ (so $\mathfrak{m}_A^2 = 0$ and
  $x \mapsto u^2$ does not factor modulo $(u,v)^6 + (v^2,uv)^2$), proved in
  `literal_example_4_15_maximalIdeal_sq_zero`. The repaired counterexample `repaired_example_4_15`
  exhibits $A = k[X]/(X^3) \to B = k[U]/(U^3)$ with $\mathfrak{m}_A^2 \ne 0$,
  $t_A(M) = t_A(B) = 1$, free special fiber, and non-free $M$.
-/

public noncomputable section

open IsLocalRing
open scoped TensorProduct Pointwise

namespace Papers.arxiv_2204_07006

open scoped Papers.arxiv_2204_07006

universe u

section Example415

/-- The literal base ideal $(X_0, X_1, X_2)^2 + (X_1, X_2)^2 + (X_0 X_2)$ of Example 4.15 in
`arXiv:2204.07006` (`balanced.tex:1082–1085`). -/
def Ex415LitBaseIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)) ^ 2 ⊔
    Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2} ^ 2 ⊔
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2}

/-- Definitional unfolding of `Ex415LitBaseIdeal`. -/
theorem ex415LitBaseIdeal_def (k : Type u) [Field k] :
    Ex415LitBaseIdeal k =
      Ideal.span (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)) ^ 2 ⊔
        Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2} ^ 2 ⊔
        Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2} := by rfl

/-- The literal target ideal $(U, V)^6 + (V^2, U V)^2$ of Example 4.15 in `arXiv:2204.07006`
(`balanced.tex:1082–1085`). -/
def Ex415LitRingIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) ^ 6 ⊔
    Ideal.span {MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} ^ 2

/-- Definitional unfolding of `Ex415LitRingIdeal`. -/
theorem ex415LitRingIdeal_def (k : Type u) [Field k] :
    Ex415LitRingIdeal k =
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) ^ 6 ⊔
        Ideal.span {MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} ^ 2 := by rfl

private theorem ex415LitBaseIdeal_eq_augSpan_sq (k : Type u) [Field k] :
    Ex415LitBaseIdeal k = augSpan (Fin 3) k ^ 2 := by
  refine le_antisymm (sup_le (sup_le le_rfl (Ideal.pow_right_mono (Ideal.span_mono ?_) 2))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))) (le_sup_left.trans le_sup_left)
  · rintro _ (rfl | rfl) <;> exact Set.mem_range_self _
  · rw [pow_two]; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self 0))
      (Ideal.subset_span (Set.mem_range_self 2))

scoped instance instIsLocalRingEx415LitBase (k : Type u) [Field k] :
    IsLocalRing (MvPolynomial (Fin 3) k ⧸ Ex415LitBaseIdeal k) :=
  isLocalRing_of_augSpan_pow_le
    ((ex415LitBaseIdeal_eq_augSpan_sq k).le.trans (Ideal.pow_le_self (by decide)))
    (ex415LitBaseIdeal_eq_augSpan_sq k).symm.le

/-- In the literal Example 4.15 (`balanced.tex:1082–1085` in `arXiv:2204.07006`),
`Ex415LitBaseIdeal k` collapses to $(X_0, X_1, X_2)^2$, so $\mathfrak{m}_A^2 = 0$ and no ring
homomorphism maps $(X_0, X_1, X_2) \mapsto (U^2, U V, V^2)$ into
$k[U, V] \⧸ \mathrm{Ex415LitRingIdeal}\,k$. -/
theorem literal_example_4_15_maximalIdeal_sq_zero (k : Type u) [Field k] :
    Ex415LitBaseIdeal k =
        Ideal.span (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)) ^ 2 ∧
      maximalIdeal (MvPolynomial (Fin 3) k ⧸ Ex415LitBaseIdeal k) ^ 2 = ⊥ ∧
      ¬ ∃ φ : (MvPolynomial (Fin 3) k ⧸ Ex415LitBaseIdeal k) →+*
            (MvPolynomial (Fin 2) k ⧸ Ex415LitRingIdeal k),
          φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
            Ideal.Quotient.mk _ (MvPolynomial.X 0 ^ 2) := by
  have heq := ex415LitBaseIdeal_eq_augSpan_sq k
  refine ⟨heq, ?_, ?_⟩
  · have hI_le : Ex415LitBaseIdeal k ≤ augSpan (Fin 3) k :=
      heq.le.trans (Ideal.pow_le_self (by decide))
    rw [maximalIdeal_eq_map_augSpan hI_le, ← Ideal.map_pow, ← heq, Ideal.map_quotient_self]
  · rintro ⟨φ, hφ⟩
    have hx2 : Ideal.Quotient.mk (Ex415LitBaseIdeal k) (MvPolynomial.X 0) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, heq]
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) 2
    have hu4_zero : Ideal.Quotient.mk (Ex415LitRingIdeal k) (MvPolynomial.X 0 ^ 4) = 0 := by
      have h := congrArg (· ^ 2) hφ
      rw [← map_pow, hx2, map_zero, ← map_pow, ← pow_mul] at h; exact h.symm
    obtain ⟨g, hg, h, hh, hgh⟩ :=
      Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu4_zero)
    have hg0 : g.coeff (Finsupp.single 0 4) = 0 := coeff_eq_zero_of_mem_augSpan_pow hg (by simp)
    have hh0 : h.coeff (Finsupp.single 0 4) = 0 := by
      have hh_sub : h ∈ Ideal.span {MvPolynomial.X 1 ^ 2} := by
        rw [← Ideal.span_singleton_pow]
        refine Ideal.pow_right_mono (Ideal.span_le.mpr ?_) 2 hh
        rintro _ (rfl | rfl)
        · rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      exact coeff_eq_zero_of_mem_span_monomial (e₀ := Finsupp.single 1 2)
        (by rwa [← MvPolynomial.X_pow_eq_monomial]) (by simp [Finsupp.single_le_iff])
    have hc := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff (Finsupp.single 0 4)) hgh
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hg0, hh0, add_zero,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
    exact zero_ne_one hc

/-- Repaired base ring $A = k[X] \⧸ (X)^3$ for Example 4.15. -/
abbrev Ex415Base (k : Type u) [Field k] : Type u :=
  MvPolynomial Unit k ⧸
    (Ideal.span (Set.range (MvPolynomial.X : Unit → MvPolynomial Unit k)) ^ 3)

/-- Repaired target ring $B = k[U] \⧸ (U)^3$ for Example 4.15. -/
abbrev Ex415Ring (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 1) k ⧸
    (Ideal.span (Set.range (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) k)) ^ 3)

private theorem ex415Base_ideal_le (k : Type u) [Field k] :
    Ideal.span (Set.range (MvPolynomial.X : Unit → MvPolynomial Unit k)) ^ 3 ≤ augSpan Unit k :=
  Ideal.pow_le_self (by decide)

private theorem ex415Ring_ideal_le (k : Type u) [Field k] :
    Ideal.span (Set.range (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) k)) ^ 3 ≤
      augSpan (Fin 1) k := Ideal.pow_le_self (by decide)

scoped instance instIsLocalRingEx415Base (k : Type u) [Field k] : IsLocalRing (Ex415Base k) :=
  isLocalRing_of_augSpan_pow_le (ex415Base_ideal_le k) le_rfl

scoped instance instIsLocalRingEx415Ring (k : Type u) [Field k] : IsLocalRing (Ex415Ring k) :=
  isLocalRing_of_augSpan_pow_le (ex415Ring_ideal_le k) le_rfl

private def ex415BaseMon : Fin 3 → (Unit →₀ ℕ) := ![0, Finsupp.single () 1, Finsupp.single () 2]

private def ex415RingMon : Fin 3 → (Fin 1 →₀ ℕ) := ![0, Finsupp.single 0 1, Finsupp.single 0 2]

private theorem ex415BaseMon_injective : Function.Injective ex415BaseMon := fun i j h ↦ by
  have h0 := congrArg (fun d : Unit →₀ ℕ ↦ d ()) h
  fin_cases i <;> fin_cases j <;> simp [ex415BaseMon] at h0 ⊢

private theorem ex415RingMon_injective : Function.Injective ex415RingMon := fun i j h ↦ by
  have h0 := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h
  fin_cases i <;> fin_cases j <;> simp [ex415RingMon] at h0 ⊢

private def ex415BaseEquivPi (k : Type u) [Field k] : Ex415Base k ≃ₗ[k] (Fin 3 → k) :=
  quotientEquivPiOfMonomials _ ex415BaseMon ex415BaseMon_injective
    (fun _ hf j ↦ coeff_eq_zero_of_mem_augSpan_pow hf (by fin_cases j <;> simp [ex415BaseMon]))
    (fun e he ↦ monomial_mem_augSpan_pow e (by
      have he_eq : e = Finsupp.single () (e ()) := Finsupp.ext fun _ ↦ by simp
      conv_rhs => rw [he_eq, Finsupp.degree_single]
      by_contra hlt; interval_cases c : e ()
      · exact he ⟨0, by rw [he_eq]; simp [ex415BaseMon]⟩
      · exact he ⟨1, by rw [he_eq]; simp [ex415BaseMon]⟩
      · exact he ⟨2, by rw [he_eq]; simp [ex415BaseMon]⟩) 1)

private def ex415RingEquivPi (k : Type u) [Field k] : Ex415Ring k ≃ₗ[k] (Fin 3 → k) :=
  quotientEquivPiOfMonomials _ ex415RingMon ex415RingMon_injective
    (fun _ hf j ↦ coeff_eq_zero_of_mem_augSpan_pow hf (by fin_cases j <;> simp [ex415RingMon]))
    (fun e he ↦ monomial_mem_augSpan_pow e (by
      have he_eq : e = Finsupp.single 0 (e 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
      conv_rhs => rw [he_eq, Finsupp.degree_single]
      by_contra hlt; interval_cases c : e 0
      · exact he ⟨0, by rw [he_eq]; simp [ex415RingMon]⟩
      · exact he ⟨1, by rw [he_eq]; simp [ex415RingMon]⟩
      · exact he ⟨2, by rw [he_eq]; simp [ex415RingMon]⟩) 1)

scoped instance instFiniteDimensionalEx415Base (k : Type u) [Field k] :
    FiniteDimensional k (Ex415Base k) := Module.Finite.equiv (ex415BaseEquivPi k).symm

scoped instance instFiniteDimensionalEx415Ring (k : Type u) [Field k] :
    FiniteDimensional k (Ex415Ring k) := Module.Finite.equiv (ex415RingEquivPi k).symm

scoped instance instIsArtinianRingEx415Base (k : Type u) [Field k] : IsArtinianRing (Ex415Base k) :=
  isArtinian_of_tower k inferInstance

scoped instance instIsArtinianRingEx415Ring (k : Type u) [Field k] : IsArtinianRing (Ex415Ring k) :=
  isArtinian_of_tower k inferInstance

/-- Local $k$-algebra morphism $A = k[X] \⧸ (X)^3 \to B = k[U] \⧸ (U)^3$ sending $X \mapsto U^2$. -/
def ex415AlgHom (k : Type u) [Field k] : Ex415Base k →ₐ[k] Ex415Ring k :=
  let u : Ex415Ring k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let raw : MvPolynomial Unit k →ₐ[k] Ex415Ring k := MvPolynomial.aeval (fun _ : Unit ↦ u ^ 2)
  Ideal.Quotient.liftₐ (augSpan Unit k ^ 3) raw fun f hf ↦ by
    have hu : u ∈ maximalIdeal (Ex415Ring k) := by
      rw [maximalIdeal_eq_map_augSpan (ex415Ring_ideal_le k)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self 0))
    have hmap : (augSpan Unit k).map raw.toRingHom ≤ maximalIdeal (Ex415Ring k) ^ 2 := by
      rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨⟨⟩, rfl⟩, rfl⟩
      simpa [raw] using Ideal.pow_mem_pow hu 2
    have hp := Ideal.pow_right_mono hmap 3; rw [← pow_mul, ← Ideal.map_pow] at hp
    have hmem : raw.toRingHom f ∈ maximalIdeal (Ex415Ring k) ^ 6 := hp (Ideal.mem_map_of_mem _ hf)
    have hbot3 : maximalIdeal (Ex415Ring k) ^ 3 = ⊥ := by
      rw [maximalIdeal_eq_map_augSpan (ex415Ring_ideal_le k), ← Ideal.map_pow,
        Ideal.map_quotient_self]
    have hbot6 : maximalIdeal (Ex415Ring k) ^ 6 = ⊥ := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hbot3, Ideal.bot_pow (by decide)]
    rwa [hbot6, Ideal.mem_bot] at hmem

/-- Definitional unfolding of `ex415AlgHom`. -/
theorem ex415AlgHom_mk (k : Type u) [Field k] (f : MvPolynomial Unit k) :
    ex415AlgHom k (Ideal.Quotient.mk _ f) =
      MvPolynomial.aeval
        (fun _ : Unit ↦ (Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex415Ring k) ^ 2) f := by rfl

/-- Canonical `Ex415Base k`-algebra structure on `Ex415Ring k` via `ex415AlgHom`. -/
scoped instance instAlgebraEx415Ring (k : Type u) [Field k] :
    Algebra (Ex415Base k) (Ex415Ring k) := RingHom.toAlgebra (ex415AlgHom k).toRingHom

scoped instance instIsScalarTowerEx415Ring (k : Type u) [Field k] :
    IsScalarTower k (Ex415Base k) (Ex415Ring k) := isScalarTower_of_algHom (ex415AlgHom k) rfl

scoped instance instIsLocalHomEx415Ring (k : Type u) [Field k] :
    IsLocalHom (algebraMap (Ex415Base k) (Ex415Ring k)) := by
  refine isLocalHom_of_augQuotHom_comp (ex415Base_ideal_le k) (ex415Ring_ideal_le k)
    (ex415AlgHom k) fun ⟨⟩ ↦ ?_
  have hu : (Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex415Ring k) ∈
      maximalIdeal (Ex415Ring k) := by
    rw [maximalIdeal_eq_map_augSpan (ex415Ring_ideal_le k)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self 0))
  rw [ex415AlgHom_mk]
  simpa using Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow hu 2)

scoped instance instModuleFiniteEx415Ring (k : Type u) [Field k] :
    Module.Finite (Ex415Base k) (Ex415Ring k) :=
  Module.Finite.of_restrictScalars_finite k (Ex415Base k) (Ex415Ring k)

/-- The $B$-module $M = B \⧸ (U^2)$ of the repaired Example 4.15. -/
abbrev Ex415Module (k : Type u) [Field k] : Type u :=
  Ex415Ring k ⧸ Ideal.span {(Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex415Ring k) ^ 2}

scoped instance instModuleFiniteEx415Module (k : Type u) [Field k] :
    Module.Finite (Ex415Ring k) (Ex415Module k) :=
  Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

scoped instance instModuleFiniteBaseEx415Module (k : Type u) [Field k] :
    Module.Finite (Ex415Base k) (Ex415Module k) :=
  Module.Finite.trans (Ex415Ring k) (Ex415Module k)

private theorem ex415_ring_and_module_props (k : Type u) [Field k] :
    let A := Ex415Base k
    let B := Ex415Ring k
    let u : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
    maximalIdeal A ^ 2 ≠ ⊥ ∧
      (maximalIdeal A).map (algebraMap A B) = Ideal.span {u ^ 2} ∧
      Module.finrank k A = 3 ∧
      Module.finrank k B = 3 ∧
      Module.finrank k (Ex415Module k) = 2 ∧
      Module.finrank k ((maximalIdeal A ^ 2).restrictScalars k) = 1 := by
  let A := Ex415Base k
  let B := Ex415Ring k
  let x : A := Ideal.Quotient.mk _ (MvPolynomial.X ())
  let u : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  have hx_mem : x ∈ maximalIdeal A := by
    rw [maximalIdeal_eq_map_augSpan (ex415Base_ideal_le k)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self ()))
  have hx2_ne : x ^ 2 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun a ↦ ex415BaseEquivPi k a 2) h0; rw [map_zero, Pi.zero_apply] at hc
    change (MvPolynomial.X () ^ 2 : MvPolynomial Unit k).coeff (ex415BaseMon 2) = 0 at hc
    have hm2 : ex415BaseMon 2 = Finsupp.single () 2 := rfl
    rw [MvPolynomial.X_pow_eq_monomial, hm2, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
    exact one_ne_zero hc
  have hsq_ne : maximalIdeal A ^ 2 ≠ ⊥ := fun hb ↦
    hx2_ne (Ideal.mem_bot.mp (hb ▸ Ideal.pow_mem_pow hx_mem 2))
  have hmaxA : maximalIdeal A = Ideal.span {x} := by
    rw [maximalIdeal_eq_map_augSpan (ex415Base_ideal_le k), Ideal.map_span]
    congr 1; ext a; simp [x, Unique.exists_iff, eq_comm]
  have hmap_max : (maximalIdeal A).map (algebraMap A B) = Ideal.span {u ^ 2} := by
    rw [hmaxA, Ideal.map_span, Set.image_singleton]
    congr 1; apply congrArg Set.singleton
    change ex415AlgHom k x = u ^ 2; rw [ex415AlgHom_mk, MvPolynomial.aeval_X]
  have hfinA : Module.finrank k A = 3 := by
    rw [(ex415BaseEquivPi k).finrank_eq, Module.finrank_fin_fun]
  have hfinB : Module.finrank k B = 3 := by
    rw [(ex415RingEquivPi k).finrank_eq, Module.finrank_fin_fun]
  have hdim_u2 : Module.finrank k ((Ideal.span {u ^ 2}).restrictScalars k) = 1 := by
    refine finrank_submodule_of_coords (ex415RingEquivPi k) _ ![2]
      (fun i j _ ↦ Subsingleton.elim i j) (fun j ↦ ?_) (fun b hb l hl ↦ ?_)
    · fin_cases j
      change (ex415RingEquivPi k).symm (Pi.single 2 1) ∈ Ideal.span {u ^ 2}
      have hsym : (ex415RingEquivPi k).symm (Pi.single 2 1) = u ^ 2 := by
        rw [ex415RingEquivPi]
        rw [quotientEquivPi_symm_single (hmon_inj := ex415RingMon_injective)]
        change Ideal.Quotient.mk _ (MvPolynomial.monomial (Finsupp.single 0 2) 1) = _
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      rw [hsym]; exact Ideal.subset_span rfl
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hco : ex415RingEquivPi k (u ^ 2 * Ideal.Quotient.mk _ f) l =
          (MvPolynomial.X 0 ^ 2 * f : MvPolynomial (Fin 1) k).coeff (ex415RingMon l) := rfl
      rw [hco, MvPolynomial.X_pow_eq_monomial, coeff_monomial_one_mul]
      fin_cases l
      · rw [ite_eq_right (by simp [ex415RingMon])]
      · rw [ite_eq_right (by simp [ex415RingMon])]
      · exact (hl ⟨0, rfl⟩).elim
  have hfinM : Module.finrank k (Ex415Module k) = 2 := by
    let U2 : Submodule k B := (Ideal.span {u ^ 2}).restrictScalars k
    have hq := Submodule.finrank_quotient_add_finrank U2
    have heq_q : Module.finrank k (B ⧸ U2) = Module.finrank k (Ex415Module k) :=
      (Submodule.Quotient.restrictScalarsEquiv k (Ideal.span {u ^ 2})).finrank_eq
    rw [heq_q, hdim_u2, hfinB] at hq; omega
  have hdim_mA2 : Module.finrank k ((maximalIdeal A ^ 2).restrictScalars k) = 1 := by
    refine finrank_submodule_of_coords (ex415BaseEquivPi k) _ ![2]
      (fun i j _ ↦ Subsingleton.elim i j) (fun j ↦ ?_) (fun a ha l hl ↦ ?_)
    · fin_cases j
      rw [maximalIdeal_eq_map_augSpan (ex415Base_ideal_le k), ← Ideal.map_pow]
      have hsym : (ex415BaseEquivPi k).symm (Pi.single 2 1) =
          Ideal.Quotient.mk _ (MvPolynomial.monomial (ex415BaseMon 2) 1) := by
        rw [ex415BaseEquivPi]
        exact quotientEquivPi_symm_single _ _ ex415BaseMon_injective _ _ 2
      change (ex415BaseEquivPi k).symm (Pi.single 2 1) ∈ _
      rw [hsym]
      exact Ideal.mem_map_of_mem _ (monomial_mem_augSpan_pow _ (by simp [ex415BaseMon]) 1)
    · rw [maximalIdeal_eq_map_augSpan (ex415Base_ideal_le k), ← Ideal.map_pow] at ha
      obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
      fin_cases l
      · exact coeff_eq_zero_of_mem_augSpan_pow hf (by simp [ex415BaseMon])
      · exact coeff_eq_zero_of_mem_augSpan_pow hf (by simp [ex415BaseMon])
      · exact (hl ⟨0, rfl⟩).elim
  exact ⟨hsq_ne, hmap_max, hfinA, hfinB, hfinM, hdim_mA2⟩

private theorem ex415_pB_props (k : Type u) [Field k] :
    let A := Ex415Base k
    let B := Ex415Ring k
    let u : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
    let pB : (Fin 2 → A) →ₗ[A] B := Fintype.linearCombination A ![1, u]
    Function.Surjective pB ∧
      (∀ v : Fin 2 → A, pB v ∈ Ideal.span {u ^ 2} ↔
        v ∈ maximalIdeal A • (⊤ : Submodule A (Fin 2 → A))) ∧
      (∀ S : Submodule A (Fin 2 → A),
        (⊤ : Submodule A S).spanFinrank +
          Module.finrank k ((maximalIdeal A • S).restrictScalars k) =
          Module.finrank k (S.restrictScalars k)) := by
  obtain ⟨-, hmap_max, -, -, -, -⟩ := ex415_ring_and_module_props k
  let A := Ex415Base k
  let B := Ex415Ring k
  let x : A := Ideal.Quotient.mk _ (MvPolynomial.X ())
  let u : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let pB : (Fin 2 → A) →ₗ[A] B := Fintype.linearCombination A ![1, u]
  have hx_smul (b : B) : x • b = u ^ 2 * b := by
    change ex415AlgHom k x * b = _; rw [ex415AlgHom_mk, MvPolynomial.aeval_X]
  have hpB_apply (v : Fin 2 → A) : pB v = (v 0 : A) • (1 : B) + (v 1 : A) • u := by
    simp [pB, Fintype.linearCombination_apply]
  have h0s (b : B) : (0 : A) • b = 0 := zero_smul A b
  have h1s (b : B) : (1 : A) • b = b := one_smul A b
  have hpB_surj : Function.Surjective pB := fun b ↦ by
    rw [← LinearMap.mem_range, ← (ex415RingEquivPi k).symm_apply_apply b]
    change ∑ j : Fin 3, (ex415RingEquivPi k b j) •
      Ideal.Quotient.mk _ (MvPolynomial.monomial (ex415RingMon j) 1) ∈ LinearMap.range pB
    refine sum_mem fun j _ ↦ ?_
    rw [← IsScalarTower.algebraMap_smul A (ex415RingEquivPi k b j)]
    refine Submodule.smul_mem _ _ ?_
    have hm (m : ℕ) : (Ideal.Quotient.mk _ (MvPolynomial.monomial (Finsupp.single 0 m) 1) : B) =
        u ^ m := by rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    fin_cases j
    · exact ⟨![1, 0], by rw [hpB_apply]; simp [ex415RingMon, h0s, h1s]⟩
    · exact ⟨![0, 1], by rw [hpB_apply]; simp [ex415RingMon, hm 1, h0s, h1s]⟩
    · exact ⟨![x, 0], by rw [hpB_apply]; simp [ex415RingMon, hm 2, h0s, hx_smul]⟩
  have hpB_mem_u2 (v : Fin 2 → A) :
      pB v ∈ Ideal.span {u ^ 2} ↔ v ∈ maximalIdeal A • (⊤ : Submodule A (Fin 2 → A)) := by
    rw [mem_ideal_smul_top_pi_iff]; refine ⟨fun hv i ↦ ?_, fun hv ↦ ?_⟩
    · let ε := augQuotHom (ex415Base_ideal_le k)
      have hdec (j : Fin 2) : v j - algebraMap k A (ε (v j)) ∈ maximalIdeal A := by
        rw [maximalIdeal_eq_ker_augQuotHom (ex415Base_ideal_le k), RingHom.mem_ker]
        change ε (v j - algebraMap k A (ε (v j))) = 0
        rw [map_sub, ε.commutes]; simp
      have hsm (j : Fin 2) (b₀ : B) :
          (v j - algebraMap k A (ε (v j))) • b₀ ∈ Ideal.span {u ^ 2} := by
        rw [← hmap_max, Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hdec j))
      have hlin : ε (v 0) • (1 : B) + ε (v 1) • u ∈ Ideal.span {u ^ 2} := by
        have hsub : (ε (v 0) • (1 : B) + ε (v 1) • u) - pB v =
            -((v 0 - algebraMap k A (ε (v 0))) • (1 : B) +
              (v 1 - algebraMap k A (ε (v 1))) • u) := by
          rw [hpB_apply, ← IsScalarTower.algebraMap_smul A (ε (v 0)) (1 : B),
            ← IsScalarTower.algebraMap_smul A (ε (v 1)) u]
          simp only [sub_smul]; abel
        have hm := add_mem (neg_mem (add_mem (hsm 0 1) (hsm 1 u))) hv
        rwa [← hsub, sub_add_cancel] at hm
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hlin
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [maximalIdeal_eq_ker_augQuotHom (ex415Base_ideal_le k), RingHom.mem_ker]
      change ε (v i) = 0
      have hlhs : ε (v 0) • (1 : B) + ε (v 1) • u =
          Ideal.Quotient.mk _
            (MvPolynomial.C (ε (v 0)) + MvPolynomial.C (ε (v 1)) * MvPolynomial.X 0) := by
        simp [Algebra.smul_def, u]; rfl
      rw [hlhs] at hr
      have hc (j : Fin 3) :
          (MvPolynomial.C (ε (v 0)) + MvPolynomial.C (ε (v 1)) * MvPolynomial.X 0 :
            MvPolynomial (Fin 1) k).coeff (ex415RingMon j) =
            (MvPolynomial.X 0 ^ 2 * f : MvPolynomial (Fin 1) k).coeff (ex415RingMon j) := by
        have hj := congrArg (fun b ↦ ex415RingEquivPi k b j) hr
        change ex415RingEquivPi k (Ideal.Quotient.mk _ _) j =
          ex415RingEquivPi k (Ideal.Quotient.mk _ (MvPolynomial.X 0 ^ 2 * f)) j at hj
        exact hj
      fin_cases i
      · have h0 := hc 0
        rw [MvPolynomial.X_pow_eq_monomial, coeff_monomial_one_mul,
          ite_eq_right (by simp [ex415RingMon])] at h0
        simpa [ex415RingMon, MvPolynomial.X] using h0
      · have h1 := hc 1
        rw [MvPolynomial.X_pow_eq_monomial, coeff_monomial_one_mul,
          ite_eq_right (by simp [ex415RingMon])] at h1
        have hne01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun he ↦ by
          have := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) he; simp at this
        simpa [ex415RingMon, MvPolynomial.X, hne01] using h1
    · rw [hpB_apply]; refine add_mem ?_ ?_
      · rw [← hmap_max, Algebra.smul_def, mul_one]; exact Ideal.mem_map_of_mem _ (hv 0)
      · rw [← hmap_max, Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hv 1))
  have hspan_of_ker (S : Submodule A (Fin 2 → A)) :
      (⊤ : Submodule A S).spanFinrank + Module.finrank k ((maximalIdeal A • S).restrictScalars k) =
        Module.finrank k (S.restrictScalars k) := by
    have : FiniteDimensional k S :=
      FiniteDimensional.of_injective (S.subtype.restrictScalars k) Subtype.val_injective
    have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex415Base_ideal_le k) (⊤ : Submodule A S)
    have htop : Module.finrank k ((⊤ : Submodule A S).restrictScalars k) = Module.finrank k S :=
      finrank_top k S
    have hsm : Module.finrank k ((maximalIdeal A • (⊤ : Submodule A S)).restrictScalars k) =
        Module.finrank k ((maximalIdeal A • S).restrictScalars k) := by
      have hm : Submodule.map (S.subtype.restrictScalars k)
          ((maximalIdeal A • (⊤ : Submodule A S)).restrictScalars k) =
            (maximalIdeal A • S).restrictScalars k := by
        ext v; rw [Submodule.mem_map]
        change (∃ y : S, y ∈ maximalIdeal A • (⊤ : Submodule A S) ∧ S.subtype y = v) ↔
          v ∈ maximalIdeal A • S
        rw [← Submodule.mem_map, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      rw [← hm]
      exact (Submodule.equivMapOfInjective (S.subtype.restrictScalars k) Subtype.val_injective
        _).finrank_eq
    rw [htop, hsm] at hs; exact hs
  exact ⟨hpB_surj, hpB_mem_u2, hspan_of_ker⟩

private theorem ex415_torsionRatio_B (k : Type u) [Field k] :
    torsionRatio (Ex415Base k) (Ex415Ring k) = 1 := by
  obtain ⟨hsq_ne, -, -, hfinB, hfinM, -⟩ := ex415_ring_and_module_props k
  obtain ⟨hpB_surj, hpB_mem_u2, hspan_of_ker⟩ := ex415_pB_props k
  let A := Ex415Base k
  let B := Ex415Ring k
  let M := Ex415Module k
  let x : A := Ideal.Quotient.mk _ (MvPolynomial.X ())
  let u : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let pB : (Fin 2 → A) →ₗ[A] B := Fintype.linearCombination A ![1, u]
  have hx_mem : x ∈ maximalIdeal A := by
    rw [maximalIdeal_eq_map_augSpan (ex415Base_ideal_le k)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self ()))
  have hx_smul (b : B) : x • b = u ^ 2 * b := by
    change ex415AlgHom k x * b = _; rw [ex415AlgHom_mk, MvPolynomial.aeval_X]
  have hu3 : u ^ 3 = 0 := by
    change (Ideal.Quotient.mk _ (MvPolynomial.X 0 ^ 3) : B) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) 3
  have hx3 : x ^ 3 = 0 := by
    change (Ideal.Quotient.mk _ (MvPolynomial.X () ^ 3) : A) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self ())) 3
  have hmaxA : maximalIdeal A = Ideal.span {x} := by
    rw [maximalIdeal_eq_map_augSpan (ex415Base_ideal_le k), Ideal.map_span]
    congr 1; ext a; simp [x, Unique.exists_iff, eq_comm]
  have hx2_ne : x ^ 2 ≠ 0 := fun h0 ↦ hsq_ne (by
    rw [hmaxA, Ideal.span_singleton_pow, h0, Ideal.span_singleton_eq_bot])
  have hu2_ne : u ^ 2 ≠ 0 := fun h0 ↦ by
    have hq := Submodule.finrank_quotient_add_finrank ((Ideal.span {u ^ 2}).restrictScalars k)
    have heq_q : Module.finrank k (B ⧸ (Ideal.span {u ^ 2}).restrictScalars k) =
        Module.finrank k M :=
      (Submodule.Quotient.restrictScalarsEquiv k (Ideal.span {u ^ 2})).finrank_eq
    have hbot : (Ideal.span {u ^ 2}).restrictScalars k = ⊥ := by ext b; simp [h0]
    rw [heq_q, hbot, finrank_bot, hfinM, hfinB] at hq; omega
  have hpB_apply (v : Fin 2 → A) : pB v = (v 0 : A) • (1 : B) + (v 1 : A) • u := by
    simp [pB, Fintype.linearCombination_apply]
  have h0s (b : B) : (0 : A) • b = 0 := zero_smul A b
  have hpB_ker : LinearMap.ker pB ≤ maximalIdeal A • ⊤ := fun v hv ↦
    (hpB_mem_u2 v).mp (by rw [LinearMap.mem_ker.mp hv]; exact zero_mem _)
  let KB := LinearMap.ker pB
  have hKB_dim : Module.finrank k (KB.restrictScalars k) = 3 := by
    have hfinA : Module.finrank k A = 3 := (ex415_ring_and_module_props k).2.2.1
    have hs : Function.Surjective (pB.restrictScalars k) := hpB_surj
    have hrn := LinearMap.finrank_range_add_finrank_ker (pB.restrictScalars k)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, hfinA, hfinB] at hrn
    change 3 + Module.finrank k (KB.restrictScalars k) = 2 * 3 at hrn; omega
  have hKB_smul_eq : maximalIdeal A • KB = Submodule.span A {![0, x ^ 2]} := by
    refine le_antisymm (Submodule.smul_le.mpr fun a ha v hv ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rw [hmaxA] at ha; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have hv_m := (mem_ideal_smul_top_pi_iff _ v).mp (hpB_ker hv)
      obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp (hmaxA ▸ hv_m 0)
      obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp (hmaxA ▸ hv_m 1)
      have hv1_u : v 1 • u = 0 := by
        rw [hr₁, mul_comm x r₁, mul_smul, hx_smul, ← pow_succ, hu3, smul_zero]
      have hv0_0 : v 0 • (1 : B) = 0 := by
        have h0 : pB v = 0 := hv; rw [hpB_apply, hv1_u, add_zero] at h0; exact h0
      have hr₀_m : r₀ ∈ maximalIdeal A := by
        by_contra hnot
        obtain ⟨u₀, rfl⟩ :=
          (show IsUnit r₀ by rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at hnot)
        have hu2_0 : u ^ 2 = 0 := by
          have h := congrArg ((↑u₀⁻¹ : A) • ·) hv0_0
          change (↑u₀⁻¹ : A) • (v 0 • (1 : B)) = (↑u₀⁻¹ : A) • (0 : B) at h
          rw [smul_zero, hr₀, ← mul_smul, mul_comm x ↑u₀, ← mul_assoc, Units.inv_mul, one_mul,
            hx_smul, mul_one] at h
          exact h
        exact hu2_ne hu2_0
      obtain ⟨s₀, rfl⟩ := Ideal.mem_span_singleton.mp (hmaxA ▸ hr₀_m)
      have ha0 : (x * r) * v 0 = 0 := by rw [hr₀]; ring_nf; rw [hx3]; ring
      have heq_vec : (x * r) • v = (r * r₁) • ![0, x ^ 2] := by
        ext i; fin_cases i
        · simp [ha0]
        · simp [hr₁]; ring
      rw [heq_vec]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have hr2_mem : ![0, x] ∈ KB := by
        rw [LinearMap.mem_ker, hpB_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero, h0s, zero_add, hx_smul, ← pow_succ, hu3]
      have hmul : x • (![0, x] : Fin 2 → A) = ![0, x ^ 2] := by
        ext i; fin_cases i <;> simp [pow_two]
      rw [← hmul]; exact Submodule.smul_mem_smul hx_mem hr2_mem
  have hKB_smul_dim : Module.finrank k ((maximalIdeal A • KB).restrictScalars k) = 1 := by
    rw [hKB_smul_eq]
    let SA : Submodule k (Fin 2 → A) := (Submodule.span A {![0, x ^ 2]}).restrictScalars k
    let f1 : k →ₗ[k] SA :=
      { toFun := fun c ↦ ⟨c • ![0, x ^ 2], SA.smul_mem c (Submodule.subset_span rfl)⟩,
        map_add' := fun _ _ ↦ by ext1; simp [add_smul],
        map_smul' := fun _ _ ↦ by ext1; simp [mul_smul] }
    have hf1_surj : Function.Surjective f1 := fun ⟨w, hw⟩ ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      let ε := augQuotHom (ex415Base_ideal_le k)
      have hdec : a - algebraMap k A (ε a) ∈ maximalIdeal A := by
        rw [maximalIdeal_eq_ker_augQuotHom (ex415Base_ideal_le k), RingHom.mem_ker]
        change ε (a - algebraMap k A (ε a)) = 0
        rw [map_sub, ε.commutes]; simp
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hmaxA ▸ hdec)
      refine ⟨ε a, Subtype.ext ?_⟩
      change ε a • (![0, x ^ 2] : Fin 2 → A) = a • ![0, x ^ 2]
      have h0 : (a - algebraMap k A (ε a)) • (![0, x ^ 2] : Fin 2 → A) = 0 := by
        rw [hr]; ext i; fin_cases i
        · simp
        · simp; ring_nf; rw [hx3]; ring
      rw [sub_smul, IsScalarTower.algebraMap_smul, sub_eq_zero] at h0; exact h0.symm
    have hle1 : Module.finrank k SA ≤ 1 := by
      have h := LinearMap.finrank_range_le f1
      rwa [LinearMap.range_eq_top.mpr hf1_surj, finrank_top, Module.finrank_self] at h
    have : Nontrivial SA :=
      ⟨⟨![0, x ^ 2], Submodule.subset_span rfl⟩, 0,
        fun h ↦ hx2_ne (congrFun (congrArg Subtype.val h) 1)⟩
    have hpos : 0 < Module.finrank k SA := Module.finrank_pos
    change Module.finrank k SA = 1; omega
  have hr := torsionRatio_eq_spanFinrank_ker_div A B pB hpB_surj hpB_ker
  have hs := hspan_of_ker KB; rw [hKB_smul_dim, hKB_dim] at hs
  have hsp : (⊤ : Submodule A KB).spanFinrank = 2 := by omega
  rw [hr.2, hsp]; norm_num

private theorem ex415_torsionRatio_M (k : Type u) [Field k] :
    torsionRatio (Ex415Base k) (Ex415Module k) = 1 := by
  obtain ⟨-, -, hfinA, -, -, hdim_mA2⟩ := ex415_ring_and_module_props k
  obtain ⟨hpB_surj, hpB_mem_u2, hspan_of_ker⟩ := ex415_pB_props k
  let A := Ex415Base k
  let B := Ex415Ring k
  let M := Ex415Module k
  let u : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let pB : (Fin 2 → A) →ₗ[A] B := Fintype.linearCombination A ![1, u]
  let qM : B →ₗ[A] M := (Ideal.Quotient.mkₐ A (Ideal.span {u ^ 2})).toLinearMap
  let pM : (Fin 2 → A) →ₗ[A] M := qM ∘ₗ pB
  have hpM_surj : Function.Surjective pM := Ideal.Quotient.mk_surjective.comp hpB_surj
  have hpM_ker_eq : LinearMap.ker pM = maximalIdeal A • ⊤ := by
    ext v; change Ideal.Quotient.mk (Ideal.span {u ^ 2}) (pB v) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact hpB_mem_u2 v
  let KM := LinearMap.ker pM
  have hKM_dim : Module.finrank k (KM.restrictScalars k) = 4 := by
    let I1A := (maximalIdeal A).restrictScalars k
    let e1 : ((maximalIdeal A • (⊤ : Submodule A (Fin 2 → A))).restrictScalars k) ≃ₗ[k]
        (Fin 2 → I1A) := LinearEquiv.ofLinearMap
      { toFun := fun z i ↦ ⟨z.1 i, (mem_ideal_smul_top_pi_iff _ z.1).mp z.2 i⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      { toFun := fun g ↦ ⟨fun i ↦ (g i).1, (mem_ideal_smul_top_pi_iff _ _).mpr fun i ↦ (g i).2⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
    have hdim_mA : Module.finrank k I1A = 2 := by
      have hq := Submodule.finrank_quotient_add_finrank I1A
      let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
      have hker_aug := maximalIdeal_eq_ker_augQuotHom (ex415Base_ideal_le k)
      let eRes : (A ⧸ I1A) ≃ₗ[k] k := LinearEquiv.ofLinearMap
        (I1A.liftQ (augQuotHom (ex415Base_ideal_le k)).toLinearMap fun r hr ↦ by
          have hr' : r ∈ maximalIdeal A := hr; rwa [hker_aug, RingHom.mem_ker] at hr')
        ((Submodule.Quotient.restrictScalarsEquiv k (maximalIdeal A)).symm.toLinearMap ∘ₗ
          Algebra.linearMap k (A ⧸ maximalIdeal A))
        (LinearMap.ext fun c ↦ (augQuotHom (ex415Base_ideal_le k)).commutes c)
        (LinearMap.ext fun q ↦ by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change Submodule.Quotient.mk
            (algebraMap k A (augQuotHom (ex415Base_ideal_le k) r)) = Submodule.Quotient.mk r
          rw [Submodule.Quotient.eq]
          change algebraMap k A (augQuotHom (ex415Base_ideal_le k) r) - r ∈ maximalIdeal A
          rw [hker_aug, RingHom.mem_ker, map_sub]; simp)
      rw [eRes.finrank_eq, Module.finrank_self, hfinA] at hq; omega
    change Module.finrank k ((LinearMap.ker pM).restrictScalars k) = 4
    rw [hpM_ker_eq, e1.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, hdim_mA]
  have hKM_smul_dim : Module.finrank k ((maximalIdeal A • KM).restrictScalars k) = 2 := by
    have hsm : maximalIdeal A • KM = (maximalIdeal A ^ 2) • (⊤ : Submodule A (Fin 2 → A)) := by
      change maximalIdeal A • LinearMap.ker pM = _
      rw [hpM_ker_eq, ← Submodule.smul_assoc, Ideal.smul_eq_mul, pow_two]
    rw [hsm]
    let I2A := (maximalIdeal A ^ 2).restrictScalars k
    let e2 : (((maximalIdeal A ^ 2) • (⊤ : Submodule A (Fin 2 → A))).restrictScalars k) ≃ₗ[k]
        (Fin 2 → I2A) := LinearEquiv.ofLinearMap
      { toFun := fun z i ↦ ⟨z.1 i, (mem_ideal_smul_top_pi_iff _ z.1).mp z.2 i⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      { toFun := fun g ↦ ⟨fun i ↦ (g i).1, (mem_ideal_smul_top_pi_iff _ _).mpr fun i ↦ (g i).2⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
    rw [e2.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      hdim_mA2]
  have hr := torsionRatio_eq_spanFinrank_ker_div A M pM hpM_surj hpM_ker_eq.le
  have hs := hspan_of_ker KM; rw [hKM_smul_dim, hKM_dim] at hs
  have hsp : (⊤ : Submodule A KM).spanFinrank = 2 := by omega
  rw [hr.2, hsp]; norm_num

/-- Repaired Example 4.15: for
$A = k[X] \⧸ (X^3) \to B = k[U] \⧸ (U^3)$ ($X \mapsto U^2$) and $M = B \⧸ (U^2)$,
$\mathfrak{m}_A^2 \ne 0$, $t_A(M) = t_A(B) = 1$ (so $t_A(M) \le t_A(B)$), and
$M \⧸ \mathfrak{m}_A M$ is free over $B \⧸ \mathfrak{m}_A B$, yet $M$ is not free over $B$. -/
theorem repaired_example_4_15 (k : Type u) [Field k] :
    maximalIdeal (Ex415Base k) ^ 2 ≠ ⊥ ∧
      torsionRatio (Ex415Base k) (Ex415Ring k) = 1 ∧
      torsionRatio (Ex415Base k) (Ex415Module k) = 1 ∧
      torsionRatio (Ex415Base k) (Ex415Module k) ≤ torsionRatio (Ex415Base k) (Ex415Ring k) ∧
      Module.Free
        (Ex415Ring k ⧸
          (maximalIdeal (Ex415Base k)).map (algebraMap (Ex415Base k) (Ex415Ring k)))
        (Ex415Module k ⧸
          ((maximalIdeal (Ex415Base k)).map (algebraMap (Ex415Base k) (Ex415Ring k)) •
            (⊤ : Submodule (Ex415Ring k) (Ex415Module k)))) ∧
      ¬ Module.Free (Ex415Ring k) (Ex415Module k) := by
  obtain ⟨hsq_ne, hmap_max, -, hfinB, hfinM, -⟩ := ex415_ring_and_module_props k
  have htB : torsionRatio (Ex415Base k) (Ex415Ring k) = 1 := ex415_torsionRatio_B k
  have htM : torsionRatio (Ex415Base k) (Ex415Module k) = 1 := ex415_torsionRatio_M k
  let A := Ex415Base k
  let B := Ex415Ring k
  let M := Ex415Module k
  let u : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  have hfree_spe : Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (M ⧸ ((maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B M))) := by
    let IB := (maximalIdeal A).map (algebraMap A B)
    have hbot : IB • (⊤ : Submodule B M) = ⊥ := by
      rw [eq_bot_iff]; refine Submodule.smul_le.mpr fun b hb m _ ↦ ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
      have hb' : b ∈ Ideal.span {u ^ 2} := hmap_max ▸ hb
      change Ideal.Quotient.mk (Ideal.span {u ^ 2}) (b * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right r _ hb'
    let eB_lin : (B ⧸ IB) ≃ₗ[B] (M ⧸ (IB • (⊤ : Submodule B M))) :=
      (Submodule.quotEquivOfEq IB (Ideal.span {u ^ 2}) hmap_max).trans
        (Submodule.quotEquivOfEqBot _ hbot).symm
    exact Module.Free.of_equiv (eB_lin.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  have hnot_free : ¬ Module.Free B M := fun hf ↦ by
    let ι := Module.Free.ChooseBasisIndex B M
    let eM : M ≃ₗ[B] (ι → B) :=
      (Module.Free.chooseBasis B M).repr.trans (Finsupp.linearEquivFunOnFinite B B ι)
    have hcard : Module.finrank k M = Fintype.card ι * 3 := by
      rw [(eM.restrictScalars k).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, hfinB]
    rw [hfinM] at hcard; omega
  exact ⟨hsq_ne, htB, htM, by rw [htM, htB], hfree_spe, hnot_free⟩

end Example415

end Papers.arxiv_2204_07006
