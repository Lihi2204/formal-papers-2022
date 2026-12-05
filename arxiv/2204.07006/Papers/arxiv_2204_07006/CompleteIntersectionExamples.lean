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

public import PaperLib.RingTheory.Artinian.SocleFreeness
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
# Example 4.10: Non-Complete-Intersection Fibers and Positive Torsion Ratio Bounds

Formalization of Example 4.10 (, `balanced.tex:930–943`) of
Sylvain Brochard, *Independent sequences and freeness criteria* (`arXiv:2204.07006`), over an
arbitrary field `k` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07006.Ex410Base`, `Papers.arxiv_2204_07006.Ex410RingA`,
  `Papers.arxiv_2204_07006.ex410PresentationA`,
  `Papers.arxiv_2204_07006.torsionRatio_ex410RingA`,
  `Papers.arxiv_2204_07006.example_4_10_a`: Example 4.10(a), showing that for
  $A = k[x, y, z] / (x, y, z)^2 \to B = k[u, v] / (u, v)^4$ sending $(x, y, z) \mapsto
  (u^2, uv, v^2)$, $B / \mathfrak{m}_A B$ is not a complete intersection and
  $t_A(B) = 2 / 3 < 1 = \mathrm{edim}(A) - \mathrm{edim}(B)$.
* `Papers.arxiv_2204_07006.Ex410RingB`, `Papers.arxiv_2204_07006.torsionRatio_ex410RingB`,
  `Papers.arxiv_2204_07006.one_le_torsionRatio_of_module_ex410RingB`,
  `Papers.arxiv_2204_07006.torsionRatio_eq_one_iff_free_ex410RingB`,
  `Papers.arxiv_2204_07006.not_one_le_torsionRatio_punit_ex410RingB`,
  `Papers.arxiv_2204_07006.example_4_10_b`: Example 4.10(b), showing that for
  $B' = k[u, v] / ((u, v)^4 + (v^3))$, $B' / \mathfrak{m}_A B'$ is not a complete intersection,
  every nontrivial finite $B'$-module $M$ satisfies $1 \le t_A(M)$ with $t_A(M) = 1$ if and only
  if $M$ is free over $B'$, while the zero module `PUnit` is free and finite with $t_A(0) = 0$.

## Source correspondence

* Example 4.10 (, `balanced.tex:930–943`): `example_4_10_a`,
  `not_one_le_torsionRatio_punit_ex410RingB`, and `example_4_10_b`.

## Formalization Notes

* In Example 4.10(b) (, `arXiv:2204.07006`,
  `balanced.tex:940–942`), the literal statement claims $t_A(M) \ge 1$ for every finite
  $B'$-module $M$, whereas Definition 4.2 (`balanced.tex:778`) defines $t_A(0) = 0$. The zero
  module `PUnit.{u + 1}` is finite and free over `Ex410RingB k` yet satisfies
  `torsionRatio (Ex410Base k) PUnit.{u + 1} = 0` (`not_one_le_torsionRatio_punit_ex410RingB`).
  Adding `[Nontrivial M]` ($M \ne 0$) repairs `one_le_torsionRatio_of_module_ex410RingB`,
  `torsionRatio_eq_one_iff_free_ex410RingB`, and `example_4_10_b` (see
  `README.md#formalization-notes` #4).
-/

public noncomputable section

open IsLocalRing
open scoped TensorProduct Pointwise

namespace Papers.arxiv_2204_07006

open scoped Papers.arxiv_2204_07006

universe u

/-! ### 1. Example 4.10(a): Failure of $t_A(B) \ge \mathrm{edim}(A) - \mathrm{edim}(B)$ -/

section Example410a

/-- The base ring $A = k[X_0, X_1, X_2] \⧸ (X_0, X_1, X_2)^2$ of Example 4.10. -/
abbrev Ex410Base (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 3) k ⧸
    (Ideal.span (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)) ^ 2)

private theorem ex410Base_ideal_le (k : Type u) [Field k] :
    Ideal.span (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)) ^ 2 ≤
      augSpan (Fin 3) k := Ideal.pow_le_self (by decide)

scoped instance instIsLocalRingEx410Base (k : Type u) [Field k] : IsLocalRing (Ex410Base k) :=
  isLocalRing_of_augSpan_pow_le (ex410Base_ideal_le k) le_rfl

private def ex410BaseMon : Fin 4 → (Fin 3 →₀ ℕ) :=
  ![0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1]

private theorem ex410BaseMon_injective : Function.Injective ex410BaseMon := fun i j h ↦ by
  have h012 := congrArg (fun d : Fin 3 →₀ ℕ ↦ (d 0, d 1, d 2)) h
  fin_cases i <;> fin_cases j <;> simp [ex410BaseMon] at h012 ⊢

private def ex410BaseEquivPi (k : Type u) [Field k] : Ex410Base k ≃ₗ[k] (Fin 4 → k) :=
  quotientEquivPiOfMonomials _ ex410BaseMon ex410BaseMon_injective
    (fun _ hf j ↦ coeff_eq_zero_of_mem_augSpan_pow hf
      (by fin_cases j <;> simp [ex410BaseMon, degree_fin_three]))
    (fun e he ↦ monomial_mem_augSpan_pow e (by
      rw [degree_fin_three]; by_contra hlt
      have hc : (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0) ∨ (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0) ∨
          (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0) ∨ (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1) := by omega
      rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact he ⟨0, by rw [finsupp_fin_three_eq e, h0, h1, h2]; simp [ex410BaseMon]⟩
      · exact he ⟨1, by rw [finsupp_fin_three_eq e, h0, h1, h2]; simp [ex410BaseMon]⟩
      · exact he ⟨2, by rw [finsupp_fin_three_eq e, h0, h1, h2]; simp [ex410BaseMon]⟩
      · exact he ⟨3, by rw [finsupp_fin_three_eq e, h0, h1, h2]; simp [ex410BaseMon]⟩) 1)

scoped instance instFiniteDimensionalEx410Base (k : Type u) [Field k] :
    FiniteDimensional k (Ex410Base k) := Module.Finite.equiv (ex410BaseEquivPi k).symm

scoped instance instIsArtinianRingEx410Base (k : Type u) [Field k] : IsArtinianRing (Ex410Base k) :=
  isArtinian_of_tower k inferInstance

/-- The local Artin $k$-algebra $A = k[X_0, X_1, X_2] \⧸ (X_0, X_1, X_2)^2$ has dimension $4$. -/
theorem finrank_ex410Base (k : Type u) [Field k] : Module.finrank k (Ex410Base k) = 4 := by
  rw [(ex410BaseEquivPi k).finrank_eq, Module.finrank_fin_fun]

/-- The maximal ideal of $A = k[X_0, X_1, X_2] \⧸ (X_0, X_1, X_2)^2$ satisfies
$\mathfrak{m}_A^2 = 0$. -/
theorem maximalIdeal_ex410Base_sq_eq_bot (k : Type u) [Field k] :
    maximalIdeal (Ex410Base k) ^ 2 = ⊥ := by
  rw [maximalIdeal_eq_map_augSpan (ex410Base_ideal_le k), ← Ideal.map_pow, Ideal.map_quotient_self]

/-- The embedding dimension of $A = k[X_0, X_1, X_2] \⧸ (X_0, X_1, X_2)^2$ is $3$. -/
theorem spanFinrank_maximalIdeal_ex410Base (k : Type u) [Field k] :
    (maximalIdeal (Ex410Base k)).spanFinrank = 3 := by
  have hsum := spanFinrank_add_finrank_maximalIdeal_smul (ex410Base_ideal_le k)
    (maximalIdeal (Ex410Base k))
  have hfin_bot : Module.finrank k
      ((maximalIdeal (Ex410Base k) • maximalIdeal (Ex410Base k)).restrictScalars k) = 0 := by
    rw [Ideal.smul_eq_mul, ← pow_two, maximalIdeal_ex410Base_sq_eq_bot]; exact finrank_bot k _
  have hfin_max : Module.finrank k ((maximalIdeal (Ex410Base k)).restrictScalars k) = 3 := by
    refine finrank_submodule_of_coords (ex410BaseEquivPi k) _ ![1, 2, 3]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢) (fun j ↦ ?_) (fun z hz l hl ↦ ?_)
    · change _ ∈ maximalIdeal (Ex410Base k)
      rw [maximalIdeal_eq_ker_augQuotHom (ex410Base_ideal_le k), RingHom.mem_ker,
        ex410BaseEquivPi, quotientEquivPi_symm_single (hmon_inj := ex410BaseMon_injective)]
      fin_cases j <;> simp [ex410BaseMon, augQuotHom_mk, MvPolynomial.constantCoeff_monomial]
    · have hl0 : l = 0 := by
        fin_cases l
        · rfl
        · exact (hl ⟨0, rfl⟩).elim
        · exact (hl ⟨1, rfl⟩).elim
        · exact (hl ⟨2, rfl⟩).elim
      subst hl0; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hz' : Ideal.Quotient.mk _ f ∈ maximalIdeal (Ex410Base k) := hz
      rw [maximalIdeal_eq_ker_augQuotHom (ex410Base_ideal_le k), RingHom.mem_ker] at hz'
      change f.coeff 0 = 0
      rwa [← MvPolynomial.constantCoeff_eq, ← augQuotHom_mk (ex410Base_ideal_le k)]
  rw [hfin_bot, hfin_max] at hsum; omega

private theorem torsionRatio_ex410Base_eq {k : Type u} [Field k] (M : Type u) [AddCommGroup M]
    [Module (Ex410Base k) M] [Module k M] [IsScalarTower k (Ex410Base k) M]
    [FiniteDimensional k M] [Nontrivial M] :
    let r := (⊤ : Submodule (Ex410Base k) M).spanFinrank
    0 < r ∧ r + Module.finrank k
        ((maximalIdeal (Ex410Base k) • (⊤ : Submodule (Ex410Base k) M)).restrictScalars k) =
      Module.finrank k M ∧
      torsionRatio (Ex410Base k) M = (4 * (r : ℚ) - (Module.finrank k M : ℚ)) / (r : ℚ) := by
  let A := Ex410Base k
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  set r := (⊤ : Submodule A M).spanFinrank
  have hr_sum : r + Module.finrank k ((maximalIdeal A • (⊤ : Submodule A M)).restrictScalars k) =
      Module.finrank k M := by
    have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex410Base_ideal_le k) (⊤ : Submodule A M)
    have htop : Module.finrank k ((⊤ : Submodule A M).restrictScalars k) = Module.finrank k M :=
      finrank_top k M
    rwa [htop] at hs
  obtain ⟨f, hf, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  have hr_eq : Module.finrank (ResidueField A) (ResidueField A ⊗[A] M) = r := by
    rw [← torResidueFinrank_zero_eq_finrank_tensor, torResidueFinrank_zero_eq_spanFinrank]
  let e := LinearEquiv.piCongrLeft' A (fun _ ↦ A) (finCongr hr_eq.symm)
  let f' : (Fin r → A) →ₗ[A] M := f ∘ₗ e.toLinearMap
  have hf'_surj : Function.Surjective f' := hf.comp e.surjective
  have hf'_ker : LinearMap.ker f' ≤ maximalIdeal A • ⊤ := fun v hv ↦ by
    have hmap : e.symm (e v) ∈ Submodule.map e.symm.toLinearMap (maximalIdeal A • ⊤) :=
      Submodule.mem_map_of_mem (hker hv)
    rwa [e.symm_apply_apply, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at hmap
  have hr0 := torsionRatio_eq_spanFinrank_ker_div A M f' hf'_surj hf'_ker
  have hr_pos : 0 < r := by
    rw [← hr0.1, torResidueFinrank_zero_eq_finrank_tensor]
    have : Nontrivial (ResidueField A ⊗[A] M) :=
      not_subsingleton_iff_nontrivial.mp
        (mt IsLocalRing.subsingleton_tensorProduct.mp (not_subsingleton M))
    exact Module.finrank_pos
  let K := LinearMap.ker f'
  have hsqA : maximalIdeal A ^ 2 = ⊥ := maximalIdeal_ex410Base_sq_eq_bot k
  have hK_smul : maximalIdeal A • (⊤ : Submodule A K) = ⊥ := by
    rw [eq_bot_iff]; refine Submodule.smul_le.mpr fun a ha x _ ↦ ?_
    ext1; change a • (x : Fin r → A) = 0
    have hmul_mem : a • (x : Fin r → A) ∈ (maximalIdeal A ^ 2) • (⊤ : Submodule A (Fin r → A)) := by
      rw [pow_two (maximalIdeal A), mul_smul]; exact Submodule.smul_mem_smul ha (hf'_ker x.2)
    rwa [hsqA, Submodule.bot_smul, Submodule.mem_bot] at hmul_mem
  have : FiniteDimensional k K :=
    FiniteDimensional.of_injective (K.subtype.restrictScalars k) Subtype.val_injective
  have hK_span : (⊤ : Submodule A K).spanFinrank = Module.finrank k K := by
    have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex410Base_ideal_le k) (⊤ : Submodule A K)
    have hbot : Module.finrank k ((⊥ : Submodule A K).restrictScalars k) = 0 := finrank_bot k K
    have htop : Module.finrank k ((⊤ : Submodule A K).restrictScalars k) = Module.finrank k K :=
      finrank_top k K
    rw [hK_smul, hbot, htop, add_zero] at hs; exact hs
  have hrn := LinearMap.finrank_range_add_finrank_ker (f'.restrictScalars k)
  have hfk_surj : Function.Surjective (f'.restrictScalars k) := hf'_surj
  rw [LinearMap.range_eq_top.mpr hfk_surj, finrank_top, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, finrank_ex410Base] at hrn
  have hK_dim : (Module.finrank k K : ℚ) = 4 * (r : ℚ) - (Module.finrank k M : ℚ) := by
    have hK_eq : Module.finrank k (LinearMap.ker (f'.restrictScalars k)) = Module.finrank k K := rfl
    rw [hK_eq, mul_comm] at hrn
    have hq : (Module.finrank k M : ℚ) + (Module.finrank k K : ℚ) = 4 * (r : ℚ) := by
      exact_mod_cast hrn
    linarith
  exact ⟨hr_pos, hr_sum, by rw [hr0.2, hK_span, hK_dim]⟩

/-- The ring $B = k[U, V] \⧸ (U, V)^4$ of Example 4.10(a). -/
abbrev Ex410RingA (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸
    (Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) ^ 4)

private theorem ex410RingA_ideal_le (k : Type u) [Field k] :
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) ^ 4 ≤
      augSpan (Fin 2) k := Ideal.pow_le_self (by decide)

scoped instance instIsLocalRingEx410RingA (k : Type u) [Field k] : IsLocalRing (Ex410RingA k) :=
  isLocalRing_of_augSpan_pow_le (ex410RingA_ideal_le k) le_rfl

private def ex410MonA : Fin 10 → (Fin 2 →₀ ℕ) :=
  ![0, Finsupp.single 0 1, Finsupp.single 1 1,
    Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2,
    Finsupp.single 0 3, Finsupp.single 0 2 + Finsupp.single 1 1,
    Finsupp.single 0 1 + Finsupp.single 1 2, Finsupp.single 1 3]

private def ex410MonAIdx : ℕ → ℕ → Fin 10
  | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 2 | 2, 0 => 3 | 1, 1 => 4
  | 0, 2 => 5 | 3, 0 => 6 | 2, 1 => 7 | 1, 2 => 8 | _, _ => 9

private theorem ex410MonA_injective : Function.Injective ex410MonA := fun i j h ↦ by
  have h01 := congrArg (fun d : Fin 2 →₀ ℕ ↦ (d 0, d 1)) h
  fin_cases i <;> fin_cases j <;> simp [ex410MonA] at h01 ⊢

private def ex410RingAEquivPi (k : Type u) [Field k] : Ex410RingA k ≃ₗ[k] (Fin 10 → k) :=
  quotientEquivPiOfMonomials _ ex410MonA ex410MonA_injective
    (fun _ hf j ↦ coeff_eq_zero_of_mem_augSpan_pow hf
      (by fin_cases j <;> simp [ex410MonA, degree_fin_two]))
    (fun e he ↦ monomial_mem_augSpan_pow e (by
      rw [degree_fin_two]; by_contra hlt
      have h0 : e 0 < 4 := by omega
      have h1 : e 1 < 4 := by omega
      refine he ⟨ex410MonAIdx (e 0) (e 1), ?_⟩
      have he_eq := finsupp_fin_two_eq e
      interval_cases c0 : e 0 <;> interval_cases c1 : e 1 <;>
        first | omega | (rw [he_eq]; simp [ex410MonA, ex410MonAIdx])) 1)

scoped instance instFiniteDimensionalEx410RingA (k : Type u) [Field k] :
    FiniteDimensional k (Ex410RingA k) := Module.Finite.equiv (ex410RingAEquivPi k).symm

scoped instance instIsArtinianRingEx410RingA (k : Type u) [Field k] :
    IsArtinianRing (Ex410RingA k) := isArtinian_of_tower k inferInstance

/-- The local Artin $k$-algebra $B = k[U, V] \⧸ (U, V)^4$ has dimension $10$. -/
theorem finrank_ex410RingA (k : Type u) [Field k] : Module.finrank k (Ex410RingA k) = 10 := by
  rw [(ex410RingAEquivPi k).finrank_eq, Module.finrank_fin_fun]

/-- The local $k$-algebra homomorphism $A \to B$ of Example 4.10(a) sending
$(X_0, X_1, X_2) \mapsto (U^2, UV, V^2)$. -/
def ex410AlgHomA (k : Type u) [Field k] : Ex410Base k →ₐ[k] Ex410RingA k :=
  let U : Ex410RingA k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let V : Ex410RingA k := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  let raw : MvPolynomial (Fin 3) k →ₐ[k] Ex410RingA k := MvPolynomial.aeval ![U ^ 2, U * V, V ^ 2]
  Ideal.Quotient.liftₐ (augSpan (Fin 3) k ^ 2) raw fun f hf ↦ by
    have hUV (i : Fin 2) : (Ideal.Quotient.mk _ (MvPolynomial.X i) : Ex410RingA k) ∈
        maximalIdeal (Ex410RingA k) := by
      rw [maximalIdeal_eq_map_augSpan (ex410RingA_ideal_le k)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))
    have hmap : (augSpan (Fin 3) k).map raw.toRingHom ≤ maximalIdeal (Ex410RingA k) ^ 2 := by
      rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · simpa [raw] using Ideal.pow_mem_pow (hUV 0) 2
      · simpa [raw, pow_two] using Ideal.mul_mem_mul (hUV 0) (hUV 1)
      · simpa [raw] using Ideal.pow_mem_pow (hUV 1) 2
    have hp := Ideal.pow_right_mono hmap 2; rw [← pow_mul, ← Ideal.map_pow] at hp
    have hmem : raw.toRingHom f ∈ maximalIdeal (Ex410RingA k) ^ 4 :=
      hp (Ideal.mem_map_of_mem _ hf)
    have hbot : maximalIdeal (Ex410RingA k) ^ 4 = ⊥ := by
      rw [maximalIdeal_eq_map_augSpan (ex410RingA_ideal_le k), ← Ideal.map_pow,
        Ideal.map_quotient_self]
    rwa [hbot, Ideal.mem_bot] at hmem

/-- Definitional unfolding of `ex410AlgHomA` on quotient representatives. -/
theorem ex410AlgHomA_mk (k : Type u) [Field k] (f : MvPolynomial (Fin 3) k) :
    ex410AlgHomA k (Ideal.Quotient.mk _ f) =
      MvPolynomial.aeval
        ![(Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex410RingA k) ^ 2,
          Ideal.Quotient.mk _ (MvPolynomial.X 0) * Ideal.Quotient.mk _ (MvPolynomial.X 1),
          (Ideal.Quotient.mk _ (MvPolynomial.X 1) : Ex410RingA k) ^ 2] f := by rfl

/-- Canonical `Ex410Base k`-algebra structure on `Ex410RingA k` via `ex410AlgHomA`. -/
scoped instance instAlgebraEx410RingA (k : Type u) [Field k] :
    Algebra (Ex410Base k) (Ex410RingA k) := RingHom.toAlgebra (ex410AlgHomA k).toRingHom

scoped instance instIsScalarTowerEx410RingA (k : Type u) [Field k] :
    IsScalarTower k (Ex410Base k) (Ex410RingA k) := isScalarTower_of_algHom (ex410AlgHomA k) rfl

scoped instance instIsLocalHomEx410RingA (k : Type u) [Field k] :
    IsLocalHom (algebraMap (Ex410Base k) (Ex410RingA k)) := by
  refine isLocalHom_of_augQuotHom_comp (ex410Base_ideal_le k) (ex410RingA_ideal_le k)
    (ex410AlgHomA k) fun i ↦ ?_
  have hUV (j : Fin 2) : (Ideal.Quotient.mk _ (MvPolynomial.X j) : Ex410RingA k) ∈
      maximalIdeal (Ex410RingA k) := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingA_ideal_le k)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j))
  rw [ex410AlgHomA_mk]; fin_cases i
  · simpa using Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow (hUV 0) 2)
  · simpa using Ideal.mul_mem_left _ _ (hUV 1)
  · simpa using Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow (hUV 1) 2)

scoped instance instModuleFiniteEx410RingA (k : Type u) [Field k] :
    Module.Finite (Ex410Base k) (Ex410RingA k) :=
  Module.Finite.of_restrictScalars_finite k (Ex410Base k) (Ex410RingA k)

scoped instance instIsLocalRingClosedFiberEx410A (k : Type u) [Field k] :
    IsLocalRing (Ex410RingA k ⧸ (maximalIdeal (Ex410Base k)).map
      (algebraMap (Ex410Base k) (Ex410RingA k))) :=
  isLocalRing_quotient_map_maximalIdeal (algebraMap (Ex410Base k) (Ex410RingA k))

private theorem finrank_maximalIdeal_pow_ex410RingA (k : Type u) [Field k] :
    Module.finrank k ((maximalIdeal (Ex410RingA k)).restrictScalars k) = 9 ∧
      Module.finrank k ((maximalIdeal (Ex410RingA k) ^ 2).restrictScalars k) = 7 ∧
      Module.finrank k ((maximalIdeal (Ex410RingA k) ^ 3).restrictScalars k) = 4 := by
  have hpow (m : ℕ) (x : Ex410RingA k) (hx : x ∈ maximalIdeal (Ex410RingA k) ^ m) (l : Fin 10)
      (hd : (ex410MonA l).degree < m) : ex410RingAEquivPi k x l = 0 := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingA_ideal_le k), ← Ideal.map_pow] at hx
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    exact coeff_eq_zero_of_mem_augSpan_pow hf hd
  have hmem (m : ℕ) (l : Fin 10) (hd : m ≤ (ex410MonA l).degree) :
      (ex410RingAEquivPi k).symm (Pi.single l 1) ∈ maximalIdeal (Ex410RingA k) ^ m := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingA_ideal_le k), ← Ideal.map_pow, ex410RingAEquivPi,
      quotientEquivPi_symm_single (hmon_inj := ex410MonA_injective)]
    exact Ideal.mem_map_of_mem _ (monomial_mem_augSpan_pow _ hd 1)
  refine ⟨finrank_submodule_of_coords (ex410RingAEquivPi k) _ (fun j : Fin 9 ↦ j.succ)
      (Fin.succ_injective 9) (fun ⟨jv, hjv⟩ ↦ by
        simpa using hmem 1 ⟨jv + 1, by omega⟩
          (by interval_cases jv <;> simp [ex410MonA, degree_fin_two]))
      (fun x hx ⟨lv, hlv⟩ hl ↦ hpow 1 x (by simpa using hx) ⟨lv, hlv⟩ (by
        by_cases h0 : lv = 0
        · subst h0; simp [ex410MonA]
        · exact (hl ⟨⟨lv - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩).elim)),
    finrank_submodule_of_coords (ex410RingAEquivPi k) _ (fun j : Fin 7 ↦ ⟨j.1 + 3, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun ⟨jv, hjv⟩ ↦ hmem 2 ⟨jv + 3, by omega⟩
        (by interval_cases jv <;> simp [ex410MonA, degree_fin_two]))
      (fun x hx ⟨lv, hlv⟩ hl ↦ hpow 2 x hx ⟨lv, hlv⟩ (by
        by_cases hlt : lv < 3
        · interval_cases lv <;> simp [ex410MonA, degree_fin_two]
        · exact (hl ⟨⟨lv - 3, by omega⟩, Fin.ext (by dsimp; omega)⟩).elim)),
    finrank_submodule_of_coords (ex410RingAEquivPi k) _ (fun j : Fin 4 ↦ ⟨j.1 + 6, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun ⟨jv, hjv⟩ ↦ hmem 3 ⟨jv + 6, by omega⟩
        (by interval_cases jv <;> simp [ex410MonA, degree_fin_two]))
      (fun x hx ⟨lv, hlv⟩ hl ↦ hpow 3 x hx ⟨lv, hlv⟩ (by
        by_cases hlt : lv < 6
        · interval_cases lv <;> simp [ex410MonA, degree_fin_two]
        · exact (hl ⟨⟨lv - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩).elim))⟩

private theorem map_maximalIdeal_ex410RingA_eq_sq (k : Type u) [Field k] :
    (maximalIdeal (Ex410Base k)).map (algebraMap (Ex410Base k) (Ex410RingA k)) =
      maximalIdeal (Ex410RingA k) ^ 2 := by
  let U : Ex410RingA k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let V : Ex410RingA k := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  have hmaxB : maximalIdeal (Ex410RingA k) = Ideal.span {U, V} := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingA_ideal_le k), Ideal.map_span]
    congr 1; ext b; simp [U, V, Fin.exists_fin_two, eq_comm]
  rw [maximalIdeal_eq_map_augSpan (ex410Base_ideal_le k), Ideal.map_map, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change ex410AlgHomA k (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ _
    rw [ex410AlgHomA_mk, hmaxB, pow_two]
    have hU : U ∈ Ideal.span {U, V} := Ideal.subset_span (Set.mem_insert _ _)
    have hV : V ∈ Ideal.span {U, V} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    fin_cases i
    · simpa [U, pow_two] using Ideal.mul_mem_mul hU hU
    · simpa [U, V] using Ideal.mul_mem_mul hU hV
    · simpa [V, pow_two] using Ideal.mul_mem_mul hV hV
  · rw [hmaxB, pow_two, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩; change a * b ∈ _
    have hmemX (i : Fin 3) : ex410AlgHomA k (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈
        Ideal.span (⇑((algebraMap (Ex410Base k) (Ex410RingA k)).comp (Ideal.Quotient.mk _)) ''
          Set.range MvPolynomial.X) := Ideal.subset_span ⟨MvPolynomial.X i, ⟨i, rfl⟩, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simpa [ex410AlgHomA_mk, U, pow_two] using hmemX 0
    · simpa [ex410AlgHomA_mk, U, V] using hmemX 1
    · rw [mul_comm]; simpa [ex410AlgHomA_mk, U, V] using hmemX 1
    · simpa [ex410AlgHomA_mk, V, pow_two] using hmemX 2

/-- The embedding dimension of $B = k[U, V] \⧸ (U, V)^4$ is $2$. -/
theorem spanFinrank_maximalIdeal_ex410RingA (k : Type u) [Field k] :
    (maximalIdeal (Ex410RingA k)).spanFinrank = 2 := by
  obtain ⟨h1, h2, -⟩ := finrank_maximalIdeal_pow_ex410RingA k
  have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex410RingA_ideal_le k)
    (maximalIdeal (Ex410RingA k))
  rw [Ideal.smul_eq_mul, ← pow_two, h1, h2] at hs; omega

/-- The extended maximal ideal $\mathfrak{m}_A B$ in $B = k[U, V] \⧸ (U, V)^4$ requires $3$
generators. -/
theorem spanFinrank_map_maximalIdeal_ex410RingA (k : Type u) [Field k] :
    ((maximalIdeal (Ex410Base k)).map (algebraMap (Ex410Base k) (Ex410RingA k))).spanFinrank =
      3 := by
  obtain ⟨-, h2, h3⟩ := finrank_maximalIdeal_pow_ex410RingA k
  rw [map_maximalIdeal_ex410RingA_eq_sq]
  have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex410RingA_ideal_le k)
    (maximalIdeal (Ex410RingA k) ^ 2)
  rw [Ideal.smul_eq_mul, ← pow_succ', h2, h3] at hs; omega

/-- The closed fiber $B \⧸ \mathfrak{m}_A B$ of Example 4.10(a) is not a complete intersection. -/
theorem not_isCompleteIntersection_closedFiber_ex410RingA (k : Type u) [Field k] :
    ¬ IsCompleteIntersection
        (Ex410RingA k ⧸ (maximalIdeal (Ex410Base k)).map
          (algebraMap (Ex410Base k) (Ex410RingA k))) := fun hCI ↦ by
  have hle := spanFinrank_map_maximalIdeal_le_of_isCompleteIntersection
    (A := Ex410Base k) (B := Ex410RingA k) hCI
  rw [spanFinrank_map_maximalIdeal_ex410RingA, spanFinrank_maximalIdeal_ex410RingA] at hle; omega

/-- The minimal $A$-module presentation $A^3 \to B$ of Example 4.10(a) sending the canonical basis
to $(1, U, V)$. -/
def ex410PresentationA (k : Type u) [Field k] :
    (Fin 3 → Ex410Base k) →ₗ[Ex410Base k] Ex410RingA k :=
  Fintype.linearCombination (Ex410Base k)
    ![1, Ideal.Quotient.mk _ (MvPolynomial.X 0), Ideal.Quotient.mk _ (MvPolynomial.X 1)]

/-- Definitional unfolding of `ex410PresentationA`. -/
theorem ex410PresentationA_def (k : Type u) [Field k] :
    ex410PresentationA k = Fintype.linearCombination (Ex410Base k)
      ![1, Ideal.Quotient.mk _ (MvPolynomial.X 0), Ideal.Quotient.mk _ (MvPolynomial.X 1)] := by rfl

/-- Evaluation of `ex410PresentationA` on a triple `v : Fin 3 → Ex410Base k`. -/
@[simp]
theorem ex410PresentationA_apply (k : Type u) [Field k] (v : Fin 3 → Ex410Base k) :
    ex410PresentationA k v =
      v 0 • (1 : Ex410RingA k) + v 1 • Ideal.Quotient.mk _ (MvPolynomial.X 0) +
        v 2 • Ideal.Quotient.mk _ (MvPolynomial.X 1) := by
  rw [ex410PresentationA_def, Fintype.linearCombination_apply, Fin.sum_univ_three]; simp [add_assoc]

/-- First relation $x_1 e_1 - x_0 e_2 = (0, y, -x)$ of Example 4.10. -/
def ex410Rel₁ (k : Type u) [Field k] : Fin 3 → Ex410Base k :=
  (Ideal.Quotient.mk _ (MvPolynomial.X 1) : Ex410Base k) • Pi.single 1 1 -
    (Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex410Base k) • Pi.single 2 1

/-- Definitional unfolding of `ex410Rel₁`. -/
theorem ex410Rel₁_def (k : Type u) [Field k] :
    ex410Rel₁ k =
      (Ideal.Quotient.mk _ (MvPolynomial.X 1) : Ex410Base k) • Pi.single 1 1 -
        (Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex410Base k) • Pi.single 2 1 := by rfl

/-- Second relation $x_2 e_1 - x_1 e_2 = (0, z, -y)$ of Example 4.10. -/
def ex410Rel₂ (k : Type u) [Field k] : Fin 3 → Ex410Base k :=
  (Ideal.Quotient.mk _ (MvPolynomial.X 2) : Ex410Base k) • Pi.single 1 1 -
    (Ideal.Quotient.mk _ (MvPolynomial.X 1) : Ex410Base k) • Pi.single 2 1

/-- Definitional unfolding of `ex410Rel₂`. -/
theorem ex410Rel₂_def (k : Type u) [Field k] :
    ex410Rel₂ k =
      (Ideal.Quotient.mk _ (MvPolynomial.X 2) : Ex410Base k) • Pi.single 1 1 -
        (Ideal.Quotient.mk _ (MvPolynomial.X 1) : Ex410Base k) • Pi.single 2 1 := by rfl

/-- The torsion ratio $t_A(B)$ of $B = k[U, V] \⧸ (U, V)^4$ over
$A = k[X_0, X_1, X_2] \⧸ \mathfrak{m}^2$ is $2 / 3$. -/
theorem torsionRatio_ex410RingA (k : Type u) [Field k] :
    torsionRatio (Ex410Base k) (Ex410RingA k) = 2 / 3 := by
  obtain ⟨-, hr_sum, ht⟩ := torsionRatio_ex410Base_eq (k := k) (Ex410RingA k)
  have hsmul : maximalIdeal (Ex410Base k) • (⊤ : Submodule (Ex410Base k) (Ex410RingA k)) =
      (maximalIdeal (Ex410RingA k) ^ 2).restrictScalars (Ex410Base k) := by
    rw [← map_maximalIdeal_ex410RingA_eq_sq,
      ← map_algebraMap_smul_top (A := Ex410Base k) (B := Ex410RingA k) (M := Ex410RingA k)]
    ext b; change b ∈ (_ • (⊤ : Submodule (Ex410RingA k) (Ex410RingA k))) ↔ _
    rw [Ideal.smul_eq_mul, Ideal.mul_top]; rfl
  have h7 : Module.finrank k
      ((maximalIdeal (Ex410Base k) • (⊤ : Submodule (Ex410Base k) (Ex410RingA k))).restrictScalars
        k) = 7 := by rw [hsmul]; exact (finrank_maximalIdeal_pow_ex410RingA k).2.1
  rw [h7, finrank_ex410RingA] at hr_sum
  have hr : (⊤ : Submodule (Ex410Base k) (Ex410RingA k)).spanFinrank = 3 := by omega
  rw [finrank_ex410RingA, hr] at ht; norm_num at ht; exact ht

/-- Complete statement of Example 4.10(a). -/
theorem example_4_10_a (k : Type u) [Field k] :
    Function.Surjective (ex410PresentationA k) ∧
      LinearMap.ker (ex410PresentationA k) ≤ maximalIdeal (Ex410Base k) • ⊤ ∧
      (⊤ : Submodule (Ex410Base k) (Ex410RingA k)).spanFinrank = 3 ∧
      LinearMap.ker (ex410PresentationA k) =
        Submodule.span (Ex410Base k) {ex410Rel₁ k, ex410Rel₂ k} ∧
      (LinearMap.ker (ex410PresentationA k)).spanFinrank = 2 ∧
      torsionRatio (Ex410Base k) (Ex410RingA k) = 2 / 3 ∧
      ((maximalIdeal (Ex410Base k)).spanFinrank : ℚ) -
        ((maximalIdeal (Ex410RingA k)).spanFinrank : ℚ) = 1 ∧
      ¬ IsCompleteIntersection
          (Ex410RingA k ⧸ (maximalIdeal (Ex410Base k)).map
            (algebraMap (Ex410Base k) (Ex410RingA k))) := by
  let A := Ex410Base k
  let B := Ex410RingA k
  let x0 : A := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let x1 : A := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  let x2 : A := Ideal.Quotient.mk _ (MvPolynomial.X 2)
  let U : B := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let V : B := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  have hx0 (b : B) : x0 • b = U ^ 2 * b := by
    change ex410AlgHomA k x0 * b = _; rw [ex410AlgHomA_mk, MvPolynomial.aeval_X]; rfl
  have hx1 (b : B) : x1 • b = (U * V) * b := by
    change ex410AlgHomA k x1 * b = _; rw [ex410AlgHomA_mk, MvPolynomial.aeval_X]; rfl
  have hx2 (b : B) : x2 • b = V ^ 2 * b := by
    change ex410AlgHomA k x2 * b = _; rw [ex410AlgHomA_mk, MvPolynomial.aeval_X]; rfl
  have hstep (c₀ c₁ c₂ : A) :
      ex410PresentationA k ![c₀, c₁, c₂] =
        (c₀ : A) • (1 : B) + (c₁ : A) • U + (c₂ : A) • V :=
    ex410PresentationA_apply k ![c₀, c₁, c₂]
  have h0s (b : B) : (0 : A) • b = 0 := zero_smul A b
  have h1s (b : B) : (1 : A) • b = b := one_smul A b
  have hns (a : A) (b : B) : (-a) • b = -(a • b) := neg_smul a b
  have hsurj : Function.Surjective (ex410PresentationA k) := fun b ↦ by
    rw [← LinearMap.mem_range, ← (ex410RingAEquivPi k).symm_apply_apply b]
    change ∑ j : Fin 10, (ex410RingAEquivPi k b j) •
      Ideal.Quotient.mk _ (MvPolynomial.monomial (ex410MonA j) 1) ∈
        LinearMap.range (ex410PresentationA k)
    refine sum_mem fun j _ ↦ ?_
    rw [← IsScalarTower.algebraMap_smul A (ex410RingAEquivPi k b j)]
    refine Submodule.smul_mem _ _ ?_
    have hmon (d : Fin 2 →₀ ℕ) :
        (Ideal.Quotient.mk _ (MvPolynomial.monomial d 1) : B) = U ^ (d 0) * V ^ (d 1) := by
      conv_lhs => rw [finsupp_fin_two_eq d]
      rw [← mul_one (1 : k), ← MvPolynomial.monomial_mul_monomial,
        ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, map_mul, map_pow,
        map_pow]
    rw [hmon]; fin_cases j
    · exact ⟨![1, 0, 0], by rw [hstep]; simp [ex410MonA, h0s, h1s]⟩
    · exact ⟨![0, 1, 0], by rw [hstep]; simp [ex410MonA, h0s, h1s]⟩
    · exact ⟨![0, 0, 1], by rw [hstep]; simp [ex410MonA, h0s, h1s]⟩
    · exact ⟨![x0, 0, 0], by rw [hstep]; simp [ex410MonA, h0s, hx0]⟩
    · exact ⟨![x1, 0, 0], by rw [hstep]; simp [ex410MonA, h0s, hx1]⟩
    · exact ⟨![x2, 0, 0], by rw [hstep]; simp [ex410MonA, h0s, hx2]⟩
    · exact ⟨![0, x0, 0], by rw [hstep]; simp [ex410MonA, h0s, hx0]; ring⟩
    · exact ⟨![0, 0, x0], by rw [hstep]; simp [ex410MonA, h0s, hx0]⟩
    · exact ⟨![0, 0, x1], by rw [hstep]; simp [ex410MonA, h0s, hx1]; ring⟩
    · exact ⟨![0, 0, x2], by rw [hstep]; simp [ex410MonA, h0s, hx2]; ring⟩
  let K := LinearMap.ker (ex410PresentationA k)
  have hK_dim : Module.finrank k K = 2 := by
    have hs : Function.Surjective ((ex410PresentationA k).restrictScalars k) := hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker ((ex410PresentationA k).restrictScalars k)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, finrank_ex410Base, finrank_ex410RingA] at hrn
    change 10 + Module.finrank k K = 3 * 4 at hrn; omega
  let S := Submodule.span A {ex410Rel₁ k, ex410Rel₂ k}
  have hS_le : S ≤ K := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, ex410PresentationA_apply]
      have h0 : ex410Rel₁ k 0 = 0 := by simp [ex410Rel₁_def]
      have h1 : ex410Rel₁ k 1 = x1 := by simp [ex410Rel₁_def, x1]
      have h2 : ex410Rel₁ k 2 = -x0 := by simp [ex410Rel₁_def, x0]
      change (ex410Rel₁ k 0 : A) • (1 : B) + (ex410Rel₁ k 1 : A) • U + (ex410Rel₁ k 2 : A) • V = 0
      rw [h0, h1, h2, h0s, zero_add, hns, hx1, hx0]; ring
    · rw [SetLike.mem_coe, LinearMap.mem_ker, ex410PresentationA_apply]
      have h0 : ex410Rel₂ k 0 = 0 := by simp [ex410Rel₂_def]
      have h1 : ex410Rel₂ k 1 = x2 := by simp [ex410Rel₂_def, x2]
      have h2 : ex410Rel₂ k 2 = -x1 := by simp [ex410Rel₂_def, x1]
      change (ex410Rel₂ k 0 : A) • (1 : B) + (ex410Rel₂ k 1 : A) • U + (ex410Rel₂ k 2 : A) • V = 0
      rw [h0, h1, h2, h0s, zero_add, hns, hx2, hx1]; ring
  let proj : (Fin 3 → A) →ₗ[k] (Fin 2 → k) :=
    LinearMap.pi ![-((LinearMap.proj (R := k) (1 : Fin 4)) ∘ₗ (ex410BaseEquivPi k).toLinearMap ∘ₗ
        LinearMap.proj (2 : Fin 3)),
      -((LinearMap.proj (R := k) (2 : Fin 4)) ∘ₗ (ex410BaseEquivPi k).toLinearMap ∘ₗ
        LinearMap.proj (2 : Fin 3))]
  have hproj_surj : Function.Surjective (proj.comp (S.restrictScalars k).subtype) := by
    refine surjective_of_basis_images _
      (x := ![⟨ex410Rel₁ k, Submodule.subset_span (Set.mem_insert _ _)⟩,
        ⟨ex410Rel₂ k, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩]) fun i ↦ ?_
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [proj, ex410Rel₁_def, ex410Rel₂_def, ex410BaseEquivPi, quotientEquivPi_apply_mk,
        ex410BaseMon, MvPolynomial.X, Finsupp.single_eq_single_iff]
  have : FiniteDimensional k (K.restrictScalars k) :=
    FiniteDimensional.of_injective (K.subtype.restrictScalars k) Subtype.val_injective
  have hS_dim : 2 ≤ Module.finrank k (S.restrictScalars k) := by
    have hle := LinearMap.finrank_range_le (proj.comp (S.restrictScalars k).subtype)
    rwa [LinearMap.range_eq_top.mpr hproj_surj, finrank_top, Module.finrank_fin_fun] at hle
  have hK_dim' : Module.finrank k (K.restrictScalars k) = 2 := hK_dim
  have hSK_k : S.restrictScalars k = K.restrictScalars k :=
    Submodule.eq_of_le_of_finrank_le (Submodule.restrictScalars_mono k hS_le)
      (by rw [hK_dim']; exact hS_dim)
  have hSK : S = K := SetLike.ext fun x ↦ SetLike.ext_iff.mp hSK_k x
  have hker_le : K ≤ maximalIdeal A • ⊤ := by
    have hx_mem (j : Fin 3) : (Ideal.Quotient.mk _ (MvPolynomial.X j) : A) ∈ maximalIdeal A := by
      rw [maximalIdeal_eq_map_augSpan (ex410Base_ideal_le k)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j))
    rw [← hSK, Submodule.span_le]; rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, mem_ideal_smul_top_pi_iff]; intro i; fin_cases i <;>
        simp [ex410Rel₁_def, hx_mem]
    · rw [SetLike.mem_coe, mem_ideal_smul_top_pi_iff]; intro i; fin_cases i <;>
        simp [ex410Rel₂_def, hx_mem]
  have hsqA : maximalIdeal A ^ 2 = ⊥ := maximalIdeal_ex410Base_sq_eq_bot k
  have hK_smul : maximalIdeal A • K = ⊥ := by
    rw [eq_bot_iff]; refine (Submodule.smul_mono le_rfl hker_le).trans ?_
    rw [← Submodule.smul_assoc, Ideal.smul_eq_mul, ← pow_two (maximalIdeal A), hsqA,
      Submodule.bot_smul]
  have hK_span : K.spanFinrank = 2 := by
    have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex410Base_ideal_le k) K
    have h0 : Module.finrank k ((⊥ : Submodule A (Fin 3 → A)).restrictScalars k) = 0 :=
      finrank_bot k (Fin 3 → A)
    rw [hK_smul, h0, add_zero] at hs; exact hs.trans hK_dim
  have htop_span : (⊤ : Submodule A B).spanFinrank = 3 := by
    rw [← torResidueFinrank_zero_eq_spanFinrank]
    exact (torsionRatio_eq_spanFinrank_ker_div A B (ex410PresentationA k) hsurj hker_le).1
  refine ⟨hsurj, hker_le, htop_span, hSK.symm, hK_span, torsionRatio_ex410RingA k, ?_,
    not_isCompleteIntersection_closedFiber_ex410RingA k⟩
  rw [spanFinrank_maximalIdeal_ex410Base, spanFinrank_maximalIdeal_ex410RingA]; norm_num

end Example410a

/-! ### 2. Example 4.10(b): Non-CI Fiber where $t_A(M) \ge 1$ and $t_A(M) = 1 \iff M$ Free -/

section Example410b

/-- The ring $B' = k[U, V] \⧸ ((U, V)^4 + (V^3))$ of Example 4.10(b). -/
abbrev Ex410RingB (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸
    (Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) ^ 4 ⊔
      Ideal.span {MvPolynomial.X 1 ^ 3})

private theorem ex410RingB_ideal_le (k : Type u) [Field k] :
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) ^ 4 ⊔
      Ideal.span {MvPolynomial.X 1 ^ 3} ≤ augSpan (Fin 2) k :=
  sup_le (Ideal.pow_le_self (by decide)) (Ideal.span_le.mpr fun _ hf ↦ by
    rw [Set.mem_singleton_iff.mp hf]
    exact Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow
      (Ideal.subset_span (Set.mem_range_self (1 : Fin 2))) 3))

scoped instance instIsLocalRingEx410RingB (k : Type u) [Field k] : IsLocalRing (Ex410RingB k) :=
  isLocalRing_of_augSpan_pow_le (ex410RingB_ideal_le k) le_sup_left

private def ex410MonB : Fin 9 → (Fin 2 →₀ ℕ) := fun i ↦ ex410MonA (Fin.castLE (by decide) i)

private def ex410MonBIdx : ℕ → ℕ → Fin 9
  | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 2 | 2, 0 => 3 | 1, 1 => 4
  | 0, 2 => 5 | 3, 0 => 6 | 2, 1 => 7 | _, _ => 8

private theorem ex410MonB_injective : Function.Injective ex410MonB :=
  ex410MonA_injective.comp (Fin.castLE_injective _)

private def ex410RingBEquivPi (k : Type u) [Field k] : Ex410RingB k ≃ₗ[k] (Fin 9 → k) :=
  quotientEquivPiOfMonomials _ ex410MonB ex410MonB_injective
    (fun f hf j ↦ by
      rcases Submodule.mem_sup.mp hf with ⟨g, hg, h, hh, rfl⟩
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_eq_zero_of_mem_augSpan_pow hg
          (by fin_cases j <;> simp [ex410MonB, ex410MonA, degree_fin_two]),
        coeff_eq_zero_of_mem_span_monomial (e₀ := Finsupp.single 1 3)
          (by rwa [← MvPolynomial.X_pow_eq_monomial])
          (by rw [Finsupp.single_le_iff]; fin_cases j <;> simp [ex410MonB, ex410MonA]),
        add_zero])
    (fun e he ↦ by
      by_cases hd : 4 ≤ e.degree
      · exact Ideal.mem_sup_left (monomial_mem_augSpan_pow e hd 1)
      · by_cases h1 : 3 ≤ e 1
        · have he0 : e 0 = 0 := by rw [degree_fin_two] at hd; omega
          have he1 : e 1 = 3 := by rw [degree_fin_two] at hd; omega
          have he_eq : e = Finsupp.single 1 3 := by rw [finsupp_fin_two_eq e, he0, he1]; simp
          rw [he_eq, ← MvPolynomial.X_pow_eq_monomial]
          exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · exfalso
          rw [degree_fin_two] at hd
          have hc0 : e 0 < 4 := by omega
          have hc1 : e 1 < 3 := by omega
          refine he ⟨ex410MonBIdx (e 0) (e 1), ?_⟩
          have he_eq := finsupp_fin_two_eq e
          interval_cases c0 : e 0 <;> interval_cases c1 : e 1 <;>
            first | omega | (rw [he_eq]; simp [ex410MonB, ex410MonA, ex410MonBIdx]))

scoped instance instFiniteDimensionalEx410RingB (k : Type u) [Field k] :
    FiniteDimensional k (Ex410RingB k) := Module.Finite.equiv (ex410RingBEquivPi k).symm

scoped instance instIsArtinianRingEx410RingB (k : Type u) [Field k] :
    IsArtinianRing (Ex410RingB k) := isArtinian_of_tower k inferInstance

/-- The local Artin $k$-algebra $B' = k[U, V] \⧸ ((U, V)^4 + (V^3))$ has dimension $9$. -/
theorem finrank_ex410RingB (k : Type u) [Field k] : Module.finrank k (Ex410RingB k) = 9 := by
  rw [(ex410RingBEquivPi k).finrank_eq, Module.finrank_fin_fun]

/-- The local $k$-algebra homomorphism $A \to B'$ of Example 4.10(b) sending
$(X_0, X_1, X_2) \mapsto (U^2, UV, V^2)$. -/
def ex410AlgHomB (k : Type u) [Field k] : Ex410Base k →ₐ[k] Ex410RingB k :=
  (Ideal.Quotient.factorₐ k le_sup_left).comp (ex410AlgHomA k)

/-- Definitional unfolding of `ex410AlgHomB` on quotient representatives. -/
theorem ex410AlgHomB_mk (k : Type u) [Field k] (f : MvPolynomial (Fin 3) k) :
    ex410AlgHomB k (Ideal.Quotient.mk _ f) =
      MvPolynomial.aeval
        ![(Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex410RingB k) ^ 2,
          Ideal.Quotient.mk _ (MvPolynomial.X 0) * Ideal.Quotient.mk _ (MvPolynomial.X 1),
          (Ideal.Quotient.mk _ (MvPolynomial.X 1) : Ex410RingB k) ^ 2] f := by
  have hExt : ((ex410AlgHomB k).comp (Ideal.Quotient.mkₐ k _)) =
      MvPolynomial.aeval
        ![(Ideal.Quotient.mk _ (MvPolynomial.X 0) : Ex410RingB k) ^ 2,
          Ideal.Quotient.mk _ (MvPolynomial.X 0) * Ideal.Quotient.mk _ (MvPolynomial.X 1),
          (Ideal.Quotient.mk _ (MvPolynomial.X 1) : Ex410RingB k) ^ 2] := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
      simp [ex410AlgHomB, ex410AlgHomA_mk]
  exact AlgHom.congr_fun hExt f

/-- Canonical `Ex410Base k`-algebra structure on `Ex410RingB k` via `ex410AlgHomB`. -/
scoped instance instAlgebraEx410RingB (k : Type u) [Field k] :
    Algebra (Ex410Base k) (Ex410RingB k) := RingHom.toAlgebra (ex410AlgHomB k).toRingHom

scoped instance instIsScalarTowerEx410RingB (k : Type u) [Field k] :
    IsScalarTower k (Ex410Base k) (Ex410RingB k) := isScalarTower_of_algHom (ex410AlgHomB k) rfl

scoped instance instIsLocalHomEx410RingB (k : Type u) [Field k] :
    IsLocalHom (algebraMap (Ex410Base k) (Ex410RingB k)) := by
  refine isLocalHom_of_augQuotHom_comp (ex410Base_ideal_le k) (ex410RingB_ideal_le k)
    (ex410AlgHomB k) fun i ↦ ?_
  have hUV (j : Fin 2) : (Ideal.Quotient.mk _ (MvPolynomial.X j) : Ex410RingB k) ∈
      maximalIdeal (Ex410RingB k) := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingB_ideal_le k)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j))
  rw [ex410AlgHomB_mk]; fin_cases i
  · simpa using Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow (hUV 0) 2)
  · simpa using Ideal.mul_mem_left _ _ (hUV 1)
  · simpa using Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow (hUV 1) 2)

scoped instance instModuleFiniteEx410RingB (k : Type u) [Field k] :
    Module.Finite (Ex410Base k) (Ex410RingB k) :=
  Module.Finite.of_restrictScalars_finite k (Ex410Base k) (Ex410RingB k)

scoped instance instIsLocalRingClosedFiberEx410B (k : Type u) [Field k] :
    IsLocalRing (Ex410RingB k ⧸ (maximalIdeal (Ex410Base k)).map
      (algebraMap (Ex410Base k) (Ex410RingB k))) :=
  isLocalRing_quotient_map_maximalIdeal (algebraMap (Ex410Base k) (Ex410RingB k))

private theorem mem_maximalIdeal_pow_ex410RingB_iff (k : Type u) [Field k] (b : Ex410RingB k) :
    (b ∈ maximalIdeal (Ex410RingB k) ↔ ex410RingBEquivPi k b 0 = 0) ∧
      (b ∈ maximalIdeal (Ex410RingB k) ^ 2 ↔
        ∀ l : Fin 9, l.1 < 3 → ex410RingBEquivPi k b l = 0) ∧
      (b ∈ maximalIdeal (Ex410RingB k) ^ 3 ↔
        ∀ l : Fin 9, l.1 < 6 → ex410RingBEquivPi k b l = 0) := by
  have hmem (m : ℕ) (l : Fin 9) (hd : m ≤ (ex410MonB l).degree) :
      (ex410RingBEquivPi k).symm (Pi.single l 1) ∈ maximalIdeal (Ex410RingB k) ^ m := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingB_ideal_le k), ← Ideal.map_pow, ex410RingBEquivPi,
      quotientEquivPi_symm_single (hmon_inj := ex410MonB_injective)]
    exact Ideal.mem_map_of_mem _ (monomial_mem_augSpan_pow _ hd 1)
  have hzero (m : ℕ) (hx : b ∈ maximalIdeal (Ex410RingB k) ^ m) (l : Fin 9)
      (hd : (ex410MonB l).degree < m) : ex410RingBEquivPi k b l = 0 := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingB_ideal_le k), ← Ideal.map_pow] at hx
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    exact coeff_eq_zero_of_mem_augSpan_pow hf hd
  have hexp : b = ∑ l : Fin 9, (ex410RingBEquivPi k b l) •
      (ex410RingBEquivPi k).symm (Pi.single l 1) := by
    conv_lhs => rw [← (ex410RingBEquivPi k).symm_apply_apply b]
    have hv : ex410RingBEquivPi k b = ∑ l : Fin 9, (ex410RingBEquivPi k b l) • Pi.single l 1 := by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
    conv_lhs => rw [hv]
    rw [map_sum]; simp only [map_smul]
  refine ⟨⟨fun hx ↦ hzero 1 (by simpa using hx) 0 (by simp [ex410MonB, ex410MonA]), fun h0 ↦ ?_⟩,
    ⟨fun hx ⟨lv, _⟩ hl ↦ hzero 2 hx ⟨lv, _⟩
      (by interval_cases lv <;> simp [ex410MonB, ex410MonA, degree_fin_two]), fun hall ↦ ?_⟩,
    ⟨fun hx ⟨lv, _⟩ hl ↦ hzero 3 hx ⟨lv, _⟩
      (by interval_cases lv <;> simp [ex410MonB, ex410MonA, degree_fin_two]), fun hall ↦ ?_⟩⟩
  · rw [hexp, ← pow_one (maximalIdeal (Ex410RingB k))]
    refine sum_mem fun l _ ↦ ?_
    by_cases hl0 : l = 0
    · rw [hl0, h0, zero_smul]; exact zero_mem _
    · rcases l with ⟨lv, hlv⟩
      have hpos : 0 < lv := Nat.pos_of_ne_zero fun h ↦ hl0 (Fin.ext h)
      exact ((maximalIdeal (Ex410RingB k) ^ 1).restrictScalars k).smul_mem _ (hmem 1 ⟨lv, hlv⟩
        (by interval_cases lv <;> simp [ex410MonB, ex410MonA, degree_fin_two]))
  · rw [hexp]; refine sum_mem fun ⟨lv, hlv⟩ _ ↦ ?_
    by_cases hlt : lv < 3
    · rw [hall ⟨lv, hlv⟩ hlt, zero_smul]; exact zero_mem _
    · exact ((maximalIdeal (Ex410RingB k) ^ 2).restrictScalars k).smul_mem _ (hmem 2 ⟨lv, hlv⟩
        (by interval_cases lv <;> simp [ex410MonB, ex410MonA, degree_fin_two]))
  · rw [hexp]; refine sum_mem fun ⟨lv, hlv⟩ _ ↦ ?_
    by_cases hlt : lv < 6
    · rw [hall ⟨lv, hlv⟩ hlt, zero_smul]; exact zero_mem _
    · exact ((maximalIdeal (Ex410RingB k) ^ 3).restrictScalars k).smul_mem _ (hmem 3 ⟨lv, hlv⟩
        (by interval_cases lv <;> simp [ex410MonB, ex410MonA, degree_fin_two]))

private theorem finrank_maximalIdeal_pow_ex410RingB (k : Type u) [Field k] :
    Module.finrank k ((maximalIdeal (Ex410RingB k)).restrictScalars k) = 8 ∧
      Module.finrank k ((maximalIdeal (Ex410RingB k) ^ 2).restrictScalars k) = 6 ∧
      Module.finrank k ((maximalIdeal (Ex410RingB k) ^ 3).restrictScalars k) = 3 := by
  refine ⟨finrank_submodule_of_coords (ex410RingBEquivPi k) _ (fun j : Fin 8 ↦ j.succ)
      (Fin.succ_injective 8)
      (fun j ↦ (mem_maximalIdeal_pow_ex410RingB_iff k _).1.mpr (by simp))
      (fun x hx ⟨lv, hlv⟩ hl ↦ by
        by_cases h0 : lv = 0
        · subst h0; exact (mem_maximalIdeal_pow_ex410RingB_iff k x).1.mp hx
        · exact (hl ⟨⟨lv - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩).elim),
    finrank_submodule_of_coords (ex410RingBEquivPi k) _ (fun j : Fin 6 ↦ ⟨j.1 + 3, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j ↦ (mem_maximalIdeal_pow_ex410RingB_iff k _).2.1.mpr fun l hl ↦ by
        have hne : l ≠ (⟨j.1 + 3, by omega⟩ : Fin 9) := fun he ↦ by
          have := congrArg Fin.val he; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne])
      (fun x hx ⟨lv, hlv⟩ hl ↦ by
        by_cases hlt : lv < 3
        · exact (mem_maximalIdeal_pow_ex410RingB_iff k x).2.1.mp hx ⟨lv, hlv⟩ hlt
        · exact (hl ⟨⟨lv - 3, by omega⟩, Fin.ext (by dsimp; omega)⟩).elim),
    finrank_submodule_of_coords (ex410RingBEquivPi k) _ (fun j : Fin 3 ↦ ⟨j.1 + 6, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j ↦ (mem_maximalIdeal_pow_ex410RingB_iff k _).2.2.mpr fun l hl ↦ by
        have hne : l ≠ (⟨j.1 + 6, by omega⟩ : Fin 9) := fun he ↦ by
          have := congrArg Fin.val he; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne])
      (fun x hx ⟨lv, hlv⟩ hl ↦ by
        by_cases hlt : lv < 6
        · exact (mem_maximalIdeal_pow_ex410RingB_iff k x).2.2.mp hx ⟨lv, hlv⟩ hlt
        · exact (hl ⟨⟨lv - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩).elim)⟩

private theorem map_maximalIdeal_ex410RingB_eq_sq (k : Type u) [Field k] :
    (maximalIdeal (Ex410Base k)).map (algebraMap (Ex410Base k) (Ex410RingB k)) =
      maximalIdeal (Ex410RingB k) ^ 2 := by
  let q : Ex410RingA k →+* Ex410RingB k := (Ideal.Quotient.factorₐ k le_sup_left).toRingHom
  have hcomp : algebraMap (Ex410Base k) (Ex410RingB k) =
      q.comp (algebraMap (Ex410Base k) (Ex410RingA k)) := rfl
  have hmax_q : (maximalIdeal (Ex410RingA k)).map q = maximalIdeal (Ex410RingB k) := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingA_ideal_le k),
      maximalIdeal_eq_map_augSpan (ex410RingB_ideal_le k), Ideal.map_map]; rfl
  rw [hcomp, ← Ideal.map_map, map_maximalIdeal_ex410RingA_eq_sq, Ideal.map_pow, hmax_q]

/-- The embedding dimension of $B' = k[U, V] \⧸ ((U, V)^4 + (V^3))$ is $2$. -/
theorem spanFinrank_maximalIdeal_ex410RingB (k : Type u) [Field k] :
    (maximalIdeal (Ex410RingB k)).spanFinrank = 2 := by
  obtain ⟨h1, h2, -⟩ := finrank_maximalIdeal_pow_ex410RingB k
  have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex410RingB_ideal_le k)
    (maximalIdeal (Ex410RingB k))
  rw [Ideal.smul_eq_mul, ← pow_two, h1, h2] at hs; omega

/-- The extended maximal ideal $\mathfrak{m}_A B'$ in $B'$ requires $3$ generators. -/
theorem spanFinrank_map_maximalIdeal_ex410RingB (k : Type u) [Field k] :
    ((maximalIdeal (Ex410Base k)).map (algebraMap (Ex410Base k) (Ex410RingB k))).spanFinrank =
      3 := by
  obtain ⟨-, h2, h3⟩ := finrank_maximalIdeal_pow_ex410RingB k
  rw [map_maximalIdeal_ex410RingB_eq_sq]
  have hs := spanFinrank_add_finrank_maximalIdeal_smul (ex410RingB_ideal_le k)
    (maximalIdeal (Ex410RingB k) ^ 2)
  rw [Ideal.smul_eq_mul, ← pow_succ', h2, h3] at hs; omega

/-- The closed fiber $B' \⧸ \mathfrak{m}_A B'$ of Example 4.10(b) is not a complete intersection. -/
theorem not_isCompleteIntersection_closedFiber_ex410RingB (k : Type u) [Field k] :
    ¬ IsCompleteIntersection
        (Ex410RingB k ⧸ (maximalIdeal (Ex410Base k)).map
          (algebraMap (Ex410Base k) (Ex410RingB k))) := fun hCI ↦ by
  have hle := spanFinrank_map_maximalIdeal_le_of_isCompleteIntersection
    (A := Ex410Base k) (B := Ex410RingB k) hCI
  rw [spanFinrank_map_maximalIdeal_ex410RingB, spanFinrank_maximalIdeal_ex410RingB] at hle; omega

/-- The torsion ratio $t_A(B')$ of $B' = k[U, V] \⧸ ((U, V)^4 + (V^3))$ over $A$ is $1$. -/
theorem torsionRatio_ex410RingB (k : Type u) [Field k] :
    torsionRatio (Ex410Base k) (Ex410RingB k) = 1 := by
  obtain ⟨-, hr_sum, ht⟩ := torsionRatio_ex410Base_eq (k := k) (Ex410RingB k)
  have hsmul : maximalIdeal (Ex410Base k) • (⊤ : Submodule (Ex410Base k) (Ex410RingB k)) =
      (maximalIdeal (Ex410RingB k) ^ 2).restrictScalars (Ex410Base k) := by
    rw [← map_maximalIdeal_ex410RingB_eq_sq,
      ← map_algebraMap_smul_top (A := Ex410Base k) (B := Ex410RingB k) (M := Ex410RingB k)]
    ext b; change b ∈ (_ • (⊤ : Submodule (Ex410RingB k) (Ex410RingB k))) ↔ _
    rw [Ideal.smul_eq_mul, Ideal.mul_top]; rfl
  have h6 : Module.finrank k
      ((maximalIdeal (Ex410Base k) • (⊤ : Submodule (Ex410Base k) (Ex410RingB k))).restrictScalars
        k) = 6 := by rw [hsmul]; exact (finrank_maximalIdeal_pow_ex410RingB k).2.1
  rw [h6, finrank_ex410RingB] at hr_sum
  have hr : (⊤ : Submodule (Ex410Base k) (Ex410RingB k)).spanFinrank = 3 := by omega
  rw [finrank_ex410RingB, hr] at ht; norm_num at ht; exact ht

private theorem ex410RingB_mul_coords (k : Type u) [Field k] (b : Ex410RingB k) :
    let U : Ex410RingB k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
    let V : Ex410RingB k := Ideal.Quotient.mk _ (MvPolynomial.X 1)
    let c := ex410RingBEquivPi k b
    ex410RingBEquivPi k (U * b) 3 = c 1 ∧ ex410RingBEquivPi k (U * b) 4 = c 2 ∧
      ex410RingBEquivPi k (U * b) 5 = 0 ∧ ex410RingBEquivPi k (U ^ 2 * b) 6 = c 1 ∧
      ex410RingBEquivPi k (U ^ 2 * b) 7 = c 2 ∧ ex410RingBEquivPi k (U ^ 2 * b) 8 = 0 ∧
      ex410RingBEquivPi k (U * V * b) 8 = c 2 ∧ ex410RingBEquivPi k (V ^ 2 * b) 8 = c 1 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hmU : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  have hmU2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 := MvPolynomial.X_pow_eq_monomial
  have hmV2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 := MvPolynomial.X_pow_eq_monomial
  have hmUV : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hle_fin2 {a b : Fin 2 →₀ ℕ} (h0 : a 0 ≤ b 0) (h1 : a 1 ≤ b 1) : a ≤ b := fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
  dsimp only
  simp only [← map_pow, ← map_mul, ex410RingBEquivPi, quotientEquivPi_apply_mk, hmU2, hmV2, hmUV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmU, coeff_monomial_one_mul, ite_eq_left (hle_fin2 (by simp [ex410MonB, ex410MonA])
      (by simp [ex410MonB, ex410MonA]))]
    congr 1; ext i; fin_cases i <;> simp [ex410MonB, ex410MonA]
  · rw [hmU, coeff_monomial_one_mul, ite_eq_left (hle_fin2 (by simp [ex410MonB, ex410MonA])
      (by simp [ex410MonB, ex410MonA]))]
    congr 1; ext i; fin_cases i <;> simp [ex410MonB, ex410MonA]
  · rw [hmU, coeff_monomial_one_mul, ite_eq_right (fun h ↦ by
      have := h 0; simp [ex410MonB, ex410MonA] at this)]
  · rw [coeff_monomial_one_mul, ite_eq_left (hle_fin2 (by simp [ex410MonB, ex410MonA])
      (by simp [ex410MonB, ex410MonA]))]
    congr 1; ext i; fin_cases i <;> simp [ex410MonB, ex410MonA]
  · rw [coeff_monomial_one_mul, ite_eq_left (hle_fin2 (by simp [ex410MonB, ex410MonA])
      (by simp [ex410MonB, ex410MonA]))]
    congr 1; ext i; fin_cases i <;> simp [ex410MonB, ex410MonA]
  · rw [coeff_monomial_one_mul, ite_eq_right (fun h ↦ by
      have := h 0; simp [ex410MonB, ex410MonA] at this)]
  · rw [coeff_monomial_one_mul, ite_eq_left (hle_fin2 (by simp [ex410MonB, ex410MonA])
      (by simp [ex410MonB, ex410MonA]))]
    congr 1; ext i; fin_cases i <;> simp [ex410MonB, ex410MonA]
  · rw [coeff_monomial_one_mul, ite_eq_left (hle_fin2 (by simp [ex410MonB, ex410MonA])
      (by simp [ex410MonB, ex410MonA]))]
    congr 1; ext i; fin_cases i <;> simp [ex410MonB, ex410MonA]

private noncomputable def ex410RingBProj1 (k : Type u) [Field k] {d : ℕ}
    (K : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)) :
    K.restrictScalars k →ₗ[k] (Fin d → Fin 2 → k) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (LinearMap.proj (R := k) (⟨j.1 + 1, by omega⟩ : Fin 9)) ∘ₗ
      (ex410RingBEquivPi k).toLinearMap ∘ₗ (LinearMap.proj (R := k) i) ∘ₗ
      (K.restrictScalars k).subtype

private noncomputable def ex410RingBProj2 (k : Type u) [Field k] {d : ℕ}
    (S : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)) :
    S.restrictScalars k →ₗ[k] (Fin d → Fin 3 → k) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (LinearMap.proj (R := k) (⟨j.1 + 3, by omega⟩ : Fin 9)) ∘ₗ
      (ex410RingBEquivPi k).toLinearMap ∘ₗ (LinearMap.proj (R := k) i) ∘ₗ
      (S.restrictScalars k).subtype

private noncomputable def ex410RingBProj3 (k : Type u) [Field k] {d : ℕ}
    (S : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)) :
    S.restrictScalars k →ₗ[k] (Fin d → Fin 3 → k) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (LinearMap.proj (R := k) (⟨j.1 + 6, by omega⟩ : Fin 9)) ∘ₗ
      (ex410RingBEquivPi k).toLinearMap ∘ₗ (LinearMap.proj (R := k) i) ∘ₗ
      (S.restrictScalars k).subtype

private theorem ex410RingB_ker_proj1 {k : Type u} [Field k] {d : ℕ}
    {K : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)}
    (hker : K ≤ maximalIdeal (Ex410RingB k) • ⊤) :
    Module.finrank k (LinearMap.ker (ex410RingBProj1 k K)) =
      Module.finrank k
        ((K ⊓ (maximalIdeal (Ex410RingB k) ^ 2) •
          (⊤ : Submodule _ (Fin d → Ex410RingB k))).restrictScalars k) := by
  let B' := Ex410RingB k
  let F₂ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 2) • ⊤
  have hm : Submodule.map (K.restrictScalars k).subtype (LinearMap.ker (ex410RingBProj1 k K)) =
      (K ⊓ F₂).restrictScalars k := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.restrictScalars_mem,
      Submodule.mem_inf]
    refine ⟨fun ⟨z, hz, hzv⟩ ↦ hzv ▸ ⟨z.2, (mem_ideal_smul_top_pi_iff _ _).mpr fun i ↦
      (mem_maximalIdeal_pow_ex410RingB_iff k _).2.1.mpr fun ⟨lv, hlv⟩ hl ↦ ?_⟩,
      fun ⟨hvK, hv2⟩ ↦ ⟨⟨v, hvK⟩, ?_, rfl⟩⟩
    · interval_cases lv
      · exact (mem_maximalIdeal_pow_ex410RingB_iff k _).1.mp
          ((mem_ideal_smul_top_pi_iff _ _).mp (hker z.2) i)
      · exact congrFun (congrFun hz i) 0
      · exact congrFun (congrFun hz i) 1
    · ext i j; exact (mem_maximalIdeal_pow_ex410RingB_iff k _).2.1.mp
        ((mem_ideal_smul_top_pi_iff _ _).mp hv2 i) ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
  rw [← hm]
  exact (Submodule.equivMapOfInjective (K.restrictScalars k).subtype Subtype.val_injective
    (LinearMap.ker (ex410RingBProj1 k K))).finrank_eq

private theorem ex410RingB_ker_proj2 {k : Type u} [Field k] {d : ℕ}
    (K : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)) :
    Module.finrank k
        (LinearMap.ker
          (ex410RingBProj2 k
            (K ⊓ (maximalIdeal (Ex410RingB k) ^ 2) •
              (⊤ : Submodule _ (Fin d → Ex410RingB k))))) =
      Module.finrank k
        ((K ⊓ (maximalIdeal (Ex410RingB k) ^ 3) •
          (⊤ : Submodule _ (Fin d → Ex410RingB k))).restrictScalars k) := by
  let B' := Ex410RingB k
  let F₂ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 2) • ⊤
  let F₃ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 3) • ⊤
  have hm : Submodule.map ((K ⊓ F₂).restrictScalars k).subtype
        (LinearMap.ker (ex410RingBProj2 k (K ⊓ F₂))) =
      (K ⊓ F₃).restrictScalars k := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.restrictScalars_mem,
      Submodule.mem_inf]
    refine ⟨fun ⟨z, hz, hzv⟩ ↦ hzv ▸ ⟨z.2.1, (mem_ideal_smul_top_pi_iff _ _).mpr fun i ↦
      (mem_maximalIdeal_pow_ex410RingB_iff k _).2.2.mpr fun ⟨lv, hlv⟩ hl ↦ ?_⟩,
      fun ⟨hvK, hv3⟩ ↦ ⟨⟨v, hvK, Submodule.smul_mono (Ideal.pow_le_pow_right (by decide))
        le_rfl hv3⟩, ?_, rfl⟩⟩
    · by_cases hlt3 : lv < 3
      · exact (mem_maximalIdeal_pow_ex410RingB_iff k _).2.1.mp
          ((mem_ideal_smul_top_pi_iff _ _).mp z.2.2 i) ⟨lv, hlv⟩ hlt3
      · interval_cases lv
        · exact congrFun (congrFun hz i) 0
        · exact congrFun (congrFun hz i) 1
        · exact congrFun (congrFun hz i) 2
    · ext i j; exact (mem_maximalIdeal_pow_ex410RingB_iff k _).2.2.mp
        ((mem_ideal_smul_top_pi_iff _ _).mp hv3 i) ⟨j.1 + 3, by omega⟩ (by dsimp; omega)
  rw [← hm]
  exact (Submodule.equivMapOfInjective ((K ⊓ F₂).restrictScalars k).subtype
    Subtype.val_injective (LinearMap.ker (ex410RingBProj2 k (K ⊓ F₂)))).finrank_eq

private theorem ex410RingB_inj_proj3 {k : Type u} [Field k] {d : ℕ}
    (K : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)) :
    Function.Injective
      (ex410RingBProj3 k
        (K ⊓ (maximalIdeal (Ex410RingB k) ^ 3) • (⊤ : Submodule _ (Fin d → Ex410RingB k)))) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro z hz
  ext1; ext i; apply (ex410RingBEquivPi k).injective; ext ⟨lv, hlv⟩
  change ex410RingBEquivPi k (z.1 i) ⟨lv, hlv⟩ = 0
  by_cases hlt6 : lv < 6
  · exact (mem_maximalIdeal_pow_ex410RingB_iff k _).2.2.mp
      ((mem_ideal_smul_top_pi_iff _ _).mp z.2.2 i) ⟨lv, hlv⟩ hlt6
  · interval_cases lv
    · exact congrFun (congrFun hz i) 0
    · exact congrFun (congrFun hz i) 1
    · exact congrFun (congrFun hz i) 2

private noncomputable def ex410RingBPadMap (k : Type u) [Field k] (d : ℕ) :
    (Fin d → Fin 2 → k) →ₗ[k] (Fin d → Fin 3 → k) where
  toFun := fun w i ↦ ![w i 0, w i 1, 0]
  map_add' := fun _ _ ↦ by ext i j; fin_cases j <;> simp
  map_smul' := fun _ _ ↦ by ext i j; fin_cases j <;> simp

private theorem ex410RingBPadMap_inj (k : Type u) [Field k] (d : ℕ) :
    Function.Injective (ex410RingBPadMap k d) := fun _ _ hw ↦ by
  ext i j; fin_cases j
  · exact congrFun (congrFun hw i) 0
  · exact congrFun (congrFun hw i) 1

private theorem ex410RingB_pad_le_range2 {k : Type u} [Field k] {d : ℕ}
    {K : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)}
    (hker : K ≤ maximalIdeal (Ex410RingB k) • ⊤) :
    Submodule.map (ex410RingBPadMap k d) (LinearMap.range (ex410RingBProj1 k K)) ≤
      LinearMap.range
        (ex410RingBProj2 k
          (K ⊓ (maximalIdeal (Ex410RingB k) ^ 2) • (⊤ : Submodule _ (Fin d → Ex410RingB k)))) := by
  let B' := Ex410RingB k
  let F₂ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 2) • ⊤
  let U : B' := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  have hU : U ∈ maximalIdeal B' := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingB_ideal_le k)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self (0 : Fin 2)))
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  have hmem : U • z.1 ∈ K ⊓ F₂ :=
    ⟨K.smul_mem U z.2, (mem_ideal_smul_top_pi_iff _ _).mpr fun i ↦ by
      rw [pow_two]; exact Ideal.mul_mem_mul hU ((mem_ideal_smul_top_pi_iff _ _).mp (hker z.2) i)⟩
  refine ⟨⟨U • z.1, hmem⟩, ?_⟩
  ext i j; have hmc := ex410RingB_mul_coords k (z.1 i)
  fin_cases j
  · exact hmc.1
  · exact hmc.2.1
  · exact hmc.2.2.1

private theorem ex410RingB_pad_lt_range3 {k : Type u} [Field k] {d : ℕ}
    {K : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)}
    (hker : K ≤ maximalIdeal (Ex410RingB k) • ⊤)
    (hne : LinearMap.range (ex410RingBProj1 k K) ≠ ⊥) :
    Submodule.map (ex410RingBPadMap k d) (LinearMap.range (ex410RingBProj1 k K)) <
      LinearMap.range
        (ex410RingBProj3 k
          (K ⊓ (maximalIdeal (Ex410RingB k) ^ 3) • (⊤ : Submodule _ (Fin d → Ex410RingB k)))) := by
  let B' := Ex410RingB k
  let F₃ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 3) • ⊤
  let U : B' := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let V : B' := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  have hUV (j : Fin 2) : (Ideal.Quotient.mk _ (MvPolynomial.X j) : B') ∈ maximalIdeal B' := by
    rw [maximalIdeal_eq_map_augSpan (ex410RingB_ideal_le k)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j))
  have hsmul_F₃ {b : B'} (hb : b ∈ maximalIdeal B' ^ 2) {z : Fin d → B'} (hz : z ∈ K) :
      b • z ∈ K ⊓ F₃ :=
    ⟨K.smul_mem b hz, (mem_ideal_smul_top_pi_iff _ _).mpr fun i ↦ by
      have h3p : maximalIdeal B' ^ 3 = maximalIdeal B' ^ 2 * maximalIdeal B' := by rw [← pow_succ]
      rw [h3p]
      exact Ideal.mul_mem_mul hb ((mem_ideal_smul_top_pi_iff _ _).mp (hker hz) i)⟩
  have hmap_le₃ :
      Submodule.map (ex410RingBPadMap k d) (LinearMap.range (ex410RingBProj1 k K)) ≤
        LinearMap.range (ex410RingBProj3 k (K ⊓ F₃)) := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨⟨U ^ 2 • z.1, hsmul_F₃ (Ideal.pow_mem_pow (hUV 0) 2) z.2⟩, ?_⟩
    ext i j; have hmc := ex410RingB_mul_coords k (z.1 i)
    fin_cases j
    · exact hmc.2.2.2.1
    · exact hmc.2.2.2.2.1
    · exact hmc.2.2.2.2.2.1
  obtain ⟨w₀, ⟨z₀, rfl⟩, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ (i₀ : Fin d) (j₀ : Fin 2), ex410RingBProj1 k K z₀ i₀ j₀ ≠ 0 := by
    by_contra! hall; exact hw₀ (by ext i j; exact hall i j)
  have hex_y : ∃ y : (K ⊓ F₃).restrictScalars k, ex410RingBProj3 k (K ⊓ F₃) y i₀ 2 ≠ 0 := by
    have hmc := ex410RingB_mul_coords k (z₀.1 i₀)
    by_cases h1 : ex410RingBProj1 k K z₀ i₀ 1 ≠ 0
    · have hUV2 : U * V ∈ maximalIdeal B' ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul (hUV 0) (hUV 1)
      exact ⟨⟨(U * V) • z₀.1, hsmul_F₃ hUV2 z₀.2⟩, hmc.2.2.2.2.2.2.1.trans_ne h1⟩
    · push Not at h1
      have h0 : ex410RingBProj1 k K z₀ i₀ 0 ≠ 0 := by
        fin_cases j₀
        · exact hij₀
        · exact (hij₀ h1).elim
      exact ⟨⟨V ^ 2 • z₀.1, hsmul_F₃ (Ideal.pow_mem_pow (hUV 1) 2) z₀.2⟩,
        hmc.2.2.2.2.2.2.2.trans_ne h0⟩
  obtain ⟨y, hy⟩ := hex_y
  exact lt_of_le_of_ne hmap_le₃ fun heq ↦ by
    obtain ⟨w, _, hw⟩ := Submodule.mem_map.mp (heq ▸ LinearMap.mem_range_self _ y)
    exact hy ((congrFun (congrFun hw i₀) 2).symm.trans rfl)

private theorem ex410RingB_strict_ker_ineq {k : Type u} [Field k] {d : ℕ}
    {K : Submodule (Ex410RingB k) (Fin d → Ex410RingB k)}
    (hker : K ≤ maximalIdeal (Ex410RingB k) • ⊤) (hK_ne : K ≠ ⊥) :
    2 * Module.finrank k (K.restrictScalars k) <
      3 * Module.finrank k
        ((K ⊓ (maximalIdeal (Ex410RingB k) ^ 2) • ⊤).restrictScalars k) := by
  let B' := Ex410RingB k
  let F := Fin d → B'
  let F₂ : Submodule B' F := (maximalIdeal B' ^ 2) • ⊤
  let F₃ : Submodule B' F := (maximalIdeal B' ^ 3) • ⊤
  have : FiniteDimensional k (K.restrictScalars k) :=
    FiniteDimensional.of_injective (K.subtype.restrictScalars k) Subtype.val_injective
  have : FiniteDimensional k ((K ⊓ F₂).restrictScalars k) :=
    FiniteDimensional.of_injective ((K ⊓ F₂).subtype.restrictScalars k) Subtype.val_injective
  have : FiniteDimensional k ((K ⊓ F₃).restrictScalars k) :=
    FiniteDimensional.of_injective ((K ⊓ F₃).subtype.restrictScalars k) Subtype.val_injective
  have hrn_1 := LinearMap.finrank_range_add_finrank_ker (ex410RingBProj1 k K)
  have hrn_2 := LinearMap.finrank_range_add_finrank_ker (ex410RingBProj2 k (K ⊓ F₂))
  have hrn_3 : Module.finrank k (LinearMap.range (ex410RingBProj3 k (K ⊓ F₃))) =
      Module.finrank k ((K ⊓ F₃).restrictScalars k) :=
    LinearMap.finrank_range_of_inj (ex410RingB_inj_proj3 K)
  rw [ex410RingB_ker_proj1 hker] at hrn_1
  rw [ex410RingB_ker_proj2 K] at hrn_2
  set q := Module.finrank k (LinearMap.range (ex410RingBProj1 k K))
  set n₀ := Module.finrank k (K.restrictScalars k)
  set n₂ := Module.finrank k ((K ⊓ F₂).restrictScalars k)
  set n₃ := Module.finrank k ((K ⊓ F₃).restrictScalars k)
  set r₂ := Module.finrank k (LinearMap.range (ex410RingBProj2 k (K ⊓ F₂)))
  set r₃ := Module.finrank k (LinearMap.range (ex410RingBProj3 k (K ⊓ F₃)))
  have h1 : q + n₂ = n₀ := hrn_1
  have h2 : r₂ + n₃ = n₂ := hrn_2
  have h3 : r₃ = n₃ := hrn_3
  by_cases hq : q = 0
  · have : Nontrivial (K.restrictScalars k) := by
      obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
      exact ⟨⟨x, hxK⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩
    have hK_pos : 0 < n₀ := Module.finrank_pos
    omega
  · have hran₁_ne : LinearMap.range (ex410RingBProj1 k K) ≠ ⊥ := fun hb ↦ by
      have hq0 : q = 0 := by dsimp only [q]; rw [hb, finrank_bot]
      exact hq hq0
    have hdim_T :
        Module.finrank k
          (Submodule.map (ex410RingBPadMap k d) (LinearMap.range (ex410RingBProj1 k K))) = q :=
      (Submodule.equivMapOfInjective (ex410RingBPadMap k d) (ex410RingBPadMap_inj k d)
        _).finrank_eq.symm
    have hq_le₂ : q ≤ r₂ := by
      rw [← hdim_T]; exact Submodule.finrank_mono (ex410RingB_pad_le_range2 hker)
    have hq_lt₃ : q < r₃ := by
      rw [← hdim_T]
      exact Submodule.finrank_lt_finrank_of_lt (ex410RingB_pad_lt_range3 hker hran₁_ne)
    change 2 * n₀ < 3 * n₂; omega

private theorem ex410RingB_finrank_F2 {k : Type u} [Field k] (d : ℕ) :
    Module.finrank k
        (((maximalIdeal (Ex410RingB k) ^ 2) •
          (⊤ : Submodule (Ex410RingB k) (Fin d → Ex410RingB k))).restrictScalars k) =
      d * 6 := by
  let B' := Ex410RingB k
  let F₂ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 2) • ⊤
  let I₂ := (maximalIdeal B' ^ 2).restrictScalars k
  let eF₂ : F₂.restrictScalars k ≃ₗ[k] (Fin d → I₂) := LinearEquiv.ofLinearMap
    { toFun := fun x i ↦ ⟨x.1 i, (mem_ideal_smul_top_pi_iff _ x.1).mp x.2 i⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, (mem_ideal_smul_top_pi_iff _ _).mpr fun i ↦ (g i).2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
  rw [eF₂.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    (finrank_maximalIdeal_pow_ex410RingB k).2.1]

private theorem ex410RingB_rel_eq {k : Type u} [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M] [Module k M]
    [IsScalarTower k (Ex410RingB k) M] [IsScalarTower (Ex410Base k) (Ex410RingB k) M]
    [IsScalarTower k (Ex410Base k) M] [FiniteDimensional k M]
    {d : ℕ} (p : (Fin d → Ex410RingB k) →ₗ[Ex410RingB k] M) (hp : Function.Surjective p) :
    3 * (⊤ : Submodule (Ex410Base k) M).spanFinrank +
        2 * Module.finrank k ((LinearMap.ker p).restrictScalars k) =
      Module.finrank k M +
        3 * Module.finrank k
          ((LinearMap.ker p ⊓ (maximalIdeal (Ex410RingB k) ^ 2) • ⊤).restrictScalars k) := by
  let A := Ex410Base k
  let B' := Ex410RingB k
  let F := Fin d → B'
  let K : Submodule B' F := LinearMap.ker p
  let F₂ : Submodule B' F := (maximalIdeal B' ^ 2) • ⊤
  have : FiniteDimensional k (K.restrictScalars k) :=
    FiniteDimensional.of_injective (K.subtype.restrictScalars k) Subtype.val_injective
  have : FiniteDimensional k ((K ⊓ F₂).restrictScalars k) :=
    FiniteDimensional.of_injective ((K ⊓ F₂).subtype.restrictScalars k) Subtype.val_injective
  have hp_k : Function.Surjective (p.restrictScalars k) := hp
  have hrn_p := LinearMap.finrank_range_add_finrank_ker (p.restrictScalars k)
  rw [LinearMap.range_eq_top.mpr hp_k, finrank_top, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_fin, smul_eq_mul, finrank_ex410RingB] at hrn_p
  have hK_eq_ker : Module.finrank k (LinearMap.ker (p.restrictScalars k)) =
      Module.finrank k (K.restrictScalars k) := rfl
  rw [hK_eq_ker] at hrn_p
  let p₂ := (p.restrictScalars k).comp (F₂.restrictScalars k).subtype
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker p₂
  have hran₂ : LinearMap.range p₂ = (maximalIdeal A • (⊤ : Submodule A M)).restrictScalars k := by
    have hmapB : Submodule.map p F₂ = (maximalIdeal B' ^ 2) • (⊤ : Submodule B' M) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hp]
    rw [← map_maximalIdeal_ex410RingB_eq_sq] at hmapB
    ext m; change m ∈ LinearMap.range p₂ ↔ m ∈ maximalIdeal A • (⊤ : Submodule A M)
    rw [← map_algebraMap_smul_top (A := A) (B := B') (M := M)]
    change (∃ x : F₂, p x.1 = m) ↔
      m ∈ (maximalIdeal A).map (algebraMap A B') • (⊤ : Submodule B' M)
    rw [← hmapB, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨v, hv, hvm⟩ ↦ ⟨⟨v, hv⟩, hvm⟩⟩
  have hker₂ : Module.finrank k (LinearMap.ker p₂) =
      Module.finrank k ((K ⊓ F₂).restrictScalars k) := by
    have hm : Submodule.map (F₂.restrictScalars k).subtype (LinearMap.ker p₂) =
        (K ⊓ F₂).restrictScalars k := by
      ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, p₂, LinearMap.comp_apply,
        Submodule.restrictScalars_mem, Submodule.mem_inf]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ ⟨hx, x.2⟩, fun ⟨hvK, hv2⟩ ↦ ⟨⟨v, hv2⟩, hvK, rfl⟩⟩
    rw [← hm]
    exact (Submodule.equivMapOfInjective (F₂.restrictScalars k).subtype Subtype.val_injective
      (LinearMap.ker p₂)).finrank_eq
  rw [hran₂, hker₂, ex410RingB_finrank_F2] at hrn₂
  have hr_sum := spanFinrank_add_finrank_maximalIdeal_smul (ex410Base_ideal_le k)
    (⊤ : Submodule A M)
  have htop : Module.finrank k ((⊤ : Submodule A M).restrictScalars k) = Module.finrank k M :=
    finrank_top k M
  rw [htop] at hr_sum
  set r := (⊤ : Submodule A M).spanFinrank
  set n₁ := Module.finrank k ((maximalIdeal A • (⊤ : Submodule A M)).restrictScalars k)
  set nM := Module.finrank k M
  set nK := Module.finrank k (K.restrictScalars k)
  set nK₂ := Module.finrank k ((K ⊓ F₂).restrictScalars k)
  change nM + nK = d * 9 at hrn_p
  change n₁ + nK₂ = d * 6 at hrn₂
  change r + n₁ = nM at hr_sum
  omega

private theorem finrank_ex410RingB_fun {k : Type u} [Field k] (ι : Type*) [Fintype ι] :
    Module.finrank k (ι → Ex410RingB k) = Fintype.card ι * 9 := by
  let e : (ι → Ex410RingB k) ≃ₗ[k] (ι → Fin 9 → k) :=
    LinearEquiv.piCongrRight fun _ ↦ ex410RingBEquivPi k
  have h1 : Module.finrank k (ι → Ex410RingB k) = Module.finrank k (ι → Fin 9 → k) := e.finrank_eq
  have h2 : Module.finrank k (ι → Fin 9 → k) = Fintype.card ι * 9 := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact h1.trans h2

private theorem ex410RingB_module_free_finrank (k : Type u) [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410RingB k) M] [Module k M] [IsScalarTower k (Ex410RingB k) M]
    [Module.Finite (Ex410RingB k) M] [Module.Free (Ex410RingB k) M] :
    Module.finrank (ResidueField (Ex410RingB k)) (ResidueField (Ex410RingB k) ⊗[Ex410RingB k] M) *
        9 =
      Module.finrank k M := by
  let B' := Ex410RingB k
  let ι := Module.Free.ChooseBasisIndex B' M
  let bM := Module.Free.chooseBasis B' M
  let eM : M ≃ₗ[B'] (ι → B') := bM.repr.trans (Finsupp.linearEquivFunOnFinite B' B' ι)
  have hfin_M : Module.finrank k M = Fintype.card ι * 9 :=
    (eM.restrictScalars k).finrank_eq.trans (finrank_ex410RingB_fun ι)
  let d := Module.finrank (ResidueField B') (ResidueField B' ⊗[B'] M)
  have hd_span : d = (⊤ : Submodule B' M).spanFinrank := by
    change Module.finrank (ResidueField B') (ResidueField B' ⊗[B'] M) = _
    rw [← torResidueFinrank_zero_eq_finrank_tensor, torResidueFinrank_zero_eq_spanFinrank]
  have hle : d ≤ Fintype.card ι := by
    rw [hd_span]
    refine (Module.Finite.fg_top.spanFinrank_le_iff_exists_fin_generating_family
      (Fintype.card ι)).mpr ⟨bM ∘ (Fintype.equivFin ι).symm, ?_⟩
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, bM.span_eq]
  have hge : Fintype.card ι ≤ d := by
    obtain ⟨p, hp, _⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul B' M
    have : FiniteDimensional k M := Module.Finite.trans B' M
    have hfin_d : Module.finrank k (Fin d → B') = d * 9 :=
      (finrank_ex410RingB_fun (Fin d)).trans (by rw [Fintype.card_fin])
    have hle_M : Module.finrank k M ≤ Module.finrank k (Fin d → B') := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (p.restrictScalars k)
      have hsurj : Function.Surjective (p.restrictScalars k) := hp
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
      exact Nat.le.intro hrn
    rw [hfin_M, hfin_d] at hle_M
    exact Nat.le_of_mul_le_mul_right hle_M (by decide)
  have hd_eq : d = Fintype.card ι := le_antisymm hle hge
  change d * 9 = Module.finrank k M
  rw [hd_eq, hfin_M]

private theorem ex410RingB_module_one_le (k : Type u) [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M] [Module k M]
    [IsScalarTower k (Ex410RingB k) M] [IsScalarTower (Ex410Base k) (Ex410RingB k) M]
    [IsScalarTower k (Ex410Base k) M] [Module.Finite (Ex410RingB k) M] [FiniteDimensional k M] :
    Module.finrank k M ≤ 3 * (⊤ : Submodule (Ex410Base k) M).spanFinrank ∧
      (Module.finrank k M = 3 * (⊤ : Submodule (Ex410Base k) M).spanFinrank →
        Module.Free (Ex410RingB k) M) := by
  let A := Ex410Base k
  let B' := Ex410RingB k
  set r := (⊤ : Submodule A M).spanFinrank
  obtain ⟨p, hp, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul B' M
  let d := Module.finrank (ResidueField B') (ResidueField B' ⊗[B'] M)
  let K : Submodule B' (Fin d → B') := LinearMap.ker p
  let F₂ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 2) • ⊤
  have hrel : 3 * r + 2 * Module.finrank k (K.restrictScalars k) =
      Module.finrank k M + 3 * Module.finrank k ((K ⊓ F₂).restrictScalars k) :=
    ex410RingB_rel_eq M p hp
  set nM := Module.finrank k M
  set nK := Module.finrank k (K.restrictScalars k)
  set nK₂ := Module.finrank k ((K ⊓ F₂).restrictScalars k)
  have hineq_K : 2 * nK ≤ 3 * nK₂ := by
    by_cases hK : K = ⊥
    · have h1 : K.restrictScalars k = ⊥ := by ext x; simp [hK]
      change 2 * Module.finrank k (K.restrictScalars k) ≤ _
      rw [h1, finrank_bot, mul_zero]; exact Nat.zero_le _
    · exact (ex410RingB_strict_ker_ineq hker hK).le
  have hM_le : nM ≤ 3 * r := by omega
  refine ⟨hM_le, fun hM_eq ↦ ?_⟩
  have hK_bot : K = ⊥ := by
    by_contra hK_ne
    have hlt : 2 * nK < 3 * nK₂ := ex410RingB_strict_ker_ineq hker hK_ne
    omega
  exact Module.Free.of_equiv (LinearEquiv.ofBijective p ⟨LinearMap.ker_eq_bot.mp hK_bot, hp⟩)

private theorem ex410RingB_module_free_eq_one (k : Type u) [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M] [Module k M]
    [IsScalarTower k (Ex410RingB k) M] [IsScalarTower (Ex410Base k) (Ex410RingB k) M]
    [IsScalarTower k (Ex410Base k) M] [Module.Finite (Ex410RingB k) M] [FiniteDimensional k M]
    [Module.Free (Ex410RingB k) M] :
    Module.finrank k M = 3 * (⊤ : Submodule (Ex410Base k) M).spanFinrank := by
  let A := Ex410Base k
  let B' := Ex410RingB k
  set r := (⊤ : Submodule A M).spanFinrank
  obtain ⟨p, hp, _⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul B' M
  let d := Module.finrank (ResidueField B') (ResidueField B' ⊗[B'] M)
  let K : Submodule B' (Fin d → B') := LinearMap.ker p
  let F₂ : Submodule B' (Fin d → B') := (maximalIdeal B' ^ 2) • ⊤
  have hrel : 3 * r + 2 * Module.finrank k (K.restrictScalars k) =
      Module.finrank k M + 3 * Module.finrank k ((K ⊓ F₂).restrictScalars k) :=
    ex410RingB_rel_eq M p hp
  have hm_free : d * 9 = Module.finrank k M := ex410RingB_module_free_finrank k M
  have hrn_p := LinearMap.finrank_range_add_finrank_ker (p.restrictScalars k)
  have hsurj : Function.Surjective (p.restrictScalars k) := hp
  have hdom : Module.finrank k (Fin d → B') = d * 9 :=
    (finrank_ex410RingB_fun (Fin d)).trans (by rw [Fintype.card_fin])
  have hrng : Module.finrank k (LinearMap.range (p.restrictScalars k)) = Module.finrank k M := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  rw [hrng, hdom] at hrn_p
  have : FiniteDimensional k (K.restrictScalars k) :=
    FiniteDimensional.of_injective (K.subtype.restrictScalars k) Subtype.val_injective
  have hnK2_le :
      Module.finrank k ((K ⊓ F₂).restrictScalars k) ≤ Module.finrank k (K.restrictScalars k) :=
    Submodule.finrank_mono (Submodule.restrictScalars_mono k inf_le_left)
  have hrn_p' : Module.finrank k M + Module.finrank k (K.restrictScalars k) = d * 9 := hrn_p
  omega

private theorem ex410RingB_module_ineq_and_free_aux (k : Type u) [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M] [Module k M]
    [IsScalarTower k (Ex410RingB k) M] [IsScalarTower (Ex410Base k) (Ex410RingB k) M]
    [IsScalarTower k (Ex410Base k) M] [Module.Finite (Ex410RingB k) M] [FiniteDimensional k M]
    [Nontrivial M] :
    1 ≤ torsionRatio (Ex410Base k) M ∧
      (torsionRatio (Ex410Base k) M = 1 ↔ Module.Free (Ex410RingB k) M) := by
  obtain ⟨hr_pos, _, ht⟩ := torsionRatio_ex410Base_eq (k := k) M
  obtain ⟨hM_le, hM_free⟩ := ex410RingB_module_one_le k M
  set r := (⊤ : Submodule (Ex410Base k) M).spanFinrank
  have hr_pos_q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
  have hM_le_q : (Module.finrank k M : ℚ) ≤ 3 * (r : ℚ) := by exact_mod_cast hM_le
  refine ⟨by rw [ht, le_div_iff₀ hr_pos_q]; linarith, ⟨fun heq1 ↦ ?_, fun hfree ↦ ?_⟩⟩
  · rw [ht, div_eq_iff hr_pos_q.ne'] at heq1
    exact hM_free (by exact_mod_cast (by linarith : (Module.finrank k M : ℚ) = 3 * (r : ℚ)))
  · have hM_eq := ex410RingB_module_free_eq_one k M
    have hM_eq_q : (Module.finrank k M : ℚ) = 3 * (r : ℚ) := by exact_mod_cast hM_eq
    rw [ht, hM_eq_q, div_eq_iff hr_pos_q.ne']; ring

private theorem ex410RingB_module_ineq_and_free {k : Type u} [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M]
    [IsScalarTower (Ex410Base k) (Ex410RingB k) M] [Module.Finite (Ex410RingB k) M] [Nontrivial M] :
    1 ≤ torsionRatio (Ex410Base k) M ∧
      (torsionRatio (Ex410Base k) M = 1 ↔ Module.Free (Ex410RingB k) M) := by
  let _ : Module k M := Module.compHom M (algebraMap k (Ex410RingB k))
  have _ : IsScalarTower k (Ex410RingB k) M := ⟨fun c b m ↦ by
    change (c • b) • m = (algebraMap k (Ex410RingB k) c) • (b • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have _ : IsScalarTower k (Ex410Base k) M := ⟨fun c a m ↦ by
    rw [← IsScalarTower.algebraMap_smul (Ex410RingB k) (c • a) m,
      ← IsScalarTower.algebraMap_smul (Ex410RingB k) a m, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply k (Ex410Base k) (Ex410RingB k), mul_smul]; rfl⟩
  have _ : FiniteDimensional k M := Module.Finite.trans (Ex410RingB k) M
  exact ex410RingB_module_ineq_and_free_aux k M

/-- Over $B' = k[U, V] \⧸ ((U, V)^4 + (V^3))$, every nontrivial finite $B'$-module $M$ satisfies
$1 \le t_A(M)$ over $A = k[X_0, X_1, X_2] \⧸ \mathfrak{m}^2$. -/
theorem one_le_torsionRatio_of_module_ex410RingB {k : Type u} [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M]
    [IsScalarTower (Ex410Base k) (Ex410RingB k) M] [Module.Finite (Ex410RingB k) M] [Nontrivial M] :
    1 ≤ torsionRatio (Ex410Base k) M := (ex410RingB_module_ineq_and_free M).1

/-- Over $B' = k[U, V] \⧸ ((U, V)^4 + (V^3))$, a nontrivial finite $B'$-module $M$ satisfies
$t_A(M) = 1$ if and only if $M$ is free over $B'$. -/
theorem torsionRatio_eq_one_iff_free_ex410RingB {k : Type u} [Field k] (M : Type u)
    [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M]
    [IsScalarTower (Ex410Base k) (Ex410RingB k) M] [Module.Finite (Ex410RingB k) M] [Nontrivial M] :
    torsionRatio (Ex410Base k) M = 1 ↔ Module.Free (Ex410RingB k) M :=
  (ex410RingB_module_ineq_and_free M).2

/-- Counterexample showing that the nonzero hypothesis (`[Nontrivial M]`) is necessary in
Example 4.10(b) (, `balanced.tex:940–942`, `arXiv:2204.07006`):
the zero `Ex410RingB k`-module `PUnit.{u + 1}` is finite and free over `Ex410RingB k`, yet
`torsionRatio (Ex410Base k) PUnit.{u + 1} = 0 < 1` (contradicting the literal unguarded bound). -/
theorem not_one_le_torsionRatio_punit_ex410RingB (k : Type u) [Field k] :
    Module.Finite (Ex410RingB k) PUnit.{u + 1} ∧
      Module.Free (Ex410RingB k) PUnit.{u + 1} ∧
      torsionRatio (Ex410Base k) PUnit.{u + 1} = 0 ∧
      ¬ (1 : ℚ) ≤ torsionRatio (Ex410Base k) PUnit.{u + 1} := by
  have hfin : Module.Finite (Ex410RingB k) PUnit.{u + 1} := Module.Finite.of_finite
  have hfree : Module.Free (Ex410RingB k) PUnit.{u + 1} :=
    Module.Free.of_subsingleton (Ex410RingB k) PUnit.{u + 1}
  have h0 : torsionRatio (Ex410Base k) PUnit.{u + 1} = 0 :=
    torsionRatio_of_subsingleton (Ex410Base k) PUnit.{u + 1}
  refine ⟨hfin, hfree, h0, ?_⟩
  rw [h0]
  norm_num

/-- Complete statement of Example 4.10(b). -/
theorem example_4_10_b (k : Type u) [Field k] :
    torsionRatio (Ex410Base k) (Ex410RingB k) = 1 ∧
      (maximalIdeal (Ex410RingB k)).spanFinrank = 2 ∧
      ((maximalIdeal (Ex410Base k)).map (algebraMap (Ex410Base k) (Ex410RingB k))).spanFinrank =
        3 ∧
      ¬ IsCompleteIntersection
          (Ex410RingB k ⧸ (maximalIdeal (Ex410Base k)).map
            (algebraMap (Ex410Base k) (Ex410RingB k))) ∧
      ∀ (M : Type u) [AddCommGroup M] [Module (Ex410Base k) M] [Module (Ex410RingB k) M]
        [IsScalarTower (Ex410Base k) (Ex410RingB k) M] [Module.Finite (Ex410RingB k) M]
        [Nontrivial M],
        1 ≤ torsionRatio (Ex410Base k) M ∧
          (torsionRatio (Ex410Base k) M = 1 ↔ Module.Free (Ex410RingB k) M) :=
  ⟨torsionRatio_ex410RingB k, spanFinrank_maximalIdeal_ex410RingB k,
    spanFinrank_map_maximalIdeal_ex410RingB k, not_isCompleteIntersection_closedFiber_ex410RingB k,
    fun M _ _ _ _ _ _ ↦ ex410RingB_module_ineq_and_free M⟩

end Example410b

end Papers.arxiv_2204_07006
