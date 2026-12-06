module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors",
   lipics-ccc-2022-4, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_4.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Field Trace, Bent Functions, and Directional Affine Extractors

This module formalizes Sections 2.1, 2.2, and 4 of Svyatoslav Gryaznov, Pavel Pudlák, and Navid
Talebanfard, *Linear Branching Programs and Directional Affine Extractors* (LIPIcs CCC 2022,
Vol. 234, pp. 4:1--4:16, DOI: `10.4230/LIPIcs.CCC.2022.4`):

- The Frobenius power-sum formula for the finite field trace (`trace_eq_sum_frobenius`) and
  representations of `𝔽_p`-linear forms via the trace map (Propositions 5 and 6).
- Parseval's identity, the affine-subspace Fourier average formula, and the folklore bent-function
  extractor/disperser bound (Lemma 13).
- Bentness and affine extraction/dispersion for trace-bilinear functions (Lemma 14).
- Directional affine extraction/dispersion for the trace-trilinear function `Tr(x y z)`
  (Theorem 15), together with a non-vacuity witness over `GaloisField 2 k` for every `k ≥ 1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2022_4

/-! ### Section 1: Finite Field Trace and Propositions 5 and 6 -/

private theorem card_eq_prime_pow_finrank {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Fintype K] [Algebra (ZMod p) K] :
    Fintype.card K = p ^ Module.finrank (ZMod p) K := by
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
  simpa [Nat.card_eq_fintype_card, ZMod.card] using h

private theorem charP_of_algebra_zmod {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] : CharP K p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p

private noncomputable def frobAlgEquiv (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod p) K] : K ≃ₐ[ZMod p] K := by
  have : CharP K p := charP_of_algebra_zmod
  let f : K →ₐ[ZMod p] K :=
    { toFun := fun x => x ^ p
      map_one' := one_pow p
      map_mul' := fun x y => mul_pow x y p
      map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
      map_add' := fun x y => add_pow_char x y p
      commutes' := fun c => by rw [← map_pow, ZMod.pow_card] }
  exact AlgEquiv.ofBijective f (Finite.injective_iff_bijective.mp f.toRingHom.injective)

private theorem frobAlgEquiv_pow_apply {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] (i : ℕ) (x : K) :
    ((frobAlgEquiv p K) ^ i) x = x ^ (p ^ i) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih]
    change (x ^ p) ^ (p ^ i) = x ^ (p ^ (i + 1))
    rw [← pow_mul, ← pow_succ']

private theorem isGalois_zmod_finiteField (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Finite K] [Algebra (ZMod p) K] : IsGalois (ZMod p) K := by
  have : Fintype K := Fintype.ofFinite K
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  let q := Fintype.card K
  let P : Polynomial (ZMod p) := Polynomial.X ^ q - Polynomial.X
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hPmap : P.map (algebraMap (ZMod p) K) = Polynomial.X ^ q - Polynomial.X := by
    simp [P]
  have hPne : (Polynomial.X ^ q - Polynomial.X : Polynomial K) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : Polynomial K => f.coeff q) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hc
    have hq1 : 1 ≠ q := by omega
    simp [hq1] at hc
  have hsplit : (P.map (algebraMap (ZMod p) K)).Splits := by
    rw [Polynomial.splits_iff_card_roots, hPmap]
    have hdeg : (Polynomial.X ^ q - Polynomial.X : Polynomial K).natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    apply le_antisymm (Polynomial.card_roots' _)
    rw [hdeg]
    have hsub : (Finset.univ : Finset K).val ≤
        (Polynomial.X ^ q - Polynomial.X : Polynomial K).roots := by
      rw [Multiset.le_iff_subset Finset.univ.nodup]
      intro a _
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp [q, FiniteField.pow_card]
    simpa [q] using Multiset.card_le_card hsub
  have hadj : Algebra.adjoin (ZMod p) (P.rootSet K) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    apply Algebra.subset_adjoin
    rw [Polynomial.mem_rootSet_of_ne]
    · simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPmap, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, q, FiniteField.pow_card, sub_self]
    · intro h0; apply hPne; rw [← hPmap, h0, Polynomial.map_zero]
  have : Polynomial.IsSplittingField (ZMod p) K P := ⟨hsplit, hadj⟩
  have : Normal (ZMod p) K := Normal.of_isSplittingField P
  exact ⟨⟩

/-- Frobenius power-sum formula for the finite field trace: for a finite field `K` of degree `n`
over `𝔽_p`, `Tr(x) = ∑_{i=0}^{n-1} x^{p^i}` (Section 2.1). -/
theorem trace_eq_sum_frobenius {p n : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] (hn : Module.finrank (ZMod p) K = n) (x : K) :
    algebraMap (ZMod p) K (Algebra.trace (ZMod p) K x) =
      ∑ i ∈ Finset.range n, x ^ (p ^ i) := by
  have : Fintype K := Fintype.ofFinite K
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  have : IsGalois (ZMod p) K := isGalois_zmod_finiteField p K
  rw [trace_eq_sum_automorphisms (K := ZMod p) (L := K) x]
  let φ := frobAlgEquiv p K
  let g : Fin n → (K ≃ₐ[ZMod p] K) := fun i => φ ^ (i : ℕ)
  have hnotlt : ∀ i j : Fin n, i.1 < j.1 → g i ≠ g j := by
    intro i j hlt hij
    let d := j.1 - i.1
    have hd_pos : 0 < d := by omega
    have hd_lt : d < n := by omega
    have hpow : φ ^ d = 1 := by
      have h1 : φ ^ i.1 * φ ^ d = φ ^ i.1 * 1 := by
        rw [← pow_add, mul_one]
        have hadd : i.1 + d = j.1 := by omega
        rw [hadd]
        exact hij.symm
      exact mul_left_cancel h1
    have hfix : ∀ y : K, y ^ (p ^ d) = y := fun y => by
      have := congr_arg (fun σ : K ≃ₐ[ZMod p] K => σ y) hpow
      simpa [φ, frobAlgEquiv_pow_apply] using this
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpd2 : 2 ≤ p ^ d := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd_pos
    let Q : Polynomial K := Polynomial.X ^ (p ^ d) - Polynomial.X
    have hQne : Q ≠ 0 := by
      intro h0
      have hc := congr_arg (fun f : Polynomial K => f.coeff (p ^ d)) h0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_X,
        Polynomial.coeff_zero] at hc
      have hne1 : 1 ≠ p ^ d := by omega
      simp [hne1] at hc
    have hQdeg : Q.natDegree = p ^ d := by
      dsimp only [Q]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    have hsub : (Finset.univ : Finset K).val ≤ Q.roots := by
      rw [Multiset.le_iff_subset Finset.univ.nodup]
      intro y _
      rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      simp [Q, hfix y]
    have hcard_le : Fintype.card K ≤ p ^ d :=
      calc Fintype.card K = (Finset.univ : Finset K).val.card := by simp
        _ ≤ Q.roots.card := Multiset.card_le_card hsub
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ = p ^ d := hQdeg
    have hcard_eq : Fintype.card K = p ^ n := by
      rw [card_eq_prime_pow_finrank (p := p), hn]
    have hlt_pow : p ^ d < p ^ n := Nat.pow_lt_pow_right (by omega) hd_lt
    omega
  have hg_inj : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hij (hnotlt i j hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hnotlt j i hgt)
  have hcard_aut : Fintype.card (K ≃ₐ[ZMod p] K) = n := by
    have h := IsGalois.card_aut_eq_finrank (ZMod p) K
    rw [Nat.card_eq_fintype_card, hn] at h
    exact h
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard_aut]⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective g hg_bij)]
  simp only [Equiv.ofBijective_apply, g, φ, frobAlgEquiv_pow_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => x ^ (p ^ i)) n]

private theorem exists_trace_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] : ∃ y : K, Algebra.trace (ZMod p) K y ≠ 0 := by
  have : Fintype K := Fintype.ofFinite K
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  let n := Module.finrank (ZMod p) K
  have hn_pos : 0 < n := Module.finrank_pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let P : Polynomial K := ∑ i ∈ Finset.range n, Polynomial.X ^ (p ^ i)
  have hP_eval : ∀ y : K, P.eval y = algebraMap (ZMod p) K (Algebra.trace (ZMod p) K y) := by
    intro y
    rw [trace_eq_sum_frobenius rfl y]
    change Polynomial.evalRingHom y P = _
    dsimp only [P]
    rw [map_sum]
    simp [n]
  have hP_split : P = (∑ i ∈ Finset.range (n - 1), Polynomial.X ^ (p ^ i)) +
      Polynomial.X ^ (p ^ (n - 1)) := by
    dsimp only [P]
    have hne : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hne, Finset.sum_range_succ]
  have hcoeff : P.coeff (p ^ (n - 1)) = 1 := by
    rw [hP_split, Polynomial.coeff_add, Polynomial.coeff_X_pow_self]
    have hsum_coeff : (∑ i ∈ Finset.range (n - 1),
        (Polynomial.X ^ (p ^ i) : Polynomial K)).coeff (p ^ (n - 1)) = 0 := by
      change Polynomial.lcoeff K (p ^ (n - 1))
        (∑ i ∈ Finset.range (n - 1), (Polynomial.X ^ (p ^ i) : Polynomial K)) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      change (Polynomial.X ^ (p ^ i) : Polynomial K).coeff (p ^ (n - 1)) = 0
      rw [Polynomial.coeff_X_pow]
      have hlt : p ^ i < p ^ (n - 1) :=
        Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hi)
      have hne : p ^ (n - 1) ≠ p ^ i := by omega
      simp [hne]
    rw [hsum_coeff, zero_add]
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hPdeg : P.natDegree ≤ p ^ (n - 1) := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset K).val ≤ P.roots := by
    rw [Multiset.le_iff_subset Finset.univ.nodup]
    intro y _
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, hP_eval y, hall y, map_zero]
  have hcard_le : Fintype.card K ≤ p ^ (n - 1) :=
    calc Fintype.card K = (Finset.univ : Finset K).val.card := by simp
      _ ≤ P.roots.card := Multiset.card_le_card hsub
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p ^ (n - 1) := hPdeg
  have hcard_eq : Fintype.card K = p ^ n := card_eq_prime_pow_finrank (p := p)
  have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- **Proposition 5**: For every `𝔽_p`-linear map `π : K →ₗ[𝔽_p] 𝔽_p` on a finite field `K`
over `𝔽_p`, there exists `μ ∈ K` such that `π(x) = Tr(μ · x)` for all `x ∈ K`, and `π = 0`
if and only if `μ = 0`. -/
theorem proposition_5 {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] (π : K →ₗ[ZMod p] ZMod p) :
    ∃ μ : K, (∀ x : K, π x = Algebra.trace (ZMod p) K (μ * x)) ∧ (π = 0 ↔ μ = 0) := by
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  let Φ : K →ₗ[ZMod p] (K →ₗ[ZMod p] ZMod p) :=
    { toFun := fun μ => (Algebra.trace (ZMod p) K).comp (Algebra.lmul (ZMod p) K μ)
      map_add' := fun μ₁ μ₂ => by ext x; simp [map_add]
      map_smul' := fun c μ => by ext x; simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro μ hμ
    by_contra hμ0
    obtain ⟨y, hy⟩ := exists_trace_ne_zero (p := p) (K := K)
    have hval : Algebra.trace (ZMod p) K (μ * (μ⁻¹ * y)) = 0 :=
      congr_arg (fun f : K →ₗ[ZMod p] ZMod p => f (μ⁻¹ * y)) hμ
    rw [← mul_assoc, mul_inv_cancel₀ hμ0, one_mul] at hval
    exact hy hval
  have hΦ_surj : Function.Surjective Φ := by
    have hfr : Module.finrank (ZMod p) (K →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) K :=
      Subspace.dual_finrank_eq
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr.symm).mp hΦ_inj
  obtain ⟨μ, hμ⟩ := hΦ_surj π
  refine ⟨μ, fun x => congr_arg (fun f : K →ₗ[ZMod p] ZMod p => f x) hμ.symm, ?_⟩
  constructor
  · intro hπ0; exact hΦ_inj (by rw [hμ, hπ0, map_zero])
  · intro hμ0; rw [← hμ, hμ0, map_zero]

/-- **Proposition 6**: Given a finite field `K` over `𝔽₂` and an `𝔽₂`-linear isomorphism
`φ : 𝔽₂ⁿ ≃ₗ[𝔽₂] K`, the set of all linear Boolean functions coincides with the set of functions
`x ↦ Tr(μ · φ(x))` for `μ ∈ K`. -/
theorem proposition_6 {n : ℕ} {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K) :
    (∀ ℓ : LinearForm n, ∃ μ : K, ∀ x, ℓ x = Algebra.trace (ZMod 2) K (μ * φ x)) ∧
    (∀ μ : K, ∃ ℓ : LinearForm n, ∀ x, ℓ x = Algebra.trace (ZMod 2) K (μ * φ x)) := by
  constructor
  · intro ℓ
    obtain ⟨μ, hμ, _⟩ := proposition_5 (p := 2) (ℓ.comp φ.symm.toLinearMap)
    exact ⟨μ, fun x => by simpa using hμ (φ x)⟩
  · intro μ
    exact ⟨(Algebra.trace (ZMod 2) K).comp ((Algebra.lmul (ZMod 2) K μ).comp φ.toLinearMap),
      fun x => by simp⟩

/-! ### Section 2: Fourier Analysis on `𝔽₂ⁿ`, Parseval, and Lemma 13 -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a + b + b = b := by rw [h, zero_add]
    rw [add_assoc, zmod2_add_self, add_zero] at h1
    exact h1
  · rintro rfl; exact zmod2_add_self a

private theorem abs_boolSign (a : ZMod 2) : |boolSign a| = 1 := by
  by_cases h : a = 0
  · rw [h, boolSign_zero, abs_one]
  · rw [zmod2_eq_one_of_ne_zero h, boolSign_one, abs_neg, abs_one]

private theorem fourierCoeff_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) :
    fourierCoeff f α =
      (∑ x : Fin n → ZMod 2, boolSign (f x + ∑ i : Fin n, α i * x i)) / (2 : ℝ) ^ n := rfl

private theorem biasOn_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) [d : DecidablePred (· ∈ S)] :
    biasOn f S =
      |(∑ x ∈ Finset.univ.filter (· ∈ S), boolSign (f x)) /
        ((Finset.univ.filter (· ∈ S)).card : ℝ)| := by
  have hfilt : @Finset.filter _ (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ =
      @Finset.filter _ (· ∈ S) d Finset.univ := by
    ext x; simp
  change |(∑ x ∈ @Finset.filter _ (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ,
      boolSign (f x)) /
    ((@Finset.filter _ (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ).card : ℝ)| = _
  rw [hfilt]

private theorem affineDim_eq {n : ℕ} (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    affineDim S = Module.finrank (ZMod 2) S.direction := rfl

private theorem dirDeriv_eq {n : ℕ} (a : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : dirDeriv a f x = f (x + a) + f x := rfl

private theorem vec_add_eq_zero_iff {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h; ext i; exact (zmod2_add_eq_zero_iff (x i) (y i)).mp (congr_fun h i)
  · rintro rfl; ext i; exact zmod2_add_self (x i)

private theorem sum_boolSign_dot_eq {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, α i * v i)) =
      if v = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with hv
  · simp [hv, ZMod.card]
  · have hex : ∃ j : Fin n, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨j, hj⟩ := hex
    have hvj : v j = 1 := zmod2_eq_one_of_ne_zero hj
    let ej : Fin n → ZMod 2 := Pi.single j (1 : ZMod 2)
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight ej
    have hneg : ∀ α : Fin n → ZMod 2,
        boolSign (∑ i : Fin n, e α i * v i) = -boolSign (∑ i : Fin n, α i * v i) := by
      intro α
      have hsum : (∑ i : Fin n, (α + ej) i * v i) = (∑ i : Fin n, α i * v i) + 1 := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp [ej, hvj]
        · intro i _ hij; simp [ej, Pi.single_eq_of_ne hij]
        · intro hjmem; exact absurd (Finset.mem_univ j) hjmem
      change boolSign (∑ i : Fin n, (α + ej) i * v i) = _
      rw [hsum, boolSign_add, boolSign_one, mul_neg_one]
    have hS : (∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, α i * v i)) =
        -(∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, α i * v i)) := by
      calc (∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, α i * v i))
          = ∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, e α i * v i) :=
              (Equiv.sum_comp e _).symm
        _ = ∑ α : Fin n → ZMod 2, -boolSign (∑ i : Fin n, α i * v i) := by
              congr 1; ext α; exact hneg α
        _ = -(∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, α i * v i)) := by
              rw [Finset.sum_neg_distrib]
    linarith

/-- Fourier inversion for the `±1` representation of a Boolean function on `𝔽₂ⁿ`. -/
theorem fourier_inversion {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    boolSign (f x) =
      ∑ α : Fin n → ZMod 2, fourierCoeff f α * boolSign (∑ i : Fin n, α i * x i) := by
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  simp only [fourierCoeff_eq, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h2n]
  have hrew : (∑ α : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2, boolSign (f y + ∑ i : Fin n, α i * y i)) *
        boolSign (∑ i : Fin n, α i * x i)) =
      ∑ y : Fin n → ZMod 2, boolSign (f y) *
        ∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, α i * (y + x) i) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext y; rw [Finset.mul_sum]; congr 1; ext α
    rw [boolSign_add, mul_assoc, ← boolSign_add]
    congr 2
    rw [← Finset.sum_add_distrib]
    congr 1; ext i; simp [mul_add]
  rw [hrew]
  simp only [sum_boolSign_dot_eq, vec_add_eq_zero_iff]
  simp

/-- Parseval's identity for Boolean functions on `𝔽₂ⁿ`: `∑_α (f̂_±(α))² = 1`. -/
theorem fourierCoeff_parseval {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∑ α : Fin n → ZMod 2, (fourierCoeff f α) ^ 2 = 1 := by
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hsq : ∀ α : Fin n → ZMod 2,
      (fourierCoeff f α) ^ 2 =
        ((∑ x : Fin n → ZMod 2, boolSign (f x + ∑ i : Fin n, α i * x i)) *
         (∑ y : Fin n → ZMod 2, boolSign (f y + ∑ i : Fin n, α i * y i))) /
        ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := fun α => by
    simp only [fourierCoeff_eq, sq, div_mul_div_comm]
  simp_rw [hsq, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (mul_ne_zero h2n h2n)]
  have hrew : (∑ α : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, boolSign (f x + ∑ i : Fin n, α i * x i)) *
      (∑ y : Fin n → ZMod 2, boolSign (f y + ∑ i : Fin n, α i * y i))) =
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        boolSign (f x) * boolSign (f y) *
        ∑ α : Fin n → ZMod 2, boolSign (∑ i : Fin n, α i * (x + y) i) := by
    calc (∑ α : Fin n → ZMod 2,
          (∑ x : Fin n → ZMod 2, boolSign (f x + ∑ i : Fin n, α i * x i)) *
          (∑ y : Fin n → ZMod 2, boolSign (f y + ∑ i : Fin n, α i * y i)))
        = ∑ α : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            boolSign (f x + ∑ i : Fin n, α i * x i) *
            boolSign (f y + ∑ i : Fin n, α i * y i) := by
          congr 1; ext α; rw [Finset.sum_mul_sum]
      _ = ∑ x : Fin n → ZMod 2, ∑ α : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            boolSign (f x + ∑ i : Fin n, α i * x i) *
            boolSign (f y + ∑ i : Fin n, α i * y i) := Finset.sum_comm
      _ = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, ∑ α : Fin n → ZMod 2,
            boolSign (f x + ∑ i : Fin n, α i * x i) *
            boolSign (f y + ∑ i : Fin n, α i * y i) := by
          congr 1; ext x; exact Finset.sum_comm
      _ = _ := by
          congr 1; ext x; congr 1; ext y
          rw [Finset.mul_sum]; congr 1; ext α
          rw [boolSign_add, boolSign_add]
          have hmul : boolSign (f x) * boolSign (∑ i : Fin n, α i * x i) *
              (boolSign (f y) * boolSign (∑ i : Fin n, α i * y i)) =
              boolSign (f x) * boolSign (f y) *
              (boolSign (∑ i : Fin n, α i * x i) * boolSign (∑ i : Fin n, α i * y i)) := by ring
          rw [hmul]
          congr 1
          rw [← boolSign_add, ← Finset.sum_add_distrib]
          congr 2; ext i; simp [mul_add]
  rw [hrew]
  simp only [sum_boolSign_dot_eq, vec_add_eq_zero_iff]
  simp [boolSign_sq, ZMod.card]

/-- Every Fourier coefficient of a bent function on `2m` variables has magnitude `2^{-m}`. -/
theorem isBent_abs_fourierCoeff {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBent f) (α : Fin (2 * m) → ZMod 2) :
    |fourierCoeff f α| = ((2 : ℝ) ^ m)⁻¹ := by
  have hP := fourierCoeff_parseval f
  have hconst : ∀ β : Fin (2 * m) → ZMod 2, (fourierCoeff f β) ^ 2 = |fourierCoeff f α| ^ 2 :=
    fun β => by rw [← sq_abs, hf β α]
  simp_rw [hconst] at hP
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at hP
  have hpow : ((2 : ℝ) ^ (2 * m)) * |fourierCoeff f α| ^ 2 =
      ((2 : ℝ) ^ m * |fourierCoeff f α|) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm m 2]
  rw [hpow] at hP
  have hnn : 0 ≤ (2 : ℝ) ^ m * |fourierCoeff f α| := by positivity
  have h1 : (2 : ℝ) ^ m * |fourierCoeff f α| = 1 := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ m * |fourierCoeff f α| - 1)]
  exact eq_inv_of_mul_eq_one_right h1

private theorem sum_boolSign_submodule {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (α : Fin n → ZMod 2)
    [Decidable (∀ v ∈ V, ∑ i : Fin n, α i * v i = 0)] :
    (∑ v : V, boolSign (∑ i : Fin n, α i * v.1 i)) =
      if ∀ v ∈ V, ∑ i : Fin n, α i * v i = 0 then (Fintype.card V : ℝ) else 0 := by
  split_ifs with horth
  · have hterm : ∀ v : V, boolSign (∑ i : Fin n, α i * v.1 i) = 1 := fun v => by
      rw [horth v.1 v.2, boolSign_zero]
    simp [hterm]
  · push Not at horth
    obtain ⟨v0, hv0, hne⟩ := horth
    have hv0_one : ∑ i : Fin n, α i * v0 i = 1 := zmod2_eq_one_of_ne_zero hne
    let e : V ≃ V := Equiv.addRight ⟨v0, hv0⟩
    have hneg : ∀ v : V,
        boolSign (∑ i : Fin n, α i * (e v).1 i) = -boolSign (∑ i : Fin n, α i * v.1 i) := by
      intro v
      have hsum : (∑ i : Fin n, α i * (v.1 + v0) i) = (∑ i : Fin n, α i * v.1 i) + 1 := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv0_one]
      change boolSign (∑ i : Fin n, α i * (v.1 + v0) i) = _
      rw [hsum, boolSign_add, boolSign_one, mul_neg_one]
    have hS : (∑ v : V, boolSign (∑ i : Fin n, α i * v.1 i)) =
        -(∑ v : V, boolSign (∑ i : Fin n, α i * v.1 i)) := by
      calc (∑ v : V, boolSign (∑ i : Fin n, α i * v.1 i))
          = ∑ v : V, boolSign (∑ i : Fin n, α i * (e v).1 i) := (Equiv.sum_comp e _).symm
        _ = ∑ v : V, -boolSign (∑ i : Fin n, α i * v.1 i) := by congr 1; ext v; exact hneg v
        _ = -(∑ v : V, boolSign (∑ i : Fin n, α i * v.1 i)) := by rw [Finset.sum_neg_distrib]
    linarith

private theorem affineSubspace_mem_iff_add {n : ℕ}
    {S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {b : Fin n → ZMod 2} (hb : b ∈ S)
    (x : Fin n → ZMod 2) : x ∈ S ↔ x + b ∈ S.direction := by
  have hneg : -b = b := by
    ext i
    exact (zmod2_add_eq_zero_iff (-b i) (b i)).mp (neg_add_cancel (b i))
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hb]
  simp only [vsub_eq_sub, sub_eq_add_neg, hneg]

private def directionEquivAffineFilter {n : ℕ}
    {S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {b : Fin n → ZMod 2} (hb : b ∈ S)
    [DecidablePred (· ∈ S)] :
    S.direction ≃ { x : Fin n → ZMod 2 // x ∈ Finset.univ.filter (· ∈ S) } where
  toFun v := ⟨v.1 + b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [affineSubspace_mem_iff_add hb, add_assoc, (vec_add_eq_zero_iff b b).mpr rfl, add_zero]
    exact v.2⟩⟩
  invFun x := ⟨x.1 + b, (affineSubspace_mem_iff_add hb x.1).mp (Finset.mem_filter.mp x.2).2⟩
  left_inv v := by
    ext i
    have : (v.1 + b) + b = v.1 := by
      rw [add_assoc, (vec_add_eq_zero_iff b b).mpr rfl, add_zero]
    exact congr_fun this i
  right_inv x := by
    ext i
    have : (x.1 + b) + b = x.1 := by
      rw [add_assoc, (vec_add_eq_zero_iff b b).mpr rfl, add_zero]
    exact congr_fun this i

/-- Affine subspace Fourier average identity: for any nonempty affine subspace `S ⊆ 𝔽₂ⁿ` with
base point `b ∈ S`, the average of `(-1)^{f(x)}` over `S` equals the sum of
`(-1)^{α · b} f̂_±(α)` over all `α` orthogonal to `S.direction`. -/
theorem affineSubspace_avg_eq_sum_fourierCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) {b : Fin n → ZMod 2} (hb : b ∈ S)
    [DecidablePred (· ∈ S)]
    [DecidablePred (fun α : Fin n → ZMod 2 => ∀ v ∈ S.direction, ∑ i : Fin n, α i * v i = 0)] :
    (∑ x ∈ Finset.univ.filter (· ∈ S), boolSign (f x)) /
      ((Finset.univ.filter (· ∈ S)).card : ℝ) =
      ∑ α ∈ Finset.univ.filter (fun α : Fin n → ZMod 2 =>
          ∀ v ∈ S.direction, ∑ i : Fin n, α i * v i = 0),
        boolSign (∑ i : Fin n, α i * b i) * fourierCoeff f α := by
  have : Fintype S.direction := Fintype.ofFinite S.direction
  let e := directionEquivAffineFilter hb
  have hcard_eq : (Finset.univ.filter (· ∈ S)).card = Fintype.card S.direction := by
    have h := Fintype.card_congr e
    rw [Fintype.card_coe] at h
    exact h.symm
  have hcard_pos : (0 : ℝ) < (Fintype.card S.direction : ℝ) := by
    have hne : Nonempty S.direction := ⟨⟨0, S.direction.zero_mem⟩⟩
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hsum_eq : (∑ x ∈ Finset.univ.filter (· ∈ S), boolSign (f x)) =
      ∑ v : S.direction, boolSign (f (v.1 + b)) := by
    rw [← Finset.sum_attach (Finset.univ.filter (· ∈ S))]
    exact (Equiv.sum_comp e (fun x => boolSign (f x.1))).symm
  rw [hsum_eq, hcard_eq]
  have hexpand : (∑ v : S.direction, boolSign (f (v.1 + b))) =
      ∑ α : Fin n → ZMod 2,
        boolSign (∑ i : Fin n, α i * b i) * fourierCoeff f α *
        (∑ v : S.direction, boolSign (∑ i : Fin n, α i * v.1 i)) := by
    calc (∑ v : S.direction, boolSign (f (v.1 + b)))
        = ∑ v : S.direction, ∑ α : Fin n → ZMod 2,
            fourierCoeff f α * boolSign (∑ i : Fin n, α i * (v.1 + b) i) := by
          congr 1; ext v; exact fourier_inversion f (v.1 + b)
      _ = ∑ α : Fin n → ZMod 2, ∑ v : S.direction,
            fourierCoeff f α * boolSign (∑ i : Fin n, α i * (v.1 + b) i) := Finset.sum_comm
      _ = _ := by
          congr 1; ext α; rw [Finset.mul_sum]; congr 1; ext v
          have hdot : (∑ i : Fin n, α i * (v.1 + b) i) =
              (∑ i : Fin n, α i * v.1 i) + (∑ i : Fin n, α i * b i) := by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          rw [hdot, boolSign_add]
          ring
  rw [hexpand]
  simp_rw [sum_boolSign_submodule]
  rw [div_eq_iff (ne_of_gt hcard_pos), Finset.sum_mul, Finset.sum_filter]
  congr 1; ext α
  split_ifs <;> ring

private theorem card_orth_submodule {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (fun α : Fin n → ZMod 2 => ∀ v ∈ V, ∑ i : Fin n, α i * v i = 0)] :
    (Finset.univ.filter (fun α : Fin n → ZMod 2 => ∀ v ∈ V, ∑ i : Fin n, α i * v i = 0)).card =
      2 ^ (n - Module.finrank (ZMod 2) V) := by
  classical
  let R : (Fin n → ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun α =>
        { toFun := fun v => ∑ i : Fin n, α i * v.1 i
          map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun α β => by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by ext v; simp [Finset.mul_sum, mul_assoc] }
  have hR_surj : Function.Surjective R := by
    intro g
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    let G : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := g.comp (V.projectionOnto W hW)
    refine ⟨fun i => G (Pi.single i 1), ?_⟩
    ext v
    have hv : v.1 = ∑ i : Fin n, v.1 i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc R (fun i => G (Pi.single i 1)) v
        = ∑ i : Fin n, G (Pi.single i 1) * v.1 i := rfl
      _ = ∑ i : Fin n, v.1 i • G (Pi.single i 1) := by congr 1; ext i; simp [mul_comm]
      _ = G (∑ i : Fin n, v.1 i • Pi.single i (1 : ZMod 2)) := by rw [map_sum]; simp [map_smul]
      _ = G v.1 := by rw [← hv]
      _ = g v := congr_arg g (Submodule.projectionOnto_apply_left hW v)
  have hker_eq : (Finset.univ.filter (fun α : Fin n → ZMod 2 =>
        ∀ v ∈ V, ∑ i : Fin n, α i * v i = 0)).card = Fintype.card (LinearMap.ker R) := by
    let e : LinearMap.ker R ≃
        { α : Fin n → ZMod 2 // α ∈ Finset.univ.filter
            (fun α : Fin n → ZMod 2 => ∀ v ∈ V, ∑ i : Fin n, α i * v i = 0) } :=
      { toFun := fun α => ⟨α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
          have h := congr_arg (fun f : V →ₗ[ZMod 2] ZMod 2 => f ⟨v, hv⟩)
            (LinearMap.mem_ker.mp α.2)
          exact h⟩⟩
        invFun := fun α => ⟨α.1, by
          rw [LinearMap.mem_ker]
          ext v
          exact (Finset.mem_filter.mp α.2).2 v.1 v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := Fintype.card_congr e
    rw [Fintype.card_coe] at h
    exact h.symm
  rw [hker_eq]
  have hfr_ker : Module.finrank (ZMod 2) (LinearMap.ker R) = n - Module.finrank (ZMod 2) V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    have hrange : LinearMap.range R = ⊤ := LinearMap.range_eq_top.mpr hR_surj
    rw [hrange, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at h1
    omega
  have hcard_ker := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker R)
  rw [ZMod.card, hfr_ker] at hcard_ker
  exact hcard_ker

/-- Any affine extractor with bias strictly less than `1` is an affine disperser for the same
dimension. -/
theorem IsAffineExtractor.isAffineDisperser {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hε : ε < 1) (hf : IsAffineExtractor d ε f) :
    IsAffineDisperser d f := by
  intro S hS hdim
  classical
  by_contra hconst
  push Not at hconst
  obtain ⟨b, hb⟩ := hS
  have hbias := hf S ⟨b, hb⟩ hdim
  have hSfin_nonempty : (Finset.univ.filter (· ∈ S)).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  have hcard_pos : (0 : ℝ) < ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hSfin_nonempty
  have hsum : (∑ x ∈ Finset.univ.filter (· ∈ S), boolSign (f x)) =
      ((Finset.univ.filter (· ∈ S)).card : ℝ) * boolSign (f b) := by
    have heq : ∀ x ∈ Finset.univ.filter (· ∈ S), boolSign (f x) = boolSign (f b) := fun x hx => by
      rw [hconst x (Finset.mem_filter.mp hx).2 b hb]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hbias1 : biasOn f S = 1 := by
    rw [biasOn_eq, hsum, mul_div_cancel_left₀ _ (ne_of_gt hcard_pos), abs_boolSign]
  linarith

/-- **Lemma 13 (Folklore, extractor part)**: Every bent function on `2m` variables is an affine
extractor for dimension `m + c` with bias at most `2^{-c}`. -/
theorem lemma_13_extractor {m c : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    IsAffineExtractor (m + c) ((2 : ℝ) ^ (-(c : ℤ))) f := by
  intro S hS hdim
  classical
  obtain ⟨b, hb⟩ := hS
  have havg := affineSubspace_avg_eq_sum_fourierCoeff f S hb
  have hbias_eq : biasOn f S =
      |∑ α ∈ Finset.univ.filter (fun α : Fin (2 * m) → ZMod 2 =>
          ∀ v ∈ S.direction, ∑ i : Fin (2 * m), α i * v i = 0),
        boolSign (∑ i : Fin (2 * m), α i * b i) * fourierCoeff f α| := by
    rw [biasOn_eq, havg]
  rw [hbias_eq]
  have hdim_le : affineDim S ≤ 2 * m := by
    rw [affineDim_eq]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le S.direction
  have hcm : c ≤ m := by omega
  have hsub_le : 2 * m - affineDim S ≤ m - c := by omega
  have htri := Finset.abs_sum_le_sum_abs
    (fun α : Fin (2 * m) → ZMod 2 => boolSign (∑ i : Fin (2 * m), α i * b i) * fourierCoeff f α)
    (Finset.univ.filter (fun α : Fin (2 * m) → ZMod 2 =>
      ∀ v ∈ S.direction, ∑ i : Fin (2 * m), α i * v i = 0))
  have hterm : ∀ α : Fin (2 * m) → ZMod 2,
      |boolSign (∑ i : Fin (2 * m), α i * b i) * fourierCoeff f α| = ((2 : ℝ) ^ m)⁻¹ := fun α => by
    rw [abs_mul, abs_boolSign, one_mul, isBent_abs_fourierCoeff hf α]
  calc |∑ α ∈ Finset.univ.filter (fun α : Fin (2 * m) → ZMod 2 =>
          ∀ v ∈ S.direction, ∑ i : Fin (2 * m), α i * v i = 0),
        boolSign (∑ i : Fin (2 * m), α i * b i) * fourierCoeff f α|
      ≤ ∑ _α ∈ Finset.univ.filter (fun α : Fin (2 * m) → ZMod 2 =>
          ∀ v ∈ S.direction, ∑ i : Fin (2 * m), α i * v i = 0),
        ((2 : ℝ) ^ m)⁻¹ := by simpa only [hterm] using htri
    _ = ((2 : ℝ) ^ (2 * m - affineDim S)) * ((2 : ℝ) ^ m)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, card_orth_submodule S.direction, affineDim_eq]
          simp
    _ ≤ ((2 : ℝ) ^ (m - c)) * ((2 : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsub_le) (by positivity)
    _ = (2 : ℝ) ^ (-(c : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          have hm : (m - c) + c = m := by omega
          have h2c : ((2 : ℝ) ^ c) ≠ 0 := by positivity
          have h2mc : ((2 : ℝ) ^ (m - c)) ≠ 0 := by positivity
          calc ((2 : ℝ) ^ (m - c)) * ((2 : ℝ) ^ m)⁻¹
              = ((2 : ℝ) ^ (m - c)) * ((2 : ℝ) ^ ((m - c) + c))⁻¹ := by rw [hm]
            _ = ((2 : ℝ) ^ (m - c)) * (((2 : ℝ) ^ (m - c))⁻¹ * ((2 : ℝ) ^ c)⁻¹) := by
                  rw [pow_add, mul_inv]
            _ = ((2 : ℝ) ^ c)⁻¹ := by field_simp

/-- **Lemma 13 (Folklore, disperser part)**: Every bent function on `2m` variables is an affine
disperser for dimension `m + 1`. -/
theorem lemma_13_disperser {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    IsAffineDisperser (m + 1) f :=
  (lemma_13_extractor (c := 1) hf).isAffineDisperser (by norm_num)

/-! ### Section 3: Trace-Bilinear Bent Functions and Lemma 14 -/

/-- First `k`-bit block of a `2k`-bit vector. -/
@[expose, nolint defsWithUnderscore] def block2Fst {k : ℕ} (v : Fin (2 * k) → ZMod 2) :
    Fin k → ZMod 2 :=
  fun i => v ⟨i.1, by omega⟩

/-- Second `k`-bit block of a `2k`-bit vector. -/
@[expose, nolint defsWithUnderscore] def block2Snd {k : ℕ} (v : Fin (2 * k) → ZMod 2) :
    Fin k → ZMod 2 :=
  fun i => v ⟨k + i.1, by omega⟩

/-- Canonical `𝔽₂`-linear isomorphism splitting `𝔽₂^{2k}` into `𝔽₂^k × 𝔽₂^k`. -/
@[expose, nolint defsWithUnderscore] def split2Equiv (k : ℕ) :
    (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) × (Fin k → ZMod 2) where
  toFun v := (block2Fst v, block2Snd v)
  invFun p i :=
    if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
  map_add' _ _ := by ext i <;> rfl
  map_smul' _ _ := by ext i <;> rfl
  left_inv v := by
    ext i
    by_cases h : i.1 < k
    · simp [block2Fst, h]
    · simp only [block2Snd, h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [block2Fst, i.2]
    · simp [block2Snd]

private theorem sum_fin_two_mul {k : ℕ} (g : Fin (2 * k) → ZMod 2) :
    ∑ i : Fin (2 * k), g i =
      (∑ i : Fin k, g ⟨i.1, by omega⟩) + (∑ i : Fin k, g ⟨k + i.1, by omega⟩) := by
  have hcast : ∀ (n m : ℕ) (h : n = m) (F : Fin n → ZMod 2),
      ∑ i : Fin n, F i = ∑ i : Fin m, F (i.cast h.symm) := by
    rintro n _ rfl F; rfl
  have h2k : 2 * k = k + k := by omega
  rw [hcast (2 * k) (k + k) h2k g, Fin.sum_univ_add]
  rfl

/-- The trace-bilinear Boolean function `g(x, y) = Tr(a₀ φ(x) φ(y) + a₁ φ(x) + a₂ φ(y) + a₃)`
from Lemma 14. -/
@[expose, nolint defsWithUnderscore] noncomputable def traceBilinear {k : ℕ} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K)
    (a0 a1 a2 a3 : K) (v : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  Algebra.trace (ZMod 2) K
    (a0 * φ (block2Fst v) * φ (block2Snd v) + a1 * φ (block2Fst v) + a2 * φ (block2Snd v) + a3)

private theorem char2_add_self {K : Type*} [Field K] [Algebra (ZMod 2) K] (x : K) : x + x = 0 := by
  have : CharP K 2 := charP_of_algebra_zmod
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc x + x = (2 : K) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- **Lemma 14 (bentness)**: For `a₀ ≠ 0`, `traceBilinear φ a₀ a₁ a₂ a₃` is a bent function on
`2k` variables. -/
theorem lemma_14_bent {k : ℕ} {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K) {a0 : K} (ha0 : a0 ≠ 0) (a1 a2 a3 : K) :
    IsBent (traceBilinear φ a0 a1 a2 a3) := by
  have : Fintype K := Fintype.ofFinite K
  have hval : ∀ α : Fin (2 * k) → ZMod 2,
      |fourierCoeff (traceBilinear φ a0 a1 a2 a3) α| =
        |(∑ p : K × K, boolSign (Algebra.trace (ZMod 2) K (a0 * p.1 * p.2))) /
          (2 : ℝ) ^ (2 * k)| := by
    intro α
    let ℓ1 : LinearForm k :=
      { toFun := fun x => ∑ i : Fin k, block2Fst α i * x i
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
    let ℓ2 : LinearForm k :=
      { toFun := fun y => ∑ i : Fin k, block2Snd α i * y i
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
    obtain ⟨μ1, hμ1⟩ := (proposition_6 φ).1 ℓ1
    obtain ⟨μ2, hμ2⟩ := (proposition_6 φ).1 ℓ2
    let b1 : K := a0⁻¹ * (a1 + μ1)
    let b2 : K := a0⁻¹ * (a2 + μ2)
    let b3 : K := a3 + a0⁻¹ * (a1 + μ1) * (a2 + μ2)
    let eK : (Fin (2 * k) → ZMod 2) ≃ K × K :=
      (split2Equiv k).toEquiv.trans (Equiv.prodCongr φ.toEquiv φ.toEquiv)
    let eShift : (K × K) ≃ (K × K) := Equiv.addRight (b2, b1)
    have harg : ∀ v : Fin (2 * k) → ZMod 2,
        traceBilinear φ a0 a1 a2 a3 v + ∑ i : Fin (2 * k), α i * v i =
          Algebra.trace (ZMod 2) K (a0 * (eK v).1 * (eK v).2 +
            (a1 + μ1) * (eK v).1 + (a2 + μ2) * (eK v).2 + a3) := by
      intro v
      have hdot : (∑ i : Fin (2 * k), α i * v i) = ℓ1 (block2Fst v) + ℓ2 (block2Snd v) := by
        simpa [ℓ1, ℓ2, block2Fst, block2Snd] using sum_fin_two_mul (fun i => α i * v i)
      rw [hdot, hμ1, hμ2, traceBilinear]
      simp only [eK, Equiv.trans_apply, LinearEquiv.coe_toEquiv, split2Equiv, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Equiv.prodCongr_apply, Prod.map_apply]
      rw [← map_add, ← map_add]
      congr 1; ring
    have halg : ∀ X Y : K,
        a0 * X * Y + (a1 + μ1) * X + (a2 + μ2) * Y + a3 =
          a0 * (X + b2) * (Y + b1) + b3 := by
      intro X Y
      have h1 : a0 * b1 = a1 + μ1 := by dsimp only [b1]; field_simp [ha0]
      have h2 : a0 * b2 = a2 + μ2 := by dsimp only [b2]; field_simp [ha0]
      have h3 : a0 * b2 * b1 = a0⁻¹ * (a1 + μ1) * (a2 + μ2) := by
        dsimp only [b1, b2]; field_simp [ha0]
      have hcancel : a0 * (X + b2) * (Y + b1) + b3 =
          a0 * X * Y + (a0 * b1) * X + (a0 * b2) * Y + a3 +
          (a0 * b2 * b1 + a0⁻¹ * (a1 + μ1) * (a2 + μ2)) := by
        dsimp only [b3]; ring
      rw [hcancel, h3, h1, h2, char2_add_self, add_zero]
    have hsum : (∑ v : Fin (2 * k) → ZMod 2,
          boolSign (traceBilinear φ a0 a1 a2 a3 v + ∑ i : Fin (2 * k), α i * v i)) =
        boolSign (Algebra.trace (ZMod 2) K b3) *
          ∑ p : K × K, boolSign (Algebra.trace (ZMod 2) K (a0 * p.1 * p.2)) := by
      calc (∑ v : Fin (2 * k) → ZMod 2,
            boolSign (traceBilinear φ a0 a1 a2 a3 v + ∑ i : Fin (2 * k), α i * v i))
          = ∑ v : Fin (2 * k) → ZMod 2,
              boolSign (Algebra.trace (ZMod 2) K
                (a0 * ((eK v).1 + b2) * ((eK v).2 + b1) + b3)) := by
            congr 1; ext v; rw [harg v, halg]
        _ = ∑ p : K × K,
              boolSign (Algebra.trace (ZMod 2) K (a0 * (p.1 + b2) * (p.2 + b1) + b3)) :=
            Equiv.sum_comp eK (fun p : K × K =>
              boolSign (Algebra.trace (ZMod 2) K (a0 * (p.1 + b2) * (p.2 + b1) + b3)))
        _ = ∑ p : K × K,
              boolSign (Algebra.trace (ZMod 2) K (a0 * p.1 * p.2 + b3)) :=
            Equiv.sum_comp eShift (fun p : K × K =>
              boolSign (Algebra.trace (ZMod 2) K (a0 * p.1 * p.2 + b3)))
        _ = boolSign (Algebra.trace (ZMod 2) K b3) *
              ∑ p : K × K, boolSign (Algebra.trace (ZMod 2) K (a0 * p.1 * p.2)) := by
            rw [Finset.mul_sum]; congr 1; ext p; rw [map_add, boolSign_add, mul_comm]
    simp only [fourierCoeff_eq, hsum, mul_div_assoc, abs_mul, abs_boolSign, one_mul]
  intro α β
  rw [hval α, hval β]

/-- **Lemma 14 (extractor part)**: For `a₀ ≠ 0` and any `c : ℕ`, `traceBilinear φ a₀ a₁ a₂ a₃`
is an affine extractor for dimension `k + c` with bias at most `2^{-c}`. -/
theorem lemma_14_extractor {k c : ℕ} {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K) {a0 : K} (ha0 : a0 ≠ 0) (a1 a2 a3 : K) :
    IsAffineExtractor (k + c) ((2 : ℝ) ^ (-(c : ℤ))) (traceBilinear φ a0 a1 a2 a3) :=
  lemma_13_extractor (lemma_14_bent φ ha0 a1 a2 a3)

/-- **Lemma 14 (disperser part)**: For `a₀ ≠ 0`, `traceBilinear φ a₀ a₁ a₂ a₃` is an affine
disperser for dimension `k + 1`. -/
theorem lemma_14_disperser {k : ℕ} {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K) {a0 : K} (ha0 : a0 ≠ 0) (a1 a2 a3 : K) :
    IsAffineDisperser (k + 1) (traceBilinear φ a0 a1 a2 a3) :=
  lemma_13_disperser (lemma_14_bent φ ha0 a1 a2 a3)

/-! ### Section 4: Trace-Trilinear Function and Theorem 15 -/

/-- First `k`-bit block of a `3k`-bit vector. -/
@[expose, nolint defsWithUnderscore] def block3Fst {k : ℕ} (v : Fin (3 * k) → ZMod 2) :
    Fin k → ZMod 2 :=
  fun i => v ⟨i.1, by omega⟩

/-- Second `k`-bit block of a `3k`-bit vector. -/
@[expose, nolint defsWithUnderscore] def block3Snd {k : ℕ} (v : Fin (3 * k) → ZMod 2) :
    Fin k → ZMod 2 :=
  fun i => v ⟨k + i.1, by omega⟩

/-- Third `k`-bit block of a `3k`-bit vector. -/
@[expose, nolint defsWithUnderscore] def block3Thd {k : ℕ} (v : Fin (3 * k) → ZMod 2) :
    Fin k → ZMod 2 :=
  fun i => v ⟨2 * k + i.1, by omega⟩

/-- The trace-trilinear Boolean function `f(x, y, z) = Tr(φ(x) · φ(y) · φ(z))` from Theorem 15. -/
@[expose, nolint defsWithUnderscore] noncomputable def traceTrilinear {k : ℕ} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K)
    (v : Fin (3 * k) → ZMod 2) : ZMod 2 :=
  Algebra.trace (ZMod 2) K (φ (block3Fst v) * φ (block3Snd v) * φ (block3Thd v))

private def split21Equiv (k : ℕ) :
    (Fin (3 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) × (Fin k → ZMod 2) where
  toFun v := (fun i => v ⟨i.1, by omega⟩, block3Thd v)
  invFun p i :=
    if h : i.1 < 2 * k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 2 * k, by omega⟩
  map_add' _ _ := by ext i <;> rfl
  map_smul' _ _ := by ext i <;> rfl
  left_inv v := by
    ext i
    by_cases h : i.1 < 2 * k
    · simp [h]
    · simp only [block3Thd, h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [block3Thd]

private def cycleBlocksEquiv (k : ℕ) :
    (Fin (3 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (3 * k) → ZMod 2) where
  toFun v i :=
    if h1 : i.1 < 2 * k then v ⟨k + i.1, by omega⟩
    else v ⟨i.1 - 2 * k, by omega⟩
  invFun v i :=
    if h1 : i.1 < k then v ⟨2 * k + i.1, by omega⟩
    else v ⟨i.1 - k, by omega⟩
  map_add' _ _ := by ext i; by_cases h1 : i.1 < 2 * k <;> simp [h1]
  map_smul' _ _ := by ext i; by_cases h1 : i.1 < 2 * k <;> simp [h1]
  left_inv v := by
    ext i
    by_cases h1 : i.1 < k
    · have h2 : ¬ 2 * k + i.1 < 2 * k := by omega
      simp only [h1, ↓reduceDIte, h2]
      congr 1; ext; dsimp; omega
    · have h2 : i.1 - k < 2 * k := by omega
      simp only [h1, ↓reduceDIte, h2]
      congr 1; ext; dsimp; omega
  right_inv v := by
    ext i
    by_cases h1 : i.1 < 2 * k
    · have h2 : ¬ k + i.1 < k := by omega
      simp only [h1, ↓reduceDIte, h2]
      congr 1; ext; dsimp; omega
    · have h2 : i.1 - 2 * k < k := by omega
      simp only [h1, ↓reduceDIte, h2]
      congr 1; ext; dsimp; omega

private theorem traceTrilinear_cycleBlocks {k : ℕ} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K) (v : Fin (3 * k) → ZMod 2) :
    traceTrilinear φ (cycleBlocksEquiv k v) = traceTrilinear φ v := by
  have hb0 : block3Fst (cycleBlocksEquiv k v) = block3Snd v := by
    ext i
    have hi : i.1 < 2 * k := by omega
    simp [block3Fst, block3Snd, cycleBlocksEquiv, hi]
  have hb1 : block3Snd (cycleBlocksEquiv k v) = block3Thd v := by
    ext i
    have hi : k + i.1 < 2 * k := by omega
    simp only [block3Snd, block3Thd, cycleBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hi, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  have hb2 : block3Thd (cycleBlocksEquiv k v) = block3Fst v := by
    ext i
    have hi : ¬ 2 * k + i.1 < 2 * k := by omega
    simp only [block3Thd, block3Fst, cycleBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hi, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  simp only [traceTrilinear, hb0, hb1, hb2]
  congr 1; ring

private theorem biasOn_comp_linearEquiv {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (σ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    biasOn f S = biasOn (fun x => f (σ x)) (S.map σ.symm.toAffineEquiv.toAffineMap) := by
  classical
  let S' := S.map σ.symm.toAffineEquiv.toAffineMap
  have hmem : ∀ x : Fin n → ZMod 2, x ∈ S' ↔ σ x ∈ S := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨σ x, hx, by simp⟩
  let e : { x : Fin n → ZMod 2 // x ∈ Finset.univ.filter (· ∈ S') } ≃
      { y : Fin n → ZMod 2 // y ∈ Finset.univ.filter (· ∈ S) } :=
    { toFun := fun x => ⟨σ x.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmem x.1).mp (Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun y => ⟨σ.symm y.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmem (σ.symm y.1)).mpr (by simpa using (Finset.mem_filter.mp y.2).2)⟩⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  have hcard : (Finset.univ.filter (· ∈ S')).card = (Finset.univ.filter (· ∈ S)).card := by
    have h := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_coe] at h
    exact h
  have hsum : (∑ y ∈ Finset.univ.filter (· ∈ S), boolSign (f y)) =
      ∑ x ∈ Finset.univ.filter (· ∈ S'), boolSign (f (σ x)) := by
    rw [← Finset.sum_attach (Finset.univ.filter (· ∈ S)),
      ← Finset.sum_attach (Finset.univ.filter (· ∈ S'))]
    exact (Equiv.sum_comp e (fun y => boolSign (f y.1))).symm
  rw [biasOn_eq, biasOn_eq, hsum, hcard]

private theorem affineDim_map_linearEquiv {n : ℕ}
    (σ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hS : (S : Set (Fin n → ZMod 2)).Nonempty) :
    affineDim (S.map σ.toAffineEquiv.toAffineMap) = affineDim S := by
  have hdir : (S.map σ.toAffineEquiv.toAffineMap).direction = S.direction.map σ.toLinearMap := by
    obtain ⟨b, hb⟩ := hS
    have hb' : σ b ∈ S.map σ.toAffineEquiv.toAffineMap := ⟨b, hb, rfl⟩
    ext w
    rw [Submodule.mem_map, ← AffineSubspace.vadd_mem_iff_mem_direction w hb']
    constructor
    · rintro ⟨y, hy, hyw⟩
      refine ⟨y -ᵥ b, AffineSubspace.vsub_mem_direction hy hb, ?_⟩
      change σ y = w + σ b at hyw
      change σ (y - b) = w
      rw [map_sub, hyw, add_sub_cancel_right]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v +ᵥ b, AffineSubspace.vadd_mem_of_mem_direction hv hb, ?_⟩
      change σ (v + b) = σ v + σ b
      rw [map_add]
  rw [affineDim_eq, affineDim_eq, hdir]
  exact LinearEquiv.finrank_map_eq σ S.direction

private theorem comap_direction_eq {m n : ℕ}
    (f : (Fin m → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2))
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) {u0 : Fin m → ZMod 2}
    (hu0 : u0 ∈ S.comap f) :
    (S.comap f).direction = S.direction.comap f.linear := by
  ext v
  rw [Submodule.mem_comap, ← AffineSubspace.vadd_mem_iff_mem_direction v hu0,
    ← AffineSubspace.vadd_mem_iff_mem_direction (f.linear v) hu0]
  change f (v +ᵥ u0) ∈ S ↔ f.linear v +ᵥ f u0 ∈ S
  rw [f.map_vadd]

private theorem dirDeriv_traceTrilinear_slice {k : ℕ} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K)
    (a : Fin (3 * k) → ZMod 2) (z0 : Fin k → ZMod 2) (u : Fin (2 * k) → ZMod 2) :
    dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm (u, z0)) =
      traceBilinear φ
        (φ (block3Thd a))
        (φ (block3Snd a) * (φ z0 + φ (block3Thd a)))
        (φ (block3Fst a) * (φ z0 + φ (block3Thd a)))
        (φ (block3Fst a) * φ (block3Snd a) * (φ z0 + φ (block3Thd a)))
        u := by
  set v := (split21Equiv k).symm (u, z0)
  have hb0 : block3Fst v = block2Fst u := by
    ext i; have hi : i.1 < 2 * k := by omega
    simp [v, block3Fst, block2Fst, split21Equiv, hi]
  have hb1 : block3Snd v = block2Snd u := by
    ext i; have hi : k + i.1 < 2 * k := by omega
    simp [v, block3Snd, block2Snd, split21Equiv, hi]
  have hb2 : block3Thd v = z0 := by
    ext i; have hi : ¬ 2 * k + i.1 < 2 * k := by omega
    simp [v, block3Thd, split21Equiv, hi]
  have ha0 : block3Fst (v + a) = block2Fst u + block3Fst a := by
    ext i; simp [block3Fst, ← hb0]
  have ha1 : block3Snd (v + a) = block2Snd u + block3Snd a := by
    ext i; simp [block3Snd, ← hb1]
  have ha2 : block3Thd (v + a) = z0 + block3Thd a := by
    ext i; simp [block3Thd, ← hb2]
  simp only [dirDeriv_eq, traceTrilinear, traceBilinear, hb0, hb1, hb2, ha0, ha1, ha2,
    LinearEquiv.map_add]
  rw [← map_add]
  congr 1
  set X := φ (block2Fst u)
  set Y := φ (block2Snd u)
  set Z := φ z0
  set A1 := φ (block3Fst a)
  set A2 := φ (block3Snd a)
  set A3 := φ (block3Thd a)
  have hexp : (X + A1) * (Y + A2) * (Z + A3) + X * Y * Z =
      (X * Y * Z + X * Y * Z) +
        (A3 * X * Y + A2 * (Z + A3) * X + A1 * (Z + A3) * Y + A1 * A2 * (Z + A3)) := by ring
  rw [hexp, char2_add_self, zero_add]

private theorem theorem_15_extractor_of_block2_ne_zero {k c : ℕ} {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K)
    {a : Fin (3 * k) → ZMod 2} (ha3 : block3Thd a ≠ 0) :
    IsAffineExtractor (2 * k + c) ((2 : ℝ) ^ (-(c : ℤ))) (dirDeriv a (traceTrilinear φ)) := by
  intro S hS hdim
  classical
  have hA3 : φ (block3Thd a) ≠ 0 := fun h0 => ha3 (φ.injective (by simpa using h0))
  let Sfin : Finset (Fin (3 * k) → ZMod 2) := Finset.univ.filter (· ∈ S)
  let Zimg : Finset (Fin k → ZMod 2) := Sfin.image block3Thd
  have hSfin_nonempty : Sfin.Nonempty := by
    obtain ⟨b, hb⟩ := hS
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  have hSfin_card_pos : (0 : ℝ) < (Sfin.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hSfin_nonempty
  let emb (z0 : Fin k → ZMod 2) : (Fin (2 * k) → ZMod 2) →ᵃ[ZMod 2] (Fin (3 * k) → ZMod 2) :=
    { toFun := fun u => (split21Equiv k).symm (u, z0)
      linear :=
        { toFun := fun u => (split21Equiv k).symm (u, 0)
          map_add' := fun u₁ u₂ => by
            simpa using (split21Equiv k).symm.map_add (u₁, 0) (u₂, 0)
          map_smul' := fun r u => by
            simpa using (split21Equiv k).symm.map_smul r (u, 0) }
      map_vadd' := fun p v => by
        simp only [vadd_eq_add]
        simpa using (split21Equiv k).symm.map_add (v, 0) (p, z0) }
  let slice (z0 : Fin k → ZMod 2) : AffineSubspace (ZMod 2) (Fin (2 * k) → ZMod 2) :=
    S.comap (emb z0)
  have hslice_dim : ∀ z0 ∈ Zimg, k + c ≤ affineDim (slice z0) := by
    intro z0 hz0
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hz0
    have hv0S : v0 ∈ S := (Finset.mem_filter.mp hv0).2
    let u0 : Fin (2 * k) → ZMod 2 := (split21Equiv k v0).1
    have hu0 : u0 ∈ slice (block3Thd v0) := by
      change (split21Equiv k).symm ((split21Equiv k v0).1, (split21Equiv k v0).2) ∈ S
      simpa using hv0S
    have hdir : (slice (block3Thd v0)).direction =
        S.direction.comap (emb (block3Thd v0)).linear :=
      comap_direction_eq (emb (block3Thd v0)) S hu0
    let π3 : S.direction →ₗ[ZMod 2] (Fin k → ZMod 2) :=
      { toFun := fun w => block3Thd w.1
        map_add' := fun _ _ => by ext i; rfl
        map_smul' := fun _ _ => by ext i; rfl }
    have hker_iso : LinearMap.ker π3 ≃ₗ[ZMod 2] (slice (block3Thd v0)).direction :=
      { toFun := fun w => ⟨(split21Equiv k w.1.1).1, by
          rw [hdir, Submodule.mem_comap]
          have h0 : (split21Equiv k w.1.1).2 = 0 := LinearMap.mem_ker.mp w.2
          have heq : (emb (block3Thd v0)).linear (split21Equiv k w.1.1).1 = w.1.1 := by
            change (split21Equiv k).symm ((split21Equiv k w.1.1).1, 0) = w.1.1
            rw [← h0]; exact (split21Equiv k).symm_apply_apply w.1.1
          rw [heq]; exact w.1.2⟩
        invFun := fun u => ⟨⟨(emb (block3Thd v0)).linear u.1,
          Submodule.mem_comap.mp (hdir ▸ u.2)⟩, by
          rw [LinearMap.mem_ker]
          exact congr_arg Prod.snd ((split21Equiv k).apply_symm_apply (u.1, 0))⟩
        map_add' := fun _ _ => by ext i; rfl
        map_smul' := fun _ _ => by ext i; rfl
        left_inv := fun w => by
          ext i
          have h0 : (split21Equiv k w.1.1).2 = 0 := LinearMap.mem_ker.mp w.2
          change ((split21Equiv k).symm ((split21Equiv k w.1.1).1, 0)) i = w.1.1 i
          rw [← h0, (split21Equiv k).symm_apply_apply]
        right_inv := fun u => by
          ext i
          change (split21Equiv k ((split21Equiv k).symm (u.1, 0))).1 i = u.1 i
          rw [(split21Equiv k).apply_symm_apply] }
    have hfr_eq : affineDim (slice (block3Thd v0)) = Module.finrank (ZMod 2) (LinearMap.ker π3) :=
      hker_iso.finrank_eq.symm
    have hrn := LinearMap.finrank_range_add_finrank_ker π3
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π3) ≤ k := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range π3)
    have hdim_eq : Module.finrank (ZMod 2) S.direction = affineDim S := rfl
    omega
  have hslice_bound : ∀ z0 ∈ Zimg,
      |∑ u ∈ Finset.univ.filter (· ∈ slice z0),
          boolSign (dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm (u, z0)))| ≤
        (2 : ℝ) ^ (-(c : ℤ)) * ((Finset.univ.filter (· ∈ slice z0)).card : ℝ) := by
    intro z0 hz0
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hz0
    have hv0S : v0 ∈ S := (Finset.mem_filter.mp hv0).2
    let u0 : Fin (2 * k) → ZMod 2 := (split21Equiv k v0).1
    have hu0 : u0 ∈ slice (block3Thd v0) := by
      change (split21Equiv k).symm ((split21Equiv k v0).1, (split21Equiv k v0).2) ∈ S
      simpa using hv0S
    have hex := lemma_14_extractor (c := c) φ hA3
      (φ (block3Snd a) * (φ (block3Thd v0) + φ (block3Thd a)))
      (φ (block3Fst a) * (φ (block3Thd v0) + φ (block3Thd a)))
      (φ (block3Fst a) * φ (block3Snd a) * (φ (block3Thd v0) + φ (block3Thd a)))
      (slice (block3Thd v0)) ⟨u0, hu0⟩ (hslice_dim (block3Thd v0) hz0)
    have hcard_pos : (0 : ℝ) < ((Finset.univ.filter (· ∈ slice (block3Thd v0))).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos
        ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0⟩⟩
    have hrew : (∑ u ∈ Finset.univ.filter (· ∈ slice (block3Thd v0)),
        boolSign (dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm (u, block3Thd v0)))) =
        ∑ u ∈ Finset.univ.filter (· ∈ slice (block3Thd v0)),
        boolSign (traceBilinear φ
          (φ (block3Thd a))
          (φ (block3Snd a) * (φ (block3Thd v0) + φ (block3Thd a)))
          (φ (block3Fst a) * (φ (block3Thd v0) + φ (block3Thd a)))
          (φ (block3Fst a) * φ (block3Snd a) * (φ (block3Thd v0) + φ (block3Thd a))) u) := by
      congr 1; ext u; rw [dirDeriv_traceTrilinear_slice]
    rw [hrew]
    rw [biasOn_eq] at hex
    rw [abs_div, abs_of_pos hcard_pos] at hex
    exact (div_le_iff₀ hcard_pos).mp hex
  let fiberEquiv (z0 : Fin k → ZMod 2) :
      { v // v ∈ Sfin.filter (fun v => block3Thd v = z0) } ≃
      { u // u ∈ Finset.univ.filter (· ∈ slice z0) } :=
    { toFun := fun v => ⟨(split21Equiv k v.1).1, by
        have hv := Finset.mem_filter.mp v.2
        have hvS := (Finset.mem_filter.mp hv.1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (split21Equiv k).symm ((split21Equiv k v.1).1, z0) ∈ S
        have hpair : ((split21Equiv k v.1).1, z0) = split21Equiv k v.1 :=
          Prod.ext rfl hv.2.symm
        rw [hpair, (split21Equiv k).symm_apply_apply]
        exact hvS⟩
      invFun := fun u => ⟨(split21Equiv k).symm (u.1, z0), by
        have hu := (Finset.mem_filter.mp u.2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        exact congr_arg Prod.snd ((split21Equiv k).apply_symm_apply (u.1, z0))⟩
      left_inv := fun v => by
        ext i
        have hpair : ((split21Equiv k v.1).1, z0) = split21Equiv k v.1 :=
          Prod.ext rfl (Finset.mem_filter.mp v.2).2.symm
        change ((split21Equiv k).symm ((split21Equiv k v.1).1, z0)) i = v.1 i
        rw [hpair, (split21Equiv k).symm_apply_apply]
      right_inv := fun u => by
        ext i
        exact congr_fun (congr_arg Prod.fst ((split21Equiv k).apply_symm_apply (u.1, z0))) i }
  have hfiber : ∀ z0 ∈ Zimg,
      (∑ v ∈ Sfin.filter (fun v => block3Thd v = z0),
          boolSign (dirDeriv a (traceTrilinear φ) v)) =
        ∑ u ∈ Finset.univ.filter (· ∈ slice z0),
          boolSign (dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm (u, z0))) := by
    intro z0 _
    rw [← Finset.sum_coe_sort (Sfin.filter (fun v => block3Thd v = z0)),
      ← Finset.sum_coe_sort (Finset.univ.filter (· ∈ slice z0)),
      ← Equiv.sum_comp (fiberEquiv z0)]
    congr 1; ext v
    have hpair : ((split21Equiv k v.1).1, z0) = split21Equiv k v.1 :=
      Prod.ext rfl (Finset.mem_filter.mp v.2).2.symm
    change boolSign (dirDeriv a (traceTrilinear φ) v.1) =
      boolSign (dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm ((split21Equiv k v.1).1, z0)))
    rw [hpair, (split21Equiv k).symm_apply_apply]
  have hfiber_card : ∀ z0 ∈ Zimg,
      (Sfin.filter (fun v => block3Thd v = z0)).card =
        (Finset.univ.filter (· ∈ slice z0)).card := by
    intro z0 _
    have h := Fintype.card_congr (fiberEquiv z0)
    rw [Fintype.card_coe, Fintype.card_coe] at h
    exact h
  have hsum_part : (∑ v ∈ Sfin, boolSign (dirDeriv a (traceTrilinear φ) v)) =
      ∑ z0 ∈ Zimg, ∑ u ∈ Finset.univ.filter (· ∈ slice z0),
        boolSign (dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm (u, z0))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := block3Thd)
      (fun v hv => Finset.mem_image_of_mem block3Thd hv)]
    exact Finset.sum_congr rfl hfiber
  have hcard_part : (Sfin.card : ℝ) =
      ∑ z0 ∈ Zimg, ((Finset.univ.filter (· ∈ slice z0)).card : ℝ) := by
    have hnat : Sfin.card = ∑ z0 ∈ Zimg, (Finset.univ.filter (· ∈ slice z0)).card := by
      calc Sfin.card = ∑ _ ∈ Sfin, 1 := by simp
        _ = ∑ z0 ∈ Zimg, ∑ _ ∈ Sfin.filter (fun v => block3Thd v = z0), 1 :=
            (Finset.sum_fiberwise_of_maps_to (g := block3Thd)
              (fun v hv => Finset.mem_image_of_mem block3Thd hv) (fun _ => 1)).symm
        _ = ∑ z0 ∈ Zimg, (Sfin.filter (fun v => block3Thd v = z0)).card := by simp
        _ = ∑ z0 ∈ Zimg, (Finset.univ.filter (· ∈ slice z0)).card :=
            Finset.sum_congr rfl hfiber_card
    exact_mod_cast hnat
  have htot : |∑ v ∈ Sfin, boolSign (dirDeriv a (traceTrilinear φ) v)| ≤
      (2 : ℝ) ^ (-(c : ℤ)) * (Sfin.card : ℝ) := by
    rw [hsum_part, hcard_part, Finset.mul_sum]
    calc |∑ z0 ∈ Zimg, ∑ u ∈ Finset.univ.filter (· ∈ slice z0),
            boolSign (dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm (u, z0)))|
        ≤ ∑ z0 ∈ Zimg, |∑ u ∈ Finset.univ.filter (· ∈ slice z0),
            boolSign (dirDeriv a (traceTrilinear φ) ((split21Equiv k).symm (u, z0)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z0 ∈ Zimg, (2 : ℝ) ^ (-(c : ℤ)) *
            ((Finset.univ.filter (· ∈ slice z0)).card : ℝ) :=
          Finset.sum_le_sum hslice_bound
  rw [biasOn_eq, abs_div, abs_of_pos hSfin_card_pos]
  exact (div_le_iff₀ hSfin_card_pos).mpr htot

private theorem extractor_of_invariant_equiv {k c : ℕ} {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K)
    (σ : (Fin (3 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (3 * k) → ZMod 2))
    (hinv : ∀ v, traceTrilinear φ (σ v) = traceTrilinear φ v)
    {a : Fin (3 * k) → ZMod 2} (ha' : block3Thd (σ.symm a) ≠ 0) :
    IsAffineExtractor (2 * k + c) ((2 : ℝ) ^ (-(c : ℤ))) (dirDeriv a (traceTrilinear φ)) := by
  have hderiv : ∀ v, dirDeriv a (traceTrilinear φ) (σ v) =
      dirDeriv (σ.symm a) (traceTrilinear φ) v := fun v => by
    simp only [dirDeriv_eq]
    rw [← hinv (v + σ.symm a), map_add, LinearEquiv.apply_symm_apply, hinv v]
  intro S hS hdim
  rw [biasOn_comp_linearEquiv (dirDeriv a (traceTrilinear φ)) σ S]
  simp_rw [hderiv]
  refine theorem_15_extractor_of_block2_ne_zero (c := c) φ ha'
    (S.map σ.symm.toAffineEquiv.toAffineMap) (hS.image _) ?_
  rw [affineDim_map_linearEquiv σ.symm S hS]
  exact hdim

/-- **Theorem 15 (extractor part)**: For every `c : ℕ`, the trace-trilinear function
`traceTrilinear φ : 𝔽₂^{3k} → 𝔽₂` is a directional affine extractor for dimension `2k + c`
with bias at most `2^{-c}`. -/
theorem theorem_15_extractor {k c : ℕ} {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K) :
    IsDirectionalAffineExtractor (2 * k + c) ((2 : ℝ) ^ (-(c : ℤ))) (traceTrilinear φ) := by
  intro a ha
  by_cases ha2 : block3Thd a ≠ 0
  · exact theorem_15_extractor_of_block2_ne_zero φ ha2
  push Not at ha2
  by_cases ha1 : block3Snd a ≠ 0
  · refine extractor_of_invariant_equiv φ (cycleBlocksEquiv k) (traceTrilinear_cycleBlocks φ) ?_
    have heq : block3Thd ((cycleBlocksEquiv k).symm a) = block3Snd a := by
      ext i
      have h1 : ¬ 2 * k + i.1 < k := by omega
      simp only [block3Thd, block3Snd, cycleBlocksEquiv, LinearEquiv.coe_symm_mk, h1, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    rw [heq]; exact ha1
  · push Not at ha1
    have ha0 : block3Fst a ≠ 0 := by
      intro h0
      apply ha
      ext i
      by_cases hi1 : i.1 < k
      · exact congr_fun h0 ⟨i.1, hi1⟩
      · by_cases hi2 : i.1 < 2 * k
        · have := congr_fun ha1 ⟨i.1 - k, by omega⟩
          simp only [block3Snd, Pi.zero_apply] at this
          convert this using 2; ext; dsimp; omega
        · have := congr_fun ha2 ⟨i.1 - 2 * k, by omega⟩
          simp only [block3Thd, Pi.zero_apply] at this
          convert this using 2; ext; dsimp; omega
    refine extractor_of_invariant_equiv φ (cycleBlocksEquiv k).symm
      (fun v => by simpa using (traceTrilinear_cycleBlocks φ ((cycleBlocksEquiv k).symm v)).symm) ?_
    have heq : block3Thd (cycleBlocksEquiv k a) = block3Fst a := by
      ext i
      have h1 : ¬ 2 * k + i.1 < 2 * k := by omega
      simp only [block3Thd, block3Fst, cycleBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, h1, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    simpa [heq] using ha0

/-- **Theorem 15 (disperser part)**: The trace-trilinear function `traceTrilinear φ : 𝔽₂^{3k} → 𝔽₂`
is a directional affine disperser for dimension `2k + 1`. -/
theorem theorem_15_disperser {k : ℕ} {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K) :
    IsDirectionalAffineDisperser (2 * k + 1) (traceTrilinear φ) := fun a ha =>
  (theorem_15_extractor (c := 1) φ a ha).isAffineDisperser (by norm_num)

/-! ### Section 5: Non-Vacuity Witness over `GaloisField 2 k` -/

/-- Non-vacuity witness for Theorem 15: for every `k ≥ 1`, `GaloisField 2 k` is a finite field
extension of `𝔽₂` admitting an `𝔽₂`-linear isomorphism `φ : 𝔽₂^k ≃ₗ[𝔽₂] GaloisField 2 k`, so
`traceTrilinear φ` is a concrete directional affine extractor for dimension `2k + c` with bias
`2^{-c}` and a directional affine disperser for dimension `2k + 1`. -/
theorem exists_traceTrilinear_directionalAffineExtractor (k c : ℕ) (hk : 1 ≤ k) :
    ∃ (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 k),
      IsDirectionalAffineExtractor (2 * k + c) ((2 : ℝ) ^ (-(c : ℤ))) (traceTrilinear φ) ∧
      IsDirectionalAffineDisperser (2 * k + 1) (traceTrilinear φ) := by
  have hk0 : k ≠ 0 := by omega
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 k) = k := GaloisField.finrank 2 hk0
  have : FiniteDimensional (ZMod 2) (GaloisField 2 k) := Module.Finite.of_finite
  let b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k) :=
    (Module.finBasis (ZMod 2) (GaloisField 2 k)).reindex (finCongr hfr)
  exact ⟨b.equivFun.symm, theorem_15_extractor b.equivFun.symm,
    theorem_15_disperser b.equivFun.symm⟩

end Papers.lipics_ccc_2022_4
