module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2211_09991.Cohomology

/-!
# Formal Deformations of Modified Rota–Baxter Leibniz Algebras

This module formalizes Section 4 (Definitions 4.1, 4.3, 4.4, 4.6, Proposition 4.2, and
Theorem 4.5) of Li and Wang (`arXiv:2211.09991`), developing the formal deformation theory of a
modified Rota–Baxter Leibniz algebra `(L, [·, ·], K)` of weight `wt` over a commutative ring `R`.

## Main declarations

- `FormalDeformation`: Definition 4.1 of a `1`-parameter formal deformation `(μ_t, K_t)` given by
  formal power series coefficients `μ_i ∈ C^2_Leib(L, L)` and `K_i ∈ C^1_MO(L, L)` satisfying
  `(μ_0, K_0) = ([·, ·], K)` and the order-`n` deformation equations (Equations (4) and (5)).
- `FormalDeformation.bracketSeries`, `FormalDeformation.opSeries`: formal power series in
  `PowerSeries R` (`R⟦X⟧`) obtained by pairing `μ_t` and `K_t` with any `R`-linear functional.
- `FormalDeformation.infinitesimal`, `FormalDeformation.infinitesimal_mem_mLeibCocycle`:
  Definition 4.3 and Proposition 4.2 showing that `(μ_1, K_1)` is a `2`-cocycle in `C^•_MLeib(L)`.
- `FormalIso`, `AreEquivalentDeformations`, `trivialDeformation`, `IsTrivialDeformation`,
  `IsRigid`: Definitions 4.4 and 4.6 of formal equivalence, trivial deformations, and rigidity.
- `FormalIso.infinitesimal_sub_eq_coboundary`, `AreEquivalentDeformations.infinitesimalClass_eq`:
  Theorem 4.5 proving that equivalent deformations have cohomologous infinitesimals in
  `H^2_MLeib(L)`.
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u v

/-! ### Auxiliary antidiagonal sum helpers -/

section AntidiagonalHelpers

theorem sum_antidiagonal_zero {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ ij ∈ Finset.antidiagonal 0, f ij = f (0, 0) := by
  have h : Finset.antidiagonal 0 = {(0, 0)} := by decide
  simp [h]

theorem sum_antidiagonal_one {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ ij ∈ Finset.antidiagonal 1, f ij = f (0, 1) + f (1, 0) := by
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  simp [h]

end AntidiagonalHelpers

/-! ### Definition 4.1: 1-parameter formal deformations -/

section FormalDeformations

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Definition 4.1: A `1`-parameter formal deformation of a modified Rota–Baxter Leibniz algebra
`(L, [·, ·], K)` of weight `wt` consists of formal power series `μ_t = ∑_{i ≥ 0} μ_i t^i` and
`K_t = ∑_{i ≥ 0} K_i t^i` with `(μ_0, K_0) = ([·, ·], K)` satisfying the order-`n` left Leibniz
and modified Rota–Baxter identities (Equations (4) and (5)) for all `n : ℕ`. -/
structure FormalDeformation {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K) where
  /-- Coefficients `μ_i ∈ C^2_Leib(L, L)` of the deformed bracket `μ_t = ∑_{i ≥ 0} μ_i t^i`. -/
  μ : ℕ → L →ₗ[R] L →ₗ[R] L
  /-- Coefficients `K_i ∈ C^1_MO(L, L)` of the deformed operator `K_t = ∑_{i ≥ 0} K_i t^i`. -/
  K_ser : ℕ → L →ₗ[R] L
  /-- Initial condition `μ_0 = [·, ·]`. -/
  μ_zero : μ 0 = LeftLeibnizAlgebra.bracketBil R L
  /-- Initial condition `K_0 = K`. -/
  K_zero : K_ser 0 = K
  /-- Equation (4): order-`n` left Leibniz identity `∑_{i+j=n} μ_i(x, μ_j(y, z)) = ...`. -/
  leibniz_coeff : ∀ (n : ℕ) (x y z : L),
    ∑ ij ∈ Finset.antidiagonal n, μ ij.1 x (μ ij.2 y z) =
      ∑ ij ∈ Finset.antidiagonal n, (μ ij.1 (μ ij.2 x y) z + μ ij.1 y (μ ij.2 x z))
  /-- Equation (5): order-`n` modified Rota–Baxter identity
  `∑_{i+j+k=n} μ_i(K_j(x), K_k(y)) =
    ∑_{i+j+k=n} K_i(μ_j(K_k(x), y) + μ_j(x, K_k(y))) + wt • μ_n(x, y)`. -/
  mrb_coeff : ∀ (n : ℕ) (x y : L),
    ∑ ij ∈ Finset.antidiagonal n, ∑ jk ∈ Finset.antidiagonal ij.2,
      μ ij.1 (K_ser jk.1 x) (K_ser jk.2 y) =
    ∑ ij ∈ Finset.antidiagonal n, ∑ jk ∈ Finset.antidiagonal ij.2,
      K_ser ij.1 (μ jk.1 (K_ser jk.2 x) y + μ jk.1 x (K_ser jk.2 y)) + wt • μ n x y

namespace FormalDeformation

variable {wt : R} {K : L →ₗ[R] L} {hK : IsModifiedRotaBaxterOp wt K}

/-- Pairing `μ_t(x, y)` with an `R`-linear functional `φ : L →ₗ[R] R` gives a formal power series
in `PowerSeries R` (`R⟦X⟧`). -/
def bracketSeries (D : FormalDeformation hK) (φ : L →ₗ[R] R) (x y : L) : PowerSeries R :=
  PowerSeries.mk fun n ↦ φ (D.μ n x y)

/-- Pairing `K_t(x)` with an `R`-linear functional `φ : L →ₗ[R] R` gives a formal power series in
`PowerSeries R` (`R⟦X⟧`). -/
def opSeries (D : FormalDeformation hK) (φ : L →ₗ[R] R) (x : L) : PowerSeries R :=
  PowerSeries.mk fun n ↦ φ (D.K_ser n x)

@[simp] theorem coeff_bracketSeries (D : FormalDeformation hK) (φ : L →ₗ[R] R) (x y : L) (n : ℕ) :
    PowerSeries.coeff n (D.bracketSeries φ x y) = φ (D.μ n x y) :=
  PowerSeries.coeff_mk n _

@[simp] theorem coeff_opSeries (D : FormalDeformation hK) (φ : L →ₗ[R] R) (x : L) (n : ℕ) :
    PowerSeries.coeff n (D.opSeries φ x) = φ (D.K_ser n x) :=
  PowerSeries.coeff_mk n _

/-- At order `n = 0`, Equation (4) reduces to the left Leibniz identity on `(L, [·, ·])`. -/
theorem leibniz_coeff_zero (D : FormalDeformation hK) (x y z : L) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have h0 := D.leibniz_coeff 0 x y z
  simpa only [sum_antidiagonal_zero, D.μ_zero, LeftLeibnizAlgebra.bracketBil_apply] using h0

/-- At order `n = 0`, Equation (5) reduces to the modified Rota–Baxter identity for `K`. -/
theorem mrb_coeff_zero (D : FormalDeformation hK) (x y : L) :
    ⁅K x, K y⁆ = K (⁅K x, y⁆ + ⁅x, K y⁆) + wt • ⁅x, y⁆ := by
  have h0 := D.mrb_coeff 0 x y
  simpa only [sum_antidiagonal_zero, D.μ_zero, D.K_zero, LeftLeibnizAlgebra.bracketBil_apply]
    using h0

/-! ### Proposition 4.2 and Definition 4.3: Infinitesimal `2`-cocycle -/

/-- Explicit evaluation of `leibnizCoboundary B 2 ((cochain2Equiv R L V).symm f)` on `![x, y, z]`.
-/
theorem leibnizCoboundary_two_apply_symm {V : Type*} [AddCommGroup V] [Module R V]
    (B : LeibnizBimodule R L V) (f : L →ₗ[R] L →ₗ[R] V) (x y z : L) :
    leibnizCoboundary B 2 ((cochain2Equiv R L V).symm f) ![x, y, z] =
      B.lact x (f y z) - B.lact y (f x z) - B.ract (f x y) z -
        f ⁅x, y⁆ z - f y ⁅x, z⁆ + f x ⁅y, z⁆ := by
  rw [leibnizCoboundary_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hI0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
  have hI2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by decide
  simp only [Finset.sum_attach_eq_sum_dite, hI0, hI1, hI2, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  have hn0 : ¬((0 : Fin 3) = 1) := by decide
  have hn1 : ¬((0 : Fin 3) = 2) := by decide
  have hn2 : ¬((1 : Fin 3) = 2) := by decide
  simp only [Fin.isValue, or_true, or_false, hn0, hn1, hn2, ↓reduceDIte]
  have hr0 : (0 : Fin 3).removeNth ![x, y, z] = ![y, z] := by ext i; fin_cases i <;> rfl
  have hr1 : (1 : Fin 3).removeNth ![x, y, z] = ![x, z] := by ext i; fin_cases i <;> rfl
  have hr2 : (Fin.last 2).removeNth ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
  have hb01 (h : (0 : Fin 3) < 1) : bracketContract ![x, y, z] h = ![⁅x, y⁆, z] := by
    ext i; fin_cases i <;> rfl
  have hb02 (h : (0 : Fin 3) < 2) : bracketContract ![x, y, z] h = ![y, ⁅x, z⁆] := by
    ext i; fin_cases i <;> rfl
  have hb12 (h : (1 : Fin 3) < 2) : bracketContract ![x, y, z] h = ![x, ⁅y, z⁆] := by
    ext i; fin_cases i <;> rfl
  have hl2 : ![x, y, z] (Fin.last 2) = z := rfl
  simp only [Fin.castSucc_zero, Fin.castSucc_one, hl2, Matrix.cons_val_zero,
    Matrix.cons_val_one, hr0, hr1, hr2, hb01, hb02, hb12,
    cochain2Equiv_symm_apply, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    neg_one_zsmul]
  have h3 : (-1 : ℤ) ^ (2 + 1) = -1 := by decide
  have h2 : (-1 : ℤ) ^ (1 + 1) = 1 := by decide
  rw [h3, h2]
  simp only [neg_one_zsmul, one_zsmul]
  abel

/-- Explicit evaluation of `opCoboundary hK rep 1 ((cochain1Equiv R L V).symm g) +
phiMap hK rep 2 ((cochain2Equiv R L V).symm f)` at `(x, y)`. -/
theorem opCoboundary_one_add_phiMap_two_apply_symm {V : Type*} [AddCommGroup V] [Module R V]
    (rep : ModifiedRotaBaxterRep R V wt K) (f : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) (x y : L) :
    cochain2Equiv R L V
      (opCoboundary hK rep 1 ((cochain1Equiv R L V).symm g) +
        phiMap hK rep 2 ((cochain2Equiv R L V).symm f)) x y =
      rep.lact (K x) (g y) - rep.opV (rep.lact x (g y)) +
        rep.ract (g x) (K y) - rep.opV (rep.ract (g x) y) -
        g (⁅K x, y⁆ + ⁅x, K y⁆) +
        (f (K x) (K y) - rep.opV (f (K x) y) - rep.opV (f x (K y)) - wt • f x y) := by
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply,
    cochain2Equiv_apply, opCoboundary_apply, Fin.sum_univ_one, Fin.sum_univ_two,
    cochain2Equiv_phiMap_two, LinearEquiv.apply_symm_apply]
  have hI0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  simp only [Finset.sum_attach_eq_sum_dite, hI0, hI1, Finset.mem_singleton, Finset.notMem_empty]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, zero_ne_one, ↓reduceDIte]
  have hr0 : (0 : Fin 2).removeNth ![x, y] = ![y] := by ext i; fin_cases i; rfl
  have hr1 : (Fin.last 1).removeNth ![x, y] = ![x] := by ext i; fin_cases i; rfl
  have htb (h : (0 : Fin 2) < 1) : twistedBracketContract K hK ![x, y] h =
      ![⁅K x, y⁆ + ⁅x, K y⁆] := by ext i; fin_cases i; rfl
  have hl1 : ![x, y] (Fin.last 1) = y := rfl
  simp only [Fin.castSucc_zero, hl1, Matrix.cons_val_zero,
    hr0, hr1, htb, cochain1Equiv_symm_apply, Fin.val_zero, pow_zero, one_zsmul]
  have h2 : (-1 : ℤ) ^ (1 + 1) = 1 := by decide
  have h1 : (-1 : ℤ) ^ (0 + 1) = -1 := by decide
  rw [h2, h1]
  simp only [one_zsmul, neg_one_zsmul]
  abel

/-- Definition 4.3: The infinitesimal `(μ_1, K_1) ∈ C^2_MLeib(L, L)` of a `1`-parameter formal
deformation `(μ_t, K_t)`. -/
noncomputable def infinitesimal (D : FormalDeformation hK) : MLeibCochain R L L 2 :=
  ((cochain2Equiv R L L).symm (D.μ 1), (cochain1Equiv R L L).symm (D.K_ser 1))

/-- Proposition 4.2: The infinitesimal `(μ_1, K_1)` of a `1`-parameter formal deformation is a
`2`-cocycle in `C^•_MLeib(L, L)`. -/
theorem infinitesimal_mem_mLeibCocycle (D : FormalDeformation hK) :
    D.infinitesimal ∈ MLeibCocycle hK (ModifiedRotaBaxterRep.regular R L hK) 2 := by
  rw [infinitesimal, mem_mLeibCocycle_succ_iff]
  refine ⟨?_, ?_⟩
  · ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    have h1 := D.leibniz_coeff 1 (v 0) (v 1) (v 2)
    simp only [sum_antidiagonal_one, D.μ_zero, LeftLeibnizAlgebra.bracketBil_apply] at h1
    rw [hv, leibnizCoboundary_two_apply_symm, zero_apply]
    simp only [ModifiedRotaBaxterRep.regular_lact_apply, ModifiedRotaBaxterRep.regular_ract_apply]
    calc
      ⁅v 0, D.μ 1 (v 1) (v 2)⁆ - ⁅v 1, D.μ 1 (v 0) (v 2)⁆ - ⁅D.μ 1 (v 0) (v 1), v 2⁆ -
          D.μ 1 ⁅v 0, v 1⁆ (v 2) - D.μ 1 (v 1) ⁅v 0, v 2⁆ + D.μ 1 (v 0) ⁅v 1, v 2⁆
          = (⁅v 0, D.μ 1 (v 1) (v 2)⁆ + D.μ 1 (v 0) ⁅v 1, v 2⁆) -
              (⁅D.μ 1 (v 0) (v 1), v 2⁆ + ⁅v 1, D.μ 1 (v 0) (v 2)⁆ +
                (D.μ 1 ⁅v 0, v 1⁆ (v 2) + D.μ 1 (v 1) ⁅v 0, v 2⁆)) := by abel
      _ = 0 := sub_eq_zero.mpr h1
  · apply (cochain2Equiv R L L).injective
    ext x y
    have h1 := D.mrb_coeff 1 x y
    simp only [sum_antidiagonal_one, sum_antidiagonal_zero, D.μ_zero, D.K_zero,
      LeftLeibnizAlgebra.bracketBil_apply, map_add] at h1
    rw [opCoboundary_one_add_phiMap_two_apply_symm, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
    simp only [ModifiedRotaBaxterRep.regular_lact_apply, ModifiedRotaBaxterRep.regular_ract_apply,
      ModifiedRotaBaxterRep.regular_opV]
    calc
      ⁅K x, D.K_ser 1 y⁆ - K ⁅x, D.K_ser 1 y⁆ + ⁅D.K_ser 1 x, K y⁆ - K ⁅D.K_ser 1 x, y⁆ -
          D.K_ser 1 (⁅K x, y⁆ + ⁅x, K y⁆) +
          (D.μ 1 (K x) (K y) - K (D.μ 1 (K x) y) - K (D.μ 1 x (K y)) - wt • D.μ 1 x y)
          = (⁅K x, D.K_ser 1 y⁆ + ⁅D.K_ser 1 x, K y⁆ + D.μ 1 (K x) (K y)) -
              (K ⁅D.K_ser 1 x, y⁆ + K ⁅x, D.K_ser 1 y⁆ +
                (K (D.μ 1 (K x) y) + K (D.μ 1 x (K y))) +
                (D.K_ser 1 ⁅K x, y⁆ + D.K_ser 1 ⁅x, K y⁆) + wt • D.μ 1 x y) := by
            simp only [map_add]
            abel
      _ = 0 := sub_eq_zero.mpr h1

/-- Cohomology class `[μ_1, K_1] ∈ H^2_MLeib(L, L)` of the infinitesimal of `D`. -/
noncomputable def infinitesimalClass (D : FormalDeformation hK) :
    HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK) :=
  mkMLeibCohomology hK (ModifiedRotaBaxterRep.regular R L hK) 1
    ⟨D.infinitesimal, D.infinitesimal_mem_mLeibCocycle⟩

end FormalDeformation

end FormalDeformations

/-! ### Definition 4.4, Theorem 4.5, and Definition 4.6: Formal equivalence and rigidity -/

section FormalEquivalence

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {wt : R} {K : L →ₗ[R] L} {hK : IsModifiedRotaBaxterOp wt K}

/-- Definition 4.4: A formal isomorphism `ψ_t = ∑_{i ≥ 0} ψ_i t^i` from `(L[[t]], μ'_t, K'_t)` to
`(L[[t]], μ_t, K_t)` has `ψ_0 = id_L` and intertwines `μ'_t, K'_t` with `μ_t, K_t` at every order
`n : ℕ` (Equations (6) and (7)). -/
structure FormalIso (D' D : FormalDeformation hK) where
  /-- Coefficients `ψ_i : L →ₗ[R] L` of `ψ_t = ∑_{i ≥ 0} ψ_i t^i`. -/
  ψ : ℕ → L →ₗ[R] L
  /-- Initial condition `ψ_0 = id_L`. -/
  ψ_zero : ψ 0 = LinearMap.id
  /-- Equation (6): order-`n` bracket compatibility `ψ_t(μ'_t(x, y)) = μ_t(ψ_t(x), ψ_t(y))`. -/
  hom_bracket : ∀ (n : ℕ) (x y : L),
    ∑ ij ∈ Finset.antidiagonal n, ψ ij.1 (D'.μ ij.2 x y) =
      ∑ ij ∈ Finset.antidiagonal n, ∑ kl ∈ Finset.antidiagonal ij.2,
        D.μ ij.1 (ψ kl.1 x) (ψ kl.2 y)
  /-- Equation (7): order-`n` operator compatibility `ψ_t(K'_t(x)) = K_t(ψ_t(x))`. -/
  hom_op : ∀ (n : ℕ) (x : L),
    ∑ ij ∈ Finset.antidiagonal n, ψ ij.1 (D'.K_ser ij.2 x) =
      ∑ ij ∈ Finset.antidiagonal n, D.K_ser ij.1 (ψ ij.2 x)

/-- Two `1`-parameter formal deformations `D` and `D'` are equivalent if there exists a formal
isomorphism from `D'` to `D`. -/
def AreEquivalentDeformations (D D' : FormalDeformation hK) : Prop :=
  Nonempty (FormalIso D' D)

/-- The trivial `1`-parameter formal deformation `(μ_t, K_t)` with `μ_i = 0` and `K_i = 0` for
`i ≥ 1`. -/
def trivialDeformation (hK : IsModifiedRotaBaxterOp wt K) : FormalDeformation hK where
  μ i := if i = 0 then LeftLeibnizAlgebra.bracketBil R L else 0
  K_ser i := if i = 0 then K else 0
  μ_zero := by simp
  K_zero := by simp
  leibniz_coeff n x y z := by
    cases n with
    | zero =>
      simp only [sum_antidiagonal_zero, ↓reduceIte, LeftLeibnizAlgebra.bracketBil_apply]
      exact LeftLeibnizRing.leibniz_lie x y z
    | succ m =>
      have hL : ∑ ij ∈ Finset.antidiagonal (m + 1),
          (if ij.1 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0) x
            ((if ij.2 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0) y z) = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        by_cases h1 : ij.1 = 0
        · have h2 : ij.2 ≠ 0 := by omega
          simp [h1, h2]
        · simp [h1]
      have hR : ∑ ij ∈ Finset.antidiagonal (m + 1),
          ((if ij.1 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0)
              ((if ij.2 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0) x y) z +
            (if ij.1 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0) y
              ((if ij.2 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0) x z)) = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        by_cases h1 : ij.1 = 0
        · have h2 : ij.2 ≠ 0 := by omega
          simp [h1, h2]
        · simp [h1]
      rw [hL, hR]
  mrb_coeff n x y := by
    cases n with
    | zero =>
      simp only [sum_antidiagonal_zero, ↓reduceIte, LeftLeibnizAlgebra.bracketBil_apply]
      exact hK x y
    | succ m =>
      have hL : ∑ ij ∈ Finset.antidiagonal (m + 1), ∑ jk ∈ Finset.antidiagonal ij.2,
          (if ij.1 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0)
            ((if jk.1 = 0 then K else 0) x) ((if jk.2 = 0 then K else 0) y) = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ Finset.sum_eq_zero fun jk hjk ↦ ?_
        rw [Finset.mem_antidiagonal] at hij hjk
        by_cases h1 : ij.1 = 0 <;> by_cases h2 : jk.1 = 0
        · have h3 : jk.2 ≠ 0 := by omega
          simp [h1, h2, h3]
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
      have hR : ∑ ij ∈ Finset.antidiagonal (m + 1), ∑ jk ∈ Finset.antidiagonal ij.2,
          (if ij.1 = 0 then K else 0)
            ((if jk.1 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0)
                ((if jk.2 = 0 then K else 0) x) y +
              (if jk.1 = 0 then LeftLeibnizAlgebra.bracketBil R L else 0) x
                ((if jk.2 = 0 then K else 0) y)) = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ Finset.sum_eq_zero fun jk hjk ↦ ?_
        rw [Finset.mem_antidiagonal] at hij hjk
        by_cases h1 : ij.1 = 0 <;> by_cases h2 : jk.1 = 0
        · have h3 : jk.2 ≠ 0 := by omega
          simp [h1, h2, h3]
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
      rw [hL, hR]
      simp

@[simp] theorem trivialDeformation_μ (hK : IsModifiedRotaBaxterOp wt K) (i : ℕ) :
    (trivialDeformation hK).μ i = if i = 0 then LeftLeibnizAlgebra.bracketBil R L else 0 := rfl

@[simp] theorem trivialDeformation_K_ser (hK : IsModifiedRotaBaxterOp wt K) (i : ℕ) :
    (trivialDeformation hK).K_ser i = if i = 0 then K else 0 := rfl

/-- A `1`-parameter formal deformation is trivial if it is equivalent to `trivialDeformation hK`. -/
def IsTrivialDeformation (D : FormalDeformation hK) : Prop :=
  AreEquivalentDeformations D (trivialDeformation hK)

/-- Definition 4.6: A modified Rota–Baxter Leibniz algebra `(L, K)` is rigid if every `1`-parameter
formal deformation is trivial. -/
def IsRigid (hK : IsModifiedRotaBaxterOp wt K) : Prop :=
  ∀ D : FormalDeformation hK, IsTrivialDeformation D

/-- Identity formal isomorphism `id_L` on any formal deformation `D`. -/
def FormalIso.refl (D : FormalDeformation hK) : FormalIso D D where
  ψ i := if i = 0 then LinearMap.id else 0
  ψ_zero := by simp
  hom_bracket n x y := by
    rw [Finset.sum_eq_single (0, n)]
    · simp only [↓reduceIte, LinearMap.id_apply]
      symm
      rw [Finset.sum_eq_single (n, 0)]
      · simp
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        have hij2 : ij.2 ≠ 0 := by
          intro h0; apply hne; ext <;> omega
        have hinner : ∑ kl ∈ Finset.antidiagonal ij.2,
            D.μ ij.1 ((if kl.1 = 0 then (LinearMap.id : L →ₗ[R] L) else 0) x)
              ((if kl.2 = 0 then (LinearMap.id : L →ₗ[R] L) else 0) y) = 0 := by
          refine Finset.sum_eq_zero fun kl hkl ↦ ?_
          rw [Finset.mem_antidiagonal] at hkl
          by_cases hk1 : kl.1 = 0
          · have hk2 : kl.2 ≠ 0 := by omega
            simp [hk1, hk2]
          · simp [hk1]
        rw [hinner]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hij1 : ij.1 ≠ 0 := by
        intro h0
        apply hne
        ext <;> omega
      simp [hij1]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem
  hom_op n x := by
    rw [Finset.sum_eq_single (0, n)]
    · simp only [↓reduceIte, LinearMap.id_apply]
      symm
      rw [Finset.sum_eq_single (n, 0)]
      · simp
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        have hij2 : ij.2 ≠ 0 := by
          intro h0; apply hne; ext <;> omega
        simp [hij2]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hij1 : ij.1 ≠ 0 := by
        intro h0
        apply hne
        ext <;> omega
      simp [hij1]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem

theorem AreEquivalentDeformations.refl (D : FormalDeformation hK) :
    AreEquivalentDeformations D D :=
  ⟨FormalIso.refl D⟩

/-- Theorem 4.5 (cochain form): If `Φ : FormalIso D' D`, then the infinitesimals satisfy
`(μ'_1, K'_1) - (μ_1, K_1) = d^1(ψ_1, 0)` in `C^2_MLeib(L, L)`. -/
theorem FormalIso.infinitesimal_sub_eq_coboundary {D' D : FormalDeformation hK}
    (Φ : FormalIso D' D) :
    D'.infinitesimal - D.infinitesimal =
      mLeibCoboundary hK (ModifiedRotaBaxterRep.regular R L hK) 1
        (((cochain1Equiv R L L).symm (Φ.ψ 1), 0) : MLeibCochain R L L 1) := by
  rw [mLeibCoboundary_succ_apply]
  refine Prod.ext ?_ ?_
  · apply (cochain2Equiv R L L).injective
    ext x y
    have hb := Φ.hom_bracket 1 x y
    simp only [sum_antidiagonal_one, sum_antidiagonal_zero, Φ.ψ_zero, D'.μ_zero, D.μ_zero,
      LinearMap.id_apply, LeftLeibnizAlgebra.bracketBil_apply] at hb
    dsimp only [FormalDeformation.infinitesimal]
    rw [Prod.fst_sub, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      cochain2Equiv_leibnizCoboundary_one, LinearEquiv.apply_symm_apply,
      LinearMap.sub_apply, LinearMap.sub_apply, LeibnizBimodule.d1_apply]
    simp only [ModifiedRotaBaxterRep.regular_lact_apply, ModifiedRotaBaxterRep.regular_ract_apply]
    have hb' : D'.μ 1 x y - D.μ 1 x y = ⁅x, Φ.ψ 1 y⁆ + ⁅Φ.ψ 1 x, y⁆ - Φ.ψ 1 ⁅x, y⁆ := by
      calc
        D'.μ 1 x y - D.μ 1 x y
            = (D'.μ 1 x y + Φ.ψ 1 ⁅x, y⁆) - Φ.ψ 1 ⁅x, y⁆ - D.μ 1 x y := by abel
        _ = (⁅x, Φ.ψ 1 y⁆ + ⁅Φ.ψ 1 x, y⁆ + D.μ 1 x y) - Φ.ψ 1 ⁅x, y⁆ - D.μ 1 x y := by
          rw [hb]
        _ = ⁅x, Φ.ψ 1 y⁆ + ⁅Φ.ψ 1 x, y⁆ - Φ.ψ 1 ⁅x, y⁆ := by abel
    rw [hb']
  · ext x
    have ho := Φ.hom_op 1 (x 0)
    simp only [sum_antidiagonal_one, Φ.ψ_zero, D'.K_zero, D.K_zero, LinearMap.id_apply] at ho
    dsimp only [FormalDeformation.infinitesimal]
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [Prod.snd_sub, hx]
    dsimp only
    rw [map_zero, neg_zero, zero_sub, neg_apply, phiMap_one_apply]
    simp only [cochain1Equiv_symm_apply, Matrix.cons_val_zero, ModifiedRotaBaxterRep.regular_opV]
    calc
      D'.K_ser 1 (x 0) - D.K_ser 1 (x 0)
          = (D'.K_ser 1 (x 0) + Φ.ψ 1 (K (x 0))) - Φ.ψ 1 (K (x 0)) - D.K_ser 1 (x 0) := by abel
      _ = (K (Φ.ψ 1 (x 0)) + D.K_ser 1 (x 0)) - Φ.ψ 1 (K (x 0)) - D.K_ser 1 (x 0) := by rw [ho]
      _ = -(Φ.ψ 1 (K (x 0)) - K (Φ.ψ 1 (x 0))) := by abel

/-- Theorem 4.5: Equivalent `1`-parameter formal deformations of `(L, K)` have the same
cohomology class in `H^2_MLeib(L, L)`. -/
theorem AreEquivalentDeformations.infinitesimalClass_eq {D D' : FormalDeformation hK}
    (heq : AreEquivalentDeformations D D') :
    D'.infinitesimalClass = D.infinitesimalClass := by
  obtain ⟨Φ⟩ := heq
  rw [FormalDeformation.infinitesimalClass, FormalDeformation.infinitesimalClass,
    mkMLeibCohomology_eq_iff]
  exact ⟨(((cochain1Equiv R L L).symm (Φ.ψ 1), 0) : MLeibCochain R L L 1),
    Φ.infinitesimal_sub_eq_coboundary.symm⟩

end FormalEquivalence

end Papers.arxiv_2211_09991
