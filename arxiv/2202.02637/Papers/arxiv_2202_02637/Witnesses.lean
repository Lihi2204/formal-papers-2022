module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637v3, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.IsmailTheorem

import Papers.arxiv_2202_02637.EliminationIdentities
import Papers.arxiv_2202_02637.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Witnesses and Source-Note Counterexamples (`arXiv:2202.02637v3`)

This module provides:

1. A self-contained algebraic Favard functional (`favardFunctional`) establishing
   `IsOrthogonalFamily` (and strict positivity over `ℚ`) for any monic three-term recurrence
   with nonzero (resp. positive) subdiagonal coefficients.
2. Joint intended-domain positive witnesses instantiating `conjecture_C1_castillo_mbouna`,
   `conjecture_C2_castillo_mbouna`, `theorem_L_castillo_mbouna`, `theorem_L_all_shifts`,
   and `structureRelation_implies_isAskeyWilsonFamily` on genuine positive-definite orthogonal
   polynomial sequences over `ℚ` (continuous `q`-Hermite and generic 4-parameter Askey–Wilson).
3. Formal counterexamples on genuine positive-definite orthogonal polynomial sequences documenting
   two source-text notes in `main.tex`:
   * `coprimeness_single_ops_counterexample` (`main.tex:217–221`): a single
     positive-definite OPS `(P_n)` can satisfy `P_2(x(s + 1/2)) = P_2(x(s - 1/2)) = 0`, so
     `D_q P_2` and `S_q P_2` need not be coprime from the single-OPS hypothesis alone.
   * `structureRelation_converse_odd_counterexample` (`main.tex:150–154`): for continuous
     big `q`-Hermite polynomials (`a = -1, b = c = d = 0`, `r = 1/2`), both `(P_n)` and
     `(D_q P_{n+1})` are positive-definite OPS, yet no polynomial `π` satisfies the `k = 1, m = 1`
     structure relation `π * D_q P_{n+1} = ∑_{j=0}^2 c_{n,j} P_{n+j}` with `c_{n,0} ≠ 0`.
4. Sharpness witnesses for Theorem 1.1 (`main.tex:130–142`):
   * `theorem_T_nondegeneracy_counterexample` (necessity of `f ≠ 0 ∨ g ≠ 0`),
   * `theorem_T_injective_counterexample` (necessity of `Function.Injective lam`),
   * `theorem_T_h_nonzero_witness` (eigenvalue shift by `h = C h₀ ≠ 0`).
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section FavardConstruction

variable {K : Type*} [Field K]

/-- Recursively defined moments `μ_n` uniquely determined by `μ_0 = 1` and
`L(monicThreeTerm α β n) = 0` for all `n ≥ 1`. -/
noncomputable def favardMoment (α β : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), (monicThreeTerm α β (n + 1)).coeff k.1 * favardMoment α β k.1

/-- The algebraic Favard moment functional associated to a monic three-term recurrence `(α, β)`. -/
noncomputable def favardFunctional (α β : ℕ → K) : K[X] →ₗ[K] K :=
  momentFunctional (favardMoment α β)

@[simp]
theorem favardMoment_zero (α β : ℕ → K) : favardMoment α β 0 = 1 := by simp [favardMoment]

theorem favardMoment_succ (α β : ℕ → K) (n : ℕ) :
    favardMoment α β (n + 1) =
      -∑ k : Fin (n + 1), (monicThreeTerm α β (n + 1)).coeff k.1 * favardMoment α β k.1 := by
  simp [favardMoment]

theorem favardFunctional_def (α β : ℕ → K) :
    favardFunctional α β = momentFunctional (favardMoment α β) := by rfl

@[simp]
theorem favardFunctional_one (α β : ℕ → K) : favardFunctional α β 1 = 1 := by
  simp [favardFunctional, momentFunctional_one]

@[simp]
theorem favardFunctional_X_pow (α β : ℕ → K) (n : ℕ) :
    favardFunctional α β (X ^ n) = favardMoment α β n := by
  simp [favardFunctional, momentFunctional_X_pow]

theorem favardFunctional_monicThreeTerm_succ (α β : ℕ → K) (n : ℕ) :
    favardFunctional α β (monicThreeTerm α β (n + 1)) = 0 := by
  rw [favardFunctional, momentFunctional_apply]
  have hdeg : (monicThreeTerm α β (n + 1)).natDegree = n + 1 :=
    natDegree_monicThreeTerm α β (n + 1)
  have hsub : (monicThreeTerm α β (n + 1)).support ⊆ Finset.range (n + 2) := by
    intro k hk
    rw [Finset.mem_range]
    have hle := le_natDegree_of_mem_supp k hk
    omega
  rw [Finset.sum_subset hsub (fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, zero_mul]),
    Finset.sum_range_succ]
  have hlc : (monicThreeTerm α β (n + 1)).coeff (n + 1) = 1 := by
    simpa [hdeg] using (monic_monicThreeTerm α β (n + 1)).coeff_natDegree
  rw [hlc, one_mul, favardMoment, ← Fin.sum_univ_eq_sum_range]
  ring

theorem favardFunctional_X_pow_mul_monicThreeTerm (α β : ℕ → K) :
    ∀ (j i : ℕ), j < i → favardFunctional α β (X ^ j * monicThreeTerm α β i) = 0 := by
  intro j
  induction j with
  | zero =>
      intro i hi
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      simpa using favardFunctional_monicThreeTerm_succ α β m
  | succ j ih =>
      intro i hi
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have hrec : X * monicThreeTerm α β (m + 1) =
          monicThreeTerm α β (m + 2) + C (α (m + 1)) * monicThreeTerm α β (m + 1) +
            C (β (m + 1)) * monicThreeTerm α β m := by
        have h := monicThreeTerm_add_two α β m
        linear_combination -h
      have hmul : X ^ (j + 1) * monicThreeTerm α β (m + 1) =
          X ^ j * monicThreeTerm α β (m + 2) +
            C (α (m + 1)) * (X ^ j * monicThreeTerm α β (m + 1)) +
            C (β (m + 1)) * (X ^ j * monicThreeTerm α β m) := by
        calc X ^ (j + 1) * monicThreeTerm α β (m + 1)
            = X ^ j * (X * monicThreeTerm α β (m + 1)) := by ring
          _ = X ^ j * (monicThreeTerm α β (m + 2) +
                C (α (m + 1)) * monicThreeTerm α β (m + 1) +
                C (β (m + 1)) * monicThreeTerm α β m) := by rw [hrec]
          _ = _ := by ring
      rw [hmul, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
        ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega),
        smul_zero, smul_zero, add_zero, add_zero]

/-- **Algebraic Favard Theorem**: any monic three-term recurrence `(α, β)` with `β n ≠ 0`
for all `n ≥ 1` is an orthogonal polynomial family with respect to `favardFunctional α β`. -/
theorem isOrthogonalFamily_favardFunctional {α β : ℕ → K} (hβ : ∀ n, 1 ≤ n → β n ≠ 0) :
    IsOrthogonalFamily (favardFunctional α β) (monicThreeTerm α β) := by
  have horth := favardFunctional_X_pow_mul_monicThreeTerm α β
  refine ⟨fun i ↦ ⟨natDegree_monicThreeTerm α β i, (monic_monicThreeTerm α β i).ne_zero⟩,
    fun i j hij ↦ pairwise_apply_mul_eq_zero_of_forall_lt_X_pow
      (fun n ↦ (natDegree_monicThreeTerm α β n).le) (fun n m hm ↦ horth m n hm) hij,
    fun n ↦ ?_⟩
  rw [apply_sq_monicThreeTerm_eq_prod (fun i j hj ↦ horth j i hj) n, favardFunctional_one, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hβ (k + 1) (by omega)

/-- Strict positivity of `favardFunctional` over `ℚ` when `β n > 0` for all `n ≥ 1`. -/
theorem favardFunctional_sq_pos {α β : ℕ → ℚ} (hβ : ∀ n, 1 ≤ n → 0 < β n) (n : ℕ) :
    0 < favardFunctional α β (monicThreeTerm α β n ^ 2) := by
  have horth := favardFunctional_X_pow_mul_monicThreeTerm α β
  rw [apply_sq_monicThreeTerm_eq_prod (fun i j hj ↦ horth j i hj) n, favardFunctional_one, one_mul]
  exact Finset.prod_pos fun k _ ↦ hβ (k + 1) (by omega)

/-- Scaling each polynomial of an orthogonal family by nonzero scalars preserves orthogonality. -/
theorem isOrthogonalFamily_scale {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {c : ℕ → K}
    (hP : IsOrthogonalFamily L P) (hc : ∀ n, c n ≠ 0) :
    IsOrthogonalFamily L (fun n ↦ C (c n) * P n) := by
  refine ⟨fun n ↦ ⟨?_, mul_ne_zero (C_ne_zero.mpr (hc n)) (hP.ne_zero n)⟩, ?_, ?_⟩
  · rw [natDegree_C_mul (hc n), hP.natDegree_eq n]
  · intro i j hij
    rw [show C (c i) * P i * (C (c j) * P j) = C (c i * c j) * (P i * P j) by
        rw [map_mul]; ring,
      ← smul_eq_C_mul, map_smul, hP.apply_mul_eq_zero hij, smul_zero]
  · intro n
    rw [mul_pow, ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero 2 (hc n)) (hP.apply_sq_ne_zero n)

end FavardConstruction

section PositiveWitnesses

private lemma half_ne_zero : (1 / 2 : ℚ) ≠ 0 := by norm_num

private lemma half_sq_pow_ne_one : ∀ m : ℕ, 1 ≤ m → ((1 / 2 : ℚ) ^ 2) ^ m ≠ 1 := by
  intro m hm
  have hlt : ((1 / 2 : ℚ) ^ 2) ^ m < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact ne_of_lt hlt

private lemma one_sub_quarter_pow_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < 1 - ((1 / 2 : ℚ) ^ 2) ^ n := by
  have hlt : ((1 / 2 : ℚ) ^ 2) ^ n < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- Positive-definite Favard orthogonality for continuous `q`-Hermite polynomials at `r = 1/2`. -/
theorem continuousQHermite_isOrthogonalFamily :
    let A : AWQuintic ℚ := ⟨1, 0, 0, 0, 0⟩
    let P : ℕ → ℚ[X] := awEigenPoly (1 / 2) A
    ∃ L : ℚ[X] →ₗ[ℚ] ℚ, IsOrthogonalFamily L P ∧ ∀ n, 0 < L (P n ^ 2) := by
  intro A P
  have hA : ∀ m : ℕ, A.a0 ≠ A.a4 * ((1 / 2 : ℚ) ^ 2) ^ m := fun _ ↦ by
    dsimp [A]; norm_num
  have hP_eq : P = monicThreeTerm (awRecB (1 / 2) A) (awRecC (1 / 2) A) :=
    funext fun n ↦ awEigenPoly_eq_monicThreeTerm half_ne_zero half_sq_pow_ne_one hA n
  have hC_pos : ∀ n, 1 ≤ n → 0 < awRecC (1 / 2) A n := by
    intro n hn
    rcases n with _ | _ | k
    · omega
    · rw [awRecC_one, AWQuintic.phiPoly_def]; dsimp only [A]; norm_num
    · have hval : awRecC (1 / 2) A (k + 2) = (1 - ((1 / 2 : ℚ) ^ 2) ^ (k + 2)) / 4 := by
        rw [awRecC_succ_succ]; dsimp only [A]; rw [AWQuintic.phiPoly_def]
        rw [show ((1 / 2 : ℚ) ^ 2) ^ (k + 2) = ((1 / 2 : ℚ) ^ 2) ^ 2 * ((1 / 2 : ℚ) ^ 2) ^ k by
          rw [← pow_add, Nat.add_comm]]
        ring
      rw [hval]
      linarith [one_sub_quarter_pow_pos (k + 2) (by omega)]
  refine ⟨favardFunctional (awRecB (1 / 2) A) (awRecC (1 / 2) A), ?_, ?_⟩
  · rw [hP_eq]
    exact isOrthogonalFamily_favardFunctional fun n hn ↦ ne_of_gt (hC_pos n hn)
  · intro n; rw [hP_eq]; exact favardFunctional_sq_pos hC_pos n

/-- Joint intended-domain witness for Conjecture 1.1, Conjecture 1.2, Theorem 1.2,
and the structure-relation corollary Eq. (3) (`π = 1`) on positive-definite
continuous `q`-Hermite polynomials over `ℚ` at `r = 1/2`. -/
theorem witness_continuousQHermite_all_main_theorems (k : ℕ) (hk : 1 ≤ k) :
    let A : AWQuintic ℚ := ⟨1, 0, 0, 0, 0⟩
    let P : ℕ → ℚ[X] := awEigenPoly (1 / 2) A
    (∃ L₁ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ P ∧
      IsOrthogonalFamily L₂ (fun n ↦ (awDeriv (1 / 2))^[k] (P (n + k))) ∧
      IsAskeyWilsonFamily (1 / 2) P ∧
      IsAskeyWilsonFamily (1 / 2) (fun n ↦ (awDeriv (1 / 2))^[k - 1] (P (n + (k - 1))))) ∧
    (∀ n : ℕ, ∃ c : Fin (2 * k + 1) → ℚ, c ⟨0, by omega⟩ ≠ 0 ∧
      (1 : ℚ[X]) * (awDeriv (1 / 2))^[k] (P (n + k)) =
        ∑ j : Fin (2 * k + 1), C (c j) * P (n + j.1)) := by
  intro A P
  have hA : ∀ m : ℕ, A.a0 ≠ A.a4 * ((1 / 2 : ℚ) ^ 2) ^ m := fun _ ↦ by
    dsimp [A]; norm_num
  have hsh : A.shift (1 / 2) (k : ℤ) = A := by
    ext <;> simp [AWQuintic.shift_def, A]
  obtain ⟨L₁, hL₁, _⟩ := continuousQHermite_isOrthogonalFamily
  have hderiv : ∀ n, (awDeriv (1 / 2))^[k] (P (n + k)) =
      C (awGammaFact (1 / 2) (n + k) / awGammaFact (1 / 2) n) * P n := fun n ↦ by
    have h := awDeriv_iterate_awEigenPoly half_ne_zero half_sq_pow_ne_one hA n k
    simpa only [hsh] using h
  have hstruct : ∀ n : ℕ, ∃ c : Fin (2 * k + 1) → ℚ, c ⟨0, by omega⟩ ≠ 0 ∧
      (1 : ℚ[X]) * (awDeriv (1 / 2))^[k] (P (n + k)) =
        ∑ j : Fin (2 * k + 1), C (c j) * P (n + j.1) := by
    intro n
    let c : Fin (2 * k + 1) → ℚ := fun j ↦
      if j.1 = 0 then awGammaFact (1 / 2) (n + k) / awGammaFact (1 / 2) n else 0
    refine ⟨c, ?_, ?_⟩
    · simp only [c, ↓reduceIte]
      exact div_ne_zero (awGammaFact_ne_zero_of_pow half_ne_zero half_sq_pow_ne_one (n + k))
        (awGammaFact_ne_zero_of_pow half_ne_zero half_sq_pow_ne_one n)
    · rw [one_mul, hderiv n, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [c]
      · intro j _ hj
        have hne : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp only [c, hne, ↓reduceIte, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hL₂ := isOrthogonalFamily_awDeriv_of_structureRelation half_ne_zero half_sq_pow_ne_one
    hL₁ hk hstruct
  exact ⟨⟨L₁, L₁.comp (LinearMap.mulLeft ℚ 1), hL₁, hL₂,
    conjecture_C2_castillo_mbouna half_ne_zero half_sq_pow_ne_one hk hL₁ hL₂,
    theorem_L_castillo_mbouna half_ne_zero half_sq_pow_ne_one hk hL₁ hL₂⟩, hstruct⟩

/-- Joint intended-domain witness for Conjecture 1.1, Conjecture 1.2, and
Theorem 1.2 on a generic 4-parameter positive-definite Askey–Wilson family over `ℚ`
with parameters `(a, b, c, d) = (1/2, 1/3, 1/5, 1/7)` and `r = 1/2`. -/
theorem witness_generic_askeyWilson_fourParam (k : ℕ) (hk : 1 ≤ k) :
    let A : AWQuintic ℚ := AWQuintic.ofRoots 1 (1 / 2) (1 / 3) (1 / 5) (1 / 7)
    let P : ℕ → ℚ[X] := awEigenPoly (1 / 2) A
    ∃ L₁ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ P ∧ (∀ n, 0 < L₁ (P n ^ 2)) ∧
      IsOrthogonalFamily L₂ (fun n ↦ (awDeriv (1 / 2))^[k] (P (n + k))) ∧
      IsAskeyWilsonFamily (1 / 2) P ∧
      IsAskeyWilsonFamily (1 / 2) (fun n ↦ (awDeriv (1 / 2))^[k - 1] (P (n + (k - 1)))) := by
  intro A P
  have hsh_ofRoots : ∀ s : ℕ, A.shift (1 / 2) (s : ℤ) =
      AWQuintic.ofRoots 1 ((1 / 2) ^ s * (1 / 2)) ((1 / 2) ^ s * (1 / 3))
        ((1 / 2) ^ s * (1 / 5)) ((1 / 2) ^ s * (1 / 7)) := fun s ↦ by
    have hz2 : (1 / 2 : ℚ) ^ (2 * (s : ℤ)) = ((1 / 2 : ℚ) ^ s) ^ 2 := by
      rw [show 2 * (s : ℤ) = ((2 * s : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul']
    have hz3 : (1 / 2 : ℚ) ^ (3 * (s : ℤ)) = ((1 / 2 : ℚ) ^ s) ^ 3 := by
      rw [show 3 * (s : ℤ) = ((3 * s : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul']
    have hz4 : (1 / 2 : ℚ) ^ (4 * (s : ℤ)) = ((1 / 2 : ℚ) ^ s) ^ 4 := by
      rw [show 4 * (s : ℤ) = ((4 * s : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul']
    ext <;> simp only [AWQuintic.shift_def, AWQuintic.ofRoots_def, A, zpow_natCast, hz2, hz3,
      hz4] <;> ring
  have hsh_nonres : ∀ s m : ℕ,
      (A.shift (1 / 2) (s : ℤ)).a0 ≠ (A.shift (1 / 2) (s : ℤ)).a4 * ((1 / 2 : ℚ) ^ 2) ^ m := by
    intro s m
    rw [hsh_ofRoots s]
    simp only [AWQuintic.ofRoots_def]
    have hpow1 : ((1 / 2 : ℚ) ^ s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow2 : (((1 / 2 : ℚ) ^ 2) ^ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ s := by positivity
    have h2 : (0 : ℚ) ≤ ((1 / 2 : ℚ) ^ 2) ^ m := by positivity
    have hle : ((1 / 2 : ℚ) ^ s) ^ 4 ≤ 1 := pow_le_one₀ h1 hpow1
    have hmul : ((1 / 2 : ℚ) ^ s) ^ 4 * ((1 / 2) ^ 2) ^ m ≤ 1 := by nlinarith
    have hrew : 1 * (((1 / 2 : ℚ) ^ s * (1 / 2)) * ((1 / 2) ^ s * (1 / 3)) *
        ((1 / 2) ^ s * (1 / 5)) * ((1 / 2) ^ s * (1 / 7))) * ((1 / 2) ^ 2) ^ m =
        (1 / 210 : ℚ) * (((1 / 2 : ℚ) ^ s) ^ 4 * ((1 / 2) ^ 2) ^ m) := by ring
    exact ne_of_gt (by rw [hrew]; linarith)
  have hrecC_pos : ∀ s n : ℕ, 1 ≤ n → 0 < awRecC (1 / 2) (A.shift (1 / 2) (s : ℤ)) n := by
    intro s n hn
    have hpow1 : (1 / 2 : ℚ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ s := by positivity
    have hden : ∀ j : ℕ, 0 < (A.shift (1 / 2) (s : ℤ)).a0 -
        (A.shift (1 / 2) (s : ℤ)).a4 * ((1 / 2 : ℚ) ^ 2) ^ j := fun j ↦ by
      rw [hsh_ofRoots s]; simp only [AWQuintic.ofRoots_def]
      have hj : ((1 / 2 : ℚ) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hj0 : (0 : ℚ) ≤ ((1 / 2 : ℚ) ^ 2) ^ j := by positivity
      have hle1 : ((1 / 2 : ℚ) ^ s) ^ 4 ≤ 1 := pow_le_one₀ h1 hpow1
      have hle : ((1 / 2 : ℚ) ^ s) ^ 4 * ((1 / 2) ^ 2) ^ j ≤ 1 := by nlinarith
      have hrew : 1 * (((1 / 2 : ℚ) ^ s * (1 / 2)) * ((1 / 2) ^ s * (1 / 3)) *
          ((1 / 2) ^ s * (1 / 5)) * ((1 / 2) ^ s * (1 / 7))) * ((1 / 2) ^ 2) ^ j =
          (1 / 210 : ℚ) * (((1 / 2 : ℚ) ^ s) ^ 4 * ((1 / 2) ^ 2) ^ j) := by ring
      rw [hrew]; linarith
    have hphi : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 0 < (A.shift (1 / 2) (s : ℤ)).phiPoly t := by
      intro t ht0 ht1
      rw [hsh_ofRoots s, AWQuintic.phiPoly_ofRoots]
      have hpair : ∀ x y : ℚ, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ y → y ≤ 1 / 2 →
          0 < 1 - ((1 / 2 : ℚ) ^ s * x) * ((1 / 2 : ℚ) ^ s * y) * t := by
        intro x y hx0 hx1 hy0 hy1
        have hxs0 : 0 ≤ (1 / 2 : ℚ) ^ s * x := mul_nonneg h1 hx0
        have hys0 : 0 ≤ (1 / 2 : ℚ) ^ s * y := mul_nonneg h1 hy0
        have hxs : (1 / 2 : ℚ) ^ s * x ≤ 1 / 2 := by nlinarith
        have hys : (1 / 2 : ℚ) ^ s * y ≤ 1 / 2 := by nlinarith
        have hxy : ((1 / 2 : ℚ) ^ s * x) * ((1 / 2 : ℚ) ^ s * y) ≤ 1 / 4 := by nlinarith
        have hxy0 : 0 ≤ ((1 / 2 : ℚ) ^ s * x) * ((1 / 2 : ℚ) ^ s * y) := mul_nonneg hxs0 hys0
        nlinarith
      have f1 := hpair (1 / 2) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have f2 := hpair (1 / 2) (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have f3 := hpair (1 / 2) (1 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have f4 := hpair (1 / 3) (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have f5 := hpair (1 / 3) (1 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have f6 := hpair (1 / 5) (1 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      positivity
    rcases n with _ | _ | j
    · omega
    · rw [awRecC_one]
      have hd0 : 0 < (A.shift (1 / 2) (s : ℤ)).a0 - (A.shift (1 / 2) (s : ℤ)).a4 := by
        simpa using hden 0
      have hd1 : 0 < (A.shift (1 / 2) (s : ℤ)).a0 -
          (A.shift (1 / 2) (s : ℤ)).a4 * (1 / 2 : ℚ) ^ 2 := by
        simpa using hden 1
      have hp1 := hphi 1 (by norm_num) (by norm_num)
      have h1q : (0 : ℚ) < 1 - (1 / 2 : ℚ) ^ 2 := by norm_num
      positivity
    · rw [awRecC_succ_succ]
      dsimp only
      have hnum1 : 0 < 1 - ((1 / 2 : ℚ) ^ 2) ^ 2 * ((1 / 2 : ℚ) ^ 2) ^ j := by
        rw [← pow_add, Nat.add_comm]; exact one_sub_quarter_pow_pos (j + 2) (by omega)
      have hnum2 := hden j
      have hphi_j : 0 < (A.shift (1 / 2) (s : ℤ)).phiPoly
          ((1 / 2 : ℚ) ^ 2 * ((1 / 2 : ℚ) ^ 2) ^ j) := by
        have hqj : ((1 / 2 : ℚ) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact hphi _ (by positivity) (by nlinarith)
      have hd1 : 0 < (A.shift (1 / 2) (s : ℤ)).a0 -
          (A.shift (1 / 2) (s : ℤ)).a4 * (1 / 2 : ℚ) ^ 2 * (((1 / 2 : ℚ) ^ 2) ^ j) ^ 2 := by
        have := hden (2 * j + 1)
        convert this using 2; ring
      have hd2 : 0 < (A.shift (1 / 2) (s : ℤ)).a0 -
          (A.shift (1 / 2) (s : ℤ)).a4 * ((1 / 2 : ℚ) ^ 2) ^ 2 * (((1 / 2 : ℚ) ^ 2) ^ j) ^ 2 := by
        have := hden (2 * j + 2)
        convert this using 2; ring
      have hd3 : 0 < (A.shift (1 / 2) (s : ℤ)).a0 -
          (A.shift (1 / 2) (s : ℤ)).a4 * ((1 / 2 : ℚ) ^ 2) ^ 3 * (((1 / 2 : ℚ) ^ 2) ^ j) ^ 2 := by
        have := hden (2 * j + 3)
        convert this using 2; ring
      positivity
  have hA_nonres : ∀ m : ℕ, A.a0 ≠ A.a4 * ((1 / 2 : ℚ) ^ 2) ^ m := by
    intro m; have := hsh_nonres 0 m; simpa [AWQuintic.shift_def] using this
  have hP_eq : P = monicThreeTerm (awRecB (1 / 2) A) (awRecC (1 / 2) A) :=
    funext fun n ↦ awEigenPoly_eq_monicThreeTerm half_ne_zero half_sq_pow_ne_one hA_nonres n
  have hC0_pos : ∀ n, 1 ≤ n → 0 < awRecC (1 / 2) A n := fun n hn ↦ by
    have := hrecC_pos 0 n hn; simpa [AWQuintic.shift_def] using this
  let L₁ := favardFunctional (awRecB (1 / 2) A) (awRecC (1 / 2) A)
  have hL₁ : IsOrthogonalFamily L₁ P := by
    rw [hP_eq]; exact isOrthogonalFamily_favardFunctional fun n hn ↦ ne_of_gt (hC0_pos n hn)
  have hL₁_pos : ∀ n, 0 < L₁ (P n ^ 2) := fun n ↦ by
    rw [hP_eq]; exact favardFunctional_sq_pos hC0_pos n
  let Ak := A.shift (1 / 2) (k : ℤ)
  let L₂ := favardFunctional (awRecB (1 / 2) Ak) (awRecC (1 / 2) Ak)
  have hQ_base : IsOrthogonalFamily L₂ (awEigenPoly (1 / 2) Ak) := by
    have heq : awEigenPoly (1 / 2) Ak = monicThreeTerm (awRecB (1 / 2) Ak) (awRecC (1 / 2) Ak) :=
      funext fun n ↦ awEigenPoly_eq_monicThreeTerm half_ne_zero half_sq_pow_ne_one
        (hsh_nonres k) n
    rw [heq]
    exact isOrthogonalFamily_favardFunctional fun n hn ↦ ne_of_gt (hrecC_pos k n hn)
  have hL₂ : IsOrthogonalFamily L₂ (fun n ↦ (awDeriv (1 / 2))^[k] (P (n + k))) := by
    have hfun : (fun n ↦ (awDeriv (1 / 2))^[k] (P (n + k))) =
        fun n ↦ C (awGammaFact (1 / 2) (n + k) / awGammaFact (1 / 2) n) *
          awEigenPoly (1 / 2) Ak n :=
      funext fun n ↦ awDeriv_iterate_awEigenPoly half_ne_zero half_sq_pow_ne_one hA_nonres n k
    rw [hfun]
    exact isOrthogonalFamily_scale hQ_base fun n ↦
      div_ne_zero (awGammaFact_ne_zero_of_pow half_ne_zero half_sq_pow_ne_one (n + k))
        (awGammaFact_ne_zero_of_pow half_ne_zero half_sq_pow_ne_one n)
  exact ⟨L₁, L₂, hL₁, hL₁_pos, hL₂,
    conjecture_C2_castillo_mbouna half_ne_zero half_sq_pow_ne_one hk hL₁ hL₂,
    theorem_L_castillo_mbouna half_ne_zero half_sq_pow_ne_one hk hL₁ hL₂⟩

/-- Joint intended-domain witness for `structureRelation_converse_even` and
`structureRelation_iff_even` on the generic 4-parameter positive-definite Askey–Wilson family
with `(a, b, c, d) = (1/2, 1/3, 1/5, 1/7)` and `r = 1/2` (`k = 2 * s`, `s ≥ 1`). -/
theorem witness_structureRelation_even_fourParam (s : ℕ) (hs : 1 ≤ s) :
    let A : AWQuintic ℚ := AWQuintic.ofRoots 1 (1 / 2) (1 / 3) (1 / 5) (1 / 7)
    let P : ℕ → ℚ[X] := awEigenPoly (1 / 2) A
    ∃ π : ℚ[X], π ≠ 0 ∧ π.natDegree ≤ 4 * s ∧ ∀ n : ℕ,
      ∃ c : Fin (2 * (2 * s) + 1) → ℚ, c ⟨0, by omega⟩ ≠ 0 ∧
        π * (awDeriv (1 / 2))^[2 * s] (P (n + 2 * s)) =
          ∑ j : Fin (2 * (2 * s) + 1), C (c j) * P (n + j.1) := by
  obtain ⟨L₁, L₂, hL₁, _, hL₂, _, _⟩ := witness_generic_askeyWilson_fourParam (2 * s) (by omega)
  exact structureRelation_converse_even half_ne_zero half_sq_pow_ne_one hL₁ hs hL₂

end PositiveWitnesses

section SourceNoteCounterexamples

/-- Diagonal three-term recurrence sequence for the single-OPS coprimeness counterexample. -/
def singleOpsCounterexampleB : ℕ → ℚ
  | 0 => 85 / 32
  | 1 => 85 / 32
  | _ => 0

theorem singleOpsCounterexampleB_def (n : ℕ) :
    singleOpsCounterexampleB n = if n ≤ 1 then 85 / 32 else 0 := by
  rcases n with _ | _ | n <;> rfl

/-- Subdiagonal three-term recurrence sequence for the single-OPS coprimeness counterexample
(strictly positive for all `n ≥ 1`). -/
def singleOpsCounterexampleC : ℕ → ℚ
  | 0 => 0
  | 1 => 2025 / 1024
  | _ => 1

theorem singleOpsCounterexampleC_def (n : ℕ) :
    singleOpsCounterexampleC n = if n = 0 then 0 else if n = 1 then 2025 / 1024 else 1 := by
  rcases n with _ | _ | n <;> rfl

/-- **Single-OPS coprimeness counterexample (`main.tex:217–221`)**:
The paper asserts that for an orthogonal polynomial sequence `(P_n)`, the simultaneous vanishing
`P_n(x(s₁ + 1/2)) = P_n(x(s₁ - 1/2)) = 0` is impossible. This fails for a single positive-definite
orthogonal polynomial sequence: over `ℚ` with `r = 1/2`, the positive-definite monic OPS
`P = monicThreeTerm singleOpsCounterexampleB singleOpsCounterexampleC` has
`P 2 = (X - C (awCoord (1/2))) * (X - C (awCoord (1/8)))`, so both `D_q P_2` and `S_q P_2` vanish
at `awCoord (1/4)` and are not coprime. (The paper's conclusion is repaired unconditionally in
`Elimination.isCoprime_awDeriv_awAvg_monicAWDerivSeq` by using both coupled recurrences.) -/
theorem coprimeness_single_ops_counterexample :
    let P : ℕ → ℚ[X] := monicThreeTerm singleOpsCounterexampleB singleOpsCounterexampleC
    let L : ℚ[X] →ₗ[ℚ] ℚ := favardFunctional singleOpsCounterexampleB singleOpsCounterexampleC
    IsOrthogonalFamily L P ∧
    (∀ n, 0 < L (P n ^ 2)) ∧
    (P 2).eval (awCoord ((1 / 2 : ℚ) * (1 / 4))) = 0 ∧
    (P 2).eval (awCoord ((1 / 2 : ℚ)⁻¹ * (1 / 4))) = 0 ∧
    (awDeriv (1 / 2 : ℚ) (P 2)).eval (awCoord (1 / 4 : ℚ)) = 0 ∧
    (awAvg (1 / 2 : ℚ) (P 2)).eval (awCoord (1 / 4 : ℚ)) = 0 ∧
    ¬ IsCoprime (awDeriv (1 / 2 : ℚ) (P 2)) (awAvg (1 / 2 : ℚ) (P 2)) := by
  intro P L
  have hC_pos : ∀ n, 1 ≤ n → 0 < singleOpsCounterexampleC n := by
    intro n hn
    rcases n with _ | _ | k
    · omega
    · simp [singleOpsCounterexampleC]
    · simp [singleOpsCounterexampleC]
  have hP2_eq : P 2 = (X - C (awCoord (1 / 2 : ℚ))) * (X - C (awCoord (1 / 8 : ℚ))) := by
    dsimp only [P]
    rw [monicThreeTerm_add_two, monicThreeTerm_one, monicThreeTerm_zero]
    simp only [singleOpsCounterexampleB, singleOpsCounterexampleC, awCoord_def]
    norm_num
    have hC1 : C (5 / 4 : ℚ) * C (65 / 16 : ℚ) = C (325 / 64 : ℚ) := by rw [← map_mul]; norm_num
    have hC2 : C (85 / 32 : ℚ) * C (85 / 32 : ℚ) - C (2025 / 1024 : ℚ) = C (325 / 64 : ℚ) := by
      rw [← map_mul, ← map_sub]; norm_num
    have hC3 : C (5 / 4 : ℚ) + C (65 / 16 : ℚ) = C (85 / 32 : ℚ) + C (85 / 32 : ℚ) := by
      rw [← map_add, ← map_add]; norm_num
    linear_combination -hC1 + hC2 + X * hC3
  have hval1 : (P 2).eval (awCoord ((1 / 2 : ℚ) * (1 / 4))) = 0 := by
    rw [hP2_eq, show (1 / 2 : ℚ) * (1 / 4) = 1 / 8 by norm_num]
    simp
  have hval2 : (P 2).eval (awCoord ((1 / 2 : ℚ)⁻¹ * (1 / 4))) = 0 := by
    rw [hP2_eq, show (1 / 2 : ℚ)⁻¹ * (1 / 4) = 1 / 2 by norm_num]
    simp
  have hD : (awDeriv (1 / 2 : ℚ) (P 2)).eval (awCoord (1 / 4 : ℚ)) = 0 := by
    have hne : awCoord ((1 / 2 : ℚ) * (1 / 4)) ≠ awCoord ((1 / 2 : ℚ)⁻¹ * (1 / 4)) := by
      simp only [awCoord_def]; norm_num
    rw [eval_awDeriv_awCoord half_ne_zero (by norm_num) (by norm_num) hne, hval1, hval2]
    norm_num
  have hS : (awAvg (1 / 2 : ℚ) (P 2)).eval (awCoord (1 / 4 : ℚ)) = 0 := by
    rw [eval_awAvg_awCoord half_ne_zero (by norm_num), hval1, hval2]
    norm_num
  refine ⟨isOrthogonalFamily_favardFunctional fun n hn ↦ ne_of_gt (hC_pos n hn),
    favardFunctional_sq_pos hC_pos, hval1, hval2, hD, hS, ?_⟩
  rintro ⟨u, v, huv⟩
  have hev := congrArg (·.eval (awCoord (1 / 4 : ℚ))) huv
  simp only [eval_add, eval_mul, eval_one, hD, hS, mul_zero, add_zero] at hev
  exact zero_ne_one hev

/-- **Structure-relation converse counterexample (`main.tex:150–154`)**:
The paper claims that an OPS `(p_n)` is Askey–Wilson "if and only if" it satisfies the structure
relation Eq. (3) (`π * D_q^k p_{n+k} = ∑_{j=0}^{2m} c_{n,j} p_{n+j}`, `c_{n,0} ≠ 0`).
The `m = k` converse fails for odd `k`: for the continuous big `q`-Hermite family
`A = AWQuintic.ofRoots 1 (-1) 0 0 0` at `r = 1/2`, both `(P_n)` and `(D_q P_{n+1})` are
positive-definite orthogonal polynomial sequences (and `(P_n)` is an Askey–Wilson family),
yet no polynomial `π : ℚ[X]` satisfies Eq. (3) for `k = 1, m = 1`. -/
theorem structureRelation_converse_odd_counterexample :
    let A : AWQuintic ℚ := AWQuintic.ofRoots 1 (-1) 0 0 0
    let P : ℕ → ℚ[X] := awEigenPoly (1 / 2) A
    (∃ L₁ : ℚ[X] →ₗ[ℚ] ℚ, IsOrthogonalFamily L₁ P ∧ ∀ n, 0 < L₁ (P n ^ 2)) ∧
    (∃ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₂ (fun n ↦ awDeriv (1 / 2) (P (n + 1))) ∧
      ∀ n, 0 < L₂ (awDeriv (1 / 2) (P (n + 1)) ^ 2)) ∧
    IsAskeyWilsonFamily (1 / 2) P ∧
    ¬ ∃ π : ℚ[X], ∀ n : ℕ, ∃ c : Fin 3 → ℚ, c ⟨0, by omega⟩ ≠ 0 ∧
      π * awDeriv (1 / 2) (P (n + 1)) = ∑ j : Fin 3, C (c j) * P (n + j.1) := by
  intro A P
  have hA_eq : A = ⟨1, -1, 0, 0, 0⟩ := by ext <;> simp [AWQuintic.ofRoots_def, A]
  have hA_nonres : ∀ m : ℕ, A.a0 ≠ A.a4 * ((1 / 2 : ℚ) ^ 2) ^ m := fun _ ↦ by
    rw [hA_eq]; norm_num
  let A1 : AWQuintic ℚ := A.shift (1 / 2) 1
  have hA1_eq : A1 = ⟨1, -(1 / 2), 0, 0, 0⟩ := by
    ext <;> simp [AWQuintic.shift_def, hA_eq, A1]
  have hA1_nonres : ∀ m : ℕ, A1.a0 ≠ A1.a4 * ((1 / 2 : ℚ) ^ 2) ^ m := fun _ ↦ by
    rw [hA1_eq]; norm_num
  have hB_val : ∀ n, awRecB (1 / 2) A n = -((1 / 2 : ℚ) ^ 2) ^ n / 2 := by
    intro n; cases n with
    | zero => rw [awRecB_zero, hA_eq]; norm_num
    | succ m => rw [awRecB_succ, hA_eq]; dsimp only; rw [pow_succ]; ring
  have hC_val : ∀ n, 1 ≤ n → awRecC (1 / 2) A n = (1 - ((1 / 2 : ℚ) ^ 2) ^ n) / 4 := by
    intro n hn; rcases n with _ | _ | k
    · omega
    · rw [awRecC_one, hA_eq, AWQuintic.phiPoly_def]; norm_num
    · rw [awRecC_succ_succ, hA_eq]; dsimp only; rw [AWQuintic.phiPoly_def]
      rw [show ((1 / 2 : ℚ) ^ 2) ^ (k + 2) = ((1 / 2 : ℚ) ^ 2) ^ 2 * ((1 / 2 : ℚ) ^ 2) ^ k by
        rw [← pow_add, Nat.add_comm]]
      ring
  have hC_pos : ∀ n, 1 ≤ n → 0 < awRecC (1 / 2) A n := fun n hn ↦ by
    rw [hC_val n hn]; linarith [one_sub_quarter_pow_pos n hn]
  have hB1_val : ∀ n, awRecB (1 / 2) A1 n = -((1 / 2 : ℚ) ^ 2) ^ n / 4 := by
    intro n; cases n with
    | zero => rw [awRecB_zero, hA1_eq]; norm_num
    | succ m => rw [awRecB_succ, hA1_eq]; dsimp only; rw [pow_succ]; ring
  have hC1_val : ∀ n, 1 ≤ n → awRecC (1 / 2) A1 n = (1 - ((1 / 2 : ℚ) ^ 2) ^ n) / 4 := by
    intro n hn; rcases n with _ | _ | k
    · omega
    · rw [awRecC_one, hA1_eq, AWQuintic.phiPoly_def]; norm_num
    · rw [awRecC_succ_succ, hA1_eq]; dsimp only; rw [AWQuintic.phiPoly_def]
      rw [show ((1 / 2 : ℚ) ^ 2) ^ (k + 2) = ((1 / 2 : ℚ) ^ 2) ^ 2 * ((1 / 2 : ℚ) ^ 2) ^ k by
        rw [← pow_add, Nat.add_comm]]
      ring
  have hC1_pos : ∀ n, 1 ≤ n → 0 < awRecC (1 / 2) A1 n := fun n hn ↦ by
    rw [hC1_val n hn]; linarith [one_sub_quarter_pow_pos n hn]
  have hP_eq : P = monicThreeTerm (awRecB (1 / 2) A) (awRecC (1 / 2) A) :=
    funext fun n ↦ awEigenPoly_eq_monicThreeTerm half_ne_zero half_sq_pow_ne_one hA_nonres n
  let Q : ℕ → ℚ[X] := awEigenPoly (1 / 2) A1
  have hQ_eq : Q = monicThreeTerm (awRecB (1 / 2) A1) (awRecC (1 / 2) A1) :=
    funext fun n ↦ awEigenPoly_eq_monicThreeTerm half_ne_zero half_sq_pow_ne_one hA1_nonres n
  let L₁ := favardFunctional (awRecB (1 / 2) A) (awRecC (1 / 2) A)
  have hL₁ : IsOrthogonalFamily L₁ P := by
    rw [hP_eq]; exact isOrthogonalFamily_favardFunctional fun n hn ↦ ne_of_gt (hC_pos n hn)
  have hL₁_pos : ∀ n, 0 < L₁ (P n ^ 2) := fun n ↦ by
    rw [hP_eq]; exact favardFunctional_sq_pos hC_pos n
  let L₂ := favardFunctional (awRecB (1 / 2) A1) (awRecC (1 / 2) A1)
  have hL₂_base : IsOrthogonalFamily L₂ Q := by
    rw [hQ_eq]; exact isOrthogonalFamily_favardFunctional fun n hn ↦ ne_of_gt (hC1_pos n hn)
  have hDP : ∀ n, awDeriv (1 / 2) (P (n + 1)) = C (awGamma (1 / 2) (n + 1)) * Q n :=
    fun n ↦ awDeriv_awEigenPoly half_ne_zero half_sq_pow_ne_one hA_nonres n
  have hL₂ : IsOrthogonalFamily L₂ (fun n ↦ awDeriv (1 / 2) (P (n + 1))) := by
    have hfun : (fun n ↦ awDeriv (1 / 2) (P (n + 1))) =
        fun n ↦ C (awGamma (1 / 2) (n + 1)) * Q n := funext hDP
    rw [hfun]
    exact isOrthogonalFamily_scale hL₂_base fun n ↦
      awGamma_ne_zero_of_pow half_ne_zero half_sq_pow_ne_one (by omega)
  have hL₂_pos : ∀ n, 0 < L₂ (awDeriv (1 / 2) (P (n + 1)) ^ 2) := fun n ↦ by
    rw [hDP n, mul_pow, ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul, hQ_eq]
    have hγ := awGamma_ne_zero_of_pow half_ne_zero half_sq_pow_ne_one (m := n + 1) (by omega)
    exact mul_pos (sq_pos_of_ne_zero hγ) (favardFunctional_sq_pos hC1_pos n)
  refine ⟨⟨L₁, hL₁, hL₁_pos⟩, ⟨L₂, hL₂, hL₂_pos⟩,
    conjecture_C1_castillo_mbouna half_ne_zero half_sq_pow_ne_one hL₁ hL₂, ?_⟩
  -- Explicit moments `μ 0 .. μ 5` of `L₁` and polynomials `Q 1, Q 2, Q 3`.
  rintro ⟨π, hπ⟩
  -- From `n = 0`: `π.natDegree ≤ 2` and `L₁ π ≠ 0`.
  obtain ⟨c0, hc0_ne, h0⟩ := hπ 0
  have hDP0 : awDeriv (1 / 2) (P 1) = 1 := by
    rw [hDP 0, awGamma_one half_ne_zero (by norm_num), map_one, one_mul,
      show Q 0 = 1 from awEigenPoly_zero _ _]
  rw [hDP0, mul_one] at h0
  have hπ_deg : π.natDegree ≤ 2 := by
    rw [h0]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (natDegree_C_mul_le _ _).trans (by rw [hL₁.natDegree_eq (0 + j.1)]; omega)
  have hL₁_P_zero : ∀ m, 1 ≤ m → L₁ (P m) = 0 := fun m hm ↦ by
    have := hL₁.apply_mul_eq_zero (i := 0) (j := m) (by omega)
    simpa [show P 0 = 1 from awEigenPoly_zero _ _] using this
  have hL₁_π_ne : L₁ π ≠ 0 := by
    rw [h0, map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [Nat.add_zero, show P 0 = 1 from awEigenPoly_zero _ _, ← smul_eq_C_mul, map_smul,
        smul_eq_mul, favardFunctional_one, mul_one]
      exact hc0_ne
    · intro j _ hj
      have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      rw [← smul_eq_C_mul, map_smul, hL₁_P_zero (0 + j.1) (by omega), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Write `π = C a0 + C a1 * X + C a2 * X ^ 2`.
  set a0 := π.coeff 0; set a1 := π.coeff 1; set a2 := π.coeff 2
  have hπ_expand : π = C a0 + C a1 * X + C a2 * X ^ 2 := by
    ext k; rcases k with _ | _ | _ | k
    · simp [a0]
    · simp [a1]
    · simp [a2]
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : π.natDegree < k + 3)]
  -- For `n = 1, 2, 3`, `L₁ (π * Q n) = 0`.
  have hL₁_Q_zero : ∀ n, 1 ≤ n → L₁ (π * Q n) = 0 := by
    intro n hn
    obtain ⟨cn, _, hn_eq⟩ := hπ n
    have h1 : L₁ (π * awDeriv (1 / 2) (P (n + 1))) = 0 := by
      rw [hn_eq, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, hL₁_P_zero (n + j.1) (by omega), smul_zero]
    rw [hDP n, show π * (C (awGamma (1 / 2) (n + 1)) * Q n) =
        C (awGamma (1 / 2) (n + 1)) * (π * Q n) by ring,
      ← smul_eq_C_mul, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left
      (awGamma_ne_zero_of_pow half_ne_zero half_sq_pow_ne_one (by omega))
  -- Compute explicit moments `μ k = L₁ (X ^ k)` for `k = 0..5` via `L₁ (X^j * P i) = 0`.
  let μ : ℕ → ℚ := fun k ↦ L₁ (X ^ k)
  have hμ0 : μ 0 = 1 := by simp [μ, L₁]
  have hL_step : ∀ n, P (n + 2) =
      (X - C (awRecB (1 / 2) A (n + 1))) * P (n + 1) -
        C (awRecC (1 / 2) A (n + 1)) * P n := fun n ↦ by
    rw [hP_eq]; exact monicThreeTerm_add_two _ _ n
  have hP0_eq : P 0 = 1 := awEigenPoly_zero _ _
  have hP1_eq : P 1 = X + C (1 / 2) := by
    rw [hP_eq, monicThreeTerm_one, hB_val 0]; norm_num
  have hP2_eq : P 2 = X ^ 2 + C (5 / 8) * X - C (1 / 8) := by
    rw [hL_step 0, hP1_eq, hP0_eq, hB_val 1, hC_val 1 le_rfl]
    norm_num
    rw [show (X + C (1 / 8 : ℚ)) * (X + C (1 / 2)) - C (3 / 16) =
        X ^ 2 + (C (1 / 8) + C (1 / 2)) * X + (C (1 / 8) * C (1 / 2) - C (3 / 16)) by ring]
    simp only [← C_mul, ← C_add, ← C_sub]
    norm_num; ring
  have hP3_eq : P 3 = X ^ 3 + C (21 / 32) * X ^ 2 - C (87 / 256) * X - C (31 / 256) := by
    rw [hL_step 1, hP2_eq, hP1_eq, hB_val 2, hC_val 2 (by omega)]
    norm_num
    rw [show (X + C (1 / 32 : ℚ)) * (X ^ 2 + C (5 / 8) * X - C (1 / 8)) -
          C (15 / 64) * (X + C (1 / 2)) =
        X ^ 3 + (C (1 / 32) + C (5 / 8)) * X ^ 2 +
          (C (1 / 32) * C (5 / 8) - C (1 / 8) - C (15 / 64)) * X +
          (-C (1 / 32) * C (1 / 8) - C (15 / 64) * C (1 / 2)) by ring]
    simp only [← C_mul, ← C_add, ← C_sub, ← C_neg]
    norm_num; ring
  have hμ1 : μ 1 = -(1 / 2) := by
    have h := hL₁_P_zero 1 le_rfl
    rw [hP1_eq, map_add, show L₁ (C (1 / 2)) = 1 / 2 * L₁ 1 by
      rw [← mul_one (C (1 / 2 : ℚ)), ← smul_eq_C_mul, map_smul, smul_eq_mul],
      favardFunctional_one] at h
    have hX : L₁ X = μ 1 := by simp [μ]
    linarith
  have hμ2 : μ 2 = 7 / 16 := by
    have h := hL₁_P_zero 2 (by omega)
    rw [hP2_eq, map_sub, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      show L₁ (C (1 / 8)) = 1 / 8 * L₁ 1 by
        rw [← mul_one (C (1 / 8 : ℚ)), ← smul_eq_C_mul, map_smul, smul_eq_mul],
      favardFunctional_one] at h
    have hX : L₁ X = μ 1 := by simp [μ]
    have hX2 : L₁ (X ^ 2) = μ 2 := rfl
    linarith
  have hμ3 : μ 3 = -(43 / 128) := by
    have h := hL₁_P_zero 3 (by omega)
    rw [hP3_eq, map_sub, map_sub, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show L₁ (C (31 / 256)) = 31 / 256 * L₁ 1 by
        rw [← mul_one (C (31 / 256 : ℚ)), ← smul_eq_C_mul, map_smul, smul_eq_mul],
      favardFunctional_one] at h
    have hX : L₁ X = μ 1 := by simp [μ]
    have hX2 : L₁ (X ^ 2) = μ 2 := rfl
    have hX3 : L₁ (X ^ 3) = μ 3 := rfl
    linarith
  have hμ4 : μ 4 = 79 / 256 := by
    have h := favardFunctional_X_pow_mul_monicThreeTerm (awRecB (1 / 2) A) (awRecC (1 / 2) A)
      1 3 (by omega)
    rw [← hP_eq] at h
    change L₁ (X ^ 1 * P 3) = 0 at h
    rw [pow_one, hP3_eq,
      show X * (X ^ 3 + C (21 / 32 : ℚ) * X ^ 2 - C (87 / 256) * X - C (31 / 256)) =
        X ^ 4 + C (21 / 32) * X ^ 3 - C (87 / 256) * X ^ 2 - C (31 / 256) * X by ring,
      map_sub, map_sub, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    have hX : L₁ X = μ 1 := by simp [μ]
    have hX2 : L₁ (X ^ 2) = μ 2 := rfl
    have hX3 : L₁ (X ^ 3) = μ 3 := rfl
    have hX4 : L₁ (X ^ 4) = μ 4 := rfl
    linarith
  have hμ5 : μ 5 = -(8641 / 32768) := by
    have h := favardFunctional_X_pow_mul_monicThreeTerm (awRecB (1 / 2) A) (awRecC (1 / 2) A)
      2 3 (by omega)
    rw [← hP_eq] at h
    change L₁ (X ^ 2 * P 3) = 0 at h
    rw [hP3_eq,
      show X ^ 2 * (X ^ 3 + C (21 / 32 : ℚ) * X ^ 2 - C (87 / 256) * X - C (31 / 256)) =
        X ^ 5 + C (21 / 32) * X ^ 4 - C (87 / 256) * X ^ 3 - C (31 / 256) * X ^ 2 by ring,
      map_sub, map_sub, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    have hX2 : L₁ (X ^ 2) = μ 2 := rfl
    have hX3 : L₁ (X ^ 3) = μ 3 := rfl
    have hX4 : L₁ (X ^ 4) = μ 4 := rfl
    have hX5 : L₁ (X ^ 5) = μ 5 := rfl
    linarith
  -- Compute explicit `Q 1, Q 2, Q 3`.
  have hQ_step : ∀ n, Q (n + 2) =
      (X - C (awRecB (1 / 2) A1 (n + 1))) * Q (n + 1) -
        C (awRecC (1 / 2) A1 (n + 1)) * Q n := fun n ↦ by
    rw [hQ_eq]; exact monicThreeTerm_add_two _ _ n
  have hQ0_eq : Q 0 = 1 := awEigenPoly_zero _ _
  have hQ1_eq : Q 1 = X + C (1 / 4) := by
    rw [hQ_eq, monicThreeTerm_one, hB1_val 0]; norm_num
  have hQ2_eq : Q 2 = X ^ 2 + C (5 / 16) * X - C (11 / 64) := by
    rw [hQ_step 0, hQ1_eq, hQ0_eq, hB1_val 1, hC1_val 1 le_rfl]
    norm_num
    rw [show (X + C (1 / 16 : ℚ)) * (X + C (1 / 4)) - C (3 / 16) =
        X ^ 2 + (C (1 / 16) + C (1 / 4)) * X + (C (1 / 16) * C (1 / 4) - C (3 / 16)) by ring]
    simp only [← C_mul, ← C_add, ← C_sub]
    norm_num; ring
  have hQ3_eq : Q 3 = X ^ 3 + C (21 / 64) * X ^ 2 - C (411 / 1024) * X - C (251 / 4096) := by
    rw [hQ_step 1, hQ2_eq, hQ1_eq, hB1_val 2, hC1_val 2 (by omega)]
    norm_num
    rw [show (X + C (1 / 64 : ℚ)) * (X ^ 2 + C (5 / 16) * X - C (11 / 64)) -
          C (15 / 64) * (X + C (1 / 4)) =
        X ^ 3 + (C (1 / 64) + C (5 / 16)) * X ^ 2 +
          (C (1 / 64) * C (5 / 16) - C (11 / 64) - C (15 / 64)) * X +
          (-C (1 / 64) * C (11 / 64) - C (15 / 64) * C (1 / 4)) by ring]
    simp only [← C_mul, ← C_add, ← C_sub, ← C_neg]
    norm_num; ring
  -- Evaluate the 3×3 homogeneous system `L₁ (π * Q n) = 0` for `n = 1, 2, 3`.
  have heq1 : -(1 / 4 : ℚ) * a0 + 5 / 16 * a1 - 29 / 128 * a2 = 0 := by
    have h := hL₁_Q_zero 1 le_rfl
    rw [hπ_expand, hQ1_eq] at h
    have hexp : (C a0 + C a1 * X + C a2 * X ^ 2) * (X + C (1 / 4)) =
        C (1 / 4 * a0) * 1 + C (a0 + 1 / 4 * a1) * X + C (a1 + 1 / 4 * a2) * X ^ 2 +
          C a2 * X ^ 3 := by
      simp only [map_add, map_mul]; ring
    rw [hexp, map_add, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul,
      ← smul_eq_C_mul, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, favardFunctional_one] at h
    have hX : L₁ X = μ 1 := by simp [μ]
    have hX2 : L₁ (X ^ 2) = μ 2 := rfl
    have hX3 : L₁ (X ^ 3) = μ 3 := rfl
    rw [hX, hX2, hX3, hμ1, hμ2, hμ3] at h
    linarith
  have heq2 : 7 / 64 * a0 - 29 / 256 * a1 + 263 / 2048 * a2 = 0 := by
    have h := hL₁_Q_zero 2 (by omega)
    rw [hπ_expand, hQ2_eq] at h
    have hexp : (C a0 + C a1 * X + C a2 * X ^ 2) * (X ^ 2 + C (5 / 16) * X - C (11 / 64)) =
        C (-(11 / 64) * a0) * 1 + C (5 / 16 * a0 - 11 / 64 * a1) * X +
          C (a0 + 5 / 16 * a1 - 11 / 64 * a2) * X ^ 2 +
          C (a1 + 5 / 16 * a2) * X ^ 3 + C a2 * X ^ 4 := by
      simp only [map_add, map_sub, map_mul, map_neg]; ring
    rw [hexp, map_add, map_add, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
      ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, map_smul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      favardFunctional_one] at h
    have hX : L₁ X = μ 1 := by simp [μ]
    have hX2 : L₁ (X ^ 2) = μ 2 := rfl
    have hX3 : L₁ (X ^ 3) = μ 3 := rfl
    have hX4 : L₁ (X ^ 4) = μ 4 := rfl
    rw [hX, hX2, hX3, hX4, hμ1, hμ2, hμ3, hμ4] at h
    linarith
  have heq3 : -(217 / 4096 : ℚ) * a0 + 875 / 16384 * a1 - 7133 / 131072 * a2 = 0 := by
    have h := hL₁_Q_zero 3 (by omega)
    rw [hπ_expand, hQ3_eq] at h
    have hexp : (C a0 + C a1 * X + C a2 * X ^ 2) *
        (X ^ 3 + C (21 / 64) * X ^ 2 - C (411 / 1024) * X - C (251 / 4096)) =
        C (-(251 / 4096) * a0) * 1 + C (-(411 / 1024) * a0 - 251 / 4096 * a1) * X +
          C (21 / 64 * a0 - 411 / 1024 * a1 - 251 / 4096 * a2) * X ^ 2 +
          C (a0 + 21 / 64 * a1 - 411 / 1024 * a2) * X ^ 3 +
          C (a1 + 21 / 64 * a2) * X ^ 4 + C a2 * X ^ 5 := by
      simp only [map_add, map_sub, map_mul, map_neg]; ring
    rw [hexp, map_add, map_add, map_add, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
      ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      favardFunctional_one] at h
    have hX : L₁ X = μ 1 := by simp [μ]
    have hX2 : L₁ (X ^ 2) = μ 2 := rfl
    have hX3 : L₁ (X ^ 3) = μ 3 := rfl
    have hX4 : L₁ (X ^ 4) = μ 4 := rfl
    have hX5 : L₁ (X ^ 5) = μ 5 := rfl
    rw [hX, hX2, hX3, hX4, hX5, hμ1, hμ2, hμ3, hμ4, hμ5] at h
    linarith
  -- The 3×3 determinant is `-945 / 16777216 ≠ 0`, forcing `a0 = a1 = a2 = 0` and `π = 0`.
  have ha0 : a0 = 0 := by linarith
  have ha1 : a1 = 0 := by linarith
  have ha2 : a2 = 0 := by linarith
  have hπ0 : π = 0 := by rw [hπ_expand, ha0, ha1, ha2]; simp
  exact hL₁_π_ne (by rw [hπ0, map_zero])

end SourceNoteCounterexamples

section TheoremTSharpness

/-- **Sharpness of Theorem 1.1 (`f ≠ 0 ∨ g ≠ 0`, `main.tex:130–142`)**:
Without the non-degeneracy hypothesis `f ≠ 0 ∨ g ≠ 0`, the trivial operator equation
(`f = g = h = 0`, `λ_n = 0`) admits `P n = X ^ n` as a degree-graded solution, which is never
an Askey–Wilson family when `r ≠ 0` and `(r ^ 2) ^ m ≠ 1` (`m ≥ 1`). -/
theorem theorem_T_nondegeneracy_counterexample {K : Type*} [Field K] [CharZero K]
    {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) :
    let P : ℕ → K[X] := fun n ↦ X ^ n
    (∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) ∧
    (∀ n : ℕ, (0 : K[X]) * awDeriv r (awDeriv r (P n)) +
      (0 : K[X]) * awAvg r (awDeriv r (P n)) + (0 : K[X]) * P n = C (0 : K) * P n) ∧
    ¬ IsAskeyWilsonFamily r P := by
  intro P
  refine ⟨fun n ↦ ⟨natDegree_X_pow n, (monic_X_pow n).ne_zero⟩, fun n ↦ by simp, ?_⟩
  rintro ⟨A, hA04, hAnr, hP⟩
  have hEP : ∀ n : ℕ, awEigenPoly r A n = X ^ n := by
    intro n
    obtain ⟨c, _, hcn⟩ := hP n
    have hlc : (1 : K) = c := by
      have h := congrArg (·.coeff n) hcn
      have hco := (monic_awEigenPoly r A n).coeff_natDegree
      rw [natDegree_awEigenPoly] at hco
      rwa [coeff_X_pow_self, coeff_C_mul, hco, mul_one] at h
    rw [← hlc, map_one, one_mul] at hcn
    exact hcn.symm
  have hrecC_zero : ∀ m : ℕ, awRecC r A (m + 1) = 0 := by
    intro m
    have hrec := congrArg (·.coeff m)
      (awEigenPoly_threeTerm hr0 hr_pow hAnr (n := m + 1) (by omega))
    simp only [hEP, Nat.add_sub_cancel] at hrec
    have hm1 : m ≠ m + 1 := by omega
    have hm2 : m ≠ m + 2 := by omega
    simpa [← pow_succ', hm1, hm2] using hrec.symm
  have hphi : ∀ t : ℕ, A.phiPoly ((r ^ 2) ^ t) = 0 := by
    intro t
    cases t with
    | zero =>
        have h1 := hrecC_zero 0
        rw [awRecC_one] at h1
        have h1q : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hr_pow 1 le_rfl))
        have hd0 : 4 * (A.a0 - A.a4) ^ 2 * (A.a0 - A.a4 * r ^ 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr
            (by simpa using hAnr 0)))) (sub_ne_zero.mpr (by simpa using hAnr 1))
        have hnum := (div_eq_zero_iff.mp h1).resolve_right hd0
        simpa using (mul_eq_zero.mp hnum).resolve_left h1q
    | succ k =>
        have hk := hrecC_zero (k + 1)
        rw [awRecC_succ_succ] at hk
        set q := r ^ 2
        set u := q ^ k
        have h1q : 1 - q ^ 2 * u ≠ 0 := by
          rw [show q ^ 2 * u = q ^ (k + 2) by dsimp [u]; rw [← pow_add, Nat.add_comm]]
          exact sub_ne_zero.mpr (Ne.symm (hr_pow (k + 2) (by omega)))
        have ha : A.a0 - A.a4 * u ≠ 0 := sub_ne_zero.mpr (hAnr k)
        have hd1 : A.a0 - A.a4 * q * u ^ 2 ≠ 0 := by
          rw [show A.a0 - A.a4 * q * u ^ 2 = A.a0 - A.a4 * (r ^ 2) ^ (2 * k + 1) by
            dsimp [q, u]; ring]
          exact sub_ne_zero.mpr (hAnr (2 * k + 1))
        have hd2 : A.a0 - A.a4 * q ^ 2 * u ^ 2 ≠ 0 := by
          rw [show A.a0 - A.a4 * q ^ 2 * u ^ 2 = A.a0 - A.a4 * (r ^ 2) ^ (2 * k + 2) by
            dsimp [q, u]; ring]
          exact sub_ne_zero.mpr (hAnr (2 * k + 2))
        have hd3 : A.a0 - A.a4 * q ^ 3 * u ^ 2 ≠ 0 := by
          rw [show A.a0 - A.a4 * q ^ 3 * u ^ 2 = A.a0 - A.a4 * (r ^ 2) ^ (2 * k + 3) by
            dsimp [q, u]; ring]
          exact sub_ne_zero.mpr (hAnr (2 * k + 3))
        have hden : 4 * (A.a0 - A.a4 * q * u ^ 2) * (A.a0 - A.a4 * q ^ 2 * u ^ 2) ^ 2 *
            (A.a0 - A.a4 * q ^ 3 * u ^ 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd1) (pow_ne_zero 2 hd2)) hd3
        have hnum := (div_eq_zero_iff.mp hk).resolve_right hden
        have hphi_qu := (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero h1q ha)
        dsimp only [q, u] at hphi_qu
        rwa [← pow_succ'] at hphi_qu
  let Φ : K[X] := C (A.a0 ^ 3) - C (A.a0 ^ 2 * A.a2) * X +
      C (A.a0 * (A.a1 * A.a3 - A.a0 * A.a4)) * X ^ 2 -
      C (A.a1 ^ 2 * A.a4 + A.a0 * A.a3 ^ 2 - 2 * A.a0 * A.a2 * A.a4) * X ^ 3 +
      C (A.a4 * (A.a1 * A.a3 - A.a0 * A.a4)) * X ^ 4 - C (A.a2 * A.a4 ^ 2) * X ^ 5 +
      C (A.a4 ^ 3) * X ^ 6
  have hinj : Function.Injective (fun t : ℕ ↦ (r ^ 2) ^ t) := by
    intro a b hab
    dsimp only at hab
    have hstep : ∀ ⦃x y : ℕ⦄, x < y → (r ^ 2) ^ x = (r ^ 2) ^ y → False := fun x y hlt heq ↦ by
      have hmul : (r ^ 2) ^ x * (r ^ 2) ^ (y - x) = (r ^ 2) ^ x * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
      exact hr_pow (y - x) (by omega) (mul_left_cancel₀ (pow_ne_zero x (pow_ne_zero 2 hr0)) hmul)
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (hstep hlt)
    · rfl
    · exact absurd hab.symm (hstep hgt)
  have hPhi0 : Φ = 0 := eq_of_infinite_eval_eq Φ 0 (by
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro x ⟨t, rfl⟩
    simpa [Φ, AWQuintic.phiPoly_def] using hphi t)
  have ha0 : A.a0 = 0 := by
    have hc := congrArg (·.coeff 0) hPhi0
    simp only [Φ, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_zero] at hc
    norm_num at hc
    simpa [pow_succ] using hc
  have ha4 : A.a4 = 0 := by
    have hc := congrArg (·.coeff 6) hPhi0
    simp only [Φ, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_zero] at hc
    norm_num at hc
    simpa [pow_succ] using hc
  rcases hA04 with h | h <;> [exact h ha0; exact h ha4]

private lemma half_awDeriv_X_pow_three :
    awDeriv (1 / 2 : ℚ) (X ^ 3) = C (21 / 4) * X ^ 2 - C (9 / 16) := by
  have hγ2 : awGamma (1 / 2 : ℚ) 2 = 5 / 2 := by rw [awGamma_def]; norm_num
  have hδ2 : awDelta (1 / 2 : ℚ) 2 = 17 / 8 := by rw [awDelta_def]; norm_num
  have hα : awAlpha (1 / 2 : ℚ) = 5 / 4 := by rw [awAlpha_def]; norm_num
  rw [show (X : ℚ[X]) ^ 3 = X * X ^ 2 by ring,
    awDeriv_X_mul half_ne_zero (by norm_num), awAvg_X_sq, awDeriv_X_sq, hγ2, hδ2, hα]
  have hC1 : C ((1 - 17 / 8) / 2 : ℚ) = C (-(9 / 16)) := by congr 1; norm_num
  have hC2 : C (17 / 8 : ℚ) + C (5 / 4) * C (5 / 2) = C (21 / 4) := by
    rw [← map_mul, ← map_add]; congr 1; norm_num
  rw [hC1, ← hC2, map_neg]; ring

/-- **Sharpness of Theorem 1.1 (`Function.Injective lam`, `main.tex:130–142`)**:
Without the distinct-eigenvalue hypothesis `Function.Injective lam`, a nondegenerate second-order
Askey–Wilson operator (`f ≠ 0 ∨ g ≠ 0`) at a resonant quintuple (`A.a0 = A.a4`) admits a
degree-graded eigenpolynomial sequence `P` (with `λ_0 = λ_1 = 0` and `P 1 = X + 1`) that is
not an Askey–Wilson family. -/
theorem theorem_T_injective_counterexample :
    let r : ℚ := 1 / 2
    let A : AWQuintic ℚ := ⟨1, 0, 0, 0, 1⟩
    let lam : ℕ → ℚ := A.eigenval r
    ∃ P : ℕ → ℚ[X],
      (awDiffOpPolyF r A ≠ 0 ∨ awDiffOpPolyG r A ≠ 0) ∧
      ¬ Function.Injective lam ∧
      (∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) ∧
      (∀ n : ℕ, awDiffOpPolyF r A * awDeriv r (awDeriv r (P n)) +
        awDiffOpPolyG r A * awAvg r (awDeriv r (P n)) + 0 * P n = C (lam n) * P n) ∧
      ¬ IsAskeyWilsonFamily r P := by
  intro r A lam
  have hf_eq : awDiffOpPolyF r A = C (-8 : ℚ) * X ^ 2 + C 4 := by
    rw [awDiffOpPolyF_def]
    simp only [A, r]
    have hc2 : (1 / 2 : ℚ)⁻¹ * (-2 * (1 + 1)) = -8 := by norm_num
    have hc1 : (1 / 2 : ℚ)⁻¹ * ((0 : ℚ) + 0) = 0 := by norm_num
    have hc0 : (1 / 2 : ℚ)⁻¹ * ((1 : ℚ) - 0 + 1) = 4 := by norm_num
    rw [hc2, hc1, hc0, map_zero, zero_mul, add_zero]
  have hf_ne : awDiffOpPolyF r A ≠ 0 := fun h0 ↦ by
    rw [hf_eq] at h0
    have hc := congrArg (·.coeff 2) h0
    simp at hc
  have hlam0 : lam 0 = 0 := by simp [lam]
  have hlam1 : lam 1 = 0 := by simp [lam, AWQuintic.eigenval_def, A, r]
  have hnot_inj : ¬ Function.Injective lam := fun hinj ↦ by
    have : (0 : ℕ) = 1 := hinj (hlam0.trans hlam1.symm)
    omega
  have hg0 : awDiffOpPolyG r A = 0 := by simp [awDiffOpPolyG_def, A, r]
  have hlam_step : ∀ s : ℕ, lam (s + 2) < lam (s + 1) := by
    intro s
    have hdiff : lam (s + 2) - lam (s + 1) =
        (16 / 9 : ℚ) * (-3 * (4 : ℚ) ^ (s + 1) + 3 * (1 / 4 : ℚ) ^ (s + 1)) := by
      simp only [lam, AWQuintic.eigenval_def, A, r, show s + 2 - 1 = s + 1 by omega,
        show s + 1 - 1 = s by omega]
      rw [show ((1 / 2 : ℚ) ^ 2)⁻¹ = 4 by norm_num, show (1 / 2 : ℚ) ^ 2 = 1 / 4 by norm_num]
      have hp4 : (4 : ℚ) ^ (s + 2) * (1 / 4 : ℚ) ^ (s + 1) = 4 := by
        rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
      have hp3 : (4 : ℚ) ^ (s + 1) * (1 / 4 : ℚ) ^ s = 4 := by
        rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
      have hsub1 : (4 : ℚ) ^ (s + 2) - (4 : ℚ) ^ (s + 1) = 3 * (4 : ℚ) ^ (s + 1) := by
        rw [pow_succ']; ring
      have hsub2 : (1 / 4 : ℚ) ^ s - (1 / 4 : ℚ) ^ (s + 1) = 3 * (1 / 4 : ℚ) ^ (s + 1) := by
        rw [pow_succ']; ring
      linear_combination (16 / 9 : ℚ) * (hp4 - hp3 + hsub1 - hsub2)
    have hq1 : (1 / 4 : ℚ) ^ (s + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq4 : (4 : ℚ) ≤ (4 : ℚ) ^ (s + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4) (by omega : 1 ≤ s + 1)
    linarith
  have hlam_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a < b → lam b < lam a := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    induction d with
    | zero =>
        obtain ⟨s, rfl⟩ : ∃ s, a = s + 1 := ⟨a - 1, by omega⟩
        exact hlam_step s
    | succ d ih =>
        have hlt1 := ih (by omega)
        have hlt2 := hlam_step (a + d)
        rw [show a + d + 2 = a + (d + 1 + 1) by omega,
          show a + d + 1 = a + (d + 1) by omega] at hlt2
        linarith
  have hdist : ∀ m : ℕ, 2 ≤ m → ∀ k < m, lam k ≠ lam m := by
    intro m hm k hkm
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ne_of_gt (by rw [hlam0, ← hlam1]; exact hlam_mono le_rfl (by omega))
    · exact ne_of_gt (hlam_mono (by omega) hkm)
  have hbase : ∀ m : ℕ,
      ∃ y : ℚ[X], y.Monic ∧ y.natDegree = m ∧ awDiffOp r A y = C (lam m) * y := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        rcases lt_trichotomy m 1 with hm0 | rfl | hm2
        · obtain rfl : m = 0 := by omega
          exact ⟨1, monic_one, natDegree_one, by simp [awDiffOp_apply, hlam0]⟩
        · refine ⟨X, monic_X, natDegree_X, ?_⟩
          rw [awDiffOp_apply, awDeriv_X half_ne_zero (by norm_num), awDeriv_one, mul_zero,
            hg0, zero_mul, add_zero, hlam1, map_zero, zero_mul]
        · exact exists_monic_awDiffOp_eigenpoly_step half_ne_zero half_sq_pow_ne_one ih
            (hdist m (by omega))
  classical
  let P : ℕ → ℚ[X] := fun n ↦ if n = 1 then X + 1 else (hbase n).choose
  have hP_monic : ∀ n : ℕ, (P n).Monic := fun n ↦ by
    by_cases h1 : n = 1
    · subst h1; change (X + 1 : ℚ[X]).Monic; exact monic_X_add_C 1
    · simpa [P, h1] using (hbase n).choose_spec.1
  have hP_deg : ∀ n : ℕ, (P n).natDegree = n := fun n ↦ by
    by_cases h1 : n = 1
    · subst h1; simp [P]
    · simpa [P, h1] using (hbase n).choose_spec.2.1
  have hP_eig : ∀ n : ℕ, awDiffOp r A (P n) = C (lam n) * P n := fun n ↦ by
    by_cases h1 : n = 1
    · subst h1
      change awDiffOp r A (X + 1) = C (lam 1) * (X + 1)
      rw [awDiffOp_apply, map_add, awDeriv_X half_ne_zero (by norm_num), awDeriv_one,
        add_zero, awDeriv_one, mul_zero, hg0, zero_mul, add_zero, hlam1, map_zero, zero_mul]
    · simpa [P, h1] using (hbase n).choose_spec.2.2
  refine ⟨P, Or.inl hf_ne, hnot_inj, fun n ↦ ⟨hP_deg n, (hP_monic n).ne_zero⟩,
    fun n ↦ by rw [zero_mul, add_zero, ← awDiffOp_apply, hP_eig n], ?_⟩
  rintro ⟨B, _, hBnr, hPB⟩
  have hP_eq_B : ∀ n : ℕ, P n = awEigenPoly r B n := fun n ↦ by
    obtain ⟨c, _, hcn⟩ := hPB n
    have hlc : (1 : ℚ) = c := by
      have h := congrArg (·.coeff n) hcn
      have hco1 := (hP_monic n).coeff_natDegree
      rw [hP_deg n] at hco1
      have hco2 := (monic_awEigenPoly r B n).coeff_natDegree
      rw [natDegree_awEigenPoly] at hco2
      rwa [coeff_C_mul, hco1, hco2, mul_one] at h
    rwa [← hlc, map_one, one_mul] at hcn
  have hB_eig : ∀ n : ℕ, awDiffOp r B (P n) = C (B.eigenval r n) * P n := fun n ↦ by
    rw [hP_eq_B n]; exact awDiffOp_awEigenPoly half_ne_zero half_sq_pow_ne_one hBnr n
  have hG0 : (awDiffOpPolyG r B).coeff 0 = B.eigenval r 1 := by
    have h1 := hB_eig 1
    have hP1 : P 1 = X + 1 := rfl
    rw [hP1, awDiffOp_apply, map_add, awDeriv_X half_ne_zero (by norm_num), awDeriv_one,
      add_zero, awDeriv_one, mul_zero, zero_add, awAvg_one, mul_one] at h1
    have hc0 := congrArg (·.coeff 0) h1
    simpa using hc0
  have hlam3 : lam 3 = -105 := by norm_num [lam, AWQuintic.eigenval_def, A, r]
  have hP3_eq : P 3 = X ^ 3 - C (1 / 2) * X := by
    set d2 := (P 3).coeff 2
    set d1 := (P 3).coeff 1
    set d0 := (P 3).coeff 0
    have hP3_exp : P 3 = X ^ 3 + C d2 * X ^ 2 + C d1 * X + C d0 := by
      ext k
      rcases k with _ | _ | _ | _ | k
      · simp [d0]
      · simp [d1]
      · simp [d2]
      · simp [← (hP_monic 3).coeff_natDegree, hP_deg 3]
      · have hk4 : (P 3).natDegree < k + 4 := by rw [hP_deg 3]; omega
        simp [coeff_eq_zero_of_natDegree_lt hk4]
    have hγ2 : awGamma (1 / 2 : ℚ) 2 = 5 / 2 := by rw [awGamma_def]; norm_num
    have hD1 : awDeriv r (P 3) =
        C (21 / 4) * X ^ 2 + C (5 / 2 * d2) * X + C (d1 - 9 / 16) := by
      rw [hP3_exp]
      dsimp only [r]
      rw [map_add, map_add, map_add, half_awDeriv_X_pow_three, awDeriv_C_mul, awDeriv_X_sq, hγ2,
        awDeriv_C_mul, awDeriv_X half_ne_zero (by norm_num), awDeriv_C, mul_one, add_zero]
      have hmul : C d2 * (C (5 / 2 : ℚ) * X) = C (5 / 2 * d2) * X := by
        rw [← mul_assoc, ← map_mul, mul_comm d2]
      have hcon : C d1 - C (9 / 16 : ℚ) = C (d1 - 9 / 16) := (map_sub C _ _).symm
      rw [hmul, ← hcon]; ring
    have hD2 : awDeriv r (awDeriv r (P 3)) = C (105 / 8) * X + C (5 / 2 * d2) := by
      rw [hD1]
      dsimp only [r]
      rw [map_add, map_add, awDeriv_C_mul, awDeriv_X_sq, hγ2, awDeriv_C_mul,
        awDeriv_X half_ne_zero (by norm_num), awDeriv_C, mul_one, add_zero, ← mul_assoc,
        ← map_mul, show (21 / 4 : ℚ) * (5 / 2) = 105 / 8 by norm_num]
    have he3 := hP_eig 3
    rw [awDiffOp_apply, hg0, zero_mul, add_zero, hf_eq, hD2, hlam3, hP3_exp] at he3
    have hL : (C (-8 : ℚ) * X ^ 2 + C 4) * (C (105 / 8) * X + C (5 / 2 * d2)) =
        C (-105 : ℚ) * X ^ 3 + C (-20 * d2) * X ^ 2 + C (105 / 2) * X + C (10 * d2) := by
      have c1 : C (-8 : ℚ) * C (105 / 8) = C (-105) := by rw [← map_mul]; congr 1; norm_num
      have c2 : C (-8 : ℚ) * C (5 / 2 * d2) = C (-20 * d2) := by rw [← map_mul]; congr 1; ring
      have c3 : C (4 : ℚ) * C (105 / 8) = C (105 / 2) := by rw [← map_mul]; congr 1; norm_num
      have c4 : C (4 : ℚ) * C (5 / 2 * d2) = C (10 * d2) := by rw [← map_mul]; congr 1; ring
      rw [← c1, ← c2, ← c3, ← c4]; ring
    have hR : C (-105 : ℚ) * (X ^ 3 + C d2 * X ^ 2 + C d1 * X + C d0) =
        C (-105 : ℚ) * X ^ 3 + C (-105 * d2) * X ^ 2 + C (-105 * d1) * X + C (-105 * d0) := by
      simp only [map_mul, map_neg, map_ofNat]; ring
    rw [hL, hR] at he3
    have hd2 : d2 = 0 := by
      have hc2 := congrArg (·.coeff 2) he3
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2
      norm_num at hc2; linarith
    have hd1 : d1 = -(1 / 2) := by
      have hc1 := congrArg (·.coeff 1) he3
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1
      norm_num at hc1; linarith
    have hd0 : d0 = 0 := by
      have hc0 := congrArg (·.coeff 0) he3
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0
      norm_num at hc0; linarith
    rw [hP3_exp, hd2, hd1, hd0]
    simp only [map_zero, zero_mul, add_zero, map_neg]
    ring
  have hγ2 : awGamma (1 / 2 : ℚ) 2 = 5 / 2 := by rw [awGamma_def]; norm_num
  have hδ2 : awDelta (1 / 2 : ℚ) 2 = 17 / 8 := by rw [awDelta_def]; norm_num
  have hD_P3 : awDeriv r (P 3) = C (21 / 4) * X ^ 2 - C (17 / 16) := by
    rw [hP3_eq]
    dsimp only [r]
    rw [map_sub, half_awDeriv_X_pow_three, awDeriv_C_mul, awDeriv_X half_ne_zero (by norm_num),
      mul_one]
    have hC : C (9 / 16 : ℚ) + C (1 / 2) = C (17 / 16) := by
      rw [← map_add]; congr 1; norm_num
    rw [← hC]; ring
  have hD2_P3 : awDeriv r (awDeriv r (P 3)) = C (105 / 8) * X := by
    rw [hD_P3]
    dsimp only [r]
    rw [map_sub, awDeriv_C_mul, awDeriv_X_sq, hγ2, awDeriv_C, sub_zero, ← mul_assoc, ← map_mul,
      show (21 / 4 : ℚ) * (5 / 2) = 105 / 8 by norm_num]
  have hSD_P3 : awAvg r (awDeriv r (P 3)) = C (357 / 32) * X ^ 2 - C (257 / 64) := by
    rw [hD_P3]
    dsimp only [r]
    rw [map_sub, awAvg_C_mul, awAvg_X_sq, hδ2, awAvg_C]
    have c1 : C (21 / 4 : ℚ) * C (17 / 8) = C (357 / 32) := by
      rw [← map_mul]; congr 1; norm_num
    have c2 : C (21 / 4 : ℚ) * C ((1 - 17 / 8) / 2) - C (17 / 16) = C (-(257 / 64)) := by
      rw [← map_mul, ← map_sub]; congr 1; norm_num
    rw [mul_add, ← mul_assoc, c1, add_sub_assoc, c2, map_neg]; ring
  have hc0_B := congrArg (·.coeff 0) (hB_eig 3)
  rw [awDiffOp_apply, hD2_P3, hSD_P3, hP3_eq] at hc0_B
  simp [mul_coeff_zero, hG0] at hc0_B
  have hμ1_0 : B.eigenval (1 / 2) 1 = 0 := by linarith
  have hB_eq : B.a0 = B.a4 := by
    rw [AWQuintic.eigenval_def] at hμ1_0
    norm_num at hμ1_0
    linarith
  exact hBnr 0 (by simpa using hB_eq)

/-- **Witness for nonzero `h = C h₀` in Theorem 1.1 (`main.tex:130–142`)**:
Allowing a constant zero-order term `h = C h₀ ≠ 0` shifts the eigenvalues by `h₀`
(`λ_n = h₀ + μ_n`) while preserving the Askey–Wilson eigenfunction family. -/
theorem theorem_T_h_nonzero_witness {K : Type*} [Field K] [CharZero K]
    {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) :
    let A : AWQuintic K := ⟨1, 0, 0, 0, 0⟩
    let P : ℕ → K[X] := awEigenPoly r A
    let lam : ℕ → K := fun n ↦ 1 + A.eigenval r n
    (awDiffOpPolyF r A ≠ 0 ∨ awDiffOpPolyG r A ≠ 0) ∧
    (∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) ∧
    Function.Injective lam ∧
    (C (1 : K) : K[X]) ≠ 0 ∧
    (∀ n : ℕ, awDiffOpPolyF r A * awDeriv r (awDeriv r (P n)) +
      awDiffOpPolyG r A * awAvg r (awDeriv r (P n)) + (C (1 : K)) * P n = C (lam n) * P n) ∧
    IsAskeyWilsonFamily r P := by
  intro A P lam
  have hA_nonres : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m := fun _ ↦ by
    dsimp [A]; norm_num
  have hf_eq : awDiffOpPolyF r A = C (r⁻¹ * (-2 : K)) * X ^ 2 + C r⁻¹ := by
    rw [awDiffOpPolyF_def]; simp [A]
  have hf_ne : awDiffOpPolyF r A ≠ 0 := fun h0 ↦ by
    rw [hf_eq] at h0
    have hc := congrArg (·.coeff 2) h0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero,
      ↓reduceIte, OfNat.ofNat_ne_zero, mul_one, add_zero] at hc
    exact (mul_ne_zero (inv_ne_zero hr0) (by norm_num : (-2 : K) ≠ 0)) hc
  refine ⟨Or.inl hf_ne, fun n ↦ ⟨natDegree_awEigenPoly r A n, (monic_awEigenPoly r A n).ne_zero⟩,
    fun a b hab ↦ by_contra fun hne ↦ awDiffOp_eigenval_ne hr0 hr_pow hA_nonres hne
      (by simpa [lam] using hab),
    by simp, fun n ↦ ?_, isAskeyWilsonFamily_continuousQHermite r⟩
  rw [← awDiffOp_apply, awDiffOp_awEigenPoly hr0 hr_pow hA_nonres n, map_add, map_one]; ring

end TheoremTSharpness

end Papers.arxiv_2202_02637
