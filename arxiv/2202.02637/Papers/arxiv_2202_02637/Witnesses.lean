module

public import Papers.arxiv_2202_02637.Main

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Witnesses and Source-Note Counterexamples (`arXiv:2202.02637`)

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
-/

@[expose] public section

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

/-- Joint intended-domain witness for Conjecture , Conjecture ,
Theorem , and the structure-relation corollary  (`π = 1`) on
positive-definite continuous `q`-Hermite polynomials over `ℚ` at `r = 1/2`. -/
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

/-- Joint intended-domain witness for Conjecture , Conjecture , and
Theorem  on a generic 4-parameter positive-definite Askey–Wilson family over `ℚ`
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

end PositiveWitnesses

section SourceNoteCounterexamples

/-- Diagonal three-term recurrence sequence for the single-OPS coprimeness counterexample. -/
def singleOpsCounterexampleB : ℕ → ℚ
  | 0 => 85 / 32
  | 1 => 85 / 32
  | _ => 0

/-- Subdiagonal three-term recurrence sequence for the single-OPS coprimeness counterexample
(strictly positive for all `n ≥ 1`). -/
def singleOpsCounterexampleC : ℕ → ℚ
  | 0 => 0
  | 1 => 2025 / 1024
  | _ => 1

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
relation `\eqref{estructura}` (`π * D_q^k p_{n+k} = ∑_{j=0}^{2m} c_{n,j} p_{n+j}`, `c_{n,0} ≠ 0`).
The converse fails for odd `k`: for the continuous big `q`-Hermite family
`A = AWQuintic.ofRoots 1 (-1) 0 0 0` at `r = 1/2`, both `(P_n)` and `(D_q P_{n+1})` are
positive-definite orthogonal polynomial sequences (and `(P_n)` is an Askey–Wilson family),
yet no polynomial `π : ℚ[X]` satisfies `\eqref{estructura}` for `k = 1, m = 1`. -/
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

end Papers.arxiv_2202_02637
