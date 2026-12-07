module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changrim Ahn, André LeClair, "On the
   classification of UV completions of integrable $T \bar{T}$ deformations of CFT",
   arXiv:2205.10905 (v2), https://arxiv.org/abs/2205.10905, DOI:
   https://doi.org/10.1007/JHEP08(2022)179. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Papers.arxiv_2205_10905.Cosets
public import Papers.arxiv_2205_10905.Plateaux

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# UV Completions of the Ising Model: Magnetic $E_8$ Spectrum

Formalization of Section 5.2 (The magnetic $E_8$ spectrum, Fig. 1, eqs. (1200)–(1453)) from Ahn
and LeClair, *On the classification of UV completions of integrable $T \bar{T}$ deformations of
CFT*, arXiv:2205.10905 (v2).

## Main declarations

* `e8_lie_data`, `e8SpinMod30`, `e8SpinMod30_lt_thirty_iff`: $E_8$ Lie data
  ($\dim E_8 = 248$, $\mathrm{rank}\, E_8 = 8$, $h^* = 30$) and allowed conserved spins mod $30$
  (eqs. (1209), (1212)).
* `e8Inc`, `e8Perm`, `two_sub_e8Inc_eq_cartan`, `e8K`, `e8Khat0`, `e8Khat`: Fig. 1 incidence
  matrix (eq. (1236)), permutation identification with `CartanMatrix.E 8`, IR kernel $K$
  (eq. (1296)), saturated matrix $\hat{K}_0 = 2/(2 - I) = 1 - K$ (eq. (1317)), and scaled family
  $\hat{K}_n = \frac{n}{2} \hat{K}_0$ (eq. (1324)), including half-integrality for
  $n \in \{1/2, 1, 3/2, 2\}$ (eq. (1339)).
* `isPlateauxUV_e8_iff`: universal $E_8$ UV/IR plateaux rewriting (eq. (1349)).
* `e8XIR`, `isPlateauxIR_e8`, `sum_rogersDilogarithm_e8XIR`, `cIR_e8`, `cIR_e8_eq_gko`:
  conformal $n = 0$ solution in $\mathbb{Q}(\sqrt{2})$ (eqs. (1366)–(1375)) with
  $c_{\mathrm{IR}} = 1/2 = c([E_8]_1)$.
* `θ₁₁`, `u₁₁`, `u₁₁_minpoly`, `s₁₁`, `e8XMin`, `e8XMin_zero_quintic`, `isPlateauxUV_e8_minimal`,
  `sum_rogersDilogarithm_e8XMin`, `cUV_e8_minimal`, `e8_minimal_coset_data`: minimal $n = 1$
  solution in $\mathbb{Q}(2\cos(\pi/11))$ (eqs. (1384)–(1402), (1422)) with
  $c_{\mathrm{UV}} = 21/22 = c([E_8]_2) = c(\mathcal{M}_9)$, $\Gamma_{\mathrm{UV}} = 2/11$, and
  $\Delta(J_{\mathrm{fsusy}}) = 31/16$.
* `e8_saturated`, `e8_diagonal`: saturated ($n = 2$, $c_{\mathrm{UV}} = 31/2 = c(E_{8;2})$) and
  diagonal ($\hat{K} = -K$, $\hat{x}_a = 1$, $c_{\mathrm{UV}} = 15/2 = c(\mathrm{Pf}_2)$) cases
  (eqs. (1410)–(1434)).

## Source correspondence

* Section 5.2, eqs. (1200)–(1453) and Fig. 1 of `AhnAndreFINAL2.tex`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10905

/-! ### Lie Data, Spins Mod 30, Fig. 1 Incidence Matrix, $K$, and $\hat{K}_n$ -/

/-- Basic $E_8$ Lie data: `dim E_8 = 248`, `rank E_8 = 8`, and `h^* = 30` (eq. (1209)). -/
theorem e8_lie_data :
    TauCeti.DynkinType.E8.lieDim = 248 ∧ TauCeti.DynkinType.E8.rank = 8 ∧
      TauCeti.DynkinType.E8.dualCoxeter = 30 := by
  simp [TauCeti.DynkinType.lieDim_E8, TauCeti.DynkinType.dualCoxeter_E8,
    TauCeti.DynkinType.rank_E8]

/-- Allowed spin predicate for the magnetic $E_8$ perturbation: odd integers not divisible by
`3` or `5` (eq. (1212)). -/
def e8SpinMod30 (s : ℕ) : Prop := Odd s ∧ ¬ (3 ∣ s) ∧ ¬ (5 ∣ s)

theorem e8SpinMod30_def :
    e8SpinMod30 = fun s : ℕ ↦ Odd s ∧ ¬ (3 ∣ s) ∧ ¬ (5 ∣ s) := (rfl)

@[simp]
theorem e8SpinMod30_iff (s : ℕ) : e8SpinMod30 s ↔ Odd s ∧ ¬ (3 ∣ s) ∧ ¬ (5 ∣ s) := (Iff.rfl)

/-- The allowed spin representatives below `30` are `{1, 7, 11, 13, 17, 19, 23, 29}`
(eq. (1212)). -/
theorem e8SpinMod30_lt_thirty_iff (s : ℕ) (hs : s < 30) :
    e8SpinMod30 s ↔
      s = 1 ∨ s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 17 ∨ s = 19 ∨ s = 23 ∨ s = 29 := by
  have h30 : ∀ k : Fin 30,
      ((k : ℕ) % 2 = 1 ∧ ¬ (3 ∣ (k : ℕ)) ∧ ¬ (5 ∣ (k : ℕ))) ↔
        ((k : ℕ) = 1 ∨ (k : ℕ) = 7 ∨ (k : ℕ) = 11 ∨ (k : ℕ) = 13 ∨
         (k : ℕ) = 17 ∨ (k : ℕ) = 19 ∨ (k : ℕ) = 23 ∨ (k : ℕ) = 29) := by decide
  rw [e8SpinMod30_iff, Nat.odd_iff]; exact h30 ⟨s, hs⟩

/-- Periodicity of `e8SpinMod30` modulo `30` (eq. (1212)). -/
theorem e8SpinMod30_add_thirty (s : ℕ) : e8SpinMod30 (s + 30) ↔ e8SpinMod30 s := by
  simp only [e8SpinMod30_iff, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]; omega

/-- Incidence matrix `I` of the $E_8$ Dynkin diagram with node labeling from Fig. 1 and eq.
(1236) (spine `2-6-8-7-5-3-1` and branch `4-8` in 1-based numbering). -/
def e8Inc : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0,0,1,0,0,0,0,0; 0,0,0,0,0,1,0,0; 1,0,0,0,1,0,0,0; 0,0,0,0,0,0,0,1;
     0,0,1,0,0,0,1,0; 0,1,0,0,0,0,0,1; 0,0,0,0,1,0,0,1; 0,0,0,1,0,1,1,0]

theorem e8Inc_def :
    e8Inc =
      !![(0 : ℝ),0,1,0,0,0,0,0; 0,0,0,0,0,1,0,0; 1,0,0,0,1,0,0,0; 0,0,0,0,0,0,0,1;
         0,0,1,0,0,0,1,0; 0,1,0,0,0,0,0,1; 0,0,0,0,1,0,0,1; 0,0,0,1,0,1,1,0] := (rfl)

@[simp]
theorem e8Inc_apply (a b : Fin 8) :
    e8Inc a b =
      !![(0 : ℝ),0,1,0,0,0,0,0; 0,0,0,0,0,1,0,0; 1,0,0,0,1,0,0,0; 0,0,0,0,0,0,0,1;
         0,0,1,0,0,0,1,0; 0,1,0,0,0,0,0,1; 0,0,0,0,1,0,0,1; 0,0,0,1,0,1,1,0] a b := (rfl)

/-- Explicit bijection between Fig. 1 node numbering (0-based) and Mathlib's `CartanMatrix.E 8`
numbering. -/
def e8Perm : Equiv.Perm (Fin 8) where
  toFun := ![7, 0, 6, 1, 5, 2, 4, 3]
  invFun := ![1, 3, 5, 7, 6, 4, 2, 0]
  left_inv := by decide
  right_inv := by decide

theorem e8Perm_def : (e8Perm : Fin 8 → Fin 8) = ![7, 0, 6, 1, 5, 2, 4, 3] := (rfl)

@[simp]
theorem e8Perm_apply (i : Fin 8) : e8Perm i = ![7, 0, 6, 1, 5, 2, 4, 3] i := (rfl)

/-- The $E_8$ IR TBA kernel matrix `K = -I / (2 - I)` (eq. (1296)). -/
def e8K : Matrix (Fin 8) (Fin 8) ℝ :=
  -!![ 3, 4, 6, 6, 8, 8,10,12;  4, 7, 8,10,12,14,16,20;  6, 8,11,12,16,16,20,24;
       6,10,12,15,18,20,24,30;  8,12,16,18,23,24,30,36;  8,14,16,20,24,27,32,40;
      10,16,20,24,30,32,39,48; 12,20,24,30,36,40,48,59]

theorem e8K_def :
    e8K = -!![(3 : ℝ), 4, 6, 6, 8, 8,10,12; 4, 7, 8,10,12,14,16,20; 6, 8,11,12,16,16,20,24;
      6,10,12,15,18,20,24,30; 8,12,16,18,23,24,30,36; 8,14,16,20,24,27,32,40;
      10,16,20,24,30,32,39,48; 12,20,24,30,36,40,48,59] := (rfl)

@[simp]
theorem e8K_apply (a b : Fin 8) :
    e8K a b = (-!![(3 : ℝ), 4, 6, 6, 8, 8,10,12; 4, 7, 8,10,12,14,16,20; 6, 8,11,12,16,16,20,24;
      6,10,12,15,18,20,24,30; 8,12,16,18,23,24,30,36; 8,14,16,20,24,27,32,40;
      10,16,20,24,30,32,39,48; 12,20,24,30,36,40,48,59]) a b := (rfl)

/-- The saturated $E_8$ UV coupling matrix `Khat_0 = 2 / (2 - I) = 1 - e8K` (eq. (1317)),
whose entries are nonnegative even integers. -/
def e8Khat0 : Matrix (Fin 8) (Fin 8) ℝ :=
  (2 : ℝ) •
    !![2, 2, 3, 3, 4, 4, 5, 6; 2, 4, 4, 5, 6, 7, 8,10; 3, 4, 6, 6, 8, 8,10,12;
       3, 5, 6, 8, 9,10,12,15; 4, 6, 8, 9,12,12,15,18; 4, 7, 8,10,12,14,16,20;
       5, 8,10,12,15,16,20,24; 6,10,12,15,18,20,24,30]

theorem e8Khat0_def :
    e8Khat0 = (2 : ℝ) • !![(2 : ℝ), 2, 3, 3, 4, 4, 5, 6; 2, 4, 4, 5, 6, 7, 8,10;
      3, 4, 6, 6, 8, 8,10,12; 3, 5, 6, 8, 9,10,12,15; 4, 6, 8, 9,12,12,15,18;
      4, 7, 8,10,12,14,16,20; 5, 8,10,12,15,16,20,24; 6,10,12,15,18,20,24,30] := (rfl)

@[simp]
theorem e8Khat0_apply (a b : Fin 8) :
    e8Khat0 a b = 2 * !![(2 : ℝ), 2, 3, 3, 4, 4, 5, 6; 2, 4, 4, 5, 6, 7, 8,10;
      3, 4, 6, 6, 8, 8,10,12; 3, 5, 6, 8, 9,10,12,15; 4, 6, 8, 9,12,12,15,18;
      4, 7, 8,10,12,14,16,20; 5, 8,10,12,15,16,20,24; 6,10,12,15,18,20,24,30] a b := (rfl)

/-- The one-parameter family `Khat_n = (r / 2) • e8Khat0` (eq. (1324)). -/
def e8Khat (r : ℝ) : Matrix (Fin 8) (Fin 8) ℝ := (r / 2) • e8Khat0

theorem e8Khat_def (r : ℝ) : e8Khat r = (r / 2) • e8Khat0 := (rfl)

@[simp]
theorem e8Khat_apply (r : ℝ) (a b : Fin 8) : e8Khat r a b = (r / 2) * e8Khat0 a b := (rfl)

private def e8IncZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0,0,1,0,0,0,0,0; 0,0,0,0,0,1,0,0; 1,0,0,0,1,0,0,0; 0,0,0,0,0,0,0,1;
     0,0,1,0,0,0,1,0; 0,1,0,0,0,0,0,1; 0,0,0,0,1,0,0,1; 0,0,0,1,0,1,1,0]

private def e8KZ : Matrix (Fin 8) (Fin 8) ℤ :=
  -!![ 3, 4, 6, 6, 8, 8,10,12;  4, 7, 8,10,12,14,16,20;  6, 8,11,12,16,16,20,24;
       6,10,12,15,18,20,24,30;  8,12,16,18,23,24,30,36;  8,14,16,20,24,27,32,40;
      10,16,20,24,30,32,39,48; 12,20,24,30,36,40,48,59]

private def e8HalfKhat0Z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 2, 3, 3, 4, 4, 5, 6; 2, 4, 4, 5, 6, 7, 8,10; 3, 4, 6, 6, 8, 8,10,12;
     3, 5, 6, 8, 9,10,12,15; 4, 6, 8, 9,12,12,15,18; 4, 7, 8,10,12,14,16,20;
     5, 8,10,12,15,16,20,24; 6,10,12,15,18,20,24,30]

private lemma e8Inc_eq_map : e8Inc = e8IncZ.map Int.cast := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [e8Inc, e8IncZ]

private lemma e8K_eq_map : e8K = e8KZ.map Int.cast := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [e8K, e8KZ]

private lemma e8Khat0_eq_map : e8Khat0 = (2 • e8HalfKhat0Z).map Int.cast := by
  ext a b; simp only [e8Khat0, Matrix.map_apply, Matrix.smul_apply, two_smul]
  fin_cases a <;> fin_cases b <;> norm_num [e8HalfKhat0Z]

private lemma e8Khat_entry_eq_mul_Z (r : ℝ) (a b : Fin 8) :
    e8Khat r a b = r * (e8HalfKhat0Z a b : ℝ) := by
  rw [e8Khat_apply, e8Khat0_eq_map, Matrix.map_apply, Matrix.smul_apply, two_smul]
  push_cast; ring

private lemma int_matrix_mul_eq_cast (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    (A.map (Int.cast : ℤ → ℝ)) * (B.map (Int.cast : ℤ → ℝ)) = (A * B).map Int.cast := by
  ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

private lemma two_sub_e8Inc_eq_map :
    (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Inc) =
      (2 • (1 : Matrix (Fin 8) (Fin 8) ℤ) - e8IncZ).map Int.cast := by
  ext i j; simp only [Matrix.sub_apply, two_smul, Matrix.add_apply, Matrix.one_apply,
    e8Inc_eq_map, Matrix.map_apply, Int.cast_sub, Int.cast_add]; split_ifs <;> simp

/-- Explicit graph-edge characterization of `e8Inc` matching Fig. 1 (0-based edges
`{0,2}, {1,5}, {2,4}, {3,7}, {4,6}, {5,7}, {6,7}`). -/
theorem e8Inc_eq_ite (a b : Fin 8) :
    e8Inc a b =
      if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
         (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (a = 3 ∧ b = 7) ∨ (a = 7 ∧ b = 3) ∨
         (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) ∨ (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) ∨
         (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [e8Inc_apply]

/-- Symmetry of the $E_8$ incidence matrix `e8Inc`. -/
theorem e8Inc_isSymm : e8Inc.IsSymm := by
  ext a b; rw [Matrix.transpose_apply, e8Inc_eq_map, Matrix.map_apply, Matrix.map_apply]
  exact congrArg Int.cast (congrFun (congrFun (by decide : e8IncZ.transpose = e8IncZ) a) b)

private lemma e8Khat0_isSymm : e8Khat0.IsSymm := by
  ext a b; rw [Matrix.transpose_apply, e8Khat0_eq_map, Matrix.map_apply, Matrix.map_apply]
  exact congrArg Int.cast
    (congrFun (congrFun (by decide : (2 • e8HalfKhat0Z).transpose = 2 • e8HalfKhat0Z) a) b)

/-- Identification of `2 • 1 - e8Inc` with `CartanMatrix.E 8` reindexed by `e8Perm`. -/
theorem two_sub_e8Inc_eq_cartan (i j : Fin 8) :
    (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Inc) i j =
      ((CartanMatrix.E 8 (e8Perm i) (e8Perm j) : ℤ) : ℝ) := by
  have hZ : (2 • (1 : Matrix (Fin 8) (Fin 8) ℤ) - e8IncZ) i j =
      CartanMatrix.E 8 (e8Perm i) (e8Perm j) := by fin_cases i <;> fin_cases j <;> decide
  rw [two_sub_e8Inc_eq_map, Matrix.map_apply, hZ]

/-- Left multiplication of `e8K` by `2 • 1 - e8Inc` recovers `-e8Inc`. -/
theorem two_sub_e8Inc_mul_e8K :
    (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Inc) * e8K = -e8Inc := by
  have hZ : (2 • (1 : Matrix (Fin 8) (Fin 8) ℤ) - e8IncZ) * e8KZ = -e8IncZ := by decide
  rw [two_sub_e8Inc_eq_map, e8K_eq_map, int_matrix_mul_eq_cast, hZ]
  ext i j; rw [e8Inc_eq_map]; simp only [Matrix.neg_apply, Matrix.map_apply, Int.cast_neg]

/-- Left multiplication of `e8Khat0` by `2 • 1 - e8Inc` recovers `2 • 1` (eq. (1317)). -/
theorem two_sub_e8Inc_mul_e8Khat0 :
    (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Inc) * e8Khat0 =
      2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have hZ : (2 • (1 : Matrix (Fin 8) (Fin 8) ℤ) - e8IncZ) * (2 • e8HalfKhat0Z) =
      2 • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide
  rw [two_sub_e8Inc_eq_map, e8Khat0_eq_map, int_matrix_mul_eq_cast, hZ]
  ext i j; simp only [Matrix.map_apply, two_smul, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> norm_num

/-- Invertibility of the $E_8$ Cartan matrix `2 • 1 - e8Inc` over `ℝ` (matching
`CartanMatrix.E₈_det = 1`). -/
theorem isUnit_two_sub_e8Inc : IsUnit (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Inc) := by
  have hmul : (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Inc) * ((1 / 2 : ℝ) • e8Khat0) = 1 := by
    rw [mul_smul_comm, two_sub_e8Inc_mul_e8Khat0]
    ext i j; simp only [Matrix.smul_apply, two_smul, Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  have hmul' : ((1 / 2 : ℝ) • e8Khat0) * (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Inc) = 1 := by
    have ht := congr_arg Matrix.transpose hmul
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, e8Khat0_isSymm.eq, e8Inc_isSymm.eq] using ht
  exact ⟨⟨_, (1 / 2 : ℝ) • e8Khat0, hmul, hmul'⟩, rfl⟩

/-- `e8K` matches the general ADE kernel formula `adeK e8Inc`. -/
theorem e8K_eq_adeK : e8K = adeK e8Inc := by
  apply isUnit_two_sub_e8Inc.mul_left_cancel
  rw [two_sub_e8Inc_mul_e8K, two_sub_mul_adeK e8Inc isUnit_two_sub_e8Inc]

/-- `e8Khat0` matches the general ADE saturated matrix `adeKhat0 e8Inc`. -/
theorem e8Khat0_eq_adeKhat0 : e8Khat0 = adeKhat0 e8Inc := by
  apply isUnit_two_sub_e8Inc.mul_left_cancel
  rw [two_sub_e8Inc_mul_e8Khat0, two_sub_mul_adeKhat0 e8Inc isUnit_two_sub_e8Inc]

/-- Saturation identity `e8K + e8Khat0 = 1` (eq. (1317)). -/
theorem e8K_add_e8Khat0 : e8K + e8Khat0 = 1 := by
  rw [e8K_eq_adeK, e8Khat0_eq_adeKhat0, adeKhat0_eq_one_sub_adeK e8Inc isUnit_two_sub_e8Inc,
    add_sub_cancel]

/-- Basic evaluations of `e8Khat` at `r = 0, 1, 2`. -/
theorem e8Khat_zero : e8Khat 0 = 0 := by ext a b; simp

theorem e8Khat_one (a b : Fin 8) :
    e8Khat 1 a b = !![(2 : ℝ), 2, 3, 3, 4, 4, 5, 6; 2, 4, 4, 5, 6, 7, 8,10;
      3, 4, 6, 6, 8, 8,10,12; 3, 5, 6, 8, 9,10,12,15; 4, 6, 8, 9,12,12,15,18;
      4, 7, 8,10,12,14,16,20; 5, 8,10,12,15,16,20,24; 6,10,12,15,18,20,24,30] a b := by
  rw [e8Khat_apply, e8Khat0_apply]; ring

theorem e8Khat_two : e8Khat 2 = e8Khat0 := by ext a b; simp

/-- Half-integrality of `e8Khat r` for `r = 1/2, 1, 3/2, 2`: every entry of `2 • e8Khat r` is a
nonnegative integer (eq. (1339)). -/
theorem two_mul_e8Khat_nat_of_half_int {r : ℝ}
    (hr : r = 1 / 2 ∨ r = 1 ∨ r = 3 / 2 ∨ r = 2) (a b : Fin 8) :
    ∃ m : ℕ, 2 * e8Khat r a b = (m : ℝ) := by
  have hpos : 0 < e8HalfKhat0Z a b := by fin_cases a <;> fin_cases b <;> decide
  have hreal : ((e8HalfKhat0Z a b).toNat : ℝ) = (e8HalfKhat0Z a b : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos.le
  have hcase : ∀ k : ℕ, r = (k : ℝ) / 2 → ∃ m : ℕ, 2 * e8Khat r a b = (m : ℝ) := fun k hk ↦
    ⟨k * (e8HalfKhat0Z a b).toNat, by rw [e8Khat_entry_eq_mul_Z, hk, Nat.cast_mul, hreal]; ring⟩
  rcases hr with rfl | rfl | rfl | rfl
  exacts [hcase 1 (by norm_num), hcase 2 (by norm_num),
    hcase 3 (by norm_num), hcase 4 (by norm_num)]

/-- Converse characterization of half-integrality for `e8Khat r` with `0 < r ≤ 2` (eq. (1339)):
because `e8Khat0 0 2 / 2 - e8Khat0 0 0 / 2 = 3 - 2 = 1`, requiring all entries of `e8Khat r` to be
integer multiples of `1/2` forces `r ∈ {1/2, 1, 3/2, 2}`. -/
theorem e8Khat_half_int_iff {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    (∀ a b : Fin 8, ∃ m : ℕ, 2 * e8Khat r a b = (m : ℝ)) ↔
      r = 1 / 2 ∨ r = 1 ∨ r = 3 / 2 ∨ r = 2 := by
  refine ⟨fun hall ↦ ?_, fun hr a b ↦ two_mul_e8Khat_nat_of_half_int hr a b⟩
  obtain ⟨m00, hm00⟩ := hall 0 0; obtain ⟨m02, hm02⟩ := hall 0 2
  rw [e8Khat_entry_eq_mul_Z, show e8HalfKhat0Z 0 0 = 2 from rfl] at hm00
  rw [e8Khat_entry_eq_mul_Z, show e8HalfKhat0Z 0 2 = 3 from rfl] at hm02
  norm_num at hm00 hm02
  have hle : m00 ≤ m02 := Nat.cast_le (α := ℝ).mp (by linarith)
  have h2r : 2 * r = ((m02 - m00 : ℕ) : ℝ) := by rw [Nat.cast_sub hle]; linarith
  have hk_pos : 0 < m02 - m00 := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hk_le : m02 - m00 ≤ 4 :=
    Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sub hle]; norm_num; linarith)
  rcases (by omega : m02 - m00 = 1 ∨ m02 - m00 = 2 ∨
      m02 - m00 = 3 ∨ m02 - m00 = 4) with hk | hk | hk | hk <;>
    [left; (right; left); (right; right; left); (right; right; right)] <;>
    · rw [hk] at h2r; norm_num at h2r; linarith

/-- Explicit half-integer witness remarks for `n = 1/2` and `n = 3/2` (eq. (1339)). -/
theorem e8Khat_half_int_remarks :
    (∀ a b : Fin 8, ∃ m : ℕ, 2 * e8Khat (1 / 2) a b = (m : ℝ)) ∧
    (∀ a b : Fin 8, ∃ m : ℕ, 2 * e8Khat (3 / 2) a b = (m : ℝ)) ∧
    (e8Khat (1 / 2) 0 0 = 1 ∧ e8Khat (1 / 2) 0 2 = 3 / 2) ∧
    (e8Khat (3 / 2) 0 0 = 3 ∧ e8Khat (3 / 2) 0 2 = 9 / 2) := by
  refine ⟨two_mul_e8Khat_nat_of_half_int (Or.inl rfl),
    two_mul_e8Khat_nat_of_half_int (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩ <;> · simp; norm_num

/-- Universal $E_8$ UV/IR plateaux rewriting in terms of `e8Inc` (eq. (1349)). -/
theorem isPlateauxUV_e8_iff (r : ℝ) (xhat : Fin 8 → ℝ) :
    IsPlateauxUV e8K (e8Khat r) xhat ↔
      (∀ a, 0 < xhat a) ∧
        ∀ a, ∏ b, xhat b ^ (e8Inc a b - (1 : Matrix (Fin 8) (Fin 8) ℝ) a b * 2) =
          ∏ b, (1 + (xhat b)⁻¹) ^ (r * (1 : Matrix (Fin 8) (Fin 8) ℝ) a b - e8Inc a b) := by
  have h := isPlateauxUV_ade_iff e8Inc isUnit_two_sub_e8Inc r xhat
  rwa [← e8K_eq_adeK, ← e8Khat0_eq_adeKhat0, ← e8Khat_def] at h

private lemma isPlateauxUV_e8_sparse_iff (r : ℝ) (xhat : Fin 8 → ℝ) :
    IsPlateauxUV e8K (e8Khat r) xhat ↔
      (∀ a, 0 < xhat a) ∧
        (xhat 0 ^ 2 * (1 + (xhat 0)⁻¹) ^ r = 1 + xhat 2) ∧
        (xhat 1 ^ 2 * (1 + (xhat 1)⁻¹) ^ r = 1 + xhat 5) ∧
        (xhat 2 ^ 2 * (1 + (xhat 2)⁻¹) ^ r = (1 + xhat 0) * (1 + xhat 4)) ∧
        (xhat 3 ^ 2 * (1 + (xhat 3)⁻¹) ^ r = 1 + xhat 7) ∧
        (xhat 4 ^ 2 * (1 + (xhat 4)⁻¹) ^ r = (1 + xhat 2) * (1 + xhat 6)) ∧
        (xhat 5 ^ 2 * (1 + (xhat 5)⁻¹) ^ r = (1 + xhat 1) * (1 + xhat 7)) ∧
        (xhat 6 ^ 2 * (1 + (xhat 6)⁻¹) ^ r = (1 + xhat 4) * (1 + xhat 7)) ∧
        (xhat 7 ^ 2 * (1 + (xhat 7)⁻¹) ^ r = (1 + xhat 3) * (1 + xhat 5) * (1 + xhat 6)) := by
  rw [isPlateauxUV_e8_iff]; refine and_congr_right fun hx ↦ ?_
  have hne : ∀ i, xhat i ≠ 0 := fun i ↦ (hx i).ne'
  have h1ne : ∀ i, 1 + xhat i ≠ 0 := fun i ↦ by linarith [hx i]
  have hinv : ∀ i, (1 + (xhat i)⁻¹) ^ (-1 : ℝ) = xhat i / (1 + xhat i) := fun i ↦ by
    rw [Real.rpow_neg_one]; field_simp [hne i]; ring
  have h8 : ∀ P : Fin 8 → Prop, (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩,
      fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ a ↦ by fin_cases a <;> assumption⟩
  rw [h8]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))) <;> (
      simp only [Fin.prod_univ_eight, e8Inc_eq_ite, Matrix.one_apply]
      norm_num [Real.rpow_zero, Real.rpow_one]
      simp only [hinv]
      constructor <;> intro h <;> field_simp [hne, h1ne] at h ⊢ <;> linear_combination -h)

/-! ### Private Computable Rationals and Tree-Merge Dilogarithm Engine -/

private structure QFrac where
  num : ℤ
  denPred : ℕ
  deriving DecidableEq

private def qDenZ (q : QFrac) : ℤ := (q.denPred + 1 : ℕ)
private def qEval (q : QFrac) : ℝ := (q.num : ℝ) / ((q.denPred + 1 : ℕ) : ℝ)
private def qZero : QFrac := ⟨0, 0⟩
private def qOne : QFrac := ⟨1, 0⟩
private def qHalf : QFrac := ⟨1, 1⟩
private def qRat (n : ℤ) (d : ℕ) : QFrac := if d = 0 ∨ n = 0 then qZero else ⟨n, d - 1⟩
private def qNeg (x : QFrac) : QFrac := ⟨-x.num, x.denPred⟩
private def qAdd (x y : QFrac) : QFrac :=
  if x.denPred = y.denPred then ⟨x.num + y.num, x.denPred⟩
  else if x.num = 0 then y else if y.num = 0 then x
  else ⟨x.num * qDenZ y + y.num * qDenZ x, (x.denPred + 1) * (y.denPred + 1) - 1⟩
private def qSub (x y : QFrac) : QFrac := qAdd x (qNeg y)
private def qMul (x y : QFrac) : QFrac :=
  if x.num = 0 ∨ y.num = 0 then qZero
  else if x.denPred = 0 ∧ x.num = 1 then y else if y.denPred = 0 ∧ y.num = 1 then x
  else ⟨x.num * y.num, (x.denPred + 1) * (y.denPred + 1) - 1⟩
private def qEq (x y : QFrac) : Bool := decide (x.num * qDenZ y = y.num * qDenZ x)
private def qLt (x y : QFrac) : Bool := decide (x.num * qDenZ y < y.num * qDenZ x)
private def qNonneg (x : QFrac) : Bool := decide (0 ≤ x.num)

private lemma qDenR_ne (x : QFrac) : ((x.denPred : ℝ) + 1) ≠ 0 := by positivity
private lemma qEval_zero : qEval qZero = 0 := by simp [qEval, qZero]
private lemma qEval_one : qEval qOne = 1 := by simp [qEval, qOne]
private lemma qEval_half : qEval qHalf = 1 / 2 := by norm_num [qEval, qHalf]
private lemma qEval_neg (x : QFrac) : qEval (qNeg x) = -qEval x := by simp [qEval, qNeg, neg_div]
private lemma qEval_rat (n : ℤ) (d : ℕ) (hd : 0 < d) : qEval (qRat n d) = (n : ℝ) / (d : ℝ) := by
  dsimp only [qRat]; split_ifs with h
  · rcases h with h0 | hn <;> [exact absurd h0 hd.ne'; simp [hn, qEval_zero]]
  · simp [qEval, Nat.sub_add_cancel hd]

private lemma qEval_add (x y : QFrac) : qEval (qAdd x y) = qEval x + qEval y := by
  dsimp only [qAdd]; split_ifs with hden hx0 hy0
  · simp [qEval, hden, add_div]
  · simp [qEval, hx0]
  · simp [qEval, hy0]
  · dsimp only [qEval, qDenZ]
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; push_cast
    field_simp [qDenR_ne x, qDenR_ne y]

private lemma qEval_sub (x y : QFrac) : qEval (qSub x y) = qEval x - qEval y := by
  rw [qSub, qEval_add, qEval_neg, sub_eq_add_neg]

private lemma qEval_mul (x y : QFrac) : qEval (qMul x y) = qEval x * qEval y := by
  dsimp only [qMul]; split_ifs with h0 hx1 hy1
  · rcases h0 with h | h <;> simp [qEval, h, qZero]
  · simp [qEval, hx1.1, hx1.2]
  · simp [qEval, hy1.1, hy1.2]
  · dsimp only [qEval]
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; push_cast
    field_simp [qDenR_ne x, qDenR_ne y]

private lemma qEq_eq {x y : QFrac} (h : qEq x y = true) : qEval x = qEval y :=
  (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast of_decide_eq_true h)
private lemma qLt_lt {x y : QFrac} (h : qLt x y = true) : qEval x < qEval y :=
  (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast of_decide_eq_true h)
private lemma qNonneg_nonneg {x : QFrac} (h : qNonneg x = true) : 0 ≤ qEval x :=
  div_nonneg (by exact_mod_cast of_decide_eq_true h) (by positivity)
private lemma qNonneg_false_nonpos {x : QFrac} (h : qNonneg x = false) : qEval x ≤ 0 := by
  simp only [qNonneg, decide_eq_false_iff_not, not_le] at h
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.le) (by positivity)

private structure DilogStep (α : Type) where
  c : ℤ
  a : α
  b : α
  ab : α
  u : α
  v : α

private def stepTerms {α : Type} (s : DilogStep α) : List (ℤ × α) :=
  [(s.c, s.a), (s.c, s.b), (-s.c, s.ab), (-s.c, s.u), (-s.c, s.v)]

private def stepValid {α : Type} (one : α) (sub mul : α → α → α) (eqFn : α → α → Bool)
    (inUnit : α → Bool) (s : DilogStep α) : Bool :=
  inUnit s.a && inUnit s.b && eqFn (mul s.a s.b) s.ab &&
    eqFn (mul s.u (sub one s.ab)) (mul s.a (sub one s.b)) &&
    eqFn (mul s.v (sub one s.ab)) (mul s.b (sub one s.a))

private def evalDilogList {α : Type} (eval : α → ℝ) (l : List (ℤ × α)) : ℝ :=
  (l.map fun p ↦ ((p.1 : ℝ) / 2) * Real.rogersDilogarithm (eval p.2)).sum

private lemma evalDilogList_cons {α : Type} (eval : α → ℝ) (p : ℤ × α) (l : List (ℤ × α)) :
    evalDilogList eval (p :: l) =
      ((p.1 : ℝ) / 2) * Real.rogersDilogarithm (eval p.2) + evalDilogList eval l := rfl

private lemma evalDilogList_append {α : Type} (eval : α → ℝ) (l1 l2 : List (ℤ × α)) :
    evalDilogList eval (l1 ++ l2) = evalDilogList eval l1 + evalDilogList eval l2 := by
  simp [evalDilogList]

private def insertDilogTerm {α : Type} (eqFn : α → α → Bool) (c : ℤ) (z : α) :
    List (ℤ × α) → List (ℤ × α)
  | [] => if c == 0 then [] else [(c, z)]
  | (c', w) :: rest =>
    if eqFn z w then if c + c' == 0 then rest else (c + c', w) :: rest
    else (c', w) :: insertDilogTerm eqFn c z rest

private lemma evalDilogList_insert {α : Type} (eval : α → ℝ) (eqFn : α → α → Bool)
    (heq : ∀ x y, eqFn x y = true → eval x = eval y) (c : ℤ) (z : α) (l : List (ℤ × α)) :
    evalDilogList eval (insertDilogTerm eqFn c z l) =
      ((c : ℝ) / 2) * Real.rogersDilogarithm (eval z) + evalDilogList eval l := by
  induction l with
  | nil =>
    dsimp [insertDilogTerm]; split_ifs with h
    · simp [evalDilogList, beq_iff_eq.mp h]
    · simp [evalDilogList]
  | cons p rest ih =>
    rcases p with ⟨c', w⟩; dsimp [insertDilogTerm]; split_ifs with hzw hcc
    · have hccR : ((c : ℝ) / 2) + ((c' : ℝ) / 2) = 0 := by
        have h : ((c + c' : ℤ) : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp hcc
        push_cast at h; linarith
      rw [evalDilogList_cons, heq z w hzw]
      linear_combination -Real.rogersDilogarithm (eval w) * hccR
    · rw [evalDilogList_cons, evalDilogList_cons, heq z w hzw]; push_cast; ring
    · rw [evalDilogList_cons, evalDilogList_cons, ih]; ring

private def canonInsert {α : Type} (one half : α) (sub : α → α → α) (eqFn lexLe : α → α → Bool)
    (c : ℤ) (z : α) (st : List (ℤ × α) × ℤ) : List (ℤ × α) × ℤ :=
  if c == 0 then st else if eqFn z half then (st.1, st.2 + c)
  else let oz := sub one z; if lexLe z oz then (insertDilogTerm eqFn c z st.1, st.2)
    else (insertDilogTerm eqFn (-c) oz st.1, st.2 + 2 * c)

private def evalDilogState {α : Type} (eval : α → ℝ) (st : List (ℤ × α) × ℤ) : ℝ :=
  evalDilogList eval st.1 + ((st.2 : ℝ) / 4) * (Real.pi ^ 2 / 6)

private lemma evalDilogState_canonInsert {α : Type} (eval : α → ℝ) (one half : α)
    (sub : α → α → α) (eqFn lexLe : α → α → Bool) (hone : eval one = 1)
    (hhalf : eval half = 1 / 2) (hsub : ∀ x y, eval (sub x y) = eval x - eval y)
    (heq : ∀ x y, eqFn x y = true → eval x = eval y) (c : ℤ) (z : α) (hz0 : 0 < eval z)
    (hz1 : eval z < 1) (st : List (ℤ × α) × ℤ) :
    evalDilogState eval (canonInsert one half sub eqFn lexLe c z st) =
      ((c : ℝ) / 2) * Real.rogersDilogarithm (eval z) + evalDilogState eval st := by
  dsimp only [canonInsert, evalDilogState]; split_ifs with hc0 hzh _
  · simp [beq_iff_eq.mp hc0]
  · rw [heq z half hzh, hhalf, Real.rogersDilogarithm_one_half]; push_cast; ring
  · dsimp only; rw [evalDilogList_insert eval eqFn heq]; ring
  · dsimp only; rw [evalDilogList_insert eval eqFn heq, hsub, hone]; push_cast
    linear_combination -((c : ℝ) / 2) * Real.rogersDilogarithm_add_one_sub hz0.le hz1.le

private def canonChunk {α : Type} (one half : α) (sub : α → α → α) (eqFn lexLe : α → α → Bool)
    (l : List (ℤ × α)) : List (ℤ × α) × ℤ :=
  l.foldl (fun s p ↦ canonInsert one half sub eqFn lexLe p.1 p.2 s) ([], 0)

private lemma evalDilogState_canonChunk {α : Type} (eval : α → ℝ) (one half : α)
    (sub : α → α → α) (eqFn lexLe : α → α → Bool) (hone : eval one = 1)
    (hhalf : eval half = 1 / 2) (hsub : ∀ x y, eval (sub x y) = eval x - eval y)
    (heq : ∀ x y, eqFn x y = true → eval x = eval y) (l : List (ℤ × α))
    (hl : ∀ p ∈ l, 0 < eval p.2 ∧ eval p.2 < 1) :
    evalDilogState eval (canonChunk one half sub eqFn lexLe l) = evalDilogList eval l := by
  have hgen : ∀ st, evalDilogState eval
      (l.foldl (fun s p ↦ canonInsert one half sub eqFn lexLe p.1 p.2 s) st) =
        evalDilogList eval l + evalDilogState eval st := by
    induction l with
    | nil => intro st; simp [evalDilogList]
    | cons p rest ih =>
      intro st; have hp := hl p List.mem_cons_self
      rw [List.foldl_cons, evalDilogList_cons, ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)),
        evalDilogState_canonInsert eval one half sub eqFn lexLe hone hhalf hsub heq
          p.1 p.2 hp.1 hp.2]; ring
  simpa [canonChunk, evalDilogState, evalDilogList] using hgen ([], 0)

private def mergeDilogList {α : Type} (eqFn : α → α → Bool) :
    List (ℤ × α) → List (ℤ × α) → List (ℤ × α)
  | [], l2 => l2
  | (c, z) :: rest, l2 => mergeDilogList eqFn rest (insertDilogTerm eqFn c z l2)

private lemma evalDilogList_merge {α : Type} (eval : α → ℝ) (eqFn : α → α → Bool)
    (heq : ∀ x y, eqFn x y = true → eval x = eval y) (l1 l2 : List (ℤ × α)) :
    evalDilogList eval (mergeDilogList eqFn l1 l2) =
      evalDilogList eval l1 + evalDilogList eval l2 := by
  induction l1 generalizing l2 with
  | nil => simp [mergeDilogList, evalDilogList]
  | cons p rest ih =>
    rcases p with ⟨c, z⟩
    rw [mergeDilogList, ih, evalDilogList_insert eval eqFn heq, evalDilogList_cons]; ring

private def mergeStates {α : Type} (eqFn : α → α → Bool)
    (s1 s2 : List (ℤ × α) × ℤ) : List (ℤ × α) × ℤ :=
  (mergeDilogList eqFn s1.1 s2.1, s1.2 + s2.2)

private lemma evalDilogState_merge {α : Type} (eval : α → ℝ) (eqFn : α → α → Bool)
    (heq : ∀ x y, eqFn x y = true → eval x = eval y) (s1 s2 : List (ℤ × α) × ℤ) :
    evalDilogState eval (mergeStates eqFn s1 s2) =
      evalDilogState eval s1 + evalDilogState eval s2 := by
  simp only [mergeStates, evalDilogState, evalDilogList_merge eval eqFn heq]; push_cast; ring

private lemma evalDilogState_foldl {α : Type} (eval : α → ℝ) (eqFn : α → α → Bool)
    (heq : ∀ x y, eqFn x y = true → eval x = eval y) (xs : List (List (ℤ × α) × ℤ)) :
    evalDilogState eval (xs.foldl (mergeStates eqFn) ([], 0)) =
      (xs.map (evalDilogState eval)).sum := by
  have hfold : ∀ (st : List (ℤ × α) × ℤ) (ys : List (List (ℤ × α) × ℤ)),
      evalDilogState eval (ys.foldl (mergeStates eqFn) st) =
        evalDilogState eval st + (ys.map (evalDilogState eval)).sum := fun st ys ↦ by
    induction ys generalizing st with
    | nil => simp
    | cons y ys ih => rw [List.foldl_cons, ih, evalDilogState_merge eval eqFn heq]; simp; ring
  simpa [evalDilogState, evalDilogList] using hfold ([], 0) xs

private lemma stepTerms_spec {α : Type} (eval : α → ℝ) (s : DilogStep α)
    (ha0 : 0 < eval s.a) (ha1 : eval s.a < 1) (hb0 : 0 < eval s.b) (hb1 : eval s.b < 1)
    (hab : eval s.ab = eval s.a * eval s.b)
    (hu : eval s.u * (1 - eval s.ab) = eval s.a * (1 - eval s.b))
    (hv : eval s.v * (1 - eval s.ab) = eval s.b * (1 - eval s.a)) :
    (∀ p ∈ stepTerms s, 0 < eval p.2 ∧ eval p.2 < 1) ∧ evalDilogList eval (stepTerms s) = 0 := by
  have h1ab : 0 < 1 - eval s.a * eval s.b := by nlinarith
  have hab_Ioo : 0 < eval s.ab ∧ eval s.ab < 1 :=
    hab ▸ ⟨mul_pos ha0 hb0, by nlinarith⟩
  have hu_eq : eval s.u = eval s.a * (1 - eval s.b) / (1 - eval s.a * eval s.b) := by
    rw [← hab]; exact eq_div_of_mul_eq (by linarith [hab_Ioo.2]) hu
  have hv_eq : eval s.v = eval s.b * (1 - eval s.a) / (1 - eval s.a * eval s.b) := by
    rw [← hab]; exact eq_div_of_mul_eq (by linarith [hab_Ioo.2]) hv
  have hu_Ioo : 0 < eval s.u ∧ eval s.u < 1 := by
    rw [hu_eq]
    exact ⟨div_pos (mul_pos ha0 (by linarith)) h1ab, (div_lt_one h1ab).mpr (by nlinarith)⟩
  have hv_Ioo : 0 < eval s.v ∧ eval s.v < 1 := by
    rw [hv_eq]
    exact ⟨div_pos (mul_pos hb0 (by linarith)) h1ab, (div_lt_one h1ab).mpr (by nlinarith)⟩
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · simp only [stepTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab_Ioo, hu_Ioo, hv_Ioo]
  · simp only [stepTerms, evalDilogList, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      add_zero, Int.cast_neg]
    have habel := Real.rogersDilogarithm_abel ha0 ha1 hb0 hb1
    rw [← hu_eq, ← hv_eq, ← hab] at habel; linear_combination ((s.c : ℝ) / 2) * habel

private lemma dilog_identity_of_reduce {α : Type} (eval : α → ℝ) (one half : α)
    (sub mul : α → α → α) (eqFn lexLe : α → α → Bool) (inUnit : α → Bool)
    (hone : eval one = 1) (hhalf : eval half = 1 / 2)
    (hsub : ∀ x y, eval (sub x y) = eval x - eval y)
    (hmul : ∀ x y, eval (mul x y) = eval x * eval y)
    (heq : ∀ x y, eqFn x y = true → eval x = eval y)
    (hunit : ∀ x, inUnit x = true → 0 < eval x ∧ eval x < 1)
    (init : List (ℤ × α)) (steps : List (DilogStep α)) (targetQuarter : ℤ)
    (hinit_b : init.all (fun p ↦ inUnit p.2) = true)
    (hsteps_b : steps.all (stepValid one sub mul eqFn inUnit) = true)
    (hcheck :
      let chunks := canonChunk one half sub eqFn lexLe init ::
        steps.map (fun s ↦ canonChunk one half sub eqFn lexLe (stepTerms s))
      let res := chunks.foldl (mergeStates eqFn) ([], 0)
      res.1 = [] ∧ res.2 == targetQuarter) :
    evalDilogList eval init = ((targetQuarter : ℝ) / 4) * (Real.pi ^ 2 / 6) := by
  obtain ⟨h1, h2⟩ := hcheck; have h2' := beq_iff_eq.mp h2
  have hred := evalDilogState_foldl eval eqFn heq (canonChunk one half sub eqFn lexLe init ::
    steps.map (fun s ↦ canonChunk one half sub eqFn lexLe (stepTerms s)))
  have hcinit := evalDilogState_canonChunk eval one half sub eqFn lexLe hone hhalf hsub heq
    init (fun p hp ↦ hunit p.2 ((List.all_eq_true.mp hinit_b) p hp))
  have hsum0 : (List.map (evalDilogState eval ∘ fun s ↦
      canonChunk one half sub eqFn lexLe (stepTerms s)) steps).sum = 0 :=
    List.sum_eq_zero fun y hy ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      have hv := (List.all_eq_true.mp hsteps_b) s hs
      simp only [stepValid, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨⟨⟨hsa, hsb⟩, hab⟩, hu⟩, hv⟩
      obtain ⟨ha0, ha1⟩ := hunit s.a hsa; obtain ⟨hb0, hb1⟩ := hunit s.b hsb
      have hsp := stepTerms_spec eval s ha0 ha1 hb0 hb1 (by rw [← hmul, heq _ _ hab])
        (by rw [← hone, ← hsub, ← hmul, heq _ _ hu, hmul, hsub, hone])
        (by rw [← hone, ← hsub, ← hmul, heq _ _ hv, hmul, hsub, hone])
      exact (evalDilogState_canonChunk eval one half sub eqFn lexLe
        hone hhalf hsub heq _ hsp.1).trans hsp.2
  dsimp only [evalDilogState] at hred
  rw [h1, h2', evalDilogList, List.map_nil, List.sum_nil, zero_add] at hred
  simp only [List.map_cons, List.map_map, List.sum_cons, hcinit, hsum0, add_zero] at hred
  exact hred.symm

/-! ### Conformal Case ($n = 0$, eqs. (1366)–(1375)) -/

/-- The conformal $n = 0$ IR plateau solution in $\mathbb{Q}(\sqrt{2})$ (eq. (1367)). -/
def e8XIR : Fin 8 → ℝ :=
  ![2 + 2 * Real.sqrt 2, 5 + 4 * Real.sqrt 2, 11 + 8 * Real.sqrt 2, 16 + 12 * Real.sqrt 2,
    42 + 30 * Real.sqrt 2, 56 + 40 * Real.sqrt 2, 152 + 108 * Real.sqrt 2,
    543 + 384 * Real.sqrt 2]

theorem e8XIR_def :
    e8XIR =
      ![2 + 2 * Real.sqrt 2, 5 + 4 * Real.sqrt 2, 11 + 8 * Real.sqrt 2, 16 + 12 * Real.sqrt 2,
        42 + 30 * Real.sqrt 2, 56 + 40 * Real.sqrt 2, 152 + 108 * Real.sqrt 2,
        543 + 384 * Real.sqrt 2] := (rfl)

@[simp]
theorem e8XIR_apply (a : Fin 8) :
    e8XIR a =
      ![2 + 2 * Real.sqrt 2, 5 + 4 * Real.sqrt 2, 11 + 8 * Real.sqrt 2, 16 + 12 * Real.sqrt 2,
        42 + 30 * Real.sqrt 2, 56 + 40 * Real.sqrt 2, 152 + 108 * Real.sqrt 2,
        543 + 384 * Real.sqrt 2] a := (rfl)

/-- `e8XIR` satisfies the $E_8$ IR TBA plateaux equations (eqs. (1349), (1367)). -/
theorem isPlateauxIR_e8 : IsPlateauxIR e8K e8XIR := by
  rw [← isPlateauxUV_zero_iff_isPlateauxIR, ← e8Khat_zero, isPlateauxUV_e8_sparse_iff]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2_sq]
  refine ⟨fun a ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases a <;> dsimp [e8XIR] <;> positivity
  all_goals
    dsimp [e8XIR]; simp only [Real.rpow_zero, mul_one]; rw [← sub_eq_zero]
    ring_nf; simp only [hs2_sq, hs2_cube]; ring

private structure Q2Elem where
  a : QFrac
  b : QFrac

private def q2Q (n0 : ℤ) (d0 : ℕ) (n1 : ℤ) (d1 : ℕ) : Q2Elem := ⟨qRat n0 d0, qRat n1 d1⟩
private def q2Eval (x : Q2Elem) : ℝ := qEval x.a + qEval x.b * Real.sqrt 2
private def q2One : Q2Elem := ⟨qOne, qZero⟩
private def q2Half : Q2Elem := ⟨qHalf, qZero⟩
private def q2Sub (x y : Q2Elem) : Q2Elem := ⟨qSub x.a y.a, qSub x.b y.b⟩
private def q2Mul (x y : Q2Elem) : Q2Elem :=
  ⟨qAdd (qMul x.a y.a) (qMul ⟨2, 0⟩ (qMul x.b y.b)), qAdd (qMul x.a y.b) (qMul x.b y.a)⟩
private def q2Eq (x y : Q2Elem) : Bool := qEq x.a y.a && qEq x.b y.b
private def q2LexLe (x y : Q2Elem) : Bool := qLt x.a y.a || (qEq x.a y.a && !qLt y.b x.b)
private def s2Lo : QFrac := ⟨707, 499⟩
private def s2Hi : QFrac := ⟨283, 199⟩
private def q2Lo (x : Q2Elem) : QFrac := qAdd x.a (qMul x.b (if qNonneg x.b then s2Lo else s2Hi))
private def q2Hi (x : Q2Elem) : QFrac := qAdd x.a (qMul x.b (if qNonneg x.b then s2Hi else s2Lo))
private def q2InUnit (x : Q2Elem) : Bool := qLt qZero (q2Lo x) && qLt (q2Hi x) qOne

private lemma q2Eval_one : q2Eval q2One = 1 := by simp [q2Eval, q2One, qEval_one, qEval_zero]
private lemma q2Eval_half : q2Eval q2Half = 1 / 2 := by
  simp [q2Eval, q2Half, qEval_half, qEval_zero]
private lemma q2Eval_sub (x y : Q2Elem) : q2Eval (q2Sub x y) = q2Eval x - q2Eval y := by
  simp only [q2Eval, q2Sub, qEval_sub]; ring
private lemma q2Eval_mul (x y : Q2Elem) : q2Eval (q2Mul x y) = q2Eval x * q2Eval y := by
  have h2 : qEval (⟨2, 0⟩ : QFrac) = 2 := by norm_num [qEval]
  simp only [q2Eval, q2Mul, qEval_add, qEval_mul, h2]
  rw [← sub_eq_zero]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private lemma q2Eq_eq (x y : Q2Elem) (h : q2Eq x y = true) : q2Eval x = q2Eval y := by
  simp only [q2Eq, Bool.and_eq_true] at h; rw [q2Eval, q2Eval, qEq_eq h.1, qEq_eq h.2]

private lemma q2Eval_mem_Ioo (x : Q2Elem) (hx : q2InUnit x = true) :
    0 < q2Eval x ∧ q2Eval x < 1 := by
  have hs_lo : qEval s2Lo < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num [qEval, s2Lo])
  have hs_hi : Real.sqrt 2 < qEval s2Hi :=
    (Real.sqrt_lt' (by norm_num [qEval, s2Hi])).mpr (by norm_num [qEval, s2Hi])
  simp only [q2InUnit, Bool.and_eq_true] at hx
  have hlo := qLt_lt hx.1; have hhi := qLt_lt hx.2; rw [qEval_zero] at hlo; rw [qEval_one] at hhi
  dsimp only [q2Lo, q2Hi] at hlo hhi; rw [qEval_add, qEval_mul] at hlo hhi; dsimp only [q2Eval]
  split_ifs at hlo hhi with hb
  · have hbr := qNonneg_nonneg hb; exact ⟨by nlinarith, by nlinarith⟩
  · have hbr := qNonneg_false_nonpos (Bool.eq_false_iff.mpr hb)
    exact ⟨by nlinarith, by nlinarith⟩

private def q2InitArr : Fin 8 → Q2Elem :=
  ![q2Q 3 1 (-2) 1, q2Q 3 2 (-1) 1, q2Q 3 4 (-1) 2, q2Q 17 1 (-12) 1,
    q2Q 43 49 (-30) 49, q2Q 57 49 (-40) 49, q2Q 17 9 (-4) 3, q2Q 17 32 (-3) 8]

private def q2InitY : List (ℤ × Q2Elem) := (List.finRange 8).map fun a ↦ (2, q2InitArr a)

private def q2Steps : List (DilogStep Q2Elem) :=
  [⟨2, ⟨⟨-1,0⟩,⟨1,0⟩⟩, ⟨⟨-1,0⟩,⟨1,0⟩⟩, ⟨⟨3,0⟩,⟨-2,0⟩⟩, ⟨⟨1,0⟩,⟨-1,1⟩⟩, ⟨⟨1,0⟩,⟨-1,1⟩⟩⟩,
   ⟨-2, ⟨⟨0,0⟩,⟨1,1⟩⟩, ⟨⟨3,0⟩,⟨-2,0⟩⟩, ⟨⟨-2,0⟩,⟨3,1⟩⟩, ⟨⟨2,2⟩,⟨0,0⟩⟩, ⟨⟨1,0⟩,⟨-2,2⟩⟩⟩,
   ⟨2, ⟨⟨1,1⟩,⟨0,0⟩⟩, ⟨⟨-2,0⟩,⟨2,0⟩⟩, ⟨⟨-1,0⟩,⟨1,0⟩⟩, ⟨⟨1,1⟩,⟨-1,3⟩⟩, ⟨⟨0,0⟩,⟨1,1⟩⟩⟩,
   ⟨2, ⟨⟨2,0⟩,⟨-1,0⟩⟩, ⟨⟨1,3⟩,⟨1,1⟩⟩, ⟨⟨-1,1⟩,⟨3,3⟩⟩, ⟨⟨1,0⟩,⟨-2,2⟩⟩, ⟨⟨2,2⟩,⟨1,5⟩⟩⟩,
   ⟨-2, ⟨⟨-1,0⟩,⟨1,0⟩⟩, ⟨⟨2,0⟩,⟨-1,0⟩⟩, ⟨⟨-4,0⟩,⟨3,0⟩⟩, ⟨⟨3,6⟩,⟨-1,6⟩⟩, ⟨⟨6,6⟩,⟨-2,6⟩⟩⟩,
   ⟨2, ⟨⟨0,0⟩,⟨1,1⟩⟩, ⟨⟨1,0⟩,⟨-1,1⟩⟩, ⟨⟨-1,1⟩,⟨1,1⟩⟩, ⟨⟨3,6⟩,⟨1,6⟩⟩, ⟨⟨5,6⟩,⟨-3,6⟩⟩⟩,
   ⟨2, ⟨⟨1,1⟩,⟨0,0⟩⟩, ⟨⟨3,0⟩,⟨-2,0⟩⟩, ⟨⟨3,1⟩,⟨-1,0⟩⟩, ⟨⟨6,6⟩,⟨-2,6⟩⟩, ⟨⟨-5,6⟩,⟨4,6⟩⟩⟩,
   ⟨2, ⟨⟨1,1⟩,⟨0,0⟩⟩, ⟨⟨3,0⟩,⟨-3,1⟩⟩, ⟨⟨3,1⟩,⟨-3,3⟩⟩, ⟨⟨5,6⟩,⟨-3,6⟩⟩, ⟨⟨-3,6⟩,⟨6,6⟩⟩⟩,
   ⟨-2, ⟨⟨-1,1⟩,⟨1,0⟩⟩, ⟨⟨2,2⟩,⟨0,0⟩⟩, ⟨⟨-1,2⟩,⟨2,2⟩⟩, ⟨⟨1,3⟩,⟨3,7⟩⟩, ⟨⟨1,1⟩,⟨-1,3⟩⟩⟩,
   ⟨-2, ⟨⟨-2,0⟩,⟨2,0⟩⟩, ⟨⟨1,3⟩,⟨0,0⟩⟩, ⟨⟨-1,1⟩,⟨1,1⟩⟩, ⟨⟨-3,6⟩,⟨6,6⟩⟩, ⟨⟨5,13⟩,⟨-3,13⟩⟩⟩,
   ⟨2, ⟨⟨3,1⟩,⟨-1,0⟩⟩, ⟨⟨3,6⟩,⟨1,6⟩⟩, ⟨⟨5,13⟩,⟨-3,13⟩⟩, ⟨⟨10,2⟩,⟨-7,2⟩⟩, ⟨⟨-1,2⟩,⟨2,2⟩⟩⟩,
   ⟨2, ⟨⟨3,3⟩,⟨-1,1⟩⟩, ⟨⟨12,6⟩,⟨-4,6⟩⟩, ⟨⟨13,6⟩,⟨-9,6⟩⟩, ⟨⟨5,11⟩,⟨-7,23⟩⟩, ⟨⟨2,2⟩,⟨1,5⟩⟩⟩,
   ⟨2, ⟨⟨1,3⟩,⟨0,0⟩⟩, ⟨⟨-16,0⟩,⟨12,0⟩⟩, ⟨⟨-4,0⟩,⟨3,0⟩⟩, ⟨⟨13,27⟩,⟨-9,27⟩⟩, ⟨⟨-6,6⟩,⟨9,6⟩⟩⟩,
   ⟨-2, ⟨⟨3,3⟩,⟨-1,1⟩⟩, ⟨⟨3,6⟩,⟨-1,6⟩⟩, ⟨⟨13,27⟩,⟨-9,27⟩⟩, ⟨⟨10,2⟩,⟨-7,2⟩⟩, ⟨⟨-5,2⟩,⟨4,2⟩⟩⟩,
   ⟨2, ⟨⟨-8,8⟩,⟨4,2⟩⟩, ⟨⟨15,31⟩,⟨3,7⟩⟩, ⟨⟨7,11⟩,⟨7,23⟩⟩, ⟨⟨-5,2⟩,⟨4,2⟩⟩, ⟨⟨1,3⟩,⟨3,7⟩⟩⟩,
   ⟨2, ⟨⟨5,6⟩,⟨-3,6⟩⟩, ⟨⟨5,6⟩,⟨-3,6⟩⟩, ⟨⟨43,48⟩,⟨-30,48⟩⟩, ⟨⟨1,2⟩,⟨-1,5⟩⟩, ⟨⟨1,2⟩,⟨-1,5⟩⟩⟩,
   ⟨2, ⟨⟨-1,1⟩,⟨1,0⟩⟩, ⟨⟨-5,6⟩,⟨4,6⟩⟩, ⟨⟨3,1⟩,⟨-1,0⟩⟩, ⟨⟨12,6⟩,⟨-4,6⟩⟩, ⟨⟨57,48⟩,⟨-40,48⟩⟩⟩]

/-- Exact sum of Rogers dilogarithms at `n = 0`: `∑ a, L((1 + e8XIR a)⁻¹) = π^2 / 12`
(eq. (1375)). -/
theorem sum_rogersDilogarithm_e8XIR :
    ∑ a : Fin 8, Real.rogersDilogarithm ((1 + e8XIR a)⁻¹) = Real.pi ^ 2 / 12 := by
  have hid := dilog_identity_of_reduce q2Eval q2One q2Half q2Sub q2Mul q2Eq q2LexLe q2InUnit
    q2Eval_one q2Eval_half q2Eval_sub q2Eval_mul q2Eq_eq q2Eval_mem_Ioo q2InitY q2Steps 2
    (by decide) (by decide) (by decide)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy : ∀ a : Fin 8, (1 + e8XIR a)⁻¹ = q2Eval (q2InitArr a) := fun a ↦ by
    apply inv_eq_of_mul_eq_one_left
    fin_cases a <;> (
      dsimp [e8XIR, q2InitArr, q2Q, q2Eval]
      rw [qEval_rat _ _ (by decide), qEval_rat _ _ (by decide)]
      norm_num; ring_nf; rw [hs2]; ring)
  have hsum : evalDilogList q2Eval q2InitY =
      ∑ a : Fin 8, Real.rogersDilogarithm ((1 + e8XIR a)⁻¹) := by
    have h2 : ((2 : ℤ) : ℝ) / 2 = 1 := by norm_num
    simp only [q2InitY, evalDilogList, List.map_map, Function.comp_def, h2, one_mul,
      ← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hy a]
  rw [hsum] at hid; rw [hid]; norm_num; ring

/-- The IR central charge of the magnetic $E_8$ TBA equals `1 / 2` (eq. (1399)). -/
theorem cIR_e8 : cIR e8XIR = 1 / 2 := by
  rw [cIR_apply, cIRFromY_apply, sum_rogersDilogarithm_e8XIR]
  field_simp [Real.pi_ne_zero]; norm_num

/-- The $E_8$ IR central charge matches the level-1 GKO coset `c([E_8]_1)` (eq. (1208)). -/
theorem cIR_e8_eq_gko : cIR e8XIR = gkoCosetCentralCharge .E8 1 := by rw [cIR_e8, gko_E8_one]

/-- In the conformal $n = 0$ case, `cUV e8XIR e8XIR = 1 / 2 = cIR e8XIR` (eq. (1375)). -/
theorem cUV_e8_conformal : cUV e8XIR e8XIR = 1 / 2 ∧ cUV e8XIR e8XIR = cIR e8XIR := by
  have hc : cUV e8XIR e8XIR = 1 / 2 := by
    rw [cUV_apply, cUVFromY_apply, sum_rogersDilogarithm_e8XIR, cIR_e8]
    field_simp [Real.pi_ne_zero]; norm_num
  exact ⟨hc, hc.trans cIR_e8.symm⟩

/-! ### Minimal Case ($n = 1$, eqs. (1384)–(1402)) -/

/-- Fundamental angle `θ₁₁ = π / 11`. -/
def θ₁₁ : ℝ := Real.pi / 11

theorem θ₁₁_def : θ₁₁ = Real.pi / 11 := (rfl)

/-- Algebraic generator `u₁₁ = 2 * cos (π / 11)` of $\mathbb{Q}(\cos(\pi/11))$. -/
def u₁₁ : ℝ := 2 * Real.cos θ₁₁

theorem u₁₁_def : u₁₁ = 2 * Real.cos θ₁₁ := (rfl)

/-- Sine ratio `s₁₁ k = sin (k * π / 11) / sin (π / 11)`. -/
def s₁₁ (k : ℕ) : ℝ := Real.sin ((k : ℝ) * θ₁₁) / Real.sin θ₁₁

theorem s₁₁_def : s₁₁ = fun k : ℕ ↦ Real.sin ((k : ℝ) * θ₁₁) / Real.sin θ₁₁ := (rfl)

@[simp]
theorem s₁₁_apply (k : ℕ) : s₁₁ k = Real.sin ((k : ℝ) * θ₁₁) / Real.sin θ₁₁ := (rfl)

private lemma sin_θ₁₁_pos : 0 < Real.sin θ₁₁ :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by norm_num))
    (div_lt_self Real.pi_pos (by norm_num))
private lemma s₁₁_one : s₁₁ 1 = 1 := by
  rw [s₁₁_apply, Nat.cast_one, one_mul, div_self sin_θ₁₁_pos.ne']
private lemma s₁₁_two : s₁₁ 2 = u₁₁ := by
  rw [s₁₁_apply, Nat.cast_ofNat, two_mul, Real.sin_add, u₁₁_def]
  field_simp [sin_θ₁₁_pos.ne']; ring
private lemma s₁₁_succ_succ (k : ℕ) : s₁₁ (k + 2) = u₁₁ * s₁₁ (k + 1) - s₁₁ k := by
  rw [s₁₁_apply, s₁₁_apply, s₁₁_apply, u₁₁_def]
  have hk2 : ((k + 2 : ℕ) : ℝ) * θ₁₁ = ((k + 1 : ℕ) : ℝ) * θ₁₁ + θ₁₁ := by push_cast; ring
  have hk0 : ((k : ℕ) : ℝ) * θ₁₁ = ((k + 1 : ℕ) : ℝ) * θ₁₁ - θ₁₁ := by push_cast; ring
  rw [hk2, hk0, Real.sin_add, Real.sin_sub]; field_simp [sin_θ₁₁_pos.ne']; ring
private lemma s₁₁_six_eq_five : s₁₁ 6 = s₁₁ 5 := by
  rw [s₁₁_apply, s₁₁_apply,
    show ((6 : ℕ) : ℝ) * θ₁₁ = Real.pi - ((5 : ℕ) : ℝ) * θ₁₁ by rw [θ₁₁_def]; push_cast; ring,
    Real.sin_pi_sub]

/-- Minimal polynomial `u₁₁^5 - u₁₁^4 - 4*u₁₁^3 + 3*u₁₁^2 + 3*u₁₁ - 1 = 0` for
`u₁₁ = 2 * cos (π / 11)`. -/
theorem u₁₁_minpoly :
    u₁₁ ^ 5 - u₁₁ ^ 4 - 4 * u₁₁ ^ 3 + 3 * u₁₁ ^ 2 + 3 * u₁₁ - 1 = 0 := by
  have h3 : s₁₁ 3 = u₁₁ ^ 2 - 1 := by rw [s₁₁_succ_succ 1, s₁₁_two, s₁₁_one]; ring
  have h4 : s₁₁ 4 = u₁₁ ^ 3 - 2 * u₁₁ := by rw [s₁₁_succ_succ 2, h3, s₁₁_two]; ring
  have h5 : s₁₁ 5 = u₁₁ ^ 4 - 3 * u₁₁ ^ 2 + 1 := by rw [s₁₁_succ_succ 3, h4, h3]; ring
  have h6 : s₁₁ 6 = u₁₁ ^ 5 - 4 * u₁₁ ^ 3 + 3 * u₁₁ := by rw [s₁₁_succ_succ 4, h5, h4]; ring
  linarith [s₁₁_six_eq_five]

private lemma u₁₁_bounds : (95949 / 50000 : ℝ) < u₁₁ ∧ u₁₁ < 191899 / 100000 := by
  have hu_gt : (17 / 10 : ℝ) < u₁₁ := by
    have hcos : Real.cos (Real.pi / 6) < Real.cos θ₁₁ := Real.strictAntiOn_cos
      ⟨by rw [θ₁₁_def]; positivity, by rw [θ₁₁_def]; linarith [Real.pi_pos]⟩
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [θ₁₁_def]; linarith [Real.pi_pos])
    have h3 : (17 / 10 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [u₁₁_def, Real.cos_pi_div_six] at *; linarith
  let q : ℝ → ℝ := fun s ↦ (1257 / 2000 : ℝ) * s + (1439 / 100 : ℝ) * s ^ 2 +
    (181 / 10 : ℝ) * s ^ 3 + (15 / 2 : ℝ) * s ^ 4 + s ^ 5
  have hq_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → q a ≤ q b := fun a b ha hab ↦ by
    dsimp only [q]
    linarith [pow_le_pow_left₀ ha hab 2, pow_le_pow_left₀ ha hab 3,
      pow_le_pow_left₀ ha hab 4, pow_le_pow_left₀ ha hab 5]
  have hp : ∀ t : ℝ, q (t - 17 / 10) = t ^ 5 - t ^ 4 - 4 * t ^ 3 + 3 * t ^ 2 + 3 * t -
      1 + 103553 / 100000 := fun t ↦ by dsimp only [q]; ring
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · have hq := hq_mono _ _ (sub_nonneg.mpr hu_gt.le) (sub_le_sub_right (not_lt.mp hle) _)
    rw [hp, hp, u₁₁_minpoly] at hq; norm_num at hq
  · have hq := hq_mono _ _ (by norm_num : (0 : ℝ) ≤ 191899 / 100000 - 17 / 10)
      (sub_le_sub_right (not_lt.mp hge) _)
    rw [hp, hp, u₁₁_minpoly] at hq; norm_num at hq

/-- The minimal $n = 1$ UV plateau solution in $\mathbb{Q}(\cos(\pi/11))$ (eqs. (1384)–(1391)).
-/
def e8XMin : Fin 8 → ℝ :=
  ![s₁₁ 4, s₁₁ 2 * s₁₁ 5, s₁₁ 4 * (1 + s₁₁ 4) - 1, s₁₁ 2 * s₁₁ 3 * s₁₁ 5,
    s₁₁ 4 * (s₁₁ 5) ^ 2, (s₁₁ 2 * s₁₁ 5) * (1 + s₁₁ 2 * s₁₁ 5) - 1,
    (s₁₁ 4 * (s₁₁ 5) ^ 2) * (1 + s₁₁ 4 * (s₁₁ 5) ^ 2) / (1 + (s₁₁ 4 * (1 + s₁₁ 4) - 1)) - 1,
    (s₁₁ 2 * s₁₁ 3 * s₁₁ 5) * (1 + s₁₁ 2 * s₁₁ 3 * s₁₁ 5) - 1]

theorem e8XMin_def :
    e8XMin =
      ![s₁₁ 4, s₁₁ 2 * s₁₁ 5, s₁₁ 4 * (1 + s₁₁ 4) - 1, s₁₁ 2 * s₁₁ 3 * s₁₁ 5,
        s₁₁ 4 * (s₁₁ 5) ^ 2, (s₁₁ 2 * s₁₁ 5) * (1 + s₁₁ 2 * s₁₁ 5) - 1,
        (s₁₁ 4 * (s₁₁ 5) ^ 2) * (1 + s₁₁ 4 * (s₁₁ 5) ^ 2) / (1 + (s₁₁ 4 * (1 + s₁₁ 4) - 1)) - 1,
        (s₁₁ 2 * s₁₁ 3 * s₁₁ 5) * (1 + s₁₁ 2 * s₁₁ 3 * s₁₁ 5) - 1] := (rfl)

@[simp]
theorem e8XMin_apply (a : Fin 8) :
    e8XMin a =
      ![s₁₁ 4, s₁₁ 2 * s₁₁ 5, s₁₁ 4 * (1 + s₁₁ 4) - 1, s₁₁ 2 * s₁₁ 3 * s₁₁ 5,
        s₁₁ 4 * (s₁₁ 5) ^ 2, (s₁₁ 2 * s₁₁ 5) * (1 + s₁₁ 2 * s₁₁ 5) - 1,
        (s₁₁ 4 * (s₁₁ 5) ^ 2) * (1 + s₁₁ 4 * (s₁₁ 5) ^ 2) / (1 + (s₁₁ 4 * (1 + s₁₁ 4) - 1)) - 1,
        (s₁₁ 2 * s₁₁ 3 * s₁₁ 5) * (1 + s₁₁ 2 * s₁₁ 3 * s₁₁ 5) - 1] a := (rfl)

private structure Q11Elem where
  c0 : QFrac
  c1 : QFrac
  c2 : QFrac
  c3 : QFrac
  c4 : QFrac

private def q11Q (d : ℕ) (c0 c1 c2 c3 c4 : ℤ) : Q11Elem :=
  ⟨qRat c0 d, qRat c1 d, qRat c2 d, qRat c3 d, qRat c4 d⟩
private def q11Eval (x : Q11Elem) : ℝ :=
  qEval x.c0 + qEval x.c1 * u₁₁ + qEval x.c2 * u₁₁ ^ 2 +
    qEval x.c3 * u₁₁ ^ 3 + qEval x.c4 * u₁₁ ^ 4
private def q11One : Q11Elem := ⟨qOne, qZero, qZero, qZero, qZero⟩
private def q11Half : Q11Elem := ⟨qHalf, qZero, qZero, qZero, qZero⟩
private def q11U : Q11Elem := ⟨qZero, qOne, qZero, qZero, qZero⟩
private def q11Add (x y : Q11Elem) : Q11Elem :=
  ⟨qAdd x.c0 y.c0, qAdd x.c1 y.c1, qAdd x.c2 y.c2, qAdd x.c3 y.c3, qAdd x.c4 y.c4⟩
private def q11Sub (x y : Q11Elem) : Q11Elem :=
  ⟨qSub x.c0 y.c0, qSub x.c1 y.c1, qSub x.c2 y.c2, qSub x.c3 y.c3, qSub x.c4 y.c4⟩

private def q11Mul (x y : Q11Elem) : Q11Elem :=
  let a := qAdd; let s := qSub; let m := qMul
  let d0 := m x.c0 y.c0; let d1 := a (m x.c0 y.c1) (m x.c1 y.c0)
  let d2 := a (a (m x.c0 y.c2) (m x.c1 y.c1)) (m x.c2 y.c0)
  let d3 := a (a (m x.c0 y.c3) (m x.c1 y.c2)) (a (m x.c2 y.c1) (m x.c3 y.c0))
  let d4 := a (a (a (m x.c0 y.c4) (m x.c1 y.c3)) (a (m x.c2 y.c2) (m x.c3 y.c1))) (m x.c4 y.c0)
  let d5 := a (a (m x.c1 y.c4) (m x.c2 y.c3)) (a (m x.c3 y.c2) (m x.c4 y.c1))
  let d6 := a (a (m x.c2 y.c4) (m x.c3 y.c3)) (m x.c4 y.c2)
  let d7 := a (m x.c3 y.c4) (m x.c4 y.c3); let d8 := m x.c4 y.c4
  let e7 := a d7 d8; let e6 := a (a d6 (m ⟨4, 0⟩ d8)) e7
  let e5 := a (a (s d5 (m ⟨3, 0⟩ d8)) (m ⟨4, 0⟩ e7)) e6
  ⟨a d0 e5, s (a d1 e6) (m ⟨3, 0⟩ e5), s (s (a d2 e7) (m ⟨3, 0⟩ e6)) (m ⟨3, 0⟩ e5),
   a (s (s (a d3 d8) (m ⟨3, 0⟩ e7)) (m ⟨3, 0⟩ e6)) (m ⟨4, 0⟩ e5),
   a (a (s (s d4 (m ⟨3, 0⟩ d8)) (m ⟨3, 0⟩ e7)) (m ⟨4, 0⟩ e6)) e5⟩

private def q11Eq (x y : Q11Elem) : Bool :=
  qEq x.c0 y.c0 && qEq x.c1 y.c1 && qEq x.c2 y.c2 && qEq x.c3 y.c3 && qEq x.c4 y.c4
private def q11LexLe (x y : Q11Elem) : Bool :=
  qLt x.c0 y.c0 || (qEq x.c0 y.c0 && (qLt x.c1 y.c1 || (qEq x.c1 y.c1 &&
    (qLt x.c2 y.c2 || (qEq x.c2 y.c2 && (qLt x.c3 y.c3 || (qEq x.c3 y.c3 && !qLt y.c4 x.c4)))))))

private def qPow (x : QFrac) : ℕ → QFrac
  | 0 => qOne
  | n + 1 => qMul x (qPow x n)
private def u0Q : QFrac := ⟨95949, 49999⟩
private def u1Q : QFrac := ⟨191899, 99999⟩
private def q11Pick (c a b : QFrac) : QFrac := qMul c (if qNonneg c then a else b)
private def q11Lo (x : Q11Elem) : QFrac :=
  qAdd x.c0 (qAdd (qAdd (q11Pick x.c1 u0Q u1Q) (q11Pick x.c2 (qPow u0Q 2) (qPow u1Q 2)))
    (qAdd (q11Pick x.c3 (qPow u0Q 3) (qPow u1Q 3)) (q11Pick x.c4 (qPow u0Q 4) (qPow u1Q 4))))
private def q11Hi (x : Q11Elem) : QFrac :=
  qAdd x.c0 (qAdd (qAdd (q11Pick x.c1 u1Q u0Q) (q11Pick x.c2 (qPow u1Q 2) (qPow u0Q 2)))
    (qAdd (q11Pick x.c3 (qPow u1Q 3) (qPow u0Q 3)) (q11Pick x.c4 (qPow u1Q 4) (qPow u0Q 4))))
private def q11InUnit (x : Q11Elem) : Bool := qLt qZero (q11Lo x) && qLt (q11Hi x) qOne

private lemma q11Eval_one : q11Eval q11One = 1 := by simp [q11Eval, q11One, qEval_one, qEval_zero]
private lemma q11Eval_half : q11Eval q11Half = 1 / 2 := by
  simp [q11Eval, q11Half, qEval_half, qEval_zero]
private lemma q11Eval_add (x y : Q11Elem) : q11Eval (q11Add x y) = q11Eval x + q11Eval y := by
  simp only [q11Eval, q11Add, qEval_add]; ring
private lemma q11Eval_sub (x y : Q11Elem) : q11Eval (q11Sub x y) = q11Eval x - q11Eval y := by
  simp only [q11Eval, q11Sub, qEval_sub]; ring
private lemma q11Eq_eq (x y : Q11Elem) (h : q11Eq x y = true) : q11Eval x = q11Eval y := by
  simp only [q11Eq, Bool.and_eq_true] at h
  rw [q11Eval, q11Eval, qEq_eq h.1.1.1.1, qEq_eq h.1.1.1.2,
    qEq_eq h.1.1.2, qEq_eq h.1.2, qEq_eq h.2]

private lemma q11Eval_mul (x y : Q11Elem) : q11Eval (q11Mul x y) = q11Eval x * q11Eval y := by
  have h3 : qEval (⟨3, 0⟩ : QFrac) = 3 := by norm_num [qEval]
  have h4 : qEval (⟨4, 0⟩ : QFrac) = 4 := by norm_num [qEval]
  simp only [q11Eval, q11Mul, qEval_add, qEval_sub, qEval_mul, h3, h4]
  linear_combination
    -(qEval x.c4 * qEval y.c4 * u₁₁ ^ 3 +
      (qEval x.c3 * qEval y.c4 + qEval x.c4 * qEval y.c3 + qEval x.c4 * qEval y.c4) * u₁₁ ^ 2 +
      (qEval x.c2 * qEval y.c4 + qEval x.c3 * qEval y.c3 + qEval x.c4 * qEval y.c2 +
        5 * (qEval x.c4 * qEval y.c4) + qEval x.c3 * qEval y.c4 + qEval x.c4 * qEval y.c3) * u₁₁ +
      (qEval x.c1 * qEval y.c4 + qEval x.c2 * qEval y.c3 + qEval x.c3 * qEval y.c2 +
        qEval x.c4 * qEval y.c1 + 5 * (qEval x.c3 * qEval y.c4 + qEval x.c4 * qEval y.c3) +
        6 * (qEval x.c4 * qEval y.c4) + qEval x.c2 * qEval y.c4 + qEval x.c3 * qEval y.c3 +
        qEval x.c4 * qEval y.c2)) * u₁₁_minpoly

private lemma q11Pick_bounds (c : QFrac) {a b : QFrac} {t : ℝ}
    (ha : qEval a ≤ t) (hb : t ≤ qEval b) :
    qEval (q11Pick c a b) ≤ qEval c * t ∧ qEval c * t ≤ qEval (q11Pick c b a) := by
  rw [q11Pick, q11Pick, qEval_mul, qEval_mul]; split_ifs with hc
  · have hcr := qNonneg_nonneg hc
    exact ⟨mul_le_mul_of_nonneg_left ha hcr, mul_le_mul_of_nonneg_left hb hcr⟩
  · have hcr := qNonneg_false_nonpos (Bool.eq_false_iff.mpr hc)
    exact ⟨mul_le_mul_of_nonpos_left hb hcr, mul_le_mul_of_nonpos_left ha hcr⟩

private lemma qEval_qPow (x : QFrac) (k : ℕ) : qEval (qPow x k) = qEval x ^ k := by
  induction k with
  | zero => simp [qPow, qEval_one]
  | succ k ih => rw [qPow, qEval_mul, ih, pow_succ']

private lemma q11Eval_bounds (x : Q11Elem) :
    qEval (q11Lo x) ≤ q11Eval x ∧ q11Eval x ≤ qEval (q11Hi x) := by
  obtain ⟨hlo, hhi⟩ := u₁₁_bounds
  have hu0 : (0 : ℝ) ≤ qEval u0Q := by norm_num [qEval, u0Q]
  have hu1 : qEval u0Q ≤ u₁₁ ∧ u₁₁ ≤ qEval u1Q :=
    ⟨by norm_num [qEval, u0Q]; linarith, by norm_num [qEval, u1Q]; linarith⟩
  have hp : ∀ k : ℕ, qEval (qPow u0Q k) ≤ u₁₁ ^ k ∧ u₁₁ ^ k ≤ qEval (qPow u1Q k) := fun k ↦ by
    rw [qEval_qPow, qEval_qPow]
    exact ⟨pow_le_pow_left₀ hu0 hu1.1 k, pow_le_pow_left₀ (by linarith) hu1.2 k⟩
  let pb (c : QFrac) (k : ℕ) := q11Pick_bounds c (hp k).1 (hp k).2
  have b1 := q11Pick_bounds x.c1 hu1.1 hu1.2
  dsimp only [q11Lo, q11Hi, q11Eval]; simp only [qEval_add]
  exact ⟨by linarith [b1.1, (pb x.c2 2).1, (pb x.c3 3).1, (pb x.c4 4).1],
    by linarith [b1.2, (pb x.c2 2).2, (pb x.c3 3).2, (pb x.c4 4).2]⟩

private lemma q11Eval_mem_Ioo (x : Q11Elem) (hx : q11InUnit x = true) :
    0 < q11Eval x ∧ q11Eval x < 1 := by
  simp only [q11InUnit, Bool.and_eq_true] at hx
  have hlo := qLt_lt hx.1; have hhi := qLt_lt hx.2; rw [qEval_zero] at hlo; rw [qEval_one] at hhi
  exact ⟨lt_of_lt_of_le hlo (q11Eval_bounds x).1, lt_of_le_of_lt (q11Eval_bounds x).2 hhi⟩

private lemma q11Eval_q11Q_one (c0 c1 c2 c3 c4 : ℤ) :
    q11Eval (q11Q 1 c0 c1 c2 c3 c4) =
      (c0 : ℝ) + (c1 : ℝ) * u₁₁ + (c2 : ℝ) * u₁₁ ^ 2 +
        (c3 : ℝ) * u₁₁ ^ 3 + (c4 : ℝ) * u₁₁ ^ 4 := by
  simp [q11Eval, q11Q, qEval_rat _ 1 Nat.one_pos]

private lemma s11_q11_evals :
    s₁₁ 2 = q11Eval q11U ∧ s₁₁ 3 = q11Eval (q11Q 1 (-1) 0 1 0 0) ∧
    s₁₁ 4 = q11Eval (q11Q 1 0 (-2) 0 1 0) ∧ s₁₁ 5 = q11Eval (q11Q 1 1 0 (-3) 0 1) := by
  have hs2 : s₁₁ 2 = q11Eval q11U := by rw [s₁₁_two]; simp [q11Eval, q11U, qEval_zero, qEval_one]
  have hs3 : s₁₁ 3 = q11Eval (q11Q 1 (-1) 0 1 0 0) := by
    rw [s₁₁_succ_succ 1, s₁₁_two, s₁₁_one, q11Eval_q11Q_one]; push_cast; ring
  have hs4 : s₁₁ 4 = q11Eval (q11Q 1 0 (-2) 0 1 0) := by
    rw [s₁₁_succ_succ 2, s₁₁_two, hs3, q11Eval_q11Q_one, q11Eval_q11Q_one]; push_cast; ring
  have hs5 : s₁₁ 5 = q11Eval (q11Q 1 1 0 (-3) 0 1) := by
    rw [s₁₁_succ_succ 3, hs4, hs3, q11Eval_q11Q_one, q11Eval_q11Q_one, q11Eval_q11Q_one]
    push_cast; ring
  exact ⟨hs2, hs3, hs4, hs5⟩

private def q11X : Fin 8 → Q11Elem
  | 0 => q11Q 1 0 (-2) 0 1 0 | 1 => q11Q 1 1 (-2) (-3) 1 1
  | 2 => q11Q 1 0 (-4) (-2) 2 1 | 3 => q11Q 1 1 (-3) (-5) 2 2
  | 4 => q11Q 1 2 (-6) (-9) 4 4 | 5 => q11Q 1 2 (-7) (-11) 5 5
  | 6 => q11Q 1 6 (-15) (-27) 11 12 | 7 => q11Q 1 17 (-45) (-78) 32 35

private lemma q11X_eval (a : Fin 8) : q11Eval (q11X a) = e8XMin a := by
  obtain ⟨hs2, hs3, hs4, hs5⟩ := s11_q11_evals
  have h2 : s₁₁ 4 * (1 + s₁₁ 4) - 1 = q11Eval (q11X 2) := by
    rw [hs4, ← q11Eval_one, ← q11Eval_add, ← q11Eval_mul, ← q11Eval_sub]
    exact q11Eq_eq _ _ (by decide)
  have h4 : s₁₁ 4 * s₁₁ 5 ^ 2 = q11Eval (q11X 4) := by
    rw [hs4, hs5, sq, ← q11Eval_mul, ← q11Eval_mul]; exact q11Eq_eq _ _ (by decide)
  fin_cases a <;> dsimp [e8XMin, q11X]
  rotate_left 6
  · have hden : 0 < 1 + q11Eval (q11X 2) := by
      have hc := qLt_lt (by decide : qLt qZero (q11Lo (q11X 2)) = true)
      rw [qEval_zero] at hc; linarith [(q11Eval_bounds (q11X 2)).1]
    have hdiv := q11Eq_eq _ _ (by decide : q11Eq
      (q11Mul (q11Add (q11X 6) q11One) (q11Add q11One (q11X 2)))
      (q11Mul (q11X 4) (q11Add q11One (q11X 4))) = true)
    rw [q11Eval_mul, q11Eval_mul, q11Eval_add, q11Eval_add, q11Eval_add, q11Eval_one] at hdiv
    rw [h2, h4, (div_eq_iff hden.ne').mpr hdiv.symm, add_sub_cancel_right]; rfl
  all_goals simp only [hs2, hs3, hs4, hs5, sq, ← q11Eval_one, ← q11Eval_add, ← q11Eval_sub,
    ← q11Eval_mul]
  all_goals exact q11Eq_eq _ _ (by decide)

/-- Every component of `e8XMin` is strictly positive, with `3.22 < e8XMin 0 < 3.24`
(eq. (1381)). -/
theorem e8XMin_pos (a : Fin 8) : 0 < e8XMin a := by
  have hall : (List.finRange 8).all (fun i ↦ qLt qZero (q11Lo (q11X i))) = true := by decide
  have hi := qLt_lt ((List.all_eq_true.mp hall) a (List.mem_finRange a))
  rw [qEval_zero] at hi; rw [← q11X_eval a]; exact lt_of_lt_of_le hi (q11Eval_bounds (q11X a)).1

theorem e8XMin_zero_bounds : (322 / 100 : ℝ) < e8XMin 0 ∧ e8XMin 0 < 324 / 100 := by
  rw [← q11X_eval 0]; obtain ⟨hlo, hhi⟩ := q11Eval_bounds (q11X 0)
  have h1 := qLt_lt (by decide : qLt ⟨322, 99⟩ (q11Lo (q11X 0)) = true)
  have h2 := qLt_lt (by decide : qLt (q11Hi (q11X 0)) ⟨324, 99⟩ = true)
  rw [show qEval ⟨322, 99⟩ = (322 / 100 : ℝ) by norm_num [qEval]] at h1
  rw [show qEval ⟨324, 99⟩ = (324 / 100 : ℝ) by norm_num [qEval]] at h2
  exact ⟨lt_of_lt_of_le h1 hlo, lt_of_le_of_lt hhi h2⟩

/-- `e8XMin 0` is a root of the quintic `x^5 - 2*x^4 - 5*x^3 + 2*x^2 + 4*x + 1 = 0` (eq. (1384)).
-/
theorem e8XMin_zero_quintic :
    e8XMin 0 ^ 5 - 2 * e8XMin 0 ^ 4 - 5 * e8XMin 0 ^ 3 +
      2 * e8XMin 0 ^ 2 + 4 * e8XMin 0 + 1 = 0 := by
  have hx : e8XMin 0 = u₁₁ ^ 3 - 2 * u₁₁ := by
    change s₁₁ 4 = _; rw [s11_q11_evals.2.2.1, q11Eval_q11Q_one]; push_cast; ring
  rw [hx]; linear_combination
    (u₁₁ ^ 10 + u₁₁ ^ 9 - 5 * u₁₁ ^ 8 - 6 * u₁₁ ^ 7 + 8 * u₁₁ ^ 6 + 13 * u₁₁ ^ 5 -
      6 * u₁₁ ^ 4 - 13 * u₁₁ ^ 3 + 4 * u₁₁ ^ 2 + 5 * u₁₁ - 1) * u₁₁_minpoly

/-- `e8XMin` satisfies the minimal $n = 1$ $E_8$ UV plateaux equations (eqs. (1349), (1389)). -/
theorem isPlateauxUV_e8_minimal : IsPlateauxUV e8K (e8Khat 1) e8XMin := by
  rw [isPlateauxUV_e8_sparse_iff]
  have hlhs : ∀ a, e8XMin a ^ 2 * (1 + (e8XMin a)⁻¹) =
      q11Eval (q11Mul (q11X a) (q11Add q11One (q11X a))) := fun a ↦ by
    rw [q11Eval_mul, q11Eval_add, q11Eval_one, q11X_eval]
    linear_combination e8XMin a * mul_inv_cancel₀ (e8XMin_pos a).ne'
  have h1 : ∀ a, 1 + e8XMin a = q11Eval (q11Add q11One (q11X a)) := fun a ↦ by
    rw [q11Eval_add, q11Eval_one, q11X_eval]
  refine ⟨e8XMin_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    simp only [Real.rpow_one, hlhs, h1]; repeat rw [← q11Eval_mul]
    exact q11Eq_eq _ _ (by decide))

/-! #### Cross-Ratio $N = 11$ Telescope and 17-Step Abel Reduction -/

private def cr₁₁ (a b c d : ℕ) : ℝ :=
  Real.sin (((b - a : ℕ) : ℝ) * θ₁₁) * Real.sin (((d - c : ℕ) : ℝ) * θ₁₁) /
    (Real.sin (((c - a : ℕ) : ℝ) * θ₁₁) * Real.sin (((d - b : ℕ) : ℝ) * θ₁₁))

private lemma ptolemy_sin (α β γ : ℝ) :
    Real.sin (α + β) * Real.sin (β + γ) =
      Real.sin α * Real.sin γ + Real.sin (α + β + γ) * Real.sin β := by
  rw [Real.sin_add α β, Real.sin_add β γ, Real.sin_add (α + β) γ,
    Real.cos_add α β, Real.sin_add α β]
  linear_combination Real.sin α * Real.sin γ * Real.sin_sq_add_cos_sq β

private lemma sin_k_θ₁₁_pos {k : ℕ} (hk0 : 0 < k) (hk11 : k < 11) :
    0 < Real.sin ((k : ℝ) * θ₁₁) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by rw [θ₁₁_def]; positivity [Real.pi_pos]) ?_
  rw [θ₁₁_def]
  calc (k : ℝ) * (Real.pi / 11) < 11 * (Real.pi / 11) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hk11) (div_pos Real.pi_pos (by norm_num))
    _ = Real.pi := by ring

private lemma ptolemy_cr₁₁ {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Real.sin (((c - a : ℕ) : ℝ) * θ₁₁) * Real.sin (((d - b : ℕ) : ℝ) * θ₁₁) =
      Real.sin (((b - a : ℕ) : ℝ) * θ₁₁) * Real.sin (((d - c : ℕ) : ℝ) * θ₁₁) +
        Real.sin (((d - a : ℕ) : ℝ) * θ₁₁) * Real.sin (((c - b : ℕ) : ℝ) * θ₁₁) := by
  have heq : ∀ x y z : ℕ, x + y = z →
      ((x : ℕ) : ℝ) * θ₁₁ + ((y : ℕ) : ℝ) * θ₁₁ = ((z : ℕ) : ℝ) * θ₁₁ := fun x y z h ↦ by
    rw [← add_mul]; congr 1; exact_mod_cast h
  simpa only [heq _ _ _ (by omega : b - a + (c - b) = c - a),
    heq _ _ _ (by omega : c - b + (d - c) = d - b),
    heq _ _ _ (by omega : c - a + (d - c) = d - a)] using ptolemy_sin
      (((b - a : ℕ) : ℝ) * θ₁₁) (((c - b : ℕ) : ℝ) * θ₁₁) (((d - c : ℕ) : ℝ) * θ₁₁)

private lemma cr₁₁_mem_Ioo {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 10) :
    0 < cr₁₁ a b c d ∧ cr₁₁ a b c d < 1 := by
  have hs := fun {x y} (hxy : x < y) (hy : y ≤ 10) ↦
    sin_k_θ₁₁_pos (by omega : 0 < y - x) (by omega : y - x < 11)
  have hden := mul_pos (hs (lt_trans hab hbc) (by omega)) (hs (lt_trans hbc hcd) hd)
  have hpt := ptolemy_cr₁₁ hab hbc hcd; dsimp only [cr₁₁]
  refine ⟨div_pos (mul_pos (hs hab (by omega)) (hs hcd hd)) hden, (div_lt_one hden).mpr ?_⟩
  linarith [mul_pos (hs (lt_trans (lt_trans hab hbc) hcd) hd) (hs hbc (by omega))]

private lemma cr₁₁_cocycle {t0 t1 t2 t3 t4 : ℕ}
    (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4) (h4 : t4 ≤ 10) :
    Real.rogersDilogarithm (cr₁₁ t0 t1 t2 t4) + Real.rogersDilogarithm (cr₁₁ t0 t2 t3 t4) =
      Real.rogersDilogarithm (cr₁₁ t0 t1 t3 t4) + Real.rogersDilogarithm (cr₁₁ t0 t1 t2 t3) +
        Real.rogersDilogarithm (cr₁₁ t1 t2 t3 t4) := by
  have hx := cr₁₁_mem_Ioo h01 h12 (lt_trans h23 h34) h4
  have hy := cr₁₁_mem_Ioo (lt_trans h01 h12) h23 h34 h4
  have habel := Real.rogersDilogarithm_abel hx.1 hx.2 hy.1 hy.2
  let S : ℕ → ℕ → ℝ := fun a b ↦ Real.sin (((b - a : ℕ) : ℝ) * θ₁₁)
  have hcr : ∀ a b c d, cr₁₁ a b c d = S a b * S c d / (S a c * S b d) := fun _ _ _ _ ↦ rfl
  have hS : ∀ {a b}, a < b → b ≤ 10 → S a b ≠ 0 := fun {a b} hab hb ↦
    (sin_k_θ₁₁_pos (by omega : 0 < b - a) (by omega : b - a < 11)).ne'
  have h1sub : ∀ {a b c d}, a < b → b < c → c < d → d ≤ 10 →
      1 - cr₁₁ a b c d = S a d * S b c / (S a c * S b d) := fun {a b c d} hab hbc hcd hd ↦ by
    have hpt : S a c * S b d = S a b * S c d + S a d * S b c := ptolemy_cr₁₁ hab hbc hcd
    rw [hcr]; field_simp [hS (lt_trans hab hbc) (by omega), hS (lt_trans hbc hcd) hd]; linarith
  have s02 := hS (by omega : t0 < t2) (by omega); have s14 := hS (by omega : t1 < t4) h4
  have s03 := hS (by omega : t0 < t3) (by omega); have s24 := hS (by omega : t2 < t4) h4
  have s04 := hS (by omega : t0 < t4) h4; have s13 := hS (by omega : t1 < t3) (by omega)
  have hxy : cr₁₁ t0 t1 t2 t4 * cr₁₁ t0 t2 t3 t4 = cr₁₁ t0 t1 t3 t4 := by
    simp only [hcr]; field_simp [s02, s14, s03, s24]
  have h1xy : 1 - cr₁₁ t0 t1 t2 t4 * cr₁₁ t0 t2 t3 t4 =
      S t0 t4 * S t1 t3 / (S t0 t3 * S t1 t4) := hxy ▸ h1sub h01 (by omega) h34 h4
  have hu : cr₁₁ t0 t1 t2 t4 * (1 - cr₁₁ t0 t2 t3 t4) /
      (1 - cr₁₁ t0 t1 t2 t4 * cr₁₁ t0 t2 t3 t4) = cr₁₁ t0 t1 t2 t3 := by
    rw [h1xy, h1sub (by omega) h23 h34 h4, hcr, hcr]; field_simp [s02, s14, s03, s24, s04, s13]
  have hv : cr₁₁ t0 t2 t3 t4 * (1 - cr₁₁ t0 t1 t2 t4) /
      (1 - cr₁₁ t0 t1 t2 t4 * cr₁₁ t0 t2 t3 t4) = cr₁₁ t1 t2 t3 t4 := by
    rw [h1xy, h1sub h01 h12 (by omega) h4, hcr, hcr]; field_simp [s02, s14, s03, s24, s04, s13]
  rwa [hu, hv, hxy] at habel

private lemma cr₁₁_shift (m a b c d : ℕ) :
    cr₁₁ (a + m) (b + m) (c + m) (d + m) = cr₁₁ a b c d := by
  dsimp only [cr₁₁]; simp only [Nat.add_sub_add_right]

private lemma cr₁₁_end_refl {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    cr₁₁ 0 m (m + 1) 10 = 1 - cr₁₁ 0 1 (m + 1) (m + 2) := by
  have hsub : ∀ k : ℕ, k ≤ 10 →
      Real.sin (((10 - k : ℕ) : ℝ) * θ₁₁) = Real.sin (((k + 1 : ℕ) : ℝ) * θ₁₁) := fun k hk ↦ by
    rw [show ((10 - k : ℕ) : ℝ) * θ₁₁ = Real.pi - ((k + 1 : ℕ) : ℝ) * θ₁₁ by
      rw [θ₁₁_def, Nat.cast_sub hk]; push_cast; ring, Real.sin_pi_sub]
  have hpt := ptolemy_sin θ₁₁ (((m : ℕ) : ℝ) * θ₁₁) θ₁₁
  rw [show θ₁₁ + ((m : ℕ) : ℝ) * θ₁₁ = ((m + 1 : ℕ) : ℝ) * θ₁₁ by push_cast; ring,
    show ((m : ℕ) : ℝ) * θ₁₁ + θ₁₁ = ((m + 1 : ℕ) : ℝ) * θ₁₁ by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) * θ₁₁ + θ₁₁ = ((m + 2 : ℕ) : ℝ) * θ₁₁ by push_cast; ring] at hpt
  have hsm1 := (sin_k_θ₁₁_pos (by omega : 0 < m + 1) (by omega : m + 1 < 11)).ne'
  dsimp only [cr₁₁]; simp only [Nat.sub_zero, show m + 2 - (m + 1) = 1 by omega,
    show m + 2 - 1 = m + 1 by omega, hsub (m + 1) (by omega), hsub m (by omega),
    Nat.cast_one, one_mul]
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (mul_ne_zero hsm1 hsm1)]
  linear_combination -hpt

private lemma cr₁₁_symm {r : ℕ} (hr2 : 2 ≤ r) (hr9 : r ≤ 9) :
    cr₁₁ 0 1 (11 - r) (12 - r) = cr₁₁ 0 1 r (r + 1) := by
  have hsin : Real.sin (((11 - r : ℕ) : ℝ) * θ₁₁) = Real.sin ((r : ℝ) * θ₁₁) := by
    rw [show ((11 - r : ℕ) : ℝ) * θ₁₁ = Real.pi - (r : ℝ) * θ₁₁ by
      rw [θ₁₁_def, Nat.cast_sub (by omega : r ≤ 11)]; push_cast; ring, Real.sin_pi_sub]
  dsimp only [cr₁₁]; simp only [Nat.sub_zero, show 12 - r - (11 - r) = 1 by omega,
    show 12 - r - 1 = 11 - r by omega, show r + 1 - r = 1 by omega,
    show r + 1 - 1 = r by omega, hsin]

private lemma sum_Icc_two_five (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 2 5, g j = g 2 + g 3 + g 4 + g 5 := by
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  rw [Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 1), Finset.sum_empty]; ring

private lemma sum_cr₁₁_half :
    ∑ j ∈ Finset.Icc 2 5, Real.rogersDilogarithm (cr₁₁ 0 1 j (j + 1)) =
      4 * Real.pi ^ 2 / 33 := by
  let L := Real.rogersDilogarithm
  let f : ℕ → ℝ := fun r ↦ L (cr₁₁ 0 1 r (r + 1))
  let T : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc (m + 1) 9, L (cr₁₁ 0 m j (j + 1))
  have htel_gen : ∀ (a k : ℕ) (g : ℕ → ℝ), a ≤ k →
      ∑ j ∈ Finset.Icc a k, (g (j + 1) - g j) = g (k + 1) - g a := fun a k g hak ↦ by
    induction k, hak using Nat.le_induction with
    | base => simp
    | succ k _ ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  have hdiff : ∀ m ∈ Finset.Icc 1 8,
      T m - T (m + 1) = Real.pi ^ 2 / 6 - f (m + 1) - ∑ r ∈ Finset.Icc 2 (9 - m), f r := by
    intro m hm; obtain ⟨hm1, hm8⟩ := Finset.mem_Icc.mp hm
    have hT_sub : T m - T (m + 1) = L (cr₁₁ 0 m (m + 1) (m + 2)) +
        ∑ j ∈ Finset.Icc (m + 2) 9,
          (L (cr₁₁ 0 m j (j + 1)) - L (cr₁₁ 0 (m + 1) j (j + 1))) := by
      dsimp only [T]; rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : m + 1 ≤ 9),
        show Finset.Ioc (m + 1) 9 = Finset.Icc (m + 2) 9 by ext; simp; omega,
        show m + 1 + 1 = m + 2 by omega, add_sub_assoc, Finset.sum_sub_distrib]
    have hstep : ∀ j ∈ Finset.Icc (m + 2) 9,
        L (cr₁₁ 0 m j (j + 1)) - L (cr₁₁ 0 (m + 1) j (j + 1)) =
          (L (cr₁₁ 0 m (m + 1) (j + 1)) - L (cr₁₁ 0 m (m + 1) j)) - f (j - m) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hcoc := cr₁₁_cocycle (t0 := 0) (t1 := m) (t2 := m + 1) (t3 := j) (t4 := j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hshift := cr₁₁_shift m 0 1 (j - m) (j - m + 1)
      rw [Nat.zero_add, show 1 + m = m + 1 by omega, show j - m + m = j by omega,
        show j - m + 1 + m = j + 1 by omega] at hshift
      dsimp only [f, L] at *; rw [← hshift]; linarith
    have htel : ∑ j ∈ Finset.Icc (m + 2) 9,
        (L (cr₁₁ 0 m (m + 1) (j + 1)) - L (cr₁₁ 0 m (m + 1) j)) =
          L (cr₁₁ 0 m (m + 1) 10) - L (cr₁₁ 0 m (m + 1) (m + 2)) := by
      rcases eq_or_lt_of_le hm8 with rfl | _ <;>
        [simp; exact htel_gen (m + 2) 9 (fun j ↦ L (cr₁₁ 0 m (m + 1) j)) (by omega)]
    have hshift_sum :
        ∑ j ∈ Finset.Icc (m + 2) 9, f (j - m) = ∑ r ∈ Finset.Icc 2 (9 - m), f r :=
      Finset.sum_bij (fun j _ ↦ j - m) (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun a ha b hb _ ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun r hr ↦ ⟨r + m, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
          by have := (Finset.mem_Icc.mp hr).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, htel, hshift_sum] at hT_sub
    have hcr := cr₁₁_mem_Ioo (by omega : 0 < 1) (by omega : 1 < m + 1)
      (by omega : m + 1 < m + 2) (by omega : m + 2 ≤ 10)
    have href := Real.rogersDilogarithm_add_one_sub hcr.1.le hcr.2.le
    rw [← cr₁₁_end_refl hm1 hm8] at href; dsimp only [f, L] at *; linarith
  have hsymm : ∀ r : ℕ, 2 ≤ r → r ≤ 9 → f (11 - r) = f r := fun r hr2 hr9 ↦ by
    dsimp only [f, L]; rw [show 11 - r + 1 = 12 - r by omega, cr₁₁_symm hr2 hr9]
  have hf9 := hsymm 2 (by decide) (by decide); have hf8 := hsymm 3 (by decide) (by decide)
  have hf7 := hsymm 4 (by decide) (by decide); have hf6 := hsymm 5 (by decide) (by decide)
  have hsum_eq := Finset.sum_congr rfl hdiff
  have htel_T : ∑ m ∈ Finset.Icc 1 8, (T m - T (m + 1)) = T 1 := by
    have hT9 : T 9 = 0 := by dsimp only [T]; simp
    have h := htel_gen 1 8 T (by decide)
    rw [Finset.sum_sub_distrib] at h ⊢; linarith
  have hIcc18 : ∀ g : ℕ → ℝ,
      ∑ m ∈ Finset.Icc 1 8, g m = g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := fun g ↦ by
    repeat rw [Finset.sum_Icc_succ_top (by decide)]
    rw [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]; ring
  rw [htel_T] at hsum_eq; change ∑ j ∈ Finset.Icc 2 9, f j = _ at hsum_eq
  conv_rhs at hsum_eq => rw [hIcc18]
  norm_num at hsum_eq
  repeat rw [Finset.sum_Icc_succ_top (by decide)] at hsum_eq
  simp only [Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 1), Finset.sum_empty] at hsum_eq
  change ∑ j ∈ Finset.Icc 2 5, f j = 4 * Real.pi ^ 2 / 33
  rw [sum_Icc_two_five]; linarith [hsum_eq, hf6, hf7, hf8, hf9]

private def q11Y : Fin 8 → Q11Elem
  | 0 => q11Q 1 2 1 (-1) 0 0 | 1 => q11Q 1 1 0 (-2) (-1) 1
  | 2 => q11Q 1 (-3) (-4) 1 1 0 | 3 => q11Q 1 3 (-4) (-8) 1 2
  | 4 => q11Q 11 12 13 7 (-5) (-2) | 5 => q11Q 1 4 0 (-3) 1 0
  | 6 => q11Q 11 21 (-35) 15 16 (-9) | 7 => q11Q 1 (-9) 7 10 (-2) (-2)

private def q11CR : Fin 4 → Q11Elem :=
  ![q11Q 1 12 5 (-13) (-2) 3, q11Q 1 3 (-8) 5 3 (-2),
    q11Q 1 2 4 3 (-1) (-1), q11Q 1 2 (-1) 0 0 0]

private def q11InitY : List (ℤ × Q11Elem) :=
  ((List.finRange 8).map fun a ↦ (2, q11Y a)) ++ ((List.finRange 4).map fun j ↦ (-2, q11CR j))

private def q11Steps : List (DilogStep Q11Elem) :=
  [⟨-1, q11Q 1 (-2) 3 1 (-1) 0, q11Q 1 (-2) 3 1 (-1) 0,
     q11Q 1 3 (-8) 5 3 (-2), q11Q 1 12 5 (-13) (-2) 3, q11Q 1 12 5 (-13) (-2) 3⟩,
   ⟨1, q11Q 1 (-1) (-4) (-3) 1 1, q11Q 1 (-1) (-1) 1 0 0,
     q11Q 1 2 3 0 (-1) 0, q11Q 1 2 3 0 (-1) 0, q11Q 1 2 1 (-1) 0 0⟩,
   ⟨2, q11Q 1 (-1) (-4) (-3) 1 1, q11Q 11 (-10) 35 (-15) (-16) 9,
     q11Q 11 3 6 (-12) (-4) 5, q11Q 1 (-3) (-4) 1 1 0, q11Q 1 (-1) 1 0 0 0⟩,
   ⟨1, q11Q 1 3 3 (-4) (-1) 1, q11Q 1 0 2 (-1) 0 0,
     q11Q 1 2 (-1) 0 0 0, q11Q 1 (-2) (-3) 4 1 (-1), q11Q 1 2 (-1) 0 0 0⟩,
   ⟨2, q11Q 1 3 (-3) (-1) 1 0, q11Q 1 1 0 (-2) (-1) 1,
     q11Q 1 2 (-1) 0 0 0, q11Q 1 0 (-1) (-3) 0 1, q11Q 1 3 (-4) (-8) 1 2⟩,
   ⟨2, q11Q 1 (-1) 4 4 (-1) (-1), q11Q 1 2 (-1) 0 0 0,
     q11Q 1 (-1) 6 1 (-2) 0, q11Q 1 (-1) (-1) 1 0 0, q11Q 1 4 0 (-3) 1 0⟩,
   ⟨-1, q11Q 1 2 0 (-4) 0 1, q11Q 1 2 0 (-4) 0 1,
     q11Q 1 2 3 0 (-1) 0, q11Q 1 0 2 1 (-1) 0, q11Q 1 0 2 1 (-1) 0⟩,
   ⟨-2, q11Q 1 (-1) (-4) (-3) 1 1, q11Q 1 3 (-3) (-1) 1 0,
     q11Q 1 (-5) (-2) 8 1 (-2), q11Q 1 (-1) 4 4 (-1) (-1), q11Q 1 3 (-8) 5 3 (-2)⟩,
   ⟨-2, q11Q 1 (-1) (-4) (-3) 1 1, q11Q 1 (-2) (-3) 4 1 (-1),
     q11Q 1 6 2 (-8) (-1) 2, q11Q 1 2 0 (-4) 0 1, q11Q 1 2 (-1) 0 0 0⟩,
   ⟨-1, q11Q 1 (-1) (-4) (-3) 1 1, q11Q 1 (-1) 5 (-2) (-2) 1,
     q11Q 1 0 (-1) (-3) 0 1, q11Q 1 (-1) (-1) 1 0 0, q11Q 1 0 2 (-1) 0 0⟩,
   ⟨-1, q11Q 1 (-2) 8 (-5) (-3) 2, q11Q 1 2 3 0 (-1) 0,
     q11Q 1 0 (-1) (-3) 0 1, q11Q 1 (-1) 5 (-2) (-2) 1, q11Q 1 2 1 (-1) 0 0⟩,
   ⟨-2, q11Q 1 3 (-8) 5 3 (-2), q11Q 1 1 2 (-1) (-2) 1,
     q11Q 1 2 (-1) 0 0 0, q11Q 1 (-1) 6 1 (-2) 0, q11Q 1 1 (-2) (-1) 1 0⟩,
   ⟨2, q11Q 11 (-1) (-13) (-7) 5 2, q11Q 1 10 (-7) (-10) 2 2,
     q11Q 1 (-4) (-1) 11 1 (-3), q11Q 11 8 (-6) 12 4 (-5), q11Q 1 1 6 (-3) (-2) 1⟩,
   ⟨2, q11Q 1 (-2) 3 1 (-1) 0, q11Q 1 (-2) (-3) 4 1 (-1),
     q11Q 1 1 8 (-6) (-3) 2, q11Q 1 2 1 (-1) 0 0, q11Q 1 3 1 (-3) (-1) 1⟩,
   ⟨2, q11Q 1 2 (-4) (-4) 1 1, q11Q 1 1 2 (-1) (-2) 1,
     q11Q 1 1 0 (-2) (-1) 1, q11Q 1 0 (-6) 3 2 (-1), q11Q 1 3 3 (-4) (-1) 1⟩,
   ⟨2, q11Q 1 2 (-4) (-4) 1 1, q11Q 1 2 3 0 (-1) 0,
     q11Q 1 5 (-7) (-18) 1 5, q11Q 1 2 (-1) 0 0 0, q11Q 1 (-2) (-1) 3 1 (-1)⟩,
   ⟨2, q11Q 1 0 0 2 1 (-1), q11Q 1 (-4) (-1) 11 1 (-3),
     q11Q 1 (-4) 7 18 (-1) (-5), q11Q 1 0 2 (-1) 0 0, q11Q 1 0 (-8) 6 3 (-2)⟩]

/-- Exact sum of Rogers dilogarithms at `n = 1`: `∑ a, L((1 + e8XMin a)⁻¹) = 4 * π^2 / 33`
(eq. (1393)). -/
theorem sum_rogersDilogarithm_e8XMin :
    ∑ a : Fin 8, Real.rogersDilogarithm ((1 + e8XMin a)⁻¹) = 4 * Real.pi ^ 2 / 33 := by
  have hid := dilog_identity_of_reduce q11Eval q11One q11Half q11Sub q11Mul q11Eq q11LexLe
    q11InUnit q11Eval_one q11Eval_half q11Eval_sub q11Eval_mul q11Eq_eq q11Eval_mem_Ioo
    q11InitY q11Steps 0 (by decide) (by decide) (by decide)
  have hmul_eq : (List.finRange 8).all
      (fun a ↦ q11Eq (q11Mul (q11Y a) (q11Add q11One (q11X a))) q11One) = true := by decide
  have hy : ∀ a : Fin 8, (1 + e8XMin a)⁻¹ = q11Eval (q11Y a) := fun a ↦ by
    apply inv_eq_of_mul_eq_one_left
    have ha := (List.all_eq_true.mp hmul_eq) a (List.mem_finRange a)
    rw [← q11X_eval a, ← q11Eval_one, ← q11Eval_add, ← q11Eval_mul, q11Eq_eq _ _ ha]
  obtain ⟨hs2, hs3, hs4, hs5⟩ := s11_q11_evals
  have hcr_inv : ∀ (j : ℕ) (p q : Q11Elem), s₁₁ j = q11Eval p →
      q11Eq (q11Mul q (q11Mul p p)) q11One = true → cr₁₁ 0 1 j (j + 1) = q11Eval q :=
    fun j p q hp heq ↦ by
      have hform : cr₁₁ 0 1 j (j + 1) = (s₁₁ j ^ 2)⁻¹ := by
        dsimp only [cr₁₁]; rw [s₁₁_apply]; simp only [Nat.sub_zero,
          show j + 1 - j = 1 by omega, show j + 1 - 1 = j by omega, Nat.cast_one, one_mul, ← sq,
          div_pow, inv_div]
      rw [hform]; apply inv_eq_of_mul_eq_one_left
      rw [hp, sq, ← q11Eval_mul, ← q11Eval_mul, ← q11Eval_one]; exact q11Eq_eq _ _ heq
  have hcr_sum := sum_cr₁₁_half
  rw [sum_Icc_two_five,
    hcr_inv 2 _ (q11CR 0) hs2 (by decide), hcr_inv 3 _ (q11CR 1) hs3 (by decide),
    hcr_inv 4 _ (q11CR 2) hs4 (by decide), hcr_inv 5 _ (q11CR 3) hs5 (by decide)] at hcr_sum
  have hinit8 : evalDilogList q11Eval ((List.finRange 8).map fun a ↦ (2, q11Y a)) =
      ∑ a : Fin 8, Real.rogersDilogarithm (q11Eval (q11Y a)) := by
    have h2 : ((2 : ℤ) : ℝ) / 2 = 1 := by norm_num
    simp only [evalDilogList, List.map_map, Function.comp_def, h2, one_mul, ← Fin.sum_univ_def]
  have htail : evalDilogList q11Eval ((List.finRange 4).map fun j ↦ (-2, q11CR j)) =
      -(∑ j : Fin 4, Real.rogersDilogarithm (q11Eval (q11CR j))) := by
    have hm2 : ((-2 : ℤ) : ℝ) / 2 = -1 := by norm_num
    simp only [evalDilogList, List.map_map, Function.comp_def, hm2, neg_one_mul,
      ← Fin.sum_univ_def, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_four] at htail
  dsimp only [q11InitY] at hid; rw [evalDilogList_append, hinit8, htail] at hid
  rw [Finset.sum_congr rfl fun a _ ↦ by rw [hy a]]; norm_num at hid; linarith [hid, hcr_sum]

/-- The minimal $n = 1$ UV central charge is `21 / 22` (eqs. (1393), (1399)). -/
theorem cUV_e8_minimal : cUV e8XMin e8XIR = 21 / 22 := by
  rw [cUV_apply, cUVFromY_apply, sum_rogersDilogarithm_e8XMin, cIR_e8]
  field_simp [Real.pi_ne_zero]; norm_num

/-- Strict $c$-theorem check for the minimal $E_8$ RG flow: `c_IR < c_UV`. -/
theorem cIR_lt_cUV_e8_minimal : cIR e8XIR < cUV e8XMin e8XIR := by
  rw [cIR_e8, cUV_e8_minimal]; norm_num

/-- Identification of the minimal $E_8$ UV central charge with `c([E_8]_2)` and the `p = 9`
unitary minimal model (eqs. (1394)–(1399)). -/
theorem cUV_e8_minimal_eq_coset :
    cUV e8XMin e8XIR = gkoCosetCentralCharge .E8 2 ∧
      cUV e8XMin e8XIR = unitaryMinimalCentralCharge 9 :=
  ⟨cUV_e8_minimal.trans gko_E8_two.symm,
   cUV_e8_minimal.trans (gko_E8_two.symm.trans gko_E8_two_eq_unitaryMinimal_nine.1)⟩

/-- Complete minimal-case summary (eqs. (1399), (1402), and line 1422):
`c_IR = 1/2 = c([E_8]_1)`, `c_UV = 21/22 = c([E_8]_2) = c(M_9)`, `Γ_UV = 2/11`, and
`Δ(J_fsusy) = 31/16`. -/
theorem e8_minimal_coset_data :
    cIR e8XIR = 1 / 2 ∧ cIR e8XIR = gkoCosetCentralCharge .E8 1 ∧
    cUV e8XMin e8XIR = 21 / 22 ∧ cUV e8XMin e8XIR = gkoCosetCentralCharge .E8 2 ∧
    cUV e8XMin e8XIR = unitaryMinimalCentralCharge 9 ∧
    gkoRelDim .E8 2 = 2 / 11 ∧ gkoFsusySpin .E8 = 31 / 16 :=
  ⟨cIR_e8, cIR_e8_eq_gko, cUV_e8_minimal, cUV_e8_minimal_eq_coset.1,
    cUV_e8_minimal_eq_coset.2, gkoRelDim_E8_two, gkoFsusySpin_E8⟩

/-! ### Saturated ($n = 2$) and Diagonal ($\hat{K} = -K$) Cases (eqs. (1410)–(1434)) -/

/-- At `n = 2`, `e8K + e8Khat 2 = 1` (eq. (1410)). -/
theorem e8K_add_e8Khat_two : e8K + e8Khat 2 = 1 := by rw [e8Khat_two, e8K_add_e8Khat0]

/-- There is no strictly positive UV plateaux solution in the saturated `n = 2` $E_8$ case
(eq. (1410)). -/
theorem not_isPlateauxUV_e8_saturated (xhat : Fin 8 → ℝ) :
    ¬ IsPlateauxUV e8K (e8Khat 2) xhat := by
  rw [(eq_sub_iff_add_eq').mpr e8K_add_e8Khat_two]
  exact not_isPlateauxUV_saturated (by decide : 0 < 8) e8K xhat

/-- Saturated boundary UV central charge `c_UV = 31 / 2 = c(E_{8;2})` (eqs. (1411), (1416)). -/
theorem cUV_e8_saturated : cUVFromY (fun _ ↦ 1) e8XIR = 31 / 2 := by
  rw [cUVFromY_saturated, cIR_e8]; norm_num

theorem cUV_e8_saturated_eq_wzw : cUVFromY (fun _ ↦ 1) e8XIR = wzwCentralCharge .E8 2 := by
  rw [cUV_e8_saturated, wzw_E8_two]

/-- Complete saturated-case summary (eqs. (1410)–(1422)): `e8K + e8Khat 2 = 1`, nonexistence of
positive solutions, `c_UV = 31/2 = c(E_{8;2})`, and fractional SUSY spin `31/16`. -/
theorem e8_saturated :
    e8K + e8Khat 2 = 1 ∧ (∀ xhat : Fin 8 → ℝ, ¬ IsPlateauxUV e8K (e8Khat 2) xhat) ∧
    cUVFromY (fun _ ↦ 1) e8XIR = 31 / 2 ∧
    cUVFromY (fun _ ↦ 1) e8XIR = wzwCentralCharge .E8 2 ∧ gkoFsusySpin .E8 = 31 / 16 :=
  ⟨e8K_add_e8Khat_two, not_isPlateauxUV_e8_saturated, cUV_e8_saturated,
    cUV_e8_saturated_eq_wzw, gkoFsusySpin_E8⟩

/-- In the diagonal case `Khat = -e8K`, `xhat a = 1` for all `a` is the unique positive UV
plateaux solution (eq. (1429)). -/
theorem isPlateauxUV_e8_diagonal_iff (xhat : Fin 8 → ℝ) :
    IsPlateauxUV e8K (-e8K) xhat ↔ ∀ a, xhat a = 1 :=
  isPlateauxUV_diagonal_iff e8K xhat

/-- Diagonal $E_8$ UV central charge `c_UV = 15 / 2` (eq. (1433)). -/
theorem cUV_e8_diagonal : cUV (fun _ ↦ (1 : ℝ)) e8XIR = 15 / 2 := by
  rw [cUV_diagonal, cIR_e8]; norm_num

/-- Identification of the diagonal $E_8$ UV central charge with
`c(Pf_2) = c(E_{8;2}) - c(E_{8;1})` (eqs. (1430), (1433)). -/
theorem cUV_e8_diagonal_eq_parafermion :
    cUV (fun _ ↦ (1 : ℝ)) e8XIR = parafermionCentralCharge .E8 2 ∧
      cUV (fun _ ↦ (1 : ℝ)) e8XIR = wzwCentralCharge .E8 2 - wzwCentralCharge .E8 1 :=
  cUV_diagonal_eq_parafermion TauCeti.DynkinType.valid_E8 TauCeti.DynkinType.isSimplyLaced_E8
    rfl cIR_e8_eq_gko

/-- Complete diagonal-case summary (eqs. (1429)–(1433)). -/
theorem e8_diagonal :
    (∀ xhat : Fin 8 → ℝ, IsPlateauxUV e8K (-e8K) xhat ↔ ∀ a, xhat a = 1) ∧
    cUV (fun _ ↦ (1 : ℝ)) e8XIR = 15 / 2 ∧
    cUV (fun _ ↦ (1 : ℝ)) e8XIR = parafermionCentralCharge .E8 2 ∧
    cUV (fun _ ↦ (1 : ℝ)) e8XIR = wzwCentralCharge .E8 2 - wzwCentralCharge .E8 1 :=
  ⟨isPlateauxUV_e8_diagonal_iff, cUV_e8_diagonal, cUV_e8_diagonal_eq_parafermion.1,
    cUV_e8_diagonal_eq_parafermion.2⟩

end Papers.arxiv_2205_10905

end

end
