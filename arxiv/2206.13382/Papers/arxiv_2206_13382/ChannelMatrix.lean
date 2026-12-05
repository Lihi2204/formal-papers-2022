module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "Multicarrier
   Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions",
   arXiv:2206.13382 (v1), https://arxiv.org/abs/2206.13382. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13382.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand

import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalent Delay-Doppler Domain Channel Matrix for ODDM

Vectorized symbol-wise input-output relation `y = H x + z` (eq. (8)) and block-structured
`MN × MN` equivalent delay-Doppler (DD) domain channel matrix `H` (eq. (9)) from Section III-A
of Hai Lin and Jinhong Yuan, *Multicarrier Modulation on Delay-Doppler Plane: Achieving
Orthogonality with Fine Resolutions* (`arXiv:2206.13382v1`).

## Main definitions

- `dopplerOffset`, `DDChannelGrid`: signed Doppler bin index `k̂ = k - K - 1 ∈ {-K, ..., K}`
  (with 0-indexed `k : Fin (2 * K + 1)`) and `(2K + 1) × L` DD channel grid `G`.
- `cyclicShiftPowVec`, `cyclicShiftPow`, `cyclicShiftMatrix`: integer powers `C^s` of the
  `N × N` cyclic permutation matrix `C` realized via `Matrix.circulant`.
- `ddSubBlock`: `N × N` sub-block `H_l^m` governing interference from the `(m - l)`-th ODDM
  symbol onto the `m`-th ODDM symbol across all Doppler paths at delay `l`.
- `cpPhaseDiagMatrix`: `N × N` diagonal phase rotation matrix `D` induced by a `T`-cyclic
  shift across the frame boundary `m - l < 0`.
- `ddEquivalentChannelMatrix`: `MN × MN` equivalent DD domain channel matrix `H` (eq. (9)).
- `ddCyclicShiftSymbol`: cyclic-shifted DD symbol `X̃(ṁ, ṅ)` including the CP phase factor.

## Main theorems

- `cyclicShiftPow_mulVec`, `cyclicShiftPow_zero`, `cyclicShiftPow_add`: cyclic shift action on
  vectors and the group homomorphism law `C^(s + t) = C^s * C^t`.
- `ddSubBlock_isCirculant`, `ddSubBlock_single_path`, `ddSubBlock_eq_zero`: circulant, single-path
  scaled cyclic permutation, and zero-subblock structure of `H_l^m`.
- `ddEquivalentChannelMatrix_mulVec`: vectorized DD channel input-output identity `H x`
  matching the sample-wise DD input-output sum (eqs. (7)–(8)).
- `ddEquivalentChannelMatrix_isBlockCirculant_of_N_eq_one`,
  `ddEquivalentChannelMatrix_isBlockCyclicBanded`: block-circulant specialization when `N = 1`
  for delay-only channels and block cyclic bandedness for general `L ≤ M`.
- `ddEquivalentChannelMatrix_row_nnz_le`, `ddEquivalentChannelMatrix_row_nnz_eq`: row sparsity
  bound (`≤ P`) and exact row sparsity (`= P` when `2 * K < N`) matching `nnz(G)`.

## Source correspondence

From `icc2022_CR.tex` (`arXiv:2206.13382v1`):
- Section III-A (`icc2022_CR.tex:595-612`): `ddCyclicShiftSymbol`, `dopplerOffset`,
  `DDChannelGrid`, `cyclicShiftPow`, `ddSubBlock`, `cpPhaseDiagMatrix`.
- Section III-A, eqs. (8)–(9) (`icc2022_CR.tex:614-636`): `ddEquivalentChannelMatrix`,
  `ddEquivalentChannelMatrix_mulVec`, `ddSubBlock_isCirculant`, `ddSubBlock_single_path`,
  `ddSubBlock_eq_zero`, `ddEquivalentChannelMatrix_isBlockCirculant_of_N_eq_one`.
- Section III-B (`icc2022_CR.tex:642`): `ddEquivalentChannelMatrix_row_nnz_le`,
  `ddEquivalentChannelMatrix_row_nnz_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_13382

open scoped Matrix

/-! ### 1. DD Channel Grid and Cyclic Shift Matrices -/

/-- Signed Doppler bin offset `k̂ = (k : ℤ) - K ∈ {-K, ..., K}` for 0-indexed
`k : Fin (2 * K + 1)` (Section III-A, `icc2022_CR.tex:606`). -/
def dopplerOffset (K : ℕ) (k : Fin (2 * K + 1)) : ℤ :=
  (k : ℤ) - (K : ℤ)

theorem dopplerOffset_def (K : ℕ) (k : Fin (2 * K + 1)) :
    dopplerOffset K k = (k : ℤ) - (K : ℤ) := by
  unfold dopplerOffset; rfl

theorem dopplerOffset_mem_Icc (K : ℕ) (k : Fin (2 * K + 1)) :
    -(K : ℤ) ≤ dopplerOffset K k ∧ dopplerOffset K k ≤ (K : ℤ) := by
  rw [dopplerOffset_def]
  have hk : (k : ℕ) < 2 * K + 1 := k.isLt
  omega

/-- The `(2K + 1) × L` delay-Doppler channel grid matrix `G` with entries `g(k, l)`
(Section III-A, `icc2022_CR.tex:602`). -/
abbrev DDChannelGrid (L K : ℕ) := Fin (2 * K + 1) → Fin L → ℂ

/-- First column of the `s`-th integer power `C^s` of the `N × N` cyclic shift matrix. -/
def cyclicShiftPowVec (N : ℕ) (s : ℤ) : Fin N → ℂ :=
  fun i : Fin N ↦ if (i : ℤ) ≡ s [ZMOD (N : ℤ)] then (1 : ℂ) else 0

theorem cyclicShiftPowVec_def (N : ℕ) (s : ℤ) :
    cyclicShiftPowVec N s = fun i : Fin N ↦ if (i : ℤ) ≡ s [ZMOD (N : ℤ)] then (1 : ℂ) else 0 := by
  unfold cyclicShiftPowVec; rfl

@[simp]
theorem cyclicShiftPowVec_apply (N : ℕ) (s : ℤ) (i : Fin N) :
    cyclicShiftPowVec N s i = if (i : ℤ) ≡ s [ZMOD (N : ℤ)] then 1 else 0 := by
  rw [cyclicShiftPowVec_def]

/-- The `s`-th integer power `C^s` of the `N × N` cyclic permutation matrix `C`, defined as a
circulant matrix over `Fin N` (`icc2022_CR.tex:607-608`). -/
def cyclicShiftPow (N : ℕ) (s : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant (cyclicShiftPowVec N s)

theorem cyclicShiftPow_def (N : ℕ) (s : ℤ) :
    cyclicShiftPow N s = Matrix.circulant (cyclicShiftPowVec N s) := by
  unfold cyclicShiftPow; rfl

@[simp]
theorem cyclicShiftPow_apply (N : ℕ) (s : ℤ) (i j : Fin N) :
    cyclicShiftPow N s i j = cyclicShiftPowVec N s (i - j) := by
  rw [cyclicShiftPow_def, Matrix.circulant_apply]

/-- The fundamental `N × N` cyclic permutation matrix `C = C^1` (`icc2022_CR.tex:608`). -/
def cyclicShiftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  cyclicShiftPow N 1

theorem cyclicShiftMatrix_def (N : ℕ) :
    cyclicShiftMatrix N = cyclicShiftPow N 1 := by
  unfold cyclicShiftMatrix; rfl

private lemma natMod_int_modEq (a : ℤ) (N : ℕ) [NeZero N] :
    ((Int.natMod a N : ℕ) : ℤ) ≡ a [ZMOD (N : ℤ)] := by
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h0 : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a hN
  rw [Int.natMod, Int.toNat_of_nonneg h0]
  simp [Int.ModEq]

private lemma eq_of_modEq_of_bounds {x y : ℤ} {N : ℕ}
    (hmod : x ≡ y [ZMOD (N : ℤ)]) (hx0 : 0 ≤ x) (hxN : x < (N : ℤ))
    (hy0 : 0 ≤ y) (hyN : y < (N : ℤ)) : x = y := by
  have heq : x % (N : ℤ) = y % (N : ℤ) := hmod
  rwa [Int.emod_eq_of_lt hx0 hxN, Int.emod_eq_of_lt hy0 hyN] at heq

private lemma fin_sub_int_modEq (N : ℕ) (i j : Fin N) :
    (((i - j : Fin N) : ℕ) : ℤ) ≡ (i : ℤ) - (j : ℤ) [ZMOD (N : ℤ)] := by
  have hj : (j : ℕ) < N := j.isLt
  have hval : ((i - j : Fin N) : ℕ) = (N - (j : ℕ) + (i : ℕ)) % N := Fin.val_sub i j
  have hmod1 : (((N - (j : ℕ) + (i : ℕ)) % N : ℕ) : ℤ) ≡
      ((N - (j : ℕ) + (i : ℕ) : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
    simp [Int.ModEq, Int.natCast_emod]
  have hcast : ((N - (j : ℕ) + (i : ℕ) : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) + (N : ℤ) := by
    omega
  rw [hval]
  refine hmod1.trans ?_
  rw [hcast]
  exact Int.add_modEq_right (n := (N : ℤ)) (a := (i : ℤ) - (j : ℤ))

private lemma fin_sub_modEq_iff_eq_natMod (N : ℕ) [NeZero N] (s : ℤ) (i j : Fin N) :
    (((i - j : Fin N) : ℕ) : ℤ) ≡ s [ZMOD (N : ℤ)] ↔
      j = ⟨Int.natMod ((i : ℤ) - s) N, Int.natMod_lt (NeZero.ne N)⟩ := by
  have hsub : (((i - j : Fin N) : ℕ) : ℤ) ≡ (i : ℤ) - (j : ℤ) [ZMOD (N : ℤ)] :=
    fin_sub_int_modEq N i j
  have hnatMod : ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) ≡ (i : ℤ) - s [ZMOD (N : ℤ)] :=
    natMod_int_modEq ((i : ℤ) - s) N
  constructor
  · intro h
    have h1 : (i : ℤ) - (j : ℤ) ≡ s [ZMOD (N : ℤ)] := hsub.symm.trans h
    have h2 : (j : ℤ) ≡ (i : ℤ) - s [ZMOD (N : ℤ)] := by
      have h3 := Int.ModEq.sub_left (i : ℤ) h1
      simpa using h3
    have h3 : (j : ℤ) ≡ ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) [ZMOD (N : ℤ)] :=
      h2.trans hnatMod.symm
    have hj0 : 0 ≤ (j : ℤ) := Int.natCast_nonneg _
    have hjN : (j : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j.isLt
    have hm0 : 0 ≤ ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) := Int.natCast_nonneg _
    have hmN : ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) < (N : ℤ) :=
      Int.ofNat_lt.mpr (Int.natMod_lt (NeZero.ne N))
    have heq : (j : ℤ) = ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) :=
      eq_of_modEq_of_bounds h3 hj0 hjN hm0 hmN
    exact Fin.ext (Int.ofNat.inj heq)
  · intro hj
    subst hj
    refine hsub.trans ?_
    have h2 : (i : ℤ) - ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) ≡
        (i : ℤ) - ((i : ℤ) - s) [ZMOD (N : ℤ)] :=
      Int.ModEq.sub_left (i : ℤ) hnatMod
    simpa using h2

/-- Multiplying a vector `v : Fin N → ℂ` by `C^s` shifts its index cyclically by `-s` modulo `N`. -/
theorem cyclicShiftPow_mulVec (N : ℕ) [NeZero N] (s : ℤ) (v : Fin N → ℂ) (i : Fin N) :
    (cyclicShiftPow N s *ᵥ v) i =
      v ⟨Int.natMod ((i : ℤ) - s) N, Int.natMod_lt (NeZero.ne N)⟩ := by
  let j₀ : Fin N := ⟨Int.natMod ((i : ℤ) - s) N, Int.natMod_lt (NeZero.ne N)⟩
  have hmod : (((i - j₀ : Fin N) : ℕ) : ℤ) ≡ s [ZMOD (N : ℤ)] :=
    (fin_sub_modEq_iff_eq_natMod N s i j₀).mpr rfl
  simp only [Matrix.mulVec, dotProduct, cyclicShiftPow_apply, cyclicShiftPowVec_apply]
  rw [Finset.sum_eq_single j₀]
  · rw [ite_eq_left hmod, one_mul]
  · intro j _ hj
    have hnot : ¬ (((i - j : Fin N) : ℕ) : ℤ) ≡ s [ZMOD (N : ℤ)] := by
      rw [fin_sub_modEq_iff_eq_natMod]
      exact hj
    rw [ite_eq_right (fun h ↦ False.elim (hnot h)), zero_mul]
  · intro hj; exact False.elim (hj (Finset.mem_univ j₀))

/-- Zero power `C^0` is the `N × N` identity matrix. -/
theorem cyclicShiftPow_zero (N : ℕ) :
    cyclicShiftPow N 0 = 1 := by
  have hvec : cyclicShiftPowVec N 0 = fun i : Fin N ↦ if i.1 = 0 then (1 : ℂ) else 0 := by
    ext i
    simp only [cyclicShiftPowVec_apply, Int.ModEq, Int.zero_emod]
    have hi0 : 0 ≤ (i : ℤ) := Int.natCast_nonneg _
    have hiN : (i : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr i.isLt
    have hemod : (i : ℤ) % (N : ℤ) = (i : ℤ) := Int.emod_eq_of_lt hi0 hiN
    by_cases h0 : i.1 = 0
    · simp [h0]
    · have hmod : ¬ ((i : ℤ) % (N : ℤ) = 0) := by rw [hemod]; omega
      simp [h0, hmod]
  rw [cyclicShiftPow_def, hvec, Matrix.Fin.circulant_ite]

/-- Group homomorphism law `C^(s + t) = C^s * C^t` for integer powers of the cyclic shift. -/
theorem cyclicShiftPow_add (N : ℕ) [NeZero N] (s t : ℤ) :
    cyclicShiftPow N (s + t) = cyclicShiftPow N s * cyclicShiftPow N t := by
  rw [cyclicShiftPow_def, cyclicShiftPow_def, cyclicShiftPow_def, Matrix.Fin.circulant_mul]
  refine congrArg Matrix.circulant ?_
  ext i
  change cyclicShiftPowVec N (s + t) i = (cyclicShiftPow N s *ᵥ cyclicShiftPowVec N t) i
  rw [cyclicShiftPow_mulVec]
  simp only [cyclicShiftPowVec_apply]
  have hnatMod : ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) ≡ (i : ℤ) - s [ZMOD (N : ℤ)] :=
    natMod_int_modEq ((i : ℤ) - s) N
  have hiff : ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) ≡ t [ZMOD (N : ℤ)] ↔
      (i : ℤ) ≡ s + t [ZMOD (N : ℤ)] := by
    constructor
    · intro h
      have h1 : (i : ℤ) - s ≡ t [ZMOD (N : ℤ)] := hnatMod.symm.trans h
      have h2 := Int.ModEq.add_right s h1
      simpa [add_comm] using h2
    · intro h
      refine hnatMod.trans ?_
      have h1 := Int.ModEq.sub_right s h
      simpa using h1
  by_cases hmod : (i : ℤ) ≡ s + t [ZMOD (N : ℤ)]
  · have hmod' := hiff.mpr hmod
    simp [hmod, hmod']
  · have hmod' : ¬ ((Int.natMod ((i : ℤ) - s) N : ℕ) : ℤ) ≡ t [ZMOD (N : ℤ)] :=
      fun h ↦ hmod (hiff.mp h)
    simp [hmod, hmod']

/-- Inverse law `C^(-s) * C^s = 1` for integer powers of the cyclic shift. -/
theorem cyclicShiftPow_neg_mul (N : ℕ) [NeZero N] (s : ℤ) :
    cyclicShiftPow N (-s) * cyclicShiftPow N s = 1 := by
  rw [← cyclicShiftPow_add, neg_add_cancel, cyclicShiftPow_zero]

/-! ### 2. Sub-block Matrices `H_l^m` and Diagonal Phase Matrix `D` -/

/-- Sub-block `N × N` matrix `H_l^m` capturing the interference from the `(m - l)`-th ODDM
symbol onto the `m`-th ODDM symbol across all Doppler paths at delay `l` (`icc2022_CR.tex:607`). -/
def ddSubBlock (P : DDSystemParams) {L K : ℕ} (G : DDChannelGrid L K) (m : Fin P.M)
    (l : Fin L) : Matrix (Fin P.N) (Fin P.N) ℂ :=
  ∑ k : Fin (2 * K + 1),
    (G k l * Complex.exp (2 * Real.pi * Complex.I *
      (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))) •
    cyclicShiftPow P.N (dopplerOffset K k)

theorem ddSubBlock_def (P : DDSystemParams) {L K : ℕ} (G : DDChannelGrid L K)
    (m : Fin P.M) (l : Fin L) :
    ddSubBlock P G m l =
      ∑ k : Fin (2 * K + 1),
        (G k l * Complex.exp (2 * Real.pi * Complex.I *
          (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))) •
        cyclicShiftPow P.N (dopplerOffset K k) := by
  unfold ddSubBlock; rfl

private lemma finset_sum_circulant {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → Fin N → ℂ) :
    ∑ i ∈ s, Matrix.circulant (f i) = Matrix.circulant (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.circulant_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Matrix.circulant_add]

/-- Every sub-block `H_l^m` is an `N × N` circulant matrix (`icc2022_CR.tex:635`). -/
theorem ddSubBlock_isCirculant (P : DDSystemParams) {L K : ℕ} (G : DDChannelGrid L K)
    (m : Fin P.M) (l : Fin L) :
    ∃ v : Fin P.N → ℂ, ddSubBlock P G m l = Matrix.circulant v := by
  refine ⟨∑ k : Fin (2 * K + 1),
    (G k l * Complex.exp (2 * Real.pi * Complex.I *
      (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))) •
    cyclicShiftPowVec P.N (dopplerOffset K k), ?_⟩
  rw [ddSubBlock_def, ← finset_sum_circulant]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cyclicShiftPow_def, Matrix.circulant_smul]

/-- When delay bin `l` has at most one active Doppler path `k₀`, `H_l^m` reduces to a single
scaled cyclic permutation matrix `C^(k̂₀)` (`icc2022_CR.tex:635`). -/
theorem ddSubBlock_single_path (P : DDSystemParams) {L K : ℕ} (G : DDChannelGrid L K)
    (m : Fin P.M) (l : Fin L) (k₀ : Fin (2 * K + 1))
    (hsingle : ∀ k : Fin (2 * K + 1), k ≠ k₀ → G k l = 0) :
    ddSubBlock P G m l =
      (G k₀ l * Complex.exp (2 * Real.pi * Complex.I *
        (((dopplerOffset K k₀ : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))) •
      cyclicShiftPow P.N (dopplerOffset K k₀) := by
  rw [ddSubBlock_def]
  rw [Finset.sum_eq_single k₀]
  · intro k _ hk
    simp [hsingle k hk]
  · intro hk₀
    exact False.elim (hk₀ (Finset.mem_univ k₀))

/-- When delay bin `l` carries no active channel paths (`G k l = 0` for all `k`), the sub-block
`H_l^m` is the zero matrix (`icc2022_CR.tex:635`). -/
theorem ddSubBlock_eq_zero (P : DDSystemParams) {L K : ℕ} (G : DDChannelGrid L K)
    (m : Fin P.M) (l : Fin L) (hzero : ∀ k : Fin (2 * K + 1), G k l = 0) :
    ddSubBlock P G m l = 0 := by
  rw [ddSubBlock_def]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]

/-- Diagonal phase rotation matrix `D = diag(1, e^{-j 2π / N}, ..., e^{-j 2π (N - 1) / N})`
applied when a delay shift wraps around the frame start `m - l < 0` (`icc2022_CR.tex:612`). -/
def cpPhaseDiagMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n : Fin N ↦
    Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) / (N : ℝ))))

theorem cpPhaseDiagMatrix_def (N : ℕ) :
    cpPhaseDiagMatrix N =
      Matrix.diagonal (fun n : Fin N ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) / (N : ℝ)))) := by
  unfold cpPhaseDiagMatrix; rfl

@[simp]
theorem cpPhaseDiagMatrix_apply (N : ℕ) (i j : Fin N) :
    cpPhaseDiagMatrix N i j =
      if i = j then Complex.exp (-2 * Real.pi * Complex.I * ((i : ℝ) / (N : ℝ))) else 0 := by
  rw [cpPhaseDiagMatrix_def, Matrix.diagonal_apply]

/-! ### 3. Equivalent `MN × MN` Channel Matrix `H` and Input-Output Relation -/

/-- Equivalent `MN × MN` DD domain channel matrix `H` arranged in `M × M` blocks of size
`N × N` (`icc2022_CR.tex:620-632`, eq. (9)). -/
def ddEquivalentChannelMatrix (P : DDSystemParams) {L K : ℕ} (_hLM : L ≤ P.M)
    (G : DDChannelGrid L K) : Matrix (Fin P.M × Fin P.N) (Fin P.M × Fin P.N) ℂ :=
  Matrix.of fun r c ↦
    if h1 : (c.1 : ℕ) ≤ (r.1 : ℕ) ∧ (r.1 : ℕ) - (c.1 : ℕ) < L then
      ddSubBlock P G r.1 ⟨(r.1 : ℕ) - (c.1 : ℕ), h1.2⟩ r.2 c.2
    else if h2 : (r.1 : ℕ) < (c.1 : ℕ) ∧ (r.1 : ℕ) + P.M - (c.1 : ℕ) < L then
      (ddSubBlock P G r.1 ⟨(r.1 : ℕ) + P.M - (c.1 : ℕ), h2.2⟩ * cpPhaseDiagMatrix P.N) r.2 c.2
    else 0

theorem ddEquivalentChannelMatrix_def (P : DDSystemParams) {L K : ℕ} (hLM : L ≤ P.M)
    (G : DDChannelGrid L K) :
    ddEquivalentChannelMatrix P hLM G =
      Matrix.of fun r c ↦
        if h1 : (c.1 : ℕ) ≤ (r.1 : ℕ) ∧ (r.1 : ℕ) - (c.1 : ℕ) < L then
          ddSubBlock P G r.1 ⟨(r.1 : ℕ) - (c.1 : ℕ), h1.2⟩ r.2 c.2
        else if h2 : (r.1 : ℕ) < (c.1 : ℕ) ∧ (r.1 : ℕ) + P.M - (c.1 : ℕ) < L then
          (ddSubBlock P G r.1 ⟨(r.1 : ℕ) + P.M - (c.1 : ℕ), h2.2⟩ * cpPhaseDiagMatrix P.N) r.2 c.2
        else 0 := by
  unfold ddEquivalentChannelMatrix; rfl

@[simp]
theorem ddEquivalentChannelMatrix_apply (P : DDSystemParams) {L K : ℕ} (hLM : L ≤ P.M)
    (G : DDChannelGrid L K) (r c : Fin P.M × Fin P.N) :
    ddEquivalentChannelMatrix P hLM G r c =
      if h1 : (c.1 : ℕ) ≤ (r.1 : ℕ) ∧ (r.1 : ℕ) - (c.1 : ℕ) < L then
        ddSubBlock P G r.1 ⟨(r.1 : ℕ) - (c.1 : ℕ), h1.2⟩ r.2 c.2
      else if h2 : (r.1 : ℕ) < (c.1 : ℕ) ∧ (r.1 : ℕ) + P.M - (c.1 : ℕ) < L then
        (ddSubBlock P G r.1 ⟨(r.1 : ℕ) + P.M - (c.1 : ℕ), h2.2⟩ * cpPhaseDiagMatrix P.N) r.2 c.2
      else 0 := by
  rw [ddEquivalentChannelMatrix_def, Matrix.of_apply]

/-- Cyclic-shifted DD transmit symbol `X̃(ṁ, ṅ)` including the CP-induced phase rotation
`e^{-j 2π ṅ / N}` when `ṁ < 0` (`icc2022_CR.tex:595-598`). -/
def ddCyclicShiftSymbol (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (mDot nDot : ℤ) : ℂ :=
  let mIdx : Fin P.M := ⟨Int.natMod mDot P.M, Int.natMod_lt P.hM.ne'⟩
  let nIdx : Fin P.N := ⟨Int.natMod nDot P.N, Int.natMod_lt P.hN.ne'⟩
  if 0 ≤ mDot then X mIdx nIdx
  else Complex.exp (-2 * Real.pi * Complex.I * ((nIdx : ℝ) / (P.N : ℝ))) * X mIdx nIdx

theorem ddCyclicShiftSymbol_def (P : DDSystemParams) (X : Fin P.M → Fin P.N → ℂ)
    (mDot nDot : ℤ) :
    ddCyclicShiftSymbol P X mDot nDot =
      let mIdx : Fin P.M := ⟨Int.natMod mDot P.M, Int.natMod_lt P.hM.ne'⟩
      let nIdx : Fin P.N := ⟨Int.natMod nDot P.N, Int.natMod_lt P.hN.ne'⟩
      if 0 ≤ mDot then X mIdx nIdx
      else Complex.exp (-2 * Real.pi * Complex.I * ((nIdx : ℝ) / (P.N : ℝ))) * X mIdx nIdx := by
  unfold ddCyclicShiftSymbol; rfl

private def colOfDelay (P : DDSystemParams) {L : ℕ} (hLM : L ≤ P.M)
    (m : Fin P.M) (l : Fin L) : Fin P.M :=
  if h : (l : ℕ) ≤ (m : ℕ) then
    ⟨(m : ℕ) - (l : ℕ), by omega⟩
  else
    ⟨(m : ℕ) + P.M - (l : ℕ), by have := l.isLt; omega⟩

private lemma colOfDelay_injective (P : DDSystemParams) {L : ℕ} (hLM : L ≤ P.M) (m : Fin P.M) :
    Function.Injective (colOfDelay P hLM m) := by
  intro l₁ l₂ h
  have hl₁ : (l₁ : ℕ) < P.M := Nat.lt_of_lt_of_le l₁.isLt hLM
  have hl₂ : (l₂ : ℕ) < P.M := Nat.lt_of_lt_of_le l₂.isLt hLM
  have hm : (m : ℕ) < P.M := m.isLt
  have hval := congrArg Fin.val h
  by_cases h1 : (l₁ : ℕ) ≤ (m : ℕ) <;> by_cases h2 : (l₂ : ℕ) ≤ (m : ℕ)
  · simp only [colOfDelay, h1, h2, ↓reduceDIte] at hval; exact Fin.ext (by omega)
  · simp only [colOfDelay, h1, h2, ↓reduceDIte] at hval; omega
  · simp only [colOfDelay, h1, h2, ↓reduceDIte] at hval; omega
  · simp only [colOfDelay, h1, h2, ↓reduceDIte] at hval; exact Fin.ext (by omega)

private lemma subBlock_mulVec_eq (P : DDSystemParams) {L K : ℕ} (G : DDChannelGrid L K)
    (m : Fin P.M) (l : Fin L) (v : Fin P.N → ℂ) (n : Fin P.N) :
    (ddSubBlock P G m l *ᵥ v) n =
      ∑ k : Fin (2 * K + 1),
        G k l * v ⟨Int.natMod ((n : ℤ) - dopplerOffset K k) P.N, Int.natMod_lt P.hN.ne'⟩ *
          Complex.exp (2 * Real.pi * Complex.I *
            (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
  have : NeZero P.N := ⟨P.hN.ne'⟩
  rw [ddSubBlock_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hshift : ∑ n' : Fin P.N,
      cyclicShiftPow P.N (dopplerOffset K k) n n' * v n' =
      v ⟨Int.natMod ((n : ℤ) - dopplerOffset K k) P.N, Int.natMod_lt P.hN.ne'⟩ :=
    cyclicShiftPow_mulVec P.N (dopplerOffset K k) v n
  have h1 : ∀ x : Fin P.N,
      G k l * Complex.exp (2 * Real.pi * Complex.I *
        (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) *
      cyclicShiftPow P.N (dopplerOffset K k) n x * v x =
      (G k l * Complex.exp (2 * Real.pi * Complex.I *
        (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))) *
      (cyclicShiftPow P.N (dopplerOffset K k) n x * v x) := fun _ ↦ by ring
  simp_rw [h1]
  rw [← Finset.mul_sum, hshift]
  ring

private lemma natMod_sub_of_nonneg {a : ℤ} {M : ℕ} (ha0 : 0 ≤ a) (haM : a < (M : ℤ)) :
    Int.natMod a M = a.toNat := by
  have hM : 0 < M := by omega
  have : NeZero M := ⟨hM.ne'⟩
  have h1 : Int.natMod a M < M := Int.natMod_lt hM.ne'
  have hmod : ((Int.natMod a M : ℕ) : ℤ) ≡ a [ZMOD (M : ℤ)] := natMod_int_modEq a M
  have heq : ((Int.natMod a M : ℕ) : ℤ) = a :=
    eq_of_modEq_of_bounds hmod (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h1) ha0 haM
  omega

private lemma natMod_sub_of_neg {a : ℤ} {M : ℕ} (ha_lo : -(M : ℤ) ≤ a) (ha0 : a < 0) :
    Int.natMod a M = (a + (M : ℤ)).toNat := by
  have hM : 0 < M := by omega
  have : NeZero M := ⟨hM.ne'⟩
  have h1 : Int.natMod a M < M := Int.natMod_lt hM.ne'
  have hmod : ((Int.natMod a M : ℕ) : ℤ) ≡ a + (M : ℤ) [ZMOD (M : ℤ)] := by
    have h := natMod_int_modEq a M
    simpa [Int.ModEq] using h
  have heq : ((Int.natMod a M : ℕ) : ℤ) = a + (M : ℤ) :=
    eq_of_modEq_of_bounds hmod (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h1)
      (by omega) (by omega)
  omega

private lemma block_row_sum_eq (P : DDSystemParams) {L K : ℕ} (hLM : L ≤ P.M)
    (G : DDChannelGrid L K) (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N)
    (l : Fin L) :
    (∑ n' : Fin P.N, ddEquivalentChannelMatrix P hLM G (m, n) (colOfDelay P hLM m l, n') *
        X (colOfDelay P hLM m l) n') =
      ∑ k : Fin (2 * K + 1),
        G k l * ddCyclicShiftSymbol P X ((m : ℤ) - (l : ℤ)) ((n : ℤ) - dopplerOffset K k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
  have hlM : (l : ℕ) < P.M := Nat.lt_of_lt_of_le l.isLt hLM
  have hmM : (m : ℕ) < P.M := m.isLt
  by_cases hlm : (l : ℕ) ≤ (m : ℕ)
  · have hcol : colOfDelay P hLM m l = ⟨(m : ℕ) - (l : ℕ), by omega⟩ := by
      simp [colOfDelay, hlm]
    have hcol_val : ((colOfDelay P hLM m l : Fin P.M) : ℕ) = (m : ℕ) - (l : ℕ) :=
      congrArg Fin.val hcol
    have h1 : ((colOfDelay P hLM m l : Fin P.M) : ℕ) ≤ (m : ℕ) ∧
        (m : ℕ) - ((colOfDelay P hLM m l : Fin P.M) : ℕ) < L := by
      have := l.isLt; omega
    have hl_eq : (⟨(m : ℕ) - ((colOfDelay P hLM m l : Fin P.M) : ℕ), h1.2⟩ : Fin L) = l :=
      Fin.ext (by dsimp; omega)
    have hsum : (∑ n' : Fin P.N,
        ddEquivalentChannelMatrix P hLM G (m, n) (colOfDelay P hLM m l, n') *
          X (colOfDelay P hLM m l) n') =
        (ddSubBlock P G m l *ᵥ (X (colOfDelay P hLM m l))) n := by
      simp only [Matrix.mulVec, dotProduct, ddEquivalentChannelMatrix_apply]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [dite_eq_left h1, hl_eq]
    rw [hsum, subBlock_mulVec_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnonneg : 0 ≤ (m : ℤ) - (l : ℤ) := by omega
    have hltM : (m : ℤ) - (l : ℤ) < (P.M : ℤ) := by omega
    have hmIdx : (⟨Int.natMod ((m : ℤ) - (l : ℤ)) P.M, Int.natMod_lt P.hM.ne'⟩ : Fin P.M) =
        colOfDelay P hLM m l := by
      apply Fin.ext; dsimp; rw [natMod_sub_of_nonneg hnonneg hltM]; omega
    rw [ddCyclicShiftSymbol_def]
    dsimp only
    rw [ite_eq_left hnonneg, hmIdx]
  · have hcol : colOfDelay P hLM m l = ⟨(m : ℕ) + P.M - (l : ℕ), by omega⟩ := by
      simp [colOfDelay, hlm]
    have hcol_val : ((colOfDelay P hLM m l : Fin P.M) : ℕ) = (m : ℕ) + P.M - (l : ℕ) :=
      congrArg Fin.val hcol
    have hnot1 : ¬ (((colOfDelay P hLM m l : Fin P.M) : ℕ) ≤ (m : ℕ) ∧
        (m : ℕ) - ((colOfDelay P hLM m l : Fin P.M) : ℕ) < L) := by
      omega
    have h2 : (m : ℕ) < ((colOfDelay P hLM m l : Fin P.M) : ℕ) ∧
        (m : ℕ) + P.M - ((colOfDelay P hLM m l : Fin P.M) : ℕ) < L := by
      have := l.isLt; omega
    have hl_eq : (⟨(m : ℕ) + P.M - ((colOfDelay P hLM m l : Fin P.M) : ℕ), h2.2⟩ : Fin L) = l :=
      Fin.ext (by dsimp; omega)
    have hsum : (∑ n' : Fin P.N,
        ddEquivalentChannelMatrix P hLM G (m, n) (colOfDelay P hLM m l, n') *
          X (colOfDelay P hLM m l) n') =
        (ddSubBlock P G m l *ᵥ (cpPhaseDiagMatrix P.N *ᵥ (X (colOfDelay P hLM m l)))) n := by
      have hmul : (ddSubBlock P G m l *ᵥ (cpPhaseDiagMatrix P.N *ᵥ (X (colOfDelay P hLM m l)))) n =
          ∑ n' : Fin P.N,
            (ddSubBlock P G m l * cpPhaseDiagMatrix P.N) n n' * X (colOfDelay P hLM m l) n' := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
        ring
      rw [hmul]
      simp only [ddEquivalentChannelMatrix_apply]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [dite_eq_right (fun h ↦ False.elim (hnot1 h)), dite_eq_left h2, hl_eq]
    rw [hsum, subBlock_mulVec_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : ¬ (0 ≤ (m : ℤ) - (l : ℤ)) := by omega
    have hlo : -(P.M : ℤ) ≤ (m : ℤ) - (l : ℤ) := by omega
    have hmIdx : (⟨Int.natMod ((m : ℤ) - (l : ℤ)) P.M, Int.natMod_lt P.hM.ne'⟩ : Fin P.M) =
        colOfDelay P hLM m l := by
      apply Fin.ext; dsimp; rw [natMod_sub_of_neg hlo (by omega)]; omega
    have hdiag : (cpPhaseDiagMatrix P.N *ᵥ (X (colOfDelay P hLM m l)))
        ⟨Int.natMod ((n : ℤ) - dopplerOffset K k) P.N, Int.natMod_lt P.hN.ne'⟩ =
        Complex.exp (-2 * Real.pi * Complex.I *
          ((((⟨Int.natMod ((n : ℤ) - dopplerOffset K k) P.N,
            Int.natMod_lt P.hN.ne'⟩ : Fin P.N) : ℕ) : ℝ) / (P.N : ℝ))) *
        X (colOfDelay P hLM m l)
          ⟨Int.natMod ((n : ℤ) - dopplerOffset K k) P.N, Int.natMod_lt P.hN.ne'⟩ := by
      rw [cpPhaseDiagMatrix_def, Matrix.mulVec_diagonal]
    rw [hdiag, ddCyclicShiftSymbol_def]
    dsimp only
    rw [ite_eq_right (fun h ↦ False.elim (hneg h)), hmIdx]

/-- Vectorized DD domain channel input-output identity `(H *ᵥ vec(X)) (m, n)` matching the
sample-wise DD domain sum over all delay bins `l < L` and Doppler bins `k < 2K + 1`
(Section III-A, eqs. (7)–(8), `icc2022_CR.tex:593-615`). -/
theorem ddEquivalentChannelMatrix_mulVec (P : DDSystemParams) {L K : ℕ} (hLM : L ≤ P.M)
    (G : DDChannelGrid L K) (X : Fin P.M → Fin P.N → ℂ) (m : Fin P.M) (n : Fin P.N) :
    (ddEquivalentChannelMatrix P hLM G *ᵥ (Function.uncurry X)) (m, n) =
      ∑ l : Fin L, ∑ k : Fin (2 * K + 1),
        G k l * ddCyclicShiftSymbol P X ((m : ℤ) - (l : ℤ)) ((n : ℤ) - dopplerOffset K k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((dopplerOffset K k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  have hsub : Finset.univ.image (colOfDelay P hLM m) ⊆ (Finset.univ : Finset (Fin P.M)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun l₁ _ l₂ _ h ↦ colOfDelay_injective P hLM m h)]
    exact Finset.sum_congr rfl fun l _ ↦ block_row_sum_eq P hLM G X m n l
  · intro m' _ hm'_not
    refine Finset.sum_eq_zero fun n' _ ↦ ?_
    have hzero : ddEquivalentChannelMatrix P hLM G (m, n) (m', n') = 0 := by
      rw [ddEquivalentChannelMatrix_apply]
      dsimp only
      split_ifs with h1 h2
      · exfalso; apply hm'_not
        rw [Finset.mem_image]
        refine ⟨⟨(m : ℕ) - (m' : ℕ), h1.2⟩, Finset.mem_univ _, ?_⟩
        have hm'm : (m' : ℕ) ≤ (m : ℕ) := h1.1
        have hle : (m : ℕ) - (m' : ℕ) ≤ (m : ℕ) := by omega
        apply Fin.ext; simp [colOfDelay, hle]; omega
      · exfalso; apply hm'_not
        rw [Finset.mem_image]
        refine ⟨⟨(m : ℕ) + P.M - (m' : ℕ), h2.2⟩, Finset.mem_univ _, ?_⟩
        have hm'M : (m' : ℕ) < P.M := m'.isLt
        have hnotle : ¬ ((m : ℕ) + P.M - (m' : ℕ) ≤ (m : ℕ)) := by omega
        apply Fin.ext; simp [colOfDelay, hnotle]; omega
      · rfl
    rw [hzero, zero_mul]

/-! ### 4. Block-Circulant Structure (`N = 1`) and Row Sparsity Bound -/

/-- When `N = 1` (single Doppler subcarrier, so `D = I_1`) and the channel is delay-only
(`g(k, l) = 0` whenever `k̂ ≠ 0`), `H` is block circulant (`icc2022_CR.tex:636`). -/
theorem ddEquivalentChannelMatrix_isBlockCirculant_of_N_eq_one (P : DDSystemParams)
    {L K : ℕ} (hLM : L ≤ P.M) (hN : P.N = 1) (G : DDChannelGrid L K)
    (hDelayOnly : ∀ (k : Fin (2 * K + 1)) (l : Fin L), dopplerOffset K k ≠ 0 → G k l = 0) :
    Matrix.IsBlockCirculant (ddEquivalentChannelMatrix P hLM G) := by
  have : NeZero P.M := ⟨P.hM.ne'⟩
  have hD : cpPhaseDiagMatrix P.N = 1 := by
    ext i j
    have hi : (i : ℕ) = 0 := by have := i.isLt; omega
    have hj : (j : ℕ) = 0 := by have := j.isLt; omega
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp [cpPhaseDiagMatrix_apply, hi]
  have hsub_indep : ∀ (m₁ m₂ : Fin P.M) (l : Fin L),
      ddSubBlock P G m₁ l = ddSubBlock P G m₂ l := by
    intro m₁ m₂ l
    rw [ddSubBlock_def, ddSubBlock_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : dopplerOffset K k = 0
    · simp [hk]
    · simp [hDelayOnly k l hk]
  rw [Matrix.isBlockCirculant_iff_sub]
  intro i j a c
  have hsub_val : ((i - j : Fin P.M) : ℕ) = (P.M - (j : ℕ) + (i : ℕ)) % P.M := Fin.val_sub i j
  have hiM : (i : ℕ) < P.M := i.isLt
  have hjM : (j : ℕ) < P.M := j.isLt
  rw [ddEquivalentChannelMatrix_apply, ddEquivalentChannelMatrix_apply]
  dsimp only
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · have hmod : ((i - j : Fin P.M) : ℕ) = (i : ℕ) - (j : ℕ) := by
      rw [hsub_val, show P.M - (j : ℕ) + (i : ℕ) = ((i : ℕ) - (j : ℕ)) + P.M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hL : (i : ℕ) - (j : ℕ) < L
    · have h1 : (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) < L := ⟨hji, hL⟩
      have h1' : ((0 : Fin P.M) : ℕ) ≤ ((i - j : Fin P.M) : ℕ) ∧
          ((i - j : Fin P.M) : ℕ) - ((0 : Fin P.M) : ℕ) < L := by
        simp [hmod, hL]
      rw [dite_eq_left h1, dite_eq_left h1']
      have hl : (⟨(i : ℕ) - (j : ℕ), h1.2⟩ : Fin L) =
          ⟨((i - j : Fin P.M) : ℕ) - ((0 : Fin P.M) : ℕ), h1'.2⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hl, hsub_indep i (i - j)]
    · have hnot1 : ¬ ((j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) < L) := by omega
      have hnot2 : ¬ ((i : ℕ) < (j : ℕ) ∧ (i : ℕ) + P.M - (j : ℕ) < L) := by omega
      have hnot1' : ¬ (((0 : Fin P.M) : ℕ) ≤ ((i - j : Fin P.M) : ℕ) ∧
          ((i - j : Fin P.M) : ℕ) - ((0 : Fin P.M) : ℕ) < L) := by
        simp [hmod, hL]
      have hnot2' : ¬ (((i - j : Fin P.M) : ℕ) < ((0 : Fin P.M) : ℕ) ∧
          ((i - j : Fin P.M) : ℕ) + P.M - ((0 : Fin P.M) : ℕ) < L) := by
        simp
      rw [dite_eq_right (fun h ↦ False.elim (hnot1 h)),
        dite_eq_right (fun h ↦ False.elim (hnot2 h)),
        dite_eq_right (fun h ↦ False.elim (hnot1' h)),
        dite_eq_right (fun h ↦ False.elim (hnot2' h))]
  · have hmod : ((i - j : Fin P.M) : ℕ) = (i : ℕ) + P.M - (j : ℕ) := by
      rw [hsub_val, show P.M - (j : ℕ) + (i : ℕ) = (i : ℕ) + P.M - (j : ℕ) by omega,
        Nat.mod_eq_of_lt (by omega)]
    have hnot1 : ¬ ((j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) < L) := by omega
    by_cases hL : (i : ℕ) + P.M - (j : ℕ) < L
    · have h2 : (i : ℕ) < (j : ℕ) ∧ (i : ℕ) + P.M - (j : ℕ) < L := ⟨by omega, hL⟩
      have h1' : ((0 : Fin P.M) : ℕ) ≤ ((i - j : Fin P.M) : ℕ) ∧
          ((i - j : Fin P.M) : ℕ) - ((0 : Fin P.M) : ℕ) < L := by
        simp [hmod, hL]
      rw [dite_eq_right (fun h ↦ False.elim (hnot1 h)), dite_eq_left h2, dite_eq_left h1']
      have hl : (⟨(i : ℕ) + P.M - (j : ℕ), h2.2⟩ : Fin L) =
          ⟨((i - j : Fin P.M) : ℕ) - ((0 : Fin P.M) : ℕ), h1'.2⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hl, hD, Matrix.mul_one, hsub_indep i (i - j)]
    · have hnot2 : ¬ ((i : ℕ) < (j : ℕ) ∧ (i : ℕ) + P.M - (j : ℕ) < L) := by omega
      have hnot1' : ¬ (((0 : Fin P.M) : ℕ) ≤ ((i - j : Fin P.M) : ℕ) ∧
          ((i - j : Fin P.M) : ℕ) - ((0 : Fin P.M) : ℕ) < L) := by
        simp [hmod, hL]
      have hnot2' : ¬ (((i - j : Fin P.M) : ℕ) < ((0 : Fin P.M) : ℕ) ∧
          ((i - j : Fin P.M) : ℕ) + P.M - ((0 : Fin P.M) : ℕ) < L) := by
        simp
      rw [dite_eq_right (fun h ↦ False.elim (hnot1 h)),
        dite_eq_right (fun h ↦ False.elim (hnot2 h)),
        dite_eq_right (fun h ↦ False.elim (hnot1' h)),
        dite_eq_right (fun h ↦ False.elim (hnot2' h))]

/-- Corollary for `K = 0` (`2 * 0 + 1 = 1` Doppler bin) and `N = 1`: `H` is block circulant. -/
theorem ddEquivalentChannelMatrix_isBlockCirculant_of_N_eq_one_K_eq_zero (P : DDSystemParams)
    {L : ℕ} (hLM : L ≤ P.M) (hN : P.N = 1) (G : DDChannelGrid L 0) :
    Matrix.IsBlockCirculant (ddEquivalentChannelMatrix P hLM G) := by
  refine ddEquivalentChannelMatrix_isBlockCirculant_of_N_eq_one P hLM hN G fun k _ hk ↦ ?_
  exfalso; apply hk
  rw [dopplerOffset_def]
  have := k.isLt
  omega

/-- The equivalent DD channel matrix `H` is block cyclic banded with sharp half-bandwidth
`L - 1`. -/
theorem ddEquivalentChannelMatrix_isBlockCyclicBanded_sub_one (P : DDSystemParams)
    {L K : ℕ} (hLM : L ≤ P.M) (G : DDChannelGrid L K) :
    Matrix.IsBlockCyclicBanded (L - 1) (ddEquivalentChannelMatrix P hLM G) := by
  intro i j a c hij
  rw [ddEquivalentChannelMatrix_apply]
  dsimp only
  rcases lt_or_ge (i : ℕ) (j : ℕ) with hij_lt | hji
  · have hij_le : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_lt hij_lt
    have hjM : (j : ℕ) < P.M := j.isLt
    have hdist : Matrix.cyclicDist i j ≤ (i : ℕ) + P.M - (j : ℕ) := by
      rw [Matrix.cyclicDist_comm, Matrix.cyclicDist_of_le hij_le]
      have : P.M - ((j : ℕ) - (i : ℕ)) = (i : ℕ) + P.M - (j : ℕ) := by omega
      rw [this]; exact min_le_right _ _
    have hnot1 : ¬ ((j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) < L) := by omega
    have hnot2 : ¬ ((i : ℕ) < (j : ℕ) ∧ (i : ℕ) + P.M - (j : ℕ) < L) := by omega
    simp only [hnot1, hnot2, ↓reduceDIte]
  · have hdist : Matrix.cyclicDist i j ≤ (i : ℕ) - (j : ℕ) := by
      rw [Matrix.cyclicDist_of_le hji]; exact min_le_left _ _
    have hnot1 : ¬ ((j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) < L) := by omega
    have hnot2 : ¬ ((i : ℕ) < (j : ℕ) ∧ (i : ℕ) + P.M - (j : ℕ) < L) := by omega
    simp only [hnot1, hnot2, ↓reduceDIte]

/-- The equivalent DD channel matrix `H` is block cyclic banded with half-bandwidth `L`. -/
theorem ddEquivalentChannelMatrix_isBlockCyclicBanded (P : DDSystemParams)
    {L K : ℕ} (hLM : L ≤ P.M) (G : DDChannelGrid L K) :
    Matrix.IsBlockCyclicBanded L (ddEquivalentChannelMatrix P hLM G) :=
  (ddEquivalentChannelMatrix_isBlockCyclicBanded_sub_one P hLM G).mono (Nat.sub_le L 1)

/-- Row sparsity bound: every row `(m, n)` of the `MN × MN` equivalent DD channel matrix `H`
contains at most `P = nnz(G)` nonzero entries (`icc2022_CR.tex:602, 642`). -/
theorem ddEquivalentChannelMatrix_row_nnz_le (P : DDSystemParams) {L K : ℕ} (hLM : L ≤ P.M)
    (G : DDChannelGrid L K) (m : Fin P.M) (n : Fin P.N) :
    (Finset.univ.filter
      (fun c : Fin P.M × Fin P.N ↦ ddEquivalentChannelMatrix P hLM G (m, n) c ≠ 0)).card ≤
      (Finset.univ.filter
        (fun kl : Fin (2 * K + 1) × Fin L ↦ G kl.1 kl.2 ≠ 0)).card := by
  have : NeZero P.N := ⟨P.hN.ne'⟩
  let φ : Fin (2 * K + 1) × Fin L → Fin P.M × Fin P.N := fun kl ↦
    (colOfDelay P hLM m kl.2,
      ⟨Int.natMod ((n : ℤ) - dopplerOffset K kl.1) P.N, Int.natMod_lt P.hN.ne'⟩)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := φ))
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rw [Finset.mem_image]
  have hex_sub : ∀ (l : Fin L), colOfDelay P hLM m l = c.1 → ddSubBlock P G m l n c.2 ≠ 0 →
      ∃ kl ∈ Finset.univ.filter (fun kl : Fin (2 * K + 1) × Fin L ↦ G kl.1 kl.2 ≠ 0),
        φ kl = c := by
    intro l hcol hsub
    rw [ddSubBlock_def, Matrix.sum_apply] at hsub
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsub
    simp only [Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hk
    have hGk : G k l ≠ 0 := hk.1.1
    have hcyc : cyclicShiftPow P.N (dopplerOffset K k) n c.2 ≠ 0 := hk.2
    simp only [cyclicShiftPow_apply, cyclicShiftPowVec_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, Decidable.not_not] at hcyc
    have hc2 : c.2 =
        ⟨Int.natMod ((n : ℤ) - dopplerOffset K k) P.N, Int.natMod_lt P.hN.ne'⟩ :=
      (fin_sub_modEq_iff_eq_natMod P.N (dopplerOffset K k) n c.2).mp hcyc
    refine ⟨(k, l), ?_, ?_⟩
    · simp [hGk]
    · ext
      · exact congrArg Fin.val hcol
      · exact (congrArg Fin.val hc2).symm
  rw [ddEquivalentChannelMatrix_apply] at hc
  dsimp only at hc
  split_ifs at hc with h1 h2
  · let l : Fin L := ⟨(m : ℕ) - (c.1 : ℕ), h1.2⟩
    have hcol : colOfDelay P hLM m l = c.1 := by
      have hle : (l : ℕ) ≤ (m : ℕ) := by dsimp [l]; omega
      apply Fin.ext; simp [colOfDelay, hle, l]; omega
    exact hex_sub l hcol hc
  · let l : Fin L := ⟨(m : ℕ) + P.M - (c.1 : ℕ), h2.2⟩
    have hc1M : (c.1 : ℕ) < P.M := c.1.isLt
    have hcol : colOfDelay P hLM m l = c.1 := by
      have hnotle : ¬ ((l : ℕ) ≤ (m : ℕ)) := by dsimp [l]; omega
      apply Fin.ext; simp [colOfDelay, hnotle, l]; omega
    have hmul : (ddSubBlock P G m l * cpPhaseDiagMatrix P.N) n c.2 =
        ddSubBlock P G m l n c.2 *
          Complex.exp (-2 * Real.pi * Complex.I * ((c.2 : ℝ) / (P.N : ℝ))) := by
      rw [cpPhaseDiagMatrix_def, Matrix.mul_diagonal]
    rw [hmul, mul_ne_zero_iff] at hc
    exact hex_sub l hcol hc.1
  · exact False.elim (hc rfl)

/-- Exact row sparsity (`icc2022_CR.tex:602, 642`): when `2 * K < N` (so the `2K + 1` Doppler
offsets `{-K, ..., K}` do not alias modulo `N`), every row `(m, n)` of `H` contains exactly
`P = nnz(G)` nonzero entries. -/
theorem ddEquivalentChannelMatrix_row_nnz_eq (P : DDSystemParams) {L K : ℕ} (hLM : L ≤ P.M)
    (hKN : 2 * K < P.N) (G : DDChannelGrid L K) (m : Fin P.M) (n : Fin P.N) :
    (Finset.univ.filter
      (fun c : Fin P.M × Fin P.N ↦ ddEquivalentChannelMatrix P hLM G (m, n) c ≠ 0)).card =
      (Finset.univ.filter
        (fun kl : Fin (2 * K + 1) × Fin L ↦ G kl.1 kl.2 ≠ 0)).card := by
  have : NeZero P.N := ⟨P.hN.ne'⟩
  refine le_antisymm (ddEquivalentChannelMatrix_row_nnz_le P hLM G m n) ?_
  let ψ : Fin (2 * K + 1) → Fin P.N := fun k ↦
    ⟨Int.natMod ((n : ℤ) - dopplerOffset K k) P.N, Int.natMod_lt P.hN.ne'⟩
  have hψ_inj : Function.Injective ψ := by
    intro k₁ k₂ h
    have hval : ((Int.natMod ((n : ℤ) - dopplerOffset K k₁) P.N : ℕ) : ℤ) =
        ((Int.natMod ((n : ℤ) - dopplerOffset K k₂) P.N : ℕ) : ℤ) :=
      congrArg (fun x : Fin P.N ↦ (x.val : ℤ)) h
    have hm1 := natMod_int_modEq ((n : ℤ) - dopplerOffset K k₁) P.N
    have hm2 := natMod_int_modEq ((n : ℤ) - dopplerOffset K k₂) P.N
    have hsub : (n : ℤ) - dopplerOffset K k₁ ≡ (n : ℤ) - dopplerOffset K k₂ [ZMOD (P.N : ℤ)] := by
      rw [hval] at hm1
      exact hm1.symm.trans hm2
    have hdop : dopplerOffset K k₁ ≡ dopplerOffset K k₂ [ZMOD (P.N : ℤ)] := by
      simpa using Int.ModEq.sub_left (n : ℤ) hsub
    have hk : (k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD (P.N : ℤ)] := by
      rw [dopplerOffset_def, dopplerOffset_def] at hdop
      simpa using Int.ModEq.add_right (K : ℤ) hdop
    have hk1_lt : (k₁ : ℤ) < (P.N : ℤ) := Int.ofNat_lt.mpr (lt_of_lt_of_le k₁.isLt hKN)
    have hk2_lt : (k₂ : ℤ) < (P.N : ℤ) := Int.ofNat_lt.mpr (lt_of_lt_of_le k₂.isLt hKN)
    have heq := eq_of_modEq_of_bounds hk (Int.natCast_nonneg _) hk1_lt
      (Int.natCast_nonneg _) hk2_lt
    exact Fin.ext (Int.ofNat.inj heq)
  let φ : Fin (2 * K + 1) × Fin L → Fin P.M × Fin P.N := fun kl ↦
    (colOfDelay P hLM m kl.2, ψ kl.1)
  have hφ_inj : Function.Injective φ := fun a b h ↦
    Prod.ext (hψ_inj (congrArg Prod.snd h))
      (colOfDelay_injective P hLM m (congrArg Prod.fst h))
  have hcard :
      (Finset.univ.filter (fun kl : Fin (2 * K + 1) × Fin L ↦ G kl.1 kl.2 ≠ 0)).card =
      ((Finset.univ.filter (fun kl : Fin (2 * K + 1) × Fin L ↦ G kl.1 kl.2 ≠ 0)).image φ).card :=
    (Finset.card_image_of_injective _ hφ_inj).symm
  rw [hcard]
  refine Finset.card_le_card fun c hc ↦ ?_
  rw [Finset.mem_image] at hc
  rcases hc with ⟨⟨k₀, l₀⟩, hmem, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
  have hsub_ne : ddSubBlock P G m l₀ n (ψ k₀) ≠ 0 := by
    rw [ddSubBlock_def, Matrix.sum_apply, Finset.sum_eq_single k₀]
    · simp only [Matrix.smul_apply, smul_eq_mul, cyclicShiftPow_apply, cyclicShiftPowVec_apply]
      have hmod : (((n - ψ k₀ : Fin P.N) : ℕ) : ℤ) ≡ dopplerOffset K k₀ [ZMOD (P.N : ℤ)] :=
        (fin_sub_modEq_iff_eq_natMod P.N (dopplerOffset K k₀) n (ψ k₀)).mpr rfl
      rw [ite_eq_left hmod, mul_one]
      exact mul_ne_zero hmem (Complex.exp_ne_zero _)
    · intro k _ hk
      simp only [Matrix.smul_apply, smul_eq_mul, cyclicShiftPow_apply, cyclicShiftPowVec_apply]
      have hnot : ¬ (((n - ψ k₀ : Fin P.N) : ℕ) : ℤ) ≡ dopplerOffset K k [ZMOD (P.N : ℤ)] := by
        rw [fin_sub_modEq_iff_eq_natMod]
        intro heq
        exact hk (hψ_inj heq).symm
      rw [ite_eq_right (fun h ↦ False.elim (hnot h)), mul_zero]
    · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
  have hlM : (l₀ : ℕ) < P.M := Nat.lt_of_lt_of_le l₀.isLt hLM
  have hmM : (m : ℕ) < P.M := m.isLt
  rw [ddEquivalentChannelMatrix_apply]
  dsimp only [φ]
  by_cases hlm : (l₀ : ℕ) ≤ (m : ℕ)
  · have hcol : colOfDelay P hLM m l₀ = ⟨(m : ℕ) - (l₀ : ℕ), by omega⟩ := by
      simp [colOfDelay, hlm]
    have hcol_val : ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) = (m : ℕ) - (l₀ : ℕ) :=
      congrArg Fin.val hcol
    have h1 : ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) ≤ (m : ℕ) ∧
        (m : ℕ) - ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) < L := by
      have := l₀.isLt; omega
    have hl_eq : (⟨(m : ℕ) - ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ), h1.2⟩ : Fin L) = l₀ :=
      Fin.ext (by dsimp; omega)
    rw [dite_eq_left h1, hl_eq]
    exact hsub_ne
  · have hcol : colOfDelay P hLM m l₀ = ⟨(m : ℕ) + P.M - (l₀ : ℕ), by omega⟩ := by
      simp [colOfDelay, hlm]
    have hcol_val : ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) = (m : ℕ) + P.M - (l₀ : ℕ) :=
      congrArg Fin.val hcol
    have hnot1 : ¬ (((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) ≤ (m : ℕ) ∧
        (m : ℕ) - ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) < L) := by
      omega
    have h2 : (m : ℕ) < ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) ∧
        (m : ℕ) + P.M - ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ) < L := by
      have := l₀.isLt; omega
    have hl_eq :
        (⟨(m : ℕ) + P.M - ((colOfDelay P hLM m l₀ : Fin P.M) : ℕ), h2.2⟩ : Fin L) = l₀ :=
      Fin.ext (by dsimp; omega)
    rw [dite_eq_right (fun h ↦ False.elim (hnot1 h)), dite_eq_left h2, hl_eq]
    have hmul : (ddSubBlock P G m l₀ * cpPhaseDiagMatrix P.N) n (ψ k₀) =
        ddSubBlock P G m l₀ n (ψ k₀) *
          Complex.exp (-2 * Real.pi * Complex.I * (((ψ k₀ : Fin P.N) : ℝ) / (P.N : ℝ))) := by
      rw [cpPhaseDiagMatrix_def, Matrix.mul_diagonal]
    rw [hmul]
    exact mul_ne_zero hsub_ne (Complex.exp_ne_zero _)

end Papers.arxiv_2206_13382
end
end
