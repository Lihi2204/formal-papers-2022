module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation",
arXiv:2209.12012 (v1), https://arxiv.org/abs/2209.12012. Original paper copyright (c) 2022
K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2209_12012.Defs

/-!
# Bilateral p-adic Sz.-Nagy Dilation and Degree-Free von Neumann Inequality

Formalization of Theorem 2.9 (, , lines 266–321),
the degree-free p-adic von Neumann inequality, and the Erratum 2 refutation from K. Mahesh Krishna,
*p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation*
(`arXiv:2209.12012v1`).

Main declarations: `szNagyEntry`, `szNagyDilationOfPair`, `szNagyAdjointEntry`,
`szNagyAdjointOfPair`, `isPadicProjection_single_zero_comp_eval_zero`,
`IsMagicDefectPair.isPadicUnitary_szNagyDilation`,
`IsMagicDefectPair.eval_zero_szNagyDilation_pow_single_zero`,
`IsMagicDefectPair.eval_zero_szNagyAdjoint_pow_single_zero`,
`IsMagicDefectPair.norm_aeval_le_szNagyDilation`, `IsMagicContraction.szNagyDilation`,
`IsMagicContraction.isPadicUnitary_szNagyDilation`,
`IsMagicContraction.eval_zero_szNagyDilation_pow_single_zero`,
`IsMagicContraction.eval_zero_adjoint_szNagyDilation_pow_single_zero`,
`IsMagicContraction.norm_aeval_le_szNagyDilation`, `szNagyRawEntry`, `szNagyRawOfPair`,
`not_surjective_szNagyRawOfPair`, `not_isPadicUnitary_szNagyRawOfPair`,
`not_surjective_szNagyRaw_padic`, and `not_isPadicUnitary_szNagyRaw_padic`.
-/

public section

namespace Papers.arxiv_2209_12012

open Filter Topology NormedSpace ContinuousLinearMap
open scoped ZeroAtInfty

private lemma tsum_eq_add_of_support_pair {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {b : ℤ} (hb : b ≠ 0) (hf : ∀ m : ℤ, m ≠ 0 → m ≠ b → f m = 0) :
    (∑' m : ℤ, f m) = f 0 + f b := by
  rw [tsum_eq_sum (s := {(0 : ℤ), b}) fun m hm ↦ ?_, Finset.sum_pair hb.symm]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact hf m hm.1 hm.2

private lemma add_sub_eq_of_eq {X : Type*} [AddCommGroup X] {a b c d u : X}
    (h1 : a + c = u) (h2 : b = d) : a + b + (c - d) = u := by rw [← h1, h2]; abel

private lemma add_sub_sub_eq_of_eq {X : Type*} [AddCommGroup X] {a b c d v : X}
    (h1 : a = c) (h2 : b + d = v) : a + b - (c - d) = v := by rw [h1, ← h2]; abel

private noncomputable def shiftCLM (K X : Type*) [NormedField K] [NormedAddCommGroup X]
    [NormedSpace K X] (e : ℤ ≃ ℤ) : C₀(ℤ, X) →L[K] C₀(ℤ, X) :=
  (ZeroAtInftyContinuousMap.congrLeft K X
    (Homeomorph.mk e continuous_of_discreteTopology
      continuous_of_discreteTopology)).toLinearIsometry.toContinuousLinearMap

/-! ### Infinite-matrix entries and bilateral Sz.-Nagy operators on `C₀(ℤ, X)` -/

section DilationOperators

variable {K X : Type*} [NormedField K] [NormedAddCommGroup X] [NormedSpace K X]

/-- Infinite-matrix `(n, m)`-entry of the bilateral Sz.-Nagy dilation operator on `C₀(ℤ, X)`. -/
def szNagyEntry (T Tstar M_T M_Tstar : X →L[K] X) (n m : ℤ) : X →L[K] X :=
  if n = 0 then if m = 0 then T else if m = 1 then M_Tstar else 0
  else if n = -1 then if m = 0 then M_T else if m = 1 then -Tstar else 0
  else if m = n + 1 then 1 else 0

/-- Definitional unfolding equality for `szNagyEntry`. -/
theorem szNagyEntry_def (T Tstar M_T M_Tstar : X →L[K] X) (n m : ℤ) :
    szNagyEntry T Tstar M_T M_Tstar n m =
      if n = 0 then if m = 0 then T else if m = 1 then M_Tstar else 0
      else if n = -1 then if m = 0 then M_T else if m = 1 then -Tstar else 0
      else if m = n + 1 then 1 else 0 := by unfold szNagyEntry; rfl

/-- `(0, 0)`-entry of `szNagyEntry` equals `T`. -/
@[simp, grind =] theorem szNagyEntry_zero_zero (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyEntry T Tstar M_T M_Tstar 0 0 = T := by unfold szNagyEntry; rfl

/-- `(0, 1)`-entry of `szNagyEntry` equals `M_Tstar`. -/
@[simp, grind =] theorem szNagyEntry_zero_one (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyEntry T Tstar M_T M_Tstar 0 1 = M_Tstar := by unfold szNagyEntry; rfl

/-- Off-block entries in row `0` of `szNagyEntry` vanish. -/
@[simp, grind =] theorem szNagyEntry_zero_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {m : ℤ}
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    szNagyEntry T Tstar M_T M_Tstar 0 m = 0 := by simp [szNagyEntry_def, hm0, hm1]

/-- `(-1, 0)`-entry of `szNagyEntry` equals `M_T`. -/
@[simp, grind =] theorem szNagyEntry_neg_one_zero (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyEntry T Tstar M_T M_Tstar (-1) 0 = M_T := by unfold szNagyEntry; rfl

/-- `(-1, 1)`-entry of `szNagyEntry` equals `-Tstar`. -/
@[simp, grind =] theorem szNagyEntry_neg_one_one (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyEntry T Tstar M_T M_Tstar (-1) 1 = -Tstar := by unfold szNagyEntry; rfl

/-- Off-block entries in row `-1` of `szNagyEntry` vanish. -/
@[simp, grind =] theorem szNagyEntry_neg_one_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {m : ℤ}
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    szNagyEntry T Tstar M_T M_Tstar (-1) m = 0 := by simp [szNagyEntry_def, hm0, hm1]

/-- Superdiagonal shift entry `(n, n + 1)` of `szNagyEntry` equals `1` for `n ≠ 0, -1`. -/
@[simp, grind =] theorem szNagyEntry_succ_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {n : ℤ}
    (hn0 : n ≠ 0) (hnm1 : n ≠ -1) :
    szNagyEntry T Tstar M_T M_Tstar n (n + 1) = 1 := by simp [szNagyEntry_def, hn0, hnm1]

/-- Off-superdiagonal entries of `szNagyEntry` vanish in rows `n ≠ 0, -1`. -/
@[simp, grind =] theorem szNagyEntry_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {n m : ℤ}
    (hn0 : n ≠ 0) (hnm1 : n ≠ -1) (hm : m ≠ n + 1) :
    szNagyEntry T Tstar M_T M_Tstar n m = 0 := by simp [szNagyEntry_def, hn0, hnm1, hm]

/-- Bilateral Sz.-Nagy dilation operator `C₀(ℤ, X) →L[K] C₀(ℤ, X)` associated with
`(T, Tstar, M_T, M_Tstar)`. -/
noncomputable def szNagyDilationOfPair (T Tstar M_T M_Tstar : X →L[K] X) :
    C₀(ℤ, X) →L[K] C₀(ℤ, X) :=
  (ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), -1}ᶜ)).comp
    (shiftCLM K X (Equiv.subRight (1 : ℤ))) +
    (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ)).comp
      (T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) +
        M_Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (1 : ℤ))) +
    (ZeroAtInftyContinuousMap.singleCLM K (-1 : ℤ)).comp
      (M_T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) -
        Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (1 : ℤ)))

/-- Definitional unfolding equality for `szNagyDilationOfPair`. -/
theorem szNagyDilationOfPair_def (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyDilationOfPair T Tstar M_T M_Tstar =
      (ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), -1}ᶜ)).comp
        (ZeroAtInftyContinuousMap.congrLeft K X (Homeomorph.mk (Equiv.subRight (1 : ℤ))
          continuous_of_discreteTopology
          continuous_of_discreteTopology)).toLinearIsometry.toContinuousLinearMap +
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ)).comp
          (T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) +
            M_Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (1 : ℤ))) +
        (ZeroAtInftyContinuousMap.singleCLM K (-1 : ℤ)).comp
          (M_T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) -
            Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (1 : ℤ))) := by
  unfold szNagyDilationOfPair shiftCLM; rfl

/-- Action of `szNagyDilationOfPair` at coordinate `0`. -/
@[simp, grind =] theorem szNagyDilationOfPair_apply_zero
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) :
    szNagyDilationOfPair T Tstar M_T M_Tstar x 0 = T (x 0) + M_Tstar (x 1) := by
  simp [szNagyDilationOfPair_def, ZeroAtInftyContinuousMap.single_eq_of_ne]

/-- Action of `szNagyDilationOfPair` at coordinate `-1`. -/
@[simp, grind =] theorem szNagyDilationOfPair_apply_neg_one
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) :
    szNagyDilationOfPair T Tstar M_T M_Tstar x (-1) = M_T (x 0) - Tstar (x 1) := by
  simp [szNagyDilationOfPair_def, ZeroAtInftyContinuousMap.single_eq_of_ne]

/-- Action of `szNagyDilationOfPair` at shift coordinates `n ≠ 0, -1`. -/
@[simp, grind =] theorem szNagyDilationOfPair_apply_of_ne
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) {n : ℤ} (hn0 : n ≠ 0) (hnm1 : n ≠ -1) :
    szNagyDilationOfPair T Tstar M_T M_Tstar x n = x (n + 1) := by
  simp [szNagyDilationOfPair_def, hn0, hnm1, ZeroAtInftyContinuousMap.single_eq_of_ne]

/-- Unconditional infinite-matrix row expansion of `szNagyDilationOfPair`. -/
theorem szNagyDilationOfPair_apply_eq_tsum_szNagyEntry
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) (n : ℤ) :
    szNagyDilationOfPair T Tstar M_T M_Tstar x n =
      ∑' m : ℤ, szNagyEntry T Tstar M_T M_Tstar n m (x m) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [szNagyDilationOfPair_apply_zero,
      tsum_eq_add_of_support_pair (b := 1) (by decide) fun m hm0 hm1 ↦ by simp [hm0, hm1]]
    simp
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · rw [szNagyDilationOfPair_apply_neg_one,
        tsum_eq_add_of_support_pair (b := 1) (by decide) fun m hm0 hm1 ↦ by simp [hm0, hm1]]
      simp [sub_eq_add_neg]
    · rw [szNagyDilationOfPair_apply_of_ne _ _ _ _ _ hn0 hnm1,
        tsum_eq_single (n + 1) fun m hm ↦ by simp [hn0, hnm1, hm]]
      simp [hn0, hnm1, one_def]

/-- Infinite-matrix `(n, m)`-entry of the inverse/adjoint bilateral operator on `C₀(ℤ, X)`. -/
def szNagyAdjointEntry (T Tstar M_T M_Tstar : X →L[K] X) (n m : ℤ) : X →L[K] X :=
  if n = 0 then if m = 0 then Tstar else if m = -1 then M_T else 0
  else if n = 1 then if m = 0 then M_Tstar else if m = -1 then -T else 0
  else if m = n - 1 then 1 else 0

/-- Definitional unfolding equality for `szNagyAdjointEntry`. -/
theorem szNagyAdjointEntry_def (T Tstar M_T M_Tstar : X →L[K] X) (n m : ℤ) :
    szNagyAdjointEntry T Tstar M_T M_Tstar n m =
      if n = 0 then if m = 0 then Tstar else if m = -1 then M_T else 0
      else if n = 1 then if m = 0 then M_Tstar else if m = -1 then -T else 0
      else if m = n - 1 then 1 else 0 := by unfold szNagyAdjointEntry; rfl

/-- `(0, 0)`-entry of `szNagyAdjointEntry` equals `Tstar`. -/
@[simp, grind =] theorem szNagyAdjointEntry_zero_zero (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyAdjointEntry T Tstar M_T M_Tstar 0 0 = Tstar := by unfold szNagyAdjointEntry; rfl

/-- `(0, -1)`-entry of `szNagyAdjointEntry` equals `M_T`. -/
@[simp, grind =] theorem szNagyAdjointEntry_zero_neg_one (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyAdjointEntry T Tstar M_T M_Tstar 0 (-1) = M_T := by unfold szNagyAdjointEntry; rfl

/-- Off-block entries in row `0` of `szNagyAdjointEntry` vanish. -/
@[simp, grind =] theorem szNagyAdjointEntry_zero_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {m : ℤ}
    (hm0 : m ≠ 0) (hmm1 : m ≠ -1) :
    szNagyAdjointEntry T Tstar M_T M_Tstar 0 m = 0 := by simp [szNagyAdjointEntry_def, hm0, hmm1]

/-- `(1, 0)`-entry of `szNagyAdjointEntry` equals `M_Tstar`. -/
@[simp, grind =] theorem szNagyAdjointEntry_one_zero (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyAdjointEntry T Tstar M_T M_Tstar 1 0 = M_Tstar := by unfold szNagyAdjointEntry; rfl

/-- `(1, -1)`-entry of `szNagyAdjointEntry` equals `-T`. -/
@[simp, grind =] theorem szNagyAdjointEntry_one_neg_one (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyAdjointEntry T Tstar M_T M_Tstar 1 (-1) = -T := by unfold szNagyAdjointEntry; rfl

/-- Off-block entries in row `1` of `szNagyAdjointEntry` vanish. -/
@[simp, grind =] theorem szNagyAdjointEntry_one_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {m : ℤ}
    (hm0 : m ≠ 0) (hmm1 : m ≠ -1) :
    szNagyAdjointEntry T Tstar M_T M_Tstar 1 m = 0 := by simp [szNagyAdjointEntry_def, hm0, hmm1]

/-- Subdiagonal shift entry `(n, n - 1)` of `szNagyAdjointEntry` equals `1` for `n ≠ 0, 1`. -/
@[simp, grind =] theorem szNagyAdjointEntry_pred_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    szNagyAdjointEntry T Tstar M_T M_Tstar n (n - 1) = 1 := by
  simp [szNagyAdjointEntry_def, hn0, hn1]

/-- Off-subdiagonal entries of `szNagyAdjointEntry` vanish in rows `n ≠ 0, 1`. -/
@[simp, grind =] theorem szNagyAdjointEntry_of_ne (T Tstar M_T M_Tstar : X →L[K] X) {n m : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hm : m ≠ n - 1) :
    szNagyAdjointEntry T Tstar M_T M_Tstar n m = 0 := by
  simp [szNagyAdjointEntry_def, hn0, hn1, hm]

/-- Bilateral inverse and p-adic adjoint operator `C₀(ℤ, X) →L[K] C₀(ℤ, X)` associated with
`(T, Tstar, M_T, M_Tstar)`. -/
noncomputable def szNagyAdjointOfPair (T Tstar M_T M_Tstar : X →L[K] X) :
    C₀(ℤ, X) →L[K] C₀(ℤ, X) :=
  (ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), 1}ᶜ)).comp
    (shiftCLM K X (Equiv.addRight (1 : ℤ))) +
    (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ)).comp
      (Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) +
        M_T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (-1 : ℤ))) +
    (ZeroAtInftyContinuousMap.singleCLM K (1 : ℤ)).comp
      (M_Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) -
        T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (-1 : ℤ)))

/-- Definitional unfolding equality for `szNagyAdjointOfPair`. -/
theorem szNagyAdjointOfPair_def (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyAdjointOfPair T Tstar M_T M_Tstar =
      (ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), 1}ᶜ)).comp
        (ZeroAtInftyContinuousMap.congrLeft K X (Homeomorph.mk (Equiv.addRight (1 : ℤ))
          continuous_of_discreteTopology
          continuous_of_discreteTopology)).toLinearIsometry.toContinuousLinearMap +
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ)).comp
          (Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) +
            M_T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (-1 : ℤ))) +
        (ZeroAtInftyContinuousMap.singleCLM K (1 : ℤ)).comp
          (M_Tstar.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)) -
            T.comp (ZeroAtInftyContinuousMap.evalCLM K (β := X) (-1 : ℤ))) := by
  unfold szNagyAdjointOfPair shiftCLM; rfl

/-- Action of `szNagyAdjointOfPair` at coordinate `0`. -/
@[simp, grind =] theorem szNagyAdjointOfPair_apply_zero
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) :
    szNagyAdjointOfPair T Tstar M_T M_Tstar x 0 = Tstar (x 0) + M_T (x (-1)) := by
  simp [szNagyAdjointOfPair_def, ZeroAtInftyContinuousMap.single_eq_of_ne]

/-- Action of `szNagyAdjointOfPair` at coordinate `1`. -/
@[simp, grind =] theorem szNagyAdjointOfPair_apply_one
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) :
    szNagyAdjointOfPair T Tstar M_T M_Tstar x 1 = M_Tstar (x 0) - T (x (-1)) := by
  simp [szNagyAdjointOfPair_def, ZeroAtInftyContinuousMap.single_eq_of_ne]

/-- Action of `szNagyAdjointOfPair` at shift coordinates `n ≠ 0, 1`. -/
@[simp, grind =] theorem szNagyAdjointOfPair_apply_of_ne
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    szNagyAdjointOfPair T Tstar M_T M_Tstar x n = x (n - 1) := by
  simp [szNagyAdjointOfPair_def, hn0, hn1, ZeroAtInftyContinuousMap.single_eq_of_ne,
    sub_eq_add_neg]

/-- Unconditional infinite-matrix row expansion of `szNagyAdjointOfPair`. -/
theorem szNagyAdjointOfPair_apply_eq_tsum_szNagyAdjointEntry
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) (n : ℤ) :
    szNagyAdjointOfPair T Tstar M_T M_Tstar x n =
      ∑' m : ℤ, szNagyAdjointEntry T Tstar M_T M_Tstar n m (x m) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [szNagyAdjointOfPair_apply_zero,
      tsum_eq_add_of_support_pair (b := -1) (by decide) fun m hm0 hmm1 ↦ by simp [hm0, hmm1]]
    simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [szNagyAdjointOfPair_apply_one,
        tsum_eq_add_of_support_pair (b := -1) (by decide) fun m hm0 hmm1 ↦ by simp [hm0, hmm1]]
      simp [sub_eq_add_neg]
    · rw [szNagyAdjointOfPair_apply_of_ne _ _ _ _ _ hn0 hn1,
        tsum_eq_single (n - 1) fun m hm ↦ by simp [hn0, hn1, hm]]
      simp [hn0, hn1, one_def]

/-! #### Coordinate propagation under powers on `single 0 x` -/

private lemma szNagyDilationOfPair_pow_single_zero_spec
    (T Tstar M_T M_Tstar : X →L[K] X) (x : X) (n : ℕ) :
    let y := ((szNagyDilationOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x)
    (∀ m : ℤ, 1 ≤ m → y m = 0) ∧ y 0 = (T ^ n) x ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n → y (-(k : ℤ)) = M_T ((T ^ (n - k)) x)) ∧
      (∀ m : ℤ, m < -(n : ℤ) → y m = 0) := by
  induction n with
  | zero =>
    refine ⟨fun m hm ↦ by simp [ZeroAtInftyContinuousMap.single_eq_of_ne (show m ≠ 0 by omega) x,
      one_def], by simp [ZeroAtInftyContinuousMap.single_eq_same, one_def],
      fun _ hk1 hk0 ↦ by omega, fun m hm ↦ by
      simp [ZeroAtInftyContinuousMap.single_eq_of_ne (show m ≠ 0 by omega) x, one_def]⟩
  | succ n ih =>
    obtain ⟨ihPos, ihZero, ihNeg, ihLt⟩ := ih
    dsimp only; rw [pow_succ', mul_apply_eq_comp]
    refine ⟨fun m hm ↦ ?_, ?_, fun k hk1 hkn ↦ ?_, fun m hm ↦ ?_⟩
    · rw [szNagyDilationOfPair_apply_of_ne _ _ _ _ _ (by omega) (by omega)]
      exact ihPos (m + 1) (by omega)
    · rw [szNagyDilationOfPair_apply_zero, ihZero, ihPos 1 le_rfl, map_zero, add_zero,
        pow_succ', mul_apply_eq_comp]
    · rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [Nat.cast_one, szNagyDilationOfPair_apply_neg_one, ihZero, ihPos 1 le_rfl, map_zero,
          sub_zero, Nat.add_sub_cancel]
      · rw [szNagyDilationOfPair_apply_of_ne _ _ _ _ _ (by omega) (by omega),
          show -(k : ℤ) + 1 = -((k - 1 : ℕ) : ℤ) by omega,
          ihNeg (k - 1) (by omega) (by omega), show n - (k - 1) = n + 1 - k by omega]
    · rw [szNagyDilationOfPair_apply_of_ne _ _ _ _ _ (by omega) (by omega)]
      exact ihLt (m + 1) (by omega)

/-- Positive coordinates of `(szNagyDilationOfPair ... ^ n) (single 0 x)` vanish. -/
theorem szNagyDilationOfPair_pow_single_zero_of_pos (T Tstar M_T M_Tstar : X →L[K] X) (x : X)
    (n : ℕ) {m : ℤ} (hm : 1 ≤ m) : ((szNagyDilationOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x) m = 0 :=
  (szNagyDilationOfPair_pow_single_zero_spec T Tstar M_T M_Tstar x n).1 m hm

/-- The `0`-th coordinate of `(szNagyDilationOfPair ... ^ n) (single 0 x)` equals `(T ^ n) x`. -/
@[simp, grind =] theorem szNagyDilationOfPair_pow_single_zero_zero (T Tstar M_T M_Tstar : X →L[K] X)
    (x : X) (n : ℕ) : ((szNagyDilationOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x) 0 = (T ^ n) x :=
  (szNagyDilationOfPair_pow_single_zero_spec T Tstar M_T M_Tstar x n).2.1

/-- For `1 ≤ k ≤ n`, coordinate `-k` of `(szNagyDilationOfPair ... ^ n) (single 0 x)` equals
`M_T ((T ^ (n - k)) x)`. -/
theorem szNagyDilationOfPair_pow_single_zero_neg (T Tstar M_T M_Tstar : X →L[K] X) (x : X)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : ((szNagyDilationOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x) (-(k : ℤ)) = M_T ((T ^ (n - k)) x) :=
  (szNagyDilationOfPair_pow_single_zero_spec T Tstar M_T M_Tstar x n).2.2.1 k hk1 hkn

/-- Coordinates strictly below `-n` of `(szNagyDilationOfPair ... ^ n) (single 0 x)` vanish. -/
theorem szNagyDilationOfPair_pow_single_zero_of_lt_neg (T Tstar M_T M_Tstar : X →L[K] X) (x : X)
    (n : ℕ) {m : ℤ} (hm : m < -(n : ℤ)) : ((szNagyDilationOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x) m = 0 :=
  (szNagyDilationOfPair_pow_single_zero_spec T Tstar M_T M_Tstar x n).2.2.2 m hm

private lemma szNagyAdjointOfPair_pow_single_zero_spec
    (T Tstar M_T M_Tstar : X →L[K] X) (x : X) (n : ℕ) :
    let z := ((szNagyAdjointOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x)
    (∀ m : ℤ, m ≤ -1 → z m = 0) ∧ z 0 = (Tstar ^ n) x := by
  induction n with
  | zero =>
    refine ⟨fun m hm ↦ by simp [ZeroAtInftyContinuousMap.single_eq_of_ne (show m ≠ 0 by omega) x,
      one_def], by simp [ZeroAtInftyContinuousMap.single_eq_same, one_def]⟩
  | succ n ih =>
    obtain ⟨ihNeg, ihZero⟩ := ih
    dsimp only; rw [pow_succ', mul_apply_eq_comp]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [szNagyAdjointOfPair_apply_of_ne _ _ _ _ _ (by omega) (by omega)]
      exact ihNeg (m - 1) (by omega)
    · rw [szNagyAdjointOfPair_apply_zero, ihZero, ihNeg (-1) le_rfl, map_zero, add_zero,
        pow_succ', mul_apply_eq_comp]

/-- Negative coordinates of `(szNagyAdjointOfPair ... ^ n) (single 0 x)` vanish. -/
theorem szNagyAdjointOfPair_pow_single_zero_of_neg (T Tstar M_T M_Tstar : X →L[K] X) (x : X)
    (n : ℕ) {m : ℤ} (hm : m ≤ -1) : ((szNagyAdjointOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x) m = 0 :=
  (szNagyAdjointOfPair_pow_single_zero_spec T Tstar M_T M_Tstar x n).1 m hm

/-- The `0`-th coordinate of `(szNagyAdjointOfPair ... ^ n) (single 0 x)` equals
`(Tstar ^ n) x`. -/
@[simp, grind =] theorem szNagyAdjointOfPair_pow_single_zero_zero (T Tstar M_T M_Tstar : X →L[K] X)
    (x : X) (n : ℕ) : ((szNagyAdjointOfPair T Tstar M_T M_Tstar) ^ n)
      (ZeroAtInftyContinuousMap.single (0 : ℤ) x) 0 = (Tstar ^ n) x :=
  (szNagyAdjointOfPair_pow_single_zero_spec T Tstar M_T M_Tstar x n).2

/-! #### Literal `n ≠ 0, 1` matrix entries and failure of surjectivity -/

/-- Infinite-matrix `(n, m)`-entry defined with the literal shift condition `n ≠ 0 ∧ n ≠ 1`,
leaving row `n = 1` identically zero. -/
def szNagyRawEntry (T Tstar M_T M_Tstar : X →L[K] X) (n m : ℤ) : X →L[K] X :=
  if n = 0 ∧ m = 0 then T
  else if n = 0 ∧ m = 1 then M_Tstar
  else if n = -1 ∧ m = 0 then M_T
  else if n = -1 ∧ m = 1 then -Tstar
  else if n ≠ 0 ∧ n ≠ 1 ∧ m = n + 1 then 1
  else 0

/-- Definitional unfolding equality for `szNagyRawEntry`. -/
theorem szNagyRawEntry_def (T Tstar M_T M_Tstar : X →L[K] X) (n m : ℤ) :
    szNagyRawEntry T Tstar M_T M_Tstar n m =
      if n = 0 ∧ m = 0 then T
      else if n = 0 ∧ m = 1 then M_Tstar
      else if n = -1 ∧ m = 0 then M_T
      else if n = -1 ∧ m = 1 then -Tstar
      else if n ≠ 0 ∧ n ≠ 1 ∧ m = n + 1 then 1
      else 0 := by unfold szNagyRawEntry; rfl

/-- Every entry in row `1` of `szNagyRawEntry` vanishes. -/
@[simp, grind =] theorem szNagyRawEntry_one (T Tstar M_T M_Tstar : X →L[K] X) (m : ℤ) :
    szNagyRawEntry T Tstar M_T M_Tstar 1 m = 0 := by simp [szNagyRawEntry_def]

/-- Bilateral operator `C₀(ℤ, X) →L[K] C₀(ℤ, X)` induced by the literal `n ≠ 0 ∧ n ≠ 1` entry
formula `szNagyRawEntry`. -/
noncomputable def szNagyRawOfPair (T Tstar M_T M_Tstar : X →L[K] X) : C₀(ℤ, X) →L[K] C₀(ℤ, X) :=
  (ZeroAtInftyContinuousMap.indicatorCLM K {(1 : ℤ)}ᶜ).comp
    (szNagyDilationOfPair T Tstar M_T M_Tstar)

/-- Definitional unfolding equality for `szNagyRawOfPair`. -/
theorem szNagyRawOfPair_def (T Tstar M_T M_Tstar : X →L[K] X) :
    szNagyRawOfPair T Tstar M_T M_Tstar =
      (ZeroAtInftyContinuousMap.indicatorCLM K {(1 : ℤ)}ᶜ).comp
        (szNagyDilationOfPair T Tstar M_T M_Tstar) := by unfold szNagyRawOfPair; rfl

/-- Coordinate `1` of `szNagyRawOfPair` vanishes identically. -/
@[simp, grind =] theorem szNagyRawOfPair_apply_one (T Tstar M_T M_Tstar : X →L[K] X)
    (z : C₀(ℤ, X)) : szNagyRawOfPair T Tstar M_T M_Tstar z 1 = 0 := by simp [szNagyRawOfPair_def]

/-- Every coordinate of `szNagyRawOfPair` equals the unconditional row sum of `szNagyRawEntry`. -/
theorem szNagyRawOfPair_apply_eq_tsum_szNagyRawEntry
    (T Tstar M_T M_Tstar : X →L[K] X) (x : C₀(ℤ, X)) (n : ℤ) :
    szNagyRawOfPair T Tstar M_T M_Tstar x n =
      ∑' m : ℤ, szNagyRawEntry T Tstar M_T M_Tstar n m (x m) := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [show szNagyRawOfPair T Tstar M_T M_Tstar x n = szNagyDilationOfPair T Tstar M_T M_Tstar x n
      by simp [szNagyRawOfPair_def, hn1], szNagyDilationOfPair_apply_eq_tsum_szNagyEntry]
    refine tsum_congr fun m ↦ DFunLike.congr_fun ?_ (x m)
    rcases eq_or_ne n 0 with rfl | hn0
    · by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;>
        simp [szNagyEntry_def, szNagyRawEntry_def, *]
    · rcases eq_or_ne n (-1) with rfl | hnm1
      · by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;>
          simp [szNagyEntry_def, szNagyRawEntry_def, *]
      · simp [szNagyEntry_def, szNagyRawEntry_def, hn0, hn1, hnm1]

/-- On any nontrivial normed space `X`, `szNagyRawOfPair` vanishes at coordinate `1` and hence is
never surjective. -/
theorem not_surjective_szNagyRawOfPair [Nontrivial X] (T Tstar M_T M_Tstar : X →L[K] X) :
    ¬ Function.Surjective (szNagyRawOfPair T Tstar M_T M_Tstar) := by
  intro hsurj
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨z, hz⟩ := hsurj (ZeroAtInftyContinuousMap.single (1 : ℤ) v)
  have h1 := congr($hz 1)
  rw [szNagyRawOfPair_apply_one, ZeroAtInftyContinuousMap.single_eq_same] at h1
  exact hv h1.symm

end DilationOperators

/-! ### Algebraic inverses, power compression, and polynomial compression -/

section SzNagyAlgebraAndCompression

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- Right-inverse identity `U * V = 1` on `C₀(ℤ, X)` for a magic defect pair. -/
theorem IsMagicDefectPair.szNagyDilation_mul_adjoint {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar *
        szNagyAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar = 1 := by
  let Tstar := h.isPadicAdjointable.adjoint
  ext x n
  simp only [mul_apply_eq_comp, one_def, id_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [szNagyDilationOfPair_apply_zero, szNagyAdjointOfPair_apply_zero,
      szNagyAdjointOfPair_apply_one, map_add, map_sub]
    exact add_sub_eq_of_eq
      (by simpa [sq, one_def] using
        DFunLike.congr_fun (by rw [h.defectStar_sq]; abel : T * Tstar + M_Tstar ^ 2 = 1) (x 0))
      (by simpa [one_def] using DFunLike.congr_fun h.mul_defect (x (-1)))
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · rw [szNagyDilationOfPair_apply_neg_one, szNagyAdjointOfPair_apply_zero,
        szNagyAdjointOfPair_apply_one, map_add, map_sub]
      exact add_sub_sub_eq_of_eq
        (by simpa [one_def] using DFunLike.congr_fun h.defect_mul_adjoint (x 0))
        (by simpa [sq, one_def] using
          DFunLike.congr_fun (by rw [h.defect_sq]; abel : M_T ^ 2 + Tstar * T = 1) (x (-1)))
    · rw [szNagyDilationOfPair_apply_of_ne _ _ _ _ _ hn0 hnm1,
        szNagyAdjointOfPair_apply_of_ne _ _ _ _ _ (by omega) (by omega), add_sub_cancel_right]

/-- Left-inverse identity `V * U = 1` on `C₀(ℤ, X)` for a magic defect pair. -/
theorem IsMagicDefectPair.szNagyAdjoint_mul_dilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    szNagyAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar *
        szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar = 1 := by
  let Tstar := h.isPadicAdjointable.adjoint
  ext x n
  simp only [mul_apply_eq_comp, one_def, id_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [szNagyAdjointOfPair_apply_zero, szNagyDilationOfPair_apply_zero,
      szNagyDilationOfPair_apply_neg_one, map_add, map_sub]
    exact add_sub_eq_of_eq
      (by simpa [sq, one_def] using
        DFunLike.congr_fun (by rw [h.defect_sq]; abel : Tstar * T + M_T ^ 2 = 1) (x 0))
      (by simpa [one_def] using (DFunLike.congr_fun h.defect_mul_adjoint (x 1)).symm)
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [szNagyAdjointOfPair_apply_one, szNagyDilationOfPair_apply_zero,
        szNagyDilationOfPair_apply_neg_one, map_add, map_sub]
      exact add_sub_sub_eq_of_eq
        (by simpa [one_def] using (DFunLike.congr_fun h.mul_defect (x 0)).symm)
        (by simpa [sq, one_def] using
          DFunLike.congr_fun (by rw [h.defectStar_sq]; abel : M_Tstar ^ 2 + T * Tstar = 1) (x 1))
    · rw [szNagyAdjointOfPair_apply_of_ne _ _ _ _ _ hn0 hn1,
        szNagyDilationOfPair_apply_of_ne _ _ _ _ _ (by omega) (by omega), sub_add_cancel]

/-- Power compression identity `P_X ∘ U ^ n ∘ ι_X = T ^ n` for every `n : ℕ`. -/
theorem IsMagicDefectPair.eval_zero_szNagyDilation_pow_single_zero {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) (n : ℕ) :
    (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)).comp
      (((szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ n).comp
        (ZeroAtInftyContinuousMap.singleCLM K (β := X) (0 : ℤ))) = T ^ n := by
  ext x; simp only [comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
    ZeroAtInftyContinuousMap.singleCLM_apply, szNagyDilationOfPair_pow_single_zero_zero]

/-- Adjoint power compression identity `P_X ∘ V ^ n ∘ ι_X = (T*) ^ n` for every `n : ℕ`. -/
theorem IsMagicDefectPair.eval_zero_szNagyAdjoint_pow_single_zero {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) (n : ℕ) :
    (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)).comp
      (((szNagyAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ n).comp
        (ZeroAtInftyContinuousMap.singleCLM K (β := X) (0 : ℤ))) =
      h.isPadicAdjointable.adjoint ^ n := by
  ext x; simp only [comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
    ZeroAtInftyContinuousMap.singleCLM_apply, szNagyAdjointOfPair_pow_single_zero_zero]

/-- Polynomial compression identity `P_X ∘ f(U) ∘ ι_X = f(T)` for a magic defect pair. -/
theorem IsMagicDefectPair.eval_zero_aeval_szNagyDilation_single_zero {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) (f : Polynomial K) :
    (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)).comp
      ((Polynomial.aeval
        (szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) f).comp
        (ZeroAtInftyContinuousMap.singleCLM K (β := X) (0 : ℤ))) = Polynomial.aeval T f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_comp, comp_add, hp, hq]
  | monomial n a =>
    ext x
    simp only [Polynomial.aeval_monomial, comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
      mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply, FunLike.coe_smul, Pi.smul_apply]
    congr 1
    simpa only [comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply] using
      DFunLike.congr_fun (h.eval_zero_szNagyDilation_pow_single_zero n) x

/-- Canonical bilateral p-adic Sz.-Nagy unitary dilation `C₀(ℤ, X) →L[K] C₀(ℤ, X)` of a magic
contraction `T : X →L[K] X`. -/
noncomputable def IsMagicContraction.szNagyDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) : C₀(ℤ, X) →L[K] C₀(ℤ, X) :=
  szNagyDilationOfPair T hT.adjoint hT.defect hT.defectStar

/-- Definitional unfolding equality for `IsMagicContraction.szNagyDilation`. -/
theorem IsMagicContraction.szNagyDilation_def {T : X →L[K] X} (hT : IsMagicContraction T) :
    hT.szNagyDilation = szNagyDilationOfPair T hT.adjoint hT.defect hT.defectStar := by
  unfold IsMagicContraction.szNagyDilation; rfl

private lemma IsMagicContraction.isMagicDefectPair_adjoint_eq {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    hT.isMagicDefectPair.isPadicAdjointable.adjoint = hT.adjoint :=
  hT.isPadicAdjointPair.adjoint_eq hT.isMagicDefectPair.isPadicAdjointable

/-- Power compression `P_X ∘ U ^ n ∘ ι_X = T ^ n` for a magic contraction `T`. -/
theorem IsMagicContraction.eval_zero_szNagyDilation_pow_single_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) (n : ℕ) :
    (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)).comp
      ((hT.szNagyDilation ^ n).comp
        (ZeroAtInftyContinuousMap.singleCLM K (β := X) (0 : ℤ))) = T ^ n := by
  rw [hT.szNagyDilation_def, ← hT.isMagicDefectPair_adjoint_eq]
  exact hT.isMagicDefectPair.eval_zero_szNagyDilation_pow_single_zero n

/-- Polynomial compression identity `P_X ∘ f(U) ∘ ι_X = f(T)` for a magic contraction `T`. -/
theorem IsMagicContraction.eval_zero_aeval_szNagyDilation_single_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) (f : Polynomial K) :
    (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)).comp
      ((Polynomial.aeval hT.szNagyDilation f).comp
        (ZeroAtInftyContinuousMap.singleCLM K (β := X) (0 : ℤ))) = Polynomial.aeval T f := by
  rw [hT.szNagyDilation_def, ← hT.isMagicDefectPair_adjoint_eq]
  exact hT.isMagicDefectPair.eval_zero_aeval_szNagyDilation_single_zero f

end SzNagyAlgebraAndCompression

/-! ### Unitarity, adjoint characterization, and raw non-unitarity on `C₀(ℤ, X)` -/

section SzNagyUnitaryDilation

variable {K X : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- The `0`-th coordinate projection `(singleCLM K 0).comp (evalCLM K 0)` on `C₀(ℤ, X)` is a
p-adic projection. -/
theorem isPadicProjection_single_zero_comp_eval_zero :
    IsPadicProjection
      ((ZeroAtInftyContinuousMap.singleCLM K (β := X) (0 : ℤ)).comp
        (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ))) :=
  ContinuousLinearMap.isPadicProjection_singleCLM_comp_evalCLM (0 : ℤ)

private lemma isPadicAdjointPair_truncated_shifts :
    IsPadicAdjointPair
      ((ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), -1}ᶜ)).comp
        (shiftCLM K X (Equiv.subRight (1 : ℤ))))
      ((ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), 1}ᶜ)).comp
        (shiftCLM K X (Equiv.addRight (1 : ℤ)))) := by
  set L := (ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), -1}ᶜ)).comp
    (shiftCLM K X (Equiv.subRight (1 : ℤ)))
  set R := (ZeroAtInftyContinuousMap.indicatorCLM K ({(0 : ℤ), 1}ᶜ)).comp
    (shiftCLM K X (Equiv.addRight (1 : ℤ)))
  rw [isPadicAdjointPair_iff]
  intro x y
  rw [inner_c0Int_eq, inner_c0Int_eq,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun m ↦ padicInner K (x m) (R y m))]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [L, R, shiftCLM]
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · simp [L, R, shiftCLM]
    · rw [show L x n = x (n + 1) by simp [L, hn0, hnm1, shiftCLM],
        show R y (n + 1) = y n by
          simp [R, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega, shiftCLM]]

/-- `szNagyDilationOfPair` and `szNagyAdjointOfPair` form a p-adic adjoint pair on `C₀(ℤ, X)`. -/
theorem IsMagicDefectPair.isPadicAdjointPair_szNagyDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) : IsPadicAdjointPair
      (szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar)
      (szNagyAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) := by
  have hs0 := isPadicAdjointPair_singleCLM_evalCLM (K := K) (X := X) (0 : ℤ)
  have hs1 := isPadicAdjointPair_singleCLM_evalCLM (K := K) (X := X) (1 : ℤ)
  have hsm1 := isPadicAdjointPair_singleCLM_evalCLM (K := K) (X := X) (-1 : ℤ)
  have hrow0 := hs0.comp ((h.isPadicAdjointable.isPadicAdjointPair.comp hs0.symm).add
    ((isPadicSelfAdjoint_iff.mp h.defectStar_selfAdjoint).comp hs1.symm))
  have hrowm1 := hsm1.comp (((isPadicSelfAdjoint_iff.mp h.defect_selfAdjoint).comp hs0.symm).sub
    (h.isPadicAdjointable.isPadicAdjointPair.symm.comp hs1.symm))
  have hsum := (isPadicAdjointPair_truncated_shifts (K := K) (X := X)).add hrow0 |>.add hrowm1
  unfold shiftCLM at hsum
  rw [← szNagyDilationOfPair_def] at hsum
  convert hsum using 1
  ext1 y
  simp only [szNagyAdjointOfPair_def, add_apply, sub_apply, comp_apply,
    ZeroAtInftyContinuousMap.evalCLM_apply, map_add, map_sub]
  abel

/-- Unitarity of `szNagyDilationOfPair` on `C₀(ℤ, X)` for a magic defect pair. -/
theorem IsMagicDefectPair.isPadicUnitary_szNagyDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    IsPadicUnitary (szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) :=
  IsPadicUnitary.of_isPadicAdjointPair h.isPadicAdjointPair_szNagyDilation
    h.szNagyDilation_mul_adjoint h.szNagyAdjoint_mul_dilation

/-- The p-adic adjoint of `szNagyDilationOfPair` equals `szNagyAdjointOfPair`. -/
@[grind =] theorem IsMagicDefectPair.adjoint_szNagyDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) (hU : IsPadicAdjointable
      (szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) :=
      h.isPadicUnitary_szNagyDilation.isPadicAdjointable) :
    hU.adjoint = szNagyAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar :=
  h.isPadicAdjointPair_szNagyDilation.adjoint_eq hU

/-- The bilateral p-adic Sz.-Nagy dilation `hT.szNagyDilation` is p-adic unitary. -/
theorem IsMagicContraction.isPadicUnitary_szNagyDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) : IsPadicUnitary hT.szNagyDilation := by
  rw [hT.szNagyDilation_def, ← hT.isMagicDefectPair_adjoint_eq]
  exact hT.isMagicDefectPair.isPadicUnitary_szNagyDilation

/-- The p-adic adjoint of `hT.szNagyDilation` equals `szNagyAdjointOfPair`. -/
@[simp, grind =] theorem IsMagicContraction.adjoint_szNagyDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) (hU : IsPadicAdjointable hT.szNagyDilation :=
      hT.isPadicUnitary_szNagyDilation.isPadicAdjointable) :
    hU.adjoint = szNagyAdjointOfPair T hT.adjoint hT.defect hT.defectStar := by
  have hp : IsPadicAdjointPair hT.szNagyDilation
      (szNagyAdjointOfPair T hT.adjoint hT.defect hT.defectStar) := by
    rw [hT.szNagyDilation_def, ← hT.isMagicDefectPair_adjoint_eq]
    exact hT.isMagicDefectPair.isPadicAdjointPair_szNagyDilation
  exact hp.adjoint_eq hU

/-- Adjoint power compression `P_X ∘ (U*) ^ n ∘ ι_X = (T*) ^ n` for a magic contraction. -/
theorem IsMagicContraction.eval_zero_adjoint_szNagyDilation_pow_single_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) (n : ℕ) :
    (ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)).comp
      ((hT.isPadicUnitary_szNagyDilation.isPadicAdjointable.adjoint ^ n).comp
        (ZeroAtInftyContinuousMap.singleCLM K (β := X) (0 : ℤ))) = hT.adjoint ^ n := by
  rw [hT.adjoint_szNagyDilation, ← hT.isMagicDefectPair_adjoint_eq]
  exact hT.isMagicDefectPair.eval_zero_szNagyAdjoint_pow_single_zero n

/-- Non-unitarity of the literal `n ≠ 0, 1` operator `szNagyRawOfPair` on nontrivial `X`. -/
theorem not_isPadicUnitary_szNagyRawOfPair [Nontrivial X] (T Tstar M_T M_Tstar : X →L[K] X) :
    ¬ IsPadicUnitary (szNagyRawOfPair T Tstar M_T M_Tstar) := fun hU ↦
  not_surjective_szNagyRawOfPair T Tstar M_T M_Tstar fun y ↦
    ⟨hU.isPadicAdjointable.adjoint y, by
      simpa only [mul_apply_eq_comp, one_def, id_apply] using DFunLike.congr_fun hU.mul_adjoint y⟩

end SzNagyUnitaryDilation

/-! ### Degree-free p-adic von Neumann inequality -/

section VonNeumannInequality

variable {K X : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- Degree-free p-adic von Neumann inequality via Sz.-Nagy dilation for a magic defect pair. -/
theorem IsMagicDefectPair.norm_aeval_le_szNagyDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) (f : Polynomial K) :
    ‖Polynomial.aeval T f‖ ≤ ‖Polynomial.aeval
      (szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) f‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hx := DFunLike.congr_fun (h.eval_zero_aeval_szNagyDilation_single_zero f) x
  rw [← hx, comp_apply, comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
  refine (ZeroAtInftyContinuousMap.norm_coe_le_norm _ 0).trans ?_
  simpa using le_opNorm
    (Polynomial.aeval (szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) f)
    (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)

/-- Degree-free p-adic von Neumann inequality via Sz.-Nagy dilation for a magic contraction. -/
theorem IsMagicContraction.norm_aeval_le_szNagyDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) (f : Polynomial K) :
    ‖Polynomial.aeval T f‖ ≤ ‖Polynomial.aeval hT.szNagyDilation f‖ := by
  rw [hT.szNagyDilation_def, ← hT.isMagicDefectPair_adjoint_eq]
  exact hT.isMagicDefectPair.norm_aeval_le_szNagyDilation f

end VonNeumannInequality

/-! ### Explicit `ℚ_[p]` counterexample for the literal `n ≠ 0, 1` shift formula -/

section PadicRawCounterexample

variable {p : ℕ} [Fact p.Prime]

/-- Over `ℚ_[p]`, `szNagyRawOfPair 1 1 0 0` is not surjective on `C₀(ℤ, ℚ_[p])`. -/
theorem not_surjective_szNagyRaw_padic :
    ¬ Function.Surjective (szNagyRawOfPair (K := ℚ_[p]) (X := ℚ_[p]) 1 1 0 0) :=
  not_surjective_szNagyRawOfPair 1 1 0 0

/-- Non-unitarity of `szNagyRawOfPair 1 1 0 0` on `C₀(ℤ, ℚ_[p])`. -/
theorem not_isPadicUnitary_szNagyRaw_padic :
    ¬ IsPadicUnitary (szNagyRawOfPair (K := ℚ_[p]) (X := ℚ_[p]) 1 1 0 0) :=
  not_isPadicUnitary_szNagyRawOfPair 1 1 0 0

end PadicRawCounterexample

end Papers.arxiv_2209_12012
