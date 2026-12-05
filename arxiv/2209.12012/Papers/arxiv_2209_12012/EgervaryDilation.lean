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
public import Papers.arxiv_2209_12012.Defs

/-!
# p-adic Egerváry `N`-Dilation and p-adic von Neumann Inequality

This module formalizes the finite `(N + 1) × (N + 1)` Egerváry unitary dilation and the resulting
p-adic von Neumann polynomial inequality from K. Mahesh Krishna, *p-adic Magic Contractions, p-adic
von Neumann Inequality and p-adic Sz.-Nagy Dilation* (`arXiv:2209.12012v1`, lines 199–252):

1. **p-adic Egerváry `N`-dilation**: For every positive natural number `1 ≤ N` (matching the paper's
   convention `ℕ = {1, 2, ...}`) and any magic defect pair `(M_T, M_{T*})` of a bounded linear
   operator `T : X →L[K] X` on a non-Archimedean inner product space, the `(N + 1) × (N + 1)` block
   operator `U` on `Fin (N + 1) → X` is p-adic unitary with explicit inverse and p-adic adjoint `V`,
   satisfies the finite power compression identities `P_X ∘ U^k ∘ ι_X = T^k` and
   `P_X ∘ (U*)^k ∘ ι_X = (T*)^k` for all `k ≤ N`, and satisfies
   `P_X ∘ U^(N + 1) ∘ ι_X = T^(N + 1) + M_{T*} * M_T` at exponent `N + 1`.
2. **p-adic von Neumann inequality**: For every `1 ≤ N`, any Egerváry `N`-dilation `U` of `T`, and
   any polynomial `f ∈ K[X]` with `f.natDegree ≤ N`, polynomial compression
   `P_X ∘ f(U) ∘ ι_X = f(T)` yields the operator norm inequality `‖f(T)‖ ≤ ‖f(U)‖`.

## Main declarations & source correspondence

All declarations live in `Papers.arxiv_2209_12012`:

- **Theorem 2.7 (, Equation `\ref{FINITEDILATIONEQUATION}`, lines 199–235)**:
  - Block operators: `egervaryDilationOfPair`, `egervaryDilationOfPair_def`,
    `egervaryDilationOfPair_apply_zero`, `egervaryDilationOfPair_apply_one`,
    `egervaryDilationOfPair_apply_of_two_le`, `egervaryAdjointOfPair`, `egervaryAdjointOfPair_def`,
    `egervaryAdjointOfPair_apply_zero`, `egervaryAdjointOfPair_apply_last`,
    `egervaryAdjointOfPair_apply_of_pos_of_lt`.
  - Defect-pair unitarity and power compressions (`k ≤ N` and sharpness at `N + 1`):
    `IsMagicDefectPair.isPadicAdjointPair_egervaryDilation`,
    `IsMagicDefectPair.egervaryDilation_mul_adjoint`,
    `IsMagicDefectPair.egervaryAdjoint_mul_dilation`,
    `IsMagicDefectPair.isPadicUnitary_egervaryDilation`,
    `IsMagicDefectPair.adjoint_egervaryDilation_eq`,
    `IsMagicDefectPair.proj_zero_egervaryDilation_pow_single_zero`,
    `IsMagicDefectPair.proj_zero_egervaryAdjoint_pow_single_zero`,
    `IsMagicDefectPair.proj_zero_egervaryDilation_pow_succ_single_zero`.
  - Magic-contraction API: `IsMagicContraction.egervaryDilation`,
    `IsMagicContraction.egervaryDilation_def`, `IsMagicContraction.egervaryDilation_apply_zero`,
    `IsMagicContraction.isPadicUnitary_egervaryDilation`,
    `IsMagicContraction.proj_zero_egervaryDilation_pow_single_zero`,
    `IsMagicContraction.proj_zero_adjoint_egervaryDilation_pow_single_zero`.
- **Theorem 2.8 (, p-adic von Neumann inequality, lines 236–252)**:
  `IsMagicDefectPair.proj_zero_aeval_egervaryDilation_single_zero`,
  `IsMagicDefectPair.norm_aeval_le_egervaryDilation`,
  `IsMagicContraction.norm_aeval_le_egervaryDilation`.
-/

public section

namespace Papers.arxiv_2209_12012

open NormedSpace ContinuousLinearMap

/-! ### `(N + 1) × (N + 1)` Egerváry Block Operators -/

section EgervaryPairRing

variable {K X : Type*} [Ring K] [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module K X]

/-- The `(N + 1) × (N + 1)` Egerváry dilation operator on `Fin (N + 1) → X` associated with an
operator quadruple `(T, Tstar, M_T, M_Tstar)` for `1 ≤ N`: coordinate `0` is
`T (v 0) + M_Tstar (v (Fin.last N))`, coordinate `1` is `M_T (v 0) - Tstar (v (Fin.last N))`, and
coordinate `i` for `2 ≤ i` shifts from `v (i - 1)`. Returns `0` when `N = 0`. -/
def egervaryDilationOfPair (N : ℕ) (T Tstar M_T M_Tstar : X →L[K] X) :
    (Fin (N + 1) → X) →L[K] (Fin (N + 1) → X) :=
  if 1 ≤ N then
    ContinuousLinearMap.pi fun i : Fin (N + 1) ↦
      if (i : ℕ) = 0 then
        T.comp (ContinuousLinearMap.proj 0) + M_Tstar.comp (ContinuousLinearMap.proj (Fin.last N))
      else if (i : ℕ) = 1 then
        M_T.comp (ContinuousLinearMap.proj 0) - Tstar.comp (ContinuousLinearMap.proj (Fin.last N))
      else
        ContinuousLinearMap.proj ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  else
    0

/-- Definitional unfolding equality for `egervaryDilationOfPair`. -/
theorem egervaryDilationOfPair_def (N : ℕ) (T Tstar M_T M_Tstar : X →L[K] X) :
    egervaryDilationOfPair N T Tstar M_T M_Tstar =
      if 1 ≤ N then
        ContinuousLinearMap.pi fun i : Fin (N + 1) ↦
          if (i : ℕ) = 0 then
            T.comp (ContinuousLinearMap.proj 0) +
              M_Tstar.comp (ContinuousLinearMap.proj (Fin.last N))
          else if (i : ℕ) = 1 then
            M_T.comp (ContinuousLinearMap.proj 0) -
              Tstar.comp (ContinuousLinearMap.proj (Fin.last N))
          else
            ContinuousLinearMap.proj ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      else
        0 := by
  unfold egervaryDilationOfPair
  rfl

/-- Zero-coordinate evaluation of `egervaryDilationOfPair` when `1 ≤ N`. -/
@[simp, grind =]
theorem egervaryDilationOfPair_apply_zero {N : ℕ} (hN : 1 ≤ N)
    (T Tstar M_T M_Tstar : X →L[K] X) (v : Fin (N + 1) → X) :
    egervaryDilationOfPair N T Tstar M_T M_Tstar v 0 =
      T (v 0) + M_Tstar (v (Fin.last N)) := by
  simp [egervaryDilationOfPair_def, hN]

/-- First-coordinate evaluation of `egervaryDilationOfPair` when `1 ≤ N`. -/
theorem egervaryDilationOfPair_apply_one {N : ℕ} (hN : 1 ≤ N)
    (T Tstar M_T M_Tstar : X →L[K] X) (v : Fin (N + 1) → X) :
    egervaryDilationOfPair N T Tstar M_T M_Tstar v ⟨1, Nat.succ_lt_succ hN⟩ =
      M_T (v 0) - Tstar (v (Fin.last N)) := by
  simp [egervaryDilationOfPair_def, hN]

/-- Shift-coordinate evaluation of `egervaryDilationOfPair` for coordinates `2 ≤ i`. -/
theorem egervaryDilationOfPair_apply_of_two_le {N : ℕ}
    (T Tstar M_T M_Tstar : X →L[K] X) (v : Fin (N + 1) → X)
    {i : Fin (N + 1)} (hi : 2 ≤ (i : ℕ)) :
    egervaryDilationOfPair N T Tstar M_T M_Tstar v i =
      v ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  have hN : 1 ≤ N := by omega
  have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
  have hi1 : (i : ℕ) ≠ 1 := by omega
  simp [egervaryDilationOfPair_def, hN, hi0, hi1]

/-- The `(N + 1) × (N + 1)` Egerváry adjoint/inverse block operator on `Fin (N + 1) → X`
associated with an operator quadruple `(T, Tstar, M_T, M_Tstar)` for `1 ≤ N`: coordinate `0` is
`Tstar (w 0) + M_T (w 1)`, coordinate `j` for `1 ≤ j < N` shifts from `w (j + 1)`, and coordinate
`Fin.last N` is `M_Tstar (w 0) - T (w 1)`. Returns `0` when `N = 0`. -/
def egervaryAdjointOfPair (N : ℕ) (T Tstar M_T M_Tstar : X →L[K] X) :
    (Fin (N + 1) → X) →L[K] (Fin (N + 1) → X) :=
  if hN : 1 ≤ N then
    let one : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    ContinuousLinearMap.pi fun j : Fin (N + 1) ↦
      if (j : ℕ) = 0 then
        Tstar.comp (ContinuousLinearMap.proj 0) + M_T.comp (ContinuousLinearMap.proj one)
      else if hj : (j : ℕ) < N then
        ContinuousLinearMap.proj ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩
      else
        M_Tstar.comp (ContinuousLinearMap.proj 0) - T.comp (ContinuousLinearMap.proj one)
  else
    0

/-- Definitional unfolding equality for `egervaryAdjointOfPair`. -/
theorem egervaryAdjointOfPair_def (N : ℕ) (T Tstar M_T M_Tstar : X →L[K] X) :
    egervaryAdjointOfPair N T Tstar M_T M_Tstar =
      if hN : 1 ≤ N then
        let one : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
        ContinuousLinearMap.pi fun j : Fin (N + 1) ↦
          if (j : ℕ) = 0 then
            Tstar.comp (ContinuousLinearMap.proj 0) + M_T.comp (ContinuousLinearMap.proj one)
          else if hj : (j : ℕ) < N then
            ContinuousLinearMap.proj ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩
          else
            M_Tstar.comp (ContinuousLinearMap.proj 0) - T.comp (ContinuousLinearMap.proj one)
      else
        0 := by
  unfold egervaryAdjointOfPair
  rfl

/-- Zero-coordinate evaluation of `egervaryAdjointOfPair` when `1 ≤ N`. -/
@[simp, grind =]
theorem egervaryAdjointOfPair_apply_zero {N : ℕ} (hN : 1 ≤ N)
    (T Tstar M_T M_Tstar : X →L[K] X) (w : Fin (N + 1) → X) :
    egervaryAdjointOfPair N T Tstar M_T M_Tstar w 0 =
      Tstar (w 0) + M_T (w ⟨1, Nat.succ_lt_succ hN⟩) := by
  simp [egervaryAdjointOfPair_def, hN]

/-- Last-coordinate evaluation of `egervaryAdjointOfPair` when `1 ≤ N`. -/
@[simp, grind =]
theorem egervaryAdjointOfPair_apply_last {N : ℕ} (hN : 1 ≤ N)
    (T Tstar M_T M_Tstar : X →L[K] X) (w : Fin (N + 1) → X) :
    egervaryAdjointOfPair N T Tstar M_T M_Tstar w (Fin.last N) =
      M_Tstar (w 0) - T (w ⟨1, Nat.succ_lt_succ hN⟩) := by
  have hne : N ≠ 0 := by omega
  simp [egervaryAdjointOfPair_def, hN, hne]

/-- Shift-coordinate evaluation of `egervaryAdjointOfPair` for coordinates `1 ≤ j < N`. -/
theorem egervaryAdjointOfPair_apply_of_pos_of_lt {N : ℕ}
    (T Tstar M_T M_Tstar : X →L[K] X) (w : Fin (N + 1) → X)
    {j : Fin (N + 1)} (hj0 : 1 ≤ (j : ℕ)) (hjN : (j : ℕ) < N) :
    egervaryAdjointOfPair N T Tstar M_T M_Tstar w j =
      w ⟨(j : ℕ) + 1, Nat.succ_lt_succ hjN⟩ := by
  have hN : 1 ≤ N := by omega
  have hne : j ≠ 0 := fun h ↦ by subst h; simp at hj0
  simp [egervaryAdjointOfPair_def, hN, hne, hjN]

/-- Exact coordinatewise formula for the `k`-th iterate `(U ^ k) (single 0 x)` of the Egerváry
block operator for all `k ≤ N`. -/
private theorem egervaryDilationOfPair_pow_single_zero_apply {N : ℕ} (hN : 1 ≤ N)
    (T Tstar M_T M_Tstar : X →L[K] X) {k : ℕ} (hk : k ≤ N) (x : X) (i : Fin (N + 1)) :
    ((egervaryDilationOfPair N T Tstar M_T M_Tstar ^ k)
        (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0 x)) i =
      if (i : ℕ) = 0 then (T ^ k) x
      else if (i : ℕ) ≤ k then M_T ((T ^ (k - (i : ℕ))) x)
      else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, single_apply]
    by_cases hi : i = 0
    · subst hi
      simp [Pi.single_eq_same]
    · have hval : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hnle : ¬ (i : ℕ) ≤ 0 := by omega
      simp [Pi.single_eq_of_ne hi, hval, hnle]
  | succ k ih =>
    have hk_le : k ≤ N := by omega
    have hlast_zero :
        ((egervaryDilationOfPair N T Tstar M_T M_Tstar ^ k)
            (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0 x))
          (Fin.last N) = 0 := by
      rw [ih hk_le (Fin.last N)]
      have hne : N ≠ 0 := by omega
      have hnle : ¬ N ≤ k := by omega
      simp [Fin.val_last, hne, hnle]
    have hzero_eq :
        ((egervaryDilationOfPair N T Tstar M_T M_Tstar ^ k)
            (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0 x)) 0 =
          (T ^ k) x := by
      simpa using ih hk_le 0
    rw [pow_succ', mul_apply_eq_comp]
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      rw [egervaryDilationOfPair_apply_zero hN, hzero_eq, hlast_zero, map_zero, add_zero,
        pow_succ', mul_apply_eq_comp]
      simp
    · by_cases hi1 : (i : ℕ) = 1
      · have hi_eq : i = ⟨1, Nat.succ_lt_succ hN⟩ := Fin.ext hi1
        subst hi_eq
        rw [egervaryDilationOfPair_apply_one hN, hzero_eq, hlast_zero, map_zero, sub_zero]
        have hle : (1 : ℕ) ≤ k + 1 := by omega
        have hsub : k + 1 - 1 = k := by omega
        simp [hle, hsub]
      · have hi2 : 2 ≤ (i : ℕ) := by omega
        rw [egervaryDilationOfPair_apply_of_two_le T Tstar M_T M_Tstar _ hi2,
          ih hk_le ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩]
        have hpred_ne : (i : ℕ) - 1 ≠ 0 := by omega
        simp only [hi0, ↓reduceIte, hpred_ne]
        by_cases hle : (i : ℕ) ≤ k + 1
        · have hle' : (i : ℕ) - 1 ≤ k := by omega
          have hsub : k - ((i : ℕ) - 1) = k + 1 - (i : ℕ) := by omega
          simp [hle, hle', hsub]
        · have hnle' : ¬ (i : ℕ) - 1 ≤ k := by omega
          simp [hle, hnle']

end EgervaryPairRing

/-! ### Unitarity and Power Compression Identities -/

section EgervaryDilationPadic

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- For `1 ≤ N` and a magic defect pair `(M_T, M_Tstar)` of `T`, `egervaryDilationOfPair` and
`egervaryAdjointOfPair` form a p-adic adjoint pair on `Fin (N + 1) → X`. -/
theorem IsMagicDefectPair.isPadicAdjointPair_egervaryDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) :
    IsPadicAdjointPair
      (egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar)
      (egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [isPadicAdjointPair_iff]
  intro v w
  have hM1 : 1 ≤ M + 1 := Nat.le_add_left 1 M
  let U := egervaryDilationOfPair (M + 1) T h.isPadicAdjointable.adjoint M_T M_Tstar
  let V := egervaryAdjointOfPair (M + 1) T h.isPadicAdjointable.adjoint M_T M_Tstar
  have hM_self : ∀ x y : X, padicInner K (M_T x) y = padicInner K x (M_T y) :=
    isPadicAdjointPair_iff.mp (isPadicSelfAdjoint_iff.mp h.defect_selfAdjoint)
  have hMs_self : ∀ x y : X, padicInner K (M_Tstar x) y = padicInner K x (M_Tstar y) :=
    isPadicAdjointPair_iff.mp (isPadicSelfAdjoint_iff.mp h.defectStar_selfAdjoint)
  have hlhs : padicInner K (U v) w =
      padicInner K (U v 0) (w 0) + padicInner K (U v ⟨1, Nat.succ_lt_succ hM1⟩)
        (w ⟨1, Nat.succ_lt_succ hM1⟩) +
      ∑ k : Fin M, padicInner K (v k.castSucc.succ) (w k.succ.succ) := by
    rw [padicInner_piOfSpace_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
    congr 1
  have hrhs : padicInner K v (V w) =
      padicInner K (v 0) (V w 0) +
      (∑ k : Fin M, padicInner K (v k.castSucc.succ) (w k.succ.succ)) +
      padicInner K (v (Fin.last (M + 1))) (V w (Fin.last (M + 1))) := by
    rw [padicInner_piOfSpace_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_pos : 1 ≤ (k.castSucc.succ : ℕ) := by simp [Fin.val_succ]
    have hk_lt : (k.castSucc.succ : ℕ) < M + 1 := by simp [Fin.val_succ, Fin.val_castSucc]
    rw [egervaryAdjointOfPair_apply_of_pos_of_lt _ _ _ _ w hk_pos hk_lt]
    exact congrArg (padicInner K (v k.castSucc.succ))
      (congrArg w (Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc])))
  rw [hlhs, hrhs]
  have hU0 : U v 0 = T (v 0) + M_Tstar (v (Fin.last (M + 1))) :=
    egervaryDilationOfPair_apply_zero hM1 _ _ _ _ v
  have hU1 : U v ⟨1, Nat.succ_lt_succ hM1⟩ =
      M_T (v 0) - h.isPadicAdjointable.adjoint (v (Fin.last (M + 1))) :=
    egervaryDilationOfPair_apply_one hM1 _ _ _ _ v
  have hV0 : V w 0 = h.isPadicAdjointable.adjoint (w 0) + M_T (w ⟨1, Nat.succ_lt_succ hM1⟩) :=
    egervaryAdjointOfPair_apply_zero hM1 _ _ _ _ w
  have hVN : V w (Fin.last (M + 1)) =
      M_Tstar (w 0) - T (w ⟨1, Nat.succ_lt_succ hM1⟩) :=
    egervaryAdjointOfPair_apply_last hM1 _ _ _ _ w
  rw [hU0, hU1, hV0, hVN]
  simp only [PadicInnerProductSpace.padicInner_add_left,
    PadicInnerProductSpace.padicInner_sub_left,
    PadicInnerProductSpace.padicInner_add_right,
    PadicInnerProductSpace.padicInner_sub_right,
    h.isPadicAdjointable.padicInner_map_left,
    h.isPadicAdjointable.padicInner_adjoint_left,
    hM_self (v 0) _, hMs_self (v (Fin.last (M + 1))) _]
  ring

/-- Right-inverse identity `U * V = 1` for the Egerváry `N`-dilation and its adjoint when
`1 ≤ N`. -/
theorem IsMagicDefectPair.egervaryDilation_mul_adjoint {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) :
    egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar *
      egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar = 1 := by
  let U := egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar
  let V := egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar
  let one : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
  refine ContinuousLinearMap.ext fun w ↦ funext fun i ↦ ?_
  rw [mul_apply_eq_comp, one_apply_eq_self]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    change U (V w) 0 = w 0
    rw [egervaryDilationOfPair_apply_zero hN, egervaryAdjointOfPair_apply_zero hN,
      egervaryAdjointOfPair_apply_last hN, map_add, map_sub]
    have h1 : T (h.isPadicAdjointable.adjoint (w 0)) + M_Tstar (M_Tstar (w 0)) = w 0 := by
      have hsq := DFunLike.congr_fun h.defectStar_sq (w 0)
      simp only [sq, mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self] at hsq
      rw [hsq, add_sub_cancel]
    have h2 : T (M_T (w one)) - M_Tstar (T (w one)) = 0 := by
      have hm := DFunLike.congr_fun h.mul_defect (w one)
      simp only [mul_apply_eq_comp] at hm
      rw [hm, sub_self]
    calc
      T (h.isPadicAdjointable.adjoint (w 0)) + T (M_T (w one)) +
          (M_Tstar (M_Tstar (w 0)) - M_Tstar (T (w one)))
        = (T (h.isPadicAdjointable.adjoint (w 0)) + M_Tstar (M_Tstar (w 0))) +
            (T (M_T (w one)) - M_Tstar (T (w one))) := by abel
      _ = w 0 := by rw [h1, h2, add_zero]
  · by_cases hi1 : (i : ℕ) = 1
    · have hi_eq : i = one := Fin.ext hi1
      subst hi_eq
      change U (V w) one = w one
      rw [egervaryDilationOfPair_apply_one hN, egervaryAdjointOfPair_apply_zero hN,
        egervaryAdjointOfPair_apply_last hN, map_add, map_sub]
      have h1 : M_T (h.isPadicAdjointable.adjoint (w 0)) -
          h.isPadicAdjointable.adjoint (M_Tstar (w 0)) = 0 := by
        have hm := DFunLike.congr_fun h.defect_mul_adjoint (w 0)
        simp only [mul_apply_eq_comp] at hm
        rw [hm, sub_self]
      have h2 : M_T (M_T (w one)) + h.isPadicAdjointable.adjoint (T (w one)) = w one := by
        have hsq := DFunLike.congr_fun h.defect_sq (w one)
        simp only [sq, mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self] at hsq
        rw [hsq, sub_add_cancel]
      calc
        M_T (h.isPadicAdjointable.adjoint (w 0)) + M_T (M_T (w one)) -
            (h.isPadicAdjointable.adjoint (M_Tstar (w 0)) -
              h.isPadicAdjointable.adjoint (T (w one)))
          = (M_T (h.isPadicAdjointable.adjoint (w 0)) -
              h.isPadicAdjointable.adjoint (M_Tstar (w 0))) +
              (M_T (M_T (w one)) + h.isPadicAdjointable.adjoint (T (w one))) := by abel
        _ = w one := by rw [h1, h2, zero_add]
    · have hi2 : 2 ≤ (i : ℕ) := by omega
      change U (V w) i = w i
      rw [egervaryDilationOfPair_apply_of_two_le _ _ _ _ (V w) hi2]
      have hj0 : 1 ≤ ((⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :
          Fin (N + 1)) : ℕ) := by simp; omega
      have hjN : ((⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :
          Fin (N + 1)) : ℕ) < N := by simp; omega
      rw [egervaryAdjointOfPair_apply_of_pos_of_lt _ _ _ _ w hj0 hjN]
      congr 1
      ext
      simp
      omega

/-- Left-inverse identity `V * U = 1` for the Egerváry adjoint and Egerváry `N`-dilation when
`1 ≤ N`. -/
theorem IsMagicDefectPair.egervaryAdjoint_mul_dilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) :
    egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar *
      egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar = 1 := by
  let U := egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar
  let V := egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar
  refine ContinuousLinearMap.ext fun v ↦ funext fun j ↦ ?_
  rw [mul_apply_eq_comp, one_apply_eq_self]
  by_cases hj0 : (j : ℕ) = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    change V (U v) 0 = v 0
    rw [egervaryAdjointOfPair_apply_zero hN, egervaryDilationOfPair_apply_zero hN,
      egervaryDilationOfPair_apply_one hN, map_add, map_sub]
    have h1 : h.isPadicAdjointable.adjoint (T (v 0)) + M_T (M_T (v 0)) = v 0 := by
      have hsq := DFunLike.congr_fun h.defect_sq (v 0)
      simp only [sq, mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self] at hsq
      rw [hsq, add_sub_cancel]
    have h2 : h.isPadicAdjointable.adjoint (M_Tstar (v (Fin.last N))) -
        M_T (h.isPadicAdjointable.adjoint (v (Fin.last N))) = 0 := by
      have hm := DFunLike.congr_fun h.defect_mul_adjoint (v (Fin.last N))
      simp only [mul_apply_eq_comp] at hm
      rw [← hm, sub_self]
    calc
      h.isPadicAdjointable.adjoint (T (v 0)) +
          h.isPadicAdjointable.adjoint (M_Tstar (v (Fin.last N))) +
          (M_T (M_T (v 0)) - M_T (h.isPadicAdjointable.adjoint (v (Fin.last N))))
        = (h.isPadicAdjointable.adjoint (T (v 0)) + M_T (M_T (v 0))) +
            (h.isPadicAdjointable.adjoint (M_Tstar (v (Fin.last N))) -
              M_T (h.isPadicAdjointable.adjoint (v (Fin.last N)))) := by abel
      _ = v 0 := by rw [h1, h2, add_zero]
  · by_cases hjN : (j : ℕ) < N
    · have hj1 : 1 ≤ (j : ℕ) := by omega
      change V (U v) j = v j
      rw [egervaryAdjointOfPair_apply_of_pos_of_lt _ _ _ _ (U v) hj1 hjN]
      have hi2 : 2 ≤ ((⟨(j : ℕ) + 1, Nat.succ_lt_succ hjN⟩ : Fin (N + 1)) : ℕ) := by
        simp
        omega
      rw [egervaryDilationOfPair_apply_of_two_le _ _ _ _ v hi2]
      exact congrArg v (Fin.ext (Nat.add_sub_cancel (j : ℕ) 1))
    · have hj_eq : j = Fin.last N := by
        ext
        simp only [Fin.val_last]
        omega
      subst hj_eq
      change V (U v) (Fin.last N) = v (Fin.last N)
      rw [egervaryAdjointOfPair_apply_last hN, egervaryDilationOfPair_apply_zero hN,
        egervaryDilationOfPair_apply_one hN, map_add, map_sub]
      have h1 : M_Tstar (T (v 0)) - T (M_T (v 0)) = 0 := by
        have hm := DFunLike.congr_fun h.mul_defect (v 0)
        simp only [mul_apply_eq_comp] at hm
        rw [hm, sub_self]
      have h2 : M_Tstar (M_Tstar (v (Fin.last N))) +
          T (h.isPadicAdjointable.adjoint (v (Fin.last N))) = v (Fin.last N) := by
        have hsq := DFunLike.congr_fun h.defectStar_sq (v (Fin.last N))
        simp only [sq, mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self] at hsq
        rw [hsq, sub_add_cancel]
      calc
        M_Tstar (T (v 0)) + M_Tstar (M_Tstar (v (Fin.last N))) -
            (T (M_T (v 0)) - T (h.isPadicAdjointable.adjoint (v (Fin.last N))))
          = (M_Tstar (T (v 0)) - T (M_T (v 0))) +
              (M_Tstar (M_Tstar (v (Fin.last N))) +
                T (h.isPadicAdjointable.adjoint (v (Fin.last N)))) := by abel
        _ = v (Fin.last N) := by rw [h1, h2, zero_add]

/-- **p-adic Egerváry `N`-dilation** (defect-pair form): for `1 ≤ N` and any magic defect pair
`(M_T, M_Tstar)` of `T : X →L[K] X`, `egervaryDilationOfPair N` is p-adic unitary on
`Fin (N + 1) → X`. -/
theorem IsMagicDefectPair.isPadicUnitary_egervaryDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) :
    IsPadicUnitary (egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar) :=
  IsPadicUnitary.of_isPadicAdjointPair
    (h.isPadicAdjointPair_egervaryDilation hN)
    (h.egervaryDilation_mul_adjoint hN)
    (h.egervaryAdjoint_mul_dilation hN)

/-- Explicit formula for the p-adic adjoint of the Egerváry `N`-dilation of a magic defect pair. -/
theorem IsMagicDefectPair.adjoint_egervaryDilation_eq {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) :
    (h.isPadicUnitary_egervaryDilation hN).isPadicAdjointable.adjoint =
      egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar :=
  (h.isPadicAdjointPair_egervaryDilation hN).adjoint_eq _

/-- Finite power compression identity `P_X ∘ U^k ∘ ι_X = T^k` for all `k ≤ N` on an Egerváry
`N`-dilation of a magic defect pair (`1 ≤ N`). -/
theorem IsMagicDefectPair.proj_zero_egervaryDilation_pow_single_zero {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0).comp
      (((egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ k).comp
        (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0)) = T ^ k := by
  ext x
  simpa using
    egervaryDilationOfPair_pow_single_zero_apply hN T h.isPadicAdjointable.adjoint M_T M_Tstar
      hk x 0

/-- Adjoint power compression identity `P_X ∘ (U*)^k ∘ ι_X = (T*)^k` for all `k ≤ N` on an Egerváry
`N`-dilation of a magic defect pair (`1 ≤ N`). -/
theorem IsMagicDefectPair.proj_zero_egervaryAdjoint_pow_single_zero {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0).comp
      (((egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ k).comp
        (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0)) =
      h.isPadicAdjointable.adjoint ^ k := by
  let P_X := ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0
  let ι_X := ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0
  let U := egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar
  let V := egervaryAdjointOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar
  have hpair : IsPadicAdjointPair (P_X.comp ((U ^ k).comp ι_X))
      (P_X.comp ((V ^ k).comp ι_X)) := by
    have h1 := (isPadicAdjointPair_single_proj (K := K) (X := X) (0 : Fin (N + 1))).symm
    have h2 := ((h.isPadicAdjointPair_egervaryDilation hN).pow k).comp
      (isPadicAdjointPair_single_proj (K := K) (X := X) (0 : Fin (N + 1)))
    simpa only [ContinuousLinearMap.comp_assoc] using h1.comp h2
  rw [h.proj_zero_egervaryDilation_pow_single_zero hN hk] at hpair
  exact hpair.unique (h.isPadicAdjointable.isPadicAdjointPair.pow k)

/-- Sharpness of the degree bound `N` in the Egerváry `N`-dilation (`1 ≤ N`): at exponent `N + 1`,
`P_X ∘ U^(N + 1) ∘ ι_X = T^(N + 1) + M_{T*} * M_T`. -/
theorem IsMagicDefectPair.proj_zero_egervaryDilation_pow_succ_single_zero
    {T M_T M_Tstar : X →L[K] X} (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N) :
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0).comp
      (((egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ (N + 1)).comp
        (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0)) =
      T ^ (N + 1) + M_Tstar * M_T := by
  ext x
  simp only [comp_apply, proj_apply, pow_succ', mul_apply_eq_comp, _root_.add_apply]
  rw [egervaryDilationOfPair_apply_zero hN]
  have h0 := egervaryDilationOfPair_pow_single_zero_apply hN T h.isPadicAdjointable.adjoint
    M_T M_Tstar (le_refl N) x 0
  have hlast := egervaryDilationOfPair_pow_single_zero_apply hN T h.isPadicAdjointable.adjoint
    M_T M_Tstar (le_refl N) x (Fin.last N)
  have hne : N ≠ 0 := by omega
  simp only [Fin.val_zero, ↓reduceIte] at h0
  simp only [Fin.val_last, hne, ↓reduceIte, le_refl, Nat.sub_self, pow_zero,
    one_apply_eq_self] at hlast
  rw [h0, hlast]

private theorem isMagicContraction_defectPair_adjoint_eq {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    hT.isMagicDefectPair.isPadicAdjointable.adjoint = hT.adjoint :=
  hT.isMagicDefectPair.isPadicAdjointable.isPadicAdjointPair.unique hT.isPadicAdjointPair

/-- Chosen `(N + 1) × (N + 1)` Egerváry dilation operator on `Fin (N + 1) → X` for a p-adic magic
contraction `T : X →L[K] X`. -/
noncomputable def IsMagicContraction.egervaryDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) (N : ℕ) : (Fin (N + 1) → X) →L[K] (Fin (N + 1) → X) :=
  egervaryDilationOfPair N T hT.adjoint hT.defect hT.defectStar

/-- Definitional unfolding equality for `IsMagicContraction.egervaryDilation`. -/
theorem IsMagicContraction.egervaryDilation_def {T : X →L[K] X} (hT : IsMagicContraction T)
    (N : ℕ) :
    hT.egervaryDilation N = egervaryDilationOfPair N T hT.adjoint hT.defect hT.defectStar := by
  unfold IsMagicContraction.egervaryDilation
  rfl

/-- Zero-coordinate evaluation of `IsMagicContraction.egervaryDilation` when `1 ≤ N`. -/
@[simp, grind =]
theorem IsMagicContraction.egervaryDilation_apply_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) {N : ℕ} (hN : 1 ≤ N) (v : Fin (N + 1) → X) :
    hT.egervaryDilation N v 0 = T (v 0) + hT.defectStar (v (Fin.last N)) :=
  egervaryDilationOfPair_apply_zero hN T hT.adjoint hT.defect hT.defectStar v

/-- **p-adic Egerváry `N`-dilation**: for any p-adic magic contraction `T : X →L[K] X` and `1 ≤ N`,
`hT.egervaryDilation N` is p-adic unitary on `Fin (N + 1) → X`. -/
theorem IsMagicContraction.isPadicUnitary_egervaryDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) {N : ℕ} (hN : 1 ≤ N) :
    IsPadicUnitary (hT.egervaryDilation N) := by
  rw [hT.egervaryDilation_def, ← isMagicContraction_defectPair_adjoint_eq hT]
  exact hT.isMagicDefectPair.isPadicUnitary_egervaryDilation hN

/-- Finite power compression identity `P_X ∘ U^k ∘ ι_X = T^k` (`k ≤ N`, `1 ≤ N`) for a magic
contraction `T`. -/
theorem IsMagicContraction.proj_zero_egervaryDilation_pow_single_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0).comp
      (((hT.egervaryDilation N) ^ k).comp
        (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0)) = T ^ k := by
  rw [hT.egervaryDilation_def, ← isMagicContraction_defectPair_adjoint_eq hT]
  exact hT.isMagicDefectPair.proj_zero_egervaryDilation_pow_single_zero hN hk

/-- Adjoint power compression identity `P_X ∘ (U*)^k ∘ ι_X = (T*)^k` (`k ≤ N`, `1 ≤ N`) for a magic
contraction `T`. -/
theorem IsMagicContraction.proj_zero_adjoint_egervaryDilation_pow_single_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0).comp
      ((((hT.isPadicUnitary_egervaryDilation hN).isPadicAdjointable.adjoint) ^ k).comp
        (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0)) =
      hT.adjoint ^ k := by
  have hadj : IsPadicAdjointPair (hT.egervaryDilation N)
      (egervaryAdjointOfPair N T hT.adjoint hT.defect hT.defectStar) := by
    rw [hT.egervaryDilation_def, ← isMagicContraction_defectPair_adjoint_eq hT]
    exact hT.isMagicDefectPair.isPadicAdjointPair_egervaryDilation hN
  rw [hadj.adjoint_eq (hT.isPadicUnitary_egervaryDilation hN).isPadicAdjointable,
    ← isMagicContraction_defectPair_adjoint_eq hT]
  exact hT.isMagicDefectPair.proj_zero_egervaryAdjoint_pow_single_zero hN hk

/-- Polynomial compression identity `P_X ∘ f(U) ∘ ι_X = f(T)` for any polynomial `f : Polynomial K`
of degree `f.natDegree ≤ N` (`1 ≤ N`) and any Egerváry `N`-dilation `U` of a magic defect pair for
`T`. -/
theorem IsMagicDefectPair.proj_zero_aeval_egervaryDilation_single_zero {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N)
    {f : Polynomial K} (hf : f.natDegree ≤ N) :
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0).comp
      ((Polynomial.aeval
          (egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar) f).comp
        (ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0)) =
      Polynomial.aeval T f := by
  have hlt : f.natDegree < N + 1 := Nat.lt_succ_of_le hf
  rw [Polynomial.aeval_eq_sum_range' hlt, Polynomial.aeval_eq_sum_range' hlt]
  ext x
  simp only [comp_apply, sum_apply, smul_apply, proj_apply, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow := DFunLike.congr_fun (h.proj_zero_egervaryDilation_pow_single_zero hN hk_le) x
  simp only [comp_apply, proj_apply] at hpow
  rw [hpow]

end EgervaryDilationPadic

/-! ### p-adic von Neumann Inequality -/

section VonNeumannInequality

variable {K X : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- **p-adic von Neumann inequality** (defect-pair form): for `1 ≤ N`, any magic defect pair
`(M_T, M_Tstar)` of `T : X →L[K] X`, and any polynomial `f : Polynomial K` with `f.natDegree ≤ N`,
`‖f(T)‖ ≤ ‖f(U)‖` where `U` is the corresponding Egerváry `N`-dilation on `Fin (N + 1) → X`. -/
theorem IsMagicDefectPair.norm_aeval_le_egervaryDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {N : ℕ} (hN : 1 ≤ N)
    {f : Polynomial K} (hf : f.natDegree ≤ N) :
    ‖Polynomial.aeval T f‖ ≤
      ‖Polynomial.aeval
        (egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar) f‖ := by
  let U := egervaryDilationOfPair N T h.isPadicAdjointable.adjoint M_T M_Tstar
  let ι_X := ContinuousLinearMap.single (R := K) (φ := fun _ : Fin (N + 1) ↦ X) 0
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hcomp := DFunLike.congr_fun (h.proj_zero_aeval_egervaryDilation_single_zero hN hf) x
  simp only [comp_apply, proj_apply] at hcomp
  rw [← hcomp]
  calc
    ‖(Polynomial.aeval U f) (ι_X x) 0‖
      ≤ ‖(Polynomial.aeval U f) (ι_X x)‖ := norm_le_pi_norm _ 0
    _ ≤ ‖Polynomial.aeval U f‖ * ‖ι_X x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Polynomial.aeval U f‖ * ‖x‖ := by rw [single_apply, Pi.norm_single]

/-- **p-adic von Neumann inequality**: for any p-adic magic contraction `T : X →L[K] X`, `1 ≤ N`,
and any polynomial `f : Polynomial K` with `f.natDegree ≤ N`,
`‖Polynomial.aeval T f‖ ≤ ‖Polynomial.aeval (hT.egervaryDilation N) f‖`. -/
theorem IsMagicContraction.norm_aeval_le_egervaryDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) {N : ℕ} (hN : 1 ≤ N)
    {f : Polynomial K} (hf : f.natDegree ≤ N) :
    ‖Polynomial.aeval T f‖ ≤ ‖Polynomial.aeval (hT.egervaryDilation N) f‖ := by
  rw [hT.egervaryDilation_def, ← isMagicContraction_defectPair_adjoint_eq hT]
  exact hT.isMagicDefectPair.norm_aeval_le_egervaryDilation hN hf

end VonNeumannInequality

end Papers.arxiv_2209_12012
