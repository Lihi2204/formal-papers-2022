module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04126.SubintervalsAndPF

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Vertical Scaling Matrices and Spectral Radius Limits

Establishes primitivity of the level-$k$ vertical scaling matrices $M_k$ and $M'_k$,
antitonicity and convergence $\rho(M_k) \downarrow \rho^*$, monotonicity and convergence
$\rho(M'_k) \uparrow \rho_*$, and coincidence $\rho_* = \rho^* = \rho_S$ under Lipschitz and
positivity
conditions.

## Main declarations

- `Papers.arxiv_2208_04126.upperScalingMatrix_nonneg`,
  `Papers.arxiv_2208_04126.lowerScalingMatrix_nonneg`,
  `Papers.arxiv_2208_04126.lowerScalingMatrix_le_upperScalingMatrix`,
  `Papers.arxiv_2208_04126.upperScalingMatrix_pow_pos`,
  `Papers.arxiv_2208_04126.upperScalingMatrix_isPrimitive`,
  `Papers.arxiv_2208_04126.lowerScalingMatrix_pow_pos`,
  `Papers.arxiv_2208_04126.lowerScalingMatrix_isPrimitive`,
  `Papers.arxiv_2208_04126.upperSpectralLimit`,
  `Papers.arxiv_2208_04126.lowerSpectralLimit`,
  `Papers.arxiv_2208_04126.verticalSpectralRadius`,
  `Papers.arxiv_2208_04126.perronRoot_upperScalingMatrix_antitone`,
  `Papers.arxiv_2208_04126.tendsto_perronRoot_upperScalingMatrix`,
  `Papers.arxiv_2208_04126.perronRoot_lowerScalingMatrix_monotone`,
  `Papers.arxiv_2208_04126.tendsto_perronRoot_lowerScalingMatrix`,
  `Papers.arxiv_2208_04126.lowerSpectralLimit_eq_upperSpectralLimit`,
  `Papers.arxiv_2208_04126.verticalSpectralRadius_pos`,
  `Papers.arxiv_2208_04126.perronRoot_lowerScalingMatrix_le_verticalSpectralRadius`,
  `Papers.arxiv_2208_04126.verticalSpectralRadius_le_perronRoot_upperScalingMatrix`.

## Source correspondence

- `FIF-JR.tex` (Section 3.1, lines 418–645):
  Lemma , Theorem , Theorem ,
  and Proposition .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Filter Set
open scoped Matrix Topology

section PrimitivityAndSpectralLimits

variable {N : ℕ} {S : ℝ → ℝ}

/-- Nonnegativity of $M_k = \mathrm{upperScalingMatrix}\,S\,N\,k$. -/
theorem upperScalingMatrix_nonneg (S : ℝ → ℝ) (N k : ℕ) (r c : Fin (N ^ k)) :
    0 ≤ upperScalingMatrix S N k r c := by
  rw [upperScalingMatrix_def, Matrix.of_apply]
  split_ifs
  · exact upperScaleBound_nonneg S N k _ c
  · exact le_rfl

/-- Nonnegativity of $M'_k = \mathrm{lowerScalingMatrix}\,S\,N\,k$. -/
theorem lowerScalingMatrix_nonneg (S : ℝ → ℝ) (N k : ℕ) (r c : Fin (N ^ k)) :
    0 ≤ lowerScalingMatrix S N k r c := by
  rw [lowerScalingMatrix_def, Matrix.of_apply]
  split_ifs
  · exact lowerScaleBound_nonneg S N k _ c
  · exact le_rfl

/-- Entrywise inequality $M'_k \le M_k$ when $S$ is continuous on $[0, 1]$. -/
theorem lowerScalingMatrix_le_upperScalingMatrix {S : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) (k : ℕ) (r j : Fin (N ^ k)) :
    lowerScalingMatrix S N k r j ≤ upperScalingMatrix S N k r j := by
  rw [lowerScalingMatrix_def, upperScalingMatrix_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs with h
  · exact lowerScaleBound_le_upperScaleBound hN hS k _ j
  · exact le_rfl

private lemma deBruijn_pow_pos {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ} (hA_nn : ∀ r c, 0 ≤ A r c)
    (hA_adj : ∀ a b : Fin (N ^ k), b.val / N = a.val % (N ^ (k - 1)) → 0 < A a b)
    (r c : Fin (N ^ k)) : 0 < (A ^ k) r c := by
  have hN_pos : 0 < N := hN
  have hNk_pos : 0 < N ^ k := pow_pos hN_pos k
  have hNk_eq : N ^ k = N ^ (k - 1) * N := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1, pow_succ]
  let t : ℕ → Fin (N ^ k) := fun p ↦
    ⟨(r.val * N ^ p + c.val / N ^ (k - p)) % N ^ k, Nat.mod_lt _ hNk_pos⟩
  have ht0 : t 0 = r := by
    ext
    dsimp [t]
    rw [mul_one, Nat.div_eq_of_lt c.isLt, add_zero]
    exact Nat.mod_eq_of_lt r.isLt
  have htk : t k = c := by
    ext
    dsimp [t]
    rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.mul_add_mod']
    exact Nat.mod_eq_of_lt c.isLt
  have hstep : ∀ p : ℕ, p < k → (t (p + 1)).val / N = (t p).val % (N ^ (k - 1)) := by
    intro p hp
    set q : ℕ := r.val * N ^ p + c.val / N ^ (k - p)
    set d : ℕ := (c.val / N ^ (k - p - 1)) % N
    have hd_lt : d < N := Nat.mod_lt _ hN_pos
    have hpow_sub : N ^ (k - p) = N ^ (k - p - 1) * N := by
      have hk_sub : k - p = (k - p - 1) + 1 := by omega
      conv_lhs => rw [hk_sub, pow_succ]
    have hdiv_step : c.val / N ^ (k - p) = (c.val / N ^ (k - p - 1)) / N := by
      rw [hpow_sub, Nat.div_div_eq_div_mul]
    have hmul_add : c.val / N ^ (k - (p + 1)) = (c.val / N ^ (k - p)) * N + d := by
      have hsub1 : k - (p + 1) = k - p - 1 := by omega
      rw [hsub1, hdiv_step, mul_comm _ N]
      exact (Nat.div_add_mod (c.val / N ^ (k - p - 1)) N).symm
    have hq_succ : r.val * N ^ (p + 1) + c.val / N ^ (k - (p + 1)) = q * N + d := by
      dsimp [q]
      rw [hmul_add, pow_succ]
      ring
    have hmod_lt : (q % N ^ (k - 1)) * N + d < N ^ k := by
      have hqm : q % N ^ (k - 1) < N ^ (k - 1) := Nat.mod_lt _ (pow_pos hN_pos _)
      calc (q % N ^ (k - 1)) * N + d < (q % N ^ (k - 1)) * N + N := Nat.add_lt_add_left hd_lt _
        _ = (q % N ^ (k - 1) + 1) * N := by ring
        _ ≤ N ^ (k - 1) * N := Nat.mul_le_mul_right N hqm
        _ = N ^ k := hNk_eq.symm
    have hq_decomp : q * N + d = (q / N ^ (k - 1)) * N ^ k + ((q % N ^ (k - 1)) * N + d) := by
      have hqm := Nat.div_add_mod q (N ^ (k - 1))
      calc q * N + d = (N ^ (k - 1) * (q / N ^ (k - 1)) + q % N ^ (k - 1)) * N + d := by
            rw [hqm]
        _ = (q / N ^ (k - 1)) * (N ^ (k - 1) * N) + ((q % N ^ (k - 1)) * N + d) := by ring
        _ = (q / N ^ (k - 1)) * N ^ k + ((q % N ^ (k - 1)) * N + d) := by rw [← hNk_eq]
    have ht_succ_val : (t (p + 1)).val = (q % N ^ (k - 1)) * N + d := by
      dsimp [t]
      rw [hq_succ, hq_decomp, Nat.mul_add_mod']
      exact Nat.mod_eq_of_lt hmod_lt
    have ht_val : (t p).val % (N ^ (k - 1)) = q % N ^ (k - 1) := by
      dsimp [t]
      exact Nat.mod_mod_of_dvd q (hNk_eq ▸ dvd_mul_right _ _)
    rw [ht_succ_val, ht_val, mul_comm (q % N ^ (k - 1)) N, Nat.mul_add_div hN_pos,
      Nat.div_eq_of_lt hd_lt, add_zero]
  have hpow : ∀ m ≤ k, 0 < (A ^ m) (t 0) (t m) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hA_nn m _ x)
        (hA_nn x _)) ⟨t m, Finset.mem_univ (t m), mul_pos (ih (by omega))
          (hA_adj (t m) (t (m + 1)) (hstep m (by omega)))⟩
  rw [← ht0, ← htk]
  exact hpow k le_rfl

private lemma upperScalingMatrix_adj {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hS : ContinuousOn S (Icc 0 1)) (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1)
    (a b : Fin (N ^ k)) (hab : b.val / N = a.val % (N ^ (k - 1))) :
    0 < upperScalingMatrix S N k a b := by
  have hdiv_lt : a.val / (N ^ (k - 1)) < N := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1))]
    have hNk_eq : N * N ^ (k - 1) = N ^ k := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_rhs => rw [this, pow_succ']
    rw [hNk_eq]
    exact a.isLt
  rw [upperScalingMatrix_def, Matrix.of_apply, dite_eq_left ⟨hN, hab, hdiv_lt⟩]
  exact upperScaleBound_pos hN hS hS_nz k _ b

private lemma lowerScalingMatrix_adj {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hS : ContinuousOn S (Icc 0 1)) (hS_pos : IsPositiveOnIcc S 0 1)
    (a b : Fin (N ^ k)) (hab : b.val / N = a.val % (N ^ (k - 1))) :
    0 < lowerScalingMatrix S N k a b := by
  have hdiv_lt : a.val / (N ^ (k - 1)) < N := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1))]
    have hNk_eq : N * N ^ (k - 1) = N ^ k := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_rhs => rw [this, pow_succ']
    rw [hNk_eq]
    exact a.isLt
  rw [lowerScalingMatrix_def, Matrix.of_apply, dite_eq_left ⟨hN, hab, hdiv_lt⟩]
  exact lowerScaleBound_pos hN hS hS_pos k _ b

/-- Lemma  (positive power for $M_k$): $((M_k)^k)_{r, c} > 0$. -/
theorem upperScalingMatrix_pow_pos {S : ℝ → ℝ} {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hS : ContinuousOn S (Icc 0 1)) (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1)
    (r c : Fin (N ^ k)) : 0 < ((upperScalingMatrix S N k) ^ k) r c :=
  deBruijn_pow_pos (by omega) hk (upperScalingMatrix_nonneg S N k)
    (upperScalingMatrix_adj (by omega) hk hS hS_nz) r c

/-- Lemma  (primitivity of $M_k$). -/
theorem upperScalingMatrix_isPrimitive {S : ℝ → ℝ} {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hS : ContinuousOn S (Icc 0 1)) (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1) :
    (upperScalingMatrix S N k).IsPrimitive :=
  ⟨upperScalingMatrix_nonneg S N k, k, hk, upperScalingMatrix_pow_pos hN hk hS hS_nz⟩

/-- Lemma  (positive power for $M'_k$): $((M'_k)^k)_{r, c} > 0$. -/
theorem lowerScalingMatrix_pow_pos {S : ℝ → ℝ} {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hS : ContinuousOn S (Icc 0 1)) (hS_pos : IsPositiveOnIcc S 0 1)
    (r c : Fin (N ^ k)) : 0 < ((lowerScalingMatrix S N k) ^ k) r c :=
  deBruijn_pow_pos (by omega) hk (lowerScalingMatrix_nonneg S N k)
    (lowerScalingMatrix_adj (by omega) hk hS hS_pos) r c

/-- Lemma  (primitivity of $M'_k$). -/
theorem lowerScalingMatrix_isPrimitive {S : ℝ → ℝ} {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hS : ContinuousOn S (Icc 0 1)) (hS_pos : IsPositiveOnIcc S 0 1) :
    (lowerScalingMatrix S N k).IsPrimitive :=
  ⟨lowerScalingMatrix_nonneg S N k, k, hk, lowerScalingMatrix_pow_pos hN hk hS hS_pos⟩

/-- Upper spectral radius limit $\rho^* = \inf_{k \ge 1} \rho(M_k)$. -/
@[expose]
noncomputable def upperSpectralLimit (S : ℝ → ℝ) (N : ℕ) : ℝ :=
  iInf (fun k : ℕ ↦ Matrix.perronRoot (upperScalingMatrix S N (k + 1)))

lemma upperSpectralLimit_def (S : ℝ → ℝ) (N : ℕ) :
    upperSpectralLimit S N =
      iInf (fun k : ℕ ↦ Matrix.perronRoot (upperScalingMatrix S N (k + 1))) :=
  rfl

/-- Lower spectral radius limit $\rho_* = \sup_{k \ge 1} \rho(M'_k)$. -/
@[expose]
noncomputable def lowerSpectralLimit (S : ℝ → ℝ) (N : ℕ) : ℝ :=
  iSup (fun k : ℕ ↦ Matrix.perronRoot (lowerScalingMatrix S N (k + 1)))

lemma lowerSpectralLimit_def (S : ℝ → ℝ) (N : ℕ) :
    lowerSpectralLimit S N =
      iSup (fun k : ℕ ↦ Matrix.perronRoot (lowerScalingMatrix S N (k + 1))) :=
  rfl

/-- Vertical spectral radius $\rho_S = \rho^*$. -/
@[expose]
noncomputable def verticalSpectralRadius (S : ℝ → ℝ) (N : ℕ) : ℝ :=
  upperSpectralLimit S N

lemma verticalSpectralRadius_def (S : ℝ → ℝ) (N : ℕ) :
    verticalSpectralRadius S N = upperSpectralLimit S N :=
  rfl

private noncomputable def blockScalingMatrix (N k : ℕ) (a : Fin N → Fin (N ^ k) → ℝ) :
    Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ :=
  Matrix.of fun r j : Fin (N ^ k) ↦
    if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
      a ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j
    else
      0

private noncomputable def liftedScalingMatrix (N k : ℕ) (a : Fin N → Fin (N ^ k) → ℝ) :
    Matrix (Fin (N ^ (k + 1))) (Fin (N ^ (k + 1))) ℝ :=
  Matrix.of fun r j : Fin (N ^ (k + 1)) ↦
    if h : 0 < N ∧ j.val / N = r.val % (N ^ k) ∧ r.val / (N ^ k) < N then
      a ⟨r.val / (N ^ k), h.2.2⟩ ⟨r.val % (N ^ k), Nat.mod_lt r.val (pow_pos h.1 k)⟩
    else
      0

private lemma sum_ite_div_eq {N d K : ℕ} (hN : 0 < N) (hK : K = d * N) (ℓ : Fin d)
    (f : Fin K → ℝ) :
    ∑ t : Fin K, (if t.val / N = ℓ.val then f t else 0) =
      ∑ m : Fin N, f ⟨ℓ.val * N + m.val, by
        subst hK
        calc ℓ.val * N + m.val < ℓ.val * N + N := Nat.add_lt_add_left m.isLt _
          _ = (ℓ.val + 1) * N := by ring
          _ ≤ d * N := Nat.mul_le_mul_right N ℓ.isLt⟩ := by
  subst hK
  rw [← Finset.sum_filter]
  let idx : Fin N → Fin (d * N) := fun m ↦
    ⟨ℓ.val * N + m.val, by
      calc ℓ.val * N + m.val < ℓ.val * N + N := Nat.add_lt_add_left m.isLt _
        _ = (ℓ.val + 1) * N := by ring
        _ ≤ d * N := Nat.mul_le_mul_right N ℓ.isLt⟩
  have hinj : Function.Injective idx := fun m₁ m₂ h ↦ Fin.ext <| by
    have hv := congrArg Fin.val h
    dsimp [idx] at hv
    exact Nat.add_left_cancel hv
  have hfilt : Finset.univ.filter (fun t : Fin (d * N) ↦ t.val / N = ℓ.val) =
      Finset.univ.image idx := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      refine ⟨⟨t.val % N, Nat.mod_lt _ hN⟩, Fin.ext ?_⟩
      dsimp [idx]
      have hdiv := Nat.div_add_mod t.val N
      rw [ht] at hdiv
      nlinarith
    · rintro ⟨m, rfl⟩
      dsimp [idx]
      rw [mul_comm ℓ.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt m.isLt, add_zero]
  rw [hfilt, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h)]

private lemma perronRoot_liftedScalingMatrix_eq {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {a : Fin N → Fin (N ^ k) → ℝ} (ha : ∀ i j, 0 < a i j) :
    Matrix.perronRoot (liftedScalingMatrix N k a) =
      Matrix.perronRoot (blockScalingMatrix N k a) := by
  have hN_pos : 0 < N := hN
  have hNk_pos : 0 < N ^ k := pow_pos hN_pos k
  have hNk1_pos : 0 < N ^ (k + 1) := pow_pos hN_pos (k + 1)
  have _ : Nonempty (Fin (N ^ (k + 1))) := ⟨⟨0, hNk1_pos⟩⟩
  have _ : Nonempty (Fin (N ^ k)) := ⟨⟨0, hNk_pos⟩⟩
  have hL_nn : ∀ r j, 0 ≤ liftedScalingMatrix N k a r j := fun r j ↦ by
    rw [liftedScalingMatrix, Matrix.of_apply]
    split_ifs with h
    · exact (ha _ _).le
    · exact le_rfl
  have hL_adj : ∀ r j : Fin (N ^ (k + 1)),
      j.val / N = r.val % (N ^ ((k + 1) - 1)) → 0 < liftedScalingMatrix N k a r j := by
    intro r j hj
    have hdiv_lt : r.val / (N ^ k) < N := by
      rw [Nat.div_lt_iff_lt_mul hNk_pos]
      have hNk1_eq : N * N ^ k = N ^ (k + 1) := (pow_succ' N k).symm
      rw [hNk1_eq]
      exact r.isLt
    simp only [Nat.add_sub_cancel] at hj
    rw [liftedScalingMatrix, Matrix.of_apply, dite_eq_left ⟨hN_pos, hj, hdiv_lt⟩]
    exact ha _ _
  have hL_prim : (liftedScalingMatrix N k a).IsPrimitive :=
    ⟨hL_nn, k + 1, Nat.succ_pos k, deBruijn_pow_pos hN (Nat.le_add_left 1 k) hL_nn hL_adj⟩
  have hB_nn : ∀ r j, 0 ≤ blockScalingMatrix N k a r j := fun r j ↦ by
    rw [blockScalingMatrix, Matrix.of_apply]
    split_ifs with h
    · exact (ha _ _).le
    · exact le_rfl
  have hB_adj : ∀ r j : Fin (N ^ k),
      j.val / N = r.val % (N ^ (k - 1)) → 0 < blockScalingMatrix N k a r j := by
    intro r j hj
    have hdiv_lt : r.val / (N ^ (k - 1)) < N := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hN_pos (k - 1))]
      have hNk_eq : N * N ^ (k - 1) = N ^ k := by
        have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        conv_rhs => rw [this, pow_succ']
      rw [hNk_eq]
      exact r.isLt
    rw [blockScalingMatrix, Matrix.of_apply, dite_eq_left ⟨hN_pos, hj, hdiv_lt⟩]
    exact ha _ _
  have hB_prim : (blockScalingMatrix N k a).IsPrimitive :=
    ⟨hB_nn, k, hk, deBruijn_pow_pos hN hk hB_nn hB_adj⟩
  obtain ⟨r₀, hr₀, u, hu, hLu⟩ := hL_prim.isIrreducible.exists_mulVec_eq_smul
  have hlam : Matrix.perronRoot (liftedScalingMatrix N k a) = r₀ :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hL_prim.isIrreducible hr₀.le hu hLu
  let idx_next : Fin (N ^ k) → Fin N → Fin (N ^ (k + 1)) := fun t m ↦
    ⟨t.val * N + m.val, by
      calc t.val * N + m.val < t.val * N + N := Nat.add_lt_add_left m.isLt _
        _ = (t.val + 1) * N := by ring
        _ ≤ N ^ k * N := Nat.mul_le_mul_right N t.isLt
        _ = N ^ (k + 1) := (pow_succ N k).symm⟩
  let v : Fin (N ^ k) → ℝ := fun t ↦ ∑ m : Fin N, u (idx_next t m)
  have hv : ∀ t, 0 < v t := fun t ↦
    Finset.sum_pos (fun m _ ↦ hu _) ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  have hBv : (blockScalingMatrix N k a) *ᵥ v = r₀ • v := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hNk_eq : N ^ k = N ^ (k - 1) * N := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [this, pow_succ]
    have hdiv_lt : r.val / (N ^ (k - 1)) < N := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hN_pos (k - 1)), mul_comm]
      exact hNk_eq ▸ r.isLt
    let i₀ : Fin N := ⟨r.val / (N ^ (k - 1)), hdiv_lt⟩
    let ℓ₀ : Fin (N ^ (k - 1)) := ⟨r.val % (N ^ (k - 1)), Nat.mod_lt _ (pow_pos hN_pos _)⟩
    have hr_ent : ∀ t : Fin (N ^ k),
        blockScalingMatrix N k a r t * v t =
          if t.val / N = ℓ₀.val then a i₀ t * v t else 0 := fun t ↦ by
      rw [blockScalingMatrix, Matrix.of_apply]
      by_cases hcond : 0 < N ∧ t.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N
      · rw [dite_eq_left hcond, ite_eq_left hcond.2.1]
      · have hne : ¬ (t.val / N = ℓ₀.val) := fun h ↦ hcond ⟨hN_pos, h, hdiv_lt⟩
        rw [dite_eq_right hcond, ite_eq_right hne, zero_mul]
    simp_rw [hr_ent]
    rw [sum_ite_div_eq hN_pos hNk_eq ℓ₀ (fun t ↦ a i₀ t * v t)]
    have hrow_lift : ∀ t : Fin (N ^ k),
        a i₀ t * v t =
          r₀ * u ⟨i₀.val * N ^ k + t.val, by
            calc i₀.val * N ^ k + t.val < i₀.val * N ^ k + N ^ k :=
                  Nat.add_lt_add_left t.isLt _
              _ = (i₀.val + 1) * N ^ k := by ring
              _ ≤ N * N ^ k := Nat.mul_le_mul_right _ i₀.isLt
              _ = N ^ (k + 1) := (pow_succ' N k).symm⟩ := fun t ↦ by
      let r' : Fin (N ^ (k + 1)) :=
        ⟨i₀.val * N ^ k + t.val, by
          calc i₀.val * N ^ k + t.val < i₀.val * N ^ k + N ^ k := Nat.add_lt_add_left t.isLt _
            _ = (i₀.val + 1) * N ^ k := by ring
            _ ≤ N * N ^ k := Nat.mul_le_mul_right _ i₀.isLt
            _ = N ^ (k + 1) := (pow_succ' N k).symm⟩
      have hr'_div : r'.val / N ^ k = i₀.val := by
        dsimp [r']
        rw [mul_comm i₀.val (N ^ k), Nat.mul_add_div hNk_pos, Nat.div_eq_of_lt t.isLt, add_zero]
      have hr'_mod : r'.val % N ^ k = t.val := by
        dsimp [r']
        rw [Nat.mul_add_mod']
        exact Nat.mod_eq_of_lt t.isLt
      have hLu_r' := congrFun hLu r'
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hLu_r'
      have h_ent : ∀ j : Fin (N ^ (k + 1)),
          liftedScalingMatrix N k a r' j * u j =
            if j.val / N = t.val then a i₀ t * u j else 0 := fun j ↦ by
        rw [liftedScalingMatrix, Matrix.of_apply]
        by_cases hcond : 0 < N ∧ j.val / N = r'.val % (N ^ k) ∧ r'.val / (N ^ k) < N
        · rw [dite_eq_left hcond, ite_eq_left (hcond.2.1.trans hr'_mod)]
          have hi_eq : (⟨r'.val / N ^ k, hcond.2.2⟩ : Fin N) = i₀ := Fin.ext hr'_div
          have ht_eq : (⟨r'.val % N ^ k, Nat.mod_lt r'.val (pow_pos hcond.1 k)⟩ : Fin (N ^ k)) =
              t := Fin.ext hr'_mod
          rw [hi_eq, ht_eq]
        · have hne : ¬ (j.val / N = t.val) := fun h ↦
            hcond ⟨hN_pos, h.trans hr'_mod.symm, by rw [hr'_div]; exact i₀.isLt⟩
          rw [dite_eq_right hcond, ite_eq_right hne, zero_mul]
      simp_rw [h_ent] at hLu_r'
      rw [sum_ite_div_eq hN_pos (pow_succ N k) t (fun j ↦ a i₀ t * u j), ← Finset.mul_sum] at hLu_r'
      exact hLu_r'.trans (by rfl)
    calc ∑ m : Fin N, a i₀ _ * v _
        = ∑ m : Fin N, r₀ * u ⟨i₀.val * N ^ k + (ℓ₀.val * N + m.val), _⟩ :=
          Finset.sum_congr rfl fun m _ ↦ hrow_lift _
      _ = ∑ m : Fin N, r₀ * u (idx_next r m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hfin : (⟨i₀.val * N ^ k + (ℓ₀.val * N + m.val), by
            calc i₀.val * N ^ k + (ℓ₀.val * N + m.val)
                < i₀.val * N ^ k + (ℓ₀.val * N + N) :=
                  Nat.add_lt_add_left (Nat.add_lt_add_left m.isLt _) _
              _ = i₀.val * N ^ k + (ℓ₀.val + 1) * N := by ring
              _ ≤ i₀.val * N ^ k + N ^ (k - 1) * N :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right N ℓ₀.isLt) _
              _ = i₀.val * N ^ k + N ^ k := by rw [← hNk_eq]
              _ = (i₀.val + 1) * N ^ k := by ring
              _ ≤ N * N ^ k := Nat.mul_le_mul_right _ i₀.isLt
              _ = N ^ (k + 1) := (pow_succ' N k).symm⟩ : Fin (N ^ (k + 1))) = idx_next r m := by
            apply Fin.ext
            dsimp [idx_next, i₀, ℓ₀]
            have hdiv := Nat.div_add_mod r.val (N ^ (k - 1))
            have hmul_nk : r.val / N ^ (k - 1) * N ^ k =
                (N ^ (k - 1) * (r.val / N ^ (k - 1))) * N := by
              calc r.val / N ^ (k - 1) * N ^ k
                  = r.val / N ^ (k - 1) * (N ^ (k - 1) * N) :=
                    congrArg (r.val / N ^ (k - 1) * ·) hNk_eq
                _ = (N ^ (k - 1) * (r.val / N ^ (k - 1))) * N := by ring
            calc r.val / N ^ (k - 1) * N ^ k + (r.val % N ^ (k - 1) * N + m.val)
                = (N ^ (k - 1) * (r.val / N ^ (k - 1)) + r.val % N ^ (k - 1)) * N + m.val := by
                  linarith
              _ = r.val * N + m.val := by rw [hdiv]
          rw [hfin]
      _ = r₀ * v r := by rw [← Finset.mul_sum]
  rw [hlam]
  exact (Matrix.perronRoot_eq_of_isIrreducible_mulVec hB_prim.isIrreducible hr₀.le hv hBv).symm

/-- Theorem  (antitonicity): $\rho(M_{k+1}) \le \rho(M_k)$ for $k \ge 1$. -/
theorem perronRoot_upperScalingMatrix_antitone {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1)
    {k : ℕ} (hk : 1 ≤ k) :
    Matrix.perronRoot (upperScalingMatrix S N (k + 1)) ≤
      Matrix.perronRoot (upperScalingMatrix S N k) := by
  have hle : ∀ r j : Fin (N ^ (k + 1)),
      upperScalingMatrix S N (k + 1) r j ≤
        liftedScalingMatrix N k (upperScaleBound S N k) r j := fun r j ↦ by
    rw [upperScalingMatrix_def, liftedScalingMatrix, Matrix.of_apply, Matrix.of_apply]
    simp only [Nat.add_sub_cancel]
    split_ifs with h
    · exact upperScaleBound_succ_le (by omega) hS k _ _ j h.2.1
    · exact le_rfl
  have hmono := perronRoot_mono (upperScalingMatrix_nonneg S N (k + 1)) hle
  have heq := perronRoot_liftedScalingMatrix_eq (N := N) (k := k) (by omega) hk
    (fun i ℓ ↦ upperScaleBound_pos (by omega) hS hS_nz k i ℓ)
  have hblock : blockScalingMatrix N k (upperScaleBound S N k) = upperScalingMatrix S N k := rfl
  rw [heq, hblock] at hmono
  exact hmono

/-- Theorem  (convergence): $\lim_{k \to \infty} \rho(M_k) = \rho^*$. -/
theorem tendsto_perronRoot_upperScalingMatrix {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1) :
    Tendsto (fun k : ℕ ↦ Matrix.perronRoot (upperScalingMatrix S N (k + 1))) atTop
      (𝓝 (upperSpectralLimit S N)) := by
  rw [upperSpectralLimit_def]
  refine tendsto_atTop_ciInf ?_ ⟨0, ?_⟩
  · exact antitone_nat_of_succ_le fun k ↦
      perronRoot_upperScalingMatrix_antitone hN hS hS_nz (Nat.succ_pos k)
  · rintro _ ⟨k, rfl⟩
    exact Matrix.perronRoot_nonneg _

/-- Theorem  (monotonicity): $\rho(M'_k) \le \rho(M'_{k+1})$ for $k \ge 1$. -/
theorem perronRoot_lowerScalingMatrix_monotone {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) (hS_pos : IsPositiveOnIcc S 0 1) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.perronRoot (lowerScalingMatrix S N k) ≤
      Matrix.perronRoot (lowerScalingMatrix S N (k + 1)) := by
  have hL_nn : ∀ r j, 0 ≤ liftedScalingMatrix N k (lowerScaleBound S N k) r j := fun r j ↦ by
    rw [liftedScalingMatrix, Matrix.of_apply]
    split_ifs
    · exact lowerScaleBound_nonneg S N k _ _
    · exact le_rfl
  have hle : ∀ r j : Fin (N ^ (k + 1)),
      liftedScalingMatrix N k (lowerScaleBound S N k) r j ≤
        lowerScalingMatrix S N (k + 1) r j := fun r j ↦ by
    rw [liftedScalingMatrix, lowerScalingMatrix_def, Matrix.of_apply, Matrix.of_apply]
    simp only [Nat.add_sub_cancel]
    split_ifs with h
    · exact lowerScaleBound_le_succ (by omega) k _ _ j h.2.1
    · exact le_rfl
  have hmono := perronRoot_mono hL_nn hle
  have heq := perronRoot_liftedScalingMatrix_eq (N := N) (k := k) (by omega) hk
    (fun i ℓ ↦ lowerScaleBound_pos (by omega) hS hS_pos k i ℓ)
  have hblock : blockScalingMatrix N k (lowerScaleBound S N k) = lowerScalingMatrix S N k := rfl
  rw [heq, hblock] at hmono
  exact hmono

/-- Theorem  (convergence): $\lim_{k \to \infty} \rho(M'_k) = \rho_*$. -/
theorem tendsto_perronRoot_lowerScalingMatrix {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) (hS_pos : IsPositiveOnIcc S 0 1) :
    Tendsto (fun k : ℕ ↦ Matrix.perronRoot (lowerScalingMatrix S N (k + 1))) atTop
      (𝓝 (lowerSpectralLimit S N)) := by
  rw [lowerSpectralLimit_def]
  have hmono : Monotone (fun k : ℕ ↦ Matrix.perronRoot (lowerScalingMatrix S N (k + 1))) :=
    monotone_nat_of_le_succ fun k ↦
      perronRoot_lowerScalingMatrix_monotone hN hS hS_pos (Nat.succ_pos k)
  have hanti : Antitone (fun k : ℕ ↦ Matrix.perronRoot (upperScalingMatrix S N (k + 1))) :=
    antitone_nat_of_succ_le fun k ↦
      perronRoot_upperScalingMatrix_antitone hN hS hS_pos.notIdenticallyZeroOnSubintervals
        (Nat.succ_pos k)
  refine tendsto_atTop_ciSup hmono ⟨Matrix.perronRoot (upperScalingMatrix S N 1), ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := perronRoot_mono (lowerScalingMatrix_nonneg S N (k + 1))
    (lowerScalingMatrix_le_upperScalingMatrix (by omega) hS (k + 1))
  exact h1.trans (hanti (Nat.zero_le k))

private lemma tendsto_N_zpow_neg_add {N : ℕ} (hN : 2 ≤ N) (c : ℕ) :
    Tendsto (fun k : ℕ ↦ (N : ℝ) ^ (-((k + c : ℕ) : ℤ))) atTop (𝓝 0) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbase : Tendsto (fun k : ℕ ↦ ((N : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg N))
      (inv_lt_one_of_one_lt₀ hN1)
  have hshift := hbase.comp (tendsto_add_atTop_nat c)
  refine hshift.congr fun k ↦ ?_
  rw [Function.comp_apply, zpow_neg, zpow_natCast, inv_pow]

/-- Proposition : under `(A5)` and `(A6)`, $\rho_* = \rho^*$. -/
theorem lowerSpectralLimit_eq_upperSpectralLimit {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1) :
    lowerSpectralLimit S N = upperSpectralLimit S N := by
  have hcont := hS.continuousOn
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hcont
  have hm₀_pos : 0 < S x₀ := hS_pos x₀ hx₀
  set C : ℝ := (S x₀)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr hm₀_pos
  have hm₀_le_lower : ∀ (k : ℕ) (i : Fin N) (j : Fin (N ^ k)),
      S x₀ ≤ lowerScaleBound S N k i j := fun k i j ↦ by
    rw [lowerScaleBound_def]
    refine le_csInf (abs_image_dyadic_nonempty (by omega) k i j) ?_
    rintro y ⟨t, ht, rfl⟩
    exact (hx₀_min (dyadicSubinterval_subset_Icc (by omega) k i j ht)).trans (le_abs_self _)
  have h_upper_le : ∀ (k : ℕ) (i : Fin N) (j : Fin (N ^ (k + 1))),
      upperScaleBound S N (k + 1) i j ≤
        (1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) *
          lowerScaleBound S N (k + 1) i j := fun k i j ↦ by
    have hgap := upperScaleBound_sub_lowerScaleBound_le (by omega) hS (k + 1) i j
    have hpow : (N : ℝ) ^ (-(((k + 1 : ℕ) + 1 : ℤ))) = (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
      congr 1
    rw [hpow] at hgap
    have hlow_ge : S x₀ ≤ lowerScaleBound S N (k + 1) i j := hm₀_le_lower (k + 1) i j
    have hmul : 1 ≤ C * lowerScaleBound S N (k + 1) i j := by
      rw [← inv_mul_cancel₀ hm₀_pos.ne']
      exact mul_le_mul_of_nonneg_left hlow_ge hC_pos.le
    have hstep : lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤
        C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) * lowerScaleBound S N (k + 1) i j := by
      have hnn : 0 ≤ lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) :=
        mul_nonneg hS.1.le (zpow_nonneg (Nat.cast_nonneg N) _)
      calc lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))
          = 1 * (lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) := (one_mul _).symm
        _ ≤ (C * lowerScaleBound S N (k + 1) i j) * (lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right hmul hnn
        _ = C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) * lowerScaleBound S N (k + 1) i j := by
            ring
    linarith
  have hmat_le : ∀ k : ℕ, ∀ r j : Fin (N ^ (k + 1)),
      upperScalingMatrix S N (k + 1) r j ≤
        ((1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) •
          lowerScalingMatrix S N (k + 1)) r j := fun k r j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, upperScalingMatrix_def, lowerScalingMatrix_def,
      Matrix.of_apply, Matrix.of_apply]
    split_ifs
    · exact h_upper_le k _ j
    · rw [mul_zero]
  have h_rho_le : ∀ k : ℕ,
      Matrix.perronRoot (lowerScalingMatrix S N (k + 1)) ≤
        Matrix.perronRoot (upperScalingMatrix S N (k + 1)) := fun k ↦
    perronRoot_mono (lowerScalingMatrix_nonneg S N (k + 1))
      (lowerScalingMatrix_le_upperScalingMatrix (by omega) hcont (k + 1))
  have h_rho_ge : ∀ k : ℕ,
      Matrix.perronRoot (upperScalingMatrix S N (k + 1)) ≤
        (1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) *
          Matrix.perronRoot (lowerScalingMatrix S N (k + 1)) := fun k ↦ by
    have hcoeff_nn : 0 ≤ 1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
      have : 0 ≤ C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) :=
        mul_nonneg (mul_nonneg hC_pos.le hS.1.le) (zpow_nonneg (Nat.cast_nonneg N) _)
      linarith
    calc Matrix.perronRoot (upperScalingMatrix S N (k + 1))
        ≤ Matrix.perronRoot ((1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) •
            lowerScalingMatrix S N (k + 1)) :=
          perronRoot_mono (upperScalingMatrix_nonneg S N (k + 1)) (hmat_le k)
      _ = (1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) *
            Matrix.perronRoot (lowerScalingMatrix S N (k + 1)) :=
          perronRoot_smul_nonneg hcoeff_nn _
  have hlim_low := tendsto_perronRoot_lowerScalingMatrix hN hcont hS_pos
  have hlim_up := tendsto_perronRoot_upperScalingMatrix hN hcont
    hS_pos.notIdenticallyZeroOnSubintervals
  have hlim_coeff : Tendsto (fun k : ℕ ↦ 1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) atTop
      (𝓝 1) := by
    have h0 := (tendsto_N_zpow_neg_add hN 2).const_mul (C * lam)
    rw [mul_zero] at h0
    simpa [mul_assoc] using tendsto_const_nhds.add h0
  have hlim_rhs : Tendsto (fun k : ℕ ↦ (1 + C * lam * (N : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) *
      Matrix.perronRoot (lowerScalingMatrix S N (k + 1))) atTop (𝓝 (lowerSpectralLimit S N)) := by
    simpa [one_mul] using hlim_coeff.mul hlim_low
  exact le_antisymm
    (le_of_tendsto_of_tendsto' hlim_low hlim_up h_rho_le)
    (le_of_tendsto_of_tendsto' hlim_up hlim_rhs h_rho_ge)

/-- Strict positivity $\rho_S > 0$ under `(A5)` and `(A6)`. -/
theorem verticalSpectralRadius_pos {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1) :
    0 < verticalSpectralRadius S N := by
  have hcont := hS.continuousOn
  have hprim := lowerScalingMatrix_isPrimitive hN (le_rfl : 1 ≤ 1) hcont hS_pos
  have _ : Nonempty (Fin (N ^ 1)) := ⟨⟨0, pow_pos (by omega) 1⟩⟩
  have hpos : 0 < Matrix.perronRoot (lowerScalingMatrix S N 1) :=
    Matrix.perronRoot_pos_of_isIrreducible hprim.isIrreducible
  have hanti : Antitone (fun k : ℕ ↦ Matrix.perronRoot (upperScalingMatrix S N (k + 1))) :=
    antitone_nat_of_succ_le fun k ↦
      perronRoot_upperScalingMatrix_antitone hN hcont hS_pos.notIdenticallyZeroOnSubintervals
        (Nat.succ_pos k)
  have hbdd : BddAbove
      (Set.range fun k : ℕ ↦ Matrix.perronRoot (lowerScalingMatrix S N (k + 1))) := by
    refine ⟨Matrix.perronRoot (upperScalingMatrix S N 1), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (perronRoot_mono (lowerScalingMatrix_nonneg S N (k + 1))
      (lowerScalingMatrix_le_upperScalingMatrix (by omega) hcont (k + 1))).trans
      (hanti (Nat.zero_le k))
  have hle : Matrix.perronRoot (lowerScalingMatrix S N 1) ≤ lowerSpectralLimit S N := by
    rw [lowerSpectralLimit_def]
    exact le_ciSup hbdd 0
  rw [verticalSpectralRadius_def, ← lowerSpectralLimit_eq_upperSpectralLimit hN hS hS_pos]
  exact hpos.trans_le hle

/-- Lower monotonicity bound $\rho(M'_k) \le \rho_S$ for all $k \ge 1$. -/
theorem perronRoot_lowerScalingMatrix_le_verticalSpectralRadius {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) (hS_pos : IsPositiveOnIcc S 0 1) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.perronRoot (lowerScalingMatrix S N k) ≤ verticalSpectralRadius S N := by
  rw [verticalSpectralRadius_def, upperSpectralLimit_def]
  refine le_ciInf fun m ↦ ?_
  have hmono : Monotone (fun n : ℕ ↦ Matrix.perronRoot (lowerScalingMatrix S N (n + 1))) :=
    monotone_nat_of_le_succ fun n ↦
      perronRoot_lowerScalingMatrix_monotone hN hS hS_pos (Nat.succ_pos n)
  have hanti : Antitone (fun n : ℕ ↦ Matrix.perronRoot (upperScalingMatrix S N (n + 1))) :=
    antitone_nat_of_succ_le fun n ↦
      perronRoot_upperScalingMatrix_antitone hN hS hS_pos.notIdenticallyZeroOnSubintervals
        (Nat.succ_pos n)
  set K : ℕ := max (k - 1) m
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  calc Matrix.perronRoot (lowerScalingMatrix S N k)
      = Matrix.perronRoot (lowerScalingMatrix S N ((k - 1) + 1)) := by rw [← hk_eq]
    _ ≤ Matrix.perronRoot (lowerScalingMatrix S N (K + 1)) := hmono (le_max_left _ _)
    _ ≤ Matrix.perronRoot (upperScalingMatrix S N (K + 1)) :=
        perronRoot_mono (lowerScalingMatrix_nonneg S N (K + 1))
          (lowerScalingMatrix_le_upperScalingMatrix (by omega) hS (K + 1))
    _ ≤ Matrix.perronRoot (upperScalingMatrix S N (m + 1)) := hanti (le_max_right _ _)

/-- Upper monotonicity bound $\rho_S \le \rho(M_k)$ for all $k \ge 1$. -/
theorem verticalSpectralRadius_le_perronRoot_upperScalingMatrix (S : ℝ → ℝ) (N : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    verticalSpectralRadius S N ≤ Matrix.perronRoot (upperScalingMatrix S N k) := by
  rw [verticalSpectralRadius_def, upperSpectralLimit_def]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq]
  refine ciInf_le ⟨0, ?_⟩ (k - 1)
  rintro _ ⟨m, rfl⟩
  exact Matrix.perronRoot_nonneg _

end PrimitivityAndSpectralLimits

end Papers.arxiv_2208_04126
