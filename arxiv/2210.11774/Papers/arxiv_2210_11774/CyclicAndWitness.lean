module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martino Borello, Paolo Santonastaso,
   Ferdinando Zullo, "Left ideal LRPC codes and a ROLLO-type cryptosystem based on group
   algebras", arXiv:2210.11774 (v1), https://arxiv.org/abs/2210.11774. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2210_11774.RolloKEM
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Cyclic-Group Quasi-Cyclic Structure, Non-Abelian Groups, and Finite-Field Witnesses

This module completes the formalization of Section 4 of *Left ideal LRPC codes and a ROLLO-type
cryptosystem based on group algebras* by Martino Borello, Paolo Santonastaso, and Ferdinando Zullo
(`arXiv:2210.11774v1`), under standard Lean axioms:

1. **Cyclic-group specialization (`Matrix.circulant` and canonical `TauCeti.IsQuasiCyclicCode 2`)**:
   * When $G$ is cyclic of order $n > 0$ with generator $a$ and ordering $g(i) = a^{i}$, the
     transpose $\mathcal{LIM}(h)^\top$ equals `Matrix.circulant ((psiLinearEquiv K g).symm h)`, and
     the left ideal parity-check matrices $H_{h_1, h_2}$ coincide with horizontal concatenations of
     two circulant matrices (`leftIdealParityCheckMatrix_cyclic_eq_fromCols_circulant` and
     `fromCols_circulant_eq_leftIdealParityCheckMatrix_cyclic`).
   * Consequently, any left ideal code `leftIdealCode g h₁ h₂` over a cyclic group is invariant
     under simultaneous cyclic coordinate shifts on its two length-$n$ blocks
     (`mem_leftIdealCode_cyclic_blockShift`), and under the canonical block-interleaving
     equivalence `interleaveEquiv n : Fin n ⊕ Fin n ≃ Fin (2 * n)`, its interleaved image
     `leftIdealCodeInterleaved g h₁ h₂` literally satisfies the canonical shared predicate
     `TauCeti.IsQuasiCyclicCode 2` from `PaperLib.InformationTheory.Coding.ConstacyclicCode`.

2. **Non-abelian, non-cyclic $S_3$ and concrete finite-field intended-domain witnesses**:
   * $S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, 3)$ is neither commutative nor cyclic.
   * Over $\mathbb{F}_4 / \mathbb{F}_2$ and $G = S_3$ ($n = 6$) with normalized ordering
     $g(0) = 1_{S_3}$, `exists_rollo_s3_gf4_witness` jointly inhabits `IsROLLOSecretKey`,
     `IsLeftIdealLRPCCodeFin`, `IsLRPCCode` with parameters $(2, 6, 12)$, `IsROLLOError` with
     $r = 2$, and syndrome membership in `E_sub * F_sub`.
   * Over $\mathbb{F}_8 / \mathbb{F}_2$ (`GaloisField 2 3`) and $G = S_3$ ($n = 6$) with normalized
     ordering $g(0) = 1_{S_3}$, `exists_rollo_s3_gf8_rsr_witness` additionally inhabits the
     concrete algebraic RSR recovery theorem `rolloDecap_rsrSubspace_eq` end-to-end without any
     oracle assumptions.

## Main declarations

* `Papers.arxiv_2210_11774.transpose_leftIdealMatrix_cyclic_eq_circulant`,
  `Papers.arxiv_2210_11774.leftIdealParityCheckMatrix_cyclic_eq_fromCols_circulant`,
  `Papers.arxiv_2210_11774.fromCols_circulant_eq_leftIdealParityCheckMatrix_cyclic`:
  coincidence of cyclic-group left ideal parity-check matrices with pairs of circulant matrices.
* `Papers.arxiv_2210_11774.blockCyclicShiftEquiv`,
  `Papers.arxiv_2210_11774.mem_leftIdealCode_cyclic_blockShift`,
  `Papers.arxiv_2210_11774.interleaveEquiv`, `Papers.arxiv_2210_11774.leftIdealCodeInterleaved`,
  `Papers.arxiv_2210_11774.isQuasiCyclicCode_two_leftIdealCodeInterleaved`: blockwise
  quasi-cyclic shift invariance and direct equivalence with `TauCeti.IsQuasiCyclicCode 2`.
* `Papers.arxiv_2210_11774.not_isMulCommutative_perm_fin_three`,
  `Papers.arxiv_2210_11774.not_isCyclic_perm_fin_three`: non-abelian, non-cyclic $S_3$.
* `Papers.arxiv_2210_11774.isLRPCCode_s3_example`,
  `Papers.arxiv_2210_11774.exists_rollo_s3_gf4_witness`,
  `Papers.arxiv_2210_11774.exists_rollo_s3_gf8_rsr_witness`: joint non-vacuity witnesses over
  $\mathbb{F}_4 / \mathbb{F}_2$ and $\mathbb{F}_8 / \mathbb{F}_2$ on $S_3$ with $g(0) = 1_{S_3}$.

## Source correspondence

* Section 4, final discussion (`main.tex` lines 259–261): coincidence of left ideal codes over
  cyclic groups with quasi-cyclic codes of index $2$, and requirement that $G$ be non-cyclic (and
  preferably non-abelian).
* Sections 1–4, finite-field setting (`main.tex` line 117): concrete finite-field instantiations
  $\mathbb{F}_{2^2} / \mathbb{F}_2$ and $\mathbb{F}_{2^3} / \mathbb{F}_2$ with $G = S_3$ and
  $g_1 = 1_G$.
-/

public section

noncomputable section

open Matrix BigOperators
open TauCeti (LinearCode)

namespace Papers.arxiv_2210_11774

/-! ### Section 4.4: Cyclic groups, circulant matrices, and `TauCeti.IsQuasiCyclicCode 2` -/

private theorem cyclic_fin_inv_mul_eq_sub {G : Type*} [Group G] {n : ℕ}
    {a : G} (ha : orderOf a = n) (g : Fin n ≃ G) (hg : ∀ i : Fin n, g i = a ^ (i : ℕ))
    (i j : Fin n) :
    (g j)⁻¹ * g i = g (i - j) := by
  have hpow : a ^ n = 1 := ha ▸ pow_orderOf_eq_one a
  have ha_comm : ∀ k₁ k₂ : ℕ, a ^ k₁ * a ^ k₂ = a ^ k₂ * a ^ k₁ := fun k₁ k₂ ↦ by
    rw [← pow_add, ← pow_add, add_comm]
  rw [hg i, hg j, hg (i - j)]
  have hsub_val : ((i - j : Fin n) : ℕ) = ((i : ℕ) + (n - (j : ℕ))) % n := by
    rw [Fin.sub_def]
    dsimp only
    rw [Nat.add_comm]
  have hmod : a ^ (((i : ℕ) + (n - (j : ℕ))) % n) = a ^ ((i : ℕ) + (n - (j : ℕ))) := by
    have hd := Nat.div_add_mod ((i : ℕ) + (n - (j : ℕ))) n
    conv_rhs => rw [← hd]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  rw [hsub_val, hmod]
  rw [inv_mul_eq_iff_eq_mul]
  calc
    a ^ (i : ℕ) = a ^ (i : ℕ) * a ^ n := by rw [hpow, mul_one]
    _ = a ^ (i : ℕ) * a ^ (n - (j : ℕ) + (j : ℕ)) := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt j.2)]
    _ = a ^ (i : ℕ) * (a ^ (n - (j : ℕ)) * a ^ (j : ℕ)) := by rw [pow_add]
    _ = (a ^ (i : ℕ) * a ^ (n - (j : ℕ))) * a ^ (j : ℕ) := by rw [mul_assoc]
    _ = a ^ ((i : ℕ) + (n - (j : ℕ))) * a ^ (j : ℕ) := by rw [pow_add]
    _ = a ^ (j : ℕ) * a ^ ((i : ℕ) + (n - (j : ℕ))) := ha_comm _ _

/-- When $G$ is cyclic of order $n$ with generator $a$ and ordering $g(i) = a^i$, the transpose
$\mathcal{LIM}(h)^\top$ of the left ideal matrix equals the circulant matrix
`Matrix.circulant ((psiLinearEquiv K g).symm h)`. -/
theorem transpose_leftIdealMatrix_cyclic_eq_circulant {K G : Type*} [CommSemiring K] [Group G]
    {n : ℕ} {a : G} (ha : orderOf a = n) (g : Fin n ≃ G)
    (hg : ∀ i : Fin n, g i = a ^ (i : ℕ)) (h : MonoidAlgebra K G) :
    (leftIdealMatrix g h)ᵀ = Matrix.circulant ((psiLinearEquiv K g).symm h) := by
  ext i j
  rw [leftIdealMatrix_transpose_apply, Matrix.circulant_apply, psiLinearEquiv_symm_apply,
    cyclic_fin_inv_mul_eq_sub ha g hg i j]

/-- When $G$ is cyclic of order $n$ with generator $a$ and ordering $g(i) = a^i$, the left
ideal matrix $\mathcal{LIM}(h)$ equals `(Matrix.circulant ((psiLinearEquiv K g).symm h))ᵀ`. -/
theorem leftIdealMatrix_cyclic_eq_transpose_circulant {K G : Type*} [CommSemiring K] [Group G]
    {n : ℕ} {a : G} (ha : orderOf a = n) (g : Fin n ≃ G)
    (hg : ∀ i : Fin n, g i = a ^ (i : ℕ)) (h : MonoidAlgebra K G) :
    leftIdealMatrix g h = (Matrix.circulant ((psiLinearEquiv K g).symm h))ᵀ := by
  rw [← transpose_leftIdealMatrix_cyclic_eq_circulant ha g hg, Matrix.transpose_transpose]

/-- When $G$ is cyclic of order $n$ with generator $a$ and ordering $g(i) = a^i$, the left
ideal parity-check matrix $H_{h_1, h_2}$ is the horizontal concatenation of two circulant
matrices: $\begin{pmatrix} \mathrm{circulant}(\Psi^{-1}(h_1)) &
\mathrm{circulant}(\Psi^{-1}(h_2)) \end{pmatrix}$. -/
theorem leftIdealParityCheckMatrix_cyclic_eq_fromCols_circulant {K G : Type*} [CommSemiring K]
    [Group G] {n : ℕ} {a : G} (ha : orderOf a = n) (g : Fin n ≃ G)
    (hg : ∀ i : Fin n, g i = a ^ (i : ℕ)) (h₁ h₂ : MonoidAlgebra K G) :
    leftIdealParityCheckMatrix g h₁ h₂ =
      Matrix.fromCols
        (Matrix.circulant ((psiLinearEquiv K g).symm h₁))
        (Matrix.circulant ((psiLinearEquiv K g).symm h₂)) := by
  rw [leftIdealParityCheckMatrix_def, transpose_leftIdealMatrix_cyclic_eq_circulant ha g hg,
    transpose_leftIdealMatrix_cyclic_eq_circulant ha g hg]

/-- Converse circulant characterization for cyclic groups: every horizontal concatenation of two
$n \times n$ circulant matrices arises as `leftIdealParityCheckMatrix g (Ψ v₁) (Ψ v₂)`. -/
theorem fromCols_circulant_eq_leftIdealParityCheckMatrix_cyclic {K G : Type*} [CommSemiring K]
    [Group G] {n : ℕ} {a : G} (ha : orderOf a = n) (g : Fin n ≃ G)
    (hg : ∀ i : Fin n, g i = a ^ (i : ℕ)) (v₁ v₂ : Fin n → K) :
    Matrix.fromCols (Matrix.circulant v₁) (Matrix.circulant v₂) =
      leftIdealParityCheckMatrix g (psiLinearEquiv K g v₁) (psiLinearEquiv K g v₂) := by
  rw [leftIdealParityCheckMatrix_cyclic_eq_fromCols_circulant ha g hg,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Coordinate permutation on $\mathrm{Fin}\, n$ sending $i \mapsto i + 1 \pmod n$ (for
`[NeZero n]`, this is addition of `1 : Fin n`). -/
def finAddOnePerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.addRight (1 : Fin n)

/-- Blockwise right cyclic shift on $K^{\mathrm{Fin}\, n \oplus \mathrm{Fin}\, n}$, shifting each
length-$n$ block by $(v_0, \ldots, v_{n-1}) \mapsto (v_{n-1}, v_0, \ldots, v_{n-2})$. -/
def blockCyclicShiftEquiv (K : Type*) [Semiring K] (n : ℕ) [NeZero n] :
    (Fin n ⊕ Fin n → K) ≃ₗ[K] (Fin n ⊕ Fin n → K) :=
  LinearEquiv.funCongrLeft K K
    (Equiv.sumCongr (finAddOnePerm n).symm (finAddOnePerm n).symm)

/-- Evaluation of `blockCyclicShiftEquiv` on a block vector `Sum.elim u₁ u₂`. -/
@[simp]
theorem blockCyclicShiftEquiv_sumElim {K : Type*} [Semiring K] (n : ℕ) [NeZero n]
    (u₁ u₂ : Fin n → K) :
    blockCyclicShiftEquiv K n (Sum.elim u₁ u₂) =
      Sum.elim (fun i ↦ u₁ (i - 1)) (fun i ↦ u₂ (i - 1)) := by
  ext (i | i) <;> simp [blockCyclicShiftEquiv, LinearEquiv.funCongrLeft, finAddOnePerm,
    sub_eq_add_neg]

/-- Multiplication of a circulant matrix by a cyclically shifted vector equals the cyclic shift
of the matrix-vector product. -/
theorem circulant_mulVec_shift {K : Type*} [CommSemiring K] {n : ℕ} [NeZero n]
    (v u : Fin n → K) (i : Fin n) :
    (Matrix.circulant v *ᵥ fun j ↦ u (j - 1)) i = (Matrix.circulant v *ᵥ u) (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  refine Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]

/-- When $G$ is cyclic with generator $a$ and ordering $g(i) = a^i$, the left ideal code
`leftIdealCode g h₁ h₂` is invariant under the simultaneous blockwise cyclic shift
`blockCyclicShiftEquiv K n`. -/
theorem mem_leftIdealCode_cyclic_blockShift {K G : Type*} [Field K] [Group G] {n : ℕ} [NeZero n]
    {a : G} (ha : orderOf a = n) (g : Fin n ≃ G) (hg : ∀ i : Fin n, g i = a ^ (i : ℕ))
    (h₁ h₂ : MonoidAlgebra K G) {x : Fin n ⊕ Fin n → K}
    (hx : x ∈ leftIdealCode g h₁ h₂) :
    blockCyclicShiftEquiv K n x ∈ leftIdealCode g h₁ h₂ := by
  have hx_eq : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    ext (i | i) <;> rfl
  rw [hx_eq] at hx ⊢
  rw [blockCyclicShiftEquiv_sumElim]
  rw [leftIdealCode_def, Matrix.mem_checkedBy_iff,
    leftIdealParityCheckMatrix_cyclic_eq_fromCols_circulant ha g hg,
    Matrix.fromCols_mulVec_sumElim] at hx ⊢
  ext i
  have hi := congrFun hx (i - 1)
  simpa only [Pi.add_apply, Pi.zero_apply, circulant_mulVec_shift] using hi

/-- Canonical block-interleaving equivalence $\mathrm{Fin}\, n \oplus \mathrm{Fin}\, n \simeq
\mathrm{Fin}\,(2n)$ sending $\mathrm{inl}(i) \mapsto 2i$ and $\mathrm{inr}(i) \mapsto 2i + 1$,
under which simultaneous blockwise cyclic shift corresponds to a $2$-step cyclic shift. -/
def interleaveEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨2 * (i : ℕ), by omega⟩
    | Sum.inr i => ⟨2 * (i : ℕ) + 1, by omega⟩
  invFun k :=
    if (k : ℕ) % 2 = 0 then Sum.inl ⟨(k : ℕ) / 2, by omega⟩
    else Sum.inr ⟨(k : ℕ) / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      have hmod : (2 * (i : ℕ)) % 2 = 0 := by omega
      have hdiv : (2 * (i : ℕ)) / 2 = (i : ℕ) := by omega
      simp [hmod, hdiv]
    | inr i =>
      have hdiv : (2 * (i : ℕ) + 1) / 2 = (i : ℕ) := by omega
      simp [hdiv]
  right_inv k := by
    dsimp only
    by_cases h : (k : ℕ) % 2 = 0
    · simp only [h, ↓reduceIte]
      apply Fin.ext
      dsimp only
      omega
    · simp only [h, ↓reduceIte]
      apply Fin.ext
      dsimp only
      omega

/-- The interleaved length-$2n$ presentation of `leftIdealCode g h₁ h₂` in $K^{\mathrm{Fin}\,(2n)}$
obtained by transporting coordinates along `interleaveEquiv n`. -/
def leftIdealCodeInterleaved {K G : Type*} [Field K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (h₁ h₂ : MonoidAlgebra K G) :
    LinearCode K (Fin (2 * n)) :=
  (leftIdealCode g h₁ h₂).map (LinearEquiv.funCongrLeft K K (interleaveEquiv n).symm).toLinearMap

private theorem interleaveEquiv_symm_cyclicShiftPerm_symm_sq {n : ℕ} [NeZero n]
    (k : Fin (2 * n)) :
    (interleaveEquiv n).symm
        ((TauCeti.cyclicShiftPerm (2 * n)).symm ((TauCeti.cyclicShiftPerm (2 * n)).symm k)) =
      (Equiv.sumCongr (finAddOnePerm n).symm (finAddOnePerm n).symm)
        ((interleaveEquiv n).symm k) := by
  have hn : 0 < n := NeZero.pos n
  have : NeZero (2 * n) := ⟨by omega⟩
  have hval1 : ((TauCeti.cyclicShiftPerm (2 * n)).symm k : ℕ) =
      ((k : ℕ) + (2 * n - 1)) % (2 * n) :=
    TauCeti.cyclicShiftPerm_symm_apply_val k
  have hval2 :
      ((TauCeti.cyclicShiftPerm (2 * n)).symm ((TauCeti.cyclicShiftPerm (2 * n)).symm k) : ℕ) =
        (((k : ℕ) + (2 * n - 1)) % (2 * n) + (2 * n - 1)) % (2 * n) := by
    rw [TauCeti.cyclicShiftPerm_symm_apply_val, hval1]
  have hsub_fin : ∀ i : Fin n, (((finAddOnePerm n).symm i : Fin n) : ℕ) =
      if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1 := by
    intro i
    have hcoe : (finAddOnePerm n).symm i = i - 1 := by
      simp [finAddOnePerm, sub_eq_add_neg]
    rw [hcoe, Fin.sub_def]
    dsimp only
    have h1 : ((1 : Fin n) : ℕ) = 1 % n := Fin.val_one' n
    rw [h1]
    split_ifs with hi
    · by_cases hn1 : n = 1
      · subst hn1; omega
      · have hmod1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hi, hmod1]
        have : (n - 1 + 0) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hn1 : n = 1
      · omega
      · have hmod1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1]
        have : (n - 1 + (i : ℕ)) % n = (i : ℕ) - 1 := by
          have hk : n - 1 + (i : ℕ) = n + ((i : ℕ) - 1) := by omega
          rw [hk, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        exact this
  apply (interleaveEquiv n).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [hval2]
  have hk_lt : (k : ℕ) < 2 * n := k.2
  have hstep : (((k : ℕ) + (2 * n - 1)) % (2 * n) + (2 * n - 1)) % (2 * n) =
      if (k : ℕ) < 2 then (k : ℕ) + 2 * n - 2 else (k : ℕ) - 2 := by
    by_cases hk0 : (k : ℕ) = 0
    · rw [hk0]
      have h1 : (0 + (2 * n - 1)) % (2 * n) = 2 * n - 1 := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : (2 * n - 1 + (2 * n - 1)) % (2 * n) = 2 * n - 2 := by
        have heq : 2 * n - 1 + (2 * n - 1) = 2 * n + (2 * n - 2) := by omega
        rw [heq, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega : 2 * n - 2 < 2 * n)
      rw [h2]; simp
    · by_cases hk1 : (k : ℕ) = 1
      · rw [hk1]
        have h1 : (1 + (2 * n - 1)) % (2 * n) = 0 := by
          have heq : 1 + (2 * n - 1) = 2 * n := by omega
          rw [heq, Nat.mod_self]
        rw [h1]
        have h2 : (0 + (2 * n - 1)) % (2 * n) = 2 * n - 1 := by
          rw [zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h2]; simp; omega
      · have h1 : ((k : ℕ) + (2 * n - 1)) % (2 * n) = (k : ℕ) - 1 := by
          have heq : (k : ℕ) + (2 * n - 1) = 2 * n + ((k : ℕ) - 1) := by omega
          rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega : (k : ℕ) - 1 < 2 * n)
        rw [h1]
        have h2 : ((k : ℕ) - 1 + (2 * n - 1)) % (2 * n) = (k : ℕ) - 2 := by
          have heq : (k : ℕ) - 1 + (2 * n - 1) = 2 * n + ((k : ℕ) - 2) := by omega
          rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega : (k : ℕ) - 2 < 2 * n)
        rw [h2]
        have hnotlt : ¬ (k : ℕ) < 2 := by omega
        simp [hnotlt]
  rw [hstep]
  by_cases heven : (k : ℕ) % 2 = 0
  · simp only [interleaveEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, heven, ↓reduceIte,
      Equiv.sumCongr_apply, Sum.map_inl]
    rw [hsub_fin]
    dsimp only
    split_ifs <;> omega
  · simp only [interleaveEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, heven, ↓reduceIte,
      Equiv.sumCongr_apply, Sum.map_inr]
    rw [hsub_fin]
    dsimp only
    split_ifs <;> omega

/-- When $G$ is cyclic of order $n$ with generator $a$ and ordering $g(i) = a^i$, the interleaved
left ideal code `leftIdealCodeInterleaved g h₁ h₂` is literally a quasi-cyclic code of index $2$
(`TauCeti.IsQuasiCyclicCode 2`). -/
theorem isQuasiCyclicCode_two_leftIdealCodeInterleaved {K G : Type*} [Field K] [Group G]
    {n : ℕ} [NeZero n] {a : G} (ha : orderOf a = n) (g : Fin n ≃ G)
    (hg : ∀ i : Fin n, g i = a ^ (i : ℕ)) (h₁ h₂ : MonoidAlgebra K G) :
    TauCeti.IsQuasiCyclicCode 2 (leftIdealCodeInterleaved g h₁ h₂) := by
  rw [TauCeti.isQuasiCyclicCode_iff]
  intro v hv
  rw [leftIdealCodeInterleaved, Submodule.mem_map] at hv ⊢
  rcases hv with ⟨x, hx, rfl⟩
  refine ⟨blockCyclicShiftEquiv K n x, mem_leftIdealCode_cyclic_blockShift ha g hg h₁ h₂ hx, ?_⟩
  ext k
  symm
  rw [pow_two]
  change (TauCeti.cyclicShiftEquiv K (2 * n)
      (TauCeti.cyclicShiftEquiv K (2 * n)
        (LinearEquiv.funCongrLeft K K (interleaveEquiv n).symm x))) k = _
  rw [TauCeti.cyclicShiftEquiv_apply, TauCeti.cyclicShiftEquiv_apply]
  change x ((interleaveEquiv n).symm
      ((TauCeti.cyclicShiftPerm (2 * n)).symm ((TauCeti.cyclicShiftPerm (2 * n)).symm k))) =
    x ((Equiv.sumCongr (finAddOnePerm n).symm (finAddOnePerm n).symm)
      ((interleaveEquiv n).symm k))
  rw [interleaveEquiv_symm_cyclicShiftPerm_symm_sq]

/-! ### Section 4.5: Non-abelian, non-cyclic $S_3$ and concrete finite-field witnesses -/

/-- The symmetric group $S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, 3)$ of order $6$ is not
commutative. -/
theorem not_isMulCommutative_perm_fin_three :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
  intro hcomm
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have heq : (σ₁ * σ₂) 0 = (σ₂ * σ₁) 0 := congrArg (fun τ ↦ τ 0) (hcomm.is_comm.1 σ₁ σ₂)
  revert heq
  decide

/-- The symmetric group $S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, 3)$ is not cyclic, since every
cyclic group is commutative whereas $S_3$ is non-abelian. -/
theorem not_isCyclic_perm_fin_three : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
  intro hcyc
  exact not_isMulCommutative_perm_fin_three (IsCyclic.isMulCommutative (α := Equiv.Perm (Fin 3)))

/-- If $\alpha \in K$ does not lie in the image of $\mathrm{algebraMap}\, F\, K$, then $(1, \alpha)$
is $F$-linearly independent in $K$. -/
theorem linearIndependent_one_pair_of_not_mem_range_algebraMap
    {F K : Type*} [Field F] [Field K] [Algebra F K] {α : K}
    (hα : α ∉ Set.range (algebraMap F K)) :
    LinearIndependent F ![(1 : K), α] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  change c 0 • (1 : K) + c 1 • α = 0 at hc
  simp only [Algebra.smul_def, mul_one] at hc
  have hc₁ : c 1 = 0 := by
    by_contra h1
    apply hα
    refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    rw [map_mul, map_neg, map_inv₀]
    have hinv : algebraMap F K (c 1) ≠ 0 := by
      intro h0
      exact h1 ((RingHom.injective (algebraMap F K)).eq_iff.mp (by simpa using h0))
    apply mul_left_cancel₀ hinv
    calc
      algebraMap F K (c 1) * (-(algebraMap F K (c 1))⁻¹ * algebraMap F K (c 0))
          = -(algebraMap F K (c 1) * (algebraMap F K (c 1))⁻¹) * algebraMap F K (c 0) := by ring
      _ = -1 * algebraMap F K (c 0) := by rw [mul_inv_cancel₀ hinv]
      _ = -algebraMap F K (c 0) := by ring
      _ = algebraMap F K (c 1) * α := (eq_neg_of_add_eq_zero_right hc).symm
  intro i
  fin_cases i
  · rw [hc₁, map_zero, zero_mul, add_zero] at hc
    exact (RingHom.injective (algebraMap F K)).eq_iff.mp (by simpa using hc)
  · exact hc₁

/-- If $\alpha \in K \setminus \mathrm{range}(\mathrm{algebraMap}\, F\, K)$, then the $F$-subspace
$\langle 1, \alpha \rangle_F \subseteq K$ has dimension $2$. -/
theorem finrank_span_one_pair_of_not_mem_range_algebraMap
    {F K : Type*} [Field F] [Field K] [Algebra F K] {α : K}
    (hα : α ∉ Set.range (algebraMap F K)) :
    Module.finrank F (Submodule.span F ({1, α} : Set K)) = 2 := by
  have hrange : Set.range ![(1 : K), α] = ({1, α} : Set K) := by
    ext x
    simp [or_comm]
  rw [← hrange, finrank_span_eq_card (linearIndependent_one_pair_of_not_mem_range_algebraMap hα),
    Fintype.card_fin]

/-- Over any field extension $K / F$ and any ordering $g : \mathrm{Fin}\, 6 \simeq
\mathrm{Equiv.Perm}\,(\mathrm{Fin}\, 3)$ of the non-abelian group $S_3$, the pair
$h_1 = 1 \in K[S_3]$ and $h_2 = 1 + \alpha \cdot \mathrm{swap}(0, 1) \in K[S_3]$ has coordinate
span equal to $\langle 1, \alpha \rangle_F$. -/
theorem pairEntrySpan_s3_example (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (g : Fin 6 ≃ Equiv.Perm (Fin 3)) (α : K) :
    pairEntrySpan F g 1
      (1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α) =
      Submodule.span F ({1, α} : Set K) := by
  classical
  rw [pairEntrySpan_eq_span_coeff]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (⟨σ, rfl⟩ | ⟨σ, rfl⟩)
    · rw [MonoidAlgebra.one_def]
      change Finsupp.single (1 : Equiv.Perm (Fin 3)) (1 : K) σ ∈ Submodule.span F {1, α}
      rw [Finsupp.single_apply]
      split_ifs
      · exact Submodule.subset_span (Set.mem_insert 1 {α})
      · exact Submodule.zero_mem _
    · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_add]
      change Finsupp.single (1 : Equiv.Perm (Fin 3)) (1 : K) σ +
          Finsupp.single (Equiv.swap (0 : Fin 3) 1) α σ ∈ Submodule.span F {1, α}
      rw [Finsupp.single_apply, Finsupp.single_apply]
      have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
      by_cases h1 : (1 : Equiv.Perm (Fin 3)) = σ
      · have h2 : Equiv.swap (0 : Fin 3) 1 ≠ σ := fun h ↦ hne (h1.trans h.symm)
        simp only [h1, h2, ↓reduceIte, add_zero]
        exact Submodule.subset_span (Set.mem_insert 1 {α})
      · simp only [h1, ↓reduceIte, zero_add]
        split_ifs
        · exact Submodule.subset_span (Set.mem_insert_of_mem 1 rfl)
        · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · refine Submodule.subset_span (Or.inl ⟨1, ?_⟩)
      simp [MonoidAlgebra.one_def]
    · refine Submodule.subset_span (Or.inr ⟨Equiv.swap 0 1, ?_⟩)
      simp [MonoidAlgebra.one_def]

/-- Non-degenerate intended-domain inhabitation on the non-abelian group
$G = S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, 3)$ of order $n = 6$: for any field extension
$K / F$ with $\alpha \in K \setminus F$, the elements $h_1 = 1$ and
$h_2 = 1 + \alpha \cdot \mathrm{swap}(0, 1)$ in $K[S_3]$ jointly satisfy `IsROLLOSecretKey`,
`IsLeftIdealLRPCCodeFin`, and `IsLRPCCode` with parameters $(\lambda = 2, K = 6, N = 12)$. -/
theorem isLRPCCode_s3_example (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (g : Fin 6 ≃ Equiv.Perm (Fin 3)) {α : K}
    (hα : α ∉ Set.range (algebraMap F K)) :
    let h₁ : MonoidAlgebra K (Equiv.Perm (Fin 3)) := 1
    let h₂ : MonoidAlgebra K (Equiv.Perm (Fin 3)) :=
      1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α
    let F_sub : Submodule F K := Submodule.span F ({1, α} : Set K)
    IsROLLOSecretKey F g F_sub 2
      ((psiLinearEquiv K g).symm h₁) ((psiLinearEquiv K g).symm h₂) ∧
    IsLeftIdealLRPCCodeFin F g F_sub 2 (leftIdealCodeFin g h₁ h₂) ∧
    IsLRPCCode F 2 6 12 (leftIdealCodeFin g h₁ h₂) := by
  dsimp only
  have hspan := pairEntrySpan_s3_example F g α
  have hdim := finrank_span_one_pair_of_not_mem_range_algebraMap hα
  have hsk : IsROLLOSecretKey F g (Submodule.span F ({1, α} : Set K)) 2
      ((psiLinearEquiv K g).symm 1)
      ((psiLinearEquiv K g).symm (1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α)) := by
    rw [isROLLOSecretKey_iff]
    refine ⟨hdim, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [← hspan, pairEntrySpan_eq_span_union]
      exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    · intro i
      rw [← hspan, pairEntrySpan_eq_span_union]
      exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    · simpa using hspan
    · simp
  have hlid : IsLeftIdealLRPCCodeFin F g (Submodule.span F ({1, α} : Set K)) 2
      (leftIdealCodeFin g 1 (1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α)) := by
    rw [isLeftIdealLRPCCodeFin_iff, leftIdealCodeFin_def]
    exact ⟨hdim, 1, 1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α, hspan,
      Or.inl isUnit_one, Matrix.isParityCheckMatrix_checkedBy _⟩
  exact ⟨hsk, hlid, hlid.isLRPCCode⟩

/-- Local primality instance for `2`, equipping `ZMod 2`, `GaloisField 2 2`, and `GaloisField 2 3`
with field structures. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private def normalizedS3Ordering : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  let g₀ : Fin 6 ≃ Equiv.Perm (Fin 3) :=
    (finCongr (by decide : 6 = Fintype.card (Equiv.Perm (Fin 3)))).trans
      (Fintype.equivFin (Equiv.Perm (Fin 3))).symm
  (Equiv.swap (0 : Fin 6) (g₀.symm 1)).trans g₀

private theorem normalizedS3Ordering_zero : normalizedS3Ordering 0 = 1 := by
  dsimp only [normalizedS3Ordering]
  simp

private theorem exists_mem_galoisField_not_mem_range (m : ℕ) (hm : 2 ≤ m) :
    ∃ α : GaloisField 2 m, α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 m)) := by
  by_contra h
  push Not at h
  have hle : (⊤ : Submodule (ZMod 2) (GaloisField 2 m)) ≤
      LinearMap.range (Algebra.linearMap (ZMod 2) (GaloisField 2 m)) := by
    intro x _
    obtain ⟨c, rfl⟩ := h x
    exact ⟨c, rfl⟩
  have hdim_top : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 m)) = m := by
    rw [finrank_top, GaloisField.finrank 2 (by omega)]
  have hdim_range : Module.finrank (ZMod 2)
      (LinearMap.range (Algebra.linearMap (ZMod 2) (GaloisField 2 m))) ≤ 1 := by
    calc
      Module.finrank (ZMod 2) (LinearMap.range (Algebra.linearMap (ZMod 2) (GaloisField 2 m)))
          ≤ Module.finrank (ZMod 2) (ZMod 2) := LinearMap.finrank_range_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  have hle_dim := Submodule.finrank_mono hle
  omega

/-- The finite field $\mathbb{F}_4 = \mathrm{GaloisField}\, 2\, 2$ has dimension $2$ over
$\mathbb{F}_2 = \mathrm{ZMod}\, 2$, so there exists $\alpha \in \mathbb{F}_4 \setminus
\mathbb{F}_2$. -/
theorem exists_mem_galoisField_two_two_not_mem_range :
    ∃ α : GaloisField 2 2, α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) :=
  exists_mem_galoisField_not_mem_range 2 (by decide)

/-- Concrete non-vacuity witness over $\mathbb{F}_4 / \mathbb{F}_2$ and the non-cyclic, non-abelian
group $G = S_3$ ($n = 6$) with normalized ordering $g(0) = 1_{S_3}$: jointly inhabits
`IsROLLOSecretKey`, `IsLeftIdealLRPCCodeFin`, `IsLRPCCode` with parameters $(2, 6, 12)$,
`IsROLLOError` with $r = 2$, and syndrome containment in `E_sub * F_sub`. -/
theorem exists_rollo_s3_gf4_witness :
    ∃ (g : Fin 6 ≃ Equiv.Perm (Fin 3))
      (F_sub E_sub : Submodule (ZMod 2) (GaloisField 2 2))
      (x y e₁ e₂ : Fin 6 → GaloisField 2 2)
      (hx : IsUnit (psiLinearEquiv (GaloisField 2 2) g x)),
      g 0 = 1 ∧
      IsROLLOSecretKey (ZMod 2) g F_sub 2 x y ∧
      IsLeftIdealLRPCCodeFin (ZMod 2) g F_sub 2
        (leftIdealCodeFin g (psiLinearEquiv (GaloisField 2 2) g x)
          (psiLinearEquiv (GaloisField 2 2) g y)) ∧
      IsLRPCCode (ZMod 2) 2 6 12
        (leftIdealCodeFin g (psiLinearEquiv (GaloisField 2 2) g x)
          (psiLinearEquiv (GaloisField 2 2) g y)) ∧
      IsROLLOError (ZMod 2) E_sub 2 e₁ e₂ ∧
      ∀ z : Equiv.Perm (Fin 3),
        (rolloDecapSyndrome g
          (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x).coeff z ∈
            E_sub * F_sub := by
  obtain ⟨α, hα⟩ := exists_mem_galoisField_two_two_not_mem_range
  let g : Fin 6 ≃ Equiv.Perm (Fin 3) := normalizedS3Ordering
  let h₁ : MonoidAlgebra (GaloisField 2 2) (Equiv.Perm (Fin 3)) := 1
  let h₂ : MonoidAlgebra (GaloisField 2 2) (Equiv.Perm (Fin 3)) :=
    1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α
  let x : Fin 6 → GaloisField 2 2 := (psiLinearEquiv (GaloisField 2 2) g).symm h₁
  let y : Fin 6 → GaloisField 2 2 := (psiLinearEquiv (GaloisField 2 2) g).symm h₂
  let F_sub : Submodule (ZMod 2) (GaloisField 2 2) := Submodule.span (ZMod 2) ({1, α} : Set _)
  have hex := isLRPCCode_s3_example (ZMod 2) g hα
  have hx : IsUnit (psiLinearEquiv (GaloisField 2 2) g x) := by
    simp [x, h₁]
  rcases hex with ⟨hsk, hlid, hlrpc⟩
  have hsk_unfold := (isROLLOSecretKey_iff (ZMod 2) g F_sub 2 x y).mp hsk
  rcases hsk_unfold with ⟨hdim, hx_mem, hy_mem, _, _⟩
  have hspan_y : RankMetric.colSupport (ZMod 2) (GaloisField 2 2) y = F_sub := by
    dsimp only [F_sub]
    rw [← pairEntrySpan_s3_example (ZMod 2) g α, pairEntrySpan_def]
    apply le_antisymm
    · exact le_sup_right
    · refine sup_le ?_ le_rfl
      rw [RankMetric.colSupport_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [psiLinearEquiv_symm_apply, MonoidAlgebra.one_def]
      change Finsupp.single (1 : Equiv.Perm (Fin 3)) (1 : GaloisField 2 2) (g i) ∈
        RankMetric.colSupport (ZMod 2) (GaloisField 2 2) y
      classical
      rw [Finsupp.single_apply]
      split_ifs with hσ
      · have h1y : (y (g.symm 1) : GaloisField 2 2) = 1 := by
          have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
          simp [y, h₂, MonoidAlgebra.one_def, hne]
        rw [← h1y, RankMetric.colSupport_def]
        exact Submodule.subset_span ⟨g.symm 1, rfl⟩
      · exact Submodule.zero_mem _
  have herr : IsROLLOError (ZMod 2) F_sub 2 y y :=
    (isROLLOError_iff (ZMod 2) F_sub 2 y y).mpr ⟨hdim, hspan_y, hspan_y⟩
  refine ⟨g, F_sub, F_sub, x, y, y, y, hx, normalizedS3Ordering_zero, hsk, ?_, ?_, herr, ?_⟩
  · simpa [x, y] using hlid
  · simpa [x, y] using hlrpc
  · intro z
    exact rolloDecapSyndrome_coeff_mem_mul (ZMod 2) g hx_mem hy_mem hy_mem hy_mem hx z

private theorem linearIndependent_one_sq_galoisField_two_three
    {α : GaloisField 2 3}
    (hα : α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 3))) :
    LinearIndependent (ZMod 2) ![(1 : GaloisField 2 3), α, α ^ 2] := by
  classical
  have hα0 : α ≠ 0 := fun h ↦ hα ⟨0, by simp [h]⟩
  have hα1 : α ≠ 1 := fun h ↦ hα ⟨1, by simp [h]⟩
  have hchar : (1 : GaloisField 2 3) + 1 = 0 := by
    have h := map_add (algebraMap (ZMod 2) (GaloisField 2 3)) 1 1
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simpa [h2] using h.symm
  have hpow7 : α ^ 7 = 1 := by
    cases nonempty_fintype (GaloisField 2 3)
    have hcard : Fintype.card (GaloisField 2 3)ˣ = 7 := by
      have hcardK : Fintype.card (GaloisField 2 3) = 8 := by
        simpa using GaloisField.card 2 3 (by decide)
      rw [Fintype.card_units, hcardK]
    have hu := pow_card_eq_one (x := Units.mk0 α hα0)
    rw [hcard] at hu
    simpa using congrArg Units.val hu
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • (1 : GaloisField 2 3) + c 1 • α + c 2 • α ^ 2 = 0 at hc
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    rcases hz2 (c 0) with hc0 | hc0 <;>
      rcases hz2 (c 1) with hc1 | hc1 <;>
      rcases hz2 (c 2) with hc2 | hc2
    · exact ⟨hc0, hc1, hc2⟩
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add] at hc
      rw [sq, mul_self_eq_zero] at hc
      exact absurd hc hα0
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add, add_zero] at hc
      exact absurd hc hα0
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add] at hc
      have hfac : α * (1 + α) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hα0
      · exact absurd (by linear_combination h - hchar : α = 1) hα1
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hc
      exact absurd hc one_ne_zero
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hc
      have hsq : (1 + α) ^ 2 = 0 := by linear_combination hc + α * hchar
      rw [sq, mul_self_eq_zero] at hsq
      exact absurd (by linear_combination hsq - hchar : α = 1) hα1
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hc
      exact absurd (by linear_combination hc - hchar : α = 1) hα1
    · simp only [hc0, hc1, hc2, one_smul] at hc
      have hpow3 : α ^ 3 = 1 := by linear_combination (α - 1) * hc
      have hα_eq : α = 1 := by
        calc
          α = α * (α ^ 3) ^ 2 := by rw [hpow3, one_pow, mul_one]
          _ = α ^ 7 := by ring
          _ = 1 := hpow7
      exact absurd hα_eq hα1
  intro i
  fin_cases i
  · exact h0.1
  · exact h0.2.1
  · exact h0.2.2

/-- Concrete end-to-end ROLLO-I + RSR recovery witness over $\mathbb{F}_8 / \mathbb{F}_2$
(`GaloisField 2 3`) and the non-cyclic, non-abelian group $G = S_3$ ($n = 6$) with normalized
ordering $g(0) = 1_{S_3}$: jointly inhabits `IsROLLOSecretKey`, `IsLeftIdealLRPCCodeFin`,
`IsLRPCCode` with parameters $(2, 6, 12)$, `IsROLLOError` with $r = 1$, and concrete algebraic
RSR key recovery `rsrSubspace (ZMod 2) b (Ψ⁻¹ (rolloDecapSyndrome ...)) = E_sub`. -/
theorem exists_rollo_s3_gf8_rsr_witness :
    ∃ (g : Fin 6 ≃ Equiv.Perm (Fin 3))
      (F_sub E_sub : Submodule (ZMod 2) (GaloisField 2 3))
      (b : Module.Basis (Fin 2) (ZMod 2) F_sub)
      (x y e₁ e₂ : Fin 6 → GaloisField 2 3)
      (hx : IsUnit (psiLinearEquiv (GaloisField 2 3) g x)),
      g 0 = 1 ∧
      IsROLLOSecretKey (ZMod 2) g F_sub 2 x y ∧
      IsLeftIdealLRPCCodeFin (ZMod 2) g F_sub 2
        (leftIdealCodeFin g (psiLinearEquiv (GaloisField 2 3) g x)
          (psiLinearEquiv (GaloisField 2 3) g y)) ∧
      IsLRPCCode (ZMod 2) 2 6 12
        (leftIdealCodeFin g (psiLinearEquiv (GaloisField 2 3) g x)
          (psiLinearEquiv (GaloisField 2 3) g y)) ∧
      IsROLLOError (ZMod 2) E_sub 1 e₁ e₂ ∧
      rsrSubspace (ZMod 2) b
        ((psiLinearEquiv (GaloisField 2 3) g).symm
          (rolloDecapSyndrome g
            (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x)) = E_sub := by
  classical
  obtain ⟨α, hα⟩ := exists_mem_galoisField_not_mem_range 3 (by decide)
  let K := GaloisField 2 3
  let g : Fin 6 ≃ Equiv.Perm (Fin 3) := normalizedS3Ordering
  let h₁ : MonoidAlgebra K (Equiv.Perm (Fin 3)) := 1
  let h₂ : MonoidAlgebra K (Equiv.Perm (Fin 3)) :=
    1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α
  let x : Fin 6 → K := (psiLinearEquiv K g).symm h₁
  let y : Fin 6 → K := (psiLinearEquiv K g).symm h₂
  let F_sub : Submodule (ZMod 2) K := Submodule.span (ZMod 2) ({1, α} : Set K)
  let E_sub : Submodule (ZMod 2) K := Submodule.span (ZMod 2) ({1} : Set K)
  have hrange_pair : Set.range ![(1 : K), α] = ({1, α} : Set K) := by
    ext z; simp [or_comm]
  have hli_pair : LinearIndependent (ZMod 2) ![(1 : K), α] :=
    linearIndependent_one_pair_of_not_mem_range_algebraMap hα
  let b : Module.Basis (Fin 2) (ZMod 2) F_sub :=
    (Module.Basis.span hli_pair).map (LinearEquiv.ofEq _ _ (by rw [hrange_pair]))
  have hb0 : (b 0 : K) = 1 := by
    change ((Module.Basis.span hli_pair 0 : Submodule.span (ZMod 2) (Set.range ![(1 : K), α])) : K)
      = 1
    rw [Module.Basis.span_apply]; rfl
  have hb1 : (b 1 : K) = α := by
    change ((Module.Basis.span hli_pair 1 : Submodule.span (ZMod 2) (Set.range ![(1 : K), α])) : K)
      = α
    rw [Module.Basis.span_apply]; rfl
  let a₁ : MonoidAlgebra K (Equiv.Perm (Fin 3)) :=
    1 + MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1
  let e₁ : Fin 6 → K := (psiLinearEquiv K g).symm a₁
  let e₂ : Fin 6 → K := (psiLinearEquiv K g).symm 1
  have hx : IsUnit (psiLinearEquiv K g x) := by simp [x, h₁]
  obtain ⟨hsk, hlid, hlrpc⟩ := isLRPCCode_s3_example (ZMod 2) g hα
  have hdimE : Module.finrank (ZMod 2) E_sub = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)
  have he₁_span : RankMetric.colSupport (ZMod 2) K e₁ = E_sub := by
    rw [RankMetric.colSupport_def, range_psiLinearEquiv_symm_eq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      dsimp only [a₁]
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_add]
      change Finsupp.single (1 : Equiv.Perm (Fin 3)) (1 : K) σ +
          Finsupp.single (Equiv.swap (1 : Fin 3) 2) (1 : K) σ ∈ E_sub
      rw [Finsupp.single_apply, Finsupp.single_apply]
      have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
      by_cases h1 : (1 : Equiv.Perm (Fin 3)) = σ
      · have h2 : Equiv.swap (1 : Fin 3) 2 ≠ σ := fun h ↦ hne (h1.trans h.symm)
        simp only [h1, h2, ↓reduceIte, add_zero]
        exact Submodule.subset_span rfl
      · simp only [h1, ↓reduceIte, zero_add]
        split_ifs
        · exact Submodule.subset_span rfl
        · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ rfl
      refine Submodule.subset_span ⟨1, ?_⟩
      have hne : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
      simp [a₁, MonoidAlgebra.one_def, hne]
  have he₂_span : RankMetric.colSupport (ZMod 2) K e₂ = E_sub := by
    rw [RankMetric.colSupport_def, range_psiLinearEquiv_symm_eq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      rw [MonoidAlgebra.one_def]
      change Finsupp.single (1 : Equiv.Perm (Fin 3)) (1 : K) σ ∈ E_sub
      rw [Finsupp.single_apply]
      split_ifs
      · exact Submodule.subset_span rfl
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ rfl
      exact Submodule.subset_span ⟨1, by simp [MonoidAlgebra.one_def]⟩
  have herr : IsROLLOError (ZMod 2) E_sub 1 e₁ e₂ :=
    (isROLLOError_iff (ZMod 2) E_sub 1 e₁ e₂).mpr ⟨hdimE, he₁_span, he₂_span⟩
  have hEF : E_sub * F_sub = F_sub := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro a ha b hb
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      rw [smul_mul_assoc, one_mul]
      exact F_sub.smul_mem c hb
    · intro b hb
      rw [← one_mul b]
      exact Submodule.mul_mem_mul (Submodule.subset_span rfl) hb
  have hchar : (1 : MonoidAlgebra K (Equiv.Perm (Fin 3))) + 1 = 0 := by
    have h11 : (1 : K) + 1 = 0 := by
      have h := map_add (algebraMap (ZMod 2) K) 1 1
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [h2] using h.symm
    ext σ
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, MonoidAlgebra.one_def]
    change Finsupp.single (1 : Equiv.Perm (Fin 3)) (1 : K) σ +
        Finsupp.single (1 : Equiv.Perm (Fin 3)) (1 : K) σ = 0
    rw [Finsupp.single_apply]
    split_ifs
    · exact h11
    · exact add_zero 0
  have hsyn_eq :
      rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x =
        MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K) +
          MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α := by
    rw [rolloDecapSyndrome_eq]
    simp only [x, y, e₁, e₂, LinearEquiv.apply_symm_apply, h₁, h₂, a₁, mul_one, one_mul]
    calc
      (1 + MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K)) +
          (1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α)
          = ((1 : MonoidAlgebra K (Equiv.Perm (Fin 3))) + 1) +
              (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K) +
                MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α) := by abel
      _ = MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K) +
            MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) α := by rw [hchar, zero_add]
  have hsat : RankMetric.colSupport (ZMod 2) K
      ((psiLinearEquiv K g).symm
        (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x)) =
      E_sub * F_sub := by
    rw [hsyn_eq, hEF, RankMetric.colSupport_def, range_psiLinearEquiv_symm_eq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      rw [MonoidAlgebra.coeff_add]
      change Finsupp.single (Equiv.swap (1 : Fin 3) 2) (1 : K) σ +
          Finsupp.single (Equiv.swap (0 : Fin 3) 1) α σ ∈ F_sub
      rw [Finsupp.single_apply, Finsupp.single_apply]
      have hne : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1 := by decide
      by_cases h1 : Equiv.swap (1 : Fin 3) 2 = σ
      · have h2 : Equiv.swap (0 : Fin 3) 1 ≠ σ := fun h ↦ hne (h1.trans h.symm)
        simp only [h1, h2, ↓reduceIte, add_zero]
        exact Submodule.subset_span (Set.mem_insert 1 {α})
      · simp only [h1, ↓reduceIte, zero_add]
        split_ifs
        · exact Submodule.subset_span (Set.mem_insert_of_mem 1 rfl)
        · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · refine Submodule.subset_span ⟨Equiv.swap 1 2, ?_⟩
        have hne : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 := by decide
        simp [hne]
      · refine Submodule.subset_span ⟨Equiv.swap 0 1, ?_⟩
        have hne : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1 := by decide
        simp [hne]
  have huniq : ∀ z : K, (∀ j : Fin 2, (b j : K) * z ∈ E_sub * F_sub) → z ∈ E_sub := by
    intro z hz
    have hz0 : z ∈ F_sub := by
      have h0 := hz 0
      rw [hb0, one_mul, hEF] at h0
      exact h0
    have hz1 : α * z ∈ F_sub := by
      have h1 := hz 1
      rw [hb1, hEF] at h1
      exact h1
    rw [Submodule.mem_span_pair] at hz0 hz1
    rcases hz0 with ⟨c₀, c₁, hc⟩
    rcases hz1 with ⟨d₀, d₁, hd⟩
    have hli3 := linearIndependent_one_sq_galoisField_two_three hα
    rw [Fintype.linearIndependent_iff] at hli3
    have hcomb : ∑ i : Fin 3, ![d₀, d₁ - c₀, -c₁] i • ![(1 : K), α, α ^ 2] i = 0 := by
      rw [Fin.sum_univ_three]
      change d₀ • (1 : K) + (d₁ - c₀) • α + (-c₁) • α ^ 2 = 0
      simp only [Algebra.smul_def, map_sub, map_neg]
      have hc' : algebraMap (ZMod 2) K c₀ * 1 + algebraMap (ZMod 2) K c₁ * α = z := by
        simpa [Algebra.smul_def] using hc
      have hd' : algebraMap (ZMod 2) K d₀ * 1 + algebraMap (ZMod 2) K d₁ * α = α * z := by
        simpa [Algebra.smul_def] using hd
      linear_combination hd' - α * hc'
    have hc1_zero : c₁ = 0 := by
      have h2 := hli3 ![d₀, d₁ - c₀, -c₁] hcomb 2
      change -c₁ = 0 at h2
      exact neg_eq_zero.mp h2
    rw [hc1_zero, zero_smul, add_zero] at hc
    rw [← hc]
    exact Submodule.smul_mem E_sub c₀ (Submodule.subset_span rfl)
  have hx_eq : psiLinearEquiv (GaloisField 2 3) g x = h₁ :=
    (psiLinearEquiv (GaloisField 2 3) g).apply_symm_apply h₁
  have hy_eq : psiLinearEquiv (GaloisField 2 3) g y = h₂ :=
    (psiLinearEquiv (GaloisField 2 3) g).apply_symm_apply h₂
  refine ⟨g, F_sub, E_sub, b, x, y, e₁, e₂, hx, normalizedS3Ordering_zero, hsk, ?_, ?_, herr, ?_⟩
  · rw [hx_eq, hy_eq]; exact hlid
  · rw [hx_eq, hy_eq]; exact hlrpc
  · exact rolloDecap_rsrSubspace_eq (ZMod 2) g b x y hx e₁ e₂ hsat huniq

end Papers.arxiv_2210_11774
