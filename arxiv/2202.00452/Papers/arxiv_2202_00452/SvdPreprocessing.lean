module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Ide, Masayuki Ohzeki, "Sparse Signal
   Reconstruction with QUBO Formulation in l0-regularized Linear Regression", arXiv:2202.00452,
   https://arxiv.org/abs/2202.00452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2202_00452.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# SVD Preprocessing Row-Support Invariance for Multiple Observations (Section II.C)

This module formalizes the SVD preprocessing step and row-support properties from Section II.C
(lines 143 and 151) of Naoki Ide and Masayuki Ohzeki, *"Sparse Signal Reconstruction with QUBO
Formulation in $l_0$-regularized Linear Regression"* (`arXiv:2202.00452`), under standard Lean
axioms, reusing `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`:

* **Row-support dominance (line 151)**: `rowL2L0Norm_le_vecL0_of_support_subset`, proving
  $\|l_2(Z)\|_0 \le \|\zeta\|_0$ whenever every column of $Z$ is supported inside
  $\mathrm{supp}(\zeta)$.
* **Unscaled SVD projection invariance (line 143)**: `svd_preprocess_preserves_rowSupport`,
  proving that for $X = A Z$ and $A$ injective on $\mathrm{rowSupp}(Z)$, projecting onto the
  first $L \ge \mathrm{rank}(X)$ right singular vectors ($X_{SV} = X V_L$, $Z_{SV} = Z V_L$)
  satisfies $A Z_{SV} = X_{SV}$ and preserves exact row support.
* **Left-singular-vector reduction invariance (line 143)**:
  `svd_leftSingularVectors_preserves_rowSupport`, proving that for $L = \mathrm{rank}(X)$ and
  $X_L = U_L = (u_1, \dots, u_L)$, the transformed signal matrix $Z_L = Z V_L \Sigma_L^{-1}$
  satisfies $A Z_L = X_L$, $\mathrm{rowSupp}(Z_L) = \mathrm{rowSupp}(Z)$, and
  $\|l_2(Z_L)\|_0 = \|l_2(Z)\|_0$.
* **Non-degenerate witness**: `svdPreprocess_witness` on a $2 \times 3$ underdetermined system.
-/

public section

namespace Papers.arxiv_2202_00452

section SvdAndRowSupport

/-- **Row-support dominance (Section II.C, line 151)**: if every column of
$Z \in \mathbb{k}^{M \times L}$ has its nonzero positions contained in the nonzero positions of
$\zeta \in \mathbb{k}^M$, then $\|l_2(Z)\|_0 \le \|\zeta\|_0$. -/
theorem rowL2L0Norm_le_vecL0_of_support_subset {M L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z : Matrix (Fin M) (Fin L) 𝕜) (ζ : Fin M → 𝕜)
    (hsupp : ∀ (i : Fin M) (l : Fin L), ζ i = 0 → Z i l = 0) :
    rowL2L0Norm Z ≤ vecL0 ζ := by
  classical
  rw [rowL2L0Norm_eq_card_rowSupport, vecL0_eq_card]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [mem_rowSupport_iff] at hi
  obtain ⟨l, hl⟩ := hi
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ i, fun hζ ↦ hl (hsupp i l hζ)⟩

/-- Extract the leftmost $L$ columns of an $m \times n$ matrix ($L \le n$). -/
def firstCols {m n : ℕ} {𝕜 : Type*} (U : Matrix (Fin m) (Fin n) 𝕜) (L : ℕ) (hL : L ≤ n) :
    Matrix (Fin m) (Fin L) 𝕜 :=
  Matrix.of fun i l ↦ U i ⟨l.1, by omega⟩

/-- Entrywise evaluation of `firstCols`. -/
lemma firstCols_apply {m n : ℕ} {𝕜 : Type*} (U : Matrix (Fin m) (Fin n) 𝕜) (L : ℕ) (hL : L ≤ n)
    (i : Fin m) (l : Fin L) :
    firstCols U L hL i l = U i ⟨l.1, by omega⟩ := by rfl

/-- Diagonal matrix of inverse ordered singular values $\Sigma_L^{-1} =
\mathrm{diag}(\sigma_1^{-1}, \dots, \sigma_L^{-1})$ for $L \le \min(N, S)$. -/
noncomputable def svdInvDiag {N S : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix (Fin N) (Fin S) 𝕜) (L : ℕ) (hL : L ≤ min N S) :
    Matrix (Fin L) (Fin L) 𝕜 :=
  Matrix.diagonal fun l : Fin L ↦ ((Matrix.OrderedSVD.singVal X ⟨l.1, by omega⟩)⁻¹ : 𝕜)

/-- Right multiplication by any matrix never enlarges the row support. -/
lemma rowSupport_mul_subset {M S L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z : Matrix (Fin M) (Fin S) 𝕜) (R : Matrix (Fin S) (Fin L) 𝕜) :
    rowSupport (Z * R) ⊆ rowSupport Z := by
  intro i hi
  rw [mem_rowSupport_iff] at hi ⊢
  obtain ⟨l, hl⟩ := hi
  by_contra hall
  push Not at hall
  apply hl
  simp only [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [hall s, zero_mul]

private lemma unitary_conjTranspose_mul_firstCols {S L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (V : Matrix.unitaryGroup (Fin S) 𝕜) (hLS : L ≤ S) (k : Fin S) (l : Fin L) :
    ((V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose *
        firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS) k l =
      if k.1 = l.1 then 1 else 0 := by
  have hunit : (V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose *
      (V : Matrix (Fin S) (Fin S) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have hent := congr_fun (congr_fun hunit k) ⟨l.1, by omega⟩
  have hmul :
      ((V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose *
        firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS) k l =
      ((V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose *
        (V : Matrix (Fin S) (Fin S) 𝕜)) k ⟨l.1, by omega⟩ := by
    simp only [Matrix.mul_apply, firstCols_apply]
  rw [hmul, hent, Matrix.one_apply]
  by_cases hkl : k.1 = l.1
  · have hfeq : k = ⟨l.1, by omega⟩ := Fin.ext hkl
    simp [hfeq]
  · have hfne : k ≠ ⟨l.1, by omega⟩ := fun h ↦ hkl (congrArg Fin.val h)
    simp [hkl, hfne]

private lemma svd_mul_one_sub_proj_eq_zero {N S L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix (Fin N) (Fin S) 𝕜) (U : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : Matrix.unitaryGroup (Fin S) 𝕜)
    (hsvd : X = (U : Matrix (Fin N) (Fin N) 𝕜) *
      Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal X k : 𝕜)) *
      (V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose)
    (hRank : X.rank ≤ L) (hLS : L ≤ S) :
    X * (1 - firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS *
      (firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS).conjTranspose) = 0 := by
  let Vm : Matrix (Fin S) (Fin S) 𝕜 := V
  let VL := firstCols Vm L hLS
  have hcore :
      Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal X k : 𝕜)) *
        (Vm.conjTranspose * ((1 : Matrix (Fin S) (Fin S) 𝕜) - VL * VL.conjTranspose)) = 0 := by
    ext i s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkL : k.1 < L
    · have hright :
          (Vm.conjTranspose * ((1 : Matrix (Fin S) (Fin S) 𝕜) - VL * VL.conjTranspose)) k s =
            0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.sub_apply]
        have hVL : ((Vm.conjTranspose * VL) * VL.conjTranspose) k s = Vm.conjTranspose k s := by
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single ⟨k.1, hkL⟩]
          · rw [unitary_conjTranspose_mul_firstCols V hLS k ⟨k.1, hkL⟩]
            simp [VL, Matrix.conjTranspose_apply, firstCols_apply]
          · intro l _ hne
            rw [unitary_conjTranspose_mul_firstCols V hLS k l]
            have hkneq : k.1 ≠ l.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [hkneq]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        rw [hVL, sub_self]
      rw [hright, mul_zero]
    · have hleft :
          Matrix.OrderedSVD.rectDiag N S (fun r ↦ (Matrix.OrderedSVD.singVal X r : 𝕜)) i k = 0 := by
        by_cases hik : i.1 = k.1
        · rw [Matrix.OrderedSVD.rectDiag_apply_of_eq N S _ hik]
          have hrk : X.rank ≤ (⟨i.1, Nat.lt_min.mpr ⟨i.2, hik ▸ k.2⟩⟩ : Fin (min N S)).1 := by
            simp only; omega
          have hzero := (Matrix.OrderedSVD.singVal_eq_zero_iff_rank_le X
            ⟨i.1, Nat.lt_min.mpr ⟨i.2, hik ▸ k.2⟩⟩).mpr hrk
          simp [hzero]
        · exact Matrix.OrderedSVD.rectDiag_apply_of_ne N S _ hik
      rw [hleft, zero_mul]
  conv_lhs => rw [hsvd]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hcore, Matrix.mul_zero]

private lemma svd_mul_firstCols_mul_invDiag {N S L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix (Fin N) (Fin S) 𝕜) (U : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : Matrix.unitaryGroup (Fin S) 𝕜)
    (hsvd : X = (U : Matrix (Fin N) (Fin N) 𝕜) *
      Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal X k : 𝕜)) *
      (V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose)
    (hRank : L = X.rank) (hLN : L ≤ N) (hLS : L ≤ S) :
    X * firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS *
      svdInvDiag X L (le_min hLN hLS) =
      firstCols (U : Matrix (Fin N) (Fin N) 𝕜) L hLN := by
  let Um : Matrix (Fin N) (Fin N) 𝕜 := U
  let Vm : Matrix (Fin S) (Fin S) 𝕜 := V
  let VL := firstCols Vm L hLS
  have hmid :
      Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal X k : 𝕜)) *
        (Vm.conjTranspose * VL) * svdInvDiag X L (le_min hLN hLS) =
      Matrix.of fun (i : Fin N) (l : Fin L) ↦ if i.1 = l.1 then (1 : 𝕜) else 0 := by
    ext i l
    rw [svdInvDiag, Matrix.mul_diagonal, Matrix.of_apply, Matrix.mul_apply]
    have hsum : ∑ k : Fin S,
        Matrix.OrderedSVD.rectDiag N S (fun r ↦ (Matrix.OrderedSVD.singVal X r : 𝕜)) i k *
          (Vm.conjTranspose * VL) k l =
        if i.1 = l.1 then (Matrix.OrderedSVD.singVal X ⟨l.1, by omega⟩ : 𝕜) else 0 := by
      rw [Finset.sum_eq_single ⟨l.1, by omega⟩]
      · rw [unitary_conjTranspose_mul_firstCols V hLS ⟨l.1, by omega⟩ l]
        simp only [↓reduceIte, mul_one]
        by_cases hil : i.1 = l.1
        · rw [Matrix.OrderedSVD.rectDiag_apply_of_eq N S _ hil]
          simp only [hil, ↓reduceIte]
        · rw [Matrix.OrderedSVD.rectDiag_apply_of_ne N S _ hil]
          simp [hil]
      · intro k _ hne
        rw [unitary_conjTranspose_mul_firstCols V hLS k l]
        have hkneq : k.1 ≠ l.1 := fun h ↦ hne (Fin.ext h)
        simp [hkneq]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsum]
    split_ifs with hil
    · have hpos : 0 < Matrix.OrderedSVD.singVal X ⟨l.1, by omega⟩ :=
        (Matrix.OrderedSVD.singVal_pos_iff_lt_rank X ⟨l.1, by omega⟩).mpr (by simp; omega)
      have hne0 : (Matrix.OrderedSVD.singVal X ⟨l.1, by omega⟩ : 𝕜) ≠ 0 := by
        exact_mod_cast ne_of_gt hpos
      exact mul_inv_cancel₀ hne0
    · simp
  have hstep : X * VL =
      Um * (Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal X k : 𝕜)) *
        (Vm.conjTranspose * VL)) := by
    conv_lhs => rw [hsvd]
    simp only [Matrix.mul_assoc]
    rfl
  calc
    X * VL * svdInvDiag X L (le_min hLN hLS)
      = Um * (Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal X k : 𝕜)) *
          (Vm.conjTranspose * VL) * svdInvDiag X L (le_min hLN hLS)) := by
          rw [hstep, Matrix.mul_assoc]
    _ = Um * Matrix.of (fun (i : Fin N) (l : Fin L) ↦ if i.1 = l.1 then (1 : 𝕜) else 0) := by
          rw [hmid]
    _ = firstCols Um L hLN := by
          ext i l
          rw [Matrix.mul_apply, firstCols_apply]
          rw [Finset.sum_eq_single ⟨l.1, by omega⟩]
          · simp
          · intro k _ hne
            have hkneq : k.1 ≠ l.1 := fun h ↦ hne (Fin.ext h)
            simp [hkneq]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot

/-- **SVD preprocessing row-support invariance (unscaled $X_{SV} = X V_L$, Section II.C,
line 143)**: when $X = A Z$ and $A$ is injective on $\mathrm{rowSupp}(Z)$, projecting $X$ and $Z$
onto the first $L \ge \mathrm{rank}(X)$ right singular vectors via `OrderedSVD` preserves both
the linear model $A Z_{SV} = X_{SV}$ and the exact row support
$\mathrm{rowSupp}(Z_{SV}) = \mathrm{rowSupp}(Z)$. -/
theorem svd_preprocess_preserves_rowSupport {N M S L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (Z : Matrix (Fin M) (Fin S) 𝕜)
    (hInj : ∀ v : Fin M → 𝕜, (∀ i, i ∉ rowSupport Z → v i = 0) → A.mulVec v = 0 → v = 0)
    (hRank : (A * Z).rank ≤ L) (hLS : L ≤ S) :
    ∃ (U : Matrix.unitaryGroup (Fin N) 𝕜) (V : Matrix.unitaryGroup (Fin S) 𝕜),
      A * Z = (U : Matrix (Fin N) (Fin N) 𝕜) *
        Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal (A * Z) k : 𝕜)) *
        (V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose ∧
      let VL := firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS
      let XSV := (A * Z) * VL
      let ZSV := Z * VL
      A * ZSV = XSV ∧ rowSupport ZSV = rowSupport Z ∧ rowL2L0Norm ZSV = rowL2L0Norm Z := by
  obtain ⟨U, V, hsvd⟩ := Matrix.OrderedSVD.exists_svd_factorization (A * Z)
  refine ⟨U, V, hsvd, ?_⟩
  let VL := firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS
  have hAZ : A * (Z * VL) = (A * Z) * VL := (Matrix.mul_assoc A Z VL).symm
  have hker : (A * Z) * (1 - VL * VL.conjTranspose) = 0 :=
    svd_mul_one_sub_proj_eq_zero (A * Z) U V hsvd hRank hLS
  have hZker : Z * (1 - VL * VL.conjTranspose) = 0 := by
    ext i s
    have hcol : (Z * (1 - VL * VL.conjTranspose)).col s = 0 := by
      apply hInj
      · intro r hr
        rw [Matrix.col_apply, Matrix.mul_apply]
        have hr0 : ∀ t : Fin S, Z r t = 0 := by
          rw [mem_rowSupport_iff] at hr
          push Not at hr
          exact hr
        exact Finset.sum_eq_zero fun t _ ↦ by rw [hr0 t, zero_mul]
      · ext n
        have h1 : A.mulVec ((Z * (1 - VL * VL.conjTranspose)).col s) n =
            ((A * Z) * ((1 : Matrix (Fin S) (Fin S) 𝕜) - VL * VL.conjTranspose)) n s := by
          rw [Matrix.mul_assoc]
          simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply]
        rw [h1, hker, Matrix.zero_apply, Pi.zero_apply]
    simpa [Matrix.col_apply] using congr_fun hcol i
  have hZeq : Z = (Z * VL) * VL.conjTranspose := by
    have h1 : Z - Z * (VL * VL.conjTranspose) = 0 := by
      simpa only [Matrix.mul_sub, Matrix.mul_one] using hZker
    rw [Matrix.mul_assoc]
    exact eq_of_sub_eq_zero h1
  have hsupp : rowSupport (Z * VL) = rowSupport Z := by
    refine Finset.Subset.antisymm (rowSupport_mul_subset Z VL) ?_
    conv_lhs => rw [hZeq]
    exact rowSupport_mul_subset (Z * VL) VL.conjTranspose
  refine ⟨hAZ, hsupp, ?_⟩
  rw [rowL2L0Norm_eq_card_rowSupport, rowL2L0Norm_eq_card_rowSupport, hsupp]

/-- **SVD left-singular-vector reduction row-support invariance ($X_L = (u_1 \dots u_L)$,
Section II.C, line 143)**: setting $L = \mathrm{rank}(A Z)$ and replacing $X = A Z$ by the
leftmost $L$ left singular vectors $X_L = U_L \in \mathbb{k}^{N \times L}$, the corresponding
matrix $Z_L = Z V_L \Sigma_L^{-1}$ satisfies $A Z_L = X_L$ and has the exact same nonzero row
positions as $Z$ ($\mathrm{rowSupp}(Z_L) = \mathrm{rowSupp}(Z)$ and
$\|l_2(Z_L)\|_0 = \|l_2(Z)\|_0$). -/
theorem svd_leftSingularVectors_preserves_rowSupport {N M S : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (Z : Matrix (Fin M) (Fin S) 𝕜)
    (hInj : ∀ v : Fin M → 𝕜, (∀ i, i ∉ rowSupport Z → v i = 0) → A.mulVec v = 0 → v = 0) :
    let L := (A * Z).rank
    have hLN : L ≤ N := Matrix.rank_le_height (A * Z)
    have hLS : L ≤ S := Matrix.rank_le_width (A * Z)
    ∃ (U : Matrix.unitaryGroup (Fin N) 𝕜) (V : Matrix.unitaryGroup (Fin S) 𝕜),
      A * Z = (U : Matrix (Fin N) (Fin N) 𝕜) *
        Matrix.OrderedSVD.rectDiag N S (fun k ↦ (Matrix.OrderedSVD.singVal (A * Z) k : 𝕜)) *
        (V : Matrix (Fin S) (Fin S) 𝕜).conjTranspose ∧
      let XL := firstCols (U : Matrix (Fin N) (Fin N) 𝕜) L hLN
      let ZL := Z * firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS *
        svdInvDiag (A * Z) L (le_min hLN hLS)
      A * ZL = XL ∧ rowSupport ZL = rowSupport Z ∧ rowL2L0Norm ZL = rowL2L0Norm Z := by
  intro L hLN hLS
  obtain ⟨U, V, hsvd, hAZ, hsuppSV, _⟩ :=
    svd_preprocess_preserves_rowSupport A Z hInj le_rfl hLS
  refine ⟨U, V, hsvd, ?_⟩
  let VL := firstCols (V : Matrix (Fin S) (Fin S) 𝕜) L hLS
  let Dinv := svdInvDiag (A * Z) L (le_min hLN hLS)
  let D := Matrix.diagonal fun l : Fin L ↦
    (Matrix.OrderedSVD.singVal (A * Z) ⟨l.1, by omega⟩ : 𝕜)
  have hDD : Dinv * D = 1 := by
    ext l₁ l₂
    simp only [Dinv, D, svdInvDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with h
    · subst h
      have hpos : 0 < Matrix.OrderedSVD.singVal (A * Z) ⟨l₁.1, by omega⟩ :=
        (Matrix.OrderedSVD.singVal_pos_iff_lt_rank (A * Z) ⟨l₁.1, by omega⟩).mpr (by simp [L])
      have hne0 : (Matrix.OrderedSVD.singVal (A * Z) ⟨l₁.1, by omega⟩ : 𝕜) ≠ 0 := by
        exact_mod_cast ne_of_gt hpos
      exact inv_mul_cancel₀ hne0
    · rfl
  have hAXL : A * (Z * VL * Dinv) = firstCols (U : Matrix (Fin N) (Fin N) 𝕜) L hLN := by
    rw [← Matrix.mul_assoc, hAZ]
    exact svd_mul_firstCols_mul_invDiag (A * Z) U V hsvd rfl hLN hLS
  have hsuppL : rowSupport (Z * VL * Dinv) = rowSupport Z := by
    rw [← hsuppSV]
    refine Finset.Subset.antisymm (rowSupport_mul_subset (Z * VL) Dinv) ?_
    have hback : Z * VL = (Z * VL * Dinv) * D := by
      rw [Matrix.mul_assoc, hDD, Matrix.mul_one]
    conv_lhs => rw [hback]
    exact rowSupport_mul_subset (Z * VL * Dinv) D
  refine ⟨hAXL, hsuppL, ?_⟩
  rw [rowL2L0Norm_eq_card_rowSupport, rowL2L0Norm_eq_card_rowSupport, hsuppL]

/-- Non-degenerate witness for `svd_leftSingularVectors_preserves_rowSupport` on an underdetermined
$2 \times 3$ observation matrix $A$ and $3 \times 3$ sparse signal matrix $Z$ with 2 nonzero rows
and rank 2. -/
theorem svdPreprocess_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ),
      rowL2L0Norm Z = 2 ∧
      (∀ v : Fin 3 → ℝ, (∀ i, i ∉ rowSupport Z → v i = 0) → A.mulVec v = 0 → v = 0) ∧
      (A * Z).rank = 2 := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if j.1 = 2 then 1 else 0
  let Z : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i s ↦ if i.1 < 2 ∧ i.1 = s.1 then 1 else 0
  have hsupp : rowSupport Z = {0, 1} := by
    ext i
    rw [mem_rowSupport_iff]
    fin_cases i
    · constructor
      · intro _; simp
      · intro _; exact ⟨0, by simp [Z]⟩
    · constructor
      · intro _; simp
      · intro _; exact ⟨1, by simp [Z]⟩
    · simp [Z]
  have hr2 : rowL2L0Norm Z = 2 := by
    rw [rowL2L0Norm_eq_card_rowSupport, hsupp]
    decide
  have hInj : ∀ v : Fin 3 → ℝ, (∀ i, i ∉ rowSupport Z → v i = 0) → A.mulVec v = 0 → v = 0 := by
    intro v hv hAv
    have hv2 : v 2 = 0 := hv 2 (by rw [hsupp]; decide)
    have h0 := congr_fun hAv 0
    have h1 := congr_fun hAv 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv2] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hAZ : A * Z = Matrix.of fun (i : Fin 2) (s : Fin 3) ↦ if i.1 = s.1 then (1 : ℝ) else 0 := by
    ext i s
    fin_cases i <;> fin_cases s <;>
      simp [A, Z, Matrix.mul_apply, Fin.sum_univ_three]
  have hrank : (A * Z).rank = 2 := by
    have hle : (A * Z).rank ≤ 2 := Matrix.rank_le_height (A * Z)
    have hge : 2 ≤ (A * Z).rank := by
      have hmul : (A * Z) * (Matrix.of fun (s : Fin 3) (j : Fin 2) ↦
          if s.1 = j.1 then (1 : ℝ) else 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hAZ]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).rank ≤ (A * Z).rank := by
        rw [← hmul]
        exact Matrix.rank_mul_le_left _ _
      simpa using h1
    omega
  exact ⟨A, Z, hr2, hInj, hrank⟩

end SvdAndRowSupport

end Papers.arxiv_2202_00452
