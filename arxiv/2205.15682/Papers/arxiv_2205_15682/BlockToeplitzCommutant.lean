module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\lambda)$ over field extensions of $\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15682.CompanionJordanForm
public import Papers.arxiv_2205_15682.BlockDivDiff

import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Operator
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Block Upper-Triangular Toeplitz Form of Nonderogatory Solutions (Section 5)

This module formalizes Section 5 of Groenewald, Janse van Rensburg,
Ran, Theron, and van Straaten (`arXiv:2205.15682`): block upper-triangular Toeplitz matrices,
centralizers of companion-Jordan blocks, and Proposition 5.1 (`prop_formofX`,
).
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial

/-! ### Section 5: Block upper-triangular Toeplitz structure of nonderogatory solutions -/

section BlockUpperToeplitz

/-- The `(d * k) × (d * k)` block upper-triangular Toeplitz matrix indexed by `Fin d × Fin k`
with superdiagonal block sequence `X : Fin d → Matrix (Fin k) (Fin k) R`. -/
def upperToeplitzMatrix {d k : ℕ} {R : Type*} [Zero R]
    (X : Fin d → Matrix (Fin k) (Fin k) R) :
    Matrix (Fin d × Fin k) (Fin d × Fin k) R :=
  Matrix.of fun p q ↦ if h : p.1.val ≤ q.1.val then X ⟨q.1.val - p.1.val, by omega⟩ p.2 q.2 else 0

@[simp, grind =]
theorem upperToeplitzMatrix_apply {d k : ℕ} {R : Type*} [Zero R]
    (X : Fin d → Matrix (Fin k) (Fin k) R) (p q : Fin d × Fin k) :
    upperToeplitzMatrix X p q =
      if h : p.1.val ≤ q.1.val then X ⟨q.1.val - p.1.val, by omega⟩ p.2 q.2 else 0 := rfl

/-- The `(d * k) × (d * k)` block upper-triangular Toeplitz matrix reindexed to `Fin (d * k)`. -/
def upperToeplitzMatrixFin {d k : ℕ} {R : Type*} [Zero R]
    (X : Fin d → Matrix (Fin k) (Fin k) R) :
    Matrix (Fin (d * k)) (Fin (d * k)) R :=
  (upperToeplitzMatrix X).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional expansion of `upperToeplitzMatrixFin`. -/
theorem upperToeplitzMatrixFin_def {d k : ℕ} {R : Type*} [Zero R]
    (X : Fin d → Matrix (Fin k) (Fin k) R) :
    upperToeplitzMatrixFin X =
      (upperToeplitzMatrix X).reindex finProdFinEquiv finProdFinEquiv := rfl

/-- Predicate asserting that `Y : Matrix (Fin d × Fin k) (Fin d × Fin k) R` is block
upper-triangular Toeplitz. -/
def IsBlockUpperToeplitz {d k : ℕ} {R : Type*} [Zero R]
    (Y : Matrix (Fin d × Fin k) (Fin d × Fin k) R) : Prop :=
  ∃ X : Fin d → Matrix (Fin k) (Fin k) R, Y = upperToeplitzMatrix X

/-- Explicit entry-level characterization of `IsBlockUpperToeplitz`: zero strictly below the block
diagonal and constant along block superdiagonals. -/
theorem isBlockUpperToeplitz_iff {d k : ℕ} {R : Type*} [Zero R]
    (Y : Matrix (Fin d × Fin k) (Fin d × Fin k) R) :
    IsBlockUpperToeplitz Y ↔
      (∀ (i j : Fin d), j < i → ∀ (r c : Fin k), Y (i, r) (j, c) = 0) ∧
      (∀ (i j : Fin d) (hi : i.val + 1 < d) (hj : j.val + 1 < d) (r c : Fin k),
        Y (⟨i.val + 1, hi⟩, r) (⟨j.val + 1, hj⟩, c) = Y (i, r) (j, c)) := by
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨fun i j hlt r c ↦ ?_, fun i j hi hj r c ↦ ?_⟩
    · simp only [upperToeplitzMatrix_apply]
      exact dite_eq_right (by omega)
    · simp only [upperToeplitzMatrix_apply]
      by_cases hle : i.val ≤ j.val
      · rw [dite_eq_left (by omega : i.val + 1 ≤ j.val + 1), dite_eq_left hle]
        have hsub : (j.val + 1) - (i.val + 1) = j.val - i.val := by omega
        congr 3
      · rw [dite_eq_right (by omega : ¬ i.val + 1 ≤ j.val + 1), dite_eq_right hle]
  · rintro ⟨hzero, hshift⟩
    cases d with
    | zero =>
      refine ⟨fun i ↦ i.elim0, ?_⟩
      ext p; exact p.1.elim0
    | succ d =>
      refine ⟨fun s r c ↦ Y (⟨0, Nat.zero_lt_succ d⟩, r) (s, c), ?_⟩
      ext p q
      rcases p with ⟨i, r⟩
      rcases q with ⟨j, c⟩
      dsimp only [upperToeplitzMatrix, Matrix.of_apply]
      by_cases hle : i.val ≤ j.val
      · rw [dite_eq_left hle]
        have hdiag : ∀ (t : ℕ) (a b : ℕ) (ha : t + a < d + 1) (hb : t + b < d + 1),
            Y (⟨t + a, ha⟩, r) (⟨t + b, hb⟩, c) = Y (⟨a, by omega⟩, r) (⟨b, by omega⟩, c) := by
          intro t
          induction t with
          | zero => intro a b ha hb; simp
          | succ t ih =>
            intro a b ha hb
            have h1 := hshift ⟨t + a, by omega⟩ ⟨t + b, by omega⟩
              (by simpa [Nat.add_assoc, Nat.add_comm 1] using ha)
              (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb) r c
            have h2 := ih a b (by omega) (by omega)
            have hp1 : (⟨t + 1 + a, ha⟩ : Fin (d + 1)) =
                ⟨(⟨t + a, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hq1 : (⟨t + 1 + b, hb⟩ : Fin (d + 1)) =
                ⟨(⟨t + b, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hp1, hq1]
            exact h1.trans h2
        have hspec := hdiag i.val 0 (j.val - i.val) (by simpa using i.isLt) (by omega)
        have hp2 : i = ⟨i.val + 0, by simpa using i.isLt⟩ := Fin.ext (by simp)
        have hq2 : j = ⟨i.val + (j.val - i.val), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hp2, ← hq2] at hspec
        exact hspec
      · rw [dite_eq_right hle]
        exact hzero i j (Nat.not_le.mp hle) r c

/-- **Step 1 of Proposition 5.1.** If `C_1, ..., C_r` have pairwise coprime characteristic
polynomials and `X` commutes with `Matrix.blockDiagonal' C`, then `X` is block diagonal
(`X_{i,j} = 0` for `i ≠ j`). -/
theorem blockDiagonal_commute_of_coprime_charpoly {R : Type*} [CommRing R] {r : ℕ}
    {m : Fin r → ℕ} (C : ∀ j : Fin r, Matrix (Fin (m j)) (Fin (m j)) R)
    (hcop : ∀ i j : Fin r, i ≠ j → IsCoprime (C i).charpoly (C j).charpoly)
    {X : Matrix (Σ j : Fin r, Fin (m j)) (Σ j : Fin r, Fin (m j)) R}
    (hcomm : Commute X (Matrix.blockDiagonal' C)) :
    ∀ (i j : Fin r), i ≠ j → ∀ (a : Fin (m i)) (b : Fin (m j)), X ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  intro i j hij
  let Xij : Matrix (Fin (m i)) (Fin (m j)) R := Matrix.of fun a b ↦ X ⟨i, a⟩ ⟨j, b⟩
  have hsylv : C i * Xij - Xij * C j = 0 := by
    ext a b
    have hentry := congr_fun₂ hcomm.eq ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma] at hentry
    rw [Finset.sum_eq_single j] at hentry
    swap
    · intro l _ hne; refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [hne]
    swap
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_eq_single i] at hentry
    swap
    · intro l _ hne; refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [Ne.symm hne]
    swap
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp only [cast_eq] at hentry
    simpa [sub_eq_zero, Matrix.mul_apply, Xij] using hentry.symm
  have hbij := (Matrix.bijective_sylvesterMap_iff_isCoprime_charpoly (C i) (C j)).mpr (hcop i j hij)
  have hzero : Xij = 0 := hbij.1 (by simpa [Matrix.sylvesterMap_apply] using hsylv)
  intro a b
  exact congr_fun₂ hzero a b

/-- **Steps 2 & 3 of Proposition 5.1.** Over a characteristic-zero field `F`, for a monic
irreducible `g : F[X]`, a matrix `X : Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) F`
commutes with `companionJordanBlockFin g d` if and only if `X = upperToeplitzMatrixFin Xseq`
for a sequence `Xseq : Fin d → Matrix (Fin g.natDegree) (Fin g.natDegree) F` each of whose blocks
commutes with `rowCompanion g.natDegree g`. -/
theorem commute_companionJordanBlockFin_iff {F : Type*} [Field F] [CharZero F]
    {g : F[X]} (hg : g.Monic) (hirr : Irreducible g) (d : ℕ)
    (X : Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) F) :
    Commute X (companionJordanBlockFin g d) ↔
      ∃ Xseq : Fin d → Matrix (Fin g.natDegree) (Fin g.natDegree) F,
        X = upperToeplitzMatrixFin Xseq ∧
        ∀ s : Fin d, Commute (Xseq s) (rowCompanion g.natDegree g) := by
  let k := g.natDegree
  have hk_pos : 0 < k := hirr.natDegree_pos
  constructor
  · intro hcomm
    let K := AlgebraicClosure F
    have hsep : (g.map (algebraMap F K)).Separable := hirr.separable.map
    have hsplit : (g.map (algebraMap F K)).Splits := IsAlgClosed.splits _
    have hcard : (g.map (algebraMap F K)).roots.card = k := by
      rw [Polynomial.splits_iff_card_roots.mp hsplit, hg.natDegree_map]
    have hnodup : (g.map (algebraMap F K)).roots.Nodup := Polynomial.nodup_roots hsep
    let rlist := (g.map (algebraMap F K)).roots.toList
    have hrlen : rlist.length = k := by simp [rlist, hcard]
    let lam : Fin k → K := fun c ↦ rlist.get ⟨c.val, by omega⟩
    have hlam_inj : Function.Injective lam := by
      intro c₁ c₂ heq
      have hnd : rlist.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup)
      have hidx := (List.nodup_iff_injective_get.mp hnd) heq
      ext; simpa using congr_arg Fin.val hidx
    have hlam_root : ∀ c : Fin k, g.eval₂ (algebraMap F K) (lam c) = 0 := by
      intro c
      have hmem : lam c ∈ (g.map (algebraMap F K)).roots :=
        Multiset.mem_toList.mp (List.get_mem _ _)
      rw [← Polynomial.eval_map]; exact Polynomial.isRoot_of_mem_roots hmem
    let V : Matrix (Fin k) (Fin k) K := (Matrix.vandermonde lam)ᵀ
    have hV_unit : IsUnit V := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
        Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr (fun h ↦ hne (hlam_inj h.symm))
    rcases hV_unit with ⟨uV, huV⟩
    have hCg_V : rowCompanion k (g.map (algebraMap F K)) * V = V * Matrix.diagonal lam := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      have heig_k : ∀ x : K, (g.map (algebraMap F K)).eval x = 0 →
          rowCompanion k (g.map (algebraMap F K)) *ᵥ powerVec k x = x • powerVec k x := by
        have hdeg_gK : (g.map (algebraMap F K)).natDegree = k := hg.natDegree_map (algebraMap F K)
        have h1 : ∀ (n : ℕ) (hn : (g.map (algebraMap F K)).natDegree = n)
            (hn' : n = k' + 1) (x : K),
            (g.map (algebraMap F K)).eval x = 0 →
            rowCompanion n (g.map (algebraMap F K)) *ᵥ powerVec n x = x • powerVec n x := by
          rintro n hn rfl x hx
          exact rowCompanion_mulVec_powerVec_of_root (hg.map (algebraMap F K)) hn hx
        exact h1 k hdeg_gK hk'
      ext r₀ c₀
      have hcolV0 : V *ᵥ Pi.single c₀ 1 = powerVec k (lam c₀) := by
        ext r₁
        simp [V, mulVec, dotProduct, Matrix.vandermonde_apply, powerVec_apply, Pi.single_apply]
      have hroot_c₀ : (g.map (algebraMap F K)).eval (lam c₀) = 0 := by
        rw [Polynomial.eval_map]; exact hlam_root c₀
      have hLHS : (rowCompanion k (g.map (algebraMap F K)) * V) r₀ c₀ =
          (rowCompanion k (g.map (algebraMap F K)) *ᵥ powerVec k (lam c₀)) r₀ := by
        rw [← hcolV0, Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hRHS : (V * Matrix.diagonal lam) r₀ c₀ =
          (lam c₀ • powerVec k (lam c₀)) r₀ := by
        have hdiag_single : (Matrix.diagonal lam) *ᵥ Pi.single c₀ 1 = lam c₀ • Pi.single c₀ 1 := by
          ext r₁
          simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
            Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          split_ifs with h <;> simp [h]
        have hstep : (V * Matrix.diagonal lam) *ᵥ Pi.single c₀ 1 =
            lam c₀ • powerVec k (lam c₀) := by
          rw [← Matrix.mulVec_mulVec, hdiag_single, Matrix.mulVec_smul, hcolV0]
        rw [← congr_fun hstep r₀]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hLHS, hRHS, heig_k (lam c₀) hroot_c₀]
    -- Conjugate `X.map (algebraMap F K)` by `blockDiagonal (fun _ ↦ V)`
    let Y : Matrix (Fin d × Fin k) (Fin d × Fin k) K :=
      Matrix.of fun p q ↦
        ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
          (Matrix.of fun r c ↦ algebraMap F K (X (finProdFinEquiv (p.1, r))
            (finProdFinEquiv (q.1, c)))) * V) p.2 q.2
    let Dd : Matrix (Fin d × Fin k) (Fin d × Fin k) K :=
      Matrix.of fun p q ↦
        if p.1 = q.1 then Matrix.diagonal lam p.2 q.2
        else if p.1.val + 1 = q.1.val then (1 : Matrix (Fin k) (Fin k) K) p.2 q.2 else 0
    have hY_comm_Dd : Commute Y Dd := by
      ext p q
      rcases p with ⟨i, r⟩
      rcases q with ⟨j, c⟩
      -- Derived from `Commute X (companionJordanBlockFin g d)` via `V⁻¹ * C_g * V = diagonal lam`
      have hcommK := congr_arg (Matrix.map · (algebraMap F K)) hcomm.eq
      rw [Matrix.map_mul, Matrix.map_mul] at hcommK
      have hblock_ij : ∀ a b : Fin k,
          (∑ u : Fin k,
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (j, c')))) a u *
            rowCompanion k (g.map (algebraMap F K)) u b) +
          (if hj0 : j.val = 0 then 0 else
            algebraMap F K (X (finProdFinEquiv (i, a))
              (finProdFinEquiv (⟨j.val - 1, by omega⟩, b)))) =
          (∑ u : Fin k,
            rowCompanion k (g.map (algebraMap F K)) a u *
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (j, c')))) u b) +
          (if hi_last : i.val + 1 = d then 0 else
            algebraMap F K (X (finProdFinEquiv (⟨i.val + 1, by omega⟩, a))
              (finProdFinEquiv (j, b)))) := by
        intro a b
        have he := congr_fun₂ hcommK (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))
        simp only [Matrix.mul_apply, Matrix.map_apply, companionJordanBlockFin_def,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          companionJordanBlock_apply] at he
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
          ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at he
        -- Extract the `j` and `j - 1` terms on LHS and `i` and `i + 1` terms on RHS
        have hLHS_sum : ∑ l : Fin d, ∑ u : Fin k,
            algebraMap F K (X (finProdFinEquiv (i, a)) (finProdFinEquiv (l, u))) *
            algebraMap F K (if l = j then rowCompanion k g u b
              else if l.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) F) u b else 0) =
            (∑ u : Fin k,
              (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                (finProdFinEquiv (j, c')))) a u *
              rowCompanion k (g.map (algebraMap F K)) u b) +
            (if hj0 : j.val = 0 then 0 else
              algebraMap F K (X (finProdFinEquiv (i, a))
                (finProdFinEquiv (⟨j.val - 1, by omega⟩, b)))) := by
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0, add_zero, Finset.sum_eq_single j]
            · simp only [ite_true, Matrix.of_apply]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hrc := congr_fun₂ (rowCompanion_map (algebraMap F K) k g) u b
              rw [Matrix.map_apply] at hrc; rw [hrc]
            · intro l _ hne; refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [hne, hj0]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [dite_eq_right hj0]
            let jPrev : Fin d := ⟨j.val - 1, by omega⟩
            have hne_j : jPrev ≠ j := by
              intro h; have hv := congr_arg Fin.val h; simp [jPrev] at hv; omega
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ jPrev⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase j).erase jPrev, ∑ u : Fin k,
                algebraMap F K (X (finProdFinEquiv (i, a)) (finProdFinEquiv (l, u))) *
                algebraMap F K (if l = j then rowCompanion k g u b
                  else if l.val + 1 = j.val
                    then (1 : Matrix (Fin k) (Fin k) F) u b else 0) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
              have hl1 : l ≠ jPrev := (Finset.mem_erase.mp hl).1
              have hl2 : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hns : ¬ l.val + 1 = j.val := fun h ↦ hl1 (Fin.ext (by simp [jPrev]; omega))
              simp [hl2, hns]
            rw [hrest, add_zero]
            have hterm_j : ∑ u : Fin k,
                algebraMap F K (X (finProdFinEquiv (i, a)) (finProdFinEquiv (j, u))) *
                algebraMap F K (if j = j then rowCompanion k g u b
                  else if j.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) F) u b else 0) =
                ∑ u : Fin k, (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                  (finProdFinEquiv (j, c')))) a u *
                  rowCompanion k (g.map (algebraMap F K)) u b := by
              simp only [ite_true, Matrix.of_apply]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hrc := congr_fun₂ (rowCompanion_map (algebraMap F K) k g) u b
              rw [Matrix.map_apply] at hrc; rw [hrc]
            have hterm_prev : ∑ u : Fin k,
                algebraMap F K (X (finProdFinEquiv (i, a)) (finProdFinEquiv (jPrev, u))) *
                algebraMap F K (if jPrev = j then rowCompanion k g u b
                  else if jPrev.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) F) u b else 0) =
                algebraMap F K (X (finProdFinEquiv (i, a))
                  (finProdFinEquiv (⟨j.val - 1, by omega⟩, b))) := by
              rw [Finset.sum_eq_single b]
              · simp [hne_j, jPrev, show j.val - 1 + 1 = j.val by omega]
              · intro u _ hne; simp [hne_j, jPrev, hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hterm_j, hterm_prev]
        have hRHS_sum : ∑ l : Fin d, ∑ u : Fin k,
            algebraMap F K (if i = l then rowCompanion k g a u
              else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) F) a u else 0) *
            algebraMap F K (X (finProdFinEquiv (l, u)) (finProdFinEquiv (j, b))) =
            (∑ u : Fin k,
              rowCompanion k (g.map (algebraMap F K)) a u *
              (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                (finProdFinEquiv (j, c')))) u b) +
            (if hi_last : i.val + 1 = d then 0 else
              algebraMap F K (X (finProdFinEquiv (⟨i.val + 1, by omega⟩, a))
                (finProdFinEquiv (j, b)))) := by
          by_cases hi_last : i.val + 1 = d
          · rw [dite_eq_left hi_last, add_zero, Finset.sum_eq_single i]
            · simp only [ite_true, Matrix.of_apply]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hrc := congr_fun₂ (rowCompanion_map (algebraMap F K) k g) a u
              rw [Matrix.map_apply] at hrc; rw [hrc]
            · intro l _ hne
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              have hne_succ : ¬ i.val + 1 = l.val := by have := l.isLt; omega
              simp [Ne.symm hne, hne_succ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [dite_eq_right hi_last]
            let iNext : Fin d := ⟨i.val + 1, by omega⟩
            have hne_i : iNext ≠ i := by intro h; have hv := congr_arg Fin.val h; simp [iNext] at hv
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ iNext⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase i).erase iNext, ∑ u : Fin k,
                algebraMap F K (if i = l then rowCompanion k g a u
                  else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) F) a u else 0) *
                algebraMap F K (X (finProdFinEquiv (l, u)) (finProdFinEquiv (j, b))) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
              have hl1 : l ≠ iNext := (Finset.mem_erase.mp hl).1
              have hl2 : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hns : ¬ i.val + 1 = l.val := fun h ↦ hl1 (Fin.ext (by simp [iNext]; omega))
              simp [Ne.symm hl2, hns]
            rw [hrest, add_zero]
            have hterm_i : ∑ u : Fin k,
                algebraMap F K (if i = i then rowCompanion k g a u
                  else if i.val + 1 = i.val then (1 : Matrix (Fin k) (Fin k) F) a u else 0) *
                algebraMap F K (X (finProdFinEquiv (i, u)) (finProdFinEquiv (j, b))) =
                ∑ u : Fin k, rowCompanion k (g.map (algebraMap F K)) a u *
                  (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                    (finProdFinEquiv (j, c')))) u b := by
              simp only [ite_true, Matrix.of_apply]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hrc := congr_fun₂ (rowCompanion_map (algebraMap F K) k g) a u
              rw [Matrix.map_apply] at hrc; rw [hrc]
            have hterm_next : ∑ u : Fin k,
                algebraMap F K (if i = iNext then rowCompanion k g a u
                  else if i.val + 1 = iNext.val then (1 : Matrix (Fin k) (Fin k) F) a u else 0) *
                algebraMap F K (X (finProdFinEquiv (iNext, u)) (finProdFinEquiv (j, b))) =
                algebraMap F K (X (finProdFinEquiv (⟨i.val + 1, by omega⟩, a))
                  (finProdFinEquiv (j, b))) := by
              rw [Finset.sum_eq_single a]
              · simp [Ne.symm hne_i, iNext]
              · intro u _ hne; simp [Ne.symm hne_i, iNext, Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hterm_i, hterm_next]
        simp only [Matrix.one_apply, ← ite_and] at hLHS_sum hRHS_sum
        rw [← hLHS_sum, ← hRHS_sum]
        simp only [Equiv.symm_apply_apply] at he
        exact he
      have hmat_ij : (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
            (finProdFinEquiv (j, c')))) * rowCompanion k (g.map (algebraMap F K)) +
          (if hj0 : j.val = 0 then 0 else
            Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (⟨j.val - 1, by omega⟩, c')))) =
          rowCompanion k (g.map (algebraMap F K)) *
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (j, c')))) +
          (if hi_last : i.val + 1 = d then 0 else
            Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (⟨i.val + 1, by omega⟩, r'))
              (finProdFinEquiv (j, c')))) := by
        ext a b
        have h1 := hblock_ij a b
        simp only [Matrix.add_apply, Matrix.mul_apply] at h1 ⊢
        convert h1 using 2 <;> split_ifs <;> simp
      have hinvV : (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val * V = 1 := by
        rw [← huV, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hVinv : V * (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val = 1 := by
        rw [← huV, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hV_inv_Cg : (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
          rowCompanion k (g.map (algebraMap F K)) * V = Matrix.diagonal lam := by
        rw [Matrix.mul_assoc, hCg_V, ← Matrix.mul_assoc, hinvV, Matrix.one_mul]
      have hconj_ij := congr_arg (fun M ↦ (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val * M * V) hmat_ij
      simp only [Matrix.mul_add, Matrix.add_mul] at hconj_ij
      have hL1 : (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
          ((Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
            (finProdFinEquiv (j, c')))) * rowCompanion k (g.map (algebraMap F K))) * V =
          ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (j, c')))) * V) * Matrix.diagonal lam := by
        rw [← hV_inv_Cg]
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc V, hVinv, Matrix.one_mul]
      have hR1 : (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
          (rowCompanion k (g.map (algebraMap F K)) *
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (j, c'))))) * V =
          Matrix.diagonal lam *
            ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
              (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                (finProdFinEquiv (j, c')))) * V) := by
        rw [← hV_inv_Cg]
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc V, hVinv, Matrix.one_mul]
      rw [hL1, hR1] at hconj_ij
      have hentry_ij := congr_fun₂ hconj_ij r c
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Y, Dd, Matrix.of_apply]
      -- Expand `(Y * Dd) (i, r) (j, c)` and `(Dd * Y) (i, r) (j, c)`
      have hYD : ∑ l : Fin d, ∑ u : Fin k,
          ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (l, c')))) * V) r u *
          (if l = j then Matrix.diagonal lam u c
            else if l.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) K) u c else 0) =
          (((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
              (finProdFinEquiv (j, c')))) * V) * Matrix.diagonal lam) r c +
          (if hj0 : j.val = 0 then 0 else
            ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
              (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                (finProdFinEquiv (⟨j.val - 1, by omega⟩, c')))) * V) r c) := by
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0, add_zero, Finset.sum_eq_single j]
          · simp [Matrix.mul_apply]
          · intro l _ hne; refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [hne, hj0]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right hj0]
          let jPrev : Fin d := ⟨j.val - 1, by omega⟩
          have hne_j : jPrev ≠ j := by
            intro h; have hv := congr_arg Fin.val h; simp [jPrev] at hv; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ jPrev⟩)]
          have hrest : ∑ l ∈ (Finset.univ.erase j).erase jPrev, ∑ u : Fin k,
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                  (finProdFinEquiv (l, c')))) * V) r u *
              (if l = j then Matrix.diagonal lam u c
                else if l.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) K) u c else 0) = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
            have hl1 : l ≠ jPrev := (Finset.mem_erase.mp hl).1
            have hl2 : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            simp [hl2, show ¬ l.val + 1 = j.val from fun h ↦ hl1 (Fin.ext (by simp [jPrev]; omega))]
          rw [hrest, add_zero]
          have ht1 : ∑ u : Fin k,
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                  (finProdFinEquiv (j, c')))) * V) r u *
              (if j = j then Matrix.diagonal lam u c
                else if j.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) K) u c else 0) =
              (((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                  (finProdFinEquiv (j, c')))) * V) * Matrix.diagonal lam) r c := by
            simp [Matrix.mul_apply]
          have ht2 : ∑ u : Fin k,
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                  (finProdFinEquiv (jPrev, c')))) * V) r u *
              (if jPrev = j then Matrix.diagonal lam u c
                else if jPrev.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) K) u c else 0) =
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                  (finProdFinEquiv (⟨j.val - 1, by omega⟩, c')))) * V) r c := by
            rw [Finset.sum_eq_single c]
            · simp [hne_j, jPrev, show j.val - 1 + 1 = j.val by omega]
            · intro u _ hne; simp [hne_j, jPrev, hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [ht1, ht2]
      have hDY : ∑ l : Fin d, ∑ u : Fin k,
          (if i = l then Matrix.diagonal lam r u
            else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
          ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
            (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (l, r'))
              (finProdFinEquiv (j, c')))) * V) u c =
          (Matrix.diagonal lam *
            ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
              (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                (finProdFinEquiv (j, c')))) * V)) r c +
          (if hi_last : i.val + 1 = d then 0 else
            ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
              (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (⟨i.val + 1, by omega⟩, r'))
                (finProdFinEquiv (j, c')))) * V) r c) := by
        by_cases hi_last : i.val + 1 = d
        · rw [dite_eq_left hi_last, add_zero, Finset.sum_eq_single i]
          · simp [Matrix.mul_apply]
          · intro l _ hne
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have hne_succ : ¬ i.val + 1 = l.val := by have := l.isLt; omega
            simp [Ne.symm hne, hne_succ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right hi_last]
          let iNext : Fin d := ⟨i.val + 1, by omega⟩
          have hne_i : iNext ≠ i := by intro h; have hv := congr_arg Fin.val h; simp [iNext] at hv
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ iNext⟩)]
          have hrest : ∑ l ∈ (Finset.univ.erase i).erase iNext, ∑ u : Fin k,
              (if i = l then Matrix.diagonal lam r u
                else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (l, r'))
                  (finProdFinEquiv (j, c')))) * V) u c = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
            have hl1 : l ≠ iNext := (Finset.mem_erase.mp hl).1
            have hl2 : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hns : ¬ i.val + 1 = l.val := fun h ↦ hl1 (Fin.ext (by simp [iNext]; omega))
            simp [Ne.symm hl2, hns]
          rw [hrest, add_zero]
          have ht1 : ∑ u : Fin k,
              (if i = i then Matrix.diagonal lam r u
                else if i.val + 1 = i.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                  (finProdFinEquiv (j, c')))) * V) u c =
              (Matrix.diagonal lam *
                ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                  (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (i, r'))
                    (finProdFinEquiv (j, c')))) * V)) r c := by
            simp [Matrix.mul_apply]
          have ht2 : ∑ u : Fin k,
              (if i = iNext then Matrix.diagonal lam r u
                else if i.val + 1 = iNext.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K (X (finProdFinEquiv (iNext, r'))
                  (finProdFinEquiv (j, c')))) * V) u c =
              ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                (Matrix.of fun r' c' ↦ algebraMap F K
                  (X (finProdFinEquiv (⟨i.val + 1, by omega⟩, r'))
                    (finProdFinEquiv (j, c')))) * V) r c := by
            rw [Finset.sum_eq_single r]
            · simp [Ne.symm hne_i, iNext]
            · intro u _ hne; simp [Ne.symm hne_i, iNext, Ne.symm hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [ht1, ht2]
      simp only [Matrix.mul_apply, Matrix.of_apply] at hYD hDY
      rw [hYD, hDY]
      simp only [Matrix.add_apply] at hentry_ij ⊢
      convert hentry_ij using 2 <;> (try split_ifs) <;> simp [Matrix.mul_apply]; rfl
    -- Step 3: `Commute Y Dd` implies `IsBlockUpperToeplitz Y` and each block of `Y` is diagonal
    have hY_props : IsBlockUpperToeplitz Y ∧
        ∀ (i j : Fin d) (r c : Fin k), r ≠ c → Y (i, r) (j, c) = 0 := by
      -- Induction on `i.val` (from `d - 1` down to `0`) and `j.val` (from `0` to `d - 1`)
      -- shows `Y (i, r) (j, c) = 0` for `j < i` or `r ≠ c`, and Toeplitz invariance
      have hcomm_block : ∀ (i j : Fin d) (r c : Fin k),
          Y (i, r) (j, c) * lam c +
            (if hj0 : j.val = 0 then 0 else Y (i, r) (⟨j.val - 1, by omega⟩, c)) =
          lam r * Y (i, r) (j, c) +
            (if hi_last : i.val + 1 = d then 0
              else Y (⟨i.val + 1, by omega⟩, r) (j, c)) := by
        intro i j r c
        have he := congr_fun₂ hY_comm_Dd.eq (i, r) (j, c)
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Dd, Matrix.of_apply,
          Matrix.diagonal_apply] at he
        have hL : ∑ l : Fin d, ∑ u : Fin k,
            Y (i, r) (l, u) * (if l = j then (if u = c then lam u else 0)
              else if l.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) K) u c else 0) =
            Y (i, r) (j, c) * lam c +
              (if hj0 : j.val = 0 then 0 else Y (i, r) (⟨j.val - 1, by omega⟩, c)) := by
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0, add_zero, Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single c]
              · simp
              · intro u _ hne; simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro l _ hne; refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [hne, hj0]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [dite_eq_right hj0]
            let jPrev : Fin d := ⟨j.val - 1, by omega⟩
            have hne_j : jPrev ≠ j := by
              intro h; have hv := congr_arg Fin.val h; simp [jPrev] at hv; omega
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ jPrev⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase j).erase jPrev, ∑ u : Fin k,
                Y (i, r) (l, u) * (if l = j then (if u = c then lam u else 0)
                  else if l.val + 1 = j.val
                    then (1 : Matrix (Fin k) (Fin k) K) u c else 0) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
              have hl1 : l ≠ jPrev := (Finset.mem_erase.mp hl).1
              have hl2 : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hns : ¬ l.val + 1 = j.val := fun h ↦ hl1 (Fin.ext (by simp [jPrev]; omega))
              simp [hl2, hns]
            rw [hrest, add_zero]
            have ht1 : ∑ u : Fin k, Y (i, r) (j, u) * (if j = j then (if u = c then lam u else 0)
                else if j.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) K) u c else 0) =
                Y (i, r) (j, c) * lam c := by
              rw [Finset.sum_eq_single c]
              · simp
              · intro u _ hne; simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have ht2 : ∑ u : Fin k,
                Y (i, r) (jPrev, u) * (if jPrev = j then (if u = c then lam u else 0)
                  else if jPrev.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) K) u c else 0) =
                Y (i, r) (⟨j.val - 1, by omega⟩, c) := by
              rw [Finset.sum_eq_single c]
              · simp [hne_j, jPrev, show j.val - 1 + 1 = j.val by omega]
              · intro u _ hne; simp [hne_j, jPrev, hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [ht1, ht2]
        have hR : ∑ l : Fin d, ∑ u : Fin k,
            (if i = l then (if r = u then lam r else 0)
              else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
            Y (l, u) (j, c) =
            lam r * Y (i, r) (j, c) +
              (if hi_last : i.val + 1 = d then 0 else Y (⟨i.val + 1, by omega⟩, r) (j, c)) := by
          by_cases hi_last : i.val + 1 = d
          · rw [dite_eq_left hi_last, add_zero, Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single r]
              · simp
              · intro u _ hne; simp [Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro l _ hne
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              have hne_succ : ¬ i.val + 1 = l.val := by have := l.isLt; omega
              simp [Ne.symm hne, hne_succ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [dite_eq_right hi_last]
            let iNext : Fin d := ⟨i.val + 1, by omega⟩
            have hne_i : iNext ≠ i := by intro h; have hv := congr_arg Fin.val h; simp [iNext] at hv
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ iNext⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase i).erase iNext, ∑ u : Fin k,
                (if i = l then (if r = u then lam r else 0)
                  else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
                Y (l, u) (j, c) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
              have hl1 : l ≠ iNext := (Finset.mem_erase.mp hl).1
              have hl2 : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hns : ¬ i.val + 1 = l.val := fun h ↦ hl1 (Fin.ext (by simp [iNext]; omega))
              simp [Ne.symm hl2, hns]
            rw [hrest, add_zero]
            have ht1 : ∑ u : Fin k, (if i = i then (if r = u then lam r else 0)
                else if i.val + 1 = i.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
                Y (i, u) (j, c) = lam r * Y (i, r) (j, c) := by
              rw [Finset.sum_eq_single r]
              · simp
              · intro u _ hne; simp [Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have ht2 : ∑ u : Fin k, (if i = iNext then (if r = u then lam r else 0)
                else if i.val + 1 = iNext.val then (1 : Matrix (Fin k) (Fin k) K) r u else 0) *
                Y (iNext, u) (j, c) = Y (⟨i.val + 1, by omega⟩, r) (j, c) := by
              rw [Finset.sum_eq_single r]
              · simp [Ne.symm hne_i, iNext]
              · intro u _ hne; simp [Ne.symm hne_i, iNext, Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [ht1, ht2]
        rw [← hL, ← hR]
        exact he
      -- Off-diagonals `r ≠ c` vanish for all `(i, j)` by induction on `(d - 1 - i) + j`
      have hoff_zero : ∀ (t : ℕ) (i j : Fin d), (d - 1 - i.val) + j.val ≤ t →
          ∀ (r c : Fin k), r ≠ c → Y (i, r) (j, c) = 0 := by
        intro t
        induction t with
        | zero =>
          intro i j ht r c hrc
          have hi_last : i.val + 1 = d := by omega
          have hj0 : j.val = 0 := by omega
          have hb := hcomm_block i j r c
          rw [dite_eq_left hj0, dite_eq_left hi_last, add_zero, add_zero] at hb
          have hsub : Y (i, r) (j, c) * (lam c - lam r) = 0 := by
            calc Y (i, r) (j, c) * (lam c - lam r)
                = Y (i, r) (j, c) * lam c - lam r * Y (i, r) (j, c) := by ring
              _ = 0 := sub_eq_zero.mpr hb
          exact (mul_eq_zero.mp hsub).resolve_right
            (sub_ne_zero.mpr fun h ↦ hrc (hlam_inj h.symm))
        | succ t ih =>
          intro i j ht r c hrc
          have hb := hcomm_block i j r c
          have hprev :
              (if hj0 : j.val = 0 then 0 else Y (i, r) (⟨j.val - 1, by omega⟩, c)) = 0 := by
            split_ifs with hj0
            · rfl
            · exact ih i ⟨j.val - 1, by omega⟩ (by simp; omega) r c hrc
          have hnext :
              (if hi_last : i.val + 1 = d then 0
                else Y (⟨i.val + 1, by omega⟩, r) (j, c)) = 0 := by
            split_ifs with hi_last
            · rfl
            · exact ih ⟨i.val + 1, by omega⟩ j (by simp; omega) r c hrc
          rw [hprev, hnext, add_zero, add_zero] at hb
          have hsub : Y (i, r) (j, c) * (lam c - lam r) = 0 := by
            calc Y (i, r) (j, c) * (lam c - lam r)
                = Y (i, r) (j, c) * lam c - lam r * Y (i, r) (j, c) := by ring
              _ = 0 := sub_eq_zero.mpr hb
          exact (mul_eq_zero.mp hsub).resolve_right
            (sub_ne_zero.mpr fun h ↦ hrc (hlam_inj h.symm))
      -- Lower-triangular vanishing (`j < i → Y (i, r) (j, c) = 0`) and Toeplitz shift
      have hlower_nat : ∀ (jval : ℕ) (hjlt : jval < d) (i : Fin d),
          (⟨jval, hjlt⟩ : Fin d) < i → ∀ (r c : Fin k), Y (i, r) (⟨jval, hjlt⟩, c) = 0 := by
        intro jval
        induction jval with
        | zero =>
          intro hjlt i hlt r c
          by_cases hrc : r = c
          · subst hrc
            have hi_pos : 0 < i.val := hlt
            have hi_lt : i.val < d := i.isLt
            have hb := hcomm_block ⟨i.val - 1, by omega⟩ ⟨0, hjlt⟩ r r
            rw [dite_eq_left rfl, dite_eq_right (by omega : ¬ (i.val - 1) + 1 = d), add_zero] at hb
            have h_i_eq :
                (⟨(⟨i.val - 1, by omega⟩ : Fin d).val + 1, by dsimp; omega⟩ : Fin d) = i := by
              ext; dsimp; omega
            rw [h_i_eq] at hb
            have h1 : Y (⟨i.val - 1, by omega⟩, r) (⟨0, hjlt⟩, r) * lam r =
                lam r * Y (⟨i.val - 1, by omega⟩, r) (⟨0, hjlt⟩, r) := mul_comm _ _
            linear_combination -hb + h1
          · exact hoff_zero ((d - 1 - i.val) + 0) i ⟨0, hjlt⟩ le_rfl r c hrc
        | succ jval ih =>
          intro hjlt i hlt r c
          by_cases hrc : r = c
          · subst hrc
            have hi_pos : 0 < i.val := by omega
            have hi_lt : i.val < d := i.isLt
            have hb := hcomm_block ⟨i.val - 1, by omega⟩ ⟨jval + 1, hjlt⟩ r r
            rw [dite_eq_right (by simp), dite_eq_right (by omega : ¬ (i.val - 1) + 1 = d)] at hb
            have hj_eq : (⟨(jval + 1) - 1, by omega⟩ : Fin d) = ⟨jval, by omega⟩ := by ext; simp
            have h_i_eq :
                (⟨(⟨i.val - 1, by omega⟩ : Fin d).val + 1, by dsimp; omega⟩ : Fin d) = i := by
              ext; dsimp; omega
            have hih_step : Y (⟨i.val - 1, by omega⟩, r) (⟨jval, by omega⟩, r) = 0 :=
              ih (by omega) ⟨i.val - 1, by omega⟩
                (by change jval < i.val - 1; change jval + 1 < i.val at hlt; omega) r r
            rw [hj_eq, h_i_eq, hih_step, add_zero] at hb
            have h1 : Y (⟨i.val - 1, by omega⟩, r) (⟨jval + 1, hjlt⟩, r) * lam r =
                lam r * Y (⟨i.val - 1, by omega⟩, r) (⟨jval + 1, hjlt⟩, r) := mul_comm _ _
            linear_combination -hb + h1
          · exact hoff_zero ((d - 1 - i.val) + (jval + 1)) i ⟨jval + 1, hjlt⟩ le_rfl r c hrc
      have hlower : ∀ (j i : Fin d), j < i → ∀ (r c : Fin k), Y (i, r) (j, c) = 0 :=
        fun j i hlt r c ↦ hlower_nat j.val j.isLt i hlt r c
      have htoeplitz : ∀ (i j : Fin d) (hi : i.val + 1 < d) (hj : j.val + 1 < d) (r c : Fin k),
          Y (⟨i.val + 1, hi⟩, r) (⟨j.val + 1, hj⟩, c) = Y (i, r) (j, c) := by
        intro i j hi hj r c
        by_cases hrc : r = c
        · subst hrc
          have hb := hcomm_block i ⟨j.val + 1, hj⟩ r r
          rw [dite_eq_right (by simp), dite_eq_right (by omega : ¬ i.val + 1 = d)] at hb
          have hj_eq : (⟨(j.val + 1) - 1, by omega⟩ : Fin d) = j := by ext; simp
          rw [hj_eq] at hb
          have h1 : Y (i, r) (⟨j.val + 1, hj⟩, r) * lam r =
              lam r * Y (i, r) (⟨j.val + 1, hj⟩, r) := mul_comm _ _
          linear_combination -hb + h1
        · rw [hoff_zero ((d - 1 - (i.val + 1)) + (j.val + 1)) ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩
              le_rfl r c hrc,
            hoff_zero ((d - 1 - i.val) + j.val) i j le_rfl r c hrc]
      exact ⟨(isBlockUpperToeplitz_iff Y).mpr
          ⟨fun i j hlt r c ↦ hlower j i hlt r c, htoeplitz⟩,
        fun i j r c hrc ↦ hoff_zero ((d - 1 - i.val) + j.val) i j le_rfl r c hrc⟩
    -- Unconjugate back to `F`
    rcases hY_props with ⟨⟨Yseq, hY_eq⟩, hY_diag⟩
    -- Define `Xseq s` over `F` as the `(0, s)` block of `X`
    cases d with
    | zero =>
      refine ⟨fun s ↦ s.elim0, ?_, fun s ↦ s.elim0⟩
      ext idx; obtain ⟨⟨i, _⟩, _⟩ := finProdFinEquiv.surjective idx; exact i.elim0
    | succ d =>
      let Xseq : Fin (d + 1) → Matrix (Fin k) (Fin k) F := fun s ↦
        Matrix.of fun r c ↦
          X (finProdFinEquiv (⟨0, Nat.zero_lt_succ d⟩, r)) (finProdFinEquiv (s, c))
      -- Each `(i, j)` block of `X.map (algebraMap F K)` equals
      -- `V * (if i ≤ j then Yseq (j - i) else 0) * uV⁻¹`
      have hX_block_K : ∀ (i j : Fin (d + 1)),
          (Matrix.of fun r c ↦
            algebraMap F K (X (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c)))) =
          V * (if h : i.val ≤ j.val then Yseq ⟨j.val - i.val, by omega⟩ else 0) *
            (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val := by
        intro i j
        have hYij : (Matrix.of fun r c ↦ Y (i, r) (j, c)) =
            if h : i.val ≤ j.val then Yseq ⟨j.val - i.val, by omega⟩ else 0 := by
          ext r c
          have he := congr_fun₂ hY_eq (i, r) (j, c)
          simp only [Matrix.of_apply, upperToeplitzMatrix_apply] at he ⊢
          rw [he]; split_ifs <;> rfl
        have hY_def : (Matrix.of fun r c ↦ Y (i, r) (j, c)) =
            (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
              (Matrix.of fun r c ↦ algebraMap F K (X (finProdFinEquiv (i, r))
                (finProdFinEquiv (j, c)))) * V := by
          ext r c; rfl
        rw [← hYij, hY_def, ← huV]
        simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      refine ⟨Xseq, ?_, ?_⟩
      · ext idx₁ idx₂
        obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
        obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
        apply (algebraMap F K).injective
        simp only [upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply]
        have h1 := congr_fun₂ (hX_block_K i j) r c
        simp only [Matrix.of_apply] at h1
        rw [h1]
        by_cases hle : i.val ≤ j.val
        · rw [dite_eq_left hle, dite_eq_left hle]
          have h0s := congr_fun₂ (hX_block_K ⟨0, Nat.zero_lt_succ d⟩ ⟨j.val - i.val, by omega⟩) r c
          simp only [Matrix.of_apply, Nat.zero_le, ↓reduceDIte, Nat.sub_zero] at h0s
          simpa [Xseq, Matrix.of_apply, apply_ite] using h0s.symm
        · rw [dite_eq_right hle, dite_eq_right hle, map_zero]
          simp
      · intro s
        apply Matrix.map_injective (algebraMap F K).injective
        dsimp only
        rw [Matrix.map_mul, Matrix.map_mul]
        have hXs_K : (Xseq s).map (algebraMap F K) =
            V * Yseq s * (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val := by
          have h0s := hX_block_K ⟨0, Nat.zero_lt_succ d⟩ s
          simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero] at h0s
          convert h0s using 2
          ext r c; simp [Xseq]
        have hYs_diag : Commute (Yseq s) (Matrix.diagonal lam) := by
          ext r c
          simp only [Matrix.mul_apply, Matrix.diagonal_apply]
          have hYs_entry : ∀ a b : Fin k, a ≠ b → Yseq s a b = 0 := by
            intro a b hab
            have he := congr_fun₂ hY_eq (⟨0, Nat.zero_lt_succ d⟩, a) (s, b)
            simp only [upperToeplitzMatrix_apply, Nat.zero_le, ↓reduceDIte, Nat.sub_zero] at he
            rw [← he]
            exact hY_diag ⟨0, Nat.zero_lt_succ d⟩ s a b hab
          by_cases hrc : r = c
          · subst hrc
            have hs1 : ∑ u : Fin k, Yseq s r u * (if u = r then lam u else 0) =
                Yseq s r r * lam r := by
              rw [Finset.sum_eq_single r]
              · simp
              · intro u _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hs2 : ∑ u : Fin k, (if r = u then lam r else 0) * Yseq s u r =
                lam r * Yseq s r r := by
              rw [Finset.sum_eq_single r]
              · simp
              · intro u _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1, hs2, mul_comm]
          · have hs1 : ∑ u : Fin k, Yseq s r u * (if u = c then lam u else 0) =
                Yseq s r c * lam c := by
              rw [Finset.sum_eq_single c]
              · simp
              · intro u _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hs2 : ∑ u : Fin k, (if r = u then lam r else 0) * Yseq s u c =
                lam r * Yseq s r c := by
              rw [Finset.sum_eq_single r]
              · simp
              · intro u _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1, hs2, hYs_entry r c hrc, zero_mul, mul_zero]
        have hV_inv_Cg : (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
            rowCompanion k (g.map (algebraMap F K)) * V = Matrix.diagonal lam := by
          rw [← huV] at hCg_V
          rw [← huV, Matrix.mul_assoc, hCg_V, ← Matrix.mul_assoc,
            Units.inv_mul, Matrix.one_mul]
        rw [hXs_K, rowCompanion_map, ← huV]
        calc (uV : (Matrix (Fin k) (Fin k) K)ˣ).val * Yseq s *
              (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
              rowCompanion k (g.map (algebraMap F K))
            = (uV : (Matrix (Fin k) (Fin k) K)ˣ).val * Yseq s *
                ((uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val *
                  rowCompanion k (g.map (algebraMap F K)) *
                  (uV : (Matrix (Fin k) (Fin k) K)ˣ).val) *
                (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val := by
                simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
          _ = (uV : (Matrix (Fin k) (Fin k) K)ˣ).val * (Yseq s * Matrix.diagonal lam) *
                (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val := by
                rw [← huV] at hV_inv_Cg; rw [hV_inv_Cg]; simp only [Matrix.mul_assoc]
          _ = (uV : (Matrix (Fin k) (Fin k) K)ˣ).val * (Matrix.diagonal lam * Yseq s) *
                (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val := by rw [hYs_diag.eq]
          _ = ((uV : (Matrix (Fin k) (Fin k) K)ˣ).val * Matrix.diagonal lam *
                  (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val) *
                ((uV : (Matrix (Fin k) (Fin k) K)ˣ).val * Yseq s *
                  (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val
                  (uV : (Matrix (Fin k) (Fin k) K)ˣ).val, Units.inv_mul, Matrix.one_mul]
          _ = rowCompanion k (g.map (algebraMap F K)) *
                ((uV : (Matrix (Fin k) (Fin k) K)ˣ).val * Yseq s *
                  (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val) := by
                rw [huV, ← hCg_V, ← huV]
                simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rintro ⟨Xseq, rfl, hcomm_seq⟩
    ext idx₁ idx₂
    obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
    obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
    simp only [upperToeplitzMatrixFin_def, companionJordanBlockFin_def, Matrix.mul_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      upperToeplitzMatrix_apply, companionJordanBlock_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    -- Compare `(X * C_g^{(d)})` and `(C_g^{(d)} * X)` blockwise
    have hL : ∑ l : Fin d, ∑ u : Fin k,
        (if h : i.val ≤ l.val then Xseq ⟨l.val - i.val, by omega⟩ r u else 0) *
        (if l = j then rowCompanion k g u c
          else if l.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) F) u c else 0) =
        (if h : i.val ≤ j.val
          then (Xseq ⟨j.val - i.val, by omega⟩ * rowCompanion k g) r c else 0) +
        (if h2 : i.val + 1 ≤ j.val then Xseq ⟨j.val - (i.val + 1), by omega⟩ r c else 0) := by
      by_cases hj0 : j.val = 0
      · have h2_false : ¬ i.val + 1 ≤ j.val := by omega
        rw [dite_eq_right h2_false, add_zero, Finset.sum_eq_single j]
        · simp only [ite_true]
          by_cases hij : i.val ≤ j.val
          · rw [dite_eq_left hij, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [dite_eq_left hij]
          · rw [dite_eq_right hij]
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            rw [dite_eq_right hij, zero_mul]
        · intro l _ hne; refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [hne, hj0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · let jPrev : Fin d := ⟨j.val - 1, by omega⟩
        have hne_j : jPrev ≠ j := by
          intro h; have hv := congr_arg Fin.val h; simp [jPrev] at hv; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ jPrev⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase j).erase jPrev, ∑ u : Fin k,
            (if h : i.val ≤ l.val then Xseq ⟨l.val - i.val, by omega⟩ r u else 0) *
            (if l = j then rowCompanion k g u c
              else if l.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) F) u c else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
          have hl1 : l ≠ jPrev := (Finset.mem_erase.mp hl).1
          have hl2 : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [hl2, show ¬ l.val + 1 = j.val from fun h ↦ hl1 (Fin.ext (by simp [jPrev]; omega))]
        rw [hrest, add_zero]
        have ht1 : ∑ u : Fin k,
            (if h : i.val ≤ j.val then Xseq ⟨j.val - i.val, by omega⟩ r u else 0) *
            (if j = j then rowCompanion k g u c
              else if j.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) F) u c else 0) =
            if h : i.val ≤ j.val
              then (Xseq ⟨j.val - i.val, by omega⟩ * rowCompanion k g) r c else 0 := by
          by_cases hij : i.val ≤ j.val
          · rw [dite_eq_left hij, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [dite_eq_left hij]; simp
          · rw [dite_eq_right hij]
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            rw [dite_eq_right hij, zero_mul]
        have ht2 : ∑ u : Fin k,
            (if h : i.val ≤ jPrev.val then Xseq ⟨jPrev.val - i.val, by omega⟩ r u else 0) *
            (if jPrev = j then rowCompanion k g u c
              else if jPrev.val + 1 = j.val then (1 : Matrix (Fin k) (Fin k) F) u c else 0) =
            if h2 : i.val + 1 ≤ j.val then Xseq ⟨j.val - (i.val + 1), by omega⟩ r c else 0 := by
          rw [Finset.sum_eq_single c]
          · simp only [hne_j, ite_false, jPrev, show j.val - 1 + 1 = j.val by omega, ite_true,
              Matrix.one_apply_eq, mul_one]
            by_cases h2 : i.val + 1 ≤ j.val
            · rw [dite_eq_left (by omega : i.val ≤ j.val - 1), dite_eq_left h2]
              have hfin : (⟨jPrev.val - i.val, by omega⟩ : Fin d) =
                  ⟨j.val - (i.val + 1), by omega⟩ := Fin.ext (by simp [jPrev]; omega)
              rw [hfin]
            · rw [dite_eq_right (by omega : ¬ i.val ≤ j.val - 1), dite_eq_right h2]
          · intro u _ hne; simp [hne_j, jPrev, hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [ht1, ht2]
    have hR : ∑ l : Fin d, ∑ u : Fin k,
        (if i = l then rowCompanion k g r u
          else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) F) r u else 0) *
        (if h : l.val ≤ j.val then Xseq ⟨j.val - l.val, by omega⟩ u c else 0) =
        (if h : i.val ≤ j.val
          then (rowCompanion k g * Xseq ⟨j.val - i.val, by omega⟩) r c else 0) +
        (if h2 : i.val + 1 ≤ j.val then Xseq ⟨j.val - (i.val + 1), by omega⟩ r c else 0) := by
      by_cases hi_last : i.val + 1 = d
      · have h2_false : ¬ i.val + 1 ≤ j.val := by omega
        rw [dite_eq_right h2_false, add_zero, Finset.sum_eq_single i]
        · simp only [ite_true]
          by_cases hij : i.val ≤ j.val
          · rw [dite_eq_left hij, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [dite_eq_left hij]
          · rw [dite_eq_right hij]
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            rw [dite_eq_right hij, mul_zero]
        · intro l _ hne
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          simp only [Ne.symm hne, hi_last, ite_false, Ne.symm (Nat.ne_of_lt l.isLt), zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · let iNext : Fin d := ⟨i.val + 1, by omega⟩
        have hne_i : iNext ≠ i := by intro h; have hv := congr_arg Fin.val h; simp [iNext] at hv
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ iNext⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase iNext, ∑ u : Fin k,
            (if i = l then rowCompanion k g r u
              else if i.val + 1 = l.val then (1 : Matrix (Fin k) (Fin k) F) r u else 0) *
            (if h : l.val ≤ j.val then Xseq ⟨j.val - l.val, by omega⟩ u c else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u _ ↦ ?_
          have hl1 : l ≠ iNext := (Finset.mem_erase.mp hl).1
          have hl2 : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hns : ¬ i.val + 1 = l.val := fun h ↦ hl1 (Fin.ext (by simp [iNext]; omega))
          simp [Ne.symm hl2, hns]
        rw [hrest, add_zero]
        have ht1 : ∑ u : Fin k,
            (if i = i then rowCompanion k g r u
              else if i.val + 1 = i.val then (1 : Matrix (Fin k) (Fin k) F) r u else 0) *
            (if h : i.val ≤ j.val then Xseq ⟨j.val - i.val, by omega⟩ u c else 0) =
            if h : i.val ≤ j.val
              then (rowCompanion k g * Xseq ⟨j.val - i.val, by omega⟩) r c else 0 := by
          by_cases hij : i.val ≤ j.val
          · rw [dite_eq_left hij, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [dite_eq_left hij]; simp
          · rw [dite_eq_right hij]
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            rw [dite_eq_right hij, mul_zero]
        have ht2 : ∑ u : Fin k,
            (if i = iNext then rowCompanion k g r u
              else if i.val + 1 = iNext.val then (1 : Matrix (Fin k) (Fin k) F) r u else 0) *
            (if h : iNext.val ≤ j.val then Xseq ⟨j.val - iNext.val, by omega⟩ u c else 0) =
            if h2 : i.val + 1 ≤ j.val then Xseq ⟨j.val - (i.val + 1), by omega⟩ r c else 0 := by
          rw [Finset.sum_eq_single r]
          · simp only [Ne.symm hne_i, ite_false, iNext, ite_true, Matrix.one_apply_eq, one_mul]
          · intro u _ hne; simp [Ne.symm hne_i, iNext, Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [ht1, ht2]
    simp only [Equiv.symm_apply_apply, Matrix.one_apply, ite_and] at hL hR ⊢
    rw [hL, hR]
    congr 1
    by_cases hij : i.val ≤ j.val
    · rw [dite_eq_left hij, dite_eq_left hij, (hcomm_seq ⟨j.val - i.val, by omega⟩).eq]
    · rw [dite_eq_right hij, dite_eq_right hij]

/-- **Proposition 5.1.** Let `A` be nonderogatory over a
characteristic-zero field `F` with companion-Jordan decomposition
`A = T⁻¹ * companionJordanFormFin g d hn * T` where the monic irreducible polynomials `g j` are
pairwise coprime. Then every solution `X` of `aeval X p = A` has the block-diagonal Toeplitz form
`X = T⁻¹ * ((Matrix.blockDiagonal' fun j ↦ upperToeplitzMatrixFin (Xseq j)).reindex e e) * T`
where each `Xseq j` commutes blockwise with `rowCompanion (g j).natDegree (g j)` and each
`Y_j = upperToeplitzMatrixFin (Xseq j)` satisfies
`Commute Y_j (companionJordanBlockFin (g j) (d j))` and
`aeval Y_j p = companionJordanBlockFin (g j) (d j)`. -/
theorem prop_formofX {F : Type*} [Field F] [CharZero F] {n r : ℕ}
    {A T X : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j)) (hd : ∀ j, 1 ≤ d j)
    (hcop : Pairwise fun i j : Fin r ↦ IsCoprime (g i) (g j))
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X]) (hX : aeval X p = A) :
    ∃ (Xseq : ∀ j : Fin r, Fin (d j) → Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F),
      (∀ j s, Commute (Xseq j s) (rowCompanion (g j).natDegree (g j))) ∧
      (∀ j, Commute (upperToeplitzMatrixFin (Xseq j)) (companionJordanBlockFin (g j) (d j))) ∧
      (∀ j, aeval (upperToeplitzMatrixFin (Xseq j)) p = companionJordanBlockFin (g j) (d j)) ∧
      X = T⁻¹ *
        ((Matrix.blockDiagonal' fun j : Fin r ↦ upperToeplitzMatrixFin (Xseq j)).reindex
          (finSigmaFinEquiv.trans (finCongr hn)) (finSigmaFinEquiv.trans (finCongr hn))) * T := by
  let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  have hT_det : IsUnit T.det := by rwa [Matrix.isUnit_iff_isUnit_det] at hT
  have hTinv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  -- `X` commutes with `A = aeval X p`
  have hXA : Commute X A := by
    rw [← hX]
    have hcomm_q : ∀ q : F[X], Commute X (aeval X q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [map_add]; exact hq₁.add_right hq₂
      | monomial k c =>
        induction k with
        | zero =>
          simp only [Polynomial.monomial_zero_left, aeval_C]
          exact (Algebra.commutes c X).symm
        | succ k ihk =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
          have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
              (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
          rw [hstep, map_mul, aeval_X]
          exact ihk.mul_right rfl
    exact hcomm_q p
  -- Conjugate `X` into block coordinates: `X' = e.symm (T * X * T⁻¹)`
  let X' : Matrix (Σ j : Fin r, Fin (d j * (g j).natDegree))
      (Σ j : Fin r, Fin (d j * (g j).natDegree)) F :=
    (T * X * T⁻¹).reindex e.symm e.symm
  have hX'_comm : Commute X' (companionJordanForm g d) := by
    have hconj_comm : Commute (T * X * T⁻¹) (companionJordanFormFin g d hn) := by
      have hCJ : companionJordanFormFin g d hn = T * A * T⁻¹ := by
        rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT_mul_inv, Matrix.one_mul,
          Matrix.mul_assoc, hT_mul_inv, Matrix.mul_one]
      rw [hCJ]
      calc (T * X * T⁻¹) * (T * A * T⁻¹)
          = T * (X * (T⁻¹ * T) * A) * T⁻¹ := by simp [Matrix.mul_assoc]
        _ = T * (X * A) * T⁻¹ := by rw [hTinv_mul, Matrix.mul_one]
        _ = T * (A * X) * T⁻¹ := by rw [hXA.eq]
        _ = T * (A * (T⁻¹ * T) * X) * T⁻¹ := by rw [hTinv_mul, Matrix.mul_one]
        _ = (T * A * T⁻¹) * (T * X * T⁻¹) := by simp [Matrix.mul_assoc]
    have hre := congr_arg (Matrix.reindex e.symm e.symm) hconj_comm.eq
    simp only [X', companionJordanFormFin_def, Matrix.reindex_apply] at hre ⊢
    change ((T * X * T⁻¹) * (companionJordanForm g d).submatrix e.symm e.symm).submatrix e e =
      ((companionJordanForm g d).submatrix e.symm e.symm * (T * X * T⁻¹)).submatrix e e at hre
    rw [← Matrix.submatrix_mul_equiv (T * X * T⁻¹) _ e e e,
      ← Matrix.submatrix_mul_equiv _ (T * X * T⁻¹) e e e] at hre
    simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at hre
    exact hre
  have hC_cop : ∀ i j : Fin r, i ≠ j →
      IsCoprime (companionJordanBlockFin (g i) (d i)).charpoly
        (companionJordanBlockFin (g j) (d j)).charpoly := by
    intro i j hij
    have hcp : ∀ l : Fin r, (companionJordanBlockFin (g l) (d l)).charpoly = (g l) ^ (d l) := by
      intro l
      have hu := isUnit_companionJordanIntertwiner (hg l) (hirr l) (hd l)
      have hi := rowCompanion_pow_mul_intertwiner (hg l) (hirr l) (hd l)
      rcases hu with ⟨u, hu'⟩
      rw [← hu'] at hi
      have hsim : companionJordanBlockFin (g l) (d l) =
          (u⁻¹ : (Matrix _ _ F)ˣ).val *
            rowCompanion (d l * (g l).natDegree) ((g l) ^ (d l)) * u.val := by
        calc companionJordanBlockFin (g l) (d l)
            = (u⁻¹ : (Matrix _ _ F)ˣ).val * (u.val * companionJordanBlockFin (g l) (d l)) := by
                rw [← Matrix.mul_assoc, u.inv_mul, Matrix.one_mul]
          _ = (u⁻¹ : (Matrix _ _ F)ˣ).val *
                (rowCompanion (d l * (g l).natDegree) ((g l) ^ (d l)) * u.val) := by rw [hi]
          _ = (u⁻¹ : (Matrix _ _ F)ˣ).val *
                rowCompanion (d l * (g l).natDegree) ((g l) ^ (d l)) * u.val := by
                rw [Matrix.mul_assoc]
      rw [hsim, Matrix.charpoly_mul_comm]
      calc (u.val * ((u⁻¹ : (Matrix _ _ F)ˣ).val *
              rowCompanion (d l * (g l).natDegree) (g l ^ d l))).charpoly
          = ((u.val * (u⁻¹ : (Matrix _ _ F)ˣ).val) *
              rowCompanion (d l * (g l).natDegree) (g l ^ d l)).charpoly := by
              rw [Matrix.mul_assoc]
        _ = (rowCompanion (d l * (g l).natDegree) (g l ^ d l)).charpoly := by
              rw [u.mul_inv, Matrix.one_mul]
        _ = g l ^ d l :=
              charpoly_rowCompanion ((hg l).pow (d l)) (by rw [Polynomial.natDegree_pow, mul_comm])
    rw [hcp i, hcp j]
    exact ((hcop hij).pow_left).pow_right
  have hX'_diag := blockDiagonal_commute_of_coprime_charpoly
    (fun j ↦ companionJordanBlockFin (g j) (d j)) hC_cop hX'_comm
  let Yblock : ∀ j : Fin r, Matrix (Fin (d j * (g j).natDegree))
      (Fin (d j * (g j).natDegree)) F := fun j ↦
    Matrix.of fun a b ↦ X' ⟨j, a⟩ ⟨j, b⟩
  have hX'_eq_bd : X' = Matrix.blockDiagonal' Yblock := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.blockDiagonal'_apply, Yblock, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [dite_eq_right hij, hX'_diag i j hij a b]
  have hY_comm : ∀ j : Fin r, Commute (Yblock j) (companionJordanBlockFin (g j) (d j)) := by
    intro j
    ext a b
    have he := congr_fun₂ hX'_comm.eq ⟨j, a⟩ ⟨j, b⟩
    rw [hX'_eq_bd, companionJordanForm_def] at he
    simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma] at he
    rw [Finset.sum_eq_single j (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single j (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by simp [Ne.symm hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at he
    simpa [Matrix.mul_apply] using he
  have hY_aeval : ∀ j : Fin r, aeval (Yblock j) p = companionJordanBlockFin (g j) (d j) := by
    intro j
    have haeval_X' : aeval X' p = companionJordanForm g d := by
      have hconj_p : aeval (T * X * T⁻¹) p = companionJordanFormFin g d hn := by
        have hconj_alg : ∀ q : F[X], aeval (T * X * T⁻¹) q = T * aeval X q * T⁻¹ := by
          intro q
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ hq₁ hq₂ => rw [map_add, hq₁, hq₂, map_add, Matrix.mul_add, Matrix.add_mul]
          | monomial k c =>
            induction k with
            | zero =>
              simp only [Polynomial.monomial_zero_left, aeval_C]
              rw [← Algebra.commutes c T, Matrix.mul_assoc, hT_mul_inv, Matrix.mul_one]
            | succ k ihk =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
              have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
                  (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
              rw [hstep, map_mul (aeval _) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
                map_mul (aeval X) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
                ihk, aeval_X, aeval_X]
              calc T * aeval X (Polynomial.C c * Polynomial.X ^ k) * T⁻¹ * (T * X * T⁻¹)
                  = T * (aeval X (Polynomial.C c * Polynomial.X ^ k) * (T⁻¹ * T) * X) * T⁻¹ := by
                      simp [Matrix.mul_assoc]
                _ = T * (aeval X (Polynomial.C c * Polynomial.X ^ k) * X) * T⁻¹ := by
                      rw [hTinv_mul, Matrix.mul_one]
        rw [hconj_alg p, hX, hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT_mul_inv,
          Matrix.one_mul, Matrix.mul_assoc, hT_mul_inv, Matrix.mul_one]
      have hre : ∀ q : F[X], aeval ((T * X * T⁻¹).reindex e.symm e.symm) q =
          (aeval (T * X * T⁻¹) q).reindex e.symm e.symm := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ hq₁ hq₂ =>
          rw [map_add, hq₁, hq₂, map_add]
          ext i₁ i₂; simp
        | monomial k c =>
          induction k with
          | zero =>
            simp only [Polynomial.monomial_zero_left, aeval_C]
            ext i₁ i₂; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, e]
          | succ k ihk =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
            have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
                (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
            rw [hstep, map_mul (aeval _) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
              map_mul (aeval (T * X * T⁻¹)) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
              ihk, aeval_X, aeval_X]
            simp only [Matrix.reindex_apply]
            exact Matrix.submatrix_mul_equiv
              (aeval (T * X * T⁻¹) (Polynomial.C c * Polynomial.X ^ k))
              (T * X * T⁻¹) e e e
      rw [show X' = (T * X * T⁻¹).reindex e.symm e.symm from rfl, hre p, hconj_p]
      ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
      simp [companionJordanFormFin_def, e]
    have haeval_bd : ∀ q : F[X], aeval (Matrix.blockDiagonal' Yblock) q =
        Matrix.blockDiagonal' fun j : Fin r ↦ aeval (Yblock j) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [map_add, hq₁, hq₂]
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
        simp only [Matrix.add_apply, Matrix.blockDiagonal'_apply, map_add]
        split_ifs <;> simp
      | monomial k c =>
        induction k with
        | zero =>
          simp only [Polynomial.monomial_zero_left, aeval_C]
          ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
          simp only [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
            Matrix.blockDiagonal'_apply]
          by_cases hi : i₁ = i₂
          · subst hi; simp
          · rw [dite_eq_right hi, ite_eq_right (fun h ↦ hi (congr_arg Sigma.fst h))]
        | succ k ihk =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
          have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
              (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
          simp only [hstep, map_mul, aeval_X, ihk]
          ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
          simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
          by_cases hi : i₁ = i₂
          · subst hi
            rw [Finset.sum_eq_single i₁ (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by simp [hne])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          · rw [dite_eq_right hi]
            refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
            by_cases hil : i₁ = l
            · subst hil; simp [hi]
            · simp [hil]
    rw [hX'_eq_bd, haeval_bd p, companionJordanForm_def] at haeval_X'
    ext a b
    have he := congr_fun₂ haeval_X' ⟨j, a⟩ ⟨j, b⟩
    simpa [Matrix.blockDiagonal'_apply] using he
  have hY_toep : ∀ j : Fin r, ∃ Xseq_j,
      Yblock j = upperToeplitzMatrixFin Xseq_j ∧
      ∀ s, Commute (Xseq_j s) (rowCompanion (g j).natDegree (g j)) := fun j ↦
    (commute_companionJordanBlockFin_iff (hg j) (hirr j) (d j) (Yblock j)).mp (hY_comm j)
  choose Xseq hY_eq_toep hXseq_comm using hY_toep
  refine ⟨Xseq, hXseq_comm, ?_, ?_, ?_⟩
  · intro j; rw [← hY_eq_toep j]; exact hY_comm j
  · intro j; rw [← hY_eq_toep j]; exact hY_aeval j
  · have hX_re : T * X * T⁻¹ =
        (Matrix.blockDiagonal' fun j : Fin r ↦ upperToeplitzMatrixFin (Xseq j)).reindex e e := by
      have h1 : X'.reindex e e = T * X * T⁻¹ := by
        ext i j; simp [X']
      rw [← h1, hX'_eq_bd]
      congr 1
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.blockDiagonal'_apply, hY_eq_toep]
    rw [← hX_re, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTinv_mul, Matrix.one_mul,
      Matrix.mul_assoc, hTinv_mul, Matrix.mul_one]

end BlockUpperToeplitz

end Papers.arxiv_2205_15682
