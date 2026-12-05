module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhi Jaiswal, Thomas Berger, Nutan Kumar
   Tomar, "Partial impulse observability of linear descriptor systems", arXiv:2201.07575v1,
   https://arxiv.org/abs/2201.07575, DOI: https://doi.org/10.1016/j.sysconle.2022.105352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KroneckerPencilReduction
public import Papers.arxiv_2201_07575.WongSequence
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Strict Equivalence Invariance, KCF Split Form, and Reduced KCF Matrices

This module proves strict-equivalence invariance of $\mathrm{rank}\,\mathcal{F}_l$ and
$\mathrm{rank}\,\mathcal{F}_{l,L}$, recalls the Kronecker Canonical Form and
Remark 1, combines KCF with the $\epsilon$-block splitting, and
defines the reduced KCF block matrices $B_C(l), B_L(l)$ (`main.tex:441-536`) from Jaiswal, Berger,
and Tomar (`arXiv:2201.07575v1`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_07575

open Matrix

/-! ### 1. Strict-equivalence invariance of $\mathrm{rank}\,\mathcal{F}_l$ -/

theorem rank_eq_of_ker_equiv_dim {K : Type*} [Field K] {α₁ β₁ α₂ β₂ : Type*}
    [Fintype β₁] [Fintype β₂]
    (M₁ : Matrix α₁ β₁ K) (M₂ : Matrix α₂ β₂ K)
    (hcard : Fintype.card β₁ = Fintype.card β₂)
    (e : LinearMap.ker M₁.mulVecLin ≃ₗ[K] LinearMap.ker M₂.mulVecLin) :
    M₁.rank = M₂.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M₂.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card K, hcard] at h1
  rw [Module.finrank_fintype_fun_eq_card K] at h2
  have hk := e.finrank_eq
  change M₁.rank + Module.finrank K (LinearMap.ker M₁.mulVecLin) = Fintype.card β₂ at h1
  change M₂.rank + Module.finrank K (LinearMap.ker M₂.mulVecLin) = Fintype.card β₂ at h2
  omega

private theorem mem_ker_blockMatF_strictEquiv {K : Type*} [Field K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) (l : ℕ)
    (uP : (Matrix (Fin m) (Fin m) K)ˣ) (Q : Matrix (Fin n) (Fin n) K)
    (v : Fin l × Fin n → K) :
    v ∈ LinearMap.ker (blockMatF (uP.val * E * Q) (uP.val * A * Q) (C * Q) l).mulVecLin ↔
      (fun q : Fin l × Fin n ↦ (Q *ᵥ fun b ↦ v (q.1, b)) q.2) ∈
        LinearMap.ker (blockMatF E A C l).mulVecLin := by
  have hunit : ∀ w : Fin m → K, uP.val *ᵥ w = 0 ↔ w = 0 := fun w ↦
    ⟨fun h ↦ by simpa [mulVec_mulVec, uP.inv_val] using congrArg (uP.inv *ᵥ ·) h,
     fun h ↦ by rw [h, mulVec_zero]⟩
  rw [blockMatF_def, blockMatF_def, mem_ker_blockBidiag, mem_ker_blockBidiag]
  refine forall_congr' fun i ↦ ?_
  split_ifs with h
  · constructor
    · intro hi; ext a; cases a with
      | inl a =>
        have h' : uP.val *ᵥ (E *ᵥ (Q *ᵥ fun b ↦ v (i, b)) +
            A *ᵥ (Q *ᵥ fun b ↦ v (⟨i.1 + 1, h⟩, b))) = 0 := by
          ext r
          simpa [barE_def, barA_def, Matrix.fromRows_mulVec, mulVec_add, mulVec_mulVec,
            Matrix.mul_assoc] using congrFun hi (Sum.inl r)
        simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using congrFun ((hunit _).mp h') a
      | inr a =>
        simpa [barE_def, barA_def, Matrix.fromRows_mulVec, mulVec_mulVec] using
          congrFun hi (Sum.inr a)
    · intro hi; ext a; cases a with
      | inl a =>
        have h0 : E *ᵥ (Q *ᵥ fun b ↦ v (i, b)) +
            A *ᵥ (Q *ᵥ fun b ↦ v (⟨i.1 + 1, h⟩, b)) = 0 := by
          ext r
          simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using congrFun hi (Sum.inl r)
        simpa [barE_def, barA_def, Matrix.fromRows_mulVec, mulVec_add, mulVec_mulVec,
          Matrix.mul_assoc] using congrFun ((hunit _).mpr h0) a
      | inr a =>
        simpa [barE_def, barA_def, Matrix.fromRows_mulVec, mulVec_mulVec] using
          congrFun hi (Sum.inr a)
  · constructor
    · intro hi; ext a; cases a with
      | inl a =>
        have h' : uP.val *ᵥ (E *ᵥ (Q *ᵥ fun b ↦ v (i, b))) = 0 := by
          ext r
          simpa [barE_def, Matrix.fromRows_mulVec, mulVec_mulVec, Matrix.mul_assoc] using
            congrFun hi (Sum.inl r)
        simpa [barE_def, Matrix.fromRows_mulVec] using congrFun ((hunit _).mp h') a
      | inr a => simp [barE_def, Matrix.fromRows_mulVec]
    · intro hi; ext a; cases a with
      | inl a =>
        have h0 : E *ᵥ (Q *ᵥ fun b ↦ v (i, b)) = 0 := by
          ext r; simpa [barE_def, Matrix.fromRows_mulVec] using congrFun hi (Sum.inl r)
        simpa [barE_def, Matrix.fromRows_mulVec, mulVec_mulVec, Matrix.mul_assoc] using
          congrFun ((hunit _).mpr h0) a
      | inr a => simp [barE_def, Matrix.fromRows_mulVec]

/-- Strict pencil equivalence preserves $\mathrm{rank}\,\mathcal{F}_l$. -/
theorem rank_blockMatF_strictEquiv {K : Type*} [Field K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) (l : ℕ)
    (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K)
    (hP : IsUnit P) (hQ : IsUnit Q) :
    (blockMatF (P * E * Q) (P * A * Q) (C * Q) l).rank = (blockMatF E A C l).rank := by
  rcases hP with ⟨uP, rfl⟩; rcases hQ with ⟨uQ, rfl⟩
  refine rank_eq_of_ker_equiv_dim _ _ rfl
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨fun q ↦ (uQ.val *ᵥ fun b ↦ v (q.1, b)) q.2,
          (mem_ker_blockMatF_strictEquiv E A C l uP uQ.val v).mp hv⟩
      map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ ↦ Subtype.ext <| funext fun q ↦
        congrFun (mulVec_add uQ.val (fun b ↦ v₁ (q.1, b)) (fun b ↦ v₂ (q.1, b))) q.2
      map_smul' := fun c ⟨v, _⟩ ↦ Subtype.ext <| funext fun q ↦
        congrFun (mulVec_smul uQ.val c (fun b ↦ v (q.1, b))) q.2
      invFun := fun ⟨w, hw⟩ ↦
        ⟨fun q ↦ (uQ.inv *ᵥ fun b ↦ w (q.1, b)) q.2,
          (mem_ker_blockMatF_strictEquiv E A C l uP uQ.val _).mpr <| by
            rwa [show (fun q : Fin l × Fin n ↦ (uQ.val *ᵥ fun b ↦
                (uQ.inv *ᵥ fun c ↦ w (q.1, c)) b) q.2) = w from
              funext fun ⟨i, j⟩ ↦ by simp [mulVec_mulVec]]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun ⟨i, j⟩ ↦ by
        simp [mulVec_mulVec]
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun ⟨i, j⟩ ↦ by
        simp [mulVec_mulVec] }

/-- Strict pencil equivalence preserves $\mathrm{rank}\,\mathcal{F}_{l,L}$. -/
theorem rank_blockMatFL_strictEquiv {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (l : ℕ)
    (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K)
    (hP : IsUnit P) (hQ : IsUnit Q) :
    (blockMatFL (P * E * Q) (P * A * Q) (C * Q) (L * Q) l).rank =
      (blockMatFL E A C L l).rank := by
  rcases hP with ⟨uP, rfl⟩; rcases hQ with ⟨uQ, rfl⟩
  have hunit : ∀ w : Fin m → K, uP.val *ᵥ w = 0 ↔ w = 0 := fun w ↦
    ⟨fun h ↦ by simpa [mulVec_mulVec, uP.inv_val] using congrArg (uP.inv *ᵥ ·) h,
     fun h ↦ by rw [h, mulVec_zero]⟩
  have hmem : ∀ v : Fin l × Fin n → K,
      v ∈ LinearMap.ker (blockMatFL (uP.val * E * uQ.val) (uP.val * A * uQ.val)
        (C * uQ.val) (L * uQ.val) l).mulVecLin ↔
      (fun q : Fin l × Fin n ↦ (uQ.val *ᵥ fun b ↦ v (q.1, b)) q.2) ∈
        LinearMap.ker (blockMatFL E A C L l).mulVecLin := fun v ↦ by
    rw [blockMatFL_def, blockMatFL_def, mem_ker_blockBidiag, mem_ker_blockBidiag]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h
    · constructor
      · intro hi; ext a; rcases a with (a | a) | a
        · have h' : uP.val *ᵥ (E *ᵥ (uQ.val *ᵥ fun b ↦ v (i, b)) +
              A *ᵥ (uQ.val *ᵥ fun b ↦ v (⟨i.1 + 1, h⟩, b))) = 0 := by
            ext k
            simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec, mulVec_add,
              mulVec_mulVec, Matrix.mul_assoc] using congrFun hi (Sum.inl (Sum.inl k))
          simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec] using
            congrFun ((hunit _).mp h') a
        · simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
            mulVec_mulVec] using congrFun hi (Sum.inl (Sum.inr a))
        · simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
            mulVec_mulVec] using congrFun hi (Sum.inr a)
      · intro hi; ext a; rcases a with (a | a) | a
        · have h0 : E *ᵥ (uQ.val *ᵥ fun b ↦ v (i, b)) +
              A *ᵥ (uQ.val *ᵥ fun b ↦ v (⟨i.1 + 1, h⟩, b)) = 0 := by
            ext k
            simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec] using
              congrFun hi (Sum.inl (Sum.inl k))
          simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec, mulVec_add,
            mulVec_mulVec, Matrix.mul_assoc] using congrFun ((hunit _).mpr h0) a
        · simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
            mulVec_mulVec] using congrFun hi (Sum.inl (Sum.inr a))
        · simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
            mulVec_mulVec] using congrFun hi (Sum.inr a)
    · constructor
      · intro hi; ext a; rcases a with (a | a) | a
        · have h' : uP.val *ᵥ (E *ᵥ (uQ.val *ᵥ fun b ↦ v (i, b))) = 0 := by
            ext k
            simpa [barE₁_def, barE_def, Matrix.fromRows_mulVec, mulVec_mulVec,
              Matrix.mul_assoc] using congrFun hi (Sum.inl (Sum.inl k))
          simpa [barE₁_def, barE_def, Matrix.fromRows_mulVec] using
            congrFun ((hunit _).mp h') a
        · simp [barE₁_def, barE_def, Matrix.fromRows_mulVec]
        · simp [barE₁_def, barE_def, Matrix.fromRows_mulVec]
      · intro hi; ext a; rcases a with (a | a) | a
        · have h0 : E *ᵥ (uQ.val *ᵥ fun b ↦ v (i, b)) = 0 := by
            ext k
            simpa [barE₁_def, barE_def, Matrix.fromRows_mulVec] using
              congrFun hi (Sum.inl (Sum.inl k))
          simpa [barE₁_def, barE_def, Matrix.fromRows_mulVec, mulVec_mulVec,
            Matrix.mul_assoc] using congrFun ((hunit _).mpr h0) a
        · simp [barE₁_def, barE_def, Matrix.fromRows_mulVec]
        · simp [barE₁_def, barE_def, Matrix.fromRows_mulVec]
  refine rank_eq_of_ker_equiv_dim _ _ rfl
    { toFun := fun ⟨v, hv⟩ ↦ ⟨fun q ↦ (uQ.val *ᵥ fun b ↦ v (q.1, b)) q.2, (hmem v).mp hv⟩
      map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ ↦ Subtype.ext <| funext fun q ↦
        congrFun (mulVec_add uQ.val (fun b ↦ v₁ (q.1, b)) (fun b ↦ v₂ (q.1, b))) q.2
      map_smul' := fun c ⟨v, _⟩ ↦ Subtype.ext <| funext fun q ↦
        congrFun (mulVec_smul uQ.val c (fun b ↦ v (q.1, b))) q.2
      invFun := fun ⟨w, hw⟩ ↦
        ⟨fun q ↦ (uQ.inv *ᵥ fun b ↦ w (q.1, b)) q.2,
          (hmem _).mpr <| by
            rwa [show (fun q : Fin l × Fin n ↦ (uQ.val *ᵥ fun b ↦
                (uQ.inv *ᵥ fun c ↦ w (q.1, c)) b) q.2) = w from
              funext fun ⟨i, j⟩ ↦ by simp [mulVec_mulVec]]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun ⟨i, j⟩ ↦ by
        simp [mulVec_mulVec]
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun ⟨i, j⟩ ↦ by
        simp [mulVec_mulVec] }

/-! ### 2. Split KCF decomposition and block column projections -/

/-- Column index embedding for the $x_1$-block inside a split-KCF state vector. -/
def kcfCol1 {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin mε) : Fin n :=
  Fin.cast hn (Fin.castAdd nη (Fin.castAdd nσ (Fin.castAdd nf (Fin.cast hε (Fin.castAdd pε j)))))

theorem kcfCol1_def {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin mε) :
    kcfCol1 hε hn j =
      Fin.cast hn (Fin.castAdd nη (Fin.castAdd nσ (Fin.castAdd nf
        (Fin.cast hε (Fin.castAdd pε j))))) := by rfl

/-- Column index embedding for the $x_2$-block inside a split-KCF state vector. -/
def kcfCol2 {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin pε) : Fin n :=
  Fin.cast hn (Fin.castAdd nη (Fin.castAdd nσ (Fin.castAdd nf (Fin.cast hε (Fin.natAdd mε j)))))

theorem kcfCol2_def {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin pε) :
    kcfCol2 hε hn j =
      Fin.cast hn (Fin.castAdd nη (Fin.castAdd nσ (Fin.castAdd nf
        (Fin.cast hε (Fin.natAdd mε j))))) := by rfl

/-- Column index embedding for the $x_f$-block inside a KCF state vector. -/
def kcfColF {nε nf nσ nη n : ℕ} (hn : nε + nf + nσ + nη = n) (j : Fin nf) : Fin n :=
  Fin.cast hn (Fin.castAdd nη (Fin.castAdd nσ (Fin.natAdd nε j)))

theorem kcfColF_def {nε nf nσ nη n : ℕ} (hn : nε + nf + nσ + nη = n) (j : Fin nf) :
    kcfColF hn j = Fin.cast hn (Fin.castAdd nη (Fin.castAdd nσ (Fin.natAdd nε j))) := by rfl

/-- Column index embedding for the $x_\sigma$-block inside a KCF state vector. -/
def kcfColSigma {nε nf nσ nη n : ℕ} (hn : nε + nf + nσ + nη = n) (j : Fin nσ) : Fin n :=
  Fin.cast hn (Fin.castAdd nη (Fin.natAdd (nε + nf) j))

theorem kcfColSigma_def {nε nf nσ nη n : ℕ} (hn : nε + nf + nσ + nη = n) (j : Fin nσ) :
    kcfColSigma hn j = Fin.cast hn (Fin.castAdd nη (Fin.natAdd (nε + nf) j)) := by rfl

/-- Column index embedding for the $x_\eta$-block inside a KCF state vector. -/
def kcfColEta {nε nf nσ nη n : ℕ} (hn : nε + nf + nσ + nη = n) (j : Fin nη) : Fin n :=
  Fin.cast hn (Fin.natAdd (nε + nf + nσ) j)

theorem kcfColEta_def {nε nf nσ nη n : ℕ} (hn : nε + nf + nσ + nη = n) (j : Fin nη) :
    kcfColEta hn j = Fin.cast hn (Fin.natAdd (nε + nf + nσ) j) := by rfl

/-- $x_1$-column submatrix (`C₁` or `L₁` in ). -/
def kcfSub1 {K : Type*} {q mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    Matrix (Fin q) (Fin mε) K :=
  M.submatrix id (kcfCol1 hε hn)

/-- $x_2$-column submatrix (`C₂` or `L₂` in ). -/
def kcfSub2 {K : Type*} {q mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    Matrix (Fin q) (Fin pε) K :=
  M.submatrix id (kcfCol2 hε hn)

/-- $x_f$-column submatrix (`C_f` or `L_f` in , ). -/
def kcfSubF {K : Type*} {q nε nf nσ nη n : ℕ}
    (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    Matrix (Fin q) (Fin nf) K :=
  M.submatrix id (kcfColF hn)

/-- $x_\sigma$-column submatrix (`C_\sigma` or `L_\sigma` in , ). -/
def kcfSubSigma {K : Type*} {q nε nf nσ nη n : ℕ}
    (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    Matrix (Fin q) (Fin nσ) K :=
  M.submatrix id (kcfColSigma hn)

/-- $x_\eta$-column submatrix (`C_\eta` or `L_\eta` in , ). -/
def kcfSubEta {K : Type*} {q nε nf nσ nη n : ℕ}
    (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    Matrix (Fin q) (Fin nη) K :=
  M.submatrix id (kcfColEta hn)

theorem kcfSub1_def {K : Type*} {q mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    kcfSub1 hε hn M = M.submatrix id (kcfCol1 hε hn) := by rfl

theorem kcfSub2_def {K : Type*} {q mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    kcfSub2 hε hn M = M.submatrix id (kcfCol2 hε hn) := by rfl

theorem kcfSubF_def {K : Type*} {q nε nf nσ nη n : ℕ}
    (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    kcfSubF hn M = M.submatrix id (kcfColF hn) := by rfl

theorem kcfSubSigma_def {K : Type*} {q nε nf nσ nη n : ℕ}
    (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    kcfSubSigma hn M = M.submatrix id (kcfColSigma hn) := by rfl

theorem kcfSubEta_def {K : Type*} {q nε nf nσ nη n : ℕ}
    (hn : nε + nf + nσ + nη = n) (M : Matrix (Fin q) (Fin n) K) :
    kcfSubEta hn M = M.submatrix id (kcfColEta hn) := by rfl

/-- Equivalence decomposing `Fin n` into the five split-KCF column blocks. -/
def kcfColEquiv {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n) :
    (((Fin mε ⊕ Fin pε) ⊕ Fin nf) ⊕ Fin nσ) ⊕ Fin nη ≃ Fin n :=
  (((((finSumFinEquiv.trans (finCongr hε)).sumCongr (Equiv.refl (Fin nf))).trans
      finSumFinEquiv).sumCongr (Equiv.refl (Fin nσ))).trans finSumFinEquiv).sumCongr
      (Equiv.refl (Fin nη)) |>.trans (finSumFinEquiv.trans (finCongr hn))

@[simp]
theorem kcfColEquiv_1 {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin mε) :
    kcfColEquiv hε hn (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) = kcfCol1 hε hn j := by
  ext; simp [kcfColEquiv, kcfCol1]

@[simp]
theorem kcfColEquiv_2 {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin pε) :
    kcfColEquiv hε hn (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) = kcfCol2 hε hn j := by
  ext; simp [kcfColEquiv, kcfCol2]

@[simp]
theorem kcfColEquiv_F {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin nf) :
    kcfColEquiv hε hn (Sum.inl (Sum.inl (Sum.inr j))) = kcfColF hn j := by
  ext; simp [kcfColEquiv, kcfColF]

@[simp]
theorem kcfColEquiv_Sigma {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε)
    (hn : nε + nf + nσ + nη = n) (j : Fin nσ) :
    kcfColEquiv hε hn (Sum.inl (Sum.inr j)) = kcfColSigma hn j := by
  ext; simp [kcfColEquiv, kcfColSigma]

@[simp]
theorem kcfColEquiv_Eta {mε pε nε nf nσ nη n : ℕ} (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (j : Fin nη) :
    kcfColEquiv hε hn (Sum.inr j) = kcfColEta hn j := by
  ext; simp [kcfColEquiv, kcfColEta]

/-- Block decomposition of a finite sum over `Fin n` into the five split-KCF blocks. -/
theorem sum_kcf_blocks {M : Type*} [AddCommMonoid M] {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n) (f : Fin n → M) :
    ∑ j : Fin n, f j =
      (∑ j : Fin mε, f (kcfCol1 hε hn j)) + (∑ j : Fin pε, f (kcfCol2 hε hn j)) +
      (∑ j : Fin nf, f (kcfColF hn j)) + (∑ j : Fin nσ, f (kcfColSigma hn j)) +
      (∑ j : Fin nη, f (kcfColEta hn j)) := by
  rw [← (kcfColEquiv hε hn).sum_comp]
  simp only [Fintype.sum_sum_type, kcfColEquiv_1, kcfColEquiv_2, kcfColEquiv_F, kcfColEquiv_Sigma,
    kcfColEquiv_Eta]

/-- Block decomposition of `M *ᵥ v` along the five split-KCF column blocks. -/
theorem mulVec_kcf_decomp {K : Type*} [Semiring K] {q mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (M : Matrix (Fin q) (Fin n) K) (v : Fin n → K) :
    M *ᵥ v =
      kcfSub1 hε hn M *ᵥ (v ∘ kcfCol1 hε hn) + kcfSub2 hε hn M *ᵥ (v ∘ kcfCol2 hε hn) +
      kcfSubF hn M *ᵥ (v ∘ kcfColF hn) + kcfSubSigma hn M *ᵥ (v ∘ kcfColSigma hn) +
      kcfSubEta hn M *ᵥ (v ∘ kcfColEta hn) := by
  ext a
  simp only [Pi.add_apply, mulVec, dotProduct, kcfSub1, kcfSub2, kcfSubF, kcfSubSigma, kcfSubEta,
    submatrix_apply, id_eq, Function.comp_apply]
  exact sum_kcf_blocks hε hn (fun j ↦ M a j * v j)

/-- **Lemma 1** (, `main.tex:131-139`): Kronecker Canonical Form (KCF) for arbitrary
rectangular matrix pencils over an algebraically closed field. -/
theorem lemma1_kroneckerCanonicalForm {m n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (E A : Matrix (Fin m) (Fin n) K) :
    ∃ (pε mε nε nf nσ pf pσ pη mη nη : ℕ)
      (ε : Fin pε → ℕ) (hmε : ∑ i, ε i = mε) (hnε : ∑ i, (ε i + 1) = nε)
      (rf : Fin pf → ℕ) (μf : Fin pf → K) (hsum_f : ∑ i, rf i = nf)
      (rσ : Fin pσ → ℕ) (hsum_σ : ∑ i, rσ i = nσ)
      (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
      (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
      (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K),
      (∀ i, 0 < rf i) ∧ (∀ i, 0 < rσ i) ∧ IsUnit P ∧ IsUnit Q ∧
      P * E * Q = blockDiag4 hm hn
        (kroneckerEpsPencilE ε hmε hnε)
        (1 : Matrix (Fin nf) (Fin nf) K)
        (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
        (kroneckerEtaPencilE η hmη hnη) ∧
      P * A * Q = blockDiag4 hm hn
        (kroneckerEpsPencilA ε hmε hnε)
        (jordanNormalMatrix rf μf hsum_f)
        (1 : Matrix (Fin nσ) (Fin nσ) K)
        (kroneckerEtaPencilA η hmη hnη) :=
  exists_kroneckerCanonicalForm E A

/-- **Remark 1** (, `main.tex:141-143`): A matrix pencil `(E, A)` is regular if and
only if its KCF has no $\epsilon$- or $\eta$-blocks (reducing to Weierstrass canonical form). -/
theorem isRegularRectPencil_iff_no_singular_blocks
    {m n pε mε nε nf nσ pf pσ pη mη nη : ℕ} {K : Type*} [Field K]
    {E A : Matrix (Fin m) (Fin n) K}
    {ε : Fin pε → ℕ} {hmε : ∑ i, ε i = mε} {hnε : ∑ i, (ε i + 1) = nε}
    {rf : Fin pf → ℕ} {μf : Fin pf → K} {hsum_f : ∑ i, rf i = nf}
    {rσ : Fin pσ → ℕ} {hsum_σ : ∑ i, rσ i = nσ}
    {η : Fin pη → ℕ} {hmη : ∑ i, (η i + 1) = mη} {hnη : ∑ i, η i = nη}
    {hm : mε + nf + nσ + mη = m} {hn : nε + nf + nσ + nη = n}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin n) (Fin n) K}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hE : P * E * Q = blockDiag4 hm hn
      (kroneckerEpsPencilE ε hmε hnε)
      (1 : Matrix (Fin nf) (Fin nf) K)
      (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
      (kroneckerEtaPencilE η hmη hnη))
    (hA : P * A * Q = blockDiag4 hm hn
      (kroneckerEpsPencilA ε hmε hnε)
      (jordanNormalMatrix rf μf hsum_f)
      (1 : Matrix (Fin nσ) (Fin nσ) K)
      (kroneckerEtaPencilA η hmη hnη)) :
    IsRegularRectPencil E A ↔ pε = 0 ∧ pη = 0 :=
  isRegularRectPencil_iff_kronecker_no_singular_blocks hP hQ hE hA

/-- Split Kronecker Canonical Form: every matrix pencil `(E, A)` over an algebraically closed field
`K` is strictly equivalent to a four-block diagonal pencil whose $\epsilon$-block is already split
as `([I_{mε}, 0], [A₁, A₂])` with `A₁ ^ mε = 0`, `Jσ ^ nσ = 0`, and `Eη` having full column rank.
Combines Lemma 1 and Equation (5). -/
theorem exists_split_kroneckerCanonicalForm {m n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (E A : Matrix (Fin m) (Fin n) K) :
    ∃ (pε mε nε nf nσ pf pσ pη mη nη : ℕ)
      (hε : mε + pε = nε)
      (rf : Fin pf → ℕ) (μf : Fin pf → K) (hsum_f : ∑ i, rf i = nf)
      (rσ : Fin pσ → ℕ) (hsum_σ : ∑ i, rσ i = nσ)
      (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
      (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
      (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
      (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K),
      A₁ ^ mε = 0 ∧ (jordanNormalMatrix (R := K) rσ (fun _ ↦ 0) hsum_σ) ^ nσ = 0 ∧
      IsUnit P ∧ IsUnit Q ∧
      P * E * Q = blockDiag4 hm hn
        (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) (0 : Matrix (Fin mε) (Fin pε) K))
        (1 : Matrix (Fin nf) (Fin nf) K)
        (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
        (kroneckerEtaPencilE η hmη hnη) ∧
      P * A * Q = blockDiag4 hm hn
        (horizCat hε A₁ A₂)
        (jordanNormalMatrix rf μf hsum_f)
        (1 : Matrix (Fin nσ) (Fin nσ) K)
        (kroneckerEtaPencilA η hmη hnη) := by
  obtain ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, ε, hmε, hnε, rf, μf, hsum_f, rσ, hsum_σ,
    η, hmη, hnη, hm, hn, P, Q₀, _, _, hP, hQ₀, hE₀, hA₀⟩ :=
    exists_kroneckerCanonicalForm E A
  have hε : mε + pε = nε := by
    rw [← hmε, ← hnε, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  obtain ⟨Qε, hQε, hEε, hAε⟩ := exists_unit_kroneckerEpsPencil_split (R := K) ε hmε hnε hε
  let Qsplit : Matrix (Fin n) (Fin n) K := blockDiag4 hn hn Qε 1 1 1
  have hQsplit : IsUnit Qsplit := isUnit_blockDiag4 hn hQε isUnit_one isUnit_one isUnit_one
  refine ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, hε, rf, μf, hsum_f, rσ, hsum_σ, η, hmη, hnη,
    hm, hn, jordanNormalMatrix ε (fun _ ↦ 0) hmε, kroneckerEpsSplitRight ε hmε, P, Q₀ * Qsplit,
    jordanNormalMatrix_zero_pow_eq_zero ε hmε, jordanNormalMatrix_zero_pow_eq_zero rσ hsum_σ,
    hP, hQ₀.mul hQsplit, ?_, ?_⟩
  · calc P * E * (Q₀ * Qsplit) = (P * E * Q₀) * Qsplit := by simp only [Matrix.mul_assoc]
      _ = blockDiag4 hm hn (horizCat hε 1 0) 1 (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
            (kroneckerEtaPencilE η hmη hnη) := by
          rw [hE₀, blockDiag4_mul, hEε, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  · calc P * A * (Q₀ * Qsplit) = (P * A * Q₀) * Qsplit := by simp only [Matrix.mul_assoc]
      _ = blockDiag4 hm hn
            (horizCat hε (jordanNormalMatrix ε (fun _ ↦ 0) hmε) (kroneckerEpsSplitRight ε hmε))
            (jordanNormalMatrix rf μf hsum_f) 1 (kroneckerEtaPencilA η hmη hnη) := by
          rw [hA₀, blockDiag4_mul, hAε, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]

/-! ### 3. Reduced KCF block matrices (--, `main.tex:468-536`) -/

/-- Upper block of the reduced KCF matrix (`main.tex:525-535`) with $k$ block rows ($l = k + 1$):
for a matrix $M$ with blocks $(M_1, M_2, M_\sigma)$, row $i \in \mathrm{Fin}\,k$ maps
$(u, w_0, \dots, w_{k-1})$ to
$M_\sigma J_\sigma^{i+1} u + M_2 w_i + \sum_{j = i+1}^{k-1} M_1 A_1^{j-i-1} A_2 w_j$. -/
def kcfRedUpper {K : Type*} [Semiring K] {q mε pε nσ : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
    (Mσ : Matrix (Fin q) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ) :
    Matrix (Fin k × Fin q) (Fin nσ ⊕ (Fin k × Fin pε)) K :=
  fun ⟨i, a⟩ col ↦
    match col with
    | Sum.inl c => (Mσ * Jσ ^ (i.1 + 1)) a c
    | Sum.inr ⟨j, b⟩ =>
      if i.1 = j.1 then M₂ a b
      else if i.1 < j.1 then (M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) a b
      else 0

theorem kcfRedUpper_def {K : Type*} [Semiring K] {q mε pε nσ : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
    (Mσ : Matrix (Fin q) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ) :
    kcfRedUpper M₁ M₂ Mσ A₁ A₂ Jσ k =
      fun ⟨i, a⟩ col ↦
        match col with
        | Sum.inl c => (Mσ * Jσ ^ (i.1 + 1)) a c
        | Sum.inr ⟨j, b⟩ =>
          if i.1 = j.1 then M₂ a b
          else if i.1 < j.1 then (M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) a b
          else 0 := by rfl

/-- Reduced KCF $C$-matrix with bottom row $[J_\sigma^{k+1}, 0]$ (, ,
, , ,  for $l = k + 1$). -/
def kcfRedC {K : Type*} [Semiring K] {p mε pε nσ : ℕ}
    (C₁ : Matrix (Fin p) (Fin mε) K) (C₂ : Matrix (Fin p) (Fin pε) K)
    (Cσ : Matrix (Fin p) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ) :
    Matrix ((Fin k × Fin p) ⊕ Fin nσ) (Fin nσ ⊕ (Fin k × Fin pε)) K :=
  Matrix.fromRows
    (kcfRedUpper C₁ C₂ Cσ A₁ A₂ Jσ k)
    (fun a col ↦ match col with | Sum.inl c => (Jσ ^ (k + 1)) a c | Sum.inr _ => 0)

theorem kcfRedC_def {K : Type*} [Semiring K] {p mε pε nσ : ℕ}
    (C₁ : Matrix (Fin p) (Fin mε) K) (C₂ : Matrix (Fin p) (Fin pε) K)
    (Cσ : Matrix (Fin p) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ) :
    kcfRedC C₁ C₂ Cσ A₁ A₂ Jσ k =
      Matrix.fromRows (kcfRedUpper C₁ C₂ Cσ A₁ A₂ Jσ k)
        (fun a col ↦ match col with | Sum.inl c => (Jσ ^ (k + 1)) a c | Sum.inr _ => 0) := by rfl

/-- Reduced KCF $(C, L)$-matrix. -/
def kcfRedCL {K : Type*} [Semiring K] {p r mε pε nσ : ℕ}
    (C₁ : Matrix (Fin p) (Fin mε) K) (C₂ : Matrix (Fin p) (Fin pε) K)
    (Cσ : Matrix (Fin p) (Fin nσ) K)
    (L₁ : Matrix (Fin r) (Fin mε) K) (L₂ : Matrix (Fin r) (Fin pε) K)
    (Lσ : Matrix (Fin r) (Fin nσ) K)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ) :
    Matrix (((Fin k × Fin p) ⊕ Fin nσ) ⊕ (Fin k × Fin r)) (Fin nσ ⊕ (Fin k × Fin pε)) K :=
  Matrix.fromRows (kcfRedC C₁ C₂ Cσ A₁ A₂ Jσ k) (kcfRedUpper L₁ L₂ Lσ A₁ A₂ Jσ k)

theorem kcfRedCL_def {K : Type*} [Semiring K] {p r mε pε nσ : ℕ}
    (C₁ : Matrix (Fin p) (Fin mε) K) (C₂ : Matrix (Fin p) (Fin pε) K)
    (Cσ : Matrix (Fin p) (Fin nσ) K)
    (L₁ : Matrix (Fin r) (Fin mε) K) (L₂ : Matrix (Fin r) (Fin pε) K)
    (Lσ : Matrix (Fin r) (Fin nσ) K)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ) :
    kcfRedCL C₁ C₂ Cσ L₁ L₂ Lσ A₁ A₂ Jσ k =
      Matrix.fromRows (kcfRedC C₁ C₂ Cσ A₁ A₂ Jσ k) (kcfRedUpper L₁ L₂ Lσ A₁ A₂ Jσ k) := by rfl

/-- Action of `kcfRedUpper` on a split vector `Sum.elim u w`. -/
theorem kcfRedUpper_mulVec {K : Type*} [CommRing K] {q mε pε nσ : ℕ}
    (M₁ : Matrix (Fin q) (Fin mε) K) (M₂ : Matrix (Fin q) (Fin pε) K)
    (Mσ : Matrix (Fin q) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ)
    (u : Fin nσ → K) (w : Fin k × Fin pε → K) (i : Fin k) (a : Fin q) :
    (kcfRedUpper M₁ M₂ Mσ A₁ A₂ Jσ k *ᵥ Sum.elim u w) (i, a) =
      ((Mσ * Jσ ^ (i.1 + 1)) *ᵥ u) a + (M₂ *ᵥ fun b ↦ w (i, b)) a +
      ∑ j : Fin k, if i.1 < j.1 then
        ((M₁ * A₁ ^ (j.1 - i.1 - 1) * A₂) *ᵥ fun b ↦ w (j, b)) a else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    kcfRedUpper_def, Fintype.sum_prod_type]
  rw [add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ∑ b : Fin pε,
      (if i.1 = i.1 then M₂ a b else if i.1 < i.1 then (M₁ * A₁ ^ (i.1 - i.1 - 1) * A₂) a b
        else 0) * w (i, b) = ∑ b : Fin pε, M₂ a b * w (i, b) := by simp
  rw [hdiag]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
  by_cases hlt : i.1 < j.1
  · simp [hne, hlt]
  · simp [hne, hlt]

/-- Characterization of `LinearMap.ker (kcfRedC ... k).mulVecLin`. -/
theorem mem_ker_kcfRedC_iff {K : Type*} [Field K] {p mε pε nσ : ℕ}
    (C₁ : Matrix (Fin p) (Fin mε) K) (C₂ : Matrix (Fin p) (Fin pε) K)
    (Cσ : Matrix (Fin p) (Fin nσ) K) (A₁ : Matrix (Fin mε) (Fin mε) K)
    (A₂ : Matrix (Fin mε) (Fin pε) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K) (k : ℕ)
    (z : Fin nσ ⊕ (Fin k × Fin pε) → K) :
    z ∈ LinearMap.ker (kcfRedC C₁ C₂ Cσ A₁ A₂ Jσ k).mulVecLin ↔
      (kcfRedUpper C₁ C₂ Cσ A₁ A₂ Jσ k *ᵥ z = 0) ∧
      (Jσ ^ (k + 1) *ᵥ (z ∘ Sum.inl) = 0) := by
  let B : Matrix (Fin nσ) (Fin nσ ⊕ (Fin k × Fin pε)) K :=
    fun a col ↦ match col with | Sum.inl c => (Jσ ^ (k + 1)) a c | Sum.inr _ => 0
  have hB : B *ᵥ z = Jσ ^ (k + 1) *ᵥ (z ∘ Sum.inl) := by
    ext a
    simp [B, mulVec, dotProduct, Fintype.sum_sum_type]
  rw [LinearMap.mem_ker, mulVecLin_apply, kcfRedC_def]
  change Matrix.fromRows (kcfRedUpper C₁ C₂ Cσ A₁ A₂ Jσ k) B *ᵥ z = 0 ↔ _
  rw [Matrix.fromRows_mulVec, hB]
  constructor
  · intro h
    exact ⟨funext fun r ↦ congrFun h (Sum.inl r), funext fun a ↦ congrFun h (Sum.inr a)⟩
  · rintro ⟨h1, h2⟩
    ext r
    cases r with
    | inl r => exact congrFun h1 r
    | inr a => exact congrFun h2 a

end Papers.arxiv_2201_07575
