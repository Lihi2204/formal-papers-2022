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

public import Papers.arxiv_2201_07575.KCFReduction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# KCF Rank Reduction Formulas for $\mathcal{F}_l$ and $\mathcal{F}_{l,L}$

This module establishes the kernel equivalence between $\ker \mathcal{F}_{k+1}$ and
$\mathbb{K}^{p_\varepsilon} \times \ker B_C(k+1)$, and proves the general Kronecker canonical
form rank reduction formulas , , , , ,
, , and  (`main.tex:441-536`) from Jaiswal, Berger, and Tomar
(`arXiv:2201.07575v1`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_07575

open Matrix

private theorem mulVec_blockDiag4_apply {K : Type*} [Semiring K]
    {m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄ m n : ℕ}
    (hm : m₁ + m₂ + m₃ + m₄ = m) (hn : n₁ + n₂ + n₃ + n₄ = n)
    (M₁ : Matrix (Fin m₁) (Fin n₁) K) (M₂ : Matrix (Fin m₂) (Fin n₂) K)
    (M₃ : Matrix (Fin m₃) (Fin n₃) K) (M₄ : Matrix (Fin m₄) (Fin n₄) K)
    (v : Fin n → K) :
    (∀ i : Fin m₁, (blockDiag4 hm hn M₁ M₂ M₃ M₄ *ᵥ v)
        (Fin.cast hm (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.castAdd m₂ i)))) =
      (M₁ *ᵥ fun j ↦ v (Fin.cast hn (Fin.castAdd n₄ (Fin.castAdd n₃ (Fin.castAdd n₂ j))))) i) ∧
    (∀ i : Fin m₂, (blockDiag4 hm hn M₁ M₂ M₃ M₄ *ᵥ v)
        (Fin.cast hm (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.natAdd m₁ i)))) =
      (M₂ *ᵥ fun j ↦ v (Fin.cast hn (Fin.castAdd n₄ (Fin.castAdd n₃ (Fin.natAdd n₁ j))))) i) ∧
    (∀ i : Fin m₃, (blockDiag4 hm hn M₁ M₂ M₃ M₄ *ᵥ v)
        (Fin.cast hm (Fin.castAdd m₄ (Fin.natAdd (m₁ + m₂) i))) =
      (M₃ *ᵥ fun j ↦ v (Fin.cast hn (Fin.castAdd n₄ (Fin.natAdd (n₁ + n₂) j)))) i) ∧
    (∀ i : Fin m₄, (blockDiag4 hm hn M₁ M₂ M₃ M₄ *ᵥ v)
        (Fin.cast hm (Fin.natAdd (m₁ + m₂ + m₃) i)) =
      (M₄ *ᵥ fun j ↦ v (Fin.cast hn (Fin.natAdd (n₁ + n₂ + n₃) j))) i) := by
  have h2L : ∀ {a₁ a₂ b₁ b₂ a b : ℕ} (ha : a₁ + a₂ = a) (hb : b₁ + b₂ = b)
      (X : Matrix (Fin a₁) (Fin b₁) K) (Y : Matrix (Fin a₂) (Fin b₂) K) (w : Fin b → K)
      (i : Fin a₁), (blockDiag2 ha hb X Y *ᵥ w) (Fin.cast ha (Fin.castAdd a₂ i)) =
        (X *ᵥ fun j ↦ w (Fin.cast hb (Fin.castAdd b₂ j))) i := by
    intro a₁ a₂ b₁ b₂ a b ha hb X Y w i
    simp only [mulVec, dotProduct]
    rw [← (finSumFinEquiv.trans (finCongr hb)).sum_comp, Fintype.sum_sum_type]
    have h0 : ∑ j : Fin b₂, blockDiag2 ha hb X Y (Fin.cast ha (Fin.castAdd a₂ i))
        ((finSumFinEquiv.trans (finCongr hb)) (Sum.inr j)) *
        w ((finSumFinEquiv.trans (finCongr hb)) (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp [blockDiag2_def, finSumFinEquiv_apply_right]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp [finSumFinEquiv_apply_left]
  have h2R : ∀ {a₁ a₂ b₁ b₂ a b : ℕ} (ha : a₁ + a₂ = a) (hb : b₁ + b₂ = b)
      (X : Matrix (Fin a₁) (Fin b₁) K) (Y : Matrix (Fin a₂) (Fin b₂) K) (w : Fin b → K)
      (i : Fin a₂), (blockDiag2 ha hb X Y *ᵥ w) (Fin.cast ha (Fin.natAdd a₁ i)) =
        (Y *ᵥ fun j ↦ w (Fin.cast hb (Fin.natAdd b₁ j))) i := by
    intro a₁ a₂ b₁ b₂ a b ha hb X Y w i
    simp only [mulVec, dotProduct]
    rw [← (finSumFinEquiv.trans (finCongr hb)).sum_comp, Fintype.sum_sum_type]
    have h0 : ∑ j : Fin b₁, blockDiag2 ha hb X Y (Fin.cast ha (Fin.natAdd a₁ i))
        ((finSumFinEquiv.trans (finCongr hb)) (Sum.inl j)) *
        w ((finSumFinEquiv.trans (finCongr hb)) (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp [blockDiag2_def, finSumFinEquiv_apply_left]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp [finSumFinEquiv_apply_right]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [blockDiag4_def, h2L hm hn]; simpa using (h2L rfl rfl _ _ _ _).trans (h2L rfl rfl _ _ _ _)
  · rw [blockDiag4_def, h2L hm hn]; simpa using (h2L rfl rfl _ _ _ _).trans (h2R rfl rfl _ _ _ _)
  · rw [blockDiag4_def, h2L hm hn]; simpa using h2R rfl rfl _ _ _ _
  · rw [blockDiag4_def, h2R hm hn]

private theorem mulVec_horizCat_apply {K : Type*} [Semiring K] {m n₁ n₂ n : ℕ}
    (hn : n₁ + n₂ = n) (A : Matrix (Fin m) (Fin n₁) K) (B : Matrix (Fin m) (Fin n₂) K)
    (v : Fin n → K) :
    horizCat hn A B *ᵥ v =
      A *ᵥ (fun j ↦ v (Fin.cast hn (Fin.castAdd n₂ j))) +
      B *ᵥ (fun j ↦ v (Fin.cast hn (Fin.natAdd n₁ j))) := by
  ext i
  simp only [Pi.add_apply, mulVec, dotProduct]
  rw [← (finSumFinEquiv.trans (finCongr hn)).sum_comp, Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- Build a single KCF state vector from its five block components. -/
private def kcfVecBuild {K : Type*} {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (v₁ : Fin mε → K) (v₂ : Fin pε → K) (vf : Fin nf → K)
    (vσ : Fin nσ → K) (vη : Fin nη → K) : Fin n → K :=
  fun j ↦ match (kcfColEquiv hε hn).symm j with
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl a))) => v₁ a
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr a))) => v₂ a
    | Sum.inl (Sum.inl (Sum.inr a)) => vf a
    | Sum.inl (Sum.inr a) => vσ a
    | Sum.inr a => vη a

private theorem kcfVecBuild_col1 {K : Type*} {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (v₁ : Fin mε → K) (v₂ : Fin pε → K) (vf : Fin nf → K)
    (vσ : Fin nσ → K) (vη : Fin nη → K) (a : Fin mε) :
    kcfVecBuild hε hn v₁ v₂ vf vσ vη (kcfCol1 hε hn a) = v₁ a := by
  simp only [kcfVecBuild, ← kcfColEquiv_1 hε hn a, Equiv.symm_apply_apply]

private theorem kcfVecBuild_col2 {K : Type*} {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (v₁ : Fin mε → K) (v₂ : Fin pε → K) (vf : Fin nf → K)
    (vσ : Fin nσ → K) (vη : Fin nη → K) (a : Fin pε) :
    kcfVecBuild hε hn v₁ v₂ vf vσ vη (kcfCol2 hε hn a) = v₂ a := by
  simp only [kcfVecBuild, ← kcfColEquiv_2 hε hn a, Equiv.symm_apply_apply]

private theorem kcfVecBuild_colF {K : Type*} {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (v₁ : Fin mε → K) (v₂ : Fin pε → K) (vf : Fin nf → K)
    (vσ : Fin nσ → K) (vη : Fin nη → K) (a : Fin nf) :
    kcfVecBuild hε hn v₁ v₂ vf vσ vη (kcfColF hn a) = vf a := by
  simp only [kcfVecBuild, ← kcfColEquiv_F hε hn a, Equiv.symm_apply_apply]

private theorem kcfVecBuild_colSigma {K : Type*} {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (v₁ : Fin mε → K) (v₂ : Fin pε → K) (vf : Fin nf → K)
    (vσ : Fin nσ → K) (vη : Fin nη → K) (a : Fin nσ) :
    kcfVecBuild hε hn v₁ v₂ vf vσ vη (kcfColSigma hn a) = vσ a := by
  simp only [kcfVecBuild, ← kcfColEquiv_Sigma hε hn a, Equiv.symm_apply_apply]

private theorem kcfVecBuild_colEta {K : Type*} {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n)
    (v₁ : Fin mε → K) (v₂ : Fin pε → K) (vf : Fin nf → K)
    (vσ : Fin nσ → K) (vη : Fin nη → K) (a : Fin nη) :
    kcfVecBuild hε hn v₁ v₂ vf vσ vη (kcfColEta hn a) = vη a := by
  simp only [kcfVecBuild, ← kcfColEquiv_Eta hε hn a, Equiv.symm_apply_apply]

private theorem kcfVec_ext {K : Type*} {mε pε nε nf nσ nη n : ℕ}
    (hε : mε + pε = nε) (hn : nε + nf + nσ + nη = n) {u v : Fin n → K}
    (h1 : ∀ a, u (kcfCol1 hε hn a) = v (kcfCol1 hε hn a))
    (h2 : ∀ a, u (kcfCol2 hε hn a) = v (kcfCol2 hε hn a))
    (hf : ∀ a, u (kcfColF hn a) = v (kcfColF hn a))
    (hσ : ∀ a, u (kcfColSigma hn a) = v (kcfColSigma hn a))
    (hη : ∀ a, u (kcfColEta hn a) = v (kcfColEta hn a)) : u = v := by
  funext j
  obtain ⟨c, rfl⟩ := (kcfColEquiv hε hn).surjective j
  rcases c with (((a | a) | a) | a) | a
  · simpa using h1 a
  · simpa using h2 a
  · simpa using hf a
  · simpa using hσ a
  · simpa using hη a

private theorem kcf_ker_recurrence {K : Type*} [Field K]
    {mε pε nε nf nσ mη nη m n : ℕ}
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jf : Matrix (Fin nf) (Fin nf) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K)
    (Eη Aη : Matrix (Fin mη) (Fin nη) K)
    (hEη : LinearMap.ker Eη.mulVecLin = ⊥) (k : ℕ)
    (v : Fin (k + 1) × Fin n → K)
    (hstep : ∀ i : Fin (k + 1),
      if h : i.1 + 1 < k + 1 then
        blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη *ᵥ
            (fun b ↦ v (i, b)) +
          blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη *ᵥ
            (fun b ↦ v (⟨i.1 + 1, h⟩, b)) = 0
      else
        blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη *ᵥ
            (fun b ↦ v (i, b)) = 0) :
    (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfColF hn a)) = 0) ∧
    (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfColEta hn a)) = 0) ∧
    (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfColSigma hn a)) =
      (-1 : K) ^ i.1 • (Jσ ^ i.1 *ᵥ fun a ↦ v (0, kcfColSigma hn a))) ∧
    (Jσ ^ (k + 1) *ᵥ (fun a ↦ v (0, kcfColSigma hn a)) = 0) ∧
    (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfCol1 hε hn a)) =
      ∑ j : Fin k, if i.1 ≤ j.1 then
        (-1 : K) ^ (j.1 + 1 - i.1) •
          ((A₁ ^ (j.1 - i.1) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b))
      else 0) := by
  have hblk1 : ∀ i : Fin (k + 1),
      if h : i.1 + 1 < k + 1 then
        (fun a ↦ v (i, kcfCol1 hε hn a)) +
          A₁ *ᵥ (fun a ↦ v (⟨i.1 + 1, h⟩, kcfCol1 hε hn a)) +
          A₂ *ᵥ (fun b ↦ v (⟨i.1 + 1, h⟩, kcfCol2 hε hn b)) = 0
      else (fun a ↦ v (i, kcfCol1 hε hn a)) = 0 := fun i ↦ by
    have hi := hstep i
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hi
      ext a
      have ha := congrFun hi (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.castAdd nf a))))
      simp only [Pi.add_apply, Pi.zero_apply] at ha
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).1,
        (mulVec_blockDiag4_apply hm hn _ _ _ _ _).1,
        mulVec_horizCat_apply, mulVec_horizCat_apply, one_mulVec, zero_mulVec, add_zero] at ha
      simpa [kcfCol1_def, kcfCol2_def, add_assoc] using ha
    · simp only [h, ↓reduceDIte] at hi
      ext a
      have ha := congrFun hi (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.castAdd nf a))))
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).1, mulVec_horizCat_apply, one_mulVec,
        zero_mulVec, add_zero] at ha
      simpa [kcfCol1_def] using ha
  have hblkF : ∀ i : Fin (k + 1),
      if h : i.1 + 1 < k + 1 then
        (fun a ↦ v (i, kcfColF hn a)) + Jf *ᵥ (fun a ↦ v (⟨i.1 + 1, h⟩, kcfColF hn a)) = 0
      else (fun a ↦ v (i, kcfColF hn a)) = 0 := fun i ↦ by
    have hi := hstep i
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hi; ext a
      have ha := congrFun hi (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.natAdd mε a))))
      simp only [Pi.add_apply, Pi.zero_apply] at ha
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.1,
        (mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.1, one_mulVec] at ha
      simpa [kcfColF_def] using ha
    · simp only [h, ↓reduceDIte] at hi; ext a
      have ha := congrFun hi (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.natAdd mε a))))
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.1, one_mulVec] at ha
      simpa [kcfColF_def] using ha
  have hblkS : ∀ i : Fin (k + 1),
      if h : i.1 + 1 < k + 1 then
        Jσ *ᵥ (fun a ↦ v (i, kcfColSigma hn a)) + (fun a ↦ v (⟨i.1 + 1, h⟩, kcfColSigma hn a)) = 0
      else Jσ *ᵥ (fun a ↦ v (i, kcfColSigma hn a)) = 0 := fun i ↦ by
    have hi := hstep i
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hi; ext a
      have ha := congrFun hi (Fin.cast hm (Fin.castAdd mη (Fin.natAdd (mε + nf) a)))
      simp only [Pi.add_apply, Pi.zero_apply] at ha
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.1,
        (mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.1, one_mulVec] at ha
      simpa [kcfColSigma_def] using ha
    · simp only [h, ↓reduceDIte] at hi; ext a
      have ha := congrFun hi (Fin.cast hm (Fin.castAdd mη (Fin.natAdd (mε + nf) a)))
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.1] at ha
      simpa [kcfColSigma_def] using ha
  have hblkE : ∀ i : Fin (k + 1),
      if h : i.1 + 1 < k + 1 then
        Eη *ᵥ (fun a ↦ v (i, kcfColEta hn a)) +
          Aη *ᵥ (fun a ↦ v (⟨i.1 + 1, h⟩, kcfColEta hn a)) = 0
      else Eη *ᵥ (fun a ↦ v (i, kcfColEta hn a)) = 0 := fun i ↦ by
    have hi := hstep i
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hi; ext a
      have ha := congrFun hi (Fin.cast hm (Fin.natAdd (mε + nf + nσ) a))
      simp only [Pi.add_apply, Pi.zero_apply] at ha
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.2,
        (mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.2] at ha
      simpa [kcfColEta_def] using ha
    · simp only [h, ↓reduceDIte] at hi; ext a
      have ha := congrFun hi (Fin.cast hm (Fin.natAdd (mε + nf + nσ) a))
      rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.2] at ha
      simpa [kcfColEta_def] using ha
  have hF0 : ∀ d : ℕ, ∀ i : Fin (k + 1), k - i.1 = d → (fun a ↦ v (i, kcfColF hn a)) = 0 := by
    intro d; induction d with
    | zero =>
      intro i hi
      have hnot : ¬ i.1 + 1 < k + 1 := by omega
      simpa [hnot] using hblkF i
    | succ d ih =>
      intro i hi
      have hlt : i.1 + 1 < k + 1 := by omega
      have hrec := hblkF i; simp only [hlt, ↓reduceDIte] at hrec
      have hnext := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
      rw [hnext, mulVec_zero, add_zero] at hrec; exact hrec
  have hE0 : ∀ d : ℕ, ∀ i : Fin (k + 1), k - i.1 = d → (fun a ↦ v (i, kcfColEta hn a)) = 0 := by
    intro d; induction d with
    | zero =>
      intro i hi
      have hnot : ¬ i.1 + 1 < k + 1 := by omega
      have h0 : Eη *ᵥ (fun a ↦ v (i, kcfColEta hn a)) = 0 := by simpa [hnot] using hblkE i
      have hmem : (fun a ↦ v (i, kcfColEta hn a)) ∈ LinearMap.ker Eη.mulVecLin := h0
      rw [hEη] at hmem; exact hmem
    | succ d ih =>
      intro i hi
      have hlt : i.1 + 1 < k + 1 := by omega
      have hrec := hblkE i; simp only [hlt, ↓reduceDIte] at hrec
      have hnext := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
      rw [hnext, mulVec_zero, add_zero] at hrec
      have hmem : (fun a ↦ v (i, kcfColEta hn a)) ∈ LinearMap.ker Eη.mulVecLin := hrec
      rw [hEη] at hmem; exact hmem
  have hS : ∀ m' : ℕ, (hm' : m' < k + 1) →
      (fun a ↦ v (⟨m', hm'⟩, kcfColSigma hn a)) =
        (-1 : K) ^ m' • (Jσ ^ m' *ᵥ fun a ↦ v (0, kcfColSigma hn a)) := by
    intro m'; induction m' with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm'
      have hlt : m' + 1 < k + 1 := hm'
      have hrec := hblkS ⟨m', by omega⟩
      simp only [hlt, ↓reduceDIte] at hrec
      have hprev := ih (by omega)
      have heq : (fun a ↦ v (⟨m' + 1, hm'⟩, kcfColSigma hn a)) =
          -(Jσ *ᵥ fun a ↦ v (⟨m', by omega⟩, kcfColSigma hn a)) := eq_neg_of_add_eq_zero_right hrec
      rw [heq, hprev, mulVec_smul, mulVec_mulVec, ← pow_succ']
      ext a; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, pow_succ]; ring
  have hSlast : Jσ ^ (k + 1) *ᵥ (fun a ↦ v (0, kcfColSigma hn a)) = 0 := by
    have hlast := hblkS (Fin.last k)
    have hnot : ¬ (Fin.last k).1 + 1 < k + 1 := by simp
    simp only [hnot, ↓reduceDIte] at hlast
    rw [show Fin.last k = ⟨k, Nat.lt_succ_self k⟩ from rfl, hS k (Nat.lt_succ_self k),
      mulVec_smul, mulVec_mulVec, ← pow_succ'] at hlast
    exact (smul_eq_zero.mp hlast).resolve_left (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
  have h1 : ∀ d : ℕ, ∀ i : Fin (k + 1), k - i.1 = d →
      (fun a ↦ v (i, kcfCol1 hε hn a)) =
        ∑ j : Fin k, if i.1 ≤ j.1 then
          (-1 : K) ^ (j.1 + 1 - i.1) •
            ((A₁ ^ (j.1 - i.1) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b))
        else 0 := by
    intro d; induction d with
    | zero =>
      intro i hi
      have hnot : ¬ i.1 + 1 < k + 1 := by omega
      have h0 : (fun a ↦ v (i, kcfCol1 hε hn a)) = 0 := by simpa [hnot] using hblk1 i
      rw [h0]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ i.1 ≤ j.1 by omega]
    | succ d ih =>
      intro i hi
      have hlt : i.1 + 1 < k + 1 := by omega
      have hrec := hblk1 i; simp only [hlt, ↓reduceDIte] at hrec
      have hnext := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
      have hsol : (fun a ↦ v (i, kcfCol1 hε hn a)) =
          -(A₁ *ᵥ (fun a ↦ v (⟨i.1 + 1, hlt⟩, kcfCol1 hε hn a))) -
            A₂ *ᵥ (fun b ↦ v (⟨i.1 + 1, hlt⟩, kcfCol2 hε hn b)) := by
        exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left (by rw [← hrec]; abel))
      have hneg : -(∑ j : Fin k, A₁ *ᵥ (if i.1 + 1 ≤ j.1 then
            (-1 : K) ^ (j.1 + 1 - (i.1 + 1)) •
              ((A₁ ^ (j.1 - (i.1 + 1)) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b)) else 0)) =
          ∑ j : Fin k, -(A₁ *ᵥ (if i.1 + 1 ≤ j.1 then
            (-1 : K) ^ (j.1 + 1 - (i.1 + 1)) •
              ((A₁ ^ (j.1 - (i.1 + 1)) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b)) else 0)) := by
        rw [Finset.sum_neg_distrib]
      rw [hsol, hnext, mulVec_sum, hneg]
      let i0 : Fin k := ⟨i.1, by omega⟩
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hhead : (if i.1 ≤ i0.1 then
          (-1 : K) ^ (i0.1 + 1 - i.1) •
            ((A₁ ^ (i0.1 - i.1) * A₂) *ᵥ fun b ↦ v (i0.succ, kcfCol2 hε hn b)) else 0) =
          -(A₂ *ᵥ fun b ↦ v (⟨i.1 + 1, hlt⟩, kcfCol2 hε hn b)) := by
        have hsucc : i0.succ = ⟨i.1 + 1, hlt⟩ := Fin.ext rfl
        simp [i0, hsucc]
      rw [hhead, sub_eq_add_neg,
        add_comm (-(A₂ *ᵥ fun b ↦ v (⟨i.1 + 1, hlt⟩, kcfCol2 hε hn b)))]
      congr 1
      have hsplit2 : (∑ j : Fin k, -(A₁ *ᵥ if i.1 + 1 ≤ j.1 then
          (-1 : K) ^ (j.1 + 1 - (i.1 + 1)) •
            ((A₁ ^ (j.1 - (i.1 + 1)) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b))
          else 0)) =
          -(A₁ *ᵥ if i.1 + 1 ≤ i0.1 then
            (-1 : K) ^ (i0.1 + 1 - (i.1 + 1)) •
              ((A₁ ^ (i0.1 - (i.1 + 1)) * A₂) *ᵥ fun b ↦ v (i0.succ, kcfCol2 hε hn b))
            else 0) +
          ∑ j ∈ Finset.univ.erase i0, -(A₁ *ᵥ if i.1 + 1 ≤ j.1 then
            (-1 : K) ^ (j.1 + 1 - (i.1 + 1)) •
              ((A₁ ^ (j.1 - (i.1 + 1)) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b))
            else 0) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      have htail0 : -(A₁ *ᵥ if i.1 + 1 ≤ i0.1 then
          (-1 : K) ^ (i0.1 + 1 - (i.1 + 1)) •
            ((A₁ ^ (i0.1 - (i.1 + 1)) * A₂) *ᵥ fun b ↦ v (i0.succ, kcfCol2 hε hn b))
          else 0) = 0 := by simp [i0]
      rw [hsplit2, htail0, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
      have hne' : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      by_cases hle : i.1 ≤ j.1
      · have hle' : i.1 + 1 ≤ j.1 := by omega
        simp only [hle, hle', ↓reduceIte, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc]
        rw [← pow_succ', show j.1 - (i.1 + 1) + 1 = j.1 - i.1 by omega,
          show j.1 + 1 - i.1 = (j.1 + 1 - (i.1 + 1)) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
      · have hle' : ¬ i.1 + 1 ≤ j.1 := by omega
        simp [hle, hle']
  exact ⟨fun i ↦ hF0 (k - i.1) i rfl, fun i ↦ hE0 (k - i.1) i rfl,
    fun i ↦ hS i.1 i.2, hSlast, fun i ↦ h1 (k - i.1) i rfl⟩

/-- Explicit linear equivalence between $\ker \mathcal{F}_{k+1}$ for a split-KCF system and
$\mathbb{K}^{p_\varepsilon} \times \ker B_C(k+1)$, where $B_C(k+1)$ is `kcfRedC`. -/
private noncomputable def kerBlockMatFKcfEquiv {K : Type*} [Field K]
    {mε pε nε nf nσ mη nη m n p : ℕ}
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jf : Matrix (Fin nf) (Fin nf) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K)
    (Eη Aη : Matrix (Fin mη) (Fin nη) K) (hEη : LinearMap.ker Eη.mulVecLin = ⊥)
    (C : Matrix (Fin p) (Fin n) K) (k : ℕ) :
    LinearMap.ker (blockMatF
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη)
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη) C (k + 1)).mulVecLin ≃ₗ[K]
    (Fin pε → K) × LinearMap.ker
      (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).mulVecLin := by
  let Ek := blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη
  let Ak := blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη
  let fwdZ : (Fin (k + 1) × Fin n → K) → (Fin nσ ⊕ (Fin k × Fin pε) → K) := fun v ↦
    Sum.elim (fun c ↦ v (0, kcfColSigma hn c))
      (fun ⟨j, b⟩ ↦ (-1 : K) ^ (j.1 + 1) * v (j.succ, kcfCol2 hε hn b))
  have hM_eq : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin n) K) (v : Fin (k + 1) × Fin n → K),
      (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfColF hn a)) = 0) →
      (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfColEta hn a)) = 0) →
      (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfColSigma hn a)) =
        (-1 : K) ^ i.1 • (Jσ ^ i.1 *ᵥ fun a ↦ v (0, kcfColSigma hn a))) →
      (∀ i : Fin (k + 1), (fun a ↦ v (i, kcfCol1 hε hn a)) =
        ∑ j : Fin k, if i.1 ≤ j.1 then
          (-1 : K) ^ (j.1 + 1 - i.1) •
            ((A₁ ^ (j.1 - i.1) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b))
        else 0) →
      ∀ r : Fin k, ∀ a : Fin q,
        (M *ᵥ fun b ↦ v (r.succ, b)) a =
          (-1 : K) ^ (r.1 + 1) *
            (kcfRedUpper (kcfSub1 hε hn M) (kcfSub2 hε hn M) (kcfSubSigma hn M) A₁ A₂ Jσ k *ᵥ
              fwdZ v) (r, a) := by
    intro q M v hF0 hE0 hS h1 r a
    rw [mulVec_kcf_decomp hε hn M (fun b ↦ v (r.succ, b))]
    have hF' : (fun b ↦ v (r.succ, b)) ∘ kcfColF hn = 0 := hF0 r.succ
    have hE' : (fun b ↦ v (r.succ, b)) ∘ kcfColEta hn = 0 := hE0 r.succ
    have hS' : (fun b ↦ v (r.succ, b)) ∘ kcfColSigma hn =
        (-1 : K) ^ (r.1 + 1) • (Jσ ^ (r.1 + 1) *ᵥ fun c ↦ v (0, kcfColSigma hn c)) := hS r.succ
    have h1' : (fun b ↦ v (r.succ, b)) ∘ kcfCol1 hε hn =
        ∑ j : Fin k, if r.1 < j.1 then
          (-1 : K) ^ (j.1 - r.1) •
            ((A₁ ^ (j.1 - r.1 - 1) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b))
        else 0 := by
      change (fun a ↦ v (r.succ, kcfCol1 hε hn a)) = _
      have hr := h1 r.succ
      simpa [Nat.succ_le_iff, show ∀ m : ℕ, m + 1 - (r.1 + 1) = m - r.1 by omega,
        show ∀ m : ℕ, m - (r.1 + 1) = m - r.1 - 1 by omega] using hr
    rw [hF', hE', hS', h1', mulVec_zero, mulVec_zero, add_zero, add_zero, mulVec_smul,
      mulVec_mulVec, mulVec_sum]
    simp only [fwdZ, kcfRedUpper_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, mul_add]
    have h2term : (kcfSub2 hε hn M *ᵥ ((fun b ↦ v (r.succ, b)) ∘ kcfCol2 hε hn)) a =
        (-1 : K) ^ (r.1 + 1) *
          (kcfSub2 hε hn M *ᵥ fun b ↦ (-1 : K) ^ (r.1 + 1) * v (r.succ, kcfCol2 hε hn b)) a := by
      have hs : (fun b ↦ (-1 : K) ^ (r.1 + 1) * v (r.succ, kcfCol2 hε hn b)) =
          (-1 : K) ^ (r.1 + 1) • ((fun b ↦ v (r.succ, b)) ∘ kcfCol2 hε hn) := rfl
      rw [hs, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add,
        show (r.1 + 1) + (r.1 + 1) = 2 * (r.1 + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
    have h1term : ∑ j : Fin k, (kcfSub1 hε hn M *ᵥ if r.1 < j.1 then
          (-1 : K) ^ (j.1 - r.1) •
            ((A₁ ^ (j.1 - r.1 - 1) * A₂) *ᵥ fun b ↦ v (j.succ, kcfCol2 hε hn b)) else 0) a =
        (-1 : K) ^ (r.1 + 1) * ∑ j : Fin k, if r.1 < j.1 then
          ((kcfSub1 hε hn M * A₁ ^ (j.1 - r.1 - 1) * A₂) *ᵥ
            fun b ↦ (-1 : K) ^ (j.1 + 1) * v (j.succ, kcfCol2 hε hn b)) a else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hlt : r.1 < j.1
      · simp only [hlt, ↓reduceIte, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]
        have hs : (fun b ↦ (-1 : K) ^ (j.1 + 1) * v (j.succ, kcfCol2 hε hn b)) =
            (-1 : K) ^ (j.1 + 1) • fun b ↦ v (j.succ, kcfCol2 hε hn b) := rfl
        rw [hs, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← pow_add]
        congr 1
        have heven : (-1 : K) ^ (r.1 + 1 + (j.1 + 1)) = (-1 : K) ^ (j.1 - r.1) := by
          have hpar : r.1 + 1 + (j.1 + 1) = (j.1 - r.1) + 2 * (r.1 + 1) := by omega
          rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        exact heven.symm
      · simp [hlt]
    rw [h1term, h2term]; ring
  let bwdV : (Fin pε → K) → (Fin nσ ⊕ (Fin k × Fin pε) → K) → (Fin (k + 1) × Fin n → K) :=
    fun v₂₀ z ⟨i, c⟩ ↦
      let u := z ∘ Sum.inl
      let w : Fin k → Fin pε → K := fun j b ↦ z (Sum.inr (j, b))
      kcfVecBuild hε hn
        (∑ j : Fin k, if i.1 ≤ j.1 then
          (-1 : K) ^ i.1 • ((A₁ ^ (j.1 - i.1) * A₂) *ᵥ w j) else 0)
        (Fin.cases v₂₀ (fun j ↦ (-1 : K) ^ (j.1 + 1) • w j) i)
        0
        ((-1 : K) ^ i.1 • (Jσ ^ i.1 *ᵥ u))
        0 c
  have hbwd_mem : ∀ (v₂₀ : Fin pε → K) (z : Fin nσ ⊕ (Fin k × Fin pε) → K),
      z ∈ LinearMap.ker
        (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).mulVecLin →
      bwdV v₂₀ z ∈ LinearMap.ker (blockMatF Ek Ak C (k + 1)).mulVecLin := by
    intro v₂₀ z hz
    rcases (mem_ker_kcfRedC_iff _ _ _ _ _ _ _ z).mp hz with ⟨hCz, hJz⟩
    rw [blockMatF_def, mem_ker_blockBidiag]
    have hcol1 : ∀ i : Fin (k + 1), (fun c ↦ bwdV v₂₀ z (i, kcfCol1 hε hn c)) =
        ∑ j : Fin k, if i.1 ≤ j.1 then
          (-1 : K) ^ i.1 • ((A₁ ^ (j.1 - i.1) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b))) else 0 :=
      fun i ↦ funext fun c ↦ by simp [bwdV, kcfVecBuild_col1]
    have hcol2_succ : ∀ j : Fin k, (fun b ↦ bwdV v₂₀ z (j.succ, kcfCol2 hε hn b)) =
        (-1 : K) ^ (j.1 + 1) • fun b ↦ z (Sum.inr (j, b)) :=
      fun j ↦ funext fun b ↦ by simp [bwdV, kcfVecBuild_col2]
    have hcolF : ∀ i : Fin (k + 1), (fun c ↦ bwdV v₂₀ z (i, kcfColF hn c)) = 0 :=
      fun i ↦ funext fun c ↦ by simp [bwdV, kcfVecBuild_colF]
    have hcolS : ∀ i : Fin (k + 1), (fun c ↦ bwdV v₂₀ z (i, kcfColSigma hn c)) =
        (-1 : K) ^ i.1 • (Jσ ^ i.1 *ᵥ (z ∘ Sum.inl)) :=
      fun i ↦ funext fun c ↦ by simp [bwdV, kcfVecBuild_colSigma]
    have hcolE : ∀ i : Fin (k + 1), (fun c ↦ bwdV v₂₀ z (i, kcfColEta hn c)) = 0 :=
      fun i ↦ funext fun c ↦ by simp [bwdV, kcfVecBuild_colEta]
    have hfwd : fwdZ (bwdV v₂₀ z) = z := by
      funext x
      cases x with
      | inl c => simp [fwdZ, bwdV, kcfVecBuild_colSigma]
      | inr jb =>
        rcases jb with ⟨j, b⟩
        simp only [fwdZ, Sum.elim_inr, bwdV, kcfVecBuild_col2, Fin.cases_succ, Pi.smul_apply,
          smul_eq_mul, ← mul_assoc, ← pow_add,
          show (j.1 + 1) + (j.1 + 1) = 2 * (j.1 + 1) by omega, pow_mul, neg_one_sq, one_pow,
          one_mul]
    intro i
    split_ifs with h
    · let r : Fin k := ⟨i.1, by omega⟩
      have hi' : (⟨i.1 + 1, h⟩ : Fin (k + 1)) = r.succ := Fin.ext rfl
      rw [hi']
      ext a
      cases a with
      | inl a =>
        simp only [barE_def, barA_def, Matrix.fromRows_mulVec, Pi.add_apply, Sum.elim_inl,
          Pi.zero_apply]
        obtain ⟨c, rfl⟩ :=
          (((finSumFinEquiv.sumCongr (Equiv.refl (Fin nσ))).trans
            finSumFinEquiv).sumCongr (Equiv.refl (Fin mη)) |>.trans
            (finSumFinEquiv.trans (finCongr hm))).surjective a
        rcases c with ((a₁ | a₂) | a₃) | a₄
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (i, b))
              (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.castAdd nf a₁)))) +
            (Ak *ᵥ fun b ↦ bwdV v₂₀ z (r.succ, b))
              (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.castAdd nf a₁)))) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).1,
            (mulVec_blockDiag4_apply hm hn _ _ _ _ _).1,
            mulVec_horizCat_apply, mulVec_horizCat_apply, one_mulVec, zero_mulVec, add_zero]
          have hc1i : (fun j ↦ bwdV v₂₀ z (i, kcfCol1 hε hn j)) =
              ∑ j : Fin k, if r.1 ≤ j.1 then
                (-1 : K) ^ r.1 • ((A₁ ^ (j.1 - r.1) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b)))
              else 0 := hcol1 i
          have hc1s : (fun j ↦ bwdV v₂₀ z (r.succ, kcfCol1 hε hn j)) =
              ∑ j : Fin k, if r.1 + 1 ≤ j.1 then
                (-1 : K) ^ (r.1 + 1) •
                  ((A₁ ^ (j.1 - (r.1 + 1)) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b)))
              else 0 := hcol1 r.succ
          simp only [← kcfCol1_def, ← kcfCol2_def]
          change (fun j ↦ bwdV v₂₀ z (i, kcfCol1 hε hn j)) a₁ +
            ((A₁ *ᵥ fun j ↦ bwdV v₂₀ z (r.succ, kcfCol1 hε hn j)) a₁ +
             (A₂ *ᵥ fun j ↦ bwdV v₂₀ z (r.succ, kcfCol2 hε hn j)) a₁) = 0
          rw [hc1i, hc1s, hcol2_succ r, mulVec_sum, mulVec_smul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, Matrix.one_mul,
            Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          simp only [show ¬ r.1 + 1 ≤ r.1 by omega, ↓reduceIte, mulVec_zero, Pi.zero_apply,
            zero_add]
          have htail : ∑ j ∈ Finset.univ.erase r,
              ((if r.1 ≤ j.1 then (-1 : K) ^ r.1 •
                  ((A₁ ^ (j.1 - r.1) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b))) else 0) a₁ +
               (A₁ *ᵥ if r.1 + 1 ≤ j.1 then (-1 : K) ^ (r.1 + 1) •
                  ((A₁ ^ (j.1 - (r.1 + 1)) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b)))
                  else 0) a₁) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne : j.1 ≠ r.1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
            by_cases hle : r.1 ≤ j.1
            · have hle' : r.1 + 1 ≤ j.1 := by omega
              simp only [hle, hle', ↓reduceIte, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc,
                ← pow_succ', show j.1 - (r.1 + 1) + 1 = j.1 - r.1 by omega, Pi.smul_apply,
                smul_eq_mul, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]
            · have hle' : ¬ r.1 + 1 ≤ j.1 := by omega
              simp [hle, hle']
          rw [Finset.sum_add_distrib] at htail
          have hhead0 : (-1 : K) ^ r.1 * (A₂ *ᵥ fun b ↦ z (Sum.inr (r, b))) a₁ +
              (-1 : K) ^ (r.1 + 1) * (A₂ *ᵥ fun b ↦ z (Sum.inr (r, b))) a₁ = 0 := by
            rw [pow_succ, mul_neg_one, neg_mul, add_neg_cancel]
          calc (-1 : K) ^ r.1 * (A₂ *ᵥ fun b ↦ z (Sum.inr (r, b))) a₁ +
                (∑ j ∈ Finset.univ.erase r, (if r.1 ≤ j.1 then (-1 : K) ^ r.1 •
                  ((A₁ ^ (j.1 - r.1) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b))) else 0) a₁) +
                ((∑ j ∈ Finset.univ.erase r, (A₁ *ᵥ if r.1 + 1 ≤ j.1 then (-1 : K) ^ (r.1 + 1) •
                  ((A₁ ^ (j.1 - (r.1 + 1)) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b))) else 0) a₁) +
                (-1 : K) ^ (r.1 + 1) * (A₂ *ᵥ fun b ↦ z (Sum.inr (r, b))) a₁)
              = ((-1 : K) ^ r.1 * (A₂ *ᵥ fun b ↦ z (Sum.inr (r, b))) a₁ +
                  (-1 : K) ^ (r.1 + 1) * (A₂ *ᵥ fun b ↦ z (Sum.inr (r, b))) a₁) +
                ((∑ j ∈ Finset.univ.erase r, (if r.1 ≤ j.1 then (-1 : K) ^ r.1 •
                  ((A₁ ^ (j.1 - r.1) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b))) else 0) a₁) +
                (∑ j ∈ Finset.univ.erase r, (A₁ *ᵥ if r.1 + 1 ≤ j.1 then (-1 : K) ^ (r.1 + 1) •
                  ((A₁ ^ (j.1 - (r.1 + 1)) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b))) else 0) a₁)) := by
                  ring
            _ = 0 := by rw [hhead0, htail, add_zero]
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (i, b))
              (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.natAdd mε a₂)))) +
            (Ak *ᵥ fun b ↦ bwdV v₂₀ z (r.succ, b))
              (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.natAdd mε a₂)))) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.1,
            (mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.1, one_mulVec]
          simp only [← kcfColF_def]
          change bwdV v₂₀ z (i, kcfColF hn a₂) +
            (Jf *ᵥ fun j ↦ bwdV v₂₀ z (r.succ, kcfColF hn j)) a₂ = 0
          rw [hcolF r.succ, mulVec_zero]; simp [bwdV, kcfVecBuild_colF]
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (i, b))
              (Fin.cast hm (Fin.castAdd mη (Fin.natAdd (mε + nf) a₃))) +
            (Ak *ᵥ fun b ↦ bwdV v₂₀ z (r.succ, b))
              (Fin.cast hm (Fin.castAdd mη (Fin.natAdd (mε + nf) a₃))) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.1,
            (mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.1, one_mulVec]
          simp only [← kcfColSigma_def]
          change (Jσ *ᵥ fun j ↦ bwdV v₂₀ z (i, kcfColSigma hn j)) a₃ +
            bwdV v₂₀ z (r.succ, kcfColSigma hn a₃) = 0
          rw [hcolS i, mulVec_smul, mulVec_mulVec, ← pow_succ']
          have hsr := congrFun (hcolS r.succ) a₃
          rw [hsr]
          change (-1 : K) ^ r.1 * (Jσ ^ (r.1 + 1) *ᵥ (z ∘ Sum.inl)) a₃ +
            (-1 : K) ^ (r.1 + 1) * (Jσ ^ (r.1 + 1) *ᵥ (z ∘ Sum.inl)) a₃ = 0
          rw [pow_succ]; ring
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (i, b))
              (Fin.cast hm (Fin.natAdd (mε + nf + nσ) a₄)) +
            (Ak *ᵥ fun b ↦ bwdV v₂₀ z (r.succ, b))
              (Fin.cast hm (Fin.natAdd (mε + nf + nσ) a₄)) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.2,
            (mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.2]
          simp only [← kcfColEta_def]
          change (Eη *ᵥ fun j ↦ bwdV v₂₀ z (i, kcfColEta hn j)) a₄ +
            (Aη *ᵥ fun j ↦ bwdV v₂₀ z (r.succ, kcfColEta hn j)) a₄ = 0
          rw [hcolE i, hcolE r.succ, mulVec_zero, mulVec_zero]; simp
      | inr a =>
        simp only [barE_def, barA_def, Matrix.fromRows_mulVec, Pi.add_apply, Sum.elim_inr,
          zero_mulVec, Pi.zero_apply, zero_add]
        have hcol1' : ∀ t : Fin (k + 1), (fun c ↦ bwdV v₂₀ z (t, kcfCol1 hε hn c)) =
            ∑ j : Fin k, if t.1 ≤ j.1 then
              (-1 : K) ^ (j.1 + 1 - t.1) •
                ((A₁ ^ (j.1 - t.1) * A₂) *ᵥ fun b ↦ bwdV v₂₀ z (j.succ, kcfCol2 hε hn b))
            else 0 := fun t ↦ by
          rw [hcol1 t]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hle : t.1 ≤ j.1
          · simp only [hle, ↓reduceIte, hcol2_succ j, mulVec_smul, smul_smul, ← pow_add]
            congr 1
            have hpar : (j.1 + 1 - t.1) + (j.1 + 1) = t.1 + 2 * (j.1 + 1 - t.1) := by omega
            rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
          · simp [hle]
        have hcolS' : ∀ t : Fin (k + 1), (fun c ↦ bwdV v₂₀ z (t, kcfColSigma hn c)) =
            (-1 : K) ^ t.1 • (Jσ ^ t.1 *ᵥ fun c ↦ bwdV v₂₀ z (0, kcfColSigma hn c)) := fun t ↦ by
          have h0 : (fun c ↦ bwdV v₂₀ z (0, kcfColSigma hn c)) = z ∘ Sum.inl := by
            simpa using hcolS 0
          rw [h0]; exact hcolS t
        rw [hM_eq C (bwdV v₂₀ z) hcolF hcolE hcolS' hcol1' r a, hfwd, congrFun hCz (r, a)]
        simp
    · have hi_last : i = Fin.last k := Fin.ext (by dsimp; omega)
      subst hi_last
      ext a
      cases a with
      | inl a =>
        simp only [barE_def, Matrix.fromRows_mulVec, Sum.elim_inl, Pi.zero_apply]
        obtain ⟨c, rfl⟩ :=
          (((finSumFinEquiv.sumCongr (Equiv.refl (Fin nσ))).trans
            finSumFinEquiv).sumCongr (Equiv.refl (Fin mη)) |>.trans
            (finSumFinEquiv.trans (finCongr hm))).surjective a
        rcases c with ((a₁ | a₂) | a₃) | a₄
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (Fin.last k, b))
            (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.castAdd nf a₁)))) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).1, mulVec_horizCat_apply, one_mulVec,
            zero_mulVec, add_zero]
          have hc := congrFun (hcol1 (Fin.last k)) a₁
          have h0 : ∑ j : Fin k, (if (Fin.last k).1 ≤ j.1 then
              (-1 : K) ^ (Fin.last k).1 •
                ((A₁ ^ (j.1 - (Fin.last k).1) * A₂) *ᵥ fun b ↦ z (Sum.inr (j, b))) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ k ≤ j.1 by omega]
          rw [h0] at hc
          simpa [kcfCol1_def] using hc
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (Fin.last k, b))
            (Fin.cast hm (Fin.castAdd mη (Fin.castAdd nσ (Fin.natAdd mε a₂)))) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.1, one_mulVec]
          simpa [kcfColF_def] using congrFun (hcolF (Fin.last k)) a₂
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (Fin.last k, b))
            (Fin.cast hm (Fin.castAdd mη (Fin.natAdd (mε + nf) a₃))) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.1]
          simp only [← kcfColSigma_def]
          change (Jσ *ᵥ fun j ↦ bwdV v₂₀ z (Fin.last k, kcfColSigma hn j)) a₃ = 0
          rw [hcolS (Fin.last k), mulVec_smul, mulVec_mulVec, ← pow_succ', Fin.val_last, hJz]
          simp
        · change (Ek *ᵥ fun b ↦ bwdV v₂₀ z (Fin.last k, b))
            (Fin.cast hm (Fin.natAdd (mε + nf + nσ) a₄)) = 0
          rw [(mulVec_blockDiag4_apply hm hn _ _ _ _ _).2.2.2]
          simp only [← kcfColEta_def]
          change (Eη *ᵥ fun j ↦ bwdV v₂₀ z (Fin.last k, kcfColEta hn j)) a₄ = 0
          rw [hcolE (Fin.last k), mulVec_zero]; rfl
      | inr a => simp [barE_def, Matrix.fromRows_mulVec]
  have hfwd_mem : ∀ v ∈ LinearMap.ker (blockMatF Ek Ak C (k + 1)).mulVecLin,
      fwdZ v ∈ LinearMap.ker
        (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).mulVecLin := by
    intro v hv
    rw [blockMatF_def] at hv
    have hbid := (mem_ker_blockBidiag (barE (p := p) Ek) (barA Ak C) (k + 1) v).mp hv
    have hstep : ∀ i : Fin (k + 1),
        if h : i.1 + 1 < k + 1 then
          Ek *ᵥ (fun b ↦ v (i, b)) + Ak *ᵥ (fun b ↦ v (⟨i.1 + 1, h⟩, b)) = 0
        else Ek *ᵥ (fun b ↦ v (i, b)) = 0 := fun i ↦ by
      have hi := hbid i
      split_ifs with h
      · simp only [h, ↓reduceDIte] at hi; ext a
        simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using congrFun hi (Sum.inl a)
      · simp only [h, ↓reduceDIte] at hi; ext a
        simpa [barE_def, Matrix.fromRows_mulVec] using congrFun hi (Sum.inl a)
    rcases kcf_ker_recurrence hε hm hn A₁ A₂ Jf Jσ Eη Aη hEη k v hstep with
      ⟨hF0, hE0, hS, hSlast, h1⟩
    refine (mem_ker_kcfRedC_iff _ _ _ _ _ _ _ _).mpr ⟨funext fun ⟨r, a⟩ ↦ ?_, hSlast⟩
    have hCr : (C *ᵥ fun b ↦ v (r.succ, b)) a = 0 := by
      have hi := hbid r.castSucc
      have hlt : r.castSucc.1 + 1 < k + 1 := Nat.succ_lt_succ r.2
      simp only [hlt, ↓reduceDIte] at hi
      have hsucc : (⟨r.castSucc.1 + 1, hlt⟩ : Fin (k + 1)) = r.succ := Fin.ext rfl
      rw [hsucc] at hi
      simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using congrFun hi (Sum.inr a)
    rw [hM_eq C v hF0 hE0 hS h1 r a] at hCr
    exact (mul_eq_zero.mp hCr).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  refine
    { toFun := fun ⟨v, hv⟩ ↦ ⟨fun b ↦ v (0, kcfCol2 hε hn b), ⟨fwdZ v, hfwd_mem v hv⟩⟩
      map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) <| Subtype.ext <|
        funext fun x ↦ by cases x with | inl c => rfl | inr jb => simp [fwdZ, mul_add]
      map_smul' := fun c ⟨v, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) <| Subtype.ext <|
        funext fun x ↦ by cases x with | inl a => rfl | inr jb => simp [fwdZ]; ring
      invFun := fun ⟨v₂₀, ⟨z, hz⟩⟩ ↦ ⟨bwdV v₂₀ z, hbwd_mem v₂₀ z hz⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun ⟨i, c⟩ ↦ ?_
      right_inv := fun ⟨v₂₀, ⟨z, _⟩⟩ ↦ Prod.ext (funext fun b ↦ by simp [bwdV, kcfVecBuild_col2]) <|
        Subtype.ext <| funext fun x ↦ by
          cases x with
          | inl a => simp [fwdZ, bwdV, kcfVecBuild_colSigma]
          | inr jb =>
            rcases jb with ⟨j, b⟩
            simp only [fwdZ, Sum.elim_inr, bwdV, kcfVecBuild_col2, Fin.cases_succ, Pi.smul_apply,
              smul_eq_mul, ← mul_assoc, ← pow_add,
              show (j.1 + 1) + (j.1 + 1) = 2 * (j.1 + 1) by omega, pow_mul, neg_one_sq, one_pow,
              one_mul] }
  rw [blockMatF_def] at hv
  have hbid := (mem_ker_blockBidiag (barE (p := p) Ek) (barA Ak C) (k + 1) v).mp hv
  have hstep : ∀ t : Fin (k + 1),
      if h : t.1 + 1 < k + 1 then
        Ek *ᵥ (fun b ↦ v (t, b)) + Ak *ᵥ (fun b ↦ v (⟨t.1 + 1, h⟩, b)) = 0
      else Ek *ᵥ (fun b ↦ v (t, b)) = 0 := fun t ↦ by
    have ht := hbid t
    split_ifs with h
    · simp only [h, ↓reduceDIte] at ht; ext a
      simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using congrFun ht (Sum.inl a)
    · simp only [h, ↓reduceDIte] at ht; ext a
      simpa [barE_def, Matrix.fromRows_mulVec] using congrFun ht (Sum.inl a)
  rcases kcf_ker_recurrence hε hm hn A₁ A₂ Jf Jσ Eη Aη hEη k v hstep with
    ⟨hF0, hE0, hS, _, h1⟩
  have hrow : (fun c' ↦ bwdV (fun b ↦ v (0, kcfCol2 hε hn b)) (fwdZ v) (i, c')) =
      (fun c' ↦ v (i, c')) := by
    refine kcfVec_ext hε hn (fun a ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_)
    · simp only [bwdV, kcfVecBuild_col1, fwdZ, Sum.elim_inr, Finset.sum_apply]
      rw [congrFun (h1 i) a, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hle : i.1 ≤ j.1
      · simp only [hle, ↓reduceIte]
        have hs : (fun b ↦ (-1 : K) ^ (j.1 + 1) * v (j.succ, kcfCol2 hε hn b)) =
            (-1 : K) ^ (j.1 + 1) • fun b ↦ v (j.succ, kcfCol2 hε hn b) := rfl
        rw [hs, mulVec_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, ← pow_add]
        congr 1
        have hpar : i.1 + (j.1 + 1) = (j.1 + 1 - i.1) + 2 * i.1 := by omega
        rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      · simp [hle]
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [bwdV, kcfVecBuild_col2]
      · simp only [bwdV, kcfVecBuild_col2, Fin.cases_succ, fwdZ, Sum.elim_inr, Pi.smul_apply,
          smul_eq_mul, ← mul_assoc, ← pow_add,
          show (j.1 + 1) + (j.1 + 1) = 2 * (j.1 + 1) by omega, pow_mul, neg_one_sq, one_pow,
          one_mul]
    · simp only [bwdV, kcfVecBuild_colF, Pi.zero_apply]; exact (congrFun (hF0 i) a).symm
    · simp only [bwdV, kcfVecBuild_colSigma]; exact (congrFun (hS i) a).symm
    · simp only [bwdV, kcfVecBuild_colEta, Pi.zero_apply]; exact (congrFun (hE0 i) a).symm
  exact congrFun hrow c

/-- General KCF rank formula for $\mathcal{F}_{k+1}$ ( for $k = 1$,  for
$k = 3$, `main.tex:468, 510`):
$\mathrm{rank}\,\mathcal{F}_{k+1} = (k+1)(m_\varepsilon + n_f + n_\eta) + k n_\sigma +
\mathrm{rank}\,B_C(k+1)$. -/
theorem rank_blockMatF_kcf_eq {K : Type*} [Field K]
    {mε pε nε nf nσ mη nη m n p : ℕ}
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jf : Matrix (Fin nf) (Fin nf) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K)
    (Eη Aη : Matrix (Fin mη) (Fin nη) K) (hEη : LinearMap.ker Eη.mulVecLin = ⊥)
    (C : Matrix (Fin p) (Fin n) K) (k : ℕ) :
    (blockMatF
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη)
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη) C (k + 1)).rank =
    (k + 1) * mε + (k + 1) * nf + (k + 1) * nη + k * nσ +
      (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).rank := by
  let Ek := blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη
  let Ak := blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη
  let e := kerBlockMatFKcfEquiv hε hm hn A₁ A₂ Jf Jσ Eη Aη hEη C k
  have hrnF := LinearMap.finrank_range_add_finrank_ker (blockMatF Ek Ak C (k + 1)).mulVecLin
  have hrnR := LinearMap.finrank_range_add_finrank_ker
    (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card K, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrnF
  rw [Module.finrank_fintype_fun_eq_card K, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at hrnR
  have hker := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_fin_fun] at hker
  change (blockMatF Ek Ak C (k + 1)).rank +
      Module.finrank K (LinearMap.ker (blockMatF Ek Ak C (k + 1)).mulVecLin) = (k + 1) * n at hrnF
  change (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).rank +
      Module.finrank K (LinearMap.ker
        (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).mulVecLin) =
      nσ + k * pε at hrnR
  have hker' : Module.finrank K (LinearMap.ker (blockMatF Ek Ak C (k + 1)).mulVecLin) =
      pε + Module.finrank K (LinearMap.ker
        (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k).mulVecLin) :=
    hker
  have hdim : (k + 1) * n =
      (k + 1) * mε + (k + 1) * nf + (k + 1) * nη + k * nσ + pε + (nσ + k * pε) := by
    rw [← hn, ← hε]; ring
  change (blockMatF Ek Ak C (k + 1)).rank = _
  omega

/-- General KCF rank formula for $\mathcal{F}_{k+1, L}$ ( for $k = 1$,
for $k = 3$, `main.tex:475, 514`). -/
theorem rank_blockMatFL_kcf_eq {K : Type*} [Field K]
    {mε pε nε nf nσ mη nη m n p r : ℕ}
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jf : Matrix (Fin nf) (Fin nf) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K)
    (Eη Aη : Matrix (Fin mη) (Fin nη) K) (hEη : LinearMap.ker Eη.mulVecLin = ⊥)
    (C : Matrix (Fin p) (Fin n) K) (L : Matrix (Fin r) (Fin n) K) (k : ℕ) :
    (blockMatFL
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη)
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη) C L (k + 1)).rank =
    (k + 1) * mε + (k + 1) * nf + (k + 1) * nη + k * nσ +
      (kcfRedCL (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C)
        (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L) A₁ A₂ Jσ k).rank := by
  let Ek := blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη
  let Ak := blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη
  let eCL : Fin p ⊕ Fin r ≃ Fin (p + r) := finSumFinEquiv
  let CL : Matrix (Fin (p + r)) (Fin n) K := (Matrix.fromRows C L).submatrix eCL.symm id
  have hF_eq : (blockMatFL Ek Ak C L (k + 1)).rank = (blockMatF Ek Ak CL (k + 1)).rank := by
    refine rank_eq_of_ker_equiv_dim _ _ rfl (LinearEquiv.ofEq _ _ ?_)
    ext v
    rw [blockMatFL_def, blockMatF_def, mem_ker_blockBidiag, mem_ker_blockBidiag]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h
    · constructor <;> intro hi <;> ext a
      · cases a with
        | inl a =>
          simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec] using
            congrFun hi (Sum.inl (Sum.inl a))
        | inr a =>
          obtain ⟨c, rfl⟩ := eCL.surjective a
          cases c with
          | inl a' =>
            simpa [CL, barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
              mulVec, dotProduct] using congrFun hi (Sum.inl (Sum.inr a'))
          | inr a' =>
            simpa [CL, barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
              mulVec, dotProduct] using congrFun hi (Sum.inr a')
      · rcases a with (a | a) | a
        · simpa [barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec] using
            congrFun hi (Sum.inl a)
        · simpa [CL, barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
            mulVec, dotProduct] using congrFun hi (Sum.inr (eCL (Sum.inl a)))
        · simpa [CL, barE₁_def, barA₁_def, barE_def, barA_def, Matrix.fromRows_mulVec,
            mulVec, dotProduct] using congrFun hi (Sum.inr (eCL (Sum.inr a)))
    · constructor <;> intro hi <;> ext a
      · cases a with
        | inl a =>
          simpa [barE₁_def, barE_def, Matrix.fromRows_mulVec] using
            congrFun hi (Sum.inl (Sum.inl a))
        | inr a => simp [barE_def, Matrix.fromRows_mulVec]
      · rcases a with (a | a) | a
        · simpa [barE₁_def, barE_def, Matrix.fromRows_mulVec] using congrFun hi (Sum.inl a)
        · simp [barE₁_def, barE_def, Matrix.fromRows_mulVec]
        · simp [barE₁_def, barE_def, Matrix.fromRows_mulVec]
  have hRed_eq : (kcfRedC (kcfSub1 hε hn CL) (kcfSub2 hε hn CL) (kcfSubSigma hn CL)
      A₁ A₂ Jσ k).rank =
      (kcfRedCL (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C)
        (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L) A₁ A₂ Jσ k).rank := by
    refine rank_eq_of_ker_equiv_dim _ _ rfl (LinearEquiv.ofEq _ _ ?_)
    ext z
    rw [mem_ker_kcfRedC_iff]
    let B : Matrix (Fin nσ) (Fin nσ ⊕ (Fin k × Fin pε)) K :=
      fun a col ↦ match col with | Sum.inl c => (Jσ ^ (k + 1)) a c | Sum.inr _ => 0
    have hB : B *ᵥ z = Jσ ^ (k + 1) *ᵥ (z ∘ Sum.inl) := by
      ext a
      simp [B, mulVec, dotProduct, Fintype.sum_sum_type]
    rw [LinearMap.mem_ker, mulVecLin_apply, kcfRedCL_def, kcfRedC_def]
    change _ ↔ Matrix.fromRows
      (Matrix.fromRows (kcfRedUpper (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C)
        A₁ A₂ Jσ k) B)
      (kcfRedUpper (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L) A₁ A₂ Jσ k) *ᵥ z = 0
    rw [Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, hB]
    have hmul_inl : ∀ (i : Fin k) (a : Fin p),
        (kcfRedUpper (kcfSub1 hε hn CL) (kcfSub2 hε hn CL) (kcfSubSigma hn CL) A₁ A₂ Jσ k *ᵥ z)
          (i, eCL (Sum.inl a)) =
        (kcfRedUpper (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k *ᵥ z)
          (i, a) := fun i a ↦ by
      simp only [mulVec, dotProduct, kcfRedUpper_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun c _ ↦ by
          congr 1; simp [Matrix.mul_apply, kcfSubSigma_def, CL])
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          congr 1; split_ifs
          · simp [kcfSub2_def, CL]
          · simp [Matrix.mul_apply, kcfSub1_def, CL]
          · rfl)
    have hmul_inr : ∀ (i : Fin k) (a : Fin r),
        (kcfRedUpper (kcfSub1 hε hn CL) (kcfSub2 hε hn CL) (kcfSubSigma hn CL) A₁ A₂ Jσ k *ᵥ z)
          (i, eCL (Sum.inr a)) =
        (kcfRedUpper (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L) A₁ A₂ Jσ k *ᵥ z)
          (i, a) := fun i a ↦ by
      simp only [mulVec, dotProduct, kcfRedUpper_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun c _ ↦ by
          congr 1; simp [Matrix.mul_apply, kcfSubSigma_def, CL])
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          congr 1; split_ifs
          · simp [kcfSub2_def, CL]
          · simp [Matrix.mul_apply, kcfSub1_def, CL]
          · rfl)
    constructor
    · rintro ⟨hU, hJ⟩
      ext row
      rcases row with (⟨i, a⟩ | a) | ⟨i, a⟩
      · exact (hmul_inl i a).symm.trans (congrFun hU (i, eCL (Sum.inl a)))
      · exact congrFun hJ a
      · exact (hmul_inr i a).symm.trans (congrFun hU (i, eCL (Sum.inr a)))
    · intro h
      refine ⟨funext fun ⟨i, a⟩ ↦ ?_, funext fun a ↦ congrFun h (Sum.inl (Sum.inr a))⟩
      obtain ⟨c, rfl⟩ := eCL.surjective a
      cases c with
      | inl a' => exact (hmul_inl i a').trans (congrFun h (Sum.inl (Sum.inl (i, a'))))
      | inr a' => exact (hmul_inr i a').trans (congrFun h (Sum.inr (i, a')))
  rw [hF_eq, rank_blockMatF_kcf_eq hε hm hn A₁ A₂ Jf Jσ Eη Aη hEη CL k, hRed_eq]

private theorem submatrix_mulVec_eq_zero_iff {K : Type*} [CommRing K]
    {α₁ α₂ β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (eR : α₁ ≃ α₂) (eC : β₁ ≃ β₂) (M : Matrix α₁ β₁ K) (w : β₁ → K) :
    M *ᵥ w = 0 ↔ M.submatrix eR.symm eC.symm *ᵥ (w ∘ eC.symm) = 0 := by
  constructor <;> intro h <;> ext row
  · obtain ⟨c, rfl⟩ := eR.surjective row
    have hc : ∑ j : β₁, M c j * w j = 0 := congrFun h c
    simpa [mulVec, dotProduct, Equiv.symm_apply_apply,
      ← eC.symm.sum_comp (fun j ↦ M c j * w j)] using hc
  · have hrow : ∑ j : β₂, M row (eC.symm j) * w (eC.symm j) = 0 := by
      simpa [mulVec, dotProduct, Equiv.symm_apply_apply] using congrFun h (eR row)
    rw [eC.symm.sum_comp (fun j ↦ M row j * w j)] at hrow
    exact hrow

/-- Equations  ($k = 1$),  ($k = 2$),  ($k = 3$), and general
 (`main.tex:480, 485, 520, 524-536`): for any $k \in \mathbb{N}$ ($l = k + 1$),
$\mathrm{rank}\,\mathcal{F}_{k+1} = \mathrm{rank}\,\mathcal{F}_{k+1,L}$ holds if and only if
$\ker B_C(k+1) \subseteq \ker B_L(k+1)$. -/
theorem rank_blockMatF_eq_rank_blockMatFL_kcf_iff {K : Type*} [Field K]
    {mε pε nε nf nσ mη nη m n p r : ℕ}
    (hε : mε + pε = nε) (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (A₁ : Matrix (Fin mε) (Fin mε) K) (A₂ : Matrix (Fin mε) (Fin pε) K)
    (Jf : Matrix (Fin nf) (Fin nf) K) (Jσ : Matrix (Fin nσ) (Fin nσ) K)
    (Eη Aη : Matrix (Fin mη) (Fin nη) K) (hEη : LinearMap.ker Eη.mulVecLin = ⊥)
    (C : Matrix (Fin p) (Fin n) K) (L : Matrix (Fin r) (Fin n) K) (k : ℕ) :
    (blockMatF
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη)
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη) C (k + 1)).rank =
    (blockMatFL
      (blockDiag4 hm hn (horizCat hε (1 : Matrix (Fin mε) (Fin mε) K) 0) 1 Jσ Eη)
      (blockDiag4 hm hn (horizCat hε A₁ A₂) Jf 1 Aη) C L (k + 1)).rank ↔
    LinearMap.ker (kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C)
        A₁ A₂ Jσ k).mulVecLin ≤
      LinearMap.ker (kcfRedUpper (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L)
        A₁ A₂ Jσ k).mulVecLin := by
  rw [rank_blockMatF_kcf_eq hε hm hn A₁ A₂ Jf Jσ Eη Aη hEη C k,
    rank_blockMatFL_kcf_eq hε hm hn A₁ A₂ Jf Jσ Eη Aη hEη C L k,
    add_right_inj, kcfRedCL_def, eq_comm]
  let BC := kcfRedC (kcfSub1 hε hn C) (kcfSub2 hε hn C) (kcfSubSigma hn C) A₁ A₂ Jσ k
  let BL := kcfRedUpper (kcfSub1 hε hn L) (kcfSub2 hε hn L) (kcfSubSigma hn L) A₁ A₂ Jσ k
  let eC : (Fin k × Fin p) ⊕ Fin nσ ≃ Fin (k * p + nσ) :=
    (finProdFinEquiv.sumCongr (Equiv.refl (Fin nσ))).trans finSumFinEquiv
  let eL : Fin k × Fin r ≃ Fin (k * r) := finProdFinEquiv
  let eCol : Fin nσ ⊕ (Fin k × Fin pε) ≃ Fin (nσ + k * pε) :=
    ((Equiv.refl (Fin nσ)).sumCongr finProdFinEquiv).trans finSumFinEquiv
  let BC' : Matrix (Fin (k * p + nσ)) (Fin (nσ + k * pε)) K := BC.submatrix eC.symm eCol.symm
  let BL' : Matrix (Fin (k * r)) (Fin (nσ + k * pε)) K := BL.submatrix eL.symm eCol.symm
  have hkerCL : ∀ w : Fin nσ ⊕ (Fin k × Fin pε) → K,
      w ∈ LinearMap.ker (Matrix.fromRows BC BL).mulVecLin ↔
        (w ∘ eCol.symm) ∈ LinearMap.ker (Matrix.fromRows BC' BL').mulVecLin := fun w ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.fromRows_mulVec,
      LinearMap.mem_ker, mulVecLin_apply, Matrix.fromRows_mulVec]
    have hBC := submatrix_mulVec_eq_zero_iff eC eCol BC w
    have hBL := submatrix_mulVec_eq_zero_iff eL eCol BL w
    constructor <;> intro h <;> ext row
    · cases row with
      | inl r => exact congrFun (hBC.mp (funext fun x ↦ congrFun h (Sum.inl x))) r
      | inr r => exact congrFun (hBL.mp (funext fun x ↦ congrFun h (Sum.inr x))) r
    · cases row with
      | inl r => exact congrFun (hBC.mpr (funext fun x ↦ congrFun h (Sum.inl x))) r
      | inr r => exact congrFun (hBL.mpr (funext fun x ↦ congrFun h (Sum.inr x))) r
  have hrC : BC'.rank = BC.rank := rank_eq_of_ker_equiv_dim BC' BC
    (by simp [Fintype.card_sum, Fintype.card_prod])
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z ∘ eCol, by
        rw [LinearMap.mem_ker, mulVecLin_apply, submatrix_mulVec_eq_zero_iff eC eCol BC (z ∘ eCol)]
        simpa [Function.comp_assoc, BC'] using hz⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨w, hw⟩ ↦ ⟨w ∘ eCol.symm, by
        rw [LinearMap.mem_ker, mulVecLin_apply, ← submatrix_mulVec_eq_zero_iff eC eCol BC w]
        exact hw⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| funext fun c ↦ by simp
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun c ↦ by simp }
  have hrCL : (Matrix.fromRows BC' BL').rank = (Matrix.fromRows BC BL).rank :=
    rank_eq_of_ker_equiv_dim (Matrix.fromRows BC' BL') (Matrix.fromRows BC BL)
      (by simp [Fintype.card_sum, Fintype.card_prod])
      { toFun := fun ⟨z, hz⟩ ↦ ⟨z ∘ eCol, (hkerCL (z ∘ eCol)).mpr <| by
          simpa [Function.comp_assoc] using hz⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun ⟨w, hw⟩ ↦ ⟨w ∘ eCol.symm, (hkerCL w).mp hw⟩
        left_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| funext fun c ↦ by simp
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun c ↦ by simp }
  rw [← hrCL, ← hrC, rank_fromRows_eq_left_iff_ker_le BC' BL']
  constructor
  · intro h w hw
    rw [LinearMap.mem_ker, mulVecLin_apply, submatrix_mulVec_eq_zero_iff eL eCol BL w]
    refine h ?_
    rw [LinearMap.mem_ker, mulVecLin_apply, ← submatrix_mulVec_eq_zero_iff eC eCol BC w]
    exact hw
  · intro h z hz
    have h' := h (by
      rw [LinearMap.mem_ker, mulVecLin_apply, submatrix_mulVec_eq_zero_iff eC eCol BC (z ∘ eCol)]
      simpa [Function.comp_assoc, BC'] using hz)
    rw [LinearMap.mem_ker, mulVecLin_apply,
      show z = (z ∘ eCol) ∘ eCol.symm from funext fun c ↦ by simp,
      ← submatrix_mulVec_eq_zero_iff eL eCol BL (z ∘ eCol)]
    exact h'

/-- The `η`-block matrix `kroneckerEtaPencilE` has trivial kernel (full column rank). -/
theorem ker_kroneckerEtaPencilE_eq_bot {p m n : ℕ} {K : Type*} [Field K]
    (η : Fin p → ℕ) (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) :
    LinearMap.ker (kroneckerEtaPencilE (R := K) η hm hn).mulVecLin = ⊥ := by
  have hr := rank_kroneckerEtaPencilE (K := K) η hm hn
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (kroneckerEtaPencilE (R := K) η hm hn).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change (kroneckerEtaPencilE (R := K) η hm hn).rank +
    Module.finrank K (LinearMap.ker (kroneckerEtaPencilE (R := K) η hm hn).mulVecLin) = n at hrn
  exact Submodule.finrank_eq_zero.mp (by omega)

end Papers.arxiv_2201_07575
