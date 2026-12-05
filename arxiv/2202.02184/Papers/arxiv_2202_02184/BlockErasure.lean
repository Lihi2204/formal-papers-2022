module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02184.Converse
public import Papers.arxiv_2202_02184.ErasureChannels
public import Papers.arxiv_2202_02184.MultipartiteEntropy

/-!
# Block erasure channel converse and triple-tradeoff Singleton bounds (Sections 6–8)

This module evaluates the one-shot converse information quantities of Theorem 5 on the uniform
block erasure channel `𝓔_{q, w, n}` for arbitrary erasure weight `0 ≤ w ≤ n`, proves the general
block erasure information bound (used both for Theorem 8 and for the i.i.d. erasure converse in
Theorem 6), proves Theorem 8 (Capacity region bound for the block erasure channel with `ε = 0`),
and derives the Section 8 specializations to EAQECC, QECC (quantum Singleton bound), and classical
codes (classical Singleton bound) (`arXiv:2202.02184`, Sections 6 and 8).

## Main definitions

* `blockErasureRegion`: the parameterized triple-tradeoff Singleton region for `𝓔_{q, d - 1, n}`.

## Main results

* `blockErasure_info_formulas`: exact evaluation of `I(U A^n : B^n)`, `I(A^n ⟩ B^n U)`, and
  `I(U : B^n) + I(A^n ⟩ B^n U)` for `blockErasureChannel q w n hw` (`main.tex:870-876`).
* `blockErasure_info_bound`: universal bound for all `0 ≤ w ≤ n` and `1 ≤ q` via Lemmas 3 and 4.
* `oneShotRateRegion_blockErasure_subset`: inclusion of `oneShotRateRegion` for block erasure
  in the parameterized region.
* `thm_block_erasure`: **Theorem 8** (`thm:block-erasure`, `main.tex:804-910`).
* `singleton_eaqecc`, `singleton_qecc`, `singleton_classical`: Section 8 specializations (`C = 0`,
  `C = E = 0`, and `Q = E = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

section BlockErasureEvaluation

/-- Parameterized Singleton rate region for the block erasure channel `𝓔_{q, w, n}`
(`main.tex:808-812` with `w = d - 1`). -/
@[expose] def blockErasureRegion (q w n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  { r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.logb 2 q ∧
      r.1 + 2 * r.2.1 ≤ ((n - w : ℕ) : ℝ) * (Real.logb 2 q + t) ∧
      r.2.1 - r.2.2 ≤ ((n : ℝ) - 2 * w) * t ∧
      r.1 + r.2.1 - r.2.2 ≤ ((n - w : ℕ) : ℝ) * Real.logb 2 q - (w : ℝ) * t }

/-- Canonical equivalence identifying the non-erased coordinates `Jᶜ` of a `w`-subset `J` with
`Fin (n - w)`. -/
private def complEquivFin {n w : ℕ} (J : {J : Finset (Fin n) // J ∈
    (Finset.univ : Finset (Fin n)).powersetCard w}) :
    Fin (n - w) ≃ {j : Fin n // j ∉ J.1} :=
  (Fintype.equivFinOfCardEq (by
    have hcard : #J.1 = w := (Finset.mem_powersetCard.mp J.2).2
    have heq : Fintype.card {j : Fin n // j ∉ J.1} = #J.1ᶜ := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_compl.mpr hj⟩
          invFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_compl.mp hj⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_compl, Fintype.card_fin, hcard])).symm

private def erasureEmbedFun {q w n : ℕ}
    (J : ↥((Finset.univ : Finset (Fin n)).powersetCard w)) (x : Fin (n - w) → Fin q) :
    Fin n → Option (Fin q) :=
  fun j => if hj : j ∈ J.1 then none else some (x ((complEquivFin J).symm ⟨j, hj⟩))

/-- Rectangular isometry embedding `↥(powersetCard w univ) × (Fin (n - w) → Fin q)` into
`Fin n → Option (Fin q)` by placing `none` on `J` and `some (x r)` on `Jᶜ`. -/
private def erasureBlockIsometry (q w n : ℕ) :
    Matrix (Fin n → Option (Fin q))
      (↥((Finset.univ : Finset (Fin n)).powersetCard w) × (Fin (n - w) → Fin q)) ℂ :=
  Matrix.of fun y p => if y = erasureEmbedFun p.1 p.2 then 1 else 0

private theorem erasedSet_erasureEmbedFun {q w n : ℕ}
    (J : ↥((Finset.univ : Finset (Fin n)).powersetCard w)) (x : Fin (n - w) → Fin q) :
    erasedSet (erasureEmbedFun J x) = J.1 := by
  ext j
  by_cases hj : j ∈ J.1 <;> simp [mem_erasedSet, erasureEmbedFun, hj]

private theorem erasureEmbedFun_injective {q w n : ℕ} :
    Function.Injective (fun p : ↥((Finset.univ : Finset (Fin n)).powersetCard w) ×
      (Fin (n - w) → Fin q) => erasureEmbedFun p.1 p.2) := by
  rintro ⟨J₁, x₁⟩ ⟨J₂, x₂⟩ h
  dsimp only at h
  have hJ : J₁ = J₂ := by
    apply Subtype.ext
    rw [← erasedSet_erasureEmbedFun J₁ x₁, ← erasedSet_erasureEmbedFun J₂ x₂, h]
  subst hJ
  refine Prod.ext rfl ?_
  funext r
  have hr := congrFun h (complEquivFin J₁ r).1
  simp only [erasureEmbedFun, (complEquivFin J₁ r).2, ↓reduceDIte, Option.some.injEq] at hr
  simpa using hr

private theorem erasureBlockIsometry_isometry (q w n : ℕ) :
    (erasureBlockIsometry q w n)ᴴ * erasureBlockIsometry q w n = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (erasureEmbedFun p₁.1 p₁.2)]
  · by_cases hp : p₁ = p₂
    · subst hp; simp [erasureBlockIsometry, conjTranspose_apply]
    · have hne : erasureEmbedFun p₁.1 p₁.2 ≠ erasureEmbedFun p₂.1 p₂.2 :=
        fun h => hp (erasureEmbedFun_injective h)
      simp [erasureBlockIsometry, conjTranspose_apply, hp, hne]
  · intro y _ hy
    simp [erasureBlockIsometry, conjTranspose_apply, hy]
  · simp

/-- Coordinate reindexing `({j // j ∈ Jᶜ} → Fin q) ≃ (Fin (n - w) → Fin q)` for `#J = w`. -/
private def complFnEquiv {q w n : ℕ}
    (J : ↥((Finset.univ : Finset (Fin n)).powersetCard w)) :
    ({j : Fin n // j ∈ J.1ᶜ} → Fin q) ≃ (Fin (n - w) → Fin q) where
  toFun f r := f ⟨(complEquivFin J r).1, Finset.mem_compl.mpr (complEquivFin J r).2⟩
  invFun g j := g ((complEquivFin J).symm ⟨j.1, Finset.mem_compl.mp j.2⟩)
  left_inv f := funext fun ⟨j, hj⟩ => by simp
  right_inv g := funext fun r => by simp

/-- Action of `id_κ ⊗ blockErasureChannel q w n hw` factored through `1_κ ⊗ erasureBlockIsometry`
into a block-diagonal state over `J ∈ powersetCard w univ`. -/
private theorem tensorIdLeft_blockErasure_eq_conj
    {κ : Type*} [Fintype κ] [DecidableEq κ] (q w n : ℕ) (hw : w ≤ n)
    (ρ : Matrix (κ × (Fin n → Fin q)) (κ × (Fin n → Fin q)) ℂ) :
    let V := erasureBlockIsometry q w n
    let eAssoc : (κ × (↥((Finset.univ : Finset (Fin n)).powersetCard w) ×
        (Fin (n - w) → Fin q))) ≃
        (↥((Finset.univ : Finset (Fin n)).powersetCard w) × (κ × (Fin (n - w) → Fin q))) :=
      { toFun := fun ⟨k, ⟨J, x⟩⟩ => ⟨J, ⟨k, x⟩⟩
        invFun := fun ⟨J, ⟨k, x⟩⟩ => ⟨k, ⟨J, x⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let block (J : ↥((Finset.univ : Finset (Fin n)).powersetCard w)) :
        Matrix (κ × (Fin (n - w) → Fin q)) (κ × (Fin (n - w) → Fin q)) ℂ :=
      Matrix.reindex ((Equiv.prodComm _ κ).trans ((Equiv.refl κ).prodCongr (complFnEquiv J)))
        ((Equiv.prodComm _ κ).trans ((Equiv.refl κ).prodCongr (complFnEquiv J)))
        (subsetMarginalWithEnv (A := fun _ : Fin n => Fin q)
          (Matrix.reindex (Equiv.prodComm κ _) (Equiv.prodComm κ _) ρ) J.1ᶜ)
    (blockErasureChannel q w n hw).tensorIdLeft κ ρ =
      ((1 : Matrix κ κ ℂ) ⊗ₖ V) *
        Matrix.reindex eAssoc.symm eAssoc.symm
          (blockDiagState (fun _ => (Nat.choose n w : ℝ)⁻¹) block) *
        ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ := by
  intro V eAssoc block
  ext ⟨k₁, y₁⟩ ⟨k₂, y₂⟩
  rw [QuantumChannel.tensorIdLeft_apply, blockErasureChannel_apply, Matrix.sum_apply]
  have hRHS :
      (((1 : Matrix κ κ ℂ) ⊗ₖ V) *
        Matrix.reindex eAssoc.symm eAssoc.symm
          (blockDiagState (fun _ => (Nat.choose n w : ℝ)⁻¹) block) *
        ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ) (k₁, y₁) (k₂, y₂) =
      ∑ J : ↥((Finset.univ : Finset (Fin n)).powersetCard w),
        ∑ x₁ : Fin (n - w) → Fin q, ∑ x₂ : Fin (n - w) → Fin q,
          V y₁ (J, x₁) *
            (((Nat.choose n w : ℝ)⁻¹ : ℂ) * block J (k₁, x₁) (k₂, x₂)) *
            star (V y₂ (J, x₂)) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k₂]
    · simp only [ite_true, one_mul]
      have hinner (J₂ : ↥((Finset.univ : Finset (Fin n)).powersetCard w))
          (x₂ : Fin (n - w) → Fin q) :
          (∑ k' : κ, ∑ J₁ : ↥((Finset.univ : Finset (Fin n)).powersetCard w),
            ∑ x₁ : Fin (n - w) → Fin q,
              (if k₁ = k' then (1 : ℂ) else 0) * V y₁ (J₁, x₁) *
                Matrix.reindex eAssoc.symm eAssoc.symm
                  (blockDiagState (fun _ => (Nat.choose n w : ℝ)⁻¹) block)
                  (k', (J₁, x₁)) (k₂, (J₂, x₂))) * star (V y₂ (J₂, x₂)) =
          ∑ x₁ : Fin (n - w) → Fin q,
            V y₁ (J₂, x₁) * (((Nat.choose n w : ℝ)⁻¹ : ℂ) * block J₂ (k₁, x₁) (k₂, x₂)) *
              star (V y₂ (J₂, x₂)) := by
        rw [Finset.sum_eq_single k₁]
        · rw [Finset.sum_eq_single J₂]
          · rw [Finset.sum_mul]
            refine sum_congr rfl fun x₁ _ => ?_
            simp [eAssoc, blockDiagState_apply]
          · intro J₁ _ hJ₁
            exact Finset.sum_eq_zero fun x₁ _ => by simp [eAssoc, blockDiagState_apply, hJ₁]
          · simp
        · intro k' _ hk'
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hk']
        · simp
      simp_rw [hinner]
      refine sum_congr rfl fun J _ => Finset.sum_comm
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hk']
    · simp
  rw [hRHS, ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard w)]
  refine sum_congr rfl fun J _ => ?_
  rw [Matrix.smul_apply, Complex.real_smul]
  by_cases hE : erasedSet y₁ = J.1 ∧ erasedSet y₂ = J.1
  · obtain ⟨hE1, hE2⟩ := hE
    let x₁ : Fin (n - w) → Fin q := fun r => (y₁ (complEquivFin J r).1).get (by
      have hn : (complEquivFin J r).1 ∉ erasedSet y₁ := hE1.symm ▸ (complEquivFin J r).2
      rw [mem_erasedSet] at hn
      exact Option.isSome_iff_ne_none.mpr hn)
    let x₂ : Fin (n - w) → Fin q := fun r => (y₂ (complEquivFin J r).1).get (by
      have hn : (complEquivFin J r).1 ∉ erasedSet y₂ := hE2.symm ▸ (complEquivFin J r).2
      rw [mem_erasedSet] at hn
      exact Option.isSome_iff_ne_none.mpr hn)
    have hy1 : y₁ = erasureEmbedFun J x₁ := by
      funext j
      simp only [erasureEmbedFun]
      by_cases hj : j ∈ J.1
      · have hj' : j ∈ erasedSet y₁ := hE1.symm ▸ hj
        rw [mem_erasedSet] at hj'
        simp [hj, hj']
      · simp only [hj, ↓reduceDIte, x₁]
        have heq : (complEquivFin J ((complEquivFin J).symm ⟨j, hj⟩)).1 = j := by simp
        generalize_proofs hget
        rw [Option.some_get]
        exact congrArg y₁ heq.symm
    have hy2 : y₂ = erasureEmbedFun J x₂ := by
      funext j
      simp only [erasureEmbedFun]
      by_cases hj : j ∈ J.1
      · have hj' : j ∈ erasedSet y₂ := hE2.symm ▸ hj
        rw [mem_erasedSet] at hj'
        simp [hj, hj']
      · simp only [hj, ↓reduceDIte, x₂]
        have heq : (complEquivFin J ((complEquivFin J).symm ⟨j, hj⟩)).1 = j := by simp
        generalize_proofs hget
        rw [Option.some_get]
        exact congrArg y₂ heq.symm
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₂]
      · conv_rhs =>
          simp only [V, erasureBlockIsometry, Matrix.of_apply, hy1, hy2,
            ite_true, one_mul, star_one, mul_one]
        refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
        rw [eraseSubsetChannel_apply_of_erasedSet_eq J.1 (matrixBlock ρ k₁ k₂) hE1 hE2]
        simp only [block, Matrix.reindex_apply, Matrix.submatrix_apply,
          subsetMarginalWithEnv_apply, Equiv.symm_trans_apply,
          Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
          Equiv.prodComm_symm, Equiv.prodComm_apply, matrixBlock_apply]
        let eZ : ({j : Fin n // j ∈ J.1} → Fin q) ≃ ({j : Fin n // j ∉ J.1ᶜ} → Fin q) :=
          { toFun := fun z ⟨j, hj⟩ => z ⟨j, by simpa using hj⟩
            invFun := fun z ⟨j, hj⟩ => z ⟨j, by simpa using hj⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine Fintype.sum_equiv eZ _ _ fun z => ?_
        congr 1 <;> refine Prod.ext rfl ?_ <;> funext j <;> by_cases hj : j ∈ J.1
        · simp [piSplitEquiv_symm_apply, eZ, hj]
        · simp [piSplitEquiv_symm_apply, hj, complFnEquiv, x₁]
        · simp [piSplitEquiv_symm_apply, eZ, hj]
        · simp [piSplitEquiv_symm_apply, hj, complFnEquiv, x₂]
      · intro x' _ hx'
        have hne : y₂ ≠ erasureEmbedFun J x' := fun h =>
          hx' (Prod.mk.inj (erasureEmbedFun_injective (hy2.symm.trans h))).2.symm
        simp [V, erasureBlockIsometry, hne]
      · simp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun x₂' _ => ?_
      have hne : y₁ ≠ erasureEmbedFun J x' := fun h =>
        hx' (Prod.mk.inj (erasureEmbedFun_injective (hy1.symm.trans h))).2.symm
      simp [V, erasureBlockIsometry, hne]
    · simp
  · have hne : erasedSet y₁ ≠ J.1 ∨ erasedSet y₂ ≠ J.1 := by
      by_contra h; push Not at h; exact hE h
    rw [eraseSubsetChannel_apply_eq_zero_of_ne J.1 _ hne, mul_zero]
    symm
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    rcases hne with h1 | h2
    · have hne1 : y₁ ≠ erasureEmbedFun J x₁ := fun h => h1 (h ▸ erasedSet_erasureEmbedFun J x₁)
      simp [V, erasureBlockIsometry, hne1]
    · have hne2 : y₂ ≠ erasureEmbedFun J x₂ := fun h => h2 (h ▸ erasedSet_erasureEmbedFun J x₂)
      simp [V, erasureBlockIsometry, hne2]

/-- Entropy of `(id_κ ⊗ 𝓔_{q, w, n})(X)` via the block-erasure isometry `V_w`. -/
private theorem blockErasure_tensorIdLeft_entropy {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q w n : ℕ) (hw : w ≤ n)
    {X : Matrix (κ × (Fin n → Fin q)) (κ × (Fin n → Fin q)) ℂ} (hX : IsDensityMatrix X) :
    Cslib.Quantum.vonNeumannEntropy ((blockErasureChannel q w n hw).tensorIdLeft κ X) =
      Real.logb 2 (Nat.choose n w) +
        (Nat.choose n w : ℝ)⁻¹ *
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            Cslib.Quantum.vonNeumannEntropy
              (subsetMarginalWithEnv (A := fun _ : Fin n => Fin q)
                (Matrix.reindex (Equiv.prodComm κ _) (Equiv.prodComm κ _) X) Jᶜ) := by
  have hch_pos : (0 : ℝ) < Nat.choose n w := Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hunif0 : ∀ _ : ↥((Finset.univ : Finset (Fin n)).powersetCard w),
      0 ≤ (Nat.choose n w : ℝ)⁻¹ := fun _ => inv_nonneg.mpr hch_pos.le
  have hunif1 : ∑ _ : ↥((Finset.univ : Finset (Fin n)).powersetCard w),
      (Nat.choose n w : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hch_pos.ne'
  have hHp_unif : (∑ _ : ↥((Finset.univ : Finset (Fin n)).powersetCard w),
      Real.negMulLog (Nat.choose n w : ℝ)⁻¹) / Real.log 2 = Real.logb 2 (Nat.choose n w) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Fintype.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb]
    field_simp [hch_pos.ne', hlog2.ne']
  have hconj := tensorIdLeft_blockErasure_eq_conj (κ := κ) q w n hw X
  dsimp only at hconj
  let V := erasureBlockIsometry q w n
  have hIV : ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      erasureBlockIsometry_isometry, one_kronecker_one]
  have hblk_dens (J : ↥((Finset.univ : Finset (Fin n)).powersetCard w)) :
      IsDensityMatrix (Matrix.reindex
        ((Equiv.prodComm _ κ).trans ((Equiv.refl κ).prodCongr (complFnEquiv J)))
        ((Equiv.prodComm _ κ).trans ((Equiv.refl κ).prodCongr (complFnEquiv J)))
        (subsetMarginalWithEnv (A := fun _ : Fin n => Fin q)
          (Matrix.reindex (Equiv.prodComm κ _) (Equiv.prodComm κ _) X) J.1ᶜ)) :=
    isDensityMatrix_reindex _ (isDensityMatrix_subsetMarginalWithEnv
      (isDensityMatrix_reindex _ hX) J.1ᶜ)
  have hbd_dens := isDensityMatrix_blockDiagState hunif0 hunif1 hblk_dens
  dsimp only
  rw [hconj, vonNeumannEntropy_conj_isometry hIV
      (isDensityMatrix_reindex _ hbd_dens).posSemidef.isHermitian,
    vonNeumannEntropy_reindex _ hbd_dens.posSemidef.isHermitian,
    vonNeumannEntropy_blockDiagState (fun _ => (Nat.choose n w : ℝ)⁻¹) hblk_dens, hHp_unif]
  congr 1
  rw [← Finset.mul_sum, ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard w)]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  exact vonNeumannEntropy_reindex _
    (isDensityMatrix_subsetMarginalWithEnv
      (isDensityMatrix_reindex _ hX) J.1ᶜ).posSemidef.isHermitian

/-- Pure-state complementarity on `A^n × A'^n`: tracing out `A'_J` leaves a marginal with the
same von Neumann entropy as `ρ^J = (Tr_{A^n} |φ⟩⟨φ|)^J`. -/
private theorem pureState_subsetMarginalWithEnv_compl_entropy {q n : ℕ}
    (φ : EuclideanSpace ℂ ((Fin n → Fin q) × (Fin n → Fin q))) (J : Finset (Fin n)) :
    Cslib.Quantum.vonNeumannEntropy
        (subsetMarginalWithEnv (A := fun _ : Fin n => Fin q)
          (Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (pureState φ)) Jᶜ) =
      Cslib.Quantum.vonNeumannEntropy
        (subsetMarginalPlain (A := fun _ : Fin n => Fin q)
          (Cslib.Quantum.partialTraceLeft (pureState φ)) J) := by
  let eSplit : ((Fin n → Fin q) × (Fin n → Fin q)) ≃
      ((({j : Fin n // j ∈ Jᶜ} → Fin q) × (Fin n → Fin q)) ×
        ({j : Fin n // j ∈ J} → Fin q)) :=
    { toFun := fun ⟨a, a'⟩ => ⟨⟨fun j => a' j.1, a⟩, fun j => a' j.1⟩
      invFun := fun ⟨⟨aC, a⟩, aJ⟩ =>
        ⟨a, fun j => if hj : j ∈ J then aJ ⟨j, hj⟩ else aC ⟨j, Finset.mem_compl.mpr hj⟩⟩
      left_inv := fun ⟨a, a'⟩ =>
        Prod.ext rfl (funext fun j => by by_cases hj : j ∈ J <;> simp [hj])
      right_inv := fun ⟨⟨aC, a⟩, aJ⟩ => Prod.ext (Prod.ext
        (funext fun ⟨j, hj⟩ => by simp [Finset.mem_compl.mp hj]) rfl)
        (funext fun ⟨j, hj⟩ => by simp [hj]) }
  let ψ : EuclideanSpace ℂ ((({j : Fin n // j ∈ Jᶜ} → Fin q) × (Fin n → Fin q)) ×
      ({j : Fin n // j ∈ J} → Fin q)) :=
    WithLp.toLp 2 fun x => φ.ofLp (eSplit.symm x)
  have hR_ψ : Cslib.Quantum.partialTraceRight (pureState ψ) =
      subsetMarginalWithEnv (A := fun _ : Fin n => Fin q)
        (Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (pureState φ)) Jᶜ := by
    ext ⟨aC₁, a₁⟩ ⟨aC₂, a₂⟩
    rw [Cslib.Quantum.partialTraceRight_apply, subsetMarginalWithEnv_apply]
    let eC : ({j : Fin n // j ∈ J} → Fin q) ≃ ({j : Fin n // j ∉ Jᶜ} → Fin q) :=
      { toFun := fun z ⟨j, hj⟩ => z ⟨j, by simpa using hj⟩
        invFun := fun z ⟨j, hj⟩ => z ⟨j, by simpa using hj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv eC _ _ fun z => ?_
    have heq (aC : {j : Fin n // j ∈ Jᶜ} → Fin q) (a : Fin n → Fin q) :
        eSplit.symm ((aC, a), z) =
          ((piSplitEquiv (fun _ : Fin n => Fin q) Jᶜ).symm (aC, eC z), a).swap := by
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j ∈ J <;> simp [eSplit, piSplitEquiv_symm_apply, eC, hj]
    simp only [pureState_apply, ψ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply]
    rw [heq aC₁ a₁, heq aC₂ a₂]
  have hL_ψ : Cslib.Quantum.partialTraceLeft (pureState ψ) =
      subsetMarginalPlain (A := fun _ : Fin n => Fin q)
        (Cslib.Quantum.partialTraceLeft (pureState φ)) J := by
    ext z₁ z₂
    rw [Cslib.Quantum.partialTraceLeft_apply, subsetMarginalPlain_apply, Fintype.sum_prod_type]
    simp_rw [Cslib.Quantum.partialTraceLeft_apply]
    let eC : ({j : Fin n // j ∈ Jᶜ} → Fin q) ≃ ({j : Fin n // j ∉ J} → Fin q) :=
      { toFun := fun y ⟨j, hj⟩ => y ⟨j, Finset.mem_compl.mpr hj⟩
        invFun := fun y ⟨j, hj⟩ => y ⟨j, Finset.mem_compl.mp hj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv eC _ _ fun y => sum_congr rfl fun a _ => ?_
    have heq (z : {j : Fin n // j ∈ J} → Fin q) :
        eSplit.symm ((y, a), z) =
          (a, (piSplitEquiv (fun _ : Fin n => Fin q) J).symm (z, eC y)) := by
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j ∈ J <;> simp [eSplit, piSplitEquiv_symm_apply, eC, hj]
    simp only [pureState_apply, ψ]
    rw [heq z₁, heq z₂]
  rw [← hR_ψ, ← hL_ψ, vonNeumannEntropy_partialTrace_pureState_eq ψ]

/-- **Exact block-erasure information formulas** (`main.tex:870-876`):
for any pure-state ensemble `(p, φ)` on `(Fin n → Fin q) × (Fin n → Fin q)` with
`ρ_u = Tr_{A^n}(|φ_u⟩⟨φ_u|)` and `ρ̄ = ∑_u p(u) ρ_u`, the output
`σ = cqChannelOutput (blockErasureChannel q w n hw) p φ` satisfies:
* `I(U A^n : B^n)_σ = 𝔼_{|I|=n-w} S(ρ̄^I) + ∑_u p(u) S(ρ_u) - 𝔼_{|J|=w} ∑_u p(u) S(ρ_u^J)`,
* `I(A^n ⟩ B^n U)_σ = 𝔼_{|I|=n-w} ∑_u p(u) S(ρ_u^I) - 𝔼_{|J|=w} ∑_u p(u) S(ρ_u^J)`,
* `I(U : B^n)_σ + I(A^n ⟩ B^n U)_σ = 𝔼_{|I|=n-w} S(ρ̄^I) - 𝔼_{|J|=w} ∑_u p(u) S(ρ_u^J)`. -/
theorem blockErasure_info_formulas {U : Type*} [Fintype U] [DecidableEq U]
    (q w n : ℕ) (hw : w ≤ n)
    {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ ((Fin n → Fin q) × (Fin n → Fin q))} (hφ : ∀ u, ‖φ u‖ = 1) :
    let σ := cqChannelOutput (blockErasureChannel q w n hw) p φ
    let ρ : U → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
      fun u => Cslib.Quantum.partialTraceLeft (pureState (φ u))
    let ρBar : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ := ∑ u : U, p u • ρ u
    mutualInfo σ =
        expectedSubsetEntropy (A := fun _ : Fin n => Fin q) ρBar (n - w) +
          (∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u)) -
          ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ∧
      cqCoherentInfo σ =
        (∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w)) -
          ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ∧
      mutualInfo (cqMarginalUB σ) + cqCoherentInfo σ =
        expectedSubsetEntropy (A := fun _ : Fin n => Fin q) ρBar (n - w) -
          ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
  intro σ ρ ρBar
  have hρ_dens (u : U) : IsDensityMatrix (ρ u) :=
    (isDensityMatrix_pureState (hφ u)).partialTraceLeft
  have hρBar_dens : IsDensityMatrix ρBar := by
    refine ⟨posSemidef_sum _ fun u _ => (hρ_dens u).posSemidef.smul (hp0 u), ?_⟩
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, (hρ_dens _).trace_eq_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  let N := blockErasureChannel q w n hw
  have hσ_dens : IsDensityMatrix σ := isDensityMatrix_cqChannelOutput N hp0 hp1 hφ
  have hcompl_exp (M : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
      (Nat.choose n w : ℝ)⁻¹ *
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            Cslib.Quantum.vonNeumannEntropy
              (subsetMarginalPlain (A := fun _ : Fin n => Fin q) M Jᶜ) =
        expectedSubsetEntropy (A := fun _ : Fin n => Fin q) M (n - w) := by
    rw [expectedSubsetEntropy_eq_avg, Nat.choose_symm hw]
    congr 1
    refine Finset.sum_bij (fun J _ => Jᶜ) ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hJ ⊢
      rw [Finset.card_compl, Fintype.card_fin, hJ]
    · intro J₁ _ J₂ _ h; exact compl_inj_iff.mp h
    · intro I hI
      refine ⟨Iᶜ, ?_, compl_compl I⟩
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI ⊢
      rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    · intro _ _; rfl
  have hent_plain (M : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (hM : IsDensityMatrix M) :
      Cslib.Quantum.vonNeumannEntropy (N M) =
        Real.logb 2 (Nat.choose n w) +
          expectedSubsetEntropy (A := fun _ : Fin n => Fin q) M (n - w) := by
    let eU : (Unit × (Fin n → Fin q)) ≃ (Fin n → Fin q) := Equiv.punitProd _
    let eUB : (Unit × (Fin n → Option (Fin q))) ≃ (Fin n → Option (Fin q)) := Equiv.punitProd _
    have hN_eq : Matrix.reindex eUB eUB
        (N.tensorIdLeft Unit (Matrix.reindex eU.symm eU.symm M)) = N M := by
      ext b₁ b₂
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, QuantumChannel.tensorIdLeft_apply]
      exact congrArg (fun X => N X b₁ b₂) (by ext a₁ a₂; simp [matrixBlock_apply, eU])
    rw [← hN_eq, vonNeumannEntropy_reindex eUB
        ((N.tensorIdLeft Unit).apply_isDensityMatrix
          (isDensityMatrix_reindex eU.symm hM)).posSemidef.isHermitian,
      blockErasure_tensorIdLeft_entropy q w n hw (isDensityMatrix_reindex eU.symm hM),
      ← hcompl_exp M]
    congr 2
    refine sum_congr rfl fun J _ => ?_
    let eP : (({j : Fin n // j ∈ Jᶜ} → Fin q) × Unit) ≃ ({j : Fin n // j ∈ Jᶜ} → Fin q) :=
      Equiv.prodPUnit _
    have hsub : Matrix.reindex eP eP
        (subsetMarginalWithEnv (A := fun _ : Fin n => Fin q)
          (Matrix.reindex (Equiv.prodComm Unit _) (Equiv.prodComm Unit _)
            (Matrix.reindex eU.symm eU.symm M)) Jᶜ) =
        subsetMarginalPlain (A := fun _ : Fin n => Fin q) M Jᶜ := by
      ext x₁ x₂
      simp [subsetMarginalWithEnv_apply, subsetMarginalPlain_apply, eP, eU]
    rw [← hsub, vonNeumannEntropy_reindex eP
      (isDensityMatrix_subsetMarginalWithEnv
        (isDensityMatrix_reindex _ (isDensityMatrix_reindex eU.symm hM)) Jᶜ).posSemidef.isHermitian]
  -- 1. Evaluate `S(B^n)_σ`.
  have hS_B : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ) =
      Real.logb 2 (Nat.choose n w) +
        expectedSubsetEntropy (A := fun _ : Fin n => Fin q) ρBar (n - w) := by
    rw [partialTraceLeft_cqChannelOutput N p φ]
    exact hent_plain ρBar hρBar_dens
  -- 2. Evaluate `S(U)_σ = H(p)`, `S(U A^n)_σ = H(p) + ∑_u p(u) S(ρ_u)`.
  let Hp : ℝ := (∑ u : U, Real.negMulLog (p u)) / Real.log 2
  have hS_U :
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (cqMarginalUB σ)) = Hp := by
    rw [cqMarginalUB_cqChannelOutput N p φ,
      partialTraceRight_blockDiagState p
        (fun u => (N.apply_isDensityMatrix (hρ_dens u)).trace_eq_one),
      vonNeumannEntropy_diagonal]
  have hS_UA : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ) =
      Hp + ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u) := by
    rw [partialTraceRight_cqChannelOutput N p φ,
      vonNeumannEntropy_blockDiagState p
        (fun u => (isDensityMatrix_pureState (hφ u)).partialTraceRight)]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [vonNeumannEntropy_partialTrace_pureState_eq (φ u)]
  -- 3. Evaluate `S(U B^n)_σ = H(p) + log₂ C(n, w) + ∑_u p(u) E_{|I|=n-w} S(ρ_u^I)`.
  have hS_UB : Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ) =
      Hp + Real.logb 2 (Nat.choose n w) +
        ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) := by
    rw [cqMarginalUB_cqChannelOutput N p φ,
      vonNeumannEntropy_blockDiagState p fun u => N.apply_isDensityMatrix (hρ_dens u)]
    simp_rw [hent_plain (ρ _) (hρ_dens _), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hp1, one_mul]
    ring
  -- 4. Evaluate `S(U A^n B^n)_σ = H(p) + log₂ C(n, w) + ∑_u p(u) E_{|J|=w} S(ρ_u^J)`.
  have hS_UAB : Cslib.Quantum.vonNeumannEntropy σ =
      Hp + Real.logb 2 (Nat.choose n w) +
        ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
    rw [vonNeumannEntropy_cqChannelOutput N hp0 hp1 hφ]
    have hent_u (u : U) :
        Cslib.Quantum.vonNeumannEntropy (N.tensorIdLeft (Fin n → Fin q) (pureState (φ u))) =
          Real.logb 2 (Nat.choose n w) +
            expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
      rw [blockErasure_tensorIdLeft_entropy q w n hw (isDensityMatrix_pureState (hφ u)),
        expectedSubsetEntropy_eq_avg]
      refine congrArg (fun x => Real.logb 2 (Nat.choose n w) + (Nat.choose n w : ℝ)⁻¹ * x) ?_
      refine sum_congr rfl fun J _ => pureState_subsetMarginalWithEnv_compl_entropy (φ u) J
    simp_rw [hent_u, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
    ring
  -- Combine all four entropies!
  have hcoh_eq := cqCoherentInfo_eq_sub hσ_dens
  have hL_UB := partialTraceLeft_cqMarginalUB σ
  refine ⟨?_, ?_, ?_⟩
  · rw [mutualInfo_eq, hS_UA, hS_B, hS_UAB]; ring
  · rw [hcoh_eq, hS_UB, hS_UAB]; ring
  · rw [mutualInfo_eq, hS_U, hL_UB, hS_B, hcoh_eq, hS_UAB]; ring

/-- **General block erasure channel information bound** (`main.tex:878-910`):
for any `0 ≤ w ≤ n`, `1 ≤ q`, and pure-state ensemble `(p, φ)`, there exists `t ∈ [0, log₂ q]`
simultaneously upper-bounding all three converse information quantities of `𝓔_{q, w, n}`. -/
theorem blockErasure_info_bound {U : Type*} [Fintype U] [DecidableEq U]
    (q w n : ℕ) (hq : 1 ≤ q) (hw : w ≤ n)
    {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ ((Fin n → Fin q) × (Fin n → Fin q))} (hφ : ∀ u, ‖φ u‖ = 1) :
    let σ := cqChannelOutput (blockErasureChannel q w n hw) p φ
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.logb 2 q ∧
      mutualInfo σ ≤ ((n - w : ℕ) : ℝ) * (Real.logb 2 q + t) ∧
      cqCoherentInfo σ ≤ ((n : ℝ) - 2 * w) * t ∧
      mutualInfo (cqMarginalUB σ) + cqCoherentInfo σ ≤
        ((n - w : ℕ) : ℝ) * Real.logb 2 q - (w : ℝ) * t := by
  intro σ
  obtain ⟨hI1, hI2, hI3⟩ := blockErasure_info_formulas q w n hw hp0 hp1 hφ
  dsimp only at hI1 hI2 hI3
  let ρ : U → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
    fun u => Cslib.Quantum.partialTraceLeft (pureState (φ u))
  let ρBar : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ := ∑ u : U, p u • ρ u
  have hρ_dens (u : U) : IsDensityMatrix (ρ u) :=
    (isDensityMatrix_pureState (hφ u)).partialTraceLeft
  have hρBar_dens : IsDensityMatrix ρBar := by
    refine ⟨posSemidef_sum _ fun u _ => (hρ_dens u).posSemidef.smul (hp0 u), ?_⟩
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, (hρ_dens _).trace_eq_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  -- Upper bound `𝔼_{|I|=n-w} S(ρ̄^I) ≤ (n - w) log₂ q` (valid for all `0 ≤ w ≤ n`).
  have hE_bar_le : expectedSubsetEntropy (A := fun _ : Fin n => Fin q) ρBar (n - w) ≤
      ((n - w : ℕ) : ℝ) * Real.logb 2 q := by
    rw [expectedSubsetEntropy_eq_avg]
    have hc_pos : (0 : ℝ) < Nat.choose n (n - w) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le n w))
    have hsum : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - w),
        Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain (A := fun _ : Fin n => Fin q) ρBar I) ≤
        (Nat.choose n (n - w) : ℝ) * (((n - w : ℕ) : ℝ) * Real.logb 2 q) := by
      calc
        _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - w),
              ((n - w : ℕ) : ℝ) * Real.logb 2 q := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hcardI : #I = n - w := (Finset.mem_powersetCard.mp hI).2
          have hub := vonNeumannEntropy_le_logb_card
            (isDensityMatrix_subsetMarginalPlain (A := fun _ : Fin n => Fin q) hρBar_dens I)
          have hc : Fintype.card ({i : Fin n // i ∈ I} → Fin q) = q ^ (n - w) := by
            simp [hcardI]
          rw [hc, Nat.cast_pow, Real.logb_pow] at hub
          exact hub
        _ = (Nat.choose n (n - w) : ℝ) * (((n - w : ℕ) : ℝ) * Real.logb 2 q) := by
          simp [Finset.card_powersetCard, Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc_pos.le)
    rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hmul
  have hlog_nonneg : 0 ≤ Real.logb 2 q :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  -- Case split on `w = 0`, `1 ≤ w ∧ 2 * w ≤ n`, and `n < 2 * w`.
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · -- Case `w = 0`: no erasures.
    have h0 (u : U) : expectedSubsetEntropy (A := fun _ : Fin n => Fin q)
        (Cslib.Quantum.partialTraceLeft (pureState (φ u))) 0 = 0 := by
      simp only [expectedSubsetEntropy_eq_avg, Nat.choose_zero_right, Nat.cast_one, inv_one,
        one_mul, Finset.powersetCard_zero, Finset.sum_singleton]
      exact subsetMarginalPlain_empty_entropy (A := fun _ : Fin n => Fin q) (hρ_dens u)
    have hn_ent (u : U) : expectedSubsetEntropy (A := fun _ : Fin n => Fin q)
        (Cslib.Quantum.partialTraceLeft (pureState (φ u))) n =
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (pureState (φ u))) := by
      simp only [expectedSubsetEntropy_eq_avg, Nat.choose_self, Nat.cast_one, inv_one, one_mul]
      have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
        simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
      rw [hpow, Finset.sum_singleton]
      exact subsetMarginalPlain_univ_entropy (A := fun _ : Fin n => Fin q)
        (hρ_dens u).posSemidef.isHermitian
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨0, le_rfl, hlog_nonneg, ?_, ?_, ?_⟩
      · have hS0 (u : U) :
            Cslib.Quantum.vonNeumannEntropy
              (Cslib.Quantum.partialTraceLeft (pureState (φ u))) = 0 := by
          have := hn_ent u; rw [h0 u] at this; exact this.symm
        rw [hI1]
        simp only [Nat.sub_zero, CharP.cast_eq_zero, zero_mul] at hE_bar_le ⊢
        simp_rw [h0, hS0, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
        exact hE_bar_le
      · rw [hI2]
        simp only [Nat.sub_zero, CharP.cast_eq_zero, mul_zero, sub_zero]
        simp_rw [h0, mul_zero, Finset.sum_const_zero, sub_zero]
        exact le_rfl
      · rw [hI3]
        simp only [Nat.sub_zero, CharP.cast_eq_zero, zero_mul, sub_zero] at hE_bar_le ⊢
        simp_rw [h0, mul_zero, Finset.sum_const_zero, sub_zero]
        exact hE_bar_le
    · let t := (∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u)) / (n : ℝ)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have ht0 : 0 ≤ t := div_nonneg (Finset.sum_nonneg fun u _ =>
        mul_nonneg (hp0 u) (vonNeumannEntropy_nonneg (hρ_dens u))) hnR.le
      have ht_le : t ≤ Real.logb 2 q := by
        rw [div_le_iff₀ hnR]
        calc
          ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u)
              ≤ ∑ u : U, p u * ((n : ℝ) * Real.logb 2 q) := by
                refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hp0 u)
                have hub := vonNeumannEntropy_le_logb_card (hρ_dens u)
                rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
                  Real.logb_pow] at hub
                exact hub
          _ = Real.logb 2 q * n := by rw [← Finset.sum_mul, hp1, one_mul]; ring
      have hnt : (n : ℝ) * t = ∑ u : U, p u *
          Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (pureState (φ u))) :=
        mul_div_cancel₀ _ hnR.ne'
      refine ⟨t, ht0, ht_le, ?_, ?_, ?_⟩
      · simp only [Nat.sub_zero] at hE_bar_le hI1 ⊢
        simp_rw [h0, mul_zero, Finset.sum_const_zero, sub_zero] at hI1
        linarith
      · simp only [Nat.sub_zero, CharP.cast_eq_zero, mul_zero, sub_zero] at hI2 ⊢
        simp_rw [hn_ent, h0, mul_zero, Finset.sum_const_zero, sub_zero] at hI2
        linarith
      · simp only [Nat.sub_zero, CharP.cast_eq_zero, zero_mul, sub_zero] at hE_bar_le hI3 ⊢
        simp_rw [h0, mul_zero, Finset.sum_const_zero, sub_zero] at hI3
        linarith
  · rcases le_or_gt (2 * w) n with hsmall | hlarge
    · -- Case `1 ≤ w ≤ n / 2` (`main.tex:885-891`): choose `t = ∑ u, p u * s̄_w(ρ_u)`.
      let t := ∑ u : U, p u * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w
      have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw_pos
      have hnwR : (0 : ℝ) < ((n - w : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hbar_bounds (u : U) :
          0 ≤ avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ∧
          avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ≤ Real.logb 2 q ∧
          Cslib.Quantum.vonNeumannEntropy (ρ u) ≤
            (n : ℝ) * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ∧
          expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) ≤
            ((n - w : ℕ) : ℝ) * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
        have h0 : 0 ≤ avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
          rw [avgSubsetEntropy_eq_inv_mul, expectedSubsetEntropy_eq_avg]
          exact mul_nonneg (inv_nonneg.mpr hwR.le) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun I _ => vonNeumannEntropy_nonneg
              (isDensityMatrix_subsetMarginalPlain (A := fun _ : Fin n => Fin q) (hρ_dens u) I)))
        have hub : avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ≤ Real.logb 2 q := by
          rw [avgSubsetEntropy_eq_inv_mul, expectedSubsetEntropy_eq_avg]
          have hcw : (0 : ℝ) < Nat.choose n w := Nat.cast_pos.mpr (Nat.choose_pos hw)
          have hs : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
              Cslib.Quantum.vonNeumannEntropy
                (subsetMarginalPlain (A := fun _ : Fin n => Fin q) (ρ u) I) ≤
              (Nat.choose n w : ℝ) * ((w : ℝ) * Real.logb 2 q) := by
            calc
              _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
                    (w : ℝ) * Real.logb 2 q := by
                refine Finset.sum_le_sum fun I hI => ?_
                have hub1 := vonNeumannEntropy_le_logb_card
                  (isDensityMatrix_subsetMarginalPlain (A := fun _ : Fin n => Fin q) (hρ_dens u) I)
                have hc : Fintype.card ({i : Fin n // i ∈ I} → Fin q) = q ^ w := by
                  simp [(Finset.mem_powersetCard.mp hI).2]
                rw [hc, Nat.cast_pow, Real.logb_pow] at hub1
                exact hub1
              _ = (Nat.choose n w : ℝ) * ((w : ℝ) * Real.logb 2 q) := by
                simp [Finset.card_powersetCard, Fintype.card_fin]
          have h1 := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hcw.le)
          rw [inv_mul_cancel_left₀ hcw.ne'] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hwR.le)
          rwa [inv_mul_cancel_left₀ hwR.ne'] at h2
        have hhan_n := lemma_average_entropies_plain (A := fun _ : Fin n => Fin q)
          (hρ_dens u) hw_pos hw le_rfl
        have hn_ent : expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) n =
            Cslib.Quantum.vonNeumannEntropy (ρ u) := by
          simp only [expectedSubsetEntropy_eq_avg, Nat.choose_self, Nat.cast_one, inv_one, one_mul]
          have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
            simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
          rw [hpow, Finset.sum_singleton]
          exact subsetMarginalPlain_univ_entropy (A := fun _ : Fin n => Fin q)
            (hρ_dens u).posSemidef.isHermitian
        have h3 : Cslib.Quantum.vonNeumannEntropy (ρ u) ≤
            (n : ℝ) * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
          have hm := mul_le_mul_of_nonneg_left hhan_n hnR.le
          conv_lhs at hm => rw [avgSubsetEntropy_eq_inv_mul, hn_ent]
          rwa [mul_inv_cancel_left₀ hnR.ne'] at hm
        have hhan_nw := lemma_average_entropies_plain (A := fun _ : Fin n => Fin q) (hρ_dens u)
          hw_pos (by omega : w ≤ n - w) (Nat.sub_le n w)
        have h4 : expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) ≤
            ((n - w : ℕ) : ℝ) * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
          have hm := mul_le_mul_of_nonneg_left hhan_nw hnwR.le
          conv_lhs at hm => rw [avgSubsetEntropy_eq_inv_mul]
          rwa [mul_inv_cancel_left₀ hnwR.ne'] at hm
        exact ⟨h0, hub, h3, h4⟩
      have hEw_eq : ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w =
          (w : ℝ) * t := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [avgSubsetEntropy_eq_inv_mul]
        field_simp [hwR.ne']
      have ht0 : 0 ≤ t := Finset.sum_nonneg fun u _ => mul_nonneg (hp0 u) (hbar_bounds u).1
      have ht_le : t ≤ Real.logb 2 q := by
        calc
          t ≤ ∑ u : U, p u * Real.logb 2 q :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hbar_bounds u).2.1 (hp0 u)
          _ = Real.logb 2 q := by rw [← Finset.sum_mul, hp1, one_mul]
      have hSn_le : ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u) ≤ (n : ℝ) * t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have := mul_le_mul_of_nonneg_left (hbar_bounds u).2.2.1 (hp0 u)
        linarith
      have hEnw_le :
          ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) ≤
          ((n - w : ℕ) : ℝ) * t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have := mul_le_mul_of_nonneg_left (hbar_bounds u).2.2.2 (hp0 u)
        linarith
      have hcast_nw : ((n - w : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) := by
        rw [Nat.cast_sub hw]
      refine ⟨t, ht0, ht_le, ?_, ?_, ?_⟩
      · rw [hI1, hEw_eq]; rw [hcast_nw] at hE_bar_le ⊢; nlinarith
      · rw [hI2, hEw_eq]; rw [hcast_nw] at hEnw_le; linarith
      · rw [hI3, hEw_eq]; linarith
    · -- Case `n / 2 < w ≤ n` (`main.tex:893-909`): apply Lemma 4 with `d = w + 1` per `u`!
      have hd_gt : n + 2 < 2 * (w + 1) := by omega
      have hd_le : w + 1 ≤ n + 1 := by omega
      have hcard_q : ∀ _ : Fin n, Fintype.card (Fin q) = q := fun _ => Fintype.card_fin q
      have hcrazy (u : U) := lemma_crazy_inequality (A := fun _ : Fin n => Fin q) hcard_q
        (hρ_dens u) hd_gt hd_le
      let tu (u : U) : ℝ :=
        (expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) -
          expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w) / ((n : ℝ) - 2 * w)
      have hdenom_eq : (n : ℝ) - 2 * ((w + 1 : ℕ) : ℝ) + 2 = (n : ℝ) - 2 * w := by
        push_cast; ring
      have hdenom_ne : (n : ℝ) - 2 * w ≠ 0 := by
        have : (n : ℝ) < 2 * (w : ℝ) := by exact_mod_cast hlarge
        linarith
      have htu_props (u : U) :
          0 ≤ tu u ∧ tu u ≤ avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ∧
          avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ≤ Real.logb 2 q ∧
          Cslib.Quantum.vonNeumannEntropy (ρ u) ≤
            expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) + (w : ℝ) * tu u := by
        have hc := hcrazy u
        dsimp only at hc
        have hsub1 : n + 1 - (w + 1) = n - w := by omega
        have hsub2 : w + 1 - 1 = w := by omega
        rw [hsub1, hsub2, hdenom_eq] at hc
        exact hc
      let t := ∑ u : U, p u * tu u
      have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw_pos
      have ht0 : 0 ≤ t := Finset.sum_nonneg fun u _ => mul_nonneg (hp0 u) (htu_props u).1
      have ht_le_sbar : t ≤ ∑ u : U, p u * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (htu_props u).2.1 (hp0 u)
      have hsbar_le_log :
          ∑ u : U, p u * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w ≤
            Real.logb 2 q := by
        calc
          _ ≤ ∑ u : U, p u * Real.logb 2 q :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (htu_props u).2.2.1 (hp0 u)
          _ = Real.logb 2 q := by rw [← Finset.sum_mul, hp1, one_mul]
      have ht_le : t ≤ Real.logb 2 q := ht_le_sbar.trans hsbar_le_log
      have hdiff_eq :
          (∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w)) -
            (∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w) =
          ((n : ℝ) - 2 * w) * t := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine sum_congr rfl fun u _ => ?_
        have h1 : ((n : ℝ) - 2 * w) * tu u =
            expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) -
              expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w :=
          mul_div_cancel₀ _ hdenom_ne
        calc
          p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) -
              p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w
              = p u * (expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) -
                  expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w) := by ring
          _ = p u * (((n : ℝ) - 2 * w) * tu u) := by rw [h1]
          _ = ((n : ℝ) - 2 * w) * (p u * tu u) := by ring
      have hSn_le : ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u) ≤
          (∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w)) +
            (w : ℝ) * t := by
        calc
          ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u)
              ≤ ∑ u : U, p u *
                  (expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w) +
                    (w : ℝ) * tu u) :=
                Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (htu_props u).2.2.2 (hp0 u)
          _ = (∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) (n - w)) +
                (w : ℝ) * t := by
                simp_rw [mul_add, Finset.sum_add_distrib]
                congr 1
                rw [Finset.mul_sum]
                exact sum_congr rfl fun u _ => by ring
      have hEw_ge : (w : ℝ) * t ≤
          ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
        have hEw_eq : ∑ u : U, p u * expectedSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w =
            (w : ℝ) * ∑ u : U, p u * avgSubsetEntropy (A := fun _ : Fin n => Fin q) (ρ u) w := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [avgSubsetEntropy_eq_inv_mul]; field_simp [hwR.ne']
        rw [hEw_eq]
        exact mul_le_mul_of_nonneg_left ht_le_sbar hwR.le
      have hcast_nw : ((n - w : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) := by rw [Nat.cast_sub hw]
      refine ⟨t, ht0, ht_le, ?_, ?_, ?_⟩
      · rw [hI1, hcast_nw]
        rw [hcast_nw] at hE_bar_le
        nlinarith
      · rw [hI2, hdiff_eq]
      · rw [hI3]
        linarith

theorem oneShotRateRegion_blockErasure_subset (q w n : ℕ) (hq : 1 ≤ q) (hw : w ≤ n) :
    oneShotRateRegion (blockErasureChannel q w n hw) ⊆ blockErasureRegion q w n := by
  rintro ⟨C, Q, E⟩ ⟨k, p, φ, hp0, hp1, hφ, h1, h2, h3⟩
  obtain ⟨t, ht0, ht_le, hb1, hb2, hb3⟩ := blockErasure_info_bound q w n hq hw hp0 hp1 hφ
  exact ⟨t, ht0, ht_le, h1.trans hb1, h2.trans hb2, h3.trans hb3⟩

/-- Membership form of **Theorem 8** (`thm:block-erasure`, `main.tex:804-910`):
every zero-error EACQ code over `𝓔_{q, d - 1, n}` satisfies
`(C, Q, E) ∈ blockErasureRegion q (d - 1) n`. -/
theorem thm_block_erasure_mem
    {M X TA TB TA' TB' V W : Type*}
    [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype TA] [DecidableEq TA] [Nonempty TA]
    [Fintype TB] [DecidableEq TB] [Nonempty TB]
    [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
    [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    {q d n : ℕ} (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) (blockErasureChannel q (d - 1) n (by omega)))
    (h0 : code.HasError 0) :
    (code.netC, code.netQ, code.netE) ∈ blockErasureRegion q (d - 1) n :=
  oneShotRateRegion_blockErasure_subset q (d - 1) n hq (by omega)
    (thm_converse_zero_error code h0)

/-- **Theorem 8** (`thm:block-erasure`, `main.tex:804-910`):
**Capacity region bound for block erasure channel**.
For a zero-error EACQ code (`ε = 0`) over `𝓔_{q, d - 1, n}` (`1 ≤ q`, `1 ≤ d ≤ n + 1`),
there exists `t ∈ [0, log₂ q]` such that
- `C + 2 Q ≤ (n - d + 1) (log₂ q + t)`,
- `Q - E ≤ (n - 2 d + 2) t`,
- `C + Q - E ≤ (n - d + 1) log₂ q - (d - 1) t`. -/
theorem thm_block_erasure
    {M X TA TB TA' TB' V W : Type*}
    [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype TA] [DecidableEq TA] [Nonempty TA]
    [Fintype TB] [DecidableEq TB] [Nonempty TB]
    [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
    [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    {q d n : ℕ} (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) (blockErasureChannel q (d - 1) n (by omega)))
    (h0 : code.HasError 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.logb 2 q ∧
      code.netC + 2 * code.netQ ≤ ((n : ℝ) - d + 1) * (Real.logb 2 q + t) ∧
      code.netQ - code.netE ≤ ((n : ℝ) - 2 * d + 2) * t ∧
      code.netC + code.netQ - code.netE ≤
        ((n : ℝ) - d + 1) * Real.logb 2 q - ((d : ℝ) - 1) * t := by
  obtain ⟨t, ht0, ht_le, h1, h2, h3⟩ := thm_block_erasure_mem hq hd1 hdn code h0
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1]; norm_num
  have hnw_cast : ((n - (d - 1) : ℕ) : ℝ) = (n : ℝ) - d + 1 := by
    rw [Nat.cast_sub (by omega : d - 1 ≤ n), hd_cast]; ring
  refine ⟨t, ht0, ht_le, ?_, ?_, ?_⟩
  · rw [hnw_cast] at h1; exact h1
  · rw [hd_cast] at h2; linarith
  · rw [hnw_cast, hd_cast] at h3; exact h3

end BlockErasureEvaluation

/-! ### Section 8 specializations: EAQECC, QECC quantum Singleton, and classical Singleton -/

section SingletonSpecializations

/-- Specialization to `C = 0` (EAQECC Singleton region, `main.tex:933`):
for `(0, Q, E) ∈ blockErasureRegion q (d - 1) n`, we have `Q ≤ (n - d + 1) log₂ q`,
`Q - E ≤ max 0 (n - 2 d + 2) log₂ q`, `Q - E ≤ (n - d + 1) log₂ q`, and the Grassl–Huber–Winter
tradeoff `((n : ℝ) + d - 1) * Q - ((n : ℝ) - d + 1) * E ≤ ((n : ℝ) - d + 1) * n * log₂ q`. -/
theorem singleton_eaqecc_bounds {q d n : ℕ} {Q E : ℝ}
    (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (hmem : (0, Q, E) ∈ blockErasureRegion q (d - 1) n) :
    Q ≤ ((n : ℝ) - d + 1) * Real.logb 2 q ∧
      Q - E ≤ max 0 ((n : ℝ) - 2 * d + 2) * Real.logb 2 q ∧
      Q - E ≤ ((n : ℝ) - d + 1) * Real.logb 2 q ∧
      ((n : ℝ) + d - 1) * Q - ((n : ℝ) - d + 1) * E ≤
        ((n : ℝ) - d + 1) * (n : ℝ) * Real.logb 2 q := by
  obtain ⟨t, ht0, ht_le, h1, h2, h3⟩ := hmem
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1]; norm_num
  have hnw_cast : ((n - (d - 1) : ℕ) : ℝ) = (n : ℝ) - d + 1 := by
    rw [Nat.cast_sub (by omega : d - 1 ≤ n), hd_cast]; ring
  rw [hnw_cast] at h1 h3
  rw [hd_cast] at h2 h3
  have hlog0 : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  have hnw0 : (0 : ℝ) ≤ (n : ℝ) - d + 1 := by
    rw [← hnw_cast]; exact Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    rw [← hd_cast]; exact Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · rcases le_total 0 ((n : ℝ) - 2 * d + 2) with hpos | hneg
    · rw [max_eq_right hpos]; nlinarith
    · rw [max_eq_left hneg, zero_mul]; nlinarith
  · nlinarith
  · have hm1 := mul_le_mul_of_nonneg_left h1 hd0
    have hm3 := mul_le_mul_of_nonneg_left h3 hnw0
    nlinarith

/-- **Quantum Singleton bound for QECC** (`main.tex:933`):
setting `C = E = 0` in Theorem 8 yields `Q ≤ max 0 (n - 2 d + 2) * log₂ q`. -/
theorem singleton_qecc_of_region {q d n : ℕ} {Q : ℝ}
    (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (hmem : (0, Q, 0) ∈ blockErasureRegion q (d - 1) n) :
    Q ≤ max 0 ((n : ℝ) - 2 * d + 2) * Real.logb 2 q := by
  have h := (singleton_eaqecc_bounds hq hd1 hdn hmem).2.1
  linarith

/-- **Classical Singleton bound** (`main.tex:920`):
setting `Q = E = 0` in Theorem 8 yields `C ≤ (n - d + 1) * log₂ q`. -/
theorem singleton_classical_of_region {q d n : ℕ} {C : ℝ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (hmem : (C, 0, 0) ∈ blockErasureRegion q (d - 1) n) :
    C ≤ ((n : ℝ) - d + 1) * Real.logb 2 q := by
  obtain ⟨t, ht0, _, _, _, h3⟩ := hmem
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1]; norm_num
  have hnw_cast : ((n - (d - 1) : ℕ) : ℝ) = (n : ℝ) - d + 1 := by
    rw [Nat.cast_sub (by omega : d - 1 ≤ n), hd_cast]; ring
  rw [hnw_cast, hd_cast] at h3
  have hd0 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    rw [← hd_cast]; exact Nat.cast_nonneg _
  nlinarith

/-- Direct EAQECC Singleton bound on any zero-error EACQ code with `C = 0` (`main.tex:933`). -/
theorem singleton_eaqecc
    {M X TA TB TA' TB' V W : Type*}
    [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype TA] [DecidableEq TA] [Nonempty TA]
    [Fintype TB] [DecidableEq TB] [Nonempty TB]
    [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
    [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    {q d n : ℕ} (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) (blockErasureChannel q (d - 1) n (by omega)))
    (h0 : code.HasError 0) (hC : code.netC = 0) :
    code.netQ ≤ ((n : ℝ) - d + 1) * Real.logb 2 q ∧
      code.netQ - code.netE ≤ max 0 ((n : ℝ) - 2 * d + 2) * Real.logb 2 q ∧
      code.netQ - code.netE ≤ ((n : ℝ) - d + 1) * Real.logb 2 q ∧
      ((n : ℝ) + d - 1) * code.netQ - ((n : ℝ) - d + 1) * code.netE ≤
        ((n : ℝ) - d + 1) * (n : ℝ) * Real.logb 2 q := by
  have hmem := thm_block_erasure_mem hq hd1 hdn code h0
  rw [hC] at hmem
  exact singleton_eaqecc_bounds hq hd1 hdn hmem

/-- Direct quantum Singleton bound on any zero-error EACQ code with `C = E = 0` (`main.tex:933`). -/
theorem singleton_qecc
    {M X TA TB TA' TB' V W : Type*}
    [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype TA] [DecidableEq TA] [Nonempty TA]
    [Fintype TB] [DecidableEq TB] [Nonempty TB]
    [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
    [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    {q d n : ℕ} (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) (blockErasureChannel q (d - 1) n (by omega)))
    (h0 : code.HasError 0) (hC : code.netC = 0) (hE : code.netE = 0) :
    code.netQ ≤ max 0 ((n : ℝ) - 2 * d + 2) * Real.logb 2 q := by
  have hmem := thm_block_erasure_mem hq hd1 hdn code h0
  rw [hC, hE] at hmem
  exact singleton_qecc_of_region hq hd1 hdn hmem

/-- Direct classical Singleton bound on any zero-error EACQ code (`Q = E = 0`, `main.tex:920`). -/
theorem singleton_classical
    {M X TA TB TA' TB' V W : Type*}
    [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype TA] [DecidableEq TA] [Nonempty TA]
    [Fintype TB] [DecidableEq TB] [Nonempty TB]
    [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
    [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    {q d n : ℕ} (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1)
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) (blockErasureChannel q (d - 1) n (by omega)))
    (h0 : code.HasError 0) (hQ : code.netQ = 0) (hE : code.netE = 0) :
    code.netC ≤ ((n : ℝ) - d + 1) * Real.logb 2 q := by
  have hmem := thm_block_erasure_mem hq hd1 hdn code h0
  rw [hQ, hE] at hmem
  exact singleton_classical_of_region hd1 hdn hmem

end SingletonSpecializations

end Papers.arxiv_2202_02184
