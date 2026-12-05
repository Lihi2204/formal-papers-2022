module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doruk Aksoy, David J. Gorsich, Shravan
   Veerapaneni, Alex A. Gorodetsky, "An Incremental Tensor Train Decomposition Algorithm",
   arXiv:2211.12487, https://arxiv.org/abs/2211.12487, DOI: https://doi.org/10.1137/22m1537734.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12487.Heuristics

/-!
# Heuristic-Accelerated Incremental Update (`TT-ICE*`)

Full arbitrary-dimension formalization of Algorithm 2 (`TT-ICE*`, `ttIceStarUpdate`), its
structural invariants and Section 5 prior-observation error-preservation guarantees, and an
intended-domain `2 × 2 × 2` non-vacuity witness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12487.TtIceStarSweep`,
  `Papers.arxiv_2211_12487.ttIceStarPassBase`,
  `Papers.arxiv_2211_12487.ttIceStarPassStep`,
  `Papers.arxiv_2211_12487.ttIceStarPass`: left-to-right heuristic core-expansion sweep on a
  subselected batch `D` with occupancy gating at threshold `tau`.
* `Papers.arxiv_2211_12487.ttIceStarCores`,
  `ttIceStarUpdate`: **Algorithm 2 (`TT-ICE*`)** combining mean-error skip-update, observation
  subselection
  with `relaxedTol`, core-occupancy gating, and final sequential projection onto the updated
  spatial cores (using the zero-padded prior final core `U_{d+1}^{k,pad}` from Line 18 /
  `\eqref{eq:lastcore}`).
* `Papers.arxiv_2211_12487.ttIceStarUpdate_numObs`,
  `Papers.arxiv_2211_12487.ttIceStarUpdate_rank_ge`,
  `Papers.arxiv_2211_12487.ttIceStarUpdate_coreU_orth`,
  `Papers.arxiv_2211_12487.ttIceStarUpdate_of_meanObsRelError_le`,
  `Papers.arxiv_2211_12487.ttIceStarUpdate_extractOld`,
  `Papers.arxiv_2211_12487.ttIceStarUpdate_extractNew`,
  `Papers.arxiv_2211_12487.ttIceStarUpdate_maintain_error_bound`,
  `Papers.arxiv_2211_12487.ttIceStarUpdate_maintain_obs_error_bound`: invariants and Section 5
  theorems showing that `TT-ICE*` preserves left-orthogonality and maintains exact reconstructions
  and relative error bounds on all previously compressed increments and observations.
* `Papers.arxiv_2211_12487.exists_nondegenerate_ttIceStarUpdate`: non-vacuity check on a concrete
  non-degenerate `2 × 2 × 2` batch exercising the active subselection/expansion branch of
  `ttIceStarUpdate`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 3.3 (Algorithm 2 `\label{alg:coreupdateheuristic}`)
* Section 5 (`\label{sec:conclusion}`: preservation of already-compressed stream accuracy under
  `TT-ICE*`)
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius
open Matrix TensorTrain

/-! ### 1. Heuristic core-expansion sweep (`TT-ICE*`) -/

section TtIceStarAlgorithm

variable {d : ℕ} {n : Fin d → ℕ}

/-- Intermediate configuration after `k ≤ d` spatial modes of the occupancy-gated core-expansion
sweep on a subselected batch `D : BatchTensor n m`. -/
structure TtIceStarSweep (A : AccumTT d n) {m : ℕ}
    (D : BatchTensor n m) (k : ℕ) (hk : k ≤ d) where
  /-- Rank increment added at bond `j` (`0 ≤ j ≤ k`), with `addRank 0 = 0`. -/
  addRank : Fin (k + 1) → ℕ
  /-- Zero added rank at the left boundary (`r_0^{k+1} = r_0^k = 1`). -/
  addRank_zero : addRank 0 = 0
  /-- Updated left-unfolded orthonormal spatial cores for modes `p < k`. -/
  coreU : (p : Fin k) →
    Matrix
      (Fin (A.rank ⟨p.1, by omega⟩ + addRank p.castSucc) × Fin (n ⟨p.1, by omega⟩))
      (Fin (A.rank ⟨p.1 + 1, by omega⟩ + addRank p.succ)) ℝ
  /-- Left-orthogonality of each updated core `coreU p`. -/
  coreU_orth : ∀ p : Fin k, (coreU p).IsOrthonormalCols
  /-- Upper-block-triangular core-extension invariant: leading columns equal zero-padded prior
  cores. -/
  coreU_castAdd : ∀ (p : Fin k) (α : Fin (A.rank ⟨p.1, by omega⟩ + addRank p.castSucc))
      (x : Fin (n ⟨p.1, by omega⟩)) (β : Fin (A.rank ⟨p.1 + 1, by omega⟩)),
      coreU p (α, x) (Fin.castAdd (addRank p.succ) β) =
        padCoreRows (rAdd := addRank p.castSucc) (A.coreU ⟨p.1, by omega⟩) (α, x) β
  /-- Projected sub-batch matrix `D_k` carried into mode `k`. -/
  projMat : Matrix (Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩ + addRank (Fin.last k)))
    (BatchSuffixIdx n m k) ℝ

/-- Initial (`k = 0`) configuration of the occupancy-gated core-expansion sweep on `D`. -/
def ttIceStarPassBase (A : AccumTT d n) {m : ℕ} (D : BatchTensor n m) :
    TtIceStarSweep A D 0 (Nat.zero_le d) where
  addRank := fun _ ↦ 0
  addRank_zero := rfl
  coreU := fun p ↦ Fin.elim0 p
  coreU_orth := fun p ↦ Fin.elim0 p
  coreU_castAdd := fun p ↦ Fin.elim0 p
  projMat := (initBatchMat D).submatrix
    (finCongr (by have h0 : A.rank ⟨0, Nat.zero_lt_succ d⟩ = 1 := A.rank_zero; omega)) id

private noncomputable def ttIceStarExtend (A : AccumTT d n) {m : ℕ} (D : BatchTensor n m)
    (k : ℕ) (hk : k < d) (st : TtIceStarSweep A D k (Nat.le_of_lt hk))
    (rAdd : ℕ)
    (Unew : Matrix
      (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) ×
        Fin (n ⟨k, hk⟩))
      (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + rAdd)) ℝ)
    (hUnew_orth : Unew.IsOrthonormalCols)
    (hUnew_castAdd : ∀ α x β,
      Unew (α, x) (Fin.castAdd rAdd β) =
        padCoreRows (rAdd := st.addRank (Fin.last k)) (A.coreU ⟨k, hk⟩) (α, x) β)
    (Bnew : Matrix (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + rAdd))
      (BatchSuffixIdx n m (k + 1)) ℝ) :
    TtIceStarSweep A D (k + 1) hk := by
  let addRank' : Fin (k + 2) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) st.addRank rAdd
  have haddRank'_castSucc (j : Fin (k + 1)) : addRank' j.castSucc = st.addRank j :=
    Fin.snoc_castSucc (α := fun _ ↦ ℕ) rAdd st.addRank j
  have haddRank'_last : addRank' (Fin.last (k + 1)) = rAdd :=
    Fin.snoc_last (α := fun _ ↦ ℕ) rAdd st.addRank
  have haddRank'_zero : addRank' 0 = 0 := by
    change addRank' (0 : Fin (k + 1)).castSucc = 0
    rw [haddRank'_castSucc, st.addRank_zero]
  let coreU' : (p : Fin (k + 1)) →
      Matrix
        (Fin (A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc) × Fin (n ⟨p.1, by omega⟩))
        (Fin (A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ)) ℝ :=
    fun p ↦
      if hp : p.1 < k then
        let q : Fin k := ⟨p.1, hp⟩
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨q.1, by omega⟩ + st.addRank q.castSucc := by
          congr 1; exact haddRank'_castSucc q.castSucc
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨q.1 + 1, by omega⟩ + st.addRank q.succ := by
          congr 1; exact haddRank'_castSucc q.succ
        (st.coreU q).submatrix (Equiv.prodCongr (finCongr h1) (Equiv.refl _)) (finCongr h2)
      else
        have hpk : p.1 = k := by omega
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k) := by
          have hpc : p.castSucc = (Fin.last k).castSucc := Fin.ext (by simp [hpk])
          rw [hpc, haddRank'_castSucc]; congr 2; exact Fin.ext hpk
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + rAdd := by
          have hps : p.succ = Fin.last (k + 1) := Fin.ext (by simp [hpk])
          rw [hps, haddRank'_last]; congr 2; exact Fin.ext (by simp [hpk])
        have hn : n ⟨p.1, by omega⟩ = n ⟨k, hk⟩ := congrArg n (Fin.ext hpk)
        Unew.submatrix (Equiv.prodCongr (finCongr h1) (finCongr hn)) (finCongr h2)
  have hcoreU'_orth : ∀ p : Fin (k + 1), (coreU' p).IsOrthonormalCols := by
    intro p
    dsimp [coreU']
    split_ifs with hp
    · let q : Fin k := ⟨p.1, hp⟩
      have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
          A.rank ⟨q.1, by omega⟩ + st.addRank q.castSucc := by
        congr 1; exact haddRank'_castSucc q.castSucc
      have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
          A.rank ⟨q.1 + 1, by omega⟩ + st.addRank q.succ := by
        congr 1; exact haddRank'_castSucc q.succ
      have hbase := st.coreU_orth q
      rw [Matrix.isOrthonormalCols_iff] at hbase ⊢
      ext a b
      have h := congrFun (congrFun hbase (finCongr h2 a)) (finCongr h2 b)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.one_apply, Equiv.apply_eq_iff_eq] at h ⊢
      rw [← h]
      exact (Equiv.prodCongr (finCongr h1) (Equiv.refl (Fin (n ⟨p.1, by omega⟩)))).sum_comp
        (fun x ↦ st.coreU q x (finCongr h2 a) * st.coreU q x (finCongr h2 b))
    · have hpk : p.1 = k := by omega
      have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
          A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k) := by
        have hpc : p.castSucc = (Fin.last k).castSucc := Fin.ext (by simp [hpk])
        rw [hpc, haddRank'_castSucc]; congr 2; exact Fin.ext hpk
      have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
          A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + rAdd := by
        have hps : p.succ = Fin.last (k + 1) := Fin.ext (by simp [hpk])
        rw [hps, haddRank'_last]; congr 2; exact Fin.ext (by simp [hpk])
      have hn : n ⟨p.1, by omega⟩ = n ⟨k, hk⟩ := congrArg n (Fin.ext hpk)
      rw [Matrix.isOrthonormalCols_iff] at hUnew_orth ⊢
      ext a b
      have h := congrFun (congrFun hUnew_orth (finCongr h2 a)) (finCongr h2 b)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.one_apply, Equiv.apply_eq_iff_eq] at h ⊢
      rw [← h]
      exact (Equiv.prodCongr (finCongr h1) (finCongr hn)).sum_comp
        (fun x ↦ Unew x (finCongr h2 a) * Unew x (finCongr h2 b))
  have hcoreU'_castAdd : ∀ (p : Fin (k + 1))
      (α : Fin (A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc))
      (x : Fin (n ⟨p.1, by omega⟩)) (β : Fin (A.rank ⟨p.1 + 1, by omega⟩)),
      coreU' p (α, x) (Fin.castAdd (addRank' p.succ) β) =
        padCoreRows (rAdd := addRank' p.castSucc) (A.coreU ⟨p.1, by omega⟩) (α, x) β := by
    intro p α x β
    dsimp [coreU']
    split_ifs with hp
    · let q : Fin k := ⟨p.1, hp⟩
      have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
          A.rank ⟨q.1, by omega⟩ + st.addRank q.castSucc := by
        congr 1; exact haddRank'_castSucc q.castSucc
      have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
          A.rank ⟨q.1 + 1, by omega⟩ + st.addRank q.succ := by
        congr 1; exact haddRank'_castSucc q.succ
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
      have hβ : finCongr h2 (Fin.castAdd (addRank' p.succ) β) =
          Fin.castAdd (st.addRank q.succ) β := Fin.ext (by simp)
      rw [hβ, st.coreU_castAdd q]
      by_cases hα : α.1 < A.rank ⟨p.1, by omega⟩
      · have hα' : (finCongr h1 α).1 < A.rank ⟨q.1, by omega⟩ := by simpa using hα
        rw [padCoreRows_apply_lt (hα := hα'), padCoreRows_apply_lt (hα := hα)]; rfl
      · have hαge : A.rank ⟨p.1, by omega⟩ ≤ α.1 := Nat.le_of_not_lt hα
        have hαge' : A.rank ⟨q.1, by omega⟩ ≤ (finCongr h1 α).1 := by simpa using hαge
        rw [padCoreRows_apply_ge (hα := hαge'), padCoreRows_apply_ge (hα := hαge)]
    · have hpk : p.1 = k := by omega
      have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
          A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k) := by
        have hpc : p.castSucc = (Fin.last k).castSucc := Fin.ext (by simp [hpk])
        rw [hpc, haddRank'_castSucc]; congr 2; exact Fin.ext hpk
      have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
          A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + rAdd := by
        have hps : p.succ = Fin.last (k + 1) := Fin.ext (by simp [hpk])
        rw [hps, haddRank'_last]; congr 2; exact Fin.ext (by simp [hpk])
      have hn : n ⟨p.1, by omega⟩ = n ⟨k, hk⟩ := congrArg n (Fin.ext hpk)
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply]
      have hrsucc : A.rank ⟨p.1 + 1, by omega⟩ = A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ :=
        congrArg A.rank (Fin.ext (by dsimp; omega))
      have hβ : finCongr h2 (Fin.castAdd (addRank' p.succ) β) =
          Fin.castAdd rAdd (Fin.cast hrsucc β) := Fin.ext (by simp)
      rw [hβ, hUnew_castAdd]
      by_cases hα : α.1 < A.rank ⟨p.1, by omega⟩
      · have hr : A.rank ⟨p.1, by omega⟩ = A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ :=
          congrArg A.rank (Fin.ext hpk)
        have hα' : (finCongr h1 α).1 < A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ := by
          simpa [← hr] using hα
        rw [padCoreRows_apply_lt (hα := hα'), padCoreRows_apply_lt (hα := hα)]
        have hcore_eq : ∀ (q₁ q₂ : Fin d) (_ : q₁ = q₂)
            (a₁ : Fin (A.rank q₁.castSucc)) (a₂ : Fin (A.rank q₂.castSucc)) (_ : a₁.1 = a₂.1)
            (s₁ : Fin (n q₁)) (s₂ : Fin (n q₂)) (_ : s₁.1 = s₂.1)
            (b₁ : Fin (A.rank q₁.succ)) (b₂ : Fin (A.rank q₂.succ)) (_ : b₁.1 = b₂.1),
            A.coreU q₁ (a₁, s₁) b₁ = A.coreU q₂ (a₂, s₂) b₂ := by
          rintro q₁ _ rfl a₁ a₂ ha s₁ s₂ hs b₁ b₂ hb
          rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]
        exact hcore_eq ⟨k, hk⟩ ⟨p.1, by omega⟩ (Fin.ext hpk.symm) _ _ rfl _ _ rfl _ _ rfl
      · have hr : A.rank ⟨p.1, by omega⟩ = A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ :=
          congrArg A.rank (Fin.ext hpk)
        have hαge : A.rank ⟨p.1, by omega⟩ ≤ α.1 := Nat.le_of_not_lt hα
        have hαge' : A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ≤ (finCongr h1 α).1 := by
          simpa [← hr] using hαge
        rw [padCoreRows_apply_ge (hα := hαge'), padCoreRows_apply_ge (hα := hαge)]
  exact ⟨addRank', haddRank'_zero, coreU', hcoreU'_orth, hcoreU'_castAdd,
    Bnew.submatrix (finCongr (by rw [haddRank'_last])) id⟩

/-- Single-mode step of the occupancy-gated core-expansion sweep: if the padded core occupancy
`r_{k+1}^k / (r_k^{k+1} * n_k)` is at least `tau`, keeps the padded core (`rAdd = 0`); otherwise
expands via `residualSVD` at tolerance `eps`. -/
noncomputable def ttIceStarPassStep (A : AccumTT d n) {m : ℕ}
    (D : BatchTensor n m) (tau eps : ℝ) (heps : 0 ≤ eps)
    (k : ℕ) (hk : k < d) (st : TtIceStarSweep A D k (Nat.le_of_lt hk)) :
    TtIceStarSweep A D (k + 1) hk := by
  classical
  let Yk := reshapeStep k hk st.projMat
  let Upad : Matrix
      (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) ×
        Fin (n ⟨k, hk⟩))
      (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩)) ℝ :=
    padCoreRows (rAdd := st.addRank (Fin.last k)) (A.coreU ⟨k, hk⟩)
  have hUpad_orth : Upad.IsOrthonormalCols :=
    isOrthonormalCols_padCoreRows (A.coreU_orth ⟨k, hk⟩)
  let occ : ℝ :=
    (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ : ℝ) /
      (((A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) *
        n ⟨k, hk⟩ : ℕ) : ℝ)
  exact if tau ≤ occ then
    let Unew := appendCols Upad (0 : Matrix _ (Fin 0) ℝ)
    have hUnew_orth : Unew.IsOrthonormalCols := by
      refine isOrthonormalCols_appendCols hUpad_orth ?_ ?_
      · rw [Matrix.isOrthonormalCols_iff]; ext a; exact Fin.elim0 a
      · ext _ b; exact Fin.elim0 b
    have hUnew_cast : ∀ α x β,
        Unew (α, x) (Fin.castAdd 0 β) = Upad (α, x) β := fun α x β ↦
      appendCols_apply_castAdd Upad (0 : Matrix _ (Fin 0) ℝ) (α, x) β
    ttIceStarExtend A D k hk st 0 Unew hUnew_orth hUnew_cast (Unewᵀ * Yk)
  else
    let Rk := orthResidual Upad Yk
    have hRk_orth : Upadᵀ * Rk = 0 := transpose_mul_orthResidual hUpad_orth Yk
    let svd := residualSVD Rk heps
    let Unew := appendCols Upad svd.matU
    have hUnew_orth : Unew.IsOrthonormalCols := (svd.appendCols_orth hUpad_orth hRk_orth).1
    have hUnew_cast : ∀ α x β,
        Unew (α, x) (Fin.castAdd svd.rank β) = Upad (α, x) β := fun α x β ↦
      appendCols_apply_castAdd Upad svd.matU (α, x) β
    ttIceStarExtend A D k hk st svd.rank Unew hUnew_orth hUnew_cast (Unewᵀ * Yk)

/-- Runs the occupancy-gated core-expansion sweep through the first `k` spatial modes (`k ≤ d`). -/
noncomputable def ttIceStarPass (A : AccumTT d n) {m : ℕ}
    (D : BatchTensor n m) (tau eps : ℝ) (heps : 0 ≤ eps) :
    (k : ℕ) → (hk : k ≤ d) → TtIceStarSweep A D k hk
  | 0, _ => ttIceStarPassBase A D
  | k + 1, hk =>
      ttIceStarPassStep A D tau eps heps k hk
        (ttIceStarPass A D tau eps heps k (Nat.le_of_succ_le hk))

/-! ### 2. Full `TT-ICE*` update and Section 5 preservation guarantees -/

/-- Unnormalized spatial-core update of `TT-ICE*` returning `A` when `meanObsRelError A Y ≤ epsDes`
and the occupancy-gated subselected pass otherwise. -/
noncomputable def ttIceStarRawCores (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) : AccumTT d n := by
  classical
  exact if meanObsRelError A Y ≤ epsDes then
    A
  else
    let D := subselectBatch Y (selectedSet A Y epsDes)
    let epsUpd := relaxedTol A Y epsDes
    let eps : ℝ := epsUpd * batchFrobNorm D / Real.sqrt (d : ℝ)
    have heps : 0 ≤ eps :=
      div_nonneg (mul_nonneg (relaxedTol_nonneg A Y epsDes) (batchFrobNorm_nonneg D))
        (Real.sqrt_nonneg _)
    let st := ttIceStarPass A D tau eps heps d le_rfl
    { numObs := A.numObs
      rank := fun j ↦ A.rank j + st.addRank j
      rank_zero := by rw [A.rank_zero, st.addRank_zero]
      coreU := st.coreU
      coreU_orth := st.coreU_orth
      lastCore := padMatrixRows (rAdd := st.addRank (Fin.last d)) A.lastCore }

/-- `ttIceStarRawCores` preserves the prior observation count `A.numObs`. -/
theorem ttIceStarRawCores_numObs (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) :
    (ttIceStarRawCores A Y tau epsDes).numObs = A.numObs := by
  classical
  dsimp [ttIceStarRawCores]
  split_ifs <;> rfl

/-- Rebinds the `numObs` field of an `AccumTT d n` along `h : obs = B.numObs` so the resulting
`AccumTT` has observation count definitionally equal to `obs`. -/
@[expose] def rebindNumObs (B : AccumTT d n) (obs : ℕ) (h : obs = B.numObs) : AccumTT d n where
  numObs := obs
  rank := B.rank
  rank_zero := B.rank_zero
  coreU := B.coreU
  coreU_orth := B.coreU_orth
  lastCore := B.lastCore.submatrix id (finCongr h)

private lemma rebindNumObs_eq_of_eq (B A : AccumTT d n) (hB : B = A) (h : A.numObs = B.numObs) :
    rebindNumObs B A.numObs h = A := by
  subst hB
  cases B
  simp only [rebindNumObs, AccumTT.mk.injEq, heq_eq_eq, true_and]
  ext α j
  rfl

private lemma rebindNumObs_evalBatch (B : AccumTT d n) (obs : ℕ) (h : obs = B.numObs)
    (i : SpatialIdx n) (j : Fin obs) :
    (rebindNumObs B obs h).evalBatch i j = B.evalBatch i (finCongr h j) := by
  subst h
  have hself : rebindNumObs B B.numObs rfl = B := rebindNumObs_eq_of_eq B B rfl rfl
  have hcongr : ∀ (C : AccumTT d n), C = B → ∀ (c : Fin C.numObs) (b : Fin B.numObs),
      c.1 = b.1 → C.evalBatch i c = B.evalBatch i b := by
    rintro _ rfl c b hcb
    rw [Fin.ext hcb]
  exact hcongr (rebindNumObs B B.numObs rfl) hself j (finCongr rfl j) rfl

/-- Updated spatial-core accumulation computed by `TT-ICE*` prior to appending the projected latent
columns of `Y` (with `numObs` definitionally equal to `A.numObs`). -/
@[expose] noncomputable def ttIceStarCores (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) : AccumTT d n :=
  rebindNumObs (ttIceStarRawCores A Y tau epsDes) A.numObs
    (ttIceStarRawCores_numObs A Y tau epsDes).symm

/-- Heuristic-accelerated incremental TT update (`TT-ICE*`) combining skip-update
(`meanObsRelError A Y ≤ epsDes`), observation subselection (`selectedSet` with `relaxedTol`), and
core-occupancy gating (`tau`), followed by sequential projection of `Y` onto the updated spatial
cores. -/
@[expose] noncomputable def ttIceStarUpdate (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) : AccumTT d n :=
  (ttIceStarCores A Y tau epsDes).appendProjected Y

/-- The accumulated observation count increases by `m` under `ttIceStarUpdate`. -/
@[simp, grind =]
theorem ttIceStarUpdate_numObs (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) :
    (ttIceStarUpdate A Y tau epsDes).numObs = A.numObs + m := rfl

/-- TT-ranks are monotonically non-decreasing under `ttIceStarUpdate`. -/
theorem ttIceStarUpdate_rank_ge (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) (j : Fin (d + 1)) :
    A.rank j ≤ (ttIceStarUpdate A Y tau epsDes).rank j := by
  classical
  change A.rank j ≤ (ttIceStarRawCores A Y tau epsDes).rank j
  dsimp [ttIceStarRawCores]
  split_ifs
  · exact le_rfl
  · exact Nat.le_add_right _ _

/-- Every spatial core produced by `ttIceStarUpdate` has orthonormal columns. -/
theorem ttIceStarUpdate_coreU_orth (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) (p : Fin d) :
    ((ttIceStarUpdate A Y tau epsDes).coreU p).IsOrthonormalCols :=
  (ttIceStarUpdate A Y tau epsDes).coreU_orth p

/-- Whenever `meanObsRelError A Y ≤ epsDes`, `ttIceStarUpdate` takes the skip-update branch and
coincides with `A.appendProjected Y`. -/
theorem ttIceStarUpdate_of_meanObsRelError_le (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) (hskip : meanObsRelError A Y ≤ epsDes) :
    ttIceStarUpdate A Y tau epsDes = A.appendProjected Y := by
  have hraw : ttIceStarRawCores A Y tau epsDes = A := by
    dsimp [ttIceStarRawCores]
    simp only [hskip, ↓reduceIte]
  have hcores : ttIceStarCores A Y tau epsDes = A :=
    rebindNumObs_eq_of_eq _ A hraw (ttIceStarRawCores_numObs A Y tau epsDes).symm
  dsimp [ttIceStarUpdate]
  rw [hcores]

private lemma ttIceStarPass_spatialPrefixVec_castAdd (A : AccumTT d n) {m : ℕ}
    (D : BatchTensor n m) (tau eps : ℝ) (heps : 0 ≤ eps)
    (k : ℕ) (hk : k ≤ d) (i : SpatialIdx n) (β : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) :
    let st := ttIceStarPass A D tau eps heps d le_rfl
    let Acores : AccumTT d n :=
      { numObs := A.numObs
        rank := fun j ↦ A.rank j + st.addRank j
        rank_zero := by rw [A.rank_zero, st.addRank_zero]
        coreU := st.coreU
        coreU_orth := st.coreU_orth
        lastCore := padMatrixRows (rAdd := st.addRank (Fin.last d)) A.lastCore }
    Acores.spatialPrefixVec k hk i
        (Fin.castAdd (st.addRank ⟨k, Nat.lt_succ_of_le hk⟩) β) =
      A.spatialPrefixVec k hk i β := by
  intro st Acores
  induction k with
  | zero =>
    rw [AccumTT.spatialPrefixVec_zero Acores hk i _, AccumTT.spatialPrefixVec_zero A hk i β]
  | succ k ih =>
    let p : Fin d := ⟨k, hk⟩
    have hlhs := AccumTT.spatialPrefixVec_succ Acores k hk i
      (Fin.castAdd (st.addRank ⟨k + 1, Nat.lt_succ_of_le hk⟩) β)
    have hrhs := AccumTT.spatialPrefixVec_succ A k hk i β
    rw [hlhs, hrhs]
    change ∑ α : Fin (A.rank p.castSucc + st.addRank p.castSucc),
        Acores.spatialPrefixVec k (Nat.le_of_succ_le hk) i α *
        st.coreU p (α, i p) (Fin.castAdd (st.addRank p.succ) β) =
      ∑ α : Fin (A.rank p.castSucc),
        A.spatialPrefixVec k (Nat.le_of_succ_le hk) i α * A.coreU p (α, i p) β
    rw [Fin.sum_univ_add]
    have htail :
        ∑ α : Fin (st.addRank p.castSucc),
          Acores.spatialPrefixVec k (Nat.le_of_succ_le hk) i
            (Fin.natAdd (A.rank p.castSucc) α) *
          st.coreU p (Fin.natAdd (A.rank p.castSucc) α, i p)
            (Fin.castAdd (st.addRank p.succ) β) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [st.coreU_castAdd p, padCoreRows_apply_natAdd, mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [st.coreU_castAdd p, padCoreRows_apply_castAdd]
    exact congrArg (· * A.coreU p (α, i p) β) (ih (Nat.le_of_succ_le hk) α)

private lemma ttIceStarCores_evalBatch (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) :
    (ttIceStarCores A Y tau epsDes).evalBatch = A.evalBatch := by
  classical
  funext i j
  have hraw_eval : ∀ (B : AccumTT d n),
      B = ttIceStarRawCores A Y tau epsDes →
      ∀ h : A.numObs = B.numObs, B.evalBatch i (finCongr h j) = A.evalBatch i j := by
    intro B hB
    by_cases hskip : meanObsRelError A Y ≤ epsDes
    · have hBA : B = A := hB.trans (by dsimp [ttIceStarRawCores]; simp only [hskip, ↓reduceIte])
      subst hBA
      intro h
      have hj : finCongr h j = j := Fin.ext rfl
      rw [hj]
    · let D := subselectBatch Y (selectedSet A Y epsDes)
      let epsUpd := relaxedTol A Y epsDes
      let eps : ℝ := epsUpd * batchFrobNorm D / Real.sqrt (d : ℝ)
      have heps : 0 ≤ eps :=
        div_nonneg (mul_nonneg (relaxedTol_nonneg A Y epsDes) (batchFrobNorm_nonneg D))
          (Real.sqrt_nonneg _)
      let st := ttIceStarPass A D tau eps heps d le_rfl
      let Acores : AccumTT d n :=
        { numObs := A.numObs
          rank := fun q ↦ A.rank q + st.addRank q
          rank_zero := by rw [A.rank_zero, st.addRank_zero]
          coreU := st.coreU
          coreU_orth := st.coreU_orth
          lastCore := padMatrixRows (rAdd := st.addRank (Fin.last d)) A.lastCore }
      have hBC : B = Acores :=
        hB.trans (by dsimp [ttIceStarRawCores]; simp only [hskip, ↓reduceIte]; rfl)
      subst hBC
      intro h
      have hj : finCongr h j = j := Fin.ext rfl
      rw [hj, AccumTT.evalBatch_apply Acores i j, AccumTT.evalBatch_apply A i j]
      change ∑ α : Fin (A.rank (Fin.last d) + st.addRank (Fin.last d)),
          Acores.fullSpatialBasis i α *
          padMatrixRows (rAdd := st.addRank (Fin.last d)) A.lastCore α j =
        ∑ α : Fin (A.rank (Fin.last d)), A.fullSpatialBasis i α * A.lastCore α j
      rw [Fin.sum_univ_add]
      have htail :
          ∑ α : Fin (st.addRank (Fin.last d)),
            Acores.fullSpatialBasis i (Fin.natAdd (A.rank (Fin.last d)) α) *
            padMatrixRows (rAdd := st.addRank (Fin.last d)) A.lastCore
              (Fin.natAdd (A.rank (Fin.last d)) α) j = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        exact (congrArg (_ * ·) (padMatrixRows_apply_natAdd A.lastCore α j)).trans (mul_zero _)
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact congrArg₂ (· * ·)
        ((AccumTT.fullSpatialBasis_apply Acores i _).trans
          ((ttIceStarPass_spatialPrefixVec_castAdd A D tau eps heps d le_rfl i α).trans
            (AccumTT.fullSpatialBasis_apply A i α).symm))
        (padMatrixRows_apply_castAdd A.lastCore α j)
  exact (rebindNumObs_evalBatch (ttIceStarRawCores A Y tau epsDes) A.numObs
    (ttIceStarRawCores_numObs A Y tau epsDes).symm i j).trans (hraw_eval _ rfl _)

/-- `ttIceStarUpdate` leaves the reconstructed entries of all previously compressed observations
identically unchanged across every branch (skip-update, subselection, and occupancy gating). -/
theorem ttIceStarUpdate_extractOld (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) :
    (ttIceStarUpdate A Y tau epsDes).extractCols (Fin.castAdd m) = A.evalBatch :=
  (AccumTT.appendProjected_extractOld (ttIceStarCores A Y tau epsDes) Y).trans
    (ttIceStarCores_evalBatch A Y tau epsDes)

/-- The newly appended columns of `ttIceStarUpdate` equal the orthogonal projection
`(ttIceStarCores A Y tau epsDes).projectApprox Y` onto the updated spatial cores. -/
theorem ttIceStarUpdate_extractNew (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (tau epsDes : ℝ) :
    (ttIceStarUpdate A Y tau epsDes).extractCols (Fin.natAdd A.numObs) =
      (ttIceStarCores A Y tau epsDes).projectApprox Y :=
  AccumTT.appendProjected_extractNew (ttIceStarCores A Y tau epsDes) Y

/-- Batch error-preservation theorem for `ttIceStarUpdate`: every previously compressed increment
retains its exact relative Frobenius error bound after a `TT-ICE*` update. -/
theorem ttIceStarUpdate_maintain_error_bound (A : AccumTT d n) {K : ℕ} {mOld : Fin K → ℕ}
    (YOld : (ℓ : Fin K) → BatchTensor n (mOld ℓ))
    (cols : (ℓ : Fin K) → Fin (mOld ℓ) → Fin A.numObs)
    {eps : ℝ}
    (hprev : ∀ ℓ : Fin K,
      batchFrobNorm (YOld ℓ - A.extractCols (cols ℓ)) ≤ eps * batchFrobNorm (YOld ℓ))
    {mNew : ℕ} (YNew : BatchTensor n mNew) (tau epsDes : ℝ) :
    ∀ ℓ : Fin K,
      batchFrobNorm
          (YOld ℓ - (ttIceStarUpdate A YNew tau epsDes).extractCols (Fin.castAdd mNew ∘ cols ℓ)) ≤
        eps * batchFrobNorm (YOld ℓ) := by
  intro ℓ
  have heq : (ttIceStarUpdate A YNew tau epsDes).extractCols (Fin.castAdd mNew ∘ cols ℓ) =
      A.extractCols (cols ℓ) := by
    funext i j
    have hold := congrFun (congrFun (ttIceStarUpdate_extractOld A YNew tau epsDes) i) (cols ℓ j)
    have h1 := AccumTT.extractCols_apply (ttIceStarUpdate A YNew tau epsDes)
      (Fin.castAdd mNew ∘ cols ℓ) i j
    have h2 := AccumTT.extractCols_apply A (cols ℓ) i j
    have h3 := AccumTT.extractCols_apply (ttIceStarUpdate A YNew tau epsDes)
      (Fin.castAdd mNew) i (cols ℓ j)
    exact h1.trans (h3.symm.trans (hold.trans h2.symm))
  rw [heq]
  exact hprev ℓ

/-- Single-observation error-preservation theorem for `ttIceStarUpdate`: every previously compressed
observation retains its exact `Matrix.frobeniusNorm` error bound after a `TT-ICE*` update. -/
theorem ttIceStarUpdate_maintain_obs_error_bound (A : AccumTT d n)
    (YOld : Fin A.numObs → SpatialIdx n → ℝ) {eps : ℝ}
    (hprev : ∀ j : Fin A.numObs,
      Matrix.frobeniusNorm (YOld j - A.extractObs j) ≤ eps * Matrix.frobeniusNorm (YOld j))
    {mNew : ℕ} (YNew : BatchTensor n mNew) (tau epsDes : ℝ) :
    ∀ j : Fin A.numObs,
      Matrix.frobeniusNorm
          (YOld j - (ttIceStarUpdate A YNew tau epsDes).extractObs (Fin.castAdd mNew j)) ≤
        eps * Matrix.frobeniusNorm (YOld j) := by
  intro j
  have heq : (ttIceStarUpdate A YNew tau epsDes).extractObs (Fin.castAdd mNew j) =
      A.extractObs j := by
    funext i
    have hold := congrFun (congrFun (ttIceStarUpdate_extractOld A YNew tau epsDes) i) j
    have h1 := AccumTT.extractObs_apply (ttIceStarUpdate A YNew tau epsDes) (Fin.castAdd mNew j) i
    have h2 := AccumTT.extractObs_apply A j i
    have h3 := AccumTT.extractCols_apply (ttIceStarUpdate A YNew tau epsDes) (Fin.castAdd mNew) i j
    exact h1.trans (h3.symm.trans (hold.trans h2.symm))
  rw [heq]
  exact hprev j

private def spatialIdx22 (a b : Fin 2) : SpatialIdx (fun _ : Fin 2 ↦ 2) :=
  fun q ↦ if q.1 = 0 then a else b

@[simp]
private lemma spatialIdx22_zero (a b : Fin 2) : spatialIdx22 a b 0 = a := rfl

@[simp]
private lemma spatialIdx22_one (a b : Fin 2) : spatialIdx22 a b 1 = b := rfl

private lemma sum_spatialIdx22 (f : SpatialIdx (fun _ : Fin 2 ↦ 2) → ℝ) :
    ∑ i : SpatialIdx (fun _ : Fin 2 ↦ 2), f i =
      f (spatialIdx22 0 0) + f (spatialIdx22 0 1) +
        f (spatialIdx22 1 0) + f (spatialIdx22 1 1) := by
  let e : SpatialIdx (fun _ : Fin 2 ↦ 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun i ↦ (i 0, i 1)
      invFun := fun p ↦ spatialIdx22 p.1 p.2
      left_inv := fun i ↦ funext fun q ↦ by fin_cases q <;> rfl
      right_inv := fun _ ↦ Prod.ext rfl rfl }
  rw [Fintype.sum_equiv e f
    (fun p : Fin 2 × Fin 2 ↦ f (e.symm p)) (fun i ↦ congrArg f (e.symm_apply_apply i).symm),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change (f (spatialIdx22 0 0) + f (spatialIdx22 0 1)) +
      (f (spatialIdx22 1 0) + f (spatialIdx22 1 1)) = _
  ring

/-- Concrete non-degenerate `2 × 2 × 2` accumulation and `2`-observation batch exercising the
active subselection branch (`epsDes < meanObsRelError A Y`) of `ttIceStarUpdate` while preserving
orthonormality and all prior observations. -/
theorem exists_nondegenerate_ttIceStarUpdate :
    ∃ (n : Fin 2 → ℕ) (A : AccumTT 2 n) (Y : BatchTensor n 2),
      n = (fun _ ↦ 2) ∧
      A.numObs = 1 ∧
      Y ≠ 0 ∧
      let epsDes : ℝ := 1 / 10
      let tau : ℝ := 4 / 5
      epsDes < meanObsRelError A Y ∧
      subselectBatch Y (selectedSet A Y epsDes) ≠ 0 ∧
      (ttIceStarUpdate A Y tau epsDes).numObs = 3 ∧
      (ttIceStarUpdate A Y tau epsDes).extractCols (Fin.castAdd 2) = A.evalBatch := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let u0 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ⟨_, i⟩ _ ↦ if i.1 = 0 then 1 else 0
  have hu0 : u0.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [u0, Matrix.mul_apply, Fintype.sum_prod_type]
  let A : AccumTT 2 n :=
    { numObs := 1
      rank := fun _ ↦ 1
      rank_zero := rfl
      coreU := fun _ ↦ u0
      coreU_orth := fun _ ↦ hu0
      lastCore := Matrix.of fun _ _ ↦ 2 }
  let Y : BatchTensor n 2 := fun i j ↦
    if (i 0).1 = 1 ∧ (i 1).1 = 0 ∧ j.1 = 0 then 1
    else if (i 0).1 = 0 ∧ (i 1).1 = 0 ∧ j.1 = 1 then 1
    else 0
  have hY : Y ≠ 0 := by
    intro h
    have hv := congrFun (congrFun h (spatialIdx22 1 0)) 0
    norm_num [Y] at hv
  have hbasis : ∀ i : SpatialIdx n, A.fullSpatialBasis i 0 =
      if (i 0).1 = 0 ∧ (i 1).1 = 0 then 1 else 0 := by
    intro i
    rw [AccumTT.fullSpatialBasis_apply, AccumTT.spatialPrefixVec_succ, Fin.sum_univ_one,
      AccumTT.spatialPrefixVec_succ, Fin.sum_univ_one, AccumTT.spatialPrefixVec_zero]
    change 1 * u0 (0, i 0) 0 * u0 (0, i 1) 0 = _
    dsimp [u0]
    split_ifs <;> simp_all
  have hlat0 : A.projectLatent Y 0 0 = 0 := by
    rw [AccumTT.projectLatent_apply, sum_spatialIdx22]
    simp only [hbasis, Y, spatialIdx22_zero, spatialIdx22_one]
    norm_num
  have hproj0 : ∀ i : SpatialIdx n, A.projectApprox Y i 0 = 0 := by
    intro i
    rw [AccumTT.projectApprox_apply, Fin.sum_univ_one, hlat0, mul_zero]
  have herr0 : obsRelErrors A Y 0 = 1 := by
    rw [obsRelErrors_apply]
    have hfn : Matrix.frobeniusNorm (fun i ↦ Y i 0) = 1 := by
      refine (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg _) (by norm_num)).mp ?_
      rw [sq_frobeniusNorm_eq_sum_sq, sum_spatialIdx22]
      norm_num [Y]
    have hdiff : (fun i ↦ Y i 0 - A.projectApprox Y i 0) = (fun i ↦ Y i 0) := by
      funext i; rw [hproj0 i, sub_zero]
    rw [hdiff, hfn, div_self one_ne_zero]
  have hmean : (1 / 10 : ℝ) < meanObsRelError A Y := by
    rw [meanObsRelError_def, Fin.sum_univ_two, herr0]
    have hnonneg1 : 0 ≤ obsRelErrors A Y 1 := obsRelErrors_nonneg A Y 1
    linarith
  refine ⟨n, A, Y, rfl, rfl, hY, hmean,
    subselectBatch_ne_zero_of_lt_meanObsRelError A Y (by norm_num) hmean,
    rfl, ttIceStarUpdate_extractOld A Y _ _⟩

end TtIceStarAlgorithm

end Papers.arxiv_2211_12487
