module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, Zhijian Ji, Yungang Liu, Chong
   Lin, "Controllability and observability of linear multi-agent systems over matrix-weighted
   signed networks", arXiv:2204.00995, https://arxiv.org/abs/2204.00995. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00995.FixedTopology
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

/-!
# Controllability under Switching Topologies and Union Graphs

This module formalizes Section 4.2 and Section 5 of Zhao, Ji, Liu, and Lin (`arXiv:2204.00995v1`):

1. **Switched multi-agent dynamics and controllable subspace sequence (Section 4.2, System (2))**:
   for a family of matrix-weighted signed graphs $\{G_r\}_{r \in \mathrm{Fin}\, t}$ with fixed
   leaders, the mode system matrices $\tilde{L}_r = (I_V \otimes A) - (I_V \otimes B K) L_r$
   (`switchedSystemMatrix`), the Krylov operator `krylovSpan`, the inductive subspace sequence
   $\mathbb{W}_k$ (`switchedSubspaceSeq`), monotonicity, finite-horizon stabilization at
   $N = |V| \cdot d$, and $\tilde{L}_r$-invariance of the switched controllable subspace
   $\mathbb{W}_N$ (`switchedControllableSubspace`).
2. **Multi-index word controllability matrix (Section 5, Lemma 4)**: the multi-index word
   product `wordProd`, the switched controllability matrix $\tilde{W}_c$
   (`switchedControllabilityMatrix`), equality of its column space with $\mathbb{W}_N$
   (`range_switchedControllabilityMatrix_eq`), and the full-row-rank controllability criterion
   (`isSwitchedControllable_iff_rank_switchedControllabilityMatrix`).
3. **Common equitable partitions under switching (Section 4.2, Theorem 2)**: containment
   $\mathbb{W}_N \subseteq \mathrm{im}(\tilde{P}_\pi)$ and dimension bound
   $\dim(\mathbb{W}_N) \le |\pi| \cdot d$ (`finrank_switchedControllableSubspace_le`) under a
   common leader-singleton equitable partition $\pi$ admitting quotient system matrices.
4. **Union graph and controllability comparison (Section 5, Definition 4, Theorems 4–5)**: the
   union graph $\tilde{G}$ with edge weights
   $\tilde{\mathcal{A}}_{ij} = \sum_r \mathcal{A}^{(r)}_{ij}$ (`unionGraph`), Laplacian
   additivity $L^* = \sum_r L_r$ under sign consistency, the union system matrix
   $\tilde{L}^* = (t I_V \otimes A) - (I_V \otimes B K) L^* = \sum_r \tilde{L}_r$
   (`unionSystemMatrix`), sufficiency of union-graph controllability for switched controllability
   (Theorem 4, `isSwitchedControllable_of_union_isControllable`), and uncontrollability of both
   systems when a common leader-isolating equitable partition has a nontrivial cell (Theorem 5,
   `union_not_isControllable_of_common_nontrivial_cell`).

## Main declarations

- `Papers.arxiv_2204_00995.switchedSystemMatrix`,
  `Papers.arxiv_2204_00995.krylovSpan`,
  `Papers.arxiv_2204_00995.switchedSubspaceSeq`,
  `Papers.arxiv_2204_00995.switchedControllableSubspace`,
  `Papers.arxiv_2204_00995.IsSwitchedControllable`,
  `Papers.arxiv_2204_00995.switchedSubspaceSeq_mono`,
  `Papers.arxiv_2204_00995.switchedSubspaceSeq_card_add_one`,
  `Papers.arxiv_2204_00995.switchedControllableSubspace_invariant`.
- `Papers.arxiv_2204_00995.wordProd`,
  `Papers.arxiv_2204_00995.switchedControllabilityMatrix`,
  `Papers.arxiv_2204_00995.range_switchedControllabilityMatrix_eq`,
  `Papers.arxiv_2204_00995.isSwitchedControllable_iff_rank_switchedControllabilityMatrix`.
- `Papers.arxiv_2204_00995.switchedControllableSubspace_le_range_extCharMatrix`,
  `Papers.arxiv_2204_00995.finrank_switchedControllableSubspace_le`.
- `Papers.arxiv_2204_00995.unionGraph`,
  `Papers.arxiv_2204_00995.unionGraph_laplacian_eq_sum`,
  `Papers.arxiv_2204_00995.unionSystemMatrix`,
  `Papers.arxiv_2204_00995.unionSystemMatrix_eq_sum`,
  `Papers.arxiv_2204_00995.isSwitchedControllable_of_union_isControllable`,
  `Papers.arxiv_2204_00995.union_not_isControllable_of_common_nontrivial_cell`.

## Source correspondence

- Section 4.2 (`NO3.tex`, lines 515–548): `switchedSystemMatrix`, `krylovSpan`,
  `switchedSubspaceSeq`, `switchedControllableSubspace`, `IsSwitchedControllable`,
  `switchedSubspaceSeq_mono`, `switchedSubspaceSeq_card_add_one`,
  `switchedControllableSubspace_invariant`.
- Section 4.2, Theorem 2 (`NO3.tex`, lines 551–575):
  `switchedControllableSubspace_le_range_extCharMatrix`,
  `finrank_switchedControllableSubspace_le`.
- Section 5, Definition 4 (`NO3.tex`, lines 663–691): `unionGraph`,
  `unionGraph_laplacian_eq_sum`, `unionSystemMatrix`, `unionSystemMatrix_eq_sum`.
- Section 5, Lemma 4 (`NO3.tex`, lines 694–702): `wordProd`, `switchedControllabilityMatrix`,
  `range_switchedControllabilityMatrix_eq`,
  `isSwitchedControllable_iff_rank_switchedControllabilityMatrix`.
- Section 5, Theorem 4 (`NO3.tex`, lines 706–736):
  `isSwitchedControllable_of_union_isControllable`.
- Section 5, Theorem 5 (`NO3.tex`, lines 742–747):
  `union_not_isControllable_of_common_nontrivial_cell`.

## Formalization Notes

- In Theorem 2 (`NO3.tex`, lines 551–575) and Theorem 5 (`NO3.tex`, lines 742–747), the proof
  applies $\mathrm{im}(\tilde{M}) \subseteq \mathrm{im}(\tilde{P}_\pi)$ and
  $\tilde{L}_r$-invariance of $\mathrm{im}(\tilde{P}_\pi)$ simultaneously across all switching
  modes $r \in \{1, \dots, t\}$; this requires a common leader-singleton equitable partition $\pi$
  of every $G_r$ (`∀ r, (G r).IsEquitablePartition π` and `IsLeaderSingletonPartition leader π`)
  rather than an arbitrary equitable partition of a single mode or the join of mode partitions.
- In Definition 4 and Theorem 4 (`NO3.tex`, lines 663–691, 706–736), the union weight
  $\tilde{\mathcal{A}}_{ij} = \sum_{r=1}^t \mathcal{A}^{(r)}_{ij}$ preserves the signed
  semidefiniteness dichotomy and satisfies $L^* = \sum_{r=1}^t L_r$ when the mode weights
  $\mathcal{A}^{(r)}_{ij}$ have consistent semidefinite sign across $r \in \{1, \dots, t\}$.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2204_00995

private lemma sum_univ_eq_single {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (i₀ : ι) (f : ι → M) (h : ∀ i, i ≠ i₀ → f i = 0) :
    ∑ i : ι, f i = f i₀ :=
  Finset.sum_eq_single i₀ (fun i _ hi ↦ h i hi) (fun hi ↦ (hi (Finset.mem_univ _)).elim)

private lemma monotone_subspace_stabilizes_of_ne_bot {n : Type*} [Fintype n]
    (hn : 0 < Fintype.card n) {f : ℕ → Submodule ℝ (n → ℝ)} (hmono : Monotone f)
    (hstep : ∀ k, f (k + 1) = f k → f (k + 2) = f (k + 1)) (hne0 : f 0 ≠ ⊥) :
    f (Fintype.card n) = f (Fintype.card n - 1) := by
  set N := Fintype.card n
  have hconst : ∀ k, f (k + 1) = f k → ∀ j, f (k + j + 1) = f k ∧ f (k + j) = f k := by
    intro k hk j
    induction j with
    | zero => exact ⟨hk, by simp⟩
    | succ j ih =>
      refine ⟨?_, ?_⟩
      · rw [show k + (j + 1) + 1 = (k + j) + 2 by omega]
        exact (hstep (k + j) (ih.1.trans ih.2.symm)).trans ih.1
      · rw [show k + (j + 1) = k + j + 1 by omega]
        exact ih.1
  by_contra hne
  have hlt_all : ∀ k < N, f k < f (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (hmono (Nat.le_succ k)) fun heq ↦ hne ?_
    have heq' : f (k + 1) = f k := heq.symm
    have h1 : f N = f k := by
      rw [show N = k + (N - k) by omega]; exact (hconst k heq' (N - k)).2
    have h2 : f (N - 1) = f k := by
      rw [show N - 1 = k + (N - 1 - k) by omega]; exact (hconst k heq' (N - 1 - k)).2
    exact h1.trans h2.symm
  have hrank : ∀ k ≤ N, k + 1 ≤ Module.finrank ℝ (f k) := by
    intro k hk
    induction k with
    | zero =>
      have hne_rank : Module.finrank ℝ (f 0) ≠ 0 := mt Submodule.finrank_eq_zero.mp hne0
      omega
    | succ m ih =>
      have hfl := Submodule.finrank_lt_finrank_of_lt (hlt_all m (by omega))
      have ihm := ih (by omega)
      omega
  have htop := Submodule.finrank_le (f N)
  rw [Module.finrank_fintype_fun_eq_card] at htop
  have hN := hrank N le_rfl
  omega

section SwitchedDynamics

/-- Mode system matrix $\tilde{L}_r = (I_V \otimes A) - (I_V \otimes B K) L_r$ for switching mode
`r : Fin t`. -/
noncomputable def switchedSystemMatrix {V : Type*} [Fintype V] [DecidableEq V] {t d p : ℕ}
    (G : Fin t → MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (r : Fin t) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  (G r).systemMatrix A B K

/-- Definitional unfolding of `switchedSystemMatrix`. -/
theorem switchedSystemMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {t d p : ℕ}
    (G : Fin t → MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (r : Fin t) :
    switchedSystemMatrix G A B K r = (G r).systemMatrix A B K := rfl

/-- Entrywise evaluation of `switchedSystemMatrix`. -/
@[simp]
theorem switchedSystemMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] {t d p : ℕ}
    (G : Fin t → MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (r : Fin t) (i j : V) (α β : Fin d) :
    switchedSystemMatrix G A B K r (i, α) (j, β) =
      ((G r).systemMatrix A B K) (i, α) (j, β) := rfl

/-- Finite-horizon Krylov subspace $\langle L \mid S \rangle = \sum_{m=0}^{|n|-1} L^m S$ generated
by a matrix `L` acting on a submodule `S`. -/
def krylovSpan {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) (S : Submodule ℝ (n → ℝ)) :
    Submodule ℝ (n → ℝ) :=
  ⨆ m ∈ Finset.range (Fintype.card n), S.map (L ^ m).mulVecLin

/-- Definitional unfolding of `krylovSpan`. -/
theorem krylovSpan_def {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) (S : Submodule ℝ (n → ℝ)) :
    krylovSpan L S = ⨆ m ∈ Finset.range (Fintype.card n), S.map (L ^ m).mulVecLin := rfl

/-- Monotonicity of `krylovSpan` in the seed submodule `S`. -/
theorem krylovSpan_mono {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ)
    {S₁ S₂ : Submodule ℝ (n → ℝ)} (h : S₁ ≤ S₂) :
    krylovSpan L S₁ ≤ krylovSpan L S₂ := by
  rw [krylovSpan_def, krylovSpan_def]
  exact iSup₂_mono fun _ _ ↦ Submodule.map_mono h

/-- When `0 < Fintype.card n`, `S ≤ krylovSpan L S` via the `m = 0` term. -/
theorem le_krylovSpan {n : Type*} [Fintype n] [DecidableEq n] (hn : 0 < Fintype.card n)
    (L : Matrix n n ℝ) (S : Submodule ℝ (n → ℝ)) :
    S ≤ krylovSpan L S := by
  have h0 : S = S.map (L ^ 0).mulVecLin := by ext x; simp
  rw [krylovSpan_def]
  exact le_trans (le_of_eq h0)
    (le_iSup₂ (f := fun m (_ : m ∈ Finset.range (Fintype.card n)) ↦
      S.map (L ^ m).mulVecLin) 0 (Finset.mem_range.mpr hn))

/-- If `S` is `L`-invariant, then `krylovSpan L S ≤ S`. -/
theorem krylovSpan_le_of_invariant {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ)
    {S : Submodule ℝ (n → ℝ)} (hinv : ∀ v ∈ S, L *ᵥ v ∈ S) :
    krylovSpan L S ≤ S := by
  have hpow : ∀ (m : ℕ) (v : n → ℝ), v ∈ S → (L ^ m) *ᵥ v ∈ S := by
    intro m
    induction m with
    | zero => intro v hv; simpa using hv
    | succ m ih =>
      intro v hv
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hinv _ (ih v hv)
  refine iSup₂_le fun m _ ↦ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hpow m v hv

/-- For every matrix `L`, `krylovSpan L S` is `L`-invariant by the Cayley–Hamilton theorem. -/
theorem map_mulVecLin_krylovSpan_le {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) (S : Submodule ℝ (n → ℝ)) :
    (krylovSpan L S).map L.mulVecLin ≤ krylovSpan L S := by
  rw [krylovSpan_def, Submodule.map_iSup]
  refine iSup_le fun m ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hm ↦ ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  change L *ᵥ ((L ^ m) *ᵥ v) ∈ krylovSpan L S
  rw [Matrix.mulVec_mulVec, ← pow_succ']
  refine Submodule.span_induction
    (p := fun M _ ↦ M *ᵥ v ∈ krylovSpan L S)
    (fun _ hM ↦ by
      rcases hM with ⟨j, hj, rfl⟩
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨v, hv, rfl⟩))
    (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mulVec]; exact add_mem h₁ h₂)
    (fun c _ _ hM ↦ by rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ c hM)
    (Matrix.pow_mem_span_range_card L (m + 1))

section SubspaceSequence

variable {V LIdx : Type*} [Fintype V] [DecidableEq V] [Fintype LIdx] {t d q : ℕ}

/-- Controllable subspace sequence $\mathbb{W}_k$ (`NO3.tex`, line 546), defined by
$\mathbb{W}_0 = \{0\}$, $\mathbb{W}_1 = \sum_r \langle \tilde{L}_r \mid \tilde{M} \rangle$, and
$\mathbb{W}_{k+2} = \sum_r \langle \tilde{L}_r \mid \mathbb{W}_{k+1} \rangle$. -/
def switchedSubspaceSeq (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    ℕ → Submodule ℝ (V × Fin d → ℝ)
  | 0 => ⊥
  | 1 => ⨆ r : Fin t, krylovSpan (L_sys r) (LinearMap.range M_tilde.mulVecLin)
  | k + 2 => ⨆ r : Fin t, krylovSpan (L_sys r) (switchedSubspaceSeq L_sys M_tilde (k + 1))

/-- Definitional characterization of `switchedSubspaceSeq`. -/
theorem switchedSubspaceSeq_def (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    switchedSubspaceSeq L_sys M_tilde = fun
      | 0 => ⊥
      | 1 => ⨆ r : Fin t, krylovSpan (L_sys r) (LinearMap.range M_tilde.mulVecLin)
      | k + 2 => ⨆ r : Fin t, krylovSpan (L_sys r) (switchedSubspaceSeq L_sys M_tilde (k + 1)) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Evaluation of `switchedSubspaceSeq` at `0`. -/
@[simp]
theorem switchedSubspaceSeq_zero (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    switchedSubspaceSeq L_sys M_tilde 0 = ⊥ := rfl

/-- Evaluation of `switchedSubspaceSeq` at `1`. -/
@[simp]
theorem switchedSubspaceSeq_one (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    switchedSubspaceSeq L_sys M_tilde 1 =
      ⨆ r : Fin t, krylovSpan (L_sys r) (LinearMap.range M_tilde.mulVecLin) := rfl

/-- Evaluation of `switchedSubspaceSeq` at `k + 2`. -/
@[simp]
theorem switchedSubspaceSeq_succ_succ (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) (k : ℕ) :
    switchedSubspaceSeq L_sys M_tilde (k + 2) =
      ⨆ r : Fin t, krylovSpan (L_sys r) (switchedSubspaceSeq L_sys M_tilde (k + 1)) := rfl

/-- The switched controllable subspace $\mathbb{W}_N$ at horizon $N = |V| \cdot d$. -/
def switchedControllableSubspace (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    Submodule ℝ (V × Fin d → ℝ) :=
  switchedSubspaceSeq L_sys M_tilde (Fintype.card (V × Fin d))

/-- Definitional unfolding of `switchedControllableSubspace`. -/
theorem switchedControllableSubspace_def (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    switchedControllableSubspace L_sys M_tilde =
      switchedSubspaceSeq L_sys M_tilde (Fintype.card (V × Fin d)) := rfl

/-- Controllability predicate for the switched system (2): $\mathbb{W}_N = \mathbb{R}^{|V|d}$. -/
def IsSwitchedControllable (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) : Prop :=
  switchedControllableSubspace L_sys M_tilde = ⊤

/-- Definitional unfolding of `IsSwitchedControllable`. -/
theorem isSwitchedControllable_def (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    IsSwitchedControllable L_sys M_tilde ↔
      switchedControllableSubspace L_sys M_tilde = ⊤ := Iff.rfl

/-- Characterization of `IsSwitchedControllable`. -/
@[simp]
theorem isSwitchedControllable_iff (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    IsSwitchedControllable L_sys M_tilde ↔
      switchedControllableSubspace L_sys M_tilde = ⊤ := Iff.rfl

/-- When `0 < t`, $\mathrm{im}(\tilde{M}) \subseteq \mathbb{W}_1$. -/
theorem range_le_switchedSubspaceSeq_one (ht : 0 < t)
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    LinearMap.range M_tilde.mulVecLin ≤ switchedSubspaceSeq L_sys M_tilde 1 := by
  by_cases hn : 0 < Fintype.card (V × Fin d)
  · let r₀ : Fin t := ⟨0, ht⟩
    rw [switchedSubspaceSeq_one]
    exact le_trans (le_krylovSpan hn (L_sys r₀) _)
      (le_iSup (fun r ↦ krylovSpan (L_sys r) (LinearMap.range M_tilde.mulVecLin)) r₀)
  · have : IsEmpty (V × Fin d) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

/-- Monotonicity of the switched subspace sequence $\mathbb{W}_k \subseteq \mathbb{W}_l$ for
$k \le l$ whenever $t > 0$. -/
theorem switchedSubspaceSeq_mono (ht : 0 < t)
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    Monotone (switchedSubspaceSeq L_sys M_tilde) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  cases k with
  | zero => exact bot_le
  | succ m =>
    by_cases hn : 0 < Fintype.card (V × Fin d)
    · let r₀ : Fin t := ⟨0, ht⟩
      rw [switchedSubspaceSeq_succ_succ]
      exact le_trans (le_krylovSpan hn (L_sys r₀) _)
        (le_iSup (fun r ↦ krylovSpan (L_sys r) (switchedSubspaceSeq L_sys M_tilde (m + 1))) r₀)
    · have : IsEmpty (V × Fin d) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _

/-- Once $\mathbb{W}_{m+2} = \mathbb{W}_{m+1}$, all subsequent subspaces $\mathbb{W}_{m+1+j}$
coincide with $\mathbb{W}_{m+1}$. -/
theorem switchedSubspaceSeq_eq_of_succ_eq
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) {m : ℕ}
    (heq : switchedSubspaceSeq L_sys M_tilde (m + 2) =
      switchedSubspaceSeq L_sys M_tilde (m + 1)) (j : ℕ) :
    switchedSubspaceSeq L_sys M_tilde (m + 1 + j) =
      switchedSubspaceSeq L_sys M_tilde (m + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep :
        switchedSubspaceSeq L_sys M_tilde (m + 1 + (j + 1)) =
          ⨆ r : Fin t, krylovSpan (L_sys r)
            (switchedSubspaceSeq L_sys M_tilde (m + 1 + j)) := by
      rw [show m + 1 + (j + 1) = (m + j) + 2 by omega, switchedSubspaceSeq_succ_succ,
        show m + 1 + j = (m + j) + 1 by omega]
    rw [hstep, ih]
    exact heq

/-- Stabilization at horizon $N = |V| \cdot d$: $\mathbb{W}_{N+1} = \mathbb{W}_N$ whenever $t > 0$
and $N > 0$. -/
theorem switchedSubspaceSeq_card_add_one (ht : 0 < t) (hn : 0 < Fintype.card (V × Fin d))
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    switchedSubspaceSeq L_sys M_tilde (Fintype.card (V × Fin d) + 1) =
      switchedSubspaceSeq L_sys M_tilde (Fintype.card (V × Fin d)) := by
  set N := Fintype.card (V × Fin d)
  by_cases h1 : switchedSubspaceSeq L_sys M_tilde 1 = ⊥
  · have h2 : switchedSubspaceSeq L_sys M_tilde 2 = switchedSubspaceSeq L_sys M_tilde 1 := by
      rw [switchedSubspaceSeq_succ_succ, h1]; ext x; simp [krylovSpan]
    have hN := switchedSubspaceSeq_eq_of_succ_eq L_sys M_tilde h2 (N - 1)
    have hN1 := switchedSubspaceSeq_eq_of_succ_eq L_sys M_tilde h2 N
    rw [show 1 + (N - 1) = N by omega] at hN
    rw [show 1 + N = N + 1 by omega] at hN1
    rw [hN1, hN]
  · have hstab := monotone_subspace_stabilizes_of_ne_bot hn
      (f := fun k ↦ switchedSubspaceSeq L_sys M_tilde (k + 1))
      (fun a b hab ↦ switchedSubspaceSeq_mono ht L_sys M_tilde (Nat.add_le_add_right hab 1))
      (fun k hk ↦ by
        rw [show k + 2 + 1 = (k + 1) + 2 by omega, switchedSubspaceSeq_succ_succ, hk]
        exact hk) h1
    rwa [show N - 1 + 1 = N by omega] at hstab

/-- Invariance of the switched controllable subspace $\mathbb{W}_N$ under every mode matrix
$\tilde{L}_r$. -/
theorem switchedControllableSubspace_invariant (ht : 0 < t)
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) (r : Fin t) :
    ∀ v ∈ switchedControllableSubspace L_sys M_tilde,
      L_sys r *ᵥ v ∈ switchedControllableSubspace L_sys M_tilde := by
  set N := Fintype.card (V × Fin d)
  by_cases hn : 0 < N
  · have hstab := switchedSubspaceSeq_card_add_one ht hn L_sys M_tilde
    have hkry :
        krylovSpan (L_sys r) (switchedSubspaceSeq L_sys M_tilde N) =
          switchedSubspaceSeq L_sys M_tilde N := by
      refine le_antisymm ?_ (le_krylovSpan hn (L_sys r) _)
      conv_rhs =>
        rw [← hstab, show N + 1 = (N - 1) + 2 by omega, switchedSubspaceSeq_succ_succ,
          show (N - 1) + 1 = N by omega]
      exact le_iSup (fun s : Fin t ↦ krylovSpan (L_sys s) (switchedSubspaceSeq L_sys M_tilde N)) r
    intro v hv
    rw [switchedControllableSubspace_def, ← hkry] at hv ⊢
    exact map_mulVecLin_krylovSpan_le (L_sys r) _ ⟨v, hv, rfl⟩
  · intro v hv
    rw [switchedControllableSubspace_def,
      show Fintype.card (V × Fin d) = 0 from Nat.eq_zero_of_not_pos hn,
      switchedSubspaceSeq_zero, Submodule.mem_bot] at hv ⊢
    rw [hv, Matrix.mulVec_zero]

end SubspaceSequence

end SwitchedDynamics

section WordMatrixAndLemma4

/-- Product of `min m N` mode matrices $L_{\mathrm{sys}}(w_{m-1}) \cdots L_{\mathrm{sys}}(w_0)$
along a multi-index word `w : Fin N → Fin t`. -/
def wordProd {n : Type*} [Fintype n] [DecidableEq n] {t N : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (w : Fin N → Fin t) : ℕ → Matrix n n ℝ
  | 0 => 1
  | m + 1 =>
    if hm : m < N then
      L_sys (w ⟨m, hm⟩) * wordProd L_sys w m
    else
      wordProd L_sys w m

/-- Definitional characterization of `wordProd`. -/
theorem wordProd_def {n : Type*} [Fintype n] [DecidableEq n] {t N : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (w : Fin N → Fin t) :
    wordProd L_sys w = fun
      | 0 => 1
      | m + 1 =>
        if hm : m < N then L_sys (w ⟨m, hm⟩) * wordProd L_sys w m else wordProd L_sys w m := by
  funext m
  cases m <;> rfl

/-- Empty word product equals the identity matrix. -/
@[simp]
theorem wordProd_zero {n : Type*} [Fintype n] [DecidableEq n] {t N : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (w : Fin N → Fin t) :
    wordProd L_sys w 0 = 1 := rfl

/-- Recursive step of `wordProd` for `m < N`. -/
theorem wordProd_succ_of_lt {n : Type*} [Fintype n] [DecidableEq n] {t N : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (w : Fin N → Fin t) {m : ℕ} (hm : m < N) :
    wordProd L_sys w (m + 1) = L_sys (w ⟨m, hm⟩) * wordProd L_sys w m := by
  simp [wordProd, hm]

/-- Stabilization of `wordProd` for `N ≤ m`. -/
theorem wordProd_succ_of_ge {n : Type*} [Fintype n] [DecidableEq n] {t N : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (w : Fin N → Fin t) {m : ℕ} (hm : N ≤ m) :
    wordProd L_sys w (m + 1) = wordProd L_sys w m := by
  simp [wordProd, Nat.not_lt.mpr hm]

private lemma wordProd_congr_lt {n : Type*} [Fintype n] [DecidableEq n] {t N : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) {w₁ w₂ : Fin N → Fin t} {m : ℕ}
    (h : ∀ (a : ℕ) (ha : a < N), a < m → w₁ ⟨a, ha⟩ = w₂ ⟨a, ha⟩) :
    wordProd L_sys w₁ m = wordProd L_sys w₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < N
    · rw [wordProd_succ_of_lt _ _ hm, wordProd_succ_of_lt _ _ hm,
        h m hm (Nat.lt_succ_self m),
        ih (fun a ha ham ↦ h a ha (Nat.lt_succ_of_lt ham))]
    · rw [wordProd_succ_of_ge _ _ (Nat.not_lt.mp hm),
        wordProd_succ_of_ge _ _ (Nat.not_lt.mp hm)]
      exact ih (fun a ha ham ↦ h a ha (Nat.lt_succ_of_lt ham))

/-- Multi-index word controllability matrix $\tilde{W}_c$ (`NO3.tex`, line 698), collecting all
word blocks $L_{\mathrm{sys}}(w_{m-1}) \cdots L_{\mathrm{sys}}(w_0) \tilde{M}$ for $m < |n|$. -/
def switchedControllabilityMatrix {n m_in : Type*} [Fintype n] [DecidableEq n] {t : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (M_tilde : Matrix n m_in ℝ) :
    Matrix n ((Fin (Fintype.card n) → Fin t) × Fin (Fintype.card n) × m_in) ℝ :=
  Matrix.of fun i p ↦ (wordProd L_sys p.1 p.2.1 * M_tilde) i p.2.2

/-- Definitional unfolding of `switchedControllabilityMatrix`. -/
theorem switchedControllabilityMatrix_def {n m_in : Type*} [Fintype n] [DecidableEq n] {t : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (M_tilde : Matrix n m_in ℝ) :
    switchedControllabilityMatrix L_sys M_tilde =
      Matrix.of fun i p ↦ (wordProd L_sys p.1 p.2.1 * M_tilde) i p.2.2 := rfl

/-- Entrywise evaluation of `switchedControllabilityMatrix`. -/
@[simp]
theorem switchedControllabilityMatrix_apply {n m_in : Type*} [Fintype n] [DecidableEq n] {t : ℕ}
    (L_sys : Fin t → Matrix n n ℝ) (M_tilde : Matrix n m_in ℝ) (i : n)
    (p : (Fin (Fintype.card n) → Fin t) × Fin (Fintype.card n) × m_in) :
    switchedControllabilityMatrix L_sys M_tilde i p =
      (wordProd L_sys p.1 p.2.1 * M_tilde) i p.2.2 := rfl

section Lemma4

variable {V LIdx : Type*} [Fintype V] [DecidableEq V] [Fintype LIdx] {t d q : ℕ}

private def wordSpanUpTo (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) (k : ℕ) :
    Submodule ℝ (V × Fin d → ℝ) :=
  ⨆ (w : Fin (Fintype.card (V × Fin d)) → Fin t) (m ∈ Finset.range (k + 1)),
    LinearMap.range (wordProd L_sys w m * M_tilde).mulVecLin

private lemma mulVec_mem_wordSpanUpTo_succ (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) (r : Fin t)
    (w : Fin (Fintype.card (V × Fin d)) → Fin t) {m k : ℕ}
    (hm : m ∈ Finset.range (k + 1)) (hk : k < Fintype.card (V × Fin d))
    (u : LIdx × Fin q → ℝ) :
    L_sys r *ᵥ ((wordProd L_sys w m * M_tilde) *ᵥ u) ∈ wordSpanUpTo L_sys M_tilde (k + 1) := by
  have hm_lt : m < Fintype.card (V × Fin d) := by have := Finset.mem_range.mp hm; omega
  let idx : Fin (Fintype.card (V × Fin d)) := ⟨m, hm_lt⟩
  let w' := Function.update w idx r
  have hcongr : wordProd L_sys w' m = wordProd L_sys w m := by
    refine wordProd_congr_lt L_sys fun a ha ham ↦ ?_
    have hne : (⟨a, ha⟩ : Fin (Fintype.card (V × Fin d))) ≠ idx := by
      intro h; have : a = m := congrArg Fin.val h; omega
    exact Function.update_of_ne hne r w
  have hw'_idx : w' ⟨m, hm_lt⟩ = r := Function.update_self idx r w
  rw [show L_sys r *ᵥ ((wordProd L_sys w m * M_tilde) *ᵥ u) =
      (wordProd L_sys w' (m + 1) * M_tilde) *ᵥ u by
    rw [wordProd_succ_of_lt _ _ hm_lt, hw'_idx, hcongr, Matrix.mul_assoc, Matrix.mulVec_mulVec]]
  exact Submodule.mem_iSup_of_mem w' (Submodule.mem_iSup_of_mem (m + 1)
    (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr
      (Nat.add_lt_add_right (Finset.mem_range.mp hm) 1)) ⟨u, rfl⟩))

private lemma wordSpanUpTo_succ (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) {k : ℕ}
    (hk : k < Fintype.card (V × Fin d)) :
    wordSpanUpTo L_sys M_tilde (k + 1) =
      wordSpanUpTo L_sys M_tilde k ⊔
        ⨆ r : Fin t, (wordSpanUpTo L_sys M_tilde k).map (L_sys r).mulVecLin := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun w m ↦ iSup_le fun hm ↦ ?_
    rw [Finset.mem_range] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact le_sup_of_le_left
        (le_iSup₂_of_le w m (le_iSup_of_le (Finset.mem_range.mpr hlt) le_rfl))
    · rintro _ ⟨u, rfl⟩
      rw [Matrix.mulVecLin_apply,
        show (wordProd L_sys w (k + 1) * M_tilde) *ᵥ u =
            L_sys (w ⟨k, hk⟩) *ᵥ ((wordProd L_sys w k * M_tilde) *ᵥ u) by
          rw [wordProd_succ_of_lt _ _ hk, Matrix.mul_assoc, Matrix.mulVec_mulVec]]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (w ⟨k, hk⟩)
        ⟨(wordProd L_sys w k * M_tilde) *ᵥ u, Submodule.mem_iSup_of_mem w
          (Submodule.mem_iSup_of_mem k
            (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self _)) ⟨u, rfl⟩)), rfl⟩)
  · refine sup_le ?_ (iSup_le fun r ↦ ?_)
    · refine iSup₂_le fun w m ↦ iSup_le fun hm ↦ ?_
      exact le_iSup₂_of_le w m (le_iSup_of_le
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))) le_rfl)
    · rw [wordSpanUpTo, Submodule.map_iSup]; refine iSup_le fun w ↦ ?_
      rw [Submodule.map_iSup]; refine iSup_le fun m ↦ ?_
      rw [Submodule.map_iSup]; refine iSup_le fun hm ↦ ?_
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact mulVec_mem_wordSpanUpTo_succ L_sys M_tilde r w hm hk u

private lemma range_switchedControllabilityMatrix_eq_wordSpanUpTo
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ)
    (hn : 0 < Fintype.card (V × Fin d)) :
    LinearMap.range (switchedControllabilityMatrix L_sys M_tilde).mulVecLin =
      wordSpanUpTo L_sys M_tilde (Fintype.card (V × Fin d) - 1) := by
  set N := Fintype.card (V × Fin d)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    have hsum :
        (switchedControllabilityMatrix L_sys M_tilde) *ᵥ c =
          ∑ w : Fin N → Fin t, ∑ m : Fin N,
            (wordProd L_sys w m * M_tilde) *ᵥ fun γ ↦ c (w, m, γ) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        switchedControllabilityMatrix_apply, Finset.sum_apply]
      rfl
    rw [Matrix.mulVecLin_apply, hsum]
    refine Submodule.sum_mem _ fun w _ ↦ Submodule.sum_mem _ fun m _ ↦ ?_
    exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem (m : ℕ)
      (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by have := m.isLt; omega)) ⟨_, rfl⟩))
  · refine iSup₂_le fun w m ↦ iSup_le fun hm ↦ ?_
    rintro _ ⟨u, rfl⟩
    have hmN : m < N := by have := Finset.mem_range.mp hm; omega
    refine ⟨fun p ↦ if p.1 = w ∧ p.2.1 = ⟨m, hmN⟩ then u p.2.2 else 0, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      switchedControllabilityMatrix_apply]
    rw [sum_univ_eq_single w _ fun w' hw' ↦ by simp [hw']]
    rw [sum_univ_eq_single ⟨m, hmN⟩ _ fun m' hm' ↦ by simp [hm']]
    simp

private lemma wordSpanUpTo_card_sub_one_invariant
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ)
    (hn : 0 < Fintype.card (V × Fin d)) (r : Fin t) :
    ∀ v ∈ wordSpanUpTo L_sys M_tilde (Fintype.card (V × Fin d) - 1),
      L_sys r *ᵥ v ∈ wordSpanUpTo L_sys M_tilde (Fintype.card (V × Fin d) - 1) := by
  set N := Fintype.card (V × Fin d)
  by_cases h0 : wordSpanUpTo L_sys M_tilde 0 = ⊥
  · have hiter : ∀ j < N, wordSpanUpTo L_sys M_tilde j = ⊥ := by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih =>
        intro hj
        rw [wordSpanUpTo_succ L_sys M_tilde (by omega), ih (by omega)]; ext x; simp
    have hprev : wordSpanUpTo L_sys M_tilde (N - 1) = ⊥ := hiter (N - 1) (by omega)
    intro v hv
    rw [hprev, Submodule.mem_bot] at hv ⊢
    rw [hv, Matrix.mulVec_zero]
  · have hmono : Monotone (wordSpanUpTo L_sys M_tilde) :=
      monotone_nat_of_le_succ fun k ↦ iSup₂_le fun w m ↦ iSup_le fun hm ↦
        le_iSup₂_of_le w m (le_iSup_of_le
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))) le_rfl)
    have heq_step : wordSpanUpTo L_sys M_tilde N = wordSpanUpTo L_sys M_tilde (N - 1) := by
      refine monotone_subspace_stabilizes_of_ne_bot hn hmono (fun k hk ↦ ?_) h0
      by_cases hkN : k + 1 < N
      · rw [wordSpanUpTo_succ L_sys M_tilde hkN, hk,
          ← wordSpanUpTo_succ L_sys M_tilde (k := k) (by omega), hk]
      · refine le_antisymm (iSup₂_le fun w m ↦ iSup_le fun hm ↦ ?_) (hmono (Nat.le_succ _))
        rw [Finset.mem_range] at hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact le_iSup₂_of_le w m (le_iSup_of_le (Finset.mem_range.mpr hlt) le_rfl)
        · rintro _ ⟨u, rfl⟩
          rw [Matrix.mulVecLin_apply, wordProd_succ_of_ge _ _ (by omega)]
          exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem (k + 1)
            (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self _)) ⟨u, rfl⟩))
    have hle :
        wordSpanUpTo L_sys M_tilde (N - 1) ≤
          (wordSpanUpTo L_sys M_tilde N).comap (L_sys r).mulVecLin := by
      refine iSup₂_le fun w m ↦ iSup_le fun hm ↦ ?_
      rintro _ ⟨u, rfl⟩
      have hmem := mulVec_mem_wordSpanUpTo_succ L_sys M_tilde r w hm (by omega) u
      rwa [show N - 1 + 1 = N by omega] at hmem
    intro v hv
    have hmemN := hle hv
    rwa [heq_step] at hmemN

/-- **Lemma 4 (Range of $\tilde{W}_c$).** For $t > 0$, the column space of the multi-index word
controllability matrix $\tilde{W}_c$ coincides with the switched controllable subspace
$\mathbb{W}_N$. -/
theorem range_switchedControllabilityMatrix_eq (ht : 0 < t)
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    LinearMap.range (switchedControllabilityMatrix L_sys M_tilde).mulVecLin =
      switchedControllableSubspace L_sys M_tilde := by
  set N := Fintype.card (V × Fin d)
  by_cases hn : 0 < N
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      have hsum :
          (switchedControllabilityMatrix L_sys M_tilde) *ᵥ c =
            ∑ w : Fin N → Fin t, ∑ m : Fin N,
              (wordProd L_sys w m * M_tilde) *ᵥ fun γ ↦ c (w, m, γ) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          switchedControllabilityMatrix_apply, Finset.sum_apply]
        rfl
      rw [Matrix.mulVecLin_apply, hsum]
      refine Submodule.sum_mem _ fun w _ ↦ Submodule.sum_mem _ fun m _ ↦ ?_
      have hword : ∀ (k : ℕ) (u : LIdx × Fin q → ℝ),
          (wordProd L_sys w k * M_tilde) *ᵥ u ∈ switchedControllableSubspace L_sys M_tilde := by
        intro k
        induction k with
        | zero =>
          intro u
          rw [wordProd_zero, Matrix.one_mul]
          exact switchedSubspaceSeq_mono ht L_sys M_tilde hn
            (range_le_switchedSubspaceSeq_one ht L_sys M_tilde ⟨u, rfl⟩)
        | succ k ih =>
          intro u
          by_cases hk : k < N
          · rw [wordProd_succ_of_lt _ _ hk, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            exact switchedControllableSubspace_invariant ht L_sys M_tilde _ _ (ih u)
          · rw [wordProd_succ_of_ge _ _ (Nat.not_lt.mp hk)]
            exact ih u
      exact hword m _
    · rw [switchedControllableSubspace_def,
        range_switchedControllabilityMatrix_eq_wordSpanUpTo L_sys M_tilde hn]
      set U := wordSpanUpTo L_sys M_tilde (N - 1)
      have hM : LinearMap.range M_tilde.mulVecLin ≤ U := by
        rintro _ ⟨u, rfl⟩
        let w₀ : Fin N → Fin t := fun _ ↦ ⟨0, ht⟩
        rw [Matrix.mulVecLin_apply,
          show M_tilde *ᵥ u = (wordProd L_sys w₀ 0 * M_tilde) *ᵥ u by simp]
        exact Submodule.mem_iSup_of_mem w₀ (Submodule.mem_iSup_of_mem 0
          (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ _)) ⟨u, rfl⟩))
      have hseq : ∀ k : ℕ, switchedSubspaceSeq L_sys M_tilde k ≤ U := by
        intro k
        induction k with
        | zero => exact bot_le
        | succ m ih =>
          cases m with
          | zero =>
            rw [switchedSubspaceSeq_one]
            exact iSup_le fun r ↦ le_trans (krylovSpan_mono (L_sys r) hM)
              (krylovSpan_le_of_invariant (L_sys r)
                (wordSpanUpTo_card_sub_one_invariant L_sys M_tilde hn r))
          | succ m =>
            rw [switchedSubspaceSeq_succ_succ]
            exact iSup_le fun r ↦ le_trans (krylovSpan_mono (L_sys r) ih)
              (krylovSpan_le_of_invariant (L_sys r)
                (wordSpanUpTo_card_sub_one_invariant L_sys M_tilde hn r))
      exact hseq N
  · have : IsEmpty (V × Fin d) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    ext x
    rw [Subsingleton.elim x 0]
    simp

/-- **Lemma 4 (Rank Criterion for Switched Controllability).** For $t > 0$, the switched system (2)
is controllable if and only if $\mathrm{rank}(\tilde{W}_c) = |V| \cdot d$. -/
theorem isSwitchedControllable_iff_rank_switchedControllabilityMatrix (ht : 0 < t)
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M_tilde : Matrix (V × Fin d) (LIdx × Fin q) ℝ) :
    IsSwitchedControllable L_sys M_tilde ↔
      (switchedControllabilityMatrix L_sys M_tilde).rank = Fintype.card (V × Fin d) := by
  rw [isSwitchedControllable_def, ← range_switchedControllabilityMatrix_eq ht, Matrix.rank]
  exact ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_fintype_fun_eq_card],
    fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)⟩

end Lemma4

end WordMatrixAndLemma4

section Theorem2

variable {V LIdx : Type*} [Fintype V] [DecidableEq V] [Fintype LIdx] [DecidableEq LIdx]
  {t d p q : ℕ}

/-- **Theorem 2 (Subspace Containment under Common Equitable Partition).** If $\pi$ is a common
leader-singleton equitable partition of every switching mode $G_r$ admitting a quotient system
matrix, then $\mathbb{W}_N \subseteq \mathrm{im}(\tilde{P}_\pi)$. -/
theorem switchedControllableSubspace_le_range_extCharMatrix
    {G : Fin t → MatrixWeightedSignedGraph V d} {leader : LIdx ↪ V}
    {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hπ : ∀ r : Fin t, (G r).IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hQ : ∀ r : Fin t, (G r).HasQuotientSystemMatrix π A B K C) :
    switchedControllableSubspace (switchedSystemMatrix G A B K) (inputMatrix leader C) ≤
      LinearMap.range (extCharMatrix π C).mulVecLin := by
  set P_tilde := LinearMap.range (extCharMatrix π C).mulVecLin
  have hinv : ∀ r : Fin t,
      krylovSpan (switchedSystemMatrix G A B K r) P_tilde ≤ P_tilde := fun r ↦
    krylovSpan_le_of_invariant (switchedSystemMatrix G A B K r)
      ((G r).range_extCharMatrix_systemMatrix_invariant (hπ r) (hQ r))
  have hseq : ∀ k : ℕ,
      switchedSubspaceSeq (switchedSystemMatrix G A B K) (inputMatrix leader C) k ≤ P_tilde := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ m ih =>
      cases m with
      | zero =>
        rw [switchedSubspaceSeq_one]
        exact iSup_le fun r ↦ le_trans
          (krylovSpan_mono _ (range_inputMatrix_le_range_extCharMatrix hlead C)) (hinv r)
      | succ m =>
        rw [switchedSubspaceSeq_succ_succ]
        exact iSup_le fun r ↦ le_trans (krylovSpan_mono _ ih) (hinv r)
  exact hseq (Fintype.card (V × Fin d))

/-- **Theorem 2 (Controllable Subspace Dimension Bound).** Under a common leader-singleton
equitable partition $\pi$ of all modes $G_r$ admitting quotient system matrices,
$\dim(\mathbb{W}_N) \le |\pi| \cdot d$. -/
theorem finrank_switchedControllableSubspace_le
    {G : Fin t → MatrixWeightedSignedGraph V d} {leader : LIdx ↪ V}
    {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hπ : ∀ r : Fin t, (G r).IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hQ : ∀ r : Fin t, (G r).HasQuotientSystemMatrix π A B K C) :
    Module.finrank ℝ
      (switchedControllableSubspace (switchedSystemMatrix G A B K) (inputMatrix leader C)) ≤
        π.parts.card * d := by
  have hle := le_trans
    (switchedControllableSubspace_le_range_extCharMatrix hπ hlead hQ)
    (range_extCharMatrix_le_range_charMatrix π C)
  calc
    Module.finrank ℝ
        (switchedControllableSubspace (switchedSystemMatrix G A B K) (inputMatrix leader C))
      ≤ Module.finrank ℝ (LinearMap.range (charMatrix π d).mulVecLin) :=
          Submodule.finrank_mono hle
    _ = π.parts.card * d := finrank_range_charMatrix π d

end Theorem2

section UnionGraphAndTheorems4And5

variable {V : Type*} [Fintype V] [DecidableEq V] {t d p q : ℕ}

/-- **Definition 4 (Union Graph).** Given a family of matrix-weighted signed graphs
$\{G_r\}_{r \in \mathrm{Fin}\, t}$ whose summed edge weights $\sum_r \mathcal{A}^{(r)}_{ij}$
remain semidefinite-dichotomous, the union graph $\tilde{G}$ has matrix weights
$\tilde{\mathcal{A}}_{ij} = \sum_r \mathcal{A}^{(r)}_{ij}$. -/
def unionGraph (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef) :
    MatrixWeightedSignedGraph V d where
  adj i j := ∑ r : Fin t, (G r).adj i j
  loopless i := by simp [(G _).loopless i]
  symm_block i j := by simp [Matrix.transpose_sum, (G _).symm_block i j]
  semidef_dichotomy := hsemidef

/-- Definitional unfolding of `unionGraph`. -/
theorem unionGraph_def (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef) :
    unionGraph G hsemidef =
      { adj := fun i j ↦ ∑ r : Fin t, (G r).adj i j
        loopless := fun i ↦ by simp [(G _).loopless i]
        symm_block := fun i j ↦ by simp [Matrix.transpose_sum, (G _).symm_block i j]
        semidef_dichotomy := hsemidef } := rfl

/-- Edge weight evaluation of `unionGraph`. -/
@[simp]
theorem unionGraph_adj (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef) (i j : V) :
    (unionGraph G hsemidef).adj i j = ∑ r : Fin t, (G r).adj i j := rfl

private lemma absWeight_of_neg_posSemidef_all {H : Matrix (Fin d) (Fin d) ℝ}
    (h : (-H).PosSemidef) : MatrixWeightedSignedGraph.absWeight H = -H := by
  by_cases h0 : H = 0
  · subst h0; simp
  · exact MatrixWeightedSignedGraph.absWeight_of_neg_posSemidef h0 h

private lemma sum_posSemidef {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin d) (Fin d) ℝ} (hf : ∀ r ∈ s, (f r).PosSemidef) :
    (∑ r ∈ s, f r).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

/-- Under sign consistency across modes, the Laplacian of the union graph equals the sum of the
mode Laplacians: $L^* = \sum_{r=1}^t L_r$. -/
theorem unionGraph_laplacian_eq_sum (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef)
    (halign : ∀ i j : V,
      (∀ r : Fin t, ((G r).adj i j).PosSemidef) ∨
      (∀ r : Fin t, (-((G r).adj i j)).PosSemidef)) :
    (unionGraph G hsemidef).laplacian = ∑ r : Fin t, (G r).laplacian := by
  have habs : ∀ i j : V,
      MatrixWeightedSignedGraph.absWeight (∑ r : Fin t, (G r).adj i j) =
        ∑ r : Fin t, MatrixWeightedSignedGraph.absWeight ((G r).adj i j) := by
    intro i j
    rcases halign i j with hpos | hneg
    · rw [MatrixWeightedSignedGraph.absWeight_of_posSemidef
        (sum_posSemidef Finset.univ fun r _ ↦ hpos r)]
      exact Finset.sum_congr rfl fun r _ ↦
        (MatrixWeightedSignedGraph.absWeight_of_posSemidef (hpos r)).symm
    · have hsum_neg : (-(∑ r : Fin t, (G r).adj i j)).PosSemidef := by
        rw [← Finset.sum_neg_distrib]
        exact sum_posSemidef Finset.univ fun r _ ↦ hneg r
      rw [absWeight_of_neg_posSemidef_all hsum_neg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (absWeight_of_neg_posSemidef_all (hneg r)).symm
  have hdeg : ∀ i : V, (unionGraph G hsemidef).deg i = ∑ r : Fin t, (G r).deg i := by
    intro i
    simp only [MatrixWeightedSignedGraph.deg_def, unionGraph_adj, habs]
    exact Finset.sum_comm
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [MatrixWeightedSignedGraph.laplacian_apply, Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, hdeg, Matrix.sum_apply]
  · simp only [hij, ↓reduceIte, Matrix.neg_apply, unionGraph_adj, Matrix.sum_apply,
      ← Finset.sum_neg_distrib]

/-- System matrix of the union-graph dynamics (4) (`NO3.tex`, line 674):
$\tilde{L}^* = (t I_V \otimes A) - (I_V \otimes B K) L^*$. -/
noncomputable def unionSystemMatrix (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  (t • (1 ⊗ₖ A)) - (1 ⊗ₖ (B * K)) * (unionGraph G hsemidef).laplacian

/-- Definitional unfolding of `unionSystemMatrix`. -/
theorem unionSystemMatrix_def (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    unionSystemMatrix G hsemidef A B K =
      (t • (1 ⊗ₖ A)) - (1 ⊗ₖ (B * K)) * (unionGraph G hsemidef).laplacian := rfl

/-- Entrywise evaluation of `unionSystemMatrix`. -/
@[simp]
theorem unionSystemMatrix_apply (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (i j : V) (α β : Fin d) :
    unionSystemMatrix G hsemidef A B K (i, α) (j, β) =
      ((if i = j then t • A else 0) -
        B * K * (unionGraph G hsemidef).laplacianBlock i j) α β := by
  simp only [unionSystemMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    MatrixWeightedSignedGraph.laplacian_apply]
  congr 1
  · split_ifs <;> simp
  · rw [sum_univ_eq_single i _ (fun k hki ↦ by simp [Ne.symm hki])]
    simp

/-- Decomposition of the union system matrix into the sum of mode system matrices:
$\tilde{L}^* = \sum_{r=1}^t \tilde{L}_r$. -/
theorem unionSystemMatrix_eq_sum (G : Fin t → MatrixWeightedSignedGraph V d)
    (hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef)
    (halign : ∀ i j : V,
      (∀ r : Fin t, ((G r).adj i j).PosSemidef) ∨
      (∀ r : Fin t, (-((G r).adj i j)).PosSemidef))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    unionSystemMatrix G hsemidef A B K = ∑ r : Fin t, switchedSystemMatrix G A B K r := by
  calc
    unionSystemMatrix G hsemidef A B K
      = (t • (1 ⊗ₖ A)) - (1 ⊗ₖ (B * K)) * ∑ r : Fin t, (G r).laplacian := by
          rw [unionSystemMatrix_def, unionGraph_laplacian_eq_sum G hsemidef halign]
    _ = (∑ _r : Fin t, (1 ⊗ₖ A)) - ∑ r : Fin t, (1 ⊗ₖ (B * K)) * (G r).laplacian := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Matrix.mul_sum]
    _ = ∑ r : Fin t, ((1 ⊗ₖ A) - (1 ⊗ₖ (B * K)) * (G r).laplacian) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ r : Fin t, switchedSystemMatrix G A B K r := rfl

variable {LIdx : Type*} [Fintype LIdx] [DecidableEq LIdx]

/-- **Theorem 4 (Union Controllability Implies Switched Controllability).** For $t > 0$, if the
union-graph system (4) is controllable, then the switched system (2) is controllable. -/
theorem isSwitchedControllable_of_union_isControllable (ht : 0 < t)
    {G : Fin t → MatrixWeightedSignedGraph V d}
    {hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef}
    (halign : ∀ i j : V,
      (∀ r : Fin t, ((G r).adj i j).PosSemidef) ∨
      (∀ r : Fin t, (-((G r).adj i j)).PosSemidef))
    {leader : LIdx ↪ V}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hctrl : Matrix.IsControllable (unionSystemMatrix G hsemidef A B K) (inputMatrix leader C)) :
    IsSwitchedControllable (switchedSystemMatrix G A B K) (inputMatrix leader C) := by
  set L_star := unionSystemMatrix G hsemidef A B K
  set L_sys := switchedSystemMatrix G A B K
  set M_tilde := inputMatrix leader C
  set W := switchedControllableSubspace L_sys M_tilde
  have hsum : L_star = ∑ r : Fin t, L_sys r :=
    unionSystemMatrix_eq_sum G hsemidef halign A B K
  have hinv_star : ∀ v ∈ W, L_star *ᵥ v ∈ W := by
    intro v hv
    rw [hsum, Matrix.sum_mulVec]
    exact Submodule.sum_mem W fun r _ ↦
      switchedControllableSubspace_invariant ht L_sys M_tilde r v hv
  have hM : LinearMap.range M_tilde.mulVecLin ≤ W := by
    by_cases hn : 0 < Fintype.card (V × Fin d)
    · exact le_trans (range_le_switchedSubspaceSeq_one ht L_sys M_tilde)
        (switchedSubspaceSeq_mono ht L_sys M_tilde hn)
    · have : IsEmpty (V × Fin d) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
      intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
  have hreach : Matrix.reachableSubmodule L_star M_tilde ≤ W := by
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    induction k with
    | zero =>
      change (L_star ^ 0 * M_tilde) *ᵥ u ∈ W
      rw [pow_zero, Matrix.one_mul]; exact hM ⟨u, rfl⟩
    | succ k ih =>
      change (L_star ^ (k + 1) * M_tilde) *ᵥ u ∈ W
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; exact hinv_star _ ih
  rw [Matrix.isControllable_iff] at hctrl
  rw [isSwitchedControllable_def]
  exact top_unique (hctrl ▸ hreach)

/-- **Theorem 5 (Uncontrollability under a Common Nontrivial Equitable Cell).** For $t > 0$ and
$d > 0$, if all modes share a leader-singleton equitable partition $\pi$ admitting quotient system
matrices and containing at least one nontrivial cell, then neither the switched system (2) nor the
union system (4) is controllable. -/
theorem union_not_isControllable_of_common_nontrivial_cell (ht : 0 < t) (hd : 0 < d)
    {G : Fin t → MatrixWeightedSignedGraph V d}
    {hsemidef : ∀ i j : V, (∑ r : Fin t, (G r).adj i j).PosSemidef ∨
      (-(∑ r : Fin t, (G r).adj i j)).PosSemidef}
    (halign : ∀ i j : V,
      (∀ r : Fin t, ((G r).adj i j).PosSemidef) ∨
      (∀ r : Fin t, (-((G r).adj i j)).PosSemidef))
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hπ : ∀ r : Fin t, (G r).IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hQ : ∀ r : Fin t, (G r).HasQuotientSystemMatrix π A B K C)
    (hnontriv : ∃ U ∈ π.parts, IsNontrivialCell U) :
    ¬ IsSwitchedControllable (switchedSystemMatrix G A B K) (inputMatrix leader C) ∧
      ¬ Matrix.IsControllable (unionSystemMatrix G hsemidef A B K) (inputMatrix leader C) := by
  have hnot_sw :
      ¬ IsSwitchedControllable (switchedSystemMatrix G A B K) (inputMatrix leader C) := by
    intro hsw
    have hfin := finrank_switchedControllableSubspace_le hπ hlead hQ
    rw [isSwitchedControllable_def] at hsw
    rw [hsw, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin] at hfin
    have hmul_lt := Nat.mul_lt_mul_of_pos_right
      ((parts_card_lt_iff_exists_nontrivial π).mpr hnontriv) hd
    omega
  exact ⟨hnot_sw, fun hunion ↦
    hnot_sw (isSwitchedControllable_of_union_isControllable ht halign hunion)⟩

end UnionGraphAndTheorems4And5

end Papers.arxiv_2204_00995
