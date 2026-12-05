module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Yuguang Fang, Haixia Zhang,
   Shuaishuai Guo, Dongfeng Yuan, "Cooperative Beamforming Design for Multiple RIS-Assisted
   Communication Systems", arXiv:2209.15156 (v1), https://arxiv.org/abs/2209.15156. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15156.ChannelModel

/-!
# Multi-Hop Equivalent Channel Reformulation

Formalizes the multi-hop equivalent channel reformulation with respect to each individual RIS
phase vector `φ_l` from Section III.3 of `arXiv:2209.15156v1`.

## Main declarations

- `prefixChannelBeforeRIS`, `suffixTransferMatrix`, `suffixChannelRow`, `otherHopChannelRow`:
  Recursive pre-RIS channel `R_l`, post-RIS transfer product, row vector `u_{l+d}`, and
  earlier-hop channel sum `b_l`.
- `stackedFactorMatrix`, `repeatedPhaseRow`, `contractedFactorMatrix`: Stacked matrix `A_l`,
  repeated phase row `φ̄_l`, and block-contracted factor matrix `Ã_l`, with exact channel
  identities `equivChannelRow_eq_repeated_reformulation` and
  `equivChannelRow_eq_contracted_reformulation`.
- `contractedFactorMatrix_update_self`, `otherHopChannelRow_update_self`: Invariance of `Ã_l`
  and `b_l` under updates to the `l`-th RIS phase vector `φ_l`.

## Source correspondence

- `arXiv:2209.15156v1`, Section III.3 (equivalent channel reformulation `h_k^H = φ̄_l A_l + b_l`
  and factor definitions `A_l`, `R_l`, `u_i`, `b_l`). See `README.md#formalization-notes` for the
  un-conjugated phase row and block-contraction details.
-/

public section

namespace Papers.arxiv_2209_15156

open scoped BigOperators Matrix

/-- Pre-reflection multi-hop channel matrix `R_l ∈ ℂ^{N_l × M}` arriving at RIS `l`:
`R_0 = G₁` and `R_{l+1} = H_{l,l+1} P_l(φ)`. -/
def prefixChannelBeforeRIS (sys : MultiRISSystem) (φ : PhaseConfig sys) :
    ∀ (l : ℕ) (hl : l < sys.numRIS),
      Matrix (Fin (sys.numElements ⟨l, hl⟩)) (Fin sys.numAntennas) ℂ
  | 0, _ => sys.bsToFirstRIS
  | l + 1, hl => sys.interRIS l hl * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl)

@[simp]
theorem prefixChannelBeforeRIS_zero (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (hl : 0 < sys.numRIS) :
    prefixChannelBeforeRIS sys φ 0 hl = sys.bsToFirstRIS := by
  unfold prefixChannelBeforeRIS
  rfl

@[simp]
theorem prefixChannelBeforeRIS_succ (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : ℕ) (hl : l + 1 < sys.numRIS) :
    prefixChannelBeforeRIS sys φ (l + 1) hl =
      sys.interRIS l hl * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl) := by
  conv_lhs => unfold prefixChannelBeforeRIS

/-- Factorization of the `l`-th hop chain matrix into `Φ_l R_l`. -/
theorem hopChainMatrix_eq_reflection_mul_prefix (sys : MultiRISSystem) (φ : PhaseConfig sys) :
    ∀ (l : ℕ) (hl : l < sys.numRIS),
      hopChainMatrix sys φ l hl =
        reflectionMatrix sys φ ⟨l, hl⟩ * prefixChannelBeforeRIS sys φ l hl
  | 0, hl => by simp
  | l + 1, hl => by simp

/-- Post-RIS multi-hop transfer matrix from the output of RIS `l` to the output of RIS `l + d`:
identity for `d = 0`, and `(Φ_{l+d+1} H_{l+d,l+d+1}) S_{l,d}` for `d + 1`. -/
def suffixTransferMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys) (l : ℕ) :
    ∀ (d : ℕ) (hld : l + d < sys.numRIS),
      Matrix (Fin (sys.numElements ⟨l + d, hld⟩))
        (Fin (sys.numElements ⟨l, Nat.le_add_right l d |>.trans_lt hld⟩)) ℂ
  | 0, _ => 1
  | d + 1, hld =>
      (reflectionMatrix sys φ ⟨l + d + 1, hld⟩ * sys.interRIS (l + d) hld) *
        suffixTransferMatrix sys φ l d (Nat.lt_of_succ_lt hld)

@[simp]
theorem suffixTransferMatrix_zero (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : ℕ) (hl : l + 0 < sys.numRIS) :
    suffixTransferMatrix sys φ l 0 hl = 1 := by
  unfold suffixTransferMatrix
  rfl

@[simp]
theorem suffixTransferMatrix_succ (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l d : ℕ) (hld : l + (d + 1) < sys.numRIS) :
    suffixTransferMatrix sys φ l (d + 1) hld =
      (reflectionMatrix sys φ ⟨l + d + 1, hld⟩ * sys.interRIS (l + d) hld) *
        suffixTransferMatrix sys φ l d (Nat.lt_of_succ_lt hld) := by
  conv_lhs => unfold suffixTransferMatrix

/-- Exact splitting of the `(l + d)`-hop chain matrix at RIS `l`:
`P_{l+d}(φ) = S_{l,d}(φ) P_l(φ)`. -/
theorem hopChainMatrix_add_eq_suffix_mul (sys : MultiRISSystem) (φ : PhaseConfig sys) (l : ℕ) :
    ∀ (d : ℕ) (hld : l + d < sys.numRIS),
      hopChainMatrix sys φ (l + d) hld =
        suffixTransferMatrix sys φ l d hld *
          hopChainMatrix sys φ l (Nat.le_add_right l d |>.trans_lt hld)
  | 0, hld => by simp
  | d + 1, hld => by
      have ih := hopChainMatrix_add_eq_suffix_mul sys φ l d (Nat.lt_of_succ_lt hld)
      change hopChainMatrix sys φ ((l + d) + 1) hld =
        suffixTransferMatrix sys φ l (d + 1) hld *
          hopChainMatrix sys φ l (Nat.le_add_right l (d + 1) |>.trans_lt hld)
      rw [hopChainMatrix_succ, suffixTransferMatrix_succ, ih]
      simp only [Matrix.mul_assoc]

/-- Post-RIS channel row vector `u_{l+d} ∈ ℂ^{1 × N_l}` from the output of RIS `l` to user `k`
via RIS `l + d`: equals `g_{l,k}` for `d = 0` and `g_{l+d,k} S_{l,d}(φ)` for `d ≥ 1`. -/
def suffixChannelRow (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (d : ℕ) (hld : l.1 + d < sys.numRIS) :
    Fin (sys.numElements l) → ℂ :=
  Matrix.vecMul (sys.risToUser ⟨l.1 + d, hld⟩ k) (suffixTransferMatrix sys φ l.1 d hld)

theorem suffixChannelRow_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (d : ℕ) (hld : l.1 + d < sys.numRIS) :
    suffixChannelRow sys φ k l d hld =
      Matrix.vecMul (sys.risToUser ⟨l.1 + d, hld⟩ k) (suffixTransferMatrix sys φ l.1 d hld) := by
  unfold suffixChannelRow
  rfl

@[simp]
theorem suffixChannelRow_apply (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (d : ℕ) (hld : l.1 + d < sys.numRIS)
    (n : Fin (sys.numElements l)) :
    suffixChannelRow sys φ k l d hld n =
      Matrix.vecMul (sys.risToUser ⟨l.1 + d, hld⟩ k)
        (suffixTransferMatrix sys φ l.1 d hld) n := by
  unfold suffixChannelRow
  rfl

@[simp]
theorem suffixChannelRow_zero (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (hl : l.1 + 0 < sys.numRIS) :
    suffixChannelRow sys φ k l 0 hl = sys.risToUser l k := by
  rcases l with ⟨lv, hlv⟩
  rw [suffixChannelRow_def, suffixTransferMatrix_zero, Matrix.vecMul_one]
  rfl

/-- Sum `b_l ∈ ℂ^{1 × M}` of all multi-hop paths reaching user `k` via RISs strictly before
RIS `l` (which do not traverse `Φ_l`). -/
def otherHopChannelRow (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) : Fin sys.numAntennas → ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin sys.numRIS ↦ j.1 < l.1),
    Matrix.vecMul (sys.risToUser j k) (hopChainMatrix sys φ j.1 j.2)

theorem otherHopChannelRow_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    otherHopChannelRow sys φ k l =
      ∑ j ∈ Finset.univ.filter (fun j : Fin sys.numRIS ↦ j.1 < l.1),
        Matrix.vecMul (sys.risToUser j k) (hopChainMatrix sys φ j.1 j.2) := by
  unfold otherHopChannelRow
  rfl

@[simp]
theorem otherHopChannelRow_zero (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) :
    otherHopChannelRow sys φ k ⟨0, sys.hRIS⟩ = 0 := by
  rw [otherHopChannelRow_def]
  simp

/-- Stacked factor matrix `A_l ∈ ℂ^{((L - l) × N_l) × M}` stacking the `(L - l)` blocks
`diag(u_{l+d}) R_l` for `d = 0, ..., L - l - 1`. -/
def stackedFactorMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    Matrix (Fin (sys.numRIS - l.1) × Fin (sys.numElements l)) (Fin sys.numAntennas) ℂ :=
  Matrix.of fun p m ↦
    suffixChannelRow sys φ k l p.1.1 (by omega) p.2 *
      prefixChannelBeforeRIS sys φ l.1 l.2 p.2 m

theorem stackedFactorMatrix_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    stackedFactorMatrix sys φ k l =
      Matrix.of fun p m ↦
        suffixChannelRow sys φ k l p.1.1 (by omega) p.2 *
          prefixChannelBeforeRIS sys φ l.1 l.2 p.2 m := by
  unfold stackedFactorMatrix
  rfl

@[simp]
theorem stackedFactorMatrix_apply (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS)
    (p : Fin (sys.numRIS - l.1) × Fin (sys.numElements l)) (m : Fin sys.numAntennas) :
    stackedFactorMatrix sys φ k l p m =
      suffixChannelRow sys φ k l p.1.1 (by omega) p.2 *
        prefixChannelBeforeRIS sys φ l.1 l.2 p.2 m := by
  unfold stackedFactorMatrix
  rfl

/-- Repeated phase row vector `φ̄_l ∈ ℂ^{1 × ((L - l) × N_l)}` repeating `φ_l` across the
`(L - l)` hop blocks. -/
def repeatedPhaseRow (sys : MultiRISSystem) (φ : PhaseConfig sys) (l : Fin sys.numRIS) :
    Fin (sys.numRIS - l.1) × Fin (sys.numElements l) → ℂ :=
  fun p ↦ φ l p.2

theorem repeatedPhaseRow_def (sys : MultiRISSystem) (φ : PhaseConfig sys) (l : Fin sys.numRIS) :
    repeatedPhaseRow sys φ l = fun p ↦ φ l p.2 := by
  unfold repeatedPhaseRow
  rfl

@[simp]
theorem repeatedPhaseRow_apply (sys : MultiRISSystem) (φ : PhaseConfig sys) (l : Fin sys.numRIS)
    (p : Fin (sys.numRIS - l.1) × Fin (sys.numElements l)) :
    repeatedPhaseRow sys φ l p = φ l p.2 := by
  unfold repeatedPhaseRow
  rfl

/-- Block-contracted factor matrix `Ã_l ∈ ℂ^{N_l × M}` summing the `(L - l)` blocks of
`stackedFactorMatrix` so that `φ_l Ã_l = φ̄_l A_l` depends directly on the `N_l` independent
coordinates of `φ_l`. -/
def contractedFactorMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    Matrix (Fin (sys.numElements l)) (Fin sys.numAntennas) ℂ :=
  Matrix.of fun n m ↦
    ∑ d : Fin (sys.numRIS - l.1), stackedFactorMatrix sys φ k l (d, n) m

theorem contractedFactorMatrix_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    contractedFactorMatrix sys φ k l =
      Matrix.of fun n m ↦
        ∑ d : Fin (sys.numRIS - l.1), stackedFactorMatrix sys φ k l (d, n) m := by
  unfold contractedFactorMatrix
  rfl

@[simp]
theorem contractedFactorMatrix_apply (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS)
    (n : Fin (sys.numElements l)) (m : Fin sys.numAntennas) :
    contractedFactorMatrix sys φ k l n m =
      ∑ d : Fin (sys.numRIS - l.1), stackedFactorMatrix sys φ k l (d, n) m := by
  unfold contractedFactorMatrix
  rfl

private lemma vecMul_hopChain_add_eq_block (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (d : Fin (sys.numRIS - l.1))
    (m : Fin sys.numAntennas) :
    Matrix.vecMul (sys.risToUser ⟨l.1 + d.1, by omega⟩ k)
        (hopChainMatrix sys φ (l.1 + d.1) (by omega)) m =
      ∑ n : Fin (sys.numElements l), φ l n * stackedFactorMatrix sys φ k l (d, n) m := by
  have hsplit := hopChainMatrix_add_eq_suffix_mul sys φ l.1 d.1 (by omega)
  have href := hopChainMatrix_eq_reflection_mul_prefix sys φ l.1 l.2
  rw [hsplit, ← Matrix.vecMul_vecMul]
  change Matrix.vecMul (suffixChannelRow sys φ k l d.1 (by omega))
    (hopChainMatrix sys φ l.1 l.2) m = _
  rw [href, ← Matrix.vecMul_vecMul]
  simp only [Matrix.vecMul, dotProduct, reflectionMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, stackedFactorMatrix_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Exact equality between the un-contracted product `φ̄_l A_l` and the block-contracted
product `φ_l Ã_l`. -/
theorem vecMul_repeatedPhaseRow_eq_vecMul_contracted (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    Matrix.vecMul (repeatedPhaseRow sys φ l) (stackedFactorMatrix sys φ k l) =
      Matrix.vecMul (φ l) (contractedFactorMatrix sys φ k l) := by
  ext m
  simp only [Matrix.vecMul, dotProduct, repeatedPhaseRow_apply, contractedFactorMatrix_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]

/-- Multi-hop equivalent channel reformulation with respect to the repeated phase row `φ̄_l`:
`h_k^H = φ̄_l A_l + b_l` (Section III.3). -/
theorem equivChannelRow_eq_repeated_reformulation (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    equivChannelRow sys φ k =
      Matrix.vecMul (repeatedPhaseRow sys φ l) (stackedFactorMatrix sys φ k l) +
        otherHopChannelRow sys φ k l := by
  rw [equivChannelRow_def, otherHopChannelRow_def]
  have hpart :
      (∑ j : Fin sys.numRIS, Matrix.vecMul (sys.risToUser j k) (hopChainMatrix sys φ j.1 j.2)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin sys.numRIS ↦ ¬ j.1 < l.1),
          Matrix.vecMul (sys.risToUser j k) (hopChainMatrix sys φ j.1 j.2)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin sys.numRIS ↦ j.1 < l.1),
          Matrix.vecMul (sys.risToUser j k) (hopChainMatrix sys φ j.1 j.2)) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  congr 1
  ext m
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, repeatedPhaseRow_apply]
  rw [Fintype.sum_prod_type]
  have hbij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin sys.numRIS ↦ ¬ j.1 < l.1),
        ∑ n, sys.risToUser j k n * hopChainMatrix sys φ j.1 j.2 n m) =
      ∑ d : Fin (sys.numRIS - l.1),
        Matrix.vecMul (sys.risToUser ⟨l.1 + d.1, by omega⟩ k)
          (hopChainMatrix sys φ (l.1 + d.1) (by omega)) m := by
    refine (Finset.sum_bij (fun (d : Fin (sys.numRIS - l.1)) _ ↦
        (⟨l.1 + d.1, by omega⟩ : Fin sys.numRIS))
      (fun d _ ↦ ?_)
      (fun d₁ _ d₂ _ hEq ↦ ?_)
      (fun j hj ↦ ?_)
      (fun d _ ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · have hval := congrArg Fin.val hEq
      dsimp at hval
      ext
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - l.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp
      omega
    · rfl
  rw [hbij]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact vecMul_hopChain_add_eq_block sys φ k l d m

/-- Multi-hop equivalent channel reformulation in terms of the independent phase vector `φ_l`
and block-contracted factor matrix `Ã_l`: `h_k^H = φ_l Ã_l + b_l`. -/
theorem equivChannelRow_eq_contracted_reformulation (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) :
    equivChannelRow sys φ k =
      Matrix.vecMul (φ l) (contractedFactorMatrix sys φ k l) + otherHopChannelRow sys φ k l := by
  rw [equivChannelRow_eq_repeated_reformulation sys φ k l,
    vecMul_repeatedPhaseRow_eq_vecMul_contracted]

private lemma prefixChannelBeforeRIS_update_self (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    prefixChannelBeforeRIS sys (Function.update φ l v) l.1 l.2 =
      prefixChannelBeforeRIS sys φ l.1 l.2 := by
  have hhop : ∀ (j : ℕ) (hj : j < l.1),
      hopChainMatrix sys (Function.update φ l v) j (hj.trans l.2) =
        hopChainMatrix sys φ j (hj.trans l.2) := by
    intro j hj
    induction j with
    | zero =>
      have hne : (⟨0, hj.trans l.2⟩ : Fin sys.numRIS) ≠ l := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      simp [reflectionMatrix_def, Function.update_of_ne hne]
    | succ j ih =>
      have hne : (⟨j + 1, hj.trans l.2⟩ : Fin sys.numRIS) ≠ l := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      simp [reflectionMatrix_def, Function.update_of_ne hne, ih (Nat.lt_of_succ_lt hj)]
  rcases l with ⟨_ | lv, hlv⟩
  · simp
  · simp [hhop lv (Nat.lt_succ_self lv)]

private lemma suffixTransferMatrix_update_self (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    ∀ (d : ℕ) (hld : l.1 + d < sys.numRIS),
      suffixTransferMatrix sys (Function.update φ l v) l.1 d hld =
        suffixTransferMatrix sys φ l.1 d hld
  | 0, _ => by simp
  | d + 1, hld => by
      have hne : (⟨l.1 + d + 1, hld⟩ : Fin sys.numRIS) ≠ l := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      rw [suffixTransferMatrix_succ, suffixTransferMatrix_succ,
        suffixTransferMatrix_update_self sys φ l v d (Nat.lt_of_succ_lt hld)]
      simp [reflectionMatrix_def, Function.update_of_ne hne]

private lemma stackedFactorMatrix_update_self (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    stackedFactorMatrix sys (Function.update φ l v) k l = stackedFactorMatrix sys φ k l := by
  ext p m
  simp [stackedFactorMatrix_apply, suffixChannelRow_apply,
    suffixTransferMatrix_update_self sys φ l v, prefixChannelBeforeRIS_update_self sys φ l v]

/-- `contractedFactorMatrix` at RIS `l` is invariant under updates to `φ l`. -/
theorem contractedFactorMatrix_update_self (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    contractedFactorMatrix sys (Function.update φ l v) k l =
      contractedFactorMatrix sys φ k l := by
  ext n m
  rw [contractedFactorMatrix_apply, contractedFactorMatrix_apply,
    stackedFactorMatrix_update_self sys φ k l v]

/-- `otherHopChannelRow` at RIS `l` is invariant under updates to `φ l`. -/
theorem otherHopChannelRow_update_self (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    otherHopChannelRow sys (Function.update φ l v) k l = otherHopChannelRow sys φ k l := by
  have hhop : ∀ (j : ℕ) (hj : j < l.1),
      hopChainMatrix sys (Function.update φ l v) j (hj.trans l.2) =
        hopChainMatrix sys φ j (hj.trans l.2) := by
    intro j hj
    induction j with
    | zero =>
      have hne : (⟨0, hj.trans l.2⟩ : Fin sys.numRIS) ≠ l := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      simp [reflectionMatrix_def, Function.update_of_ne hne]
    | succ j ih =>
      have hne : (⟨j + 1, hj.trans l.2⟩ : Fin sys.numRIS) ≠ l := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      simp [reflectionMatrix_def, Function.update_of_ne hne, ih (Nat.lt_of_succ_lt hj)]
  rw [otherHopChannelRow_def, otherHopChannelRow_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [hhop j.1 hj]

end Papers.arxiv_2209_15156
