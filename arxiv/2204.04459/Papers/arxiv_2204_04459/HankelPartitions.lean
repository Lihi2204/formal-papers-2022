module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2204_04459.HankelReduction

/-!
# `(ρ, π)`-Partitions and Reduced Hankel Matrices

Formalization under standard Lean axioms of `(ρ, π)`-partitions and the inductive classification of
reduced matrices from Section 3.1 of Yiasemides (`arXiv:2204.04459v1`):

1. **`(ρ, π)`-partitions (`HankelPartition`)**:
   the finite type `𝒫_n` of tuples `(p₁', p₁'', [p_t, …, p₂])` with `1 ≤ p₁' + p₁''`,
   `1 ≤ p_j` (`2 ≤ j ≤ t`), and `p₁' + p₁'' + ∑_{j=2}^t p_j = n` (`tailBlocks = [p_t, …, p₂]`
   in top-left to bottom-right block order `diag(H_t, …, H₂, 0_{p₁''}, H₁')`), together with
   `blockCount`, `rhoParam`, `rankParam`, `single`, `cons`, `peelTail`, and `Fintype`.
2. **Reduced matrices (`HasHankelPartition`, `IsReducedHankel`)**:
   inductive characterization `M = diag(H_t, …, H₂, 0_{p₁''}, H₁')` with non-strict lower
   skew-triangular Hankel blocks, invariant recovery (`strictHankelRho`, `strictHankelPi`, `rank`),
   partition uniqueness, symmetry, idempotence (`hankelRed M = M`), and proof that every square
   Hankel matrix `H` has reduced form `hankelRed H` satisfying `IsReducedHankel`.

## Main declarations

* `Papers.arxiv_2204_04459.HankelPartition`,
  `Papers.arxiv_2204_04459.HankelPartition.blockCount`,
  `Papers.arxiv_2204_04459.HankelPartition.rhoParam`,
  `Papers.arxiv_2204_04459.HankelPartition.rankParam`.
* `Papers.arxiv_2204_04459.HasHankelPartition`, `Papers.arxiv_2204_04459.IsReducedHankel`,
  `Papers.arxiv_2204_04459.hankelPartition`,
  `Papers.arxiv_2204_04459.HasHankelPartition.invariants`,
  `Papers.arxiv_2204_04459.HasHankelPartition.unique`,
  `Papers.arxiv_2204_04459.isReducedHankel_hankelRed`,
  `Papers.arxiv_2204_04459.HasHankelPartition.hankelRed_eq_self`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 3.1, lines 639–663 (`\label{definition, rho pi partition}`): `HankelPartition`,
    `HasHankelPartition`, `IsReducedHankel`, `hankelPartition`, `HasHankelPartition.invariants`,
    `HasHankelPartition.unique`, `HasHankelPartition.isSymm`,
    `HasHankelPartition.hankelRed_eq_self`, `isReducedHankel_hankelRed`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2204_04459

/-! ### 1. `(ρ, π)`-Partitions -/

section Partitions

/-- An `n × n` `(ρ, π)`-partition `P` with trailing parameters `(p₁', p₁'')` and leading
block-size list `tailBlocks = [p_t, …, p₂]` (in top-left to bottom-right block order
`diag(H_t, …, H₂, 0_{p₁''}, H₁')`): `p₁' = piParam` is the rank of the trailing `ρ_s = 0` block,
`p₁'' = zeroPad` is the size of the zero padding block (with `1 ≤ piParam + zeroPad`), and
`∀ p ∈ tailBlocks, 1 ≤ p` with `piParam + zeroPad + tailBlocks.sum = n`. -/
@[ext]
structure HankelPartition (n : ℕ) where
  /-- Rank `p₁' = π₁` of the trailing `ρ_s = 0` lower skew-triangular Hankel block. -/
  piParam : ℕ
  /-- Size `p₁'' ≥ 0` of the zero padding block between the `ρ₁` block and trailing `p₁'` block. -/
  zeroPad : ℕ
  /-- Sizes `[p_t, …, p₂]` of the leading invertible blocks in top-left to bottom-right order. -/
  tailBlocks : List ℕ
  tail_pos : ∀ p ∈ tailBlocks, 1 ≤ p
  head_pos : 1 ≤ piParam + zeroPad
  sum_eq : piParam + zeroPad + tailBlocks.sum = n
  deriving DecidableEq

namespace HankelPartition

/-- Number of blocks `t := 1 + tailBlocks.length ≥ 1`. -/
def blockCount {n : ℕ} (P : HankelPartition n) : ℕ :=
  1 + P.tailBlocks.length

theorem blockCount_def {n : ℕ} (P : HankelPartition n) :
    P.blockCount = 1 + P.tailBlocks.length := rfl

theorem one_le_blockCount {n : ℕ} (P : HankelPartition n) : 1 ≤ P.blockCount :=
  Nat.le_add_right 1 _

/-- Strict `ρ`-parameter `ρ(P) := tailBlocks.sum`. -/
def rhoParam {n : ℕ} (P : HankelPartition n) : ℕ :=
  P.tailBlocks.sum

theorem rhoParam_def {n : ℕ} (P : HankelPartition n) : P.rhoParam = P.tailBlocks.sum := rfl

/-- Rank parameter `r(P) := piParam + tailBlocks.sum`. -/
def rankParam {n : ℕ} (P : HankelPartition n) : ℕ :=
  P.piParam + P.tailBlocks.sum

theorem rankParam_def {n : ℕ} (P : HankelPartition n) :
    P.rankParam = P.piParam + P.tailBlocks.sum := rfl

theorem rhoParam_lt {n : ℕ} (P : HankelPartition n) : P.rhoParam < n := by
  have := P.head_pos; have := P.sum_eq; dsimp [rhoParam]; omega

theorem rankParam_le {n : ℕ} (P : HankelPartition n) : P.rankParam ≤ n := by
  have := P.sum_eq; dsimp [rankParam]; omega

theorem tailBlocks_length_le_rhoParam {n : ℕ} (P : HankelPartition n) :
    P.tailBlocks.length ≤ P.rhoParam := by
  dsimp [rhoParam]
  have h : ∀ L : List ℕ, (∀ p ∈ L, 1 ≤ p) → L.length ≤ L.sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha : 1 ≤ a := hL a (by simp)
      have has := ih (fun p hp ↦ hL p (by simp [hp]))
      omega
  exact h P.tailBlocks P.tail_pos

theorem blockCount_sub_one_le_rankParam {n : ℕ} (P : HankelPartition n) :
    P.blockCount - 1 ≤ P.rankParam := by
  have h1 := P.tailBlocks_length_le_rhoParam
  dsimp [blockCount, rankParam, rhoParam] at h1 ⊢
  omega

theorem blockCount_le_rankParam_of_pi_pos {n : ℕ} (P : HankelPartition n) (hpi : 1 ≤ P.piParam) :
    P.blockCount ≤ P.rankParam := by
  have h1 := P.tailBlocks_length_le_rhoParam
  dsimp [blockCount, rankParam, rhoParam] at h1 ⊢
  omega

/-- Single-block partition `(π₁, n - π₁, [])` for `1 ≤ n` and `π₁ ≤ n`. -/
def single {n : ℕ} (hn : 1 ≤ n) (π₁ : ℕ) (hπ : π₁ ≤ n) : HankelPartition n where
  piParam := π₁
  zeroPad := n - π₁
  tailBlocks := []
  tail_pos _ h := by simp at h
  head_pos := by omega
  sum_eq := by simp; omega

@[simp]
theorem single_piParam {n : ℕ} (hn : 1 ≤ n) (π₁ : ℕ) (hπ : π₁ ≤ n) :
    (single hn π₁ hπ).piParam = π₁ := rfl

@[simp]
theorem single_zeroPad {n : ℕ} (hn : 1 ≤ n) (π₁ : ℕ) (hπ : π₁ ≤ n) :
    (single hn π₁ hπ).zeroPad = n - π₁ := rfl

@[simp]
theorem single_tailBlocks {n : ℕ} (hn : 1 ≤ n) (π₁ : ℕ) (hπ : π₁ ≤ n) :
    (single hn π₁ hπ).tailBlocks = [] := rfl

/-- Prepend a top-left `ρ₁ × ρ₁` partition `P_top` (with `P_top.zeroPad = 0` and
`1 ≤ P_top.piParam`) to a trailing `(n - ρ₁) × (n - ρ₁)` `(π₁, n - ρ₁ - π₁)` block. -/
def cons {n ρ₁ : ℕ} (hlt : ρ₁ < n) (π₁ : ℕ) (hπ : π₁ ≤ n - ρ₁)
    (Ptop : HankelPartition ρ₁) : HankelPartition n where
  piParam := π₁
  zeroPad := n - ρ₁ - π₁
  tailBlocks := Ptop.tailBlocks ++ [Ptop.piParam + Ptop.zeroPad]
  tail_pos p hp := by
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact Ptop.tail_pos p hp
    · exact Ptop.head_pos
  head_pos := by omega
  sum_eq := by
    have hsum := Ptop.sum_eq
    simp only [List.sum_append, List.sum_singleton]
    omega

@[simp]
theorem cons_piParam {n ρ₁ : ℕ} (hlt : ρ₁ < n) (π₁ : ℕ) (hπ : π₁ ≤ n - ρ₁)
    (Ptop : HankelPartition ρ₁) : (cons hlt π₁ hπ Ptop).piParam = π₁ := rfl

@[simp]
theorem cons_zeroPad {n ρ₁ : ℕ} (hlt : ρ₁ < n) (π₁ : ℕ) (hπ : π₁ ≤ n - ρ₁)
    (Ptop : HankelPartition ρ₁) : (cons hlt π₁ hπ Ptop).zeroPad = n - ρ₁ - π₁ := rfl

@[simp]
theorem cons_tailBlocks {n ρ₁ : ℕ} (hlt : ρ₁ < n) (π₁ : ℕ) (hπ : π₁ ≤ n - ρ₁)
    (Ptop : HankelPartition ρ₁) :
    (cons hlt π₁ hπ Ptop).tailBlocks = Ptop.tailBlocks ++ [Ptop.piParam + Ptop.zeroPad] := rfl

/-- Top-left sub-partition `P_top` obtained by peeling off the last element `p₂` of
`tailBlocks` (`P.tailBlocks = [p_t, …, p₃] ++ [p₂]`, `ρ₁ = L.sum + p₂`). -/
def peelTail {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    HankelPartition P.rhoParam where
  piParam := P.tailBlocks.getLast hne
  zeroPad := 0
  tailBlocks := P.tailBlocks.dropLast
  tail_pos p hp := P.tail_pos p (List.dropLast_subset _ hp)
  head_pos := P.tail_pos _ (List.getLast_mem hne)
  sum_eq := by
    have hsplit := List.dropLast_append_getLast hne
    have hsum : (P.tailBlocks.dropLast ++ [P.tailBlocks.getLast hne]).sum = P.tailBlocks.sum := by
      rw [hsplit]
    simp only [List.sum_append, List.sum_singleton] at hsum
    dsimp [rhoParam]
    omega

@[simp]
theorem peelTail_piParam {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    (P.peelTail hne).piParam = P.tailBlocks.getLast hne := rfl

@[simp]
theorem peelTail_tailBlocks {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    (P.peelTail hne).tailBlocks = P.tailBlocks.dropLast := rfl

theorem peelTail_piParam_pos {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    1 ≤ (P.peelTail hne).piParam :=
  P.tail_pos _ (List.getLast_mem hne)

@[simp]
theorem peelTail_zeroPad {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    (P.peelTail hne).zeroPad = 0 := rfl

theorem peelTail_blockCount {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    (P.peelTail hne).blockCount + 1 = P.blockCount := by
  dsimp [blockCount, peelTail]
  rw [List.length_dropLast]
  have hpos : 0 < P.tailBlocks.length := List.length_pos_of_ne_nil hne
  omega

/-- Injection from `HankelPartition n` into `Fin (n + 1) × Fin (n + 1) × Vector (Fin (n + 1)) n`
(coding `tailBlocks` padded by zeros via `List.map` / `Fin n → Fin (n + 1)`) for `Fintype`. -/
def toTuple {n : ℕ} (P : HankelPartition n) :
    Fin (n + 1) × Fin (n + 1) × (Fin (n + 1)) × (Fin n → Fin (n + 1)) :=
  (⟨P.piParam, by have := P.sum_eq; omega⟩,
   ⟨P.zeroPad, by have := P.sum_eq; omega⟩,
   ⟨P.tailBlocks.length, by
      have := P.tailBlocks_length_le_rhoParam; have := P.rhoParam_lt; omega⟩,
   fun i ↦ if hi : i.1 < P.tailBlocks.length then
     ⟨P.tailBlocks[i.1], by
       have hmem : P.tailBlocks[i.1] ∈ P.tailBlocks := List.getElem_mem hi
       have hle : P.tailBlocks[i.1] ≤ P.tailBlocks.sum := List.le_sum_of_mem hmem
       have := P.sum_eq; omega⟩
   else 0)

theorem toTuple_injective {n : ℕ} : Function.Injective (toTuple (n := n)) := by
  intro P Q h
  have hpi : P.piParam = Q.piParam := by
    have := congrArg (fun x ↦ x.1.1) h
    simpa [toTuple] using this
  have hzp : P.zeroPad = Q.zeroPad := by
    have := congrArg (fun x ↦ x.2.1.1) h
    simpa [toTuple] using this
  have hlen : P.tailBlocks.length = Q.tailBlocks.length := by
    have := congrArg (fun x ↦ x.2.2.1.1) h
    simpa [toTuple] using this
  have hfn : ∀ i : Fin n, (toTuple P).2.2.2 i = (toTuple Q).2.2.2 i :=
    fun i ↦ congrArg (fun x ↦ x.2.2.2 i) h
  have hlist : P.tailBlocks = Q.tailBlocks := by
    refine List.ext_getElem hlen fun i hiP hiQ ↦ ?_
    have hi_n : i < n := by
      have := P.tailBlocks_length_le_rhoParam; have := P.rhoParam_lt; omega
    have hval := congrArg Fin.val (hfn ⟨i, hi_n⟩)
    simpa [toTuple, hiP, hiQ] using hval
  exact HankelPartition.ext hpi hzp hlist

noncomputable instance instFintype {n : ℕ} : Fintype (HankelPartition n) :=
  Fintype.ofInjective (toTuple (n := n)) toTuple_injective

end HankelPartition

end Partitions

/-! ### 2. Inductive Reduced-Matrix Predicate and Structure of `hankelRed` -/

section ReducedPredicate

variable {F : Type*} [Field F]

/-- Inductive predicate characterizing matrices `M : Matrix (Fin n) (Fin n) F` with
`(ρ, π)`-partition `P : HankelPartition n`:
* When `P.tailBlocks = []`, `M = diag(0_{P.zeroPad}, H₁')` where `H₁'` is `0 × 0` if
  `P.piParam = 0` and is a `P.piParam × P.piParam` non-strict lower skew-triangular Hankel matrix
  if `1 ≤ P.piParam`.
* When `P.tailBlocks ≠ []`, `M = diag(M_top, H₁)` where `M_top` has partition `P.peelTail hne`
  and `H₁ = diag(0_{P.zeroPad}, H₁')`. -/
def HasHankelPartition : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) F → HankelPartition n → Prop
  | n, M, P =>
    if hne : P.tailBlocks = [] then
      (∃ (H1' : Matrix (Fin P.piParam) (Fin P.piParam) F),
        (P.piParam = 0 ∨ IsLowerSkewTriangularHankel H1') ∧
        M = finBlockDiag2 (by have := P.sum_eq; rw [hne, List.sum_nil] at this; omega)
          (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1')
    else
      ∃ (Mtop : Matrix (Fin P.rhoParam) (Fin P.rhoParam) F)
        (H1' : Matrix (Fin P.piParam) (Fin P.piParam) F),
        HasHankelPartition Mtop (P.peelTail hne) ∧
        (P.piParam = 0 ∨ IsLowerSkewTriangularHankel H1') ∧
        M = finBlockDiag2 (by
          have := P.sum_eq; dsimp [HankelPartition.rhoParam]; omega) Mtop
          (finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
            (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1')
termination_by n _ _ => n
decreasing_by
  exact P.rhoParam_lt

/-- A square matrix `M` is reduced (`M ∈ ℛ_n(F)`) if it has some `(ρ, π)`-partition. -/
def IsReducedHankel {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ P : HankelPartition n, HasHankelPartition M P

theorem hasHankelPartition_nil_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    {P : HankelPartition n} (hnil : P.tailBlocks = []) :
    HasHankelPartition M P ↔
      ∃ (H1' : Matrix (Fin P.piParam) (Fin P.piParam) F),
        (P.piParam = 0 ∨ IsLowerSkewTriangularHankel H1') ∧
        M = finBlockDiag2 (by have := P.sum_eq; rw [hnil, List.sum_nil] at this; omega)
          (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1' := by
  rw [HasHankelPartition, dite_eq_left hnil]

theorem hasHankelPartition_cons_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    {P : HankelPartition n} (hne : P.tailBlocks ≠ []) :
    HasHankelPartition M P ↔
      ∃ (Mtop : Matrix (Fin P.rhoParam) (Fin P.rhoParam) F)
        (H1' : Matrix (Fin P.piParam) (Fin P.piParam) F),
        HasHankelPartition Mtop (P.peelTail hne) ∧
        (P.piParam = 0 ∨ IsLowerSkewTriangularHankel H1') ∧
        M = finBlockDiag2 (by
          have := P.sum_eq; dsimp [HankelPartition.rhoParam]; omega) Mtop
          (finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
            (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1') := by
  rw [HasHankelPartition, dite_eq_right hne]

private theorem det_zero_matrix_of_zero {m : ℕ} (hm : m = 0) :
    (0 : Matrix (Fin m) (Fin m) F).det = 1 := by
  subst hm; simp

theorem finBlockDiag2_zero_piZero {n m k : ℕ} (hm : m + k = n) (hk : k = 0)
    (H1' : Matrix (Fin k) (Fin k) F) :
    finBlockDiag2 hm (0 : Matrix (Fin m) (Fin m) F) H1' = 0 := by
  subst hk
  ext i j
  rw [finBlockDiag2_apply]
  split_ifs <;> first | rfl | omega

theorem isUnit_finBlockDiag2_of_hasHankelPartition_zeroPad_zero :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n},
      HasHankelPartition M P → P.zeroPad = 0 → IsUnit M
  | n, M, P, hM, hzp => by
    by_cases hnil : P.tailBlocks = []
    · rw [hasHankelPartition_nil_iff hnil] at hM
      obtain ⟨H1', hH1', rfl⟩ := hM
      have hpi : P.piParam ≠ 0 := by have := P.head_pos; omega
      have hskew : IsLowerSkewTriangularHankel H1' := hH1'.resolve_left hpi
      rw [Matrix.isUnit_iff_isUnit_det, det_finBlockDiag2, det_zero_matrix_of_zero hzp, one_mul,
        ← Matrix.isUnit_iff_isUnit_det]
      exact hskew.isUnit
    · rw [hasHankelPartition_cons_iff hnil] at hM
      obtain ⟨Mtop, H1', htop, hH1', rfl⟩ := hM
      have hpi : P.piParam ≠ 0 := by have := P.head_pos; omega
      have hskew : IsLowerSkewTriangularHankel H1' := hH1'.resolve_left hpi
      have htop_unit : IsUnit Mtop :=
        isUnit_finBlockDiag2_of_hasHankelPartition_zeroPad_zero htop (P.peelTail_zeroPad hnil)
      rw [Matrix.isUnit_iff_isUnit_det, det_finBlockDiag2, det_finBlockDiag2,
        det_zero_matrix_of_zero hzp, one_mul]
      exact IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).mp htop_unit)
        ((Matrix.isUnit_iff_isUnit_det _).mp hskew.isUnit)
termination_by n _ _ _ _ => n
decreasing_by
  exact P.rhoParam_lt

/-- Every matrix `M` satisfying `HasHankelPartition M P` has `strictHankelRho M = P.rhoParam`,
`strictHankelPi M = P.piParam`, and `M.rank = P.rankParam`. -/
theorem HasHankelPartition.invariants :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n},
      HasHankelPartition M P →
      strictHankelRho M = P.rhoParam ∧ strictHankelPi M = P.piParam ∧ M.rank = P.rankParam
  | n, M, P, hM => by
    by_cases hnil : P.tailBlocks = []
    · have hrho_P : P.rhoParam = 0 := by dsimp [HankelPartition.rhoParam]; rw [hnil, List.sum_nil]
      rw [hasHankelPartition_nil_iff hnil] at hM
      obtain ⟨H1', hH1', hM_eq⟩ := hM
      rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
      · have hM0 : M = 0 := hM_eq.trans (finBlockDiag2_zero_piZero _ hpi0 H1')
        rw [hM0]
        exact ⟨by simp [hrho_P], by simp [hpi0],
          by simp [HankelPartition.rankParam, hnil, hpi0]⟩
      · have hskew : IsLowerSkewTriangularHankel H1' := hH1'.resolve_left hpi_ne
        have hsum0 : P.zeroPad + P.piParam = n := by
          have := P.sum_eq; rw [hnil, List.sum_nil] at this; omega
        have hM_eq' : M = finBlockDiag2 hsum0 (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1' :=
          hM_eq
        rw [hM_eq']
        have hrho := strictHankelRho_finBlockDiag2_zero_of_isLowerSkewTriangularHankel hsum0 hskew
        have hpi := strictHankelPi_finBlockDiag2_zero_of_isLowerSkewTriangularHankel hsum0 hskew
        have hrank : (finBlockDiag2 hsum0
            (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1').rank = P.piParam := by
          rw [rank_finBlockDiag2, Matrix.rank_zero, zero_add, hskew.rank_eq]
        refine ⟨by simpa [hrho_P] using hrho, hpi, ?_⟩
        simpa [HankelPartition.rankParam, hnil] using hrank
    · rw [hasHankelPartition_cons_iff hnil] at hM
      obtain ⟨Mtop, H1', htop, hH1', rfl⟩ := hM
      have hsum_cons : P.rhoParam + (P.zeroPad + P.piParam) = n := by
        have := P.sum_eq; dsimp [HankelPartition.rhoParam]; omega
      have htop_unit : IsUnit Mtop :=
        isUnit_finBlockDiag2_of_hasHankelPartition_zeroPad_zero htop (P.peelTail_zeroPad hnil)
      have hrho_pos : 0 < P.rhoParam := by
        have h1 : 1 ≤ P.tailBlocks.getLast hnil := P.tail_pos _ (List.getLast_mem hnil)
        have hsplit := List.dropLast_append_getLast hnil
        have hsum : P.tailBlocks.sum = P.tailBlocks.dropLast.sum + P.tailBlocks.getLast hnil := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        dsimp [HankelPartition.rhoParam]; omega
      have hrho_lt : P.rhoParam < n := P.rhoParam_lt
      let tailMat := finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
        (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1'
      have htail_rho : strictHankelRho tailMat = 0 := by
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · have h0 : tailMat = 0 := finBlockDiag2_zero_piZero _ hpi0 H1'
          simp [h0]
        · exact strictHankelRho_finBlockDiag2_zero_of_isLowerSkewTriangularHankel _
            (hH1'.resolve_left hpi_ne)
      have htail_rank : tailMat.rank = P.piParam := by
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · have h0 : tailMat = 0 := finBlockDiag2_zero_piZero _ hpi0 H1'
          simp [h0, hpi0]
        · dsimp [tailMat]
          rw [rank_finBlockDiag2, Matrix.rank_zero, zero_add,
            (hH1'.resolve_left hpi_ne).rank_eq]
      have hrho : strictHankelRho (finBlockDiag2 hsum_cons Mtop tailMat) = P.rhoParam := by
        rw [strictHankelRho_eq_iff hrho_pos hrho_lt]
        refine ⟨?_, fun k hkn hgt ↦ ?_⟩
        · rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le _ (le_refl _)]
          simpa using htop_unit
        · rw [leadingPrincipalSubmatrix_finBlockDiag2_of_ge _ hgt.le hkn.le,
            Matrix.isUnit_iff_isUnit_det,
            det_finBlockDiag2, IsUnit.mul_iff]
          rintro ⟨_, htail_sub⟩
          have hk_sub : k - P.rhoParam < P.zeroPad + P.piParam := by omega
          have hsub_pos : 1 ≤ k - P.rhoParam := by omega
          exact strictHankelRho_eq_zero_iff.mp htail_rho (k - P.rhoParam) hk_sub hsub_pos
            ((Matrix.isUnit_iff_isUnit_det _).mpr htail_sub)
      have hrank : (finBlockDiag2 hsum_cons Mtop tailMat).rank = P.rankParam := by
        rw [rank_finBlockDiag2, Matrix.rank_of_isUnit _ htop_unit, htail_rank, Fintype.card_fin]
        simp [HankelPartition.rankParam, HankelPartition.rhoParam, add_comm]
      have hpi : strictHankelPi (finBlockDiag2 hsum_cons Mtop tailMat) = P.piParam := by
        rw [strictHankelPi_def, hrho, hrank]
        dsimp [HankelPartition.rankParam, HankelPartition.rhoParam]; omega
      exact ⟨hrho, hpi, hrank⟩

private theorem peelTail_eq_of_eq_rho {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (P₁ : HankelPartition r₁) (P₂ : HankelPartition r₂) (h : P₁ = hr ▸ P₂) :
    P₁.tailBlocks = P₂.tailBlocks ∧ P₁.piParam = P₂.piParam := by
  subst hr; cases h; exact ⟨rfl, rfl⟩

/-- Uniqueness of the `(ρ, π)`-partition of a reduced matrix. -/
theorem HasHankelPartition.unique :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P Q : HankelPartition n},
      HasHankelPartition M P → HasHankelPartition M Q → P = Q
  | n, M, P, Q, hP, hQ => by
    have invP := hP.invariants
    have invQ := hQ.invariants
    have hpi : P.piParam = Q.piParam := invP.2.1.symm.trans invQ.2.1
    have hrho : P.rhoParam = Q.rhoParam := invP.1.symm.trans invQ.1
    have hzp : P.zeroPad = Q.zeroPad := by
      have h1 := P.sum_eq; have h2 := Q.sum_eq
      dsimp [HankelPartition.rhoParam] at hrho; omega
    by_cases hnilP : P.tailBlocks = []
    · have hrho0 : Q.rhoParam = 0 := by
        rw [← hrho]; dsimp [HankelPartition.rhoParam]; rw [hnilP]; rfl
      have hnilQ : Q.tailBlocks = [] := by
        by_contra hne
        have h1 : 1 ≤ Q.tailBlocks.getLast hne := Q.tail_pos _ (List.getLast_mem hne)
        have hsplit := List.dropLast_append_getLast hne
        have hsum : Q.tailBlocks.sum = Q.tailBlocks.dropLast.sum + Q.tailBlocks.getLast hne := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        dsimp [HankelPartition.rhoParam] at hrho0; omega
      ext <;> simp [hpi, hzp, hnilP, hnilQ]
    · have hneQ : Q.tailBlocks ≠ [] := by
        intro hnilQ
        have hrho0 : P.rhoParam = 0 := by
          rw [hrho]; dsimp [HankelPartition.rhoParam]; rw [hnilQ]; rfl
        have h1 : 1 ≤ P.tailBlocks.getLast hnilP := P.tail_pos _ (List.getLast_mem hnilP)
        have hsplit := List.dropLast_append_getLast hnilP
        have hsum : P.tailBlocks.sum = P.tailBlocks.dropLast.sum + P.tailBlocks.getLast hnilP := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        dsimp [HankelPartition.rhoParam] at hrho0; omega
      rw [hasHankelPartition_cons_iff hnilP] at hP
      rw [hasHankelPartition_cons_iff hneQ] at hQ
      obtain ⟨MtopP, _, hMtopP, _, hMP⟩ := hP
      obtain ⟨MtopQ, _, hMtopQ, _, hMQ⟩ := hQ
      have hMtop_eq : MtopP = MtopQ.reindex (finCongr hrho.symm) (finCongr hrho.symm) := by
        ext i j
        have hi : i.1 < P.rhoParam := i.isLt
        have hj : j.1 < P.rhoParam := j.isLt
        have hMij := congrFun (congrFun (hMP.symm.trans hMQ) ⟨i.1, by
          have := P.rhoParam_lt; omega⟩) ⟨j.1, by have := P.rhoParam_lt; omega⟩
        simp only [finBlockDiag2_apply, hi, hj, ↓reduceDIte] at hMij
        have hiQ : i.1 < Q.rhoParam := by omega
        have hjQ : j.1 < Q.rhoParam := by omega
        rw [dite_eq_left hiQ, dite_eq_left hjQ] at hMij
        rw [Matrix.reindex_apply, Matrix.submatrix_apply]
        exact hMij
      have hpeel : P.peelTail hnilP = (hrho ▸ Q.peelTail hneQ) := by
        refine HasHankelPartition.unique hMtopP ?_
        have : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (A : Matrix (Fin r₂) (Fin r₂) F)
            (Q' : HankelPartition r₂), HasHankelPartition A Q' →
            HasHankelPartition (A.reindex (finCongr hr.symm) (finCongr hr.symm)) (hr ▸ Q') := by
          intro r₁ r₂ hr A Q' hA; subst hr; simpa using hA
        rw [hMtop_eq]
        exact this hrho MtopQ (Q.peelTail hneQ) hMtopQ
      have hpeel_parts := peelTail_eq_of_eq_rho hrho (P.peelTail hnilP) (Q.peelTail hneQ) hpeel
      have hdrop : P.tailBlocks.dropLast = Q.tailBlocks.dropLast := hpeel_parts.1
      have hlast : P.tailBlocks.getLast hnilP = Q.tailBlocks.getLast hneQ := hpeel_parts.2
      have htail_eq : P.tailBlocks = Q.tailBlocks := by
        rw [← List.dropLast_append_getLast hnilP, ← List.dropLast_append_getLast hneQ, hdrop, hlast]
      exact HankelPartition.ext hpi hzp htail_eq
termination_by n _ _ _ _ _ => n
decreasing_by
  exact P.rhoParam_lt

/-- Every square Hankel matrix `H` has reduced form `hankelRed H` satisfying
`IsReducedHankel (hankelRed H)`. -/
theorem exists_hasHankelPartition_hankelRed :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {H : Matrix (Fin n) (Fin n) F},
      H.IsHankelMatrix → ∃ P : HankelPartition n, HasHankelPartition (hankelRed H) P
  | n, hn, H, hH => by
    rcases eq_or_ne (strictHankelRho H) 0 with hρ0 | hρ_ne
    · rw [hankelRed_of_strictHankelRho_eq_zero hρ0]
      let π₁ := strictHankelPi H
      let P := HankelPartition.single hn π₁ (strictHankelPi_le H)
      refine ⟨P, ?_⟩
      rw [hasHankelPartition_nil_iff (by rfl)]
      rcases eq_or_ne π₁ 0 with hπ0 | hπ_ne
      · have hH0 : H = 0 := (strictHankelPi_eq_zero_iff_of_strictHankelRho_eq_zero hρ0).mp hπ0
        refine ⟨0, Or.inl hπ0, ?_⟩
        rw [hH0]
        symm
        exact finBlockDiag2_zero_piZero _ hπ0 0
      · have hstruct := eq_finBlockDiag2_of_strictHankelRho_eq_zero hn hH hρ0 (by omega)
        have hskew := isLowerSkewTriangularHankel_bottomRight_of_strictHankelRho_eq_zero hn hH hρ0
          (by omega)
        refine ⟨bottomRightSubmatrix π₁ (strictHankelPi_le H) H, Or.inr hskew, ?_⟩
        exact hstruct
    · have hρ_pos : 0 < strictHankelRho H := Nat.pos_of_ne_zero hρ_ne
      let ρ₁ := strictHankelRho H
      have hρ_lt : ρ₁ < n := strictHankelRho_lt hn H
      have hRed := hankelRed_eq_finBlockDiag2 hH hρ_pos
      have hR1 := hankelRed1_structure hH hρ_pos
      let H₁ := bottomRightSubmatrix (n - ρ₁) (Nat.sub_le _ _) (hankelRed1 H)
      have hH₁_h : H₁.IsHankelMatrix := hR1.2.1
      have hH₁_rho : strictHankelRho H₁ = 0 := hR1.2.2.2.1
      have hn1 : 1 ≤ n - ρ₁ := by omega
      have hH₁_pi_le : strictHankelPi H₁ ≤ n - ρ₁ := (strictHankelPi_le H₁)
      have htop_H : (H.leadingPrincipalSubmatrix hρ_lt.le).IsHankelMatrix :=
        isHankelMatrix_leadingPrincipalSubmatrix hρ_lt.le hH
      obtain ⟨Ptop, hPtop⟩ := exists_hasHankelPartition_hankelRed hρ_pos htop_H
      have htop_unit : IsUnit (hankelRed (H.leadingPrincipalSubmatrix hρ_lt.le)) := by
        have hE := isUnit_hankelElim (H.leadingPrincipalSubmatrix hρ_lt.le)
        have hA := isUnit_leadingPrincipalSubmatrix_strictHankelRho hρ_pos
        rw [hankelRed_def]
        exact (hE.mul hA).mul (by
          rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
          exact hE)
      have hPtop_zp : Ptop.zeroPad = 0 := by
        by_contra hzp
        have hzp_pos : 0 < Ptop.zeroPad := Nat.pos_of_ne_zero hzp
        have htop_rk : (hankelRed (H.leadingPrincipalSubmatrix hρ_lt.le)).rank = ρ₁ := by
          simpa using Matrix.rank_of_isUnit _ htop_unit
        have hinv := hPtop.invariants
        have hsum := Ptop.sum_eq
        dsimp [HankelPartition.rankParam] at hinv
        omega
      let P := HankelPartition.cons hρ_lt (strictHankelPi H₁) hH₁_pi_le Ptop
      refine ⟨P, ?_⟩
      have hne : P.tailBlocks ≠ [] := by simp [P, HankelPartition.cons]
      rw [hasHankelPartition_cons_iff hne]
      have hrho_P : P.rhoParam = ρ₁ := by
        dsimp [P, HankelPartition.cons, HankelPartition.rhoParam]
        have := Ptop.sum_eq; simp only [List.sum_append, List.sum_singleton]; omega
      have hpeel_eq : P.peelTail hne = hrho_P ▸ Ptop := by
        have hcast : ∀ {a b : ℕ} (hab : a = b) (Q : HankelPartition b)
            (hpi : (hab ▸ Q).piParam = Q.piParam)
            (hzp : (hab ▸ Q).zeroPad = Q.zeroPad)
            (htail : (hab ▸ Q).tailBlocks = Q.tailBlocks), True := by
          intro _ _ _ _ _ _ _; trivial
        have hpi_eq : (P.peelTail hne).piParam = Ptop.piParam := by
          dsimp [HankelPartition.peelTail, P, HankelPartition.cons]
          rw [List.getLast_concat, hPtop_zp, add_zero]
        have htail_eq : (P.peelTail hne).tailBlocks = Ptop.tailBlocks := by
          dsimp [HankelPartition.peelTail, P, HankelPartition.cons]
          rw [List.dropLast_concat]
        have hzp_eq : (P.peelTail hne).zeroPad = Ptop.zeroPad := by
          rw [HankelPartition.peelTail_zeroPad, hPtop_zp]
        have aux : ∀ {a b : ℕ} (hab : a = b) (A : HankelPartition a) (B : HankelPartition b),
            A.piParam = B.piParam → A.zeroPad = B.zeroPad → A.tailBlocks = B.tailBlocks →
            A = hab ▸ B := by
          intro a b hab A B h1 h2 h3; subst hab; exact HankelPartition.ext h1 h2 h3
        exact aux hrho_P _ _ hpi_eq hzp_eq htail_eq
      let Mtop : Matrix (Fin P.rhoParam) (Fin P.rhoParam) F :=
        (hankelRed (H.leadingPrincipalSubmatrix hρ_lt.le)).reindex
          (finCongr hrho_P.symm) (finCongr hrho_P.symm)
      have hMtop : HasHankelPartition Mtop (P.peelTail hne) := by
        rw [hpeel_eq]
        have haux : ∀ {a b : ℕ} (hab : a = b) (A : Matrix (Fin b) (Fin b) F)
            (Q : HankelPartition b), HasHankelPartition A Q →
            HasHankelPartition (A.reindex (finCongr hab.symm) (finCongr hab.symm)) (hab ▸ Q) := by
          intro a b hab A Q hA; subst hab; simpa using hA
        exact haux hrho_P (hankelRed (H.leadingPrincipalSubmatrix hρ_lt.le)) Ptop hPtop
      have hM_top_block : ∀ (B : Matrix (Fin (n - ρ₁)) (Fin (n - ρ₁)) F)
          (H1' : Matrix (Fin P.piParam) (Fin P.piParam) F)
          (hB : ∀ i j : Fin (n - ρ₁), B i j =
            (finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
              (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1')
              (finCongr (by
                have := P.sum_eq; dsimp [HankelPartition.rhoParam] at hrho_P; omega) i)
              (finCongr (by
                have := P.sum_eq; dsimp [HankelPartition.rhoParam] at hrho_P; omega) j)),
          finBlockDiag2 (Nat.add_sub_of_le hρ_lt.le)
            (hankelRed (H.leadingPrincipalSubmatrix hρ_lt.le)) B =
          finBlockDiag2 (by have := P.sum_eq; dsimp [HankelPartition.rhoParam]; omega) Mtop
            (finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
              (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1') := by
        intro B H1' hB
        ext i j
        rw [finBlockDiag2_apply, finBlockDiag2_apply]
        by_cases hi : i.1 < ρ₁ <;> by_cases hj : j.1 < ρ₁
        · have hi' : i.1 < P.rhoParam := hrho_P ▸ hi
          have hj' : j.1 < P.rhoParam := hrho_P ▸ hj
          rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi', dite_eq_left hj']
          rfl
        · have hi' : i.1 < P.rhoParam := hrho_P ▸ hi
          have hj' : ¬ j.1 < P.rhoParam := hrho_P ▸ hj
          rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi', dite_eq_right hj']
        · have hi' : ¬ i.1 < P.rhoParam := hrho_P ▸ hi
          have hj' : j.1 < P.rhoParam := hrho_P ▸ hj
          rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi', dite_eq_left hj']
        · have hi' : ¬ i.1 < P.rhoParam := hrho_P ▸ hi
          have hj' : ¬ j.1 < P.rhoParam := hrho_P ▸ hj
          rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi', dite_eq_right hj']
          convert hB ⟨i.1 - ρ₁, by omega⟩ ⟨j.1 - ρ₁, by omega⟩ using 2 <;>
            ext <;> simp [hrho_P]
      rcases eq_or_ne (strictHankelPi H₁) 0 with hπ0 | hπ_ne
      · have hH₁0 : H₁ = 0 := (strictHankelPi_eq_zero_iff_of_strictHankelRho_eq_zero hH₁_rho).mp hπ0
        refine ⟨Mtop, 0, hMtop, Or.inl hπ0, ?_⟩
        rw [hRed]
        refine hM_top_block H₁ 0 (fun i j ↦ ?_)
        have hB0 := finBlockDiag2_zero_piZero
          (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
          (show P.piParam = 0 from hπ0) (0 : Matrix (Fin P.piParam) (Fin P.piParam) F)
        rw [hH₁0, hB0]; rfl
      · have hH₁_block :=
          eq_finBlockDiag2_of_strictHankelRho_eq_zero hn1 hH₁_h hH₁_rho (by omega)
        have hH₁_skew :=
          isLowerSkewTriangularHankel_bottomRight_of_strictHankelRho_eq_zero hn1 hH₁_h hH₁_rho
            (by omega)
        refine ⟨Mtop, bottomRightSubmatrix (strictHankelPi H₁) (strictHankelPi_le H₁) H₁,
          hMtop, Or.inr hH₁_skew, ?_⟩
        rw [hRed]
        refine hM_top_block H₁ (bottomRightSubmatrix (strictHankelPi H₁) (strictHankelPi_le H₁) H₁)
          (fun i j ↦ ?_)
        have hzp_eq : P.zeroPad = n - ρ₁ - strictHankelPi H₁ := by
          dsimp [P, HankelPartition.cons]
        have hlen_eq : n - ρ₁ = P.zeroPad + P.piParam := by
          have := P.sum_eq; dsimp [HankelPartition.rhoParam] at hrho_P; omega
        have hrow := congrFun (congrFun hH₁_block i) j
        rw [finBlockDiag2_apply] at hrow
        rw [hrow]
        symm
        erw [finBlockDiag2_apply]
        by_cases hi : i.1 < n - ρ₁ - strictHankelPi H₁ <;>
          by_cases hj : j.1 < n - ρ₁ - strictHankelPi H₁
        · have hi' : (finCongr hlen_eq i).1 < P.zeroPad := by simp [hzp_eq, hi]
          have hj' : (finCongr hlen_eq j).1 < P.zeroPad := by simp [hzp_eq, hj]
          rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi', dite_eq_left hj']; rfl
        · have hi' : (finCongr hlen_eq i).1 < P.zeroPad := by simp [hzp_eq, hi]
          have hj' : ¬ (finCongr hlen_eq j).1 < P.zeroPad := by simp [hzp_eq, hj]
          rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi', dite_eq_right hj']
        · have hi' : ¬ (finCongr hlen_eq i).1 < P.zeroPad := by simp [hzp_eq, hi]
          have hj' : (finCongr hlen_eq j).1 < P.zeroPad := by simp [hzp_eq, hj]
          rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi', dite_eq_left hj']
        · have hi' : ¬ (finCongr hlen_eq i).1 < P.zeroPad := by simp [hzp_eq, hi]
          have hj' : ¬ (finCongr hlen_eq j).1 < P.zeroPad := by simp [hzp_eq, hj]
          rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi', dite_eq_right hj']
          change (bottomRightSubmatrix (strictHankelPi H₁) (strictHankelPi_le H₁) H₁) _ _ =
            (bottomRightSubmatrix (strictHankelPi H₁) (strictHankelPi_le H₁) H₁) _ _
          exact congrArg₂ (bottomRightSubmatrix (strictHankelPi H₁) (strictHankelPi_le H₁) H₁)
            (Fin.ext (by simp [hzp_eq])) (Fin.ext (by simp [hzp_eq]))

theorem isReducedHankel_hankelRed {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) : IsReducedHankel (hankelRed H) :=
  exists_hasHankelPartition_hankelRed hn hH

/-- Every reduced matrix `M` with `HasHankelPartition M P` is symmetric. -/
theorem HasHankelPartition.isSymm :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n},
      HasHankelPartition M P → M.IsSymm
  | n, M, P, hM => by
    by_cases hnil : P.tailBlocks = []
    · rw [hasHankelPartition_nil_iff hnil] at hM
      obtain ⟨H1', hH1', rfl⟩ := hM
      rw [Matrix.IsSymm, transpose_finBlockDiag2, Matrix.transpose_zero]
      congr 1
      rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
      · ext i j; exact Fin.elim0 (Fin.cast hpi0 i)
      · exact (hH1'.resolve_left hpi_ne).isHankel.isSymm.eq
    · rw [hasHankelPartition_cons_iff hnil] at hM
      obtain ⟨Mtop, H1', htop, hH1', rfl⟩ := hM
      rw [Matrix.IsSymm, transpose_finBlockDiag2, transpose_finBlockDiag2, Matrix.transpose_zero]
      have htop_s : Mtopᵀ = Mtop := htop.isSymm.eq
      have hH1'_s : H1'ᵀ = H1' := by
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · ext i j; exact Fin.elim0 (Fin.cast hpi0 i)
        · exact (hH1'.resolve_left hpi_ne).isHankel.isSymm.eq
      rw [htop_s, hH1'_s]
termination_by n _ _ _ => n
decreasing_by
  exact P.rhoParam_lt

private theorem hankelRed_eq_self_aux :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n},
      HasHankelPartition M P → hankelRed M = M
  | 0, M, _, _ => by ext i; exact Fin.elim0 i
  | m + 1, M, P, hM => by
    by_cases hnil : P.tailBlocks = []
    · have hrho0 : strictHankelRho M = 0 := by
        have := hM.invariants.1
        dsimp [HankelPartition.rhoParam] at this
        rwa [hnil, List.sum_nil] at this
      exact hankelRed_of_strictHankelRho_eq_zero hrho0
    · have hinv := hM.invariants
      rw [hasHankelPartition_cons_iff hnil] at hM
      obtain ⟨Mtop, H1', htop, _, rfl⟩ := hM
      set M' := finBlockDiag2 (by have := P.sum_eq; dsimp [HankelPartition.rhoParam]; omega :
        P.rhoParam + (P.zeroPad + P.piParam) = m + 1) Mtop
        (finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
          (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1')
      have hrho_eq : strictHankelRho M' = P.rhoParam := hinv.1
      have hrho_pos : 0 < P.rhoParam := by
        have h1 : 1 ≤ P.tailBlocks.getLast hnil := P.tail_pos _ (List.getLast_mem hnil)
        have hsplit := List.dropLast_append_getLast hnil
        have hsum : P.tailBlocks.sum = P.tailBlocks.dropLast.sum + P.tailBlocks.getLast hnil := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        dsimp [HankelPartition.rhoParam]; omega
      have hE1 : hankelElim1 M' = 1 := by
        have hρ_ne : strictHankelRho M' ≠ 0 := by omega
        rw [hankelElim1_def, dite_eq_right (fun h ↦ absurd h hρ_ne)]
        ext i k
        rw [Matrix.of_apply]
        by_cases hik : i = k
        · rw [ite_eq_left hik, hik, Matrix.one_apply_eq]
        · rw [ite_eq_right hik, Matrix.one_apply_ne hik]
          by_cases hband : strictHankelRho M' ≤ i.1 ∧ i.1 - strictHankelRho M' ≤ k.1 ∧
              k.1 < i.1
          · rw [dite_eq_left hband]
            have hseq : ∀ j : Fin P.rhoParam, hankelSeq M' (P.rhoParam + j.1) = 0 := by
              intro j
              have hρ_le_m : P.rhoParam ≤ m := by have := P.rhoParam_lt; omega
              have hlt : P.rhoParam + j.1 < (m + 1) + (m + 1) - 1 := by omega
              have h1 : 0 < m + 1 := Nat.succ_pos m
              simp only [hankelSeq_def, h1, hlt, ↓reduceDIte]
              by_cases h2 : P.rhoParam + j.1 < m + 1
              · rw [dite_eq_left h2]
                change (finBlockDiag2 _ Mtop _) ⟨0, h1⟩ ⟨P.rhoParam + j.1, h2⟩ = 0
                have hj_ge : ¬ P.rhoParam + j.1 < P.rhoParam := by omega
                rw [finBlockDiag2_apply, dite_eq_left hrho_pos, dite_eq_right hj_ge]
              · rw [dite_eq_right h2]
                change (finBlockDiag2 _ Mtop _) ⟨P.rhoParam + j.1 - m, by omega⟩
                  ⟨m, by omega⟩ = 0
                have ha_lt : (⟨P.rhoParam + j.1 - m, by omega⟩ : Fin (m + 1)).1 < P.rhoParam := by
                  change P.rhoParam + j.1 - m < P.rhoParam; omega
                have hb_ge : ¬ (⟨m, by omega⟩ : Fin (m + 1)).1 < P.rhoParam := by
                  change ¬ m < P.rhoParam; omega
                rw [finBlockDiag2_apply, dite_eq_left ha_lt, dite_eq_right hb_ge]
            have hvec0 : ∀ u : Fin (strictHankelRho M'), hankelElimVec M' u = 0 := by
              intro u
              have haux : ∀ {r : ℕ} (hr : r ≤ m + 1) (heq : r = P.rhoParam),
                  (M'.leadingPrincipalSubmatrix hr)⁻¹ *ᵥ
                    (fun j : Fin r ↦ hankelSeq M' (r + j.1)) = 0 := by
                intro r hr heq; subst heq
                have hseq0 : (fun j : Fin P.rhoParam ↦ hankelSeq M' (P.rhoParam + j.1)) = 0 :=
                  funext hseq
                rw [hseq0, Matrix.mulVec_zero]
              have hz := haux (strictHankelRho_le M') hrho_eq
              exact congrFun hz u
            rw [hvec0, neg_zero]
          · rw [dite_eq_right hband]
      have hlt_n : strictHankelRho M' < m + 1 := strictHankelRho_lt (Nat.succ_pos m) M'
      have hE : hankelElim M' =
          finBlockDiag2 (Nat.add_sub_of_le hlt_n.le)
            (hankelElim (M'.leadingPrincipalSubmatrix hlt_n.le)) 1 := by
        rw [hankelElim_succ_def, dite_eq_right (fun h ↦ absurd h (by omega)), hE1, mul_one]
      have hred_top : hankelRed (M'.leadingPrincipalSubmatrix hlt_n.le) =
          M'.leadingPrincipalSubmatrix hlt_n.le := by
        have haux : ∀ {r : ℕ} (hr : r ≤ m + 1) (heq : r = P.rhoParam),
            hankelRed (M'.leadingPrincipalSubmatrix hr) = M'.leadingPrincipalSubmatrix hr := by
          intro r hr heq; subst heq
          have hlead : M'.leadingPrincipalSubmatrix hr = Mtop := by
            ext a b
            rw [Matrix.leadingPrincipalSubmatrix_apply]
            change (finBlockDiag2 _ Mtop _) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = Mtop a b
            rw [finBlockDiag2_apply, dite_eq_left a.2, dite_eq_left b.2]
          rw [hlead]
          exact hankelRed_eq_self_aux htop
        exact haux hlt_n.le hrho_eq
      have hM'_split : M' = finBlockDiag2 (Nat.add_sub_of_le hlt_n.le)
          (M'.leadingPrincipalSubmatrix hlt_n.le)
          (bottomRightSubmatrix (m + 1 - strictHankelRho M') (Nat.sub_le _ _) M') := by
        have haux : ∀ {r : ℕ} (hr : r ≤ m + 1) (heq : r = P.rhoParam),
            M' = finBlockDiag2 (Nat.add_sub_of_le hr) (M'.leadingPrincipalSubmatrix hr)
              (bottomRightSubmatrix (m + 1 - r) (Nat.sub_le _ _) M') := by
          intro r hr heq; subst heq
          ext a b
          rw [finBlockDiag2_apply]
          by_cases ha : a.1 < P.rhoParam <;> by_cases hb : b.1 < P.rhoParam
          · rw [dite_eq_left ha, dite_eq_left hb]; rfl
          · rw [dite_eq_left ha, dite_eq_right hb]
            change (finBlockDiag2 _ Mtop _) a b = 0
            rw [finBlockDiag2_apply, dite_eq_left ha, dite_eq_right hb]
          · rw [dite_eq_right ha, dite_eq_left hb]
            change (finBlockDiag2 _ Mtop _) a b = 0
            rw [finBlockDiag2_apply, dite_eq_right ha, dite_eq_left hb]
          · rw [dite_eq_right ha, dite_eq_right hb, bottomRightSubmatrix_apply]
            congr 1 <;> ext <;> simp <;> omega
        exact haux hlt_n.le hrho_eq
      rw [hankelRed_def, hE, transpose_finBlockDiag2, Matrix.transpose_one]
      conv_lhs =>
        congr
        · congr
          · skip
          · rw [hM'_split]
        · skip
      rw [finBlockDiag2_mul, one_mul]
      conv_lhs => rw [finBlockDiag2_mul, mul_one]
      rw [← hankelRed_def, hred_top, ← hM'_split]
termination_by n _ _ _ => n
decreasing_by
  exact P.rhoParam_lt

theorem HasHankelPartition.hankelRed_eq_self {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    {P : HankelPartition n} (hM : HasHankelPartition M P) : hankelRed M = M :=
  hankelRed_eq_self_aux hM

/-- The canonical `(ρ, π)`-partition `Part(H)` of a square Hankel matrix `H` (`1 ≤ n`). -/
noncomputable def hankelPartition {n : ℕ} (hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) F)
    (hH : H.IsHankelMatrix) : HankelPartition n :=
  Classical.choose (exists_hasHankelPartition_hankelRed hn hH)

theorem hasHankelPartition_hankelRed {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) : HasHankelPartition (hankelRed H) (hankelPartition hn H hH) :=
  Classical.choose_spec (exists_hasHankelPartition_hankelRed hn hH)

theorem hankelPartition_eq_of_hasHankelPartition {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) F} (hH : H.IsHankelMatrix) {P : HankelPartition n}
    (hP : HasHankelPartition (hankelRed H) P) : hankelPartition hn H hH = P :=
  (hasHankelPartition_hankelRed hn hH).unique hP

theorem strictHankelRho_hankelPartition {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) : (hankelPartition hn H hH).rhoParam = strictHankelRho H := by
  have hinv := (hasHankelPartition_hankelRed hn hH).invariants
  have hcongr := strictHankelRho_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim H) H
  rw [← hankelRed_def] at hcongr
  omega

theorem strictHankelPi_hankelPartition {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) : (hankelPartition hn H hH).piParam = strictHankelPi H := by
  have hinv := (hasHankelPartition_hankelRed hn hH).invariants
  have hcongr := strictHankelPi_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim H) H
  rw [← hankelRed_def] at hcongr
  omega

theorem rank_hankelPartition {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) : (hankelPartition hn H hH).rankParam = H.rank := by
  have hinv := (hasHankelPartition_hankelRed hn hH).invariants
  have hcongr := rank_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim H) H
  rw [← hankelRed_def] at hcongr
  omega

end ReducedPredicate

end Papers.arxiv_2204_04459
