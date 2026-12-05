module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Spin Configuration Space, Kronecker Products, Local/Bond Operators, and Product Kets

Finite-lattice spin configuration spaces, binary lexicographic basis equivalences matching iterated
Kronecker products, spin flip and swap maps, local and bond matrix embeddings, and rank-1 product
ket action formulas (`arXiv:2211.02844v1`, Section 2.1 and Section 2.3.1).

## Main declarations

- **Lattice and configurations**: `Papers.arxiv_2211_02844.SpinConfig`,
  `Papers.arxiv_2211_02844.latticeLen`, `Papers.arxiv_2211_02844.two_le_latticeLen_of_lt`,
  `Papers.arxiv_2211_02844.latticeLen_coe_int`, `Papers.arxiv_2211_02844.latticeOrderIso`,
  `Papers.arxiv_2211_02844.boolToFin2`, `Papers.arxiv_2211_02844.pairToFin4`,
  `Papers.arxiv_2211_02844.configToFin`, `Papers.arxiv_2211_02844.configToFin_val`,
  `Papers.arxiv_2211_02844.etaFlip`, `Papers.arxiv_2211_02844.etaSwap`.
- **Kronecker products, local/bond operators, and product kets**:
  `Papers.arxiv_2211_02844.kronMul`, `Papers.arxiv_2211_02844.kronMul_apply`,
  `Papers.arxiv_2211_02844.kronSiteMat`, `Papers.arxiv_2211_02844.kronBondMat`,
  `Papers.arxiv_2211_02844.localOp`, `Papers.arxiv_2211_02844.bondOp`,
  `Papers.arxiv_2211_02844.localOp_one`, `Papers.arxiv_2211_02844.localOp_add`,
  `Papers.arxiv_2211_02844.localOp_neg`, `Papers.arxiv_2211_02844.localOp_sub`,
  `Papers.arxiv_2211_02844.localOp_smul`, `Papers.arxiv_2211_02844.localOp_transpose`,
  `Papers.arxiv_2211_02844.localOp_mul`, `Papers.arxiv_2211_02844.localOp_comm_of_ne`,
  `Papers.arxiv_2211_02844.bondOp_add`, `Papers.arxiv_2211_02844.bondOp_neg`,
  `Papers.arxiv_2211_02844.bondOp_smul`, `Papers.arxiv_2211_02844.bondOp_transpose`,
  `Papers.arxiv_2211_02844.bondOp_mul`, `Papers.arxiv_2211_02844.ketProd`,
  `Papers.arxiv_2211_02844.pairKet`, `Papers.arxiv_2211_02844.ketProd_update_add`,
  `Papers.arxiv_2211_02844.ketProd_update_smul`, `Papers.arxiv_2211_02844.sum_ketProd`,
  `Papers.arxiv_2211_02844.localOp_mulVec_ketProd`,
  `Papers.arxiv_2211_02844.bondOp_mulVec_ketProd_apply`,
  `Papers.arxiv_2211_02844.bondOp_mulVec_ketProd_of_eq`,
  `Papers.arxiv_2211_02844.reindex_configToFin_localOp`,
  `Papers.arxiv_2211_02844.reindex_configToFin_bondOp`.

## Source correspondence

`main.tex`:
- `\label{Def:Kronecker}` (ll. 430–461): `Papers.arxiv_2211_02844.kronMul`,
  `Papers.arxiv_2211_02844.kronSiteMat`, `Papers.arxiv_2211_02844.kronBondMat`,
  `Papers.arxiv_2211_02844.localOp`, `Papers.arxiv_2211_02844.bondOp`.
- `\label{etaflipdef}`, `\label{etaswapdef}` (ll. 705–718): `Papers.arxiv_2211_02844.etaFlip`,
  `Papers.arxiv_2211_02844.etaSwap`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix
open scoped Kronecker Matrix

/-! ### 1. Lattice indexing and spin configurations -/

section LatticeAndConfig

/-- Spin configuration on a lattice of `L` sites (`false = 0`, `true = 1`). -/
abbrev SpinConfig (L : ℕ) : Type := Fin L → Bool

/-- Lattice size `L = (L_+ - L_- + 1).toNat` for integer endpoints `L_- < L_+`. -/
def latticeLen (Lm Lp : ℤ) : ℕ := (Lp - Lm + 1).toNat

/-- Definitional expansion of `Papers.arxiv_2211_02844.latticeLen`. -/
lemma latticeLen_def (Lm Lp : ℤ) : latticeLen Lm Lp = (Lp - Lm + 1).toNat := rfl

/-- Integer lattice inequalities `Lm < Lp` force `2 ≤ latticeLen Lm Lp`. -/
theorem two_le_latticeLen_of_lt {Lm Lp : ℤ} (hL : Lm < Lp) : 2 ≤ latticeLen Lm Lp := by
  rw [latticeLen_def]
  omega

/-- Integer lattice size satisfies `(latticeLen Lm Lp : ℤ) = Lp - Lm + 1` when `Lm < Lp`. -/
theorem latticeLen_coe_int {Lm Lp : ℤ} (hL : Lm < Lp) :
    (latticeLen Lm Lp : ℤ) = Lp - Lm + 1 := by
  rw [latticeLen_def]
  omega

/-- Canonical order isomorphism `Fin (latticeLen Lm Lp) ≃o Set.Icc Lm Lp` identifying
`k : Fin L` with `Lm + k ∈ Λ_L`. -/
def latticeOrderIso {Lm Lp : ℤ} (hL : Lm < Lp) :
    Fin (latticeLen Lm Lp) ≃o Set.Icc Lm Lp where
  toFun k := ⟨Lm + k.val, by
    have hk : k.val < (Lp - Lm + 1).toNat := k.isLt
    constructor <;> omega⟩
  invFun x := ⟨(x.1 - Lm).toNat, by
    have hx : Lm ≤ x.1 ∧ x.1 ≤ Lp := x.2
    rw [latticeLen_def]
    omega⟩
  left_inv k := by ext; simp
  right_inv x := by
    ext
    have hx : Lm ≤ x.1 ∧ x.1 ≤ Lp := x.2
    simp only
    omega
  map_rel_iff' {a b} := by
    change Lm + (a.val : ℤ) ≤ Lm + (b.val : ℤ) ↔ a ≤ b
    rw [Fin.le_def]
    omega

/-- Evaluation of `Papers.arxiv_2211_02844.latticeOrderIso`. -/
@[simp]
lemma latticeOrderIso_apply_val {Lm Lp : ℤ} (hL : Lm < Lp) (k : Fin (latticeLen Lm Lp)) :
    ((latticeOrderIso hL k : Set.Icc Lm Lp) : ℤ) = Lm + k.val := rfl

/-- Boolean spin index equivalence `Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit value of `Papers.arxiv_2211_02844.boolToFin2` on `false`. -/
@[simp] lemma boolToFin2_false : boolToFin2 false = 0 := rfl

/-- Explicit value of `Papers.arxiv_2211_02844.boolToFin2` on `true`. -/
@[simp] lemma boolToFin2_true : boolToFin2 true = 1 := rfl

/-- Inverse of `Papers.arxiv_2211_02844.boolToFin2` on `0`. -/
@[simp] lemma boolToFin2_symm_zero : boolToFin2.symm 0 = false := rfl

/-- Inverse of `Papers.arxiv_2211_02844.boolToFin2` on `1`. -/
@[simp] lemma boolToFin2_symm_one : boolToFin2.symm 1 = true := rfl

/-- Two-site spin pair index equivalence `Bool × Bool ≃ Fin 4` in lexicographic order
`(00, 01, 10, 11)`. -/
def pairToFin4 : Bool × Bool ≃ Fin 4 :=
  (boolToFin2.prodCongr boolToFin2).trans finProdFinEquiv

/-- Explicit value of `Papers.arxiv_2211_02844.pairToFin4` on `(false, false)`. -/
@[simp] lemma pairToFin4_ff : pairToFin4 (false, false) = 0 := rfl
/-- Explicit value of `Papers.arxiv_2211_02844.pairToFin4` on `(false, true)`. -/
@[simp] lemma pairToFin4_ft : pairToFin4 (false, true) = 1 := rfl
/-- Explicit value of `Papers.arxiv_2211_02844.pairToFin4` on `(true, false)`. -/
@[simp] lemma pairToFin4_tf : pairToFin4 (true, false) = 2 := rfl
/-- Explicit value of `Papers.arxiv_2211_02844.pairToFin4` on `(true, true)`. -/
@[simp] lemma pairToFin4_tt : pairToFin4 (true, true) = 3 := rfl

/-- Lexicographic basis equivalence `SpinConfig L ≃ Fin (2 ^ L)` with site `0` as MSB, matching
left-to-right iterated Kronecker products. -/
def configToFin : ∀ L : ℕ, SpinConfig L ≃ Fin (2 ^ L)
  | 0 =>
      { toFun := fun _ ↦ 0
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun η ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun x ↦ Fin.ext (by omega) }
  | n + 1 =>
      let headTail : SpinConfig (n + 1) ≃ Bool × SpinConfig n :=
        { toFun := fun η ↦ (η 0, fun i ↦ η i.succ)
          invFun := fun p ↦ Fin.cases p.1 p.2
          left_inv := fun η ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun p ↦ Prod.ext rfl rfl }
      (headTail.trans (boolToFin2.prodCongr (configToFin n))).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ'])))

/-- Explicit value formula `(configToFin L η).val` in binary weights with site `0` as MSB. -/
theorem configToFin_val : ∀ (L : ℕ) (η : SpinConfig L),
    (configToFin L η).val =
      ∑ i : Fin L, (if η i then 1 else 0) * 2 ^ (L - 1 - i.val) := by
  intro L
  induction L with
  | zero => intro η; simp [configToFin]
  | succ n ih =>
      intro η
      have heval : (configToFin (n + 1) η).val =
          (configToFin n (fun i ↦ η i.succ)).val + 2 ^ n * (boolToFin2 (η 0)).val := rfl
      rw [heval, ih (fun i ↦ η i.succ), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
      have hsub : ∀ i : Fin n, n - (i.val + 1) = n - 1 - i.val := fun _ ↦ by omega
      simp_rw [hsub]
      cases η 0 <;> simp [add_comm]

/-- Single-site spin flip `η^k` at site `k` (`\eref{etaflipdef}`). -/
def etaFlip {L : ℕ} (k : Fin L) (η : SpinConfig L) : SpinConfig L :=
  fun i ↦ if i = k then !η k else η i

/-- Evaluation of `Papers.arxiv_2211_02844.etaFlip` at the flipped site. -/
@[simp]
lemma etaFlip_apply_self {L : ℕ} (k : Fin L) (η : SpinConfig L) : etaFlip k η k = !η k := by
  simp [etaFlip]

/-- Evaluation of `Papers.arxiv_2211_02844.etaFlip` away from the flipped site. -/
@[simp]
lemma etaFlip_apply_ne {L : ℕ} {k i : Fin L} (hik : i ≠ k) (η : SpinConfig L) :
    etaFlip k η i = η i := by
  simp [etaFlip, hik]

/-- `Papers.arxiv_2211_02844.etaFlip k` is an involution. -/
@[simp]
lemma etaFlip_etaFlip {L : ℕ} (k : Fin L) (η : SpinConfig L) :
    etaFlip k (etaFlip k η) = η := by
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

/-- Flipping a site always produces a distinct configuration. -/
theorem etaFlip_ne_self {L : ℕ} (k : Fin L) (η : SpinConfig L) : etaFlip k η ≠ η := by
  intro h
  have hk := congr_fun h k
  simp at hk

/-- Nearest-neighbor spin swap `η^{k, k+1}` (`\eref{etaswapdef}`). -/
def etaSwap {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) : SpinConfig L :=
  fun i ↦ if i = k then η ⟨k.val + 1, hk⟩ else if i = ⟨k.val + 1, hk⟩ then η k else η i

/-- Evaluation of `Papers.arxiv_2211_02844.etaSwap` at the left bond site. -/
@[simp]
lemma etaSwap_apply_left {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) :
    etaSwap k hk η k = η ⟨k.val + 1, hk⟩ := by
  simp [etaSwap]

/-- Evaluation of `Papers.arxiv_2211_02844.etaSwap` at the right bond site. -/
@[simp]
lemma etaSwap_apply_right {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) :
    etaSwap k hk η ⟨k.val + 1, hk⟩ = η k := by
  have hne : (⟨k.val + 1, hk⟩ : Fin L) ≠ k := Fin.ne_of_gt (Nat.lt_succ_self k.val)
  simp [etaSwap, hne]

/-- Evaluation of `Papers.arxiv_2211_02844.etaSwap` outside `{k, k+1}`. -/
@[simp]
lemma etaSwap_apply_ne {L : ℕ} {k i : Fin L} (hk : k.val + 1 < L)
    (hi1 : i ≠ k) (hi2 : i ≠ ⟨k.val + 1, hk⟩) (η : SpinConfig L) :
    etaSwap k hk η i = η i := by
  simp [etaSwap, hi1, hi2]

/-- `Papers.arxiv_2211_02844.etaSwap k hk` is an involution. -/
@[simp]
lemma etaSwap_etaSwap {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) :
    etaSwap k hk (etaSwap k hk η) = η := by
  ext i
  by_cases hi1 : i = k
  · subst hi1; simp
  · by_cases hi2 : i = ⟨k.val + 1, hk⟩
    · subst hi2; simp
    · simp [hi1, hi2]

/-- Swapping bond `(k, k+1)` changes `η` if and only if `η k ≠ η (k+1)`. -/
theorem etaSwap_ne_self_iff {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) :
    etaSwap k hk η ≠ η ↔ η k ≠ η ⟨k.val + 1, hk⟩ := by
  constructor
  · intro hne heq
    apply hne
    ext i
    by_cases hi1 : i = k
    · subst hi1; simp [heq]
    · by_cases hi2 : i = ⟨k.val + 1, hk⟩
      · subst hi2; simp [heq]
      · simp [hi1, hi2]
  · intro hne heq
    have hk0 := congr_fun heq k
    rw [etaSwap_apply_left] at hk0
    exact hne hk0.symm

end LatticeAndConfig

/-! ### 2. Kronecker products, local and bond operators, and rank-1 product kets -/

section KroneckerAndLocalOps

variable {R : Type*}

/-- Finite-matrix Kronecker product matching `\eref{Kronecker}` (`Def:Kronecker`) with explicit
`Fin (mA * mB) × Fin (nA * nB)` dimensions. -/
def kronMul {mA nA mB nB : ℕ} [Mul R]
    (A : Matrix (Fin mA) (Fin nA) R) (B : Matrix (Fin mB) (Fin nB) R) :
    Matrix (Fin (mA * mB)) (Fin (nA * nB)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

/-- Entry formula for `Papers.arxiv_2211_02844.kronMul` matching `\eref{Kronecker}`:
`C_{(i * m_B + k), (j * n_B + l)} = A_{i j} * B_{k l}`. -/
theorem kronMul_apply {mA nA mB nB : ℕ} [Mul R]
    (A : Matrix (Fin mA) (Fin nA) R) (B : Matrix (Fin mB) (Fin nB) R)
    (i : Fin mA) (k : Fin mB) (j : Fin nA) (l : Fin nB) :
    kronMul A B (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = A i j * B k l := by
  simp [kronMul]

/-- Exponentiation split helper `2 ^ k * (2 * 2 ^ (L - 1 - k)) = 2 ^ L`. -/
lemma two_pow_split_site {L : ℕ} (k : Fin L) :
    2 ^ k.val * (2 * 2 ^ (L - 1 - k.val)) = 2 ^ L := by
  have hk := k.isLt
  rw [← pow_succ', ← pow_add]
  congr 1
  omega

/-- Exponentiation split helper `2 ^ k * (4 * 2 ^ (L - 2 - k)) = 2 ^ L`. -/
lemma two_pow_split_bond {L : ℕ} {k : Fin L} (hk : k.val + 1 < L) :
    2 ^ k.val * (4 * 2 ^ (L - 2 - k.val)) = 2 ^ L := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Explicit Kronecker local operator `1^{⊗ k} ⊗ A ⊗ 1^{⊗ (L - 1 - k)}` on `Fin (2 ^ L)`. -/
def kronSiteMat {L : ℕ} [MulZeroOneClass R] (k : Fin L) (A : Matrix Bool Bool R) :
    Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) R :=
  let A2 : Matrix (Fin 2) (Fin 2) R := Matrix.reindex boolToFin2 boolToFin2 A
  let mid : Matrix (Fin (2 * 2 ^ (L - 1 - k.val))) (Fin (2 * 2 ^ (L - 1 - k.val))) R :=
    kronMul A2 (1 : Matrix (Fin (2 ^ (L - 1 - k.val))) (Fin (2 ^ (L - 1 - k.val))) R)
  let raw : Matrix (Fin (2 ^ k.val * (2 * 2 ^ (L - 1 - k.val))))
      (Fin (2 ^ k.val * (2 * 2 ^ (L - 1 - k.val)))) R :=
    kronMul (1 : Matrix (Fin (2 ^ k.val)) (Fin (2 ^ k.val)) R) mid
  Matrix.reindex (finCongr (two_pow_split_site k)) (finCongr (two_pow_split_site k)) raw

/-- Explicit Kronecker bond operator `1^{⊗ k} ⊗ B ⊗ 1^{⊗ (L - 2 - k)}` on `Fin (2 ^ L)`. -/
def kronBondMat {L : ℕ} [MulZeroOneClass R] (k : Fin L) (hk : k.val + 1 < L)
    (B : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) R :=
  let B4 : Matrix (Fin 4) (Fin 4) R := Matrix.reindex pairToFin4 pairToFin4 B
  let mid : Matrix (Fin (4 * 2 ^ (L - 2 - k.val))) (Fin (4 * 2 ^ (L - 2 - k.val))) R :=
    kronMul B4 (1 : Matrix (Fin (2 ^ (L - 2 - k.val))) (Fin (2 ^ (L - 2 - k.val))) R)
  let raw : Matrix (Fin (2 ^ k.val * (4 * 2 ^ (L - 2 - k.val))))
      (Fin (2 ^ k.val * (4 * 2 ^ (L - 2 - k.val)))) R :=
    kronMul (1 : Matrix (Fin (2 ^ k.val)) (Fin (2 ^ k.val)) R) mid
  Matrix.reindex (finCongr (two_pow_split_bond hk)) (finCongr (two_pow_split_bond hk)) raw

/-- Local operator acting on site `k` of `SpinConfig L`. -/
def localOp {L : ℕ} [Zero R] (k : Fin L) (A : Matrix Bool Bool R) :
    Matrix (SpinConfig L) (SpinConfig L) R :=
  Matrix.of fun η η' ↦ if ∀ j : Fin L, j ≠ k → η j = η' j then A (η k) (η' k) else 0

/-- Definitional expansion of `Papers.arxiv_2211_02844.localOp`. -/
lemma localOp_apply {L : ℕ} [Zero R] (k : Fin L) (A : Matrix Bool Bool R) (η η' : SpinConfig L) :
    localOp k A η η' = if ∀ j : Fin L, j ≠ k → η j = η' j then A (η k) (η' k) else 0 := rfl

/-- Bond operator acting on sites `(k, k+1)` of `SpinConfig L`. -/
def bondOp {L : ℕ} [Zero R] (k : Fin L) (hk : k.val + 1 < L)
    (B : Matrix (Bool × Bool) (Bool × Bool) R) : Matrix (SpinConfig L) (SpinConfig L) R :=
  Matrix.of fun η η' ↦
    if ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j then
      B (η k, η ⟨k.val + 1, hk⟩) (η' k, η' ⟨k.val + 1, hk⟩)
    else 0

/-- Definitional expansion of `Papers.arxiv_2211_02844.bondOp`. -/
lemma bondOp_apply {L : ℕ} [Zero R] (k : Fin L) (hk : k.val + 1 < L)
    (B : Matrix (Bool × Bool) (Bool × Bool) R) (η η' : SpinConfig L) :
    bondOp k hk B η η' =
      if ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j then
        B (η k, η ⟨k.val + 1, hk⟩) (η' k, η' ⟨k.val + 1, hk⟩)
      else 0 := rfl

/-- Identity local operator equals `1` on `SpinConfig L`. -/
@[simp]
theorem localOp_one {L : ℕ} [Zero R] [One R] (k : Fin L) :
    localOp k (1 : Matrix Bool Bool R) = 1 := by
  ext η η'
  by_cases he : η = η'
  · subst he; simp [localOp_apply]
  · rw [Matrix.one_apply_ne he, localOp_apply]
    by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
    · rw [ite_eq_left h]
      have hne : η k ≠ η' k := fun h0 ↦ he (funext fun j ↦ by
        by_cases hj : j = k
        · subst hj; exact h0
        · exact h j hj)
      exact Matrix.one_apply_ne hne
    · rw [ite_eq_right h]

/-- Additivity of `Papers.arxiv_2211_02844.localOp`. -/
theorem localOp_add {L : ℕ} [AddZeroClass R] (k : Fin L) (A B : Matrix Bool Bool R) :
    localOp k (A + B) = localOp k A + localOp k B := by
  ext η η'
  simp only [localOp_apply, Matrix.add_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_add]

/-- Negation of `Papers.arxiv_2211_02844.localOp`. -/
theorem localOp_neg {L : ℕ} [AddGroup R] (k : Fin L) (A : Matrix Bool Bool R) :
    localOp k (-A) = -localOp k A := by
  ext η η'
  simp only [localOp_apply, Matrix.neg_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, neg_zero]

/-- Subtraction of `Papers.arxiv_2211_02844.localOp`. -/
theorem localOp_sub {L : ℕ} [AddGroup R] (k : Fin L) (A B : Matrix Bool Bool R) :
    localOp k (A - B) = localOp k A - localOp k B := by
  rw [sub_eq_add_neg, localOp_add, localOp_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `Papers.arxiv_2211_02844.localOp`. -/
theorem localOp_smul {L : ℕ} {S : Type*} [Monoid S] [AddMonoid R] [DistribMulAction S R]
    (k : Fin L) (c : S) (A : Matrix Bool Bool R) :
    localOp k (c • A) = c • localOp k A := by
  ext η η'
  simp only [localOp_apply, Matrix.smul_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]

/-- Transposition of `Papers.arxiv_2211_02844.localOp`. -/
theorem localOp_transpose {L : ℕ} [Zero R] (k : Fin L) (A : Matrix Bool Bool R) :
    (localOp k A)ᵀ = localOp k Aᵀ := by
  ext η η'
  simp only [Matrix.transpose_apply, localOp_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · have h' : ∀ j : Fin L, j ≠ k → η' j = η j := fun j hj ↦ (h j hj).symm
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ∀ j : Fin L, j ≠ k → η' j = η j := fun h0 ↦ h fun j hj ↦ (h0 j hj).symm
    rw [ite_eq_right h', ite_eq_right h]

/-- Additivity of `Papers.arxiv_2211_02844.bondOp`. -/
theorem bondOp_add {L : ℕ} [AddZeroClass R] (k : Fin L) (hk : k.val + 1 < L)
    (A B : Matrix (Bool × Bool) (Bool × Bool) R) :
    bondOp k hk (A + B) = bondOp k hk A + bondOp k hk B := by
  ext η η'
  simp only [bondOp_apply, Matrix.add_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_add]

/-- Negation of `Papers.arxiv_2211_02844.bondOp`. -/
theorem bondOp_neg {L : ℕ} [AddGroup R] (k : Fin L) (hk : k.val + 1 < L)
    (A : Matrix (Bool × Bool) (Bool × Bool) R) :
    bondOp k hk (-A) = -bondOp k hk A := by
  ext η η'
  simp only [bondOp_apply, Matrix.neg_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, neg_zero]

/-- Scalar homogeneity of `Papers.arxiv_2211_02844.bondOp`. -/
theorem bondOp_smul {L : ℕ} {S : Type*} [Monoid S] [AddMonoid R] [DistribMulAction S R]
    (k : Fin L) (hk : k.val + 1 < L) (c : S) (A : Matrix (Bool × Bool) (Bool × Bool) R) :
    bondOp k hk (c • A) = c • bondOp k hk A := by
  ext η η'
  simp only [bondOp_apply, Matrix.smul_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]

/-- Transposition of `Papers.arxiv_2211_02844.bondOp`. -/
theorem bondOp_transpose {L : ℕ} [Zero R] (k : Fin L) (hk : k.val + 1 < L)
    (A : Matrix (Bool × Bool) (Bool × Bool) R) :
    (bondOp k hk A)ᵀ = bondOp k hk Aᵀ := by
  ext η η'
  simp only [Matrix.transpose_apply, bondOp_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · have h' : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η' j = η j :=
      fun j hj1 hj2 ↦ (h j hj1 hj2).symm
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η' j = η j :=
      fun h0 ↦ h fun j hj1 hj2 ↦ (h0 j hj1 hj2).symm
    rw [ite_eq_right h', ite_eq_right h]

private lemma sum_spinConfig_site_ite {L : ℕ} [AddCommMonoid R]
    (k : Fin L) (η : SpinConfig L) (g : SpinConfig L → R) :
    (∑ γ : SpinConfig L, if ∀ j : Fin L, j ≠ k → η j = γ j then g γ else 0) =
      ∑ b : Bool, g (Function.update η k b) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun b _ ↦ Function.update η k b)
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by
      simp [Function.update_of_ne hj]⟩)
    (fun b₁ _ b₂ _ h ↦ by
      have hk := congr_fun h k
      simpa using hk)
    (fun γ hγ ↦ ⟨γ k, Finset.mem_univ _, funext fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj, (Finset.mem_filter.mp hγ).2 j hj]⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_spinConfig_pair_ite {L : ℕ} [AddCommMonoid R]
    (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) (g : SpinConfig L → R) :
    (∑ γ : SpinConfig L, if ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = γ j then g γ else 0) =
      ∑ p : Bool × Bool, g (Function.update (Function.update η k p.1) ⟨k.val + 1, hk⟩ p.2) := by
  rw [← Finset.sum_filter]
  have hne : (⟨k.val + 1, hk⟩ : Fin L) ≠ k := Fin.ne_of_gt (Nat.lt_succ_self _)
  refine (Finset.sum_bij
    (fun p _ ↦ Function.update (Function.update η k p.1) ⟨k.val + 1, hk⟩ p.2)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj1 hj2 ↦ by
      simp [Function.update_of_ne hj2, Function.update_of_ne hj1]⟩)
    (fun p₁ _ p₂ _ h ↦ by
      have h1 := congr_fun h k
      have h2 := congr_fun h ⟨k.val + 1, hk⟩
      simp only [Function.update_of_ne hne.symm, Function.update_self] at h1 h2
      exact Prod.ext h1 h2)
    (fun γ hγ ↦ ⟨(γ k, γ ⟨k.val + 1, hk⟩), Finset.mem_univ _, funext fun j ↦ by
      by_cases hj2 : j = ⟨k.val + 1, hk⟩
      · subst hj2; simp
      · by_cases hj1 : j = k
        · subst hj1; simp [Function.update_of_ne hne.symm]
        · simp [Function.update_of_ne hj2, Function.update_of_ne hj1,
            (Finset.mem_filter.mp hγ).2 j hj1 hj2]⟩)
    (fun _ _ ↦ rfl)).symm

/-- Matrix multiplication of two local operators on the same site `k`. -/
theorem localOp_mul {L : ℕ} [NonUnitalNonAssocSemiring R] (k : Fin L)
    (A B : Matrix Bool Bool R) :
    localOp k A * localOp k B = localOp k (A * B) := by
  ext η η'
  rw [Matrix.mul_apply, localOp_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · rw [ite_eq_left h]
    calc
      ∑ γ : SpinConfig L, localOp k A η γ * localOp k B γ η'
          = ∑ γ : SpinConfig L,
              if ∀ j : Fin L, j ≠ k → η j = γ j then A (η k) (γ k) * B (γ k) (η' k) else 0 := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            by_cases h1 : ∀ j : Fin L, j ≠ k → η j = γ j
            · have h2 : ∀ j : Fin L, j ≠ k → γ j = η' j := fun j hj ↦ (h1 j hj).symm.trans (h j hj)
              rw [localOp_apply, localOp_apply, ite_eq_left h1, ite_eq_left h2, ite_eq_left h1]
            · rw [localOp_apply, ite_eq_right h1, ite_eq_right h1, zero_mul]
      _ = ∑ b : Bool, A (η k) b * B b (η' k) := by
            rw [sum_spinConfig_site_ite]
            exact Finset.sum_congr rfl fun b _ ↦ by simp
      _ = (A * B) (η k) (η' k) := rfl
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases h1 : ∀ j : Fin L, j ≠ k → η j = γ j
    · have h2 : ¬ ∀ j : Fin L, j ≠ k → γ j = η' j :=
        fun h2 ↦ h fun j hj ↦ (h1 j hj).trans (h2 j hj)
      rw [localOp_apply, localOp_apply, ite_eq_right h2, mul_zero]
    · rw [localOp_apply, ite_eq_right h1, zero_mul]

/-- Local operators at distinct sites commute. -/
theorem localOp_comm_of_ne {L : ℕ} [CommSemiring R] {j k : Fin L} (hjk : j ≠ k)
    (A B : Matrix Bool Bool R) :
    localOp j A * localOp k B = localOp k B * localOp j A := by
  ext η η'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have stepL : ∑ γ : SpinConfig L, localOp j A η γ * localOp k B γ η' =
      ∑ γ : SpinConfig L,
        if ∀ i : Fin L, i ≠ j → η i = γ i then localOp k B γ η' * A (η j) (γ j) else 0 :=
    Finset.sum_congr rfl fun γ _ ↦ by
      by_cases h1 : ∀ i : Fin L, i ≠ j → η i = γ i
      · rw [localOp_apply, ite_eq_left h1, ite_eq_left h1, mul_comm]
      · rw [localOp_apply, ite_eq_right h1, ite_eq_right h1, zero_mul]
  have stepR : ∑ γ : SpinConfig L, localOp k B η γ * localOp j A γ η' =
      ∑ γ : SpinConfig L,
        if ∀ i : Fin L, i ≠ k → η i = γ i then B (η k) (γ k) * localOp j A γ η' else 0 :=
    Finset.sum_congr rfl fun γ _ ↦ by
      by_cases h1 : ∀ i : Fin L, i ≠ k → η i = γ i
      · rw [localOp_apply, ite_eq_left h1, ite_eq_left h1]
      · rw [localOp_apply, ite_eq_right h1, ite_eq_right h1, zero_mul]
  rw [stepL, stepR, sum_spinConfig_site_ite, sum_spinConfig_site_ite]
  have simpL :
      ∑ b : Bool, localOp k B (Function.update η j b) η' * A (η j) (Function.update η j b j) =
        ∑ b : Bool, localOp k B (Function.update η j b) η' * A (η j) b :=
    Finset.sum_congr rfl fun b _ ↦ by rw [Function.update_self]
  have simpR :
      ∑ b : Bool, B (η k) (Function.update η k b k) * localOp j A (Function.update η k b) η' =
        ∑ b : Bool, B (η k) b * localOp j A (Function.update η k b) η' :=
    Finset.sum_congr rfl fun b _ ↦ by rw [Function.update_self]
  rw [simpL, simpR]
  by_cases h0 : ∀ i : Fin L, i ≠ j → i ≠ k → η i = η' i
  · have hL : ∑ b : Bool, localOp k B (Function.update η j b) η' * A (η j) b =
        B (η k) (η' k) * A (η j) (η' j) := by
      refine (Finset.sum_eq_single (η' j) ?_ (by simp)).trans ?_
      · intro b _ hb
        have hfail : ¬ ∀ i : Fin L, i ≠ k → Function.update η j b i = η' i := fun hg ↦
          hb (by simpa using hg j hjk)
        rw [localOp_apply, ite_eq_right hfail, zero_mul]
      · have hok : ∀ i : Fin L, i ≠ k → Function.update η j (η' j) i = η' i := fun i hik ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij, h0 i hij hik]
        rw [localOp_apply, ite_eq_left hok, Function.update_of_ne hjk.symm]
    have hR : ∑ b : Bool, B (η k) b * localOp j A (Function.update η k b) η' =
        B (η k) (η' k) * A (η j) (η' j) := by
      refine (Finset.sum_eq_single (η' k) ?_ (by simp)).trans ?_
      · intro b _ hb
        have hfail : ¬ ∀ i : Fin L, i ≠ j → Function.update η k b i = η' i := fun hg ↦
          hb (by simpa using hg k hjk.symm)
        rw [localOp_apply, ite_eq_right hfail, mul_zero]
      · have hok : ∀ i : Fin L, i ≠ j → Function.update η k (η' k) i = η' i := fun i hij ↦ by
          by_cases hik : i = k
          · subst hik; simp
          · simp [Function.update_of_ne hik, h0 i hij hik]
        rw [localOp_apply, ite_eq_left hok, Function.update_of_ne hjk]
    rw [hL, hR]
  · have hL : ∑ b : Bool, localOp k B (Function.update η j b) η' * A (η j) b = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        have hfail : ¬ ∀ i : Fin L, i ≠ k → Function.update η j b i = η' i := fun hg ↦
          h0 fun i hij hik ↦ by simpa [Function.update_of_ne hij] using hg i hik
        rw [localOp_apply, ite_eq_right hfail, zero_mul]
    have hR : ∑ b : Bool, B (η k) b * localOp j A (Function.update η k b) η' = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        have hfail : ¬ ∀ i : Fin L, i ≠ j → Function.update η k b i = η' i := fun hg ↦
          h0 fun i hij hik ↦ by simpa [Function.update_of_ne hik] using hg i hij
        rw [localOp_apply, ite_eq_right hfail, mul_zero]
    rw [hL, hR]

/-- Matrix product of two bond operators sharing the same bond `(k, k+1)`. -/
theorem bondOp_mul {L : ℕ} [NonUnitalNonAssocSemiring R] (k : Fin L) (hk : k.val + 1 < L)
    (A B : Matrix (Bool × Bool) (Bool × Bool) R) :
    bondOp k hk A * bondOp k hk B = bondOp k hk (A * B) := by
  ext η η'
  rw [Matrix.mul_apply, bondOp_apply]
  have hne : (⟨k.val + 1, hk⟩ : Fin L) ≠ k := Fin.ne_of_gt (Nat.lt_succ_self _)
  by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · rw [ite_eq_left h]
    calc
      ∑ γ : SpinConfig L, bondOp k hk A η γ * bondOp k hk B γ η'
          = ∑ γ : SpinConfig L,
              if ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = γ j then
                A (η k, η ⟨k.val + 1, hk⟩) (γ k, γ ⟨k.val + 1, hk⟩) *
                  B (γ k, γ ⟨k.val + 1, hk⟩) (η' k, η' ⟨k.val + 1, hk⟩)
              else 0 := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            by_cases h1 : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = γ j
            · have h2 : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → γ j = η' j :=
                fun j hj1 hj2 ↦ (h1 j hj1 hj2).symm.trans (h j hj1 hj2)
              rw [bondOp_apply, bondOp_apply, ite_eq_left h1, ite_eq_left h2, ite_eq_left h1]
            · rw [bondOp_apply, ite_eq_right h1, ite_eq_right h1, zero_mul]
      _ = ∑ p : Bool × Bool,
            A (η k, η ⟨k.val + 1, hk⟩) p * B p (η' k, η' ⟨k.val + 1, hk⟩) := by
            rw [sum_spinConfig_pair_ite]
            exact Finset.sum_congr rfl fun p _ ↦ by
              simp [Function.update_of_ne hne.symm]
      _ = (A * B) (η k, η ⟨k.val + 1, hk⟩) (η' k, η' ⟨k.val + 1, hk⟩) := rfl
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases h1 : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = γ j
    · have h2 : ¬ ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → γ j = η' j :=
        fun h2 ↦ h fun j hj1 hj2 ↦ (h1 j hj1 hj2).trans (h2 j hj1 hj2)
      rw [bondOp_apply, bondOp_apply, ite_eq_right h2, mul_zero]
    · rw [bondOp_apply, ite_eq_right h1, zero_mul]

/-- Rank-1 Kronecker product ket `|v_0⟩ ⊗ ... ⊗ |v_{L-1}⟩` as a vector on `SpinConfig L`. -/
def ketProd {L : ℕ} [CommMonoid R] (v : Fin L → Bool → R) (η : SpinConfig L) : R :=
  ∏ i : Fin L, v i (η i)

/-- Two-site product ket `|a⟩ ⊗ |b⟩` as a vector on `Bool × Bool`. -/
def pairKet [Mul R] (a b : Bool → R) (x : Bool × Bool) : R := a x.1 * b x.2

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.ketProd`. -/
@[simp] lemma ketProd_apply {L : ℕ} [CommMonoid R] (v : Fin L → Bool → R) (η : SpinConfig L) :
    ketProd v η = ∏ i : Fin L, v i (η i) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.pairKet`. -/
@[simp] lemma pairKet_apply [Mul R] (a b : Bool → R) (x : Bool × Bool) :
    pairKet a b x = a x.1 * b x.2 := rfl

/-- Updating one site factor in `Papers.arxiv_2211_02844.ketProd` is linear in that site
vector. -/
theorem ketProd_update_add {L : ℕ} [CommSemiring R] (v : Fin L → Bool → R) (k : Fin L)
    (u w : Bool → R) :
    ketProd (Function.update v k (u + w)) =
      ketProd (Function.update v k u) + ketProd (Function.update v k w) := by
  ext η
  simp only [ketProd_apply, Pi.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hprod (x : Bool → R) :
      ∏ i ∈ Finset.univ.erase k, Function.update v k x i (η i) =
        ∏ i ∈ Finset.univ.erase k, v i (η i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, Function.update_self, Function.update_self, hprod, hprod, hprod]
  simp [add_mul]

/-- Scaling one site factor in `Papers.arxiv_2211_02844.ketProd` pulls the scalar outside. -/
theorem ketProd_update_smul {L : ℕ} [CommSemiring R] (v : Fin L → Bool → R) (k : Fin L)
    (c : R) (u : Bool → R) :
    ketProd (Function.update v k (c • u)) = c • ketProd (Function.update v k u) := by
  ext η
  simp only [ketProd_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hprod (x : Bool → R) :
      ∏ i ∈ Finset.univ.erase k, Function.update v k x i (η i) =
        ∏ i ∈ Finset.univ.erase k, v i (η i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, Function.update_self, hprod, hprod]
  simp [mul_assoc]

/-- Sum of `ketProd v η` over all configurations factors as `∏ i, (v i false + v i true)`. -/
theorem sum_ketProd {L : ℕ} [CommSemiring R] (v : Fin L → Bool → R) :
    ∑ η : SpinConfig L, ketProd v η = ∏ i : Fin L, (v i false + v i true) := by
  simp only [ketProd_apply]
  rw [← Fintype.prod_sum (fun i b ↦ v i b)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

/-- Action of a local operator `localOp k A` on a product ket `ketProd v`:
`(localOp k A) *ᵥ |v⟩ = |update v k (A *ᵥ v k)⟩`. -/
theorem localOp_mulVec_ketProd {L : ℕ} [CommSemiring R] (k : Fin L) (A : Matrix Bool Bool R)
    (v : Fin L → Bool → R) :
    localOp k A *ᵥ ketProd v = ketProd (Function.update v k (A *ᵥ v k)) := by
  ext η
  rw [Matrix.mulVec, dotProduct]
  have hrewrite :
      ∑ η' : SpinConfig L, localOp k A η η' * ketProd v η' =
        ∑ η' : SpinConfig L,
          if ∀ j : Fin L, j ≠ k → η j = η' j then
            A (η k) (η' k) * ketProd v η'
          else 0 := Finset.sum_congr rfl fun η' _ ↦ by
    by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
    · rw [localOp_apply, ite_eq_left h, ite_eq_left h]
    · rw [localOp_apply, ite_eq_right h, ite_eq_right h, zero_mul]
  rw [hrewrite, sum_spinConfig_site_ite]
  simp only [ketProd_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  have hprod : ∀ b : Bool,
      ∏ i : Fin L, v i (Function.update η k b i) =
        v k b * ∏ i ∈ Finset.univ.erase k, v i (η i) := fun b ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hprod' :
      ∏ i ∈ Finset.univ.erase k, Function.update v k (A *ᵥ v k) i (η i) =
        ∏ i ∈ Finset.univ.erase k, v i (η i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod']
  calc
    ∑ b : Bool, A (η k) (Function.update η k b k) * ∏ i : Fin L, v i (Function.update η k b i)
        = ∑ b : Bool, (A (η k) b * v k b) * ∏ i ∈ Finset.univ.erase k, v i (η i) :=
          Finset.sum_congr rfl fun b _ ↦ by rw [Function.update_self, hprod b, mul_assoc]
    _ = (∑ b : Bool, A (η k) b * v k b) * ∏ i ∈ Finset.univ.erase k, v i (η i) :=
          (Finset.sum_mul _ _ _).symm
    _ = (A *ᵥ v k) (η k) * ∏ i ∈ Finset.univ.erase k, v i (η i) := rfl

/-- Pointwise evaluation of a bond operator `bondOp k hk B` acting on a product ket `ketProd v`. -/
theorem bondOp_mulVec_ketProd_apply {L : ℕ} [CommSemiring R] (k : Fin L) (hk : k.val + 1 < L)
    (B : Matrix (Bool × Bool) (Bool × Bool) R) (v : Fin L → Bool → R) (η : SpinConfig L) :
    (bondOp k hk B *ᵥ ketProd v) η =
      (B *ᵥ pairKet (v k) (v ⟨k.val + 1, hk⟩)) (η k, η ⟨k.val + 1, hk⟩) *
        ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v i (η i) := by
  have hne : (⟨k.val + 1, hk⟩ : Fin L) ≠ k := Fin.ne_of_gt (Nat.lt_succ_self _)
  rw [Matrix.mulVec, dotProduct]
  have hrewrite :
      ∑ η' : SpinConfig L, bondOp k hk B η η' * ketProd v η' =
        ∑ η' : SpinConfig L,
          if ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j then
            B (η k, η ⟨k.val + 1, hk⟩) (η' k, η' ⟨k.val + 1, hk⟩) * ketProd v η'
          else 0 := Finset.sum_congr rfl fun η' _ ↦ by
    by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
    · rw [bondOp_apply, ite_eq_left h, ite_eq_left h]
    · rw [bondOp_apply, ite_eq_right h, ite_eq_right h, zero_mul]
  rw [hrewrite, sum_spinConfig_pair_ite]
  have hk_mem : k ∈ Finset.univ.erase (⟨k.val + 1, hk⟩ : Fin L) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
  have hprod : ∀ p : Bool × Bool,
      ketProd v (Function.update (Function.update η k p.1) ⟨k.val + 1, hk⟩ p.2) =
        pairKet (v k) (v ⟨k.val + 1, hk⟩) p *
          ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v i (η i) := fun p ↦ by
    rw [ketProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k.val + 1, hk⟩),
      ← Finset.mul_prod_erase _ _ hk_mem, Function.update_self, Function.update_of_ne hne.symm,
      Function.update_self, pairKet_apply]
    have hrest :
        ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k,
            v i (Function.update (Function.update η k p.1) ⟨k.val + 1, hk⟩ p.2 i) =
          ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v i (η i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hi1 := (Finset.mem_erase.mp hi).1
        have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [Function.update_of_ne hi2, Function.update_of_ne hi1]
    rw [hrest, mul_comm (v ⟨k.val + 1, hk⟩ p.2)]
    ring
  calc
    ∑ p : Bool × Bool,
        B (η k, η ⟨k.val + 1, hk⟩)
          (Function.update (Function.update η k p.1) ⟨k.val + 1, hk⟩ p.2 k,
            Function.update (Function.update η k p.1) ⟨k.val + 1, hk⟩ p.2 ⟨k.val + 1, hk⟩) *
          ketProd v (Function.update (Function.update η k p.1) ⟨k.val + 1, hk⟩ p.2)
        = ∑ p : Bool × Bool,
            (B (η k, η ⟨k.val + 1, hk⟩) p * pairKet (v k) (v ⟨k.val + 1, hk⟩) p) *
              ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v i (η i) :=
          Finset.sum_congr rfl fun p _ ↦ by
            simp only [Function.update_of_ne hne.symm, Function.update_self, hprod p, mul_assoc]
    _ = (B *ᵥ pairKet (v k) (v ⟨k.val + 1, hk⟩)) (η k, η ⟨k.val + 1, hk⟩) *
          ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v i (η i) :=
          (Finset.sum_mul _ _ _).symm

/-- Linear-combination expansion of `bondOp k hk B *ᵥ ketProd v` from any two-site decomposition
`B *ᵥ pairKet (v k) (v (k+1)) = ∑ m ∈ s, c m • pairKet (u m) (w m)`. -/
theorem bondOp_mulVec_ketProd_of_eq {L : ℕ} {α : Type*} [CommSemiring R]
    (k : Fin L) (hk : k.val + 1 < L) (B : Matrix (Bool × Bool) (Bool × Bool) R)
    (v : Fin L → Bool → R) (s : Finset α) (c : α → R) (u w : α → Bool → R)
    (hB : B *ᵥ pairKet (v k) (v ⟨k.val + 1, hk⟩) = ∑ m ∈ s, c m • pairKet (u m) (w m)) :
    bondOp k hk B *ᵥ ketProd v =
      ∑ m ∈ s, c m • ketProd (Function.update (Function.update v k (u m))
        ⟨k.val + 1, hk⟩ (w m)) := by
  have hne : (⟨k.val + 1, hk⟩ : Fin L) ≠ k := Fin.ne_of_gt (Nat.lt_succ_self _)
  have hk_mem : k ∈ Finset.univ.erase (⟨k.val + 1, hk⟩ : Fin L) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
  ext η
  rw [bondOp_mulVec_ketProd_apply, hB, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, pairKet_apply, ketProd_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k.val + 1, hk⟩),
    ← Finset.mul_prod_erase _ _ hk_mem, Function.update_self, Function.update_of_ne hne.symm,
    Function.update_self]
  have hrest :
      ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k,
          Function.update (Function.update v k (u m)) ⟨k.val + 1, hk⟩ (w m) i (η i) =
        ∏ i ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v i (η i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hi1 := (Finset.mem_erase.mp hi).1
      have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [Function.update_of_ne hi2, Function.update_of_ne hi1]
  rw [hrest]
  ring

private lemma sum_range_split_three {L : ℕ} (k width : ℕ) (hkw : k + width ≤ L) (g : ℕ → ℕ) :
    ∑ n ∈ Finset.range L, g n =
      (∑ n ∈ Finset.range k, g n) +
        (∑ n ∈ Finset.range width, g (k + n)) +
        ∑ n ∈ Finset.range (L - k - width), g (k + width + n) := by
  have h1 : L = (k + width) + (L - k - width) := by omega
  conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_add]

private lemma configToFin_split_three {L : ℕ} (k width : ℕ) (hkw : k + width ≤ L)
    (η : SpinConfig L) :
    (configToFin L η).val =
      ((configToFin k (fun i ↦ η ⟨i.val, by omega⟩)).val * 2 ^ width +
          (configToFin width (fun i ↦ η ⟨k + i.val, by omega⟩)).val) *
        2 ^ (L - k - width) +
        (configToFin (L - k - width) (fun i ↦ η ⟨k + width + i.val, by omega⟩)).val := by
  rw [configToFin_val, configToFin_val, configToFin_val, configToFin_val]
  let g : ℕ → ℕ := fun n ↦ if hn : n < L then (if η ⟨n, hn⟩ then 1 else 0) * 2 ^ (L - 1 - n) else 0
  have hL : (∑ i : Fin L, (if η i then 1 else 0) * 2 ^ (L - 1 - i.val)) =
      ∑ n ∈ Finset.range L, g n := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, i.isLt]
  have hk_sum : (∑ i : Fin k, (if η ⟨i.val, by omega⟩ then 1 else 0) *
        2 ^ (k - 1 - i.val)) * 2 ^ width * 2 ^ (L - k - width) =
      ∑ n ∈ Finset.range k, g n := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiL : i.val < L := by omega
    simp only [g, hiL, ↓reduceDIte]
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  have hw_sum : (∑ i : Fin width, (if η ⟨k + i.val, by omega⟩ then 1 else 0) *
        2 ^ (width - 1 - i.val)) * 2 ^ (L - k - width) =
      ∑ n ∈ Finset.range width, g (k + n) := by
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun n ↦ g (k + n))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiL : k + i.val < L := by omega
    simp only [g, hiL, ↓reduceDIte]
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  have hs_sum : (∑ i : Fin (L - k - width),
        (if η ⟨k + width + i.val, by omega⟩ then 1 else 0) *
          2 ^ (L - k - width - 1 - i.val)) =
      ∑ n ∈ Finset.range (L - k - width), g (k + width + n) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ g (k + width + n))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiL : k + width + i.val < L := by omega
    simp only [g, hiL, ↓reduceDIte]
    congr 2
    omega
  rw [hL, sum_range_split_three k width hkw g, ← hk_sum, ← hw_sum, ← hs_sum]
  ring

/-- Kronecker isomorphism: `localOp k A` under `configToFin L` equals `kronSiteMat k A`
(`Def:Kronecker`, `1^{⊗ k} ⊗ A ⊗ 1^{⊗ (L - 1 - k)}`). -/
theorem reindex_configToFin_localOp {L : ℕ} [CommSemiring R] (k : Fin L)
    (A : Matrix Bool Bool R) :
    Matrix.reindex (configToFin L) (configToFin L) (localOp k A) = kronSiteMat k A := by
  ext x y
  obtain ⟨η, rfl⟩ := (configToFin L).surjective x
  obtain ⟨η', rfl⟩ := (configToFin L).surjective y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, localOp_apply,
    kronSiteMat]
  let pref (ζ : SpinConfig L) : Fin (2 ^ k.val) :=
    configToFin k.val (fun i ↦ ζ ⟨i.val, lt_trans i.isLt k.isLt⟩)
  let suff (ζ : SpinConfig L) : Fin (2 ^ (L - 1 - k.val)) :=
    configToFin (L - 1 - k.val) (fun i ↦ ζ ⟨k.val + 1 + i.val, by omega⟩)
  have hval (ζ : SpinConfig L) :
      (finCongr (two_pow_split_site k))
          (finProdFinEquiv (pref ζ, finProdFinEquiv (boolToFin2 (ζ k), suff ζ))) =
        configToFin L ζ := by
    ext
    have hsplit := configToFin_split_three k.val 1 (by omega) ζ
    have hk1 : (configToFin 1 (fun i ↦ ζ ⟨k.val + i.val, by omega⟩)).val =
        (boolToFin2 (ζ k)).val := by
      rw [configToFin_val]
      simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_self, pow_zero, mul_one, add_zero]
      cases ζ k <;> simp
    have hsuff_val :
        (configToFin (L - k.val - 1) (fun i ↦ ζ ⟨k.val + 1 + i.val, by omega⟩)).val =
          (suff ζ).val := by
      rw [configToFin_val, configToFin_val]
      have hlen : L - k.val - 1 = L - 1 - k.val := by omega
      have hconv (m : ℕ) (hm : m ≤ L - 1 - k.val) :
          (∑ i : Fin m, (if ζ ⟨k.val + 1 + i.val, by omega⟩ then 1 else 0) * 2 ^ (m - 1 - i.val)) =
            ∑ n ∈ Finset.range m,
              if hn : k.val + 1 + n < L then
                (if ζ ⟨k.val + 1 + n, hn⟩ then 1 else 0) * 2 ^ (m - 1 - n)
              else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : k.val + 1 + i.val < L := by omega
        simp [hi]
      rw [hconv (L - k.val - 1) (by omega), hconv (L - 1 - k.val) le_rfl, hlen]
    have hpow : 2 ^ (L - k.val - 1) = 2 ^ (L - 1 - k.val) := by congr 1; omega
    have hprod_val :
        ((finCongr (two_pow_split_site k))
          (finProdFinEquiv (pref ζ, finProdFinEquiv (boolToFin2 (ζ k), suff ζ)))).val =
          (suff ζ).val + 2 ^ (L - 1 - k.val) * ((boolToFin2 (ζ k)).val + 2 * (pref ζ).val) := by
      dsimp [finCongr, finProdFinEquiv]
      ring
    rw [hprod_val, hsplit, hk1, hsuff_val, hpow]
    simp only [pow_one]
    ring
  have hL : (finCongr (two_pow_split_site k)).symm (configToFin L η) =
      finProdFinEquiv (pref η, finProdFinEquiv (boolToFin2 (η k), suff η)) :=
    (Equiv.symm_apply_eq _).mpr (hval η).symm
  have hR : (finCongr (two_pow_split_site k)).symm (configToFin L η') =
      finProdFinEquiv (pref η', finProdFinEquiv (boolToFin2 (η' k), suff η')) :=
    (Equiv.symm_apply_eq _).mpr (hval η').symm
  simp only [hL, hR, kronMul_apply, Matrix.one_apply]
  have hcond : (pref η = pref η' ∧ suff η = suff η') ↔ ∀ j : Fin L, j ≠ k → η j = η' j := by
    constructor
    · rintro ⟨hp, hs⟩ j hj
      have hp' := congr_arg (configToFin k.val).symm hp
      have hs' := congr_arg (configToFin (L - 1 - k.val)).symm hs
      simp only [pref, suff, Equiv.symm_apply_apply] at hp' hs'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · exact congr_fun hp' ⟨j.val, hlt⟩
      · have heq : k.val + 1 + (j.val - (k.val + 1)) = j.val := by omega
        have hj' := congr_fun hs' ⟨j.val - (k.val + 1), by omega⟩
        simpa [Fin.ext_iff, heq] using hj'
    · intro hj
      refine ⟨congr_arg (configToFin k.val) (funext fun i ↦
          hj ⟨i.val, lt_trans i.isLt k.isLt⟩ (Fin.ext_iff.ne.mpr (Nat.ne_of_lt i.isLt))),
        congr_arg (configToFin (L - 1 - k.val)) (funext fun i ↦
          hj ⟨k.val + 1 + i.val, by omega⟩
            (Fin.ext_iff.ne.mpr (Nat.ne_of_gt (by dsimp; omega))))⟩
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · obtain ⟨hp, hs⟩ := hcond.mpr h
    rw [ite_eq_left h, ite_eq_left hp, ite_eq_left hs]
    simp
  · have hnot : ¬ (pref η = pref η' ∧ suff η = suff η') := fun hps ↦ h (hcond.mp hps)
    rw [ite_eq_right h]
    rcases not_and_or.mp hnot with hp | hs
    · rw [ite_eq_right hp, zero_mul]
    · rw [ite_eq_right hs, mul_zero, mul_zero]

/-- Kronecker isomorphism: `bondOp k hk B` under `configToFin L` equals `kronBondMat k hk B`
(`Def:Kronecker`, `1^{⊗ k} ⊗ B ⊗ 1^{⊗ (L - 2 - k)}`). -/
theorem reindex_configToFin_bondOp {L : ℕ} [CommSemiring R] (k : Fin L) (hk : k.val + 1 < L)
    (B : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix.reindex (configToFin L) (configToFin L) (bondOp k hk B) = kronBondMat k hk B := by
  ext x y
  obtain ⟨η, rfl⟩ := (configToFin L).surjective x
  obtain ⟨η', rfl⟩ := (configToFin L).surjective y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, bondOp_apply,
    kronBondMat]
  let pref (ζ : SpinConfig L) : Fin (2 ^ k.val) :=
    configToFin k.val (fun i ↦ ζ ⟨i.val, lt_trans i.isLt k.isLt⟩)
  let suff (ζ : SpinConfig L) : Fin (2 ^ (L - 2 - k.val)) :=
    configToFin (L - 2 - k.val) (fun i ↦ ζ ⟨k.val + 2 + i.val, by omega⟩)
  have hval (ζ : SpinConfig L) :
      (finCongr (two_pow_split_bond hk))
          (finProdFinEquiv (pref ζ,
            finProdFinEquiv (pairToFin4 (ζ k, ζ ⟨k.val + 1, hk⟩), suff ζ))) =
        configToFin L ζ := by
    ext
    have hsplit := configToFin_split_three k.val 2 (by omega) ζ
    have hk2 : (configToFin 2 (fun i ↦ ζ ⟨k.val + i.val, by omega⟩)).val =
        (pairToFin4 (ζ k, ζ ⟨k.val + 1, hk⟩)).val := by
      rw [configToFin_val, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
      cases ζ k <;> cases ζ ⟨k.val + 1, hk⟩ <;> rfl
    have hsuff_val :
        (configToFin (L - k.val - 2) (fun i ↦ ζ ⟨k.val + 2 + i.val, by omega⟩)).val =
          (suff ζ).val := by
      rw [configToFin_val, configToFin_val]
      have hlen : L - k.val - 2 = L - 2 - k.val := by omega
      have hconv (m : ℕ) (hm : m ≤ L - 2 - k.val) :
          (∑ i : Fin m, (if ζ ⟨k.val + 2 + i.val, by omega⟩ then 1 else 0) * 2 ^ (m - 1 - i.val)) =
            ∑ n ∈ Finset.range m,
              if hn : k.val + 2 + n < L then
                (if ζ ⟨k.val + 2 + n, hn⟩ then 1 else 0) * 2 ^ (m - 1 - n)
              else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : k.val + 2 + i.val < L := by omega
        simp [hi]
      rw [hconv (L - k.val - 2) (by omega), hconv (L - 2 - k.val) le_rfl, hlen]
    have hpow : 2 ^ (L - k.val - 2) = 2 ^ (L - 2 - k.val) := by congr 1; omega
    have hprod_val :
        ((finCongr (two_pow_split_bond hk))
          (finProdFinEquiv (pref ζ,
            finProdFinEquiv (pairToFin4 (ζ k, ζ ⟨k.val + 1, hk⟩), suff ζ)))).val =
          (suff ζ).val +
            2 ^ (L - 2 - k.val) *
              ((pairToFin4 (ζ k, ζ ⟨k.val + 1, hk⟩)).val + 4 * (pref ζ).val) := by
      dsimp [finCongr, finProdFinEquiv]
      ring
    rw [hprod_val, hsplit, hk2, hsuff_val, hpow]
    simp only [show (2 ^ 2 : ℕ) = 4 by norm_num]
    ring
  have hL : (finCongr (two_pow_split_bond hk)).symm (configToFin L η) =
      finProdFinEquiv (pref η, finProdFinEquiv (pairToFin4 (η k, η ⟨k.val + 1, hk⟩), suff η)) :=
    (Equiv.symm_apply_eq _).mpr (hval η).symm
  have hR : (finCongr (two_pow_split_bond hk)).symm (configToFin L η') =
      finProdFinEquiv (pref η',
        finProdFinEquiv (pairToFin4 (η' k, η' ⟨k.val + 1, hk⟩), suff η')) :=
    (Equiv.symm_apply_eq _).mpr (hval η').symm
  simp only [hL, hR, kronMul_apply, Matrix.one_apply]
  have hcond :
      (pref η = pref η' ∧ suff η = suff η') ↔
        ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j := by
    constructor
    · rintro ⟨hp, hs⟩ j hj1 hj2
      have hp' := congr_arg (configToFin k.val).symm hp
      have hs' := congr_arg (configToFin (L - 2 - k.val)).symm hs
      simp only [pref, suff, Equiv.symm_apply_apply] at hp' hs'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj1) with hlt | hgt
      · exact congr_fun hp' ⟨j.val, hlt⟩
      · have hne2 : j.val ≠ k.val + 1 := fun he ↦ hj2 (Fin.ext he)
        have heq : k.val + 2 + (j.val - (k.val + 2)) = j.val := by omega
        have hj' := congr_fun hs' ⟨j.val - (k.val + 2), by omega⟩
        simpa [Fin.ext_iff, heq] using hj'
    · intro hj
      refine ⟨congr_arg (configToFin k.val) (funext fun i ↦
          hj ⟨i.val, lt_trans i.isLt k.isLt⟩
            (Fin.ext_iff.ne.mpr (Nat.ne_of_lt i.isLt))
            (Fin.ext_iff.ne.mpr (Nat.ne_of_lt (Nat.lt_succ_of_lt i.isLt)))),
        congr_arg (configToFin (L - 2 - k.val)) (funext fun i ↦
          hj ⟨k.val + 2 + i.val, by omega⟩
            (Fin.ext_iff.ne.mpr (Nat.ne_of_gt (by dsimp; omega)))
            (Fin.ext_iff.ne.mpr (Nat.ne_of_gt (by dsimp; omega))))⟩
  by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · obtain ⟨hp, hs⟩ := hcond.mpr h
    rw [ite_eq_left h, ite_eq_left hp, ite_eq_left hs]
    simp
  · have hnot : ¬ (pref η = pref η' ∧ suff η = suff η') := fun hps ↦ h (hcond.mp hps)
    rw [ite_eq_right h]
    rcases not_and_or.mp hnot with hp | hs
    · rw [ite_eq_right hp, zero_mul]
    · rw [ite_eq_right hs, mul_zero, mul_zero]

end KroneckerAndLocalOps

end Papers.arxiv_2211_02844
