module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming

/-!
# Balanced Reconstruction Codes for Single Edits: Core Definitions

Core definitions and foundational API lemmas for binary balanced reconstruction codes under
single-edit channels and their variants, formalizing Sections 2–4 of Wu and Zhang
(`arXiv:2207.00832v1`).

## Main declarations

- `Papers.arxiv_2207_00832.balancedWords`: the set $U_n$ of binary words of length $n$ with
  Hamming weight $n / 2$.
- `Papers.arxiv_2207_00832.ballS`, `ballD`, `ballI`, `ballDI`, `ballSD`, `ballSI`, `ballEdit`:
  single-substitution, single-deletion, single-insertion, and combined error balls.
- `Papers.arxiv_2207_00832.EditChannel`, `readCoverage`, `IsBalancedReconstructionCode`,
  `maxBalancedReconSize`, `codeRedundancy`, `optBalancedRedundancy`, `balancedSpaceRedundancy`:
  read coverage $\nu(\mathcal{C}; B_2)$, maximum balanced reconstruction code size, and optimal
  redundancy $\rho_b(n, N; B_2)$.
- `Papers.arxiv_2207_00832.TypeAConfusable`, `TypeBConfusable`: Type-A and Type-B confusable
  pairs of balanced words.
- `bvtCode`, `bltCode`: balanced Varshamov–Tenengolts codes $BVT_a(n)$ and balanced Levenshtein
  codes $BLT_a(n)$.
- `Papers.arxiv_2207_00832.HasPeriod`, `periodicFreeBalancedWords`, `inversionCount`: periodic
  words, period-constrained balanced sets $\mathcal{R}_2^b(n, \ell, m)$, and
  inversion count $\mathrm{Inv}(\mathbf{x})$.

## Source correspondence

- `main.tex:148-174`: $U_n$, error balls $B^{\mathrm{S}}, B^{\mathrm{D}}, B^{\mathrm{I}},
  B^{\mathrm{DI}}, B^{\mathrm{SD}}, B^{\mathrm{SI}}, B^{\mathrm{edit}}$, read coverage
  $\nu(\mathcal{C}; B_2)$, and optimal redundancy $\rho_b(n, N; B_2)$.
- `main.tex:290-308`: Type-A and Type-B confusability and examples.
- `main.tex:378-381`: balanced Varshamov–Tenengolts code $BVT_a(n)$.
- `main.tex:537-545`: period of a word and $\mathcal{R}_2^b(n, \ell, m)$.
- `main.tex:647-649`: inversion number $\mathrm{Inv}(\mathbf{x})$.
- `main.tex:733-736`: balanced Levenshtein code $BLT_a(n)$.

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### Balanced binary words -/

/-- The set $U_n$ of binary words of length $n$ with Hamming weight $n / 2$. -/
def balancedWords (n : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦ hammingNorm x = n / 2

@[simp]
theorem mem_balancedWords {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ balancedWords n ↔ hammingNorm x = n / 2 := by
  simp [balancedWords]

private def supportEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i ↦ x i ≠ 0)
  invFun s i := if i ∈ s then 1 else 0
  left_inv := fun x ↦ by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have hx : x i = 0 ∨ x i = 1 := by
      have hlt : (x i).val < 2 := ZMod.val_lt (x i)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
      · left
        have h0' : (x i).val = 0 := by omega
        exact (ZMod.val_eq_zero (x i)).mp h0'
      · right
        have h1' : (x i) = ((x i).val : ZMod 2) := (ZMod.natCast_zmod_val (x i)).symm
        rw [h1', h1]
        norm_num
    rcases hx with h | h <;> simp [h]
  right_inv := fun s ↦ by
    ext i
    simp

private theorem card_supportEquiv {n : ℕ} (x : Fin n → ZMod 2) :
    (supportEquiv n x).card = hammingNorm x := by
  simp [supportEquiv, hammingNorm]

/-- The number of binary words of length $n$ with Hamming weight $k$ is $\binom{n}{k}$. -/
theorem card_filter_hammingNorm_eq (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ hammingNorm x = k).card = n.choose k := by
  have hbij :
      (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ hammingNorm x = k).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ ↦ supportEquiv n x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [mem_powersetCard]
      exact ⟨subset_univ _, by rw [card_supportEquiv, hx]⟩
    · intro x _ y _ hxy
      exact (supportEquiv n).injective hxy
    · intro s hs
      rw [mem_powersetCard] at hs
      refine ⟨(supportEquiv n).symm s, ?_, (supportEquiv n).apply_symm_apply s⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← card_supportEquiv, (supportEquiv n).apply_symm_apply, hs.2]
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

/-- The cardinality of $U_n$ is $\binom{n}{n / 2}$. -/
@[simp]
theorem card_balancedWords (n : ℕ) : (balancedWords n).card = n.choose (n / 2) :=
  card_filter_hammingNorm_eq n (n / 2)

/-- For every length $n$, $U_n$ is nonempty. -/
theorem balancedWords_nonempty (n : ℕ) : (balancedWords n).Nonempty := by
  rw [← Finset.card_pos, card_balancedWords]
  exact Nat.choose_pos (Nat.div_le_self n 2)

/-! ### Insertion and single-edit error balls -/

/-- Insert symbol `b` at position `i : Fin (n + 1)` into a word `x : Fin n → A`. -/
def insertAt {n : ℕ} {A : Type*} (x : Fin n → A) (i : Fin (n + 1)) (b : A) :
    Fin (n + 1) → A :=
  i.insertNth b x

@[simp]
theorem insertAt_apply_self {n : ℕ} {A : Type*} (x : Fin n → A) (i : Fin (n + 1)) (b : A) :
    insertAt x i b i = b := by
  unfold insertAt
  exact Fin.insertNth_apply_same (α := fun _ ↦ A) i b x

@[simp]
theorem insertAt_apply_succAbove {n : ℕ} {A : Type*} (x : Fin n → A) (i : Fin (n + 1)) (b : A)
    (j : Fin n) : insertAt x i b (i.succAbove j) = x j := by
  unfold insertAt
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ A) i b x j

theorem insertAt_def {n : ℕ} {A : Type*} (x : Fin n → A) (i : Fin (n + 1)) (b : A) :
    insertAt x i b = i.insertNth b x := by
  unfold insertAt
  rfl

theorem insertAt_apply_below {n : ℕ} {A : Type*} (x : Fin n → A) (i : Fin (n + 1)) (b : A)
    {j : Fin n} (hj : j.castSucc < i) : insertAt x i b j.castSucc = x j := by
  rw [← Fin.succAbove_of_castSucc_lt i j hj, insertAt_apply_succAbove]

@[simp]
theorem deleteAt_insertAt_self {n : ℕ} {A : Type*} (x : Fin n → A) (i : Fin (n + 1)) (b : A) :
    TauCeti.deleteAt (insertAt x i b) i = x := by
  ext j
  rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, insertAt_apply_succAbove]

@[simp]
theorem insertAt_deleteAt_self {n : ℕ} {A : Type*} (x : Fin (n + 1) → A) (i : Fin (n + 1)) :
    insertAt (TauCeti.deleteAt x i) i (x i) = x := by
  ext k
  refine Fin.succAboveCases (i := i) ?_ ?_ k
  · simp
  · intro j
    rw [insertAt_apply_succAbove, TauCeti.deleteAt_apply, Fin.deleteIdx_succ]

/-- The single-substitution error ball $B^{\mathrm{S}}(\mathbf{x})$ of words at Hamming distance
at most $1$ from $\mathbf{x}$. -/
def ballS {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun y ↦ hammingDist x y ≤ 1

@[simp]
theorem mem_ballS {n : ℕ} {x y : Fin n → ZMod 2} : y ∈ ballS x ↔ hammingDist x y ≤ 1 := by
  simp [ballS]

/-- The single-deletion error ball $B^{\mathrm{D}}(\mathbf{x})$ of length-$(n - 1)$ words obtained
by deleting one symbol from $\mathbf{x}$. -/
def ballD {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin (n - 1) → ZMod 2) :=
  Finset.univ.image fun d : Fin n ↦ TauCeti.deleteAt x d

@[simp]
theorem mem_ballD {n : ℕ} {x : Fin n → ZMod 2} {y : Fin (n - 1) → ZMod 2} :
    y ∈ ballD x ↔ ∃ d : Fin n, TauCeti.deleteAt x d = y := by
  simp [ballD]

/-- The single-insertion error ball $B^{\mathrm{I}}(\mathbf{x})$ of length-$(n + 1)$ words obtained
by inserting one symbol into $\mathbf{x}$. -/
def ballI {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin (n + 1) → ZMod 2) :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin (n + 1) × ZMod 2 ↦ insertAt x p.1 p.2

@[simp]
theorem mem_ballI {n : ℕ} {x : Fin n → ZMod 2} {y : Fin (n + 1) → ZMod 2} :
    y ∈ ballI x ↔ ∃ (i : Fin (n + 1)) (b : ZMod 2), insertAt x i b = y := by
  simp [ballI]

/-- Combined single-deletion or single-insertion error ball
$B^{\mathrm{DI}}(\mathbf{x}) = B^{\mathrm{D}}(\mathbf{x}) \sqcup B^{\mathrm{I}}(\mathbf{x})$. -/
def ballDI {n : ℕ} (x : Fin n → ZMod 2) :
    Finset ((Fin (n - 1) → ZMod 2) ⊕ (Fin (n + 1) → ZMod 2)) :=
  (ballD x).disjSum (ballI x)

theorem ballDI_def {n : ℕ} (x : Fin n → ZMod 2) :
    ballDI x = (ballD x).disjSum (ballI x) := by
  unfold ballDI
  rfl

/-- Combined single-substitution or single-deletion error ball
$B^{\mathrm{SD}}(\mathbf{x}) = B^{\mathrm{S}}(\mathbf{x}) \sqcup B^{\mathrm{D}}(\mathbf{x})$. -/
def ballSD {n : ℕ} (x : Fin n → ZMod 2) :
    Finset ((Fin n → ZMod 2) ⊕ (Fin (n - 1) → ZMod 2)) :=
  (ballS x).disjSum (ballD x)

theorem ballSD_def {n : ℕ} (x : Fin n → ZMod 2) :
    ballSD x = (ballS x).disjSum (ballD x) := by
  unfold ballSD
  rfl

/-- Combined single-substitution or single-insertion error ball
$B^{\mathrm{SI}}(\mathbf{x}) = B^{\mathrm{S}}(\mathbf{x}) \sqcup B^{\mathrm{I}}(\mathbf{x})$. -/
def ballSI {n : ℕ} (x : Fin n → ZMod 2) :
    Finset ((Fin n → ZMod 2) ⊕ (Fin (n + 1) → ZMod 2)) :=
  (ballS x).disjSum (ballI x)

theorem ballSI_def {n : ℕ} (x : Fin n → ZMod 2) :
    ballSI x = (ballS x).disjSum (ballI x) := by
  unfold ballSI
  rfl

/-- Combined single-edit error ball
$B^{\mathrm{edit}}(\mathbf{x}) = B^{\mathrm{S}}(\mathbf{x}) \sqcup B^{\mathrm{D}}(\mathbf{x})
\sqcup B^{\mathrm{I}}(\mathbf{x})$. -/
def ballEdit {n : ℕ} (x : Fin n → ZMod 2) :
    Finset ((Fin n → ZMod 2) ⊕ (Fin (n - 1) → ZMod 2) ⊕ (Fin (n + 1) → ZMod 2)) :=
  (ballS x).disjSum (ballDI x)

theorem ballEdit_def {n : ℕ} (x : Fin n → ZMod 2) :
    ballEdit x = (ballS x).disjSum (ballDI x) := by
  unfold ballEdit
  rfl

private theorem card_disjSum_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s₁ s₂ : Finset α) (t₁ t₂ : Finset β) :
    (s₁.disjSum t₁ ∩ s₂.disjSum t₂).card = (s₁ ∩ s₂).card + (t₁ ∩ t₂).card := by
  have h : s₁.disjSum t₁ ∩ s₂.disjSum t₂ = (s₁ ∩ s₂).disjSum (t₁ ∩ t₂) := by
    ext x
    cases x <;> simp
  rw [h, Finset.card_disjSum]

@[simp]
theorem card_ballDI_inter {n : ℕ} (x y : Fin n → ZMod 2) :
    (ballDI x ∩ ballDI y).card = (ballD x ∩ ballD y).card + (ballI x ∩ ballI y).card := by
  rw [ballDI_def, ballDI_def, card_disjSum_inter]

@[simp]
theorem card_ballSD_inter {n : ℕ} (x y : Fin n → ZMod 2) :
    (ballSD x ∩ ballSD y).card = (ballS x ∩ ballS y).card + (ballD x ∩ ballD y).card := by
  rw [ballSD_def, ballSD_def, card_disjSum_inter]

@[simp]
theorem card_ballSI_inter {n : ℕ} (x y : Fin n → ZMod 2) :
    (ballSI x ∩ ballSI y).card = (ballS x ∩ ballS y).card + (ballI x ∩ ballI y).card := by
  rw [ballSI_def, ballSI_def, card_disjSum_inter]

@[simp]
theorem card_ballEdit_inter {n : ℕ} (x y : Fin n → ZMod 2) :
    (ballEdit x ∩ ballEdit y).card =
      (ballS x ∩ ballS y).card + (ballD x ∩ ballD y).card + (ballI x ∩ ballI y).card := by
  rw [ballEdit_def, ballEdit_def, card_disjSum_inter, card_ballDI_inter, add_assoc]

/-! ### Channels, read coverage, and optimal redundancy -/

/-- The seven single-edit channels $B_2 \in \{B^{\mathrm{S}}, B^{\mathrm{D}}, B^{\mathrm{I}},
B^{\mathrm{DI}}, B^{\mathrm{SD}}, B^{\mathrm{SI}}, B^{\mathrm{edit}}\}$. -/
inductive EditChannel : Type
  | S
  | D
  | I
  | DI
  | SD
  | SI
  | edit
  deriving DecidableEq, Repr

/-- The ambient type of channel outputs for length-$n$ inputs under `B : EditChannel`. -/
@[expose] def EditChannel.Outcome (n : ℕ) : EditChannel → Type
  | .S => Fin n → ZMod 2
  | .D => Fin (n - 1) → ZMod 2
  | .I => Fin (n + 1) → ZMod 2
  | .DI => (Fin (n - 1) → ZMod 2) ⊕ (Fin (n + 1) → ZMod 2)
  | .SD => (Fin n → ZMod 2) ⊕ (Fin (n - 1) → ZMod 2)
  | .SI => (Fin n → ZMod 2) ⊕ (Fin (n + 1) → ZMod 2)
  | .edit => (Fin n → ZMod 2) ⊕ (Fin (n - 1) → ZMod 2) ⊕ (Fin (n + 1) → ZMod 2)

/-- The error ball $B_2(\mathbf{x})$ associated to `B : EditChannel`. -/
@[expose] def EditChannel.ball {n : ℕ} (B : EditChannel) (x : Fin n → ZMod 2) :
    Finset (B.Outcome n) :=
  match B with
  | .S => ballS x
  | .D => ballD x
  | .I => ballI x
  | .DI => ballDI x
  | .SD => ballSD x
  | .SI => ballSI x
  | .edit => ballEdit x

@[simp] theorem EditChannel.ball_S {n : ℕ} (x : Fin n → ZMod 2) :
    EditChannel.S.ball x = ballS x := rfl
@[simp] theorem EditChannel.ball_D {n : ℕ} (x : Fin n → ZMod 2) :
    EditChannel.D.ball x = ballD x := rfl
@[simp] theorem EditChannel.ball_I {n : ℕ} (x : Fin n → ZMod 2) :
    EditChannel.I.ball x = ballI x := rfl
@[simp] theorem EditChannel.ball_DI {n : ℕ} (x : Fin n → ZMod 2) :
    EditChannel.DI.ball x = ballDI x := rfl
@[simp] theorem EditChannel.ball_SD {n : ℕ} (x : Fin n → ZMod 2) :
    EditChannel.SD.ball x = ballSD x := rfl
@[simp] theorem EditChannel.ball_SI {n : ℕ} (x : Fin n → ZMod 2) :
    EditChannel.SI.ball x = ballSI x := rfl
@[simp] theorem EditChannel.ball_edit {n : ℕ} (x : Fin n → ZMod 2) :
    EditChannel.edit.ball x = ballEdit x := rfl

/-- The intersection cardinality $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})|$ for channel `B`. -/
def EditChannel.ballInterCard {n : ℕ} (B : EditChannel) (x y : Fin n → ZMod 2) : ℕ :=
  match B with
  | .S => (ballS x ∩ ballS y).card
  | .D => (ballD x ∩ ballD y).card
  | .I => (ballI x ∩ ballI y).card
  | .DI => (ballDI x ∩ ballDI y).card
  | .SD => (ballSD x ∩ ballSD y).card
  | .SI => (ballSI x ∩ ballSI y).card
  | .edit => (ballEdit x ∩ ballEdit y).card

@[simp] theorem EditChannel.ballInterCard_S {n : ℕ} (x y : Fin n → ZMod 2) :
    EditChannel.S.ballInterCard x y = (ballS x ∩ ballS y).card := by
  unfold EditChannel.ballInterCard; rfl
@[simp] theorem EditChannel.ballInterCard_D {n : ℕ} (x y : Fin n → ZMod 2) :
    EditChannel.D.ballInterCard x y = (ballD x ∩ ballD y).card := by
  unfold EditChannel.ballInterCard; rfl
@[simp] theorem EditChannel.ballInterCard_I {n : ℕ} (x y : Fin n → ZMod 2) :
    EditChannel.I.ballInterCard x y = (ballI x ∩ ballI y).card := by
  unfold EditChannel.ballInterCard; rfl
@[simp] theorem EditChannel.ballInterCard_DI {n : ℕ} (x y : Fin n → ZMod 2) :
    EditChannel.DI.ballInterCard x y = (ballDI x ∩ ballDI y).card := by
  unfold EditChannel.ballInterCard; rfl
@[simp] theorem EditChannel.ballInterCard_SD {n : ℕ} (x y : Fin n → ZMod 2) :
    EditChannel.SD.ballInterCard x y = (ballSD x ∩ ballSD y).card := by
  unfold EditChannel.ballInterCard; rfl
@[simp] theorem EditChannel.ballInterCard_SI {n : ℕ} (x y : Fin n → ZMod 2) :
    EditChannel.SI.ballInterCard x y = (ballSI x ∩ ballSI y).card := by
  unfold EditChannel.ballInterCard; rfl
@[simp] theorem EditChannel.ballInterCard_edit {n : ℕ} (x y : Fin n → ZMod 2) :
    EditChannel.edit.ballInterCard x y = (ballEdit x ∩ ballEdit y).card := by
  unfold EditChannel.ballInterCard; rfl

/-- The read coverage $\nu(\mathcal{C}; B_2) = \max\{|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| :
\mathbf{x}, \mathbf{y} \in \mathcal{C},\ \mathbf{x} \ne \mathbf{y}\}$. -/
noncomputable def readCoverage {n : ℕ} (B : EditChannel) (C : Finset (Fin n → ZMod 2)) : ℕ :=
  sSup {k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ B.ballInterCard x y = k}

private theorem bddAbove_ballInterCard_set {n : ℕ} (B : EditChannel)
    (C : Finset (Fin n → ZMod 2)) :
    BddAbove {k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ B.ballInterCard x y = k} := by
  refine ⟨(C.sup fun x ↦ (B.ball x).card), ?_⟩
  rintro k ⟨x, hx, y, _, _, rfl⟩
  have hle : B.ballInterCard x y ≤ (B.ball x).card := by
    cases B <;> simp only [EditChannel.ballInterCard_S, EditChannel.ballInterCard_D,
      EditChannel.ballInterCard_I, EditChannel.ballInterCard_DI, EditChannel.ballInterCard_SD,
      EditChannel.ballInterCard_SI, EditChannel.ballInterCard_edit, EditChannel.ball_S,
      EditChannel.ball_D, EditChannel.ball_I, EditChannel.ball_DI, EditChannel.ball_SD,
      EditChannel.ball_SI, EditChannel.ball_edit] <;> exact Finset.card_le_card inter_subset_left
  exact le_trans hle (Finset.le_sup (f := fun x ↦ (B.ball x).card) hx)

theorem ballInterCard_le_readCoverage {n : ℕ} (B : EditChannel) {C : Finset (Fin n → ZMod 2)}
    {x y : Fin n → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    B.ballInterCard x y ≤ readCoverage B C :=
  le_csSup (bddAbove_ballInterCard_set B C) ⟨x, hx, y, hy, hxy, rfl⟩

theorem readCoverage_lt_iff {n N : ℕ} (B : EditChannel) (C : Finset (Fin n → ZMod 2))
    (hN : 1 ≤ N) :
    readCoverage B C < N ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → B.ballInterCard x y < N := by
  constructor
  · intro h x hx y hy hxy
    exact lt_of_le_of_lt (ballInterCard_le_readCoverage B hx hy hxy) h
  · intro h
    unfold readCoverage
    by_cases hne : {k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ B.ballInterCard x y = k}.Nonempty
    · obtain ⟨x, hx, y, hy, hxy, heq⟩ := Nat.sSup_mem hne (bddAbove_ballInterCard_set B C)
      rw [← heq]
      exact h x hx y hy hxy
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.pos_of_ne_zero (by omega)

/-- A balanced $(n, N; B_2)$-reconstruction code: $\mathcal{C} \subseteq U_n$ with
$\nu(\mathcal{C}; B_2) < N$. -/
def IsBalancedReconstructionCode (n N : ℕ) (B : EditChannel)
    (C : Finset (Fin n → ZMod 2)) : Prop :=
  C ⊆ balancedWords n ∧ readCoverage B C < N

theorem isBalancedReconstructionCode_def (n N : ℕ) (B : EditChannel)
    (C : Finset (Fin n → ZMod 2)) :
    IsBalancedReconstructionCode n N B C ↔ C ⊆ balancedWords n ∧ readCoverage B C < N := by
  unfold IsBalancedReconstructionCode
  rfl

theorem isBalancedReconstructionCode_iff {n N : ℕ} (hN : 1 ≤ N) (B : EditChannel)
    (C : Finset (Fin n → ZMod 2)) :
    IsBalancedReconstructionCode n N B C ↔
      C ⊆ balancedWords n ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → B.ballInterCard x y < N := by
  rw [IsBalancedReconstructionCode, readCoverage_lt_iff B C hN]

/-- The maximum cardinality of a balanced $(n, N; B_2)$-reconstruction code. -/
noncomputable def maxBalancedReconSize (n N : ℕ) (B : EditChannel) : ℕ :=
  sSup {m : ℕ | ∃ C : Finset (Fin n → ZMod 2), IsBalancedReconstructionCode n N B C ∧ C.card = m}

theorem maxBalancedReconSize_def (n N : ℕ) (B : EditChannel) :
    maxBalancedReconSize n N B =
      sSup {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
        IsBalancedReconstructionCode n N B C ∧ C.card = m} := by
  unfold maxBalancedReconSize
  rfl

private theorem bddAbove_reconSize_set (n N : ℕ) (B : EditChannel) :
    BddAbove {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
      IsBalancedReconstructionCode n N B C ∧ C.card = m} := by
  refine ⟨n.choose (n / 2), ?_⟩
  rintro m ⟨C, hC, rfl⟩
  rw [← card_balancedWords]
  exact Finset.card_le_card hC.1

theorem card_le_maxBalancedReconSize {n N : ℕ} {B : EditChannel}
    {C : Finset (Fin n → ZMod 2)} (hC : IsBalancedReconstructionCode n N B C) :
    C.card ≤ maxBalancedReconSize n N B :=
  le_csSup (bddAbove_reconSize_set n N B) ⟨C, hC, rfl⟩

theorem exists_isBalancedReconstructionCode_card_eq {n N : ℕ} (hN : 1 ≤ N) (B : EditChannel) :
    ∃ C : Finset (Fin n → ZMod 2),
      IsBalancedReconstructionCode n N B C ∧ C.card = maxBalancedReconSize n N B := by
  have hne : {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
      IsBalancedReconstructionCode n N B C ∧ C.card = m}.Nonempty := by
    refine ⟨0, ∅, ?_, card_empty⟩
    rw [isBalancedReconstructionCode_iff hN]
    simp
  exact Nat.sSup_mem hne (bddAbove_reconSize_set n N B)

theorem one_le_maxBalancedReconSize (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (B : EditChannel) :
    1 ≤ maxBalancedReconSize n N B := by
  obtain ⟨x, hx⟩ := balancedWords_nonempty n
  have hcode : IsBalancedReconstructionCode n N B {x} := by
    rw [isBalancedReconstructionCode_iff hN]
    simp [hx]
  simpa using card_le_maxBalancedReconSize hcode

theorem maxBalancedReconSize_le_choose (n N : ℕ) (B : EditChannel) :
    maxBalancedReconSize n N B ≤ n.choose (n / 2) := by
  unfold maxBalancedReconSize
  by_cases hne : {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
      IsBalancedReconstructionCode n N B C ∧ C.card = m}.Nonempty
  · obtain ⟨C, hC, hcard⟩ := Nat.sSup_mem hne (bddAbove_reconSize_set n N B)
    rw [← hcard, ← card_balancedWords]
    exact Finset.card_le_card hC.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

theorem maxBalancedReconSize_eq_choose_of_readCoverage_lt {n N : ℕ} {B : EditChannel}
    (h : readCoverage B (balancedWords n) < N) :
    maxBalancedReconSize n N B = n.choose (n / 2) := by
  refine le_antisymm (maxBalancedReconSize_le_choose n N B) ?_
  rw [← card_balancedWords]
  exact card_le_maxBalancedReconSize ⟨Subset.rfl, h⟩

theorem maxBalancedReconSize_congr {n N : ℕ} (hN : 1 ≤ N) {B₁ B₂ : EditChannel}
    (h : ∀ x ∈ balancedWords n, ∀ y ∈ balancedWords n, x ≠ y →
      (B₁.ballInterCard x y < N ↔ B₂.ballInterCard x y < N)) :
    maxBalancedReconSize n N B₁ = maxBalancedReconSize n N B₂ := by
  have hset :
      {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
        IsBalancedReconstructionCode n N B₁ C ∧ C.card = m} =
      {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
        IsBalancedReconstructionCode n N B₂ C ∧ C.card = m} := by
    ext m
    simp only [Set.mem_ofPred_eq, isBalancedReconstructionCode_iff hN]
    constructor
    · rintro ⟨C, ⟨hsub, hcov⟩, rfl⟩
      exact ⟨C, ⟨hsub, fun x hx y hy hxy ↦
        (h x (hsub hx) y (hsub hy) hxy).mp (hcov x hx y hy hxy)⟩, rfl⟩
    · rintro ⟨C, ⟨hsub, hcov⟩, rfl⟩
      exact ⟨C, ⟨hsub, fun x hx y hy hxy ↦
        (h x (hsub hx) y (hsub hy) hxy).mpr (hcov x hx y hy hxy)⟩, rfl⟩
  simp [maxBalancedReconSize, hset]

/-- Redundancy $n - \log_2 |\mathcal{C}|$ of a code $\mathcal{C} \subseteq \mathbb{F}_2^n$. -/
noncomputable def codeRedundancy (n : ℕ) (C : Finset (Fin n → ZMod 2)) : ℝ :=
  (n : ℝ) - Real.logb 2 (C.card : ℝ)

theorem codeRedundancy_def (n : ℕ) (C : Finset (Fin n → ZMod 2)) :
    codeRedundancy n C = (n : ℝ) - Real.logb 2 (C.card : ℝ) := by
  unfold codeRedundancy
  rfl

/-- Optimal redundancy $\rho_b(n, N; B_2)$ of a balanced $(n, N; B_2)$-reconstruction code. -/
noncomputable def optBalancedRedundancy (n N : ℕ) (B : EditChannel) : ℝ :=
  (n : ℝ) - Real.logb 2 (maxBalancedReconSize n N B : ℝ)

theorem optBalancedRedundancy_def (n N : ℕ) (B : EditChannel) :
    optBalancedRedundancy n N B = (n : ℝ) - Real.logb 2 (maxBalancedReconSize n N B : ℝ) := by
  unfold optBalancedRedundancy
  rfl

/-- Redundancy $\Delta = n - \log_2 \binom{n}{n/2}$ of the full balanced space $U_n$. -/
noncomputable def balancedSpaceRedundancy (n : ℕ) : ℝ :=
  (n : ℝ) - Real.logb 2 (n.choose (n / 2) : ℝ)

theorem balancedSpaceRedundancy_def (n : ℕ) :
    balancedSpaceRedundancy n = (n : ℝ) - Real.logb 2 (n.choose (n / 2) : ℝ) := by
  unfold balancedSpaceRedundancy
  rfl

theorem optBalancedRedundancy_le_codeRedundancy {n N : ℕ} {B : EditChannel}
    {C : Finset (Fin n → ZMod 2)} (hne : C.Nonempty)
    (hC : IsBalancedReconstructionCode n N B C) :
    optBalancedRedundancy n N B ≤ codeRedundancy n C := by
  unfold optBalancedRedundancy codeRedundancy
  have hle : (C.card : ℝ) ≤ (maxBalancedReconSize n N B : ℝ) :=
    Nat.cast_le.mpr (card_le_maxBalancedReconSize hC)
  have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hlog : Real.logb 2 (C.card : ℝ) ≤ Real.logb 2 (maxBalancedReconSize n N B : ℝ) :=
    (Real.logb_le_logb (by norm_num) hpos (lt_of_lt_of_le hpos hle)).mpr hle
  linarith

theorem balancedSpaceRedundancy_le_optBalancedRedundancy (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (B : EditChannel) :
    balancedSpaceRedundancy n ≤ optBalancedRedundancy n N B := by
  unfold balancedSpaceRedundancy optBalancedRedundancy
  have hle : (maxBalancedReconSize n N B : ℝ) ≤ (n.choose (n / 2) : ℝ) :=
    Nat.cast_le.mpr (maxBalancedReconSize_le_choose n N B)
  have hpos : (0 : ℝ) < (maxBalancedReconSize n N B : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxBalancedReconSize n hN B)
  have hlog : Real.logb 2 (maxBalancedReconSize n N B : ℝ) ≤
      Real.logb 2 (n.choose (n / 2) : ℝ) :=
    (Real.logb_le_logb (by norm_num) hpos (lt_of_lt_of_le hpos hle)).mpr hle
  linarith

theorem optBalancedRedundancy_eq_balancedSpaceRedundancy_of_readCoverage_lt {n N : ℕ}
    {B : EditChannel} (h : readCoverage B (balancedWords n) < N) :
    optBalancedRedundancy n N B = balancedSpaceRedundancy n := by
  simp [optBalancedRedundancy, balancedSpaceRedundancy,
    maxBalancedReconSize_eq_choose_of_readCoverage_lt h]

/-! ### Confusable balanced words -/

/-- Alternating word $(10)^m$ of length $2m$. -/
def altList10 : ℕ → List (ZMod 2)
  | 0 => []
  | m + 1 => [1, 0] ++ altList10 m

@[simp]
theorem altList10_zero : altList10 0 = [] := by simp [altList10]

@[simp]
theorem altList10_succ (m : ℕ) : altList10 (m + 1) = [1, 0] ++ altList10 m := by simp [altList10]

/-- Alternating word $(01)^m$ of length $2m$. -/
def altList01 : ℕ → List (ZMod 2)
  | 0 => []
  | m + 1 => [0, 1] ++ altList01 m

@[simp]
theorem altList01_zero : altList01 0 = [] := by simp [altList01]

@[simp]
theorem altList01_succ (m : ℕ) : altList01 (m + 1) = [0, 1] ++ altList01 m := by simp [altList01]

@[simp]
theorem length_altList10 (m : ℕ) : (altList10 m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altList10, ih]; omega

@[simp]
theorem length_altList01 (m : ℕ) : (altList01 m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altList01, ih]; omega

/-- Two distinct words $\mathbf{x}, \mathbf{y} \in U_n$ are Type-A-confusable with $m \ge 1$ if
$\mathbf{x} = \mathbf{u}\mathbf{c}\mathbf{v}$ and $\mathbf{y} = \mathbf{u}\mathbf{c}'\mathbf{v}$
with $\{\mathbf{c}, \mathbf{c}'\} = \{(10)^m, (01)^m\}$. -/
def TypeAConfusable {n : ℕ} (x y : Fin n → ZMod 2) (m : ℕ) : Prop :=
  x ∈ balancedWords n ∧ y ∈ balancedWords n ∧ x ≠ y ∧ 1 ≤ m ∧
    ∃ u v : List (ZMod 2),
      (List.ofFn x = u ++ altList10 m ++ v ∧ List.ofFn y = u ++ altList01 m ++ v) ∨
      (List.ofFn x = u ++ altList01 m ++ v ∧ List.ofFn y = u ++ altList10 m ++ v)

theorem typeAConfusable_iff {n : ℕ} (x y : Fin n → ZMod 2) (m : ℕ) :
    TypeAConfusable x y m ↔
      x ∈ balancedWords n ∧ y ∈ balancedWords n ∧ x ≠ y ∧ 1 ≤ m ∧
        ∃ u v : List (ZMod 2),
          (List.ofFn x = u ++ altList10 m ++ v ∧ List.ofFn y = u ++ altList01 m ++ v) ∨
          (List.ofFn x = u ++ altList01 m ++ v ∧ List.ofFn y = u ++ altList10 m ++ v) := by
  unfold TypeAConfusable
  rfl

/-- Two distinct words $\mathbf{x}, \mathbf{y} \in U_n$ are Type-B-confusable with $m \ge 2$ if
$\mathbf{x} = \mathbf{u}\mathbf{c}\mathbf{v}$ and $\mathbf{y} = \mathbf{u}\mathbf{c}'\mathbf{v}$
with $\{\mathbf{c}, \mathbf{c}'\} \in \{\{01^m, 1^m0\}, \{10^m, 0^m1\}\}$. -/
def TypeBConfusable {n : ℕ} (x y : Fin n → ZMod 2) (m : ℕ) : Prop :=
  x ∈ balancedWords n ∧ y ∈ balancedWords n ∧ x ≠ y ∧ 2 ≤ m ∧
    ∃ u v : List (ZMod 2),
      (List.ofFn x = u ++ (0 :: List.replicate m 1) ++ v ∧
        List.ofFn y = u ++ (List.replicate m 1 ++ [0]) ++ v) ∨
      (List.ofFn x = u ++ (List.replicate m 1 ++ [0]) ++ v ∧
        List.ofFn y = u ++ (0 :: List.replicate m 1) ++ v) ∨
      (List.ofFn x = u ++ (1 :: List.replicate m 0) ++ v ∧
        List.ofFn y = u ++ (List.replicate m 0 ++ [1]) ++ v) ∨
      (List.ofFn x = u ++ (List.replicate m 0 ++ [1]) ++ v ∧
        List.ofFn y = u ++ (1 :: List.replicate m 0) ++ v)

theorem typeBConfusable_iff {n : ℕ} (x y : Fin n → ZMod 2) (m : ℕ) :
    TypeBConfusable x y m ↔
      x ∈ balancedWords n ∧ y ∈ balancedWords n ∧ x ≠ y ∧ 2 ≤ m ∧
        ∃ u v : List (ZMod 2),
          (List.ofFn x = u ++ (0 :: List.replicate m 1) ++ v ∧
            List.ofFn y = u ++ (List.replicate m 1 ++ [0]) ++ v) ∨
          (List.ofFn x = u ++ (List.replicate m 1 ++ [0]) ++ v ∧
            List.ofFn y = u ++ (0 :: List.replicate m 1) ++ v) ∨
          (List.ofFn x = u ++ (1 :: List.replicate m 0) ++ v ∧
            List.ofFn y = u ++ (List.replicate m 0 ++ [1]) ++ v) ∨
          (List.ofFn x = u ++ (List.replicate m 0 ++ [1]) ++ v ∧
            List.ofFn y = u ++ (1 :: List.replicate m 0) ++ v) := by
  unfold TypeBConfusable
  rfl

/-! ### Balanced VT codes, periodic-free sets, inversions, and balanced Levenshtein codes -/

/-- The balanced Varshamov–Tenengolts code
$BVT_a(n) = \{\mathbf{x} \in U_n : \sum_{i=1}^n i x_i \equiv a \pmod{n + 1}\}$. -/
def bvtCode (n : ℕ) (a : ZMod (n + 1)) : Finset (Fin n → ZMod 2) :=
  (balancedWords n).filter fun x ↦ (TauCeti.vtSyndrome 1 x : ZMod (n + 1)) = a

@[simp]
theorem mem_bvtCode {n : ℕ} {a : ZMod (n + 1)} {x : Fin n → ZMod 2} :
    x ∈ bvtCode n a ↔ x ∈ balancedWords n ∧ (TauCeti.vtSyndrome 1 x : ZMod (n + 1)) = a := by
  simp [bvtCode]

theorem mem_vtCode_of_mem_bvtCode {n : ℕ} {a : ZMod (n + 1)} {x : Fin n → ZMod 2}
    (hx : x ∈ bvtCode n a) : x ∈ TauCeti.vtCode n a := by
  rw [TauCeti.mem_vtCode_iff]
  exact (mem_bvtCode.mp hx).2

/-- A word $\mathbf{u} \in \mathbb{F}_2^m$ has period $\ell$ ($1 \le \ell < m$) if $\ell$ is the
smallest positive integer such that $u_i = u_{i+\ell}$ for all $1 \le i \le m - \ell$. -/
def HasPeriod {m : ℕ} (u : Fin m → ZMod 2) (l : ℕ) : Prop :=
  1 ≤ l ∧ l < m ∧
    (∀ i : ℕ, (hi : i + l < m) → u ⟨i, by omega⟩ = u ⟨i + l, hi⟩) ∧
    ∀ l' : ℕ, 1 ≤ l' → l' < l →
      ¬ ∀ i : ℕ, (hi : i + l' < m) → u ⟨i, by omega⟩ = u ⟨i + l', hi⟩

theorem hasPeriod_iff {m : ℕ} (u : Fin m → ZMod 2) (l : ℕ) :
    HasPeriod u l ↔
      1 ≤ l ∧ l < m ∧
        (∀ i : ℕ, (hi : i + l < m) → u ⟨i, by omega⟩ = u ⟨i + l, hi⟩) ∧
        ∀ l' : ℕ, 1 ≤ l' → l' < l →
          ¬ ∀ i : ℕ, (hi : i + l' < m) → u ⟨i, by omega⟩ = u ⟨i + l', hi⟩ := by
  unfold HasPeriod
  rfl

/-- The set $\mathcal{R}_2^b(n, \ell, m)$ of balanced words $\mathbf{c} \in U_n$ such that every
$\ell'$-periodic ($\ell' \le \ell$) contiguous subword of $\mathbf{c}$ has length at most $m$. -/
noncomputable def periodicFreeBalancedWords (n l m : ℕ) : Finset (Fin n → ZMod 2) := by
  classical
  exact (balancedWords n).filter fun c ↦
    ∀ (k s : ℕ) (hk : s + k ≤ n) (l' : ℕ), l' ≤ l →
      HasPeriod (fun i : Fin k ↦ c ⟨s + i.val, by omega⟩) l' → k ≤ m

@[simp]
theorem mem_periodicFreeBalancedWords {n l m : ℕ} {c : Fin n → ZMod 2} :
    c ∈ periodicFreeBalancedWords n l m ↔
      c ∈ balancedWords n ∧
        ∀ (k s : ℕ) (hk : s + k ≤ n) (l' : ℕ), l' ≤ l →
          HasPeriod (fun i : Fin k ↦ c ⟨s + i.val, by omega⟩) l' → k ≤ m := by
  classical
  simp [periodicFreeBalancedWords]

/-- The inversion number $\mathrm{Inv}(\mathbf{x}) = |\{(i, j) : 1 \le i < j \le n,\ x_i > x_j\}|$
of a binary word $\mathbf{x} \in \mathbb{F}_2^n$. -/
def inversionCount {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ x p.1 = 1 ∧ x p.2 = 0).card

theorem inversionCount_def {n : ℕ} (x : Fin n → ZMod 2) :
    inversionCount x = ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ x p.1 = 1 ∧ x p.2 = 0).card := by
  unfold inversionCount
  rfl

/-- The balanced Levenshtein code
$BLT_a(n) = \{\mathbf{x} \in U_n : \sum_{i=1}^n i x_i \equiv a \pmod{2n}\}$. -/
def bltCode (n : ℕ) (a : ZMod (2 * n)) : Finset (Fin n → ZMod 2) :=
  (balancedWords n).filter fun x ↦ (TauCeti.vtSyndrome 1 x : ZMod (2 * n)) = a

@[simp]
theorem mem_bltCode {n : ℕ} {a : ZMod (2 * n)} {x : Fin n → ZMod 2} :
    x ∈ bltCode n a ↔ x ∈ balancedWords n ∧ (TauCeti.vtSyndrome 1 x : ZMod (2 * n)) = a := by
  simp [bltCode]

end Papers.arxiv_2207_00832
