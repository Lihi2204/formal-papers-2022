module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikio Fujiwara, Hiroki Hashimoto, Kazuaki
   Doi, Mamiko Kujiraoka, Yoshimichi Tanizawa, Yusuke Ishida, Masahide Sasaki, Masao Nagasaki,
   "Secure secondary utilization system of genomic data using quantum secure cloud",
   arXiv:2211.16450, https://arxiv.org/abs/2211.16450, DOI:
   https://doi.org/10.1038/s41598-022-22804-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Scheme
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Data.FinEnum
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# (2, 3) XOR-Based Threshold Secret Sharing in the Quantum Secure Cloud

Formalization of the `(2, 3)` XOR-based threshold secret sharing scheme from
Fujiwara et al., *Secure secondary utilization system of genomic data using quantum secure cloud*,
`arXiv:2211.16450` (Section "Distributed System in Service Layer", `paper.md` lines 83–87).

For a secret `S = S₁ · S₂` split into two equal-length `n`-bit blocks and uniform randomness
`R = R₁ · R₂` of the same bit-length, the three shares are:
- `A = (S₁ ⊕ R₁, S₂ ⊕ R₂ ⊕ R₁)`
- `B = (S₁ ⊕ R₁ ⊕ R₂, S₂ ⊕ R₂)`
- `C = (R₁, R₂)`

## Main definitions

- `Papers.arxiv_2211_16450.ShareHolder`: the three share-holder nodes `A`, `B`, `C`.
- `Papers.arxiv_2211_16450.BlockPair`: pairs of equal-length `n`-bit blocks `S₁ · S₂`.
- `Papers.arxiv_2211_16450.xorShare`, `Papers.arxiv_2211_16450.xorReconstruct`: sharing and
  deterministic coalition reconstruction maps.
- `Papers.arxiv_2211_16450.xorSecretSharing`: instantiation of
  `Cslib.Crypto.Protocols.SecretSharing.Scheme`.
- `Papers.arxiv_2211_16450.xorAccessScheme`: instantiation of
  `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` over `AccessStructure.threshold ShareHolder 2`
  with uniform randomness.
- `Papers.arxiv_2211_16450.xorSecretSharingBits`: the same scheme on concatenated `BitVec (n + n)`
  bitstrings via `splitHalf`.

## Main results

- `reconstructAB_correct`, `reconstructAC_correct`, `reconstructBC_correct`,
  `xorReconstruct_correct`: deterministic reconstruction from every pair (and all 3) of shares.
- `recoverRandomnessAB_correct`: any two shares also uniquely determine the randomness `R`.
- `xorShare_uniform`: each individual share is uniformly distributed over `BlockPair n`,
  independently of the secret.
- `xorSecretSharing_perfectlyPrivate`, `xorAccessScheme_perfectlyPrivate`,
  `xorAccessScheme_statisticallyPrivate_zero`: perfect information-theoretic privacy for all
  unauthorized coalitions (`|t| < 2`).
- `xorAccessScheme_mutualInfo_unauthorized_eq_zero`,
  `xorAccessScheme_conditionalEntropy_authorized_eq_zero`,
  `xorAccessScheme_mutualInfo_authorized_eq_entropy`: Shannon mutual-information and conditional
  entropy characterizations.
- `xorShare_entropy_eq_two_mul_length`: ideal information rate (`2 * n` bits per share).
- `xorShare_xor_homomorphic` and `not_add_homomorphic`: bitwise-XOR linearity vs. failure of
  modular arithmetic additive homomorphism for `n ≥ 2` (`paper.md` line 87).
-/

public section

namespace Papers.arxiv_2211_16450

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF

/-! ### Share holders and block-pair carrier -/

/-- The three share-holder nodes `A`, `B`, `C` in the `(2, 3)` threshold scheme
(`paper.md` lines 83–85). -/
inductive ShareHolder : Type
  | /-- Share holder A (co-located with the data owner). -/ A
  | /-- Share holder B. -/ B
  | /-- Share holder C. -/ C
  deriving DecidableEq

/-- Explicit equivalence between `ShareHolder` and `Fin 3`. -/
def shareHolderEquivFin3 : ShareHolder ≃ Fin 3 where
  toFun
    | .A => 0
    | .B => 1
    | .C => 2
  invFun
    | ⟨0, _⟩ => .A
    | ⟨1, _⟩ => .B
    | ⟨2, _⟩ => .C
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ShareHolder :=
  Fintype.ofEquiv (Fin 3) shareHolderEquivFin3.symm

instance : Nonempty ShareHolder := ⟨.A⟩

/-- There are exactly three share holders (`A`, `B`, `C`). -/
@[simp]
theorem card_shareHolder : Fintype.card ShareHolder = 3 := by
  rw [Fintype.card_congr shareHolderEquivFin3, Fintype.card_fin]

/-- A `2 * n`-bit datum `S = S₁ · S₂` represented as two equal-length `n`-bit blocks
(`paper.md` line 85). -/
abbrev BlockPair (n : ℕ) : Type := BitVec n × BitVec n

/-- Componentwise bitwise XOR on `BlockPair n`. -/
def xorPair {n : ℕ} (x y : BlockPair n) : BlockPair n :=
  (x.1 ^^^ y.1, x.2 ^^^ y.2)

/-- Componentwise modular addition on `BlockPair n` (addition in `BitVec n`, i.e., modulo `2^n`). -/
def addPair {n : ℕ} (x y : BlockPair n) : BlockPair n :=
  (x.1 + y.1, x.2 + y.2)

/-- First component of `xorPair`. -/
@[simp]
theorem xorPair_fst {n : ℕ} (x y : BlockPair n) : (xorPair x y).1 = x.1 ^^^ y.1 := by rfl

/-- Second component of `xorPair`. -/
@[simp]
theorem xorPair_snd {n : ℕ} (x y : BlockPair n) : (xorPair x y).2 = x.2 ^^^ y.2 := by rfl

/-- First component of `addPair`. -/
@[simp]
theorem addPair_fst {n : ℕ} (x y : BlockPair n) : (addPair x y).1 = x.1 + y.1 := by rfl

/-- Second component of `addPair`. -/
@[simp]
theorem addPair_snd {n : ℕ} (x y : BlockPair n) : (addPair x y).2 = x.2 + y.2 := by rfl

/-- Cardinality of `BlockPair n` is `2 ^ (2 * n)`. -/
theorem card_blockPair (n : ℕ) : Fintype.card (BlockPair n) = 2 ^ (2 * n) := by
  rw [Fintype.card_prod, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec, ← pow_add, two_mul]

/-! ### Sharing and reconstruction maps -/

/-- Share `A = (S₁ ⊕ R₁) · (S₂ ⊕ R₂ ⊕ R₁)` (`paper.md` line 85). -/
def shareA {n : ℕ} (r s : BlockPair n) : BlockPair n :=
  (s.1 ^^^ r.1, s.2 ^^^ r.2 ^^^ r.1)

/-- Share `B = (S₁ ⊕ R₁ ⊕ R₂) · (S₂ ⊕ R₂)` (`paper.md` line 85). -/
def shareB {n : ℕ} (r s : BlockPair n) : BlockPair n :=
  (s.1 ^^^ r.1 ^^^ r.2, s.2 ^^^ r.2)

/-- Share `C = R₁ · R₂` (`paper.md` line 85). -/
def shareC {n : ℕ} (r _s : BlockPair n) : BlockPair n :=
  (r.1, r.2)

/-- The `(2, 3)` XOR sharing algorithm assigning `A`, `B`, `C` (`paper.md` line 85). -/
def xorShare (n : ℕ) (r s : BlockPair n) : ShareHolder → BlockPair n
  | .A => shareA r s
  | .B => shareB r s
  | .C => shareC r s

/-- Share `A` evaluation of `xorShare`. -/
@[simp]
theorem xorShare_A {n : ℕ} (r s : BlockPair n) : xorShare n r s .A = shareA r s := by rfl

/-- Share `B` evaluation of `xorShare`. -/
@[simp]
theorem xorShare_B {n : ℕ} (r s : BlockPair n) : xorShare n r s .B = shareB r s := by rfl

/-- Share `C` evaluation of `xorShare`. -/
@[simp]
theorem xorShare_C {n : ℕ} (r s : BlockPair n) : xorShare n r s .C = shareC r s := by rfl

/-- Reconstruct secret `(S₁, S₂)` from shares `A` and `B`:
`R₁ = A₂ ⊕ B₂`, `R₂ = A₁ ⊕ B₁`, so `S₁ = A₁ ⊕ A₂ ⊕ B₂` and `S₂ = B₂ ⊕ A₁ ⊕ B₁`. -/
def reconstructAB {n : ℕ} (a b : BlockPair n) : BlockPair n :=
  (a.1 ^^^ a.2 ^^^ b.2, b.2 ^^^ a.1 ^^^ b.1)

/-- Reconstruct secret `(S₁, S₂)` from shares `A` and `C`:
`S₁ = A₁ ⊕ C₁` and `S₂ = A₂ ⊕ C₂ ⊕ C₁`. -/
def reconstructAC {n : ℕ} (a c : BlockPair n) : BlockPair n :=
  (a.1 ^^^ c.1, a.2 ^^^ c.2 ^^^ c.1)

/-- Reconstruct secret `(S₁, S₂)` from shares `B` and `C`:
`S₁ = B₁ ⊕ C₁ ⊕ C₂` and `S₂ = B₂ ⊕ C₂`. -/
def reconstructBC {n : ℕ} (b c : BlockPair n) : BlockPair n :=
  (b.1 ^^^ c.1 ^^^ c.2, b.2 ^^^ c.2)

/-- Recover the randomness `(R₁, R₂)` directly from shares `A` and `B`. -/
def recoverRandomnessAB {n : ℕ} (a b : BlockPair n) : BlockPair n :=
  (a.2 ^^^ b.2, a.1 ^^^ b.1)

/-- Deterministic coalition reconstruction map for any subset of `{A, B, C}`. -/
def xorReconstruct (n : ℕ) (t : Finset ShareHolder)
    (v : t → BlockPair n) : BlockPair n :=
  if hA : ShareHolder.A ∈ t then
    if hB : ShareHolder.B ∈ t then
      reconstructAB (v ⟨ShareHolder.A, hA⟩) (v ⟨ShareHolder.B, hB⟩)
    else if hC : ShareHolder.C ∈ t then
      reconstructAC (v ⟨ShareHolder.A, hA⟩) (v ⟨ShareHolder.C, hC⟩)
    else
      (0, 0)
  else if hB : ShareHolder.B ∈ t then
    if hC : ShareHolder.C ∈ t then
      reconstructBC (v ⟨ShareHolder.B, hB⟩) (v ⟨ShareHolder.C, hC⟩)
    else
      (0, 0)
  else
    (0, 0)

/-! ### Deterministic correctness of all authorized coalitions -/

/-- Shares `A` and `B` deterministically reconstruct `S` for all randomness `R`. -/
theorem reconstructAB_correct {n : ℕ} (r s : BlockPair n) :
    reconstructAB (shareA r s) (shareB r s) = s := by
  ext : 1
  · simp only [reconstructAB, shareA, shareB]
    calc
      (s.1 ^^^ r.1) ^^^ (s.2 ^^^ r.2 ^^^ r.1) ^^^ (s.2 ^^^ r.2)
        = (s.1 ^^^ (r.1 ^^^ r.1)) ^^^ ((s.2 ^^^ r.2) ^^^ (s.2 ^^^ r.2)) := by ac_rfl
      _ = s.1 := by simp
  · simp only [reconstructAB, shareA, shareB]
    calc
      (s.2 ^^^ r.2) ^^^ (s.1 ^^^ r.1) ^^^ (s.1 ^^^ r.1 ^^^ r.2)
        = (s.2 ^^^ (r.2 ^^^ r.2)) ^^^ ((s.1 ^^^ r.1) ^^^ (s.1 ^^^ r.1)) := by ac_rfl
      _ = s.2 := by simp

/-- Shares `A` and `C` deterministically reconstruct `S` for all randomness `R`. -/
theorem reconstructAC_correct {n : ℕ} (r s : BlockPair n) :
    reconstructAC (shareA r s) (shareC r s) = s := by
  ext : 1
  · simp only [reconstructAC, shareA, shareC, xor_cancel_right]
  · simp only [reconstructAC, shareA, shareC]
    calc
      (s.2 ^^^ r.2 ^^^ r.1) ^^^ r.2 ^^^ r.1
        = s.2 ^^^ (r.2 ^^^ r.2) ^^^ (r.1 ^^^ r.1) := by ac_rfl
      _ = s.2 := by simp

/-- Shares `B` and `C` deterministically reconstruct `S` for all randomness `R`. -/
theorem reconstructBC_correct {n : ℕ} (r s : BlockPair n) :
    reconstructBC (shareB r s) (shareC r s) = s := by
  ext : 1
  · simp only [reconstructBC, shareB, shareC]
    calc
      (s.1 ^^^ r.1 ^^^ r.2) ^^^ r.1 ^^^ r.2
        = s.1 ^^^ (r.1 ^^^ r.1) ^^^ (r.2 ^^^ r.2) := by ac_rfl
      _ = s.1 := by simp
  · simp only [reconstructBC, shareB, shareC, xor_cancel_right]

/-- Shares `A` and `B` also uniquely recover the randomness `R = (R₁, R₂)` (and thus `C`). -/
theorem recoverRandomnessAB_correct {n : ℕ} (r s : BlockPair n) :
    recoverRandomnessAB (shareA r s) (shareB r s) = r := by
  ext : 1
  · simp only [recoverRandomnessAB, shareA, shareB]
    calc
      (s.2 ^^^ r.2 ^^^ r.1) ^^^ (s.2 ^^^ r.2)
        = r.1 ^^^ ((s.2 ^^^ r.2) ^^^ (s.2 ^^^ r.2)) := by ac_rfl
      _ = r.1 := by simp
  · simp only [recoverRandomnessAB, shareA, shareB]
    calc
      (s.1 ^^^ r.1) ^^^ (s.1 ^^^ r.1 ^^^ r.2)
        = r.2 ^^^ ((s.1 ^^^ r.1) ^^^ (s.1 ^^^ r.1)) := by ac_rfl
      _ = r.2 := by simp

private theorem mem_two_of_two_le_card {t : Finset ShareHolder} (ht : 2 ≤ t.card) :
    (ShareHolder.A ∈ t ∧ ShareHolder.B ∈ t) ∨
    (ShareHolder.A ∈ t ∧ ShareHolder.C ∈ t) ∨
    (ShareHolder.B ∈ t ∧ ShareHolder.C ∈ t) := by
  by_contra h
  push Not at h
  obtain ⟨hAB, hAC, hBC⟩ := h
  have hsub : t.card ≤ 1 := by
    by_cases hA : ShareHolder.A ∈ t
    · have hsub' : t ⊆ {ShareHolder.A} := by
        intro x hx
        cases x with
        | A => simp
        | B => exact absurd hx (hAB hA)
        | C => exact absurd hx (hAC hA)
      exact (Finset.card_le_card hsub').trans (by simp)
    · by_cases hB : ShareHolder.B ∈ t
      · have hsub' : t ⊆ {ShareHolder.B} := by
          intro x hx
          cases x with
          | A => exact absurd hx hA
          | B => simp
          | C => exact absurd hx (hBC hB)
        exact (Finset.card_le_card hsub').trans (by simp)
      · have hsub' : t ⊆ {ShareHolder.C} := by
          intro x hx
          cases x with
          | A => exact absurd hx hA
          | B => exact absurd hx hB
          | C => simp
        exact (Finset.card_le_card hsub').trans (by simp)
  omega

/-- Every coalition of size at least `2` deterministically reconstructs the secret `s` for every
randomness seed `r`. -/
theorem xorReconstruct_correct (n : ℕ) (r s : BlockPair n) {t : Finset ShareHolder}
    (ht : 2 ≤ t.card) :
    xorReconstruct n t (fun i => xorShare n r s i.1) = s := by
  rcases mem_two_of_two_le_card ht with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
  · simp only [xorReconstruct, hA, hB, ↓reduceDIte, xorShare_A, xorShare_B]
    exact reconstructAB_correct r s
  · by_cases hB : ShareHolder.B ∈ t
    · simp only [xorReconstruct, hA, hB, ↓reduceDIte, xorShare_A, xorShare_B]
      exact reconstructAB_correct r s
    · simp only [xorReconstruct, hA, hB, hC, ↓reduceDIte, xorShare_A, xorShare_C]
      exact reconstructAC_correct r s
  · by_cases hA : ShareHolder.A ∈ t
    · simp only [xorReconstruct, hA, hB, ↓reduceDIte, xorShare_A, xorShare_B]
      exact reconstructAB_correct r s
    · simp only [xorReconstruct, hA, hB, hC, ↓reduceDIte, xorShare_B, xorShare_C]
      exact reconstructBC_correct r s

/-! ### Single-share uniformity and information-theoretic privacy -/

/-- For a fixed secret `s`, the map `r ↦ shareA r s` is a bijection on `BlockPair n`. -/
def shareAEquiv {n : ℕ} (s : BlockPair n) : BlockPair n ≃ BlockPair n where
  toFun r := shareA r s
  invFun a := (a.1 ^^^ s.1, a.2 ^^^ s.2 ^^^ a.1 ^^^ s.1)
  left_inv r := by
    ext : 1
    · simp only [shareA]
      calc
        (s.1 ^^^ r.1) ^^^ s.1 = r.1 ^^^ (s.1 ^^^ s.1) := by ac_rfl
        _ = r.1 := by simp
    · simp only [shareA]
      calc
        (s.2 ^^^ r.2 ^^^ r.1) ^^^ s.2 ^^^ (s.1 ^^^ r.1) ^^^ s.1
          = r.2 ^^^ (s.2 ^^^ s.2) ^^^ (r.1 ^^^ r.1) ^^^ (s.1 ^^^ s.1) := by ac_rfl
        _ = r.2 := by simp
  right_inv a := by
    ext : 1
    · simp only [shareA, xor_xor_cancel_comm_assoc]
    · simp only [shareA]
      calc
        s.2 ^^^ (a.2 ^^^ s.2 ^^^ a.1 ^^^ s.1) ^^^ (a.1 ^^^ s.1)
          = a.2 ^^^ (s.2 ^^^ s.2) ^^^ ((a.1 ^^^ s.1) ^^^ (a.1 ^^^ s.1)) := by ac_rfl
        _ = a.2 := by simp

/-- For a fixed secret `s`, the map `r ↦ shareB r s` is a bijection on `BlockPair n`. -/
def shareBEquiv {n : ℕ} (s : BlockPair n) : BlockPair n ≃ BlockPair n where
  toFun r := shareB r s
  invFun b := (b.1 ^^^ s.1 ^^^ b.2 ^^^ s.2, b.2 ^^^ s.2)
  left_inv r := by
    ext : 1
    · simp only [shareB]
      calc
        (s.1 ^^^ r.1 ^^^ r.2) ^^^ s.1 ^^^ (s.2 ^^^ r.2) ^^^ s.2
          = r.1 ^^^ (s.1 ^^^ s.1) ^^^ (r.2 ^^^ r.2) ^^^ (s.2 ^^^ s.2) := by ac_rfl
        _ = r.1 := by simp
    · simp only [shareB]
      calc
        (s.2 ^^^ r.2) ^^^ s.2 = r.2 ^^^ (s.2 ^^^ s.2) := by ac_rfl
        _ = r.2 := by simp
  right_inv b := by
    ext : 1
    · simp only [shareB]
      calc
        s.1 ^^^ (b.1 ^^^ s.1 ^^^ b.2 ^^^ s.2) ^^^ (b.2 ^^^ s.2)
          = b.1 ^^^ (s.1 ^^^ s.1) ^^^ ((b.2 ^^^ s.2) ^^^ (b.2 ^^^ s.2)) := by ac_rfl
        _ = b.1 := by simp
    · simp only [shareB, xor_xor_cancel_comm_assoc]

/-- For a fixed secret `s`, the map `r ↦ shareC r s` is the identity bijection on `BlockPair n`. -/
def shareCEquiv {n : ℕ} (_s : BlockPair n) : BlockPair n ≃ BlockPair n :=
  Equiv.refl (BlockPair n)

/-- For any party `p` and fixed secret `s`, `r ↦ xorShare n r s p` is a bijection on
`BlockPair n`. -/
def shareEquiv (n : ℕ) (p : ShareHolder) (s : BlockPair n) : BlockPair n ≃ BlockPair n :=
  match p with
  | .A => shareAEquiv s
  | .B => shareBEquiv s
  | .C => shareCEquiv s

@[simp]
theorem shareEquiv_apply (n : ℕ) (p : ShareHolder) (s r : BlockPair n) :
    shareEquiv n p s r = xorShare n r s p := by
  cases p <;> rfl

/-- Under uniform randomness `R ← uniformOfFintype (BlockPair n)`, each individual share `A`, `B`,
or `C` is uniformly distributed on `BlockPair n`, independently of the secret `s`. -/
theorem xorShare_uniform (n : ℕ) (p : ShareHolder) (s : BlockPair n) :
    (uniformOfFintype (BlockPair n)).map (fun r => xorShare n r s p) =
      uniformOfFintype (BlockPair n) := by
  have hfn : (fun r => xorShare n r s p) = ⇑(shareEquiv n p s) := by
    ext r : 1
    exact (shareEquiv_apply n p s r).symm
  rw [hfn]
  exact uniformOfFintype_map_equiv (shareEquiv n p s)

/-- Every unauthorized coalition (`|t| < 2`) observes a view distribution that is independent of
the secret. -/
theorem xorShare_viewDist_indist (n : ℕ) {t : Finset ShareHolder} (ht : ¬ 2 ≤ t.card)
    (s₀ s₁ : BlockPair n) :
    viewDistOf (uniformOfFintype (BlockPair n)) (xorShare n) t s₀ =
      viewDistOf (uniformOfFintype (BlockPair n)) (xorShare n) t s₁ := by
  have hcard : t.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨p, hsub⟩
  by_cases hne : t.Nonempty
  · have hteq : t = {p} := by
      ext x
      constructor
      · intro hx; exact hsub hx
      · intro hx
        rw [Finset.mem_singleton] at hx
        subst hx
        obtain ⟨y, hy⟩ := hne
        have hy' := Finset.mem_singleton.mp (hsub hy)
        rwa [← hy']
    subst hteq
    let evalEquiv : (({p} : Finset ShareHolder) → BlockPair n) ≃ BlockPair n :=
      { toFun := fun f => f ⟨p, Finset.mem_singleton_self p⟩
        invFun := fun x _ => x
        left_inv := fun f => by
          funext ⟨x, hx⟩
          have hx' : x = p := Finset.mem_singleton.mp hx
          subst hx'
          rfl
        right_inv := fun _ => rfl }
    have hview (s : BlockPair n) :
        viewDistOf (uniformOfFintype (BlockPair n)) (xorShare n) {p} s =
          (uniformOfFintype (BlockPair n)).map evalEquiv.symm := by
      have hcomp : (fun r => (fun i : ({p} : Finset ShareHolder) => xorShare n r s i.1)) =
          (evalEquiv.symm ∘ fun r => xorShare n r s p) := by
        funext r ⟨x, hx⟩
        have hx' : x = p := Finset.mem_singleton.mp hx
        subst hx'
        rfl
      change PMF.map (fun r => (fun i : ({p} : Finset ShareHolder) => xorShare n r s i.1))
          (uniformOfFintype (BlockPair n)) = _
      rw [hcomp, ← PMF.map_comp, xorShare_uniform n p s]
    rw [hview s₀, hview s₁]
  · have hempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hempty
    have hfn : (fun r => (fun i : (∅ : Finset ShareHolder) => xorShare n r s₀ i.1)) =
        (fun r => (fun i : (∅ : Finset ShareHolder) => xorShare n r s₁ i.1)) := by
      funext r ⟨x, hx⟩
      exact absurd hx (Finset.notMem_empty x)
    exact congrArg (PMF.map · (uniformOfFintype (BlockPair n))) hfn

/-! ### Canonical `Cslib` and `CslibFrontier` secret-sharing scheme instances -/

/-- The `(2, 3)` XOR-based threshold secret sharing scheme (`paper.md` lines 83–85) instantiated
as a `Cslib.Crypto.Protocols.SecretSharing.Scheme`. -/
noncomputable def xorSecretSharing (n : ℕ) :
    Scheme (BlockPair n) (BlockPair n) ShareHolder (BlockPair n) where
  gen := uniformOfFintype (BlockPair n)
  share := xorShare n
  reconstruct := xorReconstruct n
  authorized t := 2 ≤ t.card
  authorized_mono _ _ hst hs := hs.trans (Finset.card_le_card hst)
  correct r s _ ht := xorReconstruct_correct n r s ht
  view_indist _ ht s₀ s₁ := xorShare_viewDist_indist n ht s₀ s₁

/-- Authorized coalitions in `xorSecretSharing` are those of size at least `2`. -/
@[simp]
theorem xorSecretSharing_authorized_iff (n : ℕ) (t : Finset ShareHolder) :
    (xorSecretSharing n).authorized t ↔ 2 ≤ t.card := by
  rfl

/-- Sharing map of `xorSecretSharing`. -/
@[simp]
theorem xorSecretSharing_share (n : ℕ) (r s : BlockPair n) (p : ShareHolder) :
    (xorSecretSharing n).share r s p = xorShare n r s p := by
  rfl

/-- The `(2, 3)` XOR secret sharing scheme achieves perfect posterior privacy
(information-theoretic security, `paper.md` line 83). -/
theorem xorSecretSharing_perfectlyPrivate (n : ℕ) :
    (xorSecretSharing n).PerfectlyPrivate :=
  (xorSecretSharing n).perfectlyPrivate

/-- The `(2, 3)` XOR-based threshold secret sharing scheme instantiated as a `CslibFrontier`
`AccessScheme` over `AccessStructure.threshold ShareHolder 2` and uniform randomness. -/
noncomputable def xorAccessScheme (n : ℕ) :
    AccessScheme (BlockPair n) (BlockPair n) ShareHolder (fun _ => BlockPair n) where
  access := AccessStructure.threshold ShareHolder 2
  sources := SourceClass.singleton (uniformOfFintype (BlockPair n))
  share := xorShare n
  reconstruct := xorReconstruct n
  correct r s _ ht := xorReconstruct_correct n r s ht
  view_indist P hP _ ht s₀ s₁ := by
    rw [Set.mem_singleton_iff.mp hP]
    exact xorShare_viewDist_indist n ht s₀ s₁

/-- Access structure of `xorAccessScheme`. -/
@[simp]
theorem xorAccessScheme_access (n : ℕ) :
    (xorAccessScheme n).access = AccessStructure.threshold ShareHolder 2 := by
  rfl

/-- Source class of `xorAccessScheme`. -/
@[simp]
theorem xorAccessScheme_sources (n : ℕ) :
    (xorAccessScheme n).sources = SourceClass.singleton (uniformOfFintype (BlockPair n)) := by
  rfl

/-- Sharing map of `xorAccessScheme`. -/
@[simp]
theorem xorAccessScheme_share (n : ℕ) :
    (xorAccessScheme n).share = xorShare n := by
  rfl

/-- `xorAccessScheme` satisfies universal deterministic correctness. -/
theorem xorAccessScheme_perfectlyCorrect (n : ℕ) :
    PerfectlyCorrect (AccessStructure.threshold ShareHolder 2) (xorShare n) (xorReconstruct n) :=
  (xorAccessScheme n).perfectlyCorrect

/-- `xorAccessScheme` satisfies perfect posterior privacy. -/
theorem xorAccessScheme_perfectlyPrivate (n : ℕ) :
    (xorAccessScheme n).PerfectlyPrivate :=
  (xorAccessScheme n).perfectlyPrivate

/-- `xorAccessScheme` is statistically `0`-private. -/
theorem xorAccessScheme_statisticallyPrivate_zero (n : ℕ) :
    StatisticallyPrivate (AccessStructure.threshold ShareHolder 2)
      (SourceClass.singleton (uniformOfFintype (BlockPair n))) (xorShare n) 0 :=
  (xorAccessScheme n).statisticallyPrivate_zero

/-! ### Shannon entropy, mutual information, and ideal information rate -/

/-- Any unauthorized coalition (`|t| < 2`) has zero Shannon mutual information with the secret
for every secret prior distribution `secretDist`. -/
theorem xorAccessScheme_mutualInfo_unauthorized_eq_zero (n : ℕ)
    {t : Finset ShareHolder} (ht : ¬ 2 ≤ t.card) (secretDist : PMF (BlockPair n)) :
    mutualInfo (jointSecretView (uniformOfFintype (BlockPair n)) (xorShare n) t secretDist) = 0 :=
  (xorAccessScheme n).mutualInfo_view_eq_zero (Set.mem_singleton _) ht secretDist

/-- Any authorized coalition (`|t| ≥ 2`) leaves zero conditional Shannon entropy in the secret
given its shares. -/
theorem xorAccessScheme_conditionalEntropy_authorized_eq_zero (n : ℕ)
    {t : Finset ShareHolder} (ht : 2 ≤ t.card) (secretDist : PMF (BlockPair n)) :
    conditionalEntropy
      ((jointSecretView (uniformOfFintype (BlockPair n)) (xorShare n) t secretDist).map Prod.swap)
      = 0 :=
  (xorAccessScheme n).conditionalEntropy_secret_given_view_eq_zero
    (uniformOfFintype (BlockPair n)) ht secretDist

/-- Any authorized coalition (`|t| ≥ 2`) captures the full Shannon entropy of the secret prior. -/
theorem xorAccessScheme_mutualInfo_authorized_eq_entropy (n : ℕ)
    {t : Finset ShareHolder} (ht : 2 ≤ t.card) (secretDist : PMF (BlockPair n)) :
    mutualInfo (jointSecretView (uniformOfFintype (BlockPair n)) (xorShare n) t secretDist) =
      entropy secretDist :=
  (xorAccessScheme n).mutualInfo_authorized_eq_entropy
    (uniformOfFintype (BlockPair n)) ht secretDist

/-- Each individual share has Shannon entropy exactly `2 * n` bits (matching the `2 * n`-bit
secret size, i.e., ideal information rate `1`, compared with `2×` share expansion / `6×` total
storage in replicated arithmetic `(2, 3)` sharing; `paper.md` line 87). -/
theorem xorShare_entropy_eq_two_mul_length (n : ℕ) (p : ShareHolder) (s : BlockPair n) :
    entropy ((uniformOfFintype (BlockPair n)).map (fun r => xorShare n r s p)) =
      (2 * n : ℝ) := by
  rw [xorShare_uniform, entropy_uniform, card_blockPair]
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  push_cast
  ring

/-! ### Homomorphism properties (`paper.md` line 87) -/

/-- The `(2, 3)` XOR sharing map is linearly homomorphic under bitwise XOR (`⊕`):
XORing shares of `s₁` and `s₂` componentwise yields valid shares of `s₁ ⊕ s₂` under randomness
`r₁ ⊕ r₂`. -/
theorem xorShare_xor_homomorphic (n : ℕ) (r₁ r₂ s₁ s₂ : BlockPair n) (p : ShareHolder) :
    xorPair (xorShare n r₁ s₁ p) (xorShare n r₂ s₂ p) =
      xorShare n (xorPair r₁ r₂) (xorPair s₁ s₂) p := by
  cases p
  · ext : 1 <;> simp only [xorShare_A, shareA, xorPair] <;> ac_rfl
  · ext : 1 <;> simp only [xorShare_B, shareB, xorPair] <;> ac_rfl
  · ext : 1 <;> simp only [xorShare_C, shareC, xorPair]

/-- Reconstructing the componentwise bitwise XOR of two share vectors recovers `s₁ ⊕ s₂`. -/
theorem xorReconstruct_xor_homomorphic (n : ℕ) (r₁ r₂ s₁ s₂ : BlockPair n)
    {t : Finset ShareHolder} (ht : 2 ≤ t.card) :
    xorReconstruct n t (fun i => xorPair (xorShare n r₁ s₁ i.1) (xorShare n r₂ s₂ i.1)) =
      xorPair s₁ s₂ := by
  have hfun : (fun i : t => xorPair (xorShare n r₁ s₁ i.1) (xorShare n r₂ s₂ i.1)) =
      (fun i : t => xorShare n (xorPair r₁ r₂) (xorPair s₁ s₂) i.1) := by
    ext i : 1
    exact xorShare_xor_homomorphic n r₁ r₂ s₁ s₂ i.1
  rw [hfun]
  exact xorReconstruct_correct n (xorPair r₁ r₂) (xorPair s₁ s₂) ht

/-- For every block length `n ≥ 2`, the `(2, 3)` XOR sharing scheme is **not** additively
homomorphic under modular integer addition (`+` on `BitVec n`, i.e., `ℤ / 2^n ℤ`), formalizing the
contrast in `paper.md` line 87 with arithmetic Shamir secret sharing. Specifically, adding the
shares of `(1, 0)` (with `r₁ = (1, 0)`) and `(1, 0)` (with `r₂ = (0, 0)`) and reconstructing from
`{A, C}` produces `(0, 0) ≠ (2, 0)`. -/
theorem not_add_homomorphic {n : ℕ} (hn : 2 ≤ n) :
    ∃ r₁ r₂ s₁ s₂ : BlockPair n,
      reconstructAC (addPair (shareA r₁ s₁) (shareA r₂ s₂))
        (addPair (shareC r₁ s₁) (shareC r₂ s₂)) ≠ addPair s₁ s₂ := by
  refine ⟨(1, 0), (0, 0), (1, 0), (1, 0), ?_⟩
  intro h
  have h1 := congrArg Prod.fst h
  simp only [reconstructAC, addPair, shareA, shareC] at h1
  have hpow : 4 ≤ 2 ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have h1xor : (1 : BitVec n) ^^^ 1 = 0 := xor_self 1
  have h1zero : (1 : BitVec n) ^^^ 0 = 1 := xor_zero 1
  have h0add : (0 : BitVec n) + 1 = 1 := BitVec.zero_add 1
  have h1add0 : (1 : BitVec n) + 0 = 1 := BitVec.add_zero 1
  rw [h1xor, h1zero, h0add, h1add0, h1xor] at h1
  have hval := congrArg BitVec.toNat h1
  rw [show (0 : BitVec n).toNat = 0 from rfl, BitVec.toNat_add,
    show (1 : BitVec n).toNat = 1 % 2 ^ n from rfl] at hval
  have hmod1 : 1 % 2 ^ n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1] at hval
  have hmod2 : (1 + 1) % 2 ^ n = 2 := Nat.mod_eq_of_lt (by omega)
  omega

/-! ### Concatenated `BitVec (n + n)` representation (`S = S₁ · S₂`) -/

/-- Exact equivalence splitting a `2 * n`-bit string `S = S₁ · S₂` into two `n`-bit halves
(`paper.md` line 85). -/
def splitHalf (n : ℕ) : BitVec (n + n) ≃ BlockPair n where
  toFun x := (x.extractLsb' n n, x.extractLsb' 0 n)
  invFun p := p.1 ++ p.2
  left_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h : i < n
    · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', Nat.zero_add, decide_true,
        Bool.true_and]
    · have hsub : i - n < n := by omega
      have hadd : n + (i - n) = i := by omega
      simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and, hadd]
  right_inv p := by
    ext : 1
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      have hnot : ¬ (n + i < n) := by omega
      have hsub : n + i - n = i := by omega
      simp [hi, hnot, hsub]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi]

/-- The `(2, 3)` XOR secret sharing scheme transported directly onto concatenated `BitVec (n + n)`
secrets, randomness, and shares (`S = S₁ · S₂`, `paper.md` line 85). -/
noncomputable def xorSecretSharingBits (n : ℕ) :
    Scheme (BitVec (n + n)) (BitVec (n + n)) ShareHolder (BitVec (n + n)) where
  gen := uniformOfFintype (BitVec (n + n))
  share r s p := (splitHalf n).symm (xorShare n (splitHalf n r) (splitHalf n s) p)
  reconstruct t v := (splitHalf n).symm (xorReconstruct n t (fun i => splitHalf n (v i)))
  authorized t := 2 ≤ t.card
  authorized_mono _ _ hst hs := hs.trans (Finset.card_le_card hst)
  correct r s t ht := by
    have hinner : (fun i : t => splitHalf n ((splitHalf n).symm
        (xorShare n (splitHalf n r) (splitHalf n s) i.1))) =
        (fun i : t => xorShare n (splitHalf n r) (splitHalf n s) i.1) := by
      ext i : 1
      exact (splitHalf n).apply_symm_apply _
    rw [hinner, xorReconstruct_correct n (splitHalf n r) (splitHalf n s) ht,
      (splitHalf n).symm_apply_apply]
  view_indist t ht s₀ s₁ := by
    let post : (t → BlockPair n) → (t → BitVec (n + n)) := fun f i => (splitHalf n).symm (f i)
    have hrew (s : BitVec (n + n)) :
        viewDistOf (uniformOfFintype (BitVec (n + n)))
          (fun r m p => (splitHalf n).symm (xorShare n (splitHalf n r) (splitHalf n m) p)) t s =
        (viewDistOf (uniformOfFintype (BlockPair n)) (xorShare n) t (splitHalf n s)).map post := by
      change PMF.map
          (fun r => (fun i : t => (splitHalf n).symm
            (xorShare n (splitHalf n r) (splitHalf n s) i.1)))
          (uniformOfFintype (BitVec (n + n))) =
        (PMF.map (fun r => (fun i : t => xorShare n r (splitHalf n s) i.1))
          (uniformOfFintype (BlockPair n))).map post
      rw [PMF.map_comp, ← uniformOfFintype_map_equiv (splitHalf n), PMF.map_comp]
      rfl
    rw [hrew s₀, hrew s₁, xorShare_viewDist_indist n ht (splitHalf n s₀) (splitHalf n s₁)]

/-- The concatenated-bitstring `(2, 3)` XOR secret sharing scheme achieves perfect posterior
privacy. -/
theorem xorSecretSharingBits_perfectlyPrivate (n : ℕ) :
    (xorSecretSharingBits n).PerfectlyPrivate :=
  (xorSecretSharingBits n).perfectlyPrivate

end Papers.arxiv_2211_16450
