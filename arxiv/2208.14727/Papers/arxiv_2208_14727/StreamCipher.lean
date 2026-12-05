module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pál Dömösi, Adama Diene, "A
   Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher", arXiv:2208.14727v1,
   https://arxiv.org/abs/2208.14727v1, DOI: https://doi.org/10.4204/EPTCS.367.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2208_14727.KeyAutomaton

/-!
# Finite-Automaton and Quasigroup Stream Ciphers and Their Equivalence

This module formalizes Sections 6, 7, 8, and 9 of `arXiv:2208.14727v1`
("A Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher"), building on
`Cslib.FLTS` and `Papers.arxiv_2208_14727.KeyAutomaton`.

## Main definitions

* `Papers.arxiv_2208_14727.automatonEncrypt`, `Papers.arxiv_2208_14727.automatonDecrypt`:
  the finite-automaton based stream cipher encryption and decryption (`main.tex:308-322`).
* `Papers.arxiv_2208_14727.quasigroupEncrypt`, `Papers.arxiv_2208_14727.quasigroupDecrypt`:
  the quasigroup based stream cipher encryption and decryption (`main.tex:360-378`).
* `Papers.arxiv_2208_14727.BlockStream`, `Papers.arxiv_2208_14727.automatonEncryptPRG`,
  `Papers.arxiv_2208_14727.automatonDecryptPRG`, `Papers.arxiv_2208_14727.quasigroupEncryptPRG`,
  `Papers.arxiv_2208_14727.quasigroupDecryptPRG`: seed-driven PRG stream cipher interfaces
  (`main.tex:310-322, 362-378`).
* `Papers.arxiv_2208_14727.classicalEncrypt`, `Papers.arxiv_2208_14727.classicalDecrypt`:
  the classical leader-based quasigroup cipher of Section 8 (`main.tex:420-435`).
* `Papers.arxiv_2208_14727.automatonEncryptOneStep`,
  `Papers.arxiv_2208_14727.automatonDecryptOneStep`,
  `Papers.arxiv_2208_14727.quasigroupEncryptRightOneStep`,
  `Papers.arxiv_2208_14727.quasigroupDecryptRightOneStep`: the $m = 1$ specializations of
  Section 9 (`main.tex:453-460`).

## Main results

* `Papers.arxiv_2208_14727.thm10_automatonEncrypt_eq_iff_decrypt`,
  `Papers.arxiv_2208_14727.thm10_automatonDecrypt_encrypt`,
  `Papers.arxiv_2208_14727.thm10_automatonCipherPRG_iff`: Theorem 10 (`main.tex:327-336`).
* `Papers.arxiv_2208_14727.thm11_quasigroupEncrypt_eq_iff_decrypt`,
  `Papers.arxiv_2208_14727.thm11_quasigroupDecrypt_encrypt`,
  `Papers.arxiv_2208_14727.thm11_quasigroupCipherPRG_iff`: Theorem 11 (`main.tex:392-399`).
* `Papers.arxiv_2208_14727.automatonEncrypt_eq_quasigroupEncrypt`,
  `Papers.arxiv_2208_14727.automatonDecrypt_eq_quasigroupDecrypt`,
  `Papers.arxiv_2208_14727.automatonEncryptPRG_eq_quasigroupEncryptPRG`,
  `Papers.arxiv_2208_14727.automatonDecryptPRG_eq_quasigroupDecryptPRG`: exact equivalence of
  the finite-automaton stream cipher and the quasigroup stream cipher.
* `Papers.arxiv_2208_14727.classicalEncrypt_eq_iff_decrypt`: correctness of the classical
  leader-based quasigroup cipher (`main.tex:429-435`).
* `Papers.arxiv_2208_14727.witness_noncommutative_nonassociative_cipher`: joint non-vacuity
  witness on a non-commutative, non-associative finite quasigroup and key automaton over `ZMod 3`.
-/

public section

namespace Papers.arxiv_2208_14727

universe u v

private theorem list_ne_nil_of_length_eq {α : Type u} {m : ℕ} {w : List α}
    (hm : 1 ≤ m) (hw : w.length = m) : w ≠ [] := by
  intro h
  rw [h] at hw
  simp only [List.length_nil] at hw
  rw [← hw] at hm
  exact Nat.not_succ_le_zero 0 hm

/-- Finite-automaton stream cipher encryption (`main.tex:308-316`):
given plaintext $p_1\cdots p_n$ and keystream words $r_1, \dots, r_n \in A^+$ of common length
$m \ge 1$, the ciphertext is $c_i = \overrightarrow{\delta(p_i, r_i)}$. -/
def automatonEncrypt {α : Type u} (A : Cslib.FLTS α α) {n m : ℕ}
    (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m)
    (p : Fin n → α) : Fin n → α :=
  fun i ↦
    (automatonTrace A (p i) (r i)).getLast
      ((automatonTrace_ne_nil_iff A (p i)).mpr (list_ne_nil_of_length_eq hm (hr i)))

/-- Finite-automaton stream cipher decryption (`main.tex:317-322`):
given ciphertext $c_1\cdots c_n$ and keystream words $r_1, \dots, r_n \in A^+$ of common length
$m \ge 1$, the decrypted plaintext is $p_i = \overrightarrow{\delta^{-1}(c_i, r_i^R)}$. -/
def automatonDecrypt {α : Type u} (B : Cslib.FLTS α α) {n m : ℕ}
    (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m)
    (c : Fin n → α) : Fin n → α :=
  fun i ↦
    (automatonTrace B (c i) (r i).reverse).getLast
      ((automatonTrace_ne_nil_iff B (c i)).mpr
        (List.reverse_ne_nil_iff.mpr (list_ne_nil_of_length_eq hm (hr i))))

/-- Characterwise formula for `automatonEncrypt` in terms of `Cslib.FLTS.mtr`. -/
theorem automatonEncrypt_apply_eq_mtr {α : Type u} (A : Cslib.FLTS α α) {n m : ℕ}
    (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m)
    (p : Fin n → α) (i : Fin n) :
    automatonEncrypt A r hm hr p i = A.mtr (p i) (r i) :=
  getLast_automatonTrace_eq_mtr A (p i) (list_ne_nil_of_length_eq hm (hr i))

/-- Characterwise formula for `automatonDecrypt` in terms of `Cslib.FLTS.mtr`. -/
theorem automatonDecrypt_apply_eq_mtr {α : Type u} (B : Cslib.FLTS α α) {n m : ℕ}
    (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m)
    (c : Fin n → α) (i : Fin n) :
    automatonDecrypt B r hm hr c i = B.mtr (c i) (r i).reverse :=
  getLast_automatonTrace_eq_mtr B (c i)
    (List.reverse_ne_nil_iff.mpr (list_ne_nil_of_length_eq hm (hr i)))

/-- **Theorem 10 (characterization)** (`main.tex:327-336`):
For a finite key automaton ${\bf A}$ and its inverse key automaton ${\bf B}$, and any fixed-length
nonempty keystream blocks $r_1, \dots, r_n \in A^m$ ($m \ge 1$), encrypting $p$ produces $c$
if and only if decrypting $c$ produces $p$. -/
theorem thm10_automatonEncrypt_eq_iff_decrypt {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    {n m : ℕ} (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m)
    (p c : Fin n → α) :
    automatonEncrypt A.toFLTS r hm hr p = c ↔ automatonDecrypt B r hm hr c = p := by
  constructor
  · intro hc
    funext i
    have hi : automatonEncrypt A.toFLTS r hm hr p i = c i := congrFun hc i
    exact (prop5_lastLetter_trace_iff hB (p i) (c i) (r i)
      (list_ne_nil_of_length_eq hm (hr i))).mp hi
  · intro hp
    funext i
    have hi : automatonDecrypt B r hm hr c i = p i := congrFun hp i
    exact (prop5_lastLetter_trace_iff hB (p i) (c i) (r i)
      (list_ne_nil_of_length_eq hm (hr i))).mpr hi

/-- **Theorem 10 (decryption recovery)** (`main.tex:327-336`):
Decrypting the ciphertext generated from plaintext $p$ recovers $p$. -/
theorem thm10_automatonDecrypt_encrypt {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    {n m : ℕ} (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m)
    (p : Fin n → α) :
    automatonDecrypt B r hm hr (automatonEncrypt A.toFLTS r hm hr p) = p :=
  (thm10_automatonEncrypt_eq_iff_decrypt hB r hm hr p _).mp rfl

/-- **Theorem 10 (re-encryption)** (`main.tex:327-336`):
Encrypting the decrypted plaintext of $c$ recovers $c$. -/
theorem thm10_automatonEncrypt_decrypt {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    {n m : ℕ} (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m)
    (c : Fin n → α) :
    automatonEncrypt A.toFLTS r hm hr (automatonDecrypt B r hm hr c) = c :=
  (thm10_automatonEncrypt_eq_iff_decrypt hB r hm hr _ c).mpr rfl

/-- **Theorem 10 (uniqueness of plaintext / bijectivity)** (`main.tex:327-336`):
For fixed keystream blocks $r_1, \dots, r_n$, finite-automaton encryption is a bijection on
plaintexts, so $p$ is the unique plaintext encrypting to $c$ and the unique plaintext returned
by decrypting $c$. -/
theorem thm10_automatonEncrypt_bijective {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    {n m : ℕ} (r : Fin n → List α) (hm : 1 ≤ m) (hr : ∀ i, (r i).length = m) :
    Function.Bijective (automatonEncrypt A.toFLTS r hm hr) :=
  ⟨Function.LeftInverse.injective (thm10_automatonDecrypt_encrypt hB r hm hr),
    Function.RightInverse.surjective (thm10_automatonEncrypt_decrypt hB r hm hr)⟩

/-- Quasigroup stream cipher encryption (`main.tex:360-366`):
given plaintext $p_1\cdots p_n$ and keystream blocks $r_i = k_{i,1}\cdots k_{i,m}$,
the ciphertext is $c_i = k_{i,m} * (\cdots * (k_{i,1} * p_i)\cdots)$. -/
def quasigroupEncrypt {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (r : Fin n → List α) (p : Fin n → α) : Fin n → α :=
  fun i ↦ Q.foldLeft (p i) (r i)

/-- Quasigroup stream cipher decryption (`main.tex:369-378`):
given ciphertext $c_1\cdots c_n$ and keystream blocks $r_i = k_{i,1}\cdots k_{i,m}$,
the decrypted plaintext is $p_i = k_{i,1} \setminus (\cdots \setminus (k_{i,m} \setminus
c_i)\cdots)$.
-/
noncomputable def quasigroupDecrypt {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (r : Fin n → List α) (c : Fin n → α) : Fin n → α :=
  fun i ↦ Q.leftInv.foldRight (c i) (r i)

/-- **Theorem 11 (characterization)** (`main.tex:392-399`):
For any quasigroup $Q = (A, *)$ and its left inverse quasigroup $Q_{LI} = (A, \setminus)$,
encrypting $p$ with keystream blocks $r_1, \dots, r_n$ produces $c$ if and only if decrypting $c$
with the same keystream blocks produces $p$. -/
theorem thm11_quasigroupEncrypt_eq_iff_decrypt {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (r : Fin n → List α) (p c : Fin n → α) :
    quasigroupEncrypt Q r p = c ↔ quasigroupDecrypt Q r c = p := by
  constructor
  · intro hc
    funext i
    exact (prop6_iterated_leftInverse_iff Q (r i) (p i) (c i)).mp (congrFun hc i)
  · intro hp
    funext i
    exact (prop6_iterated_leftInverse_iff Q (r i) (p i) (c i)).mpr (congrFun hp i)

/-- **Theorem 11 (decryption recovery)** (`main.tex:392-399`):
Decrypting the ciphertext generated from plaintext $p$ recovers $p$. -/
theorem thm11_quasigroupDecrypt_encrypt {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (r : Fin n → List α) (p : Fin n → α) :
    quasigroupDecrypt Q r (quasigroupEncrypt Q r p) = p :=
  (thm11_quasigroupEncrypt_eq_iff_decrypt Q r p _).mp rfl

/-- **Theorem 11 (re-encryption)** (`main.tex:392-399`):
Encrypting the decrypted plaintext of $c$ recovers $c$. -/
theorem thm11_quasigroupEncrypt_decrypt {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (r : Fin n → List α) (c : Fin n → α) :
    quasigroupEncrypt Q r (quasigroupDecrypt Q r c) = c :=
  (thm11_quasigroupEncrypt_eq_iff_decrypt Q r _ c).mpr rfl

/-- **Theorem 11 (uniqueness of plaintext / bijectivity)** (`main.tex:392-399`):
For fixed keystream blocks $r_1, \dots, r_n$, quasigroup stream encryption is a bijection on
plaintexts. -/
theorem thm11_quasigroupEncrypt_bijective {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (r : Fin n → List α) :
    Function.Bijective (quasigroupEncrypt Q r) :=
  ⟨Function.LeftInverse.injective (thm11_quasigroupDecrypt_encrypt Q r),
    Function.RightInverse.surjective (thm11_quasigroupEncrypt_decrypt Q r)⟩

/-- **Main Cipher Equivalence (Encryption)** (`main.tex:41-44, 270-378`):
Finite-automaton stream encryption with a key automaton ${\bf A}$ coincides identically with
quasigroup stream encryption using the ordered quasigroup $Q = {\bf A}.\mathrm{toQuasigroup}$. -/
theorem automatonEncrypt_eq_quasigroupEncrypt {α : Type u} [Finite α]
    (A : KeyAutomaton α) {n m : ℕ} (r : Fin n → List α) (hm : 1 ≤ m)
    (hr : ∀ i, (r i).length = m) (p : Fin n → α) :
    automatonEncrypt A.toFLTS r hm hr p = quasigroupEncrypt A.toQuasigroup r p := by
  funext i
  exact prop9_lastLetter_trace_eq_foldLeft A (p i) (r i) (list_ne_nil_of_length_eq hm (hr i))

/-- **Main Cipher Equivalence (Decryption)** (`main.tex:41-44, 243-378`):
Finite-automaton stream decryption with the inverse key automaton ${\bf A}^{-1}$ coincides
identically with quasigroup stream decryption using the left inverse quasigroup $Q_{LI}$. -/
theorem automatonDecrypt_eq_quasigroupDecrypt {α : Type u} [Finite α]
    (A : KeyAutomaton α) {n m : ℕ} (r : Fin n → List α) (hm : 1 ≤ m)
    (hr : ∀ i, (r i).length = m) (c : Fin n → α) :
    automatonDecrypt A.inv.toFLTS r hm hr c = quasigroupDecrypt A.toQuasigroup r c := by
  funext i
  have hrev_ne : (r i).reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (list_ne_nil_of_length_eq hm (hr i))
  change (automatonTrace A.inv.toFLTS (c i) (r i).reverse).getLast _ =
    A.toQuasigroup.leftInv.foldRight (c i) (r i)
  rw [prop9_lastLetter_trace_eq_foldLeft A.inv (c i) (r i).reverse hrev_ne,
    ← thm8_leftInv_toQuasigroup_eq_toQuasigroup_inv A,
    Quasigroup.foldRight_eq_foldLeft_reverse]

/-- A keystream consisting of `n` fixed-length words of length `m` over alphabet `α`. -/
abbrev BlockStream (α : Type u) (n m : ℕ) : Type u :=
  Fin n → { w : List α // w.length = m }

/-- PRG-seeded finite-automaton encryption (`main.tex:308-316`):
given a deterministic generator `G : Seed → BlockStream α n m` and seed `r₀`, encrypt plaintext `p`
using the generated fixed-length blocks `r₁, ..., rₙ`. -/
def automatonEncryptPRG {α : Type u} {Seed : Type v} (A : Cslib.FLTS α α) {n m : ℕ}
    (G : Seed → BlockStream α n m) (hm : 1 ≤ m)
    (r₀ : Seed) (p : Fin n → α) : Fin n → α :=
  automatonEncrypt A (fun i ↦ (G r₀ i).val) hm (fun i ↦ (G r₀ i).property) p

/-- PRG-seeded finite-automaton decryption (`main.tex:317-322`):
given a deterministic generator `G : Seed → BlockStream α n m` and seed `r₀`, decrypt ciphertext `c`
using the mirror images of the generated fixed-length blocks `r₁, ..., rₙ`. -/
def automatonDecryptPRG {α : Type u} {Seed : Type v} (B : Cslib.FLTS α α) {n m : ℕ}
    (G : Seed → BlockStream α n m) (hm : 1 ≤ m)
    (r₀ : Seed) (c : Fin n → α) : Fin n → α :=
  automatonDecrypt B (fun i ↦ (G r₀ i).val) hm (fun i ↦ (G r₀ i).property) c

/-- **Theorem 10 (PRG-seeded form)** (`main.tex:327-336`):
When both encryption and decryption use the same deterministic generator `G` and seed `r₀`,
encrypting `p` yields `c` if and only if decrypting `c` yields `p`. -/
theorem thm10_automatonCipherPRG_iff {α : Type u} {Seed : Type v} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    {n m : ℕ} (G : Seed → BlockStream α n m) (hm : 1 ≤ m)
    (r₀ : Seed) (p c : Fin n → α) :
    automatonEncryptPRG A.toFLTS G hm r₀ p = c ↔
      automatonDecryptPRG B G hm r₀ c = p :=
  thm10_automatonEncrypt_eq_iff_decrypt hB (fun i ↦ (G r₀ i).val) hm
    (fun i ↦ (G r₀ i).property) p c

/-- PRG-seeded quasigroup encryption (`main.tex:360-366`). -/
def quasigroupEncryptPRG {α : Type u} {Seed : Type v} (Q : Quasigroup α) {n m : ℕ}
    (G : Seed → BlockStream α n m)
    (r₀ : Seed) (p : Fin n → α) : Fin n → α :=
  quasigroupEncrypt Q (fun i ↦ (G r₀ i).val) p

/-- PRG-seeded quasigroup decryption (`main.tex:369-378`). -/
noncomputable def quasigroupDecryptPRG {α : Type u} {Seed : Type v} (Q : Quasigroup α) {n m : ℕ}
    (G : Seed → BlockStream α n m)
    (r₀ : Seed) (c : Fin n → α) : Fin n → α :=
  quasigroupDecrypt Q (fun i ↦ (G r₀ i).val) c

/-- **Theorem 11 (PRG-seeded form)** (`main.tex:392-399`):
When both encryption and decryption use the same deterministic generator `G` and seed `r₀`,
quasigroup encryption of `p` yields `c` if and only if quasigroup decryption of `c` yields `p`. -/
theorem thm11_quasigroupCipherPRG_iff {α : Type u} {Seed : Type v} (Q : Quasigroup α)
    {n m : ℕ} (G : Seed → BlockStream α n m)
    (r₀ : Seed) (p c : Fin n → α) :
    quasigroupEncryptPRG Q G r₀ p = c ↔ quasigroupDecryptPRG Q G r₀ c = p :=
  thm11_quasigroupEncrypt_eq_iff_decrypt Q (fun i ↦ (G r₀ i).val) p c

/-- PRG-seeded finite-automaton encryption equals PRG-seeded quasigroup encryption. -/
theorem automatonEncryptPRG_eq_quasigroupEncryptPRG {α : Type u} {Seed : Type v} [Finite α]
    (A : KeyAutomaton α) {n m : ℕ}
    (G : Seed → BlockStream α n m) (hm : 1 ≤ m)
    (r₀ : Seed) (p : Fin n → α) :
    automatonEncryptPRG A.toFLTS G hm r₀ p = quasigroupEncryptPRG A.toQuasigroup G r₀ p :=
  automatonEncrypt_eq_quasigroupEncrypt A (fun i ↦ (G r₀ i).val) hm
    (fun i ↦ (G r₀ i).property) p

/-- PRG-seeded finite-automaton decryption equals PRG-seeded quasigroup decryption. -/
theorem automatonDecryptPRG_eq_quasigroupDecryptPRG {α : Type u} {Seed : Type v} [Finite α]
    (A : KeyAutomaton α) {n m : ℕ}
    (G : Seed → BlockStream α n m) (hm : 1 ≤ m)
    (r₀ : Seed) (c : Fin n → α) :
    automatonDecryptPRG A.inv.toFLTS G hm r₀ c = quasigroupDecryptPRG A.toQuasigroup G r₀ c :=
  automatonDecrypt_eq_quasigroupDecrypt A (fun i ↦ (G r₀ i).val) hm
    (fun i ↦ (G r₀ i).property) c

/-- Classical leader-based quasigroup encryption (`main.tex:425-430`):
$c_1 = \ell * p_1, c_2 = c_1 * p_2, \ldots, c_n = c_{n-1} * p_n$. -/
def classicalEncrypt {α : Type u} (Q : Quasigroup α) (leader : α) : List α → List α
  | [] => []
  | p :: ps =>
    let c := Q.mul leader p
    c :: classicalEncrypt Q c ps

/-- Classical leader-based quasigroup decryption (`main.tex:433-434`):
$p_1 = \ell \setminus c_1, p_2 = c_1 \setminus c_2, \ldots, p_n = c_{n-1} \setminus c_n$. -/
noncomputable def classicalDecrypt {α : Type u} (Q : Quasigroup α) (leader : α) :
    List α → List α
  | [] => []
  | c :: cs => Q.leftInv.mul leader c :: classicalDecrypt Q c cs

/-- Classical leader-based encryption preserves word length. -/
@[simp]
theorem length_classicalEncrypt {α : Type u} (Q : Quasigroup α) (leader : α) (p : List α) :
    (classicalEncrypt Q leader p).length = p.length := by
  induction p generalizing leader with
  | nil => rfl
  | cons x xs ih => simp [classicalEncrypt, ih]

/-- Classical leader-based decryption preserves word length. -/
@[simp]
theorem length_classicalDecrypt {α : Type u} (Q : Quasigroup α) (leader : α) (c : List α) :
    (classicalDecrypt Q leader c).length = c.length := by
  induction c generalizing leader with
  | nil => rfl
  | cons x xs ih => simp [classicalDecrypt, ih]

/-- Exact round-trip characterization of the classical leader-based quasigroup cipher
(`main.tex:429-435`). -/
theorem classicalEncrypt_eq_iff_decrypt {α : Type u} (Q : Quasigroup α) (leader : α)
    (p c : List α) :
    classicalEncrypt Q leader p = c ↔ classicalDecrypt Q leader c = p := by
  induction p generalizing leader c with
  | nil =>
    cases c with
    | nil => simp [classicalEncrypt, classicalDecrypt]
    | cons y ys => simp [classicalEncrypt, classicalDecrypt]
  | cons x xs ih =>
    cases c with
    | nil => simp [classicalEncrypt, classicalDecrypt]
    | cons y ys =>
      simp only [classicalEncrypt, classicalDecrypt, List.cons.injEq, Quasigroup.leftInv_mul]
      constructor
      · rintro ⟨hxy, htail⟩
        refine ⟨by rw [← hxy, Q.ldiv_mul_cancel], ?_⟩
        rw [← hxy]
        exact (ih (Q.mul leader x) ys).mp htail
      · rintro ⟨hxy, htail⟩
        have hy : Q.mul leader x = y := by rw [← hxy, Q.mul_ldiv_cancel]
        refine ⟨hy, ?_⟩
        rw [hy]
        exact (ih y ys).mpr htail

/-- Classical leader-based decryption recovers any encrypted plaintext (`main.tex:429-435`). -/
theorem classicalDecrypt_encrypt {α : Type u} (Q : Quasigroup α) (leader : α) (p : List α) :
    classicalDecrypt Q leader (classicalEncrypt Q leader p) = p :=
  (classicalEncrypt_eq_iff_decrypt Q leader p _).mp rfl

/-- Classical leader-based encryption inverts decryption (`main.tex:429-435`). -/
theorem classicalEncrypt_decrypt {α : Type u} (Q : Quasigroup α) (leader : α) (c : List α) :
    classicalEncrypt Q leader (classicalDecrypt Q leader c) = c :=
  (classicalEncrypt_eq_iff_decrypt Q leader _ c).mpr rfl

/-- Single-step ($m = 1$) finite-automaton encryption: $c_i = \delta(p_i, k_i)$
(`main.tex:457`). -/
def automatonEncryptOneStep {α : Type u} (A : Cslib.FLTS α α) {n : ℕ}
    (k p : Fin n → α) : Fin n → α :=
  fun i ↦ A.tr (p i) (k i)

/-- Single-step ($m = 1$) finite-automaton decryption: $p_i = \delta^{-1}(c_i, k_i)$
(`main.tex:457`). -/
def automatonDecryptOneStep {α : Type u} (B : Cslib.FLTS α α) {n : ℕ}
    (k c : Fin n → α) : Fin n → α :=
  fun i ↦ B.tr (c i) (k i)

/-- The $m = 1$ specialization of `automatonEncrypt` equals `automatonEncryptOneStep`
(`main.tex:453-457`). -/
theorem automatonEncrypt_oneStep_eq {α : Type u} (A : Cslib.FLTS α α) {n : ℕ}
    (k p : Fin n → α) :
    automatonEncrypt A (fun i ↦ [k i]) (le_refl 1) (fun _ ↦ rfl) p =
      automatonEncryptOneStep A k p := by
  funext i
  simp [automatonEncrypt, automatonEncryptOneStep]

/-- The $m = 1$ specialization of `automatonDecrypt` equals `automatonDecryptOneStep`
(`main.tex:453-457`). -/
theorem automatonDecrypt_oneStep_eq {α : Type u} (B : Cslib.FLTS α α) {n : ℕ}
    (k c : Fin n → α) :
    automatonDecrypt B (fun i ↦ [k i]) (le_refl 1) (fun _ ↦ rfl) c =
      automatonDecryptOneStep B k c := by
  funext i
  simp [automatonDecrypt, automatonDecryptOneStep]

/-- Correctness of the $m = 1$ finite-automaton cipher (`main.tex:457`). -/
theorem automatonEncryptOneStep_eq_iff_decrypt {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    {n : ℕ} (k p c : Fin n → α) :
    automatonEncryptOneStep A.toFLTS k p = c ↔ automatonDecryptOneStep B k c = p := by
  rw [← automatonEncrypt_oneStep_eq A.toFLTS k p, ← automatonDecrypt_oneStep_eq B k c]
  exact thm10_automatonEncrypt_eq_iff_decrypt hB (fun i ↦ [k i]) (le_refl 1) (fun _ ↦ rfl) p c

/-- Single-step ($m = 1$) right-inverse quasigroup encryption: $c_i = p_i * k_i$
(`main.tex:459-460`). -/
def quasigroupEncryptRightOneStep {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (k p : Fin n → α) : Fin n → α :=
  fun i ↦ Q.mul (p i) (k i)

/-- Single-step ($m = 1$) right-inverse quasigroup decryption: $p_i = c_i / k_i$
(`main.tex:459-460`). -/
noncomputable def quasigroupDecryptRightOneStep {α : Type u} (Q : Quasigroup α) {n : ℕ}
    (k c : Fin n → α) : Fin n → α :=
  fun i ↦ Q.rightInv.mul (c i) (k i)

/-- Correctness of the $m = 1$ right-inverse quasigroup cipher form (`main.tex:459-460`). -/
theorem quasigroupEncryptRightOneStep_eq_iff_decrypt {α : Type u} (Q : Quasigroup α)
    {n : ℕ} (k p c : Fin n → α) :
    quasigroupEncryptRightOneStep Q k p = c ↔ quasigroupDecryptRightOneStep Q k c = p := by
  constructor
  · intro hc
    funext i
    simp only [quasigroupDecryptRightOneStep, Quasigroup.rightInv_mul]
    exact ((Q.mul_eq_iff_eq_rdiv).mp (congrFun hc i)).symm
  · intro hp
    funext i
    have hi : Q.rdiv (c i) (k i) = p i := by
      simpa [quasigroupDecryptRightOneStep, Quasigroup.rightInv_mul] using congrFun hp i
    exact (Q.mul_eq_iff_eq_rdiv).mpr hi.symm

/-- Joint non-vacuity witness on a non-commutative, non-associative finite key automaton and
quasigroup over `ZMod 3` ($\delta(a, b) = b - a$, $a * b = a - b$), with length-2 plaintext and
length-2 PRG keystream blocks ($n = 2, m = 2$): exhibits non-commutativity, non-associativity,
nontrivial ciphertext ($c \ne p$), exact agreement between the finite-automaton and quasigroup
stream ciphers, and exact decryption recovery. -/
theorem witness_noncommutative_nonassociative_cipher :
    ∃ (A : KeyAutomaton (ZMod 3))
      (G : ZMod 3 → BlockStream (ZMod 3) 2 2)
      (r₀ : ZMod 3) (p : Fin 2 → ZMod 3),
      (∃ x y, A.toQuasigroup.mul x y ≠ A.toQuasigroup.mul y x) ∧
      (∃ x y z, A.toQuasigroup.mul (A.toQuasigroup.mul x y) z ≠
        A.toQuasigroup.mul x (A.toQuasigroup.mul y z)) ∧
      automatonEncryptPRG A.toFLTS G (by decide : 1 ≤ 2) r₀ p ≠ p ∧
      automatonEncryptPRG A.toFLTS G (by decide : 1 ≤ 2) r₀ p =
        quasigroupEncryptPRG A.toQuasigroup G r₀ p ∧
      automatonDecryptPRG A.inv.toFLTS G (by decide : 1 ≤ 2) r₀
        (automatonEncryptPRG A.toFLTS G (by decide : 1 ≤ 2) r₀ p) = p := by
  let A : KeyAutomaton (ZMod 3) :=
    { toFLTS := ⟨fun a b ↦ b - a⟩
      isKey := isKeyAutomaton_iff.mpr
        ⟨fun x a b h ↦ by simpa using h,
         fun a x y h ↦ by simpa using h⟩ }
  let G : ZMod 3 → BlockStream (ZMod 3) 2 2 :=
    fun s i ↦ ⟨[s + (i.val : ZMod 3), s + 1], rfl⟩
  let p : Fin 2 → ZMod 3 := fun i ↦ (i.val : ZMod 3)
  refine ⟨A, G, 1, p, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 1, ?_⟩
    rw [KeyAutomaton.toQuasigroup_mul, KeyAutomaton.toQuasigroup_mul]
    change (0 - 1 : ZMod 3) ≠ (1 - 0 : ZMod 3)
    decide
  · refine ⟨0, 1, 1, ?_⟩
    simp only [KeyAutomaton.toQuasigroup_mul]
    change ((0 - 1) - 1 : ZMod 3) ≠ (0 - (1 - 1) : ZMod 3)
    decide
  · intro heq
    have h0 : automatonEncryptPRG A.toFLTS G (by decide : 1 ≤ 2) 1 p 0 = p 0 :=
      congrFun heq 0
    have heval : automatonEncryptPRG A.toFLTS G (by decide : 1 ≤ 2) 1 p 0 = (1 : ZMod 3) := by
      rw [automatonEncryptPRG, automatonEncrypt_apply_eq_mtr]
      change (((1 + 1) - ((1 + 0) - 0)) : ZMod 3) = 1
      decide
    have hp0 : p 0 = (0 : ZMod 3) := rfl
    rw [heval, hp0] at h0
    exact absurd h0 (by decide)
  · exact automatonEncryptPRG_eq_quasigroupEncryptPRG A G (by decide : 1 ≤ 2) 1 p
  · exact (thm10_automatonCipherPRG_iff A.isInverseKeyAutomaton_inv G
      (by decide : 1 ≤ 2) 1 p _).mp rfl

end Papers.arxiv_2208_14727
