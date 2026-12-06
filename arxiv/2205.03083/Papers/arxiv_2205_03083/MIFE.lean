module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Bakas, Antonis Michalas, "Heal
   the Privacy: Functional Encryption and Privacy-Preserving Analytics", arXiv:2205.03083,
   https://arxiv.org/abs/2205.03083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Symmetric Multi-Input Functional Encryption and PSFE Dataset Encryption

This module formalizes Section 4.1 (Functional Encryption), Section 2 (structured medical
datasets), and Algorithm 1 together with the decryption
algebra of `PSFE.Read` from *Heal the Privacy: Functional Encryption and Privacy-Preserving
Analytics* (`arXiv:2205.03083`, `main.tex`).

## Main definitions

* `Papers.arxiv_2205_03083.SymmetricMIFE`: Definition 1 (`main.tex:314-323`), symmetric-key
  multi-input functional encryption for `n`-ary integer functions `Fin n → ℤ → ℤ`.
* `Papers.arxiv_2205_03083.mifeL1Enc`, `mifeL1KeyGen`, `mifeL1Dec`, `mifeL1`: Figure 1
  (`main.tex:327-353`), the symmetric MIFE scheme for coordinate sums /
  `ℓ₁` norms on nonnegative vectors.
* `Papers.arxiv_2205_03083.mifeLinearKeyGen`, `mifeLinearDec`, `mifeLinear`: weighted linear
  combination extension used by the Master Authority in `PSFE.Read` (`main.tex:503`).
* `Papers.arxiv_2205_03083.CellValue`, `EncryptedCell`, `Dataset`, `EncryptedDataset`,
  `MAKeyTables`, `encryptDataset`: structured datasets (Section 2, `main.tex:235-273`) and
  Algorithm 1 (`main.tex:446-476`).

## Main results

* `Papers.arxiv_2205_03083.mifeL1_universalCorrect`, `mifeL1_correct`: correctness of Figure 1
  for all integer key vectors `K : Fin n → ℤ` and plaintexts `x : Fin n → ℤ`.
* `Papers.arxiv_2205_03083.mifeL1_abs_keyGen_counterexample`: negative keys witness why
  Figure 1 (`main.tex:344`) requires the signed sum `∑ i, K i` rather than `∑ i, |K i|`.
* `Papers.arxiv_2205_03083.mifeLinear_universalCorrect`, `mifeLinear_correct`: correctness of
  linear-combination functional decryption keys.
* `Papers.arxiv_2205_03083.encryptDataset_categorical`, `encryptDataset_ordinal`,
  `encryptDataset_numerical`: exact cell and Master Authority table invariants for Algorithm 1.
* `Papers.arxiv_2205_03083.psfeRead_dec_eq_sub`, `psfeRead_linear_dec_eq_sub`: exact
  algebraic decryption identities for `PSFE.Read` (`main.tex:508-510`) with noisy functional
  keys `sk_f' = sk_f + e`.
* `Papers.arxiv_2205_03083.table1_mifeL1_witness`: non-degenerate witness instantiated on the
  four-patient medical dataset of Table 1 (`main.tex:249-273`).
-/

public section

namespace Papers.arxiv_2205_03083

/-! ### Definition 1: Symmetric-Key Multi-Input Functional Encryption (`main.tex:314-323`) -/

/-- A symmetric-key multi-input functional encryption (MIFE) scheme for a family of `n`-ary
integer functions `eval f : (Fin n → ℤ) → ℤ` (Definition 1, `main.tex:314-323`).
The key generator `setup` is modeled as a probability mass function over secret key vectors
`Fin n → ℤ` indexed by the security parameter `λ : ℕ`. -/
@[ext]
structure SymmetricMIFE (n : ℕ) (Fn CT SK : Type*) where
  /-- Functional evaluation `f(x₁, …, xₙ)` for each function description `f : Fn`. -/
  eval : Fn → (Fin n → ℤ) → ℤ
  /-- Key-generation distribution `Setup(1^λ)` producing `K = [k₁, …, kₙ] ∈ ℤⁿ`. -/
  setup : ℕ → PMF (Fin n → ℤ)
  /-- Slot encryption `Enc(K, i, xᵢ)` producing a ciphertext `ctᵢ : CT`. -/
  enc : (Fin n → ℤ) → Fin n → ℤ → CT
  /-- Functional key derivation `KeyGen(K, f)` producing `sk_f : SK`. -/
  keyGen : (Fin n → ℤ) → Fn → SK
  /-- Functional decryption `Dec(sk_f, ct₁, …, ctₙ)` recovering an integer value. -/
  dec : SK → (Fin n → CT) → ℤ

namespace SymmetricMIFE

/-- Correctness of a symmetric MIFE scheme over all key vectors in the support of `setup`. -/
def Correct {n : ℕ} {Fn CT SK : Type*} (scheme : SymmetricMIFE n Fn CT SK) : Prop :=
  ∀ (lam : ℕ), ∀ K ∈ (scheme.setup lam).support, ∀ (f : Fn) (x : Fin n → ℤ),
    scheme.dec (scheme.keyGen K f) (fun i ↦ scheme.enc K i (x i)) = scheme.eval f x

/-- Universal correctness: decryption recovers `eval f x` for every key vector `K : Fin n → ℤ`,
regardless of the key distribution `setup`. -/
def UniversalCorrect {n : ℕ} {Fn CT SK : Type*} (scheme : SymmetricMIFE n Fn CT SK) : Prop :=
  ∀ (K : Fin n → ℤ) (f : Fn) (x : Fin n → ℤ),
    scheme.dec (scheme.keyGen K f) (fun i ↦ scheme.enc K i (x i)) = scheme.eval f x

/-- Universal correctness implies support-level correctness for any `setup` distribution. -/
theorem UniversalCorrect.correct {n : ℕ} {Fn CT SK : Type*}
    {scheme : SymmetricMIFE n Fn CT SK} (h : scheme.UniversalCorrect) : scheme.Correct :=
  fun _ K _ f x ↦ h K f x

end SymmetricMIFE

/-! ### Figure 1: Symmetric MIFE for the `ℓ₁` Norm / Sum (`main.tex:327-353`) -/

/-- Encryption algorithm `Enc(K, i, xᵢ) = xᵢ + kᵢ` of `MIFE_{ℓ₁}` (Figure 1, `main.tex:338-339`). -/
def mifeL1Enc {n : ℕ} (K : Fin n → ℤ) (i : Fin n) (x : ℤ) : ℤ :=
  x + K i

/-- Key generation `KeyGen(K) = ∑ i, kᵢ` of `MIFE_{ℓ₁}` (Figure 1, `main.tex:343-344`). -/
def mifeL1KeyGen {n : ℕ} (K : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, K i

/-- Decryption algorithm `Dec(sk_f, ct) = (∑ i, ctᵢ) - sk_f` of `MIFE_{ℓ₁}`
(Figure 1, `main.tex:346-347`). -/
def mifeL1Dec {n : ℕ} (sk : ℤ) (ct : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, ct i) - sk

/-- The `MIFE_{ℓ₁}` scheme of Figure 1 (`main.tex:327-353`), parameterized by
a key-sampling distribution `setup : ℕ → PMF (Fin n → ℤ)`. -/
@[expose, simps]
def mifeL1 {n : ℕ} (setup : ℕ → PMF (Fin n → ℤ)) : SymmetricMIFE n Unit ℤ ℤ where
  eval _ x := ∑ i : Fin n, x i
  setup := setup
  enc := mifeL1Enc
  keyGen K _ := mifeL1KeyGen K
  dec := mifeL1Dec

/-- Exact algebraic decryption identity for `MIFE_{ℓ₁}` (Figure 1, `main.tex:327-353`). -/
theorem mifeL1Dec_mifeL1Enc {n : ℕ} (K x : Fin n → ℤ) :
    mifeL1Dec (mifeL1KeyGen K) (fun i ↦ mifeL1Enc K i (x i)) = ∑ i : Fin n, x i := by
  simp only [mifeL1Dec, mifeL1KeyGen, mifeL1Enc, Finset.sum_add_distrib, add_sub_cancel_right]

/-- Subset sum of `MIFE_{ℓ₁}` ciphertexts cast to `ℝ` splits into the plaintext subset sum plus
the corresponding key subset sum. -/
theorem sum_mifeL1Enc_real {n : ℕ} (K : Fin n → ℤ) (x : Fin n → ℕ) (S : Finset (Fin n)) :
    (∑ i ∈ S, (mifeL1Enc K i (x i) : ℝ)) =
      (∑ i ∈ S, (x i : ℝ)) + ∑ i ∈ S, (K i : ℝ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mifeL1Enc, Int.cast_add, Int.cast_natCast]

/-- `MIFE_{ℓ₁}` is universally correct for every key vector `K : Fin n → ℤ`. -/
theorem mifeL1_universalCorrect {n : ℕ} (setup : ℕ → PMF (Fin n → ℤ)) :
    (mifeL1 setup).UniversalCorrect :=
  fun K _ x ↦ mifeL1Dec_mifeL1Enc K x

/-- `MIFE_{ℓ₁}` is correct for any key distribution `setup`. -/
theorem mifeL1_correct {n : ℕ} (setup : ℕ → PMF (Fin n → ℤ)) :
    (mifeL1 setup).Correct :=
  (mifeL1_universalCorrect setup).correct

/-- On nonnegative integer vectors `x : Fin n → ℕ`, the coordinate sum computed by `MIFE_{ℓ₁}`
coincides with the `ℓ₁` norm `∑ i, |xᵢ|`. -/
theorem mifeL1_sum_eq_l1Norm_of_nonneg {n : ℕ} (x : Fin n → ℕ) :
    (∑ i : Fin n, (x i : ℤ)) = ∑ i : Fin n, |(x i : ℤ)| := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (abs_of_nonneg (Int.natCast_nonneg (x i))).symm

/-- On nonnegative key vectors, `mifeL1KeyGen K` coincides with `∑ i, |K i|`. -/
theorem mifeL1KeyGen_eq_l1Norm_of_nonneg {n : ℕ} {K : Fin n → ℤ} (hK : ∀ i, 0 ≤ K i) :
    mifeL1KeyGen K = ∑ i : Fin n, |K i| := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (abs_of_nonneg (hK i)).symm

/-- Counterexample witnessing that for negative keys `K ∈ ℤⁿ`, using `∑ i, |K i|` as `sk_f`
(as written alongside `∑ kᵢ` in Figure 1, `main.tex:344`) fails to cancel `K` during decryption,
whereas `mifeL1KeyGen K = ∑ i, K i` always succeeds. -/
theorem mifeL1_abs_keyGen_counterexample :
    ∃ (K x : Fin 2 → ℤ),
      mifeL1Dec (∑ i : Fin 2, |K i|) (fun i ↦ mifeL1Enc K i (x i)) ≠ ∑ i : Fin 2, x i := by
  refine ⟨![-1, 2], ![10, 20], ?_⟩
  decide

/-! ### Linear-Combination Functional Keys (`PSFE.Read`, `main.tex:503`) -/

/-- Linear-combination functional key `sk_w = ∑ i, wᵢ · kᵢ` derived by the Master Authority in
`PSFE.Read` (`main.tex:503`). -/
def mifeLinearKeyGen {n : ℕ} (K w : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, w i * K i

/-- Linear-combination decryption `(∑ i, wᵢ · ctᵢ) - sk_w`. -/
def mifeLinearDec {n : ℕ} (w : Fin n → ℤ) (sk : ℤ) (ct : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, w i * ct i) - sk

/-- Symmetric MIFE scheme supporting arbitrary integer linear combinations `w : Fin n → ℤ`. -/
@[expose, simps]
def mifeLinear {n : ℕ} (setup : ℕ → PMF (Fin n → ℤ)) :
    SymmetricMIFE n (Fin n → ℤ) ℤ (ℤ × (Fin n → ℤ)) where
  eval w x := ∑ i : Fin n, w i * x i
  setup := setup
  enc := mifeL1Enc
  keyGen K w := (mifeLinearKeyGen K w, w)
  dec sk ct := mifeLinearDec sk.2 sk.1 ct

/-- Exact algebraic decryption identity for linear-combination MIFE keys. -/
theorem mifeLinearDec_mifeL1Enc {n : ℕ} (K w x : Fin n → ℤ) :
    mifeLinearDec w (mifeLinearKeyGen K w) (fun i ↦ mifeL1Enc K i (x i)) =
      ∑ i : Fin n, w i * x i := by
  simp only [mifeLinearDec, mifeLinearKeyGen, mifeL1Enc, mul_add, Finset.sum_add_distrib,
    add_sub_cancel_right]

/-- Weighted sum of `MIFE_{ℓ₁}` ciphertexts cast to `ℝ` splits into the weighted plaintext sum
plus the linear-combination functional key `mifeLinearKeyGen K w`. -/
theorem sum_mul_mifeL1Enc_real {n : ℕ} (K w : Fin n → ℤ) (x : Fin n → ℕ) :
    (∑ i : Fin n, (w i : ℝ) * (mifeL1Enc K i (x i) : ℝ)) =
      (∑ i : Fin n, (w i : ℝ) * (x i : ℝ)) + (mifeLinearKeyGen K w : ℝ) := by
  simp only [mifeLinearKeyGen, mifeL1Enc, Int.cast_sum, Int.cast_mul, Int.cast_add,
    Int.cast_natCast]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- `mifeLinear` is universally correct for all key vectors, weights, and plaintexts. -/
theorem mifeLinear_universalCorrect {n : ℕ} (setup : ℕ → PMF (Fin n → ℤ)) :
    (mifeLinear setup).UniversalCorrect :=
  fun K w x ↦ mifeLinearDec_mifeL1Enc K w x

/-- `mifeLinear` is correct for any key distribution `setup`. -/
theorem mifeLinear_correct {n : ℕ} (setup : ℕ → PMF (Fin n → ℤ)) :
    (mifeLinear setup).Correct :=
  (mifeLinear_universalCorrect setup).correct

/-! ### Structured Datasets and Algorithm 1 (`main.tex:235-273, 446-476`) -/

/-- A cell entry in a structured medical dataset (Section 2, `main.tex:235-243`): categorical,
ordinal, or numerical. -/
inductive CellValue : Type
  | categorical (val : List Bool)
  | ordinal (val : List Bool)
  | numerical (val : ℤ)
  deriving DecidableEq

/-- An encrypted cell in `EDS` produced by Algorithm 1 (`main.tex:446-476`): either a salted
hash digest for categorical/ordinal variables, or an MIFE ciphertext paired with the key index
`H(k_{i,j})` for numerical variables. -/
inductive EncryptedCell : Type
  | hashed (digest : List Bool)
  | encrypted (ciphertext : ℤ) (keyIndex : List Bool)
  deriving DecidableEq

/-- Extract the integer ciphertext of an encrypted numerical cell (totalized to `0` on hashed
cells). -/
def EncryptedCell.ciphertextOrZero : EncryptedCell → ℤ
  | .encrypted ct _ => ct
  | .hashed _ => 0

/-- Extract the key index of an encrypted numerical cell (totalized to `[]` on hashed cells). -/
def EncryptedCell.keyIndexOrEmpty : EncryptedCell → List Bool
  | .encrypted _ idx => idx
  | .hashed _ => []

/-- A structured plaintext dataset with `r` cases (rows) and `c` variables (columns). -/
abbrev Dataset (r c : ℕ) := Fin r → Fin c → CellValue

/-- An encrypted dataset `EDS` with `r` rows and `c` columns stored at the CSP. -/
abbrev EncryptedDataset (r c : ℕ) := Fin r → Fin c → EncryptedCell

/-- The two lookup lists outsourced by the Curator to the Master Authority during `PSFE.Setup`
(Section 6 and Algorithm 1, `main.tex:444-476`):
* `saltedHashes` (`L_{MA_s}`): pairs `(H(v), H(v ‖ s))` linking unsalted and salted hashes of
  categorical and ordinal entries.
* `keyIndexMap` (`L_{MA_k}`): pairs `(k_{i,j}, H(k_{i,j}))` linking numerical MIFE keys to their
  hash indexes. -/
@[ext]
structure MAKeyTables : Type where
  /-- Salted-hash lookup table `L_{MA_s}`. -/
  saltedHashes : List (List Bool × List Bool)
  /-- Key-index lookup table `L_{MA_k}`. -/
  keyIndexMap : List (ℤ × List Bool)
  deriving DecidableEq

/-- Output of Algorithm 1 (`main.tex:446-476`): the encrypted
dataset `EDS` outsourced to the CSP and the tables `(L_{MA_s}, L_{MA_k})` outsourced to MA. -/
@[ext]
structure DatasetEncryptionOutput (r c : ℕ) : Type where
  /-- Encrypted dataset `EDS` sent to the CSP. -/
  eds : EncryptedDataset r c
  /-- Salted-hash and key-index lists sent to the Master Authority. -/
  maTables : MAKeyTables

/-- Cell-level transformation of Algorithm 1 (`main.tex:460-470`). -/
def encryptCell (H : List Bool → List Bool) (saltConcat : List Bool → ℤ → List Bool)
    (encKey : ℤ → List Bool) (salt key : ℤ) : CellValue → EncryptedCell
  | .categorical v => .hashed (H (saltConcat v salt))
  | .ordinal v => .hashed (H (saltConcat v salt))
  | .numerical x => .encrypted (x + key) (H (encKey key))

/-- Collect all `(H(v), H(v ‖ s_{i,j}))` entries for categorical/ordinal cells in row-major
order (`L_{MA_s}`, Algorithm 1 lines 8–11, `main.tex:460-463`). -/
def buildSaltedHashList {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (ds : Dataset r c)
    (salts : Fin r → Fin c → ℤ) : List (List Bool × List Bool) :=
  (List.finRange r).flatMap fun i ↦
    (List.finRange c).filterMap fun j ↦
      match ds i j with
      | .categorical v => some (H v, H (saltConcat v (salts i j)))
      | .ordinal v => some (H v, H (saltConcat v (salts i j)))
      | .numerical _ => none

/-- Collect all `(k_{i,j}, H(k_{i,j}))` entries for numerical cells in row-major order
(`L_{MA_k}`, Algorithm 1 lines 12–16, `main.tex:465-469`). -/
def buildKeyIndexList {r c : ℕ} (H : List Bool → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (keys : Fin r → Fin c → ℤ) : List (ℤ × List Bool) :=
  (List.finRange r).flatMap fun i ↦
    (List.finRange c).filterMap fun j ↦
      match ds i j with
      | .categorical _ => none
      | .ordinal _ => none
      | .numerical _ => some (keys i j, H (encKey (keys i j)))

/-- Algorithm 1 (`Dataset Encryption`, `main.tex:446-476`):
given a plaintext dataset `ds`, cryptographic hash `H`, deterministic salt concatenation and
key encoding maps, salts `salts`, and MIFE keys `keys`, produces the encrypted dataset `EDS`
and the Master Authority tables `L_{MA_s}` and `L_{MA_k}`. -/
def encryptDataset {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (salts keys : Fin r → Fin c → ℤ) : DatasetEncryptionOutput r c where
  eds i j := encryptCell H saltConcat encKey (salts i j) (keys i j) (ds i j)
  maTables :=
    { saltedHashes := buildSaltedHashList H saltConcat ds salts
      keyIndexMap := buildKeyIndexList H encKey ds keys }

/-- Algorithm 1 hashes every categorical cell with its salt and records `(H(v), H(v ‖ s))` in
`L_{MA_s}`. -/
theorem encryptDataset_categorical {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (salts keys : Fin r → Fin c → ℤ) (i : Fin r) (j : Fin c)
    {v : List Bool} (hv : ds i j = .categorical v) :
    let out := encryptDataset H saltConcat encKey ds salts keys
    out.eds i j = .hashed (H (saltConcat v (salts i j))) ∧
      (H v, H (saltConcat v (salts i j))) ∈ out.maTables.saltedHashes := by
  dsimp only [encryptDataset, encryptCell, buildSaltedHashList]
  refine ⟨by rw [hv], ?_⟩
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨j, List.mem_finRange j, by rw [hv]⟩

/-- Algorithm 1 hashes every ordinal cell with its salt and records `(H(v), H(v ‖ s))` in
`L_{MA_s}`. -/
theorem encryptDataset_ordinal {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (salts keys : Fin r → Fin c → ℤ) (i : Fin r) (j : Fin c)
    {v : List Bool} (hv : ds i j = .ordinal v) :
    let out := encryptDataset H saltConcat encKey ds salts keys
    out.eds i j = .hashed (H (saltConcat v (salts i j))) ∧
      (H v, H (saltConcat v (salts i j))) ∈ out.maTables.saltedHashes := by
  dsimp only [encryptDataset, encryptCell, buildSaltedHashList]
  refine ⟨by rw [hv], ?_⟩
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨j, List.mem_finRange j, by rw [hv]⟩

/-- Algorithm 1 encrypts every numerical cell `x` as `(x + k_{i,j}, H(k_{i,j}))` and records
`(k_{i,j}, H(k_{i,j}))` in `L_{MA_k}`. -/
theorem encryptDataset_numerical {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (salts keys : Fin r → Fin c → ℤ) (i : Fin r) (j : Fin c)
    {x : ℤ} (hx : ds i j = .numerical x) :
    let out := encryptDataset H saltConcat encKey ds salts keys
    out.eds i j = .encrypted (x + keys i j) (H (encKey (keys i j))) ∧
      (keys i j, H (encKey (keys i j))) ∈ out.maTables.keyIndexMap := by
  dsimp only [encryptDataset, encryptCell, buildKeyIndexList]
  refine ⟨by rw [hx], ?_⟩
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨j, List.mem_finRange j, by rw [hx]⟩

/-! ### `PSFE.Read` Noisy Functional Decryption Algebra (`main.tex:503-510`) -/

/-- Exact algebraic decryption identity in `PSFE.Read` (`main.tex:508-510`) for a subset `S` of
numerical cells encrypted by Algorithm 1: when MA adds noise `e : ℝ` to the functional key
`sk_f = ∑ p ∈ S, k_p`, the analyst's decryption `(∑ p ∈ S, c_p) - (sk_f + e)` cancels all
encryption keys and equals `(∑ p ∈ S, x_p) - e`. -/
theorem psfeRead_dec_eq_sub {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (salts keys : Fin r → Fin c → ℤ)
    (S : Finset (Fin r × Fin c)) (x : Fin r × Fin c → ℤ)
    (hx : ∀ p ∈ S, ds p.1 p.2 = .numerical (x p)) (e : ℝ) :
    let out := encryptDataset H saltConcat encKey ds salts keys
    let skF : ℝ := ∑ p ∈ S, (keys p.1 p.2 : ℝ)
    (∑ p ∈ S, ((out.eds p.1 p.2).ciphertextOrZero : ℝ)) - (skF + e) =
      (∑ p ∈ S, (x p : ℝ)) - e := by
  dsimp only
  have hsum :
      (∑ p ∈ S, (((encryptDataset H saltConcat encKey ds salts keys).eds p.1 p.2).ciphertextOrZero :
        ℝ)) = (∑ p ∈ S, (x p : ℝ)) + ∑ p ∈ S, (keys p.1 p.2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hcell := (encryptDataset_numerical H saltConcat encKey ds salts keys p.1 p.2
      (hx p hp)).1
    rw [hcell]
    simp only [EncryptedCell.ciphertextOrZero, Int.cast_add]
  rw [hsum]
  ring

/-- Variant of `psfeRead_dec_eq_sub` with `sk_f' = sk_f - e`, yielding `(∑ p ∈ S, x_p) + e`
directly (matching the displayed `+ e` sign in `main.tex:509`). -/
theorem psfeRead_dec_sub_noise_eq_add {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (salts keys : Fin r → Fin c → ℤ)
    (S : Finset (Fin r × Fin c)) (x : Fin r × Fin c → ℤ)
    (hx : ∀ p ∈ S, ds p.1 p.2 = .numerical (x p)) (e : ℝ) :
    let out := encryptDataset H saltConcat encKey ds salts keys
    let skF : ℝ := ∑ p ∈ S, (keys p.1 p.2 : ℝ)
    (∑ p ∈ S, ((out.eds p.1 p.2).ciphertextOrZero : ℝ)) - (skF - e) =
      (∑ p ∈ S, (x p : ℝ)) + e := by
  have h := psfeRead_dec_eq_sub H saltConcat encKey ds salts keys S x hx (-e)
  simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using h

/-- Weighted linear-combination decryption identity in `PSFE.Read` (`main.tex:503`) for a subset
`S` of numerical cells encrypted by Algorithm 1. -/
theorem psfeRead_linear_dec_eq_sub {r c : ℕ} (H : List Bool → List Bool)
    (saltConcat : List Bool → ℤ → List Bool) (encKey : ℤ → List Bool)
    (ds : Dataset r c) (salts keys : Fin r → Fin c → ℤ)
    (S : Finset (Fin r × Fin c)) (x w : Fin r × Fin c → ℤ)
    (hx : ∀ p ∈ S, ds p.1 p.2 = .numerical (x p)) (e : ℝ) :
    let out := encryptDataset H saltConcat encKey ds salts keys
    let skF : ℝ := ∑ p ∈ S, (w p : ℝ) * (keys p.1 p.2 : ℝ)
    (∑ p ∈ S, (w p : ℝ) * ((out.eds p.1 p.2).ciphertextOrZero : ℝ)) - (skF + e) =
      (∑ p ∈ S, (w p : ℝ) * (x p : ℝ)) - e := by
  dsimp only
  have hsum :
      (∑ p ∈ S, (w p : ℝ) *
        (((encryptDataset H saltConcat encKey ds salts keys).eds p.1 p.2).ciphertextOrZero : ℝ)) =
      (∑ p ∈ S, (w p : ℝ) * (x p : ℝ)) + ∑ p ∈ S, (w p : ℝ) * (keys p.1 p.2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hcell := (encryptDataset_numerical H saltConcat encKey ds salts keys p.1 p.2
      (hx p hp)).1
    rw [hcell]
    simp only [EncryptedCell.ciphertextOrZero, Int.cast_add]
    ring
  rw [hsum]
  ring

/-! ### Non-Degenerate Witness on Table 1 (`main.tex:249-273`) -/

/-- Age column of the four-patient dataset in Table 1 (`main.tex:249-273`): Dennis (27),
Shawn (58), Dirk (41), Scottie (65). -/
def table1Ages : Fin 4 → ℤ :=
  ![27, 58, 41, 65]

/-- Structured `4 × 3` medical dataset modeled after Table 1 (`main.tex:249-273`): column `0` is
diagnosis (categorical), column `1` is condition (ordinal), and column `2` is age (numerical). -/
def table1Dataset : Dataset 4 3
  | 0, 0 => .categorical [false, false] -- covid19
  | 0, 1 => .ordinal [false]            -- mild
  | 0, 2 => .numerical 27               -- Dennis's age
  | 1, 0 => .categorical [false, true]  -- flu
  | 1, 1 => .ordinal [true, false]      -- severe
  | 1, 2 => .numerical 58               -- Shawn's age
  | 2, 0 => .categorical [false, true]  -- flu
  | 2, 1 => .ordinal [false]            -- mild
  | 2, 2 => .numerical 41               -- Dirk's age
  | 3, 0 => .categorical [true, false]  -- pneumonia
  | 3, 1 => .ordinal [true, true]       -- critical
  | 3, 2 => .numerical 65               -- Scottie's age

/-- Non-degenerate witness instantiating `MIFE_{ℓ₁}` and Algorithm 1 on the four-patient medical
dataset of Table 1 (`main.tex:249-273`), verifying exact age-sum recovery (`191`) across all
four patients and `flu`-subgroup recovery (`99`) under mixed-sign encryption keys. -/
theorem table1_mifeL1_witness :
    let K : Fin 4 → ℤ := ![13, -7, 42, -19]
    let H : List Bool → List Bool := fun w ↦ w
    let saltConcat : List Bool → ℤ → List Bool := fun w s ↦ (decide (0 ≤ s)) :: w
    let encKey : ℤ → List Bool := fun k ↦ [decide (0 ≤ k)]
    let keys : Fin 4 → Fin 3 → ℤ := fun i _ ↦ K i
    let salts : Fin 4 → Fin 3 → ℤ := fun i j ↦ (i.val + j.val : ℤ)
    let out := encryptDataset H saltConcat encKey table1Dataset salts keys
    mifeL1Dec (mifeL1KeyGen K) (fun i ↦ mifeL1Enc K i (table1Ages i)) = 191 ∧
      (∑ i ∈ ({1, 2} : Finset (Fin 4)), (out.eds i 2).ciphertextOrZero) -
        (∑ i ∈ ({1, 2} : Finset (Fin 4)), K i) = 99 ∧
      ([false, true], [true, false, true]) ∈ out.maTables.saltedHashes := by
  decide

attribute [nolint defsWithUnderscore]
  SymmetricMIFE.eval SymmetricMIFE.setup SymmetricMIFE.enc SymmetricMIFE.keyGen SymmetricMIFE.dec
  SymmetricMIFE.Correct SymmetricMIFE.UniversalCorrect
  mifeL1Enc mifeL1KeyGen mifeL1Dec mifeL1 mifeLinearKeyGen mifeLinearDec mifeLinear
  instDecidableEqCellValue instDecidableEqCellValue.decEq
  instDecidableEqEncryptedCell instDecidableEqEncryptedCell.decEq
  EncryptedCell.ciphertextOrZero EncryptedCell.keyIndexOrEmpty Dataset EncryptedDataset
  MAKeyTables.saltedHashes MAKeyTables.keyIndexMap
  instDecidableEqMAKeyTables instDecidableEqMAKeyTables.decEq
  DatasetEncryptionOutput.eds DatasetEncryptionOutput.maTables
  encryptCell buildSaltedHashList buildKeyIndexList encryptDataset table1Ages table1Dataset

end Papers.arxiv_2205_03083
