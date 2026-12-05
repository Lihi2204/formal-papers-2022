module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Hamming and List-Recovery Metrics, Balls, Radii, and Combinatorial Characterizations

Foundational metric, ball, sphere, volume, list-decodability, list-recoverability, hashing, and
Chebyshev radius definitions and theorems (under standard Lean axioms) for Nicolas Resch,
Chen Yuan, and Yihan Zhang, *Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and
List-Recovery* (`arXiv:2210.07754`).

## Main declarations

* **Distinguished-$q$ Hamming weight, real-radius balls/spheres, slices, and re-centering**:
  `hammingWtDistinguished`, `hammingBallReal`, `hammingSphereReal`, `constHammingSlice`,
  `card_constHammingSlice`, `IsListDecodable`, `IsListDecodable.image_coordPerm`,
  `exists_coordPerm_hammingWtDistinguished`.
* **List-recovery distance, weight, balls/spheres, exact volume, and $\ell = 1$ reductions**:
  `listRecDist`, `listRecWt`, `stdListRecTuple`, `constListRecSlice`, `card_constListRecSlice`,
  `listRecBall`, `listRecSphere`, `listRecBallReal`, `listRecSphereReal`, `listRecBallVolume`,
  `card_listRecBall`, `listRecBallVolume_one_eq_hammingBallVolume`, `IsListRecoverable`,
  `isListRecoverable_one_iff_isListDecodable`, `IsListRecoverable.image_coordPerm`,
  `exists_coordPerm_listRecWt`.
* **Zero-error list-recovery and $(q, \ell + 1)$-hashing**:
  `IsHashCode`, `isListRecoverable_zero_succ_iff_isHashCode`,
  `isListRecoverable_zero_pred_iff_isHashCode`.
* **Chebyshev radii and exact list-decodability / list-recoverability characterizations**:
  `subsetListDecRadius`, `codeListDecRadius`, `isListDecodable_iff_lt_codeListDecRadius`,
  `subsetListRecRadius`, `codeListRecRadius`, `isListRecoverable_iff_lt_codeListRecRadius`,
  `codeListDecRadiusMax_counterexample`, `codeListRecRadiusMax_counterexample`.

## Source correspondence

* `list-dec-qary-and-list-rec.tex`:
  * Section 1.2 (lines 186–223, zero-error list-recovery and $(q, \ell + 1)$-hashing):
    `IsHashCode`, `isListRecoverable_zero_succ_iff_isHashCode`,
    `isListRecoverable_zero_pred_iff_isHashCode`.
  * `\label{def:hamming}`: `hammingWtDistinguished`, `hammingBallReal`, `hammingSphereReal`,
    `constHammingSlice`, `card_constHammingSlice`.
  * `\label{def:list-dec}`: `IsListDecodable`.
  * `\label{def:metric-list-rec}`: `listRecDist`, `listRecWt`, `stdListRecTuple`,
    `constListRecSlice`, `listRecBall`, `listRecSphere`, `listRecBallReal`, `listRecSphereReal`,
    `listRecBallVolume`, `card_listRecBall`.
  * `\label{def:list-rec}`: `IsListRecoverable`, `isListRecoverable_one_iff_isListDecodable`.
  * `\label{def:list-dec-rad}`:
    `subsetListDecRadius`, `codeListDecRadius`, `isListDecodable_iff_lt_codeListDecRadius`.
  * `\label{def:list-rec-rad}`: `subsetListRecRadius`,
    `codeListRecRadius`, `isListRecoverable_iff_lt_codeListRecRadius`.

## Formalization Notes

In `\label{def:list-dec-rad}` (`\label{eqn:def-rad-code}`, `list-dec-qary-and-list-rec.tex:383`)
and `\label{def:list-rec-rad}` (`list-dec-qary-and-list-rec.tex:415`), the display formulas write
$\max_{\mathcal{L} \in \binom{\mathcal{C}}{L}} \mathrm{rad}(\mathcal{L})$ and
$\max_{\mathcal{L} \in \binom{\mathcal{C}}{L}} \mathrm{rad}_\ell(\mathcal{L})$, whereas the
immediately stated equivalences $\mathrm{rad}_L(\mathcal{C}) > n p$ and
$\mathrm{rad}_{\ell, L}(\mathcal{C}) > n p$ on lines 388 and 419 require taking the minimum over
$L$-subsets (`codeListDecRadius`, `codeListRecRadius`); `codeListDecRadiusMax_counterexample` and
`codeListRecRadiusMax_counterexample` exhibit an explicit binary code refuting the `max`
characterization under all standing assumptions.
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Set TauCeti

/-! ### 1. Distinguished-$q$ Hamming Weight, Real-Radius Balls/Spheres, and List-Decodability -/

section HammingPreliminaries

/-- Distinguished-$q$ Hamming weight $\mathrm{wt}_{\mathrm{H}}(x) = |\{i : x_i \ne q\}|$ on
`Fin n → Fin q`, where the distinguished last symbol $q \in \{1, \dots, q\}$ corresponds to
`(a : ℕ) + 1 = q` in `0`-indexed `Fin q`. -/
def hammingWtDistinguished {n q : ℕ} (x : Fin n → Fin q) : ℕ :=
  (Finset.univ.filter fun i ↦ (x i : ℕ) + 1 ≠ q).card

/-- Definitional expansion of `hammingWtDistinguished`. -/
theorem hammingWtDistinguished_def {n q : ℕ} (x : Fin n → Fin q) :
    hammingWtDistinguished x = (Finset.univ.filter fun i ↦ (x i : ℕ) + 1 ≠ q).card := by rfl

@[simp, grind =]
theorem hammingWtDistinguished_zero_length {q : ℕ} (x : Fin 0 → Fin q) :
    hammingWtDistinguished x = 0 := by simp [hammingWtDistinguished_def]

@[simp, grind =]
theorem hammingWtDistinguished_const_last {n q : ℕ} (hq : 1 ≤ q) :
    hammingWtDistinguished (fun _ : Fin n ↦ (⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ : Fin q)) = 0 := by
  rw [hammingWtDistinguished_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; simp [Nat.sub_add_cancel hq]

/-- The distinguished-$q$ Hamming weight of any word in `Fin n → Fin q` is at most `n`. -/
theorem hammingWtDistinguished_le {n q : ℕ} (x : Fin n → Fin q) :
    hammingWtDistinguished x ≤ n := by
  simpa [hammingWtDistinguished_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ (x i : ℕ) + 1 ≠ q)

/-- For `1 ≤ q`, `hammingWtDistinguished x` equals the Hamming distance from `x` to the constant
word `(q - 1, …, q - 1)`. -/
theorem hammingWtDistinguished_eq_hammingDist {n q : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) :
    hammingWtDistinguished x = hammingDist x (fun _ ↦ ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩) := by
  rw [hammingWtDistinguished_def, hammingDist]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  have hlt : (x i : ℕ) < q := (x i).isLt; omega

/-- Closed Hamming ball $B_{\mathrm{H}}(y, r) = \{x \in \alpha^n : d_{\mathrm{H}}(x, y) \le r\}$
with real radius `r : ℝ`. -/
noncomputable def hammingBallReal {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) (r : ℝ) : Finset (Fin n → α) :=
  Finset.univ.filter fun x ↦ (hammingDist x y : ℝ) ≤ r

/-- Definitional expansion of `hammingBallReal`. -/
theorem hammingBallReal_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) (r : ℝ) :
    hammingBallReal y r = Finset.univ.filter fun x ↦ (hammingDist x y : ℝ) ≤ r := by rfl

@[simp, grind =]
theorem mem_hammingBallReal {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {x y : Fin n → α} {r : ℝ} :
    x ∈ hammingBallReal y r ↔ (hammingDist x y : ℝ) ≤ r := by simp [hammingBallReal_def]

/-- Hamming sphere $S_{\mathrm{H}}(y, r) = \{x \in \alpha^n : d_{\mathrm{H}}(x, y) = r\}$ with
real radius `r : ℝ`. -/
noncomputable def hammingSphereReal {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) (r : ℝ) : Finset (Fin n → α) :=
  Finset.univ.filter fun x ↦ (hammingDist x y : ℝ) = r

/-- Definitional expansion of `hammingSphereReal`. -/
theorem hammingSphereReal_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) (r : ℝ) :
    hammingSphereReal y r = Finset.univ.filter fun x ↦ (hammingDist x y : ℝ) = r := by rfl

@[simp, grind =]
theorem mem_hammingSphereReal {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {x y : Fin n → α} {r : ℝ} :
    x ∈ hammingSphereReal y r ↔ (hammingDist x y : ℝ) = r := by simp [hammingSphereReal_def]

@[simp]
theorem hammingSphereReal_natCast {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) (m : ℕ) : hammingSphereReal y (m : ℝ) = hammingSphere y m := by
  ext x; simp [hammingDist_comm]

/-- Monotonicity of `hammingBallReal` in the real radius `r`. -/
theorem hammingBallReal_mono {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    hammingBallReal y r₁ ⊆ hammingBallReal y r₂ := fun _ hx ↦
  mem_hammingBallReal.mpr ((mem_hammingBallReal.mp hx).trans hr)

/-- A closed real-radius Hamming ball of negative radius is empty. -/
theorem hammingBallReal_eq_empty_of_neg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) {r : ℝ} (hr : r < 0) : hammingBallReal y r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
  linarith [mem_hammingBallReal.mp hx, Nat.cast_nonneg (α := ℝ) (hammingDist x y)]

/-- For `0 ≤ r`, `hammingBallReal y r` coincides with `hammingBall y ⌊r⌋₊`. -/
theorem hammingBallReal_eq_hammingBall_natFloor {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) {r : ℝ} (hr : 0 ≤ r) :
    hammingBallReal y r = hammingBall y ⌊r⌋₊ := by
  ext x; rw [mem_hammingBallReal, mem_hammingBall, hammingDist_comm, Nat.le_floor_iff hr]

@[simp]
theorem hammingBallReal_natCast {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) (m : ℕ) : hammingBallReal y (m : ℝ) = hammingBall y m := by
  rw [hammingBallReal_eq_hammingBall_natFloor y (Nat.cast_nonneg m), Nat.floor_natCast]

/-- When `(n : ℝ) ≤ r`, `hammingBallReal y r` covers `Finset.univ`. -/
theorem hammingBallReal_eq_univ_of_le {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) {r : ℝ} (hr : (n : ℝ) ≤ r) : hammingBallReal y r = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro x; rw [mem_hammingBallReal]
  have hdist : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  exact (Nat.cast_le.mpr hdist).trans hr

/-- For `0 ≤ r`, `(hammingBallReal y r).card` equals `hammingBallVolume (Fintype.card α) n ⌊r⌋₊`. -/
theorem card_hammingBallReal_of_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin n → α) {r : ℝ} (hr : 0 ≤ r) :
    (hammingBallReal y r).card = hammingBallVolume (Fintype.card α) n ⌊r⌋₊ := by
  rw [hammingBallReal_eq_hammingBall_natFloor y hr, card_hammingBall, Fintype.card_fin]

/-- Constant-weight slice $\{x \in [q]^n : \mathrm{wt}_{\mathrm{H}}(x) = m\}$ wrt
`hammingWtDistinguished`. -/
def constHammingSlice (n q m : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x ↦ hammingWtDistinguished x = m

/-- Definitional expansion of `constHammingSlice`. -/
theorem constHammingSlice_def (n q m : ℕ) :
    constHammingSlice n q m = Finset.univ.filter fun x ↦ hammingWtDistinguished x = m := by rfl

@[simp, grind =]
theorem mem_constHammingSlice {n q m : ℕ} {x : Fin n → Fin q} :
    x ∈ constHammingSlice n q m ↔ hammingWtDistinguished x = m := by simp [constHammingSlice_def]

/-- Exact cardinality $\binom{n}{m}(q - 1)^m$ of `constHammingSlice n q m` (`1 ≤ q`, `m ≤ n`). -/
theorem card_constHammingSlice {n q m : ℕ} (hq : 1 ≤ q) (hm : m ≤ n) :
    (constHammingSlice n q m).card = n.choose m * (q - 1) ^ m := by
  let qVec : Fin n → Fin q := fun _ ↦ ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
  have heq : constHammingSlice n q m = hammingSphere qVec m := by
    ext x
    rw [mem_constHammingSlice, mem_hammingSphere, hammingWtDistinguished_eq_hammingDist hq x,
      hammingDist_comm]
  rcases eq_or_lt_of_le hm with rfl | _ <;>
    rw [heq, card_hammingSphere, Fintype.card_fin, Fintype.card_fin, hammingSphereVolume_def]

/-- A code `C ⊆ Fin n → Fin q` is `(p, L)_q`-list-decodable if every Hamming ball of radius `n * p`
contains strictly fewer than `L` codewords of `C`. -/
def IsListDecodable {n q : ℕ} (p : ℝ) (L : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ y : Fin n → Fin q, (C ∩ hammingBallReal y (n * p)).card < L

/-- Definitional expansion of `IsListDecodable`. -/
theorem isListDecodable_def {n q : ℕ} (p : ℝ) (L : ℕ) (C : Finset (Fin n → Fin q)) :
    IsListDecodable p L C =
      (∀ y : Fin n → Fin q, (C ∩ hammingBallReal y (n * p)).card < L) := by rfl

@[simp, grind =]
theorem isListDecodable_iff {n q : ℕ} {p : ℝ} {L : ℕ} {C : Finset (Fin n → Fin q)} :
    IsListDecodable p L C ↔ ∀ y : Fin n → Fin q, (C ∩ hammingBallReal y (n * p)).card < L := by
  rfl

/-- Antitonicity of `IsListDecodable` in the relative decoding radius `p`. -/
theorem IsListDecodable.anti {n q : ℕ} {p₁ p₂ : ℝ} {L : ℕ} {C : Finset (Fin n → Fin q)}
    (h : IsListDecodable p₂ L C) (hp : p₁ ≤ p₂) : IsListDecodable p₁ L C := fun y ↦
  (Finset.card_le_card (Finset.inter_subset_inter_left
    (hammingBallReal_mono y (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))))).trans_lt (h y)

/-- Monotonicity of `IsListDecodable` in the list-size bound `L`. -/
theorem IsListDecodable.mono {n q : ℕ} {p : ℝ} {L₁ L₂ : ℕ} {C : Finset (Fin n → Fin q)}
    (h : IsListDecodable p L₁ C) (hL : L₁ ≤ L₂) : IsListDecodable p L₂ C := fun y ↦
  (h y).trans_le hL

/-- Any subcode of a `(p, L)_q`-list-decodable code is `(p, L)_q`-list-decodable. -/
theorem IsListDecodable.subset {n q : ℕ} {p : ℝ} {L : ℕ} {C₁ C₂ : Finset (Fin n → Fin q)}
    (h : IsListDecodable p L C₂) (hsub : C₁ ⊆ C₂) : IsListDecodable p L C₁ := fun y ↦
  (Finset.card_le_card (Finset.inter_subset_inter_right hsub)).trans_lt (h y)

/-- Any code with strictly fewer than `L` codewords is `(p, L)_q`-list-decodable. -/
theorem isListDecodable_of_card_lt {n q : ℕ} {p : ℝ} {L : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : C.card < L) : IsListDecodable p L C := fun _ ↦
  (Finset.card_le_card Finset.inter_subset_left).trans_lt hC

/-- When `1 ≤ p` and `C` is `(p, L)_q`-list-decodable (`1 ≤ q`), `C.card < L`. -/
theorem IsListDecodable.card_lt_of_one_le {n q L : ℕ} {p : ℝ} {C : Finset (Fin n → Fin q)}
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hdec : IsListDecodable p L C) : C.card < L := by
  let y₀ : Fin n → Fin q := fun _ ↦ ⟨0, hq⟩
  have hle : (n : ℝ) ≤ n * p := le_mul_of_one_le_right (Nat.cast_nonneg n) hp
  have huniv := hammingBallReal_eq_univ_of_le y₀ hle
  have hy := hdec y₀
  rwa [huniv, Finset.inter_univ] at hy

/-- Coordinatewise alphabet permutations preserve Hamming distance. -/
private lemma hammingDist_coordPerm {n : ℕ} {α : Type*} [DecidableEq α]
    (π : Fin n → Equiv.Perm α) (x y : Fin n → α) :
    hammingDist (fun i ↦ π i (x i)) (fun i ↦ π i (y i)) = hammingDist x y := by
  simp only [hammingDist, ne_eq, (π _).injective.eq_iff]

/-- `(p, L)_q`-list-decodability is invariant under coordinatewise alphabet permutations. -/
theorem IsListDecodable.image_coordPerm {n q L : ℕ} {p : ℝ} {C : Finset (Fin n → Fin q)}
    (hC : IsListDecodable p L C) (π : Fin n → Equiv.Perm (Fin q)) :
    IsListDecodable p L (C.image fun x i ↦ π i (x i)) := by
  let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight π
  have he_coe : (fun x i ↦ π i (x i)) = e := rfl
  rw [he_coe]
  intro y
  have hd (x : Fin n → Fin q) : hammingDist (e x) y = hammingDist x (e.symm y) := by
    have h1 := hammingDist_coordPerm π x (e.symm y)
    have h2 : (fun i ↦ π i (e.symm y i)) = y := by
      ext i; exact congrArg Fin.val ((π i).apply_symm_apply (y i))
    have h3 : (fun i ↦ π i (x i)) = e x := rfl
    rwa [h2, h3] at h1
  have himg : (C.image e) ∩ hammingBallReal y (n * p) =
      (C ∩ hammingBallReal (e.symm y) (n * p)).image e := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, mem_hammingBallReal]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hdist⟩
      exact ⟨x, ⟨hx, hd x ▸ hdist⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hdist⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hd x).symm ▸ hdist⟩
  rw [himg, Finset.card_image_of_injective _ e.injective]
  exact hC (e.symm y)

/-- Re-centering a word `c : Fin n → Fin q` to `(q - 1, …, q - 1)` by coordinatewise symbol
transpositions turns `hammingDist x c` into `hammingWtDistinguished`. -/
theorem exists_coordPerm_hammingWtDistinguished {n q : ℕ} (hq : 1 ≤ q) (c : Fin n → Fin q) :
    ∃ π : Fin n → Equiv.Perm (Fin q),
      ∀ x : Fin n → Fin q,
        hammingWtDistinguished (fun i ↦ π i (x i)) = hammingDist x c := by
  let qSym : Fin q := ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
  refine ⟨fun i ↦ Equiv.swap (c i) qSym, fun x ↦ ?_⟩
  rw [hammingWtDistinguished_eq_hammingDist hq]
  have hc : (fun _ : Fin n ↦ qSym) = fun i ↦ Equiv.swap (c i) qSym (c i) := by
    ext i; simp
  rw [hc]
  exact hammingDist_coordPerm (fun i ↦ Equiv.swap (c i) qSym) x c

end HammingPreliminaries

/-! ### 2. List-Recovery Distance, Weight, Balls/Spheres, Exact Volume, and Hashing -/

section ListRecovery

/-- List-recovery distance $d_{\mathrm{LR}}(x, Y) = |\{i \in [n] : x_i \notin Y_i\}|$ between
`x : Fin n → Fin q` and `Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}`. -/
def listRecDist {n q ℓ : ℕ} (x : Fin n → Fin q)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ∉ (Y i).1).card

/-- Definitional expansion of `listRecDist`. -/
theorem listRecDist_def {n q ℓ : ℕ} (x : Fin n → Fin q)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) :
    listRecDist x Y = (Finset.univ.filter fun i ↦ x i ∉ (Y i).1).card := by rfl

/-- The list-recovery distance never exceeds the blocklength `n`. -/
theorem listRecDist_le {n q ℓ : ℕ} (x : Fin n → Fin q)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) : listRecDist x Y ≤ n := by
  simpa [listRecDist_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ∉ (Y i).1)

/-- List-recovery weight $\mathrm{wt}_{\mathrm{LR}}(x) = |\{i \in [n] : x_i < q - \ell\}|$. -/
def listRecWt {n q : ℕ} (ℓ : ℕ) (x : Fin n → Fin q) : ℕ :=
  (Finset.univ.filter fun i ↦ (x i : ℕ) < q - ℓ).card

/-- Definitional expansion of `listRecWt`. -/
theorem listRecWt_def {n q : ℕ} (ℓ : ℕ) (x : Fin n → Fin q) :
    listRecWt ℓ x = (Finset.univ.filter fun i ↦ (x i : ℕ) < q - ℓ).card := by rfl

/-- The list-recovery weight of any word in `Fin n → Fin q` is at most `n`. -/
theorem listRecWt_le {n q : ℕ} (ℓ : ℕ) (x : Fin n → Fin q) : listRecWt ℓ x ≤ n := by
  simpa [listRecWt_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ (x i : ℕ) < q - ℓ)

@[simp]
theorem listRecWt_zero_length {q : ℕ} (ℓ : ℕ) (x : Fin 0 → Fin q) :
    listRecWt ℓ x = 0 := by simp [listRecWt_def]

/-- At input list size `ℓ = 1` (`1 ≤ q`), `listRecWt 1 x` equals `hammingWtDistinguished x`. -/
theorem listRecWt_one_eq_hammingWtDistinguished {n q : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) :
    listRecWt 1 x = hammingWtDistinguished x := by
  rw [hammingWtDistinguished_eq_hammingDist hq x, listRecWt_def, hammingDist]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  have hlt : (x i : ℕ) < q := (x i).isLt; omega

/-- In `Fin q`, the upper-tail subset `{a : Fin q | q - ℓ ≤ (a : ℕ)}` has cardinality `ℓ` when
`ℓ ≤ q`. -/
theorem card_filter_ge_sub (q ℓ : ℕ) (hℓ : ℓ ≤ q) :
    (Finset.univ.filter fun a : Fin q ↦ q - ℓ ≤ (a : ℕ)).card = ℓ := by
  let emb : Fin ℓ ↪ Fin q :=
    ⟨fun j ↦ ⟨q - ℓ + j.1, by omega⟩, fun j₁ j₂ h ↦ by simp only [Fin.mk.injEq] at h; ext; omega⟩
  have hmap : Finset.univ.map emb = Finset.univ.filter (fun a : Fin q ↦ q - ℓ ≤ (a : ℕ)) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun ha ↦ ⟨⟨(a : ℕ) - (q - ℓ), by have := a.isLt; omega⟩, ?_⟩⟩
    · rintro ⟨j, rfl⟩; change q - ℓ ≤ q - ℓ + j.1; omega
    · ext; change q - ℓ + ((a : ℕ) - (q - ℓ)) = (a : ℕ); omega
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- In `Fin q`, the lower-tail subset `{a : Fin q | (a : ℕ) < q - ℓ}` has cardinality `q - ℓ`. -/
theorem card_filter_lt_sub (q ℓ : ℕ) :
    (Finset.univ.filter fun a : Fin q ↦ (a : ℕ) < q - ℓ).card = q - ℓ := by
  let emb : Fin (q - ℓ) ↪ Fin q :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦ by simp only [Fin.mk.injEq] at h; ext; omega⟩
  have hmap : Finset.univ.map emb = Finset.univ.filter (fun a : Fin q ↦ (a : ℕ) < q - ℓ) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun ha ↦ ⟨⟨(a : ℕ), ha⟩, ?_⟩⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
    · ext; rfl
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Standard reference tuple $\mathcal{Y}_\ell = (\{q - \ell + 1, \dots, q\}, \dots,
\{q - \ell + 1, \dots, q\}) \in \binom{[q]}{\ell}^n$ represented in `0`-indexed `Fin q` by
`{a : Fin q | q - ℓ ≤ (a : ℕ)}`. -/
def stdListRecTuple (n q ℓ : ℕ) (hℓ : ℓ ≤ q) :
    Fin n → {S : Finset (Fin q) // S.card = ℓ} :=
  fun _ ↦ ⟨Finset.univ.filter fun a : Fin q ↦ q - ℓ ≤ (a : ℕ), card_filter_ge_sub q ℓ hℓ⟩

/-- Definitional expansion of `stdListRecTuple`. -/
theorem stdListRecTuple_def (n q ℓ : ℕ) (hℓ : ℓ ≤ q) :
    stdListRecTuple n q ℓ hℓ =
      fun _ ↦ ⟨Finset.univ.filter fun a : Fin q ↦ q - ℓ ≤ (a : ℕ),
        card_filter_ge_sub q ℓ hℓ⟩ := by rfl

@[simp, grind =]
theorem coe_stdListRecTuple_apply (n q ℓ : ℕ) (hℓ : ℓ ≤ q) (i : Fin n) :
    (stdListRecTuple n q ℓ hℓ i).1 = Finset.univ.filter (fun a : Fin q ↦ q - ℓ ≤ (a : ℕ)) := by
  rfl

/-- For `ℓ ≤ q`, `listRecWt ℓ x` equals `listRecDist x (stdListRecTuple n q ℓ hℓ)`. -/
theorem listRecWt_eq_listRecDist_std {n q ℓ : ℕ} (hℓ : ℓ ≤ q) (x : Fin n → Fin q) :
    listRecWt ℓ x = listRecDist x (stdListRecTuple n q ℓ hℓ) := by
  rw [listRecWt_def, listRecDist_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coe_stdListRecTuple_apply, not_le]

/-- Constant list-recovery weight slice $\{x \in [q]^n : \mathrm{wt}_{\mathrm{LR}}(x) = m\}$. -/
def constListRecSlice (n q ℓ m : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x ↦ listRecWt ℓ x = m

/-- Definitional expansion of `constListRecSlice`. -/
theorem constListRecSlice_def (n q ℓ m : ℕ) :
    constListRecSlice n q ℓ m = Finset.univ.filter fun x ↦ listRecWt ℓ x = m := by rfl

@[simp, grind =]
theorem mem_constListRecSlice {n q ℓ m : ℕ} {x : Fin n → Fin q} :
    x ∈ constListRecSlice n q ℓ m ↔ listRecWt ℓ x = m := by simp [constListRecSlice_def]

private lemma listRecWt_cons {n q : ℕ} (ℓ : ℕ) (a : Fin q) (x : Fin n → Fin q) :
    listRecWt ℓ (Fin.cons a x) =
      (if (a : ℕ) < q - ℓ then 1 else 0) + listRecWt ℓ x := by
  rw [listRecWt_def, Fin.univ_succ, Finset.filter_cons]
  simp only [Fin.cons_zero]
  split_ifs with ha
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm, listRecWt_def]; rfl
  · rw [zero_add, Finset.filter_map, Finset.card_map, listRecWt_def]; rfl

/-- Exact cardinality $\binom{n}{m}(q - \ell)^m \ell^{n - m}$ of `constListRecSlice n q ℓ m` for
`ℓ ≤ q` and `m ≤ n`. -/
theorem card_constListRecSlice {n q ℓ m : ℕ} (hℓ : ℓ ≤ q) (hm : m ≤ n) :
    (constListRecSlice n q ℓ m).card = n.choose m * (q - ℓ) ^ m * ℓ ^ (n - m) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have heq : constListRecSlice 0 q ℓ 0 = Finset.univ := by
      ext x; simp only [mem_constListRecSlice, Finset.mem_univ, listRecWt_zero_length]
    rw [heq, Finset.card_univ, Fintype.card_unique]; simp
  | succ n ih =>
    let low : Finset (Fin q) := Finset.univ.filter fun a : Fin q ↦ (a : ℕ) < q - ℓ
    let high : Finset (Fin q) := Finset.univ.filter fun a : Fin q ↦ q - ℓ ≤ (a : ℕ)
    have hlow : low.card = q - ℓ := card_filter_lt_sub q ℓ
    have hhigh : high.card = ℓ := card_filter_ge_sub q ℓ hℓ
    let consEmb : Fin q × (Fin n → Fin q) ↪ (Fin (n + 1) → Fin q) :=
      (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin q).toEmbedding
    rcases m with _ | k
    · have hmap : constListRecSlice (n + 1) q ℓ 0 =
          (high ×ˢ constListRecSlice n q ℓ 0).map consEmb := by
        ext y
        simp only [mem_constListRecSlice, Finset.mem_map, Finset.mem_product, high,
          Finset.mem_filter, Finset.mem_univ, true_and, consEmb, Equiv.coe_toEmbedding]
        constructor
        · intro hy
          have hcons : listRecWt ℓ (Fin.cons (y 0) (Fin.tail y)) = 0 := by
            rwa [Fin.cons_self_tail y]
          rw [listRecWt_cons] at hcons
          have hge : q - ℓ ≤ (y 0 : ℕ) := by
            by_contra hlt; rw [not_le] at hlt; simp only [hlt, ↓reduceIte] at hcons; omega
          have hge' : ¬ (y 0 : ℕ) < q - ℓ := not_lt.mpr hge
          simp only [hge', ↓reduceIte, zero_add] at hcons
          exact ⟨(y 0, Fin.tail y), ⟨hge, hcons⟩, Fin.cons_self_tail y⟩
        · rintro ⟨⟨a, x⟩, ⟨ha, hx⟩, rfl⟩
          change listRecWt ℓ (Fin.cons a x) = 0
          have ha' : ¬ (a : ℕ) < q - ℓ := not_lt.mpr ha
          rw [listRecWt_cons]; simp only [ha', ↓reduceIte, hx, zero_add]
      rw [hmap, Finset.card_map, Finset.card_product, hhigh, ih (Nat.zero_le n)]
      simp [pow_succ, mul_comm]
    · have hmap : constListRecSlice (n + 1) q ℓ (k + 1) =
          ((low ×ˢ constListRecSlice n q ℓ k) ∪
            (high ×ˢ constListRecSlice n q ℓ (k + 1))).map consEmb := by
        ext y
        simp only [mem_constListRecSlice, Finset.mem_map, Finset.mem_union, Finset.mem_product,
          low, high, Finset.mem_filter, Finset.mem_univ, true_and, consEmb, Equiv.coe_toEmbedding]
        constructor
        · intro hy
          have hcons : listRecWt ℓ (Fin.cons (y 0) (Fin.tail y)) = k + 1 := by
            rwa [Fin.cons_self_tail y]
          rw [listRecWt_cons] at hcons
          refine ⟨(y 0, Fin.tail y), ?_, Fin.cons_self_tail y⟩
          by_cases ha : (y 0 : ℕ) < q - ℓ
          · simp only [ha, ↓reduceIte] at hcons
            exact Or.inl ⟨ha, by dsimp only; omega⟩
          · simp only [ha, ↓reduceIte, zero_add] at hcons
            exact Or.inr ⟨not_lt.mp ha, hcons⟩
        · rintro ⟨⟨a, x⟩, hax, rfl⟩
          change listRecWt ℓ (Fin.cons a x) = k + 1
          rw [listRecWt_cons]
          rcases hax with ⟨ha, hx⟩ | ⟨ha, hx⟩
          · simp only [ha, ↓reduceIte, hx]; omega
          · have ha' : ¬ (a : ℕ) < q - ℓ := not_lt.mpr ha
            simp only [ha', ↓reduceIte, hx, zero_add]
      have hdisj : Disjoint (low ×ˢ constListRecSlice n q ℓ k)
          (high ×ˢ constListRecSlice n q ℓ (k + 1)) := by
        rw [Finset.disjoint_left]; rintro ⟨a, _⟩ h1 h2
        simp only [Finset.mem_product, low, high, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        exact (not_le_of_gt h1.1) h2.1
      rw [hmap, Finset.card_map, Finset.card_union_of_disjoint hdisj, Finset.card_product,
        Finset.card_product, hlow, hhigh]
      rcases eq_or_lt_of_le hm with hkn | hkn
      · have hk_eq : k = n := by omega
        rw [hk_eq]
        have hemp : constListRecSlice n q ℓ (n + 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
          have hle := listRecWt_le ℓ x; rw [mem_constListRecSlice.mp hx] at hle; omega
        rw [hemp, Finset.card_empty, mul_zero, add_zero, ih le_rfl]
        simp [pow_succ, mul_comm]
      · have hk1 : k + 1 ≤ n := by omega
        rw [ih (by omega), ih hk1, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ,
          show n - k = n - (k + 1) + 1 by omega]
        simp only [pow_succ]; ring

/-- Closed integer-radius list-recovery ball
$B_{\mathrm{LR}}(Y, m) = \{x \in [q]^n : d_{\mathrm{LR}}(x, Y) \le m\}$. -/
def listRecBall {n q ℓ : ℕ} (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (m : ℕ) :
    Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x ↦ listRecDist x Y ≤ m

/-- Definitional expansion of `listRecBall`. -/
theorem listRecBall_def {n q ℓ : ℕ} (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (m : ℕ) :
    listRecBall Y m = Finset.univ.filter fun x ↦ listRecDist x Y ≤ m := by rfl

@[simp, grind =]
theorem mem_listRecBall {n q ℓ : ℕ} {x : Fin n → Fin q}
    {Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}} {m : ℕ} :
    x ∈ listRecBall Y m ↔ listRecDist x Y ≤ m := by simp [listRecBall_def]

/-- Integer-radius list-recovery sphere
$S_{\mathrm{LR}}(Y, m) = \{x \in [q]^n : d_{\mathrm{LR}}(x, Y) = m\}$. -/
def listRecSphere {n q ℓ : ℕ} (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (m : ℕ) :
    Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x ↦ listRecDist x Y = m

/-- Definitional expansion of `listRecSphere`. -/
theorem listRecSphere_def {n q ℓ : ℕ} (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (m : ℕ) :
    listRecSphere Y m = Finset.univ.filter fun x ↦ listRecDist x Y = m := by rfl

@[simp, grind =]
theorem mem_listRecSphere {n q ℓ : ℕ} {x : Fin n → Fin q}
    {Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}} {m : ℕ} :
    x ∈ listRecSphere Y m ↔ listRecDist x Y = m := by simp [listRecSphere_def]

/-- Closed real-radius list-recovery ball
$B_{\mathrm{LR}}(Y, r) = \{x \in [q]^n : d_{\mathrm{LR}}(x, Y) \le r\}$. -/
noncomputable def listRecBallReal {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (r : ℝ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x ↦ (listRecDist x Y : ℝ) ≤ r

/-- Definitional expansion of `listRecBallReal`. -/
theorem listRecBallReal_def {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (r : ℝ) :
    listRecBallReal Y r = Finset.univ.filter fun x ↦ (listRecDist x Y : ℝ) ≤ r := by rfl

@[simp, grind =]
theorem mem_listRecBallReal {n q ℓ : ℕ} {x : Fin n → Fin q}
    {Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}} {r : ℝ} :
    x ∈ listRecBallReal Y r ↔ (listRecDist x Y : ℝ) ≤ r := by simp [listRecBallReal_def]

/-- Real-radius list-recovery sphere
$S_{\mathrm{LR}}(Y, r) = \{x \in [q]^n : d_{\mathrm{LR}}(x, Y) = r\}$. -/
noncomputable def listRecSphereReal {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (r : ℝ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x ↦ (listRecDist x Y : ℝ) = r

/-- Definitional expansion of `listRecSphereReal`. -/
theorem listRecSphereReal_def {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (r : ℝ) :
    listRecSphereReal Y r = Finset.univ.filter fun x ↦ (listRecDist x Y : ℝ) = r := by rfl

@[simp, grind =]
theorem mem_listRecSphereReal {n q ℓ : ℕ} {x : Fin n → Fin q}
    {Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}} {r : ℝ} :
    x ∈ listRecSphereReal Y r ↔ (listRecDist x Y : ℝ) = r := by simp [listRecSphereReal_def]

/-- Monotonicity of `listRecBallReal` in the real radius `r`. -/
theorem listRecBallReal_mono {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    listRecBallReal Y r₁ ⊆ listRecBallReal Y r₂ := fun _ hx ↦
  mem_listRecBallReal.mpr ((mem_listRecBallReal.mp hx).trans hr)

/-- A closed real-radius list-recovery ball of negative radius is empty. -/
theorem listRecBallReal_eq_empty_of_neg {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) {r : ℝ} (hr : r < 0) :
    listRecBallReal Y r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
  linarith [mem_listRecBallReal.mp hx, Nat.cast_nonneg (α := ℝ) (listRecDist x Y)]

/-- For `0 ≤ r`, `listRecBallReal Y r` coincides with `listRecBall Y ⌊r⌋₊`. -/
theorem listRecBallReal_eq_listRecBall_natFloor {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) {r : ℝ} (hr : 0 ≤ r) :
    listRecBallReal Y r = listRecBall Y ⌊r⌋₊ := by
  ext x; rw [mem_listRecBallReal, mem_listRecBall, Nat.le_floor_iff hr]

@[simp]
theorem listRecBallReal_natCast {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) (m : ℕ) :
    listRecBallReal Y (m : ℝ) = listRecBall Y m := by
  rw [listRecBallReal_eq_listRecBall_natFloor Y (Nat.cast_nonneg m), Nat.floor_natCast]

/-- When `(n : ℝ) ≤ r`, `listRecBallReal Y r` covers `Finset.univ`. -/
theorem listRecBallReal_eq_univ_of_le {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) {r : ℝ} (hr : (n : ℝ) ≤ r) :
    listRecBallReal Y r = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro x; rw [mem_listRecBallReal]
  exact (Nat.cast_le.mpr (listRecDist_le x Y)).trans hr

/-- Combinatorial list-recovery closed-ball volume
$V_{q, \ell}(n, m) = \sum_{i = 0}^m \binom{n}{i}(q - \ell)^i \ell^{n - i}$. -/
def listRecBallVolume (n q ℓ m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), n.choose i * (q - ℓ) ^ i * ℓ ^ (n - i)

/-- Definitional expansion of `listRecBallVolume`. -/
theorem listRecBallVolume_def (n q ℓ m : ℕ) :
    listRecBallVolume n q ℓ m =
      ∑ i ∈ Finset.range (m + 1), n.choose i * (q - ℓ) ^ i * ℓ ^ (n - i) := by rfl

private noncomputable def finsetPermOfCardEq {q : ℕ} (S T : Finset (Fin q))
    (hcard : S.card = T.card) : Equiv.Perm (Fin q) := by
  have h1 : Fintype.card {a : Fin q // a ∈ S} = Fintype.card {a : Fin q // a ∈ T} := by
    simpa [Fintype.card_coe] using hcard
  have h2 : Fintype.card {a : Fin q // a ∉ S} = Fintype.card {a : Fin q // a ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  exact (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2)).trans
      (Equiv.sumCompl (· ∈ T)))

private lemma finsetPermOfCardEq_mem_iff {q : ℕ} (S T : Finset (Fin q))
    (hcard : S.card = T.card) (a : Fin q) :
    finsetPermOfCardEq S T hcard a ∈ T ↔ a ∈ S := by
  have h1 : Fintype.card {x : Fin q // x ∈ S} = Fintype.card {x : Fin q // x ∈ T} := by
    simpa [Fintype.card_coe] using hcard
  have h2 : Fintype.card {x : Fin q // x ∉ S} = Fintype.card {x : Fin q // x ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  unfold finsetPermOfCardEq
  by_cases ha : a ∈ S
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact iff_of_true ((Fintype.equivOfCardEq h1 ⟨a, ha⟩).2) ha
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg ha, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact iff_of_false ((Fintype.equivOfCardEq h2 ⟨a, ha⟩).2) ha

/-- Re-centering a list-recovery tuple `Y` to `stdListRecTuple` via coordinatewise alphabet
permutations turns `listRecDist x Y` into `listRecWt ℓ`. -/
theorem exists_coordPerm_listRecWt {n q ℓ : ℕ} (hℓ : ℓ ≤ q)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) :
    ∃ π : Fin n → Equiv.Perm (Fin q),
      ∀ x : Fin n → Fin q, listRecWt ℓ (fun i ↦ π i (x i)) = listRecDist x Y := by
  let Ystd := stdListRecTuple n q ℓ hℓ
  refine ⟨fun j ↦ finsetPermOfCardEq (Y j).1 (Ystd j).1 ((Y j).2.trans (Ystd j).2.symm), fun x ↦ ?_⟩
  rw [listRecWt_eq_listRecDist_std hℓ, listRecDist_def, listRecDist_def]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (finsetPermOfCardEq_mem_iff (Y j).1 (Ystd j).1 _ (x j))

/-- **Center-independent exact volume of list-recovery balls**: for `ℓ ≤ q` and `m ≤ n`, every
closed list-recovery ball `listRecBall Y m` has exact cardinality `listRecBallVolume n q ℓ m`. -/
theorem card_listRecBall {n q ℓ m : ℕ} (hℓ : ℓ ≤ q) (hm : m ≤ n)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) :
    (listRecBall Y m).card = listRecBallVolume n q ℓ m := by
  obtain ⟨π, hdist⟩ := exists_coordPerm_listRecWt hℓ Y
  let σ : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight π
  have hmap : (listRecBall Y m).map σ.toEmbedding =
      (Finset.range (m + 1)).biUnion (fun i ↦ constListRecSlice n q ℓ i) := by
    ext z
    simp only [Finset.mem_map, mem_listRecBall, Equiv.coe_toEmbedding, Finset.mem_biUnion,
      Finset.mem_range, mem_constListRecSlice]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨listRecWt ℓ (σ x), ?_, rfl⟩
      have := hdist x; change listRecWt ℓ (σ x) = _ at this; omega
    · rintro ⟨i, hi, hzi⟩
      refine ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩
      have hx := hdist (σ.symm z)
      change listRecWt ℓ (σ (σ.symm z)) = _ at hx
      rw [σ.apply_symm_apply] at hx; omega
  have hdisj : ((Finset.range (m + 1) : Set ℕ)).PairwiseDisjoint
      (fun i ↦ constListRecSlice n q ℓ i) := fun i _ j _ hne ↦
    Finset.disjoint_left.mpr fun _ hzi hzj ↦
      hne ((mem_constListRecSlice.mp hzi).symm.trans (mem_constListRecSlice.mp hzj))
  rw [← Finset.card_map σ.toEmbedding, hmap, Finset.card_biUnion hdisj, listRecBallVolume_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact card_constListRecSlice hℓ (by omega)

/-- For `ℓ ≤ q`, `0 ≤ r`, and `⌊r⌋₊ ≤ n`, `listRecBallReal Y r` has exact cardinality
`listRecBallVolume n q ℓ ⌊r⌋₊`. -/
theorem card_listRecBallReal_of_nonneg {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) {r : ℝ}
    (hℓ : ℓ ≤ q) (hr : 0 ≤ r) (hrm : ⌊r⌋₊ ≤ n) :
    (listRecBallReal Y r).card = listRecBallVolume n q ℓ ⌊r⌋₊ := by
  rw [listRecBallReal_eq_listRecBall_natFloor Y hr, card_listRecBall hℓ hrm Y]

/-- At input list size `ℓ = 1` (`1 ≤ q`, `m ≤ n`), `listRecBallVolume n q 1 m` coincides with
`hammingBallVolume q n m`. -/
theorem listRecBallVolume_one_eq_hammingBallVolume {n q m : ℕ} (hq : 1 ≤ q) (hm : m ≤ n) :
    listRecBallVolume n q 1 m = hammingBallVolume q n m := by
  let qVec : Fin n → Fin q := fun _ ↦ ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
  have hball : listRecBall (stdListRecTuple n q 1 hq) m = hammingBall qVec m := by
    ext x
    rw [mem_listRecBall, mem_hammingBall, ← listRecWt_eq_listRecDist_std hq x,
      listRecWt_one_eq_hammingWtDistinguished hq x,
      hammingWtDistinguished_eq_hammingDist hq x, hammingDist_comm]
  have hc := congrArg Finset.card hball
  rwa [card_listRecBall hq hm, card_hammingBall, Fintype.card_fin, Fintype.card_fin] at hc

/-- A code `C ⊆ Fin n → Fin q` is `(p, ℓ, L)_q`-list-recoverable if every list-recovery ball of
radius `n * p` contains strictly fewer than `L` codewords of `C`. -/
def IsListRecoverable {n q : ℕ} (p : ℝ) (ℓ L : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}, (C ∩ listRecBallReal Y (n * p)).card < L

/-- Definitional expansion of `IsListRecoverable`. -/
theorem isListRecoverable_def {n q : ℕ} (p : ℝ) (ℓ L : ℕ) (C : Finset (Fin n → Fin q)) :
    IsListRecoverable p ℓ L C =
      (∀ Y : Fin n → {S : Finset (Fin q) // S.card = ℓ},
        (C ∩ listRecBallReal Y (n * p)).card < L) := by rfl

@[simp, grind =]
theorem isListRecoverable_iff {n q : ℕ} {p : ℝ} {ℓ L : ℕ} {C : Finset (Fin n → Fin q)} :
    IsListRecoverable p ℓ L C ↔
      ∀ Y : Fin n → {S : Finset (Fin q) // S.card = ℓ},
        (C ∩ listRecBallReal Y (n * p)).card < L := by rfl

/-- Antitonicity of `IsListRecoverable` in the relative error radius `p`. -/
theorem IsListRecoverable.anti {n q : ℕ} {p₁ p₂ : ℝ} {ℓ L : ℕ} {C : Finset (Fin n → Fin q)}
    (h : IsListRecoverable p₂ ℓ L C) (hp : p₁ ≤ p₂) : IsListRecoverable p₁ ℓ L C := fun Y ↦
  (Finset.card_le_card (Finset.inter_subset_inter_left
    (listRecBallReal_mono Y (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))))).trans_lt (h Y)

/-- Monotonicity of `IsListRecoverable` in the output list-size bound `L`. -/
theorem IsListRecoverable.mono {n q : ℕ} {p : ℝ} {ℓ L₁ L₂ : ℕ} {C : Finset (Fin n → Fin q)}
    (h : IsListRecoverable p ℓ L₁ C) (hL : L₁ ≤ L₂) : IsListRecoverable p ℓ L₂ C := fun Y ↦
  (h Y).trans_le hL

/-- Any subcode of a `(p, ℓ, L)_q`-list-recoverable code is `(p, ℓ, L)_q`-list-recoverable. -/
theorem IsListRecoverable.subset {n q : ℕ} {p : ℝ} {ℓ L : ℕ} {C₁ C₂ : Finset (Fin n → Fin q)}
    (h : IsListRecoverable p ℓ L C₂) (hsub : C₁ ⊆ C₂) : IsListRecoverable p ℓ L C₁ := fun Y ↦
  (Finset.card_le_card (Finset.inter_subset_inter_right hsub)).trans_lt (h Y)

/-- Any code with strictly fewer than `L` codewords is `(p, ℓ, L)_q`-list-recoverable. -/
theorem isListRecoverable_of_card_lt {n q : ℕ} {p : ℝ} {ℓ L : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : C.card < L) : IsListRecoverable p ℓ L C := fun _ ↦
  (Finset.card_le_card Finset.inter_subset_left).trans_lt hC

/-- When `1 ≤ p`, `ℓ ≤ q`, and `C` is `(p, ℓ, L)_q`-list-recoverable, `C.card < L`. -/
theorem IsListRecoverable.card_lt_of_one_le {n q ℓ L : ℕ} {p : ℝ} {C : Finset (Fin n → Fin q)}
    (hℓ : ℓ ≤ q) (hp : 1 ≤ p) (hrec : IsListRecoverable p ℓ L C) : C.card < L := by
  let Y₀ := stdListRecTuple n q ℓ hℓ
  have hle : (n : ℝ) ≤ n * p := le_mul_of_one_le_right (Nat.cast_nonneg n) hp
  have huniv := listRecBallReal_eq_univ_of_le Y₀ hle
  have hY := hrec Y₀
  rwa [huniv, Finset.inter_univ] at hY

/-- When `0 ≤ p`, `L ≤ ℓ`, and `ℓ ≤ q`, any `(p, ℓ, L)_q`-list-recoverable code has `C.card < L`. -/
theorem IsListRecoverable.card_lt_of_le_ell {n q ℓ L : ℕ} {p : ℝ} {C : Finset (Fin n → Fin q)}
    (hp : 0 ≤ p) (hLℓ : L ≤ ℓ) (hℓq : ℓ ≤ q) (hrec : IsListRecoverable p ℓ L C) : C.card < L := by
  by_contra! hge
  obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq hge
  have hcoord (i : Fin n) : ∃ T : Finset (Fin q), S.image (fun x ↦ x i) ⊆ T ∧ T.card = ℓ := by
    have himg : (S.image fun x ↦ x i).card ≤ ℓ :=
      Finset.card_image_le.trans (hScard.trans_le hLℓ)
    exact Finset.exists_superset_card_eq himg (by simpa using hℓq)
  choose T hT_sub hT_card using hcoord
  let Y : Fin n → {U : Finset (Fin q) // U.card = ℓ} := fun i ↦ ⟨T i, hT_card i⟩
  have hsub : S ⊆ C ∩ listRecBallReal Y (n * p) := fun x hx ↦ by
    refine Finset.mem_inter.mpr ⟨hSC hx, mem_listRecBallReal.mpr ?_⟩
    have hd0 : listRecDist x Y = 0 := by
      rw [listRecDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact not_not.mpr (hT_sub i (Finset.mem_image_of_mem _ hx))
    rw [hd0, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg n) hp
  exact (hScard ▸ Finset.card_le_card hsub).not_gt (hrec Y)

/-- `(p, ℓ, L)_q`-list-recoverability is invariant under coordinatewise alphabet permutations. -/
theorem IsListRecoverable.image_coordPerm {n q ℓ L : ℕ} {p : ℝ} {C : Finset (Fin n → Fin q)}
    (hC : IsListRecoverable p ℓ L C) (π : Fin n → Equiv.Perm (Fin q)) :
    IsListRecoverable p ℓ L (C.image fun x i ↦ π i (x i)) := by
  let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight π
  have he_coe : (fun x i ↦ π i (x i)) = e := rfl
  rw [he_coe]
  intro Y
  let Y' : Fin n → {S : Finset (Fin q) // S.card = ℓ} := fun i ↦
    ⟨(Y i).1.map (π i).symm.toEmbedding, by rw [Finset.card_map, (Y i).2]⟩
  have himg : (C.image e) ∩ listRecBallReal Y (n * p) =
      (C ∩ listRecBallReal Y' (n * p)).image e := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, mem_listRecBallReal]
    have hd (x : Fin n → Fin q) : listRecDist (e x) Y = listRecDist x Y' := by
      rw [listRecDist_def, listRecDist_def]; congr 1; ext i
      simp [e, Y']
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hdist⟩
      exact ⟨x, ⟨hx, (hd x) ▸ hdist⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hdist⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hd x).symm ▸ hdist⟩
  rw [himg, Finset.card_image_of_injective _ e.injective]
  exact hC Y'

/-- Canonical equivalence between `Fin q` and size-`1` subsets `{S : Finset (Fin q) // S.card = 1}`.
-/
noncomputable def finEquivCardOneFinset (q : ℕ) :
    Fin q ≃ {S : Finset (Fin q) // S.card = 1} where
  toFun a := ⟨{a}, Finset.card_singleton a⟩
  invFun S := (Finset.card_eq_one.mp S.2).choose
  left_inv a := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton a)).choose_spec.symm
  right_inv S := Subtype.ext (Finset.card_eq_one.mp S.2).choose_spec.symm

@[simp]
theorem coe_finEquivCardOneFinset_apply {q : ℕ} (a : Fin q) :
    (finEquivCardOneFinset q a).1 = {a} := by rfl

private lemma listRecBallReal_comp_finEquivCardOneFinset {n q : ℕ} (y : Fin n → Fin q) (r : ℝ) :
    listRecBallReal (fun i ↦ finEquivCardOneFinset q (y i)) r = hammingBallReal y r := by
  ext x; rw [mem_listRecBallReal, mem_hammingBallReal]
  have hd : listRecDist x (fun i ↦ finEquivCardOneFinset q (y i)) = hammingDist x y := by
    rw [listRecDist_def, hammingDist]; congr 1; ext i; simp
  rw [hd]

/-- `(p, 1, L)_q`-list-recoverability is equivalent to `(p, L)_q`-list-decodability. -/
theorem isListRecoverable_one_iff_isListDecodable {n q : ℕ} {p : ℝ} {L : ℕ}
    {C : Finset (Fin n → Fin q)} :
    IsListRecoverable p 1 L C ↔ IsListDecodable p L C := by
  rw [isListRecoverable_iff, isListDecodable_iff]
  let e : (Fin n → Fin q) ≃ (Fin n → {S : Finset (Fin q) // S.card = 1}) :=
    Equiv.piCongrRight fun _ ↦ finEquivCardOneFinset q
  rw [← e.forall_congr_right]; refine forall_congr' fun y ↦ ?_
  change (C ∩ listRecBallReal (fun i ↦ finEquivCardOneFinset q (y i)) (n * p)).card < L ↔ _
  rw [listRecBallReal_comp_finEquivCardOneFinset]

/-- A code `C ⊆ Fin n → Fin q` is a `(q, k)`-*hash code* if every `k`-subset `S ⊆ C` has at least
one coordinate `j : Fin n` at which all `k` codewords in `S` take pairwise distinct symbols
(`(S.image (fun x ↦ x j)).card = k`). -/
def IsHashCode {n q : ℕ} (k : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ S ∈ C.powersetCard k, ∃ j : Fin n, (S.image fun x ↦ x j).card = k

/-- Definitional expansion of `IsHashCode`. -/
theorem isHashCode_def {n q : ℕ} (k : ℕ) (C : Finset (Fin n → Fin q)) :
    IsHashCode k C =
      (∀ S ∈ C.powersetCard k, ∃ j : Fin n, (S.image fun x ↦ x j).card = k) := by rfl

/-- **Zero-error list-recovery / $(q, \ell + 1)$-hashing equivalence**
(`list-dec-qary-and-list-rec.tex:220–223`): for `ℓ ≤ q`, `C` is `(0, ℓ, ℓ + 1)_q`-list-recoverable
if and only if `C` is a `(q, ℓ + 1)`-hash code. -/
theorem isListRecoverable_zero_succ_iff_isHashCode {n q ℓ : ℕ} (hℓ : ℓ ≤ q)
    {C : Finset (Fin n → Fin q)} :
    IsListRecoverable 0 ℓ (ℓ + 1) C ↔ IsHashCode (ℓ + 1) C := by
  rw [isListRecoverable_iff, isHashCode_def]
  simp only [mul_zero]
  constructor
  · intro h S hS
    rw [Finset.mem_powersetCard] at hS
    by_contra! hall
    have hcoord (j : Fin n) :
        ∃ T : Finset (Fin q), S.image (fun x ↦ x j) ⊆ T ∧ T.card = ℓ := by
      have hle : (S.image fun x ↦ x j).card ≤ ℓ := by
        have h1 : (S.image fun x ↦ x j).card ≤ ℓ + 1 := hS.2 ▸ Finset.card_image_le
        have hne := hall j
        omega
      obtain ⟨T, hsub, hTc⟩ := Finset.exists_superset_card_eq hle (by simpa using hℓ)
      exact ⟨T, hsub, hTc⟩
    choose T hT_sub hT_card using hcoord
    let Y : Fin n → {U : Finset (Fin q) // U.card = ℓ} := fun j ↦ ⟨T j, hT_card j⟩
    have hsub : S ⊆ C ∩ listRecBallReal Y 0 := fun x hx ↦ by
      refine Finset.mem_inter.mpr ⟨hS.1 hx, mem_listRecBallReal.mpr ?_⟩
      have hd0 : listRecDist x Y = 0 := by
        rw [listRecDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; exact not_not.mpr (hT_sub j (Finset.mem_image_of_mem _ hx))
      simp [hd0]
    exact (hS.2 ▸ Finset.card_le_card hsub).not_gt (h Y)
  · intro h Y
    by_contra! hge
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨j, hj⟩ := h S (Finset.mem_powersetCard.mpr ⟨hSsub.trans Finset.inter_subset_left,
      hScard⟩)
    have hsubY : S.image (fun x ↦ x j) ⊆ (Y j).1 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      have hxB := mem_listRecBallReal.mp (Finset.mem_of_mem_inter_right (hSsub hx))
      have hd0 : listRecDist x Y = 0 := by
        have : (listRecDist x Y : ℝ) ≤ 0 := hxB
        exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
      rw [listRecDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd0
      exact not_not.mp (hd0 (Finset.mem_univ j))
    have hle := (Finset.card_le_card hsubY).trans_eq (Y j).2
    omega

/-- **$q$-hashing specialization** (`list-dec-qary-and-list-rec.tex:186–198`): for `2 ≤ q`,
`(0, q - 1, q)_q`-list-recoverability is equivalent to `IsHashCode q C`. -/
theorem isListRecoverable_zero_pred_iff_isHashCode {n q : ℕ} (hq : 2 ≤ q)
    {C : Finset (Fin n → Fin q)} :
    IsListRecoverable 0 (q - 1) q C ↔ IsHashCode q C := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ q)] using
    isListRecoverable_zero_succ_iff_isHashCode (n := n) (q := q) (ℓ := q - 1) (by omega) (C := C)

end ListRecovery

/-! ### 3. Chebyshev Radii and Statement-Note Counterexamples -/

section ChebyshevRadii

/-- Chebyshev radius $\mathrm{rad}(S) = \min_{y \in [q]^n} \max_{x \in S} d_{\mathrm{H}}(x, y)$ of
a subset `S ⊆ Fin n → Fin q` (set to `0` when `q = 0`). -/
def subsetListDecRadius {n q : ℕ} (S : Finset (Fin n → Fin q)) : ℕ :=
  if hq : 0 < q then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ ⟨0, hq⟩⟩)
      fun y ↦ S.sup fun x ↦ hammingDist x y
  else 0

/-- Definitional expansion of `subsetListDecRadius`. -/
theorem subsetListDecRadius_def {n q : ℕ} (S : Finset (Fin n → Fin q)) :
    subsetListDecRadius S =
      if hq : 0 < q then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ ⟨0, hq⟩⟩)
          fun y ↦ S.sup fun x ↦ hammingDist x y
      else 0 := by rfl

/-- Chebyshev $L$-radius $\mathrm{rad}_L(\mathcal{C}) = \min_{S \in \binom{\mathcal{C}}{L}}
\mathrm{rad}(S)$ of a code `C` when `L ≤ C.card`, and `n + 1` otherwise. -/
def codeListDecRadius {n q : ℕ} (L : ℕ) (C : Finset (Fin n → Fin q)) : ℕ :=
  if hC : L ≤ C.card then
    (C.powersetCard L).inf'
      (Finset.card_pos.mp ((Nat.choose_pos hC).trans_eq (Finset.card_powersetCard L C).symm))
      subsetListDecRadius
  else n + 1

/-- Definitional expansion of `codeListDecRadius`. -/
theorem codeListDecRadius_def {n q : ℕ} (L : ℕ) (C : Finset (Fin n → Fin q)) :
    codeListDecRadius L C =
      if hC : L ≤ C.card then
        (C.powersetCard L).inf'
          (Finset.card_pos.mp ((Nat.choose_pos hC).trans_eq (Finset.card_powersetCard L C).symm))
          subsetListDecRadius
      else n + 1 := by rfl

/-- Exact Chebyshev radius characterization of list-decodability: for `1 ≤ q`, `1 ≤ L`,
`L ≤ C.card`, and `0 ≤ p ∨ 1 ≤ n`, `C` is `(p, L)_q`-list-decodable if and only if
`n * p < codeListDecRadius L C`. -/
theorem isListDecodable_iff_lt_codeListDecRadius {n q L : ℕ} {p : ℝ}
    {C : Finset (Fin n → Fin q)} (hq : 1 ≤ q) (hL : 1 ≤ L) (hLC : L ≤ C.card)
    (hp : 0 ≤ p ∨ 1 ≤ n) :
    IsListDecodable p L C ↔ (n : ℝ) * p < (codeListDecRadius L C : ℝ) := by
  have hnp_or_neg : 0 ≤ (n : ℝ) * p ∨ ((n : ℝ) * p < 0 ∧ 1 ≤ n) := by
    rcases hp with hp0 | hn1
    · exact Or.inl (mul_nonneg (Nat.cast_nonneg n) hp0)
    · rcases le_or_gt 0 p with hp0 | hpn
      · exact Or.inl (mul_nonneg (Nat.cast_nonneg n) hp0)
      · exact Or.inr ⟨mul_neg_of_pos_of_neg (by exact_mod_cast hn1) hpn, hn1⟩
  rcases hnp_or_neg with hr0 | ⟨hrneg, _⟩
  · have hq0 : 0 < q := by omega
    rw [codeListDecRadius_def]; simp only [hLC, ↓reduceDIte]
    rw [← Nat.floor_lt hr0, ← not_le, isListDecodable_iff]
    have hnot : (∀ y : Fin n → Fin q, (C ∩ hammingBallReal y (n * p)).card < L) ↔
        ¬ ∃ y : Fin n → Fin q, L ≤ (C ∩ hammingBallReal y (n * p)).card := by push Not; rfl
    rw [hnot]; refine not_congr ?_; rw [Finset.inf'_le_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hy
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans Finset.inter_subset_left, hScard⟩, ?_⟩
      rw [subsetListDecRadius_def]; simp only [hq0, ↓reduceDIte]; rw [Finset.inf'_le_iff]
      refine ⟨y, Finset.mem_univ y, Finset.sup_le fun x hx ↦ ?_⟩
      exact (Nat.le_floor_iff hr0).mpr
        (mem_hammingBallReal.mp (Finset.mem_of_mem_inter_right (hSsub hx)))
    · rintro ⟨S, hS, hSrad⟩
      rw [Finset.mem_powersetCard] at hS
      rw [subsetListDecRadius_def] at hSrad; simp only [hq0, ↓reduceDIte] at hSrad
      rw [Finset.inf'_le_iff] at hSrad
      obtain ⟨y, -, hy⟩ := hSrad
      refine ⟨y, hS.2 ▸ Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr ⟨hS.1 hx,
        mem_hammingBallReal.mpr ((Nat.le_floor_iff hr0).mp
          ((Finset.le_sup (f := fun z ↦ hammingDist z y) hx).trans hy))⟩⟩
  · refine iff_of_true (fun y ↦ ?_) (hrneg.trans_le (Nat.cast_nonneg _))
    rw [hammingBallReal_eq_empty_of_neg y hrneg, Finset.inter_empty, Finset.card_empty]; omega

/-- List-recovery `ℓ`-radius $\mathrm{rad}_\ell(S) = \min_{Y \in \binom{[q]}{\ell}^n}
\max_{x \in S} d_{\mathrm{LR}}(x, Y)$ of `S ⊆ Fin n → Fin q` (set to `0` when `q < ℓ`). -/
def subsetListRecRadius {n q : ℕ} (ℓ : ℕ) (S : Finset (Fin n → Fin q)) : ℕ :=
  if hℓ : ℓ ≤ q then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨stdListRecTuple n q ℓ hℓ⟩)
      fun Y ↦ S.sup fun x ↦ listRecDist x Y
  else 0

/-- Definitional expansion of `subsetListRecRadius`. -/
theorem subsetListRecRadius_def {n q : ℕ} (ℓ : ℕ) (S : Finset (Fin n → Fin q)) :
    subsetListRecRadius ℓ S =
      if hℓ : ℓ ≤ q then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨stdListRecTuple n q ℓ hℓ⟩)
          fun Y ↦ S.sup fun x ↦ listRecDist x Y
      else 0 := by rfl

/-- At `ℓ = 1` (`1 ≤ q`), `subsetListRecRadius 1 S` coincides with `subsetListDecRadius S`. -/
@[simp]
theorem subsetListRecRadius_one_eq_subsetListDecRadius {n q : ℕ} (hq : 1 ≤ q)
    (S : Finset (Fin n → Fin q)) :
    subsetListRecRadius 1 S = subsetListDecRadius S := by
  have hq0 : 0 < q := by omega
  rw [subsetListRecRadius_def, subsetListDecRadius_def]
  simp only [hq, hq0, ↓reduceDIte]
  let e : (Fin n → Fin q) ≃ (Fin n → {T : Finset (Fin q) // T.card = 1}) :=
    Equiv.piCongrRight fun _ ↦ finEquivCardOneFinset q
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun y _ ↦ ?_
    refine (Finset.inf'_le _ (Finset.mem_univ (e y))).trans_eq ?_
    refine Finset.sup_congr rfl fun x _ ↦ ?_
    rw [listRecDist_def, hammingDist]; congr 1; ext i; simp [e]
  · refine Finset.le_inf' _ _ fun Y _ ↦ ?_
    refine (Finset.inf'_le _ (Finset.mem_univ (e.symm Y))).trans_eq ?_
    refine Finset.sup_congr rfl fun x _ ↦ ?_
    have hY : e (e.symm Y) = Y := e.apply_symm_apply Y
    rw [← hY, hammingDist, listRecDist_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_iff_not]
    have h1 : (e (e.symm Y) i).1 = {(e.symm Y) i} := coe_finEquivCardOneFinset_apply _
    rw [h1, Finset.mem_singleton, hY]

/-- Code `(ℓ, L)`-radius $\mathrm{rad}_{\ell, L}(\mathcal{C}) =
\min_{S \in \binom{\mathcal{C}}{L}} \mathrm{rad}_\ell(S)$ when `L ≤ C.card`, and `n + 1`
otherwise. -/
def codeListRecRadius {n q : ℕ} (ℓ L : ℕ) (C : Finset (Fin n → Fin q)) : ℕ :=
  if hC : L ≤ C.card then
    (C.powersetCard L).inf'
      (Finset.card_pos.mp ((Nat.choose_pos hC).trans_eq (Finset.card_powersetCard L C).symm))
      (subsetListRecRadius ℓ)
  else n + 1

/-- Definitional expansion of `codeListRecRadius`. -/
theorem codeListRecRadius_def {n q : ℕ} (ℓ L : ℕ) (C : Finset (Fin n → Fin q)) :
    codeListRecRadius ℓ L C =
      if hC : L ≤ C.card then
        (C.powersetCard L).inf'
          (Finset.card_pos.mp ((Nat.choose_pos hC).trans_eq (Finset.card_powersetCard L C).symm))
          (subsetListRecRadius ℓ)
      else n + 1 := by rfl

/-- Exact Chebyshev `(ℓ, L)`-radius characterization of list-recoverability: for `ℓ ≤ q`,
`1 ≤ L`, `L ≤ C.card`, and `0 ≤ p ∨ 1 ≤ n`, `C` is `(p, ℓ, L)_q`-list-recoverable if and only if
`n * p < codeListRecRadius ℓ L C`. -/
theorem isListRecoverable_iff_lt_codeListRecRadius {n q ℓ L : ℕ} {p : ℝ}
    {C : Finset (Fin n → Fin q)} (hℓ : ℓ ≤ q) (hL : 1 ≤ L) (hLC : L ≤ C.card)
    (hp : 0 ≤ p ∨ 1 ≤ n) :
    IsListRecoverable p ℓ L C ↔ (n : ℝ) * p < (codeListRecRadius ℓ L C : ℝ) := by
  have hnp_or_neg : 0 ≤ (n : ℝ) * p ∨ ((n : ℝ) * p < 0 ∧ 1 ≤ n) := by
    rcases hp with hp0 | hn1
    · exact Or.inl (mul_nonneg (Nat.cast_nonneg n) hp0)
    · rcases le_or_gt 0 p with hp0 | hpn
      · exact Or.inl (mul_nonneg (Nat.cast_nonneg n) hp0)
      · exact Or.inr ⟨mul_neg_of_pos_of_neg (by exact_mod_cast hn1) hpn, hn1⟩
  rcases hnp_or_neg with hr0 | ⟨hrneg, _⟩
  · rw [codeListRecRadius_def]; simp only [hLC, ↓reduceDIte]
    rw [← Nat.floor_lt hr0, ← not_le, isListRecoverable_iff]
    have hnot : (∀ Y : Fin n → {S : Finset (Fin q) // S.card = ℓ},
        (C ∩ listRecBallReal Y (n * p)).card < L) ↔
          ¬ ∃ Y : Fin n → {S : Finset (Fin q) // S.card = ℓ},
            L ≤ (C ∩ listRecBallReal Y (n * p)).card := by push Not; rfl
    rw [hnot]; refine not_congr ?_; rw [Finset.inf'_le_iff]
    constructor
    · rintro ⟨Y, hY⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hY
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans Finset.inter_subset_left, hScard⟩, ?_⟩
      rw [subsetListRecRadius_def]; simp only [hℓ, ↓reduceDIte]; rw [Finset.inf'_le_iff]
      refine ⟨Y, Finset.mem_univ Y, Finset.sup_le fun x hx ↦ ?_⟩
      exact (Nat.le_floor_iff hr0).mpr
        (mem_listRecBallReal.mp (Finset.mem_of_mem_inter_right (hSsub hx)))
    · rintro ⟨S, hS, hSrad⟩
      rw [Finset.mem_powersetCard] at hS
      rw [subsetListRecRadius_def] at hSrad; simp only [hℓ, ↓reduceDIte] at hSrad
      rw [Finset.inf'_le_iff] at hSrad
      obtain ⟨Y, -, hY⟩ := hSrad
      refine ⟨Y, hS.2 ▸ Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr ⟨hS.1 hx,
        mem_listRecBallReal.mpr ((Nat.le_floor_iff hr0).mp
          ((Finset.le_sup (f := fun z ↦ listRecDist z Y) hx).trans hY))⟩⟩
  · refine iff_of_true (fun Y ↦ ?_) (hrneg.trans_le (Nat.cast_nonneg _))
    rw [listRecBallReal_eq_empty_of_neg Y hrneg, Finset.inter_empty, Finset.card_empty]; omega

/-- **Counterexample to the literal `max` formula in `\label{eqn:def-rad-code}`**: for `q = 2`,
`L = 2`, `n = 3`, and `p = 1 / 3`, the three-codeword binary code `{(0,0,0), (0,0,1), (1,1,1)}`
satisfies `n * p < max_{S ∈ C.powersetCard 2} subsetListDecRadius S` yet is not
`(1 / 3, 2)_2`-list-decodable. -/
theorem codeListDecRadiusMax_counterexample :
    ∃ C : Finset (Fin 3 → Fin 2), 2 ≤ C.card ∧
      ((3 : ℝ) * (1 / 3 : ℝ) < (((C.powersetCard 2).sup subsetListDecRadius : ℕ) : ℝ)) ∧
      ¬ IsListDecodable (1 / 3 : ℝ) 2 C := by
  let c₀ : Fin 3 → Fin 2 := ![0, 0, 0]
  let c₁ : Fin 3 → Fin 2 := ![0, 0, 1]
  let c₂ : Fin 3 → Fin 2 := ![1, 1, 1]
  let C : Finset (Fin 3 → Fin 2) := {c₀, c₁, c₂}
  refine ⟨C, by decide, ?_, ?_⟩
  · have hmem : ({c₀, c₂} : Finset (Fin 3 → Fin 2)) ∈ C.powersetCard 2 := by decide
    have hrad : 2 ≤ subsetListDecRadius ({c₀, c₂} : Finset (Fin 3 → Fin 2)) := by decide
    have hsup : 2 ≤ (C.powersetCard 2).sup subsetListDecRadius :=
      hrad.trans (Finset.le_sup (f := subsetListDecRadius) hmem)
    have hsup' : (2 : ℝ) ≤ (((C.powersetCard 2).sup subsetListDecRadius : ℕ) : ℝ) := by
      exact_mod_cast hsup
    linarith
  · rw [isListDecodable_iff]; push Not
    refine ⟨c₀, ?_⟩
    have hsub : ({c₀, c₁} : Finset (Fin 3 → Fin 2)) ⊆ C ∩ hammingBallReal c₀ (3 * (1 / 3 : ℝ)) := by
      intro x hx
      rw [Finset.mem_inter, mem_hammingBallReal]
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · refine ⟨by decide, ?_⟩
        have hd : hammingDist c₀ c₀ = 0 := hammingDist_self c₀
        rw [hd]; norm_num
      · obtain rfl := Finset.mem_singleton.mp hx1
        refine ⟨by decide, ?_⟩
        have hd : hammingDist c₁ c₀ = 1 := by decide
        rw [hd]; norm_num
    have hcard : ({c₀, c₁} : Finset (Fin 3 → Fin 2)).card = 2 := by decide
    exact hcard.symm.trans_le (Finset.card_le_card hsub)

/-- **Counterexample to the literal `max` formula in `\label{def:list-rec-rad}`**: for `q = 2`,
`ℓ = 1`, `L = 2`, `n = 3`, and `p = 1 / 3`, the same binary code satisfies
`n * p < max_{S ∈ C.powersetCard 2} subsetListRecRadius 1 S` yet is not
`(1 / 3, 1, 2)_2`-list-recoverable. -/
theorem codeListRecRadiusMax_counterexample :
    ∃ C : Finset (Fin 3 → Fin 2), 2 ≤ C.card ∧
      ((3 : ℝ) * (1 / 3 : ℝ) < (((C.powersetCard 2).sup (subsetListRecRadius 1) : ℕ) : ℝ)) ∧
      ¬ IsListRecoverable (1 / 3 : ℝ) 1 2 C := by
  obtain ⟨C, hcard, hmax, hndec⟩ := codeListDecRadiusMax_counterexample
  refine ⟨C, hcard, ?_, ?_⟩
  · have hsup : (C.powersetCard 2).sup (subsetListRecRadius 1) =
        (C.powersetCard 2).sup subsetListDecRadius :=
      Finset.sup_congr rfl fun S _ ↦ subsetListRecRadius_one_eq_subsetListDecRadius (by omega) S
    rw [hsup]; exact hmax
  · rwa [isListRecoverable_one_iff_isListDecodable]

end ChebyshevRadii

end Papers.arxiv_2210_07754
