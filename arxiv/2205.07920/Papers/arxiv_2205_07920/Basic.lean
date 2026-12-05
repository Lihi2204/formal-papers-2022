module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Nunes, Mike Heddes, Tony Givargis,
   Alexandru Nicolau, "An Extension to Basis-Hypervectors for Learning from Circular Data in
   Hyperdimensional Computing", arXiv:2205.07920 (v1), https://arxiv.org/abs/2205.07920.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming

/-!
# Foundations of Hyperdimensional Computing and Basis-Hypervector Encodings

This module formalizes the foundational definitions and algebraic properties of Hyperdimensional
Computing (HDC) presented in Sections 2–4.1 of Nunes, Heddes, Givargis, and Nicolau
(`arXiv:2205.07920v1`).

## Main declarations

* `Papers.arxiv_2205_07920.Hypervector`: binary hypervector space `{0, 1}^d` represented on
  `Fin d → Bool`.
* `Papers.arxiv_2205_07920.normalizedHammingDist`,
  `Papers.arxiv_2205_07920.hypervectorSimilarity`: normalized Hamming distance `δ(A, B) ∈ [0, 1]`
  and similarity `1 - δ(A, B)`.
* `Papers.arxiv_2205_07920.bind`: elementwise XOR binding `A ⊗ B` with commutativity,
  associativity, self-inverse `A ⊗ (A ⊗ B) = B`, and Hamming isometry.
* `Papers.arxiv_2205_07920.bundle`: elementwise majority bundling with odd-arity XOR
  distributivity (`bind_bundle_of_odd`) and prototype minimum-average-distance optimality
  (`avg_normalizedHammingDist_bundle_le`).
* `Papers.arxiv_2205_07920.cyclicShift`: cyclic coordinate shift permutation `Π^k` with group law
  and Hamming isometry.
* `Papers.arxiv_2205_07920.classPrototypes`, `Papers.arxiv_2205_07920.classify`,
  `Papers.arxiv_2205_07920.regressionMemory`, `Papers.arxiv_2205_07920.regress`: standard HDC
  classification and regression training/inference rules.
* `Papers.arxiv_2205_07920.levelGridPoint`, `Papers.arxiv_2205_07920.quantizeIndex`:
  uniform real-interval quantization grid and nearest-grid-point quantization error bound.
* `Papers.arxiv_2205_07920.shannonInfoContent`: Shannon information content
  `ℐ(ε) = log₂(1 / P(ε))` and comparison between orthogonal and quasi-orthogonal sets.

## Source correspondence

*  (`content/HDC.tex`): `Hypervector`, `normalizedHammingDist`,
  `hypervectorSimilarity`.
*  (`content/HDC.tex`): `bind`, `bind_self_inverse`, `bundle`,
  `bind_bundle_of_odd`, `cyclicShift`.
*  (`content/HDC.tex`): `classPrototypes`,
  `avg_normalizedHammingDist_bundle_le`, `classifyHypervector`, `classify`.
*  (`content/HDC.tex`): `regressionMemory`, `regressLevelIndex`,
  `regress`, `regress_single_sample`.
* ,  (`content/basisHVs.tex`): `encodeSequence`,
  `levelGridPoint`, `quantizeIndex`, `abs_sub_levelGridPoint_quantizeIndex_le`.
*  (`content/levelHVs.tex`): `shannonInfoContent`,
  `shannonInfoContent_orthogonal_lt_quasiOrthogonal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07920

open Finset

/-! ### 1. Hyperspace, normalized Hamming distance, and similarity -/

/-- The `d`-dimensional binary hyperspace `ℋ = {0, 1}^d`. -/
abbrev Hypervector (d : ℕ) : Type := Fin d → Bool

/-- Normalized Hamming distance `δ(A, B) = (1 / d) ∑_{∂=1}^d 𝟙(A^∂ ≠ B^∂)` between two
`d`-dimensional binary hypervectors. For `d = 0`, totalized division yields `0`. -/
noncomputable def normalizedHammingDist {d : ℕ} (x y : Hypervector d) : ℝ :=
  (hammingDist x y : ℝ) / (d : ℝ)

/-- Definitional expansion of `normalizedHammingDist`. -/
theorem normalizedHammingDist_def {d : ℕ} (x y : Hypervector d) :
    normalizedHammingDist x y = (hammingDist x y : ℝ) / (d : ℝ) := rfl

/-- Hypervector similarity `1 - δ(A, B)`. -/
noncomputable def hypervectorSimilarity {d : ℕ} (x y : Hypervector d) : ℝ :=
  1 - normalizedHammingDist x y

/-- Definitional expansion of `hypervectorSimilarity`. -/
theorem hypervectorSimilarity_def {d : ℕ} (x y : Hypervector d) :
    hypervectorSimilarity x y = 1 - normalizedHammingDist x y := rfl

/-- Normalized Hamming distance from a hypervector to itself is `0`. -/
@[simp, grind =]
theorem normalizedHammingDist_self {d : ℕ} (x : Hypervector d) :
    normalizedHammingDist x x = 0 := by
  simp [normalizedHammingDist_def]

/-- Normalized Hamming distance is symmetric. -/
theorem normalizedHammingDist_comm {d : ℕ} (x y : Hypervector d) :
    normalizedHammingDist x y = normalizedHammingDist y x := by
  simp [normalizedHammingDist_def, hammingDist_comm]

/-- Normalized Hamming distance is nonnegative. -/
theorem normalizedHammingDist_nonneg {d : ℕ} (x y : Hypervector d) :
    0 ≤ normalizedHammingDist x y := by
  rw [normalizedHammingDist_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Normalized Hamming distance is at most `1`. -/
theorem normalizedHammingDist_le_one {d : ℕ} (x y : Hypervector d) :
    normalizedHammingDist x y ≤ 1 := by
  rw [normalizedHammingDist_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [div_le_one (by exact_mod_cast hd)]
    have hle : hammingDist x y ≤ d := by
      simpa using (hammingDist_le_card_fintype (x := x) (y := y))
    exact_mod_cast hle

/-- Normalized Hamming distance satisfies the triangle inequality. -/
theorem normalizedHammingDist_triangle {d : ℕ} (x y z : Hypervector d) :
    normalizedHammingDist x z ≤ normalizedHammingDist x y + normalizedHammingDist y z := by
  simp only [normalizedHammingDist_def, ← add_div]
  gcongr
  exact_mod_cast hammingDist_triangle x y z

/-- Self-similarity of a hypervector is `1`. -/
@[simp, grind =]
theorem hypervectorSimilarity_self {d : ℕ} (x : Hypervector d) :
    hypervectorSimilarity x x = 1 := by
  simp [hypervectorSimilarity_def]

/-- Hypervector similarity is symmetric. -/
theorem hypervectorSimilarity_comm {d : ℕ} (x y : Hypervector d) :
    hypervectorSimilarity x y = hypervectorSimilarity y x := by
  simp [hypervectorSimilarity_def, normalizedHammingDist_comm]

/-- Hypervector similarity is nonnegative. -/
theorem hypervectorSimilarity_nonneg {d : ℕ} (x y : Hypervector d) :
    0 ≤ hypervectorSimilarity x y := by
  rw [hypervectorSimilarity_def]
  linarith [normalizedHammingDist_le_one x y]

/-- Hypervector similarity is at most `1`. -/
theorem hypervectorSimilarity_le_one {d : ℕ} (x y : Hypervector d) :
    hypervectorSimilarity x y ≤ 1 := by
  rw [hypervectorSimilarity_def]
  linarith [normalizedHammingDist_nonneg x y]

/-- Similarity and normalized Hamming distance sum to `1`. -/
@[simp, grind =]
theorem hypervectorSimilarity_add_dist {d : ℕ} (x y : Hypervector d) :
    hypervectorSimilarity x y + normalizedHammingDist x y = 1 := by
  rw [hypervectorSimilarity_def]
  ring

/-! ### 2. Binding (elementwise XOR) -/

/-- Elementwise XOR binding `bind A B` (`A ⊗ B` in the paper) on `d`-dimensional binary
hypervectors. -/
def bind {d : ℕ} (x y : Hypervector d) : Hypervector d :=
  fun i ↦ Bool.xor (x i) (y i)

/-- Pointwise evaluation of `bind`. -/
@[simp, grind =]
theorem bind_apply {d : ℕ} (x y : Hypervector d) (i : Fin d) :
    bind x y i = Bool.xor (x i) (y i) := rfl

/-- Binding is commutative: `bind x y = bind y x`. -/
theorem bind_comm {d : ℕ} (x y : Hypervector d) :
    bind x y = bind y x := by
  ext i
  exact Bool.xor_comm (x i) (y i)

/-- Binding is associative: `bind (bind x y) z = bind x (bind y z)`. -/
theorem bind_assoc {d : ℕ} (x y z : Hypervector d) :
    bind (bind x y) z = bind x (bind y z) := by
  ext i
  exact Bool.xor_assoc (x i) (y i) (z i)

/-- Binding a hypervector with itself yields the all-`false` zero hypervector `⊥`. -/
@[simp, grind =]
theorem bind_self {d : ℕ} (x : Hypervector d) :
    bind x x = ⊥ := by
  ext i
  simp

/-- The all-`false` hypervector `⊥` is a right identity for binding. -/
@[simp, grind =]
theorem bind_bot_right {d : ℕ} (x : Hypervector d) :
    bind x ⊥ = x := by
  ext i
  simp

/-- The all-`false` hypervector `⊥` is a left identity for binding. -/
@[simp, grind =]
theorem bind_bot_left {d : ℕ} (x : Hypervector d) :
    bind ⊥ x = x := by
  ext i
  simp

/-- Binding is its own inverse: `bind x (bind x y) = y` (`A ⊗ (A ⊗ B) = B`). -/
@[simp, grind =]
theorem bind_self_inverse {d : ℕ} (x y : Hypervector d) :
    bind x (bind x y) = y := by
  rw [← bind_assoc, bind_self, bind_bot_left]

/-- Right-self-inverse identity: `bind (bind x y) y = x`. -/
@[simp, grind =]
theorem bind_right_self_inverse {d : ℕ} (x y : Hypervector d) :
    bind (bind x y) y = x := by
  rw [bind_assoc, bind_self, bind_bot_right]

/-- Hamming distance is invariant under binding with a common hypervector on the right. -/
@[simp, grind =]
theorem hammingDist_bind_right {d : ℕ} (x y z : Hypervector d) :
    hammingDist (bind x z) (bind y z) = hammingDist x y := by
  refine hammingDist_comp (fun i (b : Bool) ↦ Bool.xor b (z i)) fun i a b h ↦ ?_
  have h' := congrArg (fun c ↦ Bool.xor c (z i)) h
  simpa [Bool.xor_assoc] using h'

/-- Hamming distance is invariant under binding with a common hypervector on the left. -/
@[simp, grind =]
theorem hammingDist_bind_left {d : ℕ} (z x y : Hypervector d) :
    hammingDist (bind z x) (bind z y) = hammingDist x y := by
  rw [bind_comm z x, bind_comm z y, hammingDist_bind_right]

/-- Hamming distance between `x` and `y` equals the Hamming distance from `bind x y` to `⊥`. -/
theorem hammingDist_eq_hammingDist_bind_bot {d : ℕ} (x y : Hypervector d) :
    hammingDist x y = hammingDist (bind x y) ⊥ := by
  rw [← hammingDist_bind_right x y y, bind_self]

/-- Normalized Hamming distance is invariant under binding with a common hypervector. -/
@[simp, grind =]
theorem normalizedHammingDist_bind_right {d : ℕ} (x y z : Hypervector d) :
    normalizedHammingDist (bind x z) (bind y z) = normalizedHammingDist x y := by
  simp [normalizedHammingDist_def]

/-- Normalized Hamming distance between `x` and `y` equals `δ(bind x y, ⊥)`. -/
theorem normalizedHammingDist_eq_bind_bot {d : ℕ} (x y : Hypervector d) :
    normalizedHammingDist x y = normalizedHammingDist (bind x y) ⊥ := by
  simp [normalizedHammingDist_def, hammingDist_eq_hammingDist_bind_bot]

/-! ### 3. Bundling (elementwise majority) and prototype optimality -/

/-- Elementwise majority bundling `⨁_{j=1}^n v_j` of a finite family of `d`-dimensional
hypervectors, breaking ties in favor of `true` (`n ≤ 2 * #{j | v_j^∂ = true}`). -/
def bundle {d n : ℕ} (vs : Fin n → Hypervector d) : Hypervector d :=
  fun i ↦ decide (n ≤ 2 * (Finset.univ.filter fun j : Fin n ↦ vs j i = true).card)

/-- Pointwise evaluation of `bundle`. -/
@[simp, grind =]
theorem bundle_apply {d n : ℕ} (vs : Fin n → Hypervector d) (i : Fin d) :
    bundle vs i = decide (n ≤ 2 * (Finset.univ.filter fun j : Fin n ↦ vs j i = true).card) := rfl

/-- Bundling a nonempty constant family of hypervectors returns that hypervector. -/
theorem bundle_const {d n : ℕ} (hn : 1 ≤ n) (x : Hypervector d) :
    bundle (fun _ : Fin n ↦ x) = x := by
  ext i
  cases hxi : x i <;> simp [hxi] <;> omega

private lemma card_filter_xor_true {n : ℕ} (b : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n ↦ Bool.xor true (b j) = true).card =
      n - (Finset.univ.filter fun j : Fin n ↦ b j = true).card := by
  have hcompl : (Finset.univ.filter fun j : Fin n ↦ Bool.xor true (b j) = true) =
      (Finset.univ.filter fun j : Fin n ↦ b j = true)ᶜ := by
    ext j
    cases b j <;> simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

/-- For an odd number of operands, binding distributes over bundling:
`bind a (bundle vs) = bundle (fun j ↦ bind a (vs j))`. -/
theorem bind_bundle_of_odd {d n : ℕ} (hn : Odd n) (a : Hypervector d)
    (vs : Fin n → Hypervector d) :
    bind a (bundle vs) = bundle (fun j ↦ bind a (vs j)) := by
  ext i
  obtain ⟨k, hk⟩ := hn
  cases hai : a i
  · simp [hai]
  · rw [bind_apply, hai, Bool.true_xor, bundle_apply, bundle_apply]
    simp only [bind_apply, hai]
    rw [card_filter_xor_true]
    have hle : (Finset.univ.filter fun j : Fin n ↦ vs j i = true).card ≤ n := by
      simpa using (Finset.card_filter_le Finset.univ (fun j : Fin n ↦ vs j i = true))
    cases h1 : decide (n ≤ 2 * (Finset.univ.filter fun j : Fin n ↦ vs j i = true).card) <;>
      simp_all <;> omega

private lemma card_filter_ne_bool {n : ℕ} (b : Fin n → Bool) (y : Bool) :
    (Finset.univ.filter fun j : Fin n ↦ b j ≠ y).card =
      if y = true then n - (Finset.univ.filter fun j : Fin n ↦ b j = true).card
      else (Finset.univ.filter fun j : Fin n ↦ b j = true).card := by
  cases y
  · simp
  · have hcompl : (Finset.univ.filter fun j : Fin n ↦ b j ≠ true) =
        (Finset.univ.filter fun j : Fin n ↦ b j = true)ᶜ := by
      ext j
      cases b j <;> simp
    simp only [↓reduceIte, hcompl, Finset.card_compl, Fintype.card_fin]

private lemma card_filter_ne_majority_le {n : ℕ} (b : Fin n → Bool) (y : Bool) :
    (Finset.univ.filter fun j : Fin n ↦
        b j ≠ decide (n ≤ 2 * (Finset.univ.filter fun j : Fin n ↦ b j = true).card)).card ≤
      (Finset.univ.filter fun j : Fin n ↦ b j ≠ y).card := by
  set c := (Finset.univ.filter fun j : Fin n ↦ b j = true).card
  have hcle : c ≤ n := by
    simpa [c] using (Finset.card_filter_le Finset.univ (fun j : Fin n ↦ b j = true))
  by_cases hmaj : n ≤ 2 * c
  · rw [decide_eq_true hmaj, card_filter_ne_bool, card_filter_ne_bool]
    cases y
    · simp; omega
    · simp
  · rw [decide_eq_false hmaj, card_filter_ne_bool, card_filter_ne_bool]
    cases y
    · simp
    · simp; omega

private lemma sum_hammingDist_eq_sum_coord {d n : ℕ} (vs : Fin n → Hypervector d)
    (v : Hypervector d) :
    ∑ j : Fin n, hammingDist (vs j) v =
      ∑ i : Fin d, (Finset.univ.filter fun j : Fin n ↦ vs j i ≠ v i).card := by
  simp only [hammingDist, Finset.card_filter]
  rw [Finset.sum_comm]

/-- **Class-vector optimality**: the bundled prototype `bundle vs` minimizes the total Hamming
distance to `vs` among all hypervectors `v : Hypervector d`. -/
theorem sum_hammingDist_bundle_le {d n : ℕ} (vs : Fin n → Hypervector d) (v : Hypervector d) :
    ∑ j : Fin n, hammingDist (vs j) (bundle vs) ≤ ∑ j : Fin n, hammingDist (vs j) v := by
  rw [sum_hammingDist_eq_sum_coord, sum_hammingDist_eq_sum_coord]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact card_filter_ne_majority_le (fun j ↦ vs j i) (v i)

/-- **Class-vector minimum average distance**: the bundled prototype `bundle vs` achieves the
smallest average normalized Hamming distance to the samples `vs`. -/
theorem avg_normalizedHammingDist_bundle_le {d n : ℕ} (vs : Fin n → Hypervector d)
    (v : Hypervector d) :
    ((n : ℝ)⁻¹ * ∑ j : Fin n, normalizedHammingDist (vs j) (bundle vs)) ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, normalizedHammingDist (vs j) v := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  simp only [normalizedHammingDist_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg d))
  exact_mod_cast sum_hammingDist_bundle_le vs v

/-! ### 4. Cyclic shift permutation -/

/-- Modular coordinate shift `(i + k) mod d` on `Fin d` for `0 < d`. -/
def cyclicIndex {d : ℕ} (hd : 0 < d) (k : ℤ) (i : Fin d) : Fin d :=
  ⟨(i.val + Int.natMod k d) % d, Nat.mod_lt _ hd⟩

/-- Definitional expansion of `cyclicIndex`. -/
theorem cyclicIndex_def {d : ℕ} (hd : 0 < d) (k : ℤ) (i : Fin d) :
    cyclicIndex hd k i = ⟨(i.val + Int.natMod k d) % d, Nat.mod_lt _ hd⟩ := rfl

private lemma cyclicIndex_zero {d : ℕ} (hd : 0 < d) (i : Fin d) :
    cyclicIndex hd 0 i = i := by
  ext
  simp [cyclicIndex, Int.natMod, Nat.mod_eq_of_lt i.isLt]

private lemma cyclicIndex_add {d : ℕ} (hd : 0 < d) (k₁ k₂ : ℤ) (i : Fin d) :
    cyclicIndex hd k₁ (cyclicIndex hd k₂ i) = cyclicIndex hd (k₁ + k₂) i := by
  ext
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr hd
  have h1 : ((Int.natMod k₁ d : ℕ) : ℤ) = k₁ % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k₁ hd_pos.ne')
  have h2 : ((Int.natMod k₂ d : ℕ) : ℤ) = k₂ % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k₂ hd_pos.ne')
  have h12 : ((Int.natMod (k₁ + k₂) d : ℕ) : ℤ) = (k₁ + k₂) % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (k₁ + k₂) hd_pos.ne')
  zify
  simp only [cyclicIndex, Nat.mod_add_mod, Int.natCast_emod, Nat.cast_add, h1, h2, h12]
  have hsum : (i.val : ℤ) + k₂ % (d : ℤ) + k₁ % (d : ℤ) =
      (i.val : ℤ) + (k₁ % (d : ℤ) + k₂ % (d : ℤ)) := by ring
  rw [hsum, Int.add_emod (i.val : ℤ), ← Int.add_emod k₁ k₂ (d : ℤ), ← Int.add_emod,
    Int.add_emod_emod]

private lemma cyclicIndex_bijective {d : ℕ} (hd : 0 < d) (k : ℤ) :
    Function.Bijective (cyclicIndex hd k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨cyclicIndex hd (-k), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [cyclicIndex_add, neg_add_cancel, cyclicIndex_zero]
  · rw [cyclicIndex_add, add_neg_cancel, cyclicIndex_zero]

/-- Cyclic coordinate shift `Π^k(A)` of a `d`-dimensional hypervector by `k : ℤ` positions. -/
def cyclicShift {d : ℕ} (k : ℤ) (x : Hypervector d) : Hypervector d :=
  fun i ↦ if hd : 0 < d then x (cyclicIndex hd k i) else x i

/-- Definitional expansion of `cyclicShift`. -/
theorem cyclicShift_def {d : ℕ} (k : ℤ) (x : Hypervector d) :
    cyclicShift k x = fun i ↦ if hd : 0 < d then x (cyclicIndex hd k i) else x i := rfl

/-- Zero shift is the identity map. -/
@[simp, grind =]
theorem cyclicShift_zero {d : ℕ} (x : Hypervector d) :
    cyclicShift 0 x = x := by
  ext i
  by_cases hd : 0 < d
  · simp [cyclicShift, hd, cyclicIndex_zero]
  · simp [cyclicShift, hd]

/-- Composition of cyclic shifts adds the shift exponents: `Π^{k₁}(Π^{k₂}(x)) = Π^{k₁ + k₂}(x)`. -/
theorem cyclicShift_add {d : ℕ} (k₁ k₂ : ℤ) (x : Hypervector d) :
    cyclicShift k₁ (cyclicShift k₂ x) = cyclicShift (k₁ + k₂) x := by
  ext i
  by_cases hd : 0 < d
  · simp [cyclicShift, hd, cyclicIndex_add, add_comm]
  · simp [cyclicShift, hd]

/-- Inverting a cyclic shift via `Π^{-k}(Π^k(x)) = x`. -/
@[simp, grind =]
theorem cyclicShift_neg_cyclicShift {d : ℕ} (k : ℤ) (x : Hypervector d) :
    cyclicShift (-k) (cyclicShift k x) = x := by
  rw [cyclicShift_add, neg_add_cancel, cyclicShift_zero]

/-- Cyclic shift is a bijection on `Hypervector d`. -/
theorem cyclicShift_bijective {d : ℕ} (k : ℤ) :
    Function.Bijective (@cyclicShift d k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨cyclicShift (-k), fun x ↦ ?_, fun x ↦ ?_⟩
  · exact cyclicShift_neg_cyclicShift k x
  · rw [cyclicShift_add, add_neg_cancel, cyclicShift_zero]

/-- Cyclic shift preserves Hamming distance. -/
@[simp, grind =]
theorem hammingDist_cyclicShift {d : ℕ} (k : ℤ) (x y : Hypervector d) :
    hammingDist (cyclicShift k x) (cyclicShift k y) = hammingDist x y := by
  by_cases hd : 0 < d
  · have hiff : ∀ i : Fin d,
        (cyclicShift k x i ≠ cyclicShift k y i) ↔
          (x (cyclicIndex hd k i) ≠ y (cyclicIndex hd k i)) :=
      fun i ↦ by simp [cyclicShift, hd]
    simp only [hammingDist, hiff]
    refine Finset.card_bij (fun i _ ↦ cyclicIndex hd k i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ (cyclicIndex_bijective hd k).1 h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · obtain ⟨i, rfl⟩ := (cyclicIndex_bijective hd k).2 j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨i, hj, rfl⟩
  · have hd0 : d = 0 := by omega
    subst hd0
    rfl

/-- Cyclic shift preserves normalized Hamming distance. -/
@[simp, grind =]
theorem normalizedHammingDist_cyclicShift {d : ℕ} (k : ℤ) (x y : Hypervector d) :
    normalizedHammingDist (cyclicShift k x) (cyclicShift k y) = normalizedHammingDist x y := by
  simp [normalizedHammingDist_def]

/-- Cyclic shift commutes with binding: `Π^k(bind x y) = bind (Π^k(x)) (Π^k(y))`. -/
theorem cyclicShift_bind {d : ℕ} (k : ℤ) (x y : Hypervector d) :
    cyclicShift k (bind x y) = bind (cyclicShift k x) (cyclicShift k y) := by
  ext i
  by_cases hd : 0 < d <;> simp [cyclicShift, hd]

/-- Sequence encoding `ϕ(w) = ⨁_{i=1}^n Π^i(ϕ_R(α_i))` using basis hypervectors and cyclic
shifts. -/
def encodeSequence {α : Type*} {d n : ℕ} (φR : α → Hypervector d) (w : Fin n → α) :
    Hypervector d :=
  bundle (fun i : Fin n ↦ cyclicShift ((i.val + 1 : ℕ) : ℤ) (φR (w i)))

/-- Definitional expansion of `encodeSequence`. -/
theorem encodeSequence_def {α : Type*} {d n : ℕ} (φR : α → Hypervector d) (w : Fin n → α) :
    encodeSequence φR w =
      bundle (fun i : Fin n ↦ cyclicShift ((i.val + 1 : ℕ) : ℤ) (φR (w i))) := rfl

/-! ### 5. Classification and regression inference in HDC -/

/-- Class-vector `M_i = ⨁_{j : ℓ(x_j) = i} ϕ(x_j)` formed by bundling all encoded training
samples with label `i`. -/
noncomputable def classPrototype {α : Type*} {d N k : ℕ} (φ : α → Hypervector d)
    (samples : Fin N → α) (labels : Fin N → Fin k) (i : Fin k) : Hypervector d :=
  let idx := (Finset.univ.filter fun j : Fin N ↦ labels j = i).equivFin
  bundle (fun r : Fin (Finset.univ.filter fun j : Fin N ↦ labels j = i).card ↦
    φ (samples (idx.symm r).1))

/-- Full trained HDC classification model `ℳ = {M_1, …, M_k}`. -/
noncomputable def classPrototypes {α : Type*} {d N k : ℕ} (φ : α → Hypervector d)
    (samples : Fin N → α) (labels : Fin N → Fin k) : Fin k → Hypervector d :=
  fun i ↦ classPrototype φ samples labels i

/-- Pointwise evaluation of `classPrototypes`. -/
@[simp, grind =]
theorem classPrototypes_apply {α : Type*} {d N k : ℕ} (φ : α → Hypervector d)
    (samples : Fin N → α) (labels : Fin N → Fin k) (i : Fin k) :
    classPrototypes φ samples labels i = classPrototype φ samples labels i := rfl

/-- Nearest-prototype inference `ℓ*(x̂) = argmin_{i ∈ {1,…,k}} δ(ϕ(x̂), M_i)` for a nonempty
set of `k + 1` class-vectors. -/
noncomputable def classifyHypervector {d k : ℕ} (model : Fin (k + 1) → Hypervector d)
    (query : Hypervector d) : Fin (k + 1) :=
  (Finset.exists_min_image Finset.univ (fun i : Fin (k + 1) ↦ normalizedHammingDist query (model i))
    Finset.univ_nonempty).choose

/-- Predicted class prototype achieves minimal normalized Hamming distance to the query vector. -/
theorem classifyHypervector_spec {d k : ℕ} (model : Fin (k + 1) → Hypervector d)
    (query : Hypervector d) (i : Fin (k + 1)) :
    normalizedHammingDist query (model (classifyHypervector model query)) ≤
      normalizedHammingDist query (model i) :=
  (Finset.exists_min_image Finset.univ (fun j : Fin (k + 1) ↦ normalizedHammingDist query (model j))
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- End-to-end HDC classification prediction `ℓ*(x̂)`. -/
noncomputable def classify {α : Type*} {d N k : ℕ} (φ : α → Hypervector d)
    (samples : Fin N → α) (labels : Fin N → Fin (k + 1)) (xHat : α) : Fin (k + 1) :=
  classifyHypervector (classPrototypes φ samples labels) (φ xHat)

/-- Definitional expansion of `classify`. -/
theorem classify_def {α : Type*} {d N k : ℕ} (φ : α → Hypervector d)
    (samples : Fin N → α) (labels : Fin N → Fin (k + 1)) (xHat : α) :
    classify φ samples labels xHat =
      classifyHypervector (classPrototypes φ samples labels) (φ xHat) := rfl

/-- Trained HDC regression memory hypervector `ℳ = ⨁_i ϕ(x_i) ⊗ ϕ_ℓ(ℓ(x_i))`. -/
def regressionMemory {α β : Type*} {d N : ℕ} (φ : α → Hypervector d)
    (φL : β → Hypervector d) (samples : Fin N → α) (labels : Fin N → β) : Hypervector d :=
  bundle (fun i : Fin N ↦ bind (φ (samples i)) (φL (labels i)))

/-- Definitional expansion of `regressionMemory`. -/
theorem regressionMemory_def {α β : Type*} {d N : ℕ} (φ : α → Hypervector d)
    (φL : β → Hypervector d) (samples : Fin N → α) (labels : Fin N → β) :
    regressionMemory φ φL samples labels =
      bundle (fun i : Fin N ↦ bind (φ (samples i)) (φL (labels i))) := rfl

/-- Nearest level-hypervector index `l = argmin_{i ∈ {1,…,k}} δ(ℳ ⊗ ϕ(x̂), L_i)` in HDC
regression inference. -/
noncomputable def regressLevelIndex {d k : ℕ} (M : Hypervector d) (query : Hypervector d)
    (L : Fin (k + 1) → Hypervector d) : Fin (k + 1) :=
  (Finset.exists_min_image Finset.univ
    (fun i : Fin (k + 1) ↦ normalizedHammingDist (bind M query) (L i))
    Finset.univ_nonempty).choose

/-- Selected level hypervector minimizes normalized Hamming distance to `bind M query`. -/
theorem regressLevelIndex_spec {d k : ℕ} (M : Hypervector d) (query : Hypervector d)
    (L : Fin (k + 1) → Hypervector d) (i : Fin (k + 1)) :
    normalizedHammingDist (bind M query) (L (regressLevelIndex M query L)) ≤
      normalizedHammingDist (bind M query) (L i) :=
  (Finset.exists_min_image Finset.univ
    (fun j : Fin (k + 1) ↦ normalizedHammingDist (bind M query) (L j))
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- End-to-end HDC regression prediction `ℓ*(x̂) = ϕ_ℓ⁻¹(L_l)`. -/
noncomputable def regress {α : Type*} {d k : ℕ} (φ : α → Hypervector d)
    (L : Fin (k + 1) → Hypervector d) (decL : Hypervector d → ℝ)
    (M : Hypervector d) (xHat : α) : ℝ :=
  decL (L (regressLevelIndex M (φ xHat) L))

/-- Definitional expansion of `regress`. -/
theorem regress_def {α : Type*} {d k : ℕ} (φ : α → Hypervector d)
    (L : Fin (k + 1) → Hypervector d) (decL : Hypervector d → ℝ)
    (M : Hypervector d) (xHat : α) :
    regress φ L decL M xHat = decL (L (regressLevelIndex M (φ xHat) L)) := rfl

/-- Exact noiseless retrieval for a single-sample regression memory `ℳ = bind (ϕ(x₀)) (L_{i₀})` when
`d ≥ 1` and the codebook `L` has distinct hypervectors. -/
theorem regress_single_sample {α : Type*} {d k : ℕ} (hd : 0 < d) (φ : α → Hypervector d)
    (L : Fin (k + 1) → Hypervector d) (decL : Hypervector d → ℝ)
    (hL : Function.Injective L) (x₀ : α) (i₀ : Fin (k + 1)) :
    regress φ L decL (regressionMemory φ (fun i : Fin (k + 1) ↦ L i)
      (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ i₀)) x₀ = decL (L i₀) := by
  have hmem : regressionMemory φ (fun i : Fin (k + 1) ↦ L i)
      (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ i₀) = bind (φ x₀) (L i₀) :=
    bundle_const le_rfl (bind (φ x₀) (L i₀))
  have hle := regressLevelIndex_spec (bind (φ x₀) (L i₀)) (φ x₀) L i₀
  rw [bind_assoc, bind_comm (L i₀) (φ x₀), ← bind_assoc, bind_self, bind_bot_left,
    normalizedHammingDist_self] at hle
  have hzero :
      normalizedHammingDist (L i₀) (L (regressLevelIndex (bind (φ x₀) (L i₀)) (φ x₀) L)) = 0 :=
    le_antisymm hle (normalizedHammingDist_nonneg _ _)
  have hcard :
      hammingDist (L i₀) (L (regressLevelIndex (bind (φ x₀) (L i₀)) (φ x₀) L)) = 0 := by
    rw [normalizedHammingDist_def, div_eq_zero_iff] at hzero
    rcases hzero with hnum | hden
    · exact Nat.cast_eq_zero.mp hnum
    · exfalso
      have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      exact this hden
  have hidx : regressLevelIndex (bind (φ x₀) (L i₀)) (φ x₀) L = i₀ :=
    (hL (hammingDist_eq_zero.mp hcard)).symm
  simp [regress, hmem, hidx]

/-! ### 6. Uniform interval quantization for real-valued data -/

/-- `i`-th quantization grid point `ξ_i = a + (i - 1)(b - a)/(m - 1)` (0-indexed `i : Fin m`)
evenly spaced over `[a, b]`. -/
noncomputable def levelGridPoint (a b : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  a + (i.val : ℝ) * (b - a) / ((m - 1 : ℕ) : ℝ)

/-- Definitional expansion of `levelGridPoint`. -/
theorem levelGridPoint_def (a b : ℝ) (m : ℕ) (i : Fin m) :
    levelGridPoint a b m i = a + (i.val : ℝ) * (b - a) / ((m - 1 : ℕ) : ℝ) := rfl

/-- For `m ≥ 2`, the initial grid point `ξ_0` equals `a`. -/
@[simp, grind =]
theorem levelGridPoint_zero (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    levelGridPoint a b m ⟨0, by omega⟩ = a := by
  simp [levelGridPoint]

/-- For `m ≥ 2`, the final grid point `ξ_{m-1}` equals `b`. -/
@[simp, grind =]
theorem levelGridPoint_last (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    levelGridPoint a b m ⟨m - 1, by omega⟩ = b := by
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [levelGridPoint, mul_div_cancel_left₀ (b - a) hm1]

/-- Grid step between consecutive quantization points is `(b - a) / (m - 1)`. -/
theorem levelGridPoint_succ_sub (a b : ℝ) {m : ℕ} (i : ℕ) (hi : i + 1 < m) :
    levelGridPoint a b m ⟨i + 1, hi⟩ - levelGridPoint a b m ⟨i, by omega⟩ =
      (b - a) / ((m - 1 : ℕ) : ℝ) := by
  simp only [levelGridPoint, Nat.cast_add, Nat.cast_one]
  ring

/-- Grid points are monotone increasing when `a ≤ b`. -/
theorem levelGridPoint_mono {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Monotone (levelGridPoint a b m) := by
  intro i j hij
  simp only [levelGridPoint]
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
  gcongr
  exact_mod_cast hij

/-- Nearest-grid-point index `l = argmin_{i ∈ {1,…,m}} |x - ξ_i|` for `m ≥ 1`. -/
noncomputable def quantizeIndex (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : Fin m :=
  (Finset.exists_min_image Finset.univ
    (fun i : Fin m ↦ |x - levelGridPoint a b m i|) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose

/-- Quantized encoding `ϕ_L(x) = L_l` mapping `x : ℝ` to its nearest grid hypervector. -/
noncomputable def encodeLevel (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) {d : ℕ}
    (L : Fin m → Hypervector d) (x : ℝ) : Hypervector d :=
  L (quantizeIndex a b hm x)

/-- Definitional expansion of `encodeLevel`. -/
theorem encodeLevel_def (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) {d : ℕ}
    (L : Fin m → Hypervector d) (x : ℝ) :
    encodeLevel a b hm L x = L (quantizeIndex a b hm x) := rfl

/-- Nearest-grid-point quantization error on `[a, b]` is at most half the grid spacing
`(b - a) / (2 * (m - 1))` for any `m ≥ 2` and `a ≤ b`. -/
theorem abs_sub_levelGridPoint_quantizeIndex_le {a b x : ℝ} (hab : a ≤ b)
    (hx : x ∈ Set.Icc a b) {m : ℕ} (hm : 2 ≤ m) :
    |x - levelGridPoint a b m (quantizeIndex a b (by omega) x)| ≤
      (b - a) / (2 * ((m - 1 : ℕ) : ℝ)) := by
  have hm1 : 0 < m - 1 := by omega
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
  have hmin : ∀ i : Fin m,
      |x - levelGridPoint a b m (quantizeIndex a b (by omega) x)| ≤ |x - levelGridPoint a b m i| :=
    fun i ↦ (Finset.exists_min_image Finset.univ
      (fun j : Fin m ↦ |x - levelGridPoint a b m j|)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)
  rcases eq_or_lt_of_le hab with hab_eq | hlt
  · subst hab_eq
    have hxa : x = a := le_antisymm hx.2 hx.1
    have h0 := hmin ⟨0, by omega⟩
    rw [hxa, levelGridPoint_zero a a hm] at h0
    simpa [hxa] using h0
  · set h : ℝ := (b - a) / ((m - 1 : ℕ) : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hm1_pos
    set k : ℕ := min (Nat.floor ((x - a) / h)) (m - 2)
    have hk_le : k ≤ m - 2 := Nat.min_le_right _ _
    have hk_floor : k ≤ Nat.floor ((x - a) / h) := Nat.min_le_left _ _
    have hk_mul_le : (k : ℝ) * h ≤ x - a := by
      have hfloor_le : (Nat.floor ((x - a) / h) : ℝ) ≤ (x - a) / h :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le)
      have hk_real : (k : ℝ) ≤ (x - a) / h := le_trans (Nat.cast_le.mpr hk_floor) hfloor_le
      exact (le_div_iff₀ hh_pos).mp hk_real
    have hx_sub_le : x - a ≤ ((k + 1 : ℕ) : ℝ) * h := by
      rcases le_or_gt (Nat.floor ((x - a) / h)) (m - 2) with hle | hgt
      · have hk_eq : k = Nat.floor ((x - a) / h) := Nat.min_eq_left hle
        have hlt_succ : (x - a) / h < (k : ℝ) + 1 := by
          rw [hk_eq]
          exact Nat.lt_floor_add_one _
        have hlt_cast : (x - a) / h < ((k + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hlt_succ
        exact ((div_lt_iff₀ hh_pos).mp hlt_cast).le
      · have hk_eq : k = m - 2 := Nat.min_eq_right (Nat.le_of_lt hgt)
        have hk1 : k + 1 = m - 1 := by omega
        rw [hk1]
        have hm1_mul : ((m - 1 : ℕ) : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hm1_pos.ne'
        linarith [hx.2]
    have hξk : levelGridPoint a b m ⟨k, by omega⟩ = a + (k : ℝ) * h := by
      simp [levelGridPoint, h, mul_div_assoc]
    have hξk1 : levelGridPoint a b m ⟨k + 1, by omega⟩ = a + ((k + 1 : ℕ) : ℝ) * h := by
      simp [levelGridPoint, h, mul_div_assoc]
    have hsum : (x - levelGridPoint a b m ⟨k, by omega⟩) +
        (levelGridPoint a b m ⟨k + 1, by omega⟩ - x) = h := by
      rw [hξk, hξk1]
      push_cast
      ring
    have hd1 : 0 ≤ x - levelGridPoint a b m ⟨k, by omega⟩ := by linarith
    have hd2 : 0 ≤ levelGridPoint a b m ⟨k + 1, by omega⟩ - x := by linarith
    have hmin_two : min |x - levelGridPoint a b m ⟨k, by omega⟩|
        |x - levelGridPoint a b m ⟨k + 1, by omega⟩| ≤ h / 2 := by
      rw [abs_of_nonneg hd1, abs_sub_comm, abs_of_nonneg hd2]
      rcases le_total (x - levelGridPoint a b m ⟨k, by omega⟩)
          (levelGridPoint a b m ⟨k + 1, by omega⟩ - x) with h12 | h21
      · rw [min_eq_left h12]; linarith
      · rw [min_eq_right h21]; linarith
    have htarget : h / 2 = (b - a) / (2 * ((m - 1 : ℕ) : ℝ)) := by
      simp only [h]
      ring
    rw [← htarget]
    refine le_trans ?_ hmin_two
    exact le_min (hmin ⟨k, by omega⟩) (hmin ⟨k + 1, by omega⟩)

/-! ### 7. Shannon information content -/

/-- Shannon information content `ℐ(ε) = log₂(1 / P(ε))` of an outcome occurring with probability
`p`. -/
noncomputable def shannonInfoContent (p : ℝ) : ℝ :=
  Real.logb 2 (1 / p)

/-- Definitional expansion of `shannonInfoContent`. -/
theorem shannonInfoContent_def (p : ℝ) :
    shannonInfoContent p = Real.logb 2 (1 / p) := rfl

/-- Shannon information content of an outcome from a uniform distribution over `N` elements
equals `log₂ N`. -/
theorem shannonInfoContent_uniform (N : ℕ) :
    shannonInfoContent (1 / (N : ℝ)) = Real.logb 2 (N : ℝ) := by
  simp [shannonInfoContent]

/-- For any positive dimension `d ≥ 1`, a uniform choice from `2^d` quasi-orthogonal vectors
carries strictly greater Shannon information content than a uniform choice from `d` orthogonal
vectors: `ℐ(1 / d) < ℐ(1 / 2^d)`. -/
theorem shannonInfoContent_orthogonal_lt_quasiOrthogonal {d : ℕ} (hd : 1 ≤ d) :
    shannonInfoContent (1 / (d : ℝ)) < shannonInfoContent (1 / ((2 : ℝ) ^ d)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  simp only [shannonInfoContent, one_div_one_div]
  refine Real.logb_lt_logb one_lt_two hd_pos ?_
  exact_mod_cast Nat.lt_two_pow_self (n := d)

end Papers.arxiv_2205_07920
