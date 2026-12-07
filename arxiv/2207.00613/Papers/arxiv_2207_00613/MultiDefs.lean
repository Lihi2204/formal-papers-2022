module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v2,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00613.Defs
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Multi-Generator Balanced Words, Metrics, Span Statistic, and Product Measures

Core `N`-generator carriers and definitions (Section 5 of `Revision3-arXiv.tex`) for
Michael Anshelevich and Austin Pritchett,
*Product of exponentials concentrates around the exponential of the sum* (`arXiv:2207.00613v2`).

## Main declarations

* `Papers.«arxiv-2207.00613».BalancedWord`: words of length `N * n` over `Fin N` containing `n`
  occurrences of each letter.
* `Papers.«arxiv-2207.00613».stdWord`, `Papers.«arxiv-2207.00613».prefixCount`,
  `Papers.«arxiv-2207.00613».posLetter`: periodic standard word, prefix counts, and ordered
  occurrence positions.
* `Papers.«arxiv-2207.00613».swapAt`, `Papers.«arxiv-2207.00613».AdjSwap`,
  `Papers.«arxiv-2207.00613».SwapSteps`, `Papers.«arxiv-2207.00613».swapDist`: adjacent swaps and
  swap distance on `BalancedWord N n`.
* `Papers.«arxiv-2207.00613».rho1Multi`, `Papers.«arxiv-2207.00613».rhoInftyMulti`,
  `Papers.«arxiv-2207.00613».tauStat`: normalized `ℓ¹` and `ℓ^∞` distances and span statistic `τ`.
* `Papers.«arxiv-2207.00613».wordExpProdMulti`, `Papers.«arxiv-2207.00613».uniformWordMeasure`,
  `Papers.«arxiv-2207.00613».productWordMeasure`: multi-factor exponential product and uniform /
  product probability measures.

## Source correspondence

* `Revision3-arXiv.tex:571-583` (Definition of `\mathcal{W}_n^{(N)}`, `\overline{w}`, `\rho_1`,
  `\rho_\infty`, `F`) -> `BalancedWord`, `stdWord`, `rho1Multi`, `rhoInftyMulti`, `wordExpProdMulti`
* `Revision3-arXiv.tex:613-618` (Definition of `\tau(w)`) -> `tauStat`
* `Revision3-arXiv.tex:671-677` (Uniform and product probability measures on `\mathcal{W}^{(N)}`)
  -> `uniformWordMeasure`, `productWordMeasure`
-/

public section

namespace Papers.arxiv_2207_00613

open Finset MeasureTheory ProbabilityTheory

/-- Balanced word of parameter `(N, n)` (`\mathcal{W}_n^{(N)}`): a word of length `N * n` over the
alphabet `Fin N` containing exactly `n` occurrences of each letter `k : Fin N`. -/
@[ext]
structure BalancedWord (N n : ℕ) : Type where
  /-- The letter in `Fin N` at each `0`-indexed position in `Fin (N * n)`. -/
  letter : Fin (N * n) → Fin N
  /-- Every symbol `k : Fin N` occurs exactly `n` times. -/
  card_letter : ∀ k : Fin N, (Finset.univ.filter fun i : Fin (N * n) ↦ letter i = k).card = n
  deriving DecidableEq

/-- Embedding of `BalancedWord N n` into the full finite function type `Fin (N * n) → Fin N`. -/
def balancedWordSubtypeEquiv (N n : ℕ) :
    BalancedWord N n ≃
      {f : Fin (N * n) → Fin N //
        ∀ k : Fin N, (Finset.univ.filter fun i : Fin (N * n) ↦ f i = k).card = n} where
  toFun w := ⟨w.letter, w.card_letter⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `BalancedWord N n`. -/
instance instFintypeBalancedWord (N n : ℕ) : Fintype (BalancedWord N n) :=
  Fintype.ofEquiv _ (balancedWordSubtypeEquiv N n).symm

/-- Standard periodic word `stdWord N n` repeating `0, 1, ..., N - 1` a total of `n` times. -/
def stdWord (N n : ℕ) : BalancedWord N n where
  letter i :=
    ⟨i.val % N, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩
  card_letter k := by
    have hN : 0 < N := k.pos
    let f : Fin n → Fin (N * n) := fun q ↦ ⟨N * q.val + k.val, by
      have hq := q.isLt; have hk := k.isLt; nlinarith⟩
    have hf : Function.Injective f := fun a b h ↦ by
      have hv : N * a.val + k.val = N * b.val + k.val := congrArg Fin.val h
      exact Fin.ext (Nat.mul_left_cancel hN (by omega))
    have hbij :
        (Finset.univ.filter fun i : Fin (N * n) ↦
          (⟨i.val % N, Nat.mod_lt _
            (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩ : Fin N) = k) =
          Finset.univ.image f := by
      ext ⟨m, hm⟩
      simp only [Fin.ext_iff, mem_filter, mem_univ, true_and, mem_image, f]
      constructor
      · intro hmod
        refine ⟨⟨m / N, (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using hm)⟩, ?_⟩
        dsimp
        rw [← hmod]
        exact Nat.div_add_mod m N
      · rintro ⟨q, hq⟩
        rw [← hq, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    rw [hbij, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

@[simp]
theorem stdWord_letter {N n : ℕ} (hN : 0 < N) (i : Fin (N * n)) :
    (stdWord N n).letter i = ⟨i.val % N, Nat.mod_lt _ hN⟩ := by
  rfl

/-- `BalancedWord N n` is always inhabited by `stdWord N n`. -/
instance instInhabitedBalancedWord (N n : ℕ) : Inhabited (BalancedWord N n) := ⟨stdWord N n⟩

/-- Discrete measurable space structure on `BalancedWord N n`. -/
instance instMeasurableSpaceBalancedWord (N n : ℕ) : MeasurableSpace (BalancedWord N n) := ⊤

/-- All subsets of `BalancedWord N n` are measurable. -/
instance instDiscreteMeasurableSpaceBalancedWord (N n : ℕ) :
    DiscreteMeasurableSpace (BalancedWord N n) := ⟨fun _ ↦ trivial⟩

/-- Number of occurrences of letter `k : Fin N` among the first `j` positions of `w`. -/
def prefixCount {N n : ℕ} (w : BalancedWord N n) (k : Fin N) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j ∧ w.letter i = k).card

theorem prefixCount_def {N n : ℕ} (w : BalancedWord N n) (k : Fin N) (j : ℕ) :
    prefixCount w k j =
      (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j ∧ w.letter i = k).card := by rfl

@[simp]
theorem prefixCount_zero {N n : ℕ} (w : BalancedWord N n) (k : Fin N) :
    prefixCount w k 0 = 0 := by
  simp [prefixCount]

theorem prefixCount_of_ge {N n : ℕ} (w : BalancedWord N n) (k : Fin N) {j : ℕ} (hj : N * n ≤ j) :
    prefixCount w k j = n := by
  have hset :
      (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j ∧ w.letter i = k) =
        Finset.univ.filter (fun i : Fin (N * n) ↦ w.letter i = k) := by
    ext i
    simp [show i.val < j by omega]
  rw [prefixCount_def, hset, w.card_letter k]

@[simp]
theorem prefixCount_mul {N n : ℕ} (w : BalancedWord N n) (k : Fin N) :
    prefixCount w k (N * n) = n :=
  prefixCount_of_ge w k le_rfl

theorem prefixCount_succ {N n : ℕ} (w : BalancedWord N n) (k : Fin N) {j : ℕ} (hj : j < N * n) :
    prefixCount w k (j + 1) = prefixCount w k j + if w.letter ⟨j, hj⟩ = k then 1 else 0 := by
  rw [prefixCount_def, prefixCount_def]
  by_cases hk : w.letter ⟨j, hj⟩ = k
  · have hins :
        (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j + 1 ∧ w.letter i = k) =
          insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j ∧ w.letter i = k) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hi⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt', hi⟩)
        · exact ⟨Nat.lt_succ_self j, hk⟩
        · exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
    rw [hins, card_insert_of_notMem]
    · simp [hk]
    · simp
  · have heq :
        (Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j + 1 ∧ w.letter i = k) =
          Finset.univ.filter (fun i : Fin (N * n) ↦ i.val < j ∧ w.letter i = k) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | hij
        · exact ⟨hlt', hi⟩
        · exfalso
          have hfin : i = ⟨j, hj⟩ := Fin.ext hij
          exact hk (hfin ▸ hi)
      · rintro ⟨hlt', hi⟩
        exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
    rw [heq]
    simp [hk]

/-- Sum of prefix counts over all `N` letters at prefix length `j ≤ N * n` equals `j`. -/
theorem sum_prefixCount {N n : ℕ} (w : BalancedWord N n) {j : ℕ} (hj : j ≤ N * n) :
    ∑ k : Fin N, prefixCount w k j = j := by
  simp only [prefixCount_def]
  rw [← card_biUnion]
  · let f : Fin j → Fin (N * n) := fun m ↦ ⟨m.val, lt_of_lt_of_le m.isLt hj⟩
    have hf : Function.Injective f := fun a b h ↦
      Fin.ext (congrArg (Fin.val : Fin (N * n) → ℕ) h)
    have hset :
        Finset.univ.biUnion
          (fun k : Fin N ↦ Finset.univ.filter fun i : Fin (N * n) ↦ i.val < j ∧ w.letter i = k) =
          Finset.univ.image f := by
      ext i
      simp only [mem_biUnion, mem_univ, mem_filter, true_and, mem_image, Fin.ext_iff, f]
      constructor
      · rintro ⟨_, hi, _⟩
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨m, hm⟩
        exact ⟨w.letter i, by omega, rfl⟩
    rw [hset, card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- Strictly increasing enumeration of the `n` positions where symbol `k : Fin N` occurs in `w`. -/
def posLetter {N n : ℕ} (w : BalancedWord N n) (k : Fin N) : Fin n ↪o Fin (N * n) :=
  (Finset.univ.filter fun i : Fin (N * n) ↦ w.letter i = k).orderEmbOfFin (w.card_letter k)

@[simp]
theorem letter_posLetter {N n : ℕ} (w : BalancedWord N n) (k : Fin N) (r : Fin n) :
    w.letter (posLetter w k r) = k := by
  have hmem := Finset.orderEmbOfFin_mem
    (Finset.univ.filter fun i : Fin (N * n) ↦ w.letter i = k) (w.card_letter k) r
  exact (mem_filter.mp hmem).2

theorem mem_range_posLetter_iff {N n : ℕ} (w : BalancedWord N n) (k : Fin N) (i : Fin (N * n)) :
    i ∈ Set.range (posLetter w k) ↔ w.letter i = k := by
  rw [posLetter, Finset.range_orderEmbOfFin]
  simp

/-- Interchanges neighboring letters at `0`-indexed positions `i` and `i + 1` in `w`. -/
def swapAt {N n : ℕ} (w : BalancedWord N n) (i : ℕ) (hi : i + 1 < N * n) : BalancedWord N n where
  letter := w.letter ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
  card_letter k := by
    let σ : Fin (N * n) ≃ Fin (N * n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
    have hmap :
        (Finset.univ.filter fun m : Fin (N * n) ↦ (w.letter ∘ σ) m = k) =
          (Finset.univ.filter fun m : Fin (N * n) ↦ w.letter m = k).map σ.toEmbedding := by
      ext m
      simp only [Function.comp_apply, mem_filter, mem_univ, true_and, mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨σ m, h, Equiv.swap_apply_self _ _ m⟩, fun ⟨a, ha, hma⟩ ↦ by
        rw [← hma, Equiv.swap_apply_self]
        exact ha⟩
    rw [hmap, card_map, w.card_letter k]

@[simp]
theorem swapAt_letter {N n : ℕ} (w : BalancedWord N n) (i : ℕ) (hi : i + 1 < N * n)
    (m : Fin (N * n)) :
    (swapAt w i hi).letter m = w.letter (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ m) := by rfl

@[simp]
theorem swapAt_swapAt {N n : ℕ} (w : BalancedWord N n) (i : ℕ) (hi : i + 1 < N * n) :
    swapAt (swapAt w i hi) i hi = w := by
  ext m
  simp

/-- One-step adjacent swap relation on `BalancedWord N n`. -/
def AdjSwap {N n : ℕ} (w v : BalancedWord N n) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < N * n), v = swapAt w i hi

theorem adjSwap_iff {N n : ℕ} {w v : BalancedWord N n} :
    AdjSwap w v ↔ ∃ (i : ℕ) (hi : i + 1 < N * n), v = swapAt w i hi := by rfl

theorem AdjSwap.symm {N n : ℕ} {w v : BalancedWord N n} (h : AdjSwap w v) : AdjSwap v w := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, hi, (swapAt_swapAt w i hi).symm⟩

/-- `SwapSteps k w v` means `w` transforms into `v` via `k` neighboring swaps in `BalancedWord N n`.
-/
inductive SwapSteps {N n : ℕ} : ℕ → BalancedWord N n → BalancedWord N n → Prop
  /-- Zero swaps transform a word into itself. -/
  | zero (w : BalancedWord N n) : SwapSteps 0 w w
  /-- One neighboring swap followed by `k` neighboring swaps gives `k + 1` swaps. -/
  | succ {k : ℕ} {w u v : BalancedWord N n} :
      AdjSwap w u → SwapSteps k u v → SwapSteps (k + 1) w v

theorem SwapSteps.trans {N n k₁ k₂ : ℕ} {w u v : BalancedWord N n}
    (h₁ : SwapSteps k₁ w u) (h₂ : SwapSteps k₂ u v) : SwapSteps (k₁ + k₂) w v := by
  induction h₁ with
  | zero => simpa using h₂
  | @succ k a b c hab _ ih =>
    rw [Nat.succ_add]
    exact .succ hab (ih h₂)

theorem SwapSteps.symm {N n k : ℕ} {w v : BalancedWord N n} (h : SwapSteps k w v) :
    SwapSteps k v w := by
  induction h with
  | zero x => exact .zero x
  | @succ m a b c hab _ ih =>
    simpa [Nat.add_comm] using ih.trans (.succ hab.symm (.zero a))

/-- Minimal number of neighboring swaps transforming `w` into `v` in `BalancedWord N n`. -/
noncomputable def swapDist {N n : ℕ} (w v : BalancedWord N n) : ℕ :=
  sInf {k : ℕ | SwapSteps k w v}

theorem swapDist_def {N n : ℕ} (w v : BalancedWord N n) :
    swapDist w v = sInf {k : ℕ | SwapSteps k w v} := by rfl

theorem swapDist_le_of_swapSteps {N n k : ℕ} {w v : BalancedWord N n} (h : SwapSteps k w v) :
    swapDist w v ≤ k :=
  Nat.sInf_le h

theorem swapSteps_swapDist_of_exists {N n : ℕ} {w v : BalancedWord N n}
    (h : ∃ k, SwapSteps k w v) : SwapSteps (swapDist w v) w v := by
  rcases h with ⟨k, hk⟩
  exact Nat.sInf_mem (s := {m : ℕ | SwapSteps m w v}) ⟨k, hk⟩

@[simp]
theorem swapDist_self {N n : ℕ} (w : BalancedWord N n) : swapDist w w = 0 :=
  Nat.le_zero.mp (swapDist_le_of_swapSteps (.zero w))

theorem swapDist_comm {N n : ℕ} (w v : BalancedWord N n) : swapDist w v = swapDist v w := by
  have hset : {k : ℕ | SwapSteps k w v} = {k : ℕ | SwapSteps k v w} := by
    ext k
    exact ⟨SwapSteps.symm, SwapSteps.symm⟩
  simp [swapDist, hset]

/-- Normalized `ℓ¹` prefix-count distance `ρ₁(w, v)` on `BalancedWord N n`. -/
noncomputable def rho1Multi {N n : ℕ} (w v : BalancedWord N n) : ℝ :=
  (1 / ((N : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
    ∑ j ∈ Finset.Icc 1 (N * n), ∑ k : Fin N,
      |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)|

theorem rho1Multi_def {N n : ℕ} (w v : BalancedWord N n) :
    rho1Multi w v =
      (1 / ((N : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
        ∑ j ∈ Finset.Icc 1 (N * n), ∑ k : Fin N,
          |(prefixCount w k j : ℝ) - (prefixCount v k j : ℝ)| := by rfl

/-- Normalized supremum prefix-count distance `ρ_∞(w, v)` on `BalancedWord N n`. -/
noncomputable def rhoInftyMulti {N n : ℕ} (w v : BalancedWord N n) : ℝ :=
  (2 / (n : ℝ)) *
    (((Finset.Icc 1 (N * n) ×ˢ (Finset.univ : Finset (Fin N))).sup fun p ↦
      (|(prefixCount w p.2 p.1 : ℤ) - (prefixCount v p.2 p.1 : ℤ)|).toNat) : ℕ)

theorem rhoInftyMulti_def {N n : ℕ} (w v : BalancedWord N n) :
    rhoInftyMulti w v =
      (2 / (n : ℝ)) *
        (((Finset.Icc 1 (N * n) ×ˢ (Finset.univ : Finset (Fin N))).sup fun p ↦
          (|(prefixCount w p.2 p.1 : ℤ) - (prefixCount v p.2 p.1 : ℤ)|).toNat) : ℕ) := by rfl

/-- Span statistic `τ(w) = (1 / n) * max_{k, ℓ, j} |w_{A_k}[j] - w_{A_ℓ}[j]|` on `BalancedWord N n`.
-/
noncomputable def tauStat {N n : ℕ} (w : BalancedWord N n) : ℝ :=
  (1 / (n : ℝ)) *
    (((Finset.Icc 1 (N * n) ×ˢ
      ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)))).sup fun p ↦
        (|(prefixCount w p.2.1 p.1 : ℤ) - (prefixCount w p.2.2 p.1 : ℤ)|).toNat) : ℕ)

theorem tauStat_def {N n : ℕ} (w : BalancedWord N n) :
    tauStat w =
      (1 / (n : ℝ)) *
        (((Finset.Icc 1 (N * n) ×ˢ
          ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)))).sup fun p ↦
            (|(prefixCount w p.2.1 p.1 : ℤ) - (prefixCount w p.2.2 p.1 : ℤ)|).toNat) : ℕ) := by rfl

/-- Evaluates a balanced word `w ∈ BalancedWord N n` as the ordered product
`∏_{i=1}^{N n} exp((1 / n) • A (w[i]))` in a topological ring `𝔸`. -/
noncomputable def wordExpProdMulti {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] {N : ℕ} (A : Fin N → 𝔸) {n : ℕ} (w : BalancedWord N n) : 𝔸 :=
  (List.ofFn fun i : Fin (N * n) ↦ NormedSpace.exp (((n : ℝ)⁻¹) • A (w.letter i))).prod

theorem wordExpProdMulti_def {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] {N : ℕ} (A : Fin N → 𝔸) {n : ℕ} (w : BalancedWord N n) :
    wordExpProdMulti A w =
      (List.ofFn fun i : Fin (N * n) ↦ NormedSpace.exp (((n : ℝ)⁻¹) • A (w.letter i))).prod :=
  by rfl

/-- Uniform probability measure on `BalancedWord N n`. -/
noncomputable def uniformWordMeasure (N n : ℕ) : Measure (BalancedWord N n) :=
  ProbabilityTheory.uniformOn Set.univ

theorem uniformWordMeasure_def (N n : ℕ) :
    uniformWordMeasure N n = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- `uniformWordMeasure N n` is a probability measure for all `N, n : ℕ`. -/
instance instIsProbabilityMeasureUniformWordMeasure (N n : ℕ) :
    IsProbabilityMeasure (uniformWordMeasure N n) := by
  unfold uniformWordMeasure
  infer_instance

/-- Sequence space `∏_{n : ℕ} BalancedWord N n` of progressively longer `N`-letter balanced words.
-/
abbrev WordSeq (N : ℕ) : Type := ∀ n : ℕ, BalancedWord N n

/-- Countable product probability measure on `WordSeq N`. -/
noncomputable def productWordMeasure (N : ℕ) : Measure (WordSeq N) :=
  Measure.infinitePi (uniformWordMeasure N)

theorem productWordMeasure_def (N : ℕ) :
    productWordMeasure N = Measure.infinitePi (uniformWordMeasure N) := by rfl

/-- `productWordMeasure N` is a probability measure on `WordSeq N`. -/
instance instIsProbabilityMeasureProductWordMeasure (N : ℕ) :
    IsProbabilityMeasure (productWordMeasure N) := by
  unfold productWordMeasure
  infer_instance

end Papers.arxiv_2207_00613
