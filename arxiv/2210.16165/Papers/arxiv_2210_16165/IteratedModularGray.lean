module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_16165.ModularGrayMap

/-!
# Iterated Modular Gray Maps, Intermediate Rings, and Carlet Factorization

This module formalizes products of modular Gray maps across the residue-ring tower
$\mathbb{Z}_{2^s} \to \mathbb{Z}_{2^{s-1}} \to \cdots \to \mathbb{Z}_4 \to \mathbb{Z}_2$ under
standard Lean axioms: the $k$-fold iterated modular Gray map to $\mathbb{Z}_{2^{s-k}}$ and its
word and length-doubling extensions, binary-digit formulas, homogeneous weight and distance
isometry of arbitrary products of modular Gray maps, specialization at $k = s - 2$ to the
quaternary Gray map of Tapia-Recillas and Vega with Lee-to-homogeneous isometry, and the
factorization of Carlet's binary generalized Gray map as the $(s - 1)$-fold product
$\eta^s_g \eta^{s-1}_g \cdots \eta^2_g$.

## Main declarations

* `Papers.arxiv_2210_16165.iteratedModularGrayCoord`,
  `Papers.arxiv_2210_16165.iteratedModularGray`,
  `Papers.arxiv_2210_16165.iteratedModularGrayFin`: $k$-fold products of modular Gray maps on
  coordinates, indexed words, and length-`n` tuples.
* `Papers.arxiv_2210_16165.padicDigit_iteratedModularGrayCoord_of_lt`,
  `Papers.arxiv_2210_16165.padicDigit_iteratedModularGrayCoord_top`: preservation of lower
  binary digits and affine Boolean formula for the top binary digit after $k$ steps.
* `Papers.arxiv_2210_16165.homogeneousDist_iteratedModularGrayCoord`,
  `Papers.arxiv_2210_16165.homogeneousDist_iteratedModularGray`,
  `Papers.arxiv_2210_16165.homogeneousDist_iteratedModularGrayFin`: homogeneous-metric isometry
  for any product of modular Gray maps.
* `Papers.arxiv_2210_16165.tapiaRecillasVegaCoord`,
  `Papers.arxiv_2210_16165.tapiaRecillasVega`,
  `Papers.arxiv_2210_16165.iteratedModularGrayCoord_sub_two_eq_tapiaRecillasVegaCoord`,
  `Papers.arxiv_2210_16165.leeDist_tapiaRecillasVega`: equivalence of the $(s - 2)$-fold
  modular Gray product with the quaternary Gray map of Tapia-Recillas and Vega and its
  Lee-to-homogeneous isometry.
* `Papers.arxiv_2210_16165.modularGrayProductCoord`,
  `Papers.arxiv_2210_16165.modularGrayProduct`,
  `Papers.arxiv_2210_16165.modularGrayProductCoord_eq_carletGrayCoord`,
  `Papers.arxiv_2210_16165.modularGrayProduct_eq_carletGray`,
  `Papers.arxiv_2210_16165.iteratedModularGrayCoord_sub_one_eq_carletGrayCoord`: factorization
  of Carlet's generalized Gray map as the product of $s - 1$ modular Gray maps.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Section 3, Theorem 1 (lines 411–415): factorization $\Phi_G = \eta^s_g \eta^{s-1}_g \cdots
  \eta^2_g$ of Carlet's generalized Gray map.
* Section 3, Remark 4 (lines 425–434): modular Gray maps between all intermediate rings
  $\mathbb{Z}_{2^s} \to \cdots \to \mathbb{Z}_4 \to \mathbb{Z}_2$ and equivalence of the
  $(s - 2)$-fold product $\eta^s_g \cdots \eta^3_g$ with the Tapia-Recillas–Vega Gray map.
* Section 3, Remark 5 (lines 462–464): every product of modular Gray maps is an isometry for the
  homogeneous metric.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_16165

open Function

/-! ### Iterated modular Gray maps between intermediate rings -/

section IteratedCoord

/-- The `k`-fold iterated modular Gray map from `ZMod (2 ^ s)` to
`(Fin k → Fin 2) → ZMod (2 ^ (s - k))`, obtained by applying `modularGrayCoord` `k` times down the
residue-ring tower. -/
def iteratedModularGrayCoord (s : ℕ) :
    ∀ k : ℕ, ZMod (2 ^ s) → (Fin k → Fin 2) → ZMod (2 ^ (s - k))
  | 0, u, _ => u
  | k + 1, u, b =>
      modularGrayCoord (s - k)
        (iteratedModularGrayCoord s k u (fun i ↦ b i.succ)) (b 0)

@[simp]
theorem iteratedModularGrayCoord_zero_steps (s : ℕ) (u : ZMod (2 ^ s)) (b : Fin 0 → Fin 2) :
    iteratedModularGrayCoord s 0 u b = u := (rfl)

@[simp]
theorem iteratedModularGrayCoord_succ (s k : ℕ) (u : ZMod (2 ^ s)) (b : Fin (k + 1) → Fin 2) :
    iteratedModularGrayCoord s (k + 1) u b =
      modularGrayCoord (s - k)
        (iteratedModularGrayCoord s k u (fun i ↦ b i.succ)) (b 0) := (rfl)

/-- One step of `iteratedModularGrayCoord` agrees with `modularGrayCoord`. -/
theorem iteratedModularGrayCoord_one_step (s : ℕ) (u : ZMod (2 ^ s)) (b : Fin 1 → Fin 2) :
    iteratedModularGrayCoord s 1 u b = modularGrayCoord s u (b 0) := (rfl)

@[simp]
theorem iteratedModularGrayCoord_zero_right (s : ℕ) :
    ∀ k : ℕ, iteratedModularGrayCoord s k 0 = 0
  | 0 => by ext; rfl
  | k + 1 => by
      ext b
      simp [iteratedModularGrayCoord_zero_right s k]

/-- Top-down recursion for `iteratedModularGrayCoord`: applying `k + 1` modular Gray steps from
`ZMod (2 ^ (s + 1))` agrees with applying `modularGrayCoord (s + 1)` first (selected by
`b (Fin.last k)`) followed by `k` modular Gray steps from `ZMod (2 ^ s)`. -/
theorem iteratedModularGrayCoord_succ_top_down (s : ℕ) :
    ∀ (k : ℕ) (u : ZMod (2 ^ (s + 1))) (b : Fin (k + 1) → Fin 2),
      (ZMod.cast (iteratedModularGrayCoord (s + 1) (k + 1) u b) : ZMod (2 ^ (s - k))) =
        iteratedModularGrayCoord s k
          (modularGrayCoord (s + 1) u (b (Fin.last k))) (fun i ↦ b i.castSucc)
  | 0, u, b => by
      change (ZMod.cast (modularGrayCoord (s + 1) u (b 0)) : ZMod (2 ^ s)) =
        modularGrayCoord (s + 1) u (b 0)
      exact ZMod.cast_id _ _
  | k + 1, u, b => by
      have ih := iteratedModularGrayCoord_succ_top_down s k u (fun i ↦ b i.succ)
      rw [Fin.succ_last] at ih
      set w₁ := iteratedModularGrayCoord (s + 1) (k + 1) u (fun i ↦ b i.succ)
      set w₂ := iteratedModularGrayCoord s k
        (modularGrayCoord (s + 1) u (b (Fin.last (k + 1)))) (fun i ↦ b i.castSucc.succ)
      have hsub : (s + 1) - (k + 1) = s - k := Nat.succ_sub_succ_eq_sub s k
      have hw : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (x₁ : ZMod (2 ^ m₁)) (x₂ : ZMod (2 ^ m₂)),
          (ZMod.cast x₁ : ZMod (2 ^ m₂)) = x₂ →
          (ZMod.cast (modularGrayCoord m₁ x₁ (b 0)) : ZMod (2 ^ (m₂ - 1))) =
            modularGrayCoord m₂ x₂ (b 0) := by
        intro m₁ m₂ hm x₁ x₂ hx; subst hm
        rw [ZMod.cast_id] at hx; subst hx; exact ZMod.cast_id _ _
      exact hw ((s + 1) - (k + 1)) (s - k) hsub w₁ w₂ ih

/-- Lower binary digits `j < s - k - 1` are preserved unchanged by `k` modular Gray steps when
`k + 1 ≤ s`. -/
theorem padicDigit_iteratedModularGrayCoord_of_lt {s : ℕ} :
    ∀ {k : ℕ} (_ : k + 1 ≤ s) (u : ZMod (2 ^ s)) (b : Fin k → Fin 2) {j : ℕ}
      (_ : j < s - k - 1),
      padicDigit 2 (s - k) (iteratedModularGrayCoord s k u b) j = padicDigit 2 s u j
  | 0, _, _, _, _, _ => rfl
  | k + 1, hks, u, b, j, hj => by
      have hs2 : 2 ≤ s - k := by omega
      have hj' : j < (s - k) - 2 := by omega
      rw [iteratedModularGrayCoord_succ]
      change padicDigit 2 ((s - k) - 1)
          (modularGrayCoord (s - k)
            (iteratedModularGrayCoord s k u (fun i ↦ b i.succ)) (b 0)) j = _
      rw [padicDigit_modularGrayCoord_of_lt hs2 _ (b 0) hj',
        padicDigit_iteratedModularGrayCoord_of_lt (by omega) u (fun i ↦ b i.succ) (by omega)]

/-- Top binary digit at index `s - k - 1` of `iteratedModularGrayCoord s k u b` (`k + 1 ≤ s`),
given by the affine Boolean evaluation of the top `k + 1` binary digits of `u`. -/
theorem padicDigit_iteratedModularGrayCoord_top {s : ℕ} :
    ∀ {k : ℕ} (_ : k + 1 ≤ s) (u : ZMod (2 ^ s)) (b : Fin k → Fin 2),
      padicDigit 2 (s - k) (iteratedModularGrayCoord s k u b) (s - k - 1) =
        padicDigit 2 s u (s - 1) +
          ∑ r : Fin k, padicDigit 2 s u (s - k - 1 + r.val) * ((b r).val : ZMod 2)
  | 0, _, u, _ => by simp
  | k + 1, hks, u, b => by
      have hs2 : 2 ≤ s - k := by omega
      have hidx : (s - k) - 2 = s - (k + 1) - 1 := by omega
      have hidx1 : (s - k) - 1 = s - k - 1 := rfl
      rw [iteratedModularGrayCoord_succ]
      change padicDigit 2 ((s - k) - 1)
          (modularGrayCoord (s - k)
            (iteratedModularGrayCoord s k u (fun i ↦ b i.succ)) (b 0))
          (s - (k + 1) - 1) = _
      rw [← hidx, padicDigit_modularGrayCoord_top hs2, hidx1,
        padicDigit_iteratedModularGrayCoord_top (by omega) u (fun i ↦ b i.succ),
        padicDigit_iteratedModularGrayCoord_of_lt (by omega) u (fun i ↦ b i.succ)
          (by omega : (s - k) - 2 < s - k - 1),
        Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ, hidx]
      have hsum :
          (∑ i : Fin k,
              padicDigit 2 s u (s - k - 1 + i.val) * ((b i.succ).val : ZMod 2)) =
            ∑ i : Fin k,
              padicDigit 2 s u (s - (k + 1) - 1 + (i.val + 1)) * ((b i.succ).val : ZMod 2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          congr 2; omega
      rw [hsum]
      ring

end IteratedCoord

/-! ### Homogeneous-metric isometry of products of modular Gray maps -/

section IteratedIsometry

private def finSuccFunEquiv (k : ℕ) : (Fin (k + 1) → Fin 2) ≃ (Fin k → Fin 2) × Fin 2 where
  toFun b := (fun i ↦ b i.succ, b 0)
  invFun p := Fin.cons p.2 p.1
  left_inv b := Fin.cons_self_tail b
  right_inv p := by ext <;> simp

/-- Every `k`-fold product of modular Gray maps (`k + 1 ≤ s`) is a metric isometry from
`ZMod (2 ^ s)` to `(Fin k → Fin 2) → ZMod (2 ^ (s - k))` for the homogeneous metric. -/
theorem homogeneousDist_iteratedModularGrayCoord {s : ℕ} :
    ∀ {k : ℕ} (_ : k + 1 ≤ s) (u v : ZMod (2 ^ s)),
      homogeneousDist 2 (s - k) (iteratedModularGrayCoord s k u)
        (iteratedModularGrayCoord s k v) =
        homogeneousWeightCoord 2 s (u - v)
  | 0, _, u, v => by
      simp [homogeneousDist_def, homogeneousWeight_def]
  | k + 1, hks, u, v => by
      have hs2 : 2 ≤ s - k := by omega
      have hreidx :
          homogeneousDist 2 (s - (k + 1))
              (iteratedModularGrayCoord s (k + 1) u)
              (iteratedModularGrayCoord s (k + 1) v) =
            homogeneousDist 2 ((s - k) - 1)
              (modularGray (s - k) (iteratedModularGrayCoord s k u))
              (modularGray (s - k) (iteratedModularGrayCoord s k v)) := by
        simp only [homogeneousDist_def, homogeneousWeight_def, Pi.sub_apply]
        exact Fintype.sum_equiv (finSuccFunEquiv k) _ _ fun b ↦ by
          dsimp only [finSuccFunEquiv, Equiv.coe_fn_mk, iteratedModularGrayCoord_succ]
          rw [modularGray_apply, modularGray_apply]
          rfl
      rw [hreidx, homogeneousDist_modularGray hs2]
      exact homogeneousDist_iteratedModularGrayCoord (by omega) u v

/-- For `k + 1 ≤ s`, `iteratedModularGrayCoord s k` preserves homogeneous weight. -/
theorem homogeneousWeight_iteratedModularGrayCoord {s k : ℕ} (hks : k + 1 ≤ s)
    (u : ZMod (2 ^ s)) :
    homogeneousWeight 2 (s - k) (iteratedModularGrayCoord s k u) =
      homogeneousWeightCoord 2 s u := by
  simpa only [← homogeneousDist_zero_right, iteratedModularGrayCoord_zero_right, sub_zero] using
    homogeneousDist_iteratedModularGrayCoord hks u 0

/-- For `k + 1 ≤ s`, `iteratedModularGrayCoord s k` is injective. -/
theorem iteratedModularGrayCoord_injective {s k : ℕ} (hks : k + 1 ≤ s) :
    Function.Injective (iteratedModularGrayCoord s k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro u v huv
  have h0 : homogeneousWeightCoord 2 s (u - v) = 0 := by
    rw [← homogeneousDist_iteratedModularGrayCoord hks u v, huv, homogeneousDist_self]
  exact sub_eq_zero.mp (homogeneousWeightCoord_eq_zero.mp h0)

/-- Coordinatewise `k`-fold modular Gray map on words `ι → ZMod (2 ^ s)`. -/
def iteratedModularGray (s k : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) :
    ι × (Fin k → Fin 2) → ZMod (2 ^ (s - k)) :=
  fun ⟨i, b⟩ ↦ iteratedModularGrayCoord s k (x i) b

/-- Unfolds `iteratedModularGray s k x p` to `iteratedModularGrayCoord s k (x p.1) p.2`. -/
theorem iteratedModularGray_def (s k : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s))
    (p : ι × (Fin k → Fin 2)) :
    iteratedModularGray s k x p = iteratedModularGrayCoord s k (x p.1) p.2 := (rfl)

@[simp]
theorem iteratedModularGray_apply (s k : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) (i : ι)
    (b : Fin k → Fin 2) :
    iteratedModularGray s k x (i, b) = iteratedModularGrayCoord s k (x i) b := (rfl)

@[simp]
theorem iteratedModularGray_zero (s k : ℕ) {ι : Type*} :
    iteratedModularGray s k (0 : ι → ZMod (2 ^ s)) = 0 := by
  ext ⟨i, b⟩
  simp

/-- For `k + 1 ≤ s`, `iteratedModularGray s k` is an isometry for `homogeneousDist`. -/
theorem homogeneousDist_iteratedModularGray {s k : ℕ} {ι : Type*} [Fintype ι] (hks : k + 1 ≤ s)
    (x y : ι → ZMod (2 ^ s)) :
    homogeneousDist 2 (s - k) (iteratedModularGray s k x) (iteratedModularGray s k y) =
      homogeneousDist 2 s x y := by
  have hsplit :
      homogeneousDist 2 (s - k) (iteratedModularGray s k x) (iteratedModularGray s k y) =
        ∑ i : ι, homogeneousDist 2 (s - k) (iteratedModularGrayCoord s k (x i))
          (iteratedModularGrayCoord s k (y i)) := by
    simp only [homogeneousDist_def, homogeneousWeight_def, Pi.sub_apply, iteratedModularGray_def]
    rw [Fintype.sum_prod_type]
  rw [hsplit, homogeneousDist_def, homogeneousWeight_def]
  exact Finset.sum_congr rfl fun i _ ↦ homogeneousDist_iteratedModularGrayCoord hks (x i) (y i)

/-- For `k + 1 ≤ s`, `iteratedModularGray s k` preserves `homogeneousWeight`. -/
theorem homogeneousWeight_iteratedModularGray {s k : ℕ} {ι : Type*} [Fintype ι] (hks : k + 1 ≤ s)
    (x : ι → ZMod (2 ^ s)) :
    homogeneousWeight 2 (s - k) (iteratedModularGray s k x) = homogeneousWeight 2 s x := by
  simpa only [← homogeneousDist_zero_right, iteratedModularGray_zero] using
    homogeneousDist_iteratedModularGray hks x 0

/-- For `k + 1 ≤ s`, `iteratedModularGray s k` is injective. -/
theorem iteratedModularGray_injective {s k : ℕ} {ι : Type*} (hks : k + 1 ≤ s) :
    Function.Injective (iteratedModularGray s k (ι := ι)) := by
  intro x y hxy; ext i
  exact iteratedModularGrayCoord_injective hks (funext fun b ↦ congrFun hxy (i, b))

/-- For `k + 1 ≤ s`, `iteratedModularGray s k` preserves code cardinality. -/
theorem natCard_image_iteratedModularGray {s k : ℕ} {ι : Type*} (hks : k + 1 ≤ s)
    (C : Set (ι → ZMod (2 ^ s))) :
    Nat.card (iteratedModularGray s k '' C) = Nat.card C :=
  Nat.card_image_of_injective (iteratedModularGray_injective hks) C

/-- For `k + 1 ≤ s`, `iteratedModularGray s k` preserves minimum nonzero homogeneous weight. -/
theorem homogeneousMinWeight_image_iteratedModularGray {s k : ℕ} {ι : Type*} [Fintype ι]
    (hks : k + 1 ≤ s) (C : Set (ι → ZMod (2 ^ s))) :
    homogeneousMinWeight 2 (s - k) (iteratedModularGray s k '' C) =
      homogeneousMinWeight 2 s C := by
  rw [homogeneousMinWeight_def, homogeneousMinWeight_def]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne, hd⟩
    exact ⟨x, hx, fun h ↦ hne (by simp [h]),
      (homogeneousWeight_iteratedModularGray hks x).symm.trans hd⟩
  · rintro ⟨x, hx, hx0, hd⟩
    exact ⟨iteratedModularGray s k x, Set.mem_image_of_mem _ hx,
      fun h0 ↦ hx0 (iteratedModularGray_injective hks
        (h0.trans (iteratedModularGray_zero s k).symm)),
      (homogeneousWeight_iteratedModularGray hks x).trans hd⟩

/-- For an additive code `C` over `ZMod (2 ^ s)` (`k + 1 ≤ s`), the minimum pairwise homogeneous
distance of `iteratedModularGray s k '' C` equals `homogeneousMinWeight 2 s C`. -/
theorem homogeneousMinWeight_image_iteratedModularGray_addSubgroup {s k : ℕ} {ι : Type*}
    [Fintype ι] (hks : k + 1 ≤ s) (C : AddSubgroup (ι → ZMod (2 ^ s))) :
    sInf {d | ∃ u ∈ iteratedModularGray s k '' (C : Set (ι → ZMod (2 ^ s))),
        ∃ v ∈ iteratedModularGray s k '' (C : Set (ι → ZMod (2 ^ s))),
          u ≠ v ∧ homogeneousDist 2 (s - k) u v = d} =
      homogeneousMinWeight 2 s (C : Set (ι → ZMod (2 ^ s))) := by
  rw [homogeneousMinWeight_eq_sInf_homogeneousDist]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
    exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg _ h),
      (homogeneousDist_iteratedModularGray hks x y).symm.trans hd⟩
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    exact ⟨iteratedModularGray s k x, Set.mem_image_of_mem _ hx,
      iteratedModularGray s k y, Set.mem_image_of_mem _ hy,
      (iteratedModularGray_injective hks).ne hxy,
      (homogeneousDist_iteratedModularGray hks x y).trans hd⟩

/-- Length-multiplying `k`-fold modular Gray map sending `(Fin n → ZMod (2 ^ s))` to
`(Fin (2 ^ k * n) → ZMod (2 ^ (s - k)))` by iterating `modularGrayFin`. -/
def iteratedModularGrayFin (s : ℕ) :
    ∀ (k : ℕ) {n : ℕ}, (Fin n → ZMod (2 ^ s)) → (Fin (2 ^ k * n) → ZMod (2 ^ (s - k)))
  | 0, n, x => x ∘ finCongr (one_mul n)
  | k + 1, n, x =>
      modularGrayFin (s - k) (iteratedModularGrayFin s k x) ∘
        finCongr (by rw [pow_succ']; ring : 2 ^ (k + 1) * n = 2 * (2 ^ k * n))

@[simp]
theorem iteratedModularGrayFin_zero (s : ℕ) :
    ∀ (k : ℕ) {n : ℕ}, iteratedModularGrayFin s k (0 : Fin n → ZMod (2 ^ s)) = 0
  | 0, _ => by ext; rfl
  | k + 1, n => by
      ext i
      change modularGrayFin (s - k) (iteratedModularGrayFin s k (0 : Fin n → ZMod (2 ^ s))) _ = 0
      rw [iteratedModularGrayFin_zero s k, modularGrayFin_zero]
      rfl

/-- For `k + 1 ≤ s`, `iteratedModularGrayFin s k` is an isometry for `homogeneousDist`. -/
theorem homogeneousDist_iteratedModularGrayFin {s : ℕ} :
    ∀ {k n : ℕ} (_ : k + 1 ≤ s) (x y : Fin n → ZMod (2 ^ s)),
      homogeneousDist 2 (s - k) (iteratedModularGrayFin s k x) (iteratedModularGrayFin s k y) =
        homogeneousDist 2 s x y
  | 0, n, _, x, y => by
      simp only [homogeneousDist_def, homogeneousWeight_def, Pi.sub_apply, iteratedModularGrayFin,
        Function.comp_apply]
      exact Fintype.sum_equiv (finCongr (one_mul n)) _ _ fun _ ↦ rfl
  | k + 1, n, hks, x, y => by
      have hs2 : 2 ≤ s - k := by omega
      have hreidx :
          homogeneousDist 2 (s - (k + 1))
              (iteratedModularGrayFin s (k + 1) x) (iteratedModularGrayFin s (k + 1) y) =
            homogeneousDist 2 ((s - k) - 1)
              (modularGrayFin (s - k) (iteratedModularGrayFin s k x))
              (modularGrayFin (s - k) (iteratedModularGrayFin s k y)) := by
        simp only [homogeneousDist_def, homogeneousWeight_def, Pi.sub_apply,
          iteratedModularGrayFin, Function.comp_apply]
        exact Fintype.sum_equiv
          (finCongr (by rw [pow_succ']; ring : 2 ^ (k + 1) * n = 2 * (2 ^ k * n))) _ _ fun _ ↦ rfl
      rw [hreidx, homogeneousDist_modularGrayFin hs2]
      exact homogeneousDist_iteratedModularGrayFin (by omega) x y

/-- For `k + 1 ≤ s`, `iteratedModularGrayFin s k` preserves `homogeneousWeight`. -/
theorem homogeneousWeight_iteratedModularGrayFin {s k n : ℕ} (hks : k + 1 ≤ s)
    (x : Fin n → ZMod (2 ^ s)) :
    homogeneousWeight 2 (s - k) (iteratedModularGrayFin s k x) = homogeneousWeight 2 s x := by
  simpa only [← homogeneousDist_zero_right, iteratedModularGrayFin_zero] using
    homogeneousDist_iteratedModularGrayFin hks x 0

/-- For `k + 1 ≤ s`, `iteratedModularGrayFin s k` is injective. -/
theorem iteratedModularGrayFin_injective {s k n : ℕ} (hks : k + 1 ≤ s) :
    Function.Injective (iteratedModularGrayFin s k (n := n)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x y hxy
  have h0 : homogeneousDist 2 s x y = 0 := by
    rw [← homogeneousDist_iteratedModularGrayFin hks x y, hxy, homogeneousDist_self]
  exact homogeneousDist_eq_zero.mp h0

/-- For `k + 1 ≤ s`, `iteratedModularGrayFin s k` preserves code cardinality. -/
theorem natCard_image_iteratedModularGrayFin {s k n : ℕ} (hks : k + 1 ≤ s)
    (C : Set (Fin n → ZMod (2 ^ s))) :
    Nat.card (iteratedModularGrayFin s k '' C) = Nat.card C :=
  Nat.card_image_of_injective (iteratedModularGrayFin_injective hks) C

/-- For `k + 1 ≤ s`, `iteratedModularGrayFin s k` preserves minimum nonzero homogeneous weight. -/
theorem homogeneousMinWeight_image_iteratedModularGrayFin {s k n : ℕ} (hks : k + 1 ≤ s)
    (C : Set (Fin n → ZMod (2 ^ s))) :
    homogeneousMinWeight 2 (s - k) (iteratedModularGrayFin s k '' C) =
      homogeneousMinWeight 2 s C := by
  rw [homogeneousMinWeight_def, homogeneousMinWeight_def]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne, hd⟩
    exact ⟨x, hx, fun h ↦ hne (by simp [h]),
      (homogeneousWeight_iteratedModularGrayFin hks x).symm.trans hd⟩
  · rintro ⟨x, hx, hx0, hd⟩
    exact ⟨iteratedModularGrayFin s k x, Set.mem_image_of_mem _ hx,
      fun h0 ↦ hx0 (iteratedModularGrayFin_injective hks
        (h0.trans (iteratedModularGrayFin_zero s k).symm)),
      (homogeneousWeight_iteratedModularGrayFin hks x).trans hd⟩

end IteratedIsometry

/-! ### Quaternary specialization: the Tapia-Recillas and Vega Gray map (`k = s - 2`) -/

section TapiaRecillasVega

/-- Coordinatewise quaternary Gray map of Tapia-Recillas and Vega from `ZMod (2 ^ s)` to
`(Fin (s - 2) → ZMod 2) → ZMod 4`, sending `u` to
`u_0 + 2 * (u_{s-1} + ∑ r, u_{r+1} * y_r) ∈ ZMod 4`. -/
def tapiaRecillasVegaCoord (s : ℕ) (u : ZMod (2 ^ s)) : (Fin (s - 2) → ZMod 2) → ZMod 4 :=
  fun y ↦
    ((padicDigit 2 s u 0).val : ZMod 4) +
      2 * ((padicDigit 2 s u (s - 1) +
        ∑ r : Fin (s - 2), padicDigit 2 s u (1 + r.val) * y r).val : ZMod 4)

/-- Unfolds `tapiaRecillasVegaCoord s u`. -/
theorem tapiaRecillasVegaCoord_def (s : ℕ) (u : ZMod (2 ^ s)) :
    tapiaRecillasVegaCoord s u =
      fun y ↦
        ((padicDigit 2 s u 0).val : ZMod 4) +
          2 * ((padicDigit 2 s u (s - 1) +
            ∑ r : Fin (s - 2), padicDigit 2 s u (1 + r.val) * y r).val : ZMod 4) := (rfl)

@[simp]
theorem tapiaRecillasVegaCoord_apply (s : ℕ) (u : ZMod (2 ^ s)) (y : Fin (s - 2) → ZMod 2) :
    tapiaRecillasVegaCoord s u y =
      ((padicDigit 2 s u 0).val : ZMod 4) +
        2 * ((padicDigit 2 s u (s - 1) +
          ∑ r : Fin (s - 2), padicDigit 2 s u (1 + r.val) * y r).val : ZMod 4) := (rfl)

@[simp]
theorem tapiaRecillasVegaCoord_zero (s : ℕ) : tapiaRecillasVegaCoord s 0 = 0 := by
  ext y; simp

/-- For `2 ≤ s`, the `(s - 2)`-fold product of modular Gray maps `η^s_g ⋯ η^3_g` coincides with
`tapiaRecillasVegaCoord s`. -/
theorem iteratedModularGrayCoord_sub_two_eq_tapiaRecillasVegaCoord {s : ℕ} (hs : 2 ≤ s)
    (u : ZMod (2 ^ s)) (y : Fin (s - 2) → ZMod 2) :
    (ZMod.cast (iteratedModularGrayCoord s (s - 2) u
      (fun r ↦ ⟨(y r).val, ZMod.val_lt _⟩)) : ZMod 4) =
      tapiaRecillasVegaCoord s u y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set b : Fin (s - 2) → Fin 2 := fun r ↦ ⟨(y r).val, ZMod.val_lt _⟩
  set w : ZMod (2 ^ (s - (s - 2))) := iteratedModularGrayCoord s (s - 2) u b
  have hsub2 : s - (s - 2) = 2 := by omega
  have hsub1 : s - (s - 2) - 1 = 1 := by omega
  have hd0 : padicDigit 2 (s - (s - 2)) w 0 = padicDigit 2 s u 0 :=
    padicDigit_iteratedModularGrayCoord_of_lt (by omega) u b (by omega)
  have hd1 : padicDigit 2 (s - (s - 2)) w 1 =
      padicDigit 2 s u (s - 1) +
        ∑ r : Fin (s - 2), padicDigit 2 s u (1 + r.val) * y r := by
    have htop := padicDigit_iteratedModularGrayCoord_top (k := s - 2) (by omega) u b
    rw [hsub1] at htop
    rw [htop]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [b]
    rw [ZMod.natCast_zmod_val]
  have hw_val : w.val = (padicDigit 2 (s - (s - 2)) w 0).val +
      2 * (padicDigit 2 (s - (s - 2)) w 1).val := by
    have hsum := sum_fin_padicDigit_val_mul_pow (p := 2) (s := s - (s - 2)) w
    let e2 : Fin 2 ≃ Fin (s - (s - 2)) := finCongr hsub2.symm
    rw [← e2.sum_comp (fun i ↦ (padicDigit 2 (s - (s - 2)) w i.val).val * 2 ^ i.val)] at hsum
    rw [Fin.sum_univ_two] at hsum
    have he0 : (e2 0).val = 0 := rfl
    have he1 : (e2 1).val = 1 := rfl
    rw [he0, he1] at hsum
    linarith
  have hnz : NeZero (2 ^ (s - (s - 2))) := ⟨pow_ne_zero _ (by decide)⟩
  rw [ZMod.cast_eq_val, hw_val, hd0, hd1]
  push_cast
  rfl

/-- Coordinatewise word extension of the Tapia-Recillas and Vega quaternary Gray map. -/
def tapiaRecillasVega (s : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) :
    ι × (Fin (s - 2) → ZMod 2) → ZMod 4 :=
  fun ⟨i, y⟩ ↦ tapiaRecillasVegaCoord s (x i) y

@[simp]
theorem tapiaRecillasVega_apply (s : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) (i : ι)
    (y : Fin (s - 2) → ZMod 2) :
    tapiaRecillasVega s x (i, y) = tapiaRecillasVegaCoord s (x i) y := (rfl)

@[simp]
theorem tapiaRecillasVega_zero (s : ℕ) {ι : Type*} :
    tapiaRecillasVega s (0 : ι → ZMod (2 ^ s)) = 0 := by
  ext ⟨i, y⟩; simp

private lemma leeWeightCoord_cast_sub_eq_homogeneousWeightCoord {m : ℕ} (hm : m = 2)
    (w₁ w₂ : ZMod (2 ^ m)) :
    leeWeightCoord ((ZMod.cast w₁ : ZMod 4) - (ZMod.cast w₂ : ZMod 4)) =
      homogeneousWeightCoord 2 m (w₁ - w₂) := by
  subst hm
  have h1 : (ZMod.cast w₁ : ZMod 4) = w₁ := ZMod.cast_id _ w₁
  have h2 : (ZMod.cast w₂ : ZMod 4) = w₂ := ZMod.cast_id _ w₂
  rw [h1, h2, homogeneousWeightCoord_two_two]

/-- For `2 ≤ s`, `tapiaRecillasVegaCoord s` is an isometry from the homogeneous metric on
`ZMod (2 ^ s)` to the Lee metric on `(Fin (s - 2) → ZMod 2) → ZMod 4`. -/
theorem leeDist_tapiaRecillasVegaCoord {s : ℕ} (hs : 2 ≤ s) (u v : ZMod (2 ^ s)) :
    leeDist (tapiaRecillasVegaCoord s u) (tapiaRecillasVegaCoord s v) =
      homogeneousWeightCoord 2 s (u - v) := by
  rw [← homogeneousDist_iteratedModularGrayCoord (k := s - 2) (by omega) u v]
  let eBit : (Fin (s - 2) → ZMod 2) ≃ (Fin (s - 2) → Fin 2) :=
    Equiv.arrowCongr (Equiv.refl _)
      { toFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
        invFun := fun b ↦ (b.val : ZMod 2)
        left_inv := fun z ↦ ZMod.natCast_zmod_val z
        right_inv := fun b ↦ Fin.ext (ZMod.val_natCast_of_lt b.isLt) }
  simp only [leeDist_def, leeWeight_def, homogeneousDist_def, homogeneousWeight_def, Pi.sub_apply]
  rw [← eBit.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hu := iteratedModularGrayCoord_sub_two_eq_tapiaRecillasVegaCoord hs u y
  have hv := iteratedModularGrayCoord_sub_two_eq_tapiaRecillasVegaCoord hs v y
  rw [← hu, ← hv]
  exact leeWeightCoord_cast_sub_eq_homogeneousWeightCoord (by omega)
    (iteratedModularGrayCoord s (s - 2) u (eBit y))
    (iteratedModularGrayCoord s (s - 2) v (eBit y))

/-- For `2 ≤ s`, `tapiaRecillasVegaCoord s` carries homogeneous weight on `ZMod (2 ^ s)` to Lee
weight on `(Fin (s - 2) → ZMod 2) → ZMod 4`. -/
theorem leeWeight_tapiaRecillasVegaCoord {s : ℕ} (hs : 2 ≤ s) (u : ZMod (2 ^ s)) :
    leeWeight (tapiaRecillasVegaCoord s u) = homogeneousWeightCoord 2 s u := by
  simpa only [← leeDist_zero_right, tapiaRecillasVegaCoord_zero, sub_zero] using
    leeDist_tapiaRecillasVegaCoord hs u 0

/-- For `2 ≤ s`, `tapiaRecillasVega s` is an isometry from `homogeneousDist` on
`ι → ZMod (2 ^ s)` to `leeDist` on `ι × (Fin (s - 2) → ZMod 2) → ZMod 4`. -/
theorem leeDist_tapiaRecillasVega {s : ℕ} {ι : Type*} [Fintype ι] (hs : 2 ≤ s)
    (x y : ι → ZMod (2 ^ s)) :
    leeDist (tapiaRecillasVega s x) (tapiaRecillasVega s y) = homogeneousDist 2 s x y := by
  have hsplit : leeDist (tapiaRecillasVega s x) (tapiaRecillasVega s y) =
      ∑ i : ι, leeDist (tapiaRecillasVegaCoord s (x i)) (tapiaRecillasVegaCoord s (y i)) := by
    simp only [leeDist_def, leeWeight_def, Pi.sub_apply, tapiaRecillasVega]
    rw [Fintype.sum_prod_type]
  rw [hsplit, homogeneousDist_def, homogeneousWeight_def]
  exact Finset.sum_congr rfl fun i _ ↦ leeDist_tapiaRecillasVegaCoord hs (x i) (y i)

/-- For `2 ≤ s`, `tapiaRecillasVega s` is injective. -/
theorem tapiaRecillasVega_injective {s : ℕ} {ι : Type*} (hs : 2 ≤ s) :
    Function.Injective (tapiaRecillasVega s (ι := ι)) := by
  intro x y hxy; ext i
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 : homogeneousWeightCoord 2 s (x i - y i) = 0 := by
    rw [← leeDist_tapiaRecillasVegaCoord hs (x i) (y i),
      show tapiaRecillasVegaCoord s (x i) = tapiaRecillasVegaCoord s (y i) from
        funext fun z ↦ congrFun hxy (i, z),
      leeDist_self]
  exact sub_eq_zero.mp (homogeneousWeightCoord_eq_zero.mp h0)

/-- For any code `C` over `ZMod (2 ^ s)` (`2 ≤ s`), the minimum Lee weight of its
Tapia-Recillas–Vega quaternary image equals `homogeneousMinWeight 2 s C`. -/
theorem leeMinWeight_image_tapiaRecillasVega {s : ℕ} {ι : Type*} [Fintype ι] (hs : 2 ≤ s)
    (C : Set (ι → ZMod (2 ^ s))) :
    leeMinWeight (tapiaRecillasVega s '' C) = homogeneousMinWeight 2 s C := by
  rw [leeMinWeight_def, homogeneousMinWeight_def]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne, hd⟩
    have hx0 : x ≠ 0 := fun h ↦ hne (by simp [h])
    have hwt : leeWeight (tapiaRecillasVega s x) = homogeneousWeight 2 s x := by
      simpa only [← leeDist_zero_right, tapiaRecillasVega_zero, homogeneousDist_zero_right] using
        leeDist_tapiaRecillasVega hs x 0
    exact ⟨x, hx, hx0, hwt.symm.trans hd⟩
  · rintro ⟨x, hx, hx0, hd⟩
    have hwt : leeWeight (tapiaRecillasVega s x) = homogeneousWeight 2 s x := by
      simpa only [← leeDist_zero_right, tapiaRecillasVega_zero, homogeneousDist_zero_right] using
        leeDist_tapiaRecillasVega hs x 0
    exact ⟨tapiaRecillasVega s x, Set.mem_image_of_mem _ hx,
      fun h0 ↦ hx0 (tapiaRecillasVega_injective hs (h0.trans (tapiaRecillasVega_zero s).symm)),
      hwt.trans hd⟩

end TapiaRecillasVega

/-! ### Factorization of Carlet's generalized Gray map as `(s - 1)` modular Gray maps -/

section CarletFactorization

/-- Direct `(s - 1)`-fold product
`η^s_g η^{s-1}_g ⋯ η^2_g : ZMod (2 ^ s) → (Fin (s - 1) → ZMod 2) → ZMod 2`, applying
`modularGrayCoord s` first and recursing down to `ZMod 2`. -/
def modularGrayProductCoord : ∀ s : ℕ, ZMod (2 ^ s) → (Fin (s - 1) → ZMod 2) → ZMod 2
  | 0, _, _ => 0
  | 1, u, _ => u
  | t + 2, u, y =>
      modularGrayProductCoord (t + 1)
        (modularGrayCoord (t + 2) u ⟨(y (Fin.last t)).val, ZMod.val_lt _⟩)
        (fun i : Fin t ↦ y i.castSucc)

@[simp]
theorem modularGrayProductCoord_one (u : ZMod (2 ^ 1)) (y : Fin 0 → ZMod 2) :
    modularGrayProductCoord 1 u y = u := (rfl)

@[simp]
theorem modularGrayProductCoord_add_two (t : ℕ) (u : ZMod (2 ^ (t + 2)))
    (y : Fin (t + 1) → ZMod 2) :
    modularGrayProductCoord (t + 2) u y =
      modularGrayProductCoord (t + 1)
        (modularGrayCoord (t + 2) u ⟨(y (Fin.last t)).val, ZMod.val_lt _⟩)
        (fun i : Fin t ↦ y i.castSucc) := (rfl)

/-- Coordinatewise word extension of the `(s - 1)`-fold modular Gray product. -/
def modularGrayProduct (s : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) :
    ι × (Fin (s - 1) → ZMod 2) → ZMod 2 :=
  fun ⟨i, y⟩ ↦ modularGrayProductCoord s (x i) y

@[simp]
theorem modularGrayProduct_apply (s : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) (i : ι)
    (y : Fin (s - 1) → ZMod 2) :
    modularGrayProduct s x (i, y) = modularGrayProductCoord s (x i) y := (rfl)

/-- Carlet's binary generalized Gray map `carletGrayCoord 2 s` equals the `(s - 1)`-fold product
`modularGrayProductCoord s` of modular Gray maps for every `1 ≤ s`. -/
theorem modularGrayProductCoord_eq_carletGrayCoord :
    ∀ {s : ℕ} (_ : 1 ≤ s), modularGrayProductCoord s = carletGrayCoord 2 s
  | 1, _ => by
      ext u y
      rw [modularGrayProductCoord_one, carletGrayCoord_apply]
      change u = padicDigit 2 1 u 0 + ∑ i : Fin 0, padicDigit 2 1 u i.val * y i
      rw [Fin.sum_univ_zero, add_zero, padicDigit_def, pow_zero, Nat.div_one]
      exact (ZMod.natCast_zmod_val u).symm
  | t + 2, _ => by
      ext u y
      rw [modularGrayProductCoord_add_two,
        modularGrayProductCoord_eq_carletGrayCoord (Nat.le_add_left 1 t)]
      exact carletGrayCoord_modularGrayCoord (by omega : 2 ≤ t + 2) u y

/-- Coordinatewise word version of Carlet factorization: for `1 ≤ s`, `modularGrayProduct s`
coincides with `carletGray 2 s`. -/
theorem modularGrayProduct_eq_carletGray {s : ℕ} {ι : Type*} (hs : 1 ≤ s) :
    modularGrayProduct s (ι := ι) = carletGray 2 s := by
  ext x ⟨i, y⟩
  simp [modularGrayProductCoord_eq_carletGrayCoord hs]

/-- Direct identification of `iteratedModularGrayCoord s (s - 1)` with `carletGrayCoord 2 s` for
`1 ≤ s`. -/
theorem iteratedModularGrayCoord_sub_one_eq_carletGrayCoord {s : ℕ} (hs : 1 ≤ s)
    (u : ZMod (2 ^ s)) (y : Fin (s - 1) → ZMod 2) :
    (ZMod.cast (iteratedModularGrayCoord s (s - 1) u
      (fun r ↦ ⟨(y r).val, ZMod.val_lt _⟩)) : ZMod 2) =
      carletGrayCoord 2 s u y := by
  set b : Fin (s - 1) → Fin 2 := fun r ↦ ⟨(y r).val, ZMod.val_lt _⟩
  set w : ZMod (2 ^ (s - (s - 1))) := iteratedModularGrayCoord s (s - 1) u b
  have hsub1 : s - (s - 1) = 1 := by omega
  have hsub0 : s - (s - 1) - 1 = 0 := by omega
  have hnz : NeZero (2 ^ (s - (s - 1))) := ⟨pow_ne_zero _ (by decide)⟩
  have htop := padicDigit_iteratedModularGrayCoord_top (k := s - 1) (by omega) u b
  rw [hsub0] at htop
  have hw_cast : (ZMod.cast w : ZMod 2) = padicDigit 2 (s - (s - 1)) w 0 := by
    rw [ZMod.cast_eq_val, padicDigit_def, pow_zero, Nat.div_one]
  rw [hw_cast, htop, carletGrayCoord_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp [b]
  rw [zero_add, ZMod.natCast_zmod_val]

end CarletFactorization

end Papers.arxiv_2210_16165
