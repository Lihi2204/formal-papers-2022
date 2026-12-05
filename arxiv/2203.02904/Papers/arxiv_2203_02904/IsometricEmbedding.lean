module

/- Source paper attribution (adapted work):
Title: Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class
Authors: Alexander O. Ivanov, Alexey A. Tuzhilin
Source: arXiv:2203.02904 (v1), https://arxiv.org/abs/2203.02904
Copyright: Copyright (c) 2022 Alexander O. Ivanov, Alexey A. Tuzhilin
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2203_02904.LocalIsometry

/-!
# Isometric Embeddings of Bounded Metric Spaces into the Gromov–Hausdorff Class

This module formalizes Section 4 ( and ) of Ivanov and
Tuzhilin (`arXiv:2203.02904v1`):

1. **Kuratowski isometric embedding**:
   For an enumeration $\eta : I \simeq X$ of a pseudometric space $X$, the Kuratowski map
   `kuratowskiFun η : X → (I → ℝ)`, $f(x)_i = \mathrm{dist}(x, \eta(i))$, satisfies
   $\sup_{i \in I} |f(x)_i - f(y)_i| = \mathrm{dist}(x, y)$.
   Transporting along a bijection $e : I^{(2)} \simeq I$ (for infinite $I$) or an injection
   $\iota : \mathrm{Fin}\,n \hookrightarrow J^{(2)}$ (for finite $n \ge 3$) with factor $2$ yields
   isometric embeddings `kuratowskiPairVec` and `kuratowskiFinPairVec` into `PairSpace`.
2. **Isometric embedding into $\mathcal{GH}_{[n]} \subseteq \mathcal{GH}_n$ and $\mathcal{B}$**:
   Every nonempty bounded metric space $X$ of cardinality $n$ embeds isometrically into
   `GHCard.{u} (#X)` ($\mathcal{GH}_{[n]}$), `GHLe.{u} (#X)` ($\mathcal{GH}_n$),
   `BoundedGHCard.{u} (#X)` ($\mathcal{B}_{[n]}$), and `BoundedGHCloud.{u}` ($\mathcal{B}$).
   The infinite-$n$ case follows the paper's construction directly via rescaled `ShramovSpace`,
   translated Kuratowski image in $U_\varepsilon(w) \cap C_n$, and Theorem 2
   (`edist_coneProj_eq_of_edist_lt`); the finite-$n$ case is also proved completely under standard
   Lean axioms via `FiniteGenericSpace` ($n \ge 3$) and explicit two-point/one-point families
   ($n = 1, 2$).

## Main declarations

- `kuratowskiFun`, `iSup_edist_kuratowskiFun_eq`, `kuratowskiPairVec`,
  `edist_kuratowskiPairVec_eq`, `isometry_kuratowskiPairVec`,
  `edist_kuratowskiPairVec_zero_le_of_boundedSpace`, `kuratowskiFinPairVec`,
  `edist_kuratowskiFinPairVec_eq`: Kuratowski isometric embeddings.
- `exists_isometry_to_ghCard_of_infinite`, `exists_isometry_to_ghCard_of_finite`,
  `exists_isometry_to_ghCard`, `exists_isometry_to_ghLe`,
  `exists_isometry_to_boundedGHCard`, `exists_isometry_to_boundedGHCloud`:
  universality of $\mathcal{GH}$ and $\mathcal{B}$ for bounded metric spaces.

## Source correspondence

- : `kuratowskiFun`, `iSup_edist_kuratowskiFun_eq`, `kuratowskiPairVec`,
  `edist_kuratowskiPairVec_eq`, `isometry_kuratowskiPairVec`.
- : `exists_isometry_to_ghCard_of_infinite`,
  `exists_isometry_to_ghCard_of_finite`, `exists_isometry_to_ghCard`,
  `exists_isometry_to_ghLe`, `exists_isometry_to_boundedGHCard`,
  `exists_isometry_to_boundedGHCloud`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_02904

@[expose] public section
noncomputable section

open Metric GromovHausdorff Sym2 SimpleGraph

open scoped ENNReal NNReal Cardinal

universe u v

/-! ### Lemma 18: Kuratowski Isometric Embedding -/

section Kuratowski

/-- The Kuratowski map $f : X \to (I \to \mathbb{R})$ associated to an enumeration
$\eta : I \simeq X$, defined by $f(x)_i = \mathrm{dist}(x, \eta(i))$. -/
def kuratowskiFun {I : Type u} {X : Type v} [PseudoMetricSpace X] (η : I ≃ X) (x : X) : I → ℝ :=
  fun i ↦ dist x (η i)

/-- Equational unfolding of `kuratowskiFun`. -/
theorem kuratowskiFun_def {I : Type u} {X : Type v} [PseudoMetricSpace X] (η : I ≃ X) (x : X) :
    kuratowskiFun η x = fun i ↦ dist x (η i) := rfl

@[simp, grind =] theorem kuratowskiFun_apply {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (η : I ≃ X) (x : X) (i : I) : kuratowskiFun η x i = dist x (η i) := rfl

/-- Kuratowski's lemma: with respect to the supremum distance on
$I \to \mathbb{R}$, `kuratowskiFun η` preserves extended distances between all points of $X$. -/
theorem iSup_edist_kuratowskiFun_eq {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (η : I ≃ X) (x y : X) :
    (⨆ i : I, edist (kuratowskiFun η x i) (kuratowskiFun η y i)) = edist x y := by
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · rw [kuratowskiFun_apply, kuratowskiFun_apply, edist_dist, Real.dist_eq, edist_dist]
    exact ENNReal.ofReal_le_ofReal (abs_dist_sub_le x y (η i))
  · refine le_trans ?_ (le_iSup (fun i ↦ edist (kuratowskiFun η x i) (kuratowskiFun η y i))
      (η.symm x))
    rw [kuratowskiFun_apply, kuratowskiFun_apply, Equiv.apply_symm_apply, dist_self,
      edist_dist x y, edist_dist 0 (dist y x)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, dist_comm x y]

/-- Transport of the Kuratowski map into `PairSpace I` along a bijection $e : I^{(2)} \simeq I$,
scaled by $2$ so that the half-sup metric on `PairSpace I` recovers `edist x y` exactly. -/
def kuratowskiPairVec {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (e : OffDiagSym2 I ≃ I) (η : I ≃ X) (x : X) : PairSpace I :=
  ⟨fun p ↦ 2 * dist x (η (e p))⟩

@[simp, grind =] theorem kuratowskiPairVec_apply {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (e : OffDiagSym2 I ≃ I) (η : I ≃ X) (x : X) (p : OffDiagSym2 I) :
    kuratowskiPairVec e η x p = 2 * dist x (η (e p)) := rfl

/-- Every coordinate of `kuratowskiPairVec e η x` is nonnegative. -/
theorem kuratowskiPairVec_nonneg {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (e : OffDiagSym2 I ≃ I) (η : I ≃ X) (x : X) (p : OffDiagSym2 I) :
    0 ≤ kuratowskiPairVec e η x p := by
  simp only [kuratowskiPairVec_apply]
  positivity

/-- `kuratowskiPairVec e η : X → PairSpace I` preserves extended distances. -/
theorem edist_kuratowskiPairVec_eq {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (e : OffDiagSym2 I ≃ I) (η : I ≃ X) (x y : X) :
    edist (kuratowskiPairVec e η x) (kuratowskiPairVec e η y) = edist x y := by
  have h2 : 2 * edist (kuratowskiPairVec e η x) (kuratowskiPairVec e η y) = 2 * edist x y := by
    rw [PairSpace.two_mul_edist, PairSpace.esupNorm_def]
    have hterm : ∀ p : OffDiagSym2 I,
        ENNReal.ofReal |(kuratowskiPairVec e η x - kuratowskiPairVec e η y) p| =
          2 * edist (kuratowskiFun η x (e p)) (kuratowskiFun η y (e p)) := by
      intro p
      rw [PairSpace.sub_apply, kuratowskiPairVec_apply, kuratowskiPairVec_apply, ← mul_sub,
        abs_mul, abs_of_nonneg zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        edist_dist, Real.dist_eq, kuratowskiFun_apply, kuratowskiFun_apply]
    simp_rw [hterm]
    rw [← ENNReal.mul_iSup,
      e.iSup_comp (g := fun i ↦ edist (kuratowskiFun η x i) (kuratowskiFun η y i)),
      iSup_edist_kuratowskiFun_eq]
  calc
    edist (kuratowskiPairVec e η x) (kuratowskiPairVec e η y)
      = (edist (kuratowskiPairVec e η x) (kuratowskiPairVec e η y) * 2) / 2 :=
          (ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top).symm
    _ = (2 * edist (kuratowskiPairVec e η x) (kuratowskiPairVec e η y)) / 2 := by rw [mul_comm]
    _ = (2 * edist x y) / 2 := by rw [h2]
    _ = (edist x y * 2) / 2 := by rw [mul_comm]
    _ = edist x y := ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top

/-- `kuratowskiPairVec e η : X → PairSpace I` is an `Isometry`. -/
theorem isometry_kuratowskiPairVec {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (e : OffDiagSym2 I ≃ I) (η : I ≃ X) : Isometry (kuratowskiPairVec e η) :=
  fun x y ↦ edist_kuratowskiPairVec_eq e η x y

/-- On a bounded pseudometric space `X`, `kuratowskiPairVec e η x` has distance at most
`diam (Set.univ : Set X)` from `0` in `PairSpace I`. -/
theorem edist_kuratowskiPairVec_zero_le_of_boundedSpace {I : Type u} {X : Type v}
    [PseudoMetricSpace X] [BoundedSpace X] (e : OffDiagSym2 I ≃ I) (η : I ≃ X) (x : X) :
    edist (kuratowskiPairVec e η x) 0 ≤ ENNReal.ofReal (diam (Set.univ : Set X)) := by
  have h2 : 2 * edist (kuratowskiPairVec e η x) 0 ≤
      ENNReal.ofReal (2 * diam (Set.univ : Set X)) := by
    rw [PairSpace.two_mul_edist, PairSpace.esupNorm_def]
    refine iSup_le fun p ↦ ?_
    rw [PairSpace.sub_apply, PairSpace.zero_apply, sub_zero, kuratowskiPairVec_apply,
      abs_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial) zero_le_two)
  calc
    edist (kuratowskiPairVec e η x) 0
      = (2 * edist (kuratowskiPairVec e η x) 0) / 2 := by
          rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ ENNReal.ofReal (2 * diam (Set.univ : Set X)) / 2 := ENNReal.div_le_div_right h2 2
    _ = ENNReal.ofReal (diam (Set.univ : Set X)) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
            ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- Finite-dimensional Kuratowski embedding into `PairSpace J` along an injection
$\iota : \mathrm{Fin}\,n \hookrightarrow J^{(2)}$, padded by $0$ outside $\mathrm{range}(\iota)$. -/
def kuratowskiFinPairVec {n : ℕ} {J : Type u} {X : Type v} [PseudoMetricSpace X]
    (ι : Fin n ↪ OffDiagSym2 J) (η : Fin n ≃ X) (x : X) : PairSpace J :=
  ⟨fun p ↦ by
    classical
    exact if h : ∃ i : Fin n, ι i = p then 2 * dist x (η h.choose) else 0⟩

theorem kuratowskiFinPairVec_apply_of_mem {n : ℕ} {J : Type u} {X : Type v} [PseudoMetricSpace X]
    (ι : Fin n ↪ OffDiagSym2 J) (η : Fin n ≃ X) (x : X) (i : Fin n) :
    kuratowskiFinPairVec ι η x (ι i) = 2 * dist x (η i) := by
  classical
  change (if h : ∃ j : Fin n, ι j = ι i then 2 * dist x (η h.choose) else 0) = 2 * dist x (η i)
  split_ifs with h
  · have huniq : h.choose = i := ι.injective h.choose_spec
    rw [huniq]
  · exact False.elim (h ⟨i, rfl⟩)

theorem kuratowskiFinPairVec_apply_of_notMem {n : ℕ} {J : Type u} {X : Type v}
    [PseudoMetricSpace X] (ι : Fin n ↪ OffDiagSym2 J) (η : Fin n ≃ X) (x : X)
    {p : OffDiagSym2 J} (hp : p ∉ Set.range ι) : kuratowskiFinPairVec ι η x p = 0 := by
  classical
  change (if h : ∃ i : Fin n, ι i = p then 2 * dist x (η h.choose) else 0) = 0
  split_ifs with h
  · exact False.elim (hp h)
  · rfl

theorem kuratowskiFinPairVec_nonneg {n : ℕ} {J : Type u} {X : Type v} [PseudoMetricSpace X]
    (ι : Fin n ↪ OffDiagSym2 J) (η : Fin n ≃ X) (x : X) (p : OffDiagSym2 J) :
    0 ≤ kuratowskiFinPairVec ι η x p := by
  classical
  change 0 ≤ if h : ∃ i : Fin n, ι i = p then 2 * dist x (η h.choose) else 0
  split_ifs
  · positivity
  · exact le_rfl

/-- `kuratowskiFinPairVec ι η : X → PairSpace J` preserves extended distances. -/
theorem edist_kuratowskiFinPairVec_eq {n : ℕ} {J : Type u} {X : Type v} [PseudoMetricSpace X]
    (ι : Fin n ↪ OffDiagSym2 J) (η : Fin n ≃ X) (x y : X) :
    edist (kuratowskiFinPairVec ι η x) (kuratowskiFinPairVec ι η y) = edist x y := by
  have h2 : 2 * edist (kuratowskiFinPairVec ι η x) (kuratowskiFinPairVec ι η y) =
      2 * edist x y := by
    rw [PairSpace.two_mul_edist, PairSpace.esupNorm_def]
    refine le_antisymm (iSup_le fun p ↦ ?_) ?_
    · rw [PairSpace.sub_apply]
      by_cases hp : ∃ i : Fin n, ι i = p
      · rcases hp with ⟨i, rfl⟩
        rw [kuratowskiFinPairVec_apply_of_mem, kuratowskiFinPairVec_apply_of_mem, ← mul_sub,
          abs_mul, abs_of_nonneg zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          edist_dist]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (abs_dist_sub_le x y (η i)))
          bot_le
      · rw [kuratowskiFinPairVec_apply_of_notMem ι η x hp,
          kuratowskiFinPairVec_apply_of_notMem ι η y hp]
        simp
    · have hi := iSup_edist_kuratowskiFun_eq η x y
      rw [← hi, ENNReal.mul_iSup]
      refine iSup_le fun i ↦ ?_
      let g : OffDiagSym2 J → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal |(kuratowskiFinPairVec ι η x - kuratowskiFinPairVec ι η y) p|
      refine le_trans ?_ (le_iSup g (ι i))
      dsimp only [g]
      rw [PairSpace.sub_apply, kuratowskiFinPairVec_apply_of_mem,
        kuratowskiFinPairVec_apply_of_mem, ← mul_sub, abs_mul, abs_of_nonneg zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, edist_dist, Real.dist_eq,
        kuratowskiFun_apply, kuratowskiFun_apply]
  calc
    edist (kuratowskiFinPairVec ι η x) (kuratowskiFinPairVec ι η y)
      = (edist (kuratowskiFinPairVec ι η x) (kuratowskiFinPairVec ι η y) * 2) / 2 :=
          (ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top).symm
    _ = (2 * edist (kuratowskiFinPairVec ι η x) (kuratowskiFinPairVec ι η y)) / 2 := by
          rw [mul_comm]
    _ = (2 * edist x y) / 2 := by rw [h2]
    _ = (edist x y * 2) / 2 := by rw [mul_comm]
    _ = edist x y := ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top

theorem edist_kuratowskiFinPairVec_zero_le_of_boundedSpace {n : ℕ} {J : Type u} {X : Type v}
    [PseudoMetricSpace X] [BoundedSpace X] (ι : Fin n ↪ OffDiagSym2 J) (η : Fin n ≃ X)
    (x : X) :
    edist (kuratowskiFinPairVec ι η x) 0 ≤ ENNReal.ofReal (diam (Set.univ : Set X)) := by
  have h2 : 2 * edist (kuratowskiFinPairVec ι η x) 0 ≤
      ENNReal.ofReal (2 * diam (Set.univ : Set X)) := by
    rw [PairSpace.two_mul_edist, PairSpace.esupNorm_def]
    refine iSup_le fun p ↦ ?_
    rw [PairSpace.sub_apply, PairSpace.zero_apply, sub_zero]
    by_cases hp : ∃ i : Fin n, ι i = p
    · rcases hp with ⟨i, rfl⟩
      rw [kuratowskiFinPairVec_apply_of_mem, abs_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial) zero_le_two)
    · rw [kuratowskiFinPairVec_apply_of_notMem ι η x hp]
      simp
  calc
    edist (kuratowskiFinPairVec ι η x) 0
      = (2 * edist (kuratowskiFinPairVec ι η x) 0) / 2 := by
          rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ ENNReal.ofReal (2 * diam (Set.univ : Set X)) / 2 := ENNReal.div_le_div_right h2 2
    _ = ENNReal.ofReal (diam (Set.univ : Set X)) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
            ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

end Kuratowski

/-! ### Helper Invariants for Scaled `ShramovSpace` and `FiniteGenericSpace` -/

section GenericModels

private lemma minSep_shramovSpace (X : Type u) [Infinite X] :
    minSep (ShramovSpace X (1 / 2 : ℝ) (by norm_num) (by norm_num)) = 1 := by
  rw [minSep_def, minESep_def]
  obtain ⟨a₀, b₀, hne₀, hd₀⟩ :=
    exists_ne_dist_eq_one_shramovSpace (X := X) (δ := (1 / 2 : ℝ))
      (hδ₀ := by norm_num) (hδ₁ := by norm_num)
  have heq : (⨅ (x : ShramovSpace X (1 / 2) (by norm_num) (by norm_num)) (x')
      (_ : x ≠ x'), edist x x') = 1 := by
    refine le_antisymm ?_ (le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hab ↦ ?_)
    · calc
        (⨅ (x : ShramovSpace X (1 / 2) (by norm_num) (by norm_num)) (x')
              (_ : x ≠ x'), edist x x')
          ≤ edist a₀ b₀ := iInf_le_of_le a₀ (iInf_le_of_le b₀ (iInf_le _ hne₀))
        _ = 1 := by rw [edist_dist, hd₀, ENNReal.ofReal_one]
    · rw [edist_dist, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (GraphOnePlusMetric.one_le_dist_of_ne hab)
  rw [heq, ENNReal.toReal_one]

private lemma minTriangleSlack_shramovSpace (X : Type u) [Infinite X] :
    minTriangleSlack (ShramovSpace X (1 / 2 : ℝ) (by norm_num) (by norm_num)) = 1 / 2 := by
  rw [minTriangleSlack_def, minETriangleSlack_def]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hslack := sInf_triangleSlack_shramovSpace (X := X) (δ := (1 / 2 : ℝ))
    (hδ₀ := by norm_num) (hδ₁ := by norm_num)
  obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, heq₀⟩ :=
    exists_triangleSlack_eq_one_sub_shramovSpace (X := X) (δ := (1 / 2 : ℝ))
      (hδ₀ := by norm_num) (hδ₁ := by norm_num)
  have hle : ENNReal.ofReal (1 / 2) ≤
      ⨅ (a : ShramovSpace X (1 / 2) (by norm_num) (by norm_num)) (b) (c)
        (_ : a ≠ b ∧ b ≠ c ∧ c ≠ a), ENNReal.ofReal (dist a b + dist b c - dist a c) := by
    refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun c ↦ le_iInf fun hne ↦ ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hcs : sInf {r : ℝ | ∃ x y z : ShramovSpace X (1 / 2) (by norm_num) (by norm_num),
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ r = dist x y + dist y z - dist x z} ≤
        dist a b + dist b c - dist a c := by
      refine csInf_le ⟨0, ?_⟩ ⟨a, b, c, hne.1, hne.2.1, hne.2.2, rfl⟩
      rintro r ⟨x, y, z, _, _, _, rfl⟩
      linarith [dist_triangle x y z]
    linarith [hslack, h1]
  have hge : (⨅ (a : ShramovSpace X (1 / 2) (by norm_num) (by norm_num)) (b) (c)
        (_ : a ≠ b ∧ b ≠ c ∧ c ≠ a), ENNReal.ofReal (dist a b + dist b c - dist a c)) ≤
      ENNReal.ofReal (1 / 2) := by
    calc
      (⨅ (a : ShramovSpace X (1 / 2) (by norm_num) (by norm_num)) (b) (c)
            (_ : a ≠ b ∧ b ≠ c ∧ c ≠ a), ENNReal.ofReal (dist a b + dist b c - dist a c))
        ≤ ENNReal.ofReal (dist a₀ b₀ + dist b₀ c₀ - dist a₀ c₀) :=
            iInf_le_of_le a₀ (iInf_le_of_le b₀ (iInf_le_of_le c₀ (iInf_le _ ⟨hab₀, hbc₀, hca₀⟩)))
      _ = ENNReal.ofReal (1 / 2) := by congr 1; linarith [heq₀, h1]
  rw [le_antisymm hge hle, ENNReal.toReal_ofReal (by norm_num)]

private lemma minEAsymm_shramovSpace (X : Type u) [Infinite X] :
    minEAsymm (ShramovSpace X (1 / 2 : ℝ) (by norm_num) (by norm_num)) =
      ENNReal.ofReal (1 / 2) := by
  simp only [minEAsymm_def, mapEDistortion_def]
  have hsub :
      (⨅ (f : ShramovSpace X (1 / 2) (by norm_num) (by norm_num) ≃ _)
        (_ : f ≠ Equiv.refl _),
        ⨆ (a) (b), edist (dist a b) (dist (f a) (f b))) =
      ⨅ f : {f : ShramovSpace X (1 / 2) (by norm_num) (by norm_num) ≃ _ //
          f ≠ Equiv.refl _},
        ⨆ (a) (b), edist (dist a b) (dist (f.1 a) (f.1 b)) :=
    le_antisymm (le_iInf fun f ↦ iInf₂_le f.1 f.2)
      (le_iInf fun f ↦ le_iInf fun hf ↦ iInf_le (fun g : {g // g ≠ Equiv.refl _} ↦
        ⨆ (a) (b), edist (dist a b) (dist (g.1 a) (g.1 b))) ⟨f, hf⟩)
  rw [hsub]
  exact iInf_edistortion_shramovSpace

private lemma succ_mod_eq_ite {n m : ℕ} (hm : m < n) :
    (m + 1) % n = if m + 1 < n then m + 1 else 0 := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : m + 1 = n := by omega
    rw [heq, Nat.mod_self]

/-- Explicit cycle-edge embedding `Fin n ↪ OffDiagSym2 (Fin n)` for `3 ≤ n`, sending `i` to
`{i, (i + 1) mod n}`. -/
private def finCycleEmbedding {n : ℕ} (hn : 3 ≤ n) : Fin n ↪ OffDiagSym2 (Fin n) where
  toFun i := ⟨s(i, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩), by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    rw [succ_mod_eq_ite i.isLt] at hv
    split_ifs at hv <;> omega⟩
  inj' i j hij := by
    have hset := Sym2.eq_iff.mp (congrArg Subtype.val hij)
    rcases hset with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only at hv1 hv2
      rw [succ_mod_eq_ite j.isLt] at hv1
      rw [succ_mod_eq_ite i.isLt] at hv2
      split_ifs at hv1 hv2 <;> omega

private def ulift_finiteGenericSpace_isometryEquiv (n : ℕ) :
    ULift.{u} (FiniteGenericSpace n) ≃ᵢ FiniteGenericSpace n where
  toEquiv := Equiv.ulift
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

private lemma one_le_minSep_finiteGenericSpace {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ minSep (FiniteGenericSpace n) := by
  have h3 : (3 : Cardinal.{0}) ≤ #(FiniteGenericSpace n) := by
    rw [Cardinal.mk_fintype, FiniteGenericSpace.card_eq]
    exact Nat.cast_le.mpr hn
  refine (le_minSep_iff (le_trans (by norm_num) h3)).mpr fun a b hab ↦ ?_
  exact (FiniteGenericSpace.one_lt_and_dist_le hab).1.le

private lemma three_div_four_le_minTriangleSlack_finiteGenericSpace {n : ℕ} (hn : 3 ≤ n) :
    3 / 4 ≤ minTriangleSlack (FiniteGenericSpace n) := by
  have h3 : (3 : Cardinal.{0}) ≤ #(FiniteGenericSpace n) := by
    rw [Cardinal.mk_fintype, FiniteGenericSpace.card_eq]
    exact Nat.cast_le.mpr hn
  refine (le_minTriangleSlack_iff h3).mpr fun a b c ⟨hab, hbc, _⟩ ↦ ?_
  exact FiniteGenericSpace.three_div_four_le_triangleSlack hab hbc

private lemma pos_minAsymm_finiteGenericSpace {n : ℕ} (hn : 3 ≤ n) :
    0 < minAsymm (FiniteGenericSpace n) := by
  have h3 : (3 : Cardinal.{0}) ≤ #(FiniteGenericSpace n) := by
    rw [Cardinal.mk_fintype, FiniteGenericSpace.card_eq]
    exact Nat.cast_le.mpr hn
  have he_pos : 0 < minEAsymm (FiniteGenericSpace n) := by
    simp only [minEAsymm_def, mapEDistortion_def]
    have hsub :
        (⨅ (f : FiniteGenericSpace n ≃ FiniteGenericSpace n) (_ : f ≠ Equiv.refl _),
          ⨆ (a) (b), edist (dist a b) (dist (f a) (f b))) =
        ⨅ f : {f : FiniteGenericSpace n ≃ FiniteGenericSpace n // f ≠ Equiv.refl _},
          ⨆ (a) (b), edist (dist a b) (dist (f.1 a) (f.1 b)) :=
      le_antisymm (le_iInf fun f ↦ iInf₂_le f.1 f.2)
        (le_iInf fun f ↦ le_iInf fun hf ↦ iInf_le (fun g : {g // g ≠ Equiv.refl _} ↦
          ⨆ (a) (b), edist (dist a b) (dist (g.1 a) (g.1 b))) ⟨f, hf⟩)
    rw [hsub]
    exact pos_iInf_edistortion_finiteGenericSpace hn
  exact (isTotallyAsymmetric_iff_minAsymm.mp ⟨h3, he_pos⟩).2

/-- Shared translation-plus-projection embedding step from an opaque generic model space `M`
and an isometric Kuratowski map `f : X → PairSpace I`. Keeping `M` and `I` as opaque type
parameters avoids `whnf` unfolding of scaled graph/generic spaces during typeclass synthesis. -/
private theorem exists_isometry_of_generic_model {X : Type u} [MetricSpace X]
    (I : Type u) [Nonempty I] (M : Type u) [MetricSpace M] [BoundedSpace M]
    (hI_card : #I = #X) (hM_card : #M = #X)
    (hM_disc : IsTotallyDiscrete M) (hM_asym : IsTotallyAsymmetric M)
    (η_M : I ≃ M) {ε : ℝ}
    (hε_sep : ε ≤ minSep M / 8)
    (hε_slack : 6 * ε ≤ minTriangleSlack M)
    (hε_asym : ENNReal.ofReal ε < minEAsymm M / 8)
    (f : X → PairSpace I) (hf_iso : Isometry f)
    (hf_nonneg : ∀ x p, 0 ≤ f x p)
    (hf_bdd : ∀ x : X, edist (f x) 0 < ENNReal.ofReal ε) :
    ∃ φ : X → GHCard.{u} (#X), Isometry φ ∧ ∀ x : X, (φ x).1 ∈ BoundedGHCard.{u} (#X) := by
  have : Nonempty M := ⟨η_M (Classical.arbitrary I)⟩
  obtain ⟨w, hw_val, hw_proj⟩ :
      ∃ w : distanceCone I, w.1 = distVec η_M ∧ coneProj hI_card w = toGHCard M hM_card :=
    ⟨⟨distVec η_M, distVec_mem_distanceCone η_M⟩, rfl, coneProj_distVec hI_card hM_card η_M⟩
  have hz_edist : ∀ x : X, edist (w.1 + f x) w.1 < ENNReal.ofReal ε := by
    intro x
    calc
      edist (w.1 + f x) w.1 = edist (w.1 + f x) (w.1 + 0) := by rw [add_zero]
      _ = edist (f x) 0 := PairSpace.edist_add_left w.1 (f x) 0
      _ < ENNReal.ofReal ε := hf_bdd x
  have hz_cone : ∀ x : X, w.1 + f x ∈ distanceCone I := by
    intro x
    refine ⟨fun p ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
    · rw [PairSpace.add_apply]
      exact add_pos_of_pos_of_nonneg (w.2.1 p) (hf_nonneg x p)
    · have hc_ij := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal (hz_edist x) hij
      have hc_jk := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal (hz_edist x) hjk
      have hc_ik := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal (hz_edist x) hik
      rw [hw_val, distVec_coord] at hc_ij hc_jk hc_ik
      have hslack : minTriangleSlack M ≤
          dist (η_M i) (η_M j) + dist (η_M j) (η_M k) - dist (η_M i) (η_M k) :=
        minTriangleSlack_le ⟨η_M.injective.ne hij, η_M.injective.ne hjk, η_M.injective.ne hik.symm⟩
      have hsub_ij := (abs_sub_lt_iff.mp hc_ij).2
      have hsub_jk := (abs_sub_lt_iff.mp hc_jk).2
      have hsub_ik := (abs_sub_lt_iff.mp hc_ik).1
      rw [← hw_val] at hsub_ij hsub_jk hsub_ik
      change w.1 ⟨s(i, j), hij⟩ + f x ⟨s(i, j), hij⟩ +
        (w.1 ⟨s(j, k), hjk⟩ + f x ⟨s(j, k), hjk⟩) ≥
        w.1 ⟨s(i, k), hik⟩ + f x ⟨s(i, k), hik⟩
      change dist (η_M i) (η_M j) - (w.1 ⟨s(i, j), hij⟩ + f x ⟨s(i, j), hij⟩) < 2 * ε at hsub_ij
      change dist (η_M j) (η_M k) - (w.1 ⟨s(j, k), hjk⟩ + f x ⟨s(j, k), hjk⟩) < 2 * ε at hsub_jk
      change w.1 ⟨s(i, k), hik⟩ + f x ⟨s(i, k), hik⟩ - dist (η_M i) (η_M k) < 2 * ε at hsub_ik
      linarith
  obtain ⟨z, hz_val⟩ : ∃ z : X → distanceCone I, ∀ x, (z x).1 = w.1 + f x :=
    ⟨fun x ↦ ⟨w.1 + f x, hz_cone x⟩, fun _ ↦ rfl⟩
  have hmem_bdd : ∀ x : X, (coneProj hI_card (z x)).1 ∈ BoundedGHCard.{u} (#X) := by
    intro x
    rw [← image_coneProj_boundedSubmodule hI_card]
    refine ⟨z x, ?_, rfl⟩
    change (z x).1 ∈ PairSpace.boundedSubmodule I
    rw [hz_val, PairSpace.mem_boundedSubmodule_iff, PairSpace.isBoundedVec_iff_edist_zero_lt_top]
    have hw_bdd : edist w.1 0 < ⊤ := by
      rw [hw_val]
      exact PairSpace.isBoundedVec_iff_edist_zero_lt_top.mp
        ((isBoundedVec_distVec_iff η_M).mpr inferInstance)
    exact (edist_triangle (w.1 + f x) w.1 0).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(hz_edist x).trans ENNReal.ofReal_lt_top, hw_bdd⟩)
  refine ⟨fun x ↦ coneProj hI_card (z x), fun x y ↦ ?_, hmem_bdd⟩
  have hzx : edist (z x).1 w.1 < ENNReal.ofReal ε := by rw [hz_val]; exact hz_edist x
  have hzy : edist (z y).1 w.1 < ENNReal.ofReal ε := by rw [hz_val]; exact hz_edist y
  rw [edist_coneProj_eq_of_edist_lt hI_card hM_card hM_disc hM_asym hw_proj
    hε_sep hε_asym hzx hzy, hz_val, hz_val]
  exact (PairSpace.edist_add_left w.1 (f x) (f y)).trans (hf_iso x y)

end GenericModels

/-! ### Theorem 3: Isometric Embeddings into $\mathcal{GH}$ and $\mathcal{B}$
-/

section MainEmbedding

/-- Infinite-cardinality case of Theorem 3: every infinite bounded metric
space `X` embeds isometrically into `GHCard.{u} (#X)` (landing inside `BoundedGHCard.{u} (#X)`)
via rescaled `ShramovSpace`, translated Kuratowski embedding, and `edist_coneProj_eq_of_edist_lt`.
-/
theorem exists_isometry_to_ghCard_and_bounded_of_infinite (X : Type u) [MetricSpace X]
    [BoundedSpace X] [Infinite X] :
    ∃ φ : X → GHCard.{u} (#X), Isometry φ ∧ ∀ x : X, (φ x).1 ∈ BoundedGHCard.{u} (#X) := by
  let d := diam (Set.univ : Set X)
  have hd : 0 ≤ d := diam_nonneg
  let c : ℝ≥0 := ⟨16 * d + 1, by positivity⟩
  have hc_val : (c : ℝ) = 16 * d + 1 := rfl
  have hc_ne : c ≠ 0 := NNReal.coe_ne_zero.mp (by linarith)
  have : NeZero c := ⟨hc_ne⟩
  let S₀ := ShramovSpace X (1 / 2 : ℝ) (by norm_num) (by norm_num)
  let M := ScaledMetric c S₀
  have hM_card : #M = #X :=
    (ScaledMetric.equivVal c S₀).cardinal_eq.trans (cardinalMk_shramovSpace X (1 / 2) _ _)
  have hM_sep : minSep M = 16 * d + 1 := by
    rw [minSep_scaledMetric hc_ne, minSep_shramovSpace, hc_val, mul_one]
  have hM_slack : minTriangleSlack M = (16 * d + 1) * (1 / 2) := by
    rw [minTriangleSlack_scaledMetric hc_ne, minTriangleSlack_shramovSpace, hc_val]
  have hM_asym : minEAsymm M = ENNReal.ofReal ((16 * d + 1) * (1 / 2)) := by
    rw [minEAsymm_scaledMetric hc_ne, minEAsymm_shramovSpace,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), hc_val]
  have h3_X : (3 : Cardinal.{u}) ≤ #X := le_of_lt (Cardinal.natCast_lt_aleph0.trans_le
    (Cardinal.aleph0_le_mk X))
  have h3_M : (3 : Cardinal.{u}) ≤ #M := hM_card ▸ h3_X
  have hM_disc : IsTotallyDiscrete M :=
    isTotallyDiscrete_iff_minSep.mpr ⟨h3_M, by linarith⟩
  have hM_asym_pred : IsTotallyAsymmetric M :=
    ⟨h3_M, by rw [hM_asym]; exact ENNReal.ofReal_pos.mpr (by linarith)⟩
  let η_M : X ≃ M :=
    (nonempty_equiv_shramovSpace X (1 / 2) (by norm_num) (by norm_num)).some.symm.trans
      (ScaledMetric.equivVal c S₀).symm
  let ε : ℝ := d + 1 / 32
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_sep : ε ≤ minSep M / 8 := by rw [hM_sep]; dsimp [ε]; linarith
  have hε_slack : 6 * ε ≤ minTriangleSlack M := by rw [hM_slack]; dsimp [ε]; linarith
  have hε_asym : ENNReal.ofReal ε < minEAsymm M / 8 := by
    rw [hM_asym, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp [ε]; linarith)
  let e : OffDiagSym2 X ≃ X := (nonempty_equiv_offDiagSym2_of_infinite (I := X)).some
  let f : X → PairSpace X := kuratowskiPairVec e (Equiv.refl X)
  exact exists_isometry_of_generic_model X M rfl hM_card hM_disc hM_asym_pred η_M
    hε_sep hε_slack hε_asym f (isometry_kuratowskiPairVec e (Equiv.refl X))
    (kuratowskiPairVec_nonneg e (Equiv.refl X)) fun x ↦
      (edist_kuratowskiPairVec_zero_le_of_boundedSpace e (Equiv.refl X) x).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (by dsimp [ε]; linarith))

/-- Infinite-cardinality case of Theorem 3. -/
theorem exists_isometry_to_ghCard_of_infinite (X : Type u) [MetricSpace X] [BoundedSpace X]
    [Infinite X] :
    ∃ φ : X → GHCard.{u} (#X), Isometry φ :=
  let ⟨φ, hφ, _⟩ := exists_isometry_to_ghCard_and_bounded_of_infinite X
  ⟨φ, hφ⟩

/-- Finite-cardinality case of Theorem 3: every nonempty finite metric space
`X` embeds isometrically into `GHCard.{u} (#X)`. -/
theorem exists_isometry_to_ghCard_of_finite (X : Type u) [MetricSpace X] [Nonempty X] [Finite X] :
    ∃ φ : X → GHCard.{u} (#X), Isometry φ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  set n := Fintype.card X
  have hn_pos : 1 ≤ n := Fintype.card_pos
  by_cases hn1 : n = 1
  · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun _ ↦ toGHCard X rfl, fun x y ↦ ?_⟩
    obtain rfl : x = y := Subsingleton.elim x y
    simp
  by_cases hn2 : n = 2
  · obtain ⟨x₀, x₁, hx01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    have huniv : ∀ x : X, x = x₀ ∨ x = x₁ := by
      intro x
      by_contra hx
      push Not at hx
      have hle : ({x, x₀, x₁} : Finset X).card ≤ (Finset.univ : Finset X).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp [hx.1, hx.2]),
        Finset.card_pair hx01] at hle
      omega
    set D := dist x₀ x₁
    have hD_pos : 0 < D := dist_pos.mpr hx01
    let I₂ := ULift.{u} (Fin 2)
    have hI₂_card : #I₂ = #X := by
      simp [I₂, Cardinal.mk_fintype, n, hn2]
    let v₀ : PairSpace I₂ := ⟨fun _ ↦ 1⟩
    have hv₀ : v₀ ∈ distanceCone I₂ :=
      ⟨fun _ ↦ zero_lt_one, fun i j k hij hjk hik ↦ by
        exfalso
        rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases k with ⟨k⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all⟩
    let Y₀ := ConeMetricSpace v₀ hv₀
    have hY₀_card : #Y₀ = #X := (ConeMetricSpace.equivVal v₀ hv₀).symm.cardinal_eq.trans hI₂_card
    have hY₀_diam : ediam (Set.univ : Set Y₀) = 1 := by
      refine le_antisymm (ediam_le fun a _ b _ ↦ ?_) ?_
      · by_cases hab : a = b
        · subst hab; simp
        · rw [edist_dist, ConeMetricSpace.dist_eq_of_ne (fun h ↦ hab (ConeMetricSpace.ext h))]
          simp [v₀]
      · let a₀ : Y₀ := ⟨⟨0⟩⟩
        let a₁ : Y₀ := ⟨⟨1⟩⟩
        have hne : a₀.val ≠ a₁.val := fun h ↦ by cases congrArg ULift.down h
        have hd : edist a₀ a₁ = 1 := by
          rw [edist_dist, ConeMetricSpace.dist_eq_of_ne hne]; simp [v₀]
        exact hd ▸ edist_le_ediam_of_mem trivial trivial
    have : BoundedSpace Y₀ :=
      ⟨isBounded_iff_ediam_ne_top.mpr (by rw [hY₀_diam]; exact ENNReal.one_ne_top)⟩
    have hY₀_r_diam : diam (Set.univ : Set Y₀) = 1 := by
      change (ediam (Set.univ : Set Y₀)).toReal = 1
      rw [hY₀_diam, ENNReal.toReal_one]
    let r₁ : ℝ≥0 := ⟨1 + 2 * D, by positivity⟩
    have hr₁_val : (r₁ : ℝ) = 1 + 2 * D := rfl
    have hr₁_pos : (0 : ℝ≥0) < r₁ := NNReal.coe_pos.mp (by rw [hr₁_val]; linarith)
    have : NeZero r₁ := ⟨hr₁_pos.ne'⟩
    let Y₁ := ScaledMetric r₁ Y₀
    have hY₁_card : #Y₁ = #X := (ScaledMetric.equivVal r₁ Y₀).cardinal_eq.trans hY₀_card
    let e1 : Y₀ ≃ᵢ ScaledMetric 1 Y₀ :=
      { toEquiv := (ScaledMetric.equivVal 1 Y₀).symm
        isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
          rw [ScaledMetric.dist_eq]; simp }
    have hdist_01 : correspondenceEGHDist Y₀ Y₁ = ENNReal.ofReal D := by
      have h2 : 2 * correspondenceEGHDist Y₀ Y₁ = ENNReal.ofReal (2 * D) := by
        have hL : correspondenceEGHDist Y₀ Y₁ = correspondenceEGHDist (ghScale 1 Y₀) Y₁ :=
          (correspondenceEGHDist_isometryEquiv_left
            ((ghScalePosIsometryEquiv zero_lt_one Y₀).trans e1.symm)).symm
        have hR : correspondenceEGHDist (ghScale 1 Y₀) Y₁ =
            correspondenceEGHDist (ghScale 1 Y₀) (ghScale r₁ Y₀) :=
          (correspondenceEGHDist_isometryEquiv_right
            (ghScalePosIsometryEquiv hr₁_pos Y₀)).symm
        calc
          2 * correspondenceEGHDist Y₀ Y₁
            = 2 * correspondenceEGHDist (ghScale 1 Y₀) (ghScale r₁ Y₀) := by rw [hL, hR]
          _ = ENNReal.ofReal (|(1 : ℝ) - (r₁ : ℝ)| * diam (Set.univ : Set Y₀)) :=
                two_mul_correspondenceEGHDist_ghScale_self (X := Y₀) 1 r₁
          _ = ENNReal.ofReal (2 * D) := by
                rw [hY₀_r_diam, mul_one]
                congr 1
                rw [hr₁_val, abs_of_nonpos (by linarith)]
                ring
      calc
        correspondenceEGHDist Y₀ Y₁ = (2 * correspondenceEGHDist Y₀ Y₁) / 2 := by
          rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
        _ = ENNReal.ofReal (2 * D) / 2 := by rw [h2]
        _ = ENNReal.ofReal D := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
            ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    let φ : X → GHCard.{u} (#X) := fun x ↦
      if x = x₀ then toGHCard Y₀ hY₀_card else toGHCard Y₁ hY₁_card
    refine ⟨φ, fun x y ↦ ?_⟩
    rcases huniv x with rfl | rfl <;> rcases huniv y with rfl | rfl
    · simp [φ]
    · simp only [φ, ↓reduceIte, hx01.symm, edist_toGHCard, hdist_01, edist_dist, D]
    · simp only [φ, ↓reduceIte, hx01.symm, edist_toGHCard, correspondenceEGHDist_comm Y₁ Y₀,
        hdist_01, edist_dist, dist_comm, D]
    · simp [φ]
  · have hn3 : 3 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    let d := diam (Set.univ : Set X)
    have hd : 0 ≤ d := diam_nonneg
    let a_min := minAsymm (FiniteGenericSpace n)
    have ha_pos : 0 < a_min := pos_minAsymm_finiteGenericSpace hn3
    let m_min := min 1 a_min
    have hm_pos : 0 < m_min := lt_min zero_lt_one ha_pos
    let c : ℝ≥0 := ⟨(16 * (d + 1)) / m_min + 1, by positivity⟩
    have hc_val : (c : ℝ) = (16 * (d + 1)) / m_min + 1 := rfl
    have hc_gt : (16 * (d + 1)) / m_min < (c : ℝ) := by linarith
    have hc_pos : 0 < (c : ℝ) := by
      have hdiv : 0 ≤ (16 * (d + 1)) / m_min := by positivity
      linarith
    have hc_ne : c ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
    have : NeZero c := ⟨hc_ne⟩
    let M₀ := ULift.{u} (FiniteGenericSpace n)
    let M := ScaledMetric c M₀
    have he_ulift : M₀ ≃ᵢ FiniteGenericSpace n := ulift_finiteGenericSpace_isometryEquiv n
    have hM_card : #M = #X := by
      rw [(ScaledMetric.equivVal c M₀).cardinal_eq]
      simp [M₀, Cardinal.mk_fintype, FiniteGenericSpace.card_eq, n]
    have hM_sep_gt : 16 * (d + 1) < minSep M := by
      rw [minSep_scaledMetric hc_ne, IsometryEquiv.minSep_eq he_ulift]
      have h1 : 1 ≤ minSep (FiniteGenericSpace n) := one_le_minSep_finiteGenericSpace hn3
      have hm1 : m_min ≤ 1 := min_le_left 1 a_min
      have hc1 : 16 * (d + 1) < (c : ℝ) * m_min := (div_lt_iff₀ hm_pos).mp hc_gt
      nlinarith
    have hM_slack_gt : 12 * (d + 1) < minTriangleSlack M := by
      rw [minTriangleSlack_scaledMetric hc_ne, IsometryEquiv.minTriangleSlack_eq he_ulift]
      have h34 : 3 / 4 ≤ minTriangleSlack (FiniteGenericSpace n) :=
        three_div_four_le_minTriangleSlack_finiteGenericSpace hn3
      have hm1 : m_min ≤ 1 := min_le_left 1 a_min
      have hc1 : 16 * (d + 1) < (c : ℝ) * m_min := (div_lt_iff₀ hm_pos).mp hc_gt
      nlinarith
    have hM_asym_gt : 16 * (d + 1) < minAsymm M := by
      rw [minAsymm_scaledMetric hc_ne, IsometryEquiv.minAsymm_eq he_ulift]
      have hma : m_min ≤ a_min := min_le_right 1 a_min
      have hc1 : 16 * (d + 1) < (c : ℝ) * m_min := (div_lt_iff₀ hm_pos).mp hc_gt
      nlinarith
    have h3_M : (3 : Cardinal.{u}) ≤ #M := by
      rw [hM_card, Cardinal.mk_fintype]; exact Nat.cast_le.mpr hn3
    have hM_disc : IsTotallyDiscrete M :=
      isTotallyDiscrete_iff_minSep.mpr ⟨h3_M, by linarith⟩
    have hM_asym_pred : IsTotallyAsymmetric M :=
      isTotallyAsymmetric_iff_minAsymm.mpr ⟨h3_M, by linarith⟩
    let I_n := ULift.{u} (Fin n)
    have hn_fin_card : #I_n = #X := by
      simp [I_n, Cardinal.mk_fintype, n]
    let η : Fin n ≃ X := (Fintype.equivFin X).symm
    let η_M : I_n ≃ M :=
      (Equiv.ulift.trans ((FiniteGenericSpace.equivFin n).symm.trans Equiv.ulift.symm)).trans
        (ScaledMetric.equivVal c M₀).symm
    let ε : ℝ := d + 1
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hε_sep : ε ≤ minSep M / 8 := by dsimp [ε]; linarith
    have hε_slack : 6 * ε ≤ minTriangleSlack M := by dsimp [ε]; linarith
    have hε_asym : ENNReal.ofReal ε < minEAsymm M / 8 := by
      rw [← ofReal_minAsymm_of_boundedSpace hM_disc.two_le_mk, ← ENNReal.ofReal_ofNat 8,
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp [ε]; linarith)
    let ι : Fin n ↪ OffDiagSym2 I_n :=
      (finCycleEmbedding hn3).trans (OffDiagSym2.equivCongr Equiv.ulift.symm).toEmbedding
    let f : X → PairSpace I_n := kuratowskiFinPairVec ι η
    obtain ⟨φ, hφ, _⟩ := exists_isometry_of_generic_model I_n M hn_fin_card hM_card
      hM_disc hM_asym_pred η_M hε_sep hε_slack hε_asym f
      (fun x y ↦ edist_kuratowskiFinPairVec_eq ι η x y)
      (kuratowskiFinPairVec_nonneg ι η) fun x ↦
        (edist_kuratowskiFinPairVec_zero_le_of_boundedSpace ι η x).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (by dsimp [ε]; linarith))
    exact ⟨φ, hφ⟩

/-- Combined Theorem 3: every nonempty bounded metric space `X` of
cardinality $n = \#X$ embeds isometrically into `GHCard.{u} (#X)` with image in
`BoundedGHCard.{u} (#X)`. -/
theorem exists_isometry_to_ghCard_and_bounded (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] :
    ∃ φ : X → GHCard.{u} (#X), Isometry φ ∧ ∀ x : X, (φ x).1 ∈ BoundedGHCard.{u} (#X) := by
  by_cases hfin : Finite X
  · obtain ⟨φ, hφ⟩ := exists_isometry_to_ghCard_of_finite X
    refine ⟨φ, hφ, fun x ↦ ?_⟩
    rw [mem_boundedGHCard_iff]
    refine ⟨(φ x).2, mem_boundedGHLe_iff.mpr ?_⟩
    have hcard : #(φ x).1.Rep = #X := mem_ghCard_iff.mp (φ x).2
    have hlt : #(φ x).1.Rep < ℵ₀ := by rw [hcard]; exact Cardinal.mk_lt_aleph0
    have hfin_rep : Finite (φ x).1.Rep := Cardinal.lt_aleph0_iff_finite.mp hlt
    let _ : Fintype (φ x).1.Rep := Fintype.ofFinite (φ x).1.Rep
    exact inferInstance
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    exact exists_isometry_to_ghCard_and_bounded_of_infinite X

/-- Theorem 3: every nonempty bounded metric space `X` of cardinality
$n = \#X$ embeds isometrically into the exact-cardinality Gromov–Hausdorff stratum
$\mathcal{GH}_{[n]}$ (`GHCard.{u} (#X)`). -/
theorem exists_isometry_to_ghCard (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] :
    ∃ φ : X → GHCard.{u} (#X), Isometry φ :=
  let ⟨φ, hφ, _⟩ := exists_isometry_to_ghCard_and_bounded X
  ⟨φ, hφ⟩

/-- Theorem 3 (, $\mathcal{GH}_n$ formulation): every nonempty bounded metric
space `X` of cardinality $n = \#X$ embeds isometrically into $\mathcal{GH}_n$ (`GHLe.{u} (#X)`). -/
theorem exists_isometry_to_ghLe (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] :
    ∃ φ : X → GHLe.{u} (#X), Isometry φ :=
  let ⟨φ, hφ, _⟩ := exists_isometry_to_ghCard_and_bounded X
  ⟨fun x ↦ (φ x).1, fun x y ↦ hφ x y⟩

/-- Bounded-stratum formulation of Theorem 3: every nonempty bounded metric
space `X` of cardinality $n = \#X$ embeds isometrically into $\mathcal{B}_{[n]}$
(`BoundedGHCard.{u} (#X)`). -/
theorem exists_isometry_to_boundedGHCard (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] :
    ∃ φ : X → BoundedGHCard.{u} (#X), Isometry φ :=
  let ⟨φ, hφ, hmem⟩ := exists_isometry_to_ghCard_and_bounded X
  ⟨fun x ↦ ⟨(φ x).1, hmem x⟩, fun x y ↦ hφ x y⟩

/-- Gromov–Hausdorff cloud formulation of Theorem 3: every nonempty
bounded metric space `X` embeds isometrically into the bounded Gromov–Hausdorff cloud
`BoundedGHCloud.{u}`. -/
theorem exists_isometry_to_boundedGHCloud (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] :
    ∃ φ : X → BoundedGHCloud.{u}, Isometry φ := by
  obtain ⟨φ, hφ⟩ := exists_isometry_to_boundedGHCard X
  have h1 : (1 : Cardinal.{u}) ≤ #X := Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero X)
  let ePUnit : PUnit.{u + 1} ≃ᵢ ULift.{u} PUnit :=
    { toEquiv :=
        { toFun := fun _ ↦ ⟨⟨⟩⟩
          invFun := fun _ ↦ ⟨⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by simp }
  have hfin_rep : ∀ x : X, correspondenceEGHDist (φ x).1.Rep (ULift.{u} PUnit) < ⊤ := by
    intro x
    have hbdd_le : (φ x).1 ∈ BoundedGHLe.{u} (#X) := (mem_boundedGHCard_iff.mp (φ x).2).2
    have hdelta := (mem_boundedGHLe_iff_edist_deltaOne_lt_top h1 (φ x).1).mp hbdd_le
    rw [(φ x).1.toGHLe_rep.symm, deltaOne_def, edist_toGHLe,
      correspondenceEGHDist_isometryEquiv_right ePUnit] at hdelta
    exact hdelta
  refine ⟨fun x ↦ GHCloud.mkOfFinite (φ x).1.Rep (hfin_rep x), fun x y ↦ ?_⟩
  rw [GHCloud.edist_mkOfFinite]
  have hxy : edist (φ x).1 (φ y).1 = edist x y := hφ x y
  rwa [(φ x).1.toGHLe_rep.symm, (φ y).1.toGHLe_rep.symm, edist_toGHLe] at hxy

end MainEmbedding

end
end

end Papers.arxiv_2203_02904
