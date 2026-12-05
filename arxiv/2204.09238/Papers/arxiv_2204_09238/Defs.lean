module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Suzuki, Anh T. Tran, "Genera and
   crossing numbers of $2$-bridge knots", arXiv:2204.09238 (v1),
   https://arxiv.org/abs/2204.09238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TwoBridge.NormalForm
public import Papers.arxiv_2204_09238.Compositions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Sign-Change Invariants, Mirror Identities, and Slice Counts

This module defines the finite sets of $2$-bridge knots with prescribed crossing number (both
oriented and up to mirror image), the total knot counts $TK(c)$ and $TK^*(c)$, the total genera
$TG(c)$ and $TG^*(c)$, the average genera $av(c)$ and $av^*(c)$, the sign-change invariant of a
$2$-bridge knot, the decomposition sets $S_{b, \ell}$, and their exact cardinalities and slice
decompositions, following Masaaki Suzuki and Anh T. Tran, *Genera and crossing numbers of
$2$-bridge knots* (`arXiv:2204.09238v1`), using only standard Lean axioms.

## Main results

* `twoBridgeKnotsWithCrossings`, `TK`, `TG`, `avgGenus`, `twoBridgeKnotsUpToMirrorWithCrossings`,
  `TKStar`, `TGStar`, `avgGenusStar`, `amphicheiralWithCrossings`: core sets and invariants.
* `two_mul_TKStar_eq`, `two_mul_TGStar_eq`, `avgGenusStar_eq_avgGenus_of_odd`: mirror involution
  Burnside identities.
* `knotSignChanges`, `knotSignChanges_ofEvenCF`, `knotSignChanges_le_two_mul_genus_sub_one`,
  `knotSignChanges_parity`, `knotSignChanges_le_crossingNumber_sub_two`: sign-change invariant
  and bounds.
* `S_bl`, `mem_S_bl`, `S_bl_one_one_zero`, `S_bl_one_one_one`, `S_bl_reverse`,
  `disjoint_S_bl_of_ne`, `card_S_bl_of_ne_reverse`, `card_S_bl_of_eq_reverse_even`,
  `card_S_bl_of_eq_reverse_odd`: properties and exact cardinalities of $S_{b, \ell}$.
* `knotsSlice`, `two_mul_card_knotsSlice_eq`, `card_knotsSlice_even`, `card_knotsSlice_odd`,
  `card_amphicheiral_slice_even`, and double-sum decompositions of `TK`, `TG`, and amphicheiral
  counts.
-/

namespace Papers.arxiv_2204_09238

open KnotTheory.TwoBridge

public section

/-! ### Private helpers -/

private def mkEvenCF (L : List ℤ) (heven : Even L.length) (hne : ∀ a ∈ L, a ≠ 0) : EvenCFList :=
  ⟨L, heven, hne⟩

private theorem mkEvenCF_val (L : List ℤ) (heven : Even L.length) (hne : ∀ a ∈ L, a ≠ 0) :
    (mkEvenCF L heven hne).1 = L :=
  rfl

private theorem list_map_not_not (s : List Bool) :
    (s.map (fun x ↦ !x)).map (fun x ↦ !x) = s := by
  have hcomp : ((fun x : Bool ↦ !x) ∘ fun x : Bool ↦ !x) = id := by
    funext x
    cases x <;> rfl
  rw [List.map_map, hcomp, List.map_id]

private theorem two_mul_sum_image_of_involution {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {τ : α → α} {f : α → β} {w : β → ℕ}
    (hτ_mem : ∀ a ∈ S, τ a ∈ S)
    (hτ_inv : ∀ a ∈ S, τ (τ a) = a)
    (hf : ∀ a₁ ∈ S, ∀ a₂ ∈ S, f a₁ = f a₂ ↔ a₁ = a₂ ∨ a₁ = τ a₂) :
    2 * ∑ b ∈ S.image f, w b =
      (∑ a ∈ S, w (f a)) + ∑ a ∈ S.filter (fun a ↦ a = τ a), w (f a) := by
  have h1 :
      ∑ a ∈ S, w (f a) = ∑ b ∈ S.image f, ∑ a ∈ S.filter (fun a ↦ f a = b), w (f a) :=
    (Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem f ha) _).symm
  have h2 :
      ∑ a ∈ S.filter (fun a ↦ a = τ a), w (f a) =
        ∑ b ∈ S.image f,
          ∑ a ∈ (S.filter (fun a ↦ a = τ a)).filter (fun a ↦ f a = b), w (f a) := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro a ha
    exact Finset.mem_image_of_mem f (Finset.mem_of_mem_filter a ha)
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hb
  have hτa₀ : τ a₀ ∈ S := hτ_mem a₀ ha₀
  have hfiber : S.filter (fun a ↦ f a = f a₀) = {a₀, τ a₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hfa⟩
      exact (hf a ha a₀ ha₀).mp hfa
    · rintro (rfl | rfl)
      · exact ⟨ha₀, rfl⟩
      · exact ⟨hτa₀, (hf (τ a₀) hτa₀ a₀ ha₀).mpr (Or.inr rfl)⟩
  rw [hfiber]
  by_cases hfix : a₀ = τ a₀
  · have hfix_fiber :
        (S.filter (fun a ↦ a = τ a)).filter (fun a ↦ f a = f a₀) = {a₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ha, -⟩, hfa⟩
        rcases (hf a ha a₀ ha₀).mp hfa with rfl | rfl
        · rfl
        · exact hfix.symm
      · rintro rfl
        exact ⟨⟨ha₀, hfix⟩, rfl⟩
    rw [hfix_fiber, ← hfix, Finset.pair_eq_singleton, Finset.sum_singleton]
    omega
  · have hfix_fiber :
        (S.filter (fun a ↦ a = τ a)).filter (fun a ↦ f a = f a₀) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨ha, hτa⟩ hfa
      rcases (hf a ha a₀ ha₀).mp hfa with rfl | rfl
      · exact hfix hτa
      · exact hfix (by rw [hτ_inv a₀ ha₀] at hτa; exact hτa.symm)
    have hfτ : f (τ a₀) = f a₀ := (hf (τ a₀) hτa₀ a₀ ha₀).mpr (Or.inr rfl)
    rw [hfix_fiber, Finset.sum_empty, add_zero, Finset.sum_pair hfix, hfτ]
    omega

/-! ### Core sets and invariants -/

/-- The finite set of $2$-bridge knots with crossing number `c`. -/
noncomputable def twoBridgeKnotsWithCrossings (c : ℕ) : Finset TwoBridgeKnot :=
  (TwoBridgeKnot.finite_crossingNumber c).toFinset

/-- Membership in `twoBridgeKnotsWithCrossings c` characterizes crossing number `c`. -/
@[simp]
theorem mem_twoBridgeKnotsWithCrossings {c : ℕ} {K : TwoBridgeKnot} :
    K ∈ twoBridgeKnotsWithCrossings c ↔ K.crossingNumber = c := by
  simp [twoBridgeKnotsWithCrossings]

/-- The number of $2$-bridge knots with crossing number `c`. -/
noncomputable def TK (c : ℕ) : ℕ :=
  (twoBridgeKnotsWithCrossings c).card

/-- Definitional equation for `TK`. -/
theorem TK_def : TK = fun c ↦ (twoBridgeKnotsWithCrossings c).card := by
  rfl

/-- The sum of the genera of all $2$-bridge knots with crossing number `c`. -/
noncomputable def TG (c : ℕ) : ℕ :=
  ∑ K ∈ twoBridgeKnotsWithCrossings c, K.genus

/-- Definitional equation for `TG`. -/
theorem TG_def : TG = fun c ↦ ∑ K ∈ twoBridgeKnotsWithCrossings c, K.genus := by
  rfl

/-- Grouping the total genus `TG c` by genus value `g`. -/
theorem TG_eq_sum_genus_mul_card (c : ℕ) :
    TG c =
      ∑ g ∈ Finset.range (c + 1),
        g * ((twoBridgeKnotsWithCrossings c).filter (fun K ↦ K.genus = g)).card := by
  have hmaps :
      ∀ K ∈ twoBridgeKnotsWithCrossings c, K.genus ∈ Finset.range (c + 1) := by
    intro K hK
    rw [mem_twoBridgeKnotsWithCrossings] at hK
    rw [Finset.mem_range]
    by_cases h0 : K = TwoBridgeKnot.unknot
    · subst h0
      simp [TwoBridgeKnot.genus_unknot]
    · have hle := TwoBridgeKnot.two_mul_genus_add_one_le_crossingNumber h0
      omega
  rw [TG, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  calc
    ∑ K ∈ (twoBridgeKnotsWithCrossings c).filter (fun K ↦ K.genus = g), K.genus
      = ∑ _K ∈ (twoBridgeKnotsWithCrossings c).filter (fun K ↦ K.genus = g), g := by
          refine Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2
    _ = ((twoBridgeKnotsWithCrossings c).filter (fun K ↦ K.genus = g)).card * g := by
          simp
    _ = g * ((twoBridgeKnotsWithCrossings c).filter (fun K ↦ K.genus = g)).card :=
          mul_comm _ _

/-- The average genus of $2$-bridge knots with crossing number `c`. -/
noncomputable def avgGenus (c : ℕ) : ℝ :=
  (TG c : ℝ) / (TK c : ℝ)

/-- Definitional equation for `avgGenus`. -/
theorem avgGenus_def : avgGenus = fun c ↦ (TG c : ℝ) / (TK c : ℝ) := by
  rfl

/-- The finite set of $2$-bridge knots up to mirror image with crossing number `c`. -/
noncomputable def twoBridgeKnotsUpToMirrorWithCrossings (c : ℕ) :
    Finset TwoBridgeKnotUpToMirror :=
  (TwoBridgeKnotUpToMirror.finite_crossingNumber c).toFinset

/-- Membership in `twoBridgeKnotsUpToMirrorWithCrossings c` characterizes crossing number `c`. -/
@[simp]
theorem mem_twoBridgeKnotsUpToMirrorWithCrossings {c : ℕ} {K : TwoBridgeKnotUpToMirror} :
    K ∈ twoBridgeKnotsUpToMirrorWithCrossings c ↔ K.crossingNumber = c := by
  simp [twoBridgeKnotsUpToMirrorWithCrossings]

/-- The number of $2$-bridge knots up to mirror image with crossing number `c`. -/
noncomputable def TKStar (c : ℕ) : ℕ :=
  (twoBridgeKnotsUpToMirrorWithCrossings c).card

/-- Definitional equation for `TKStar`. -/
theorem TKStar_def : TKStar = fun c ↦ (twoBridgeKnotsUpToMirrorWithCrossings c).card := by
  rfl

/-- The sum of the genera of all $2$-bridge knots up to mirror image with crossing number `c`. -/
noncomputable def TGStar (c : ℕ) : ℕ :=
  ∑ K ∈ twoBridgeKnotsUpToMirrorWithCrossings c, K.genus

/-- Definitional equation for `TGStar`. -/
theorem TGStar_def :
    TGStar = fun c ↦ ∑ K ∈ twoBridgeKnotsUpToMirrorWithCrossings c, K.genus := by
  rfl

/-- The average genus of $2$-bridge knots up to mirror image with crossing number `c`. -/
noncomputable def avgGenusStar (c : ℕ) : ℝ :=
  (TGStar c : ℝ) / (TKStar c : ℝ)

/-- Definitional equation for `avgGenusStar`. -/
theorem avgGenusStar_def : avgGenusStar = fun c ↦ (TGStar c : ℝ) / (TKStar c : ℝ) := by
  rfl

/-- The finite set of amphicheiral $2$-bridge knots with crossing number `c`. -/
noncomputable def amphicheiralWithCrossings (c : ℕ) : Finset TwoBridgeKnot :=
  (twoBridgeKnotsWithCrossings c).filter TwoBridgeKnot.IsAmphicheiral

/-- Membership in `amphicheiralWithCrossings c`. -/
@[simp]
theorem mem_amphicheiralWithCrossings {c : ℕ} {K : TwoBridgeKnot} :
    K ∈ amphicheiralWithCrossings c ↔ K.crossingNumber = c ∧ K.IsAmphicheiral := by
  simp [amphicheiralWithCrossings]

/-! ### Mirror involution Burnside identities -/

private theorem twoBridgeKnotsUpToMirrorWithCrossings_eq_image (c : ℕ) :
    twoBridgeKnotsUpToMirrorWithCrossings c =
      (twoBridgeKnotsWithCrossings c).image TwoBridgeKnotUpToMirror.mk := by
  ext u
  simp only [mem_twoBridgeKnotsUpToMirrorWithCrossings, Finset.mem_image,
    mem_twoBridgeKnotsWithCrossings]
  constructor
  · intro hu
    obtain ⟨K, rfl⟩ := TwoBridgeKnotUpToMirror.mk_surjective u
    exact ⟨K, by simpa [TwoBridgeKnotUpToMirror.crossingNumber_mk] using hu, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    rw [TwoBridgeKnotUpToMirror.crossingNumber_mk]
    exact hK

private theorem two_mul_sum_upToMirror_eq (c : ℕ) (w : TwoBridgeKnotUpToMirror → ℕ) :
    2 * ∑ u ∈ twoBridgeKnotsUpToMirrorWithCrossings c, w u =
      (∑ K ∈ twoBridgeKnotsWithCrossings c, w (TwoBridgeKnotUpToMirror.mk K)) +
        ∑ K ∈ amphicheiralWithCrossings c, w (TwoBridgeKnotUpToMirror.mk K) := by
  classical
  have hamp :
      amphicheiralWithCrossings c =
        (twoBridgeKnotsWithCrossings c).filter (fun K ↦ K = K.mirror) := by
    ext K
    simp only [mem_amphicheiralWithCrossings, Finset.mem_filter,
      mem_twoBridgeKnotsWithCrossings, TwoBridgeKnot.isAmphicheiral_iff, eq_comm]
  rw [twoBridgeKnotsUpToMirrorWithCrossings_eq_image c, hamp]
  exact two_mul_sum_image_of_involution
    (fun K hK ↦ by
      rw [mem_twoBridgeKnotsWithCrossings] at hK ⊢
      rw [TwoBridgeKnot.crossingNumber_mirror, hK])
    (fun K _ ↦ TwoBridgeKnot.mirror_mirror K)
    (fun K₁ _ K₂ _ ↦ TwoBridgeKnotUpToMirror.mk_eq_iff)

/-- Burnside identity relating `TKStar c`, `TK c`, and the amphicheiral count. -/
theorem two_mul_TKStar_eq (c : ℕ) :
    2 * TKStar c = TK c + (amphicheiralWithCrossings c).card := by
  simpa [TKStar, TK] using two_mul_sum_upToMirror_eq c (fun _ ↦ 1)

/-- Burnside identity relating `TGStar c`, `TG c`, and the amphicheiral genus sum. -/
theorem two_mul_TGStar_eq (c : ℕ) :
    2 * TGStar c = TG c + ∑ K ∈ amphicheiralWithCrossings c, K.genus := by
  simpa [TGStar, TG, TwoBridgeKnotUpToMirror.genus_mk] using
    two_mul_sum_upToMirror_eq c TwoBridgeKnotUpToMirror.genus

/-- There are no amphicheiral $2$-bridge knots of odd crossing number. -/
theorem amphicheiralWithCrossings_of_odd {c : ℕ} (hc : Odd c) :
    amphicheiralWithCrossings c = ∅ := by
  ext K
  simp only [mem_amphicheiralWithCrossings, Finset.notMem_empty, iff_false, not_and]
  intro hKc
  exact TwoBridgeKnot.not_isAmphicheiral_of_odd_crossingNumber (hKc ▸ hc)

/-- For odd crossing number `c`, `2 * TKStar c = TK c`. -/
theorem two_mul_TKStar_of_odd {c : ℕ} (hc : Odd c) : 2 * TKStar c = TK c := by
  rw [two_mul_TKStar_eq, amphicheiralWithCrossings_of_odd hc, Finset.card_empty, add_zero]

/-- For odd crossing number `c`, `2 * TGStar c = TG c`. -/
theorem two_mul_TGStar_of_odd {c : ℕ} (hc : Odd c) : 2 * TGStar c = TG c := by
  rw [two_mul_TGStar_eq, amphicheiralWithCrossings_of_odd hc, Finset.sum_empty, add_zero]

/-- For odd crossing number `c`, the average genus is unchanged by identifying mirror images. -/
theorem avgGenusStar_eq_avgGenus_of_odd {c : ℕ} (hc : Odd c) :
    avgGenusStar c = avgGenus c := by
  rw [avgGenusStar, avgGenus, ← two_mul_TGStar_of_odd hc, ← two_mul_TKStar_of_odd hc]
  push_cast
  exact (mul_div_mul_left (TGStar c : ℝ) (TKStar c : ℝ) (by norm_num : (2 : ℝ) ≠ 0)).symm

/-! ### Sign-change invariant and bounds -/

/-- The number of adjacent sign changes in any even continued fraction representation of a
$2$-bridge knot. -/
noncomputable def knotSignChanges (K : TwoBridgeKnot) : ℕ :=
  signChanges (Classical.choose (TwoBridgeKnot.ofEvenCF_surjective K)).1

/-- On a knot presented by an even continued fraction list `L`, `knotSignChanges` agrees with
`signChanges L.1`. -/
theorem knotSignChanges_ofEvenCF (L : EvenCFList) :
    knotSignChanges (TwoBridgeKnot.ofEvenCF L) = signChanges L.1 := by
  unfold knotSignChanges
  have hspec := Classical.choose_spec (TwoBridgeKnot.ofEvenCF_surjective (TwoBridgeKnot.ofEvenCF L))
  rcases (TwoBridgeKnot.ofEvenCF_eq_iff _ L).mp hspec with h | h
  · rw [h]
  · rw [h, signChanges_reverse, signChanges_map_neg]

private theorem two_mul_natAbs_sum (L : List ℤ) :
    (L.map (fun a ↦ 2 * a.natAbs)).sum = 2 * (L.map Int.natAbs).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem one_le_genus_of_ne_unknot {K : TwoBridgeKnot} (hK : K ≠ TwoBridgeKnot.unknot) :
    1 ≤ K.genus := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [TwoBridgeKnot.genus_ofEvenCF]
  obtain ⟨m, hm⟩ := L.2.1
  have hne : L.1 ≠ [] := by
    intro hnil
    apply hK
    rw [← TwoBridgeKnot.crossingNumber_eq_zero_iff, TwoBridgeKnot.crossingNumber_ofEvenCF, hnil]
    simp
  have hpos : 0 < L.1.length := List.length_pos_iff.mpr hne
  omega

/-- The sign-change count of a nontrivial $2$-bridge knot is at most `2 * K.genus - 1`. -/
theorem knotSignChanges_le_two_mul_genus_sub_one {K : TwoBridgeKnot}
    (hK : K ≠ TwoBridgeKnot.unknot) :
    knotSignChanges K ≤ 2 * K.genus - 1 := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [knotSignChanges_ofEvenCF, TwoBridgeKnot.genus_ofEvenCF]
  obtain ⟨m, hm⟩ := L.2.1
  have hlen : 2 * (L.1.length / 2) = L.1.length := by omega
  rw [hlen]
  exact signChanges_le_length_sub_one L.1

/-- The sign-change count has the same parity as the crossing number. -/
theorem knotSignChanges_parity {K : TwoBridgeKnot} :
    knotSignChanges K % 2 = K.crossingNumber % 2 := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [knotSignChanges_ofEvenCF, TwoBridgeKnot.crossingNumber_ofEvenCF, two_mul_natAbs_sum]
  have hle : signChanges L.1 ≤ 2 * (L.1.map Int.natAbs).sum := by
    simpa [two_mul_natAbs_sum] using signChanges_le_sum_two_mul_natAbs L.2.2
  omega

/-- The sign-change count of a nontrivial $2$-bridge knot is at most `K.crossingNumber - 2`. -/
theorem knotSignChanges_le_crossingNumber_sub_two {K : TwoBridgeKnot}
    (hK : K ≠ TwoBridgeKnot.unknot) :
    knotSignChanges K ≤ K.crossingNumber - 2 := by
  have h1 := knotSignChanges_le_two_mul_genus_sub_one hK
  have h2 := TwoBridgeKnot.two_mul_genus_add_one_le_crossingNumber hK
  omega

/-! ### The sets `S_bl` and their exact cardinalities -/

private noncomputable def knotOfSignVec (b : List ℕ) (heven : Even b.length)
    (hb : ∀ x ∈ b, 1 ≤ x) (s : List Bool) : TwoBridgeKnot :=
  if hs : s.length = b.length then
    TwoBridgeKnot.ofEvenCF
      (mkEvenCF (applySigns b s) (by rw [applySigns_length hs.symm]; exact heven)
        (applySigns_ne_zero hb))
  else
    TwoBridgeKnot.unknot

private theorem knotOfSignVec_of_eq {b : List ℕ} (heven : Even b.length) (hb : ∀ x ∈ b, 1 ≤ x)
    {s : List Bool} (hs : s.length = b.length) :
    knotOfSignVec b heven hb s =
      TwoBridgeKnot.ofEvenCF
        (mkEvenCF (applySigns b s) (by rw [applySigns_length hs.symm]; exact heven)
          (applySigns_ne_zero hb)) := by
  unfold knotOfSignVec
  split_ifs
  rfl

/-- The finite set of $2$-bridge knots admitting an even continued fraction representation whose
absolute values form the positive integer list `b` and which has `ℓ` adjacent sign changes. -/
noncomputable def S_bl (b : List ℕ) (ℓ : ℕ) : Finset TwoBridgeKnot :=
  if h : Even b.length ∧ ∀ x ∈ b, 1 ≤ x then
    (signVecs b.length ℓ).image (knotOfSignVec b h.1 h.2)
  else
    ∅

private theorem S_bl_eq_image {b : List ℕ} (heven : Even b.length) (hb : ∀ x ∈ b, 1 ≤ x)
    (ℓ : ℕ) :
    S_bl b ℓ = (signVecs b.length ℓ).image (knotOfSignVec b heven hb) := by
  unfold S_bl
  split_ifs with h
  · rfl
  · exact absurd ⟨heven, hb⟩ h

/-- Characterization of membership in `S_bl b ℓ` for even-length positive integer lists `b`. -/
theorem mem_S_bl {b : List ℕ} (heven : Even b.length) (hb : ∀ x ∈ b, 1 ≤ x) {ℓ : ℕ}
    {K : TwoBridgeKnot} :
    K ∈ S_bl b ℓ ↔
      ∃ L : EvenCFList,
        L.1.map Int.natAbs = b ∧ signChanges L.1 = ℓ ∧ K = TwoBridgeKnot.ofEvenCF L := by
  classical
  rw [S_bl_eq_image heven hb ℓ, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hslen, hssc⟩ := mem_signVecs.mp hs
    refine ⟨mkEvenCF (applySigns b s) (by rw [applySigns_length hslen.symm]; exact heven)
      (applySigns_ne_zero hb), ?_, ?_, ?_⟩
    · rw [mkEvenCF_val]
      exact applySigns_map_natAbs hslen.symm
    · rw [mkEvenCF_val]
      exact (applySigns_signChanges hslen.symm hb).trans hssc
    · exact knotOfSignVec_of_eq heven hb hslen
  · rintro ⟨L, hLmap, hLsc, rfl⟩
    obtain ⟨b', s, rfl, hslen, -, happ⟩ := exists_applySigns_eq L.2.2
    rw [hLmap] at hslen happ
    have hssc : signChangesBool s = ℓ := by
      rw [← applySigns_signChanges hslen.symm hb, happ, hLsc]
    refine ⟨s, mem_signVecs.mpr ⟨hslen, hssc⟩, ?_⟩
    rw [knotOfSignVec_of_eq heven hb hslen]
    congr 1
    exact Subtype.ext happ

private theorem list_natAbs_map_neg (L : List ℤ) :
    (L.map (- ·)).map Int.natAbs = L.map Int.natAbs := by
  rw [List.map_map]
  refine List.map_congr_left fun a _ ↦ ?_
  simp

private theorem even_pair {α : Type*} (a b : α) : Even ([a, b] : List α).length :=
  ⟨1, rfl⟩

private theorem twoBridgeKnot_eq_ofEvenCF_pair {K : TwoBridgeKnot} (hg : K.genus = 1) :
    ∃ (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0),
      K = TwoBridgeKnot.ofEvenCF
        (mkEvenCF [a, b] (even_pair a b) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha
          · rcases List.mem_singleton.mp hx' with rfl; exact hb)) := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [TwoBridgeKnot.genus_ofEvenCF] at hg
  obtain ⟨m, hm⟩ := L.2.1
  have hlen : L.1.length = 2 := by omega
  match hL : L.1 with
  | [a, b] =>
    have ha : a ≠ 0 := L.2.2 a (hL ▸ List.mem_cons_self)
    have hb : b ≠ 0 := L.2.2 b (hL ▸ List.mem_cons_of_mem a List.mem_cons_self)
    refine ⟨a, b, ha, hb, ?_⟩
    congr 1
    exact Subtype.ext hL
  | [] => simp [hL] at hlen
  | [_] => simp [hL] at hlen
  | _ :: _ :: _ :: _ => simp [hL] at hlen

/-- The set `S_bl [1, 1] 0` consists solely of the figure-eight knot. -/
theorem S_bl_one_one_zero : S_bl [1, 1] 0 = {TwoBridgeKnot.figureEight} := by
  have heven : Even ([1, 1] : List ℕ).length := ⟨1, rfl⟩
  have hb : ∀ x ∈ ([1, 1] : List ℕ), 1 ≤ x := by decide
  let L₀ : EvenCFList := mkEvenCF [1, 1] ⟨1, rfl⟩ (by decide)
  have hfig : TwoBridgeKnot.figureEight = TwoBridgeKnot.ofEvenCF L₀ := by
    obtain ⟨a, b, ha, hb0, hEq⟩ :=
      twoBridgeKnot_eq_ofEvenCF_pair TwoBridgeKnot.genus_figureEight
    have hamp := TwoBridgeKnot.isAmphicheiral_figureEight
    rw [hEq, TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff, mkEvenCF_val] at hamp
    have hab : a = b := by
      have := congrArg List.head? hamp
      simpa using this
    subst hab
    have hc := TwoBridgeKnot.crossingNumber_figureEight
    rw [hEq, TwoBridgeKnot.crossingNumber_ofEvenCF, mkEvenCF_val] at hc
    have hsc : signChanges [a, a] = 0 := by
      rw [signChanges_cons_cons, signChanges_singleton]
      split_ifs with h
      · omega
      · rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsc,
      Nat.sub_zero] at hc
    have hna : a.natAbs = 1 := by omega
    rw [hEq, TwoBridgeKnot.ofEvenCF_eq_iff, mkEvenCF_val]
    rcases Int.natAbs_eq_iff.mp hna with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  ext K
  rw [mem_S_bl heven hb, Finset.mem_singleton]
  constructor
  · rintro ⟨L, hLmap, hLsc, rfl⟩
    have hlen : L.1.length = 2 := by
      have := congrArg List.length hLmap
      simpa using this
    match hL : L.1 with
    | [a, b] =>
      rw [hL] at hLmap hLsc
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hLmap
      rw [signChanges_cons_cons, signChanges_singleton, add_zero] at hLsc
      rw [hfig, TwoBridgeKnot.ofEvenCF_eq_iff, hL]
      rcases Int.natAbs_eq_iff.mp hLmap.1 with rfl | rfl <;>
        rcases Int.natAbs_eq_iff.mp hLmap.2 with rfl | rfl
      · exact Or.inl rfl
      · simp at hLsc
      · simp at hLsc
      · exact Or.inr rfl
    | [] => simp [hL] at hlen
    | [_] => simp [hL] at hlen
    | _ :: _ :: _ :: _ => simp [hL] at hlen
  · rintro rfl
    exact ⟨L₀, rfl, signChanges_one_one, hfig⟩

/-- The set `S_bl [1, 1] 1` consists of the trefoil knot and its mirror image. -/
theorem S_bl_one_one_one :
    S_bl [1, 1] 1 = {TwoBridgeKnot.trefoil, TwoBridgeKnot.trefoil.mirror} := by
  have heven : Even ([1, 1] : List ℕ).length := ⟨1, rfl⟩
  have hb : ∀ x ∈ ([1, 1] : List ℕ), 1 ≤ x := by decide
  let L₁ : EvenCFList := mkEvenCF [1, -1] ⟨1, rfl⟩ (by decide)
  let L₂ : EvenCFList := mkEvenCF [-1, 1] ⟨1, rfl⟩ (by decide)
  have htref_or :
      TwoBridgeKnot.trefoil = TwoBridgeKnot.ofEvenCF L₁ ∨
        TwoBridgeKnot.trefoil = TwoBridgeKnot.ofEvenCF L₂ := by
    obtain ⟨a, b, ha, hb0, hEq⟩ := twoBridgeKnot_eq_ofEvenCF_pair TwoBridgeKnot.genus_trefoil
    have hc := TwoBridgeKnot.crossingNumber_trefoil
    rw [hEq, TwoBridgeKnot.crossingNumber_ofEvenCF, mkEvenCF_val] at hc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc
    have hsc_le : signChanges [a, b] ≤ 1 := by
      simpa using signChanges_le_length_sub_one [a, b]
    have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
    have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb0
    have hna : a.natAbs = 1 := by omega
    have hnb : b.natAbs = 1 := by omega
    have hsc : signChanges [a, b] = 1 := by omega
    rw [signChanges_cons_cons, signChanges_singleton, add_zero] at hsc
    rcases Int.natAbs_eq_iff.mp hna with rfl | rfl <;>
      rcases Int.natAbs_eq_iff.mp hnb with rfl | rfl
    · simp at hsc
    · exact Or.inl hEq
    · exact Or.inr hEq
    · simp at hsc
  have hmir12 : (TwoBridgeKnot.ofEvenCF L₁).mirror = TwoBridgeKnot.ofEvenCF L₂ := by
    rw [TwoBridgeKnot.mirror_ofEvenCF, TwoBridgeKnot.ofEvenCF_eq_iff, EvenCFList.neg_val]
    exact Or.inl rfl
  have hmir21 : (TwoBridgeKnot.ofEvenCF L₂).mirror = TwoBridgeKnot.ofEvenCF L₁ := by
    rw [TwoBridgeKnot.mirror_ofEvenCF, TwoBridgeKnot.ofEvenCF_eq_iff, EvenCFList.neg_val]
    exact Or.inl rfl
  have hpair :
      ({TwoBridgeKnot.trefoil, TwoBridgeKnot.trefoil.mirror} : Finset TwoBridgeKnot) =
        {TwoBridgeKnot.ofEvenCF L₁, TwoBridgeKnot.ofEvenCF L₂} := by
    rcases htref_or with h | h
    · rw [h, hmir12]
    · rw [h, hmir21, Finset.pair_comm]
  rw [hpair]
  ext K
  rw [mem_S_bl heven hb, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨L, hLmap, hLsc, rfl⟩
    have hlen : L.1.length = 2 := by
      have := congrArg List.length hLmap
      simpa using this
    match hL : L.1 with
    | [a, b] =>
      rw [hL] at hLmap hLsc
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hLmap
      rw [signChanges_cons_cons, signChanges_singleton, add_zero] at hLsc
      rcases Int.natAbs_eq_iff.mp hLmap.1 with rfl | rfl <;>
        rcases Int.natAbs_eq_iff.mp hLmap.2 with rfl | rfl
      · simp at hLsc
      · exact Or.inl (by rw [TwoBridgeKnot.ofEvenCF_eq_iff, hL]; exact Or.inl rfl)
      · exact Or.inr (by rw [TwoBridgeKnot.ofEvenCF_eq_iff, hL]; exact Or.inl rfl)
      · simp at hLsc
    | [] => simp [hL] at hlen
    | [_] => simp [hL] at hlen
    | _ :: _ :: _ :: _ => simp [hL] at hlen
  · rintro (rfl | rfl)
    · exact ⟨L₁, rfl, signChanges_one_neg_one, rfl⟩
    · refine ⟨L₂, rfl, ?_, rfl⟩
      change signChanges [-1, 1] = 1
      rw [signChanges_cons_cons, signChanges_singleton]
      simp

private theorem ofEvenCF_negReverse (L : EvenCFList) :
    TwoBridgeKnot.ofEvenCF L.negReverse = TwoBridgeKnot.ofEvenCF L := by
  rw [TwoBridgeKnot.ofEvenCF_eq_iff]
  exact Or.inr (EvenCFList.negReverse_val L)

/-- Reversing the list `b` does not change `S_bl b ℓ`. -/
theorem S_bl_reverse (b : List ℕ) (ℓ : ℕ) : S_bl b.reverse ℓ = S_bl b ℓ := by
  by_cases h : Even b.length ∧ ∀ x ∈ b, 1 ≤ x
  · have hrev : Even b.reverse.length ∧ ∀ x ∈ b.reverse, 1 ≤ x :=
      ⟨by simpa using h.1, fun x hx ↦ h.2 x (List.mem_reverse.mp hx)⟩
    ext K
    rw [mem_S_bl hrev.1 hrev.2, mem_S_bl h.1 h.2]
    constructor
    · rintro ⟨L, hLmap, hLsc, rfl⟩
      refine ⟨L.negReverse, ?_, ?_, (ofEvenCF_negReverse L).symm⟩
      · rw [EvenCFList.negReverse_val, List.map_reverse, list_natAbs_map_neg, hLmap,
          List.reverse_reverse]
      · rw [EvenCFList.negReverse_val, signChanges_reverse, signChanges_map_neg, hLsc]
    · rintro ⟨L, hLmap, hLsc, rfl⟩
      refine ⟨L.negReverse, ?_, ?_, (ofEvenCF_negReverse L).symm⟩
      · rw [EvenCFList.negReverse_val, List.map_reverse, list_natAbs_map_neg, hLmap]
      · rw [EvenCFList.negReverse_val, signChanges_reverse, signChanges_map_neg, hLsc]
  · unfold S_bl
    split_ifs with h1
    · exact absurd ⟨by simpa using h1.1, fun x hx ↦ h1.2 x (List.mem_reverse.mpr hx)⟩ h
    · rfl

/-- Distinct unordered pairs `{b, b.reverse}` or distinct sign-change counts yield disjoint sets
`S_bl`. -/
theorem disjoint_S_bl_of_ne {b₁ b₂ : List ℕ} (he₁ : Even b₁.length) (hb₁ : ∀ x ∈ b₁, 1 ≤ x)
    (he₂ : Even b₂.length) (hb₂ : ∀ x ∈ b₂, 1 ≤ x) {ℓ₁ ℓ₂ : ℕ}
    (hne : (b₁ ≠ b₂ ∧ b₁ ≠ b₂.reverse) ∨ ℓ₁ ≠ ℓ₂) :
    Disjoint (S_bl b₁ ℓ₁) (S_bl b₂ ℓ₂) := by
  rw [Finset.disjoint_left]
  intro K hK₁ hK₂
  obtain ⟨L₁, hL₁map, hL₁sc, hK₁eq⟩ := (mem_S_bl he₁ hb₁).mp hK₁
  obtain ⟨L₂, hL₂map, hL₂sc, hK₂eq⟩ := (mem_S_bl he₂ hb₂).mp hK₂
  have heq : TwoBridgeKnot.ofEvenCF L₁ = TwoBridgeKnot.ofEvenCF L₂ := hK₁eq.symm.trans hK₂eq
  rcases hne with ⟨hne1, hne2⟩ | hℓne
  · rcases (TwoBridgeKnot.ofEvenCF_eq_iff L₁ L₂).mp heq with h | h
    · exact hne1 (by rw [← hL₁map, h, hL₂map])
    · apply hne2
      rw [← hL₁map, h, List.map_reverse, list_natAbs_map_neg, hL₂map]
  · apply hℓne
    have hsc₁ : knotSignChanges K = ℓ₁ := by
      rw [hK₁eq, knotSignChanges_ofEvenCF, hL₁sc]
    have hsc₂ : knotSignChanges K = ℓ₂ := by
      rw [hK₂eq, knotSignChanges_ofEvenCF, hL₂sc]
    exact hsc₁.symm.trans hsc₂

private theorem knotOfSignVec_eq_iff {b : List ℕ} (heven : Even b.length)
    (hb : ∀ x ∈ b, 1 ≤ x) {s₁ s₂ : List Bool}
    (hs₁ : s₁.length = b.length) (hs₂ : s₂.length = b.length) :
    knotOfSignVec b heven hb s₁ = knotOfSignVec b heven hb s₂ ↔
      s₁ = s₂ ∨ (b = b.reverse ∧ s₁ = (s₂.map (fun x ↦ !x)).reverse) := by
  rw [knotOfSignVec_of_eq heven hb hs₁, knotOfSignVec_of_eq heven hb hs₂,
    TwoBridgeKnot.ofEvenCF_eq_iff, mkEvenCF_val, mkEvenCF_val, applySigns_neg_reverse hs₂.symm]
  constructor
  · rintro (h | h)
    · exact Or.inl (applySigns_injective hs₁.symm hs₂.symm hb h).2
    · have hlen2 : b.reverse.length = (s₂.map (fun x ↦ !x)).reverse.length := by
        simp [hs₂]
      exact Or.inr (applySigns_injective hs₁.symm hlen2 hb h)
  · rintro (rfl | ⟨hrev, rfl⟩)
    · exact Or.inl rfl
    · right
      conv_lhs => rw [hrev]

/-- Cardinality of `S_bl b ℓ` when `b` is not palindromic. -/
theorem card_S_bl_of_ne_reverse {b : List ℕ} {m ℓ : ℕ} (hm : 1 ≤ m) (hlen : b.length = 2 * m)
    (hb : ∀ x ∈ b, 1 ≤ x) (hne : b ≠ b.reverse) :
    (S_bl b ℓ).card = 2 * (2 * m - 1).choose ℓ := by
  classical
  have heven : Even b.length := ⟨m, by omega⟩
  rw [S_bl_eq_image heven hb ℓ, Finset.card_image_of_injOn]
  · rw [hlen, card_signVecs (by omega)]
  · intro s₁ hs₁ s₂ hs₂ hEq
    have h1 := (mem_signVecs.mp hs₁).1
    have h2 := (mem_signVecs.mp hs₂).1
    rcases (knotOfSignVec_eq_iff heven hb h1 h2).mp hEq with rfl | ⟨hrev, -⟩
    · rfl
    · exact absurd hrev hne

private theorem two_mul_card_S_bl_of_eq_reverse {b : List ℕ} {m ℓ : ℕ}
    (hlen : b.length = 2 * m) (hb : ∀ x ∈ b, 1 ≤ x) (heq : b = b.reverse) :
    2 * (S_bl b ℓ).card =
      (signVecs (2 * m) ℓ).card +
        ((signVecs (2 * m) ℓ).filter (fun s ↦ s = (s.map (fun x ↦ !x)).reverse)).card := by
  classical
  have heven : Even b.length := ⟨m, by omega⟩
  have hburn :=
    two_mul_sum_image_of_involution
      (S := signVecs b.length ℓ)
      (τ := fun s ↦ (s.map (fun x ↦ !x)).reverse)
      (f := knotOfSignVec b heven hb)
      (w := fun _ ↦ 1)
      (fun s hs ↦ by
        obtain ⟨hslen, hssc⟩ := mem_signVecs.mp hs
        exact mem_signVecs.mpr
          ⟨by simp [hslen], by rw [signChangesBool_reverse, signChangesBool_map_not, hssc]⟩)
      (fun s _ ↦ by
        rw [List.map_reverse, List.reverse_reverse, list_map_not_not])
      (fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [knotOfSignVec_eq_iff heven hb (mem_signVecs.mp hs₁).1 (mem_signVecs.mp hs₂).1]
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨heq, h⟩)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hburn
  rw [S_bl_eq_image heven hb ℓ, ← hlen]
  exact hburn

/-- Cardinality of `S_bl b (2 * l)` when `b` is palindromic of length `2 * m`. -/
theorem card_S_bl_of_eq_reverse_even {b : List ℕ} {m l : ℕ} (hm : 1 ≤ m)
    (hlen : b.length = 2 * m) (hb : ∀ x ∈ b, 1 ≤ x) (heq : b = b.reverse) :
    (S_bl b (2 * l)).card = (2 * m - 1).choose (2 * l) := by
  have h := two_mul_card_S_bl_of_eq_reverse hlen hb heq (ℓ := 2 * l)
  rw [card_signVecs (by omega), card_signVecs_antiPalindromic_even hm (2 * l) ⟨l, by omega⟩,
    add_zero] at h
  omega

/-- Cardinality of `S_bl b (2 * l + 1)` when `b` is palindromic of length `2 * m`. -/
theorem card_S_bl_of_eq_reverse_odd {b : List ℕ} {m l : ℕ} (hm : 1 ≤ m)
    (hlen : b.length = 2 * m) (hb : ∀ x ∈ b, 1 ≤ x) (heq : b = b.reverse) :
    (S_bl b (2 * l + 1)).card = (2 * m - 1).choose (2 * l + 1) + (m - 1).choose l := by
  have h := two_mul_card_S_bl_of_eq_reverse hlen hb heq (ℓ := 2 * l + 1)
  rw [card_signVecs (by omega), card_signVecs_antiPalindromic_odd hm l] at h
  omega

/-! ### Slice counting theorems and double-sum decompositions -/

/-- The finite set of $2$-bridge knots with crossing number `c`, sign-change count `ℓ`, and
genus `m`. -/
noncomputable def knotsSlice (c ℓ m : ℕ) : Finset TwoBridgeKnot :=
  (twoBridgeKnotsWithCrossings c).filter (fun K ↦ knotSignChanges K = ℓ ∧ K.genus = m)

/-- Membership in `knotsSlice c ℓ m`. -/
@[simp]
theorem mem_knotsSlice {c ℓ m : ℕ} {K : TwoBridgeKnot} :
    K ∈ knotsSlice c ℓ m ↔ K.crossingNumber = c ∧ knotSignChanges K = ℓ ∧ K.genus = m := by
  simp [knotsSlice]

private theorem mem_knotsSlice_iff_exists_comp {c ℓ m : ℕ} (hpar : ℓ % 2 = c % 2)
    {K : TwoBridgeKnot} :
    K ∈ knotsSlice c ℓ m ↔
      ∃ b ∈ compositions ((c + ℓ) / 2) (2 * m), K ∈ S_bl b ℓ := by
  constructor
  · intro hK
    obtain ⟨hcK, hℓK, hmK⟩ := mem_knotsSlice.mp hK
    obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
    rw [TwoBridgeKnot.crossingNumber_ofEvenCF, two_mul_natAbs_sum] at hcK
    rw [knotSignChanges_ofEvenCF] at hℓK
    rw [TwoBridgeKnot.genus_ofEvenCF] at hmK
    obtain ⟨r, hr⟩ := L.2.1
    have hlen : L.1.length = 2 * m := by omega
    have hle : signChanges L.1 ≤ 2 * (L.1.map Int.natAbs).sum := by
      simpa [two_mul_natAbs_sum] using signChanges_le_sum_two_mul_natAbs L.2.2
    refine ⟨L.1.map Int.natAbs, ?_, ?_⟩
    · rw [mem_compositions]
      refine ⟨by simp [hlen], ?_, by omega⟩
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact Int.natAbs_pos.mpr (L.2.2 a ha)
    · rw [mem_S_bl ⟨m, by simp [hlen]; omega⟩]
      · exact ⟨L, rfl, hℓK, rfl⟩
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact Int.natAbs_pos.mpr (L.2.2 a ha)
  · rintro ⟨b, hbcomp, hKS⟩
    obtain ⟨hblen, hbpos, hbsum⟩ := mem_compositions.mp hbcomp
    have heven : Even b.length := ⟨m, by omega⟩
    obtain ⟨L, hLmap, hLsc, rfl⟩ := (mem_S_bl heven hbpos).mp hKS
    rw [mem_knotsSlice, TwoBridgeKnot.crossingNumber_ofEvenCF, two_mul_natAbs_sum, hLmap,
      hLsc, hbsum, knotSignChanges_ofEvenCF, hLsc, TwoBridgeKnot.genus_ofEvenCF]
    have hLlen : L.1.length = 2 * m := by
      have := congrArg List.length hLmap
      simpa [hblen] using this
    exact ⟨by omega, rfl, by omega⟩

private noncomputable def orbitRep (u : Finset (List ℕ)) : List ℕ :=
  if h : u.Nonempty then Classical.choose h else []

private theorem orbitRep_mem {u : Finset (List ℕ)} (hu : u.Nonempty) : orbitRep u ∈ u := by
  unfold orbitRep
  split_ifs
  exact Classical.choose_spec hu

private theorem S_bl_orbitRep_pair (b : List ℕ) (ℓ : ℕ) :
    S_bl (orbitRep ({b, b.reverse} : Finset (List ℕ))) ℓ = S_bl b ℓ := by
  have hmem := orbitRep_mem (Finset.insert_nonempty b {b.reverse})
  rcases Finset.mem_insert.mp hmem with h | h
  · rw [h]
  · rw [Finset.mem_singleton.mp h, S_bl_reverse]

/-- Exact relation between `2 * (knotsSlice c ℓ m).card` and the sum of `S_bl` cardinalities over
compositions. -/
theorem two_mul_card_knotsSlice_eq {c ℓ m : ℕ} (hpar : ℓ % 2 = c % 2) :
    2 * (knotsSlice c ℓ m).card =
      ∑ b ∈ compositions ((c + ℓ) / 2) (2 * m),
        (if b = b.reverse then 2 else 1) * (S_bl b ℓ).card := by
  classical
  let C := compositions ((c + ℓ) / 2) (2 * m)
  let orb : List ℕ → Finset (List ℕ) := fun b ↦ {b, b.reverse}
  have horb_eq : ∀ b₁ b₂ : List ℕ, orb b₁ = orb b₂ ↔ b₁ = b₂ ∨ b₁ = b₂.reverse := by
    intro b₁ b₂
    constructor
    · intro h
      have hmem : b₁ ∈ orb b₂ := h ▸ Finset.mem_insert_self b₁ {b₁.reverse}
      simpa [orb] using hmem
    · rintro (rfl | rfl)
      · rfl
      · simp [orb, Finset.pair_comm]
  have hslice_eq :
      knotsSlice c ℓ m = (C.image orb).biUnion (fun u ↦ S_bl (orbitRep u) ℓ) := by
    ext K
    rw [mem_knotsSlice_iff_exists_comp hpar, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hb, hK⟩
      refine ⟨orb b, Finset.mem_image_of_mem orb hb, ?_⟩
      rwa [S_bl_orbitRep_pair]
    · rintro ⟨u, hu, hK⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      rw [S_bl_orbitRep_pair] at hK
      exact ⟨b, hb, hK⟩
  have hdisj : Set.PairwiseDisjoint (C.image orb : Set (Finset (List ℕ)))
      (fun u ↦ S_bl (orbitRep u) ℓ) := by
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hu₂
    change Disjoint (S_bl (orbitRep (orb b₁)) ℓ) (S_bl (orbitRep (orb b₂)) ℓ)
    rw [S_bl_orbitRep_pair, S_bl_orbitRep_pair]
    obtain ⟨hlen₁, hpos₁, -⟩ := mem_compositions.mp hb₁
    obtain ⟨hlen₂, hpos₂, -⟩ := mem_compositions.mp hb₂
    refine disjoint_S_bl_of_ne ⟨m, by omega⟩ hpos₁ ⟨m, by omega⟩ hpos₂ (Or.inl ?_)
    have hnot : ¬ (b₁ = b₂ ∨ b₁ = b₂.reverse) := fun h ↦ hne ((horb_eq b₁ b₂).mpr h)
    tauto
  have hcard :
      (knotsSlice c ℓ m).card = ∑ u ∈ C.image orb, (S_bl (orbitRep u) ℓ).card := by
    rw [hslice_eq, Finset.card_biUnion hdisj]
  have hburn :=
    two_mul_sum_image_of_involution
      (S := C) (τ := List.reverse) (f := orb) (w := fun u ↦ (S_bl (orbitRep u) ℓ).card)
      (fun b hb ↦ reverse_mem_compositions hb)
      (fun b _ ↦ List.reverse_reverse b)
      (fun b₁ _ b₂ _ ↦ horb_eq b₁ b₂)
  rw [hcard, hburn]
  have hrew :
      ∀ b, (S_bl (orbitRep (orb b)) ℓ).card = (S_bl b ℓ).card := fun b ↦ by
    rw [S_bl_orbitRep_pair]
  simp only [hrew]
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> omega

/-- Exact slice count for even crossing number `2 * k` and even sign-change count `2 * l`. -/
theorem card_knotsSlice_even {k l m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (knotsSlice (2 * k) (2 * l) m).card =
      (k + l - 1).choose (2 * m - 1) * (2 * m - 1).choose (2 * l) := by
  have h := two_mul_card_knotsSlice_eq (c := 2 * k) (ℓ := 2 * l) (m := m) (by omega)
  have hdiv : (2 * k + 2 * l) / 2 = k + l := by omega
  rw [hdiv] at h
  have hsum :
      ∑ b ∈ compositions (k + l) (2 * m),
        (if b = b.reverse then 2 else 1) * (S_bl b (2 * l)).card =
      ∑ _b ∈ compositions (k + l) (2 * m), 2 * (2 * m - 1).choose (2 * l) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨hlen, hpos, -⟩ := mem_compositions.mp hb
    split_ifs with hrev
    · rw [card_S_bl_of_eq_reverse_even hm hlen hpos hrev]
    · rw [card_S_bl_of_ne_reverse hm hlen hpos hrev, one_mul]
  rw [hsum, Finset.sum_const, smul_eq_mul, card_compositions (by omega) (by omega)] at h
  linarith

/-- Exact slice count for odd crossing number `2 * k + 1` and odd sign-change count `2 * l + 1`. -/
theorem card_knotsSlice_odd {k l m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (knotsSlice (2 * k + 1) (2 * l + 1) m).card =
      (k + l).choose (2 * m - 1) * (2 * m - 1).choose (2 * l + 1) +
        if Even (k + l + 1) then ((k + l - 1) / 2).choose (m - 1) * (m - 1).choose l else 0 := by
  have h := two_mul_card_knotsSlice_eq (c := 2 * k + 1) (ℓ := 2 * l + 1) (m := m) (by omega)
  have hdiv : (2 * k + 1 + (2 * l + 1)) / 2 = k + l + 1 := by omega
  rw [hdiv] at h
  have hsum :
      ∑ b ∈ compositions (k + l + 1) (2 * m),
        (if b = b.reverse then 2 else 1) * (S_bl b (2 * l + 1)).card =
      ∑ b ∈ compositions (k + l + 1) (2 * m),
        (2 * (2 * m - 1).choose (2 * l + 1) +
          if b = b.reverse then 2 * (m - 1).choose l else 0) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨hlen, hpos, -⟩ := mem_compositions.mp hb
    split_ifs with hrev
    · rw [card_S_bl_of_eq_reverse_odd hm hlen hpos hrev]
      ring
    · rw [card_S_bl_of_ne_reverse hm hlen hpos hrev]
      ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    card_compositions (by omega) (by omega), Nat.add_sub_cancel, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul] at h
  split_ifs with he
  · obtain ⟨M, hM⟩ := he
    have hM1 : 1 ≤ M := by omega
    have h2M : k + l + 1 = 2 * M := by omega
    have hMsub : M - 1 = (k + l - 1) / 2 := by omega
    rw [h2M, card_compositions_palindromic_even hM1 hm, hMsub] at h
    linarith
  · have hodd : Odd (k + l + 1) := Nat.not_even_iff_odd.mp he
    rw [card_compositions_palindromic_odd hodd, zero_mul, add_zero] at h
    linarith

private noncomputable def knotOfCompSign (p : List ℕ × List Bool) : TwoBridgeKnot :=
  if h : Even p.1.length ∧ (∀ x ∈ p.1, 1 ≤ x) ∧ p.2.length = p.1.length then
    TwoBridgeKnot.ofEvenCF
      (mkEvenCF (applySigns p.1 p.2) (by rw [applySigns_length h.2.2.symm]; exact h.1)
        (applySigns_ne_zero h.2.1))
  else
    TwoBridgeKnot.unknot

private theorem knotOfCompSign_of_cond {p : List ℕ × List Bool}
    (h : Even p.1.length ∧ (∀ x ∈ p.1, 1 ≤ x) ∧ p.2.length = p.1.length) :
    knotOfCompSign p =
      TwoBridgeKnot.ofEvenCF
        (mkEvenCF (applySigns p.1 p.2) (by rw [applySigns_length h.2.2.symm]; exact h.1)
          (applySigns_ne_zero h.2.1)) := by
  unfold knotOfCompSign
  split_ifs
  rfl

/-- Exact slice count of amphicheiral $2$-bridge knots for even crossing number `2 * k` and even
sign-change count `2 * l`. -/
theorem card_amphicheiral_slice_even {k l m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ((knotsSlice (2 * k) (2 * l) m).filter TwoBridgeKnot.IsAmphicheiral).card =
      if Even (k + l) then ((k + l) / 2 - 1).choose (m - 1) * (m - 1).choose l else 0 := by
  let Cpal := (compositions (k + l) (2 * m)).filter (fun b ↦ b = b.reverse)
  let Spal := (signVecs (2 * m) (2 * l)).filter (fun s ↦ s = s.reverse)
  let P := Cpal ×ˢ Spal
  have hP_prop :
      ∀ p ∈ P,
        p.1.length = 2 * m ∧ (∀ x ∈ p.1, 1 ≤ x) ∧ p.1.sum = k + l ∧ p.1 = p.1.reverse ∧
          p.2.length = 2 * m ∧ signChangesBool p.2 = 2 * l ∧ p.2 = p.2.reverse := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hb, hs⟩
    rcases Finset.mem_filter.mp hb with ⟨hbcomp, hbrev⟩
    rcases Finset.mem_filter.mp hs with ⟨hsvec, hsrev⟩
    rcases mem_compositions.mp hbcomp with ⟨hblen, hbpos, hbsum⟩
    rcases mem_signVecs.mp hsvec with ⟨hslen, hssc⟩
    exact ⟨hblen, hbpos, hbsum, hbrev, hslen, hssc, hsrev⟩
  have hP_cond :
      ∀ p ∈ P, Even p.1.length ∧ (∀ x ∈ p.1, 1 ≤ x) ∧ p.2.length = p.1.length := by
    intro p hp
    rcases hP_prop p hp with ⟨hblen, hbpos, -, -, hslen, -, -⟩
    exact ⟨⟨m, by omega⟩, hbpos, by omega⟩
  have himg :
      (knotsSlice (2 * k) (2 * l) m).filter TwoBridgeKnot.IsAmphicheiral =
        P.image knotOfCompSign := by
    ext K
    simp only [Finset.mem_filter, mem_knotsSlice, Finset.mem_image]
    constructor
    · rintro ⟨⟨hcK, hℓK, hmK⟩, hamp⟩
      obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
      rw [TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff] at hamp
      rw [TwoBridgeKnot.crossingNumber_ofEvenCF, two_mul_natAbs_sum] at hcK
      rw [knotSignChanges_ofEvenCF] at hℓK
      rw [TwoBridgeKnot.genus_ofEvenCF] at hmK
      obtain ⟨r, hr⟩ := L.2.1
      have hlen : L.1.length = 2 * m := by omega
      obtain ⟨b, s, rfl, hslen, hbpos, happ⟩ := exists_applySigns_eq L.2.2
      have hblen : (L.1.map Int.natAbs).length = 2 * m := by simpa using hlen
      have hle : signChanges L.1 ≤ 2 * (L.1.map Int.natAbs).sum := by
        simpa [two_mul_natAbs_sum] using signChanges_le_sum_two_mul_natAbs L.2.2
      have hbsum : (L.1.map Int.natAbs).sum = k + l := by omega
      have hssc : signChangesBool s = 2 * l := by
        rw [← applySigns_signChanges hslen.symm hbpos, happ, hℓK]
      have hrev_app :
          applySigns (L.1.map Int.natAbs) s =
            applySigns (L.1.map Int.natAbs).reverse s.reverse := by
        rw [← applySigns_reverse hslen.symm, happ, ← hamp]
      have ⟨hbrev, hsrev⟩ :=
        applySigns_injective hslen.symm (by simp [hslen]) hbpos hrev_app
      refine ⟨(L.1.map Int.natAbs, s), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨mem_compositions.mpr ⟨hblen, hbpos, hbsum⟩, hbrev⟩
        · exact Finset.mem_filter.mpr
            ⟨mem_signVecs.mpr ⟨by simpa [hblen] using hslen, hssc⟩, hsrev⟩
      · have hcond : Even (L.1.map Int.natAbs).length ∧
            (∀ x ∈ L.1.map Int.natAbs, 1 ≤ x) ∧ s.length = (L.1.map Int.natAbs).length :=
          ⟨⟨m, by omega⟩, hbpos, hslen⟩
        rw [knotOfCompSign_of_cond hcond]
        congr 1
        exact Subtype.ext happ
    · rintro ⟨p, hp, rfl⟩
      rcases hP_prop p hp with ⟨hblen, hbpos, hbsum, hbrev, hslen, hssc, hsrev⟩
      have hcond := hP_cond p hp
      rw [knotOfCompSign_of_cond hcond]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [TwoBridgeKnot.crossingNumber_ofEvenCF, mkEvenCF_val, two_mul_natAbs_sum,
          applySigns_map_natAbs hcond.2.2.symm, applySigns_signChanges hcond.2.2.symm hbpos,
          hbsum, hssc]
        omega
      · rw [knotSignChanges_ofEvenCF, mkEvenCF_val,
          applySigns_signChanges hcond.2.2.symm hbpos, hssc]
      · rw [TwoBridgeKnot.genus_ofEvenCF, mkEvenCF_val, applySigns_length hcond.2.2.symm, hblen]
        omega
      · rw [TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff, mkEvenCF_val,
          applySigns_reverse hcond.2.2.symm]
        conv_lhs => rw [hbrev, hsrev]
  have hburn :=
    two_mul_sum_image_of_involution
      (S := P) (τ := fun p ↦ (p.1, p.2.map (fun x ↦ !x))) (f := knotOfCompSign) (w := fun _ ↦ 1)
      (fun p hp ↦ by
        rcases hP_prop p hp with ⟨hblen, hbpos, hbsum, hbrev, hslen, hssc, hsrev⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨mem_compositions.mpr ⟨hblen, hbpos, hbsum⟩, hbrev⟩
        · refine Finset.mem_filter.mpr
            ⟨mem_signVecs.mpr ⟨by simp [hslen], by rw [signChangesBool_map_not, hssc]⟩, ?_⟩
          dsimp only
          rw [← List.map_reverse]
          exact congrArg (List.map (fun x ↦ !x)) hsrev)
      (fun p _ ↦ by
        ext1
        · rfl
        · exact list_map_not_not p.2)
      (fun p₁ hp₁ p₂ hp₂ ↦ by
        have hc₁ := hP_cond p₁ hp₁
        have hc₂ := hP_cond p₂ hp₂
        rcases hP_prop p₂ hp₂ with ⟨-, -, -, hb₂rev, -, -, hs₂rev⟩
        rw [knotOfCompSign_of_cond hc₁, knotOfCompSign_of_cond hc₂,
          TwoBridgeKnot.ofEvenCF_eq_iff, mkEvenCF_val, mkEvenCF_val,
          applySigns_neg_reverse hc₂.2.2.symm, ← hb₂rev, ← List.map_reverse, ← hs₂rev]
        constructor
        · rintro (h | h)
          · rcases applySigns_injective hc₁.2.2.symm hc₂.2.2.symm hc₁.2.1 h with ⟨h1, h2⟩
            exact Or.inl (Prod.ext h1 h2)
          · have hlen2 : p₂.1.length = (p₂.2.map (fun x ↦ !x)).length := by
              simpa using hc₂.2.2.symm
            rcases applySigns_injective hc₁.2.2.symm hlen2 hc₁.2.1 h with ⟨h1, h2⟩
            exact Or.inr (Prod.ext h1 h2)
        · rintro (rfl | h)
          · exact Or.inl rfl
          · right
            cases p₁; cases p₂
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rfl)
  have hnofix : P.filter (fun p ↦ p = (p.1, p.2.map (fun x ↦ !x))) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hp hfix
    have hs2 : p.2 = p.2.map (fun x ↦ !x) := congrArg Prod.snd hfix
    have hslen : p.2.length = 2 * m := (hP_prop p hp).2.2.2.2.1
    cases h : p.2 with
    | nil => simp [h] at hslen; omega
    | cons a t =>
      rw [h] at hs2
      have ha : a = !a := by simpa using congrArg List.head? hs2
      cases a <;> simp at ha
  rw [himg]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hnofix, Finset.card_empty, add_zero] at hburn
  have hPcard : P.card = Cpal.card * Spal.card := Finset.card_product Cpal Spal
  rw [hPcard, card_signVecs_palindromic_even hm l] at hburn
  split_ifs with he
  · obtain ⟨M, hM⟩ := he
    have hM1 : 1 ≤ M := by omega
    have h2M : k + l = 2 * M := by omega
    have hCpal : Cpal.card = (M - 1).choose (m - 1) := by
      dsimp only [Cpal]
      rw [h2M, card_compositions_palindromic_even hM1 hm]
    rw [hCpal] at hburn
    have hdiv : (k + l) / 2 = M := by omega
    rw [hdiv]
    linarith
  · have hodd : Odd (k + l) := Nat.not_even_iff_odd.mp he
    have hCpal : Cpal.card = 0 := card_compositions_palindromic_odd hodd
    rw [hCpal, zero_mul] at hburn
    omega

private theorem two_mul_genus_le_sum_even {k : ℕ} {K : TwoBridgeKnot}
    (hc : K.crossingNumber = 2 * k) :
    2 * K.genus ≤ k + knotSignChanges K / 2 := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [TwoBridgeKnot.crossingNumber_ofEvenCF, two_mul_natAbs_sum] at hc
  rw [TwoBridgeKnot.genus_ofEvenCF, knotSignChanges_ofEvenCF]
  obtain ⟨r, hr⟩ := L.2.1
  have hle_sum : L.1.length ≤ (L.1.map Int.natAbs).sum := by
    have haux : ∀ xs : List ℤ, (∀ a ∈ xs, a ≠ 0) → xs.length ≤ (xs.map Int.natAbs).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a t ih =>
        have ha : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (hxs a List.mem_cons_self)
        have ht := ih (fun x hx ↦ hxs x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact haux L.1 L.2.2
  have hle_sc : signChanges L.1 ≤ 2 * (L.1.map Int.natAbs).sum := by
    simpa [two_mul_natAbs_sum] using signChanges_le_sum_two_mul_natAbs L.2.2
  omega

private theorem two_mul_genus_le_sum_odd {k : ℕ} {K : TwoBridgeKnot}
    (hc : K.crossingNumber = 2 * k + 1) :
    2 * K.genus ≤ k + knotSignChanges K / 2 + 1 := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [TwoBridgeKnot.crossingNumber_ofEvenCF, two_mul_natAbs_sum] at hc
  rw [TwoBridgeKnot.genus_ofEvenCF, knotSignChanges_ofEvenCF]
  obtain ⟨r, hr⟩ := L.2.1
  have hle_sum : L.1.length ≤ (L.1.map Int.natAbs).sum := by
    have haux : ∀ xs : List ℤ, (∀ a ∈ xs, a ≠ 0) → xs.length ≤ (xs.map Int.natAbs).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a t ih =>
        have ha : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (hxs a List.mem_cons_self)
        have ht := ih (fun x hx ↦ hxs x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact haux L.1 L.2.2
  have hle_sc : signChanges L.1 ≤ 2 * (L.1.map Int.natAbs).sum := by
    simpa [two_mul_natAbs_sum] using signChanges_le_sum_two_mul_natAbs L.2.2
  omega

private theorem sum_even_eq_double_sum {k : ℕ} (hk : 2 ≤ k) (P : TwoBridgeKnot → Prop)
    [DecidablePred P] (w : TwoBridgeKnot → ℕ) :
    ∑ K ∈ (twoBridgeKnotsWithCrossings (2 * k)).filter P, w K =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        ∑ K ∈ (knotsSlice (2 * k) (2 * l) m).filter P, w K := by
  let S := (twoBridgeKnotsWithCrossings (2 * k)).filter P
  have hl_maps : ∀ K ∈ S, knotSignChanges K / 2 ∈ Finset.range k := by
    intro K hK
    have hc : K.crossingNumber = 2 * k :=
      mem_twoBridgeKnotsWithCrossings.mp (Finset.mem_of_mem_filter K hK)
    have hne : K ≠ TwoBridgeKnot.unknot := by
      intro h0
      rw [h0, TwoBridgeKnot.crossingNumber_unknot] at hc
      omega
    have hle := knotSignChanges_le_crossingNumber_sub_two hne
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hl_maps]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let Sl := S.filter (fun K ↦ knotSignChanges K / 2 = l)
  have hm_maps : ∀ K ∈ Sl, K.genus ∈ Finset.Icc (l + 1) ((k + l) / 2) := by
    intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hKS, hKl⟩
    have hc : K.crossingNumber = 2 * k :=
      mem_twoBridgeKnotsWithCrossings.mp (Finset.mem_of_mem_filter K hKS)
    have hne : K ≠ TwoBridgeKnot.unknot := by
      intro h0
      rw [h0, TwoBridgeKnot.crossingNumber_unknot] at hc
      omega
    have hpar : knotSignChanges K % 2 = 0 := by
      have hp := knotSignChanges_parity (K := K)
      omega
    have hsc_le := knotSignChanges_le_two_mul_genus_sub_one hne
    have hg1 := one_le_genus_of_ne_unknot hne
    have hg_le := two_mul_genus_le_sum_even hc
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hm_maps]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext K
  simp only [Sl, S, Finset.mem_filter, mem_twoBridgeKnotsWithCrossings, mem_knotsSlice]
  constructor
  · rintro ⟨⟨⟨hc, hP⟩, hdiv⟩, hm⟩
    have hpar : knotSignChanges K % 2 = 0 := by
      have hp := knotSignChanges_parity (K := K)
      omega
    exact ⟨⟨hc, by omega, hm⟩, hP⟩
  · rintro ⟨⟨hc, hℓ, hm⟩, hP⟩
    exact ⟨⟨⟨hc, hP⟩, by omega⟩, hm⟩

private theorem sum_odd_eq_double_sum {k : ℕ} (hk : 1 ≤ k) (w : TwoBridgeKnot → ℕ) :
    ∑ K ∈ twoBridgeKnotsWithCrossings (2 * k + 1), w K =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        ∑ K ∈ knotsSlice (2 * k + 1) (2 * l + 1) m, w K := by
  let S := twoBridgeKnotsWithCrossings (2 * k + 1)
  have hl_maps : ∀ K ∈ S, knotSignChanges K / 2 ∈ Finset.range k := by
    intro K hK
    have hc : K.crossingNumber = 2 * k + 1 := mem_twoBridgeKnotsWithCrossings.mp hK
    have hne : K ≠ TwoBridgeKnot.unknot := by
      intro h0
      rw [h0, TwoBridgeKnot.crossingNumber_unknot] at hc
      omega
    have hle := knotSignChanges_le_crossingNumber_sub_two hne
    have hpar : knotSignChanges K % 2 = 1 := by
      have hp := knotSignChanges_parity (K := K)
      omega
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hl_maps]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let Sl := S.filter (fun K ↦ knotSignChanges K / 2 = l)
  have hm_maps : ∀ K ∈ Sl, K.genus ∈ Finset.Icc (l + 1) ((k + l + 1) / 2) := by
    intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hKS, hKl⟩
    have hc : K.crossingNumber = 2 * k + 1 := mem_twoBridgeKnotsWithCrossings.mp hKS
    have hne : K ≠ TwoBridgeKnot.unknot := by
      intro h0
      rw [h0, TwoBridgeKnot.crossingNumber_unknot] at hc
      omega
    have hpar : knotSignChanges K % 2 = 1 := by
      have hp := knotSignChanges_parity (K := K)
      omega
    have hsc_le := knotSignChanges_le_two_mul_genus_sub_one hne
    have hg1 := one_le_genus_of_ne_unknot hne
    have hg_le := two_mul_genus_le_sum_odd hc
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hm_maps]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext K
  simp only [Sl, S, Finset.mem_filter, mem_twoBridgeKnotsWithCrossings, mem_knotsSlice]
  constructor
  · rintro ⟨⟨hc, hdiv⟩, hm⟩
    have hpar : knotSignChanges K % 2 = 1 := by
      have hp := knotSignChanges_parity (K := K)
      omega
    exact ⟨hc, by omega, hm⟩
  · rintro ⟨hc, hℓ, hm⟩
    exact ⟨⟨hc, by omega⟩, hm⟩

/-- Double-sum decomposition of `TK (2 * k)` over sign-change counts and genera. -/
theorem TK_even_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    TK (2 * k) =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        (knotsSlice (2 * k) (2 * l) m).card := by
  simpa [TK] using sum_even_eq_double_sum hk (fun _ ↦ True) (fun _ ↦ 1)

/-- Double-sum decomposition of `TG (2 * k)` over sign-change counts and genera. -/
theorem TG_even_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    TG (2 * k) =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        m * (knotsSlice (2 * k) (2 * l) m).card := by
  have h := sum_even_eq_double_sum hk (fun _ ↦ True) TwoBridgeKnot.genus
  simp only [Finset.filter_true] at h
  rw [TG, h]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    ∑ K ∈ knotsSlice (2 * k) (2 * l) m, K.genus
      = ∑ _K ∈ knotsSlice (2 * k) (2 * l) m, m :=
          Finset.sum_congr rfl fun K hK ↦ (mem_knotsSlice.mp hK).2.2
    _ = m * (knotsSlice (2 * k) (2 * l) m).card := by simp [mul_comm]

/-- Double-sum decomposition of `TK (2 * k + 1)` over sign-change counts and genera. -/
theorem TK_odd_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    TK (2 * k + 1) =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        (knotsSlice (2 * k + 1) (2 * l + 1) m).card := by
  simpa [TK] using sum_odd_eq_double_sum hk (fun _ ↦ 1)

/-- Double-sum decomposition of `TG (2 * k + 1)` over sign-change counts and genera. -/
theorem TG_odd_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    TG (2 * k + 1) =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * (knotsSlice (2 * k + 1) (2 * l + 1) m).card := by
  rw [TG, sum_odd_eq_double_sum hk TwoBridgeKnot.genus]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    ∑ K ∈ knotsSlice (2 * k + 1) (2 * l + 1) m, K.genus
      = ∑ _K ∈ knotsSlice (2 * k + 1) (2 * l + 1) m, m :=
          Finset.sum_congr rfl fun K hK ↦ (mem_knotsSlice.mp hK).2.2
    _ = m * (knotsSlice (2 * k + 1) (2 * l + 1) m).card := by simp [mul_comm]

/-- Double-sum decomposition of the amphicheiral knot count for even crossing number `2 * k`. -/
theorem card_amphicheiral_even_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    (amphicheiralWithCrossings (2 * k)).card =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        ((knotsSlice (2 * k) (2 * l) m).filter TwoBridgeKnot.IsAmphicheiral).card := by
  simpa [amphicheiralWithCrossings] using
    sum_even_eq_double_sum hk TwoBridgeKnot.IsAmphicheiral (fun _ ↦ 1)

/-- Double-sum decomposition of the total genus of amphicheiral knots for even crossing number
`2 * k`. -/
theorem sum_genus_amphicheiral_even_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    ∑ K ∈ amphicheiralWithCrossings (2 * k), K.genus =
      ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        m * ((knotsSlice (2 * k) (2 * l) m).filter TwoBridgeKnot.IsAmphicheiral).card := by
  rw [amphicheiralWithCrossings,
    sum_even_eq_double_sum hk TwoBridgeKnot.IsAmphicheiral TwoBridgeKnot.genus]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    ∑ K ∈ (knotsSlice (2 * k) (2 * l) m).filter TwoBridgeKnot.IsAmphicheiral, K.genus
      = ∑ _K ∈ (knotsSlice (2 * k) (2 * l) m).filter TwoBridgeKnot.IsAmphicheiral, m :=
          Finset.sum_congr rfl fun K hK ↦
            (mem_knotsSlice.mp (Finset.mem_of_mem_filter K hK)).2.2
    _ = m * ((knotsSlice (2 * k) (2 * l) m).filter TwoBridgeKnot.IsAmphicheiral).card := by
          simp [mul_comm]

end

end Papers.arxiv_2204_09238
