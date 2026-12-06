module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Note on the pinned distance
   problem over finite fields", arXiv:2208.07781, https://arxiv.org/abs/2208.07781v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07781.PinnedCounting

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Introductory Distance Survey, Odd-Dimension Optimality, and Pinned Bounds (`arXiv:2208.07781`)

This module formalizes the introductory Falconer and pinned distance results surveyed in Section 1
of Doowon Koh, *Note on the pinned distance problem over finite fields* (`arXiv:2208.07781v1`),
unified onto the paper's canonical `distanceSet` and `pinnedDistanceSet` carriers from
`Papers.arxiv_2208_07781.PinnedCounting`:

- The Iosevich–Rudnev `(d + 1) / 2` distance bound (`|Δ(E)| ~ q` for `|E| ≥ C * q ^ ((d + 1) / 2)`)
  and the Chapman–Erdoğan–Hart–Iosevich–Koh `(d + 1) / 2` pinned distance theorem
  are proved under standard Lean axioms.
- The Hart–Iosevich–Koh–Rudnev odd-dimension optimality of `(d + 1) / 2` (`d ≥ 3` odd, whenever
  `-1` is a square in `F` or `d ≡ 1 (mod 4)`) is proved completely under standard Lean axioms via
  explicit `(d - 1) / 2`-dimensional totally isotropic subspaces and arithmetic progressions over
  arbitrarily large prime fields (`p ≡ 1 (mod 4)` for all odd `d ≥ 3`, and additionally
  `p ≡ 3 (mod 4)` when `d ≡ 1 (mod 4)`).
- The `d / 2` distance conjecture of Iosevich–Rudnev is proved conditionally on the canonical open-
  conjecture predicate `FiniteFieldDistance.IosevichRudnevConjecture` under standard Lean axioms.
- The surveyed planar `4 / 3` pinned distance theorem of Hanson–Lund–Roche-Newton is proved under
  standard Lean axioms via `FiniteFieldDistance.hanson_lund_rocheNewton_planar_pinned`, and the
  prime-field planar `5 / 4` pinned distance theorem of Murphy–Petridis–Pham–Rudnev–Stevens is
  derived via `FiniteFieldDistance.murphy_petridis_pham_rudnev_stevenson_of_card_eq_prime` from
  `FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`.

## Main declarations

- **Iosevich–Rudnev `(d + 1) / 2` bound and `d / 2` conjecture**:
  - `Papers.arxiv_2208_07781.iosevich_rudnev_intro`: two-sided `|distanceSet E| ~ |F|` bound for
    `|E| ≥ C * |F| ^ ((d + 1) / 2)` (under standard Lean axioms).
  - `Papers.arxiv_2208_07781.conjecture_1_1_iosevich_rudnev`: conditional `d / 2` two-sided
    distance bound assuming `FiniteFieldDistance.IosevichRudnevConjecture`.
- **Hart–Iosevich–Koh–Rudnev odd-dimension optimality of `(d + 1) / 2`** (under standard Lean
  axioms):
  - `Papers.arxiv_2208_07781.hikr_odd_isotropic_product_exists`: for `d ≥ 3` odd over an odd-
    characteristic finite field `F` with `IsSquare (-1 : F) ∨ d % 4 = 1`, any nonempty `S ⊆ F`
    lifts along a `(d - 1) / 2`-dimensional totally isotropic subspace to `E ⊆ F ^ d` of size
    `|S| * |F| ^ ((d - 1) / 2) ≥ |F|` with `distanceSet E = {(s₁ - s₂)² : s₁, s₂ ∈ S}`.
  - `Papers.arxiv_2208_07781.hikr_odd_exponent_optimal`: for every odd `d ≥ 3`, every
    `α < (d + 1) / 2`, every `C > 0`, and every `c > 0`, there exist a finite field `F` of odd
    characteristic satisfying `IsSquare (-1 : F) ∨ d % 4 = 1` and `E ⊆ F ^ d` with
    `C * |F| ^ α ≤ |E|` and `|distanceSet E| < c * |F|`.
  - `Papers.arxiv_2208_07781.hikr_odd_mod_four_eq_one_optimal_not_isSquare`: when `d ≥ 5`
    satisfies `d % 4 = 1`, optimality of `(d + 1) / 2` holds even over prime fields `F` with
    `¬ IsSquare (-1 : F)` (`|F| % 4 = 3`).
- **Surveyed pinned distance bounds and concrete witnesses**:
  - `Papers.arxiv_2208_07781.theorem_1_4_cehik_pinned`: `(d + 1) / 2` pinned distance theorem on
    `pinnedDistanceSet` (under standard Lean axioms).
  - `Papers.arxiv_2208_07781.theorem_1_5_hanson_lund_rocheNewton`: planar `4 / 3` pinned distance
    theorem on `pinnedDistanceSet` (under standard Lean axioms).
  - `Papers.arxiv_2208_07781.theorem_1_6_mpprs_prime_planar`: prime-field planar `5 / 4` pinned
    distance theorem on `pinnedDistanceSet`.
  - `Papers.arxiv_2208_07781.witness_hikr_zmod_five_dim_three`,
    `Papers.arxiv_2208_07781.witness_hikr_zmod_three_dim_five`,
    `Papers.arxiv_2208_07781.witness_theorem_1_4_zmod_three_dim_two`.

## Source correspondence

- `main.tex` (`arXiv:2208.07781v1`, Section 1):
  - Line 95 (`[IR07]` `(d + 1) / 2` distance bound): `iosevich_rudnev_intro`.
  - Lines 95–96 (`[HIKR10]` odd-dimension optimality of `(d + 1) / 2`):
    `hikr_odd_isotropic_product_exists`, `hikr_odd_exponent_optimal`,
    `hikr_odd_mod_four_eq_one_optimal_not_isSquare`.
  - Conjecture 1.1 (lines 98–101): `conjecture_1_1_iosevich_rudnev`.
  - Theorem 1.4 (`\label{CEHIK}`, lines 128–131): `theorem_1_4_cehik_pinned`.
  - Theorem 1.5 (lines 137–138, `[HLR16]`): `theorem_1_5_hanson_lund_rocheNewton`.
  - Theorem 1.6 (lines 141–143, `[MPPRS]`): `theorem_1_6_mpprs_prime_planar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07781

open PaperLib

/-! ### The Iosevich–Rudnev `(d + 1) / 2` bound and the `d / 2` distance conjecture -/

section IntroDistance

/-- **Iosevich–Rudnev `(d + 1) / 2` distance bound** (`|Δ(E)| ~ q`): over a finite field `F` of
odd characteristic, if `C > 0` and `C * |F| ^ ((d + 1) / 2) ≤ |E|`, then
`(C² / (C² + 1)) * |F| ≤ |distanceSet E| ≤ |F|`. -/
theorem iosevich_rudnev_intro {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (hF : ringChar F ≠ 2) {C : ℝ} (hC : 0 < C) (E : Finset (Fin d → F))
    (hE : C * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (C ^ 2 / (C ^ 2 + 1)) * (Fintype.card F : ℝ) ≤ ((distanceSet E).card : ℝ) ∧
      ((distanceSet E).card : ℝ) ≤ (Fintype.card F : ℝ) := by
  refine ⟨?_, Nat.cast_le.mpr (card_distanceSet_le_card E)⟩
  rw [distanceSet_def]
  exact FiniteFieldDistance.iosevich_rudnev_card_quadDistSet_ge hF hC E hE

/-- **Iosevich–Rudnev `d / 2` distance conjecture consequence**: assuming
`FiniteFieldDistance.IosevichRudnevConjecture`, for every dimension `d ≥ 2` there exist constants
`C > 0` and `c ∈ (0, 1]` such that over every finite field `F` of odd characteristic satisfying
`Even d ∨ (d % 4 = 3 ∧ |F| % 4 = 3)`, every subset `E ⊆ F ^ d` with `C * |F| ^ (d / 2) ≤ |E|`
determines `c * |F| ≤ |distanceSet E| ≤ |F|`. -/
theorem conjecture_1_1_iosevich_rudnev (hConj : FiniteFieldDistance.IosevichRudnevConjecture)
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
        (Even d ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 3)) →
        ∀ E : Finset (Fin d → F), C * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((distanceSet E).card : ℝ) ∧
          ((distanceSet E).card : ℝ) ≤ (Fintype.card F : ℝ) := by
  obtain ⟨C, hC, c, hc0, hc1, hIR⟩ := hConj.card_quadDistSet_ge hd
  refine ⟨C, hC, c, hc0, hc1,
    fun hF hpar E hE ↦ ⟨?_, Nat.cast_le.mpr (card_distanceSet_le_card E)⟩⟩
  rw [distanceSet_def]
  exact hIR hF hpar E hE

end IntroDistance

/-! ### Hart–Iosevich–Koh–Rudnev odd-dimension optimality of `(d + 1) / 2` -/

section OddDimensionOptimality

private lemma snoc_sub_snoc {n : ℕ} {R : Type*} [Sub R] (f g : Fin n → R) (x y : R) :
    Fin.snoc (α := fun _ ↦ R) f x - Fin.snoc (α := fun _ ↦ R) g y =
      Fin.snoc (α := fun _ ↦ R) (f - g) (x - y) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma snoc_inj_pair {n : ℕ} {α : Type*} {f g : Fin n → α} {x y : α}
    (h : Fin.snoc (α := fun _ ↦ α) f x = Fin.snoc (α := fun _ ↦ α) g y) : f = g ∧ x = y := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg Fin.init h
  · simpa using congrFun h (Fin.last n)

private lemma exists_isotropic_emb_of_isSquare_neg_one {F : Type*} [CommRing F]
    (hsq : IsSquare (-1 : F)) (m : ℕ) :
    ∃ emb : (Fin m → F) × F → (Fin (2 * m + 1) → F),
      Function.Injective emb ∧
      ∀ p₁ p₂ : (Fin m → F) × F,
        FiniteFieldDistance.quadNormSq (emb p₁ - emb p₂) = (p₁.2 - p₂.2) ^ 2 := by
  obtain ⟨ι, hι⟩ := hsq
  have hι_sq : ι ^ 2 = -1 := by linear_combination -hι
  induction m with
  | zero =>
    refine ⟨fun p _ ↦ p.2, fun p₁ p₂ h ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) (congrFun h 0),
      fun p₁ p₂ ↦ ?_⟩
    simp [FiniteFieldDistance.quadNormSq_def]
  | succ m ih =>
    obtain ⟨emb₀, hemb₀_inj, hemb₀_norm⟩ := ih
    let emb : (Fin (m + 1) → F) × F → (Fin (2 * (m + 1) + 1) → F) := fun p ↦
      Fin.snoc (Fin.snoc (emb₀ (Fin.init p.1, p.2)) (p.1 (Fin.last m))) (ι * p.1 (Fin.last m))
    refine ⟨emb, fun p₁ p₂ h ↦ ?_, fun p₁ p₂ ↦ ?_⟩
    · obtain ⟨h1, _⟩ := snoc_inj_pair h
      obtain ⟨h0, hlast⟩ := snoc_inj_pair h1
      have hpair := hemb₀_inj h0
      have hinit : Fin.init p₁.1 = Fin.init p₂.1 := (Prod.mk.inj hpair).1
      have hs : p₁.2 = p₂.2 := (Prod.mk.inj hpair).2
      have hw : p₁.1 = p₂.1 := by
        rw [← Fin.snoc_init_self p₁.1, ← Fin.snoc_init_self p₂.1, hinit, hlast]
      exact Prod.ext hw hs
    · dsimp only [emb]
      rw [snoc_sub_snoc, snoc_sub_snoc, FiniteFieldDistance.quadNormSq_snoc,
        FiniteFieldDistance.quadNormSq_snoc, hemb₀_norm, ← mul_sub, mul_pow, hι_sq]
      ring

private lemma exists_isotropic_emb_of_planar_neg_one {F : Type*} [CommRing F]
    {a b : F} (hab : a ^ 2 + b ^ 2 = -1) (k : ℕ) :
    ∃ emb : (Fin (2 * k) → F) × F → (Fin (2 * (2 * k) + 1) → F),
      Function.Injective emb ∧
      ∀ p₁ p₂ : (Fin (2 * k) → F) × F,
        FiniteFieldDistance.quadNormSq (emb p₁ - emb p₂) = (p₁.2 - p₂.2) ^ 2 := by
  induction k with
  | zero =>
    refine ⟨fun p _ ↦ p.2, fun p₁ p₂ h ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) (congrFun h 0),
      fun p₁ p₂ ↦ ?_⟩
    simp [FiniteFieldDistance.quadNormSq_def]
  | succ k ih =>
    obtain ⟨emb₀, hemb₀_inj, hemb₀_norm⟩ := ih
    let u : (Fin (2 * (k + 1)) → F) → F := fun w ↦ w (Fin.castSucc (Fin.last (2 * k)))
    let v : (Fin (2 * (k + 1)) → F) → F := fun w ↦ w (Fin.last (2 * k + 1))
    let w₀ : (Fin (2 * (k + 1)) → F) → (Fin (2 * k) → F) := fun w ↦ Fin.init (Fin.init w)
    let emb : (Fin (2 * (k + 1)) → F) × F → (Fin (2 * (2 * (k + 1)) + 1) → F) := fun p ↦
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (emb₀ (w₀ p.1, p.2)) (u p.1)) (v p.1))
        (a * u p.1 - b * v p.1)) (b * u p.1 + a * v p.1)
    refine ⟨emb, fun p₁ p₂ h ↦ ?_, fun p₁ p₂ ↦ ?_⟩
    · obtain ⟨h3, _⟩ := snoc_inj_pair h
      obtain ⟨h2, _⟩ := snoc_inj_pair h3
      obtain ⟨h1, hv⟩ := snoc_inj_pair h2
      obtain ⟨h0, hu⟩ := snoc_inj_pair h1
      have hpair := hemb₀_inj h0
      have hw₀ : w₀ p₁.1 = w₀ p₂.1 := (Prod.mk.inj hpair).1
      have hs : p₁.2 = p₂.2 := (Prod.mk.inj hpair).2
      have hinit1 : Fin.init p₁.1 = Fin.init p₂.1 := by
        rw [← Fin.snoc_init_self (Fin.init p₁.1), ← Fin.snoc_init_self (Fin.init p₂.1)]
        exact congrArg₂ (Fin.snoc (α := fun _ ↦ F)) hw₀ hu
      have hw : p₁.1 = p₂.1 := by
        rw [← Fin.snoc_init_self p₁.1, ← Fin.snoc_init_self p₂.1]
        exact congrArg₂ (Fin.snoc (α := fun _ ↦ F)) hinit1 hv
      exact Prod.ext hw hs
    · dsimp only [emb]
      rw [snoc_sub_snoc, snoc_sub_snoc, snoc_sub_snoc, snoc_sub_snoc,
        FiniteFieldDistance.quadNormSq_snoc, FiniteFieldDistance.quadNormSq_snoc,
        FiniteFieldDistance.quadNormSq_snoc, FiniteFieldDistance.quadNormSq_snoc, hemb₀_norm]
      have hblock :
          (u p₁.1 - u p₂.1) ^ 2 + (v p₁.1 - v p₂.1) ^ 2 +
            ((a * u p₁.1 - b * v p₁.1) - (a * u p₂.1 - b * v p₂.1)) ^ 2 +
            ((b * u p₁.1 + a * v p₁.1) - (b * u p₂.1 + a * v p₂.1)) ^ 2 =
          (1 + (a ^ 2 + b ^ 2)) * ((u p₁.1 - u p₂.1) ^ 2 + (v p₁.1 - v p₂.1) ^ 2) := by ring
      linear_combination hblock + ((u p₁.1 - u p₂.1) ^ 2 + (v p₁.1 - v p₂.1) ^ 2) * hab

private lemma exists_finset_of_isotropic_emb {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (hm : 1 ≤ m)
    (emb : (Fin m → F) × F → (Fin d → F)) (hemb_inj : Function.Injective emb)
    (hemb_norm : ∀ p₁ p₂ : (Fin m → F) × F,
      FiniteFieldDistance.quadNormSq (emb p₁ - emb p₂) = (p₁.2 - p₂.2) ^ 2)
    (S : Finset F) (hS : S.Nonempty) :
    ∃ E : Finset (Fin d → F),
      Fintype.card F ≤ E.card ∧
      E.card = S.card * Fintype.card F ^ m ∧
      distanceSet E = (S ×ˢ S).image (fun p ↦ (p.1 - p.2) ^ 2) := by
  let P : Finset ((Fin m → F) × F) := (Finset.univ : Finset (Fin m → F)) ×ˢ S
  let E : Finset (Fin d → F) := P.image emb
  have hE_card : E.card = S.card * Fintype.card F ^ m := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, mul_comm]
  have hF_le : Fintype.card F ≤ E.card := by
    rw [hE_card]
    calc Fintype.card F = 1 * Fintype.card F ^ 1 := by ring
      _ ≤ S.card * Fintype.card F ^ m :=
          Nat.mul_le_mul (Finset.card_pos.mpr hS) (Nat.pow_le_pow_right Fintype.card_pos hm)
  refine ⟨E, hF_le, hE_card, ?_⟩
  ext t
  dsimp only [E, P]
  simp only [mem_distanceSet_iff, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨_, ⟨w₁, s₁, ⟨-, hs₁⟩, rfl⟩, _, ⟨w₂, s₂, ⟨-, hs₂⟩, rfl⟩, rfl⟩
    exact ⟨s₁, s₂, ⟨hs₁, hs₂⟩, (hemb_norm (w₁, s₁) (w₂, s₂)).symm⟩
  · rintro ⟨s₁, s₂, ⟨hs₁, hs₂⟩, rfl⟩
    exact ⟨emb (0, s₁), ⟨0, s₁, ⟨Finset.mem_univ _, hs₁⟩, rfl⟩,
      emb (0, s₂), ⟨0, s₂, ⟨Finset.mem_univ _, hs₂⟩, rfl⟩, hemb_norm (0, s₁) (0, s₂)⟩

/-- **Hart–Iosevich–Koh–Rudnev odd-dimension isotropic product construction** (*Trans. Amer. Math.
Soc.* **363** (2011), 3255–3275): over any finite field `F` of odd characteristic in odd dimension
`d ≥ 3` satisfying `IsSquare (-1 : F) ∨ d % 4 = 1`, every nonempty subset `S : Finset F` lifts
along a `(d - 1) / 2`-dimensional totally isotropic subspace to a subset `E : Finset (Fin d → F)`
with `|F| ≤ |E|`, `|E| = |S| * |F| ^ ((d - 1) / 2)`, and
`distanceSet E = {(s₁ - s₂)² : s₁, s₂ ∈ S}`. -/
theorem hikr_odd_isotropic_product_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hcase : IsSquare (-1 : F) ∨ d % 4 = 1) (S : Finset F) (hS : S.Nonempty) :
    ∃ E : Finset (Fin d → F),
      Fintype.card F ≤ E.card ∧
      E.card = S.card * Fintype.card F ^ ((d - 1) / 2) ∧
      distanceSet E = (S ×ˢ S).image (fun p ↦ (p.1 - p.2) ^ 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hm_div : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm_div]
  rcases hcase with hsq | hmod4
  · obtain ⟨emb, hinj, hnorm⟩ := exists_isotropic_emb_of_isSquare_neg_one hsq m
    exact exists_finset_of_isotropic_emb hm1 emb hinj hnorm S hS
  · have ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * k := ⟨m / 2, by omega⟩
    subst hk
    have hpos := PlanarDistance.card_planarCircle_pos_of_ne_zero (F := F) hF
      (neg_ne_zero.mpr one_ne_zero)
    obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.mp hpos
    have hab : a ^ 2 + b ^ 2 = -1 := by
      simpa [PlanarDistance.planarNormSq_apply] using PlanarDistance.mem_planarCircle_iff.mp hab_mem
    obtain ⟨emb, hinj, hnorm⟩ := exists_isotropic_emb_of_planar_neg_one hab k
    exact exists_finset_of_isotropic_emb hm1 emb hinj hnorm S hS

private lemma exists_prime_gt_and_isSquare_neg_one (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≠ 2 ∧ IsSquare (-1 : ZMod p) := by
  let A : ℕ := 2 * Nat.factorial N
  have hfac_pos : 0 < Nat.factorial N := Nat.factorial_pos N
  let M : ℕ := A ^ 2 + 1
  have hM_ne1 : M ≠ 1 := by
    have : 2 ≤ A := by omega
    have : 4 ≤ A ^ 2 := by nlinarith
    omega
  let p : ℕ := M.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hM_ne1
  have hp_dvd : p ∣ M := Nat.minFac_dvd M
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_dvd
    have hM_eq : M = 4 * Nat.factorial N ^ 2 + 1 := by dsimp only [M, A]; ring
    rw [hM_eq] at hp_dvd
    omega
  have hN_lt : N < p := by
    by_contra hle
    have hp_dvd_fac : p ∣ Nat.factorial N := Nat.dvd_factorial hp_prime.pos (by omega)
    have hp_dvd_A : p ∣ A := dvd_mul_of_dvd_right hp_dvd_fac 2
    have hp_dvd_A2 : p ∣ A ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hp_dvd_A A
    have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_right hp_dvd_A2).mp hp_dvd
    exact hp_prime.not_dvd_one hp_dvd_1
  have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp_dvd
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(A : ZMod p), ?_⟩
    dsimp only [M] at h0
    push_cast at h0
    linear_combination -h0
  exact ⟨p, hN_lt, hp_prime, hp_ne2, hsq⟩

private lemma exists_prime_dvd_mod_four_eq_three :
    ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  intro m
  refine Nat.strong_induction_on m fun n ih hn ↦ ?_
  have hn_ne1 : n ≠ 1 := by omega
  let p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hn_ne1
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hmod : (p % 4) * (k % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← hk, hn]
  have hp_lt4 : p % 4 < 4 := Nat.mod_lt p (by omega)
  have hk_lt4 : k % 4 < 4 := Nat.mod_lt k (by omega)
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with hp0 | hp1 | hp2 | hp3
  · rw [hp0] at hmod; omega
  · rw [hp1, one_mul, Nat.mod_mod] at hmod
    have hk_lt : k < n := by
      have hp_gt1 : 1 < p := hp_prime.one_lt
      have hk_pos : 0 < k := by omega
      nlinarith
    obtain ⟨q, hq_prime, hq_dvd_k, hq3⟩ := ih k hk_lt hmod
    exact ⟨q, hq_prime, dvd_trans hq_dvd_k ⟨p, by linarith⟩, hq3⟩
  · rw [hp2] at hmod; omega
  · exact ⟨p, hp_prime, ⟨k, hk⟩, hp3⟩

private lemma exists_prime_gt_and_not_isSquare_neg_one (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≠ 2 ∧ p % 4 = 3 ∧ ¬ IsSquare (-1 : ZMod p) := by
  have hfac_pos : 0 < Nat.factorial (N + 1) := Nat.factorial_pos (N + 1)
  let M : ℕ := 4 * Nat.factorial (N + 1) - 1
  have hM_mod : M % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp_dvd, hp3⟩ := exists_prime_dvd_mod_four_eq_three M hM_mod
  have hp_ne2 : p ≠ 2 := by omega
  have hN_lt : N < p := by
    by_contra hle
    have hp_dvd_fac : p ∣ Nat.factorial (N + 1) := Nat.dvd_factorial hp_prime.pos (by omega)
    have hp_dvd_4fac : p ∣ 4 * Nat.factorial (N + 1) := dvd_mul_of_dvd_right hp_dvd_fac 4
    have hM_add : M + 1 = 4 * Nat.factorial (N + 1) := by omega
    rw [← hM_add] at hp_dvd_4fac
    exact hp_prime.not_dvd_one ((Nat.dvd_add_right hp_dvd).mp hp_dvd_4fac)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hnot_sq : ¬ IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card p]
    omega
  exact ⟨p, hN_lt, hp_prime, hp_ne2, hp3, hnot_sq⟩

private lemma hikr_prime_threshold_bound {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {α : ℝ} (hα : α < ((d : ℝ) + 1) / 2) {C : ℝ} (hC : 0 < C) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ {p : ℕ} [Fact p.Prime], N < p → p ≠ 2 →
      (IsSquare (-1 : ZMod p) ∨ d % 4 = 1) →
      ∃ E : Finset (Fin d → ZMod p),
        Fintype.card (ZMod p) ≤ E.card ∧
        C * (Fintype.card (ZMod p) : ℝ) ^ α ≤ (E.card : ℝ) ∧
        ((distanceSet E).card : ℝ) < c * (Fintype.card (ZMod p) : ℝ) := by
  let m : ℕ := (d - 1) / 2
  have hd_eq : 2 * m + 1 = d := by obtain ⟨k, rfl⟩ := hodd; omega
  have hd_real : (d : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hd_eq.symm
  let β : ℝ := α - (m : ℝ)
  have h1β_pos : 0 < 1 - β := by dsimp only [β]; linarith
  let c' : ℝ := min c 1
  have hc'_pos : 0 < c' := lt_min hc zero_lt_one
  have hc'_le_c : c' ≤ c := min_le_left c 1
  have hc'_le_1 : c' ≤ 1 := min_le_right c 1
  let B : ℝ := max (2 / c') ((2 * C / c' + 1) ^ (1 / (1 - β)))
  refine ⟨⌈B⌉₊, fun {p} _ hpN hp_ne2 hcase ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; exact hp_ne2
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hB_lt_p : B < (p : ℝ) := (Nat.le_ceil B).trans_lt (Nat.cast_lt.mpr hpN)
  have h2c_lt_p : 2 / c' < (p : ℝ) := (le_max_left _ _).trans_lt hB_lt_p
  have hpow_lt_p : (2 * C / c' + 1) ^ (1 / (1 - β)) < (p : ℝ) :=
    (le_max_right _ _).trans_lt hB_lt_p
  have h2_lt_cp : 2 < c' * (p : ℝ) := by
    have := (div_lt_iff₀ hc'_pos).mp h2c_lt_p; linarith
  have hrpow_gt : 2 * C / c' < (p : ℝ) ^ (1 - β) := by
    have hbase_nn : 0 ≤ 2 * C / c' + 1 := by positivity
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) hpow_lt_p h1β_pos
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel h1β_pos.ne', Real.rpow_one] at hlt
    linarith
  have hCp_lt : C * (p : ℝ) ^ β < (c' / 2) * (p : ℝ) := by
    have hpβ_pos : 0 < (p : ℝ) ^ β := Real.rpow_pos_of_pos hp_pos β
    have hmul := mul_lt_mul_of_pos_right hrpow_gt ((mul_pos (half_pos hc'_pos) hpβ_pos))
    have h1 : (2 * C / c') * (c' / 2 * (p : ℝ) ^ β) = C * (p : ℝ) ^ β := by
      field_simp [hc'_pos.ne']
    have h2 : (p : ℝ) ^ (1 - β) * (c' / 2 * (p : ℝ) ^ β) = (c' / 2) * (p : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hp_pos (1 - β) β, sub_add_cancel, Real.rpow_one]
    linarith
  let L : ℕ := max 1 ⌈C * (p : ℝ) ^ β⌉₊
  have hL_ge1 : 1 ≤ L := le_max_left 1 _
  have hL_lt_cp' : (L : ℝ) < c' * (p : ℝ) := by
    have hceil_lt : (⌈C * (p : ℝ) ^ β⌉₊ : ℝ) < C * (p : ℝ) ^ β + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_max, Nat.cast_one]
    exact max_lt (by linarith) (by linarith)
  have hL_lt_cp : (L : ℝ) < c * (p : ℝ) :=
    hL_lt_cp'.trans_le (mul_le_mul_of_nonneg_right hc'_le_c hp_pos.le)
  have hL_lt_p : L < p := by
    exact_mod_cast hL_lt_cp'.trans_le (by nlinarith : c' * (p : ℝ) ≤ (p : ℝ))
  let S : Finset (ZMod p) := (Finset.range L).image (Nat.cast : ℕ → ZMod p)
  have hS_inj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range L) := fun a ha b hb hab ↦ by
    have ha_lt : a < p := (Finset.mem_range.mp ha).trans hL_lt_p
    have hb_lt : b < p := (Finset.mem_range.mp hb).trans hL_lt_p
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  have hS_card : S.card = L := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨E, hF_le_E, hE_card, hE_dist⟩ :=
    hikr_odd_isotropic_product_exists hchar hd hodd hcase S hS_ne
  refine ⟨E, hF_le_E, ?_, ?_⟩
  · rw [ZMod.card p] at hE_card ⊢
    have hm_eq : (d - 1) / 2 = m := rfl
    rw [hm_eq, hS_card] at hE_card
    have hL_ge_C : C * (p : ℝ) ^ β ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    calc C * (p : ℝ) ^ α
        = C * ((p : ℝ) ^ β * (p : ℝ) ^ (m : ℝ)) := by
          rw [← Real.rpow_add hp_pos β (m : ℝ), show β + (m : ℝ) = α by dsimp only [β]; ring]
      _ = (C * (p : ℝ) ^ β) * (p : ℝ) ^ m := by rw [Real.rpow_natCast, mul_assoc]
      _ ≤ (L : ℝ) * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hL_ge_C (by positivity)
      _ = (E.card : ℝ) := by exact_mod_cast hE_card.symm
  · have hsub : distanceSet E ⊆ (Finset.range L).image (fun k : ℕ ↦ (k : ZMod p) ^ 2) := by
      intro t ht
      rw [hE_dist, Finset.mem_image] at ht
      obtain ⟨⟨s₁, s₂⟩, hmem, rfl⟩ := ht
      obtain ⟨hs₁, hs₂⟩ := Finset.mem_product.mp hmem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs₂
      have haL : a < L := Finset.mem_range.mp ha
      have hbL : b < L := Finset.mem_range.mp hb
      rw [Finset.mem_image]
      rcases le_total a b with hab | hba
      · refine ⟨b - a, Finset.mem_range.mpr (by omega), ?_⟩
        have hadd : ((a + (b - a) : ℕ) : ZMod p) = (b : ZMod p) :=
          congrArg (Nat.cast : ℕ → ZMod p) (Nat.add_sub_of_le hab)
        push_cast at hadd
        rw [← hadd]; ring
      · refine ⟨a - b, Finset.mem_range.mpr (by omega), ?_⟩
        have hadd : ((b + (a - b) : ℕ) : ZMod p) = (a : ZMod p) :=
          congrArg (Nat.cast : ℕ → ZMod p) (Nat.add_sub_of_le hba)
        push_cast at hadd
        rw [← hadd]; ring
    have hcard_le : (distanceSet E).card ≤ L :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
    rw [ZMod.card p]
    exact (Nat.cast_le.mpr hcard_le).trans_lt hL_lt_cp

/-- **Hart–Iosevich–Koh–Rudnev odd-dimension optimality of `(d + 1) / 2`** (*Trans. Amer. Math.
Soc.* **363** (2011), 3255–3275): for every odd dimension `d ≥ 3`, every exponent
`α < (d + 1) / 2`, every threshold constant `C > 0`, and every proportion `c > 0`, there exist a
finite field `F` of odd characteristic satisfying `IsSquare (-1 : F) ∨ d % 4 = 1` and a subset
`E : Finset (Fin d → F)` with `|F| ≤ |E|`, `C * |F| ^ α ≤ |E|`, and `|distanceSet E| < c * |F|`. -/
theorem hikr_odd_exponent_optimal {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {α : ℝ} (hα : α < ((d : ℝ) + 1) / 2) {C : ℝ} (hC : 0 < C) {c : ℝ} (hc : 0 < c) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      ringChar F ≠ 2 ∧
      (IsSquare (-1 : F) ∨ d % 4 = 1) ∧
      ∃ E : Finset (Fin d → F),
        Fintype.card F ≤ E.card ∧
        C * (Fintype.card F : ℝ) ^ α ≤ (E.card : ℝ) ∧
        ((distanceSet E).card : ℝ) < c * (Fintype.card F : ℝ) := by
  obtain ⟨N, hN⟩ := hikr_prime_threshold_bound hd hodd hα hC hc
  obtain ⟨p, hpN, hp_prime, hp_ne2, hsq⟩ := exists_prime_gt_and_isSquare_neg_one N
  have : Fact p.Prime := ⟨hp_prime⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; exact hp_ne2
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance, hchar, Or.inl hsq,
    hN hpN hp_ne2 (Or.inl hsq)⟩

/-- **Hart–Iosevich–Koh–Rudnev `d ≡ 1 (mod 4)` optimality when `-1` is not a square**: when
`d ≥ 5` satisfies `d % 4 = 1`, the exponent `(d + 1) / 2` remains optimal even when restricted to
finite fields `F` of odd characteristic in which `-1` is not a square (`|F| % 4 = 3`). -/
theorem hikr_odd_mod_four_eq_one_optimal_not_isSquare {d : ℕ} (hd : 5 ≤ d) (hd4 : d % 4 = 1)
    {α : ℝ} (hα : α < ((d : ℝ) + 1) / 2) {C : ℝ} (hC : 0 < C) {c : ℝ} (hc : 0 < c) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      ringChar F ≠ 2 ∧
      Fintype.card F % 4 = 3 ∧
      ¬ IsSquare (-1 : F) ∧
      ∃ E : Finset (Fin d → F),
        Fintype.card F ≤ E.card ∧
        C * (Fintype.card F : ℝ) ^ α ≤ (E.card : ℝ) ∧
        ((distanceSet E).card : ℝ) < c * (Fintype.card F : ℝ) := by
  have hodd : Odd d := ⟨d / 2, by omega⟩
  obtain ⟨N, hN⟩ := hikr_prime_threshold_bound (by omega) hodd hα hC hc
  obtain ⟨p, hpN, hp_prime, hp_ne2, hp3, hnot_sq⟩ := exists_prime_gt_and_not_isSquare_neg_one N
  have : Fact p.Prime := ⟨hp_prime⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; exact hp_ne2
  have hcard3 : Fintype.card (ZMod p) % 4 = 3 := by rw [ZMod.card p]; exact hp3
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance, hchar, hcard3, hnot_sq,
    hN hpN hp_ne2 (Or.inr hd4)⟩

end OddDimensionOptimality

/-! ### Surveyed pinned distance bounds and concrete non-vacuity witnesses -/

section PinnedSurveyAndWitnesses

/-- **Chapman–Erdoğan–Hart–Iosevich–Koh `(d + 1) / 2` pinned distance theorem** (*Math. Z.*
**271** (2012), 63–93): over a finite field `F` of odd characteristic in arbitrary dimension
`d : ℕ` (in particular `d ≥ 2`), if `|F| ^ ((d + 1) / 2) ≤ |E|`, there exists a subset `E' ⊆ E`
with `|E| / 2 ≤ |E'| ≤ |E|` such that `|F| / 4 ≤ |pinnedDistanceSet y E| ≤ |F|` for all
`y ∈ E'`. -/
theorem theorem_1_4_cehik_pinned {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (hF : ringChar F ≠ 2) (E : Finset (Fin d → F))
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    ∃ E' ⊆ E, (E.card : ℝ) / 2 ≤ (E'.card : ℝ) ∧ (E'.card : ℝ) ≤ (E.card : ℝ) ∧
      ∀ y ∈ E', (Fintype.card F : ℝ) / 4 ≤ ((pinnedDistanceSet y E).card : ℝ) ∧
        ((pinnedDistanceSet y E).card : ℝ) ≤ (Fintype.card F : ℝ) := by
  obtain ⟨E', hsub, hcard, hpins⟩ :=
    FiniteFieldDistance.cehik_exists_subset_pinnedDistSet_ge_quarter hF E hE
  refine ⟨E', hsub, hcard, Nat.cast_le.mpr (Finset.card_le_card hsub), fun y hy ↦
    ⟨?_, Nat.cast_le.mpr (card_pinnedDistanceSet_le_card y E)⟩⟩
  rw [pinnedDistanceSet_def]
  exact hpins y hy

/-- **Hanson–Lund–Roche-Newton planar `4 / 3` pinned distance theorem** (*Finite Fields Appl.*
**37** (2016), 240–264): there exist absolute constants `c₁, c₂ ∈ (0, 1]` such that over every
finite field `F` of odd characteristic, every planar subset `E : Finset (Fin 2 → F)` with
`|F| ^ (4 / 3) ≤ |E|` admits a subset `E' ⊆ E` satisfying `c₁ * |E| ≤ |E'| ≤ |E|` and
`c₂ * |F| ≤ |pinnedDistanceSet y E| ≤ |F|` for all `y ∈ E'`. -/
theorem theorem_1_5_hanson_lund_rocheNewton :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
        ∀ E : Finset (Fin 2 → F), (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) →
          ∃ E' ⊆ E, c₁ * (E.card : ℝ) ≤ (E'.card : ℝ) ∧ (E'.card : ℝ) ≤ (E.card : ℝ) ∧
            ∀ y ∈ E',
              c₂ * (Fintype.card F : ℝ) ≤ ((pinnedDistanceSet y E).card : ℝ) ∧
              ((pinnedDistanceSet y E).card : ℝ) ≤ (Fintype.card F : ℝ) := by
  obtain ⟨c₁, hc₁0, hc₁1, c₂, hc₂0, hc₂1, hHLR⟩ :=
    FiniteFieldDistance.hanson_lund_rocheNewton_planar_pinned
  refine ⟨c₁, hc₁0, hc₁1, c₂, hc₂0, hc₂1, fun {F} _ _ _ hF E hE ↦ ?_⟩
  obtain ⟨E', hsub, hE'card, hpins⟩ := hHLR hF E hE
  refine ⟨E', hsub, hE'card, Nat.cast_le.mpr (Finset.card_le_card hsub), fun y hy ↦
    ⟨?_, Nat.cast_le.mpr (card_pinnedDistanceSet_le_card y E)⟩⟩
  rw [pinnedDistanceSet_def]
  exact hpins y hy

/-- **Murphy–Petridis–Pham–Rudnev–Stevenson prime-field planar `5 / 4` pinned distance theorem**
(*J. Lond. Math. Soc.* (2) **105** (2022), no. 1, 469–499): there exists an absolute constant
`c ∈ (0, 1]` such that over every finite field `F` of prime cardinality `|F|`, every subset
`E : Finset (Fin 2 → F)` with `|F| ^ (5 / 4) ≤ |E|` satisfies both
`∃ y ∈ E, c * |F| ≤ |pinnedDistanceSet y E|` and
`c * |F| ≤ max_{y ∈ E} |pinnedDistanceSet y E| ≤ |F|`. -/
theorem theorem_1_6_mpprs_prime_planar :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F], (Fintype.card F).Prime →
        ∀ E : Finset (Fin 2 → F), (Fintype.card F : ℝ) ^ ((5 : ℝ) / 4) ≤ (E.card : ℝ) →
          (∃ y ∈ E, c * (Fintype.card F : ℝ) ≤ ((pinnedDistanceSet y E).card : ℝ)) ∧
          c * (Fintype.card F : ℝ) ≤
            ((E.sup (fun y ↦ (pinnedDistanceSet y E).card) : ℕ) : ℝ) ∧
          ((E.sup (fun y ↦ (pinnedDistanceSet y E).card) : ℕ) : ℝ) ≤
            (Fintype.card F : ℝ) := by
  obtain ⟨c, hc0, hc1, hMPPRS⟩ :=
    FiniteFieldDistance.murphy_petridis_pham_rudnev_stevenson_of_card_eq_prime
  refine ⟨c, hc0, hc1, fun {F} _ _ _ hp E hE ↦ ?_⟩
  obtain ⟨y, hy, hpin⟩ := hMPPRS hp E hE
  have hpin' : c * (Fintype.card F : ℝ) ≤ ((pinnedDistanceSet y E).card : ℝ) := by
    rwa [pinnedDistanceSet_def]
  exact ⟨⟨y, hy, hpin'⟩, hpin'.trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun z ↦ (pinnedDistanceSet z E).card) hy)),
    Nat.cast_le.mpr (Finset.sup_le fun z _ ↦ card_pinnedDistanceSet_le_card z E)⟩

/-- Concrete witness for the `IsSquare (-1 : F)` branch of `hikr_odd_isotropic_product_exists` over
`ZMod 5` in dimension `d = 3`: lifting `S = {0, 1}` produces `E ⊆ (ZMod 5)³` of cardinality `10`
with `distanceSet E = {0, 1}` of cardinality `2`. -/
theorem witness_hikr_zmod_five_dim_three :
    IsSquare (-1 : ZMod 5) ∧
    ∃ E : Finset (Fin 3 → ZMod 5),
      E.card = 10 ∧ distanceSet E = ({0, 1} : Finset (ZMod 5)) ∧ (distanceSet E).card = 2 := by
  have hsq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  have hS_card : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
  have hdist_eq :
      (({0, 1} : Finset (ZMod 5)) ×ˢ ({0, 1} : Finset (ZMod 5))).image
        (fun p ↦ (p.1 - p.2) ^ 2) = ({0, 1} : Finset (ZMod 5)) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨E, -, hE_card, hE_dist⟩ :=
    hikr_odd_isotropic_product_exists hchar (by omega : 3 ≤ 3) ⟨1, rfl⟩ (Or.inl hsq)
      ({0, 1} : Finset (ZMod 5)) ⟨0, Finset.mem_insert_self 0 {1}⟩
  rw [hS_card, ZMod.card 5] at hE_card
  rw [hdist_eq] at hE_dist
  exact ⟨hsq, E, by omega, hE_dist, hE_dist.symm ▸ hS_card⟩

/-- Concrete witness for the `d % 4 = 1` branch of `hikr_odd_isotropic_product_exists` over
`ZMod 3` (where `¬ IsSquare (-1 : ZMod 3)`) in dimension `d = 5`: lifting `S = {0}` produces an
isotropic subspace `E ⊆ (ZMod 3)⁵` of cardinality `9 = 3²` with `distanceSet E = {0}`. -/
theorem witness_hikr_zmod_three_dim_five :
    ¬ IsSquare (-1 : ZMod 3) ∧
    ∃ E : Finset (Fin 5 → ZMod 3),
      E.card = 9 ∧ distanceSet E = ({0} : Finset (ZMod 3)) ∧ (distanceSet E).card = 1 := by
  have hnot_sq : ¬ IsSquare (-1 : ZMod 3) := by decide
  have hS_card : ({0} : Finset (ZMod 3)).card = 1 := Finset.card_singleton 0
  have hdist_eq :
      (({0} : Finset (ZMod 3)) ×ˢ ({0} : Finset (ZMod 3))).image
        (fun p ↦ (p.1 - p.2) ^ 2) = ({0} : Finset (ZMod 3)) := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨E, -, hE_card, hE_dist⟩ :=
    hikr_odd_isotropic_product_exists hchar (by omega : 3 ≤ 5) ⟨2, rfl⟩ (Or.inr rfl)
      ({0} : Finset (ZMod 3)) ⟨0, Finset.mem_singleton_self 0⟩
  rw [hS_card, ZMod.card 3] at hE_card
  rw [hdist_eq] at hE_dist
  exact ⟨hnot_sq, E, by omega, hE_dist, hE_dist.symm ▸ hS_card⟩

/-- Concrete witness for `theorem_1_4_cehik_pinned` on `(ZMod 3)²`: a `6`-element subset `E`
satisfies `3 ^ (3 / 2) ≤ 6` and admits a subset `E' ⊆ E` of cardinality at least `3` such that
every `y ∈ E'` determines at least `1` pinned distance in `pinnedDistanceSet y E`. -/
theorem witness_theorem_1_4_zmod_three_dim_two :
    let E : Finset (Fin 2 → ZMod 3) :=
      {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1], ![2, 1]}
    E.card = 6 ∧
      (Fintype.card (ZMod 3) : ℝ) ^ (((2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) ∧
      ∃ E' ⊆ E, 3 ≤ E'.card ∧ ∀ y ∈ E', 1 ≤ (pinnedDistanceSet y E).card := by
  intro E
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : E.card = 6 := by decide
  have hE : (Fintype.card (ZMod 3) : ℝ) ^ (((2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    rw [ZMod.card 3, hcard]
    have hsq : ((3 : ℝ) ^ (((2 : ℝ) + 1) / 2)) ^ 2 ≤ (6 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
        show ((2 : ℝ) + 1) / 2 * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    by_contra hlt
    exact absurd (hsq.trans_lt (pow_lt_pow_left₀ (lt_of_not_ge hlt) (by norm_num) (by norm_num)))
      (lt_irrefl _)
  obtain ⟨E', hsub, hE'card, -, hpins⟩ := theorem_1_4_cehik_pinned hchar E hE
  rw [hcard] at hE'card
  have hE'3 : 3 ≤ E'.card := by
    by_contra hlt
    have hle2 : (E'.card : ℝ) ≤ 2 := by exact_mod_cast (show E'.card ≤ 2 by omega)
    linarith
  refine ⟨hcard, hE, E', hsub, hE'3, fun y hy ↦ ?_⟩
  have hpin := (hpins y hy).1
  rw [ZMod.card 3] at hpin
  by_contra hlt
  have hle0 : ((pinnedDistanceSet y E).card : ℝ) ≤ 0 := by
    exact_mod_cast (show (pinnedDistanceSet y E).card ≤ 0 by omega)
  linarith

end PinnedSurveyAndWitnesses

end Papers.arxiv_2208_07781

end
