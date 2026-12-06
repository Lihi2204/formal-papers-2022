module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14311.TreeTools

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Forward Color-Focusing Tree Construction for `arxiv-2210.14311`

This module provides the shared forward color-focusing tree builder `buildFocusingTree` and
auxiliary prefix-product and tree-extension lemmas used by `IteratedAmbient` and
`GeneralIterated`.

## Main declarations

- `Papers.«arxiv-2210.14311».prefixFinset`, `Papers.«arxiv-2210.14311».prefixProd`: finite branch
  tuple spaces and contiguous prefix products along a tree branch.
- `Papers.«arxiv-2210.14311».iterClearedTerm`, `Papers.«arxiv-2210.14311».iterClearedSet`:
  denominator-cleared polynomial terms for iterated focusing trees.
- `Papers.«arxiv-2210.14311».buildFocusingTree`: inductive construction of the finite-alphabet
  polynomials, evaluation points, and monochromatic piecewise-syndetic shift sets.

## Source correspondence

- `main.tex` (`arXiv:2210.14311`, lines 478–516):
  - Forward tree-focusing construction underlying Claim 4.6 (`iterated full`) and
    Proposition 4.5 (`prop iterated full`).
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-! ### 1. Prefix tuples, prefix products, and cleared polynomial sets -/

/-- Finite set of `r`-prefixes `(p_0, ..., p_{r-1})` with `p_s ∈ P s`. -/
def prefixFinset {n : ℕ} (P : ℕ → Finset (PolySpace (n + 1))) (r : ℕ) :
    Finset (Fin r → PolySpace (n + 1)) :=
  Fintype.piFinset fun s : Fin r ↦ P s.1

@[simp]
lemma mem_prefixFinset_iff {n : ℕ} (P : ℕ → Finset (PolySpace (n + 1))) (r : ℕ)
    (q : Fin r → PolySpace (n + 1)) :
    q ∈ prefixFinset P r ↔ ∀ s : Fin r, q s ∈ P s.1 := by
  simp [prefixFinset]

lemma prefixFinset_congr {n : ℕ} {P₁ P₂ : ℕ → Finset (PolySpace (n + 1))} {r : ℕ}
    (hP : ∀ s < r, P₁ s = P₂ s) :
    prefixFinset P₁ r = prefixFinset P₂ r := by
  ext q
  simp only [prefixFinset, Fintype.mem_piFinset]
  constructor
  · intro h s
    rw [← hP s.1 s.2]
    exact h s
  · intro h s
    rw [hP s.1 s.2]
    exact h s

/-- Contiguous interval product `ev a (q a) * ... * ev b (q b)` along a prefix `q`. -/
def prefixProd {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r : ℕ} (q : Fin r → PolySpace (n + 1)) (a b : ℕ) : PolySpace n :=
  intervalProd
    (fun s ↦ if hs : s < r then ev s (q ⟨s, hs⟩) else polySpaceDefault n)
    a b

lemma prefixProd_eq_intervalProd {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r : ℕ} (q : Fin r → PolySpace (n + 1)) (a b : ℕ) :
    prefixProd ev q a b =
      intervalProd (fun s ↦ if hs : s < r then ev s (q ⟨s, hs⟩) else polySpaceDefault n) a b := by
  unfold prefixProd; rfl

lemma prefixProd_congr {n : ℕ} {ev₁ ev₂ : ℕ → PolySpace (n + 1) → PolySpace n}
    {r : ℕ} (q : Fin r → PolySpace (n + 1)) {a b : ℕ} (hab : a ≤ b)
    (hev : ∀ s, a ≤ s → s ≤ b → s < r → ev₁ s = ev₂ s) :
    prefixProd ev₁ q a b = prefixProd ev₂ q a b := by
  refine intervalProd_congr hab fun s hsa hsb ↦ ?_
  by_cases hs : s < r
  · simp only [hs, ↓reduceDIte, hev s hsa hsb hs]
  · simp only [hs, ↓reduceDIte]

lemma prefixProd_eq_of_eq_fn {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r₁ r₂ : ℕ} {q₁ : Fin r₁ → PolySpace (n + 1)} {q₂ : Fin r₂ → PolySpace (n + 1)}
    {a b : ℕ} (hab : a ≤ b) (hbr₁ : b < r₁) (hbr₂ : b < r₂)
    (hq : ∀ (s : ℕ) (hs₁ : s < r₁) (hs₂ : s < r₂), a ≤ s → s ≤ b →
      q₁ ⟨s, hs₁⟩ = q₂ ⟨s, hs₂⟩) :
    prefixProd ev q₁ a b = prefixProd ev q₂ a b := by
  refine intervalProd_congr hab fun s hsa hsb ↦ ?_
  have hs₁ : s < r₁ := lt_of_le_of_lt hsb hbr₁
  have hs₂ : s < r₂ := lt_of_le_of_lt hsb hbr₂
  simp only [hs₁, hs₂, ↓reduceDIte, hq s hs₁ hs₂ hsa hsb]

lemma prefixProd_self {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r : ℕ} (q : Fin r → PolySpace (n + 1)) {a : ℕ} (ha : a < r) :
    prefixProd ev q a a = ev a (q ⟨a, ha⟩) := by
  simp only [prefixProd, intervalProd_self, ha, ↓reduceDIte]

lemma prefixProd_succ_right {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r : ℕ} (q : Fin r → PolySpace (n + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < r) :
    prefixProd ev q a (b + 1) = prefixProd ev q a b * ev (b + 1) (q ⟨b + 1, hb⟩) := by
  dsimp only [prefixProd]
  rw [intervalProd_succ_right _ hab]
  simp only [hb, ↓reduceDIte]

lemma prefixProd_split {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r : ℕ} (q : Fin r → PolySpace (n + 1)) {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) :
    prefixProd ev q a b = prefixProd ev q a m * prefixProd ev q (m + 1) b :=
  intervalProd_split _ ham hmb

/-- Cleared polynomial `p(M · x_{n+1}) / D` used at level `r` of the forward focusing tree. -/
def iterClearedTerm {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n) (r : ℕ)
    (p : PolyAmbient (n + 1)) (s : PolySpace (n + 1)) (a : ℕ)
    (q : Fin r → PolySpace (n + 1)) : PolyAmbient (n + 1) :=
  let num : PolyAmbient (n + 1) :=
    if a < r then compAmbient p (mulByLowerPos (prefixProd ev q a (r - 1)) s.1)
    else compAmbient p s.1
  if 0 < a then
    let D : PolySpace n := prefixProd ev q 0 (a - 1)
    smulPosDenom (ambientToFrac n D.1)⁻¹ D.2.isPosFrac_ambientToFrac.inv.isPosDenom num
  else
    num

lemma iterClearedTerm_congr {n : ℕ}
    {ev₁ ev₂ : ℕ → PolySpace (n + 1) → PolySpace n} {r : ℕ}
    (hev : ∀ u < r, ev₁ u = ev₂ u) (p : PolyAmbient (n + 1)) (s : PolySpace (n + 1))
    (a : ℕ) (q : Fin r → PolySpace (n + 1)) :
    iterClearedTerm ev₁ r p s a q = iterClearedTerm ev₂ r p s a q := by
  dsimp only [iterClearedTerm]
  have hnum : (if a < r then
        compAmbient p (mulByLowerPos (prefixProd ev₁ q a (r - 1)) s.1)
      else compAmbient p s.1) =
      (if a < r then
        compAmbient p (mulByLowerPos (prefixProd ev₂ q a (r - 1)) s.1)
      else compAmbient p s.1) := by
    split_ifs with har
    · rw [prefixProd_congr q (by omega) fun u _ _ hu ↦ hev u hu]
    · rfl
  by_cases ha0 : 0 < a
  · have hD : prefixProd ev₁ q 0 (a - 1) = prefixProd ev₂ q 0 (a - 1) :=
      prefixProd_congr q (Nat.zero_le _) fun u _ _ hu ↦ hev u hu
    simp only [ha0, ↓reduceIte, hD, hnum]
  · simp only [ha0, ↓reduceIte, hnum]

lemma evalFrac_iterClearedTerm {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r : ℕ} {d_r : PolySpace n} {s : PolySpace (n + 1)}
    (hs : evalFrac s.1 d_r.1 = ambientToFrac n (ev r s).1)
    (p : PolyAmbient (n + 1)) {a : ℕ} (q : Fin r → PolySpace (n + 1)) :
    let c := if a < r then prefixProd ev q a (r - 1) * ev r s else ev r s
    (a = 0 → evalFrac (iterClearedTerm ev r p s a q) d_r.1 = evalFrac p c.1) ∧
    (0 < a → ambientToFrac n (prefixProd ev q 0 (a - 1)).1 *
      evalFrac (iterClearedTerm ev r p s a q) d_r.1 = evalFrac p c.1) := by
  intro c
  have hnum : evalFrac (if a < r then
        compAmbient p (mulByLowerPos (prefixProd ev q a (r - 1)) s.1)
      else compAmbient p s.1) d_r.1 = evalFrac p c.1 := by
    by_cases har : a < r
    · simp only [har, c, ↓reduceIte]
      rw [evalFrac_compAmbient, evalFrac_mulByLowerPos, hs, ← map_mul, ← polySpace_coe_mul,
        ← evalFrac_def]
    · simp only [har, c, ↓reduceIte]
      rw [evalFrac_compAmbient, hs, ← evalFrac_def]
  constructor
  · intro ha0
    subst ha0
    simp only [iterClearedTerm, lt_irrefl, ↓reduceIte, hnum]
  · intro ha0
    simp only [iterClearedTerm, ha0, ↓reduceIte, evalFrac_smulPosDenom, ← mul_assoc]
    rw [mul_inv_cancel₀ (prefixProd ev q 0 (a - 1)).2.isPosFrac_ambientToFrac.ne_zero,
      one_mul, hnum]

private lemma isPosPoly_iterClearedTerm_aux {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {r : ℕ} {p : PolyAmbient (n + 1)} (hp : IsPosPoly p) (s : PolySpace (n + 1)) (a : ℕ)
    (q : Fin r → PolySpace (n + 1)) :
    IsPosPoly (iterClearedTerm ev r p s a q) := by
  dsimp only [iterClearedTerm]
  have hnum_pos : IsPosPoly (if a < r then
      compAmbient p (mulByLowerPos (prefixProd ev q a (r - 1)) s.1)
      else compAmbient p s.1) := by
    split_ifs
    · refine hp.compAmbient ?_
      rw [← mulByLowerPosSpace_coe (prefixProd ev q a (r - 1)) s]
      exact (mulByLowerPosSpace (prefixProd ev q a (r - 1)) s).2
    · exact hp.compAmbient s.2
  by_cases ha0 : 0 < a
  · simp only [ha0, ↓reduceIte]
    exact hnum_pos.smulPosDenom (prefixProd ev q 0 (a - 1)).2.isPosFrac_ambientToFrac.inv
  · simp only [ha0, ↓reduceIte]
    exact hnum_pos

lemma IsPosPoly.iterClearedTerm {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n) {r : ℕ}
    {p : PolyAmbient (n + 1)} (hp : IsPosPoly p) (s : PolySpace (n + 1)) (a : ℕ)
    (q : Fin r → PolySpace (n + 1)) :
    IsPosPoly (iterClearedTerm ev r p s a q) :=
  isPosPoly_iterClearedTerm_aux ev hp s a q

/-- Finite set of all level-`r` witness polynomials and denominator-cleared offset terms. -/
def iterClearedSet {n : ℕ} (P_ext : Finset (PolyAmbient (n + 1)))
    (P W : ℕ → Finset (PolySpace (n + 1))) (ev : ℕ → PolySpace (n + 1) → PolySpace n) (r : ℕ) :
    Finset (PolyAmbient (n + 1)) := by
  classical
  exact (W r).image Subtype.val ∪
    (((P_ext ×ˢ P r) ×ˢ (Finset.range (r + 1) ×ˢ prefixFinset P r)).image fun u ↦
      iterClearedTerm ev r u.1.1 u.1.2 u.2.1 u.2.2)

lemma iterClearedSet_congr {n : ℕ} (P_ext : Finset (PolyAmbient (n + 1)))
    {P₁ P₂ W₁ W₂ : ℕ → Finset (PolySpace (n + 1))}
    {ev₁ ev₂ : ℕ → PolySpace (n + 1) → PolySpace n} {r : ℕ}
    (hWr : W₁ r = W₂ r) (hPr : P₁ r = P₂ r) (hP : ∀ u < r, P₁ u = P₂ u)
    (hev : ∀ u < r, ev₁ u = ev₂ u) :
    iterClearedSet P_ext P₁ W₁ ev₁ r = iterClearedSet P_ext P₂ W₂ ev₂ r := by
  classical
  dsimp only [iterClearedSet]
  rw [hWr, hPr, prefixFinset_congr hP]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor <;> rintro ⟨⟨⟨p, s⟩, ⟨a, q⟩⟩, ⟨hps, ha, hq⟩, rfl⟩ <;>
      refine ⟨((p, s), (a, q)), ⟨hps, ha, hq⟩, ?_⟩
  · exact (iterClearedTerm_congr hev p s a q).symm
  · exact iterClearedTerm_congr hev p s a q

lemma mem_iterClearedSet_left {n : ℕ} {P_ext : Finset (PolyAmbient (n + 1))}
    {P W : ℕ → Finset (PolySpace (n + 1))} {ev : ℕ → PolySpace (n + 1) → PolySpace n} {r : ℕ}
    {x : PolySpace (n + 1)} (hx : x ∈ W r) :
    x.1 ∈ iterClearedSet P_ext P W ev r := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)

lemma mem_iterClearedSet_right {n : ℕ} {P_ext : Finset (PolyAmbient (n + 1))}
    {P W : ℕ → Finset (PolySpace (n + 1))} {ev : ℕ → PolySpace (n + 1) → PolySpace n} {r : ℕ}
    {p : PolyAmbient (n + 1)} (hp : p ∈ P_ext) {s : PolySpace (n + 1)} (hs : s ∈ P r)
    {a : ℕ} (ha : a ≤ r) {q : Fin r → PolySpace (n + 1)} (hq : q ∈ prefixFinset P r) :
    iterClearedTerm ev r p s a q ∈ iterClearedSet P_ext P W ev r := by
  classical
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
  exact ⟨((p, s), (a, q)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp, hs⟩,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), hq⟩⟩, rfl⟩

/-- `Set.univ : Set (PolySpace n)` is additively piecewise syndetic. -/
lemma isAddPiecewiseSyndeticSet_univ_polySpace (n : ℕ) :
    Set.IsAddPiecewiseSyndeticSet (Set.univ : Set (PolySpace n)) := by
  rw [Set.isAddPiecewiseSyndeticSet_iff]
  let a₀ : PolySpace n := polySpaceDefault n
  refine ⟨{a₀}, ⟨a₀, Finset.mem_singleton_self a₀⟩, ?_⟩
  rw [Set.isAddThickSet_iff]
  intro F
  refine ⟨a₀, fun _ _ ↦ Set.mem_iUnion₂.mpr
    ⟨a₀, Finset.mem_singleton_self a₀, Set.mem_leftAddPreimageSet_iff.mpr (Set.mem_univ _)⟩⟩

/-! ### 2. Forward color-focusing tree builder -/

/-- Build a depth-`M` forward color-focusing hierarchy for an `R`-coloring `c` and a family
constructor
`stepPair : Finset (PolySpace n) → Finset (PolySpace (n + 1)) × Finset (PolySpace (n + 1))`
applied recursively to the accumulated denominator sets `iterDenomSet P ev r`, ensuring evaluated
polynomials avoid `1`. -/
theorem buildFocusingTree_ne_one {n R M : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M)
    (P_ext : Finset (PolyAmbient (n + 1))) (c : PolySpace n → Fin R)
    (stepPair : Finset (PolySpace n) → Finset (PolySpace (n + 1)) × Finset (PolySpace (n + 1))) :
    ∃ (col₀ : Fin R) (P W : ℕ → Finset (PolySpace (n + 1)))
      (d : ℕ → PolySpace n) (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (w : ℕ → PolyAmbient (n + 1) → PolyAmbient n)
      (A A' : ℕ → Set (PolySpace n)),
      (∀ r < M, (P r, W r) = stepPair (iterDenomSet P ev r)) ∧
      Set.IsAddPiecewiseSyndeticSet (A' (M - 1)) ∧
      (∀ r < M, A' r ⊆ {a | c a = col₀}) ∧
      (∀ r s, r ≤ s → s < M → A' s ⊆ A' r) ∧
      (∀ r < M, A' r ⊆ A r) ∧
      (∀ r < M, ∀ x ∈ W r, evalFrac x.1 (d r).1 = ambientToFrac n (ev r x).1 ∧
        ambientToFrac n (ev r x).1 ≠ 1) ∧
      (∀ r < M, Set.InjOn (ev r) (W r : Set (PolySpace (n + 1)))) ∧
      (∀ r < M, ∀ p' ∈ iterClearedSet P_ext P W ev r,
        evalFrac p' (d r).1 = ambientToFrac n (w r p') ∧
        (IsPosPoly p' → IsPosPoly (w r p'))) ∧
      (∀ r < M, ∀ a ∈ A r, ∀ p' ∈ iterClearedSet P_ext P W ev r,
        ∃ b ∈ (if r = 0 then {a | c a = col₀} else A' (r - 1)), b.1 = a.1 + w r p') ∧
      (∀ r < M, ∀ a₁ ∈ A' r, ∀ a₂ ∈ A' r, ∀ q ∈ prefixFinset P (r + 1),
        c (a₁ * prefixProd ev q 0 r) = c (a₂ * prefixProd ev q 0 r)) := by
  classical
  have _ : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hcov : (Set.univ : Set (PolySpace n)) ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin R)), {a : PolySpace n | c a = i} := fun a _ ↦
    Set.mem_iUnion₂.mpr ⟨c a, Finset.mem_univ _, rfl⟩
  obtain ⟨col₀, _, hcol₀_ps⟩ :=
    lemma_tech (isAddPiecewiseSyndeticSet_univ_polySpace n) hcov
  have hcol₀_eq : (Set.univ ∩ {a : PolySpace n | c a = col₀}) = {a : PolySpace n | c a = col₀} :=
    Set.univ_inter _
  rw [hcol₀_eq] at hcol₀_ps
  have hStep : ∀ m : ℕ, ∃ (P W : ℕ → Finset (PolySpace (n + 1)))
      (d : ℕ → PolySpace n) (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (w : ℕ → PolyAmbient (n + 1) → PolyAmbient n)
      (A A' : ℕ → Set (PolySpace n)),
      (∀ r < m, (P r, W r) = stepPair (iterDenomSet P ev r)) ∧
      Set.IsAddPiecewiseSyndeticSet (if m = 0 then {a | c a = col₀} else A' (m - 1)) ∧
      (∀ r < m, A' r ⊆ {a | c a = col₀}) ∧
      (∀ r s, r ≤ s → s < m → A' s ⊆ A' r) ∧
      (∀ r < m, A' r ⊆ A r) ∧
      (∀ r < m, ∀ x ∈ W r, evalFrac x.1 (d r).1 = ambientToFrac n (ev r x).1 ∧
        ambientToFrac n (ev r x).1 ≠ 1) ∧
      (∀ r < m, Set.InjOn (ev r) (W r : Set (PolySpace (n + 1)))) ∧
      (∀ r < m, ∀ p' ∈ iterClearedSet P_ext P W ev r,
        evalFrac p' (d r).1 = ambientToFrac n (w r p') ∧
        (IsPosPoly p' → IsPosPoly (w r p'))) ∧
      (∀ r < m, ∀ a ∈ A r, ∀ p' ∈ iterClearedSet P_ext P W ev r,
        ∃ b ∈ (if r = 0 then {a | c a = col₀} else A' (r - 1)), b.1 = a.1 + w r p') ∧
      (∀ r < m, ∀ a₁ ∈ A' r, ∀ a₂ ∈ A' r, ∀ q ∈ prefixFinset P (r + 1),
        c (a₁ * prefixProd ev q 0 r) = c (a₂ * prefixProd ev q 0 r)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ polySpaceDefault n, fun _ _ ↦ polySpaceDefault n,
        fun _ _ ↦ 0, fun _ ↦ ∅, fun _ ↦ ∅, fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        by simp only [↓reduceIte]; exact hcol₀_ps, fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        fun _ _ _ hs ↦ absurd hs (Nat.not_lt_zero _),
        fun _ hr ↦ absurd hr (Nat.not_lt_zero _), fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        fun _ hr ↦ absurd hr (Nat.not_lt_zero _), fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        fun _ hr ↦ absurd hr (Nat.not_lt_zero _), fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨P, W, d, ev, w, A, A', hPW, hA'_ps, hA'_col, hA'_sub, hA'_A, hev_eq, hev_inj,
        hw_eq, hA_shift, hA'_mono⟩ := ih
      let P_m : Finset (PolySpace (n + 1)) := (stepPair (iterDenomSet P ev m)).1
      let W_m : Finset (PolySpace (n + 1)) := (stepPair (iterDenomSet P ev m)).2
      let P_new : ℕ → Finset (PolySpace (n + 1)) := fun r ↦ if r = m then P_m else P r
      let W_new : ℕ → Finset (PolySpace (n + 1)) := fun r ↦ if r = m then W_m else W r
      let P'_m : Finset (PolyAmbient (n + 1)) := iterClearedSet P_ext P_new W_new ev m
      let A_prev : Set (PolySpace n) := if m = 0 then {a | c a = col₀} else A' (m - 1)
      obtain ⟨d_m, w_m, _, hinj_m, hclear_m, hne_m, hA_m_ps⟩ :=
        pvd_ambient_ne_one P'_m hA'_ps ∅
      have hW_new_m : W_new m = W_m := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      let ev_m : PolySpace (n + 1) → PolySpace n := fun x ↦
        if hx : x ∈ W_m then
          ⟨w_m x.1, (hclear_m x.1 (mem_iterClearedSet_left (hW_new_m.symm ▸ hx))).2 x.2⟩
        else polySpaceDefault n
      let d_new : ℕ → PolySpace n := fun r ↦ if r = m then d_m else d r
      let ev_new : ℕ → PolySpace (n + 1) → PolySpace n := fun r ↦ if r = m then ev_m else ev r
      let w_new : ℕ → PolyAmbient (n + 1) → PolyAmbient n := fun r ↦ if r = m then w_m else w r
      let A_m : Set (PolySpace n) :=
        A_prev ∩ ⋂ p' ∈ P'_m, {a : PolySpace n | ∃ b ∈ A_prev, b.1 = a.1 + w_m p'}
      let Q_fin := {q : Fin (m + 1) → PolySpace (n + 1) // q ∈ prefixFinset P_new (m + 1)}
      let ι := Q_fin → Fin R
      have hcov_m : A_m ⊆ ⋃ f ∈ (Finset.univ : Finset ι),
          {a : PolySpace n | ∀ q : Q_fin, c (a * prefixProd ev_new q.1 0 m) = f q} := by
        intro a _
        exact Set.mem_iUnion₂.mpr ⟨fun q ↦ c (a * prefixProd ev_new q.1 0 m), Finset.mem_univ _,
          fun _ ↦ rfl⟩
      obtain ⟨f₀, _, hf₀_ps⟩ := lemma_tech hA_m_ps hcov_m
      let A'_m : Set (PolySpace n) :=
        A_m ∩ {a : PolySpace n | ∀ q : Q_fin, c (a * prefixProd ev_new q.1 0 m) = f₀ q}
      let A_new : ℕ → Set (PolySpace n) := fun r ↦ if r = m then A_m else A r
      let A'_new : ℕ → Set (PolySpace n) := fun r ↦ if r = m then A'_m else A' r
      have hP_lt : ∀ u < m, P_new u = P u := fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hu)
      have hev_lt : ∀ u < m, ev_new u = ev u := fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hu)
      have hA'_m_sub_prev : A'_m ⊆ A_prev := fun _ ha ↦ ha.1.1
      have hA'_m_col : A'_m ⊆ {a | c a = col₀} := by
        intro a ha
        have ha_prev : a ∈ A_prev := hA'_m_sub_prev ha
        by_cases hm0 : m = 0
        · simpa only [A_prev, hm0, ↓reduceIte] using ha_prev
        · have hm_lt : m - 1 < m := Nat.pred_lt hm0
          have ha' : a ∈ A' (m - 1) := by simpa only [A_prev, hm0, ↓reduceIte] using ha_prev
          exact hA'_col (m - 1) hm_lt ha'
      refine ⟨P_new, W_new, d_new, ev_new, w_new, A_new, A'_new,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · have hne : r ≠ m := Nat.ne_of_lt hlt
          simp only [P_new, W_new, hne, ↓reduceIte]
          rw [iterDenomSet_congr (fun u hu ↦ hP_lt u (hu.trans hlt))
            (fun u hu ↦ hev_lt u (hu.trans hlt))]
          exact hPW r hlt
        · simp only [P_new, W_new, ↓reduceIte]
          rw [iterDenomSet_congr hP_lt hev_lt]
      · simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, A'_new] using hf₀_ps
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · simp only [A'_new, Nat.ne_of_lt hlt, ↓reduceIte]
          exact hA'_col r hlt
        · simp only [A'_new, ↓reduceIte]
          exact hA'_m_col
      · intro r s hrs hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | rfl
        · have hrlt : r < m := lt_of_le_of_lt hrs hslt
          simp only [A'_new, Nat.ne_of_lt hrlt, Nat.ne_of_lt hslt, ↓reduceIte]
          exact hA'_sub r s hrs hslt
        · rcases eq_or_lt_of_le hrs with rfl | hrm
          · exact Set.Subset.rfl
          · have hm_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le r) hrm
            have hm0 : s ≠ 0 := Nat.ne_of_gt hm_pos
            simp only [A'_new, Nat.ne_of_lt hrm, ↓reduceIte]
            intro a ha
            have ha_prev : a ∈ A' (s - 1) := by
              simpa only [A_prev, hm0, ↓reduceIte] using hA'_m_sub_prev ha
            exact hA'_sub r (s - 1) (by omega) (Nat.pred_lt hm0) ha_prev
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · simp only [A'_new, A_new, Nat.ne_of_lt hlt, ↓reduceIte]
          exact hA'_A r hlt
        · simp only [A'_new, A_new, ↓reduceIte]
          exact fun _ ha ↦ ha.1
      · intro r hr x hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · simp only [W_new, d_new, ev_new, Nat.ne_of_lt hlt, ↓reduceIte] at hx ⊢
          exact hev_eq r hlt x hx
        · simp only [W_new, d_new, ev_new, ↓reduceIte] at hx ⊢
          simp only [ev_m, hx, ↓reduceDIte]
          exact ⟨(hclear_m x.1 (mem_iterClearedSet_left (hW_new_m.symm ▸ hx))).1,
            hne_m x.1 (mem_iterClearedSet_left (hW_new_m.symm ▸ hx))⟩
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · simp only [W_new, ev_new, Nat.ne_of_lt hlt, ↓reduceIte]
          exact hev_inj r hlt
        · simp only [W_new, ev_new, ↓reduceIte]
          intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' : x₁ ∈ W_m := Finset.mem_coe.mp hx₁
          have hx₂' : x₂ ∈ W_m := Finset.mem_coe.mp hx₂
          have hx₁_mem : x₁.1 ∈ (P'_m : Set (PolyAmbient (n + 1))) :=
            Finset.mem_coe.mpr (mem_iterClearedSet_left (hW_new_m.symm ▸ hx₁'))
          have hx₂_mem : x₂.1 ∈ (P'_m : Set (PolyAmbient (n + 1))) :=
            Finset.mem_coe.mpr (mem_iterClearedSet_left (hW_new_m.symm ▸ hx₂'))
          have hev₁ : evalFrac x₁.1 d_m.1 = ambientToFrac n (ev_m x₁).1 := by
            simp only [ev_m, hx₁', ↓reduceDIte]
            exact (hclear_m x₁.1 (mem_iterClearedSet_left (hW_new_m.symm ▸ hx₁'))).1
          have hev₂ : evalFrac x₂.1 d_m.1 = ambientToFrac n (ev_m x₂).1 := by
            simp only [ev_m, hx₂', ↓reduceDIte]
            exact (hclear_m x₂.1 (mem_iterClearedSet_left (hW_new_m.symm ▸ hx₂'))).1
          exact Subtype.ext (hinj_m hx₁_mem hx₂_mem
            (show evalFrac x₁.1 d_m.1 = evalFrac x₂.1 d_m.1 by rw [hev₁, hev₂, heq]))
      · intro r hr p' hp'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · have hne : r ≠ m := Nat.ne_of_lt hlt
          rw [iterClearedSet_congr P_ext (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
            (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
            (fun u hu ↦ hP_lt u (hu.trans hlt)) (fun u hu ↦ hev_lt u (hu.trans hlt))] at hp'
          simp only [d_new, w_new, hne, ↓reduceIte]
          exact hw_eq r hlt p' hp'
        · rw [iterClearedSet_congr P_ext rfl rfl (fun _ _ ↦ rfl) hev_lt] at hp'
          simp only [d_new, w_new, ↓reduceIte]
          exact hclear_m p' hp'
      · intro r hr a ha p' hp'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · have hne : r ≠ m := Nat.ne_of_lt hlt
          rw [iterClearedSet_congr P_ext (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
            (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
            (fun u hu ↦ hP_lt u (hu.trans hlt)) (fun u hu ↦ hev_lt u (hu.trans hlt))] at hp'
          simp only [A_new, w_new, hne, ↓reduceIte] at ha ⊢
          obtain ⟨b, hb, hbeq⟩ := hA_shift r hlt a ha p' hp'
          refine ⟨b, ?_, hbeq⟩
          by_cases hr0 : r = 0
          · simpa only [hr0, ↓reduceIte] using hb
          · have hr1_ne : r - 1 ≠ m := by omega
            simpa only [hr0, ↓reduceIte, A'_new, hr1_ne] using hb
        · rw [iterClearedSet_congr P_ext rfl rfl (fun _ _ ↦ rfl) hev_lt] at hp'
          simp only [A_new, w_new, ↓reduceIte] at ha ⊢
          obtain ⟨b, hb, hbeq⟩ := Set.mem_iInter₂.mp ha.2 p' hp'
          refine ⟨b, ?_, hbeq⟩
          by_cases hr0 : r = 0
          · simpa only [hr0, ↓reduceIte, A_prev] using hb
          · have hr1_ne : r - 1 ≠ r := Nat.pred_ne_self hr0
            simpa only [hr0, ↓reduceIte, A_prev, A'_new, hr1_ne] using hb
      · intro r hr a₁ ha₁ a₂ ha₂ q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · have hne : r ≠ m := Nat.ne_of_lt hlt
          simp only [A'_new, hne, ↓reduceIte] at ha₁ ha₂
          have hP_le : ∀ u < r + 1, P_new u = P u := fun u hu ↦ hP_lt u (by omega)
          rw [prefixFinset_congr hP_le] at hq
          rw [prefixProd_congr q (Nat.zero_le _) fun u _ _ hu ↦ hev_lt u (by omega)]
          exact hA'_mono r hlt a₁ ha₁ a₂ ha₂ q hq
        · simp only [A'_new, ↓reduceIte] at ha₁ ha₂
          exact (ha₁.2 ⟨q, hq⟩).trans (ha₂.2 ⟨q, hq⟩).symm
  obtain ⟨P, W, d, ev, w, A, A', hPW, hA'_ps, hA'_col, hA'_sub, hA'_A, hev_eq, hev_inj,
    hw_eq, hA_shift, hA'_mono⟩ := hStep M
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  simp only [hM0, ↓reduceIte] at hA'_ps
  exact ⟨col₀, P, W, d, ev, w, A, A', hPW, hA'_ps, hA'_col, hA'_sub, hA'_A, hev_eq, hev_inj,
    hw_eq, hA_shift, hA'_mono⟩

/-- Build a depth-`M` forward color-focusing hierarchy for an `R`-coloring `c` and a family
constructor
`stepPair : Finset (PolySpace n) → Finset (PolySpace (n + 1)) × Finset (PolySpace (n + 1))`
applied recursively to the accumulated denominator sets `iterDenomSet P ev r`. -/
theorem buildFocusingTree {n R M : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M)
    (P_ext : Finset (PolyAmbient (n + 1))) (c : PolySpace n → Fin R)
    (stepPair : Finset (PolySpace n) → Finset (PolySpace (n + 1)) × Finset (PolySpace (n + 1))) :
    ∃ (col₀ : Fin R) (P W : ℕ → Finset (PolySpace (n + 1)))
      (d : ℕ → PolySpace n) (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (w : ℕ → PolyAmbient (n + 1) → PolyAmbient n)
      (A A' : ℕ → Set (PolySpace n)),
      (∀ r < M, (P r, W r) = stepPair (iterDenomSet P ev r)) ∧
      Set.IsAddPiecewiseSyndeticSet (A' (M - 1)) ∧
      (∀ r < M, A' r ⊆ {a | c a = col₀}) ∧
      (∀ r s, r ≤ s → s < M → A' s ⊆ A' r) ∧
      (∀ r < M, A' r ⊆ A r) ∧
      (∀ r < M, ∀ x ∈ W r, evalFrac x.1 (d r).1 = ambientToFrac n (ev r x).1) ∧
      (∀ r < M, Set.InjOn (ev r) (W r : Set (PolySpace (n + 1)))) ∧
      (∀ r < M, ∀ p' ∈ iterClearedSet P_ext P W ev r,
        evalFrac p' (d r).1 = ambientToFrac n (w r p') ∧
        (IsPosPoly p' → IsPosPoly (w r p'))) ∧
      (∀ r < M, ∀ a ∈ A r, ∀ p' ∈ iterClearedSet P_ext P W ev r,
        ∃ b ∈ (if r = 0 then {a | c a = col₀} else A' (r - 1)), b.1 = a.1 + w r p') ∧
      (∀ r < M, ∀ a₁ ∈ A' r, ∀ a₂ ∈ A' r, ∀ q ∈ prefixFinset P (r + 1),
        c (a₁ * prefixProd ev q 0 r) = c (a₂ * prefixProd ev q 0 r)) := by
  obtain ⟨col₀, P, W, d, ev, w, A, A', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    buildFocusingTree_ne_one hR hM P_ext c stepPair
  exact ⟨col₀, P, W, d, ev, w, A, A', h1, h2, h3, h4, h5,
    fun r hr x hx ↦ (h6 r hr x hx).1, h7, h8, h9, h10⟩

/-! ### 3. Evaluation-multiplicativity, scaling, and `LevelTree` extension helpers -/

lemma eval_mul_cancel {n : ℕ} {d : PolySpace n} {ev : PolySpace (n + 1) → PolySpace n}
    {x b xb : PolySpace (n + 1)} (hxb : xb = x * b)
    (hx : evalFrac x.1 d.1 = ambientToFrac n (ev x).1)
    (hb : evalFrac b.1 d.1 = ambientToFrac n (ev b).1)
    (hxb_ev : evalFrac xb.1 d.1 = ambientToFrac n (ev xb).1) :
    ev xb = ev x * ev b := by
  apply Subtype.ext
  apply ambientToFrac_injective n
  rw [← hxb_ev, hxb, polySpace_coe_mul, evalFrac_mul, hx, hb, ← map_mul, polySpace_coe_mul]

/-- Prefix scaling `y ↦ (∏_{i ≤ s < j'} ev s (q_fin s)) * y` (or `y` if `j' ≤ i`). -/
def iterScale {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {R : ℕ} (q_fin : Fin R → PolySpace (n + 1)) (i j' : ℕ) (y : PolySpace n) : PolySpace n :=
  if i < j' then prefixProd ev q_fin i (j' - 1) * y else y

lemma iterScale_of_lt {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {R : ℕ} (q_fin : Fin R → PolySpace (n + 1)) {i j' : ℕ} (hij' : i < j') (y : PolySpace n) :
    iterScale ev q_fin i j' y = prefixProd ev q_fin i (j' - 1) * y := by
  simp [iterScale, hij']

lemma iterScale_of_not_lt {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {R : ℕ} (q_fin : Fin R → PolySpace (n + 1)) {i j' : ℕ} (hij' : ¬ i < j') (y : PolySpace n) :
    iterScale ev q_fin i j' y = y := by
  simp [iterScale, hij']

lemma iterScale_injective {n : ℕ} (ev : ℕ → PolySpace (n + 1) → PolySpace n)
    {R : ℕ} (q_fin : Fin R → PolySpace (n + 1)) (i j' : ℕ) :
    Function.Injective (iterScale ev q_fin i j') := by
  intro x₁ x₂ h
  by_cases hij' : i < j'
  · simp only [iterScale, hij', ↓reduceIte] at h
    exact mul_right_injective_polySpace (prefixProd ev q_fin i (j' - 1)) h
  · simpa only [iterScale, hij', ↓reduceIte] using h

lemma iterScale_mul_eq {n : ℕ} {d : PolySpace n}
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) {R : ℕ} (q_fin : Fin R → PolySpace (n + 1))
    (i j' : ℕ) {x b xb : PolySpace (n + 1)} (hxb : xb = x * b)
    (hx : evalFrac x.1 d.1 = ambientToFrac n (ev j' x).1)
    (hb : evalFrac b.1 d.1 = ambientToFrac n (ev j' b).1)
    (hxb_ev : evalFrac xb.1 d.1 = ambientToFrac n (ev j' xb).1) :
    iterScale ev q_fin i j' (ev j' xb) = iterScale ev q_fin i j' (ev j' x) * ev j' b := by
  rw [eval_mul_cancel hxb hx hb hxb_ev]
  by_cases hij' : i < j'
  · simp only [iterScale, hij', ↓reduceIte]
    exact Subtype.ext (by simp [polySpace_coe_mul, mul_assoc])
  · simp only [iterScale, hij', ↓reduceIte]

lemma iterated_levelTree_eq_snoc {R : ℕ} {F : Fin (R + 1) → Type*} {k : ℕ} (hk : k < R + 1)
    (t₁ : LevelTree R F ⟨k + 1, Nat.succ_lt_succ hk⟩)
    (t₀ : LevelTree R F ⟨k, Nat.lt_succ_of_lt hk⟩) (x : F ⟨k, hk⟩)
    (hLt : ∀ j (hj : j < k), t₁ ⟨j, Nat.lt_succ_of_lt hj⟩ = t₀ ⟨j, hj⟩)
    (hLast : t₁ ⟨k, Nat.lt_succ_self k⟩ = x) : t₁ = LevelTree.snoc hk t₀ x := funext fun j ↦
  if hj : j.1 < k then (hLt j.1 hj).trans (LevelTree.snoc_castLT hk t₀ x ⟨j.1, hj⟩).symm
  else (Fin.ext (show j.1 = k by have hj' : j.1 < k + 1 := j.isLt; omega) :
    j = ⟨k, Nat.lt_succ_self k⟩) ▸ hLast.trans (LevelTree.snoc_last hk t₀ x).symm

/-- Extend a `LevelTree` vertex at depth `m` along `q m, ..., q k`. -/
def iteratedExtendPrefix {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))} {m k : ℕ}
    (_ : m ≤ k) (_ : k ≤ R) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
    (q : ℕ → PolySpace (n + 1)) (hq : ∀ s, m ≤ s → s ≤ k → q s ∈ P_fin s) :
    LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨k + 1, by omega⟩ :=
  fun j ↦ if hj : j.1 < m then t ⟨j.1, hj⟩
    else ⟨q j.1, hq j.1 (by omega) (by have hj' : j.1 < k + 1 := j.isLt; omega)⟩

lemma iteratedExtendPrefix_apply {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))} {m k : ℕ}
    (hmk : m ≤ k) (hkR : k ≤ R) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
    (q : ℕ → PolySpace (n + 1)) (hq : ∀ s, m ≤ s → s ≤ k → q s ∈ P_fin s)
    (j : Fin (⟨k + 1, by omega⟩ : Fin (R + 2)).1) :
    iteratedExtendPrefix hmk hkR t q hq j =
      if hj : j.1 < m then t ⟨j.1, hj⟩
      else ⟨q j.1, hq j.1 (by omega) (by have hj' : j.1 < k + 1 := j.isLt; omega)⟩ := by
  unfold iteratedExtendPrefix; rfl

lemma iterated_extendTree_mul_mem {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))}
    {ev : ℕ → PolySpace (n + 1) → PolySpace n}
    {A_tree : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Set (PolySpace n)}
    (hSnoc : ∀ m (hm : m < R + 1) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
      (p : ↥(P_fin m)), (fun x ↦ ev m p.1 * x) '' A_tree ⟨m, by omega⟩ t =
        A_tree ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p))
    {m k : ℕ} (hmk : m ≤ k) (hkR : k ≤ R) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
    (q : ℕ → PolySpace (n + 1)) (hq : ∀ s, m ≤ s → s ≤ k → q s ∈ P_fin s) {x : PolySpace n}
    (hx : x ∈ A_tree ⟨m, by omega⟩ t) :
    intervalProd (fun s ↦ ev s (q s)) m k * x ∈
      A_tree ⟨k + 1, by omega⟩ (iteratedExtendPrefix hmk hkR t q hq) := by
  induction k, hmk using Nat.le_induction with
  | base =>
    rw [intervalProd_self, iterated_levelTree_eq_snoc (by omega)
      (iteratedExtendPrefix le_rfl hkR t q hq) t ⟨q m, hq m le_rfl le_rfl⟩
      (fun j hj ↦ Subtype.ext <| by simp [iteratedExtendPrefix, hj])
      (Subtype.ext <| by simp [iteratedExtendPrefix])]
    exact hSnoc m (by omega) t _ ▸ Set.mem_image_of_mem _ hx
  | succ k hmk ih =>
    let t_p := iteratedExtendPrefix hmk (Nat.le_of_succ_le hkR) t q
      fun s hs1 _ ↦ hq s hs1 (by omega)
    let p_t : ↥(P_fin (k + 1)) := ⟨q (k + 1), hq (k + 1) (by omega) le_rfl⟩
    rw [intervalProd_succ_right _ hmk, mul_comm _ (ev (k + 1) _), mul_assoc,
      iterated_levelTree_eq_snoc (by omega)
        (iteratedExtendPrefix (Nat.le_succ_of_le hmk) hkR t q hq) t_p p_t
        (fun j hj ↦ Subtype.ext <| by simp [iteratedExtendPrefix, t_p])
        (Subtype.ext <| by simp [iteratedExtendPrefix, p_t, show ¬ k + 1 < m by omega])]
    exact hSnoc (k + 1) (by omega) t_p p_t ▸ Set.mem_image_of_mem _
      (ih (by omega) t (fun s hs1 _ ↦ hq s hs1 (by omega)) hx)

end

end

end Papers.arxiv_2210_14311
