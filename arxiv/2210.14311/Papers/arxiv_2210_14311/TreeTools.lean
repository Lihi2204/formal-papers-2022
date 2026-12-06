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

public import Papers.arxiv_2210_14311.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Shared Tree-Focusing Infrastructure for `arxiv-2210.14311`

This module provides shared helper infrastructure for the Section 4 and Section 3 color-focusing
proofs: nonempty interval products `intervalProd` over semigroups without unit (such as
`PolySpace n`), lower-level scaling and division operations `mulByLowerPos` and `divByLowerPos`,
a `Finite`-coloring corollary of `IsFinsetRamseyOn.exists_finset_ramsey`, nonemptiness of all
sets in `InTreeTower`, the unified inductive predicate `IsAmbientCompositeRamsey`,
witness-finset evaluation closure `IsEvalClosedFamily` (`InTreeTower.isEvalClosedFamily`), and
the iterated denominator/composition polynomial constructors `iterDenomSet`, `iterShiftPolySet`,
`compPolySpace`, and `divCompPolySpace`.

## Main declarations

- `Papers.«arxiv-2210.14311».intervalProd`: contiguous interval products `f a * ... * f b` for
  `a ≤ b` in any multiplicative semigroup (avoiding any reliance on a multiplicative identity).
- `Papers.«arxiv-2210.14311».mulByLowerPos`, `Papers.«arxiv-2210.14311».divByLowerPos`,
  `Papers.«arxiv-2210.14311».divByLowerPosSpace`: scaling and dividing higher-level polynomials
  by lower-level positive elements, with `divByLowerPos_eval_cancel`.
- `Papers.«arxiv-2210.14311».IsFinsetRamseyOn.exists_finset_ramsey_fintype`: compactness
  principle for arbitrary `[Finite γ] [Nonempty γ]` colorings.
- `Papers.«arxiv-2210.14311».IsAmbientCompositeRamsey`: unified composite Ramsey invariant
  preserved by `InTreeTower`.
- `Papers.«arxiv-2210.14311».IsEvalClosedFamily`,
  `Papers.«arxiv-2210.14311».compositeFamily_eval_mem`,
  `Papers.«arxiv-2210.14311».InTreeTower.isEvalClosedFamily`: witness-finset evaluation closure
  across all levels of `InTreeTower`.
- `Papers.«arxiv-2210.14311».liftPolySpace`, `Papers.«arxiv-2210.14311».compPolySpace`,
  `Papers.«arxiv-2210.14311».divCompPolySpace`, `Papers.«arxiv-2210.14311».iterDenomSet`,
  `Papers.«arxiv-2210.14311».iterShiftPolySet`: iterated focusing tree shift polynomials.

## Source correspondence

- `main.tex` (`arXiv:2210.14311`):
  - Section 4 (`geo proof`, `linear proof`, `prop iterated full`, `iterated full`): interval
    products of evaluated polynomials, quotient-polynomial scaling, witness-finset evaluation
    closure, and denominator sets for iterated color focusing.
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-! ### 1. Semigroup interval products without unit -/

/-- Nonempty interval product `f a * f (a + 1) * ... * f b` for `a ≤ b` (returns `f a` if
`b < a`), avoiding any reliance on a multiplicative identity `1`. -/
def intervalProd {α : Type*} [Mul α] (f : ℕ → α) (a b : ℕ) : α :=
  if a ≤ b then Nat.rec (f a) (fun k acc ↦ acc * f (a + k + 1)) (b - a) else f a

@[simp]
lemma intervalProd_self {α : Type*} [Mul α] (f : ℕ → α) (a : ℕ) :
    intervalProd f a a = f a := by
  simp [intervalProd]

lemma intervalProd_succ_right {α : Type*} [Mul α] (f : ℕ → α) {a b : ℕ} (hab : a ≤ b) :
    intervalProd f a (b + 1) = intervalProd f a b * f (b + 1) := by
  have hab1 : a ≤ b + 1 := Nat.le_succ_of_le hab
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  have hadd : a + (b - a) + 1 = b + 1 := by omega
  simp only [intervalProd, hab, hab1, ↓reduceIte, hsub, hadd]

lemma intervalProd_succ_left {α : Type*} [Semigroup α] (f : ℕ → α) {a b : ℕ} (hab : a < b) :
    intervalProd f a b = f a * intervalProd f (a + 1) b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
  subst hk
  induction k with
  | zero =>
    rw [Nat.add_zero, intervalProd_succ_right f le_rfl, intervalProd_self, intervalProd_self]
  | succ k ih =>
    have hlt : a < a + k + 1 := by omega
    have hle1 : a ≤ a + k + 1 := hlt.le
    have hle2 : a + 1 ≤ a + k + 1 := by omega
    have heq1 : a + (k + 1) + 1 = (a + k + 1) + 1 := by omega
    rw [heq1, intervalProd_succ_right f hle1, intervalProd_succ_right f hle2, ih hlt, mul_assoc]

lemma intervalProd_split {α : Type*} [Semigroup α] (f : ℕ → α) {a m b : ℕ}
    (ham : a ≤ m) (hmb : m < b) :
    intervalProd f a b = intervalProd f a m * intervalProd f (m + 1) b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmb
  subst hk
  induction k with
  | zero =>
    rw [Nat.add_zero, intervalProd_succ_right f ham, intervalProd_self]
  | succ k ih =>
    have hlt : m < m + k + 1 := by omega
    have hle1 : a ≤ m + k + 1 := ham.trans hlt.le
    have hle2 : m + 1 ≤ m + k + 1 := by omega
    have heq1 : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
    rw [heq1, intervalProd_succ_right f hle1, intervalProd_succ_right f hle2, ih hlt, mul_assoc]

lemma intervalProd_congr {α : Type*} [Mul α] {f g : ℕ → α} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k ≤ b → f k = g k) :
    intervalProd f a b = intervalProd g a b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  subst hd
  clear hab
  induction d with
  | zero =>
    rw [Nat.add_zero, intervalProd_self, intervalProd_self, h a le_rfl le_rfl]
  | succ d ih =>
    have hle : a ≤ a + d := Nat.le_add_right a d
    rw [← Nat.add_assoc, intervalProd_succ_right f hle, intervalProd_succ_right g hle]
    rw [ih (fun k hk1 hk2 ↦ h k hk1 (Nat.le_succ_of_le hk2)),
      h (a + d + 1) (by omega) (by omega)]

lemma coe_intervalProd_polySpace {n : ℕ} (f : ℕ → PolySpace n) (a b : ℕ) :
    (intervalProd f a b : PolySpace n).1 = intervalProd (fun k ↦ (f k).1) a b := by
  by_cases hab : a ≤ b
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    subst hd
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have hle : a ≤ a + d := Nat.le_add_right a d
      rw [← Nat.add_assoc, intervalProd_succ_right f hle,
        intervalProd_succ_right (fun k ↦ (f k).1) hle, polySpace_coe_mul, ih]
  · simp [intervalProd, hab]

lemma ambientToFrac_intervalProd_split {n : ℕ} (f : ℕ → PolySpace n) {a b : ℕ} (hab : a ≤ b) :
    ambientToFrac n (intervalProd f a b).1 =
      ∏ k ∈ Finset.Icc a b, ambientToFrac n (f k).1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  subst hd
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : a ≤ a + d := Nat.le_add_right a d
    have hIcc : Finset.Icc a (a + d + 1) = insert (a + d + 1) (Finset.Icc a (a + d)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : a + d + 1 ∉ Finset.Icc a (a + d) := by
      simp only [Finset.mem_Icc]
      omega
    rw [← Nat.add_assoc, intervalProd_succ_right f hle, polySpace_coe_mul, map_mul, ih,
      hIcc, Finset.prod_insert hnot, mul_comm]

/-! ### 2. Lower-level scaling and division -/

/-- Multiply a polynomial `p : PolyAmbient (n + 1)` by a lower-level element `c : PolySpace n`. -/
def mulByLowerPos {n : ℕ} (c : PolySpace n) (p : PolyAmbient (n + 1)) : PolyAmbient (n + 1) :=
  smulPosDenom (ambientToFrac n c.1) c.2.isPosFrac_ambientToFrac.isPosDenom p

/-- Multiply a polynomial `p : PolySpace (n + 1)` by a lower-level `c : PolySpace n` inside
`PolySpace (n + 1)`. -/
def mulByLowerPosSpace {n : ℕ} (c : PolySpace n) (p : PolySpace (n + 1)) : PolySpace (n + 1) :=
  ⟨mulByLowerPos c p.1, p.2.smulPosDenom c.2.isPosFrac_ambientToFrac⟩

@[simp]
lemma evalFrac_mulByLowerPos {n : ℕ} (c : PolySpace n) (p : PolyAmbient (n + 1))
    (d : PolyAmbient n) :
    evalFrac (mulByLowerPos c p) d = ambientToFrac n c.1 * evalFrac p d :=
  evalFrac_smulPosDenom (ambientToFrac n c.1) c.2.isPosFrac_ambientToFrac.isPosDenom p d

@[simp]
lemma mulByLowerPosSpace_coe {n : ℕ} (c : PolySpace n) (p : PolySpace (n + 1)) :
    (mulByLowerPosSpace c p : PolyAmbient (n + 1)) = mulByLowerPos c p.1 := by
  simp [mulByLowerPosSpace]

/-- Divide a level-`(n + 2)` polynomial `q : PolyAmbient (n + 2)` by a level-`n` element
`D : PolySpace n`. -/
def divByLowerPos {n : ℕ} (q : PolyAmbient (n + 2)) (D : PolySpace n) : PolyAmbient (n + 2) :=
  smulPosDenom (embedFrac n (ambientToFrac n D.1)⁻¹)
    D.2.isPosFrac_ambientToFrac.inv.embedFrac.isPosDenom q

/-- Divide a positive level-`(n + 2)` polynomial `q : PolySpace (n + 2)` by `D : PolySpace n`
inside `PolySpace (n + 2)`. -/
def divByLowerPosSpace {n : ℕ} (q : PolySpace (n + 2)) (D : PolySpace n) : PolySpace (n + 2) :=
  ⟨divByLowerPos q.1 D, q.2.smulPosDenom D.2.isPosFrac_ambientToFrac.inv.embedFrac⟩

@[simp]
lemma evalFrac_divByLowerPos {n : ℕ} (q : PolyAmbient (n + 2)) (D : PolySpace n)
    (b : PolyAmbient (n + 1)) :
    evalFrac (divByLowerPos q D) b = embedFrac n (ambientToFrac n D.1)⁻¹ * evalFrac q b :=
  evalFrac_smulPosDenom _ _ q b

@[simp]
lemma divByLowerPosSpace_coe {n : ℕ} (q : PolySpace (n + 2)) (D : PolySpace n) :
    (divByLowerPosSpace q D : PolyAmbient (n + 2)) = divByLowerPos q.1 D := by
  simp [divByLowerPosSpace]

/-- Key denominator-cancellation lemma for Proposition 4.5 / Claim 4.6:
if `evalFrac q b.1 = ambientToFrac (n + 1) g`, `evalFrac (divByLowerPos q D) b.1 =
ambientToFrac (n + 1) u`, and `evalFrac u d.1 = ambientToFrac n w`, then
`evalFrac g d.1 = ambientToFrac n D.1 * ambientToFrac n w`. -/
theorem divByLowerPos_eval_cancel {n : ℕ} {q : PolyAmbient (n + 2)} {D : PolySpace n}
    {b : PolySpace (n + 1)} {g u : PolyAmbient (n + 1)} {d : PolySpace n} {w : PolyAmbient n}
    (hqg : evalFrac q b.1 = ambientToFrac (n + 1) g)
    (hqu : evalFrac (divByLowerPos q D) b.1 = ambientToFrac (n + 1) u)
    (hud : evalFrac u d.1 = ambientToFrac n w) :
    evalFrac g d.1 = ambientToFrac n D.1 * ambientToFrac n w := by
  have hmul_frac : ambientToFrac (n + 1) (mulByLowerPos D u) = ambientToFrac (n + 1) g := by
    rw [mulByLowerPos, ambientToFrac_smulPosDenom, ← hqu, evalFrac_divByLowerPos, hqg,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ D.2.isPosFrac_ambientToFrac.ne_zero, map_one,
      one_mul]
  have hmul : mulByLowerPos D u = g := ambientToFrac_injective (n + 1) hmul_frac
  rw [← hmul, evalFrac_mulByLowerPos, hud]

/-! ### 3. Fintype Ramsey compactness, `InTreeTower.nonempty`, and `IsAmbientCompositeRamsey` -/

/-- Compactness principle for arbitrary finite colorings `[Finite γ] [Nonempty γ]`. -/
theorem IsFinsetRamseyOn.exists_finset_ramsey_fintype {α γ : Type*} [Finite γ] [Nonempty γ]
    {ℬ : Set (Finset α)} (hℬ : IsFinsetRamseyOn ℬ) :
    ∃ P : Finset α, ∀ c : α → γ, ∃ B ∈ ℬ, B ⊆ P ∧ ∃ col : γ, ∀ x ∈ B, c x = col := by
  have _ : Fintype γ := Fintype.ofFinite γ
  have hr : 1 ≤ Fintype.card γ := Fintype.card_pos
  obtain ⟨P, hP⟩ := hℬ.exists_finset_ramsey hr
  refine ⟨P, fun c ↦ ?_⟩
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  obtain ⟨B, hBℬ, hBP, col', hcol'⟩ := hP (e ∘ c)
  refine ⟨B, hBℬ, hBP, e.symm col', fun x hx ↦ ?_⟩
  have hx' := hcol' x hx
  exact e.injective (by simpa using hx')

/-- Extract a `k`-element `Finset` from any infinite set. -/
lemma infinite_exists_finset_card {α : Type*} {X : Set α} (hX : X.Infinite) (k : ℕ) :
    ∃ X₀ : Finset α, X₀.card = k ∧ (X₀ : Set α) ⊆ X := by
  obtain ⟨X₀, hX₀sub, hX₀card⟩ := hX.exists_subset_card_eq k
  exact ⟨X₀, hX₀card, hX₀sub⟩

/-- Every set in every family generated by `InTreeTower` is nonempty. -/
theorem InTreeTower.nonempty {𝒯 : ∀ n : ℕ, Set (Finset (PolySpace n))}
    (h𝒯 : InTreeTower 𝒯) : ∀ (n : ℕ) {B : Finset (PolySpace n)}, B ∈ 𝒯 n → B.Nonempty := by
  induction h𝒯 with
  | linearRado S =>
    intro n B hB
    rw [S.mem_linearPolySet_iff] at hB
    rcases hB with ⟨y, _, hyB⟩
    obtain ⟨j₀⟩ := S.colsNonempty
    exact ⟨y j₀, Finset.mem_coe.mp (hyB ▸ Set.mem_range_self j₀)⟩
  | geomRado S =>
    intro n B hB
    rw [S.mem_geomPolySet_iff] at hB
    rcases hB with ⟨t, _, htB⟩
    obtain ⟨j₀⟩ := S.colsNonempty
    exact ⟨t j₀, Finset.mem_coe.mp (htB ▸ Set.mem_range_self j₀)⟩
  | @step 𝒯' _ k P _ =>
    intro n S hS
    rw [mem_compositeFamily_iff] at hS
    rcases hS with ⟨X, _, hXcard, _, _, hSEq⟩
    have hXne : X.Nonempty := Finset.card_pos.mp (hXcard ▸ k.pos)
    rcases hXne with ⟨x₀, hx₀⟩
    exact ⟨x₀, Finset.mem_coe.mp (hSEq ▸ Set.mem_union_left _ (Set.mem_union_left _ hx₀))⟩

/-- Unified composite Ramsey invariant across levels `n : ℕ` for a tower `ℬ`:
for every `n`, every finite `P : Finset (PolyAmbient (n + 1))`, and every finite coloring of
`PolySpace n`, there exist an infinite `X ⊆ PolySpace n`, a `B ∈ ℬ n`, a color `col`, and
evaluations `evP : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n` such that
`{x, x * b, x + p(b)}` is monochromatic in `PolySpace n`. -/
def IsAmbientCompositeRamsey (ℬ : ∀ n : ℕ, Set (Finset (PolySpace n))) : Prop :=
  ∀ (n : ℕ) (P : Finset (PolyAmbient (n + 1))) {r : ℕ} (_ : 1 ≤ r) (c : PolySpace n → Fin r),
    ∃ (X : Set (PolySpace n)) (B : Finset (PolySpace n)) (col : Fin r)
      (evP : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n),
      X.Infinite ∧ B ∈ ℬ n ∧
      (∀ x ∈ X, c x = col) ∧
      (∀ x ∈ X, ∀ b ∈ B, c (x * b) = col) ∧
      (∀ p ∈ P, ∀ b ∈ B, evalFrac p b.1 = ambientToFrac n (evP p b)) ∧
      (∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P,
        ∃ y : PolySpace n, y.1 = x.1 + evP p b ∧ c y = col)

/-- Unfolding equivalence for `IsAmbientCompositeRamsey`. -/
lemma isAmbientCompositeRamsey_iff {ℬ : ∀ n : ℕ, Set (Finset (PolySpace n))} :
    IsAmbientCompositeRamsey ℬ ↔
      ∀ (n : ℕ) (P : Finset (PolyAmbient (n + 1))) {r : ℕ} (_ : 1 ≤ r)
        (c : PolySpace n → Fin r),
        ∃ (X : Set (PolySpace n)) (B : Finset (PolySpace n)) (col : Fin r)
          (evP : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n),
          X.Infinite ∧ B ∈ ℬ n ∧
          (∀ x ∈ X, c x = col) ∧
          (∀ x ∈ X, ∀ b ∈ B, c (x * b) = col) ∧
          (∀ p ∈ P, ∀ b ∈ B, evalFrac p b.1 = ambientToFrac n (evP p b)) ∧
          (∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P,
            ∃ y : PolySpace n, y.1 = x.1 + evP p b ∧ c y = col) :=
  Iff.rfl

/-! ### 4. Witness-finset evaluation closure (`IsEvalClosedFamily`) -/

private lemma ambientToFrac_posPow {n : ℕ} (d : PolyAmbient n) (k : ℕ+) :
    ambientToFrac n (posPow d k) = ambientToFrac n d ^ (k : ℕ) := by
  induction k using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [posPow_succ, map_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]

/-- Evaluating an integral polynomial of `b` at `d` agrees with evaluating at `b'`. -/
lemma evalFrac_evalIntAmbient {n : ℕ} (p : Polynomial ℤ) (b : PolySpace (n + 1))
    {d b' : PolySpace n} (hb : evalFrac b.1 d.1 = ambientToFrac n b'.1) :
    evalFrac (evalIntAmbient p b) d.1 = ambientToFrac n (evalIntAmbient p b') := by
  classical
  rw [evalIntAmbient_def, evalIntAmbient_def, ← evalFracHom_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hev : evalFrac (posPow b.1 (⟨j, hj⟩ : ℕ+)) d.1 =
        evalFrac b.1 d.1 ^ ((⟨j, hj⟩ : ℕ+) : ℕ) :=
      evalFrac_posPow b.1 ⟨j, hj⟩ d.1
    have hpow : ambientToFrac n (posPow b'.1 (⟨j, hj⟩ : ℕ+)) =
        ambientToFrac n b'.1 ^ ((⟨j, hj⟩ : ℕ+) : ℕ) :=
      ambientToFrac_posPow b'.1 ⟨j, hj⟩
    rw [evalFracHom_apply, evalFrac_zsmul, hev, hb, map_zsmul, hpow, zsmul_eq_mul]
  · simp

/-- A level-indexed family `ℬ` is evaluation-closed if every `B ∈ ℬ (m + 1)` admits a finite
witness set `W` containing `B` such that every evaluation clearing, avoiding `1`, and injective
on `W` maps `B` into `ℬ m`. -/
def IsEvalClosedFamily (ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))) : Prop :=
  ∀ m : ℕ, ∀ B ∈ ℬ (m + 1), ∃ W : Finset (PolySpace (m + 1)),
    B ⊆ W ∧
    ∀ [DecidableEq (PolySpace m)] {d : PolySpace m} {f : PolySpace (m + 1) → PolySpace m},
      (∀ w ∈ W, evalFrac w.1 d.1 = ambientToFrac m (f w).1) →
      (∀ w ∈ W, ambientToFrac m (f w).1 ≠ 1) →
      Set.InjOn f (W : Set (PolySpace (m + 1))) →
      B.image f ∈ ℬ m

/-- Unfolding equivalence for `IsEvalClosedFamily`. -/
lemma isEvalClosedFamily_iff (ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))) :
    IsEvalClosedFamily ℬ ↔
      ∀ m : ℕ, ∀ B ∈ ℬ (m + 1), ∃ W : Finset (PolySpace (m + 1)),
        B ⊆ W ∧
        ∀ [DecidableEq (PolySpace m)] {d : PolySpace m} {f : PolySpace (m + 1) → PolySpace m},
          (∀ w ∈ W, evalFrac w.1 d.1 = ambientToFrac m (f w).1) →
          (∀ w ∈ W, ambientToFrac m (f w).1 ≠ 1) →
          Set.InjOn f (W : Set (PolySpace (m + 1))) →
          B.image f ∈ ℬ m :=
  Iff.rfl

/-- Every linear Rado family satisfies `IsEvalClosedFamily`. -/
theorem RadoSystem.linearPolySet_isEvalClosedFamily (S : RadoSystem) :
    IsEvalClosedFamily S.linearPolySet := by
  intro m B hB
  exact ⟨B, Finset.Subset.rfl, fun hf _ _ ↦ S.linearPolySet_eval hB hf⟩

/-- Every geometric Rado family satisfies `IsEvalClosedFamily`. -/
theorem RadoSystem.geomPolySet_isEvalClosedFamily (S : RadoSystem) :
    IsEvalClosedFamily S.geomPolySet := by
  intro m B hB
  refine ⟨B, Finset.Subset.rfl, fun {_} {d} {f} hf hf_ne _ ↦ ?_⟩
  rw [S.mem_geomPolySet_iff] at hB ⊢
  obtain ⟨t, ht, htB⟩ := hB
  refine ⟨fun j ↦ f (t j), S.geomTuplePred_eval ht (d := d) (fun j ↦ ?_) (fun j ↦ ?_), ?_⟩
  · exact hf (t j) (Finset.mem_coe.mp (htB ▸ Set.mem_range_self j))
  · exact hf_ne (t j) (Finset.mem_coe.mp (htB ▸ Set.mem_range_self j))
  · ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨w, hwB, rfl⟩
      obtain ⟨j, hj⟩ := htB ▸ Finset.mem_coe.mpr hwB
      exact ⟨j, congrArg f hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨t j, Finset.mem_coe.mp (htB ▸ Set.mem_range_self j), rfl⟩

/-- `compositeFamily` preserves `IsEvalClosedFamily`. -/
theorem compositeFamily_eval_mem {k : ℕ+} {P₀ : Finset IntZeroPoly}
    {ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))} (hℬ_eval : IsEvalClosedFamily ℬ) :
    IsEvalClosedFamily (compositeFamily k P₀ ℬ) := by
  classical
  intro m S hS
  rw [mem_compositeFamily_iff] at hS
  obtain ⟨X, B, hXcard, hB, hpos, hSEq⟩ := hS
  obtain ⟨W_B, hBW, hW_B⟩ := hℬ_eval m B hB
  refine ⟨S ∪ W_B, Finset.subset_union_left, fun {_} {d} {f} hf hf_ne hinj ↦ ?_⟩
  have hfS : ∀ s ∈ S, evalFrac s.1 d.1 = ambientToFrac m (f s).1 :=
    fun s hs ↦ hf s (Finset.mem_union_left _ hs)
  have hB_img : B.image f ∈ ℬ m :=
    hW_B (fun w hw ↦ hf w (Finset.mem_union_right _ hw))
      (fun w hw ↦ hf_ne w (Finset.mem_union_right _ hw))
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_right))
  have hX_sub : X ⊆ S := fun x hx ↦
    Finset.mem_coe.mp (hSEq ▸ Set.mem_union_left _ (Set.mem_union_left _ hx))
  have hX_card : (X.image f).card = (k : ℕ) := by
    rw [Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (hX_sub.trans Finset.subset_union_left))), hXcard]
  have hfB : ∀ b ∈ B, evalFrac b.1 d.1 = ambientToFrac m (f b).1 :=
    fun b hb ↦ hf b (Finset.mem_union_right _ (hBW hb))
  have hf_mul : ∀ {x b : PolySpace (m + 1)}, x ∈ X → b ∈ B →
      f (x * b) = f x * f b := by
    intro x b hx hb
    have hxb_mem : x * b ∈ S :=
      Finset.mem_coe.mp (hSEq ▸ Set.mem_union_left _ (Set.mem_union_right _ ⟨x, hx, b, hb, rfl⟩))
    apply Subtype.ext
    apply ambientToFrac_injective m
    rw [← hfS (x * b) hxb_mem, polySpace_coe_mul, evalFrac_mul, hfS x (hX_sub hx),
      hfB b hb, ← map_mul, polySpace_coe_mul]
  have hf_add : ∀ {x b : PolySpace (m + 1)} {p : IntZeroPoly}
      (hx : x ∈ X) (hb : b ∈ B) (hp : p ∈ P₀),
      (f ⟨x.1 + evalIntAmbient p.1 b, hpos x hx b hb p hp⟩).1 =
        (f x).1 + evalIntAmbient p.1 (f b) := by
    intro x b p hx hb hp
    let y : PolySpace (m + 1) := ⟨x.1 + evalIntAmbient p.1 b, hpos x hx b hb p hp⟩
    have hy_mem : y ∈ S :=
      Finset.mem_coe.mp (hSEq ▸ Set.mem_union_right _ ⟨x, hx, b, hb, p, hp, rfl⟩)
    apply ambientToFrac_injective m
    rw [← hfS y hy_mem, evalFrac_add, hfS x (hX_sub hx),
      evalFrac_evalIntAmbient p.1 b (hfB b hb), ← map_add]
  have hpos' : ∀ x' ∈ X.image f, ∀ b' ∈ B.image f, ∀ p ∈ P₀,
      IsPosPoly (x'.1 + evalIntAmbient p.1 b') := by
    intro x' hx' b' hb' p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    rw [← hf_add hx hb hp]
    exact (f ⟨x.1 + evalIntAmbient p.1 b, hpos x hx b hb p hp⟩).2
  rw [mem_compositeFamily_iff]
  refine ⟨X.image f, B.image f, hX_card, hB_img, hpos', ?_⟩
  ext z
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_image, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hsS, rfl⟩
    have hs_set : s ∈ (S : Set (PolySpace (m + 1))) := Finset.mem_coe.mpr hsS
    rw [hSEq] at hs_set
    rcases hs_set with (hsX | ⟨x, hx, b, hb, rfl⟩) | ⟨x, hx, b, hb, p, hp, hsEq⟩
    · left; left; exact ⟨s, hsX, rfl⟩
    · left; right
      exact ⟨f x, ⟨x, hx, rfl⟩, f b, ⟨b, hb, rfl⟩, hf_mul hx hb⟩
    · right
      have hs_sub : s = ⟨x.1 + evalIntAmbient p.1 b, hpos x hx b hb p hp⟩ := Subtype.ext hsEq
      refine ⟨f x, ⟨x, hx, rfl⟩, f b, ⟨b, hb, rfl⟩, p, hp, ?_⟩
      rw [hs_sub, hf_add hx hb hp]
  · rintro ((⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩) |
        ⟨_, ⟨x, hx, rfl⟩, _, ⟨b, hb, rfl⟩, p, hp, hzEq⟩)
    · exact ⟨x, hX_sub hx, rfl⟩
    · have hxb_mem : x * b ∈ S :=
        Finset.mem_coe.mp (hSEq ▸ Set.mem_union_left _ (Set.mem_union_right _ ⟨x, hx, b, hb, rfl⟩))
      exact ⟨x * b, hxb_mem, hf_mul hx hb⟩
    · let y : PolySpace (m + 1) := ⟨x.1 + evalIntAmbient p.1 b, hpos x hx b hb p hp⟩
      have hy_mem : y ∈ S :=
        Finset.mem_coe.mp (hSEq ▸ Set.mem_union_right _ ⟨x, hx, b, hb, p, hp, rfl⟩)
      refine ⟨y, hy_mem, Subtype.ext ?_⟩
      rw [hzEq, hf_add hx hb hp]

/-- Every family generated by `InTreeTower` satisfies `IsEvalClosedFamily`. -/
theorem InTreeTower.isEvalClosedFamily {𝒯 : ∀ n : ℕ, Set (Finset (PolySpace n))}
    (h𝒯 : InTreeTower 𝒯) : IsEvalClosedFamily 𝒯 := by
  induction h𝒯 with
  | linearRado S => exact S.linearPolySet_isEvalClosedFamily
  | geomRado S => exact S.geomPolySet_isEvalClosedFamily
  | step _ _ _ ih => exact compositeFamily_eval_mem ih

/-! ### 5. Iterated focusing polynomial and denominator constructors -/

/-- Canonical positive element in `PolySpace n`. -/
def polySpaceDefault (n : ℕ) : PolySpace n :=
  match n with
  | 0 => polySpaceZeroEquiv 1
  | k + 1 => varXPos k

/-- Lift `p : PolySpace (n + 1)` into `PolySpace (n + 2)` via variable-index shift. -/
def liftPolySpace {n : ℕ} (p : PolySpace (n + 1)) : PolySpace (n + 2) :=
  ⟨liftPoly p.1, p.2.liftPoly⟩

@[simp]
lemma liftPolySpace_coe {n : ℕ} (p : PolySpace (n + 1)) :
    (liftPolySpace p : PolyAmbient (n + 2)) = liftPoly p.1 := by
  simp [liftPolySpace]

/-- Composition `p'(b)` of two level-`(n + 1)` positive polynomials inside `PolySpace (n + 1)`. -/
def compPolySpace {n : ℕ} (p' b : PolySpace (n + 1)) : PolySpace (n + 1) :=
  ⟨compAmbient p'.1 b.1, p'.2.compAmbient b.2⟩

@[simp]
lemma compPolySpace_coe {n : ℕ} (p' b : PolySpace (n + 1)) :
    (compPolySpace p' b : PolyAmbient (n + 1)) = compAmbient p'.1 b.1 := by
  simp [compPolySpace]

/-- Scaled composition `p'(b) / D` of `p', b : PolySpace (n + 1)` by a lower-level element
`D : PolySpace n` inside `PolySpace (n + 1)`. -/
def divCompPolySpace {n : ℕ} (p' b : PolySpace (n + 1)) (D : PolySpace n) : PolySpace (n + 1) :=
  ⟨smulPosDenom (ambientToFrac n D.1)⁻¹ D.2.isPosFrac_ambientToFrac.inv.isPosDenom
    (compAmbient p'.1 b.1),
    (p'.2.compAmbient b.2).smulPosDenom D.2.isPosFrac_ambientToFrac.inv⟩

@[simp]
lemma divCompPolySpace_coe {n : ℕ} (p' b : PolySpace (n + 1)) (D : PolySpace n) :
    (divCompPolySpace p' b D : PolyAmbient (n + 1)) =
      smulPosDenom (ambientToFrac n D.1)⁻¹ D.2.isPosFrac_ambientToFrac.inv.isPosDenom
        (compAmbient p'.1 b.1) := by
  simp [divCompPolySpace]

lemma evalFrac_liftPolySpace {n : ℕ} (p' b : PolySpace (n + 1)) :
    evalFrac (liftPolySpace p').1 b.1 = ambientToFrac (n + 1) (compPolySpace p' b).1 :=
  evalFrac_liftPoly_eq_ambientToFrac_comp p'.1 b.1

lemma evalFrac_divByLowerPosSpace_liftPolySpace {n : ℕ} (p' b : PolySpace (n + 1))
    (D : PolySpace n) :
    evalFrac (divByLowerPosSpace (liftPolySpace p') D).1 b.1 =
      ambientToFrac (n + 1) (divCompPolySpace p' b D).1 := by
  rw [divByLowerPosSpace_coe, evalFrac_divByLowerPos, evalFrac_liftPolySpace,
    compPolySpace_coe, divCompPolySpace_coe, ambientToFrac_smulPosDenom]

/-- Finite set of contiguous prefix products `∏_{a ≤ j < r} ev j (q j)` (`0 ≤ a < r`,
`q j ∈ P_fin j`) appearing as denominators at level `r` of Claim 4.6. -/
def iterDenomSet {n : ℕ} (P_fin : ℕ → Finset (PolySpace (n + 1)))
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) (r : ℕ) : Finset (PolySpace n) := by
  classical
  exact ((Finset.range r) ×ˢ Fintype.piFinset fun s : Fin r ↦ P_fin s.1).image fun aq ↦
    intervalProd (fun s ↦ if hs : s < r then ev s (aq.2 ⟨s, hs⟩) else polySpaceDefault n)
      aq.1 (r - 1)

lemma mem_iterDenomSet_iff {n : ℕ} (P_fin : ℕ → Finset (PolySpace (n + 1)))
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) (r : ℕ) (D : PolySpace n) :
    D ∈ iterDenomSet P_fin ev r ↔
      ∃ a < r, ∃ q : ℕ → PolySpace (n + 1), (∀ s < r, q s ∈ P_fin s) ∧
        D = intervalProd (fun s ↦ ev s (q s)) a (r - 1) := by
  classical
  simp only [iterDenomSet, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨a, q'⟩, ⟨ha, hq'⟩, rfl⟩
    refine ⟨a, ha, fun s ↦ if hs : s < r then q' ⟨s, hs⟩ else polySpaceDefault (n + 1),
      fun s hs ↦ by simpa only [hs, ↓reduceDIte] using hq' ⟨s, hs⟩, ?_⟩
    refine intervalProd_congr (by omega) fun s _ hsr ↦ ?_
    have hs : s < r := by omega
    simp only [hs, ↓reduceDIte]
  · rintro ⟨a, ha, q, hq, rfl⟩
    let q' : Fin r → PolySpace (n + 1) := fun s ↦ q s.1
    refine ⟨(a, q'), ⟨ha, fun s ↦ hq s.1 s.2⟩, ?_⟩
    refine intervalProd_congr (by omega) fun s _ hsr ↦ ?_
    have hs : s < r := by omega
    simp only [hs, ↓reduceDIte, q']

@[simp]
lemma iterDenomSet_zero {n : ℕ} (P_fin : ℕ → Finset (PolySpace (n + 1)))
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) :
    iterDenomSet P_fin ev 0 = ∅ := by
  ext D
  simp [mem_iterDenomSet_iff]

lemma iterDenomSet_congr {n : ℕ} {P₁ P₂ : ℕ → Finset (PolySpace (n + 1))}
    {ev₁ ev₂ : ℕ → PolySpace (n + 1) → PolySpace n} {r : ℕ}
    (hP : ∀ s < r, P₁ s = P₂ s) (hev : ∀ s < r, ev₁ s = ev₂ s) :
    iterDenomSet P₁ ev₁ r = iterDenomSet P₂ ev₂ r := by
  ext D
  simp only [mem_iterDenomSet_iff]
  constructor <;> rintro ⟨a, ha, q, hq, rfl⟩ <;> refine ⟨a, ha, q, fun s hs ↦ ?_, ?_⟩
  · exact hP s hs ▸ hq s hs
  · exact intervalProd_congr (by omega) fun s _ hsr ↦ by rw [hev s (by omega)]
  · exact (hP s hs).symm ▸ hq s hs
  · exact intervalProd_congr (by omega) fun s _ hsr ↦ by rw [hev s (by omega)]

/-- Level-`(n + 2)` polynomial shift set `{p'(·)} ∪ {p'(·) / D : D ∈ 𝒟}` appearing in
Claim 4.6 (2). -/
def iterShiftPolySet {n : ℕ} (P' : Finset (PolySpace (n + 1))) (𝒟 : Finset (PolySpace n)) :
    Finset (PolySpace (n + 2)) := by
  classical
  exact P'.image liftPolySpace ∪
    (P' ×ˢ 𝒟).image fun pD ↦ divByLowerPosSpace (liftPolySpace pD.1) pD.2

lemma mem_iterShiftPolySet_iff {n : ℕ} (P' : Finset (PolySpace (n + 1)))
    (𝒟 : Finset (PolySpace n)) (q : PolySpace (n + 2)) :
    q ∈ iterShiftPolySet P' 𝒟 ↔
      (∃ p' ∈ P', q = liftPolySpace p') ∨
      (∃ p' ∈ P', ∃ D ∈ 𝒟, q = divByLowerPosSpace (liftPolySpace p') D) := by
  classical
  simp only [iterShiftPolySet, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro (⟨p', hp', rfl⟩ | ⟨p', D, ⟨hp', hD⟩, rfl⟩)
    · exact Or.inl ⟨p', hp', rfl⟩
    · exact Or.inr ⟨p', hp', D, hD, rfl⟩
  · rintro (⟨p', hp', rfl⟩ | ⟨p', hp', D, hD, rfl⟩)
    · exact Or.inl ⟨p', hp', rfl⟩
    · exact Or.inr ⟨p', D, ⟨hp', hD⟩, rfl⟩

@[simp]
lemma mem_iterShiftPolySet_empty_iff {n : ℕ} (P' : Finset (PolySpace (n + 1)))
    (q : PolySpace (n + 2)) :
    q ∈ iterShiftPolySet P' (∅ : Finset (PolySpace n)) ↔ ∃ p' ∈ P', q = liftPolySpace p' := by
  simp [mem_iterShiftPolySet_iff]

end

end

end Papers.arxiv_2210_14311
