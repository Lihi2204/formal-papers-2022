module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge
public import Papers.arxiv_2207_12366.BivariateSeries
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichDefs
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichAnalytic

/-!
# Bivariate Code Decomposition for the $(5, 2)$ Alladi–Andrews–Berkovich Identity

Finite combinatorial block decomposition (`aabCodeFinset`, `IsAABCode`) bridging the analytic
bivariate branches `aabG1`, `aabG2`, `aabG3` from `AlladiAndrewsBerkovichAnalytic` to canonical
`IsAABCode` pairs for Section 5 (`\label{theo:AAB}`, lines 424–437) of Isaac Konan,
*The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition
open PowerSeries (X)
open scoped PowerSeries

/-! ### Bivariate Truncation (`EqModZ`) and Disjoint Finite Block Decomposition -/

private def EqModZ (R : ℕ) (F G : QSeries⟦X⟧) : Prop := ∀ r < R, F.coeff r = G.coeff r
private theorem EqModZ.refl (R : ℕ) (F : QSeries⟦X⟧) : EqModZ R F F := fun _ _ ↦ rfl
private theorem EqModZ.mul {R : ℕ} {F₁ F₂ G₁ G₂ : QSeries⟦X⟧}
    (hF : EqModZ R F₁ F₂) (hG : EqModZ R G₁ G₂) : EqModZ R (F₁ * G₁) (F₂ * G₂) := by
  intro r hr; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := Finset.mem_antidiagonal.mp hp; rw [hF p.1 (by omega), hG p.2 (by omega)]
private theorem EqModZ.evalTri_coeff {R d : ℕ} {F G : QSeries⟦X⟧}
    (h : EqModZ R F G) (hd : d + 2 ≤ R) : (evalTri 5 F).coeff d = (evalTri 5 G).coeff d := by
  rw [coeff_evalTri_eq_sum (by decide : 1 ≤ 5) F hd,
    coeff_evalTri_eq_sum (by decide : 1 ≤ 5) G hd]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [h r (Finset.mem_range.mp hr)]

private theorem ofAABLevelColor_fst_eq (k : ℕ) (t : Fin 10) :
    (ofAABLevelColor (k, t)).1 =
      if t.1 = 0 then 5 * k - 7
      else if t.1 = 1 then 5 * k - 6
      else if t.1 = 2 then 5 * k - 5
      else if t.1 = 3 then 5 * k - 4
      else if t.1 = 4 then 5 * k - 5
      else if t.1 = 5 then 5 * k - 4
      else if t.1 = 6 then 5 * k - 3
      else if t.1 = 7 then 5 * k - 3
      else if t.1 = 8 then 5 * k - 2
      else 5 * k - 1 := by
  rcases t with ⟨t, ht⟩; interval_cases t <;> rfl

/-- Base part weight of an `(m, t)` code atom in the AAB decomposition. -/
@[expose] def msAtomWt (a : ℕ × Fin 10) : ℕ := (ofAABLevelColor (a.1 + 1, a.2)).1
/-- Definitional unfolding of `Papers.arxiv_2207_12366.msAtomWt`. -/
theorem msAtomWt_def (a : ℕ × Fin 10) :
    msAtomWt a = (ofAABLevelColor (a.1 + 1, a.2)).1 := rfl
/-- Total base part weight of a code list `l : List (ℕ × Fin 10)`. -/
@[expose] def msWt (l : List (ℕ × Fin 10)) : ℕ := (l.map msAtomWt).sum
/-- Definitional unfolding of `Papers.arxiv_2207_12366.msWt`. -/
theorem msWt_def (l : List (ℕ × Fin 10)) : msWt l = (l.map msAtomWt).sum := rfl
/-- Empty list weight for `msWt`. -/
theorem msWt_nil : msWt [] = 0 := rfl
/-- Cons equation for `msWt`. -/
theorem msWt_cons (a : ℕ × Fin 10) (t : List (ℕ × Fin 10)) :
    msWt (a :: t) = msAtomWt a + msWt t := rfl
/-- Effective bivariate `z`-length `2 * l.length` of a `ν`-gap list `l`. -/
@[expose] def dsLen (l : List ℕ) : ℕ := 2 * l.length
/-- Definitional unfolding of `Papers.arxiv_2207_12366.dsLen`. -/
theorem dsLen_def (l : List ℕ) : dsLen l = 2 * l.length := rfl
/-- Linear weight `5 * l.sum` of a `ν`-gap list `l`. -/
@[expose] def dsWt (l : List ℕ) : ℕ := 5 * l.sum
/-- Definitional unfolding of `Papers.arxiv_2207_12366.dsWt`. -/
theorem dsWt_def (l : List ℕ) : dsWt l = 5 * l.sum := rfl
private theorem tri_succ_eq (r : ℕ) : tri (r + 1) = tri r + r := rfl

private theorem msAtomWt_ge {a : ℕ × Fin 10} (ha : 1 ≤ a.1) : 5 * a.1 - 2 ≤ msAtomWt a := by
  rcases a with ⟨m, ⟨t, ht⟩⟩
  dsimp only [msAtomWt]; rw [ofAABLevelColor_fst_eq]; interval_cases t <;> simp <;> omega

/-- Shifting an `(m, t)` atom by `j` levels increases its part size by `5 * j`. -/
theorem msAtomWt_shift (m j : ℕ) (t : Fin 10)
    (hm : (t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2) → 1 ≤ m) :
    (ofAABLevelColor (m + j + 1, t)).1 = msAtomWt (m, t) + 5 * j := by
  dsimp only [msAtomWt]; rw [ofAABLevelColor_fst_eq, ofAABLevelColor_fst_eq]
  rcases t with ⟨t, ht⟩; dsimp at hm ⊢; interval_cases t <;> simp at hm ⊢ <;> omega

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, tri_succ_eq]; omega

/-- Triangular expansion identity
`5 * tri L + (5 * r + 10 * L * r + 20 * tri r) = 5 * tri (L + 2 * r)`. -/
theorem tri_add_two_mul (L r : ℕ) :
    5 * tri L + (5 * r + 10 * L * r + 20 * tri r) = 5 * tri (L + 2 * r) := by
  have htri (N : ℕ) : 2 * tri N + N = N * N := by
    induction N with
    | zero => rfl
    | succ k ih =>
      rw [tri_succ_eq]
      nlinarith
  have h1 := htri L; have h2 := htri r; have h3 := htri (L + 2 * r)
  have heq : 2 * (5 * tri L + (5 * r + 10 * L * r + 20 * tri r)) = 2 * (5 * tri (L + 2 * r)) := by
    nlinarith
  omega

/-- Valid step relation on invariant `(m, t)` code lists. -/
@[expose] def msStep (a b : ℕ × Fin 10) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ if aabIsPrimary a.2 then a.2 ≤ b.2 else a.2 < b.2)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.msStep`. -/
theorem msStep_def (a b : ℕ × Fin 10) :
    msStep a b ↔
      a.1 < b.1 ∨ (a.1 = b.1 ∧ if aabIsPrimary a.2 then a.2 ≤ b.2 else a.2 < b.2) :=
  Iff.rfl

/-- Transitivity of `Papers.arxiv_2207_12366.msStep`. -/
theorem msStep_trans {a b c : ℕ × Fin 10} (hab : msStep a b) (hbc : msStep b c) :
    msStep a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · refine Or.inr ⟨h1.trans h3, ?_⟩
    by_cases hp1 : aabIsPrimary a.2 <;> by_cases hp2 : aabIsPrimary b.2 <;>
      simp only [hp1, hp2, ↓reduceIte] at h2 h4 ⊢
    · exact le_trans h2 h4
    · exact le_trans h2 (le_of_lt h4)
    · exact lt_of_lt_of_le h2 h4
    · exact lt_trans h2 h4

private def appendDisj {α : Type*} [DecidableEq α]
    (A B : Finset (List α)) : Finset (List α) :=
  (A ×ˢ B).image fun q ↦ q.1 ++ q.2

private theorem bivSeries_appendDisj {α : Type*} [DecidableEq α] (len' wt' : List α → ℕ)
    (hlen : ∀ l₁ l₂, len' (l₁ ++ l₂) = len' l₁ + len' l₂)
    (hwt : ∀ l₁ l₂, wt' (l₁ ++ l₂) = wt' l₁ + wt' l₂)
    (p : α → Bool) (A B : Finset (List α))
    (hA : ∀ l ∈ A, ∀ x ∈ l, p x = true) (hB : ∀ l ∈ B, ∀ x ∈ l, p x = false) :
    bivSeries len' wt' (appendDisj A B) = bivSeries len' wt' A * bivSeries len' wt' B := by
  refine bivSeries_product_image len' wt' len' wt' len' wt' A B (fun q ↦ q.1 ++ q.2)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun a _ b _ ↦ hlen a b) (fun a _ b _ ↦ hwt a b)
  obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hq₁
  obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hq₂
  have h1 : q₁.1 = q₂.1 := by
    have hf (l₁ l₂ : List α) (h1 : ∀ x ∈ l₁, p x = true) (h2 : ∀ x ∈ l₂, p x = false) :
        (l₁ ++ l₂).filter p = l₁ := by
      rw [List.filter_append, List.filter_eq_self.mpr h1,
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [h2 x hx], List.append_nil]
    exact (hf q₁.1 q₁.2 (hA _ ha₁) (hB _ hb₁)).symm.trans
      ((congrArg (List.filter p) heq).trans (hf q₂.1 q₂.2 (hA _ ha₂) (hB _ hb₂)))
  exact Prod.ext h1 (List.append_cancel_left (h1 ▸ heq))

private theorem mem_appendDisj {α : Type*} [DecidableEq α] (p : α → Bool)
    (A B : Finset (List α)) (hA : ∀ l ∈ A, ∀ x ∈ l, p x = true)
    (hB : ∀ l ∈ B, ∀ x ∈ l, p x = false) {l : List α} :
    l ∈ appendDisj A B ↔ l.filter p ∈ A ∧ l.filter (fun x ↦ !p x) ∈ B ∧
      l = l.filter p ++ l.filter (fun x ↦ !p x) := by
  simp only [appendDisj, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂⟩, rfl⟩
    have hf1 : (l₁ ++ l₂).filter p = l₁ := by
      rw [List.filter_append, List.filter_eq_self.mpr (hA l₁ hl₁),
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hB l₂ hl₂ x hx], List.append_nil]
    have hf2 : (l₁ ++ l₂).filter (fun x ↦ !p x) = l₂ := by
      rw [List.filter_append, List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hA l₁ hl₁ x hx],
        List.filter_eq_self.mpr fun x hx ↦ by simp [hB l₂ hl₂ x hx], List.nil_append]
    rw [hf1, hf2]; exact ⟨hl₁, hl₂, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨l.filter p, l.filter fun x ↦ !p x⟩, ⟨h1, h2⟩, h3.symm⟩

private def colorAtom (m : ℕ) (t : Fin 10) (lo hi : ℕ) : Finset (List (ℕ × Fin 10)) :=
  (Finset.Ico lo hi).image fun c ↦ List.replicate c (m, t)

private theorem bivSeries_colorAtom_two (m : ℕ) (t : Fin 10) :
    bivSeries List.length msWt (colorAtom m t 0 2) = linFac (qVar ^ msAtomWt (m, t)) := by
  refine PowerSeries.ext fun r ↦ ?_
  rw [coeff_bivSeries, linFac_def, zVar_def]
  have hI : Finset.Ico 0 2 = {0, 1} := by decide
  rw [colorAtom, hI, Finset.image_insert, Finset.image_singleton, List.replicate_zero,
    List.replicate_one]
  rcases r with _ | _ | r
  · have hf : ({[], [(m, t)]} : Finset (List (ℕ × Fin 10))).filter (·.length = 0) = {[]} := by
      refine Finset.ext fun l ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        List.length_eq_zero_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h ▸ ⟨Or.inl rfl, rfl⟩⟩
    rw [hf, Finset.sum_singleton]; simp [msWt]
  · have hf : ({[], [(m, t)]} : Finset (List (ℕ × Fin 10))).filter (·.length = 1) =
        {[(m, t)]} := by
      refine Finset.ext fun l ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        List.length_eq_one_iff]
      exact ⟨fun ⟨h, _, hl⟩ ↦ h.elim (fun h0 ↦ by simp [h0] at hl) id,
        fun h ↦ by subst h; exact ⟨Or.inr rfl, (m, t), rfl⟩⟩
    rw [hf, Finset.sum_singleton]; simp [msWt]
  · have hf : ({[], [(m, t)]} : Finset (List (ℕ × Fin 10))).filter (·.length = r + 2) = ∅ := by
      refine Finset.ext fun l ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> simp
    rw [hf, Finset.sum_empty]
    simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp

private theorem eqModZ_bivSeries_colorAtom_zero (R m : ℕ) (t : Fin 10) :
    EqModZ R (geomInv (qVar ^ msAtomWt (m, t)))
      (bivSeries List.length msWt (colorAtom m t 0 R)) := by
  intro r hr; rw [coeff_geomInv, coeff_bivSeries]
  have hf : ((Finset.Ico 0 R).image fun c ↦ List.replicate c (m, t)).filter
      (·.length = r) = {List.replicate r (m, t)} := by
    refine Finset.ext fun l ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Finset.mem_singleton]
    exact ⟨fun ⟨⟨c, _, hce⟩, hl⟩ ↦ by
        rw [← hce, List.length_replicate] at hl; subst hl; exact hce.symm,
      fun h ↦ h ▸ ⟨⟨r, ⟨Nat.zero_le _, hr⟩, rfl⟩, List.length_replicate⟩⟩
  rw [colorAtom, hf, Finset.sum_singleton, msWt, List.map_replicate, List.sum_replicate,
    smul_eq_mul, mul_comm, pow_mul]

private theorem eqModZ_bivSeries_colorAtom_one (R m : ℕ) (t : Fin 10) :
    EqModZ R (PowerSeries.C (qVar ^ msAtomWt (m, t)) * zVar * geomInv (qVar ^ msAtomWt (m, t)))
      (bivSeries List.length msWt (colorAtom m t 1 R)) := by
  intro r hr; rw [coeff_bivSeries]
  rcases r with _ | r
  · have hf : (colorAtom m t 1 R).filter (·.length = 0) = ∅ := by
      refine Finset.ext fun l ↦ ?_
      simp only [colorAtom, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨c, hc, rfl⟩ hl; rw [List.length_replicate] at hl; omega
    rw [hf, Finset.sum_empty]; simp [zVar_def]
  · have hf : (colorAtom m t 1 R).filter (·.length = r + 1) =
        {List.replicate (r + 1) (m, t)} := by
      refine Finset.ext fun l ↦ ?_
      simp only [colorAtom, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨c, _, hce⟩, hl⟩ ↦ by
          rw [← hce, List.length_replicate] at hl; subst hl; exact hce.symm,
        fun h ↦ h ▸ ⟨⟨r + 1, ⟨Nat.succ_le_succ (Nat.zero_le r), hr⟩, rfl⟩,
          List.length_replicate⟩⟩
    rw [hf, Finset.sum_singleton, msWt, List.map_replicate, List.sum_replicate, smul_eq_mul,
      mul_assoc, PowerSeries.coeff_C_mul, zVar_def, PowerSeries.coeff_succ_X_mul, coeff_geomInv,
      ← pow_succ', ← pow_mul, mul_comm]

private def colorChain (m : ℕ) : List (Fin 10 × ℕ × ℕ) → Finset (List (ℕ × Fin 10))
  | [] => {[]}
  | (t, lo, hi) :: rest =>
    appendDisj (colorAtom m t lo hi) (colorChain m rest)

private theorem colorChain_mem_prop (m : ℕ) :
    ∀ (specs : List (Fin 10 × ℕ × ℕ)) {l : List (ℕ × Fin 10)}, l ∈ colorChain m specs →
      ∀ a ∈ l, a.1 = m ∧ ∃ s ∈ specs, a.2 = s.1
  | [], l, hl, a, ha => by
    simp only [colorChain, Finset.mem_singleton] at hl; subst hl; cases ha
  | (t, lo, hi) :: rest, l, hl, a, ha => by
    simp only [colorChain, appendDisj, Finset.mem_image, Finset.mem_product] at hl
    obtain ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂⟩, rfl⟩ := hl
    rcases List.mem_append.mp ha with ha1 | ha2
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha1
      exact ⟨rfl, (t, lo, hi), List.mem_cons_self, rfl⟩
    · obtain ⟨hm, s, hs, hs2⟩ := colorChain_mem_prop m rest hl₂ a ha2
      exact ⟨hm, s, List.mem_cons_of_mem _ hs, hs2⟩

private theorem bivSeries_colorChain (m : ℕ) :
    ∀ (specs : List (Fin 10 × ℕ × ℕ)), specs.Pairwise (fun a b ↦ a.1 < b.1) →
      bivSeries List.length msWt (colorChain m specs) =
        (specs.map fun s ↦ bivSeries List.length msWt (colorAtom m s.1 s.2.1 s.2.2)).prod
  | [], _ => by
    ext r; rw [colorChain, coeff_bivSeries, List.map_nil, List.prod_nil]
    cases r <;> simp [Finset.filter_singleton, msWt, PowerSeries.coeff_one]
  | (t, lo, hi) :: rest, hpw => by
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
    rw [colorChain, bivSeries_appendDisj List.length msWt
      (fun _ _ ↦ List.length_append) (fun l₁ l₂ ↦ by simp [msWt, List.map_append, List.sum_append])
      (fun a ↦ decide (a.2 = t)) _ _
      (fun l hl x hx ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl
        rw [(List.mem_replicate.mp hx).2]; simp)
      (fun l hl x hx ↦ by
        obtain ⟨_, s, hs, hs2⟩ := colorChain_mem_prop m rest hl x hx
        have hlt := hhead s hs; simp [hs2, hlt.ne']),
      bivSeries_colorChain m rest hrest, List.map_cons, List.prod_cons]

private theorem mem_colorChain (m : ℕ) :
    ∀ (specs : List (Fin 10 × ℕ × ℕ)), specs.Pairwise (fun a b ↦ a.1 < b.1) →
      ∀ {l : List (ℕ × Fin 10)}, l ∈ colorChain m specs ↔
        (∀ a ∈ l, a.1 = m ∧ ∃ s ∈ specs, a.2 = s.1) ∧
          l.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧
          ∀ s ∈ specs, s.2.1 ≤ l.count (m, s.1) ∧ l.count (m, s.1) < s.2.2
  | [], _, l => by
    simp only [colorChain, Finset.mem_singleton, List.not_mem_nil, false_and, exists_false,
      and_false, imp_false]
    exact ⟨fun h ↦ h ▸ ⟨fun a ha ↦ absurd ha List.not_mem_nil, List.Pairwise.nil,
        fun _ hs ↦ False.elim hs⟩,
      fun ⟨hl, _⟩ ↦ match l with | [] => rfl | a :: _ => absurd (hl a List.mem_cons_self) id⟩
  | (t, lo, hi) :: rest, hpw, l => by
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
    have hA : ∀ l₁ ∈ colorAtom m t lo hi, ∀ x ∈ l₁, decide (x.2 = t) = true := fun l₁ hl₁ x hx ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl₁
      rw [(List.mem_replicate.mp hx).2]; simp
    have hB : ∀ l₂ ∈ colorChain m rest, ∀ x ∈ l₂, decide (x.2 = t) = false := fun l₂ hl₂ x hx ↦ by
      obtain ⟨_, s, hs, hs2⟩ := colorChain_mem_prop m rest hl₂ x hx
      simp [hs2, (hhead s hs).ne']
    rw [colorChain, mem_appendDisj (fun a ↦ decide (a.2 = t)) (colorAtom m t lo hi)
      (colorChain m rest) hA hB, mem_colorChain m rest hrest]
    constructor
    · rintro ⟨hl1, ⟨hr1, hr2, hr3⟩, heq⟩
      obtain ⟨c, hcI, hce⟩ := Finset.mem_image.mp hl1
      obtain ⟨hc_lo, hc_hi⟩ := Finset.mem_Ico.mp hcI
      have h1_mem : ∀ x ∈ l.filter (fun a ↦ decide (a.2 = t)), x = (m, t) := fun x hx ↦ by
        rw [← hce] at hx; exact (List.mem_replicate.mp hx).2
      have h2_mem : ∀ x ∈ l.filter (fun a ↦ !decide (a.2 = t)),
          x.1 = m ∧ ∃ s ∈ rest, x.2 = s.1 := fun x hx ↦ hr1 x hx
      refine ⟨fun x hx ↦ ?_, ?_, fun s hs ↦ ?_⟩
      · rw [heq] at hx; rcases List.mem_append.mp hx with hx1 | hx2
        · rw [h1_mem x hx1]; exact ⟨rfl, (t, lo, hi), List.mem_cons_self, rfl⟩
        · obtain ⟨hm, s, hs, hs2⟩ := h2_mem x hx2; exact ⟨hm, s, List.mem_cons_of_mem _ hs, hs2⟩
      · rw [heq]; refine List.pairwise_append.mpr ⟨?_, hr2, fun a ha b hb ↦ ?_⟩
        · rw [← hce]; exact List.pairwise_replicate.mpr (Or.inr le_rfl)
        · rw [h1_mem a ha]
          obtain ⟨_, s, hs, hs2⟩ := h2_mem b hb
          exact hs2 ▸ le_of_lt (hhead s hs)
      · have hcnt_split : ∀ u : Fin 10,
            l.count (m, u) = (l.filter (fun a ↦ decide (a.2 = t))).count (m, u) +
              (l.filter (fun a ↦ !decide (a.2 = t))).count (m, u) := fun u ↦ by
          conv_lhs => rw [heq, List.count_append]
        rw [hcnt_split s.1]
        rcases List.mem_cons.mp hs with rfl | hs_rest
        · have h0 : (l.filter (fun a ↦ !decide (a.2 = t))).count (m, t) = 0 :=
            List.count_eq_zero.mpr fun hm ↦ by have h2 := (List.mem_filter.mp hm).2; simp at h2
          dsimp only; rw [h0, add_zero, ← hce, List.count_replicate]
          simp only [BEq.rfl, ↓reduceIte]
          exact ⟨hc_lo, hc_hi⟩
        · have hne : s.1 ≠ t := (hhead s hs_rest).ne'
          have h0 : (l.filter (fun a ↦ decide (a.2 = t))).count (m, s.1) = 0 :=
            List.count_eq_zero.mpr fun hm ↦ by
              have := h1_mem _ hm; injection this with _ h2; exact hne h2
          rw [h0, zero_add]; exact hr3 s hs_rest
    · rintro ⟨hall, hpw_l, hcnt⟩
      have hsplit_aux : ∀ (ls : List (ℕ × Fin 10)),
          (∀ x ∈ ls, x.1 = m ∧ ∃ s ∈ (t, lo, hi) :: rest, x.2 = s.1) →
          ls.Pairwise (fun a b ↦ a.2 ≤ b.2) →
          ls = ls.filter (fun a ↦ decide (a.2 = t)) ++
            ls.filter (fun a ↦ !decide (a.2 = t)) := fun ls ↦ by
        induction ls with
        | nil => simp
        | cons a ts ih =>
          intro ha hpw_ts
          obtain ⟨hat, hts⟩ := List.pairwise_cons.mp hpw_ts
          have ha_mem := ha a List.mem_cons_self
          have hts_mem : ∀ x ∈ ts, x.1 = m ∧ ∃ s ∈ (t, lo, hi) :: rest, x.2 = s.1 :=
            fun x hx ↦ ha x (List.mem_cons_of_mem a hx)
          by_cases hdat : a.2 = t
          · simp only [List.filter_cons, decide_eq_true hdat, Bool.not_true, ↓reduceIte,
              List.cons_append]
            exact congrArg (a :: ·) (ih hts_mem hts)
          · have ha_gt : t < a.2 := by
              rcases ha_mem.2 with ⟨s, hs, hsa⟩
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact absurd hsa hdat
              · exact hsa ▸ hhead s hs'
            have hfilt1 : ts.filter (fun x ↦ decide (x.2 = t)) = [] :=
              List.filter_eq_nil_iff.mpr fun y hy ↦ by
                have hy_gt := lt_of_lt_of_le ha_gt (hat y hy); simp [hy_gt.ne']
            have hfilt2 : ts.filter (fun x ↦ !decide (x.2 = t)) = ts :=
              List.filter_eq_self.mpr fun y hy ↦ by
                have hy_gt := lt_of_lt_of_le ha_gt (hat y hy); simp [hy_gt.ne']
            simp only [List.filter_cons, decide_eq_false hdat, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, hfilt1, hfilt2, List.nil_append]
      have hsplit := hsplit_aux l hall hpw_l
      let l₁ := l.filter (fun a ↦ decide (a.2 = t))
      let l₂ := l.filter (fun a ↦ !decide (a.2 = t))
      have hl₁_all : ∀ x ∈ l₁, x = (m, t) := fun x hx ↦ by
        have hx' := List.mem_filter.mp hx
        exact Prod.ext (hall x hx'.1).1 (of_decide_eq_true hx'.2)
      have hl₁_eq : l₁ = List.replicate l₁.length (m, t) := eq_rep_of_forall_eq hl₁_all
      have hl₂_cnt0 : l₂.count (m, t) = 0 := List.count_eq_zero.mpr fun hm ↦ by simp [l₂] at hm
      have hl₁_len : l₁.length = l.count (m, t) := by
        have hcs : l.count (m, t) = l₁.count (m, t) + l₂.count (m, t) := by
          conv_lhs => rw [hsplit, List.count_append]
        rw [hl₂_cnt0, add_zero] at hcs
        rw [hcs, hl₁_eq, List.count_replicate]; simp
      have hl₁_mem : l₁ ∈ colorAtom m t lo hi := Finset.mem_image.mpr
        ⟨l₁.length, Finset.mem_Ico.mpr (hl₁_len ▸ hcnt _ List.mem_cons_self), hl₁_eq.symm⟩
      have hl₂_mem : (∀ x ∈ l₂, x.1 = m ∧ ∃ s ∈ rest, x.2 = s.1) ∧
          l₂.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧
          ∀ s ∈ rest, s.2.1 ≤ l₂.count (m, s.1) ∧ l₂.count (m, s.1) < s.2.2 := by
        refine ⟨fun x hx ↦ ?_, hpw_l.filter _, fun s hs ↦ ?_⟩
        · obtain ⟨hx_l, hx_f⟩ := List.mem_filter.mp hx
          obtain ⟨hm, s, hs, hsa⟩ := hall x hx_l
          rcases List.mem_cons.mp hs with rfl | hs'
          · simp [hsa] at hx_f
          · exact ⟨hm, s, hs', hsa⟩
        · have hcnt0 : l₁.count (m, s.1) = 0 := List.count_eq_zero.mpr fun hm ↦ by
            have := hl₁_all _ hm; injection this with _ h2; exact (hhead s hs).ne' h2
          have hcs : l.count (m, s.1) = l₁.count (m, s.1) + l₂.count (m, s.1) := by
            conv_lhs => rw [hsplit, List.count_append]
          rw [hcnt0, zero_add] at hcs; exact hcs ▸ hcnt s (List.mem_cons_of_mem _ hs)
      exact ⟨hl₁_mem, hl₂_mem, hsplit⟩

private def specs0_1 (R : ℕ) : List (Fin 10 × ℕ × ℕ) :=
  [(⟨3, by decide⟩, 1, R), (⟨4, by decide⟩, 0, 2), (⟨5, by decide⟩, 0, 2),
    (⟨6, by decide⟩, 0, R), (⟨7, by decide⟩, 0, 2), (⟨8, by decide⟩, 0, R),
    (⟨9, by decide⟩, 0, R)]
private def specs0_2 (R : ℕ) : List (Fin 10 × ℕ × ℕ) :=
  [(⟨6, by decide⟩, 1, R), (⟨7, by decide⟩, 0, 2), (⟨8, by decide⟩, 0, R),
    (⟨9, by decide⟩, 0, R)]
private def specs0_3 (R : ℕ) : List (Fin 10 × ℕ × ℕ) :=
  [(⟨8, by decide⟩, 0, R), (⟨9, by decide⟩, 0, R)]
private def specsHi (R : ℕ) : List (Fin 10 × ℕ × ℕ) :=
  [(⟨0, by decide⟩, 0, 2), (⟨1, by decide⟩, 0, 2), (⟨2, by decide⟩, 0, 2),
    (⟨3, by decide⟩, 0, R), (⟨4, by decide⟩, 0, 2), (⟨5, by decide⟩, 0, 2),
    (⟨6, by decide⟩, 0, R), (⟨7, by decide⟩, 0, 2), (⟨8, by decide⟩, 0, R),
    (⟨9, by decide⟩, 0, R)]

private def msTail (R : ℕ) : ℕ → Finset (List (ℕ × Fin 10))
  | 0 => {[]}
  | k + 1 => appendDisj (msTail R k) (colorChain (k + 1) (specsHi R))

private theorem msTail_succ (R k : ℕ) :
    msTail R (k + 1) = appendDisj (msTail R k) (colorChain (k + 1) (specsHi R)) :=
  rfl

private def dsAtom (d R : ℕ) : Finset (List ℕ) :=
  (Finset.Ico 0 R).image fun c ↦ List.replicate c d

private def dsTail (R : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => appendDisj (dsTail R k) (dsAtom (k + 1) R)

private theorem dsTail_succ (R k : ℕ) :
    dsTail R (k + 1) = appendDisj (dsTail R k) (dsAtom (k + 1) R) :=
  rfl

private def dsSet0 (R n : ℕ) : Finset (List ℕ) :=
  appendDisj (dsAtom 0 R) (dsTail R n)

private def dsSet1 (R n : ℕ) : Finset (List ℕ) := dsTail R n
private theorem dsSet1_eq (R n : ℕ) : dsSet1 R n = dsTail R n := rfl

private theorem eqModZ_bivSeries_dsAtom (R d : ℕ) :
    EqModZ R (aabGeomZ2 ((qVar ^ 5) ^ d)) (bivSeries dsLen dsWt (dsAtom d R)) := by
  intro r hr; rw [coeff_aabGeomZ2, coeff_bivSeries]
  split_ifs with hmod
  · have hr2 : r / 2 < R := lt_of_le_of_lt (Nat.div_le_self r 2) hr
    have hf : (dsAtom d R).filter (fun l ↦ dsLen l = r) = {List.replicate (r / 2) d} := by
      refine Finset.ext fun l ↦ ?_
      rw [Finset.mem_filter, dsAtom, Finset.mem_image, Finset.mem_singleton]
      simp only [Finset.mem_Ico, dsLen]
      refine ⟨fun ⟨⟨c, _, hce⟩, hl⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨⟨r / 2, ⟨Nat.zero_le _, hr2⟩, rfl⟩, ?_⟩⟩
      · rw [← hce, List.length_replicate] at hl; have : c = r / 2 := by omega
        subst this; exact hce.symm
      · rw [List.length_replicate]; omega
    rw [hf, Finset.sum_singleton, dsWt, List.sum_replicate, smul_eq_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  · have hf : (dsAtom d R).filter (fun l ↦ dsLen l = r) = ∅ := by
      refine Finset.ext fun l ↦ ?_
      rw [Finset.mem_filter, dsAtom, Finset.mem_image]
      simp only [Finset.mem_Ico, Finset.notMem_empty, dsLen, iff_false, not_and]
      rintro ⟨c, _, rfl⟩ hl; rw [List.length_replicate] at hl; omega
    rw [hf, Finset.sum_empty]

private theorem msTail_mem_bnd (R : ℕ) :
    ∀ k, ∀ l ∈ msTail R k, ∀ a ∈ l, 1 ≤ a.1 ∧ a.1 ≤ k
  | 0, l, hl, a, ha => by
    simp only [msTail, Finset.mem_singleton] at hl; subst hl; cases ha
  | k + 1, l, hl, a, ha => by
    simp only [msTail, appendDisj, Finset.mem_image, Finset.mem_product] at hl
    obtain ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂⟩, rfl⟩ := hl
    rcases List.mem_append.mp ha with ha1 | ha2
    · have := msTail_mem_bnd R k l₁ hl₁ a ha1; omega
    · have := (colorChain_mem_prop (k + 1) (specsHi R) hl₂ a ha2).1; omega

private theorem dsTail_mem_bnd (R : ℕ) :
    ∀ k, ∀ l ∈ dsTail R k, ∀ d ∈ l, 1 ≤ d ∧ d ≤ k
  | 0, l, hl, d, hd => by
    simp only [dsTail, Finset.mem_singleton] at hl; subst hl; cases hd
  | k + 1, l, hl, d, hd => by
    simp only [dsTail, appendDisj, Finset.mem_image, Finset.mem_product] at hl
    obtain ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂⟩, rfl⟩ := hl
    rcases List.mem_append.mp hd with hd1 | hd2
    · have := dsTail_mem_bnd R k l₁ hl₁ d hd1; omega
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl₂
      rw [(List.mem_replicate.mp hd2).2]; omega

private theorem eqModZ_bivSeries_dsTail (R k : ℕ) :
    EqModZ R (∏ m ∈ Finset.range k, aabGeomZ2 ((qVar ^ 5) ^ (m + 1)))
      (bivSeries dsLen dsWt (dsTail R k)) := by
  induction k with
  | zero =>
    intro r _; rw [Finset.range_zero, Finset.prod_empty, dsTail, coeff_bivSeries]
    cases r with
    | zero => simp [dsLen, dsWt, Finset.filter_singleton, PowerSeries.coeff_one]
    | succ r =>
      rw [Finset.filter_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [dsLen])]
      simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, dsTail_succ, bivSeries_appendDisj dsLen dsWt
      (fun _ _ ↦ by simp [dsLen, List.length_append]; ring)
      (fun _ _ ↦ by simp [dsWt, List.sum_append, mul_add])
      (fun d ↦ decide (d ≤ k)) _ _
      (fun l hl d hd ↦ by simp [(dsTail_mem_bnd R k l hl d hd).2])
      (fun l hl d hd ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl
        rw [(List.mem_replicate.mp hd).2]; simp)]
    exact ih.mul (eqModZ_bivSeries_dsAtom R (k + 1))

private theorem eqModZ_bivSeries_dsSet0 (R n : ℕ) :
    EqModZ R (aabGeomZ2 1 * ∏ m ∈ Finset.range n, aabGeomZ2 ((qVar ^ 5) ^ (m + 1)))
      (bivSeries dsLen dsWt (dsSet0 R n)) := by
  rw [dsSet0, bivSeries_appendDisj dsLen dsWt
    (fun _ _ ↦ by simp [dsLen, List.length_append]; ring)
    (fun _ _ ↦ by simp [dsWt, List.sum_append, mul_add])
    (fun d ↦ decide (d = 0)) _ _
    (fun l hl d hd ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl
      rw [(List.mem_replicate.mp hd).2]; simp)
    (fun l hl d hd ↦ by have := (dsTail_mem_bnd R n l hl d hd).1; simp; omega)]
  have h0 : EqModZ R (aabGeomZ2 1) (bivSeries dsLen dsWt (dsAtom 0 R)) := by
    simpa only [pow_zero] using eqModZ_bivSeries_dsAtom R 0
  exact h0.mul (eqModZ_bivSeries_dsTail R n)

private theorem eqModZ_bivSeries_msTail (R n : ℕ) :
    EqModZ R
      ((∏ m ∈ Finset.range n, aabNumFactor m qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
        ∏ m ∈ Finset.range n, aabLinDenFactor (m + 1) qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4))
      (bivSeries List.length msWt (msTail R n)) := by
  induction n with
  | zero =>
    intro r _; rw [Finset.range_zero, Finset.prod_empty, Finset.prod_empty, mul_one, msTail,
      coeff_bivSeries]
    cases r with
    | zero => simp [msWt, Finset.filter_singleton, PowerSeries.coeff_one]
    | succ r =>
      rw [Finset.filter_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)]
      simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show (∏ m ∈ Finset.range k, aabNumFactor m qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
          aabNumFactor k qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4) *
          ((∏ m ∈ Finset.range k,
              aabLinDenFactor (m + 1) qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
            aabLinDenFactor (k + 1) qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) =
        ((∏ m ∈ Finset.range k, aabNumFactor m qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
          ∏ m ∈ Finset.range k,
            aabLinDenFactor (m + 1) qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
          (aabNumFactor k qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4) *
            aabLinDenFactor (k + 1) qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) by ring,
      msTail_succ, bivSeries_appendDisj List.length msWt (fun _ _ ↦ List.length_append)
        (fun _ _ ↦ by simp [msWt, List.map_append, List.sum_append])
        (fun a ↦ decide (a.1 ≤ k)) _ _
        (fun l hl a ha ↦ by simp [(msTail_mem_bnd R k l hl a ha).2])
        (fun l hl a ha ↦ by
          have := (colorChain_mem_prop (k + 1) (specsHi R) hl a ha).1; simp; omega)]
    refine ih.mul ?_
    rw [bivSeries_colorChain (k + 1) (specsHi R) (by simp [specsHi])]
    simp only [specsHi, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      bivSeries_colorAtom_two]
    have hwk (j : ℕ) (hj : j < 10) (e : ℕ)
        (he : (ofAABLevelColor (k + 2, ⟨j, hj⟩)).1 = e) :
        qVar ^ msAtomWt (k + 1, ⟨j, hj⟩) = qVar ^ e := by
      dsimp only [msAtomWt]; rw [show k + 1 + 1 = k + 2 by omega, he]
    have hw0 : qVar ^ msAtomWt (k + 1, ⟨0, by decide⟩) = qVar ^ (5 * k + 3) :=
      hwk 0 (by decide) (5 * k + 3) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw1 : qVar ^ msAtomWt (k + 1, ⟨1, by decide⟩) = qVar ^ (5 * k + 4) :=
      hwk 1 (by decide) (5 * k + 4) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw2 : qVar ^ msAtomWt (k + 1, ⟨2, by decide⟩) = qVar ^ (5 * k + 5) :=
      hwk 2 (by decide) (5 * k + 5) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw3 : qVar ^ msAtomWt (k + 1, ⟨3, by decide⟩) = qVar ^ (5 * k + 6) :=
      hwk 3 (by decide) (5 * k + 6) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw4 : qVar ^ msAtomWt (k + 1, ⟨4, by decide⟩) = qVar ^ (5 * k + 5) :=
      hwk 4 (by decide) (5 * k + 5) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw5 : qVar ^ msAtomWt (k + 1, ⟨5, by decide⟩) = qVar ^ (5 * k + 6) :=
      hwk 5 (by decide) (5 * k + 6) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw6 : qVar ^ msAtomWt (k + 1, ⟨6, by decide⟩) = qVar ^ (5 * k + 7) :=
      hwk 6 (by decide) (5 * k + 7) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw7 : qVar ^ msAtomWt (k + 1, ⟨7, by decide⟩) = qVar ^ (5 * k + 7) :=
      hwk 7 (by decide) (5 * k + 7) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw8 : qVar ^ msAtomWt (k + 1, ⟨8, by decide⟩) = qVar ^ (5 * k + 8) :=
      hwk 8 (by decide) (5 * k + 8) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hw9 : qVar ^ msAtomWt (k + 1, ⟨9, by decide⟩) = qVar ^ (5 * k + 9) :=
      hwk 9 (by decide) (5 * k + 9) (by rw [ofAABLevelColor_fst_eq]; simp; omega)
    have hq0 (a b : ℕ) : qVar ^ a * qVar ^ b * (qVar ^ 5) ^ k = qVar ^ (5 * k + (a + b)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, add_comm (a + b)]
    have hq1 (a : ℕ) : qVar ^ a * (qVar ^ 5) ^ (k + 1) = qVar ^ (5 * k + (a + 5)) := by
      rw [← pow_mul, ← pow_add, show a + 5 * (k + 1) = 5 * k + (a + 5) by omega]
    have hq1a (b : ℕ) : qVar * qVar ^ b * (qVar ^ 5) ^ k = qVar ^ (5 * k + (1 + b)) := by
      simpa only [pow_one] using hq0 1 b
    have hq1b : qVar * (qVar ^ 5) ^ (k + 1) = qVar ^ (5 * k + 6) := by
      simpa only [pow_one] using hq1 1
    have h0 := EqModZ.refl R (linFac (qVar ^ msAtomWt (k + 1, ⟨0, by decide⟩)))
    have h1 := EqModZ.refl R (linFac (qVar ^ msAtomWt (k + 1, ⟨1, by decide⟩)))
    have h2 := EqModZ.refl R (linFac (qVar ^ msAtomWt (k + 1, ⟨2, by decide⟩)))
    have h3 := eqModZ_bivSeries_colorAtom_zero R (k + 1) ⟨3, by decide⟩
    have h4 := EqModZ.refl R (linFac (qVar ^ msAtomWt (k + 1, ⟨4, by decide⟩)))
    have h5 := EqModZ.refl R (linFac (qVar ^ msAtomWt (k + 1, ⟨5, by decide⟩)))
    have h6 := eqModZ_bivSeries_colorAtom_zero R (k + 1) ⟨6, by decide⟩
    have h7 := EqModZ.refl R (linFac (qVar ^ msAtomWt (k + 1, ⟨7, by decide⟩)))
    have h8 := eqModZ_bivSeries_colorAtom_zero R (k + 1) ⟨8, by decide⟩
    have h9 := eqModZ_bivSeries_colorAtom_zero R (k + 1) ⟨9, by decide⟩
    have hprod := h0.mul (h1.mul (h2.mul (h3.mul (h4.mul (h5.mul (h6.mul (h7.mul (h8.mul h9))))))))
    convert hprod using 1
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, aabNumFactor_def, aabLinDenFactor_def,
      hq1a 2, hq1a 3, hq1a 4, hq0 2 3, hq0 2 4, hq0 3 4, hq1b, hq1 2, hq1 3, hq1 4]; ring

private def aabMS1 (n : ℕ) : Finset (List (ℕ × Fin 10)) :=
  appendDisj (colorChain 0 (specs0_1 (n + 2))) (msTail (n + 2) n)
private theorem aabMS1_eq (n : ℕ) :
    aabMS1 n = appendDisj (colorChain 0 (specs0_1 (n + 2))) (msTail (n + 2) n) := rfl
private def aabMS2 (n : ℕ) : Finset (List (ℕ × Fin 10)) :=
  appendDisj (colorChain 0 (specs0_2 (n + 2))) (msTail (n + 2) n)
private theorem aabMS2_eq (n : ℕ) :
    aabMS2 n = appendDisj (colorChain 0 (specs0_2 (n + 2))) (msTail (n + 2) n) := rfl
private def aabMS3 (n : ℕ) : Finset (List (ℕ × Fin 10)) :=
  appendDisj (colorChain 0 (specs0_3 (n + 2))) (msTail (n + 2) n)
private theorem aabMS3_eq (n : ℕ) :
    aabMS3 n = appendDisj (colorChain 0 (specs0_3 (n + 2))) (msTail (n + 2) n) := rfl

/-- Combined bivariate `z`-length of a code pair `(ms, ds)`. -/
@[expose] def pairLen (p : List (ℕ × Fin 10) × List ℕ) : ℕ := p.1.length + dsLen p.2
/-- Definitional unfolding of `Papers.arxiv_2207_12366.pairLen`. -/
theorem pairLen_def (p : List (ℕ × Fin 10) × List ℕ) :
    pairLen p = p.1.length + dsLen p.2 := rfl
/-- Combined base weight of a code pair `(ms, ds)`. -/
@[expose] def pairWt (p : List (ℕ × Fin 10) × List ℕ) : ℕ := msWt p.1 + dsWt p.2
/-- Definitional unfolding of `Papers.arxiv_2207_12366.pairWt`. -/
theorem pairWt_def (p : List (ℕ × Fin 10) × List ℕ) :
    pairWt p = msWt p.1 + dsWt p.2 := rfl

/-- Finite ambient enumeration of bounded AAB `(ms, ds)` codes at weight `n`. -/
def aabCodeFinset (n : ℕ) : Finset (List (ℕ × Fin 10) × List ℕ) :=
  (aabMS1 n ×ˢ dsSet0 (n + 2) n) ∪ (aabMS2 n ×ˢ dsSet1 (n + 2) n) ∪
    (aabMS3 n ×ˢ dsSet1 (n + 2) n)
private theorem aabCodeFinset_eq (n : ℕ) :
    aabCodeFinset n =
      (aabMS1 n ×ˢ dsSet0 (n + 2) n) ∪ (aabMS2 n ×ˢ dsSet1 (n + 2) n) ∪
        (aabMS3 n ×ˢ dsSet1 (n + 2) n) :=
  rfl

private theorem bivSeries_pairProd (A : Finset (List (ℕ × Fin 10))) (B : Finset (List ℕ)) :
    bivSeries pairLen pairWt (A ×ˢ B) =
      bivSeries List.length msWt A * bivSeries dsLen dsWt B := by
  simpa only [Finset.image_id] using
    bivSeries_product_image List.length msWt dsLen dsWt pairLen pairWt A B id
      (fun _ _ _ _ h ↦ h) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

private theorem aabG_eqModZ_bivSeries (n : ℕ) :
    EqModZ (n + 2) (aabG1 n) (bivSeries pairLen pairWt (aabMS1 n ×ˢ dsSet0 (n + 2) n)) ∧
    EqModZ (n + 2) (aabG2 n) (bivSeries pairLen pairWt (aabMS2 n ×ˢ dsSet1 (n + 2) n)) ∧
    EqModZ (n + 2) (aabG3 n) (bivSeries pairLen pairWt (aabMS3 n ×ˢ dsSet1 (n + 2) n)) := by
  let R := n + 2
  have hw0 (j : ℕ) (hj : j < 10) (e : ℕ)
      (he : (ofAABLevelColor (1, ⟨j, hj⟩)).1 = e) :
      qVar ^ msAtomWt (0, ⟨j, hj⟩) = qVar ^ e := by
    dsimp only [msAtomWt]; rw [zero_add, he]
  have hw3 : qVar ^ msAtomWt (0, ⟨3, by decide⟩) = qVar := by
    simpa only [pow_one] using hw0 3 (by decide) 1 (by rw [ofAABLevelColor_fst_eq]; simp)
  have hw4 : qVar ^ msAtomWt (0, ⟨4, by decide⟩) = 1 := by
    simpa only [pow_zero] using hw0 4 (by decide) 0 (by rw [ofAABLevelColor_fst_eq]; simp)
  have hw5 : qVar ^ msAtomWt (0, ⟨5, by decide⟩) = qVar := by
    simpa only [pow_one] using hw0 5 (by decide) 1 (by rw [ofAABLevelColor_fst_eq]; simp)
  have hw6 : qVar ^ msAtomWt (0, ⟨6, by decide⟩) = qVar ^ 2 :=
    hw0 6 (by decide) 2 (by rw [ofAABLevelColor_fst_eq]; simp)
  have hw7 : qVar ^ msAtomWt (0, ⟨7, by decide⟩) = qVar ^ 2 :=
    hw0 7 (by decide) 2 (by rw [ofAABLevelColor_fst_eq]; simp)
  have hw8 : qVar ^ msAtomWt (0, ⟨8, by decide⟩) = qVar ^ 3 :=
    hw0 8 (by decide) 3 (by rw [ofAABLevelColor_fst_eq]; simp)
  have hw9 : qVar ^ msAtomWt (0, ⟨9, by decide⟩) = qVar ^ 4 :=
    hw0 9 (by decide) 4 (by rw [ofAABLevelColor_fst_eq]; simp)
  have hmst := eqModZ_bivSeries_msTail R n
  have hds0 := eqModZ_bivSeries_dsSet0 R n
  have hds1 := eqModZ_bivSeries_dsTail R n
  have hdisj (S0 : Finset (List (ℕ × Fin 10))) (hS0 : ∀ l ∈ S0, ∀ a ∈ l, a.1 = 0) :
      bivSeries List.length msWt (appendDisj S0 (msTail R n)) =
        bivSeries List.length msWt S0 * bivSeries List.length msWt (msTail R n) :=
    bivSeries_appendDisj List.length msWt (fun _ _ ↦ List.length_append)
      (fun _ _ ↦ by simp [msWt, List.map_append, List.sum_append])
      (fun a ↦ decide (a.1 = 0)) S0 (msTail R n)
      (fun l hl a ha ↦ by simp [hS0 l hl a ha])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd R n l hl a ha).1; simp; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [bivSeries_pairProd, aabMS1_eq, hdisj _ fun l hl a ha ↦
        (colorChain_mem_prop 0 (specs0_1 R) hl a ha).1]
    have h0 := eqModZ_bivSeries_colorAtom_one R 0 ⟨3, by decide⟩
    have h4 := EqModZ.refl R (linFac (qVar ^ msAtomWt (0, ⟨4, by decide⟩)))
    have h5 := EqModZ.refl R (linFac (qVar ^ msAtomWt (0, ⟨5, by decide⟩)))
    have h6 := eqModZ_bivSeries_colorAtom_zero R 0 ⟨6, by decide⟩
    have h7 := EqModZ.refl R (linFac (qVar ^ msAtomWt (0, ⟨7, by decide⟩)))
    have h8 := eqModZ_bivSeries_colorAtom_zero R 0 ⟨8, by decide⟩
    have h9 := eqModZ_bivSeries_colorAtom_zero R 0 ⟨9, by decide⟩
    have hc1 : EqModZ R
        ((PowerSeries.C qVar * zVar * geomInv qVar) * (1 + zVar) * linFac qVar *
          linFac (qVar ^ 2) * geomInv (qVar ^ 2) * (geomInv (qVar ^ 3) * geomInv (qVar ^ 4)))
        (bivSeries List.length msWt (colorChain 0 (specs0_1 R))) := by
      rw [bivSeries_colorChain 0 (specs0_1 R) (by simp [specs0_1])]
      simp only [specs0_1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        bivSeries_colorAtom_two]
      have hp := h0.mul (h4.mul (h5.mul (h6.mul (h7.mul (h8.mul h9)))))
      convert hp using 1
      rw [hw3, hw4, hw5, hw6, hw7, hw8, hw9, linFac_def 1, map_one, one_mul]; ring
    convert (hc1.mul hmst).mul hds0 using 1
    rw [aabG1_def, aabTail_def]; ring
  · rw [bivSeries_pairProd, aabMS2_eq, dsSet1_eq, hdisj _ fun l hl a ha ↦
        (colorChain_mem_prop 0 (specs0_2 R) hl a ha).1]
    have h6 := eqModZ_bivSeries_colorAtom_one R 0 ⟨6, by decide⟩
    have h7 := EqModZ.refl R (linFac (qVar ^ msAtomWt (0, ⟨7, by decide⟩)))
    have h8 := eqModZ_bivSeries_colorAtom_zero R 0 ⟨8, by decide⟩
    have h9 := eqModZ_bivSeries_colorAtom_zero R 0 ⟨9, by decide⟩
    have hc2 : EqModZ R
        ((PowerSeries.C (qVar ^ 2) * zVar * geomInv (qVar ^ 2)) * linFac (qVar ^ 2) *
          (geomInv (qVar ^ 3) * geomInv (qVar ^ 4)))
        (bivSeries List.length msWt (colorChain 0 (specs0_2 R))) := by
      rw [bivSeries_colorChain 0 (specs0_2 R) (by simp [specs0_2])]
      simp only [specs0_2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        bivSeries_colorAtom_two]
      have hp := h6.mul (h7.mul (h8.mul h9))
      convert hp using 1
      rw [hw6, hw7, hw8, hw9]; ring
    convert (hc2.mul hmst).mul hds1 using 1
    rw [aabG2_def, aabTail_def]; ring
  · rw [bivSeries_pairProd, aabMS3_eq, dsSet1_eq, hdisj _ fun l hl a ha ↦
        (colorChain_mem_prop 0 (specs0_3 R) hl a ha).1]
    have h8 := eqModZ_bivSeries_colorAtom_zero R 0 ⟨8, by decide⟩
    have h9 := eqModZ_bivSeries_colorAtom_zero R 0 ⟨9, by decide⟩
    have hc3 : EqModZ R (geomInv (qVar ^ 3) * geomInv (qVar ^ 4))
        (bivSeries List.length msWt (colorChain 0 (specs0_3 R))) := by
      rw [bivSeries_colorChain 0 (specs0_3 R) (by simp [specs0_3])]
      simp only [specs0_3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hp := h8.mul h9
      convert hp using 1
      rw [hw8, hw9]
    convert (hc3.mul hmst).mul hds1 using 1
    rw [aabG3_def, aabTail_def]; ring

private theorem aabMS1_disjoint_aabMS2 (n : ℕ) : Disjoint (aabMS1 n) (aabMS2 n) :=
  Finset.disjoint_left.mpr fun ms hm1 hm2 ↦ by
    rw [aabMS1_eq, mem_appendDisj (fun a ↦ decide (a.1 = 0)) _ _
      (fun l hl a ha ↦ by simp [(colorChain_mem_prop 0 (specs0_1 _) hl a ha).1])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd (n + 2) n l hl a ha).1; simp; omega)] at hm1
    rw [aabMS2_eq, mem_appendDisj (fun a ↦ decide (a.1 = 0)) _ _
      (fun l hl a ha ↦ by simp [(colorChain_mem_prop 0 (specs0_2 _) hl a ha).1])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd (n + 2) n l hl a ha).1; simp; omega)] at hm2
    have hm1_0 := (mem_colorChain 0 (specs0_1 (n + 2)) (by simp [specs0_1])).mp hm1.1
    have hm2_0 := (mem_colorChain 0 (specs0_2 (n + 2)) (by simp [specs0_2])).mp hm2.1
    have hc1 := (hm1_0.2.2 ⟨⟨3, by decide⟩, 1, n + 2⟩ List.mem_cons_self).1
    dsimp only at hc1
    have hmem : (0, ⟨3, by decide⟩) ∈ ms.filter fun a ↦ decide (a.1 = 0) :=
      List.count_pos_iff.mp (by omega)
    obtain ⟨_, s, hs, hs2⟩ := hm2_0.1 _ hmem
    simp only [specs0_2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp at hs2

private theorem aabMS1_disjoint_aabMS3 (n : ℕ) : Disjoint (aabMS1 n) (aabMS3 n) :=
  Finset.disjoint_left.mpr fun ms hm1 hm3 ↦ by
    rw [aabMS1_eq, mem_appendDisj (fun a ↦ decide (a.1 = 0)) _ _
      (fun l hl a ha ↦ by simp [(colorChain_mem_prop 0 (specs0_1 _) hl a ha).1])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd (n + 2) n l hl a ha).1; simp; omega)] at hm1
    rw [aabMS3_eq, mem_appendDisj (fun a ↦ decide (a.1 = 0)) _ _
      (fun l hl a ha ↦ by simp [(colorChain_mem_prop 0 (specs0_3 _) hl a ha).1])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd (n + 2) n l hl a ha).1; simp; omega)] at hm3
    have hm1_0 := (mem_colorChain 0 (specs0_1 (n + 2)) (by simp [specs0_1])).mp hm1.1
    have hm3_0 := (mem_colorChain 0 (specs0_3 (n + 2)) (by simp [specs0_3])).mp hm3.1
    have hc1 := (hm1_0.2.2 ⟨⟨3, by decide⟩, 1, n + 2⟩ List.mem_cons_self).1
    dsimp only at hc1
    have hmem : (0, ⟨3, by decide⟩) ∈ ms.filter fun a ↦ decide (a.1 = 0) :=
      List.count_pos_iff.mp (by omega)
    obtain ⟨_, s, hs, hs2⟩ := hm3_0.1 _ hmem
    simp only [specs0_3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp at hs2

private theorem aabMS2_disjoint_aabMS3 (n : ℕ) : Disjoint (aabMS2 n) (aabMS3 n) :=
  Finset.disjoint_left.mpr fun ms hm2 hm3 ↦ by
    rw [aabMS2_eq, mem_appendDisj (fun a ↦ decide (a.1 = 0)) _ _
      (fun l hl a ha ↦ by simp [(colorChain_mem_prop 0 (specs0_2 _) hl a ha).1])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd (n + 2) n l hl a ha).1; simp; omega)] at hm2
    rw [aabMS3_eq, mem_appendDisj (fun a ↦ decide (a.1 = 0)) _ _
      (fun l hl a ha ↦ by simp [(colorChain_mem_prop 0 (specs0_3 _) hl a ha).1])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd (n + 2) n l hl a ha).1; simp; omega)] at hm3
    have hm2_0 := (mem_colorChain 0 (specs0_2 (n + 2)) (by simp [specs0_2])).mp hm2.1
    have hm3_0 := (mem_colorChain 0 (specs0_3 (n + 2)) (by simp [specs0_3])).mp hm3.1
    have hc6 := (hm2_0.2.2 ⟨⟨6, by decide⟩, 1, n + 2⟩ List.mem_cons_self).1
    dsimp only at hc6
    have hmem : (0, ⟨6, by decide⟩) ∈ ms.filter fun a ↦ decide (a.1 = 0) :=
      List.count_pos_iff.mp (by omega)
    obtain ⟨_, s, hs, hs2⟩ := hm3_0.1 _ hmem
    simp only [specs0_3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp at hs2

/-- Analytic-to-code bridge: coefficient `n` of `regularPartitionsSeries ℤ 5 2` counts filtered
`aabCodeFinset n`. -/
theorem coeff_reg_eq_card_aabCode (n : ℕ) :
    (regularPartitionsSeries ℤ 5 2).coeff n =
      (((aabCodeFinset n).filter fun p ↦ 5 * tri (pairLen p) + pairWt p = n).card : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := aabG_eqModZ_bivSeries n
  rw [coeff_regularPartitionsSeries_five_two_eq_aabG_sum n, h1.evalTri_coeff le_rfl,
    h2.evalTri_coeff le_rfl, h3.evalTri_coeff le_rfl, coeff_evalTri_bivSeries (by decide),
    coeff_evalTri_bivSeries (by decide), coeff_evalTri_bivSeries (by decide)]
  rw [← Int.natCast_add, ← Int.natCast_add]
  congr 1
  let P : List (ℕ × Fin 10) × List ℕ → Prop := fun p ↦ 5 * tri (pairLen p) + pairWt p = n
  have hd12 : Disjoint ((aabMS1 n ×ˢ dsSet0 (n + 2) n).filter P)
      ((aabMS2 n ×ˢ dsSet1 (n + 2) n).filter P) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      Finset.disjoint_left.mp (aabMS1_disjoint_aabMS2 n)
        (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
  have hd_u : Disjoint
      (((aabMS1 n ×ˢ dsSet0 (n + 2) n).filter P) ∪
        ((aabMS2 n ×ˢ dsSet1 (n + 2) n).filter P))
      ((aabMS3 n ×ˢ dsSet1 (n + 2) n).filter P) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun p hp1 hp3 ↦
        Finset.disjoint_left.mp (aabMS1_disjoint_aabMS3 n)
          (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp hp3).1).1,
      Finset.disjoint_left.mpr fun p hp2 hp3 ↦
        Finset.disjoint_left.mp (aabMS2_disjoint_aabMS3 n)
          (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp hp3).1).1⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd_u]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  rw [aabCodeFinset_eq]
  simp only [Finset.mem_union, Finset.mem_filter, P]
  exact ⟨fun h ↦ h.elim (fun h12 ↦ h12.elim (fun h1 ↦ ⟨Or.inl (Or.inl h1.1), h1.2⟩)
      (fun h2 ↦ ⟨Or.inl (Or.inr h2.1), h2.2⟩)) (fun h3 ↦ ⟨Or.inr h3.1, h3.2⟩),
    fun ⟨hu, hp⟩ ↦ hu.elim (fun h12 ↦ h12.elim (fun h1 ↦ Or.inl (Or.inl ⟨h1, hp⟩))
      (fun h2 ↦ Or.inl (Or.inr ⟨h2, hp⟩))) (fun h3 ↦ Or.inr ⟨h3, hp⟩)⟩

/-! ### Characterization of `aabCodeFinset` and Equivalence to `aabPairs n` -/

/-- Canonical predicate characterizing valid AAB code pairs `(ms, ds)` of total weight `n`. -/
@[expose] def IsAABCode (n : ℕ) (p : List (ℕ × Fin 10) × List ℕ) : Prop :=
  p.1.Pairwise msStep ∧
    (match p.1.head? with | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True) ∧
    p.2.Pairwise (· ≤ ·) ∧
    (p.1.head? ≠ some (0, ⟨3, by decide⟩) → ∀ d ∈ p.2, 1 ≤ d) ∧
    5 * tri (pairLen p) + pairWt p = n

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsAABCode`. -/
theorem isAABCode_def (n : ℕ) (p : List (ℕ × Fin 10) × List ℕ) :
    IsAABCode n p ↔
      p.1.Pairwise msStep ∧
        (match p.1.head? with | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True) ∧
        p.2.Pairwise (· ≤ ·) ∧
        (p.1.head? ≠ some (0, ⟨3, by decide⟩) → ∀ d ∈ p.2, 1 ≤ d) ∧
        5 * tri (pairLen p) + pairWt p = n :=
  Iff.rfl

private theorem count_nonprimary_lt_two {l : List (ℕ × Fin 10)} (hpw : l.Pairwise msStep)
    {a : ℕ × Fin 10} (hnp : aabIsPrimary a.2 = false) : l.count a < 2 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hxt, ht⟩ := List.pairwise_cons.mp hpw
    rw [List.count_cons]; split_ifs with hxa
    · have hxaeq : x = a := by simpa using hxa
      subst hxaeq
      have hnot : x ∉ t := fun hx ↦ by
        rcases hxt x hx with h1 | ⟨_, h2⟩
        · exact Nat.lt_irrefl _ h1
        · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h2; exact lt_irrefl _ h2
      rw [List.count_eq_zero.mpr hnot]; decide
    · exact ih ht

private theorem split_by_fst_le (k : ℕ) :
    ∀ {l : List (ℕ × Fin 10)}, l.Pairwise msStep →
      l = l.filter (fun a ↦ decide (a.1 ≤ k)) ++ l.filter (fun a ↦ !decide (a.1 ≤ k))
  | [], _ => rfl
  | a :: t, hpw => by
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hpw
    by_cases ha : a.1 ≤ k
    · simp only [List.filter_cons, decide_eq_true ha, Bool.not_true, ↓reduceIte, List.cons_append]
      exact congrArg (a :: ·) (split_by_fst_le k ht)
    · have hgt : ∀ b ∈ t, ¬ b.1 ≤ k := fun b hb ↦ by
        rcases hat b hb with h1 | ⟨h1, _⟩ <;> omega
      have hf1 : t.filter (fun x ↦ decide (x.1 ≤ k)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hgt y hy]
      have hf2 : t.filter (fun x ↦ !decide (x.1 ≤ k)) = t :=
        List.filter_eq_self.mpr fun y hy ↦ by simp [hgt y hy]
      simp only [List.filter_cons, decide_eq_false ha, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, hf1, hf2, List.nil_append]

private theorem pairwise_snd_le_of_msStep {m : ℕ} :
    ∀ {l : List (ℕ × Fin 10)}, l.Pairwise msStep → (∀ a ∈ l, a.1 = m) →
      l.Pairwise (fun a b ↦ a.2 ≤ b.2)
  | [], _, _ => List.Pairwise.nil
  | a :: t, hpw, hfst => by
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hpw
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_,
      pairwise_snd_le_of_msStep ht fun x hx ↦ hfst x (List.mem_cons_of_mem _ hx)⟩
    rcases hat b hb with hlt | ⟨_, h2⟩
    · have ha1 := hfst a List.mem_cons_self
      have hb1 := hfst b (List.mem_cons_of_mem _ hb)
      omega
    · by_cases hp : aabIsPrimary a.2 <;> simp only [hp, ↓reduceIte] at h2
      · exact h2
      · exact le_of_lt h2

private theorem pairwise_msStep_of_const_fst {m : ℕ} {l : List (ℕ × Fin 10)}
    (hfst : ∀ a ∈ l, a.1 = m) (hpw : l.Pairwise (fun a b ↦ a.2 ≤ b.2))
    (hcnt : ∀ t, aabIsPrimary t = false → l.count (m, t) < 2) :
    l.Pairwise msStep := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hpw
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih (fun x hx ↦ hfst x (List.mem_cons_of_mem _ hx))
      ht fun u hu ↦ lt_of_le_of_lt (by rw [List.count_cons]; omega) (hcnt u hu)⟩
    have ha1 := hfst a List.mem_cons_self
    have hb1 := hfst b (List.mem_cons_of_mem _ hb)
    refine Or.inr ⟨ha1.trans hb1.symm, ?_⟩
    by_cases hpa : aabIsPrimary a.2
    · simp [hpa, hat b hb]
    · have hne : a.2 ≠ b.2 := fun hcol ↦ by
        have h2 := hcnt a.2 (Bool.eq_false_iff.mpr hpa)
        have hbeq : b = (m, a.2) := Prod.ext hb1 hcol.symm
        have hpos : 1 ≤ t.count (m, a.2) := List.count_pos_iff.mpr (hbeq ▸ hb)
        have ha_eq : a = (m, a.2) := Prod.ext ha1 rfl
        have hco : (a :: t).count (m, a.2) = t.count (m, a.2) + 1 := by
          rw [List.count_cons, ha_eq]; simp
        omega
      simp [hpa, lt_of_le_of_ne (hat b hb) hne]

private theorem mem_msTail {R : ℕ} (hR : 0 < R) :
    ∀ k {l : List (ℕ × Fin 10)}, l ∈ msTail R k ↔
      (∀ a ∈ l, 1 ≤ a.1 ∧ a.1 ≤ k) ∧ l.Pairwise msStep ∧
      ∀ m t, l.count (m, t) < (if aabIsPrimary t then R else 2)
  | 0, l => by
    simp only [msTail, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by simp, List.Pairwise.nil, fun m t ↦ by split_ifs <;> simp [hR]⟩
    · rintro ⟨hbnd, _, hcnt⟩; cases l with
      | nil => rfl
      | cons a _ => have := hbnd a List.mem_cons_self; omega
  | k + 1, l => by
    have hA : ∀ l₁ ∈ msTail R k, ∀ x ∈ l₁, decide (x.1 ≤ k) = true := fun l₁ hl₁ x hx ↦ by
      simp [(msTail_mem_bnd R k l₁ hl₁ x hx).2]
    have hB : ∀ l₂ ∈ colorChain (k + 1) (specsHi R), ∀ x ∈ l₂, decide (x.1 ≤ k) = false :=
      fun l₂ hl₂ x hx ↦ by
        have := (colorChain_mem_prop (k + 1) (specsHi R) hl₂ x hx).1; simp; omega
    rw [msTail_succ, mem_appendDisj (fun a ↦ decide (a.1 ≤ k)) (msTail R k)
      (colorChain (k + 1) (specsHi R)) hA hB, mem_msTail hR k,
      mem_colorChain (k + 1) (specsHi R) (by simp [specsHi])]
    constructor
    · rintro ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩, heq⟩
      let l₁ := l.filter (fun a ↦ decide (a.1 ≤ k))
      let l₂ := l.filter (fun a ↦ !decide (a.1 ≤ k))
      have hpw2 : l₂.Pairwise msStep := pairwise_msStep_of_const_fst (fun a ha ↦ (h2a a ha).1) h2b
        fun t ht ↦ by
          have hs_mem : (t, 0, 2) ∈ specsHi R := by
            rcases t with ⟨t, hlt⟩; interval_cases t <;> simp [aabIsPrimary_def] at ht <;>
              simp [specsHi]
          exact (h2c _ hs_mem).2
      refine ⟨fun a ha ↦ ?_, ?_, fun m t ↦ ?_⟩
      · rw [heq] at ha; rcases List.mem_append.mp ha with ha1 | ha2
        · have := h1a a ha1; omega
        · have := (h2a a ha2).1; omega
      · rw [heq]; refine List.pairwise_append.mpr ⟨h1b, hpw2, fun a ha b hb ↦ Or.inl ?_⟩
        have := (h1a a ha).2; have := (h2a b hb).1; omega
      · rw [show l.count (m, t) = l₁.count (m, t) + l₂.count (m, t) by
            conv_lhs => rw [heq, List.count_append]]
        by_cases hm : m ≤ k
        · have h0 : l₂.count (m, t) = 0 := List.count_eq_zero.mpr fun hx ↦ by
            have := (h2a _ hx).1; omega
          rw [h0, add_zero]; exact h1c m t
        · have h0 : l₁.count (m, t) = 0 := List.count_eq_zero.mpr fun hx ↦ by
            have := (h1a _ hx).2; omega
          rw [h0, zero_add]
          by_cases hmk : m = k + 1
          · subst hmk
            have hs_mem : (t, 0, if aabIsPrimary t then R else 2) ∈ specsHi R := by
              rcases t with ⟨t, hlt⟩; interval_cases t <;> simp [aabIsPrimary_def, specsHi]
            exact (h2c _ hs_mem).2
          · have h0' : l₂.count (m, t) = 0 := List.count_eq_zero.mpr fun hx ↦ by
              have := (h2a _ hx).1; exact hmk (by omega)
            rw [h0']; split_ifs
            · exact hR
            · decide
    · rintro ⟨hbnd, hpw, hcnt⟩
      have hsp := split_by_fst_le k hpw
      let l₁ := l.filter (fun a ↦ decide (a.1 ≤ k))
      let l₂ := l.filter (fun a ↦ !decide (a.1 ≤ k))
      have hl₂_fst : ∀ a ∈ l₂, a.1 = k + 1 := fun a ha ↦ by
        obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
        have hle := (hbnd a ha1).2; have hgt : ¬ a.1 ≤ k := by simpa using ha2
        omega
      refine ⟨⟨fun a ha ↦ ?_, hpw.filter _, fun m t ↦ lt_of_le_of_lt (list_count_filter_le _ _ _)
          (hcnt m t)⟩,
        ⟨fun a ha ↦ ?_, pairwise_snd_le_of_msStep (hpw.filter _) hl₂_fst,
          fun s hs ↦ ?_⟩, hsp⟩
      · obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
        exact ⟨(hbnd a ha1).1, of_decide_eq_true ha2⟩
      · refine ⟨hl₂_fst a ha, ?_⟩
        rcases a with ⟨m, ⟨t, hlt⟩⟩; interval_cases t <;> simp [specsHi]
      · simp only [specsHi, List.mem_cons, List.not_mem_nil, or_false] at hs
        have hs_eq : s.2.1 = 0 ∧ (if aabIsPrimary s.1 then R else 2) = s.2.2 := by
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [aabIsPrimary_def]
        exact ⟨hs_eq.1 ▸ Nat.zero_le _,
          hs_eq.2 ▸ lt_of_le_of_lt (list_count_filter_le _ _ l) (hcnt (k + 1) s.1)⟩

private theorem mem_dsAtom {d R : ℕ} {l : List ℕ} :
    l ∈ dsAtom d R ↔ (∀ x ∈ l, x = d) ∧ l.length < R := by
  simp only [dsAtom, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨c, ⟨_, hc⟩, rfl⟩
    exact ⟨fun x hx ↦ (List.mem_replicate.mp hx).2, by simpa using hc⟩
  · rintro ⟨hx, hlen⟩
    exact ⟨l.length, ⟨Nat.zero_le _, hlen⟩, (eq_rep_of_forall_eq hx).symm⟩

private theorem split_by_le_nat (k : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) →
      l = l.filter (fun d ↦ decide (d ≤ k)) ++ l.filter (fun d ↦ !decide (d ≤ k))
  | [], _ => rfl
  | a :: t, hpw => by
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hpw
    by_cases ha : a ≤ k
    · simp only [List.filter_cons, decide_eq_true ha, Bool.not_true, ↓reduceIte, List.cons_append]
      exact congrArg (a :: ·) (split_by_le_nat k ht)
    · have hgt : ∀ b ∈ t, ¬ b ≤ k := fun b hb ↦ by have := hat b hb; omega
      have hf1 : t.filter (fun x ↦ decide (x ≤ k)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hgt y hy]
      have hf2 : t.filter (fun x ↦ !decide (x ≤ k)) = t :=
        List.filter_eq_self.mpr fun y hy ↦ by simp [hgt y hy]
      simp only [List.filter_cons, decide_eq_false ha, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, hf1, hf2, List.nil_append]

private theorem mem_dsTail {R : ℕ} (hR : 0 < R) :
    ∀ k {l : List ℕ}, l ∈ dsTail R k ↔
      (∀ d ∈ l, 1 ≤ d ∧ d ≤ k) ∧ l.Pairwise (· ≤ ·) ∧ ∀ d, l.count d < R
  | 0, l => by
    simp only [dsTail, Finset.mem_singleton]; constructor
    · rintro rfl; exact ⟨by simp, List.Pairwise.nil, fun _ ↦ by simpa using hR⟩
    · rintro ⟨hbnd, _, _⟩; cases l with
      | nil => rfl
      | cons a _ => have := hbnd a List.mem_cons_self; omega
  | k + 1, l => by
    have hA : ∀ l₁ ∈ dsTail R k, ∀ x ∈ l₁, decide (x ≤ k) = true := fun l₁ hl₁ x hx ↦ by
      simp [(dsTail_mem_bnd R k l₁ hl₁ x hx).2]
    have hB : ∀ l₂ ∈ dsAtom (k + 1) R, ∀ x ∈ l₂, decide (x ≤ k) = false := fun l₂ hl₂ x hx ↦ by
      rw [(mem_dsAtom.mp hl₂).1 x hx]; simp
    rw [dsTail_succ, mem_appendDisj (fun d ↦ decide (d ≤ k)) _ _ hA hB, mem_dsTail hR k, mem_dsAtom]
    constructor
    · rintro ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b⟩, heq⟩
      let l₁ := l.filter (fun d ↦ decide (d ≤ k))
      let l₂ := l.filter (fun d ↦ !decide (d ≤ k))
      have hpw2 : l₂.Pairwise (· ≤ ·) := by
        rw [eq_rep_of_forall_eq (l := l₂) h2a]; exact List.pairwise_replicate.mpr (by simp)
      refine ⟨fun d hd ↦ ?_, ?_, fun d ↦ ?_⟩
      · rw [heq] at hd; rcases List.mem_append.mp hd with hd1 | hd2
        · have := h1a d hd1; omega
        · rw [h2a d hd2]; omega
      · rw [heq]; refine List.pairwise_append.mpr ⟨h1b, hpw2, fun a ha b hb ↦ ?_⟩
        have := (h1a a ha).2; rw [h2a b hb]; omega
      · rw [show l.count d = l₁.count d + l₂.count d by conv_lhs => rw [heq, List.count_append]]
        by_cases hdk : d ≤ k
        · have h0 : l₂.count d = 0 := List.count_eq_zero.mpr fun hx ↦ by
            have := h2a d hx; omega
          rw [h0, add_zero]; exact h1c d
        · have h0 : l₁.count d = 0 := List.count_eq_zero.mpr fun hx ↦ by
            have := (h1a d hx).2; omega
          rw [h0, zero_add]
          by_cases hdk1 : d = k + 1
          · exact lt_of_le_of_lt (List.count_le_length) h2b
          · have h0' : l₂.count d = 0 := List.count_eq_zero.mpr fun hx ↦ by
              exact hdk1 (h2a d hx)
            rw [h0']; exact hR
    · rintro ⟨hbnd, hpw, hcnt⟩
      have hsp := split_by_le_nat k hpw
      let l₁ := l.filter (fun d ↦ decide (d ≤ k))
      let l₂ := l.filter (fun d ↦ !decide (d ≤ k))
      have h2a : ∀ x ∈ l₂, x = k + 1 := fun x hx ↦ by
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        have hle := (hbnd x hx1).2; have hgt : ¬ x ≤ k := by simpa using hx2
        omega
      refine ⟨⟨fun d hd ↦ ?_, hpw.filter _, fun d ↦ lt_of_le_of_lt (list_count_filter_le _ _ _)
          (hcnt d)⟩, ⟨h2a, ?_⟩, hsp⟩
      · obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
        exact ⟨(hbnd d hd1).1, of_decide_eq_true hd2⟩
      · have hrep := eq_rep_of_forall_eq h2a
        have hlen : l₂.length = l₂.count (k + 1) := by
          conv_rhs => rw [hrep, List.count_replicate]
          simp
        rw [hlen]; exact lt_of_le_of_lt (list_count_filter_le _ _ _) (hcnt (k + 1))

private theorem mem_dsSet0 {R : ℕ} (hR : 0 < R) (n : ℕ) {l : List ℕ} :
    l ∈ dsSet0 R n ↔ (∀ d ∈ l, d ≤ n) ∧ l.Pairwise (· ≤ ·) ∧ ∀ d, l.count d < R := by
  have hA : ∀ l₁ ∈ dsAtom 0 R, ∀ x ∈ l₁, decide (x = 0) = true := fun l₁ hl₁ x hx ↦ by
    rw [(mem_dsAtom.mp hl₁).1 x hx]; simp
  have hB : ∀ l₂ ∈ dsTail R n, ∀ x ∈ l₂, decide (x = 0) = false := fun l₂ hl₂ x hx ↦ by
    have := (dsTail_mem_bnd R n l₂ hl₂ x hx).1; simp; omega
  rw [dsSet0, mem_appendDisj (fun d ↦ decide (d = 0)) _ _ hA hB, mem_dsAtom, mem_dsTail hR n]
  constructor
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b, h2c⟩, heq⟩
    let l₁ := l.filter (fun d ↦ decide (d = 0))
    let l₂ := l.filter (fun d ↦ !decide (d = 0))
    have hpw1 : l₁.Pairwise (· ≤ ·) := by
      rw [eq_rep_of_forall_eq (l := l₁) h1a]; exact List.pairwise_replicate.mpr (by simp)
    refine ⟨fun d hd ↦ ?_, ?_, fun d ↦ ?_⟩
    · rw [heq] at hd; rcases List.mem_append.mp hd with hd1 | hd2
      · rw [h1a d hd1]; exact Nat.zero_le _
      · exact (h2a d hd2).2
    · rw [heq]; refine List.pairwise_append.mpr ⟨hpw1, h2b, fun a ha b hb ↦ ?_⟩
      rw [h1a a ha]; exact Nat.zero_le _
    · rw [show l.count d = l₁.count d + l₂.count d by conv_lhs => rw [heq, List.count_append]]
      by_cases hd0 : d = 0
      · have h0 : l₂.count d = 0 := List.count_eq_zero.mpr fun hx ↦ by
          have := (h2a d hx).1; omega
        rw [h0, add_zero]; exact lt_of_le_of_lt List.count_le_length h1b
      · have h0 : l₁.count d = 0 := List.count_eq_zero.mpr fun hx ↦ hd0 (h1a d hx)
        rw [h0, zero_add]; exact h2c d
  · rintro ⟨hbnd, hpw, hcnt⟩
    have hsp : l = l.filter (fun d ↦ decide (d = 0)) ++ l.filter (fun d ↦ !decide (d = 0)) := by
      simpa [Nat.le_zero] using split_by_le_nat 0 hpw
    let l₁ := l.filter (fun d ↦ decide (d = 0))
    let l₂ := l.filter (fun d ↦ !decide (d = 0))
    have h1a : ∀ x ∈ l₁, x = 0 := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
    have hrep := eq_rep_of_forall_eq (l := l₁) h1a
    have hlen : l₁.length = l₁.count 0 := by
      conv_rhs => rw [hrep, List.count_replicate]
      simp
    refine ⟨⟨h1a, hlen ▸ lt_of_le_of_lt (list_count_filter_le _ _ _) (hcnt 0)⟩,
      ⟨fun d hd ↦ ?_, hpw.filter _, fun d ↦ lt_of_le_of_lt (list_count_filter_le _ _ _) (hcnt d)⟩,
      hsp⟩
    obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
    have hne : d ≠ 0 := by simpa using hd2
    exact ⟨by omega, hbnd d hd1⟩

private theorem pairLen_lt_add_two {n : ℕ} {p : List (ℕ × Fin 10) × List ℕ}
    (hsum : 5 * tri (pairLen p) + pairWt p = n) : pairLen p < n + 2 := by
  by_cases h2 : pairLen p < 2
  · omega
  · have htri := pred_le_tri (by omega : 2 ≤ pairLen p)
    omega

/-- Filtered membership in `aabCodeFinset n` is equivalent to `IsAABCode n`. -/
theorem mem_aabCodeFinset_filter {n : ℕ} {p : List (ℕ × Fin 10) × List ℕ} :
    p ∈ (aabCodeFinset n).filter (fun p ↦ 5 * tri (pairLen p) + pairWt p = n) ↔
      IsAABCode n p := by
  rw [Finset.mem_filter]
  rcases p with ⟨ms, ds⟩
  let R := n + 2
  have hR : 0 < R := by omega
  have hbnd_disj : ∀ (S0 : Finset (List (ℕ × Fin 10))),
      (∀ l ∈ S0, ∀ a ∈ l, a.1 = 0) →
      (ms ∈ appendDisj S0 (msTail R n) ↔
        ms.filter (fun a ↦ decide (a.1 = 0)) ∈ S0 ∧
        ms.filter (fun a ↦ !decide (a.1 = 0)) ∈ msTail R n ∧
        ms = ms.filter (fun a ↦ decide (a.1 = 0)) ++ ms.filter (fun a ↦ !decide (a.1 = 0))) :=
    fun S0 hS0 ↦ mem_appendDisj (fun a ↦ decide (a.1 = 0)) S0 (msTail R n)
      (fun l hl a ha ↦ by simp [hS0 l hl a ha])
      (fun l hl a ha ↦ by have := (msTail_mem_bnd R n l hl a ha).1; simp; omega)
  constructor
  · rintro ⟨hm, hsum⟩
    have htail_prop : ∀ {ms₁}, ms₁ ∈ msTail R n →
        (∀ a ∈ ms₁, 1 ≤ a.1 ∧ a.1 ≤ n) ∧ ms₁.Pairwise msStep := fun h ↦ by
      have hm' := (mem_msTail hR n).mp h; exact ⟨hm'.1, hm'.2.1⟩
    have hms_of_branch : ∀ {ms₀ ms₁ : List (ℕ × Fin 10)},
        (∀ a ∈ ms₀, a.1 = 0) → ms₀.Pairwise (fun a b ↦ a.2 ≤ b.2) →
        (∀ t, aabIsPrimary t = false → ms₀.count (0, t) < 2) →
        ms₁ ∈ msTail R n → ms = ms₀ ++ ms₁ → ms.Pairwise msStep := by
      intro ms₀ ms₁ h0 hpw0 hcnt0 h1 heq
      obtain ⟨hb1, hpw1⟩ := htail_prop h1
      rw [heq]; refine List.pairwise_append.mpr
        ⟨pairwise_msStep_of_const_fst h0 hpw0 hcnt0, hpw1, fun a ha b hb ↦ Or.inl ?_⟩
      rw [h0 a ha]; exact (hb1 b hb).1
    rw [aabCodeFinset_eq] at hm
    simp only [Finset.mem_union, Finset.mem_product] at hm
    rcases hm with (⟨hm1, hd0⟩ | ⟨hm2, hd1⟩) | ⟨hm3, hd1⟩
    · rw [aabMS1_eq, hbnd_disj _ fun l hl a ha ↦ (colorChain_mem_prop 0 (specs0_1 R) hl a ha).1,
        mem_colorChain 0 (specs0_1 R) (by simp [specs0_1])] at hm1
      obtain ⟨⟨h0a, h0b, h0c⟩, h1m, heq⟩ := hm1
      have hd0' := (mem_dsSet0 hR n).mp hd0
      have hcnt3 : 1 ≤ (ms.filter fun a ↦ decide (a.1 = 0)).count (0, ⟨3, by decide⟩) :=
        (h0c ⟨⟨3, by decide⟩, 1, R⟩ List.mem_cons_self).1
      have hnon : ∀ t, aabIsPrimary t = false →
          (ms.filter fun a ↦ decide (a.1 = 0)).count (0, t) < 2 := fun t ht ↦ by
        rcases t with ⟨t, hlt⟩
        interval_cases t <;> simp [aabIsPrimary_def] at ht
        · have hz : (0, ⟨0, by decide⟩) ∉ ms.filter (fun a ↦ decide (a.1 = 0)) := fun hm ↦ by
            obtain ⟨_, s, hs, hs2⟩ := h0a _ hm
            simp only [specs0_1, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs2
          rw [List.count_eq_zero.mpr hz]; decide
        · have hz : (0, ⟨1, by decide⟩) ∉ ms.filter (fun a ↦ decide (a.1 = 0)) := fun hm ↦ by
            obtain ⟨_, s, hs, hs2⟩ := h0a _ hm
            simp only [specs0_1, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs2
          rw [List.count_eq_zero.mpr hz]; decide
        · have hz : (0, ⟨2, by decide⟩) ∉ ms.filter (fun a ↦ decide (a.1 = 0)) := fun hm ↦ by
            obtain ⟨_, s, hs, hs2⟩ := h0a _ hm
            simp only [specs0_1, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs2
          rw [List.count_eq_zero.mpr hz]; decide
        · exact (h0c (⟨4, by decide⟩, 0, 2) (by simp [specs0_1])).2
        · exact (h0c (⟨5, by decide⟩, 0, 2) (by simp [specs0_1])).2
        · exact (h0c (⟨7, by decide⟩, 0, 2) (by simp [specs0_1])).2
      have hpw := hms_of_branch (fun a ha ↦ (h0a a ha).1) h0b hnon h1m heq
      have hhead3 : ms.head? = some (0, ⟨3, by decide⟩) := by
        cases hms0 : ms.filter (fun a ↦ decide (a.1 = 0)) with
        | nil => rw [hms0] at hcnt3; simp at hcnt3
        | cons x rest =>
          have hx_mem : x ∈ ms.filter (fun a ↦ decide (a.1 = 0)) := hms0 ▸ List.mem_cons_self
          have hx0 := (h0a x hx_mem).1
          have h3_mem : (0, ⟨3, by decide⟩) ∈ x :: rest :=
            hms0 ▸ List.count_pos_iff.mp (by omega)
          have hle3 : x.2.1 ≤ 3 := by
            rcases List.mem_cons.mp h3_mem with rfl | hr
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (hms0 ▸ h0b)).1 (0, ⟨3, by decide⟩) hr :
                x.2 ≤ ⟨3, by decide⟩)
          have hge3 : 3 ≤ x.2.1 := by
            obtain ⟨_, s, hs, hs2⟩ := h0a x hx_mem
            simp only [specs0_1, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hs2] <;>
              dsimp only <;> decide
          have hms_eq : ms = x :: (rest ++ ms.filter (fun a ↦ !decide (a.1 = 0))) := by
            conv_lhs => rw [heq, hms0, List.cons_append]
          rw [hms_eq, List.head?_cons]
          exact congrArg some (Prod.ext hx0 (Fin.ext (by dsimp only; omega)))
      refine ⟨hpw, ?_, hd0'.2.1, fun hne ↦ absurd hhead3 hne, hsum⟩
      rw [hhead3]; simp [aabIsPrimary_def]
    · rw [aabMS2_eq, hbnd_disj _ fun l hl a ha ↦ (colorChain_mem_prop 0 (specs0_2 R) hl a ha).1,
        mem_colorChain 0 (specs0_2 R) (by simp [specs0_2])] at hm2
      obtain ⟨⟨h0a, h0b, h0c⟩, h1m, heq⟩ := hm2
      have hd1' := (mem_dsTail hR n).mp hd1
      have hcnt6 : 1 ≤ (ms.filter fun a ↦ decide (a.1 = 0)).count (0, ⟨6, by decide⟩) :=
        (h0c ⟨⟨6, by decide⟩, 1, R⟩ List.mem_cons_self).1
      have hnon : ∀ t, aabIsPrimary t = false →
          (ms.filter fun a ↦ decide (a.1 = 0)).count (0, t) < 2 := fun t ht ↦ by
        rcases t with ⟨t, hlt⟩
        have hnot : ∀ u : Fin 10, u.1 < 6 → (0, u) ∉ ms.filter (fun a ↦ decide (a.1 = 0)) := by
          intro u hu hm; obtain ⟨_, s, hs, hs2⟩ := h0a _ hm
          simp only [specs0_2, List.mem_cons, List.not_mem_nil, or_false] at hs
          dsimp only at hs2
          rcases hs with rfl | rfl | rfl | rfl <;> rw [hs2] at hu <;> simp at hu
        interval_cases t <;> simp [aabIsPrimary_def] at ht
        · rw [List.count_eq_zero.mpr (hnot ⟨0, by decide⟩ (by decide))]; decide
        · rw [List.count_eq_zero.mpr (hnot ⟨1, by decide⟩ (by decide))]; decide
        · rw [List.count_eq_zero.mpr (hnot ⟨2, by decide⟩ (by decide))]; decide
        · rw [List.count_eq_zero.mpr (hnot ⟨4, by decide⟩ (by decide))]; decide
        · rw [List.count_eq_zero.mpr (hnot ⟨5, by decide⟩ (by decide))]; decide
        · exact (h0c (⟨7, by decide⟩, 0, 2) (by simp [specs0_2])).2
      have hpw := hms_of_branch (fun a ha ↦ (h0a a ha).1) h0b hnon h1m heq
      have hhead : match ms.head? with
          | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True := by
        cases hms0 : ms.filter (fun a ↦ decide (a.1 = 0)) with
        | nil => rw [hms0] at hcnt6; simp at hcnt6
        | cons x rest =>
          have hx_mem : x ∈ ms.filter (fun a ↦ decide (a.1 = 0)) := hms0 ▸ List.mem_cons_self
          have h6_mem : (0, ⟨6, by decide⟩) ∈ x :: rest :=
            hms0 ▸ List.count_pos_iff.mp (by omega)
          have hle6 : x.2.1 ≤ 6 := by
            rcases List.mem_cons.mp h6_mem with rfl | hr
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (hms0 ▸ h0b)).1 (0, ⟨6, by decide⟩) hr :
                x.2 ≤ ⟨6, by decide⟩)
          have hge6 : 6 ≤ x.2.1 := by
            obtain ⟨_, s, hs, hs2⟩ := h0a x hx_mem
            simp only [specs0_2, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl <;> rw [hs2] <;> dsimp only <;> decide
          have hms_eq : ms = x :: (rest ++ ms.filter (fun a ↦ !decide (a.1 = 0))) := by
            conv_lhs => rw [heq, hms0, List.cons_append]
          have hx2 : x.2 = ⟨6, by decide⟩ := Fin.ext (by dsimp only; omega)
          rw [hms_eq]; simp [hx2, aabIsPrimary_def]
      exact ⟨hpw, hhead, hd1'.2.1, fun _ d hd ↦ (hd1'.1 d hd).1, hsum⟩
    · rw [aabMS3_eq, hbnd_disj _ fun l hl a ha ↦ (colorChain_mem_prop 0 (specs0_3 R) hl a ha).1,
        mem_colorChain 0 (specs0_3 R) (by simp [specs0_3])] at hm3
      obtain ⟨⟨h0a, h0b, _⟩, h1m, heq⟩ := hm3
      have hd1' := (mem_dsTail hR n).mp hd1
      have hnon : ∀ t, aabIsPrimary t = false →
          (ms.filter fun a ↦ decide (a.1 = 0)).count (0, t) < 2 := fun t ht ↦ by
        have hnot : (0, t) ∉ ms.filter (fun a ↦ decide (a.1 = 0)) := fun hm ↦ by
          obtain ⟨_, s, hs, hs2⟩ := h0a _ hm
          simp only [specs0_3, List.mem_cons, List.not_mem_nil, or_false] at hs
          dsimp only at hs2
          rcases hs with rfl | rfl <;> rw [hs2] at ht <;> simp [aabIsPrimary_def] at ht
        rw [List.count_eq_zero.mpr hnot]; decide
      have hpw := hms_of_branch (fun a ha ↦ (h0a a ha).1) h0b hnon h1m heq
      have hhead : match ms.head? with
          | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True := by
        cases hms0 : ms.filter (fun a ↦ decide (a.1 = 0)) with
        | nil =>
          cases hms1 : ms.filter (fun a ↦ !decide (a.1 = 0)) with
          | nil => rw [heq, hms0, hms1]; simp
          | cons y _ =>
            have hy_mem : y ∈ ms.filter (fun a ↦ !decide (a.1 = 0)) := hms1 ▸ List.mem_cons_self
            have hy1 := ((htail_prop h1m).1 y hy_mem).1
            rw [heq, hms0, hms1]; simp; omega
        | cons x rest =>
          have hx_mem : x ∈ ms.filter (fun a ↦ decide (a.1 = 0)) := hms0 ▸ List.mem_cons_self
          obtain ⟨_, s, hs, hs2⟩ := h0a x hx_mem
          have hx_prim : aabIsPrimary x.2 = true := by
            simp only [specs0_3, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl <;> rw [hs2] <;> dsimp only <;> decide
          rw [heq, hms0, List.cons_append]; simp [hx_prim]
      exact ⟨hpw, hhead, hd1'.2.1, fun _ d hd ↦ (hd1'.1 d hd).1, hsum⟩
  · rintro ⟨hpw, hhead, hd_pw, hd_pos, hsum⟩
    dsimp only at hpw hhead hd_pw hd_pos hsum
    refine ⟨?_, hsum⟩
    have hlen_lt := pairLen_lt_add_two hsum
    have hms_len : ms.length < R := lt_of_le_of_lt (by simp [pairLen]) hlen_lt
    have hds_len : ds.length < R := lt_of_le_of_lt (by simp [pairLen, dsLen]; omega) hlen_lt
    have hms_cnt : ∀ x, ms.count x < R := fun x ↦ lt_of_le_of_lt List.count_le_length hms_len
    have hds_cnt : ∀ d, ds.count d < R := fun d ↦ lt_of_le_of_lt List.count_le_length hds_len
    have hms_bnd : ∀ a ∈ ms, a.1 ≤ n := fun a ha ↦ by
      rcases Nat.eq_zero_or_pos a.1 with h0 | h1
      · omega
      · have h1' := msAtomWt_ge h1
        have h2 : msAtomWt a ≤ msWt ms := List.le_sum_of_mem (List.mem_map_of_mem ha)
        have h3 : msWt ms ≤ n := by simp only [pairWt] at hsum; omega
        omega
    have hds_bnd : ∀ d ∈ ds, d ≤ n := fun d hd ↦ by
      have h1 : d ≤ ds.sum := List.le_sum_of_mem hd
      have h2 : 5 * ds.sum ≤ n := by simp only [pairWt, dsWt] at hsum; omega
      omega
    have hsp := split_by_fst_le 0 hpw
    let ms₀ := ms.filter (fun a ↦ decide (a.1 ≤ 0))
    let ms₁ := ms.filter (fun a ↦ !decide (a.1 ≤ 0))
    have hms₀_fst : ∀ a ∈ ms₀, a.1 = 0 := fun a ha ↦ by
      have := of_decide_eq_true (List.mem_filter.mp ha).2; omega
    have hms₀_pw : ms₀.Pairwise (fun a b ↦ a.2 ≤ b.2) :=
      pairwise_snd_le_of_msStep (hpw.filter _) hms₀_fst
    have hms₁_mem : ms₁ ∈ msTail R n := (mem_msTail hR n).mpr ⟨fun a ha ↦ by
      obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
      have hgt : ¬ a.1 ≤ 0 := by simpa using ha2
      exact ⟨by omega, hms_bnd a ha1⟩, hpw.filter _, fun m t ↦ by
        by_cases hnp : aabIsPrimary t = false
        · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
          exact lt_of_le_of_lt (list_count_filter_le _ _ _) (count_nonprimary_lt_two hpw hnp)
        · have hp : aabIsPrimary t = true := Bool.eq_true_of_not_eq_false hnp
          simp only [hp, ↓reduceIte]
          exact lt_of_le_of_lt (list_count_filter_le _ _ _) (hms_cnt (m, t))⟩
    have hms₀_cnt_spec : ∀ s : Fin 10 × ℕ × ℕ,
        (s.2.2 = if aabIsPrimary s.1 then R else 2) → ms₀.count (0, s.1) < s.2.2 := fun s hs ↦ by
      rw [hs]; by_cases hnp : aabIsPrimary s.1 = false
      · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_lt (list_count_filter_le _ _ _) (count_nonprimary_lt_two hpw hnp)
      · have hp : aabIsPrimary s.1 = true := Bool.eq_true_of_not_eq_false hnp
        simp only [hp, ↓reduceIte]
        exact lt_of_le_of_lt (list_count_filter_le _ _ _) (hms_cnt (0, s.1))
    have hms₀_eq : ms.filter (fun a ↦ decide (a.1 = 0)) = ms₀ := by simp [ms₀]
    have hms₁_eq : ms.filter (fun a ↦ !decide (a.1 = 0)) = ms₁ := by simp [ms₁]
    have hms₀_min : ∀ {x : ℕ × Fin 10} {rest : List (ℕ × Fin 10)}, ms₀ = x :: rest →
        x.1 = 0 ∧ aabIsPrimary x.2 = true ∧ ∀ a ∈ ms₀, x.2 ≤ a.2 := fun {x rest} hms0 ↦ by
      have hx_mem : x ∈ ms₀ := hms0 ▸ List.mem_cons_self
      have hx0 := hms₀_fst x hx_mem
      have hms_eq : ms = x :: (rest ++ ms₁) := by
        change ms = ms₀ ++ ms₁ at hsp; rw [hsp, hms0, List.cons_append]
      refine ⟨hx0, by rw [hms_eq] at hhead; exact hhead hx0, fun a ha ↦ ?_⟩
      rw [hms0] at ha; rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_rfl
      · exact (List.pairwise_cons.mp (hms0 ▸ hms₀_pw)).1 a ha'
    rw [aabCodeFinset_eq]
    simp only [Finset.mem_union, Finset.mem_product]
    by_cases h3 : 1 ≤ ms₀.count (0, ⟨3, by decide⟩)
    · left; left
      have h3_ge : ∀ a ∈ ms₀, 3 ≤ a.2.1 := fun a ha ↦ by
        have hx : (0, ⟨3, by decide⟩) ∈ ms₀ := List.count_pos_iff.mp (by omega)
        cases hms0 : ms₀ with
        | nil => rw [hms0] at ha; simp at ha
        | cons x rest =>
          obtain ⟨_, hxp, hmin⟩ := hms₀_min hms0
          have hle3 : x.2.1 ≤ 3 := hmin _ hx
          have hx3 : 3 ≤ x.2.1 := by
            rcases x with ⟨_, ⟨xt, hxt⟩⟩; dsimp only at hxp hle3 ⊢
            interval_cases xt <;> simp [aabIsPrimary_def] at hxp ⊢
          exact le_trans hx3 (hmin a ha)
      refine ⟨?_, (mem_dsSet0 hR n).mpr ⟨hds_bnd, hd_pw, hds_cnt⟩⟩
      rw [aabMS1_eq, hbnd_disj _ fun l hl a ha ↦ (colorChain_mem_prop 0 (specs0_1 R) hl a ha).1,
        mem_colorChain 0 (specs0_1 R) (by simp [specs0_1]), hms₀_eq, hms₁_eq]
      refine ⟨⟨fun a ha ↦ ⟨hms₀_fst a ha, ?_⟩, hms₀_pw, fun s hs ↦ ⟨?_, hms₀_cnt_spec s ?_⟩⟩,
        hms₁_mem, hsp⟩
      · have := h3_ge a ha
        rcases a with ⟨_, ⟨at', hat'⟩⟩; interval_cases at' <;> simp [specs0_1] at *
      · simp only [specs0_1, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> [exact h3; exact Nat.zero_le _;
          exact Nat.zero_le _; exact Nat.zero_le _; exact Nat.zero_le _; exact Nat.zero_le _;
          exact Nat.zero_le _]
      · simp only [specs0_1, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [aabIsPrimary_def]
    · have hne3 : ms.head? ≠ some (0, ⟨3, by decide⟩) := fun h ↦ by
        have hmem : (0, ⟨3, by decide⟩) ∈ ms₀ := List.mem_filter.mpr
          ⟨List.mem_of_mem_head? h, by simp⟩
        have := List.count_pos_iff.mpr hmem; omega
      have hds_mem : ds ∈ dsSet1 R n := (mem_dsTail hR n).mpr
        ⟨fun d hd ↦ ⟨hd_pos hne3 d hd, hds_bnd d hd⟩, hd_pw, hds_cnt⟩
      have h3not : (0, ⟨3, by decide⟩) ∉ ms₀ := mt List.count_pos_iff.mpr (by omega)
      by_cases h6 : 1 ≤ ms₀.count (0, ⟨6, by decide⟩)
      · left; right
        have h6_ge : ∀ a ∈ ms₀, 6 ≤ a.2.1 := fun a ha ↦ by
          cases hms0 : ms₀ with
          | nil => rw [hms0] at ha; simp at ha
          | cons x rest =>
            obtain ⟨hx0, hxp, hmin⟩ := hms₀_min hms0
            have hne_x : x ≠ (0, ⟨3, by decide⟩) :=
              fun h ↦ h3not (h ▸ (hms0 ▸ List.mem_cons_self))
            have hx6 : 6 ≤ x.2.1 := by
              rcases x with ⟨xfst, ⟨xt, hxt⟩⟩; dsimp only at hx0 hxp hne_x ⊢
              interval_cases xt <;> simp [aabIsPrimary_def, hx0] at hxp hne_x <;> omega
            exact le_trans hx6 (hmin a ha)
        refine ⟨?_, hds_mem⟩
        rw [aabMS2_eq, hbnd_disj _ fun l hl a ha ↦ (colorChain_mem_prop 0 (specs0_2 R) hl a ha).1,
          mem_colorChain 0 (specs0_2 R) (by simp [specs0_2]), hms₀_eq, hms₁_eq]
        refine ⟨⟨fun a ha ↦ ⟨hms₀_fst a ha, ?_⟩, hms₀_pw, fun s hs ↦ ⟨?_, hms₀_cnt_spec s ?_⟩⟩,
          hms₁_mem, hsp⟩
        · have := h6_ge a ha
          rcases a with ⟨_, ⟨at', hat'⟩⟩; interval_cases at' <;> simp [specs0_2] at *
        · simp only [specs0_2, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> [exact h6; exact Nat.zero_le _;
            exact Nat.zero_le _; exact Nat.zero_le _]
        · simp only [specs0_2, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> simp [aabIsPrimary_def]
      · right
        have h6not : (0, ⟨6, by decide⟩) ∉ ms₀ := mt List.count_pos_iff.mpr (by omega)
        have h8_ge : ∀ a ∈ ms₀, 8 ≤ a.2.1 := fun a ha ↦ by
          cases hms0 : ms₀ with
          | nil => rw [hms0] at ha; simp at ha
          | cons x rest =>
            obtain ⟨hx0, hxp, hmin⟩ := hms₀_min hms0
            have hne3x : x ≠ (0, ⟨3, by decide⟩) :=
              fun h ↦ h3not (h ▸ (hms0 ▸ List.mem_cons_self))
            have hne6x : x ≠ (0, ⟨6, by decide⟩) :=
              fun h ↦ h6not (h ▸ (hms0 ▸ List.mem_cons_self))
            have hx8 : 8 ≤ x.2.1 := by
              rcases x with ⟨xfst, ⟨xt, hxt⟩⟩; dsimp only at hx0 hxp hne3x hne6x ⊢
              interval_cases xt <;> simp [aabIsPrimary_def, hx0] at hxp hne3x hne6x <;> omega
            exact le_trans hx8 (hmin a ha)
        refine ⟨?_, hds_mem⟩
        rw [aabMS3_eq, hbnd_disj _ fun l hl a ha ↦ (colorChain_mem_prop 0 (specs0_3 R) hl a ha).1,
          mem_colorChain 0 (specs0_3 R) (by simp [specs0_3]), hms₀_eq, hms₁_eq]
        refine ⟨⟨fun a ha ↦ ⟨hms₀_fst a ha, ?_⟩, hms₀_pw, fun s hs ↦ ?_⟩, hms₁_mem, hsp⟩
        · have := h8_ge a ha
          rcases a with ⟨_, ⟨at', hat'⟩⟩; interval_cases at' <;> simp [specs0_3] at *
        · simp only [specs0_3, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;>
            exact ⟨Nat.zero_le _, hms₀_cnt_spec _ (by simp [aabIsPrimary_def])⟩

end Papers.arxiv_2207_12366
