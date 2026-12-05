module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virginia Pedreira, "Stochastic comparisons
   of Tracy-Widom $\beta$ distributions", arXiv:2209.09386, https://arxiv.org/abs/2209.09386,
   DOI: https://doi.org/10.1007/s10959-024-01381-x. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf

/-!
# Symmetrized Last Passage Percolation Couplings and Asymptotic Stochastic Comparisons

Formalization of the symmetrized last passage percolation (LPP) models on `ℤ × ℤ`, their
exact finite-`N` couplings, the erratum analysis of
`(1 / 2) * G^{\boxbackslash}(N) = G^{\boxvoid}(N / 2)`, and the asymptotic first-order stochastic
dominance inequalities `L^{\boxvoid} ≥_{st} L^{\boxslash}` and
`L^{\boxbackslash} ≥_{st} 2^{2/3} L^{\boxvoid}`, following Section 1 of Virginia Pedreira,
*Stochastic comparisons of Tracy–Widom β distributions* (`arXiv:2209.09386`).

## Main declarations

* **Lattice paths, weights, and point-to-point LPP**:
  `Papers.arxiv_2209_09386.IsZUpRightPath`,
  `Papers.arxiv_2209_09386.isZUpRightPath_def`,
  `Papers.arxiv_2209_09386.isZUpRightPath_iff`,
  `Papers.arxiv_2209_09386.zUpRightPaths`,
  `Papers.arxiv_2209_09386.mem_zUpRightPaths`,
  `Papers.arxiv_2209_09386.zUpRightPaths_nonempty_iff`,
  `Papers.arxiv_2209_09386.zPathWeight`,
  `Papers.arxiv_2209_09386.zPointToPointLPP`,
  `Papers.arxiv_2209_09386.measurable_zPointToPointLPP`,
  `Papers.arxiv_2209_09386.aemeasurable_zPointToPointLPP`,
  `Papers.arxiv_2209_09386.zPointToPointLPP_mono`,
  `Papers.arxiv_2209_09386.zPointToPointLPP_add_shift`.
* **Symmetries and finite-`N` symmetrized LPP models**:
  `Papers.arxiv_2209_09386.symVoid`, `Papers.arxiv_2209_09386.symSlash`,
  `Papers.arxiv_2209_09386.symBackslash`,
  `Papers.arxiv_2209_09386.lppVoid`, `Papers.arxiv_2209_09386.lppSlash`,
  `Papers.arxiv_2209_09386.lppBackslash`.
* **Finite-`N` couplings and line 98 erratum**:
  `Papers.arxiv_2209_09386.zUpperTrianglePaths_nonempty`,
  `Papers.arxiv_2209_09386.lppSlash_eq_sup_upperTriangle`,
  `Papers.arxiv_2209_09386.lppSlash_le_lppVoid`,
  `Papers.arxiv_2209_09386.lppBackslash_eq_sup_antiDiag`,
  `Papers.arxiv_2209_09386.lppVoid_shifted_sub_half_diag_le_half_lppBackslash`,
  `Papers.arxiv_2209_09386.lppVoid_shifted_le_half_lppBackslash_of_diag_nonpos`,
  `Papers.arxiv_2209_09386.half_lppBackslash_lt_witness`,
  `Papers.arxiv_2209_09386.not_forall_half_lppBackslash_eq_lppVoid_lt`,
  `Papers.arxiv_2209_09386.half_lppBackslash_gt_witness`,
  `Papers.arxiv_2209_09386.not_forall_half_lppBackslash_eq_lppVoid_gt`.
* **Asymptotic stochastic comparisons and non-vacuity witnesses**:
  `Papers.arxiv_2209_09386.lpp_isStochasticallyDominated_slash_void`,
  `Papers.arxiv_2209_09386.lpp_isStochasticallyDominated_two_two_thirds_void_backslash`,
  `Papers.arxiv_2209_09386.exists_nonDegenerate_iid_lpp_comparisons`,
  `Papers.arxiv_2209_09386.exists_asymptotic_lpp_hypotheses_satisfied`.

## Source correspondence

* `arXiv:2209.09386`
  (`Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex`):
  * Section 1, lines 84–87: `IsZUpRightPath`, `zPathWeight`, `zPointToPointLPP`, `symVoid`,
    `symSlash`, `symBackslash`, `lppVoid`, `lppSlash`, `lppBackslash`.
  * Section 1, lines 88–94: `lppSlash_eq_sup_upperTriangle`, `lppSlash_le_lppVoid`,
    `lpp_isStochasticallyDominated_slash_void`.
  * Section 1, lines 96–103: `lppBackslash_eq_sup_antiDiag`,
    `lppVoid_shifted_sub_half_diag_le_half_lppBackslash`,
    `lppVoid_shifted_le_half_lppBackslash_of_diag_nonpos`,
    `lpp_isStochasticallyDominated_two_two_thirds_void_backslash`.

## Formalization Notes

Line 98 of `Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex` asserts the
exact equality `\frac{1}{2} G^{\boxbackslash}(N) = G^{\boxvoid}(N / 2)` for even `N = 2 M` in
the coupled environment. Both directions fail:
1. The anti-diagonal site `(-M, M)` is visited once rather than twice along a reflected path, so
   `(1 / 2) G^{\boxbackslash}(2 M) < G^{\boxvoid}(M)` when `w (-M, M) > 0`
   (`half_lppBackslash_lt_witness`, `not_forall_half_lppBackslash_eq_lppVoid_lt`).
2. Even when `w` vanishes on the whole anti-diagonal, `G^{\boxbackslash}(2 M)` maximizes over
   all anti-diagonal endpoints `(-k, k)` (`0 ≤ k ≤ 2 M`), so
   `G^{\boxvoid}(M) < (1 / 2) G^{\boxbackslash}(2 M)` can occur (`half_lppBackslash_gt_witness`,
   `not_forall_half_lppBackslash_eq_lppVoid_gt`).

Both discrepancies are repaired by `lppVoid_shifted_sub_half_diag_le_half_lppBackslash`, and the
single anti-diagonal term vanishes in probability under `N^{1/3}` rescaling, yielding
`lpp_isStochasticallyDominated_two_two_thirds_void_backslash` unconditionally for any i.i.d. law.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2209_09386

/-! ### Directed Up/Right Lattice Paths and Point-to-Point LPP -/

section LatticePaths

/-- Predicate stating that `π : List (ℤ × ℤ)` is a directed up/right lattice path from `p` to
`q`, starting at `p`, ending at `q`, and advancing at each step by `(+1, 0)` or `(0, +1)`. -/
def IsZUpRightPath (p q : ℤ × ℤ) (π : List (ℤ × ℤ)) : Prop :=
  π.head? = some p ∧ π.getLast? = some q ∧
    π.IsChain (fun u v ↦ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1))

/-- Definitional unfolding of `IsZUpRightPath`. -/
theorem isZUpRightPath_def (p q : ℤ × ℤ) (π : List (ℤ × ℤ)) :
    IsZUpRightPath p q π =
      (π.head? = some p ∧ π.getLast? = some q ∧
        π.IsChain (fun u v ↦ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1))) := by rfl

/-- Defining characterization of `IsZUpRightPath`. -/
@[grind =]
theorem isZUpRightPath_iff {p q : ℤ × ℤ} {π : List (ℤ × ℤ)} :
    IsZUpRightPath p q π ↔
      π.head? = some p ∧ π.getLast? = some q ∧
        π.IsChain (fun u v ↦ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) := by rfl

@[simp]
theorem isZUpRightPath_nil (p q : ℤ × ℤ) : ¬ IsZUpRightPath p q [] := by
  simp [isZUpRightPath_iff]

@[simp]
theorem isZUpRightPath_singleton (p q r : ℤ × ℤ) :
    IsZUpRightPath p q [r] ↔ r = p ∧ r = q := by
  simp [isZUpRightPath_iff, eq_comm]

theorem IsZUpRightPath.ne_nil {p q : ℤ × ℤ} {π : List (ℤ × ℤ)} (hπ : IsZUpRightPath p q π) :
    π ≠ [] := fun h ↦ by simp [h] at hπ

theorem IsZUpRightPath.head_mem {p q : ℤ × ℤ} {π : List (ℤ × ℤ)} (hπ : IsZUpRightPath p q π) :
    p ∈ π := List.mem_of_mem_head? hπ.1

theorem IsZUpRightPath.getLast_mem {p q : ℤ × ℤ} {π : List (ℤ × ℤ)}
    (hπ : IsZUpRightPath p q π) : q ∈ π := List.mem_of_mem_getLast? hπ.2.1

private lemma isChain_step_le_of_mem :
    ∀ {π : List (ℤ × ℤ)}, π.IsChain (fun u v ↦ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) →
      (∀ p, π.head? = some p → ∀ r ∈ π, p.1 ≤ r.1 ∧ p.2 ≤ r.2) ∧
        (∀ q, π.getLast? = some q → ∀ r ∈ π, r.1 ≤ q.1 ∧ r.2 ≤ q.2)
  | [], _ => by simp
  | [_], _ => by simp_all
  | a :: b :: l, hc => by
    obtain ⟨hstep, hc'⟩ := List.isChain_cons_cons.mp hc
    have ih := isChain_step_le_of_mem hc'
    have hab : a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by rcases hstep with rfl | rfl <;> omega
    refine ⟨fun p hp r hr ↦ ?_, fun q hq r hr ↦ ?_⟩
    · rcases Option.some.inj hp with rfl
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨hab.1.trans (ih.1 b rfl r hr').1, hab.2.trans (ih.1 b rfl r hr').2⟩
    · rw [List.getLast?_cons_cons] at hq
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨hab.1.trans (ih.2 q hq b List.mem_cons_self).1,
          hab.2.trans (ih.2 q hq b List.mem_cons_self).2⟩
      · exact ih.2 q hq r hr'

/-- Every site `r` visited by a directed up/right path from `p` to `q` lies inside `[p.1, q.1] ×
[p.2, q.2]`. -/
theorem IsZUpRightPath.le_of_mem {p q : ℤ × ℤ} {π : List (ℤ × ℤ)} (hπ : IsZUpRightPath p q π)
    {r : ℤ × ℤ} (hr : r ∈ π) :
    p.1 ≤ r.1 ∧ p.2 ≤ r.2 ∧ r.1 ≤ q.1 ∧ r.2 ≤ q.2 := by
  have h := isChain_step_le_of_mem hπ.2.2
  exact ⟨(h.1 p hπ.1 r hr).1, (h.1 p hπ.1 r hr).2, (h.2 q hπ.2.1 r hr).1, (h.2 q hπ.2.1 r hr).2⟩

/-- A directed up/right path from `p` to `q` forces `p.1 ≤ q.1` and `p.2 ≤ q.2`. -/
theorem IsZUpRightPath.le {p q : ℤ × ℤ} {π : List (ℤ × ℤ)} (hπ : IsZUpRightPath p q π) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  have h := hπ.le_of_mem hπ.head_mem; exact ⟨h.2.2.1, h.2.2.2⟩

private lemma length_eq_of_isZUpRightPath_aux :
    ∀ (π : List (ℤ × ℤ)) (p q : ℤ × ℤ), IsZUpRightPath p q π →
      (π.length : ℤ) = (q.1 - p.1) + (q.2 - p.2) + 1
  | [], _, _, hπ => (isZUpRightPath_nil _ _ hπ).elim
  | [r], p, q, hπ => by rw [isZUpRightPath_singleton] at hπ; rcases hπ with ⟨rfl, rfl⟩; simp
  | a :: b :: l, p, q, hπ => by
    rw [isZUpRightPath_iff, List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.isChain_cons_cons] at hπ
    rcases hπ with ⟨hhead, hlast, hstep, hchain⟩; subst hhead
    have ih := length_eq_of_isZUpRightPath_aux (b :: l) b q ⟨rfl, hlast, hchain⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    rcases hstep with rfl | rfl <;> omega

/-- Every directed up/right path from `p` to `q` has length
`(q.1 - p.1).toNat + (q.2 - p.2).toNat + 1`. -/
theorem IsZUpRightPath.length_eq {p q : ℤ × ℤ} {π : List (ℤ × ℤ)}
    (hπ : IsZUpRightPath p q π) :
    π.length = (q.1 - p.1).toNat + (q.2 - p.2).toNat + 1 := by
  have hle := hπ.le; have hZ := length_eq_of_isZUpRightPath_aux π p q hπ
  have h1 : ((q.1 - p.1).toNat : ℤ) = q.1 - p.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hle.1)
  have h2 : ((q.2 - p.2).toNat : ℤ) = q.2 - p.2 := Int.toNat_of_nonneg (sub_nonneg.mpr hle.2)
  omega

/-- Along a directed up/right path, the coordinate sum `u.1 + u.2` is strictly increasing. -/
theorem IsZUpRightPath.pairwise_sum_lt {p q : ℤ × ℤ} {π : List (ℤ × ℤ)}
    (hπ : IsZUpRightPath p q π) : π.Pairwise (fun u v ↦ u.1 + u.2 < v.1 + v.2) :=
  List.isChain_iff_pairwise.mp (hπ.2.2.imp fun u v h ↦ by rcases h with rfl | rfl <;> omega)

/-- Every directed up/right path visits each lattice site at most once. -/
theorem IsZUpRightPath.nodup {p q : ℤ × ℤ} {π : List (ℤ × ℤ)} (hπ : IsZUpRightPath p q π) :
    π.Nodup :=
  hπ.pairwise_sum_lt.imp fun {a b} hlt heq ↦ by rw [heq] at hlt; omega

/-- Concatenating two directed up/right paths sharing an intermediate endpoint `r` yields a
directed up/right path. -/
theorem IsZUpRightPath.append_of_getLast {p r q : ℤ × ℤ} {π₁ π₂ : List (ℤ × ℤ)}
    (h₁ : IsZUpRightPath p r (π₁ ++ [r])) (h₂ : IsZUpRightPath r q (r :: π₂)) :
    IsZUpRightPath p q (π₁ ++ r :: π₂) := by
  refine ⟨?_, ?_, ?_⟩
  · cases π₁ <;> simpa using h₁.1
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil r π₂)]; exact h₂.2.1
  · rw [List.isChain_split]; exact ⟨h₁.2.2, h₂.2.2⟩

/-- Lattice translation preserves directed up/right paths. -/
theorem IsZUpRightPath.map_add_shift {p q v : ℤ × ℤ} {π : List (ℤ × ℤ)}
    (hπ : IsZUpRightPath p q π) :
    IsZUpRightPath (p + v) (q + v) (π.map (· + v)) := by
  refine ⟨by rw [List.head?_map, hπ.1]; rfl, by rw [List.getLast?_map, hπ.2.1]; rfl, ?_⟩
  rw [List.isChain_map]
  exact hπ.2.2.imp fun a b h ↦ by
    rcases h with rfl | rfl <;> [left; right] <;> ext <;> simp [add_right_comm]

@[simp]
theorem isZUpRightPath_map_add_shift_iff {p q v : ℤ × ℤ} {π : List (ℤ × ℤ)} :
    IsZUpRightPath (p + v) (q + v) (π.map (· + v)) ↔ IsZUpRightPath p q π := by
  refine ⟨fun h ↦ ?_, IsZUpRightPath.map_add_shift⟩
  have hback := h.map_add_shift (v := -v)
  have hcomp : (π.map (· + v)).map (· + (-v)) = π := by simp [List.map_map, Function.comp_def]
  rw [hcomp, add_neg_cancel_right, add_neg_cancel_right] at hback; exact hback

/-- Recursive auxiliary enumeration of directed up/right paths of `n` steps from `p` to `q`. -/
def zUpRightPathsRec : ℕ → ℤ × ℤ → ℤ × ℤ → Finset (List (ℤ × ℤ))
  | 0, p, q => if p = q then {[p]} else ∅
  | n + 1, p, q =>
    (if p.1 < q.1 then (zUpRightPathsRec n (p.1 + 1, p.2) q).image (p :: ·) else ∅) ∪
    (if p.2 < q.2 then (zUpRightPathsRec n (p.1, p.2 + 1) q).image (p :: ·) else ∅)

private lemma mem_zUpRightPathsRec :
    ∀ (n : ℕ) (p q : ℤ × ℤ) (π : List (ℤ × ℤ)),
      π ∈ zUpRightPathsRec n p q ↔ IsZUpRightPath p q π ∧ π.length = n + 1
  | 0, p, q, π => by
    constructor
    · intro hmem
      by_cases hpq : p = q
      · subst hpq; simp only [zUpRightPathsRec, ↓reduceIte, Finset.mem_singleton] at hmem
        subst hmem; simp
      · simp [zUpRightPathsRec, hpq] at hmem
    · rintro ⟨hπ, hlen⟩
      cases π with
      | nil => exact (isZUpRightPath_nil _ _ hπ).elim
      | cons _ l =>
        cases l with
        | nil =>
          rw [isZUpRightPath_singleton] at hπ; rcases hπ with ⟨rfl, rfl⟩; simp [zUpRightPathsRec]
        | cons _ _ => simp at hlen
  | n + 1, p, q, π => by
    have step_mem (b : ℤ × ℤ) : (∃ π' ∈ zUpRightPathsRec n b q, p :: π' = π) ↔
        ∃ l, π = p :: b :: l ∧ IsZUpRightPath b q (b :: l) ∧ (b :: l).length = n + 1 := by
      constructor
      · rintro ⟨π', hπ', rfl⟩
        have ih := (mem_zUpRightPathsRec n b q π').1 hπ'
        cases π' with
        | nil => exact (isZUpRightPath_nil _ _ ih.1).elim
        | cons c l =>
          have hc : c = b := by simpa using ih.1.1
          subst hc; exact ⟨l, rfl, ih.1, ih.2⟩
      · rintro ⟨l, rfl, hb, hlen⟩
        exact ⟨b :: l, (mem_zUpRightPathsRec n b q (b :: l)).2 ⟨hb, hlen⟩, rfl⟩
    constructor
    · simp only [zUpRightPathsRec, Finset.mem_union]
      have mk_path {b : ℤ × ℤ} (hstep : b = (p.1 + 1, p.2) ∨ b = (p.1, p.2 + 1))
          (h : π ∈ (zUpRightPathsRec n b q).image (p :: ·)) :
          IsZUpRightPath p q π ∧ π.length = n + 1 + 1 := by
        obtain ⟨l, rfl, hb, hlen⟩ := (step_mem b).1 (Finset.mem_image.mp h)
        exact ⟨⟨rfl, by rw [List.getLast?_cons_cons]; exact hb.2.1,
          List.isChain_cons_cons.mpr ⟨hstep, hb.2.2⟩⟩, by simpa using hlen⟩
      rintro (h1 | h2)
      · split_ifs at h1; exacts [mk_path (Or.inl rfl) h1, by simp at h1]
      · split_ifs at h2; exacts [mk_path (Or.inr rfl) h2, by simp at h2]
    · rintro ⟨hπ, hlen⟩
      cases π with
      | nil => exact (isZUpRightPath_nil _ _ hπ).elim
      | cons a l =>
        cases l with
        | nil => simp at hlen
        | cons b l' =>
          rw [isZUpRightPath_iff, List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
            List.isChain_cons_cons] at hπ
          rcases hπ with ⟨hhead, hlast, hstep, hchain⟩; subst a
          have hb : IsZUpRightPath b q (b :: l') := ⟨rfl, hlast, hchain⟩
          have hble := hb.le; have hlen' : (b :: l').length = n + 1 := by simpa using hlen
          simp only [zUpRightPathsRec, Finset.mem_union]
          rcases hstep with rfl | rfl
          · left; have hp1 : p.1 < q.1 := by omega
            simp only [hp1, ↓reduceIte, Finset.mem_image]
            exact (step_mem _).2 ⟨l', rfl, hb, hlen'⟩
          · right; have hp2 : p.2 < q.2 := by omega
            simp only [hp2, ↓reduceIte, Finset.mem_image]
            exact (step_mem _).2 ⟨l', rfl, hb, hlen'⟩

private lemma zUpRightPathsRec_nonempty :
    ∀ (n : ℕ) (p q : ℤ × ℤ), p.1 ≤ q.1 → p.2 ≤ q.2 →
      (q.1 - p.1).toNat + (q.2 - p.2).toNat = n → (zUpRightPathsRec n p q).Nonempty
  | 0, p, q, h1, h2, hn => by
    have hpq : p = q := by ext <;> omega
    subst hpq; exact ⟨[p], by simp [zUpRightPathsRec]⟩
  | n + 1, p, q, h1, h2, hn => by
    by_cases hp1 : p.1 < q.1
    · obtain ⟨π', hπ'⟩ := zUpRightPathsRec_nonempty n (p.1 + 1, p.2) q (by omega) h2 (by omega)
      exact ⟨p :: π', by simp [zUpRightPathsRec, hp1, hπ']⟩
    · have hp2 : p.2 < q.2 := by omega
      obtain ⟨π', hπ'⟩ := zUpRightPathsRec_nonempty n (p.1, p.2 + 1) q h1 (by omega) (by omega)
      exact ⟨p :: π', by simp [zUpRightPathsRec, hp2, hπ']⟩

/-- Finite collection of all directed up/right lattice paths from `p` to `q` in `ℤ × ℤ`. -/
def zUpRightPaths (p q : ℤ × ℤ) : Finset (List (ℤ × ℤ)) :=
  if p.1 ≤ q.1 ∧ p.2 ≤ q.2 then
    zUpRightPathsRec ((q.1 - p.1).toNat + (q.2 - p.2).toNat) p q
  else ∅

/-- Definitional unfolding of `zUpRightPaths`. -/
theorem zUpRightPaths_def (p q : ℤ × ℤ) :
    zUpRightPaths p q =
      if p.1 ≤ q.1 ∧ p.2 ≤ q.2 then
        zUpRightPathsRec ((q.1 - p.1).toNat + (q.2 - p.2).toNat) p q
      else ∅ := by rfl

/-- Membership characterization for `zUpRightPaths`: a list lies in `zUpRightPaths p q` if and
only if it is a directed up/right path from `p` to `q`. -/
@[simp, grind =]
theorem mem_zUpRightPaths {p q : ℤ × ℤ} {π : List (ℤ × ℤ)} :
    π ∈ zUpRightPaths p q ↔ IsZUpRightPath p q π := by
  rw [zUpRightPaths_def]
  split_ifs with h
  · rw [mem_zUpRightPathsRec]; exact ⟨fun h' ↦ h'.1, fun hπ ↦ ⟨hπ, hπ.length_eq⟩⟩
  · simp only [Finset.notMem_empty, false_iff]; exact fun hπ ↦ h hπ.le

/-- `zUpRightPaths p q` is nonempty if and only if `p.1 ≤ q.1` and `p.2 ≤ q.2`. -/
@[simp, grind =]
theorem zUpRightPaths_nonempty_iff {p q : ℤ × ℤ} :
    (zUpRightPaths p q).Nonempty ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  constructor
  · rintro ⟨π, hπ⟩; exact (mem_zUpRightPaths.1 hπ).le
  · rintro ⟨h1, h2⟩
    simp only [zUpRightPaths_def, h1, h2, and_self, ↓reduceIte]
    exact zUpRightPathsRec_nonempty _ p q h1 h2 rfl

@[simp]
theorem zUpRightPaths_self (p : ℤ × ℤ) : zUpRightPaths p p = {[p]} := by
  ext π; rw [mem_zUpRightPaths, Finset.mem_singleton]
  refine ⟨fun hπ ↦ ?_, by rintro rfl; simp⟩
  have hlen : π.length = 1 := by simpa using hπ.length_eq
  cases π with
  | nil => simp at hlen
  | cons a l =>
    cases l with
    | nil => simp [((isZUpRightPath_singleton p p a).1 hπ).1]
    | cons _ _ => simp at hlen

/-- Total weight of a lattice path `π` in an environment `w : ℤ × ℤ → ℝ`. -/
def zPathWeight (w : ℤ × ℤ → ℝ) (π : List (ℤ × ℤ)) : ℝ := (π.map w).sum

/-- Definitional unfolding of `zPathWeight`. -/
theorem zPathWeight_def (w : ℤ × ℤ → ℝ) (π : List (ℤ × ℤ)) :
    zPathWeight w π = (π.map w).sum := by rfl

@[simp, grind =]
theorem zPathWeight_nil (w : ℤ × ℤ → ℝ) : zPathWeight w [] = 0 := by simp [zPathWeight_def]
@[grind =]
theorem zPathWeight_singleton (w : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : zPathWeight w [p] = w p := by
  simp [zPathWeight_def]
@[simp, grind =]
theorem zPathWeight_cons (w : ℤ × ℤ → ℝ) (p : ℤ × ℤ) (π : List (ℤ × ℤ)) :
    zPathWeight w (p :: π) = w p + zPathWeight w π := by simp [zPathWeight_def]
@[simp, grind =]
theorem zPathWeight_append (w : ℤ × ℤ → ℝ) (π₁ π₂ : List (ℤ × ℤ)) :
    zPathWeight w (π₁ ++ π₂) = zPathWeight w π₁ + zPathWeight w π₂ := by simp [zPathWeight_def]
@[simp, grind =]
theorem zPathWeight_reverse (w : ℤ × ℤ → ℝ) (π : List (ℤ × ℤ)) :
    zPathWeight w π.reverse = zPathWeight w π := by simp [zPathWeight_def, List.map_reverse]
@[simp, grind =]
theorem zPathWeight_map (w : ℤ × ℤ → ℝ) (f : ℤ × ℤ → ℤ × ℤ) (π : List (ℤ × ℤ)) :
    zPathWeight w (π.map f) = zPathWeight (w ∘ f) π := by simp [zPathWeight_def, List.map_map]

theorem zPathWeight_mono_on {w₁ w₂ : ℤ × ℤ → ℝ} {π : List (ℤ × ℤ)}
    (hw : ∀ p ∈ π, w₁ p ≤ w₂ p) : zPathWeight w₁ π ≤ zPathWeight w₂ π := by
  induction π with
  | nil => simp
  | cons a l ih =>
    simp only [zPathWeight_cons]
    exact add_le_add (hw a List.mem_cons_self) (ih fun p hp ↦ hw p (List.mem_cons_of_mem a hp))

theorem zPathWeight_congr_on {w₁ w₂ : ℤ × ℤ → ℝ} {π : List (ℤ × ℤ)}
    (hw : ∀ p ∈ π, w₁ p = w₂ p) : zPathWeight w₁ π = zPathWeight w₂ π :=
  le_antisymm (zPathWeight_mono_on fun p hp ↦ (hw p hp).le)
    (zPathWeight_mono_on fun p hp ↦ (hw p hp).symm.le)

/-- Point-to-point last passage percolation value from `p` to `q` in environment `w`. -/
def zPointToPointLPP (p q : ℤ × ℤ) (w : ℤ × ℤ → ℝ) : ℝ :=
  if h : p.1 ≤ q.1 ∧ p.2 ≤ q.2 then
    (zUpRightPaths p q).sup' (zUpRightPaths_nonempty_iff.mpr h) (zPathWeight w)
  else 0

/-- Definitional unfolding of `zPointToPointLPP`. -/
theorem zPointToPointLPP_def (p q : ℤ × ℤ) (w : ℤ × ℤ → ℝ) :
    zPointToPointLPP p q w =
      if h : p.1 ≤ q.1 ∧ p.2 ≤ q.2 then
        (zUpRightPaths p q).sup' (zUpRightPaths_nonempty_iff.mpr h) (zPathWeight w)
      else 0 := by rfl

theorem zPointToPointLPP_of_le {p q : ℤ × ℤ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) (w : ℤ × ℤ → ℝ) :
    zPointToPointLPP p q w =
      (zUpRightPaths p q).sup' (zUpRightPaths_nonempty_iff.mpr ⟨h1, h2⟩) (zPathWeight w) := by
  simp only [zPointToPointLPP_def, h1, h2, and_self, ↓reduceDIte]

theorem zPointToPointLPP_of_not_le {p q : ℤ × ℤ} (h : ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2))
    (w : ℤ × ℤ → ℝ) : zPointToPointLPP p q w = 0 := by
  simp only [zPointToPointLPP_def, h, ↓reduceDIte]

/-- Every directed up/right path from `p` to `q` has weight at most `zPointToPointLPP p q w`. -/
theorem zPathWeight_le_zPointToPointLPP {p q : ℤ × ℤ} {π : List (ℤ × ℤ)}
    (hπ : IsZUpRightPath p q π) (w : ℤ × ℤ → ℝ) :
    zPathWeight w π ≤ zPointToPointLPP p q w := by
  rw [zPointToPointLPP_of_le hπ.le.1 hπ.le.2]
  exact Finset.le_sup' (zPathWeight w) (mem_zUpRightPaths.mpr hπ)

/-- When `p.1 ≤ q.1` and `p.2 ≤ q.2`, the point-to-point LPP supremum is attained by a directed
up/right path from `p` to `q`. -/
theorem exists_isZUpRightPath_zPointToPointLPP_eq {p q : ℤ × ℤ} (h1 : p.1 ≤ q.1)
    (h2 : p.2 ≤ q.2) (w : ℤ × ℤ → ℝ) :
    ∃ π : List (ℤ × ℤ), IsZUpRightPath p q π ∧ zPointToPointLPP p q w = zPathWeight w π := by
  rw [zPointToPointLPP_of_le h1 h2]
  obtain ⟨π, hmem, heq⟩ :=
    Finset.exists_mem_eq_sup' (zUpRightPaths_nonempty_iff.mpr ⟨h1, h2⟩) (zPathWeight w)
  exact ⟨π, mem_zUpRightPaths.mp hmem, heq⟩

@[simp]
theorem zPointToPointLPP_self (p : ℤ × ℤ) (w : ℤ × ℤ → ℝ) :
    zPointToPointLPP p p w = w p := by
  refine le_antisymm ?_
    (by simpa using zPathWeight_le_zPointToPointLPP (by simp : IsZUpRightPath p p [p]) w)
  obtain ⟨π, hπ, heq⟩ := exists_isZUpRightPath_zPointToPointLPP_eq le_rfl le_rfl w
  have hmem : π ∈ zUpRightPaths p p := mem_zUpRightPaths.mpr hπ
  rw [zUpRightPaths_self, Finset.mem_singleton] at hmem; subst hmem; simp [heq]

/-- Rectangle-restricted monotonicity of `zPointToPointLPP` in the weights `w`. -/
theorem zPointToPointLPP_mono_on {p q : ℤ × ℤ} {w₁ w₂ : ℤ × ℤ → ℝ}
    (hw : ∀ r : ℤ × ℤ, p.1 ≤ r.1 → r.1 ≤ q.1 → p.2 ≤ r.2 → r.2 ≤ q.2 → w₁ r ≤ w₂ r) :
    zPointToPointLPP p q w₁ ≤ zPointToPointLPP p q w₂ := by
  by_cases h : p.1 ≤ q.1 ∧ p.2 ≤ q.2
  · obtain ⟨π, hπ, heq⟩ := exists_isZUpRightPath_zPointToPointLPP_eq h.1 h.2 w₁
    rw [heq]
    refine (zPathWeight_mono_on fun r hr ↦ ?_).trans (zPathWeight_le_zPointToPointLPP hπ w₂)
    obtain ⟨h1, h2, h3, h4⟩ := hπ.le_of_mem hr; exact hw r h1 h3 h2 h4
  · rw [zPointToPointLPP_of_not_le h, zPointToPointLPP_of_not_le h]

/-- Global monotonicity of `zPointToPointLPP` in the weights `w`. -/
theorem zPointToPointLPP_mono {p q : ℤ × ℤ} {w₁ w₂ : ℤ × ℤ → ℝ} (hw : ∀ r, w₁ r ≤ w₂ r) :
    zPointToPointLPP p q w₁ ≤ zPointToPointLPP p q w₂ :=
  zPointToPointLPP_mono_on fun r _ _ _ _ ↦ hw r

/-- Rectangle-restricted congruence of `zPointToPointLPP` in the weights `w`. -/
theorem zPointToPointLPP_congr_on {p q : ℤ × ℤ} {w₁ w₂ : ℤ × ℤ → ℝ}
    (hw : ∀ r : ℤ × ℤ, p.1 ≤ r.1 → r.1 ≤ q.1 → p.2 ≤ r.2 → r.2 ≤ q.2 → w₁ r = w₂ r) :
    zPointToPointLPP p q w₁ = zPointToPointLPP p q w₂ :=
  le_antisymm (zPointToPointLPP_mono_on fun r h1 h2 h3 h4 ↦ (hw r h1 h2 h3 h4).le)
    (zPointToPointLPP_mono_on fun r h1 h2 h3 h4 ↦ (hw r h1 h2 h3 h4).symm.le)

private lemma measurable_zPathWeight {Ω : Type*} [MeasurableSpace Ω] {W : ℤ × ℤ → Ω → ℝ}
    (hW : ∀ r, Measurable (W r)) : ∀ π : List (ℤ × ℤ), Measurable fun ω ↦ zPathWeight (W · ω) π
  | [] => by simp [measurable_const]
  | r :: π => by simp only [zPathWeight_cons]; exact (hW r).add (measurable_zPathWeight hW π)

private lemma measurable_finset_sup' {α Ω : Type*} [MeasurableSpace Ω]
    {f : α → Ω → ℝ} (hf : ∀ a, Measurable (f a)) (s : Finset α) :
    ∀ h : s.Nonempty, Measurable fun ω ↦ s.sup' h (fun a ↦ f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a t _ ih =>
    intro _
    by_cases ht : t.Nonempty
    · have heq : (fun ω ↦ (insert a t).sup' (Finset.insert_nonempty a t) (fun x ↦ f x ω)) =
          fun ω ↦ f a ω ⊔ t.sup' ht (fun x ↦ f x ω) := by ext ω; exact Finset.sup'_insert ht _
      rw [heq]; exact (hf a).max (ih ht)
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have heq : (fun ω ↦ (insert a t).sup' (Finset.insert_nonempty a t) (fun x ↦ f x ω)) =
          f a := by ext ω; simp [hte]
      rw [heq]; exact hf a

/-- Point-to-point LPP `ω ↦ zPointToPointLPP p q (W · ω)` is Borel measurable whenever each
site weight `W r` is Borel measurable. -/
@[fun_prop]
theorem measurable_zPointToPointLPP {Ω : Type*} [MeasurableSpace Ω] (p q : ℤ × ℤ)
    {W : ℤ × ℤ → Ω → ℝ} (hW : ∀ r, Measurable (W r)) :
    Measurable fun ω ↦ zPointToPointLPP p q (W · ω) := by
  by_cases h : p.1 ≤ q.1 ∧ p.2 ≤ q.2
  · simp_rw [zPointToPointLPP_of_le h.1 h.2]
    exact measurable_finset_sup' (measurable_zPathWeight hW) (zUpRightPaths p q)
      (zUpRightPaths_nonempty_iff.mpr h)
  · simp_rw [zPointToPointLPP_of_not_le h]; exact measurable_const

/-- Point-to-point LPP `ω ↦ zPointToPointLPP p q (W · ω)` is `P`-almost everywhere measurable
whenever each site weight `W r` is `P`-almost everywhere measurable. -/
theorem aemeasurable_zPointToPointLPP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p q : ℤ × ℤ) {W : ℤ × ℤ → Ω → ℝ} (hW : ∀ r, AEMeasurable (W r) P) :
    AEMeasurable (fun ω ↦ zPointToPointLPP p q (W · ω)) P := by
  by_cases h : p.1 ≤ q.1 ∧ p.2 ≤ q.2
  · let box : Finset (ℤ × ℤ) := Finset.Icc p.1 q.1 ×ˢ Finset.Icc p.2 q.2
    let φ : (↥box → ℝ) → ℝ := fun x ↦
      zPointToPointLPP p q (fun r ↦ if hr : r ∈ box then x ⟨r, hr⟩ else 0)
    have hφ : Measurable φ := measurable_zPointToPointLPP p q fun r ↦ by
      by_cases hr : r ∈ box
      · simp only [hr, ↓reduceDIte]; exact measurable_pi_apply (⟨r, hr⟩ : ↥box)
      · simp only [hr, ↓reduceDIte]; exact measurable_const
    have heq : (fun ω ↦ zPointToPointLPP p q (W · ω)) = φ ∘ fun ω (r : ↥box) ↦ W r.1 ω := by
      ext ω; refine zPointToPointLPP_congr_on fun r h1 h2 h3 h4 ↦ ?_
      have hr : r ∈ box := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩
      simp [hr]
    rw [heq]; exact hφ.comp_aemeasurable (AEMeasurable.of_eval fun r ↦ hW r.1)
  · simp_rw [zPointToPointLPP_of_not_le h]; exact aemeasurable_const

/-- Lattice translation invariance of point-to-point LPP: shifting both endpoints by `v : ℤ × ℤ`
is equivalent to evaluating in the shifted weight environment `u ↦ w (u + v)`. -/
theorem zPointToPointLPP_add_shift (p q v : ℤ × ℤ) (w : ℤ × ℤ → ℝ) :
    zPointToPointLPP (p + v) (q + v) w = zPointToPointLPP p q (fun u ↦ w (u + v)) := by
  by_cases h : p.1 ≤ q.1 ∧ p.2 ≤ q.2
  · have hv : (p + v).1 ≤ (q + v).1 ∧ (p + v).2 ≤ (q + v).2 := by
      simpa [Prod.fst_add, Prod.snd_add] using h
    refine le_antisymm ?_ ?_
    · obtain ⟨π, hπ, heq⟩ := exists_isZUpRightPath_zPointToPointLPP_eq hv.1 hv.2 w
      rw [heq]
      have hback : IsZUpRightPath p q (π.map (· + (-v))) := by
        simpa [add_neg_cancel_right] using hπ.map_add_shift (v := -v)
      have hwt : zPathWeight w π = zPathWeight (fun u ↦ w (u + v)) (π.map (· + (-v))) := by
        rw [zPathWeight_map]; exact zPathWeight_congr_on fun r _ ↦ by simp [add_assoc]
      rw [hwt]; exact zPathWeight_le_zPointToPointLPP hback _
    · obtain ⟨π, hπ, heq⟩ := exists_isZUpRightPath_zPointToPointLPP_eq h.1 h.2 (fun u ↦ w (u + v))
      rw [heq]
      simpa [zPathWeight_map, Function.comp_def] using
        zPathWeight_le_zPointToPointLPP (hπ.map_add_shift (v := v)) w
  · have hv : ¬ ((p + v).1 ≤ (q + v).1 ∧ (p + v).2 ≤ (q + v).2) := by
      simpa [Prod.fst_add, Prod.snd_add] using h
    rw [zPointToPointLPP_of_not_le hv, zPointToPointLPP_of_not_le h]

end LatticePaths

/-! ### Lattice Symmetries and Symmetrized Square LPP Models -/

section SymmetrizedModels

/-- Identity symmetry `T_{\boxvoid}` on `ℤ × ℤ`. -/
def symVoid : ℤ × ℤ → ℤ × ℤ := id

/-- Definitional unfolding of `symVoid`. -/
theorem symVoid_def : symVoid = (id : ℤ × ℤ → ℤ × ℤ) := by rfl

@[simp, grind =]
theorem symVoid_apply (p : ℤ × ℤ) : symVoid p = p := by rfl

/-- Reflection across the positive diagonal `y = x`, mapping lower-triangle sites into
`p.1 ≤ p.2`. -/
def symSlash (p : ℤ × ℤ) : ℤ × ℤ := if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Definitional unfolding of `symSlash`. -/
theorem symSlash_def (p : ℤ × ℤ) : symSlash p = if p.1 ≤ p.2 then p else (p.2, p.1) := by rfl

@[grind =]
theorem symSlash_apply (p : ℤ × ℤ) : symSlash p = if p.1 ≤ p.2 then p else (p.2, p.1) := by rfl

@[simp]
theorem symSlash_of_le {p : ℤ × ℤ} (h : p.1 ≤ p.2) : symSlash p = p := by
  simp [symSlash_apply, h]

theorem symSlash_fst_le_snd (p : ℤ × ℤ) : (symSlash p).1 ≤ (symSlash p).2 := by
  rw [symSlash_apply]; split_ifs <;> omega

@[simp]
theorem symSlash_idem (p : ℤ × ℤ) : symSlash (symSlash p) = symSlash p :=
  symSlash_of_le (symSlash_fst_le_snd p)

/-- Reflection across the anti-diagonal `y = -x`, mapping `p.1 + p.2 > 0` into `p.1 + p.2 ≤ 0`. -/
def symBackslash (p : ℤ × ℤ) : ℤ × ℤ := if p.1 + p.2 ≤ 0 then p else (-p.2, -p.1)

/-- Definitional unfolding of `symBackslash`. -/
theorem symBackslash_def (p : ℤ × ℤ) :
    symBackslash p = if p.1 + p.2 ≤ 0 then p else (-p.2, -p.1) := by rfl

@[grind =]
theorem symBackslash_apply (p : ℤ × ℤ) :
    symBackslash p = if p.1 + p.2 ≤ 0 then p else (-p.2, -p.1) := by rfl

@[simp]
theorem symBackslash_of_add_nonpos {p : ℤ × ℤ} (h : p.1 + p.2 ≤ 0) : symBackslash p = p := by
  simp [symBackslash_apply, h]

theorem symBackslash_of_add_nonneg {p : ℤ × ℤ} (h : 0 ≤ p.1 + p.2) :
    symBackslash p = (-p.2, -p.1) := by
  rw [symBackslash_apply]; split_ifs with hle <;> [ext <;> omega; rfl]

theorem symBackslash_sum_nonpos (p : ℤ × ℤ) : (symBackslash p).1 + (symBackslash p).2 ≤ 0 := by
  rw [symBackslash_apply]; split_ifs <;> omega

@[simp]
theorem symBackslash_idem (p : ℤ × ℤ) : symBackslash (symBackslash p) = symBackslash p :=
  symBackslash_of_add_nonpos (symBackslash_sum_nonpos p)

/-- Point-to-point LPP `G^{\boxvoid}(N)` on the square `[0, N] × [0, N]`. -/
def lppVoid (N : ℕ) (w : ℤ × ℤ → ℝ) : ℝ := zPointToPointLPP (0, 0) (N, N) (w ∘ symVoid)

/-- Definitional unfolding of `lppVoid`. -/
theorem lppVoid_def (N : ℕ) (w : ℤ × ℤ → ℝ) :
    lppVoid N w = zPointToPointLPP (0, 0) (N, N) (w ∘ symVoid) := by rfl

theorem lppVoid_eq (N : ℕ) (w : ℤ × ℤ → ℝ) : lppVoid N w = zPointToPointLPP (0, 0) (N, N) w := by
  simp only [lppVoid_def, symVoid_def, Function.comp_id]

@[simp]
theorem lppVoid_zero (w : ℤ × ℤ → ℝ) : lppVoid 0 w = w (0, 0) := by simp [lppVoid_def]

@[fun_prop]
theorem measurable_lppVoid {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {W : ℤ × ℤ → Ω → ℝ} (hW : ∀ r, Measurable (W r)) : Measurable fun ω ↦ lppVoid N (W · ω) :=
  measurable_zPointToPointLPP (0, 0) (N, N) fun r ↦ hW (symVoid r)

/-- Half-space diagonal-symmetrized LPP `G^{\boxslash}(N)` on `[0, N] × [0, N]`. -/
def lppSlash (N : ℕ) (w : ℤ × ℤ → ℝ) : ℝ := zPointToPointLPP (0, 0) (N, N) (w ∘ symSlash)

/-- Definitional unfolding of `lppSlash`. -/
theorem lppSlash_def (N : ℕ) (w : ℤ × ℤ → ℝ) :
    lppSlash N w = zPointToPointLPP (0, 0) (N, N) (w ∘ symSlash) := by rfl

@[simp]
theorem lppSlash_zero (w : ℤ × ℤ → ℝ) : lppSlash 0 w = w (0, 0) := by simp [lppSlash_def]

@[fun_prop]
theorem measurable_lppSlash {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {W : ℤ × ℤ → Ω → ℝ} (hW : ∀ r, Measurable (W r)) : Measurable fun ω ↦ lppSlash N (W · ω) :=
  measurable_zPointToPointLPP (0, 0) (N, N) fun r ↦ hW (symSlash r)

/-- Anti-diagonal-symmetrized LPP `G^{\boxbackslash}(N)` on `[-N, 0] × [0, N]`. -/
def lppBackslash (N : ℕ) (w : ℤ × ℤ → ℝ) : ℝ :=
  zPointToPointLPP (-(N : ℤ), 0) (0, N) (w ∘ symBackslash)

/-- Definitional unfolding of `lppBackslash`. -/
theorem lppBackslash_def (N : ℕ) (w : ℤ × ℤ → ℝ) :
    lppBackslash N w = zPointToPointLPP (-(N : ℤ), 0) (0, N) (w ∘ symBackslash) := by rfl

@[simp]
theorem lppBackslash_zero (w : ℤ × ℤ → ℝ) : lppBackslash 0 w = w (0, 0) := by
  simp [lppBackslash_def]

@[fun_prop]
theorem measurable_lppBackslash {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {W : ℤ × ℤ → Ω → ℝ} (hW : ∀ r, Measurable (W r)) :
    Measurable fun ω ↦ lppBackslash N (W · ω) :=
  measurable_zPointToPointLPP (-(N : ℤ), 0) (0, N) fun r ↦ hW (symBackslash r)

end SymmetrizedModels

/-! ### Finite-`N` Couplings and Line 98 Erratum Analysis -/

section FiniteNCouplings

private lemma isZUpRightPath_map_symSlash {p q : ℤ × ℤ} {π : List (ℤ × ℤ)}
    (hπ : IsZUpRightPath p q π) (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2) :
    IsZUpRightPath p q (π.map symSlash) := by
  refine ⟨by rw [List.head?_map, hπ.1]; simp only [Option.map_some, symSlash_of_le hp],
    by rw [List.getLast?_map, hπ.2.1]; simp only [Option.map_some, symSlash_of_le hq], ?_⟩
  rw [List.isChain_map]
  refine hπ.2.2.imp fun u v h ↦ ?_
  rcases h with rfl | rfl
  · by_cases h1 : u.1 + 1 ≤ u.2
    · left; simp [h1, show u.1 ≤ u.2 by omega]
    · right; by_cases h2 : u.1 ≤ u.2
      · simp only [symSlash_apply, h1, h2, ↓reduceIte, Prod.mk.injEq]; omega
      · simp only [symSlash_apply, h1, h2, ↓reduceIte]
  · by_cases h1 : u.1 ≤ u.2
    · right; simp [h1, show u.1 ≤ u.2 + 1 by omega]
    · left; by_cases h2 : u.1 ≤ u.2 + 1
      · simp only [symSlash_apply, h1, h2, ↓reduceIte, Prod.mk.injEq]; omega
      · simp only [symSlash_apply, h1, h2, ↓reduceIte]

/-- The set of directed up/right paths from `(0, 0)` to `(N, N)` staying in the upper triangle
`p.1 ≤ p.2` is always nonempty. -/
theorem zUpperTrianglePaths_nonempty (N : ℕ) :
    ((zUpRightPaths (0, 0) (N, N)).filter fun π ↦ ∀ p ∈ π, p.1 ≤ p.2).Nonempty := by
  obtain ⟨π, hπ⟩ := (zUpRightPaths_nonempty_iff (p := (0, 0)) (q := (N, N))).mpr
    ⟨by omega, by omega⟩
  refine ⟨π.map symSlash, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact mem_zUpRightPaths.mpr
      (isZUpRightPath_map_symSlash (mem_zUpRightPaths.mp hπ) le_rfl le_rfl)
  · intro r hr; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr; exact symSlash_fst_le_snd u

/-- Characterization of `lppSlash N w` as the supremum of `zPathWeight w π` over directed
up/right paths `π : (0, 0) ↗ (N, N)` lying entirely in the upper triangle `p.1 ≤ p.2`. -/
theorem lppSlash_eq_sup_upperTriangle (N : ℕ) (w : ℤ × ℤ → ℝ) :
    lppSlash N w =
      ((zUpRightPaths (0, 0) (N, N)).filter fun π ↦ ∀ p ∈ π, p.1 ≤ p.2).sup'
        (zUpperTrianglePaths_nonempty N) (zPathWeight w) := by
  rw [lppSlash_def, zPointToPointLPP_of_le (by omega) (by omega)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun π hπ ↦ ?_
    have hmap : π.map symSlash ∈
        (zUpRightPaths (0, 0) (N, N)).filter fun σ ↦ ∀ p ∈ σ, p.1 ≤ p.2 := by
      refine Finset.mem_filter.mpr ⟨mem_zUpRightPaths.mpr
        (isZUpRightPath_map_symSlash (mem_zUpRightPaths.mp hπ) le_rfl le_rfl), ?_⟩
      intro r hr; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr; exact symSlash_fst_le_snd u
    rw [← zPathWeight_map w symSlash π]; exact Finset.le_sup' (zPathWeight w) hmap
  · refine Finset.sup'_le _ _ fun π hπ ↦ ?_
    rw [Finset.mem_filter] at hπ
    have hw : zPathWeight w π = zPathWeight (w ∘ symSlash) π :=
      zPathWeight_congr_on fun p hp ↦ by simp only [Function.comp_apply, symSlash_of_le (hπ.2 p hp)]
    rw [hw]; exact Finset.le_sup' (zPathWeight (w ∘ symSlash)) hπ.1

/-- Finite-`N` diagonal coupling: `lppSlash N w ≤ lppVoid N w` for every `N : ℕ` and every
weight environment `w : ℤ × ℤ → ℝ`. -/
theorem lppSlash_le_lppVoid (N : ℕ) (w : ℤ × ℤ → ℝ) : lppSlash N w ≤ lppVoid N w := by
  rw [lppSlash_eq_sup_upperTriangle, lppVoid_eq, zPointToPointLPP_of_le (by omega) (by omega)]
  exact Finset.sup'_le _ _ fun _ hπ ↦ Finset.le_sup' _ (Finset.filter_subset _ _ hπ)

private def zAntiDiagRef (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, -p.1)

private lemma isZUpRightPath_reverse_antiDiagRef {p q : ℤ × ℤ} {π : List (ℤ × ℤ)}
    (hπ : IsZUpRightPath p q π) :
    IsZUpRightPath (zAntiDiagRef q) (zAntiDiagRef p) (π.reverse.map zAntiDiagRef) := by
  refine ⟨by rw [List.head?_map, List.head?_reverse, hπ.2.1]; rfl,
    by rw [List.getLast?_map, List.getLast?_reverse, hπ.1]; rfl, ?_⟩
  rw [List.isChain_map, List.isChain_reverse]
  exact hπ.2.2.imp fun u v h ↦ by
    rcases h with rfl | rfl <;> [right; left] <;> ext <;> simp [zAntiDiagRef]

private lemma exists_split_antiDiag_of_isZUpRightPath :
    ∀ {π : List (ℤ × ℤ)} {p q : ℤ × ℤ}, IsZUpRightPath p q π →
      p.1 + p.2 ≤ 0 → 0 ≤ q.1 + q.2 →
      ∃ (k : ℤ) (π₁ π₂ : List (ℤ × ℤ)),
        π = π₁ ++ (-k, k) :: π₂ ∧
        (∀ u ∈ π₁, u.1 + u.2 < 0) ∧ (∀ v ∈ π₂, 0 < v.1 + v.2) ∧
        IsZUpRightPath p (-k, k) (π₁ ++ [(-k, k)]) ∧ IsZUpRightPath (-k, k) q ((-k, k) :: π₂)
  | [], _, _, hπ, _, _ => (isZUpRightPath_nil _ _ hπ).elim
  | [a], p, q, hπ, hp, hq => by
    rw [isZUpRightPath_singleton] at hπ; rcases hπ with ⟨rfl, rfl⟩
    have hpk : a = (-a.2, a.2) := by ext <;> omega
    refine ⟨a.2, [], [], ?_, by simp, by simp, ?_, ?_⟩ <;> [rw [← hpk]; rw [← hpk]; rw [← hpk]] <;>
      simp
  | a :: b :: l, p, q, hπ, hp, hq => by
    rw [isZUpRightPath_iff, List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.isChain_cons_cons] at hπ
    rcases hπ with ⟨hhead, hlast, hstep, hchain⟩; subst a
    have hb : IsZUpRightPath b q (b :: l) := ⟨rfl, hlast, hchain⟩
    by_cases hp0 : p.1 + p.2 = 0
    · have hpk : p = (-p.2, p.2) := by ext <;> omega
      refine ⟨p.2, [], b :: l, ?_, by simp, ?_, ?_, ?_⟩
      · rw [← hpk]; rfl
      · intro v hv
        have hvle := hb.le_of_mem hv
        have hbpos : 0 < b.1 + b.2 := by rcases hstep with rfl | rfl <;> omega
        omega
      · rw [← hpk]; simp
      · rw [← hpk]; exact ⟨rfl, hlast, List.isChain_cons_cons.mpr ⟨hstep, hchain⟩⟩
    · have hb_nonpos : b.1 + b.2 ≤ 0 := by rcases hstep with rfl | rfl <;> omega
      obtain ⟨k, π₁', π₂, heq, hlt, hgt, hleft, hright⟩ :=
        exists_split_antiDiag_of_isZUpRightPath hb hb_nonpos hq
      refine ⟨k, p :: π₁', π₂, by rw [List.cons_append, ← heq], ?_, hgt, ?_, hright⟩
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hu' <;> [omega; exact hlt u hu']
      · rw [List.cons_append]
        refine ⟨rfl, ?_, ?_⟩
        · rw [List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (by simp))]
          exact hleft.2.1
        · cases π₁' with
          | nil =>
            have hbk : b = (-k, k) := by simpa using hleft.1.symm
            subst hbk; exact List.isChain_cons_cons.mpr ⟨hstep, List.isChain_singleton _⟩
          | cons c l' =>
            have hcb : c = b := by simpa using hleft.1
            subst hcb; exact List.isChain_cons_cons.mpr ⟨hstep, hleft.2.2⟩

/-- Exact anti-diagonal decomposition of `lppBackslash N w`:
`lppBackslash N w = sup_{0 ≤ k ≤ N} (2 * zPointToPointLPP (-N, 0) (-k, k) w - w (-k, k))`. -/
theorem lppBackslash_eq_sup_antiDiag (N : ℕ) (w : ℤ × ℤ → ℝ) :
    lppBackslash N w =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        (fun k : ℕ ↦
          2 * zPointToPointLPP (-(N : ℤ), 0) (-(k : ℤ), (k : ℤ)) w - w (-(k : ℤ), (k : ℤ))) := by
  rw [lppBackslash_def, zPointToPointLPP_of_le (by omega) (by omega)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun π hπ ↦ ?_
    obtain ⟨k, π₁, π₂, rfl, hlt, hgt, hleft, hright⟩ :=
      exists_split_antiDiag_of_isZUpRightPath (mem_zUpRightPaths.mp hπ) (by omega) (by omega)
    have hkle := hleft.le
    have hk_mem : k.toNat ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkle.2
    have hkk_sum : (-k, k).1 + (-k, k).2 ≤ 0 := by simp
    have hw_left : zPathWeight (w ∘ symBackslash) (π₁ ++ [(-k, k)]) =
        zPathWeight w (π₁ ++ [(-k, k)]) :=
      zPathWeight_congr_on fun u hu ↦ by
        rcases List.mem_append.mp hu with hu1 | hu2
        · simp only [Function.comp_apply, symBackslash_of_add_nonpos (hlt u hu1).le]
        · rw [List.mem_singleton] at hu2; subst hu2
          simp only [Function.comp_apply, symBackslash_of_add_nonpos hkk_sum]
    have hrev : IsZUpRightPath (-(N : ℤ), 0) (-k, k)
        (((-k, k) :: π₂).reverse.map zAntiDiagRef) := by
      simpa [zAntiDiagRef] using isZUpRightPath_reverse_antiDiagRef hright
    have hw_right : zPathWeight (w ∘ symBackslash) ((-k, k) :: π₂) =
        zPathWeight w (((-k, k) :: π₂).reverse.map zAntiDiagRef) := by
      rw [← zPathWeight_reverse, zPathWeight_map]
      refine zPathWeight_congr_on fun v hv ↦ ?_
      rcases List.mem_cons.mp (List.mem_reverse.mp hv) with rfl | hv2
      · simp only [Function.comp_apply, zAntiDiagRef, symBackslash_of_add_nonpos hkk_sum, neg_neg]
      · simp only [Function.comp_apply, zAntiDiagRef, symBackslash_of_add_nonneg (hgt v hv2).le]
    have hdecomp : zPathWeight (w ∘ symBackslash) (π₁ ++ (-k, k) :: π₂) =
        zPathWeight w (π₁ ++ [(-k, k)]) +
          zPathWeight w (((-k, k) :: π₂).reverse.map zAntiDiagRef) - w (-k, k) := by
      rw [← hw_left, ← hw_right]
      simp only [zPathWeight_append, zPathWeight_cons, zPathWeight_nil, add_zero,
        Function.comp_apply, symBackslash_of_add_nonpos hkk_sum]
      ring
    have hsup := Finset.le_sup'
      (fun m : ℕ ↦ 2 * zPointToPointLPP (-(N : ℤ), 0) (-(m : ℤ), (m : ℤ)) w -
        w (-(m : ℤ), (m : ℤ))) hk_mem
    simp only [hk_cast] at hsup
    linarith [hdecomp, zPathWeight_le_zPointToPointLPP hleft w,
      zPathWeight_le_zPointToPointLPP hrev w, hsup]
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    obtain ⟨π₀, hπ₀, hmax⟩ := exists_isZUpRightPath_zPointToPointLPP_eq
      (p := (-(N : ℤ), 0)) (q := (-(k : ℤ), (k : ℤ))) (by omega) (by omega) w
    rw [hmax]
    have hlast : π₀.getLast hπ₀.ne_nil = (-(k : ℤ), (k : ℤ)) :=
      Option.some.inj ((List.getLast?_eq_some_getLast hπ₀.ne_nil).symm.trans hπ₀.2.1)
    have hdrop : π₀.dropLast ++ [(-(k : ℤ), (k : ℤ))] = π₀ :=
      hlast ▸ List.dropLast_append_getLast hπ₀.ne_nil
    have hrev_full : IsZUpRightPath (-(k : ℤ), (k : ℤ)) (0, (N : ℤ))
        (π₀.reverse.map zAntiDiagRef) := by
      simpa [zAntiDiagRef] using isZUpRightPath_reverse_antiDiagRef hπ₀
    have hrev_split : π₀.reverse.map zAntiDiagRef =
        (-(k : ℤ), (k : ℤ)) :: (π₀.dropLast.reverse.map zAntiDiagRef) := by
      have hrev_eq : π₀.reverse = (-(k : ℤ), (k : ℤ)) :: π₀.dropLast.reverse := by
        calc π₀.reverse = (π₀.dropLast ++ [(-(k : ℤ), (k : ℤ))]).reverse := by rw [hdrop]
          _ = (-(k : ℤ), (k : ℤ)) :: π₀.dropLast.reverse := by simp
      rw [hrev_eq, List.map_cons]; simp [zAntiDiagRef]
    rw [hrev_split] at hrev_full
    have hπ₀' : IsZUpRightPath (-(N : ℤ), 0) (-(k : ℤ), (k : ℤ))
        (π₀.dropLast ++ [(-(k : ℤ), (k : ℤ))]) := by rwa [hdrop]
    have hfull_path := IsZUpRightPath.append_of_getLast hπ₀' hrev_full
    have hw_left : zPathWeight (w ∘ symBackslash) π₀ = zPathWeight w π₀ :=
      zPathWeight_congr_on fun u hu ↦ by
        have hle := hπ₀.le_of_mem hu
        simp only [Function.comp_apply, symBackslash_of_add_nonpos (by omega : u.1 + u.2 ≤ 0)]
    have hdrop_sum_lt : ∀ u ∈ π₀.dropLast, u.1 + u.2 < 0 := fun u hu ↦ by
      have hpair := hπ₀.pairwise_sum_lt; rw [← hdrop, List.pairwise_append] at hpair
      have hrel := hpair.2.2 u hu (-(k : ℤ), (k : ℤ)) List.mem_cons_self; omega
    have hw_right : zPathWeight (w ∘ symBackslash) (π₀.dropLast.reverse.map zAntiDiagRef) =
        zPathWeight w π₀.dropLast := by
      rw [zPathWeight_map]
      refine (zPathWeight_congr_on fun u hu ↦ ?_).trans (zPathWeight_reverse w π₀.dropLast)
      have hlt := hdrop_sum_lt u (List.mem_reverse.mp hu)
      have hpos : 0 ≤ (zAntiDiagRef u).1 + (zAntiDiagRef u).2 := by
        simp only [zAntiDiagRef]; omega
      simp only [Function.comp_apply, symBackslash_of_add_nonneg hpos]; simp [zAntiDiagRef]
    have hdrop_weight : zPathWeight w π₀.dropLast + w (-(k : ℤ), (k : ℤ)) = zPathWeight w π₀ := by
      rw [← hdrop]; simp
    have htotal : zPathWeight (w ∘ symBackslash)
        (π₀.dropLast ++ (-(k : ℤ), (k : ℤ)) :: (π₀.dropLast.reverse.map zAntiDiagRef)) =
        2 * zPathWeight w π₀ - w (-(k : ℤ), (k : ℤ)) := by
      calc zPathWeight (w ∘ symBackslash)
            (π₀.dropLast ++ (-(k : ℤ), (k : ℤ)) :: (π₀.dropLast.reverse.map zAntiDiagRef))
          = zPathWeight (w ∘ symBackslash) (π₀.dropLast ++ [(-(k : ℤ), (k : ℤ))]) +
              zPathWeight (w ∘ symBackslash) (π₀.dropLast.reverse.map zAntiDiagRef) := by
              simp [zPathWeight_append, zPathWeight_cons]; ring
        _ = zPathWeight w π₀ + zPathWeight w π₀.dropLast := by rw [hdrop, hw_left, hw_right]
        _ = 2 * zPathWeight w π₀ - w (-(k : ℤ), (k : ℤ)) := by linarith
    rw [← htotal]
    exact Finset.le_sup' (zPathWeight (w ∘ symBackslash)) (mem_zUpRightPaths.mpr hfull_path)

/-- Shifting `lppVoid M` to `[-2 M, -M] × [0, M]` yields `zPointToPointLPP (-2 M, 0) (-M, M)`. -/
theorem zPointToPointLPP_antiDiag_midpoint_eq_lppVoid (M : ℕ) (w : ℤ × ℤ → ℝ) :
    zPointToPointLPP (-(↑(2 * M) : ℤ), 0) (-(M : ℤ), (M : ℤ)) w =
      lppVoid M (fun p ↦ w (p.1 - 2 * M, p.2)) := by
  have h1 : (-(↑(2 * M) : ℤ), (0 : ℤ)) = (0, 0) + (-(2 * (M : ℤ)), 0) :=
    Prod.ext (by simp [Nat.cast_mul]) (by simp)
  have h2 : (-(M : ℤ), (M : ℤ)) = ((M : ℤ), (M : ℤ)) + (-(2 * (M : ℤ)), 0) :=
    Prod.ext (by simp; omega) (by simp)
  rw [h1, h2, zPointToPointLPP_add_shift, lppVoid_eq]
  refine zPointToPointLPP_congr_on fun r _ _ _ _ ↦ ?_
  congr 1; ext <;> simp [sub_eq_add_neg]

/-- Sharp finite-`N` anti-diagonal coupling (`N = 2 M`): subtracting `(1 / 2) * w (-M, M)` repairs
the line 98 comparison unconditionally for all real environments `w : ℤ × ℤ → ℝ`. -/
theorem lppVoid_shifted_sub_half_diag_le_half_lppBackslash (M : ℕ) (w : ℤ × ℤ → ℝ) :
    lppVoid M (fun p ↦ w (p.1 - 2 * M, p.2)) - (1 / 2) * w (-(M : ℤ), (M : ℤ)) ≤
      (1 / 2) * lppBackslash (2 * M) w := by
  rw [lppBackslash_eq_sup_antiDiag]
  have hsup := Finset.le_sup'
    (fun k : ℕ ↦ 2 * zPointToPointLPP (-(↑(2 * M) : ℤ), 0) (-(k : ℤ), (k : ℤ)) w -
      w (-(k : ℤ), (k : ℤ))) (Finset.mem_range.mpr (by omega : M < 2 * M + 1))
  rw [zPointToPointLPP_antiDiag_midpoint_eq_lppVoid] at hsup; linarith

/-- Whenever `w (-M, M) ≤ 0`, shifted `lppVoid M` is at most `(1 / 2) * lppBackslash (2 * M) w`. -/
theorem lppVoid_shifted_le_half_lppBackslash_of_diag_nonpos (M : ℕ) {w : ℤ × ℤ → ℝ}
    (hdiag : w (-(M : ℤ), (M : ℤ)) ≤ 0) :
    lppVoid M (fun p ↦ w (p.1 - 2 * M, p.2)) ≤ (1 / 2) * lppBackslash (2 * M) w := by
  linarith [lppVoid_shifted_sub_half_diag_le_half_lppBackslash M w, hdiag]

private lemma zPathWeight_indicator_zero_of_notMem {c : ℝ} (p₀ : ℤ × ℤ) {l : List (ℤ × ℤ)}
    (hl : p₀ ∉ l) : zPathWeight (fun r ↦ if r = p₀ then c else 0) l = 0 :=
  (zPathWeight_congr_on (w₂ := fun _ ↦ 0) fun r hr ↦ by
    simp [show r ≠ p₀ from fun heq ↦ hl (heq ▸ hr)]).trans (by simp [zPathWeight_def])

private lemma zPointToPointLPP_singleton_indicator_le {c : ℝ} (hc : 0 ≤ c) (p₀ p q : ℤ × ℤ) :
    zPointToPointLPP p q (fun r ↦ if r = p₀ then c else 0) ≤ c := by
  by_cases h : p.1 ≤ q.1 ∧ p.2 ≤ q.2
  · obtain ⟨π, hπ, heq⟩ := exists_isZUpRightPath_zPointToPointLPP_eq h.1 h.2
      (fun r ↦ if r = p₀ then c else 0)
    rw [heq]
    by_cases hmem : p₀ ∈ π
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      have hnd := List.nodup_append.mp hπ.nodup
      have h1 : p₀ ∉ l₁ := fun hl₁ ↦ hnd.2.2 p₀ hl₁ p₀ List.mem_cons_self rfl
      have h2 : p₀ ∉ l₂ := (List.nodup_cons.mp hnd.2.1).1
      simp [zPathWeight_append, zPathWeight_cons, zPathWeight_indicator_zero_of_notMem p₀ h1,
        zPathWeight_indicator_zero_of_notMem p₀ h2]
    · linarith [zPathWeight_indicator_zero_of_notMem (c := c) p₀ hmem]
  · rw [zPointToPointLPP_of_not_le h]; exact hc

private lemma zPointToPointLPP_zero (p q : ℤ × ℤ) : zPointToPointLPP p q (fun _ ↦ 0) = 0 := by
  by_cases h : p.1 ≤ q.1 ∧ p.2 ≤ q.2
  · obtain ⟨_, _, heq⟩ := exists_isZUpRightPath_zPointToPointLPP_eq h.1 h.2 (fun _ ↦ 0)
    rw [heq]; simp [zPathWeight_def]
  · exact zPointToPointLPP_of_not_le h _

private lemma zPointToPointLPP_singleton_indicator_eq_zero {c : ℝ} (p₀ p q : ℤ × ℤ)
    (hout : ¬ (p.1 ≤ p₀.1 ∧ p₀.1 ≤ q.1 ∧ p.2 ≤ p₀.2 ∧ p₀.2 ≤ q.2)) :
    zPointToPointLPP p q (fun r ↦ if r = p₀ then c else 0) = 0 :=
  (zPointToPointLPP_congr_on fun r h1 h2 h3 h4 ↦ by
    simp [show r ≠ p₀ from fun heq ↦ hout (heq ▸ ⟨h1, h2, h3, h4⟩)]).trans
    (zPointToPointLPP_zero p q)

/-- Explicit nonnegative integer-valued witness at `M = 1` (`N = 2`, `w (-1, 1) = 2`, `0`
elsewhere) showing `(1 / 2) * lppBackslash 2 w < zPointToPointLPP (-2, 0) (-1, 1) w`. -/
theorem half_lppBackslash_lt_witness :
    let w : ℤ × ℤ → ℝ := fun r ↦ ((if r = (-1, 1) then 2 else 0 : ℕ) : ℝ)
    (∀ r, 0 ≤ w r) ∧
      (1 / 2) * lppBackslash 2 w < zPointToPointLPP (-2, 0) (-1, 1) w ∧
      (1 / 2) * lppBackslash 2 w < lppVoid 1 (fun p ↦ w (p.1 - 2, p.2)) := by
  intro w
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ by positivity
  have hw_eq : w = fun r ↦ if r = (-1, 1) then (2 : ℝ) else 0 := by
    ext r; dsimp [w]; split_ifs <;> norm_num
  let w' : ℤ × ℤ → ℝ := fun r ↦ if r = (-1, 1) then 2 else 0
  have hLPP_mid : zPointToPointLPP (-2, 0) (-1, 1) w' = 2 := by
    refine le_antisymm
      (zPointToPointLPP_singleton_indicator_le (by norm_num) (-1, 1) (-2, 0) (-1, 1)) ?_
    have hpath : IsZUpRightPath (-2, 0) (-1, 1) [(-2, 0), (-1, 0), (-1, 1)] := by
      simp [isZUpRightPath_iff]
    simpa [w', zPathWeight_cons] using zPathWeight_le_zPointToPointLPP hpath w'
  have hBack : lppBackslash 2 w' = 2 := by
    rw [lppBackslash_eq_sup_antiDiag 2 w']; simp only [Nat.cast_ofNat]
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
    · rw [Finset.mem_range] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simp [w', zPointToPointLPP_singleton_indicator_eq_zero (c := 2) (-1, 1) (-2, 0) (0, 0)
          (by omega)]
      · simp only [Nat.cast_one]; change 2 * zPointToPointLPP (-2, 0) (-1, 1) w' - w' (-1, 1) ≤ 2
        rw [hLPP_mid]; simp [w']; norm_num
      · simp [w', zPointToPointLPP_singleton_indicator_eq_zero (c := 2) (-1, 1) (-2, 0) (-2, 2)
          (by omega)]
    · have h1 := Finset.le_sup' (fun k : ℕ ↦
        2 * zPointToPointLPP (-2, 0) (-(k : ℤ), (k : ℤ)) w' - w' (-(k : ℤ), (k : ℤ)))
        (Finset.mem_range.mpr (by omega : 1 < 2 + 1))
      simp only [Nat.cast_one] at h1
      have hw1 : w' (-1, 1) = 2 := by simp [w']
      rw [hLPP_mid, hw1] at h1; linarith
  have hlt : (1 / 2) * lppBackslash 2 w' < zPointToPointLPP (-2, 0) (-1, 1) w' := by
    rw [hBack, hLPP_mid]; norm_num
  have hshift := zPointToPointLPP_antiDiag_midpoint_eq_lppVoid 1 w
  simp only [Nat.cast_ofNat, Nat.cast_one, mul_one] at hshift
  exact ⟨hw_nn, hw_eq ▸ hlt, hshift ▸ hw_eq ▸ hlt⟩

/-- Disproof of the upper-bound direction of line 98 (`(1 / 2) * G^{\boxbackslash}(2 M) =
G^{\boxvoid}(M)`): even for nonnegative integer-valued weights, `(1 / 2) * lppBackslash (2 * M) w`
can be strictly smaller than `lppVoid M (fun p ↦ w (p.1 - 2 * M, p.2))`. -/
theorem not_forall_half_lppBackslash_eq_lppVoid_lt :
    ¬ ∀ (M : ℕ) (w : ℤ × ℤ → ℝ), (∀ p, 0 ≤ w p) →
      (1 / 2) * lppBackslash (2 * M) w = lppVoid M (fun p ↦ w (p.1 - 2 * M, p.2)) := by
  intro hall; obtain ⟨hw_nn, _, hlt⟩ := half_lppBackslash_lt_witness
  exact ((hall 1 _ hw_nn).symm.trans_lt (by simpa using hlt)).false

/-- Explicit nonnegative integer-valued witness vanishing identically on the anti-diagonal at
`M = 2` (`N = 4`, `w (-4, 3) = 2`, `0` elsewhere) showing
`zPointToPointLPP (-4, 0) (-2, 2) w = 0 < 2 = (1 / 2) * lppBackslash 4 w`. -/
theorem half_lppBackslash_gt_witness :
    let w : ℤ × ℤ → ℝ := fun r ↦ ((if r = (-4, 3) then 2 else 0 : ℕ) : ℝ)
    (∀ r, 0 ≤ w r) ∧ (∀ i : ℤ, w (-i, i) = 0) ∧
      zPointToPointLPP (-4, 0) (-2, 2) w < (1 / 2) * lppBackslash 4 w ∧
      lppVoid 2 (fun p ↦ w (p.1 - 4, p.2)) < (1 / 2) * lppBackslash 4 w := by
  intro w
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ by positivity
  let w' : ℤ × ℤ → ℝ := fun r ↦ if r = (-4, 3) then 2 else 0
  have hw_eq : w = w' := by ext r; dsimp [w, w']; split_ifs <;> norm_num
  have hw_diag : ∀ i : ℤ, w (-i, i) = 0 := fun i ↦ by
    have hne : (-i, i) ≠ (-4, 3) := by intro h; simp only [Prod.mk.injEq] at h; omega
    simp [w, hne]
  have hLPP_mid : zPointToPointLPP (-4, 0) (-2, 2) w' = 0 :=
    zPointToPointLPP_singleton_indicator_eq_zero (-4, 3) (-4, 0) (-2, 2) (by omega)
  have hLPP_3 : zPointToPointLPP (-4, 0) (-3, 3) w' = 2 := by
    refine le_antisymm
      (zPointToPointLPP_singleton_indicator_le (by norm_num) (-4, 3) (-4, 0) (-3, 3)) ?_
    have hpath : IsZUpRightPath (-4, 0) (-3, 3)
        [(-4, 0), (-4, 1), (-4, 2), (-4, 3), (-3, 3)] := by simp [isZUpRightPath_iff]
    simpa [w', zPathWeight_cons] using zPathWeight_le_zPointToPointLPP hpath w'
  have hBack_ge : 4 ≤ lppBackslash 4 w' := by
    rw [lppBackslash_eq_sup_antiDiag 4 w']; simp only [Nat.cast_ofNat]
    have h3 := Finset.le_sup' (fun k : ℕ ↦
      2 * zPointToPointLPP (-4, 0) (-(k : ℤ), (k : ℤ)) w' - w' (-(k : ℤ), (k : ℤ)))
      (Finset.mem_range.mpr (by omega : 3 < 4 + 1))
    simp only [Nat.cast_ofNat] at h3
    have hw3 : w' (-3, 3) = 0 := by simp [w']
    rw [hLPP_3, hw3] at h3; linarith
  have hgt : zPointToPointLPP (-4, 0) (-2, 2) w' < (1 / 2) * lppBackslash 4 w' := by
    rw [hLPP_mid]; linarith
  have hshift := zPointToPointLPP_antiDiag_midpoint_eq_lppVoid 2 w
  simp only [Nat.reduceMul, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] at hshift
  exact ⟨hw_nn, hw_diag, hw_eq ▸ hgt, hshift ▸ hw_eq ▸ hgt⟩

/-- Disproof of the lower-bound direction of line 98 (`(1 / 2) * G^{\boxbackslash}(2 M) =
G^{\boxvoid}(M)`): even for nonnegative integer-valued weights vanishing identically on the
anti-diagonal, `(1 / 2) * lppBackslash (2 * M) w` can be strictly larger than
`lppVoid M (fun p ↦ w (p.1 - 2 * M, p.2))`. -/
theorem not_forall_half_lppBackslash_eq_lppVoid_gt :
    ¬ ∀ (M : ℕ) (w : ℤ × ℤ → ℝ), (∀ p, 0 ≤ w p) → (∀ i : ℤ, w (-i, i) = 0) →
      (1 / 2) * lppBackslash (2 * M) w = lppVoid M (fun p ↦ w (p.1 - 2 * M, p.2)) := by
  intro hall; obtain ⟨hw_nn, hw_diag, _, hlt⟩ := half_lppBackslash_gt_witness
  exact ((hall 2 _ hw_nn hw_diag).trans_lt (by simpa using hlt)).false

end FiniteNCouplings

/-! ### Asymptotic Rescaled Limit Stochastic Comparisons -/

section AsymptoticComparisons

/-- **Asymptotic diagonal coupling (`L^{\boxvoid} ≥_{st} L^{\boxslash}`).** If the rescaled
fluctuations of `lppVoid N` and `lppSlash N` converge in distribution to Borel probability laws
`μ_void` and `μ_slash` with scaling `b > 0`, then `IsStochasticallyDominated μ_slash μ_void`. -/
theorem lpp_isStochasticallyDominated_slash_void
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℤ × ℤ → Ω → ℝ} {μ_void μ_slash : Measure ℝ}
    [IsProbabilityMeasure μ_void] [IsProbabilityMeasure μ_slash]
    {a b : ℝ} (hb : 0 < b)
    (hVoid : ∀ x : ℝ, Tendsto (fun N : ℕ ↦
      P.real {ω | (lppVoid N (W · ω) - a * N) / (b * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
      atTop (𝓝 (cdf μ_void x)))
    (hSlash : ∀ x : ℝ, Tendsto (fun N : ℕ ↦
      P.real {ω | (lppSlash N (W · ω) - a * N) / (b * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
      atTop (𝓝 (cdf μ_slash x))) :
    IsStochasticallyDominated μ_slash μ_void := by
  rw [isStochasticallyDominated_iff_cdf_le]; intro x
  refine le_of_tendsto_of_tendsto (hVoid x) (hSlash x)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
  have hden : 0 < b * (N : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_pos hb (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  exact (div_le_div_of_nonneg_right
    (sub_le_sub_right (lppSlash_le_lppVoid N (W · ω)) _) hden.le).trans hω

private lemma lppVoid_shifted_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℤ × ℤ → Ω → ℝ} {μ₀ : Measure ℝ}
    (hInd : iIndepFun W P) (hLaw : ∀ p : ℤ × ℤ, HasLaw (W p) μ₀ P) (M : ℕ) :
    P.map (fun ω ↦ lppVoid M (fun p ↦ W (p.1 - 2 * M, p.2) ω)) =
      P.map (fun ω ↦ lppVoid M (W · ω)) := by
  let box : Finset (ℤ × ℤ) := Finset.Icc 0 (M : ℤ) ×ˢ Finset.Icc 0 (M : ℤ)
  let φ : (↥box → ℝ) → ℝ := fun x ↦
    lppVoid M (fun r ↦ if hr : r ∈ box then x ⟨r, hr⟩ else 0)
  have hφ : Measurable φ := measurable_lppVoid M fun r ↦ by
    by_cases hr : r ∈ box
    · simp only [hr, ↓reduceDIte]; exact measurable_pi_apply (⟨r, hr⟩ : ↥box)
    · simp only [hr, ↓reduceDIte]; exact measurable_const
  have hmap_eq (f : ℤ × ℤ → ℤ × ℤ) (hf : Function.Injective (fun r : ↥box ↦ f r.1)) :
      P.map (fun ω ↦ lppVoid M (fun p ↦ W (f p) ω)) =
        (Measure.pi fun _ : ↥box ↦ μ₀).map φ := by
    have hAEM : ∀ r : ↥box, AEMeasurable (W (f r.1)) P := fun r ↦ (hLaw (f r.1)).aemeasurable
    have hpi : P.map (fun ω (r : ↥box) ↦ W (f r.1) ω) = Measure.pi (fun _ : ↥box ↦ μ₀) := by
      simpa only [funext fun r : ↥box ↦ (hLaw (f r.1)).map_eq] using
        (hInd.precomp hf).map_fun_eq_pi_map hAEM
    have heq : (fun ω ↦ lppVoid M (fun p ↦ W (f p) ω)) = φ ∘ fun ω (r : ↥box) ↦ W (f r.1) ω := by
      ext ω; simp_rw [lppVoid_eq]
      refine zPointToPointLPP_congr_on fun r h1 h2 h3 h4 ↦ ?_
      have hr : r ∈ box := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩
      simp [hr]
    rw [heq, ← hφ.aemeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval hAEM), hpi]
  have he_inj : Function.Injective (fun r : ↥box ↦ (r.1.1 - 2 * M, r.1.2)) := fun r₁ r₂ heq ↦ by
    simp only [Prod.mk.injEq] at heq
    exact Subtype.ext (Prod.ext (by omega) heq.2)
  exact (hmap_eq (fun p ↦ (p.1 - 2 * M, p.2)) he_inj).trans
    (hmap_eq id Subtype.val_injective).symm

private lemma tendsto_measureReal_abs_gt_atTop (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun M : ℕ ↦ μ.real {y : ℝ | R M < |y|}) atTop (𝓝 0) := by
  have hInter : (⋂ n : ℕ, {y : ℝ | (n : ℝ) < |y|}) = ∅ := by
    ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    exact ⟨_, (exists_nat_gt |y|).choose_spec.le⟩
  have hmeas : ∀ n : ℕ, NullMeasurableSet {y : ℝ | (n : ℝ) < |y|} μ := fun _ ↦
    (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
  have hanti : Antitone fun n : ℕ ↦ {y : ℝ | (n : ℝ) < |y|} := fun _ _ hmn y hy ↦ by
    change _ < |y| at hy ⊢; exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hy
  have htend : Tendsto (fun n : ℕ ↦ μ {y : ℝ | (n : ℝ) < |y|}) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
    rwa [hInter, measure_empty] at h
  have htend_real : Tendsto (fun n : ℕ ↦ μ.real {y : ℝ | (n : ℝ) < |y|}) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  rw [Metric.tendsto_atTop] at htend_real ⊢
  intro ε hε; obtain ⟨n, hn⟩ := htend_real ε hε
  have hbound : μ.real {y : ℝ | (n : ℝ) < |y|} < ε := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hn n le_rfl
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hR.eventually_ge_atTop (n : ℝ))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono fun y hy ↦ lt_of_le_of_lt (hM₀ M hM) hy).trans_lt hbound

/-- **Asymptotic anti-diagonal coupling (`L^{\boxbackslash} ≥_{st} 2^{2/3} L^{\boxvoid}`).** For any
i.i.d. real-valued environment `W` (without requiring zero diagonal weights or atomless laws), if
the rescaled fluctuations of `lppVoid N` and `lppBackslash N` converge in distribution to Borel
probability laws `μ_void` and `μ_backslash` with `b > 0`, then
`IsStochasticallyDominated (μ_void.map ((2 : ℝ) ^ ((2 : ℝ) / 3) * ·)) μ_backslash`. -/
theorem lpp_isStochasticallyDominated_two_two_thirds_void_backslash
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℤ × ℤ → Ω → ℝ} {μ₀ μ_void μ_backslash : Measure ℝ}
    [IsProbabilityMeasure μ_void] [IsProbabilityMeasure μ_backslash]
    (hInd : iIndepFun W P) (hLaw : ∀ p : ℤ × ℤ, HasLaw (W p) μ₀ P)
    {a b : ℝ} (hb : 0 < b)
    (hVoid : ∀ x : ℝ, Tendsto (fun N : ℕ ↦
      P.real {ω | (lppVoid N (W · ω) - a * N) / (b * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
      atTop (𝓝 (cdf μ_void x)))
    (hBackslash : ∀ x : ℝ, Tendsto (fun N : ℕ ↦
      P.real {ω | (lppBackslash N (W · ω) - a * N) / (b * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
      atTop (𝓝 (cdf μ_backslash x))) :
    IsStochasticallyDominated (μ_void.map ((2 : ℝ) ^ ((2 : ℝ) / 3) * ·)) μ_backslash := by
  let _ : IsProbabilityMeasure μ₀ := (hLaw (0, 0)).isProbabilityMeasure_iff.1 inferInstance
  let c : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  have hc_mul : c * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    calc c * (2 : ℝ) ^ ((1 : ℝ) / 3)
        = (2 : ℝ) ^ ((2 : ℝ) / 3 + (1 : ℝ) / 3) := (Real.rpow_add zero_lt_two _ _).symm
      _ = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ = 2 := Real.rpow_one 2
  rw [isStochasticallyDominated_iff_cdf_le]; intro x
  have hcdf_map : cdf (μ_void.map (c * ·)) x = cdf μ_void (x / c) := by
    rw [μ_void.cdf_map (c * ·) (measurable_const_mul c).aemeasurable x]
    have hpre : ((c * ·) ⁻¹' Iic x : Set ℝ) = Iic (x / c) := by
      ext y; simp only [mem_preimage, mem_Iic, le_div_iff₀' hc_pos]
    rw [hpre, cdf_eq_real]
  rw [hcdf_map]
  have h_eps : ∀ ε > 0, cdf μ_backslash x ≤ cdf μ_void (x / c + ε) := by
    intro ε hε
    let R : ℕ → ℝ := fun M ↦ c * ε * (b * ((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
    have hR : Tendsto R atTop atTop := by
      have hpow : Tendsto (fun M : ℕ ↦ ((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop := by
        refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp ?_
        simp_rw [Nat.cast_mul, Nat.cast_ofNat]
        exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
      simpa only [R, ← mul_assoc] using hpow.const_mul_atTop (by positivity : 0 < c * ε * b)
    have htail : Tendsto (fun M : ℕ ↦ P.real {ω | R M < |W (-(M : ℤ), (M : ℤ)) ω|})
        atTop (𝓝 0) := by
      have hmeas_eq : ∀ M : ℕ, P.real {ω | R M < |W (-(M : ℤ), (M : ℤ)) ω|} =
          μ₀.real {y : ℝ | R M < |y|} := fun M ↦
        (hLaw (-(M : ℤ), (M : ℤ))).measureReal_eq
          (measurableSet_lt measurable_const continuous_abs.measurable)
      simp_rw [hmeas_eq]; exact tendsto_measureReal_abs_gt_atTop μ₀ hR
    have hBack_sub : Tendsto (fun M : ℕ ↦
        P.real {ω | (lppBackslash (2 * M) (W · ω) - a * ↑(2 * M)) /
          (b * (↑(2 * M) : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
        atTop (𝓝 (cdf μ_backslash x)) :=
      (hBackslash x).comp (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun m hm ↦ by omega⟩)
    have hRHS : Tendsto (fun M : ℕ ↦
        P.real {ω | (lppVoid M (W · ω) - a * M) /
          (b * (M : ℝ) ^ ((1 : ℝ) / 3)) ≤ x / c + ε} +
          P.real {ω | R M < |W (-(M : ℤ), (M : ℤ)) ω|})
        atTop (𝓝 (cdf μ_void (x / c + ε) + 0)) := (hVoid (x / c + ε)).add htail
    rw [add_zero] at hRHS
    refine le_of_tendsto_of_tendsto hBack_sub hRHS (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have h2M_pos : (0 : ℝ) < (2 * M : ℕ) := Nat.cast_pos.mpr (by omega)
    have hdenM : 0 < b * (M : ℝ) ^ ((1 : ℝ) / 3) := mul_pos hb (Real.rpow_pos_of_pos hM_pos _)
    have hden2M : 0 < b * ((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_pos hb (Real.rpow_pos_of_pos h2M_pos _)
    have h_law_eq : P.real {ω | (lppVoid M (fun p ↦ W (p.1 - 2 * M, p.2) ω) - a * M) /
          (b * (M : ℝ) ^ ((1 : ℝ) / 3)) ≤ x / c + ε} =
        P.real {ω | (lppVoid M (W · ω) - a * M) /
          (b * (M : ℝ) ^ ((1 : ℝ) / 3)) ≤ x / c + ε} := by
      let S : Set ℝ := (fun u ↦ (u - a * M) / (b * (M : ℝ) ^ ((1 : ℝ) / 3))) ⁻¹' Iic (x / c + ε)
      have hS : MeasurableSet S :=
        ((measurable_id.sub measurable_const).div_const _) measurableSet_Iic
      have hae (f : ℤ × ℤ → ℤ × ℤ) : AEMeasurable (fun ω ↦ lppVoid M (fun p ↦ W (f p) ω)) P := by
        simp_rw [lppVoid_eq]
        exact aemeasurable_zPointToPointLPP (0, 0) (M, M) fun p ↦ (hLaw (f p)).aemeasurable
      exact congrArg ENNReal.toReal <| by
        change P ((fun ω ↦ lppVoid M (fun p ↦ W (p.1 - 2 * M, p.2) ω)) ⁻¹' S) =
          P ((fun ω ↦ lppVoid M (W · ω)) ⁻¹' S)
        rw [← Measure.map_apply_of_aemeasurable (hae fun p ↦ (p.1 - 2 * M, p.2)) hS,
          ← Measure.map_apply_of_aemeasurable (hae fun x ↦ x) hS,
          lppVoid_shifted_map_eq hInd hLaw M]
    dsimp only; rw [← h_law_eq]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hbig : R M < |W (-(M : ℤ), (M : ℤ)) ω|
    · exact Or.inr hbig
    · left
      have hW_le : W (-(M : ℤ), (M : ℤ)) ω ≤ R M := (le_abs_self _).trans (not_lt.mp hbig)
      have hdet := lppVoid_shifted_sub_half_diag_le_half_lppBackslash M (W · ω)
      have h2M_rpow : ((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 3) =
          (2 : ℝ) ^ ((1 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hM_pos.le]
      have h_lin : 2 * (lppVoid M (fun p ↦ W (p.1 - 2 * M, p.2) ω) - a * M) ≤
          (lppBackslash (2 * M) (W · ω) - a * ↑(2 * M)) + W (-(M : ℤ), (M : ℤ)) ω := by
        rw [show (↑(2 * M) : ℝ) = 2 * (M : ℝ) by push_cast; ring]; linarith
      have h_from_Back := (div_le_iff₀ hden2M).mp hω
      have h_div2M : 2 * (lppVoid M (fun p ↦ W (p.1 - 2 * M, p.2) ω) - a * M) ≤
          (x + c * ε) * (b * (↑(2 * M) : ℝ) ^ ((1 : ℝ) / 3)) := by
        dsimp only [R] at hW_le; linarith
      have h_rewrite : (x + c * ε) * (b * (↑(2 * M) : ℝ) ^ ((1 : ℝ) / 3)) =
          2 * ((x / c + ε) * (b * (M : ℝ) ^ ((1 : ℝ) / 3))) := by
        have h_alg :
            (x + c * ε) * (b * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3))) =
              (c * (2 : ℝ) ^ ((1 : ℝ) / 3)) * ((x / c + ε) * (b * (M : ℝ) ^ ((1 : ℝ) / 3))) := by
          field_simp [hc_pos.ne']
        rw [h2M_rpow, h_alg, hc_mul]
      rw [h_rewrite] at h_div2M; exact (div_le_iff₀ hdenM).mpr (by linarith)
  have hright : Tendsto (fun ε : ℝ ↦ cdf μ_void (x / c + ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (cdf μ_void (x / c))) := by
    have hmap : Tendsto (fun ε : ℝ ↦ x / c + ε) (𝓝[>] (0 : ℝ)) (𝓝[Ici (x / c)] (x / c)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.add continuous_id).tendsto' 0 (x / c)
        (add_zero _)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hε ↦ by
          simp only [Set.mem_Ici, le_add_iff_nonneg_right]; exact le_of_lt hε⟩
    exact ((cdf μ_void).right_continuous (x / c)).tendsto.comp hmap
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hright
    (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

end AsymptoticComparisons

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma infinitePi_eval_hasLaw {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (i : ι) :
    HasLaw (fun ω : ι → α ↦ ω i) μ (Measure.infinitePi fun _ ↦ μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ μ) i⟩

private lemma infinitePi_eval_iIndepFun {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    iIndepFun (fun i (ω : ι → α) ↦ ω i) (Measure.infinitePi fun _ ↦ μ) :=
  iIndepFun_infinitePi (X := fun _ (x : α) ↦ x) fun _ ↦ measurable_id

private lemma measureReal_pos_of_subset_pi {ι : Type*} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (S : Finset ι) (t : ι → Set ℝ) (ht : ∀ i ∈ S, MeasurableSet (t i))
    (htpos : ∀ i ∈ S, μ₀ (t i) ≠ 0) {A : Set (ι → ℝ)} (hsub : Set.pi S t ⊆ A) :
    0 < (Measure.infinitePi fun _ ↦ μ₀).real A := by
  let P := Measure.infinitePi (fun _ : ι ↦ μ₀)
  have hcyl : P (Set.pi S t) = ∏ i ∈ S, μ₀ (t i) := Measure.infinitePi_pi _ fun i hi ↦ ht i hi
  have hne : P (Set.pi S t) ≠ 0 := by rw [hcyl]; exact Finset.prod_ne_zero_iff.mpr htpos
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (fun h0 ↦ hne (le_antisymm (h0 ▸ measure_mono hsub) zero_le)) (measure_ne_top P _)

/-- **Intended-domain non-vacuity for the i.i.d. coupling model:** over `Ω = (ℤ × ℤ → ℝ)`
with the product law of the non-Dirac symmetric Bernoulli distribution
`μ₀ = (1 / 2) • δ₀ + (1 / 2) • δ₁`, all i.i.d. hypotheses and finite-`N` comparisons hold, and
both `lppSlash 1 < lppVoid 1` and `lppVoid 2 (shifted) < (1 / 2) * lppBackslash 4` occur with
strictly positive probability. -/
theorem exists_nonDegenerate_iid_lpp_comparisons :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℤ × ℤ → Ω → ℝ)
      (μ₀ : Measure ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ₀ ∧ (∀ c : ℝ, μ₀ ≠ Measure.dirac c) ∧
      iIndepFun W P ∧ (∀ p : ℤ × ℤ, HasLaw (W p) μ₀ P) ∧
      (∀ N ω, lppSlash N (W · ω) ≤ lppVoid N (W · ω)) ∧
      (∀ M ω, lppVoid M (fun p ↦ W (p.1 - 2 * M, p.2) ω) - (1 / 2) * W (-(M : ℤ), (M : ℤ)) ω ≤
        (1 / 2) * lppBackslash (2 * M) (W · ω)) ∧
      0 < P.real {ω | lppSlash 1 (W · ω) < lppVoid 1 (W · ω)} ∧
      0 < P.real {ω | lppVoid 2 (fun p ↦ W (p.1 - 4, p.2) ω) <
        (1 / 2) * lppBackslash 4 (W · ω)} := by
  let half : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hhalf_pos : 0 < half := ENNReal.inv_pos.mpr (by norm_num)
  have hhalf_add : half + half = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let μ₀ : Measure ℝ := half • Measure.dirac 0 + half • Measure.dirac 1
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, hhalf_add]⟩
  have hnonDirac : ∀ c : ℝ, μ₀ ≠ Measure.dirac c := fun c hc ↦ by
    by_cases hc0 : c = 0
    · subst hc0; have h1 := congrArg (fun m : Measure ℝ ↦ m {1}) hc
      simp [μ₀, add_apply, smul_apply, hhalf_pos.ne'] at h1
    · have h0 := congrArg (fun m : Measure ℝ ↦ m {0}) hc
      simp [μ₀, add_apply, smul_apply, hc0, hhalf_pos.ne'] at h0
  let P : Measure (ℤ × ℤ → ℝ) := Measure.infinitePi fun _ ↦ μ₀
  let W : ℤ × ℤ → (ℤ × ℤ → ℝ) → ℝ := fun p ω ↦ ω p
  have hpos_slash : 0 < P.real {ω | lppSlash 1 (W · ω) < lppVoid 1 (W · ω)} := by
    let S₁ : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0), (1, 1)}
    let t₁ : (ℤ × ℤ) → Set ℝ := fun p ↦ if p = (1, 0) then {1} else {0}
    refine measureReal_pos_of_subset_pi S₁ t₁ (fun _ _ ↦ by dsimp [t₁]; split_ifs <;> simp)
      (fun p _ ↦ by dsimp [t₁]; split_ifs <;> simp [μ₀, hhalf_pos.ne']) fun ω hω ↦ ?_
    simp only [Set.mem_pi, Finset.mem_coe, S₁, Finset.mem_insert, Finset.mem_singleton] at hω
    have hω_at : ∀ r ∈ S₁, ω r = if r = (1, 0) then 1 else 0 := fun r hr ↦ by
      have hm := hω r (by simpa [S₁] using hr)
      dsimp [t₁] at hm; split_ifs at hm with heq <;> simpa [heq] using hm
    have hvoid_ge : 1 ≤ lppVoid 1 (W · ω) := by
      have hpath : IsZUpRightPath (0, 0) (1, 1) [(0, 0), (1, 0), (1, 1)] := by
        simp [isZUpRightPath_iff]
      simpa [lppVoid_eq, W, zPathWeight_cons, hω_at (0, 0) (by simp [S₁]),
        hω_at (1, 0) (by simp [S₁]), hω_at (1, 1) (by simp [S₁])] using
        zPathWeight_le_zPointToPointLPP hpath (W · ω)
    have hslash_le : lppSlash 1 (W · ω) ≤ 0 := by
      rw [lppSlash_eq_sup_upperTriangle]
      refine Finset.sup'_le _ _ fun π hπ ↦ ?_
      rw [Finset.mem_filter] at hπ; have hπ' := mem_zUpRightPaths.mp hπ.1
      have h0 : zPathWeight (W · ω) π = 0 := by
        refine (zPathWeight_congr_on (w₂ := fun _ ↦ 0) fun r hr ↦ ?_).trans
          (by simp [zPathWeight_def])
        have hbox := hπ'.le_of_mem hr; have htri := hπ.2 r hr
        have hrS : r ∈ S₁ := by
          rcases (by omega : r.1 = 0 ∨ r.1 = 1) with h1 | h1 <;>
            rcases (by omega : r.2 = 0 ∨ r.2 = 1) with h2 | h2 <;>
            simp [S₁, Prod.ext_iff, h1, h2]
        have hne : r ≠ (1, 0) := by intro heq; rw [heq] at htri; omega
        simpa [W, hne] using hω_at r hrS
      exact h0.le
    simp only [Set.mem_ofPred_eq]; linarith
  have hpos_back : 0 < P.real {ω | lppVoid 2 (fun p ↦ W (p.1 - 4, p.2) ω) <
      (1 / 2) * lppBackslash 4 (W · ω)} := by
    let S₂ : Finset (ℤ × ℤ) := Finset.Icc (-4 : ℤ) 0 ×ˢ Finset.Icc (0 : ℤ) 4
    let t₂ : (ℤ × ℤ) → Set ℝ := fun p ↦ if p = (-4, 3) then {1} else {0}
    refine measureReal_pos_of_subset_pi S₂ t₂ (fun _ _ ↦ by dsimp [t₂]; split_ifs <;> simp)
      (fun p _ ↦ by dsimp [t₂]; split_ifs <;> simp [μ₀, hhalf_pos.ne']) fun ω hω ↦ ?_
    simp only [Set.mem_pi, Finset.mem_coe, S₂, Finset.mem_product, Finset.mem_Icc] at hω
    have hω_at : ∀ r : ℤ × ℤ, -4 ≤ r.1 → r.1 ≤ 0 → 0 ≤ r.2 → r.2 ≤ 4 →
        ω r = if r = (-4, 3) then 1 else 0 := fun r h1 h2 h3 h4 ↦ by
      have hm := hω r ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; dsimp [t₂] at hm
      split_ifs at hm with hr <;> simpa [hr] using hm
    have hvoid0 : lppVoid 2 (fun p ↦ W (p.1 - 4, p.2) ω) = 0 := by
      rw [lppVoid_eq]
      exact (zPointToPointLPP_congr_on fun r h1 h2 h3 h4 ↦ by
        have hval := hω_at (r.1 - 4, r.2) (by omega) (by omega) (by omega) (by omega)
        have hne : (r.1 - 4, r.2) ≠ (-4, 3) := by intro h; simp only [Prod.mk.injEq] at h; omega
        simp [W, hval, hne]).trans (zPointToPointLPP_zero (0, 0) (2, 2))
    have hback_ge : 2 ≤ lppBackslash 4 (W · ω) := by
      rw [lppBackslash_eq_sup_antiDiag 4 (W · ω)]; simp only [Nat.cast_ofNat]
      have h3 := Finset.le_sup' (fun k : ℕ ↦
        2 * zPointToPointLPP (-4, 0) (-(k : ℤ), (k : ℤ)) (W · ω) -
          W (-(k : ℤ), (k : ℤ)) ω) (Finset.mem_range.mpr (by omega : 3 < 4 + 1))
      have hpath : IsZUpRightPath (-4, 0) (-3, 3)
          [(-4, 0), (-4, 1), (-4, 2), (-4, 3), (-3, 3)] := by simp [isZUpRightPath_iff]
      have h3_ge : 1 ≤ zPointToPointLPP (-4, 0) (-3, 3) (W · ω) := by
        have hle := zPathWeight_le_zPointToPointLPP hpath (W · ω)
        have hwt : ∀ r ∈ [(-4, 0), (-4, 1), (-4, 2), (-4, 3), (-3, 3)],
            W r ω = if r = (-4, 3) then 1 else 0 := fun r hr ↦ by
          have hb := hpath.le_of_mem hr
          simpa [W] using hω_at r (by omega) (by omega) (by omega) (by omega)
        have hsum : zPathWeight (W · ω) [(-4, 0), (-4, 1), (-4, 2), (-4, 3), (-3, 3)] = 1 := by
          rw [zPathWeight_congr_on hwt]; simp [zPathWeight_cons]
        linarith
      have hdiag3 : W (-3, 3) ω = 0 := by
        simpa [W] using hω_at (-3, 3) (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at h3; rw [hdiag3] at h3; linarith
    simp only [Set.mem_ofPred_eq]; linarith
  exact ⟨ℤ × ℤ → ℝ, inferInstance, P, W, μ₀, inferInstance, hμ₀, hnonDirac,
    infinitePi_eval_iIndepFun μ₀, infinitePi_eval_hasLaw μ₀,
    lppSlash_le_lppVoid, lppVoid_shifted_sub_half_diag_le_half_lppBackslash,
    hpos_slash, hpos_back⟩

/-- Joint satisfiability of all hypotheses of `lpp_isStochasticallyDominated_slash_void` and
`lpp_isStochasticallyDominated_two_two_thirds_void_backslash` under standard Lean axioms. -/
theorem exists_asymptotic_lpp_hypotheses_satisfied :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℤ × ℤ → Ω → ℝ)
      (μ₀ μ_void μ_slash μ_backslash : Measure ℝ) (a b : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ_void ∧ IsProbabilityMeasure μ_slash ∧
      IsProbabilityMeasure μ_backslash ∧ iIndepFun W P ∧ (∀ p : ℤ × ℤ, HasLaw (W p) μ₀ P) ∧
      0 < b ∧
      (∀ x : ℝ, Tendsto (fun N : ℕ ↦
        P.real {ω | (lppVoid N (W · ω) - a * N) / (b * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
        atTop (𝓝 (cdf μ_void x))) ∧
      (∀ x : ℝ, Tendsto (fun N : ℕ ↦
        P.real {ω | (lppSlash N (W · ω) - a * N) / (b * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
        atTop (𝓝 (cdf μ_slash x))) ∧
      (∀ x : ℝ, Tendsto (fun N : ℕ ↦
        P.real {ω | (lppBackslash N (W · ω) - a * N) / (b * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ x})
        atTop (𝓝 (cdf μ_backslash x))) := by
  let μ₀ : Measure ℝ := Measure.dirac (-1)
  let P : Measure (ℤ × ℤ → ℝ) := Measure.infinitePi fun _ ↦ μ₀
  let W : ℤ × ℤ → (ℤ × ℤ → ℝ) → ℝ := fun p ω ↦ ω p
  let u : ℕ → ℝ := fun N ↦ (-1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)
  have hconst_weight : ∀ (p q : ℤ × ℤ) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2),
      zPointToPointLPP p q (fun _ ↦ (-1 : ℝ)) =
        -(((q.1 - p.1).toNat + (q.2 - p.2).toNat + 1 : ℕ) : ℝ) := by
    intro p q h1 h2
    obtain ⟨π, hπ, heq⟩ := exists_isZUpRightPath_zPointToPointLPP_eq h1 h2 (fun _ ↦ (-1 : ℝ))
    rw [heq, zPathWeight_def, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_neg, mul_one,
      hπ.length_eq]
  have hae_const : ∀ᵐ ω ∂P, ∀ r : ℤ × ℤ, W r ω = -1 := by
    rw [ae_all_iff]; intro r
    have hset : {ω : ℤ × ℤ → ℝ | ¬ W r ω = -1} = (W r) ⁻¹' ({-1}ᶜ) := by ext ω; simp
    have hmeas : MeasurableSet ({(-1 : ℝ)}ᶜ) := (measurableSet_singleton (-1)).compl
    rw [ae_iff, hset, ← Measure.map_apply (measurable_pi_apply r) hmeas,
      Measure.infinitePi_map_eval _ r, Measure.dirac_apply' _ hmeas]
    simp
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  have hprob_eq : ∀ (f : ℕ → (ℤ × ℤ → ℝ) → ℝ), (∀ N ≥ 1, ∀ᵐ ω ∂P, f N ω = u N) →
      ∀ x : ℝ, Tendsto (fun N : ℕ ↦ P.real {ω | f N ω ≤ x}) atTop
        (𝓝 (cdf (Measure.dirac 0) x)) := by
    intro f hf x
    have hcdf0 : cdf (Measure.dirac (0 : ℝ)) x = if 0 ≤ x then 1 else 0 := by
      rw [cdf_eq_real, measureReal_def]
      by_cases hx : (0 : ℝ) ≤ x <;> simp [Measure.dirac_apply' _ measurableSet_Iic, hx]
    rw [hcdf0]
    by_cases hx : (0 : ℝ) ≤ x
    · simp only [hx, ↓reduceIte]
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
      have hle : u N ≤ x := (div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le).trans hx
      have hset : {ω | f N ω ≤ x} =ᵐ[P] Set.univ := by
        filter_upwards [hf N hN] with ω hω; simp [hω, hle]
      simp [measureReal_congr hset]
    · simp only [hx, ↓reduceIte]
      obtain ⟨N₀, hN₀⟩ :=
        Filter.eventually_atTop.mp (hu_lim.eventually (eventually_gt_nhds (not_le.mp hx)))
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩)
      have hgt : x < u N := hN₀ N (le_of_max_le_left hN)
      have hset : {ω | f N ω ≤ x} =ᵐ[P] ∅ := by
        filter_upwards [hf N (le_of_max_le_right hN)] with ω hω; simp [hω, hgt]
      simp [measureReal_congr hset]
  refine ⟨ℤ × ℤ → ℝ, inferInstance, P, W, μ₀, Measure.dirac 0, Measure.dirac 0,
    Measure.dirac 0, -2, 1, inferInstance, inferInstance, inferInstance, inferInstance,
    infinitePi_eval_iIndepFun μ₀, infinitePi_eval_hasLaw μ₀, zero_lt_one, ?_, ?_, ?_⟩ <;>
    refine hprob_eq _ fun N _ ↦ ?_
  · filter_upwards [hae_const] with ω hω
    rw [lppVoid_eq, zPointToPointLPP_congr_on fun r _ _ _ _ ↦ hω r,
      hconst_weight (0, 0) (N, N) (by omega) (by omega), show ((N : ℤ) - 0).toNat = N by omega]
    dsimp only [u]; push_cast; ring
  · filter_upwards [hae_const] with ω hω
    rw [lppSlash_def, zPointToPointLPP_congr_on (w₁ := (W · ω) ∘ symSlash)
      fun r _ _ _ _ ↦ hω (symSlash r),
      hconst_weight (0, 0) (N, N) (by omega) (by omega), show ((N : ℤ) - 0).toNat = N by omega]
    dsimp only [u]; push_cast; ring
  · filter_upwards [hae_const] with ω hω
    rw [lppBackslash_def, zPointToPointLPP_congr_on (w₁ := (W · ω) ∘ symBackslash)
      fun r _ _ _ _ ↦ hω (symBackslash r),
      hconst_weight (-(N : ℤ), 0) (0, (N : ℤ)) (by omega) (by omega),
      show ((0 : ℤ) - -(N : ℤ)).toNat = N by omega, show ((N : ℤ) - 0).toNat = N by omega]
    dsimp only [u]; push_cast; ring

end NonVacuity

end Papers.arxiv_2209_09386
