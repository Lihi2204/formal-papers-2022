module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10610.GuardedStrings

import Mathlib.Data.Set.Finite.Basic

/-!
# Antimirov Partial Derivatives and Left-Handed KAT Completeness

This module establishes an unconditional proof of **Left-Handed KAT Completeness**
(`left_handed_kat_completeness`) for the program algebra `SProgQuot` induced by Kozen-Tiuryn
logic $\mathsf{S}$:

If `p, q : SProg` satisfy `p.VarsLt kB kP`, `q.VarsLt kB kP`, and
`gsProg kB kP p ⊆ gsProg kB kP q`, then `ProgLe p q`.

The proof builds the finite Antimirov subset DFA for `q` (which avoids right star induction) and
applies `semigroup_star_splitting` on the finite transition semigroup `TransMon kB Q`.

## Main definitions

- `Papers.arxiv_2209_10610.eps`, `pderiv`, `pdSupport`, `pdClosure`
- `Papers.arxiv_2209_10610.AntimirovState`, `antimirovInit`, `antimirovStep`, `antimirovRun`,
  `antimirovY`
- `Papers.arxiv_2209_10610.TransMon`, `TransPred`, `transOf`

## Main results

- `Papers.arxiv_2209_10610.left_handed_kat_completeness`: guarded-string inclusion implies
  syntactic preorder `ProgLe` in $\mathsf{S}$.
-/

public section

namespace Papers.arxiv_2209_10610

open scoped Computability

/-! ### Antimirov partial derivatives and subset DFA -/

/-- Nullability predicate `ε(p, α)`: whether `⟨α, []⟩ ∈ gsProg kB kP p`. -/
def eps (kB : ℕ) : SProg → At kB → Bool
  | .var _, _ => false
  | .ofTest b, α => evalAt b α
  | .choice p q, α => eps kB p α || eps kB q α
  | .seq p q, α => eps kB p α && eps kB q α
  | .plus p, α => eps kB p α

/-- Antimirov partial derivative `∂_{α, a}(p)` as a finite set of programs. -/
def pderiv (kB kP : ℕ) : SProg → At kB → Fin kP → Finset SProg
  | .var n, _, a => if n = a.val then {.ofTest .one} else ∅
  | .ofTest _, _, _ => ∅
  | .choice p q, α, a => pderiv kB kP p α a ∪ pderiv kB kP q α a
  | .seq p q, α, a =>
    (pderiv kB kP p α a).image (SProg.seq · q) ∪
      if eps kB p α then pderiv kB kP q α a else ∅
  | .plus p, α, a => (pderiv kB kP p α a).image (SProg.seq · p.star)

/-- Finite support closed under iterated Antimirov partial derivatives. -/
@[expose] def pdSupport : SProg → Finset SProg
  | .var _ => {.ofTest .one}
  | .ofTest _ => ∅
  | .choice p q => pdSupport p ∪ pdSupport q
  | .seq p q => (pdSupport p).image (SProg.seq · q) ∪ pdSupport q
  | .plus p => (pdSupport p).image (SProg.seq · p.star)

/-- Finite derivative closure of `q`: `{q} ∪ pdSupport q`. -/
@[expose] def pdClosure (q : SProg) : Finset SProg :=
  insert q (pdSupport q)

/-- Every partial derivative of `p` lies in `pdSupport p`. -/
theorem pderiv_subset_pdSupport (kB kP : ℕ) (p : SProg) (α : At kB) (a : Fin kP) :
    pderiv kB kP p α a ⊆ pdSupport p := by
  induction p with
  | var n =>
    simp only [pderiv, pdSupport]
    split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
  | ofTest b => exact Finset.empty_subset _
  | choice p q ihp ihq =>
    exact Finset.union_subset_union ihp ihq
  | seq p q ihp ihq =>
    apply Finset.union_subset_union (Finset.image_subset_image ihp)
    split_ifs
    · exact ihq
    · exact Finset.empty_subset _
  | plus p ihp =>
    exact Finset.image_subset_image ihp

/-- `pdSupport q` is closed under `pderiv`. -/
theorem pderiv_subset_pdSupport_of_mem (kB kP : ℕ) {q r : SProg} (hr : r ∈ pdSupport q)
    (α : At kB) (a : Fin kP) : pderiv kB kP r α a ⊆ pdSupport q := by
  induction q generalizing r with
  | var n =>
    simp only [pdSupport, Finset.mem_singleton] at hr
    subst hr
    exact Finset.empty_subset _
  | ofTest b =>
    exact (Finset.notMem_empty _ hr).elim
  | choice p₁ p₂ ih1 ih2 =>
    rcases Finset.mem_union.mp hr with h1 | h2
    · exact (ih1 h1).trans Finset.subset_union_left
    · exact (ih2 h2).trans Finset.subset_union_right
  | seq p₁ p₂ ih1 ih2 =>
    rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r', hr', rfl⟩
      apply Finset.union_subset_union (Finset.image_subset_image (ih1 hr'))
      split_ifs
      · exact pderiv_subset_pdSupport kB kP p₂ α a
      · exact Finset.empty_subset _
    · exact (ih2 h2).trans Finset.subset_union_right
  | plus p ih =>
    rcases Finset.mem_image.mp hr with ⟨r', hr', rfl⟩
    simp only [pderiv]
    apply Finset.union_subset
    · exact Finset.image_subset_image (ih hr')
    · split_ifs
      · change pderiv kB kP (.choice (.ofTest .one) (.plus p)) α a ⊆ _
        simp only [pderiv, Finset.empty_union]
        exact Finset.image_subset_image (pderiv_subset_pdSupport kB kP p α a)
      · exact Finset.empty_subset _

/-- `pdClosure q` is closed under `pderiv`. -/
theorem pderiv_subset_pdClosure (kB kP : ℕ) {q r : SProg} (hr : r ∈ pdClosure q)
    (α : At kB) (a : Fin kP) : pderiv kB kP r α a ⊆ pdClosure q := by
  have hsub : pdSupport q ⊆ pdClosure q := Finset.subset_insert _ _
  rcases Finset.mem_insert.mp hr with hEq | hmem
  · rw [hEq]
    exact (pderiv_subset_pdSupport kB kP q α a).trans hsub
  · exact (pderiv_subset_pdSupport_of_mem kB kP hmem α a).trans hsub

/-- Variable bounds are preserved in `pdSupport`. -/
theorem varsLt_of_mem_pdSupport {kB kP : ℕ} {q r : SProg} (hq : q.VarsLt kB kP)
    (hr : r ∈ pdSupport q) : r.VarsLt kB kP := by
  induction q generalizing r with
  | var n =>
    simp only [pdSupport, Finset.mem_singleton] at hr
    subst hr
    exact STest.varsLt_one kB
  | ofTest b => exact (Finset.notMem_empty _ hr).elim
  | choice p₁ p₂ ih1 ih2 =>
    rcases Finset.mem_union.mp hr with h1 | h2
    · exact ih1 hq.1 h1
    · exact ih2 hq.2 h2
  | seq p₁ p₂ ih1 ih2 =>
    rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r', hr', rfl⟩
      exact ⟨ih1 hq.1 hr', hq.2⟩
    · exact ih2 hq.2 h2
  | plus p ih =>
    rcases Finset.mem_image.mp hr with ⟨r', hr', rfl⟩
    exact ⟨ih hq hr', SProg.varsLt_star hq⟩

/-- Variable bounds are preserved in `pdClosure`. -/
theorem varsLt_of_mem_pdClosure {kB kP : ℕ} {q r : SProg} (hq : q.VarsLt kB kP)
    (hr : r ∈ pdClosure q) : r.VarsLt kB kP := by
  rcases Finset.mem_insert.mp hr with rfl | hmem
  · exact hq
  · exact varsLt_of_mem_pdSupport hq hmem

/-- Semantic soundness of `eps`: `⟨α, []⟩ ∈ gsProg p ↔ eps kB p α = true`. -/
theorem mem_gsProg_nil_iff_eps (kB kP : ℕ) (p : SProg) (α : At kB) :
    GString.mk (kP := kP) α [] ∈ gsProg kB kP p ↔ eps kB p α = true := by
  induction p with
  | var n =>
    simp only [gsProg_var, eps, Bool.false_eq_true, iff_false]
    split_ifs
    · rintro ⟨β, h⟩
      simp at h
    · exact Set.notMem_empty _
  | ofTest b =>
    simp only [gsProg_ofTest, mem_gsTest, eps, true_and]
  | choice p₁ p₂ ih1 ih2 =>
    simp only [gsProg_choice, Set.mem_union, ih1, ih2, eps, Bool.or_eq_true]
  | seq p₁ p₂ ih1 ih2 =>
    simp only [gsProg_seq, eps, Bool.and_eq_true, ← ih1, ← ih2]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩
      have hs : w₁.steps ++ w₂.steps = [] := congrArg GString.steps hcat.symm
      rcases List.append_eq_nil_iff.mp hs with ⟨hs₁, hs₂⟩
      have hh₁ : w₁.head = α := congrArg GString.head hcat.symm
      have hw₁eq : w₁ = ⟨α, []⟩ := GString.ext hh₁ hs₁
      subst hw₁eq
      simp only [GString.last_nil] at h12
      have hw₂eq : w₂ = ⟨α, []⟩ := GString.ext h12.symm hs₂
      subst hw₂eq
      exact ⟨hw₁, hw₂⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨α, []⟩, h1, ⟨α, []⟩, h2, rfl, rfl⟩
  | plus p ih =>
    simp only [gsProg_plus, eps, ← ih]
    constructor
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      induction n with
      | zero =>
        rw [gsPow_one] at hn
        exact hn
      | succ n _ =>
        rcases hn with ⟨w₁, hw₁, w₂, _, _, hcat⟩
        have hs : w₁.steps ++ w₂.steps = [] := congrArg GString.steps hcat.symm
        rcases List.append_eq_nil_iff.mp hs with ⟨hs₁, _⟩
        have hh₁ : w₁.head = α := congrArg GString.head hcat.symm
        have hw₁eq : w₁ = ⟨α, []⟩ := GString.ext hh₁ hs₁
        subst hw₁eq
        exact hw₁
    · intro h
      exact subset_gsPlus _ h

/-- Semantic soundness of `pderiv`: `⟨α, (a, β) :: rest⟩ ∈ gsProg p` iff `⟨β, rest⟩ ∈ gsProg r`
for some `r ∈ pderiv kB kP p α a`. -/
theorem mem_gsProg_cons_iff_pderiv (kB kP : ℕ) (p : SProg) (α : At kB) (a : Fin kP)
    (β : At kB) (rest : List (Fin kP × At kB)) :
    GString.mk α ((a, β) :: rest) ∈ gsProg kB kP p ↔
      ∃ r ∈ pderiv kB kP p α a, GString.mk β rest ∈ gsProg kB kP r := by
  induction p generalizing rest with
  | var n =>
    simp only [gsProg_var, pderiv]
    constructor
    · intro h
      split_ifs at h with hn
      · rcases h with ⟨β', heq⟩
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨ha, _⟩, rfl⟩
        have hna : n = a.val := (congrArg Fin.val ha).symm
        refine ⟨.ofTest .one, by simp [hna], ?_⟩
        exact ⟨rfl, evalAt_one β⟩
      · exact (Set.notMem_empty _ h).elim
    · rintro ⟨r, hr, hmem⟩
      split_ifs at hr with hna
      · rw [Finset.mem_singleton] at hr
        subst hr
        rcases hmem with ⟨hrest, _⟩
        subst hrest
        have hn : n < kP := hna ▸ a.isLt
        simp only [hn, ↓reduceDIte]
        refine ⟨β, ?_⟩
        simp [hna]
      · exact (Finset.notMem_empty _ hr).elim
  | ofTest b =>
    simp only [gsProg_ofTest, mem_gsTest, pderiv, Finset.notMem_empty, false_and, exists_false,
      iff_false]
    rintro ⟨h, _⟩
    simp at h
  | choice p₁ p₂ ih1 ih2 =>
    simp only [gsProg_choice, Set.mem_union, pderiv, Finset.mem_union, ih1, ih2]
    constructor
    · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
      · exact ⟨r, Or.inl hr, h⟩
      · exact ⟨r, Or.inr hr, h⟩
    · rintro ⟨r, hr | hr, h⟩
      · exact Or.inl ⟨r, hr, h⟩
      · exact Or.inr ⟨r, hr, h⟩
  | seq p₁ p₂ ih1 ih2 =>
    simp only [gsProg_seq, pderiv, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩
      rcases w₁ with ⟨α₁, s₁⟩
      have hhead : α₁ = α := congrArg GString.head hcat.symm
      subst α₁
      cases s₁ with
      | nil =>
        simp only [GString.last_nil] at h12
        have hsteps : w₂.steps = (a, β) :: rest := by
          have hs := congrArg GString.steps hcat.symm
          simpa using hs
        have hw₂eq : w₂ = ⟨α, (a, β) :: rest⟩ := GString.ext h12.symm hsteps
        subst hw₂eq
        have heps : eps kB p₁ α = true := (mem_gsProg_nil_iff_eps kB kP p₁ α).mp hw₁
        rcases (ih2 rest).mp hw₂ with ⟨r, hr, hmem⟩
        exact ⟨r, Or.inr (by simp [heps, hr]), hmem⟩
      | cons step s₁' =>
        have hsteps : step :: (s₁' ++ w₂.steps) = (a, β) :: rest := by
          have hs := congrArg GString.steps hcat.symm
          simpa using hs
        simp only [List.cons.injEq] at hsteps
        rcases hsteps with ⟨rfl, hrest⟩
        rcases (ih1 s₁').mp hw₁ with ⟨r', hr', hmem'⟩
        refine ⟨r'.seq p₂, Or.inl ⟨r', hr', rfl⟩, ?_⟩
        refine ⟨⟨β, s₁'⟩, hmem', w₂, hw₂, ?_, GString.ext rfl hrest.symm⟩
        simpa only [GString.last_cons] using h12
    · rintro ⟨r, ⟨r', hr', rfl⟩ | h2, hmem⟩
      · rcases hmem with ⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩
        have hh₁ : w₁.head = β := congrArg GString.head hcat.symm
        have hw₁' : GString.mk α ((a, β) :: w₁.steps) ∈ gsProg kB kP p₁ := by
          apply (ih1 w₁.steps).mpr
          refine ⟨r', hr', ?_⟩
          have heq : GString.mk β w₁.steps = w₁ := GString.ext hh₁.symm rfl
          rwa [heq]
        refine ⟨⟨α, (a, β) :: w₁.steps⟩, hw₁', w₂, hw₂, ?_, ?_⟩
        · rw [GString.last_cons]
          have heq : GString.mk β w₁.steps = w₁ := GString.ext hh₁.symm rfl
          rw [heq]
          exact h12
        · have hs : rest = w₁.steps ++ w₂.steps := congrArg GString.steps hcat
          exact GString.ext rfl (congrArg ((a, β) :: ·) hs)
      · split_ifs at h2 with heps
        · have hw₁ : GString.mk (kP := kP) α [] ∈ gsProg kB kP p₁ :=
            (mem_gsProg_nil_iff_eps kB kP p₁ α).mpr heps
          have hw₂ : GString.mk α ((a, β) :: rest) ∈ gsProg kB kP p₂ :=
            (ih2 rest).mpr ⟨r, h2, hmem⟩
          exact ⟨⟨α, []⟩, hw₁, ⟨α, (a, β) :: rest⟩, hw₂, rfl, rfl⟩
        · exact (Finset.notMem_empty _ h2).elim
  | plus p ih =>
    simp only [gsProg_plus, pderiv, Finset.mem_image]
    constructor
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      have hpeel : ∀ m : ℕ, GString.mk α ((a, β) :: rest) ∈ gsPow (gsProg kB kP p) (m + 1) →
          ∃ s₁ : List (Fin kP × At kB), ∃ w₂ ∈ gsStar (gsProg kB kP p),
            GString.mk α ((a, β) :: s₁) ∈ gsProg kB kP p ∧
            (GString.mk β s₁).last = w₂.head ∧ s₁ ++ w₂.steps = rest := by
        intro m
        induction m with
        | zero =>
          intro hm
          rw [gsPow_one] at hm
          exact ⟨rest, ⟨(GString.mk β rest).last, []⟩, Set.mem_iUnion.mpr ⟨0, rfl⟩,
            hm, rfl, List.append_nil _⟩
        | succ m ihm =>
          intro hm
          rcases hm with ⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩
          rcases w₁ with ⟨α₁, s₁⟩
          have hh₁ : α₁ = α := congrArg GString.head hcat.symm
          subst α₁
          cases s₁ with
          | nil =>
            simp only [GString.last_nil] at h12
            have hs : w₂.steps = (a, β) :: rest := by
              have h' := congrArg GString.steps hcat.symm
              simpa using h'
            have hw₂eq : w₂ = ⟨α, (a, β) :: rest⟩ := GString.ext h12.symm hs
            subst hw₂eq
            exact ihm hw₂
          | cons step s₁' =>
            have hs : step :: (s₁' ++ w₂.steps) = (a, β) :: rest := by
              have h' := congrArg GString.steps hcat.symm
              simpa using h'
            simp only [List.cons.injEq] at hs
            rcases hs with ⟨rfl, hrest⟩
            refine ⟨s₁', w₂, Set.mem_iUnion.mpr ⟨m + 1, hw₂⟩, hw₁, ?_, hrest⟩
            simpa only [GString.last_cons] using h12
      rcases hpeel n hn with ⟨s₁, w₂, hw₂, hw₁, h12, hrest⟩
      rcases (ih s₁).mp hw₁ with ⟨r', hr', hmem'⟩
      refine ⟨r'.seq p.star, ⟨r', hr', rfl⟩, ?_⟩
      refine ⟨⟨β, s₁⟩, hmem', w₂, ?_, h12, GString.ext rfl hrest.symm⟩
      rwa [gsProg_star]
    · rintro ⟨r, ⟨r', hr', rfl⟩, w₁, hw₁, w₂, hw₂, h12, hcat⟩
      rw [gsProg_star] at hw₂
      have hh₁ : w₁.head = β := congrArg GString.head hcat.symm
      have hw₁' : GString.mk α ((a, β) :: w₁.steps) ∈ gsProg kB kP p := by
        apply (ih w₁.steps).mpr
        refine ⟨r', hr', ?_⟩
        have heq : GString.mk β w₁.steps = w₁ := GString.ext hh₁.symm rfl
        rwa [heq]
      rw [gsPlus_eq_coalesce_star]
      refine ⟨⟨α, (a, β) :: w₁.steps⟩, hw₁', w₂, hw₂, ?_, ?_⟩
      · rw [GString.last_cons]
        have heq : GString.mk β w₁.steps = w₁ := GString.ext hh₁.symm rfl
        rw [heq]
        exact h12
      · have hs : rest = w₁.steps ++ w₂.steps := congrArg GString.steps hcat
        exact GString.ext rfl (congrArg ((a, β) :: ·) hs)

/-- Algebraic nullability lower bound in `SProgQuot`: `eps p α = true → â ≤ mk p`. -/
theorem eps_le_mk {kB kP : ℕ} {p : SProg} (hp : p.VarsLt kB kP) {α : At kB}
    (heps : eps kB p α = true) : atomQuot α ≤ SProgQuot.mk p := by
  induction p with
  | var n => simp [eps] at heps
  | ofTest b =>
    have hmul := atomQuot_mul_test α hp
    simp only [eps] at heps
    simp only [heps, ↓reduceIte] at hmul
    rw [← hmul]
    calc atomQuot α * SProgQuot.mk (.ofTest b)
        ≤ 1 * SProgQuot.mk (.ofTest b) := by gcongr; exact atomQuot_le_one α
      _ = SProgQuot.mk (.ofTest b) := one_mul _
  | choice p₁ p₂ ih1 ih2 =>
    simp only [eps, Bool.or_eq_true] at heps
    rw [SProgQuot.mk_choice]
    rcases heps with h1 | h2
    · exact (ih1 hp.1 h1).trans le_sup_left
    · exact (ih2 hp.2 h2).trans le_sup_right
  | seq p₁ p₂ ih1 ih2 =>
    simp only [eps, Bool.and_eq_true] at heps
    rw [SProgQuot.mk_seq]
    calc atomQuot α = atomQuot α * atomQuot α := (atomQuot_mul_self α).symm
      _ ≤ SProgQuot.mk p₁ * SProgQuot.mk p₂ := mul_le_mul' (ih1 hp.1 heps.1) (ih2 hp.2 heps.2)
  | plus p ih =>
    simp only [eps] at heps
    rw [SProgQuot.mk_plus]
    calc atomQuot α ≤ SProgQuot.mk p := ih hp heps
      _ = SProgQuot.mk p * 1 := (mul_one _).symm
      _ ≤ SProgQuot.mk p * (SProgQuot.mk p)∗ := by
          gcongr
          exact LeftHandedKA.lh_one_le_kstar _

/-- Algebraic partial-derivative lower bound in `SProgQuot`:
`r ∈ pderiv p α a → â * mk p_a * mk r ≤ mk p`. -/
theorem pderiv_le_mk {kB kP : ℕ} {p : SProg} (hp : p.VarsLt kB kP) {α : At kB}
    {a : Fin kP} {r : SProg} (hr : r ∈ pderiv kB kP p α a) :
    atomQuot α * SProgQuot.mk (.var a.val) * SProgQuot.mk r ≤ SProgQuot.mk p := by
  induction p generalizing r with
  | var n =>
    simp only [pderiv] at hr
    split_ifs at hr with hna
    · rw [Finset.mem_singleton] at hr
      subst hr
      rw [SProgQuot.mk_one, mul_one, ← hna]
      calc atomQuot α * SProgQuot.mk (.var n)
          ≤ 1 * SProgQuot.mk (.var n) := by gcongr; exact atomQuot_le_one α
        _ = SProgQuot.mk (.var n) := one_mul _
    · exact (Finset.notMem_empty _ hr).elim
  | ofTest b => exact (Finset.notMem_empty _ hr).elim
  | choice p₁ p₂ ih1 ih2 =>
    rw [SProgQuot.mk_choice]
    rcases Finset.mem_union.mp hr with h1 | h2
    · exact (ih1 hp.1 h1).trans le_sup_left
    · exact (ih2 hp.2 h2).trans le_sup_right
  | seq p₁ p₂ ih1 ih2 =>
    rw [SProgQuot.mk_seq]
    rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r', hr', rfl⟩
      rw [SProgQuot.mk_seq, ← mul_assoc]
      have h' := ih1 hp.1 hr'
      gcongr
    · split_ifs at h2 with heps
      · calc atomQuot α * SProgQuot.mk (.var a.val) * SProgQuot.mk r
            = (atomQuot α * atomQuot α) * SProgQuot.mk (.var a.val) * SProgQuot.mk r := by
              rw [atomQuot_mul_self]
          _ = atomQuot α * (atomQuot α * SProgQuot.mk (.var a.val) * SProgQuot.mk r) := by
              simp only [mul_assoc]
          _ ≤ SProgQuot.mk p₁ * SProgQuot.mk p₂ :=
              mul_le_mul' (eps_le_mk hp.1 heps) (ih2 hp.2 h2)
      · exact (Finset.notMem_empty _ h2).elim
  | plus p ih =>
    rcases Finset.mem_image.mp hr with ⟨r', hr', rfl⟩
    rw [SProgQuot.mk_seq, SProgQuot.mk_star, SProgQuot.mk_plus, ← mul_assoc]
    have h' := ih hp hr'
    gcongr

/-- State space of the finite Antimirov subset DFA for `q`: subsets of `pdClosure q`. -/
abbrev AntimirovState (q : SProg) : Type := Finset { r : SProg // r ∈ pdClosure q }

/-- Initial state `{⟨q, _⟩}` of the Antimirov subset DFA for `q`. -/
@[expose] def antimirovInit (q : SProg) : AntimirovState q :=
  {⟨q, Finset.mem_insert_self q (pdSupport q)⟩}

/-- Membership characterization for `antimirovInit`. -/
theorem mem_antimirovInit_iff {q : SProg} {r : { p : SProg // p ∈ pdClosure q }} :
    r ∈ antimirovInit q ↔ r = ⟨q, Finset.mem_insert_self q (pdSupport q)⟩ := by
  simp only [antimirovInit, Finset.mem_singleton]

/-- Single-step transition of the Antimirov subset DFA for `q`. -/
def antimirovStep (kB kP : ℕ) (q : SProg) (S : AntimirovState q)
    (α : At kB) (a : Fin kP) : AntimirovState q :=
  S.biUnion fun r ↦
    (pderiv kB kP r.1 α a).attach.image fun r' ↦
      ⟨r'.1, pderiv_subset_pdClosure kB kP r.2 α a r'.2⟩

/-- Membership characterization for `antimirovStep`. -/
theorem mem_antimirovStep_iff (kB kP : ℕ) (q : SProg) (S : AntimirovState q)
    (α : At kB) (a : Fin kP) (r' : { r : SProg // r ∈ pdClosure q }) :
    r' ∈ antimirovStep kB kP q S α a ↔ ∃ r ∈ S, r'.1 ∈ pderiv kB kP r.1 α a := by
  simp only [antimirovStep, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨r, hr, x, hEq⟩
    have hxEq : x.1 = r'.1 := congrArg Subtype.val hEq
    exact ⟨r, hr, hxEq ▸ x.2⟩
  · rintro ⟨r, hr, hmem⟩
    exact ⟨r, hr, ⟨r'.1, hmem⟩, Subtype.ext rfl⟩

/-- Multi-step run of the Antimirov subset DFA on a guarded string `w`. -/
def antimirovRun (kB kP : ℕ) (q : SProg) :
    AntimirovState q → GString kB kP → AntimirovState q
  | S, ⟨_, []⟩ => S
  | S, ⟨α, (a, β) :: rest⟩ => antimirovRun kB kP q (antimirovStep kB kP q S α a) ⟨β, rest⟩

/-- `antimirovRun` on a length-0 guarded string is the identity. -/
@[simp] theorem antimirovRun_nil (kB kP : ℕ) (q : SProg) (S : AntimirovState q) (α : At kB) :
    antimirovRun kB kP q S ⟨α, []⟩ = S := by
  simp [antimirovRun]

/-- `antimirovRun` on a cons guarded string performs one step and recurses. -/
@[simp] theorem antimirovRun_cons (kB kP : ℕ) (q : SProg) (S : AntimirovState q)
    (α : At kB) (a : Fin kP) (β : At kB) (rest : List (Fin kP × At kB)) :
    antimirovRun kB kP q S ⟨α, (a, β) :: rest⟩ =
      antimirovRun kB kP q (antimirovStep kB kP q S α a) ⟨β, rest⟩ := by
  simp [antimirovRun]

/-- Compositionality of `antimirovRun` under coalesced concatenation. -/
theorem antimirovRun_concat (kB kP : ℕ) (q : SProg) (S : AntimirovState q)
    {w₁ w₂ : GString kB kP} (h : w₁.last = w₂.head) :
    antimirovRun kB kP q S (w₁.concat w₂) =
      antimirovRun kB kP q (antimirovRun kB kP q S w₁) w₂ := by
  rcases w₁ with ⟨α, s₁⟩
  induction s₁ generalizing α S with
  | nil =>
    simp only [GString.last_nil] at h
    have heq : GString.concat ⟨α, []⟩ w₂ = w₂ := GString.ext h (List.nil_append _)
    rw [heq, antimirovRun_nil]
  | cons p ps ih =>
    rcases p with ⟨a, β⟩
    simp only [GString.last_cons] at h
    have hcat : GString.concat ⟨α, (a, β) :: ps⟩ w₂ = ⟨α, (a, β) :: (ps ++ w₂.steps)⟩ := rfl
    rw [hcat, antimirovRun_cons, antimirovRun_cons]
    exact ih (antimirovStep kB kP q S α a) β h

/-- Semantic equivalence of `antimirovRun` and guarded-string membership. -/
theorem exists_mem_gsProg_iff_antimirovRun (kB kP : ℕ) (q : SProg) (S : AntimirovState q)
    (w : GString kB kP) :
    (∃ r ∈ S, w ∈ gsProg kB kP r.1) ↔
      (∃ r ∈ antimirovRun kB kP q S w, eps kB r.1 w.last = true) := by
  rcases w with ⟨α, steps⟩
  induction steps generalizing α S with
  | nil =>
    simp only [antimirovRun_nil, GString.last_nil]
    constructor
    · rintro ⟨r, hr, hmem⟩
      exact ⟨r, hr, (mem_gsProg_nil_iff_eps kB kP r.1 α).mp hmem⟩
    · rintro ⟨r, hr, heps⟩
      exact ⟨r, hr, (mem_gsProg_nil_iff_eps kB kP r.1 α).mpr heps⟩
  | cons step rest ih =>
    rcases step with ⟨a, β⟩
    simp only [antimirovRun_cons, GString.last_cons]
    rw [← ih (antimirovStep kB kP q S α a) β]
    constructor
    · rintro ⟨r, hr, hmem⟩
      rcases (mem_gsProg_cons_iff_pderiv kB kP r.1 α a β rest).mp hmem with ⟨r', hr', hmem'⟩
      refine ⟨⟨r', pderiv_subset_pdClosure kB kP r.2 α a hr'⟩, ?_, hmem'⟩
      exact (mem_antimirovStep_iff kB kP q S α a _).mpr ⟨r, hr, hr'⟩
    · rintro ⟨r', hr', hmem'⟩
      rcases (mem_antimirovStep_iff kB kP q S α a r').mp hr' with ⟨r, hr, hpd⟩
      exact ⟨r, hr, (mem_gsProg_cons_iff_pderiv kB kP r.1 α a β rest).mpr ⟨r'.1, hpd, hmem'⟩⟩

/-- Solution vector `y(S) = ∑ r ∈ S, mk r.1` of the Antimirov subset DFA in `SProgQuot`. -/
def antimirovY (q : SProg) (S : AntimirovState q) : SProgQuot :=
  ∑ r ∈ S, SProgQuot.mk r.1

/-- Value of `antimirovY` at the initial state is `mk q`. -/
theorem antimirovY_init (q : SProg) : antimirovY q (antimirovInit q) = SProgQuot.mk q := by
  simp [antimirovY, antimirovInit]

/-- Algebraic transition inequality for `antimirovY`:
`â * mk p_a * y(δ(S, α, a)) ≤ y(S)`. -/
theorem antimirovY_step_le {kB kP : ℕ} {q : SProg} (hq : q.VarsLt kB kP)
    (S : AntimirovState q) (α : At kB) (a : Fin kP) :
    atomQuot α * SProgQuot.mk (.var a.val) * antimirovY q (antimirovStep kB kP q S α a) ≤
      antimirovY q S := by
  simp only [antimirovY, Finset.mul_sum]
  apply LeftHandedKA.sum_le fun r' hr' ↦ ?_
  rcases (mem_antimirovStep_iff kB kP q S α a r').mp hr' with ⟨r, hr, hpd⟩
  have hrv : r.1.VarsLt kB kP := varsLt_of_mem_pdClosure hq r.2
  exact (pderiv_le_mk hrv hpd).trans (LeftHandedKA.le_sum (f := fun x : { r // r ∈ pdClosure q } ↦
    SProgQuot.mk x.1) hr)

/-! ### Transition semigroup and Left-Handed KAT Completeness -/

/-- Transition semigroup `TransMon kB Q` for guarded-string splitting: `bot` represents
incompatible boundary atoms (`0`) and `elem α f β` represents transitions from atom `α` to atom `β`
with state transformation `f : Q → Q`. -/
inductive TransMon (kB : ℕ) (Q : Type) : Type where
  /-- Zero / incompatible boundary element. -/
  | bot
  /-- Compatible transition element `(α, f, β)`. -/
  | elem (src : At kB) (fn : Q → Q) (dst : At kB)

/-- Multiplication on `TransMon kB Q` composing compatible boundary atoms. -/
def TransMon.mul {kB : ℕ} {Q : Type} : TransMon kB Q → TransMon kB Q → TransMon kB Q
  | .elem α₁ f₁ β₁, .elem α₂ f₂ β₂ =>
    if β₁ = α₂ then .elem α₁ (f₂ ∘ f₁) β₂ else .bot
  | _, _ => .bot

instance {kB : ℕ} {Q : Type} : Semigroup (TransMon kB Q) where
  mul := TransMon.mul
  mul_assoc a b c := by
    cases a with
    | bot => rfl
    | elem α₁ f₁ β₁ =>
      cases b with
      | bot => rfl
      | elem α₂ f₂ β₂ =>
        cases c with
        | bot =>
          simp only [HMul.hMul, Mul.mul, TransMon.mul]
          split_ifs <;> rfl
        | elem α₃ f₃ β₃ =>
          simp only [HMul.hMul, Mul.mul, TransMon.mul]
          by_cases h12 : β₁ = α₂ <;> by_cases h23 : β₂ = α₃ <;> simp [h12, h23, Function.comp_assoc]

/-- Finiteness of `TransMon kB Q` whenever `Q` is finite. -/
theorem transMon_finite (kB : ℕ) (Q : Type) [Finite Q] : Finite (TransMon kB Q) := by
  let e : Option (At kB × (Q → Q) × At kB) ≃ TransMon kB Q :=
    { toFun := fun o ↦ match o with
        | none => .bot
        | some (α, f, β) => .elem α f β
      invFun := fun m ↦ match m with
        | .bot => none
        | .elem α f β => some (α, f, β)
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun m ↦ by cases m <;> rfl }
  exact Finite.of_equiv _ e

/-- Compatibility predicate `P : TransMon kB Q → SProgQuot → Prop` for a solution vector `y`. -/
def TransPred {kB : ℕ} {Q : Type} (y : Q → SProgQuot) : TransMon kB Q → SProgQuot → Prop
  | .bot, c => c = 0
  | .elem α f β, c =>
      (∀ s : Q, c * y (f s) ≤ y s) ∧ atomQuot α * c = c ∧ c * atomQuot β = c

private theorem transPred_zero {kB : ℕ} {Q : Type} (y : Q → SProgQuot) (m : TransMon kB Q) :
    TransPred y m 0 := by
  cases m with
  | bot => rfl
  | elem α f β => exact ⟨fun _ ↦ by simp, mul_zero _, zero_mul _⟩

private theorem transPred_add {kB : ℕ} {Q : Type} (y : Q → SProgQuot) (m : TransMon kB Q)
    {x₁ x₂ : SProgQuot} (h1 : TransPred y m x₁) (h2 : TransPred y m x₂) :
    TransPred y m (x₁ + x₂) := by
  cases m with
  | bot =>
    change x₁ = 0 at h1
    change x₂ = 0 at h2
    simp [TransPred, h1, h2]
  | elem α f β =>
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · rw [add_mul]
      exact sup_le (h1.1 s) (h2.1 s)
    · rw [mul_add, h1.2.1, h2.2.1]
    · rw [add_mul, h1.2.2, h2.2.2]

private theorem transPred_sum {kB : ℕ} {Q : Type} {ι : Type} (y : Q → SProgQuot)
    (m : TransMon kB Q) (s : Finset ι) (f : ι → SProgQuot)
    (hf : ∀ i ∈ s, TransPred y m (f i)) : TransPred y m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using transPred_zero y m
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact transPred_add y m (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem transPred_mul {kB : ℕ} {Q : Type} (y : Q → SProgQuot)
    (m₁ m₂ : TransMon kB Q) {x₁ x₂ : SProgQuot}
    (h1 : TransPred y m₁ x₁) (h2 : TransPred y m₂ x₂) :
    TransPred y (m₁ * m₂) (x₁ * x₂) := by
  cases m₁ with
  | bot =>
    change x₁ = 0 at h1
    change x₁ * x₂ = 0
    rw [h1, zero_mul]
  | elem α₁ f₁ β₁ =>
    cases m₂ with
    | bot =>
      change x₂ = 0 at h2
      change x₁ * x₂ = 0
      rw [h2, mul_zero]
    | elem α₂ f₂ β₂ =>
      change TransPred y (if β₁ = α₂ then .elem α₁ (f₂ ∘ f₁) β₂ else .bot) (x₁ * x₂)
      by_cases hβ : β₁ = α₂
      · simp only [hβ, ↓reduceIte, TransPred]
        refine ⟨fun s ↦ ?_, ?_, ?_⟩
        · calc (x₁ * x₂) * y ((f₂ ∘ f₁) s)
              = x₁ * (x₂ * y (f₂ (f₁ s))) := mul_assoc _ _ _
            _ ≤ x₁ * y (f₁ s) := by have h := h2.1 (f₁ s); gcongr
            _ ≤ y s := h1.1 s
        · rw [← mul_assoc, h1.2.1]
        · rw [mul_assoc, h2.2.2]
      · simp only [hβ, ↓reduceIte, TransPred]
        calc x₁ * x₂ = (x₁ * atomQuot β₁) * (atomQuot α₂ * x₂) := by rw [h1.2.2, h2.2.1]
          _ = x₁ * (atomQuot β₁ * atomQuot α₂) * x₂ := by simp only [mul_assoc]
          _ = x₁ * 0 * x₂ := by rw [atomQuot_mul_ne hβ]
          _ = 0 := by simp

private theorem transPred_idem {kB : ℕ} {Q : Type} (y : Q → SProgQuot) (e : TransMon kB Q)
    (he : e * e = e) {x : SProgQuot} (hx : TransPred y e x) :
    TransPred y e (x * x∗) := by
  cases e with
  | bot =>
    change x = 0 at hx
    change x * x∗ = 0
    rw [hx, zero_mul]
  | elem α f β =>
    have hmul : (if β = α then TransMon.elem α (f ∘ f) β else .bot) = .elem α f β := he
    have hβα : β = α := by
      by_contra hne
      simp [hne] at hmul
    subst hβα
    simp only [↓reduceIte, TransMon.elem.injEq, true_and, and_true] at hmul
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · have hfx : x * y (f s) ≤ y (f s) := by
        have hstep := hx.1 (f s)
        have hff : f (f s) = f s := congrFun hmul s
        rwa [hff] at hstep
      have hstar : x∗ * y (f s) ≤ y (f s) := LeftHandedKA.lh_kstar_mul_le_self x (y (f s)) hfx
      calc (x * x∗) * y (f s) = x * (x∗ * y (f s)) := mul_assoc _ _ _
        _ ≤ x * y (f s) := by gcongr
        _ ≤ y s := hx.1 s
    · rw [← mul_assoc, hx.2.1]
    · rw [LeftHandedKA.mul_kstar_eq_kstar_mul, mul_assoc, hx.2.2]

/-- Transition semigroup element associated to a guarded string `w` in the Antimirov DFA for `q`. -/
def transOf (kB kP : ℕ) (q : SProg) (w : GString kB kP) :
    TransMon kB (AntimirovState q) :=
  .elem w.head (fun s ↦ antimirovRun kB kP q s w) w.last

/-- `transOf` turns coalesced concatenation into semigroup multiplication. -/
theorem transOf_mul (kB kP : ℕ) (q : SProg) {w₁ w₂ : GString kB kP} (h : w₁.last = w₂.head) :
    transOf kB kP q w₁ * transOf kB kP q w₂ = transOf kB kP q (w₁.concat w₂) := by
  change (if w₁.last = w₂.head then
      TransMon.elem w₁.head ((fun s ↦ antimirovRun kB kP q s w₂) ∘
        (fun s ↦ antimirovRun kB kP q s w₁)) w₂.last
    else .bot) = .elem w₁.head (fun s ↦ antimirovRun kB kP q s (w₁.concat w₂)) (w₁.concat w₂).last
  simp only [h, ↓reduceIte, TransMon.elem.injEq, true_and]
  refine ⟨?_, (GString.last_concat h).symm⟩
  funext s
  exact (antimirovRun_concat kB kP q s h).symm

/-- Structural splitting of `mk p` over transition elements realized by guarded strings in
`gsProg kB kP p`. -/
private theorem prog_splitting {kB kP : ℕ} {q : SProg} (hq : q.VarsLt kB kP)
    {p : SProg} (hp : p.VarsLt kB kP) :
    ∃ (S : Finset (TransMon kB (AntimirovState q)))
      (a : TransMon kB (AntimirovState q) → SProgQuot),
      (∀ m ∈ S, ∃ w ∈ gsProg kB kP p, m = transOf kB kP q w) ∧
      (∀ m ∈ S, TransPred (antimirovY q) m (a m)) ∧
      SProgQuot.mk p ≤ ∑ m ∈ S, a m := by
  classical
  have : Finite (TransMon kB (AntimirovState q)) := transMon_finite kB (AntimirovState q)
  induction p with
  | var n =>
    have hn : n < kP := hp
    let a₀ : Fin kP := ⟨n, hn⟩
    let mkM : At kB × At kB → TransMon kB (AntimirovState q) :=
      fun p ↦ transOf kB kP q ⟨p.1, [(a₀, p.2)]⟩
    let S : Finset (TransMon kB (AntimirovState q)) := Finset.univ.image mkM
    let a : TransMon kB (AntimirovState q) → SProgQuot := fun m ↦
      match m with
      | .bot => 0
      | .elem α _ β => atomQuot α * SProgQuot.mk (.var n) * atomQuot β
    have hinj : Function.Injective mkM := by
      intro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
      simp only [mkM, transOf, GString.last_cons, GString.last_nil, TransMon.elem.injEq] at h
      exact Prod.ext h.1 h.2.2
    refine ⟨S, a, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨α, β⟩, _, rfl⟩
      refine ⟨⟨α, [(a₀, β)]⟩, ?_, rfl⟩
      simp only [gsProg_var, hn, ↓reduceDIte]
      exact ⟨β, rfl⟩
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨α, β⟩, _, rfl⟩
      simp only [mkM, transOf, GString.last_cons, GString.last_nil, a, TransPred]
      refine ⟨fun s ↦ ?_, ?_, ?_⟩
      · rw [antimirovRun_cons, antimirovRun_nil]
        calc atomQuot α * SProgQuot.mk (.var n) * atomQuot β *
              antimirovY q (antimirovStep kB kP q s α a₀)
            ≤ atomQuot α * SProgQuot.mk (.var n) * 1 *
              antimirovY q (antimirovStep kB kP q s α a₀) := by
              gcongr
              exact atomQuot_le_one β
          _ = atomQuot α * SProgQuot.mk (.var a₀.val) *
              antimirovY q (antimirovStep kB kP q s α a₀) := by rw [mul_one]
          _ ≤ antimirovY q s := antimirovY_step_le hq s α a₀
      · rw [← mul_assoc, ← mul_assoc, atomQuot_mul_self]
      · rw [mul_assoc, atomQuot_mul_self]
    · have hsum : (∑ m ∈ S, a m) = ∑ p : At kB × At kB, a (mkM p) :=
        Finset.sum_image (fun x _ y _ h ↦ hinj h)
      rw [hsum, Fintype.sum_prod_type]
      have hval : (∑ α : At kB, ∑ β : At kB, a (mkM (α, β))) = SProgQuot.mk (.var n) := by
        calc (∑ α : At kB, ∑ β : At kB, a (mkM (α, β)))
            = ∑ α : At kB, ∑ β : At kB, (atomQuot α * SProgQuot.mk (.var n) * atomQuot β) := by
              simp [a, mkM, transOf]
          _ = ∑ α : At kB, (atomQuot α * SProgQuot.mk (.var n) * ∑ β : At kB, atomQuot β) := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.mul_sum]
          _ = SProgQuot.mk (.var n) := by
              simp only [sum_atomQuot, mul_one]
              rw [← Finset.sum_mul, sum_atomQuot, one_mul]
      rw [hval]
  | ofTest b =>
    let F : Finset (At kB) := Finset.univ.filter (fun α ↦ evalAt b α = true)
    let mkM : At kB → TransMon kB (AntimirovState q) := fun α ↦ transOf kB kP q ⟨α, []⟩
    let S : Finset (TransMon kB (AntimirovState q)) := F.image mkM
    let a : TransMon kB (AntimirovState q) → SProgQuot := fun m ↦
      match m with
      | .bot => 0
      | .elem α _ _ => atomQuot α
    have hinj : Function.Injective mkM := by
      intro α₁ α₂ h
      simp only [mkM, transOf, TransMon.elem.injEq] at h
      exact h.1
    refine ⟨S, a, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨α, hα, rfl⟩
      exact ⟨⟨α, []⟩, ⟨rfl, (Finset.mem_filter.mp hα).2⟩, rfl⟩
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨α, _, rfl⟩
      simp only [mkM, transOf, GString.last_nil, a, TransPred]
      refine ⟨fun s ↦ ?_, atomQuot_mul_self α, atomQuot_mul_self α⟩
      rw [antimirovRun_nil]
      calc atomQuot α * antimirovY q s ≤ 1 * antimirovY q s := by
            gcongr
            exact atomQuot_le_one α
        _ = antimirovY q s := one_mul _
    · have hsum : (∑ m ∈ S, a m) = ∑ α ∈ F, atomQuot α :=
        Finset.sum_image (fun x _ y _ h ↦ hinj h)
      rw [hsum, mk_ofTest_eq_sum hp, Finset.sum_filter]
  | choice p₁ p₂ ih1 ih2 =>
    obtain ⟨S₁, a₁, hS1, ha1, hle1⟩ := ih1 hp.1
    obtain ⟨S₂, a₂, hS2, ha2, hle2⟩ := ih2 hp.2
    let a : TransMon kB (AntimirovState q) → SProgQuot := fun m ↦
      (if m ∈ S₁ then a₁ m else 0) + (if m ∈ S₂ then a₂ m else 0)
    refine ⟨S₁ ∪ S₂, a, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases hS1 m h1 with ⟨w, hw, rfl⟩
        exact ⟨w, Or.inl hw, rfl⟩
      · rcases hS2 m h2 with ⟨w, hw, rfl⟩
        exact ⟨w, Or.inr hw, rfl⟩
    · intro m _
      apply transPred_add
      · split_ifs with h1
        · exact ha1 m h1
        · exact transPred_zero _ m
      · split_ifs with h2
        · exact ha2 m h2
        · exact transPred_zero _ m
    · rw [SProgQuot.mk_choice]
      apply sup_le
      · refine hle1.trans (LeftHandedKA.sum_le fun m hm ↦ ?_)
        have hle : a₁ m ≤ a m := by
          simp only [a, hm, ↓reduceIte]
          exact le_sup_left
        exact hle.trans (LeftHandedKA.le_sum (f := a) (Finset.mem_union_left S₂ hm))
      · refine hle2.trans (LeftHandedKA.sum_le fun m hm ↦ ?_)
        have hle : a₂ m ≤ a m := by
          simp only [a, hm, ↓reduceIte]
          exact le_sup_right
        exact hle.trans (LeftHandedKA.le_sum (f := a) (Finset.mem_union_right S₁ hm))
  | seq p₁ p₂ ih1 ih2 =>
    obtain ⟨S₁, a₁, hS1, ha1, hle1⟩ := ih1 hp.1
    obtain ⟨S₂, a₂, hS2, ha2, hle2⟩ := ih2 hp.2
    let P : Finset (TransMon kB (AntimirovState q) × TransMon kB (AntimirovState q)) := S₁ ×ˢ S₂
    let S : Finset (TransMon kB (AntimirovState q)) :=
      (P.image (fun x ↦ x.1 * x.2)).filter (· ≠ .bot)
    let a : TransMon kB (AntimirovState q) → SProgQuot := fun m ↦
      ∑ x ∈ P.filter (fun x ↦ x.1 * x.2 = m), a₁ x.1 * a₂ x.2
    refine ⟨S, a, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨himg, hne⟩
      rcases Finset.mem_image.mp himg with ⟨⟨m₁, m₂⟩, hx, rfl⟩
      rcases Finset.mem_product.mp hx with ⟨hm1, hm2⟩
      rcases hS1 m₁ hm1 with ⟨w₁, hw₁, rfl⟩
      rcases hS2 m₂ hm2 with ⟨w₂, hw₂, rfl⟩
      have h12 : w₁.last = w₂.head := by
        by_contra hdiff
        apply hne
        change (if w₁.last = w₂.head then _ else TransMon.bot) = .bot
        simp [hdiff]
      exact ⟨w₁.concat w₂, ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩, transOf_mul kB kP q h12⟩
    · intro m _
      apply transPred_sum
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxP, hxeq⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
      rw [← hxeq]
      exact transPred_mul (antimirovY q) x.1 x.2 (ha1 x.1 hx1) (ha2 x.2 hx2)
    · rw [SProgQuot.mk_seq]
      calc SProgQuot.mk p₁ * SProgQuot.mk p₂
          ≤ (∑ m₁ ∈ S₁, a₁ m₁) * (∑ m₂ ∈ S₂, a₂ m₂) := mul_le_mul' hle1 hle2
        _ = ∑ x ∈ P, a₁ x.1 * a₂ x.2 := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
        _ ≤ ∑ m ∈ S, a m := by
            apply LeftHandedKA.sum_le fun x hx ↦ ?_
            rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
            by_cases hbot : x.1 * x.2 = .bot
            · have hz : a₁ x.1 * a₂ x.2 = 0 := by
                have hpr := transPred_mul (antimirovY q) x.1 x.2 (ha1 x.1 hx1) (ha2 x.2 hx2)
                rw [hbot] at hpr
                exact hpr
              rw [hz]
              exact zero_le
            · have hmS : x.1 * x.2 ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hbot⟩
              have hxF : x ∈ P.filter (fun y ↦ y.1 * y.2 = x.1 * x.2) :=
                Finset.mem_filter.mpr ⟨hx, rfl⟩
              exact (LeftHandedKA.le_sum (f := fun y ↦ a₁ y.1 * a₂ y.2) hxF).trans
                (LeftHandedKA.le_sum (f := a) hmS)
  | plus p₁ ih =>
    obtain ⟨S₁, a₁, hS1, ha1, hle1⟩ := ih hp
    let Tset : Set (TransMon kB (AntimirovState q)) :=
      { m | m = .bot ∨ ∃ w ∈ gsPlus (gsProg kB kP p₁), m = transOf kB kP q w }
    let T : Finset (TransMon kB (AntimirovState q)) := (Set.toFinite Tset).toFinset
    have hmemT : ∀ m, m ∈ T ↔ m = .bot ∨ ∃ w ∈ gsPlus (gsProg kB kP p₁), m = transOf kB kP q w :=
      fun m ↦ Set.Finite.mem_toFinset _
    have hS1T : S₁ ⊆ T := by
      intro m hm
      rw [hmemT]
      rcases hS1 m hm with ⟨w, hw, rfl⟩
      exact Or.inr ⟨w, subset_gsPlus _ hw, rfl⟩
    have hTclosed : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T := by
      intro x hx y hy
      rw [hmemT] at hx hy ⊢
      rcases hx with rfl | ⟨w₁, hw₁, rfl⟩
      · exact Or.inl rfl
      · rcases hy with rfl | ⟨w₂, hw₂, rfl⟩
        · exact Or.inl rfl
        · by_cases h12 : w₁.last = w₂.head
          · rw [transOf_mul kB kP q h12]
            exact Or.inr ⟨w₁.concat w₂, gsPlus_coalesce_subset _ ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩, rfl⟩
          · left
            change (if w₁.last = w₂.head then _ else TransMon.bot) = .bot
            simp [h12]
    let a' : TransMon kB (AntimirovState q) → SProgQuot := fun m ↦ if m ∈ S₁ then a₁ m else 0
    have ha'P : ∀ m ∈ T, TransPred (antimirovY q) m (a' m) := by
      intro m _
      simp only [a']
      split_ifs with hm
      · exact ha1 m hm
      · exact transPred_zero _ m
    have hle1' : SProgQuot.mk p₁ ≤ ∑ m ∈ T, a' m := by
      refine hle1.trans (LeftHandedKA.sum_le fun m hm ↦ ?_)
      have heq : a₁ m = a' m := by simp [a', hm]
      rw [heq]
      exact LeftHandedKA.le_sum (f := a') (hS1T hm)
    obtain ⟨b, hbP, hble⟩ := semigroup_star_splitting (TransPred (antimirovY q))
      (transPred_zero _) (fun m _ _ h1 h2 ↦ transPred_add _ m h1 h2)
      (fun m₁ m₂ _ _ h1 h2 ↦ transPred_mul _ m₁ m₂ h1 h2)
      (fun e he _ hx ↦ transPred_idem _ e he hx) T hTclosed a' ha'P
    let c : TransMon kB (AntimirovState q) → SProgQuot := fun m ↦
      a' m + ∑ x ∈ (T ×ˢ T).filter (fun x ↦ x.1 * x.2 = m), a' x.1 * b x.2
    let S : Finset (TransMon kB (AntimirovState q)) := T.filter (· ≠ .bot)
    refine ⟨S, c, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmT, hne⟩
      rcases (hmemT m).mp hmT with rfl | hw
      · exact (hne rfl).elim
      · exact hw
    · intro m hm
      have hmT : m ∈ T := (Finset.mem_filter.mp hm).1
      apply transPred_add _ m (ha'P m hmT)
      apply transPred_sum
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxTT, hxeq⟩
      rcases Finset.mem_product.mp hxTT with ⟨hx1, hx2⟩
      rw [← hxeq]
      exact transPred_mul (antimirovY q) x.1 x.2 (ha'P x.1 hx1) (hbP x.2 hx2)
    · have hcP : ∀ m ∈ T, TransPred (antimirovY q) m (c m) := by
        intro m hmT
        apply transPred_add _ m (ha'P m hmT)
        apply transPred_sum
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxTT, hxeq⟩
        rcases Finset.mem_product.mp hxTT with ⟨hx1, hx2⟩
        rw [← hxeq]
        exact transPred_mul (antimirovY q) x.1 x.2 (ha'P x.1 hx1) (hbP x.2 hx2)
      have hplus_le : SProgQuot.mk (.plus p₁) ≤ ∑ m ∈ T, c m := by
        rw [SProgQuot.mk_plus]
        calc SProgQuot.mk p₁ * (SProgQuot.mk p₁)∗
            ≤ (∑ m ∈ T, a' m) * (∑ m ∈ T, a' m)∗ :=
              mul_le_mul' hle1' (LeftHandedKA.kstar_mono hle1')
          _ ≤ (∑ m ∈ T, a' m) * (1 + ∑ m ∈ T, b m) := by gcongr
          _ = (∑ m ∈ T, a' m) + (∑ m₁ ∈ T, a' m₁) * (∑ m₂ ∈ T, b m₂) := by
              rw [mul_add, mul_one]
          _ ≤ ∑ m ∈ T, c m := by
              apply sup_le
              · apply LeftHandedKA.sum_le fun m hm ↦ ?_
                exact le_sup_left.trans (LeftHandedKA.le_sum (f := c) hm)
              · rw [Finset.sum_mul_sum, ← Finset.sum_product']
                apply LeftHandedKA.sum_le fun x hx ↦ ?_
                rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
                have hmT : x.1 * x.2 ∈ T := hTclosed x.1 hx1 x.2 hx2
                have hxF : x ∈ (T ×ˢ T).filter (fun y ↦ y.1 * y.2 = x.1 * x.2) :=
                  Finset.mem_filter.mpr ⟨hx, rfl⟩
                have h1 : a' x.1 * b x.2 ≤ c (x.1 * x.2) :=
                  (LeftHandedKA.le_sum (f := fun y ↦ a' y.1 * b y.2) hxF).trans le_sup_right
                exact h1.trans (LeftHandedKA.le_sum (f := c) hmT)
      refine hplus_le.trans (LeftHandedKA.sum_le fun m hmT ↦ ?_)
      by_cases hbot : m = .bot
      · subst hbot
        have hz : c .bot = 0 := hcP .bot hmT
        rw [hz]
        exact zero_le
      · exact LeftHandedKA.le_sum (f := c) (Finset.mem_filter.mpr ⟨hmT, hbot⟩)

/-- **Left-Handed KAT Completeness** for $\mathsf{S}$: if `p` and `q` use test variables `< kB`
and program variables `< kP` and `gsProg kB kP p ⊆ gsProg kB kP q`, then `ProgLe p q`. -/
theorem left_handed_kat_completeness {kB kP : ℕ} {p q : SProg}
    (hp : p.VarsLt kB kP) (hq : q.VarsLt kB kP)
    (hsub : gsProg kB kP p ⊆ gsProg kB kP q) : ProgLe p q := by
  rw [← SProgQuot.mk_le_mk_iff]
  obtain ⟨S, a, hS, ha, hple⟩ := prog_splitting hq hp
  rw [← antimirovY_init q]
  refine hple.trans (LeftHandedKA.sum_le fun m hm ↦ ?_)
  rcases hS m hm with ⟨w, hwp, rfl⟩
  have hwq : w ∈ gsProg kB kP q := hsub hwp
  have hex : ∃ r ∈ antimirovInit q, w ∈ gsProg kB kP r.1 :=
    ⟨⟨q, Finset.mem_insert_self q (pdSupport q)⟩, Finset.mem_singleton_self _, hwq⟩
  rcases (exists_mem_gsProg_iff_antimirovRun kB kP q (antimirovInit q) w).mp hex with
    ⟨r, hrRun, heps⟩
  have hrv : r.1.VarsLt kB kP := varsLt_of_mem_pdClosure hq r.2
  have hlast : atomQuot w.last ≤ antimirovY q (antimirovRun kB kP q (antimirovInit q) w) :=
    (eps_le_mk hrv heps).trans
      (LeftHandedKA.le_sum (f := fun x : { r // r ∈ pdClosure q } ↦ SProgQuot.mk x.1) hrRun)
  have hP := ha (transOf kB kP q w) hm
  calc a (transOf kB kP q w)
      = a (transOf kB kP q w) * atomQuot w.last := hP.2.2.symm
    _ ≤ a (transOf kB kP q w) * antimirovY q (antimirovRun kB kP q (antimirovInit q) w) := by
        gcongr
    _ ≤ antimirovY q (antimirovInit q) := hP.1 (antimirovInit q)

end Papers.arxiv_2209_10610
