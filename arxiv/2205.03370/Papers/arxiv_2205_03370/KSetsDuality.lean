module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2205_03370.Defs

import Mathlib.Data.Finset.Max

/-!
# $k$-Sets and Planar Point–Line Duality

This module formalizes hyperplane-separable $k$-sets (`Definition \ref{sec:anexoExtensionMultidim}`
/ Definition B.3) and planar point–line duality from Appendix B of Porras, Domínguez, Morales, and
Pineda (`arXiv:2205.03370`, `arXiv.tex`, lines 952–964).

## Source correspondence

- Definition B.3 (`arXiv.tex`, lines 952–954): hyperplane-separable $k$-sets `IsKSet`, finite
  $k$-set count `kSetCount`, binomial upper bound `kSetCount_le_choose`, complement symmetry
  `kSetCount_sub_symm`, and worst-case maximum $k$-set count `maxKSetCount`.
- Planar point–line duality (`arXiv.tex`, line 962): `dualLine`, incidence and strict-inequality
  symmetry (`pointLiesOnLine_comm`, `pointLiesBelowLine_comm`, `pointLiesAboveLine_comm`,
  `lineLiesAbovePoint_comm`, `lineLiesBelowPoint_comm`), `dualPointVec`, `dualPointFinset`,
  `dualUpperFinset`, `dualLowerFinset`, `isKSet_dualUpperFinset`, `isKSet_dualLowerFinset`, and
  the exact correspondence `isKSet_dualPointFinset_iff_primal_score` between $k$-sets of dual
  points and primal line-arrangement scores.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

private lemma ncard_setOf_eq_card_filter_local {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Set.ncard {a : α | p a} = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter p)]; congr 1; ext a; simp

/-! ### 1. Hyperplane-Separable $k$-Sets -/

section KSets
variable {D : Type*} [Fintype D]

/-- A subset `A` of a finite point set `T` in `D → ℝ` is a `k`-set of `T` if `A ⊆ T`,
`A.card = k`, and there exists an affine hyperplane strictly separating `A` from `T \ A`. -/
def IsKSet (T : Finset (D → ℝ)) (k : ℕ) (A : Finset (D → ℝ)) : Prop :=
  A ⊆ T ∧ A.card = k ∧ ∃ (α : D → ℝ) (β : ℝ),
    (∀ x ∈ A, α ⬝ᵥ x < β) ∧ (∀ x ∈ T \ A, β < α ⬝ᵥ x)

theorem isKSet_def (T : Finset (D → ℝ)) (k : ℕ) :
    IsKSet T k = fun A ↦ A ⊆ T ∧ A.card = k ∧ ∃ (α : D → ℝ) (β : ℝ),
      (∀ x ∈ A, α ⬝ᵥ x < β) ∧ (∀ x ∈ T \ A, β < α ⬝ᵥ x) := by rfl

@[simp, grind =]
theorem isKSet_iff (T : Finset (D → ℝ)) (k : ℕ) (A : Finset (D → ℝ)) :
    IsKSet T k A ↔ A ⊆ T ∧ A.card = k ∧ ∃ (α : D → ℝ) (β : ℝ),
      (∀ x ∈ A, α ⬝ᵥ x < β) ∧ (∀ x ∈ T \ A, β < α ⬝ᵥ x) := by rfl

theorem IsKSet.subset {T A : Finset (D → ℝ)} {k : ℕ} (h : IsKSet T k A) : A ⊆ T := h.1
theorem IsKSet.card_eq {T A : Finset (D → ℝ)} {k : ℕ} (h : IsKSet T k A) : A.card = k := h.2.1
theorem IsKSet.le_card {T A : Finset (D → ℝ)} {k : ℕ} (h : IsKSet T k A) : k ≤ T.card :=
  h.2.1 ▸ Finset.card_le_card h.1

theorem IsKSet.compl {T A : Finset (D → ℝ)} {k : ℕ} (h : IsKSet T k A) :
    IsKSet T (T.card - k) (T \ A) := by
  classical
  rcases h with ⟨hAT, hcard, α, β, hA, hcompl⟩
  refine ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAT, hcard],
    -α, -β, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [neg_dotProduct]; linarith [hcompl x hx]
  · rw [Finset.sdiff_sdiff_eq_self hAT] at hx
    simp only [neg_dotProduct]; linarith [hA x hx]

theorem isKSet_zero_empty (T : Finset (D → ℝ)) : IsKSet T 0 ∅ :=
  ⟨Finset.empty_subset T, Finset.card_empty, 0, -1, by simp, fun _ _ ↦ by simp⟩

theorem isKSet_card_self (T : Finset (D → ℝ)) : IsKSet T T.card T := by
  classical
  exact ⟨Finset.Subset.refl T, rfl, 0, 1, fun _ _ ↦ by simp, by simp⟩

/-- Number of `k`-sets of a finite point set `T` in `D → ℝ`. -/
noncomputable def kSetCount (T : Finset (D → ℝ)) (k : ℕ) : ℕ :=
  Set.ncard {A : Finset (D → ℝ) | IsKSet T k A}

theorem kSetCount_def :
    kSetCount (D := D) = fun T k ↦ Set.ncard {A : Finset (D → ℝ) | IsKSet T k A} := by rfl

theorem kSetCount_apply (T : Finset (D → ℝ)) (k : ℕ) :
    kSetCount T k = Set.ncard {A : Finset (D → ℝ) | IsKSet T k A} := by rfl

theorem kSetCount_le_choose (T : Finset (D → ℝ)) (k : ℕ) :
    kSetCount T k ≤ T.card.choose k := by
  have hsub : {A : Finset (D → ℝ) | IsKSet T k A} ⊆ (T.powersetCard k : Set (Finset (D → ℝ))) :=
    fun A ⟨hAT, hcard, _⟩ ↦ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hAT, hcard⟩)
  calc
    kSetCount T k ≤ (T.powersetCard k : Set (Finset (D → ℝ))).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (T.powersetCard k).card := Set.ncard_coe_finset _
    _ = T.card.choose k := Finset.card_powersetCard k T

@[simp] theorem kSetCount_zero (T : Finset (D → ℝ)) : kSetCount T 0 = 1 := by
  have heq : {A : Finset (D → ℝ) | IsKSet T 0 A} = {∅} := by
    ext A; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Finset.card_eq_zero.mp h.card_eq, fun e ↦ e ▸ isKSet_zero_empty T⟩
  rw [kSetCount_apply, heq, Set.ncard_singleton]

@[simp] theorem kSetCount_card (T : Finset (D → ℝ)) : kSetCount T T.card = 1 := by
  have heq : {A : Finset (D → ℝ) | IsKSet T T.card A} = {T} := by
    ext A; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Finset.eq_of_subset_of_card_le h.subset h.card_eq.symm.le,
      fun e ↦ e ▸ isKSet_card_self T⟩
  rw [kSetCount_apply, heq, Set.ncard_singleton]

@[simp] theorem kSetCount_of_card_lt (T : Finset (D → ℝ)) {k : ℕ} (hk : T.card < k) :
    kSetCount T k = 0 := by
  have heq : {A : Finset (D → ℝ) | IsKSet T k A} = ∅ := by
    ext A; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ (h.le_card.trans_lt hk).false
  rw [kSetCount_apply, heq, Set.ncard_empty]

theorem kSetCount_sub_symm (T : Finset (D → ℝ)) {k : ℕ} (hk : k ≤ T.card) :
    kSetCount T (T.card - k) = kSetCount T k := by
  classical
  rw [kSetCount_apply, kSetCount_apply]
  refine Set.ncard_congr (fun A _ ↦ T \ A) ?_ ?_ ?_
  · intro A hA
    have hc := hA.compl
    rwa [show T.card - (T.card - k) = k by omega] at hc
  · intro A₁ A₂ hA₁ hA₂ heq
    have := congr_arg (fun B ↦ T \ B) heq
    simpa [Finset.sdiff_sdiff_eq_self hA₁.subset, Finset.sdiff_sdiff_eq_self hA₂.subset] using this
  · exact fun B hB ↦ ⟨T \ B, hB.compl, Finset.sdiff_sdiff_eq_self hB.subset⟩

end KSets

/-- Worst-case maximum number of `k`-sets over all `n`-element point sets `T` in `D → ℝ`. -/
noncomputable def maxKSetCount (D : Type*) [Fintype D] (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ T : Finset (D → ℝ), T.card = n ∧ kSetCount T k = m}

theorem maxKSetCount_def (D : Type*) [Fintype D] :
    maxKSetCount D =
      fun n k ↦ sSup {m : ℕ | ∃ T : Finset (D → ℝ), T.card = n ∧ kSetCount T k = m} := by rfl

theorem maxKSetCount_apply (D : Type*) [Fintype D] (n k : ℕ) :
    maxKSetCount D n k =
      sSup {m : ℕ | ∃ T : Finset (D → ℝ), T.card = n ∧ kSetCount T k = m} := by rfl

theorem bddAbove_kSetCount_range (D : Type*) [Fintype D] (n k : ℕ) :
    BddAbove {m : ℕ | ∃ T : Finset (D → ℝ), T.card = n ∧ kSetCount T k = m} :=
  ⟨n.choose k, fun _ ⟨T, hcard, hm⟩ ↦ hm ▸ hcard ▸ kSetCount_le_choose T k⟩

theorem nonempty_kSetCount_range (D : Type*) [Fintype D] [Nonempty D] (n k : ℕ) :
    {m : ℕ | ∃ T : Finset (D → ℝ), T.card = n ∧ kSetCount T k = m}.Nonempty := by
  classical
  obtain ⟨d₀⟩ := ‹Nonempty D›
  let emb : ℕ ↪ (D → ℝ) :=
    ⟨fun i ↦ Pi.single d₀ (i : ℝ), fun i j hij ↦ by simpa using congr_fun hij d₀⟩
  exact ⟨kSetCount ((Finset.range n).map emb) k, (Finset.range n).map emb, by simp, rfl⟩

theorem kSetCount_le_maxKSetCount {D : Type*} [Fintype D] (T : Finset (D → ℝ)) (k : ℕ) :
    kSetCount T k ≤ maxKSetCount D T.card k := by
  rw [maxKSetCount_apply]; exact le_csSup (bddAbove_kSetCount_range D T.card k) ⟨T, rfl, rfl⟩

theorem maxKSetCount_le_choose (D : Type*) [Fintype D] (n k : ℕ) :
    maxKSetCount D n k ≤ n.choose k := by
  rw [maxKSetCount_apply]
  rcases Set.eq_empty_or_nonempty
      {m : ℕ | ∃ T : Finset (D → ℝ), T.card = n ∧ kSetCount T k = m} with hemp | hne
  · simp [hemp]
  · exact csSup_le hne fun _ ⟨T, hcard, hm⟩ ↦ hm ▸ hcard ▸ kSetCount_le_choose T k

theorem exists_kSetCount_eq_maxKSetCount (D : Type*) [Fintype D] [Nonempty D] (n k : ℕ) :
    ∃ T : Finset (D → ℝ), T.card = n ∧ kSetCount T k = maxKSetCount D n k := by
  rw [maxKSetCount_apply]
  exact Nat.sSup_mem (nonempty_kSetCount_range D n k) (bddAbove_kSetCount_range D n k)

/-! ### 2. Planar Point–Line Duality -/

section PlanarDuality

/-- Planar dual line `z ↦ p.1 * z - p.2` associated with a point `p = (z̃, t̃) : ℝ × ℝ`. -/
def dualLine (p : ℝ × ℝ) (z : ℝ) : ℝ := affineLineEval p.1 p.2 z

theorem dualLine_def : dualLine = fun p z ↦ affineLineEval p.1 p.2 z := by rfl

@[simp, grind =]
theorem dualLine_apply (p : ℝ × ℝ) (z : ℝ) : dualLine p z = p.1 * z - p.2 := by simp [dualLine_def]

theorem pointLiesOnLine_comm (p q : ℝ × ℝ) :
    PointLiesOnLine p.1 p.2 q ↔ PointLiesOnLine q.1 q.2 p := by
  simp only [pointLiesOnLine_iff, affineLineEval_apply]; constructor <;> intro h <;> linarith

theorem pointLiesBelowLine_comm (p q : ℝ × ℝ) :
    PointLiesBelowLine p.1 p.2 q ↔ PointLiesBelowLine q.1 q.2 p := by
  simp only [pointLiesBelowLine_iff, affineLineEval_apply]; constructor <;> intro h <;> linarith

theorem pointLiesAboveLine_comm (p q : ℝ × ℝ) :
    PointLiesAboveLine p.1 p.2 q ↔ PointLiesAboveLine q.1 q.2 p := by
  simp only [pointLiesAboveLine_iff, affineLineEval_apply]; constructor <;> intro h <;> linarith

theorem lineLiesAbovePoint_comm (p q : ℝ × ℝ) :
    LineLiesAbovePoint p.1 p.2 q ↔ LineLiesAbovePoint q.1 q.2 p := by
  simp only [lineLiesAbovePoint_iff_pointLiesBelowLine]; exact pointLiesBelowLine_comm p q

theorem lineLiesBelowPoint_comm (p q : ℝ × ℝ) :
    LineLiesBelowPoint p.1 p.2 q ↔ LineLiesBelowPoint q.1 q.2 p := by
  simp only [lineLiesBelowPoint_iff_pointLiesAboveLine]; exact pointLiesAboveLine_comm p q

/-- Dual point `![ω, b] : Fin 2 → ℝ` representing the primal affine line `t = ω * z - b`. -/
def dualPointVec (ω b : ℝ) : Fin 2 → ℝ := ![ω, b]

theorem dualPointVec_def : dualPointVec = fun ω b ↦ ![ω, b] := by rfl

@[simp] theorem dualPointVec_zero (ω b : ℝ) : dualPointVec ω b 0 = ω := by rfl
@[simp] theorem dualPointVec_one (ω b : ℝ) : dualPointVec ω b 1 = b := by rfl

/-- Finite set of dual points `{![Ω s, b s] | s : S}` associated with `(Ω, b)`. -/
noncomputable def dualPointFinset {S : Type*} [Fintype S] (Ω b : S → ℝ) : Finset (Fin 2 → ℝ) := by
  classical
  exact Finset.univ.image (fun s : S ↦ dualPointVec (Ω s) (b s))

theorem mem_dualPointFinset_iff {S : Type*} [Fintype S] (Ω b : S → ℝ) (x : Fin 2 → ℝ) :
    x ∈ dualPointFinset Ω b ↔ ∃ s : S, dualPointVec (Ω s) (b s) = x := by
  classical
  simp [dualPointFinset]

theorem card_dualPointFinset {S : Type*} [Fintype S] {Ω b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) :
    (dualPointFinset Ω b).card = Fintype.card S := by
  classical
  unfold dualPointFinset
  rw [Finset.card_image_of_injective _ fun s₁ s₂ h ↦
    hinj (Prod.ext (congr_fun h 0) (congr_fun h 1)), Finset.card_univ]

/-- Subset of dual points corresponding to lines lying strictly above a primal point `q`. -/
noncomputable def dualUpperFinset {S : Type*} [Fintype S] (Ω b : S → ℝ) (q : ℝ × ℝ) :
    Finset (Fin 2 → ℝ) := by
  classical
  exact (Finset.univ.filter (fun s : S ↦ LineLiesAbovePoint (Ω s) (b s) q)).image
    (fun s : S ↦ dualPointVec (Ω s) (b s))

/-- Subset of dual points corresponding to lines lying strictly below a primal point `q`. -/
noncomputable def dualLowerFinset {S : Type*} [Fintype S] (Ω b : S → ℝ) (q : ℝ × ℝ) :
    Finset (Fin 2 → ℝ) := by
  classical
  exact (Finset.univ.filter (fun s : S ↦ LineLiesBelowPoint (Ω s) (b s) q)).image
    (fun s : S ↦ dualPointVec (Ω s) (b s))

theorem card_dualUpperFinset {S : Type*} [Fintype S] {Ω b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) (q : ℝ × ℝ) :
    (dualUpperFinset Ω b q).card = upperLineScore Ω b q := by
  classical
  unfold dualUpperFinset
  rw [Finset.card_image_of_injective _ fun s₁ s₂ h ↦
    hinj (Prod.ext (congr_fun h 0) (congr_fun h 1)), upperLineScore_apply,
    ncard_setOf_eq_card_filter_local]
  congr 1; ext s; simp [lineLiesAbovePoint_iff]

theorem card_dualLowerFinset {S : Type*} [Fintype S] {Ω b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) (q : ℝ × ℝ) :
    (dualLowerFinset Ω b q).card = lowerLineScore Ω b q := by
  classical
  unfold dualLowerFinset
  rw [Finset.card_image_of_injective _ fun s₁ s₂ h ↦
    hinj (Prod.ext (congr_fun h 0) (congr_fun h 1)), lowerLineScore_apply,
    ncard_setOf_eq_card_filter_local]
  congr 1; ext s; simp [lineLiesBelowPoint_iff]

private lemma dualLowerFinset_eq_sdiff {S : Type*} [Fintype S]
    {Ω b : S → ℝ} (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) {q : ℝ × ℝ}
    (hoff : ¬ PointBelongsToLineFamily Ω b q) :
    dualLowerFinset Ω b q = dualPointFinset Ω b \ dualUpperFinset Ω b q := by
  classical
  have hinj_vec : Function.Injective (fun s : S ↦ dualPointVec (Ω s) (b s)) :=
    fun s₁ s₂ h ↦ hinj (Prod.ext (congr_fun h 0) (congr_fun h 1))
  ext x; simp only [Finset.mem_sdiff, mem_dualPointFinset_iff, dualLowerFinset, dualUpperFinset,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hlow, rfl⟩
    refine ⟨⟨s, rfl⟩, fun ⟨s', hup, heq⟩ ↦ ?_⟩
    cases hinj_vec heq
    rw [lineLiesBelowPoint_iff] at hlow; rw [lineLiesAbovePoint_iff] at hup; linarith
  · rintro ⟨⟨s, rfl⟩, hnotup⟩
    refine ⟨s, (lineLiesBelowPoint_iff _ _ _).mpr ?_, rfl⟩
    rcases lt_trichotomy (affineLineEval (Ω s) (b s) q.1) q.2 with h | h | h
    · exact h
    · exact False.elim (hoff ((pointBelongsToLineFamily_iff Ω b q).mpr ⟨s, h.symm⟩))
    · exact False.elim (hnotup ⟨s, (lineLiesAbovePoint_iff _ _ _).mpr h, rfl⟩)

/-- For any primal point `q` off `(Ω, b)`, `dualUpperFinset Ω b q` is a `k`-set of
`dualPointFinset Ω b` with `k = upperLineScore Ω b q`. -/
theorem isKSet_dualUpperFinset {S : Type*} [Fintype S] {Ω b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) {q : ℝ × ℝ}
    (hoff : ¬ PointBelongsToLineFamily Ω b q) :
    IsKSet (dualPointFinset Ω b) (upperLineScore Ω b q) (dualUpperFinset Ω b q) := by
  classical
  refine ⟨fun x hx ↦ ?_, card_dualUpperFinset hinj q, ![-q.1, 1], -q.2, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    exact (mem_dualPointFinset_iff Ω b _).mpr ⟨s, rfl⟩
  · rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have habove : q.2 < Ω s * q.1 - b s := by
      simpa [lineLiesAbovePoint_iff] using (Finset.mem_filter.mp hs).2
    simp only [Fin.sum_univ_two, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      dualPointVec_zero, dualPointVec_one]; linarith
  · rw [← dualLowerFinset_eq_sdiff hinj hoff] at hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hbelow : Ω s * q.1 - b s < q.2 := by
      simpa [lineLiesBelowPoint_iff] using (Finset.mem_filter.mp hs).2
    simp only [Fin.sum_univ_two, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      dualPointVec_zero, dualPointVec_one]; linarith

/-- For any primal point `q` off `(Ω, b)`, `dualLowerFinset Ω b q` is a `k`-set of
`dualPointFinset Ω b` with `k = lowerLineScore Ω b q`. -/
theorem isKSet_dualLowerFinset {S : Type*} [Fintype S] {Ω b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) {q : ℝ × ℝ}
    (hoff : ¬ PointBelongsToLineFamily Ω b q) :
    IsKSet (dualPointFinset Ω b) (lowerLineScore Ω b q) (dualLowerFinset Ω b q) := by
  classical
  have hc := (isKSet_dualUpperFinset hinj hoff).compl
  rw [← dualLowerFinset_eq_sdiff hinj hoff] at hc
  rwa [hc.card_eq.symm, card_dualLowerFinset hinj q] at hc

private lemma exists_nonvertical_separator_of_isKSet {T A : Finset (Fin 2 → ℝ)} {k : ℕ}
    (h : IsKSet T k A) :
    ∃ (α : Fin 2 → ℝ) (β : ℝ), α 1 ≠ 0 ∧
      (∀ x ∈ A, α ⬝ᵥ x < β) ∧ (∀ x ∈ T \ A, β < α ⬝ᵥ x) := by
  classical
  rcases h with ⟨hAT, _, α, β, hA, hcompl⟩
  by_cases hα1 : α 1 ≠ 0
  · exact ⟨α, β, hα1, hA, hcompl⟩
  push Not at hα1
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact ⟨![0, 1], 0, one_ne_zero, fun x hx ↦ False.elim (Finset.notMem_empty x (hAT hx)),
      by simp⟩
  · have hpos_diff : ∀ x ∈ T, 0 < |α ⬝ᵥ x - β| := fun x hx ↦ by
      rw [abs_pos, sub_ne_zero]
      exact if hxA : x ∈ A then (hA x hxA).ne else (hcompl x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)).ne'
    let δ : ℝ := T.inf' hTne (fun x ↦ |α ⬝ᵥ x - β|)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hTne).mpr hpos_diff
    let B : ℝ := 1 + ∑ x ∈ T, |x 1|
    have hB : 0 < B := by
      have : 0 ≤ ∑ x ∈ T, |x 1| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith
    let ε : ℝ := δ / (2 * B)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hbound : ∀ x ∈ T, |ε * x 1| ≤ δ / 2 := fun x hxT ↦ by
      have hs := Finset.single_le_sum (f := fun y : Fin 2 → ℝ ↦ |y 1|)
        (fun _ _ ↦ abs_nonneg _) hxT
      have h1 := mul_le_mul_of_nonneg_left (by linarith : |x 1| ≤ B) hε.le
      have hεB : ε * B = δ / 2 := by dsimp [ε]; field_simp [hB.ne']
      rw [abs_mul, abs_of_pos hε]; linarith
    have hdot_pert : ∀ x : Fin 2 → ℝ, (![α 0, ε] : Fin 2 → ℝ) ⬝ᵥ x = α ⬝ᵥ x + ε * x 1 :=
      fun x ↦ by simp [Fin.sum_univ_two, dotProduct, hα1]
    refine ⟨![α 0, ε], β, hε.ne', fun x hxA ↦ ?_, fun x hxC ↦ ?_⟩
    · have h1 := Finset.inf'_le (fun y ↦ |α ⬝ᵥ y - β|) (hAT hxA)
      rw [abs_of_neg (sub_neg.mpr (hA x hxA)), neg_sub] at h1
      rw [hdot_pert x]; linarith [abs_le.mp (hbound x (hAT hxA))]
    · have hxT := (Finset.mem_sdiff.mp hxC).1
      have h1 := Finset.inf'_le (fun y ↦ |α ⬝ᵥ y - β|) hxT
      rw [abs_of_pos (sub_pos.mpr (hcompl x hxC))] at h1
      rw [hdot_pert x]; linarith [abs_le.mp (hbound x hxT)]

private lemma exists_primal_upper_of_pos_separator
    {S : Type*} [Fintype S] {Ω b : S → ℝ} {A : Finset (Fin 2 → ℝ)} (hAT : A ⊆ dualPointFinset Ω b)
    {α : Fin 2 → ℝ} {β : ℝ} (hpos : 0 < α 1)
    (hA : ∀ x ∈ A, α ⬝ᵥ x < β) (hcompl : ∀ x ∈ dualPointFinset Ω b \ A, β < α ⬝ᵥ x) :
    ∃ q : ℝ × ℝ, ¬ PointBelongsToLineFamily Ω b q ∧ A = dualUpperFinset Ω b q := by
  classical
  let q : ℝ × ℝ := ((-α 0) / α 1, (-β) / α 1)
  have hrel : ∀ s : S, α ⬝ᵥ dualPointVec (Ω s) (b s) - β =
      α 1 * (q.2 - affineLineEval (Ω s) (b s) q.1) := fun s ↦ by
    simp only [Fin.sum_univ_two, dotProduct, dualPointVec_zero, dualPointVec_one,
      affineLineEval_apply, q]; field_simp [hpos.ne']; ring
  have hoff : ¬ PointBelongsToLineFamily Ω b q := by
    rw [pointBelongsToLineFamily_iff]; rintro ⟨s, hs⟩
    let x := dualPointVec (Ω s) (b s)
    have hxT := (mem_dualPointFinset_iff Ω b x).mpr ⟨s, rfl⟩
    have hzero : α ⬝ᵥ x - β = 0 := by rw [hrel s, hs, sub_self, mul_zero]
    exact if hxA : x ∈ A then by linarith [hA x hxA]
      else by linarith [hcompl x (Finset.mem_sdiff.mpr ⟨hxT, hxA⟩)]
  refine ⟨q, hoff, Finset.ext fun x ↦ ⟨fun hxA ↦ ?_, fun hxU ↦ ?_⟩⟩
  · rcases (mem_dualPointFinset_iff Ω b x).mp (hAT hxA) with ⟨s, rfl⟩
    have hneg_prod : α 1 * (q.2 - affineLineEval (Ω s) (b s) q.1) < 0 := by
      linarith [hrel s, hA _ hxA]
    exact Finset.mem_image.mpr
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, (lineLiesAbovePoint_iff _ _ _).mpr
        (by nlinarith)⟩, rfl⟩
  · rcases Finset.mem_image.mp hxU with ⟨s, hs, rfl⟩
    have habove := (lineLiesAbovePoint_iff _ _ _).mp (Finset.mem_filter.mp hs).2
    by_contra hxnotA
    have hxT := (mem_dualPointFinset_iff Ω b _).mpr ⟨s, rfl⟩
    have hpos_prod : 0 < α 1 * (q.2 - affineLineEval (Ω s) (b s) q.1) := by
      linarith [hrel s, hcompl _ (Finset.mem_sdiff.mpr ⟨hxT, hxnotA⟩)]
    nlinarith

/-- Exact primal-dual `k`-set theorem: for pairwise distinct primal lines `(Ω, b)`, a subset `A`
of `dualPointFinset Ω b` is a `k`-set if and only if there exists a primal point `q` off the line
arrangement whose upper-score dual subset or lower-score dual subset equals `A` with primal score
`k`. -/
theorem isKSet_dualPointFinset_iff_primal_score {S : Type*} [Fintype S] {Ω b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) (k : ℕ) (A : Finset (Fin 2 → ℝ)) :
    IsKSet (dualPointFinset Ω b) k A ↔
      ∃ q : ℝ × ℝ, ¬ PointBelongsToLineFamily Ω b q ∧
        ((A = dualUpperFinset Ω b q ∧ upperLineScore Ω b q = k) ∨
          (A = dualLowerFinset Ω b q ∧ lowerLineScore Ω b q = k)) := by
  classical
  constructor
  · intro hK
    obtain ⟨α, β, hα1, hA, hcompl⟩ := exists_nonvertical_separator_of_isKSet hK
    rcases lt_or_gt_of_ne hα1 with hneg | hpos
    · obtain ⟨q, hoff, hU⟩ := exists_primal_upper_of_pos_separator (Ω := Ω) (b := b)
        (A := dualPointFinset Ω b \ A) Finset.sdiff_subset (α := -α) (β := -β)
        (by simp [neg_pos.mpr hneg])
        (fun x hx ↦ by simp only [neg_dotProduct]; linarith [hcompl x hx])
        (fun x hx ↦ by
          rw [Finset.sdiff_sdiff_eq_self hK.subset] at hx
          simp only [neg_dotProduct]; linarith [hA x hx])
      have hAeq : A = dualLowerFinset Ω b q := by
        rw [dualLowerFinset_eq_sdiff hinj hoff, ← hU, Finset.sdiff_sdiff_eq_self hK.subset]
      exact ⟨q, hoff, Or.inr ⟨hAeq, by rw [← card_dualLowerFinset hinj q, ← hAeq, hK.card_eq]⟩⟩
    · obtain ⟨q, hoff, hAeq⟩ :=
        exists_primal_upper_of_pos_separator hK.subset hpos hA hcompl
      exact ⟨q, hoff, Or.inl ⟨hAeq, by rw [← card_dualUpperFinset hinj q, ← hAeq, hK.card_eq]⟩⟩
  · rintro ⟨q, hoff, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact isKSet_dualUpperFinset hinj hoff
    · exact isKSet_dualLowerFinset hinj hoff

end PlanarDuality

end Papers.arxiv_2205_03370
