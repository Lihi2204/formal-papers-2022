module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs
public import Papers.arxiv_2211_02550.TilingFormula
public import PaperLib.RingTheory.PowerSeries.BorelLaplaceUmbra

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Robbins's Double-Sum Formula and Exact Rational Robbins Kernels `K_s(x, z)`

Formalizes Robbins's inclusion-exclusion formula for `b_{1,1}(n)` (`n = 1, 4` counterexamples to
the literal `i = 0` sum in `main.tex:151` and repaired identity), single-residue polynomials
`w_q(z)`, exact rational kernels `K_s(x, z)` (`s ≥ 1`), their Borel–Laplace umbral identity, real
Laplace-integral representation, and P-recursiveness of `b_{1,s}(n)` using standard Lean axioms.

## Source correspondence
- `main.tex:149-152`: `robbinsLiteralSum`, `robbins_literal_counterexample_one`,
  `robbins_literal_counterexample_four`, `robbins_formula`.
- `main.tex:373-400`: `robbinsBlockPoly`, `robbinsBlockPoly_eq_sum_tilings`,
  `robbinsTransferMatrix`, `robbinsKernel`, `coeff_robbinsKernel`,
  `borelLaplaceUmbra_robbinsKernel`, `integral_coeff_robbinsKernel`, `b1s_isPRecursive`.
-/

public section

namespace Papers.arxiv_2211_02550

open scoped Polynomial PowerSeries

/-! ### Section 1: Robbins's double-sum formula (`main.tex:149-152`) -/

/-- Literal double sum printed for `b_{1,1}(n)` in `main.tex:151` (`i = 0 .. n - 1`, omitting the
separated `n!` term at `i = 0` because the inner sum `c = 1 .. 0` is empty). -/
def robbinsLiteralSum (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n,
    (-1 : ℤ) ^ i * ((n - i).factorial : ℤ) *
      ∑ c ∈ Finset.Icc 1 i,
        (Nat.choose (i - 1) (i - c) : ℤ) * (Nat.choose (n - i) c : ℤ) * (2 : ℤ) ^ c

theorem robbinsLiteralSum_def (n : ℕ) :
    robbinsLiteralSum n =
      ∑ i ∈ Finset.range n,
        (-1 : ℤ) ^ i * ((n - i).factorial : ℤ) *
          ∑ c ∈ Finset.Icc 1 i,
            (Nat.choose (i - 1) (i - c) : ℤ) * (Nat.choose (n - i) c : ℤ) * (2 : ℤ) ^ c := by
  rfl

private def runStarts {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m) :=
  S.filter fun x ↦ ∀ y ∈ S, y.1 + 1 ≠ x.1

private theorem card_runStarts_le {m : ℕ} (S : Finset (Fin m)) : (runStarts S).card ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ S)

private theorem card_runStarts_pos {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty) :
    1 ≤ (runStarts S).card := by
  refine Finset.card_pos.mpr ⟨Finset.min' S hS, Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, ?_⟩⟩
  intro y hy heq; have hle := Finset.min'_le S y hy; omega

private theorem stepOneTile_min_eq {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsStepRTiling 1 n T) {I : Finset ℕ} (hI : I ∈ T.parts) :
    ∃ b, 1 ≤ Finset.min' I (T.nonempty_of_mem_parts hI) ∧
      Finset.min' I (T.nonempty_of_mem_parts hI) ≤ b ∧ b ≤ n ∧
      I = Finset.Icc (Finset.min' I (T.nonempty_of_mem_parts hI)) b := by
  have hne := T.nonempty_of_mem_parts hI
  rcases (isStepRTile_one_iff_Icc hne).mp (isStepRTiling_mem hT hI) with ⟨a, b, ha, hab, hIab⟩
  have hmin : Finset.min' I hne = a := by
    rw [Finset.min'_eq_iff]
    exact ⟨hIab ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, fun y hy ↦ (Finset.mem_Icc.mp (hIab ▸ hy)).1⟩
  have hbn : b ≤ n :=
    (Finset.mem_Icc.mp (T.subset hI (hIab ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
  exact ⟨b, hmin ▸ ha, hmin ▸ hab, hbn, hmin ▸ hIab⟩

private theorem card_parts_gt_one_eq_card_runStarts {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling 1 n T}) :
    (T.1.parts.filter (1 < Finset.card ·)).card =
      (runStarts (stepRTilingEquivArcSubset 1 n le_rfl T)).card := by
  refine Finset.card_bij
    (fun I hI ↦ ⟨Finset.min' I (T.1.nonempty_of_mem_parts (Finset.mem_filter.mp hI).1) - 1, by
      have hIf := Finset.mem_filter.mp hI
      obtain ⟨b, _, _, hbn, hIab⟩ := stepOneTile_min_eq T.2 hIf.1
      have : I.card = b + 1 - Finset.min' I (T.1.nonempty_of_mem_parts hIf.1) := by
        rw [← Nat.card_Icc, ← hIab]
      have := hIf.2; omega⟩) ?_ ?_ ?_
  · intro I hI; have hIf := Finset.mem_filter.mp hI
    obtain ⟨b, ha, hab, _, hIab⟩ := stepOneTile_min_eq T.2 hIf.1
    set a := Finset.min' I (T.1.nonempty_of_mem_parts hIf.1)
    have hcard : I.card = b + 1 - a := by rw [← Nat.card_Icc, ← hIab]
    have h1lt := hIf.2; have hm1 : a ∈ I := hIab ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have hm2 : a + 1 ∈ I := hIab ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine Finset.mem_filter.mpr ⟨(mem_stepRTilingEquivArcSubset_iff le_rfl T _).mpr ⟨I, hIf.1,
      by dsimp; rwa [Nat.sub_add_cancel ha], by dsimp; rwa [Nat.sub_add_cancel ha]⟩,
      fun y hyS heq ↦ ?_⟩
    rcases (mem_stepRTilingEquivArcSubset_iff le_rfl T y).mp hyS with ⟨I', hI', hy1, hy2⟩
    dsimp at heq
    have hIeq := T.1.eq_of_mem_parts hI' hIf.1 (by rwa [show y.1 + 1 + 1 = a by omega] at hy2) hm1
    rw [hIeq, hIab, Finset.mem_Icc] at hy1; omega
  · intro I₁ hI₁ I₂ hI₂ heq
    have hIf₁ := Finset.mem_filter.mp hI₁; have hIf₂ := Finset.mem_filter.mp hI₂
    have hne₁ := T.1.nonempty_of_mem_parts hIf₁.1; have hne₂ := T.1.nonempty_of_mem_parts hIf₂.1
    have h1 := isStepRTile_min_ge_one (isStepRTiling_mem T.2 hIf₁.1)
    have h2 := isStepRTile_min_ge_one (isStepRTiling_mem T.2 hIf₂.1)
    have hval := congrArg Fin.val heq; dsimp at hval
    exact T.1.eq_of_mem_parts hIf₁.1 hIf₂.1 (Finset.min'_mem I₁ hne₁)
      ((show Finset.min' I₁ hne₁ = Finset.min' I₂ hne₂ by omega) ▸ Finset.min'_mem I₂ hne₂)
  · intro x hx; simp only [runStarts, Finset.mem_filter] at hx
    rcases (mem_stepRTilingEquivArcSubset_iff le_rfl T x).mp hx.1 with ⟨I, hI, hx1, hx2⟩
    have hcard_gt : 1 < I.card := Finset.one_lt_card.mpr ⟨x.1 + 1, hx1, x.1 + 2, hx2, by omega⟩
    obtain ⟨b, _, _, _, hIab⟩ := stepOneTile_min_eq T.2 hI
    set a := Finset.min' I (T.1.nonempty_of_mem_parts hI)
    have hxm := Finset.mem_Icc.mp (hIab ▸ hx1)
    have ha_eq : a = x.1 + 1 := by
      by_contra hne_a
      have hmem1 : x.1 ∈ I := hIab ▸ Finset.mem_Icc.mpr (by omega)
      exact hx.2 ⟨x.1 - 1, by have := x.isLt; omega⟩
        ((mem_stepRTilingEquivArcSubset_iff le_rfl T _).mpr ⟨I, hI,
          by dsimp; rwa [Nat.sub_add_cancel (by omega)],
          by dsimp; rwa [Nat.sub_add_cancel (by omega)]⟩) (by dsimp; omega)
    exact ⟨I, Finset.mem_filter.mpr ⟨hI, hcard_gt⟩, Fin.ext (by dsimp; omega)⟩

private def noLastCount (k i c : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin (k + 1)) ↦
    S.card = i ∧ (runStarts S).card = c ∧ Fin.last k ∉ S).card

private def withLastCount (k i c : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin (k + 1)) ↦
    S.card = i ∧ (runStarts S).card = c ∧ Fin.last k ∈ S).card

private theorem card_subsets_eq_noLast_add_withLast (k i c : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin (k + 1)) ↦
      S.card = i ∧ (runStarts S).card = c).card = noLastCount k i c + withLastCount k i c := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (fun S ↦ Fin.last k ∉ S)
    (s := Finset.univ.filter fun S : Finset (Fin (k + 1)) ↦ S.card = i ∧ (runStarts S).card = c)]
  congr 1 <;> [congr 1; congr 1] <;> ext S <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] <;> tauto

private theorem last_notMem_map_castSucc {k : ℕ} (S : Finset (Fin (k + 1))) :
    Fin.last (k + 1) ∉ S.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro y _ hy; exact absurd hy (Fin.castSucc_ne_last y)

private theorem runStarts_map_castSucc {k : ℕ} (S : Finset (Fin (k + 1))) :
    runStarts (S.map Fin.castSuccEmb) = (runStarts S).map Fin.castSuccEmb := by
  ext x; simp only [runStarts, Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, fun z hz heq ↦ h z.castSucc ⟨z, hz, rfl⟩ (by simpa using heq)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩ heq; exact h z hz (by simpa using heq)⟩

private theorem runStarts_insert_last {k : ℕ} (S : Finset (Fin (k + 1))) :
    runStarts (insert (Fin.last (k + 1)) (S.map Fin.castSuccEmb)) =
      if Fin.last k ∈ S then (runStarts S).map Fin.castSuccEmb
      else insert (Fin.last (k + 1)) ((runStarts S).map Fin.castSuccEmb) := by
  set T' := insert (Fin.last (k + 1)) (S.map Fin.castSuccEmb)
  have hcast : ∀ y : Fin (k + 1), y.castSucc ∈ runStarts T' ↔ y ∈ runStarts S := fun y ↦ by
    simp only [runStarts, T', Finset.mem_filter, Finset.mem_insert, Finset.mem_map,
      Fin.castSuccEmb_apply]
    refine ⟨fun ⟨hy, h⟩ ↦ ?_, fun ⟨hy, h⟩ ↦ ⟨Or.inr ⟨y, hy, rfl⟩, fun w hw heq ↦ ?_⟩⟩
    · rcases hy with hy | ⟨y', hy', heq⟩
      · exact absurd hy (Fin.castSucc_ne_last y)
      · obtain rfl := Fin.castSucc_injective _ heq
        exact ⟨hy', fun z hz heq' ↦ h z.castSucc (Or.inr ⟨z, hz, rfl⟩) (by simpa using heq')⟩
    · rcases hw with rfl | ⟨z, hz, rfl⟩
      · simp at heq; omega
      · exact h z hz (by simpa using heq)
  have hlast : Fin.last (k + 1) ∈ runStarts T' ↔ Fin.last k ∉ S := by
    simp only [runStarts, T', Finset.mem_filter, Finset.mem_insert, true_or, true_and,
      Finset.mem_map, Fin.castSuccEmb_apply]
    refine ⟨fun h hk ↦ h (Fin.last k).castSucc (Or.inr ⟨Fin.last k, hk, rfl⟩) (by simp),
      fun hnot w hw heq ↦ ?_⟩
    rcases hw with rfl | ⟨z, hz, rfl⟩
    · simp at heq
    · simp only [Fin.val_castSucc, Fin.val_last] at heq
      exact hnot ((Fin.ext (by simp only [Fin.val_last]; omega) : z = Fin.last k) ▸ hz)
  ext x; by_cases hx : x = Fin.last (k + 1)
  · subst hx; split_ifs with hk <;> simp [hlast, hk]
  · have hlt : x.1 < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (Fin.val_ne_of_ne hx)
    obtain ⟨y, rfl⟩ : ∃ y : Fin (k + 1), y.castSucc = x := ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩
    rw [hcast]; split_ifs <;> simp [Fin.castSucc_ne_last, Finset.mem_map, Fin.castSuccEmb_apply]

private theorem preimage_castSucc_eq {k : ℕ} {S : Finset (Fin (k + 2))}
    (hlast : Fin.last (k + 1) ∉ S) :
    (S.preimage Fin.castSuccEmb fun _ _ _ _ h ↦ Fin.castSuccEmb.injective h).map
      Fin.castSuccEmb = S := by
  ext x; rw [Finset.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using Finset.mem_preimage.mp hy, fun hx ↦ ?_⟩
  have hlt : x.1 < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
    (Fin.val_ne_of_ne fun h : x = Fin.last (k + 1) ↦ hlast (h ▸ hx))
  obtain ⟨y, rfl⟩ : ∃ y : Fin (k + 1), y.castSucc = x := ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩
  exact ⟨y, Finset.mem_preimage.mpr (by simpa using hx), by simp⟩

private theorem noLastCount_succ (k i c : ℕ) :
    noLastCount (k + 1) i c = noLastCount k i c + withLastCount k i c := by
  rw [← card_subsets_eq_noLast_add_withLast]; symm
  refine Finset.card_bij (fun S _ ↦ S.map Fin.castSuccEmb) (fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [Finset.card_map, runStarts_map_castSucc, Finset.card_map]
      exact ⟨hS.1, hS.2, last_notMem_map_castSucc S⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective Fin.castSuccEmb h) (fun T hT ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hmap := preimage_castSucc_eq hT.2.2
  exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [← Finset.card_map _, hmap]; exact hT.1,
    by rw [← Finset.card_map _, ← runStarts_map_castSucc, hmap]; exact hT.2.1⟩, hmap⟩

private theorem withLastCount_succ (k i c : ℕ) (hc : 1 ≤ c) :
    withLastCount (k + 1) (i + 1) c = withLastCount k i c + noLastCount k i (c - 1) := by
  let F1 := Finset.univ.filter fun S : Finset (Fin (k + 1)) ↦
    S.card = i ∧ (runStarts S).card = c ∧ Fin.last k ∈ S
  let F2 := Finset.univ.filter fun S : Finset (Fin (k + 1)) ↦
    S.card = i ∧ (runStarts S).card = c - 1 ∧ Fin.last k ∉ S
  rw [show withLastCount k i c + noLastCount k i (c - 1) = (F1 ∪ F2).card from
    (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun S h1 h2 ↦
      (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2)).symm]; symm
  refine Finset.card_bij (fun S _ ↦ insert (Fin.last (k + 1)) (S.map Fin.castSuccEmb)) ?_
    (fun S₁ _ S₂ _ h ↦ Finset.map_injective Fin.castSuccEmb (by
      simpa [last_notMem_map_castSucc] using congrArg (·.erase (Fin.last (k + 1))) h)) ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_insert_of_notMem
      (last_notMem_map_castSucc S), Finset.card_map, runStarts_insert_last,
      Finset.mem_insert_self, and_true]
    rcases Finset.mem_union.mp hS with h1 | h2
    · simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      simp only [h1.2.2, ↓reduceIte, Finset.card_map]; exact ⟨by omega, h1.2.1⟩
    · simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      simp only [h2.2.2, ↓reduceIte, Finset.card_insert_of_notMem
        (last_notMem_map_castSucc (runStarts S)), Finset.card_map]; omega
  · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    let S := (T.erase (Fin.last (k + 1))).preimage Fin.castSuccEmb
      fun _ _ _ _ h ↦ Fin.castSuccEmb.injective h
    have hmap : insert (Fin.last (k + 1)) (S.map Fin.castSuccEmb) = T := by
      rw [preimage_castSucc_eq (Finset.notMem_erase _ _), Finset.insert_erase hT.2.2]
    have hScard : S.card = i := by
      have hc1 := congrArg Finset.card hmap; simp [hT.1] at hc1; omega
    have hrun := congrArg Finset.card (runStarts_insert_last S); rw [hmap, hT.2.1] at hrun
    refine ⟨S, Finset.mem_union.mpr ?_, hmap⟩
    by_cases hk : Fin.last k ∈ S
    · simp only [hk, ↓reduceIte, Finset.card_map] at hrun
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard, hrun.symm, hk⟩)
    · simp only [hk, ↓reduceIte, Finset.card_insert_of_notMem
        (last_notMem_map_castSucc (runStarts S)), Finset.card_map] at hrun
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard, by omega, hk⟩)

private theorem noLast_withLast_formula (k : ℕ) :
    ∀ i c, 1 ≤ i → i ≤ k + 1 → 1 ≤ c → c ≤ i →
      noLastCount k i c = Nat.choose (k + 1 - i) c * Nat.choose (i - 1) (i - c) ∧
        withLastCount k i c = Nat.choose (k + 1 - i) (c - 1) * Nat.choose (i - 1) (i - c) := by
  induction k with
  | zero =>
    intro i c hi hik hc hci; obtain ⟨rfl, rfl⟩ : i = 1 ∧ c = 1 := ⟨by omega, by omega⟩
    exact ⟨by decide, by decide⟩
  | succ k ih =>
    intro i c hi hik hc hci; constructor
    · rw [noLastCount_succ]; by_cases hik2 : i = k + 2
      · subst hik2
        have hzero : ∀ (P : Finset (Fin (k + 1)) → Prop) [DecidablePred P],
            (∀ S, P S → S.card = k + 2) → (Finset.univ.filter P).card = 0 := fun P _ hP ↦
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun S _ hPS ↦ by
            have := Finset.card_le_univ S; have := hP S hPS; rw [Fintype.card_fin] at *; omega)
        dsimp [noLastCount, withLastCount]; rw [hzero _ (fun _ h ↦ h.1), hzero _ (fun _ h ↦ h.1)]
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩; simp
      · obtain ⟨ih1, ih2⟩ := ih i c hi (by omega) hc hci
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        rw [ih1, ih2, ← Nat.add_mul, add_comm (Nat.choose (k + 1 - i) (c' + 1)),
          Nat.add_sub_cancel, ← Nat.choose_succ_succ' (k + 1 - i) c',
          show k + 1 - i + 1 = k + 1 + 1 - i by omega]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [withLastCount_succ k i' c hc]; rcases i' with _ | i''
      · obtain rfl : c = 1 := by omega
        have h1 : withLastCount k 0 1 = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun S _ hS ↦ by
            have hS0 : S = ∅ := Finset.card_eq_zero.mp hS.1; subst hS0; simp at hS)
        have h2 : noLastCount k 0 0 = 1 := Finset.card_eq_one.mpr
          ⟨∅, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [runStarts],
            fun S hS ↦ Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2.1⟩⟩
        simp [h1, h2]
      · have ⟨hi1, hik1⟩ : 1 ≤ i'' + 1 ∧ i'' + 1 ≤ k + 1 := ⟨by omega, by omega⟩
        rcases eq_or_lt_of_le hc with rfl | hc2
        · have h0 : noLastCount k (i'' + 1) 0 = 0 := Finset.card_eq_zero.mpr
            (Finset.filter_eq_empty_iff.mpr fun S _ hS ↦ by
              have := card_runStarts_pos (S := S) (Finset.card_pos.mp (by omega)); omega)
          obtain ⟨_, ih2⟩ := ih (i'' + 1) 1 hi1 hik1 le_rfl hi1
          rw [Nat.sub_self, h0, add_zero, ih2]; simp
        · rcases eq_or_lt_of_le hci with rfl | hci'
          · have h0 : withLastCount k (i'' + 1) (i'' + 2) = 0 := Finset.card_eq_zero.mpr
              (Finset.filter_eq_empty_iff.mpr fun S _ hS ↦ by have := card_runStarts_le S; omega)
            obtain ⟨ih1, _⟩ := ih (i'' + 1) (i'' + 1) hi1 hik1 hi1 le_rfl
            rw [h0, zero_add, Nat.add_sub_cancel, ih1, Nat.sub_self, Nat.choose_zero_right,
              Nat.sub_self, Nat.choose_zero_right]; congr 1; congr 1; omega
          · obtain ⟨_, ih2⟩ := ih (i'' + 1) c hi1 hik1 hc (by omega)
            obtain ⟨ih1, _⟩ := ih (i'' + 1) (c - 1) hi1 hik1 (by omega) (by omega)
            rw [ih2, ih1, show k + 1 - (i'' + 1) = k + 1 + 1 - (i'' + 2) by omega, ← Nat.mul_add]
            congr 1; rw [show i'' + 1 - (c - 1) = (i'' + 1 - c) + 1 by omega,
              ← Nat.choose_succ_succ' (i'' + 1 - 1) (i'' + 1 - c)]; congr 1; omega

private theorem card_subsets_card_runStarts (m i c : ℕ) (hi : 1 ≤ i) (him : i ≤ m)
    (hc : 1 ≤ c) (hci : c ≤ i) :
    (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = i ∧ (runStarts S).card = c).card =
      Nat.choose (m + 1 - i) c * Nat.choose (i - 1) (i - c) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [card_subsets_eq_noLast_add_withLast]
  obtain ⟨h1, h2⟩ := noLast_withLast_formula k i c hi him hc hci
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [h1, h2, ← Nat.add_mul, add_comm (Nat.choose (k + 1 - i) (c' + 1)), Nat.add_sub_cancel,
    ← Nat.choose_succ_succ' (k + 1 - i) c', show k + 1 - i + 1 = k + 1 + 1 - i by omega]

/-- Repaired Robbins double-sum formula (`main.tex:151`) with the `i = 0` term `n!` separated. -/
theorem robbins_formula (n : ℕ) (hn : 1 ≤ n) :
    (countAvoidAbsDiff 1 1 n : ℤ) =
      (n.factorial : ℤ) +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          (-1 : ℤ) ^ i * ((n - i).factorial : ℤ) *
            ∑ c ∈ Finset.Icc 1 i,
              (Nat.choose (i - 1) (i - c) : ℤ) *
                (Nat.choose (n - i) c : ℤ) * (2 : ℤ) ^ c := by
  classical
  rw [countAvoidAbsDiff_one_eq_sum_stepS 1 n le_rfl]
  have hsub :
      (∑ T ∈ stepRTilings 1 n, (-1 : ℤ) ^ (n - T.parts.card) *
        (2 : ℤ) ^ (T.parts.filter (1 < Finset.card ·)).card * (T.parts.card.factorial : ℤ)) =
        ∑ S : Finset (Fin (n - 1)),
          (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (runStarts S).card * ((n - S.card).factorial : ℤ) := by
    rw [← Finset.sum_coe_sort (stepRTilings 1 n)]
    refine Fintype.sum_equiv ((Equiv.subtypeEquivRight fun _ ↦ mem_stepRTilings).trans
      (stepRTilingEquivArcSubset 1 n le_rfl)) _ _ fun T ↦ ?_
    have hT : IsStepRTiling 1 n T.1 := mem_stepRTilings.mp T.2
    have hcard := card_stepRTilingEquivArcSubset 1 n le_rfl ⟨T.1, hT⟩; dsimp only at hcard
    have hle_n : T.1.parts.card ≤ n := by simpa using T.1.card_parts_le_card
    change (-1 : ℤ) ^ (n - T.1.parts.card) *
      (2 : ℤ) ^ (T.1.parts.filter (1 < Finset.card ·)).card * (T.1.parts.card.factorial : ℤ) = _
    rw [Equiv.trans_apply, show (Equiv.subtypeEquivRight fun _ ↦ mem_stepRTilings) T = ⟨T.1, hT⟩
      from rfl, hcard, Nat.sub_sub_self hle_n, card_parts_gt_one_eq_card_runStarts ⟨T.1, hT⟩]
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (n - 1))))
    (fun S ↦ S = ∅)]
  have h_empty : (∑ S ∈ (Finset.univ : Finset (Finset (Fin (n - 1)))).filter (· = ∅),
      (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (runStarts S).card * ((n - S.card).factorial : ℤ)) =
      (n.factorial : ℤ) := by
    simp [Finset.filter_eq', show runStarts (∅ : Finset (Fin (n - 1))) = ∅ by simp [runStarts]]
  let U := (Finset.univ : Finset (Finset (Fin (n - 1)))).filter (fun S ↦ ¬ S = ∅)
  have h_nonempty :
      (∑ S ∈ U, (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (runStarts S).card * ((n - S.card).factorial : ℤ)) =
        ∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * ((n - i).factorial : ℤ) *
          ∑ c ∈ Finset.Icc 1 i,
            (Nat.choose (i - 1) (i - c) : ℤ) * (Nat.choose (n - i) c : ℤ) * (2 : ℤ) ^ c := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.Icc 1 (n - 1)) (g := Finset.card)
      fun S hS ↦ Finset.mem_Icc.mpr ⟨(Finset.nonempty_iff_ne_empty.mpr
        (Finset.mem_filter.mp hS).2).card_pos, by simpa using Finset.card_le_univ S⟩]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    rw [← Finset.sum_fiberwise_of_maps_to (s := U.filter (·.card = i)) (t := Finset.Icc 1 i)
      (g := fun S ↦ (runStarts S).card) (fun S hS ↦ by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hS ⊢
        exact ⟨card_runStarts_pos (Finset.card_pos.mp (by omega)),
          le_trans (card_runStarts_le S) hS.2.le⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_; rw [Finset.mem_Icc] at hc
    have hfilt : (U.filter (·.card = i)).filter (fun S ↦ (runStarts S).card = c) =
        Finset.univ.filter fun S : Finset (Fin (n - 1)) ↦
          S.card = i ∧ (runStarts S).card = c := by
      ext S; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦
        ⟨⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), h.1⟩, h.2⟩⟩
    rw [hfilt, Finset.sum_congr rfl (fun S hS ↦ by
        have hS' := (Finset.mem_filter.mp hS).2; rw [hS'.1, hS'.2]), Finset.sum_const,
      nsmul_eq_mul, card_subsets_card_runStarts (n - 1) i c hi.1 hi.2 hc.1 hc.2,
      show n - 1 + 1 - i = n - i by omega, Nat.cast_mul]; ring
  rw [h_empty, h_nonempty]

/-- Counterexample at `n = 1`: literal double sum (`main.tex:151`) equals `0 ≠ 1 = b_{1,1}(1)`. -/
theorem robbins_literal_counterexample_one :
    robbinsLiteralSum 1 = 0 ∧ countAvoidAbsDiff 1 1 1 = 1 ∧
      robbinsLiteralSum 1 ≠ countAvoidAbsDiff 1 1 1 := by
  have h1 : robbinsLiteralSum 1 = 0 := by decide
  have h2 : countAvoidAbsDiff 1 1 1 = 1 := by rw [countAvoidAbsDiff_of_le 1 1 1 le_rfl]; decide
  exact ⟨h1, h2, by omega⟩

/-- Literal double sum at `n = 4` (`main.tex:151`) gives `-22 ≠ 2 = b_{1,1}(4)`. -/
theorem robbins_literal_counterexample_four :
    robbinsLiteralSum 4 = -22 ∧ countAvoidAbsDiff 1 1 4 = 2 ∧
      robbinsLiteralSum 4 ≠ countAvoidAbsDiff 1 1 4 := by
  have h1 : robbinsLiteralSum 4 = -22 := by decide
  have hfor := robbins_formula 4 (by omega)
  have hrhs : ((4 : ℕ).factorial : ℤ) + ∑ i ∈ Finset.Icc 1 (4 - 1),
      (-1 : ℤ) ^ i * ((4 - i).factorial : ℤ) * ∑ c ∈ Finset.Icc 1 i,
        (Nat.choose (i - 1) (i - c) : ℤ) * (Nat.choose (4 - i) c : ℤ) * (2 : ℤ) ^ c = 2 := by
    decide
  rw [hrhs] at hfor; exact ⟨h1, by omega, by omega⟩

/-! ### Section 2: Single-residue-class Robbins polynomials `w_q(z)` -/

/-- Single-residue-class Robbins polynomial `w_q(z)` satisfying `w_0 = 1`, `w_1 = z`, and
`w_{q+2} = (z - 1) w_{q+1} - z w_q`. -/
noncomputable def robbinsBlockPoly : ℕ → ℚ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | q + 2 => (Polynomial.X - 1) * robbinsBlockPoly (q + 1) - Polynomial.X * robbinsBlockPoly q

@[simp] theorem robbinsBlockPoly_zero : robbinsBlockPoly 0 = 1 := by rfl
@[simp] theorem robbinsBlockPoly_one : robbinsBlockPoly 1 = Polynomial.X := by rfl

theorem robbinsBlockPoly_succ_succ (q : ℕ) : robbinsBlockPoly (q + 2) =
    (Polynomial.X - 1) * robbinsBlockPoly (q + 1) - Polynomial.X * robbinsBlockPoly q := by rfl

private noncomputable def robbinsEval : MvPolynomial ℕ ℤ →+* ℚ[X] :=
  (MvPolynomial.eval fun k ↦
    if k = 1 then Polynomial.X else (-1 : ℚ[X]) ^ (k - 1) * (2 : ℚ[X]) * Polynomial.X).comp
    (MvPolynomial.map (Int.castRingHom ℚ[X]))

private theorem robbinsEval_X (k : ℕ) :
    robbinsEval (MvPolynomial.X k) =
      if k = 1 then Polynomial.X else (-1 : ℚ[X]) ^ (k - 1) * (2 : ℚ[X]) * Polynomial.X := by
  simp [robbinsEval]

private theorem robbinsEval_tilingWeight {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    robbinsEval (tilingWeight T) =
      (-1 : ℚ[X]) ^ (n - T.parts.card) *
        (2 : ℚ[X]) ^ (T.parts.filter (1 < Finset.card ·)).card *
        Polynomial.X ^ T.parts.card := by
  rw [tilingWeight_def, map_prod]
  have hterm : ∀ I ∈ T.parts, robbinsEval (MvPolynomial.X I.card) =
      (-1 : ℚ[X]) ^ (I.card - 1) * (if 1 < I.card then (2 : ℚ[X]) else 1) * Polynomial.X :=
    fun I hI ↦ by
      have := (T.nonempty_of_mem_parts hI).card_pos; rw [robbinsEval_X]
      by_cases h1 : I.card = 1 <;> simp [h1, show I.card ≠ 1 → 1 < I.card by omega]
  have hsum_sub : ∑ I ∈ T.parts, (I.card - 1) = n - T.parts.card := by
    have hsum := T.sum_card_parts; rw [Nat.card_Icc] at hsum
    have hadd : (∑ I ∈ T.parts, (I.card - 1)) + T.parts.card = ∑ I ∈ T.parts, I.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun I hI ↦
        Nat.sub_add_cancel (T.nonempty_of_mem_parts hI).card_pos
    omega
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_const, hsum_sub, ← Finset.prod_filter,
    Finset.prod_const]

private theorem robbinsEval_tilingWeightPoly (r n : ℕ) :
    robbinsEval (tilingWeightPoly r n) = ∑ T ∈ stepRTilings r n,
      (-1 : ℚ[X]) ^ (n - T.parts.card) *
        (2 : ℚ[X]) ^ (T.parts.filter (1 < Finset.card ·)).card *
        Polynomial.X ^ T.parts.card := by
  rw [tilingWeightPoly_def, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ robbinsEval_tilingWeight T

private theorem robbinsEval_tilingWeightPoly_one (q : ℕ) :
    robbinsBlockPoly q = robbinsEval (tilingWeightPoly 1 q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | _ | q
    · rw [robbinsBlockPoly_zero, tilingWeightPoly_one_zero, map_one]
    · rw [robbinsBlockPoly_one, tilingWeightPoly_one_succ 0, Fin.sum_univ_one, Fin.val_zero,
        Nat.sub_zero, tilingWeightPoly_one_zero, mul_one]; simp [robbinsEval_X]
    · rw [robbinsBlockPoly_succ_succ, ih (q + 1) (by omega), ih q (by omega)]
      have hrec : ∀ m : ℕ, robbinsEval (tilingWeightPoly 1 (m + 1)) =
          Polynomial.X * robbinsEval (tilingWeightPoly 1 m) + ∑ j : Fin m,
            ((-1 : ℚ[X]) ^ (j.1 + 1) * (2 : ℚ[X]) * Polynomial.X) *
              robbinsEval (tilingWeightPoly 1 (m - 1 - j.1)) := fun m ↦ by
        rw [tilingWeightPoly_one_succ m, map_sum, Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) (by rw [map_mul, robbinsEval_X]; simp)
          (Finset.sum_congr rfl fun j _ ↦ by
            rw [map_mul, robbinsEval_X]; simp [show m - (j.1 + 1) = m - 1 - j.1 by omega])
      rw [hrec (q + 1), Fin.sum_univ_succ]
      have htail : (∑ j : Fin q, ((-1 : ℚ[X]) ^ (j.succ.1 + 1) * (2 : ℚ[X]) * Polynomial.X) *
            robbinsEval (tilingWeightPoly 1 (q + 1 - 1 - j.succ.1))) =
          -(robbinsEval (tilingWeightPoly 1 (q + 1)) -
            Polynomial.X * robbinsEval (tilingWeightPoly 1 q)) := by
        rw [hrec q, add_sub_cancel_left, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show q + 1 - 1 - j.succ.1 = q - 1 - j.1 by dsimp; omega, Fin.val_succ, pow_succ]; ring
      rw [htail]
      simp only [Fin.val_zero, zero_add, pow_one, Nat.add_sub_cancel, Nat.sub_zero]; ring

/-- Expansion of `robbinsBlockPoly q` as signed weight sum over step-1 tilings of `Icc 1 q`. -/
theorem robbinsBlockPoly_eq_sum_tilings (q : ℕ) :
    robbinsBlockPoly q = ∑ T ∈ stepRTilings 1 q,
      (-1 : ℚ[X]) ^ (q - T.parts.card) *
        (2 : ℚ[X]) ^ (T.parts.filter (1 < Finset.card ·)).card *
        Polynomial.X ^ T.parts.card := by
  rw [robbinsEval_tilingWeightPoly_one q, robbinsEval_tilingWeightPoly]

/-! ### Section 3: Exact rational Robbins kernel `K_s(x, z)` and D-finiteness of `b_{1,s}` -/

/-- Monomial vector `(w_{m+1}^s, w_{m+1}^{s-1} w_m, ..., w_m^s)` for the symmetric-power transfer
of `robbinsBlockPoly`. -/
noncomputable def robbinsBlockVec (s m : ℕ) (j : Fin (s + 1)) : ℚ[X] :=
  robbinsBlockPoly (m + 1) ^ (s - j.1) * robbinsBlockPoly m ^ j.1

theorem robbinsBlockVec_def (s m : ℕ) (j : Fin (s + 1)) : robbinsBlockVec s m j =
    robbinsBlockPoly (m + 1) ^ (s - j.1) * robbinsBlockPoly m ^ j.1 := by rfl

/-- Symmetric-power transfer matrix `M_s` of size `(s + 1) × (s + 1)` over `ℚ[z]` advancing
`robbinsBlockVec s m` to `robbinsBlockVec s (m + 1)`. -/
noncomputable def robbinsTransferMatrix (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ[X] :=
  Matrix.of fun j k ↦
    if k.1 ≤ s - j.1 then
      (Nat.choose (s - j.1) k.1 : ℚ[X]) * (Polynomial.X - 1) ^ (s - j.1 - k.1) *
        (-Polynomial.X) ^ k.1
    else 0

theorem robbinsTransferMatrix_def (s : ℕ) :
    robbinsTransferMatrix s = Matrix.of fun j k ↦ if k.1 ≤ s - j.1 then
      (Nat.choose (s - j.1) k.1 : ℚ[X]) * (Polynomial.X - 1) ^ (s - j.1 - k.1) *
        (-Polynomial.X) ^ k.1 else 0 := by rfl

@[simp] theorem robbinsTransferMatrix_apply (s : ℕ) (j k : Fin (s + 1)) :
    robbinsTransferMatrix s j k = if k.1 ≤ s - j.1 then
      (Nat.choose (s - j.1) k.1 : ℚ[X]) * (Polynomial.X - 1) ^ (s - j.1 - k.1) *
        (-Polynomial.X) ^ k.1 else 0 := by rfl

/-- `robbinsTransferMatrix s` maps the degree-`s` block vector at step `m` to step `m + 1`. -/
theorem robbinsTransferMatrix_mulVec (s m : ℕ) :
    (robbinsTransferMatrix s).mulVec (robbinsBlockVec s m) = robbinsBlockVec s (m + 1) := by
  funext j
  rw [Matrix.mulVec, dotProduct, robbinsBlockVec_def, robbinsBlockPoly_succ_succ,
    show (Polynomial.X - 1) * robbinsBlockPoly (m + 1) - Polynomial.X * robbinsBlockPoly m =
      (-Polynomial.X) * robbinsBlockPoly m + (Polynomial.X - 1) * robbinsBlockPoly (m + 1)
      by ring,
    add_pow, Finset.sum_mul,
    ← Finset.sum_filter_of_ne (p := fun k : Fin (s + 1) ↦ k.1 ≤ s - j.1)]
  · refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk)
        (by omega)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩) (fun k hk ↦ ?_)
    have hle : k.1 ≤ s - j.1 := (Finset.mem_filter.mp hk).2
    rw [robbinsTransferMatrix_apply]; simp only [hle, ↓reduceIte]
    rw [robbinsBlockVec_def, mul_pow, mul_pow,
      show s - k.1 = (s - j.1 - k.1) + j.1 by have := j.isLt; omega, pow_add]; ring
  · intro k _ hne; by_contra hnot; simp [robbinsTransferMatrix_apply, hnot] at hne

/-- Auxiliary transfer pencil `I - Y • M_s` over `(ℚ[z])[Y]`. -/
noncomputable def robbinsTransferAuxMatrix (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) (ℚ[X])[X] :=
  1 - (Polynomial.X : (ℚ[X])[X]) • (robbinsTransferMatrix s).map Polynomial.C

theorem robbinsTransferAuxMatrix_def (s : ℕ) : robbinsTransferAuxMatrix s =
    1 - (Polynomial.X : (ℚ[X])[X]) • (robbinsTransferMatrix s).map Polynomial.C := by rfl

/-- Denominator polynomial `Q_s(x, z) = det(I - x^s M_s)` in `(ℚ[z])[x]`. -/
noncomputable def robbinsKernelDen (s : ℕ) : (ℚ[X])[X] :=
  (robbinsTransferAuxMatrix s).det.comp (Polynomial.X ^ s)

theorem robbinsKernelDen_def (s : ℕ) :
    robbinsKernelDen s = (robbinsTransferAuxMatrix s).det.comp (Polynomial.X ^ s) := by rfl

/-- Numerator polynomial `P_s(x, z)` of the Robbins kernel `K_s(x, z)` in `(ℚ[z])[x]`. -/
noncomputable def robbinsKernelNum (s : ℕ) : (ℚ[X])[X] :=
  ∑ r : Fin s,
    Polynomial.X ^ r.1 *
      ((robbinsTransferAuxMatrix s).adjugate.mulVec
        (fun j ↦ Polynomial.C (Polynomial.X ^ (s - j.1))) ⟨s - r.1, by omega⟩).comp
        (Polynomial.X ^ s)

theorem robbinsKernelNum_def (s : ℕ) :
    robbinsKernelNum s = ∑ r : Fin s, Polynomial.X ^ r.1 *
      ((robbinsTransferAuxMatrix s).adjugate.mulVec
        (fun j ↦ Polynomial.C (Polynomial.X ^ (s - j.1))) ⟨s - r.1, by omega⟩).comp
        (Polynomial.X ^ s) := by rfl

/-- Constant coefficient of `Q_s(x, z)` in `x` equals `1` for every `s ≥ 1`. -/
theorem constantCoeff_robbinsKernelDen (s : ℕ) (hs : 1 ≤ s) :
    PowerSeries.constantCoeff (robbinsKernelDen s).toPowerSeries = 1 := by
  rw [robbinsKernelDen_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow (by omega), ← Polynomial.coe_evalRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply]
  have hmap : (robbinsTransferAuxMatrix s).map (Polynomial.evalRingHom 0) = 1 := by
    ext j k; by_cases hjk : j = k <;> simp [robbinsTransferAuxMatrix_def, Matrix.one_apply, hjk]
  rw [hmap, Matrix.det_one]

/-- Exact rational Robbins kernel `K_s(x, z) = P_s(x, z) / Q_s(x, z)` in `(ℚ[z])⟦x⟧`. -/
noncomputable def robbinsKernel (s : ℕ) : (ℚ[X])⟦X⟧ :=
  (robbinsKernelNum s).toPowerSeries * PowerSeries.invOfUnit (robbinsKernelDen s).toPowerSeries 1

theorem robbinsKernel_def (s : ℕ) :
    robbinsKernel s = (robbinsKernelNum s).toPowerSeries *
      PowerSeries.invOfUnit (robbinsKernelDen s).toPowerSeries 1 := by rfl

private theorem coeff_inflatePs_C {s n : ℕ} (hs : 1 ≤ s) (c : ℚ[X]) :
    (if s ∣ n then (PowerSeries.C c).coeff (n / s) else 0) = (PowerSeries.C c).coeff n := by
  rw [PowerSeries.coeff_C, PowerSeries.coeff_C]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases hd : s ∣ n
    · obtain ⟨k, rfl⟩ := hd
      simp [Nat.mul_div_cancel_left _ hs, show k ≠ 0 by rintro rfl; simp at hn0, hn0]
    · simp [hd, hn0]

private noncomputable def inflatePs (s : ℕ) (hs : 1 ≤ s) : (ℚ[X])⟦X⟧ →+* (ℚ[X])⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ if s ∣ n then PowerSeries.coeff (n / s) F else 0
  map_one' := PowerSeries.ext fun n ↦ by
    simpa [PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_C] using
      coeff_inflatePs_C hs (1 : ℚ[X])
  map_mul' F G := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    by_cases hdn : s ∣ n
    · obtain ⟨m, rfl⟩ := hdn
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hs]
      rw [← Finset.sum_filter_of_ne (s := Finset.HasAntidiagonal.antidiagonal (s * m))
        (p := fun ij : ℕ × ℕ ↦ s ∣ ij.1 ∧ s ∣ ij.2)]
      · refine Finset.sum_bij (fun ij _ ↦ (s * ij.1, s * ij.2)) (fun _ h ↦ Finset.mem_filter.mpr
          ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [← mul_add,
            Finset.HasAntidiagonal.mem_antidiagonal.mp h]),
            dvd_mul_right _ _, dvd_mul_right _ _⟩)
          (fun _ _ _ _ e ↦ Prod.ext (Nat.mul_left_cancel hs (congrArg Prod.fst e))
            (Nat.mul_left_cancel hs (congrArg Prod.snd e))) (fun ij h ↦ by
            obtain ⟨hm, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp h
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
            exact ⟨(u, v), Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.mul_left_cancel hs
              (by dsimp only; rw [mul_add, ← hu, ← hv, hm])), by ext <;> simp [hu, hv]⟩)
          (fun _ _ ↦ by
            simp only [PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte,
              Nat.mul_div_cancel_left _ hs])
      · intro ij _ hne; by_contra hnot; simp only [PowerSeries.coeff_mk] at hne
        by_cases h1 : s ∣ ij.1 <;> by_cases h2 : s ∣ ij.2 <;> simp [h1, h2] at hne hnot
    · simp only [hdn, ↓reduceIte]
      exact (Finset.sum_eq_zero fun ij hij ↦ by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        by_cases h1 : s ∣ ij.1
        · simp [show ¬ s ∣ ij.2 from fun h ↦ hdn (hij ▸ dvd_add h1 h)]
        · simp [h1]).symm
  map_zero' := PowerSeries.ext fun _ ↦ by simp
  map_add' F G := PowerSeries.ext fun _ ↦ by
    simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp

private theorem inflatePs_comp_X_pow (s : ℕ) (hs : 1 ≤ s) (p : (ℚ[X])[X]) :
    (p.comp (Polynomial.X ^ s)).toPowerSeries = inflatePs s hs p.toPowerSeries := by
  have heq : (Polynomial.coeToPowerSeries.ringHom (R := ℚ[X])).comp
      (Polynomial.compRingHom (Polynomial.X ^ s)) =
      (inflatePs s hs).comp (Polynomial.coeToPowerSeries.ringHom (R := ℚ[X])) := by
    refine Polynomial.ringHom_ext' (RingHom.ext fun c ↦ PowerSeries.ext fun n ↦ ?_)
      (PowerSeries.ext fun n ↦ ?_)
    · simpa [inflatePs, Polynomial.coeff_coe] using (coeff_inflatePs_C hs c).symm
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_compRingHom_apply,
        Polynomial.X_comp, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow,
        Polynomial.coe_X, PowerSeries.coeff_X_pow, inflatePs, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      by_cases hns : n = s
      · subst hns; simp [Nat.div_self hs]
      · simp only [hns, ↓reduceIte]; split_ifs with hd h1
        · exact absurd ((Nat.mul_div_cancel' hd).symm.trans (by rw [h1, mul_one])) hns
        all_goals rfl
  exact DFunLike.congr_fun heq p

/-- Explicit coefficient formula for `robbinsKernel s`:
`[x^n] K_s(x, z) = w_{⌊n/s⌋+1}(z)^{n mod s} w_{⌊n/s⌋}(z)^{s - (n mod s)}`. -/
theorem coeff_robbinsKernel (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    PowerSeries.coeff n (robbinsKernel s) =
      robbinsBlockPoly (n / s + 1) ^ (n % s) * robbinsBlockPoly (n / s) ^ (s - n % s) := by
  let V : Fin (s + 1) → (ℚ[X])⟦X⟧ := fun j ↦ PowerSeries.mk fun m ↦ robbinsBlockVec s m j
  let ι : (ℚ[X])[X] →+* (ℚ[X])⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  let Mps : Matrix (Fin (s + 1)) (Fin (s + 1)) (ℚ[X])⟦X⟧ := (robbinsTransferAuxMatrix s).map ι
  have hMps_eq :
      Mps = 1 - (PowerSeries.X : (ℚ[X])⟦X⟧) • (robbinsTransferMatrix s).map PowerSeries.C := by
    refine Matrix.ext fun j k ↦ ?_
    simp only [Mps, ι, robbinsTransferAuxMatrix_def, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, Polynomial.coe_C]
    by_cases hjk : j = k <;>
      simp only [Matrix.one_apply, hjk, ↓reduceIte, Polynomial.coe_one, Polynomial.coe_zero]
  have hMps_mul : Mps.mulVec V = fun j ↦ PowerSeries.C (Polynomial.X ^ (s - j.1)) := by
    funext j; refine PowerSeries.ext fun m ↦ ?_
    rw [hMps_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C]
    cases m with
    | zero => simp [V, robbinsBlockVec_def]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, map_sub, PowerSeries.coeff_succ_X_mul]
      have hterm : PowerSeries.coeff m
          (((robbinsTransferMatrix s).map PowerSeries.C).mulVec V j) =
          ((robbinsTransferMatrix s).mulVec (robbinsBlockVec s m)) j := by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [PowerSeries.coeff_C_mul, V]
      rw [hterm, robbinsTransferMatrix_mulVec]; simp [V]
  have hdet_eq : ∀ j : Fin (s + 1), (robbinsTransferAuxMatrix s).det.toPowerSeries * V j =
      ((robbinsTransferAuxMatrix s).adjugate.mulVec
        (fun k ↦ Polynomial.C (Polynomial.X ^ (s - k.1))) j).toPowerSeries := fun j ↦ by
    have hmul : (Mps.det • V) j = (Mps.adjugate.mulVec (Mps.mulVec V)) j := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [Pi.smul_apply, smul_eq_mul, hMps_mul,
      show Mps.det = (robbinsTransferAuxMatrix s).det.toPowerSeries from by
        dsimp [Mps]; rw [← RingHom.mapMatrix_apply ι, ← RingHom.map_det]; rfl,
      show Mps.adjugate = (robbinsTransferAuxMatrix s).adjugate.map ι from by
        dsimp [Mps]; rw [← RingHom.mapMatrix_apply ι, ← RingHom.map_adjugate]; rfl] at hmul
    rw [hmul, Matrix.mulVec, dotProduct, ← Polynomial.coeToPowerSeries.ringHom_apply,
      Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.map_apply, Polynomial.coeToPowerSeries.ringHom_apply, map_mul,
        Polynomial.coe_C]; rfl
  let K0 : (ℚ[X])⟦X⟧ := ∑ r : Fin s, PowerSeries.X ^ r.1 * inflatePs s hs (V ⟨s - r.1, by omega⟩)
  have hden_mul :
      (robbinsKernelDen s).toPowerSeries * K0 = (robbinsKernelNum s).toPowerSeries := by
    rw [robbinsKernelNum_def, robbinsKernelDen_def, inflatePs_comp_X_pow s hs]
    conv_rhs => rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul]; simp_rw [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [Polynomial.coe_pow, Polynomial.coe_X, inflatePs_comp_X_pow s hs, ← hdet_eq, map_mul,
      mul_left_comm]
  have hK_eq : robbinsKernel s = K0 := by
    rw [robbinsKernel_def, ← hden_mul, mul_comm _ K0, mul_assoc,
      PowerSeries.mul_invOfUnit _ 1 (constantCoeff_robbinsKernelDen s hs), mul_one]
  rw [hK_eq, map_sum, Finset.sum_eq_single ⟨n % s, Nat.mod_lt n hs⟩]
  · have hdiv_mod := Nat.div_add_mod n s; have hmod_lt := Nat.mod_lt n hs
    have hsub : n - n % s = s * (n / s) := by omega
    have hdvd : s ∣ (n - n % s) := ⟨n / s, hsub⟩
    have hdiv : (n - n % s) / s = n / s := by rw [hsub, Nat.mul_div_cancel_left _ hs]
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [Nat.mod_le n s, ↓reduceIte, inflatePs, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, PowerSeries.coeff_mk, hdvd, hdiv, robbinsBlockVec_def, V]
    congr 1; congr 1; omega
  · intro r _ hne
    simp only [PowerSeries.coeff_X_pow_mul', inflatePs, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, PowerSeries.coeff_mk]
    split_ifs with hle hdvd <;> try rfl
    exfalso; rcases hdvd with ⟨q, hq⟩; refine hne (Fin.ext ?_); dsimp
    rw [show n = s * q + r.1 by omega, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Exact Borel–Laplace umbral identity for `robbinsKernel s` (`main.tex:389-396`):
`borelLaplaceUmbra (robbinsKernel s) = ∑_{n ≥ 0} b_{1,s}(n) X^n`. -/
theorem borelLaplaceUmbra_robbinsKernel (s : ℕ) (hs : 1 ≤ s) :
    PowerSeries.borelLaplaceUmbra (robbinsKernel s) =
      PowerSeries.mk fun n ↦ (countAvoidAbsDiff 1 s n : ℚ) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_borelLaplaceUmbra, PowerSeries.coeff_mk, coeff_robbinsKernel s hs n]
  have hprod : robbinsBlockPoly (n / s + 1) ^ (n % s) * robbinsBlockPoly (n / s) ^ (s - n % s) =
      robbinsEval (tilingWeightPoly s n) := by
    rw [tilingWeightPoly_eq_prod_residue s n hs, map_prod]
    have hq : ∀ q : Fin s, robbinsEval (tilingWeightPoly 1 (residueCount s n q)) =
        if q.1 < n % s then robbinsBlockPoly (n / s + 1) else robbinsBlockPoly (n / s) :=
      fun q ↦ by rw [← robbinsEval_tilingWeightPoly_one, residueCount_def]; split_ifs <;> rfl
    rw [Finset.prod_congr rfl fun q _ ↦ hq q, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const]
    have hc1 : (Finset.univ.filter fun q : Fin s ↦ q.1 < n % s).card = n % s := by
      conv_rhs => rw [← Finset.card_range (n % s)]
      exact Finset.card_bij (fun q _ ↦ q.1) (fun _ hq ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hq).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k,
        lt_trans (Finset.mem_range.mp hk) (Nat.mod_lt n hs)⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    have hc2 : (Finset.univ.filter fun q : Fin s ↦ ¬ q.1 < n % s).card = s - n % s := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
        (fun q : Fin s ↦ q.1 < n % s)
      rw [Finset.card_univ, Fintype.card_fin, hc1] at hc; omega
    rw [hc1, hc2]
  rw [hprod, robbinsEval_tilingWeightPoly, map_sum]
  have hterm : ∀ T ∈ stepRTilings s n, Polynomial.polyUmbra
        ((-1 : ℚ[X]) ^ (n - T.parts.card) *
          (2 : ℚ[X]) ^ (T.parts.filter (1 < Finset.card ·)).card * Polynomial.X ^ T.parts.card) =
        ((-1 : ℤ) ^ (n - T.parts.card) * (2 : ℤ) ^ (T.parts.filter (1 < Finset.card ·)).card *
          (T.parts.card.factorial : ℤ) : ℚ) := fun T _ ↦ by
    rw [show (-1 : ℚ[X]) ^ (n - T.parts.card) * (2 : ℚ[X]) ^
          (T.parts.filter (1 < Finset.card ·)).card * Polynomial.X ^ T.parts.card =
        Polynomial.monomial T.parts.card ((-1 : ℚ) ^ (n - T.parts.card) *
          (2 : ℚ) ^ (T.parts.filter (1 < Finset.card ·)).card) by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, map_neg, map_one, map_ofNat], Polynomial.polyUmbra_monomial]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  have hcast := congrArg ((↑) : ℤ → ℚ) (countAvoidAbsDiff_one_eq_sum_stepS s n hs)
  push_cast at hcast; exact hcast.symm

private theorem polyUmbra_map_rat_real (p : ℚ[X]) :
    Polynomial.polyUmbra (p.map (algebraMap ℚ ℝ)) = algebraMap ℚ ℝ (Polynomial.polyUmbra p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.map_add, map_add, ihp, ihq]
  | monomial m a => simp [Polynomial.polyUmbra_monomial]

/-- Real Laplace-integral representation (`main.tex:396`):
`∫_0^∞ ([x^n] K_s(x, z)) e^{-z} dz = b_{1,s}(n)` for every `s ≥ 1` and `n : ℕ`. -/
theorem integral_coeff_robbinsKernel (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    (∫ z in Set.Ioi (0 : ℝ),
      ((PowerSeries.coeff n (robbinsKernel s)).map (algebraMap ℚ ℝ)).eval z * Real.exp (-z)) =
      (countAvoidAbsDiff 1 s n : ℝ) := by
  rw [Polynomial.integral_Ioi_eval_mul_exp_neg, polyUmbra_map_rat_real,
    ← PowerSeries.coeff_borelLaplaceUmbra, borelLaplaceUmbra_robbinsKernel s hs]; simp

/-- P-recursiveness (holonomicity) of `b_{1,s}(n)` for every `s ≥ 1` (`main.tex:394-399`). -/
theorem b1s_isPRecursive (s : ℕ) (hs : 1 ≤ s) : IsPRecursiveNat (countAvoidAbsDiff 1 s) := by
  rw [isPRecursiveNat_def, ← borelLaplaceUmbra_robbinsKernel s hs, robbinsKernel_def]
  exact PowerSeries.isDFinite_borelLaplaceUmbra_of_rational (robbinsKernelNum s)
    (robbinsKernelDen s) (constantCoeff_robbinsKernelDen s hs)

end Papers.arxiv_2211_02550
