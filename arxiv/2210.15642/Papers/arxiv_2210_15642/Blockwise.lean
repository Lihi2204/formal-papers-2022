module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.KleeneStar

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists

/-!
# Blockwise transductions (Section 3, Step II)

This module formalizes Step II of Section 3 of Baumann–Ganardi–Thinniyam–Zetzsche:

* `BlockwiseClosure`: the blockwise Kleene closure `T*` of a relation `T ⊆ A^{=k} × A^{=ℓ}`.
* **Lemma `lem:blockwise`** (`sigma1_blockwise_transduction`): every blockwise transduction
  `T* ⊆ A* × A*` is `Σ₁`-definable over `basicConsts B` (and hence over `B`) whenever
  `A ⊆ B` and `|B| ≥ |A| + 1`.
-/

public section

namespace Papers.arxiv_2210_15642

section StepTwo

variable {A : Type*}

/-- Blockwise closure `T*` of a binary word relation `T ⊆ A* × A*` (Section 3, Step II):
`{(x₁ ⋯ xₙ, y₁ ⋯ yₙ) | n ∈ ℕ, (x₁, y₁), ..., (xₙ, yₙ) ∈ T}`. -/
def BlockwiseClosure (T : Set (List A × List A)) (x y : List A) : Prop :=
  ∃ ps : List (List A × List A),
    (∀ p ∈ ps, p ∈ T) ∧ x = (ps.map Prod.fst).flatten ∧ y = (ps.map Prod.snd).flatten

/-- Characterization of `BlockwiseClosure T x y`. -/
theorem blockwiseClosure_iff (T : Set (List A × List A)) (x y : List A) :
    BlockwiseClosure T x y ↔
      ∃ ps : List (List A × List A),
        (∀ p ∈ ps, p ∈ T) ∧ x = (ps.map Prod.fst).flatten ∧ y = (ps.map Prod.snd).flatten :=
  Iff.rfl

private theorem snoc_zero1_bw (v : Fin 1 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 0 = v 0 :=
  Fin.snoc_castSucc (α := fun _ => List A) w v 0

private theorem snoc_last1_bw (v : Fin 1 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 1 = w :=
  Fin.snoc_last (α := fun _ => List A) w v

private theorem flatten_fixed_len_inj {m : ℕ} (hm : 1 ≤ m) :
    ∀ {xs ys : List (List A)},
      (∀ x ∈ xs, x.length = m) → (∀ y ∈ ys, y.length = m) →
      xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
    have hlen := congrArg List.length h
    have hy0 := hy y List.mem_cons_self
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at hlen
    omega
  | x :: xs, [], hx, _, h => by
    have hlen := congrArg List.length h
    have hx0 := hx x List.mem_cons_self
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at hlen
    omega
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.flatten_cons] at h
    have hxl : x.length = m := hx x List.mem_cons_self
    have hyl : y.length = m := hy y List.mem_cons_self
    have hxy : x = y := by
      have ht := congrArg (List.take m) h
      rwa [List.take_append_of_le_length (le_of_eq hxl.symm),
        List.take_append_of_le_length (le_of_eq hyl.symm),
        List.take_of_length_le (le_of_eq hxl), List.take_of_length_le (le_of_eq hyl)] at ht
    subst hxy
    congr 1
    exact flatten_fixed_len_inj hm (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      (fun a ha => hy a (List.mem_cons_of_mem _ ha)) (List.append_cancel_left h)

private theorem forall₂_flatMap_fst_nil (ps : List (List A × List A)) :
    List.Forall₂ List.Sublist (ps.flatMap fun p => [p.1, []])
      (ps.flatMap fun p => [p.1, p.2]) := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.forall₂_cons]
    exact ⟨List.Sublist.refl _, List.nil_sublist _, ih⟩

private theorem forall₂_flatMap_nil_snd (ps : List (List A × List A)) :
    List.Forall₂ List.Sublist (ps.flatMap fun p => [[], p.2])
      (ps.flatMap fun p => [p.1, p.2]) := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.forall₂_cons]
    exact ⟨List.nil_sublist _, List.Sublist.refl _, ih⟩

private theorem flatten_flatMap_fst_nil (ps : List (List A × List A)) :
    (ps.flatMap fun p => [p.1, []]).flatten = (ps.map Prod.fst).flatten := by
  induction ps with
  | nil => simp
  | cons p t ih => simp [ih]

private theorem flatten_flatMap_nil_snd (ps : List (List A × List A)) :
    (ps.flatMap fun p => [[], p.2]).flatten = (ps.map Prod.snd).flatten := by
  induction ps with
  | nil => simp
  | cons p t ih => simp [ih]

private theorem flatten_flatMap_cat (ps : List (List A × List A)) :
    (ps.flatMap fun p => [p.1, p.2]).flatten = (ps.map fun p => p.1 ++ p.2).flatten := by
  induction ps with
  | nil => simp
  | cons p t ih => simp [ih]

private theorem map_fst_eq_of_forall₂_pair {k : ℕ} :
    ∀ {psx ps : List (List A × List A)},
      (∀ p ∈ psx, p.1.length = k) → (∀ p ∈ ps, p.1.length = k) →
      List.Forall₂ List.Sublist (psx.flatMap fun p => [p.1, p.2])
        (ps.flatMap fun p => [p.1, p.2]) →
      psx.map Prod.fst = ps.map Prod.fst
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | px :: tx, p :: t, hx, hp, hfa => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.forall₂_cons] at hfa
    have h1 : px.1 = p.1 := hfa.1.eq_of_length
      ((hx px List.mem_cons_self).trans (hp p List.mem_cons_self).symm)
    simp only [List.map_cons, h1]
    congr 1
    exact map_fst_eq_of_forall₂_pair (fun q hq => hx q (List.mem_cons_of_mem _ hq))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hfa.2.2

private theorem map_snd_eq_of_forall₂_pair {ℓ : ℕ} :
    ∀ {psy ps : List (List A × List A)},
      (∀ p ∈ psy, p.2.length = ℓ) → (∀ p ∈ ps, p.2.length = ℓ) →
      List.Forall₂ List.Sublist (psy.flatMap fun p => [p.1, p.2])
        (ps.flatMap fun p => [p.1, p.2]) →
      psy.map Prod.snd = ps.map Prod.snd
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | py :: ty, p :: t, hy, hp, hfa => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.forall₂_cons] at hfa
    have h2 : py.2 = p.2 := hfa.2.1.eq_of_length
      ((hy py List.mem_cons_self).trans (hp p List.mem_cons_self).symm)
    simp only [List.map_cons, h2]
    congr 1
    exact map_snd_eq_of_forall₂_pair (fun q hq => hy q (List.mem_cons_of_mem _ hq))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hfa.2.2

/-- **Lemma `lem:blockwise`** (Section 3, Step II):
Let `A ⊆ B` be finite alphabets with `|B| ≥ |A| + 1`. Every blockwise transduction
`T* ⊆ A* × A*` (for `T ⊆ A^{=k} × A^{=ℓ}`) is `Σ₁`-definable over `basicConsts B`
(and hence over `B`). -/
theorem sigma1_blockwise_transduction [Finite A] {B : Set A} {sep : A} (hsep : sep ∉ B)
    {k ℓ : ℕ} {T : Set (List A × List A)}
    (hT : ∀ p ∈ T, p.1 ∈ Subalphabet B ∧ p.1.length = k ∧ p.2 ∈ Subalphabet B ∧ p.2.length = ℓ) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => BlockwiseClosure T (v 0) (v 1)) := by
  classical
  have := Fintype.ofFinite A
  by_cases hcase : B.Nonempty ∧ T.Nonempty
  · obtain ⟨⟨a₀, ha₀⟩, ⟨p₀, hp₀⟩⟩ := hcase
    have hcard : 2 ≤ Fintype.card A := by
      have hne : a₀ ≠ sep := fun h => hsep (h ▸ ha₀)
      have : ({a₀, sep} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
      rwa [Finset.card_pair hne] at this
    let Ak : Language A := { x | x ∈ Subalphabet B ∧ x.length = k }
    let Aℓ : Language A := { y | y ∈ Subalphabet B ∧ y.length = ℓ }
    let Tcat : Language A := { z | ∃ p ∈ T, z = p.1 ++ p.2 }
    have hAk : ∀ x ∈ Ak, x ∈ Subalphabet B ∧ x.length = k := fun _ h => h
    have hAℓ : ∀ y ∈ Aℓ, y ∈ Subalphabet B ∧ y.length = ℓ := fun _ h => h
    have hTcat : ∀ z ∈ Tcat, z ∈ Subalphabet B ∧ z.length = k + ℓ := by
      rintro z ⟨p, hp, rfl⟩
      have h := hT p hp
      exact ⟨append_mem_subalphabet.mpr ⟨h.1, h.2.2.1⟩, by simp [h.2.1, h.2.2.2]⟩
    have hL : SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 1 → List A =>
          v 0 ∈ KStar.kstar (pairSepLang Ak Aℓ sep) ∧ proj B (v 0) ∈ KStar.kstar Tcat) := by
      have h1 := sigma1_kstar_pair_sep hcard hsep hAk hAℓ
      have h2 := ((sigma1_proj_eq hcard B).comp (k := 2) ![0, 1]).and
        ((sigma1_kstar_fixed_len hsep hTcat).comp (k := 2) ![1])
      refine (h1.and h2.exists_last).of_iff fun v => ?_
      constructor
      · rintro ⟨hw, z, hz_proj, hz_cat⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          snoc_zero1_bw, snoc_last1_bw] at hz_proj hz_cat
        exact ⟨hw, hz_proj ▸ hz_cat⟩
      · rintro ⟨hw, hproj⟩
        let z := proj B (v 0)
        refine ⟨hw, z, ?_⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          snoc_zero1_bw, snoc_last1_bw]
        exact ⟨rfl, hproj⟩
    have hX : SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 1 → List A => v 0 ∈ KStar.kstar (pairSepLang Ak {[]} sep)) :=
      sigma1_kstar_pair_sep hcard hsep hAk (ℓ := 0)
        (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨nil_mem_subalphabet B, rfl⟩)
    have hY : SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 1 → List A => v 0 ∈ KStar.kstar (pairSepLang {[]} Aℓ sep)) :=
      sigma1_kstar_pair_sep hcard hsep (k := 0)
        (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact ⟨nil_mem_subalphabet B, rfl⟩) hAℓ
    let b0 := (hL.comp (k := 5) ![2]).and ((hX.comp (k := 5) ![3]).and (hY.comp (k := 5) ![4]))
    let b1 := (SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (3 : Fin 5) 2).and
      (SigmaDefinableWith.var_sublist 4 2)
    let b2 := ((sigma1_count_eq hcard sep sep).comp (k := 5) ![2, 3]).and
      ((sigma1_count_eq hcard sep sep).comp (k := 5) ![2, 4])
    let b3 := ((sigma1_proj_eq hcard B).comp (k := 5) ![3, 0]).and
      ((sigma1_proj_eq hcard B).comp (k := 5) ![4, 1])
    refine ((b0.and (b1.and (b2.and b3))).exists_append (k := 2) (m := 3)).of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨⟨hw_pair, hw_cat⟩, hx_hat, hy_hat⟩, ⟨hxw, hyw⟩, ⟨hc1, hc2⟩, ⟨hpx, hpy⟩⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 3 = z 1 from Fin.append_right v z 1,
        show Fin.append v z 4 = z 2 from Fin.append_right v z 2] at *
      rw [mem_kstar_pairSepLang_iff_joinSep] at hw_pair hx_hat hy_hat
      obtain ⟨ps, hps, hw_eq⟩ := hw_pair
      obtain ⟨psx, hpsx, hx_eq⟩ := hx_hat
      obtain ⟨psy, hpsy, hy_eq⟩ := hy_hat
      have hps_B : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · exact (hps p hp).1.1
        · exact (hps p hp).2.1
      have hps_no : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), sep ∉ b := fun b hb h =>
        hsep (mem_subalphabet_iff.mp (hps_B b hb) sep h)
      have hps_inT : ∀ p ∈ ps, p ∈ T := by
        by_cases hkl : k + ℓ = 0
        · intro p hp
          have hp1 : p.1 = [] := List.eq_nil_of_length_eq_zero (by have := (hps p hp).1.2; omega)
          have hp2 : p.2 = [] := List.eq_nil_of_length_eq_zero (by have := (hps p hp).2.2; omega)
          have hp01 : p₀.1 = [] := List.eq_nil_of_length_eq_zero (by have := (hT p₀ hp₀).2.1; omega)
          have hp02 : p₀.2 = [] := List.eq_nil_of_length_eq_zero
            (by have := (hT p₀ hp₀).2.2.2; omega)
          have : p = p₀ := Prod.ext (hp1.trans hp01.symm) (hp2.trans hp02.symm)
          rwa [this]
        · rw [hw_eq, proj_joinSep_of_not_mem hsep hps_B, flatten_flatMap_cat, Language.mem_kstar]
            at hw_cat
          obtain ⟨L, hL_flat, hL_mem⟩ := hw_cat
          have hps_lens : ∀ z ∈ ps.map (fun p => p.1 ++ p.2), z.length = k + ℓ := by
            intro z hz
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
            simp [(hps p hp).1.2, (hps p hp).2.2]
          have hL_lens : ∀ z ∈ L, z.length = k + ℓ := fun z hz => (hTcat z (hL_mem z hz)).2
          have hmap_eq : ps.map (fun p => p.1 ++ p.2) = L :=
            flatten_fixed_len_inj (by omega) hps_lens hL_lens hL_flat
          intro p hp
          have hp_in : p.1 ++ p.2 ∈ Tcat := hL_mem _ (hmap_eq ▸ List.mem_map_of_mem hp)
          obtain ⟨q, hqT, hpq⟩ := hp_in
          have h1 : p.1 = q.1 := by
            have ht := congrArg (List.take k) hpq
            rwa [List.take_append_of_le_length (le_of_eq (hps p hp).1.2.symm),
              List.take_append_of_le_length (le_of_eq (hT q hqT).2.1.symm),
              List.take_of_length_le (le_of_eq (hps p hp).1.2),
              List.take_of_length_le (le_of_eq (hT q hqT).2.1)] at ht
          have h2 : p.2 = q.2 := by
            rw [h1] at hpq; exact List.append_cancel_left hpq
          have : p = q := Prod.ext h1 h2
          rwa [this]
      have hpsx_B : ∀ b ∈ psx.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · exact (hpsx p hp).1.1
        · rw [Set.mem_singleton_iff.mp (hpsx p hp).2]; exact nil_mem_subalphabet B
      have hpsx_no : ∀ b ∈ psx.flatMap (fun p => [p.1, p.2]), sep ∉ b := fun b hb h =>
        hsep (mem_subalphabet_iff.mp (hpsx_B b hb) sep h)
      have hpsy_B : ∀ b ∈ psy.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · rw [Set.mem_singleton_iff.mp (hpsy p hp).1]; exact nil_mem_subalphabet B
        · exact (hpsy p hp).2.1
      have hpsy_no : ∀ b ∈ psy.flatMap (fun p => [p.1, p.2]), sep ∉ b := fun b hb h =>
        hsep (mem_subalphabet_iff.mp (hpsy_B b hb) sep h)
      have hx_fa : List.Forall₂ List.Sublist (psx.flatMap fun p => [p.1, p.2])
          (ps.flatMap fun p => [p.1, p.2]) := by
        rw [hw_eq] at hxw hc1
        obtain ⟨us, hus_eq, hus_no, hfa⟩ := exists_joinSep_of_sublist_of_count_eq hps_no hxw
          (by rw [← hc1, count_joinSep sep hps_no])
        have heq := joinSep_injective hpsx_no hus_no (hx_eq.symm.trans hus_eq)
        rwa [heq]
      have hy_fa : List.Forall₂ List.Sublist (psy.flatMap fun p => [p.1, p.2])
          (ps.flatMap fun p => [p.1, p.2]) := by
        rw [hw_eq] at hyw hc2
        obtain ⟨us, hus_eq, hus_no, hfa⟩ := exists_joinSep_of_sublist_of_count_eq hps_no hyw
          (by rw [← hc2, count_joinSep sep hps_no])
        have heq := joinSep_injective hpsy_no hus_no (hy_eq.symm.trans hus_eq)
        rwa [heq]
      have hfst_eq : psx.map Prod.fst = ps.map Prod.fst :=
        map_fst_eq_of_forall₂_pair (fun p hp => (hpsx p hp).1.2) (fun p hp => (hps p hp).1.2) hx_fa
      have hsnd_eq : psy.map Prod.snd = ps.map Prod.snd :=
        map_snd_eq_of_forall₂_pair (fun p hp => (hpsy p hp).2.2) (fun p hp => (hps p hp).2.2) hy_fa
      have hpsx_flat : (psx.flatMap fun p => [p.1, p.2]).flatten = (psx.map Prod.fst).flatten := by
        have h : psx.flatMap (fun p => [p.1, p.2]) = psx.flatMap (fun p => [p.1, []]) := by
          refine List.flatMap_congr fun p hp => ?_
          rw [Set.mem_singleton_iff.mp (hpsx p hp).2]
        rw [h, flatten_flatMap_fst_nil]
      have hpsy_flat : (psy.flatMap fun p => [p.1, p.2]).flatten = (psy.map Prod.snd).flatten := by
        have h : psy.flatMap (fun p => [p.1, p.2]) = psy.flatMap (fun p => [[], p.2]) := by
          refine List.flatMap_congr fun p hp => ?_
          rw [Set.mem_singleton_iff.mp (hpsy p hp).1]
        rw [h, flatten_flatMap_nil_snd]
      refine ⟨ps, hps_inT, ?_, ?_⟩
      · rw [hpx, hx_eq, proj_joinSep_of_not_mem hsep hpsx_B, hpsx_flat, hfst_eq]
      · rw [hpy, hy_eq, proj_joinSep_of_not_mem hsep hpsy_B, hpsy_flat, hsnd_eq]
    · rintro ⟨ps, hps, hv0, hv1⟩
      let w := joinSep sep (ps.flatMap fun p => [p.1, p.2])
      let xh := joinSep sep (ps.flatMap fun p => [p.1, []])
      let yh := joinSep sep (ps.flatMap fun p => [[], p.2])
      let z : Fin 3 → List A := ![w, xh, yh]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = w from Fin.append_right v z 0,
        show Fin.append v z 3 = xh from Fin.append_right v z 1,
        show Fin.append v z 4 = yh from Fin.append_right v z 2]
      have hps_B : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · exact (hT p (hps p hp)).1
        · exact (hT p (hps p hp)).2.2.1
      have hx_B : ∀ b ∈ ps.flatMap (fun p => [p.1, []]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · exact (hT p (hps p hp)).1
        · exact nil_mem_subalphabet B
      have hy_B : ∀ b ∈ ps.flatMap (fun p => [[], p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · exact nil_mem_subalphabet B
        · exact (hT p (hps p hp)).2.2.1
      have hps_no : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), sep ∉ b := fun b hb h =>
        hsep (mem_subalphabet_iff.mp (hps_B b hb) sep h)
      have hx_no : ∀ b ∈ ps.flatMap (fun p => [p.1, []]), sep ∉ b := fun b hb h =>
        hsep (mem_subalphabet_iff.mp (hx_B b hb) sep h)
      have hy_no : ∀ b ∈ ps.flatMap (fun p => [[], p.2]), sep ∉ b := fun b hb h =>
        hsep (mem_subalphabet_iff.mp (hy_B b hb) sep h)
      have hfa_x := forall₂_flatMap_fst_nil ps
      have hfa_y := forall₂_flatMap_nil_snd ps
      refine ⟨⟨⟨(mem_kstar_pairSepLang_iff_joinSep sep Ak Aℓ w).mpr
            ⟨ps, fun p hp => ⟨⟨(hT p (hps p hp)).1, (hT p (hps p hp)).2.1⟩,
              ⟨(hT p (hps p hp)).2.2.1, (hT p (hps p hp)).2.2.2⟩⟩, rfl⟩,
          ?_⟩,
        (mem_kstar_pairSepLang_iff_joinSep sep Ak {[]} xh).mpr
          ⟨ps.map fun p => (p.1, []), fun q hq => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            exact ⟨⟨(hT p (hps p hp)).1, (hT p (hps p hp)).2.1⟩, rfl⟩,
            by simp [xh, List.flatMap_map]⟩,
        (mem_kstar_pairSepLang_iff_joinSep sep {[]} Aℓ yh).mpr
          ⟨ps.map fun p => ([], p.2), fun q hq => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            exact ⟨rfl, ⟨(hT p (hps p hp)).2.2.1, (hT p (hps p hp)).2.2.2⟩⟩,
            by simp [yh, List.flatMap_map]⟩⟩,
        ⟨sublist_joinSep_of_forall₂ hfa_x, sublist_joinSep_of_forall₂ hfa_y⟩,
        ⟨by simp [w, xh, count_joinSep sep hps_no, count_joinSep sep hx_no, hfa_x.length_eq],
         by simp [w, yh, count_joinSep sep hps_no, count_joinSep sep hy_no, hfa_y.length_eq]⟩,
        ⟨by
          rw [hv0, show xh = joinSep sep (ps.flatMap fun p => [p.1, []]) from rfl,
            proj_joinSep_of_not_mem hsep hx_B, flatten_flatMap_fst_nil],
         by
          rw [hv1, show yh = joinSep sep (ps.flatMap fun p => [[], p.2]) from rfl,
            proj_joinSep_of_not_mem hsep hy_B, flatten_flatMap_nil_snd]⟩⟩
      · rw [show w = joinSep sep (ps.flatMap fun p => [p.1, p.2]) from rfl,
          proj_joinSep_of_not_mem hsep hps_B, flatten_flatMap_cat, Language.mem_kstar]
        refine ⟨ps.map fun p => p.1 ++ p.2, rfl, fun z hz => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        exact ⟨p, hps p hp, rfl⟩
  · have hall_nil : ∀ p ∈ T, p.1 = [] ∧ p.2 = [] := by
      intro p hp
      have hBempty : ¬ B.Nonempty := fun hB => hcase ⟨hB, ⟨p, hp⟩⟩
      constructor
      · cases h1 : p.1 with
        | nil => rfl
        | cons c _ => exact absurd ⟨c, (cons_mem_subalphabet.mp (h1 ▸ (hT p hp).1)).1⟩ hBempty
      · cases h2 : p.2 with
        | nil => rfl
        | cons c _ => exact absurd ⟨c, (cons_mem_subalphabet.mp (h2 ▸ (hT p hp).2.2.1)).1⟩ hBempty
    refine ((SigmaDefinableWith.var_eq_const (S := basicConsts A) (i := 1) (0 : Fin 2)
      ⟨[], by simp [mem_basicConsts_iff]⟩).and
      (SigmaDefinableWith.var_eq_const 1 ⟨[], by simp [mem_basicConsts_iff]⟩)).of_iff fun v => ?_
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨[], by simp, h0, h1⟩
    · rintro ⟨ps, hps, h0, h1⟩
      rw [h0, h1]
      clear h0 h1
      induction ps with
      | nil => simp
      | cons p t ih =>
        obtain ⟨hp1, hp2⟩ := hall_nil p (hps p List.mem_cons_self)
        obtain ⟨ht1, ht2⟩ := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
        simp [hp1, hp2, ht1, ht2]

end StepTwo

end Papers.arxiv_2210_15642
