module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_12844.FinTable

import Mathlib.Data.Fintype.EquivFin

/-!
# Nonexistence of Order-5 Schröder Quasigroups

Proof that no quasigroup of order 5 satisfies Schröder's identity `(x * y) * (y * x) = x`,
formalizing the nonexistence remark of V. A. Shcherbacov's preprint *"Schröder T-quasigroups"*
(`arXiv:2206.12844`, CC0 1.0, Subsection 1.2, line 239).

The proof conjugates the diagonal involution `x ↦ x * x` on `Fin 5` to one of the three canonical
involutions (0, 1, or 2 disjoint transpositions) and rules out each case via a sound computable
minimum-remaining-values (MRV) backtracking search.
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

private def row5 (a0 a1 a2 a3 a4 y : Fin 5) : Fin 5 :=
  match y.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4

private structure Vec5 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α

private def Vec5.get {α : Type} (v : Vec5 α) (i : Fin 5) : α :=
  match i.val with
  | 0 => v.a0 | 1 => v.a1 | 2 => v.a2 | 3 => v.a3 | _ => v.a4

private def Vec5.set {α : Type} (v : Vec5 α) (i : Fin 5) (x : α) : Vec5 α :=
  match i.val with
  | 0 => ⟨x, v.a1, v.a2, v.a3, v.a4⟩
  | 1 => ⟨v.a0, x, v.a2, v.a3, v.a4⟩
  | 2 => ⟨v.a0, v.a1, x, v.a3, v.a4⟩
  | 3 => ⟨v.a0, v.a1, v.a2, x, v.a4⟩
  | _ => ⟨v.a0, v.a1, v.a2, v.a3, x⟩

private theorem Vec5.get_set {α : Type} (v : Vec5 α) (i j : Fin 5) (x : α) :
    (v.set i x).get j = if i = j then x else v.get j := by
  fin_cases i <;> fin_cases j <;> rfl

private abbrev Board5 := Vec5 (Vec5 (Option (Fin 5)))

private def get2 (b : Board5) (i j : Fin 5) : Option (Fin 5) :=
  (b.get i).get j

private def set2 (b : Board5) (i j : Fin 5) (x : Option (Fin 5)) : Board5 :=
  b.set i ((b.get i).set j x)

private theorem get2_set2 (b : Board5) (i j r c : Fin 5) (x : Option (Fin 5)) :
    get2 (set2 b i j x) r c = if i = r ∧ j = c then x else get2 b r c := by
  by_cases hir : i = r
  · subst hir
    simp only [get2, set2, Vec5.get_set, ↓reduceIte, true_and]
  · simp only [get2, set2, Vec5.get_set, hir, ↓reduceIte, false_and]

private def inRow (b : Board5) (r v : Fin 5) : Bool :=
  let row := b.get r
  row.a0 == some v || row.a1 == some v || row.a2 == some v ||
    row.a3 == some v || row.a4 == some v

private theorem inRow_eq_true_iff (b : Board5) (r v : Fin 5) :
    inRow b r v = true ↔ ∃ c : Fin 5, get2 b r c = some v := by
  simp only [inRow, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · rintro ⟨c, hc⟩
    fin_cases c
    · left; left; left; left; exact hc
    · left; left; left; right; exact hc
    · left; left; right; exact hc
    · left; right; exact hc
    · right; exact hc

private def inCol (b : Board5) (c v : Fin 5) : Bool :=
  b.a0.get c == some v || b.a1.get c == some v || b.a2.get c == some v ||
    b.a3.get c == some v || b.a4.get c == some v

private theorem inCol_eq_true_iff (b : Board5) (c v : Fin 5) :
    inCol b c v = true ↔ ∃ r : Fin 5, get2 b r c = some v := by
  simp only [inCol, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · rintro ⟨r, hr⟩
    fin_cases r
    · left; left; left; left; exact hr
    · left; left; left; right; exact hr
    · left; left; right; exact hr
    · left; right; exact hr
    · right; exact hr

private def okCell (b : Board5) (r c v : Fin 5) : Bool :=
  match get2 b r c with
  | some u => u == v
  | none => !(inRow b r v) && !(inCol b c v)

private def canPlace (b : Board5) (i j v : Fin 5) : Bool :=
  okCell b i j v &&
    match get2 b j i with
    | none => true
    | some w => (i == j || v != w) && okCell b v w i && okCell b w v j

private def place (b : Board5) (i j v : Fin 5) : Board5 :=
  let b1 :=
    match get2 b j i with
    | none => b
    | some w => set2 (set2 b v w (some i)) w v (some j)
  set2 b1 i j (some v)

private def allFin5 : List (Fin 5) := [0, 1, 2, 3, 4]

private theorem mem_allFin5 (x : Fin 5) : x ∈ allFin5 := by
  fin_cases x <;> decide

private def allPairs5 : List (Fin 5 × Fin 5) :=
  allFin5.flatMap fun i ↦ allFin5.map fun j ↦ (i, j)

private def candsAt (b : Board5) (i j : Fin 5) : List (Fin 5) :=
  allFin5.filter (canPlace b i j)

private def pickMRVAux (b : Board5) :
    List (Fin 5 × Fin 5) → Option (Fin 5 × Fin 5 × List (Fin 5)) →
      Option (Fin 5 × Fin 5 × List (Fin 5))
  | [], best => best
  | (i, j) :: rest, best =>
    match get2 b i j with
    | some _ => pickMRVAux b rest best
    | none =>
      let cs := candsAt b i j
      match cs with
      | [] => some (i, j, [])
      | [_] => some (i, j, cs)
      | _ =>
        let best' :=
          match best with
          | none => some (i, j, cs)
          | some (bi, bj, bcs) =>
            if cs.length < bcs.length then some (i, j, cs) else some (bi, bj, bcs)
        pickMRVAux b rest best'

private def search5 : ℕ → Board5 → Bool
  | 0, _ => true
  | fuel + 1, b =>
    match pickMRVAux b allPairs5 none with
    | none => true
    | some (i, j, cs) => cs.any fun v ↦ search5 fuel (place b i j v)

private def initBoard (diag : Fin 5 → Fin 5) : Board5 :=
  ⟨⟨some (diag 0), none, none, none, none⟩,
    ⟨none, some (diag 1), none, none, none⟩,
    ⟨none, none, some (diag 2), none, none⟩,
    ⟨none, none, none, some (diag 3), none⟩,
    ⟨none, none, none, none, some (diag 4)⟩⟩

private def hasSchroderFin5WithDiag (diag : Fin 5 → Fin 5) : Bool :=
  search5 25 (initBoard diag)

private def BoardMatches (op : Fin 5 → Fin 5 → Fin 5) (b : Board5) : Prop :=
  ∀ r c a : Fin 5, get2 b r c = some a → op r c = a

private theorem okCell_sound {op : Fin 5 → Fin 5 → Fin 5}
    (hrow : ∀ x, Function.Injective (op x))
    (hcol : ∀ y, Function.Injective (fun x ↦ op x y))
    {b : Board5} (hb : BoardMatches op b) {r c v : Fin 5} (hv : op r c = v) :
    okCell b r c v = true := by
  dsimp only [okCell]
  cases hrc : get2 b r c with
  | some u =>
    simp only [beq_iff_eq]
    exact (hb r c u hrc).symm.trans hv
  | none =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · intro hIR
      obtain ⟨c', hc'⟩ := (inRow_eq_true_iff b r v).mp hIR
      have hc'' : c' = c := hrow r ((hb r c' v hc').trans hv.symm)
      rw [hc'', hrc] at hc'
      cases hc'
    · intro hIC
      obtain ⟨r', hr'⟩ := (inCol_eq_true_iff b c v).mp hIC
      have hr'' : r' = r := hcol c ((hb r' c v hr').trans hv.symm)
      rw [hr'', hrc] at hr'
      cases hr'

private theorem canPlace_sound {op : Fin 5 → Fin 5 → Fin 5}
    (hrow : ∀ x, Function.Injective (op x))
    (hcol : ∀ y, Function.Injective (fun x ↦ op x y))
    (hsch : ∀ x y, op (op x y) (op y x) = x)
    {b : Board5} (hb : BoardMatches op b) {i j v : Fin 5} (hv : op i j = v) :
    canPlace b i j v = true := by
  dsimp only [canPlace]
  rw [okCell_sound hrow hcol hb hv, Bool.true_and]
  cases hji : get2 b j i with
  | none => rfl
  | some w =>
    have hw : op j i = w := hb j i w hji
    have hne : (i == j || v != w) = true := by
      by_cases hij : i = j
      · simp [hij]
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
        right
        intro hvw
        apply hij
        have h1 : op i j = op j i := hv.trans (hvw.trans hw.symm)
        calc
          i = op (op i j) (op j i) := (hsch i j).symm
          _ = op (op j i) (op i j) := by rw [h1]
          _ = j := hsch j i
    have hvw_op : op v w = i := by rw [← hv, ← hw, hsch]
    have hwv_op : op w v = j := by rw [← hv, ← hw, hsch]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hne, okCell_sound hrow hcol hb hvw_op⟩, okCell_sound hrow hcol hb hwv_op⟩

private theorem boardMatches_place {op : Fin 5 → Fin 5 → Fin 5}
    (hsch : ∀ x y, op (op x y) (op y x) = x)
    {b : Board5} (hb : BoardMatches op b) {i j v : Fin 5} (hv : op i j = v) :
    BoardMatches op (place b i j v) := by
  intro r c a ha
  dsimp only [place] at ha
  rw [get2_set2] at ha
  split_ifs at ha with hij
  · rcases hij with ⟨rfl, rfl⟩
    injection ha with hva
    exact hv.trans hva
  · cases hji : get2 b j i with
    | none =>
      rw [hji] at ha
      exact hb r c a ha
    | some w =>
      rw [hji] at ha
      have hw : op j i = w := hb j i w hji
      rw [get2_set2] at ha
      split_ifs at ha with hwv
      · rcases hwv with ⟨rfl, rfl⟩
        injection ha with hja
        rw [← hja, ← hw, ← hv, hsch]
      · rw [get2_set2] at ha
        split_ifs at ha with hvw
        · rcases hvw with ⟨rfl, rfl⟩
          injection ha with hia
          rw [← hia, ← hv, ← hw, hsch]
        · exact hb r c a ha

private theorem pickMRVAux_sound (b : Board5) (cells : List (Fin 5 × Fin 5))
    (best : Option (Fin 5 × Fin 5 × List (Fin 5)))
    (hbest : ∀ i j cs, best = some (i, j, cs) → get2 b i j = none ∧ cs = candsAt b i j)
    {i j : Fin 5} {cs : List (Fin 5)}
    (hres : pickMRVAux b cells best = some (i, j, cs)) :
    get2 b i j = none ∧ cs = candsAt b i j := by
  induction cells generalizing best with
  | nil => exact hbest i j cs hres
  | cons hd tl ih =>
    rcases hd with ⟨r, c⟩
    dsimp only [pickMRVAux] at hres
    cases hrc : get2 b r c with
    | some u =>
      rw [hrc] at hres
      exact ih best hbest hres
    | none =>
      rw [hrc] at hres
      cases hcs : candsAt b r c with
      | nil =>
        rw [hcs] at hres
        injection hres with h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        exact ⟨hrc, hcs.symm⟩
      | cons v vs =>
        rw [hcs] at hres
        cases vs with
        | nil =>
          injection hres with h1
          rcases h1 with ⟨rfl, rfl, rfl⟩
          exact ⟨hrc, hcs.symm⟩
        | cons v2 vs2 =>
          apply ih _ _ hres
          intro i' j' cs' h'
          cases best with
          | none =>
            injection h' with h1
            rcases h1 with ⟨rfl, rfl, rfl⟩
            exact ⟨hrc, hcs.symm⟩
          | some old =>
            rcases old with ⟨bi, bj, bcs⟩
            dsimp only at h'
            by_cases hlen : (v :: v2 :: vs2).length < bcs.length
            · simp only [hlen, ↓reduceIte] at h'
              injection h' with h1
              rcases h1 with ⟨rfl, rfl, rfl⟩
              exact ⟨hrc, hcs.symm⟩
            · simp only [hlen, ↓reduceIte] at h'
              injection h' with h1
              rcases h1 with ⟨rfl, rfl, rfl⟩
              exact hbest i' j' cs' rfl

private theorem search5_sound {op : Fin 5 → Fin 5 → Fin 5}
    (hrow : ∀ x, Function.Injective (op x))
    (hcol : ∀ y, Function.Injective (fun x ↦ op x y))
    (hsch : ∀ x y, op (op x y) (op y x) = x) :
    ∀ (fuel : ℕ) (b : Board5), BoardMatches op b → search5 fuel b = true
  | 0, _, _ => rfl
  | fuel + 1, b, hb => by
    dsimp only [search5]
    cases hpick : pickMRVAux b allPairs5 none with
    | none => rfl
    | some val =>
      rcases val with ⟨i, j, cs⟩
      have ⟨_, hcs⟩ := pickMRVAux_sound b allPairs5 none (fun _ _ _ h ↦ by contradiction) hpick
      have hcan : canPlace b i j (op i j) = true := canPlace_sound hrow hcol hsch hb rfl
      have hmem_cs : op i j ∈ cs := by
        rw [hcs, candsAt, List.mem_filter]
        exact ⟨mem_allFin5 (op i j), hcan⟩
      rw [List.any_eq_true]
      exact ⟨op i j, hmem_cs,
        search5_sound hrow hcol hsch fuel (place b i j (op i j))
          (boardMatches_place hsch hb rfl)⟩

private theorem hasSchroderFin5WithDiag_sound {op : Fin 5 → Fin 5 → Fin 5}
    {diag : Fin 5 → Fin 5}
    (hrow : ∀ x, Function.Injective (op x))
    (hcol : ∀ y, Function.Injective (fun x ↦ op x y))
    (hsch : ∀ x y, op (op x y) (op y x) = x)
    (hdiag : ∀ x, op x x = diag x) :
    hasSchroderFin5WithDiag diag = true := by
  apply search5_sound hrow hcol hsch
  intro r c a ha
  fin_cases r <;> fin_cases c <;>
    dsimp only [initBoard, get2, Vec5.get] at ha <;>
    cases ha <;>
    exact hdiag _

private def diagCanon1 : Fin 5 → Fin 5 := row5 0 2 1 4 3
private def diagCanon2 : Fin 5 → Fin 5 := row5 0 1 2 4 3
private def diagCanon3 : Fin 5 → Fin 5 := row5 0 1 2 3 4

private theorem hasSchroderFin5WithDiag_canon1 : hasSchroderFin5WithDiag diagCanon1 = false := rfl
private theorem hasSchroderFin5WithDiag_canon2 : hasSchroderFin5WithDiag diagCanon2 = false := rfl
private theorem hasSchroderFin5WithDiag_canon3 : hasSchroderFin5WithDiag diagCanon3 = false := rfl

private noncomputable def permOfFive (p0 p1 p2 p3 p4 : Fin 5)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h04 : p0 ≠ p4)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) : Equiv.Perm (Fin 5) :=
  let f : Fin 5 → Fin 5 := row5 p0 p1 p2 p3 p4
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f, row5] at hij <;>
      first
      | rfl
      | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 | exact absurd hij h04
      | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14
      | exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h34
      | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03
      | exact absurd hij.symm h04 | exact absurd hij.symm h12 | exact absurd hij.symm h13
      | exact absurd hij.symm h14 | exact absurd hij.symm h23 | exact absurd hij.symm h24
      | exact absurd hij.symm h34
  (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)).symm

private theorem exists_perm_diag_eq_canon (s : Fin 5 → Fin 5) (hs : ∀ x, s (s x) = x) :
    ∃ σ : Equiv.Perm (Fin 5),
      let s' : Fin 5 → Fin 5 := fun x ↦ σ (s (σ.symm x))
      s' = diagCanon1 ∨ s' = diagCanon2 ∨ s' = diagCanon3 := by
  have sinj : Function.Injective s := fun x y h ↦ by
    have h' := congrArg s h
    simpa [hs] using h'
  by_cases hfixAll : ∀ x : Fin 5, s x = x
  · refine ⟨Equiv.refl (Fin 5), Or.inr (Or.inr (funext fun x ↦ ?_))⟩
    fin_cases x <;> simp [hfixAll, diagCanon3, row5]
  push Not at hfixAll
  obtain ⟨a, ha⟩ := hfixAll
  let b := s a
  have hab : a ≠ b := ha.symm
  have hsb : s b = a := hs a
  let S3 : Finset (Fin 5) := Finset.univ \ {a, b}
  have hS3_card : S3.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  by_cases hfix3 : ∀ x ∈ S3, s x = x
  · let e3 := S3.equivFin.trans (Fin.castOrderIso hS3_card).toEquiv
    let c := (e3.symm 0).1
    let d := (e3.symm 1).1
    let e := (e3.symm 2).1
    have hc_mem := (e3.symm 0).2
    have hd_mem := (e3.symm 1).2
    have he_mem := (e3.symm 2).2
    have hcd : c ≠ d := fun h ↦ absurd (e3.symm.injective (Subtype.ext h)) (by decide)
    have hce : c ≠ e := fun h ↦ absurd (e3.symm.injective (Subtype.ext h)) (by decide)
    have hde : d ≠ e := fun h ↦ absurd (e3.symm.injective (Subtype.ext h)) (by decide)
    simp only [S3, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hc_mem hd_mem he_mem
    let σ := permOfFive c d e a b hcd hce hc_mem.1 hc_mem.2
      hde hd_mem.1 hd_mem.2 he_mem.1 he_mem.2 hab
    refine ⟨σ, Or.inr (Or.inl (funext fun x ↦ ?_))⟩
    have hσ0 : σ.symm 0 = c := rfl
    have hσ1 : σ.symm 1 = d := rfl
    have hσ2 : σ.symm 2 = e := rfl
    have hσ3 : σ.symm 3 = a := rfl
    have hσ4 : σ.symm 4 = b := rfl
    fin_cases x
    · change σ (s (σ.symm 0)) = diagCanon2 0
      rw [hσ0, hfix3 c (e3.symm 0).2, σ.eq_symm_apply.mp hσ0.symm]; rfl
    · change σ (s (σ.symm 1)) = diagCanon2 1
      rw [hσ1, hfix3 d (e3.symm 1).2, σ.eq_symm_apply.mp hσ1.symm]; rfl
    · change σ (s (σ.symm 2)) = diagCanon2 2
      rw [hσ2, hfix3 e (e3.symm 2).2, σ.eq_symm_apply.mp hσ2.symm]; rfl
    · change σ (s (σ.symm 3)) = diagCanon2 3
      rw [hσ3]; change σ b = diagCanon2 3; rw [σ.eq_symm_apply.mp hσ4.symm]; rfl
    · change σ (s (σ.symm 4)) = diagCanon2 4
      rw [hσ4, hsb, σ.eq_symm_apply.mp hσ3.symm]; rfl
  · push Not at hfix3
    obtain ⟨c, hc_mem, hc⟩ := hfix3
    simp only [S3, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hc_mem
    obtain ⟨hca, hcb⟩ := hc_mem
    let d := s c
    have hcd : c ≠ d := hc.symm
    have hsd : s d = c := hs c
    have hda : d ≠ a := fun h ↦ hcb (sinj (h.trans hsb.symm))
    have hdb : d ≠ b := fun h ↦ hca (sinj h)
    let S1 : Finset (Fin 5) := Finset.univ \ {a, b, c, d}
    have hcard4 : ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
      · simp [Ne.symm hcb, Ne.symm hdb]
      · simp [hab, Ne.symm hca, Ne.symm hda]
    have hS1_card : S1.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hcard4]
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hS1_card
    have he_mem : e ∈ S1 := by rw [he_eq]; exact Finset.mem_singleton_self e
    simp only [S1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at he_mem
    obtain ⟨hea, heb, hec, hed⟩ := he_mem
    have hse_mem : s e ∈ S1 := by
      simp only [S1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      refine ⟨fun h ↦ heb (sinj (h.trans hsb.symm)), fun h ↦ hea (sinj h),
        fun h ↦ hed (sinj (h.trans hsd.symm)), fun h ↦ hec (sinj h)⟩
    have hse : s e = e := by rw [he_eq, Finset.mem_singleton] at hse_mem; exact hse_mem
    let σ := permOfFive e a b c d hea heb hec hed hab (Ne.symm hca) (Ne.symm hda)
      (Ne.symm hcb) (Ne.symm hdb) hcd
    refine ⟨σ, Or.inl (funext fun x ↦ ?_)⟩
    have hσ0 : σ.symm 0 = e := rfl
    have hσ1 : σ.symm 1 = a := rfl
    have hσ2 : σ.symm 2 = b := rfl
    have hσ3 : σ.symm 3 = c := rfl
    have hσ4 : σ.symm 4 = d := rfl
    fin_cases x
    · change σ (s (σ.symm 0)) = diagCanon1 0
      rw [hσ0, hse, σ.eq_symm_apply.mp hσ0.symm]; rfl
    · change σ (s (σ.symm 1)) = diagCanon1 1
      rw [hσ1]; change σ b = diagCanon1 1; rw [σ.eq_symm_apply.mp hσ2.symm]; rfl
    · change σ (s (σ.symm 2)) = diagCanon1 2
      rw [hσ2, hsb, σ.eq_symm_apply.mp hσ1.symm]; rfl
    · change σ (s (σ.symm 3)) = diagCanon1 3
      rw [hσ3]; change σ d = diagCanon1 3; rw [σ.eq_symm_apply.mp hσ4.symm]; rfl
    · change σ (s (σ.symm 4)) = diagCanon1 4
      rw [hσ4, hsd, σ.eq_symm_apply.mp hσ3.symm]; rfl

/-- No 5-element Cayley table can simultaneously be a left quasigroup, a right quasigroup, and
satisfy Schröder's identity. -/
theorem not_exists_isSchroder_finFive :
    ¬ ∃ op : Fin 5 → Fin 5 → Fin 5,
      IsLeftQuasigroup (FinTableQuasigroup op) ∧
        IsRightQuasigroup (FinTableQuasigroup op) ∧
        IsSchroder (FinTableQuasigroup op) := by
  rintro ⟨op, hL, hR, hsch⟩
  rw [FinTableQuasigroup.isSchroder_finTableQuasigroup_iff] at hsch
  have hrow : ∀ x, Function.Injective (op x) := fun x y₁ y₂ hy ↦ by
    obtain ⟨_, _, huniq⟩ := (isLeftQuasigroup_iff.mp hL)
      (FinTableQuasigroup.of x) (FinTableQuasigroup.of (op x y₁))
    have h1 : FinTableQuasigroup.of x * FinTableQuasigroup.of y₁ =
        FinTableQuasigroup.of (op x y₁) := rfl
    have h2 : FinTableQuasigroup.of x * FinTableQuasigroup.of y₂ =
        FinTableQuasigroup.of (op x y₁) := FinTableQuasigroup.ext hy.symm
    exact congrArg FinTableQuasigroup.val ((huniq _ h1).trans (huniq _ h2).symm)
  have hcol : ∀ y, Function.Injective (fun x ↦ op x y) := fun y x₁ x₂ hx ↦ by
    obtain ⟨_, _, huniq⟩ := (isRightQuasigroup_iff.mp hR)
      (FinTableQuasigroup.of y) (FinTableQuasigroup.of (op x₁ y))
    have h1 : FinTableQuasigroup.of x₁ * FinTableQuasigroup.of y =
        FinTableQuasigroup.of (op x₁ y) := rfl
    have h2 : FinTableQuasigroup.of x₂ * FinTableQuasigroup.of y =
        FinTableQuasigroup.of (op x₁ y) := FinTableQuasigroup.ext hx.symm
    exact congrArg FinTableQuasigroup.val ((huniq _ h1).trans (huniq _ h2).symm)
  have hinv : ∀ x : Fin 5, op (op x x) (op x x) = x := fun x ↦ hsch x x
  obtain ⟨σ, hcanon⟩ := exists_perm_diag_eq_canon (fun x ↦ op x x) hinv
  let op' : Fin 5 → Fin 5 → Fin 5 := fun x y ↦ σ (op (σ.symm x) (σ.symm y))
  have hrow' : ∀ x, Function.Injective (op' x) := fun x y₁ y₂ hy ↦
    σ.symm.injective (hrow (σ.symm x) (σ.injective hy))
  have hcol' : ∀ y, Function.Injective (fun x ↦ op' x y) := fun y x₁ x₂ hx ↦
    σ.symm.injective (hcol (σ.symm y) (σ.injective hx))
  have hsch' : ∀ x y, op' (op' x y) (op' y x) = x := fun x y ↦ by
    dsimp only [op']
    simp only [Equiv.symm_apply_apply, hsch, Equiv.apply_symm_apply]
  rcases hcanon with h1 | h2 | h3
  · have htrue := hasSchroderFin5WithDiag_sound hrow' hcol' hsch' (congrFun h1)
    rw [hasSchroderFin5WithDiag_canon1] at htrue
    exact Bool.noConfusion htrue
  · have htrue := hasSchroderFin5WithDiag_sound hrow' hcol' hsch' (congrFun h2)
    rw [hasSchroderFin5WithDiag_canon2] at htrue
    exact Bool.noConfusion htrue
  · have htrue := hasSchroderFin5WithDiag_sound hrow' hcol' hsch' (congrFun h3)
    rw [hasSchroderFin5WithDiag_canon3] at htrue
    exact Bool.noConfusion htrue

/-- No quasigroup of order 5 satisfies Schröder's identity. -/
theorem not_isSchroder_of_card_eq_five {Q : Type*} [Quasigroup Q] [Fintype Q]
    (hcard : Fintype.card Q = 5) : ¬ IsSchroder Q := by
  intro hsch
  apply not_exists_isSchroder_finFive
  let e : Q ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  let op : Fin 5 → Fin 5 → Fin 5 := fun x y ↦ e (e.symm x * e.symm y)
  refine ⟨op, ?_, ?_, ?_⟩
  · rw [isLeftQuasigroup_iff]
    intro a b
    refine ⟨FinTableQuasigroup.of (e (Quasigroup.ldiv (e.symm a.val) (e.symm b.val))), ?_, ?_⟩
    · apply FinTableQuasigroup.ext
      change op a.val (e (Quasigroup.ldiv (e.symm a.val) (e.symm b.val))) = b.val
      simp [op]
    · intro x hx
      apply FinTableQuasigroup.ext
      have hx' : e (e.symm a.val * e.symm x.val) = b.val := congrArg FinTableQuasigroup.val hx
      have hx'' : e.symm a.val * e.symm x.val = e.symm b.val := by
        simpa using congrArg e.symm hx'
      have hld : Quasigroup.ldiv (e.symm a.val) (e.symm b.val) = e.symm x.val :=
        Quasigroup.ldiv_eq_iff.mpr hx''
      simpa using congrArg e hld.symm
  · rw [isRightQuasigroup_iff]
    intro a b
    refine ⟨FinTableQuasigroup.of (e (Quasigroup.rdiv (e.symm b.val) (e.symm a.val))), ?_, ?_⟩
    · apply FinTableQuasigroup.ext
      change op (e (Quasigroup.rdiv (e.symm b.val) (e.symm a.val))) a.val = b.val
      simp [op]
    · intro y hy
      apply FinTableQuasigroup.ext
      have hy' : e (e.symm y.val * e.symm a.val) = b.val := congrArg FinTableQuasigroup.val hy
      have hy'' : e.symm y.val * e.symm a.val = e.symm b.val := by
        simpa using congrArg e.symm hy'
      have hrd : Quasigroup.rdiv (e.symm b.val) (e.symm a.val) = e.symm y.val :=
        Quasigroup.rdiv_eq_iff.mpr hy''
      simpa using congrArg e hrd.symm
  · rw [FinTableQuasigroup.isSchroder_finTableQuasigroup_iff]
    intro x y
    dsimp only [op]
    simp only [Equiv.symm_apply_apply, isSchroder_iff.mp hsch, Equiv.apply_symm_apply]

end Papers.arxiv_2206_12844
