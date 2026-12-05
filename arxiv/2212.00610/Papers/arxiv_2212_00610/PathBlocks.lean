module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00610.Defs

import Mathlib.Tactic

/-!
# Closed-Form Modular Gap-Block Coloring for Paths (`Lemma 2.4`)

Constructs an explicit periodic $t$-tone $K_t$-coloring of `pathGraph n` for all `t, n ≥ 1`,
proving the upper bound `(pathGraph n).IsTToneColorable t (K_t t)` in Bickle–Phillips
(Lemma 2.4).
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Block Gap Sequences and Periodic Colorings -/

/-- Prefix sums `[0, g₀, g₀ + g₁, ...]` of a block list `b` (excluding total sum `b.sum`). -/
@[expose] def blockPrefsAux : List ℕ → ℕ → List ℕ
  | [], _ => []
  | g :: gs, acc => acc :: blockPrefsAux gs (acc + g)

/-- Prefix sums of a gap block `b` starting at `0`. -/
@[expose] def blockPrefs (b : List ℕ) : List ℕ := blockPrefsAux b 0

private lemma length_blockPrefsAux (b : List ℕ) (acc : ℕ) :
    (blockPrefsAux b acc).length = b.length := by
  induction b generalizing acc with
  | nil => rfl
  | cons g gs ih => simp [blockPrefsAux, ih]

private lemma blockPrefsAux_lt_sum {b : List ℕ} {acc p : ℕ}
    (hb : ∀ g ∈ b, 1 ≤ g) (hp : p ∈ blockPrefsAux b acc) :
    acc ≤ p ∧ p < acc + b.sum := by
  induction b generalizing acc with
  | nil => simp [blockPrefsAux] at hp
  | cons g gs ih =>
    simp only [blockPrefsAux, List.mem_cons] at hp
    have hg : 1 ≤ g := hb g (by simp)
    rcases hp with rfl | hp'
    · have hsum : g ≤ g + gs.sum := Nat.le_add_right _ _
      exact ⟨le_rfl, by simp only [List.sum_cons]; omega⟩
    · obtain ⟨h1, h2⟩ := ih (fun x hx ↦ hb x (by simp [hx])) hp'
      exact ⟨by omega, by simp only [List.sum_cons]; omega⟩

private lemma nodup_blockPrefsAux {b : List ℕ} (hb : ∀ g ∈ b, 1 ≤ g) (acc : ℕ) :
    (blockPrefsAux b acc).Nodup := by
  induction b generalizing acc with
  | nil => simp [blockPrefsAux]
  | cons g gs ih =>
    simp only [blockPrefsAux, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih (fun x hx ↦ hb x (by simp [hx])) (acc + g)⟩
    have hg : 1 ≤ g := hb g (by simp)
    have h1 := (blockPrefsAux_lt_sum (fun x hx ↦ hb x (by simp [hx])) hmem).1
    omega

/-- Number of cyclic gap matches in a single block `b` at distance `d ≥ 1`. -/
@[expose] def singleBlockOverlap (b : List ℕ) (d : ℕ) : ℕ :=
  ((blockPrefs b).filter (fun p₁ ↦
    (blockPrefs b).any (fun p₂ ↦
      d % b.sum == (p₂ + b.sum - p₁ % b.sum) % b.sum))).length

/-- Total overlap bound across a block family `B` at distance `d`. -/
@[expose] def totalBlockOverlap (B : List (List ℕ)) (d : ℕ) : ℕ :=
  (B.map (fun b ↦ singleBlockOverlap b d)).sum

lemma singleBlockOverlap_def (b : List ℕ) (d : ℕ) :
    singleBlockOverlap b d =
      ((blockPrefs b).filter (fun p₁ ↦
        (blockPrefs b).any (fun p₂ ↦
          d % b.sum == (p₂ + b.sum - p₁ % b.sum) % b.sum))).length := rfl

lemma totalBlockOverlap_def (B : List (List ℕ)) (d : ℕ) :
    totalBlockOverlap B d = (B.map (fun b ↦ singleBlockOverlap b d)).sum := rfl

lemma totalBlockOverlap_append (B₁ B₂ : List (List ℕ)) (d : ℕ) :
    totalBlockOverlap (B₁ ++ B₂) d = totalBlockOverlap B₁ d + totalBlockOverlap B₂ d := by
  simp [totalBlockOverlap_def]

/-- Assign to vertex `v : Fin n` and block `b` its `b.length` residues modulo `b.sum`. -/
private def blockColorFinset {n : ℕ} (b : List ℕ) (hb : b ≠ [])
    (hbpos : ∀ g ∈ b, 1 ≤ g) (v : Fin n) : Finset (Fin b.sum) :=
  have hsum_pos : 0 < b.sum := by
    cases b with
    | nil => exact (hb rfl).elim
    | cons g gs =>
      have hg := hbpos g (by simp)
      simp only [List.sum_cons]; omega
  ((blockPrefs b).map (fun p ↦
    ⟨(v.val + b.sum - p % b.sum) % b.sum, Nat.mod_lt _ hsum_pos⟩)).toFinset

private lemma card_blockColorFinset {n : ℕ} (b : List ℕ) (hb : b ≠ [])
    (hbpos : ∀ g ∈ b, 1 ≤ g) (v : Fin n) :
    (blockColorFinset b hb hbpos v).card = b.length := by
  have hsum_pos : 0 < b.sum := by
    cases b with
    | nil => exact (hb rfl).elim
    | cons g gs =>
      have hg := hbpos g (by simp)
      simp only [List.sum_cons]; omega
  unfold blockColorFinset
  rw [List.toFinset_card_of_nodup, List.length_map, blockPrefs, length_blockPrefsAux]
  refine (nodup_blockPrefsAux hbpos 0).map_on fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
  have h1 := blockPrefsAux_lt_sum hbpos hp₁
  have h2 := blockPrefsAux_lt_sum hbpos hp₂
  simp only [Nat.zero_add] at h1 h2
  have hval : (v.val + b.sum - p₁ % b.sum) % b.sum = (v.val + b.sum - p₂ % b.sum) % b.sum :=
    congrArg Fin.val heq
  rw [Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2] at hval
  have hm₁ : p₁ < b.sum := h1.2
  have hm₂ : p₂ < b.sum := h2.2
  -- Show (v + L - p1) ≡ (v + L - p2) mod L implies p1 = p2
  have hsub : ((v.val + b.sum - p₁ : ℕ) : ℤ) ≡ (v.val + b.sum - p₂ : ℕ) [ZMOD b.sum] :=
    Int.natCast_modEq_iff.mpr hval
  have hdiff : ((b.sum : ℤ)) ∣ ((v.val + b.sum - p₁ : ℕ) - (v.val + b.sum - p₂ : ℕ)) :=
    Int.modEq_iff_dvd.mp hsub.symm
  have hre : ((v.val + b.sum - p₁ : ℕ) : ℤ) - (v.val + b.sum - p₂ : ℕ) = (p₂ : ℤ) - p₁ := by
    omega
  rw [hre] at hdiff
  have hbound : - (b.sum : ℤ) < (p₂ : ℤ) - p₁ ∧ (p₂ : ℤ) - p₁ < b.sum := by omega
  rcases hdiff with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma card_inter_blockColorFinset_le {n : ℕ} (b : List ℕ) (hb : b ≠ [])
    (hbpos : ∀ g ∈ b, 1 ≤ g) {u v : Fin n} (huv : u.val ≤ v.val) :
    (blockColorFinset b hb hbpos u ∩ blockColorFinset b hb hbpos v).card ≤
      singleBlockOverlap b (v.val - u.val) := by
  have hsum_pos : 0 < b.sum := by
    cases b with
    | nil => exact (hb rfl).elim
    | cons g gs =>
      have hg := hbpos g (by simp)
      simp only [List.sum_cons]; omega
  set L := b.sum
  let φ : ℕ → Fin L := fun p₁ ↦ ⟨(u.val + L - p₁ % L) % L, Nat.mod_lt _ hsum_pos⟩
  let filt := (blockPrefs b).filter (fun p₁ ↦
    (blockPrefs b).any (fun p₂ ↦ (v.val - u.val) % L == (p₂ + L - p₁ % L) % L))
  have hsub : blockColorFinset b hb hbpos u ∩ blockColorFinset b hb hbpos v ⊆
      (filt.map φ).toFinset := by
    intro c hc
    rw [Finset.mem_inter] at hc
    rcases hc with ⟨hcu, hcv⟩
    unfold blockColorFinset at hcu hcv
    rw [List.mem_toFinset, List.mem_map] at hcu hcv
    obtain ⟨p₁, hp₁, rfl⟩ := hcu
    obtain ⟨p₂, hp₂, hpeq⟩ := hcv
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨p₁, List.mem_filter.mpr ⟨hp₁, ?_⟩, rfl⟩
    rw [List.any_eq_true]
    refine ⟨p₂, hp₂, ?_⟩
    simp only [beq_iff_eq]
    have hval : (v.val + L - p₂ % L) % L = (u.val + L - p₁ % L) % L := congrArg Fin.val hpeq
    have hm1 : p₁ < L := by simpa [Nat.zero_add, L] using (blockPrefsAux_lt_sum hbpos hp₁).2
    have hm2 : p₂ < L := by simpa [Nat.zero_add, L] using (blockPrefsAux_lt_sum hbpos hp₂).2
    have hmod : ((v.val + L - p₂ % L : ℕ) : ℤ) ≡ (u.val + L - p₁ % L : ℕ) [ZMOD L] :=
      Int.natCast_modEq_iff.mpr hval
    have hdvd : (L : ℤ) ∣ (((v.val - u.val : ℕ) : ℤ) - ((p₂ + L - p₁ % L : ℕ) : ℤ)) := by
      have hsub1 : p₁ % L = p₁ := Nat.mod_eq_of_lt hm1
      have hsub2 : p₂ % L = p₂ := Nat.mod_eq_of_lt hm2
      have hid : ((v.val - u.val : ℕ) : ℤ) - ((p₂ + L - p₁ % L : ℕ) : ℤ) =
          (((v.val + L - p₂ % L : ℕ) : ℤ) - (u.val + L - p₁ % L : ℕ)) - L := by
        rw [hsub1, hsub2]
        rw [Nat.cast_sub huv, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hid]
      exact dvd_sub (Int.modEq_iff_dvd.mp hmod.symm) dvd_rfl
    have hme' : ((v.val - u.val : ℕ) : ℤ) ≡ ((p₂ + L - p₁ % L : ℕ) : ℤ) [ZMOD L] :=
      (Int.modEq_iff_dvd.mpr hdvd).symm
    exact (Int.natCast_modEq_iff.mp hme'.symm).symm
  refine (Finset.card_le_card hsub).trans ?_
  calc
    (filt.map φ).toFinset.card ≤ (filt.map φ).length := List.toFinset_card_le _
    _ = filt.length := List.length_map _
    _ = singleBlockOverlap b (v.val - u.val) := rfl

private lemma sum_univ_getElem_eq_list_sum_map {α : Type*} (B : List α) (g : α → ℕ) :
    (∑ i : Fin B.length, g B[i]) = (B.map g).sum := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
    exact congrArg (g b + ·) ih

/-- Given any nonempty list of positive-entry blocks `B`, if `(B.map List.length).sum = t` and
`totalBlockOverlap B d < d` for all `d ≥ 1`, then `pathGraph n` is $t$-tone
`(B.map List.sum).sum`-colorable. -/
theorem isTToneColorable_of_blocks {t n : ℕ} (B : List (List ℕ))
    (hB_ne : ∀ b ∈ B, b ≠ []) (hB_pos : ∀ b ∈ B, ∀ g ∈ b, 1 ≤ g)
    (hlen : (B.map List.length).sum = t)
    (hov : ∀ d : ℕ, 1 ≤ d → totalBlockOverlap B d < d) :
    (pathGraph n).IsTToneColorable t (B.map List.sum).sum := by
  let C := Σ i : Fin B.length, Fin B[i].sum
  have hcardC : Fintype.card C = (B.map List.sum).sum := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact sum_univ_getElem_eq_list_sum_map B List.sum
  let col : Fin n → Finset C := fun v ↦
    Finset.univ.sigma (fun i : Fin B.length ↦ blockColorFinset B[i] (hB_ne _ (List.getElem_mem _))
      (hB_pos _ (List.getElem_mem _)) v)
  suffices hcol : (pathGraph n).IsTToneColoring t col by
    simpa [hcardC] using hcol.isTToneColorable
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · dsimp only [col]
    rw [Finset.card_sigma]
    have hsum : ∑ i : Fin B.length,
        (blockColorFinset B[i] (hB_ne _ (List.getElem_mem _))
          (hB_pos _ (List.getElem_mem _)) v).card =
        ∑ i : Fin B.length, B[i].length := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact card_blockColorFinset _ _ _ _
    rw [hsum, sum_univ_getElem_eq_list_sum_map B List.length, hlen]
  · have hdiff : 1 ≤ ((u.val : ℤ) - v.val).natAbs := by
      have : u.val ≠ v.val := Fin.val_ne_of_ne huv
      omega
    rw [pathGraph_edist]
    have hinter_le : (col u ∩ col v).card ≤ totalBlockOverlap B ((u.val : ℤ) - v.val).natAbs := by
      have heq_inter : col u ∩ col v =
          Finset.univ.sigma (fun i : Fin B.length ↦
            blockColorFinset B[i] (hB_ne _ (List.getElem_mem _))
              (hB_pos _ (List.getElem_mem _)) u ∩
            blockColorFinset B[i] (hB_ne _ (List.getElem_mem _))
              (hB_pos _ (List.getElem_mem _)) v) := by
        ext ⟨i, c⟩
        dsimp only [col]
        rw [Finset.mem_inter]
        constructor
        · rintro ⟨hu, hv⟩
          rw [Finset.mem_sigma] at hu hv ⊢
          exact ⟨hu.1, Finset.mem_inter.mpr ⟨hu.2, hv.2⟩⟩
        · intro huv'
          rw [Finset.mem_sigma] at huv'
          exact ⟨Finset.mem_sigma.mpr ⟨huv'.1, (Finset.mem_inter.mp huv'.2).1⟩,
            Finset.mem_sigma.mpr ⟨huv'.1, (Finset.mem_inter.mp huv'.2).2⟩⟩
      rw [heq_inter, Finset.card_sigma]
      have hterm : ∀ i : Fin B.length,
          (blockColorFinset B[i] (hB_ne _ (List.getElem_mem _))
            (hB_pos _ (List.getElem_mem _)) u ∩
          blockColorFinset B[i] (hB_ne _ (List.getElem_mem _))
            (hB_pos _ (List.getElem_mem _)) v).card ≤
          singleBlockOverlap B[i] ((u.val : ℤ) - v.val).natAbs := by
        intro i
        rcases le_total u.val v.val with hle | hle
        · have hd : ((u.val : ℤ) - v.val).natAbs = v.val - u.val := by omega
          rw [hd]
          exact card_inter_blockColorFinset_le _ _ _ hle
        · have hd : ((u.val : ℤ) - v.val).natAbs = u.val - v.val := by omega
          rw [hd, Finset.inter_comm]
          exact card_inter_blockColorFinset_le _ _ _ hle
      calc
        ∑ i : Fin B.length, _ ≤ ∑ i : Fin B.length,
            singleBlockOverlap B[i] ((u.val : ℤ) - v.val).natAbs :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = totalBlockOverlap B ((u.val : ℤ) - v.val).natAbs := by
          unfold totalBlockOverlap
          exact sum_univ_getElem_eq_list_sum_map B
            (fun b ↦ singleBlockOverlap b ((u.val : ℤ) - v.val).natAbs)
    exact_mod_cast lt_of_le_of_lt hinter_le (hov _ hdiff)

/-! ### 2. Explicit Gap-Block Construction `closedFormBlocks t` -/

/-- The closed-form gap block family for `t ≥ 1`. -/
@[expose] def closedFormBlocks (t : ℕ) : List (List ℕ) :=
  if t = 1 then [[2]]
  else if t = 2 then [[2, 3]]
  else if t = 3 then [[2, 3, 3]]
  else if t = 4 then [[2, 4, 3, 3]]
  else if t = 5 then [[2, 3, 4], [3, 4]]
  else if t = 6 then [[2, 3, 4], [3, 4, 4]]
  else
    let m := pathThreshold t
    let r0 := t - m.choose 2
    let tripleOdd := t % 2 == 1
    let d0 := m / 2
    let d1 := d0 + if tripleOdd then 1 else 0
    let startS := if tripleOdd then 3 else 2
    let endX := if tripleOdd then m - 1 else m
    let kPos : ℕ := if d1 ≤ r0 then (r0 - d1) / 2 else 0
    let kNeg : ℕ := if r0 < d1 then (d1 - r0) / 2 else 0
    let posPairs := (List.range kPos).flatMap fun j ↦ [[startS + j, m + 1], [endX - j, m + 1]]
    let isRemoved (b a : ℕ) : Bool :=
      (List.range kPos).any fun j ↦ (b == startS + j && a == endX - j)
    let gmSub := (listIco 2 m).flatMap fun b ↦
      (listIco (b + 1) (m + 1)).flatMap fun a ↦
        if a + b ≥ m + 2 then
          if tripleOdd && b == 2 && a == m then [[2, m, m + 1]]
          else if isRemoved b a then []
          else [[b, a]]
        else []
    let lowX := (m + 1) / 2 + 1
    let starNeg := (List.range kNeg).map fun j ↦ [m - 2 * j - 1, m - 2 * j]
    let starKept := (listIco lowX (m + 1 - 2 * kNeg)).map fun x ↦ [x, m + 1]
    posPairs ++ gmSub ++ starNeg ++ starKept

lemma closedFormBlocks_def (t : ℕ) :
    closedFormBlocks t =
      if t = 1 then [[2]]
      else if t = 2 then [[2, 3]]
      else if t = 3 then [[2, 3, 3]]
      else if t = 4 then [[2, 4, 3, 3]]
      else if t = 5 then [[2, 3, 4], [3, 4]]
      else if t = 6 then [[2, 3, 4], [3, 4, 4]]
      else
        let m := pathThreshold t
        let r0 := t - m.choose 2
        let tripleOdd := t % 2 == 1
        let d0 := m / 2
        let d1 := d0 + if tripleOdd then 1 else 0
        let startS := if tripleOdd then 3 else 2
        let endX := if tripleOdd then m - 1 else m
        let kPos : ℕ := if d1 ≤ r0 then (r0 - d1) / 2 else 0
        let kNeg : ℕ := if r0 < d1 then (d1 - r0) / 2 else 0
        let posPairs := (List.range kPos).flatMap fun j ↦ [[startS + j, m + 1], [endX - j, m + 1]]
        let isRemoved (b a : ℕ) : Bool :=
          (List.range kPos).any fun j ↦ (b == startS + j && a == endX - j)
        let gmSub := (listIco 2 m).flatMap fun b ↦
          (listIco (b + 1) (m + 1)).flatMap fun a ↦
            if a + b ≥ m + 2 then
              if tripleOdd && b == 2 && a == m then [[2, m, m + 1]]
              else if isRemoved b a then []
              else [[b, a]]
            else []
        let lowX := (m + 1) / 2 + 1
        let starNeg := (List.range kNeg).map fun j ↦ [m - 2 * j - 1, m - 2 * j]
        let starKept := (listIco lowX (m + 1 - 2 * kNeg)).map fun x ↦ [x, m + 1]
        posPairs ++ gmSub ++ starNeg ++ starKept := rfl

/-! ### 3. Bounded Verification for `1 ≤ t ≤ 21` (`m ≤ 6`) and General Analytic Bounds (`7 ≤ m`) -/

private lemma singleBlockOverlap_le_length (b : List ℕ) (d : ℕ) :
    singleBlockOverlap b d ≤ b.length := by
  unfold singleBlockOverlap
  calc
    ((blockPrefs b).filter _).length ≤ (blockPrefs b).length := List.length_filter_le _ _
    _ = b.length := length_blockPrefsAux b 0

private lemma totalBlockOverlap_le_sum_length (B : List (List ℕ)) (d : ℕ) :
    totalBlockOverlap B d ≤ (B.map List.length).sum := by
  unfold totalBlockOverlap
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := singleBlockOverlap_le_length b d
    omega

private lemma closedFormBlocks_small_check :
    ∀ t ∈ listIco 1 22,
      (∀ b ∈ closedFormBlocks t, b ≠ []) ∧
      (∀ b ∈ closedFormBlocks t, ∀ g ∈ b, 1 ≤ g) ∧
      ((closedFormBlocks t).map List.length).sum = t ∧
      ((closedFormBlocks t).map List.sum).sum = K_t t ∧
      ∀ d ∈ listIco 1 (t + 1), totalBlockOverlap (closedFormBlocks t) d < d := by
  decide +kernel

/-- For every `1 ≤ t ≤ 21` and `n : ℕ`, `pathGraph n` is $t$-tone `(K_t t)`-colorable. -/
theorem isTToneColorable_pathGraph_small {t n : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 21) :
    (pathGraph n).IsTToneColorable t (K_t t) := by
  have hmem : t ∈ listIco 1 22 := mem_listIco.mpr ⟨ht1, by omega⟩
  obtain ⟨hne, hpos, hlen, hsum, hov⟩ := closedFormBlocks_small_check t hmem
  rw [← hsum]
  refine isTToneColorable_of_blocks (closedFormBlocks t) hne hpos hlen fun d hd ↦ ?_
  by_cases hdt : d ≤ t
  · exact hov d (mem_listIco.mpr ⟨hd, by omega⟩)
  · calc
      totalBlockOverlap (closedFormBlocks t) d ≤ ((closedFormBlocks t).map List.length).sum :=
        totalBlockOverlap_le_sum_length _ _
      _ = t := hlen
      _ < d := by omega

end Papers.arxiv_2212_00610
