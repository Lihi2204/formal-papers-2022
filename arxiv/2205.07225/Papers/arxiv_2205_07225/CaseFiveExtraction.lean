module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.CaseFiveZoneSoundness

import Mathlib.Tactic.Linarith

/-!
# Boundary-Zone Extraction and Realization for Minimal Ordered Coverings

This module bridges arbitrary continuous minimal ordered covering families
`IsMinimalOrderedCovering a b c d π ori f` to the finite zone enumeration `allZoneLists` and
coordinate realization hypotheses of `checkZoneLayout_sound` (`arXiv:2205.07225v1`, Section 1,
Theorem 1.3 & Section 2, Remark 2.9), formalized under standard Lean axioms:

1. **Boundary-zone extraction**: `zoneOf` classifies each interior boundary of $(c_q, d_q)$ as
   either an even interior-split zone $2 m$ or an odd gap zone $2 m + 1$, and proves that the
   resulting zone list belongs to `allZoneLists (2 * k - 1) (k - 1) 0`.
2. **Coordinate realization**: `ptRealLoop` assigns strictly increasing real positions to all raw
   grid points $[0, \mathrm{aRaw}(k))$ matching `aRaw`, `bRaw`, `cRawOf`, and `dRawOf`.
3. **Extraction bridge**: `exists_periodicPt_of_minimalOrderedCovering` shows that any minimal
   ordered covering of size $k \ge 2$ whose exhaustive zone list passes `checkZoneLayout` admits a
   periodic point of period at most $k$.

## Main declarations

- `Papers.arxiv_2205_07225.exists_periodicPt_of_minimalOrderedCovering`: extracts a periodic point
  of period at most $k$ from `IsMinimalOrderedCovering` and exhaustive `checkZoneLayout`
  verification.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 1, Theorem 1.3 & Section 2, Remark 2.5, Remark 2.9: finite boundary-zone
    classification and order-realization bridge.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Local equation lemmas for zone and raw-grid functions -/

private lemma countEq_nil (target : ℕ) : countEq target [] = 0 := rfl

private lemma countEq_cons_pos {target z : ℕ} (zs : List ℕ) (h : z = target) :
    countEq target (z :: zs) = countEq target zs + 1 := by
  change (match Nat.beq z target with
    | true => countEq target zs + 1 | false => countEq target zs) = _
  rw [Nat.beq_eq.mpr h]

private lemma countEq_cons_neg {target z : ℕ} (zs : List ℕ) (h : z ≠ target) :
    countEq target (z :: zs) = countEq target zs := by
  change (match Nat.beq z target with
    | true => countEq target zs + 1 | false => countEq target zs) = _
  cases hb : Nat.beq z target
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma countEqBefore_zero (target : ℕ) (zs : List ℕ) :
    countEqBefore target 0 zs = 0 :=
  rfl

private lemma countEqBefore_succ_pos {target q z : ℕ} (zs : List ℕ) (h : z = target) :
    countEqBefore target (q + 1) (z :: zs) = countEqBefore target q zs + 1 := by
  change (match Nat.beq z target with
    | true => countEqBefore target q zs + 1 | false => countEqBefore target q zs) = _
  rw [Nat.beq_eq.mpr h]

private lemma countEqBefore_succ_neg {target q z : ℕ} (zs : List ℕ) (h : z ≠ target) :
    countEqBefore target (q + 1) (z :: zs) = countEqBefore target q zs := by
  change (match Nat.beq z target with
    | true => countEqBefore target q zs + 1 | false => countEqBefore target q zs) = _
  cases hb : Nat.beq z target
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma aRaw_zero (zones : List ℕ) : aRaw zones 0 = 0 := rfl

private lemma aRaw_succ (zones : List ℕ) (m : ℕ) :
    aRaw zones (m + 1) = aRaw zones m + 2 + countEq (2 * m) zones :=
  rfl

private lemma bRaw_eq (zones : List ℕ) (m : ℕ) :
    bRaw zones m = aRaw zones m + 1 + countEq (2 * m) zones :=
  rfl

private lemma splitRaw_eq (zones : List ℕ) (q : ℕ) :
    splitRaw zones q =
      let zq := nthZero zones q
      aRaw zones (zq / 2) + 1 + countEqBefore zq q zones :=
  rfl

private lemma cRawOf_eq (zones : List ℕ) (q : ℕ) :
    cRawOf zones q =
      (match Nat.beq q 0 with
      | true => 0
      | false =>
        let zq := nthZero zones (q - 1)
        match Nat.beq (zq % 2) 0 with
        | true => splitRaw zones (q - 1)
        | false => aRaw zones (zq / 2 + 1)) :=
  rfl

private lemma dRawOf_eq (k : ℕ) (zones : List ℕ) (q : ℕ) :
    dRawOf k zones q =
      (match Nat.beq q (k - 1) with
      | true => bRaw zones (k - 1)
      | false =>
        let zq := nthZero zones q
        match Nat.beq (zq % 2) 0 with
        | true => splitRaw zones q
        | false => bRaw zones (zq / 2)) :=
  rfl

private lemma prependEachAcc_nil (z : ℕ) (acc : List (List ℕ)) :
    prependEachAcc z [] acc = acc :=
  rfl

private lemma prependEachAcc_cons (z : ℕ) (tail : List ℕ) (tails acc : List (List ℕ)) :
    prependEachAcc z (tail :: tails) acc = (z :: tail) :: prependEachAcc z tails acc :=
  rfl

private lemma expandZoneChoices_nil (subFn : ℕ → List (List ℕ)) :
    expandZoneChoices subFn [] = [] :=
  rfl

private lemma expandZoneChoices_cons (subFn : ℕ → List (List ℕ)) (z : ℕ) (zs : List ℕ) :
    expandZoneChoices subFn (z :: zs) =
      prependEachAcc z (subFn (match Nat.beq (z % 2) 0 with | true => z | false => z + 1))
        (expandZoneChoices subFn zs) :=
  rfl

private lemma allZoneLists_zero (bound lo : ℕ) : allZoneLists bound 0 lo = [[]] := rfl

private lemma allZoneLists_succ (bound m lo : ℕ) :
    allZoneLists bound (m + 1) lo =
      expandZoneChoices (allZoneLists bound m) (rangeFrom lo (bound - lo)) :=
  rfl

/-! ### 2. Boundary-zone extraction and `allZoneLists` membership -/

private noncomputable def zoneOf {k : ℕ} (a b c d : Fin k → ℝ) (q : Fin (k - 1)) : ℕ := by
  classical exact
    if h : (∃ m : Fin k, a m < d ⟨q.1, by omega⟩ ∧ d ⟨q.1, by omega⟩ < b m) then
      2 * h.choose.1
    else if h' : (∃ m : Fin (k - 1),
        d ⟨q.1, by omega⟩ = b ⟨m.1, by omega⟩ ∧ c ⟨q.1 + 1, by omega⟩ = a ⟨m.1 + 1, by omega⟩) then
      2 * h'.choose.1 + 1
    else 0

private lemma le_of_a_lt_b {k : ℕ} {a b : Fin k → ℝ}
    (hab_sep : ∀ ⦃m₁ m₂ : Fin k⦄, m₁ < m₂ → b m₁ < a m₂)
    {m₁ m₂ : Fin k} (h : a m₁ < b m₂) : m₁ ≤ m₂ := by
  by_contra! hlt
  exact h.not_gt (hab_sep hlt)

private lemma zoneOf_spec {k : ℕ} {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)}
    {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f) (q : Fin (k - 1)) :
    let z := zoneOf a b c d q
    z < 2 * k - 1 ∧
    (z % 2 = 0 → ∃ hm : z / 2 < k,
      d ⟨q.1, by omega⟩ = c ⟨q.1 + 1, by omega⟩ ∧
      a ⟨z / 2, hm⟩ < d ⟨q.1, by omega⟩ ∧ d ⟨q.1, by omega⟩ < b ⟨z / 2, hm⟩) ∧
    (z % 2 ≠ 0 → ∃ hm : z / 2 < k - 1,
      d ⟨q.1, by omega⟩ < c ⟨q.1 + 1, by omega⟩ ∧
      d ⟨q.1, by omega⟩ = b ⟨z / 2, by omega⟩ ∧
      c ⟨q.1 + 1, by omega⟩ = a ⟨z / 2 + 1, by omega⟩) := by
  classical
  rcases isMinimalOrderedCovering_iff.mp hmin with
    ⟨_, hab_lt, hab_sep, _, _, _, _, hdich, _⟩
  have hnot_oo : ∀ (m₀ : Fin (k - 1)) (m : Fin k),
      ¬ (a m < b ⟨m₀.1, by omega⟩ ∧ b ⟨m₀.1, by omega⟩ < b m) := by
    intro m₀ m ⟨h1, h2⟩
    have hm_le : m ≤ ⟨m₀.1, by omega⟩ := le_of_a_lt_b hab_sep h1
    rcases hm_le.eq_or_lt with heq | hlt
    · rw [heq] at h2; exact lt_irrefl _ h2
    · exact h2.not_gt ((hab_sep hlt).trans (hab_lt ⟨m₀.1, by omega⟩))
  dsimp only [zoneOf]
  split_ifs with h h'
  · let m := h.choose
    have hm := h.choose_spec
    have hz_mod : (2 * m.1) % 2 = 0 := Nat.mul_mod_right 2 m.1
    have hz_div : (2 * m.1) / 2 = m.1 := by omega
    refine ⟨by omega, fun _ ↦ ⟨by omega, ?_, by simpa [hz_div] using hm⟩,
      fun hne ↦ absurd hz_mod hne⟩
    rcases hdich q with ⟨heq, _⟩ | ⟨_, m₀, hdm, _⟩
    · exact heq
    · exact absurd ⟨hdm ▸ hm.1, hdm ▸ hm.2⟩ (hnot_oo m₀ m)
  · let m := h'.choose
    have hm := h'.choose_spec
    have hz_mod : (2 * m.1 + 1) % 2 ≠ 0 := by omega
    have hz_div : (2 * m.1 + 1) / 2 = m.1 := by omega
    refine ⟨by omega, fun heq ↦ absurd heq hz_mod, fun _ ↦ ⟨by omega, ?_, ?_⟩⟩
    · rcases hdich q with ⟨_, r, hr1, hr2⟩ | ⟨hlt, _⟩
      · exact absurd ⟨r, hr1, hr2⟩ h
      · exact hlt
    · have heq1 : (⟨(2 * m.1 + 1) / 2, by omega⟩ : Fin k) = ⟨m.1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have heq2 : (⟨(2 * m.1 + 1) / 2 + 1, by omega⟩ : Fin k) = ⟨m.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact ⟨hm.1.trans (congrArg b heq1.symm), hm.2.trans (congrArg a heq2.symm)⟩
  · exfalso
    rcases hdich q with ⟨_, r, hr⟩ | ⟨_, r, hr⟩
    · exact h ⟨r, hr⟩
    · exact h' ⟨r, hr⟩

private lemma zoneOf_step_le {k : ℕ} {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)}
    {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f) (q : Fin (k - 1)) (hq1 : q.1 + 1 < k - 1) :
    let z₁ := zoneOf a b c d q
    let z₂ := zoneOf a b c d ⟨q.1 + 1, hq1⟩
    (if z₁ % 2 = 0 then z₁ else z₁ + 1) ≤ z₂ := by
  have hfields := isMinimalOrderedCovering_iff.mp hmin
  have hab_sep := hfields.2.2.1
  have hc_lt := hfields.2.2.2.2.1
  obtain ⟨_, h1e, h1o⟩ := zoneOf_spec hmin q
  obtain ⟨_, h2e, h2o⟩ := zoneOf_spec hmin ⟨q.1 + 1, hq1⟩
  let z₁ := zoneOf a b c d q
  let z₂ := zoneOf a b c d ⟨q.1 + 1, hq1⟩
  have hc2_lt : c ⟨q.1 + 1, by omega⟩ < d ⟨q.1 + 1, by omega⟩ := hc_lt ⟨q.1 + 1, by omega⟩
  dsimp only
  split_ifs with hz1
  · obtain ⟨hm₁, hd1, ha1, _⟩ := h1e hz1
    by_cases hz2 : z₂ % 2 = 0
    · obtain ⟨hm₂, _, _, hb2⟩ := h2e hz2
      have hle : (⟨z₁ / 2, hm₁⟩ : Fin k) ≤ ⟨z₂ / 2, hm₂⟩ :=
        le_of_a_lt_b hab_sep (ha1.trans (hd1 ▸ hc2_lt.trans hb2))
      have : z₁ / 2 ≤ z₂ / 2 := Fin.le_def.mp hle
      omega
    · obtain ⟨hm₂, _, hb2, _⟩ := h2o hz2
      have hle : (⟨z₁ / 2, hm₁⟩ : Fin k) ≤ ⟨z₂ / 2, by omega⟩ :=
        le_of_a_lt_b hab_sep (ha1.trans (hd1 ▸ hc2_lt.trans_eq hb2))
      have : z₁ / 2 ≤ z₂ / 2 := Fin.le_def.mp hle
      omega
  · obtain ⟨hm₁, _, _, hc1⟩ := h1o hz1
    by_cases hz2 : z₂ % 2 = 0
    · obtain ⟨hm₂, _, _, hb2⟩ := h2e hz2
      have hle : (⟨z₁ / 2 + 1, by omega⟩ : Fin k) ≤ ⟨z₂ / 2, hm₂⟩ :=
        le_of_a_lt_b hab_sep (hc1 ▸ hc2_lt.trans hb2)
      have : z₁ / 2 + 1 ≤ z₂ / 2 := Fin.le_def.mp hle
      omega
    · obtain ⟨hm₂, _, hb2, _⟩ := h2o hz2
      have hle : (⟨z₁ / 2 + 1, by omega⟩ : Fin k) ≤ ⟨z₂ / 2, by omega⟩ :=
        le_of_a_lt_b hab_sep (hc1 ▸ hc2_lt.trans_eq hb2)
      have : z₁ / 2 + 1 ≤ z₂ / 2 := Fin.le_def.mp hle
      omega

private lemma mem_prependEachAcc_iff {z : ℕ} {tail : List ℕ} {tails acc : List (List ℕ)} :
    tail ∈ prependEachAcc z tails acc ↔ (∃ t ∈ tails, tail = z :: t) ∨ tail ∈ acc := by
  induction tails generalizing acc with
  | nil => rw [prependEachAcc_nil]; simp
  | cons u us ih =>
    rw [prependEachAcc_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩ | hacc)
      · exact Or.inl ⟨u, List.mem_cons_self, rfl⟩
      · exact Or.inl ⟨t, List.mem_cons_of_mem u ht, rfl⟩
      · exact Or.inr hacc
    · rintro (⟨t, ht, rfl⟩ | hacc)
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨t, ht', rfl⟩)
      · exact Or.inr (Or.inr hacc)

private lemma mem_expandZoneChoices_iff {subFn : ℕ → List (List ℕ)} {zs : List ℕ}
    {l : List ℕ} :
    l ∈ expandZoneChoices subFn zs ↔
      ∃ z ∈ zs, ∃ t ∈ subFn (match Nat.beq (z % 2) 0 with | true => z | false => z + 1),
        l = z :: t := by
  induction zs with
  | nil => rw [expandZoneChoices_nil]; simp
  | cons z zs ih =>
    rw [expandZoneChoices_cons, mem_prependEachAcc_iff, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨w, hw, t, ht, rfl⟩)
      · exact ⟨z, List.mem_cons_self, t, ht, rfl⟩
      · exact ⟨w, List.mem_cons_of_mem z hw, t, ht, rfl⟩
    · rintro ⟨w, hw, t, ht, rfl⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨w, hw', t, ht, rfl⟩

private lemma mem_allZoneLists_of_spec (bound : ℕ) :
    ∀ (m lo : ℕ) (l : List ℕ),
      l.length = m → (∀ z ∈ l, z < bound) →
      (∀ z t, l = z :: t → lo ≤ z) →
      l.IsChain (fun z₁ z₂ ↦ (if z₁ % 2 = 0 then z₁ else z₁ + 1) ≤ z₂) →
      l ∈ allZoneLists bound m lo
  | 0, lo, [], _, _, _, _ => by rw [allZoneLists_zero]; exact List.mem_singleton.mpr rfl
  | 0, lo, _ :: _, hlen, _, _, _ => by simp at hlen
  | m + 1, lo, [], hlen, _, _, _ => by simp at hlen
  | m + 1, lo, z :: t, hlen, hlt, hlo, hchain => by
    rw [allZoneLists_succ, mem_expandZoneChoices_iff]
    have hlo_z : lo ≤ z := hlo z t rfl
    have hz_lt : z < bound := hlt z List.mem_cons_self
    have hz_range : z ∈ rangeFrom lo (bound - lo) := by
      rw [mem_rangeFrom_iff]; omega
    let nxt := match Nat.beq (z % 2) 0 with | true => z | false => z + 1
    have hnxt_eq : nxt = (if z % 2 = 0 then z else z + 1) := by
      dsimp only [nxt]; split_ifs with h
      · rw [Nat.beq_eq.mpr h]
      · cases hbeq : Nat.beq (z % 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbeq) h
    have ht_lo : ∀ w u, t = w :: u → nxt ≤ w := fun w u htw ↦ by
      subst htw
      have hhead := List.isChain_cons_cons.mp hchain
      exact hnxt_eq ▸ hhead.1
    have ht_chain : t.IsChain (fun z₁ z₂ ↦ (if z₁ % 2 = 0 then z₁ else z₁ + 1) ≤ z₂) := by
      cases t with
      | nil => exact List.isChain_nil
      | cons w u => exact (List.isChain_cons_cons.mp hchain).2
    refine ⟨z, hz_range, t, mem_allZoneLists_of_spec bound m nxt t
      (by simpa using hlen) (fun w hw ↦ hlt w (List.mem_cons_of_mem z hw)) ht_lo ht_chain, rfl⟩

/-! ### 3. Coordinate realization via `posOfOcc` and `ptRealLoop` -/

private def posOfOcc (target : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | t, z :: zs =>
    if z = target then
      match t with
      | 0 => 0
      | t' + 1 => posOfOcc target t' zs + 1
    else
      posOfOcc target t zs + 1

private lemma posOfOcc_zero_pos {target z : ℕ} (zs : List ℕ) (h : z = target) :
    posOfOcc target 0 (z :: zs) = 0 := by
  dsimp only [posOfOcc]; rw [ite_eq_left h]

private lemma posOfOcc_succ_pos {target t z : ℕ} (zs : List ℕ) (h : z = target) :
    posOfOcc target (t + 1) (z :: zs) = posOfOcc target t zs + 1 := by
  dsimp only [posOfOcc]; rw [ite_eq_left h]

private lemma posOfOcc_neg {target t z : ℕ} (zs : List ℕ) (h : z ≠ target) :
    posOfOcc target t (z :: zs) = posOfOcc target t zs + 1 := by
  dsimp only [posOfOcc]; rw [ite_eq_right h]

private lemma posOfOcc_spec (target : ℕ) : ∀ (t : ℕ) (zs : List ℕ),
    t < countEq target zs →
    let q := posOfOcc target t zs
    q < zs.length ∧ nthZero zs q = target ∧ countEqBefore target q zs = t
  | _, [], ht => by rw [countEq_nil] at ht; omega
  | t, z :: zs, ht => by
    by_cases hzt : z = target
    · rw [countEq_cons_pos zs hzt] at ht
      cases t with
      | zero =>
        dsimp only
        rw [posOfOcc_zero_pos zs hzt, nthZero_cons_zero, countEqBefore_zero]
        exact ⟨Nat.zero_lt_succ _, hzt, rfl⟩
      | succ t' =>
        obtain ⟨h1, h2, h3⟩ := posOfOcc_spec target t' zs (Nat.lt_of_succ_lt_succ ht)
        dsimp only
        rw [posOfOcc_succ_pos zs hzt, List.length_cons, nthZero_cons_succ,
          countEqBefore_succ_pos zs hzt]
        exact ⟨Nat.succ_lt_succ h1, h2, by omega⟩
    · rw [countEq_cons_neg zs hzt] at ht
      obtain ⟨h1, h2, h3⟩ := posOfOcc_spec target t zs ht
      dsimp only
      rw [posOfOcc_neg zs hzt, List.length_cons, nthZero_cons_succ,
        countEqBefore_succ_neg zs hzt]
      exact ⟨Nat.succ_lt_succ h1, h2, h3⟩

private lemma posOfOcc_countEqBefore (target : ℕ) : ∀ (q : ℕ) (zs : List ℕ),
    q < zs.length → nthZero zs q = target → posOfOcc target (countEqBefore target q zs) zs = q
  | _, [], hq, _ => by simp at hq
  | 0, z :: zs, _, hnth => by
    rw [nthZero_cons_zero] at hnth
    rw [countEqBefore_zero, posOfOcc_zero_pos zs hnth]
  | q + 1, z :: zs, hq, hnth => by
    rw [nthZero_cons_succ] at hnth
    rw [List.length_cons] at hq
    by_cases hzt : z = target
    · rw [countEqBefore_succ_pos zs hzt, posOfOcc_succ_pos zs hzt,
        posOfOcc_countEqBefore target q zs (Nat.lt_of_succ_lt_succ hq) hnth]
    · rw [countEqBefore_succ_neg zs hzt, posOfOcc_neg zs hzt,
        posOfOcc_countEqBefore target q zs (Nat.lt_of_succ_lt_succ hq) hnth]

private lemma countEqBefore_lt_countEq (target : ℕ) : ∀ (q : ℕ) (zs : List ℕ),
    q < zs.length → nthZero zs q = target → countEqBefore target q zs < countEq target zs
  | _, [], hq, _ => by simp at hq
  | 0, z :: zs, _, hnth => by
    rw [nthZero_cons_zero] at hnth
    rw [countEqBefore_zero, countEq_cons_pos zs hnth]
    exact Nat.zero_lt_succ _
  | q + 1, z :: zs, hq, hnth => by
    rw [nthZero_cons_succ] at hnth
    rw [List.length_cons] at hq
    have ih := countEqBefore_lt_countEq target q zs (Nat.lt_of_succ_lt_succ hq) hnth
    by_cases hzt : z = target
    · rw [countEqBefore_succ_pos zs hzt, countEq_cons_pos zs hzt]; omega
    · rw [countEqBefore_succ_neg zs hzt, countEq_cons_neg zs hzt]; exact ih

private lemma countEqBefore_mono (target : ℕ) : ∀ {q₁ q₂ : ℕ} (zs : List ℕ),
    q₁ ≤ q₂ → countEqBefore target q₁ zs ≤ countEqBefore target q₂ zs
  | 0, _, _, _ => by rw [countEqBefore_zero]; exact Nat.zero_le _
  | _ + 1, 0, _, h => by omega
  | _ + 1, _ + 1, [], _ => le_rfl
  | q₁ + 1, q₂ + 1, z :: zs, h => by
    have ih := countEqBefore_mono target zs (Nat.le_of_succ_le_succ h)
    by_cases hzt : z = target
    · rw [countEqBefore_succ_pos zs hzt, countEqBefore_succ_pos zs hzt]; omega
    · rw [countEqBefore_succ_neg zs hzt, countEqBefore_succ_neg zs hzt]; exact ih

private lemma posOfOcc_strictMono (target : ℕ) {t₁ t₂ : ℕ} {zs : List ℕ}
    (ht12 : t₁ < t₂) (ht2 : t₂ < countEq target zs) :
    posOfOcc target t₁ zs < posOfOcc target t₂ zs := by
  obtain ⟨_, _, hc1⟩ := posOfOcc_spec target t₁ zs (ht12.trans ht2)
  obtain ⟨_, _, hc2⟩ := posOfOcc_spec target t₂ zs ht2
  by_contra! hle
  have := countEqBefore_mono target zs hle
  omega

private noncomputable def ptRealLoop {k : ℕ} (zones : List ℕ) (a b d : Fin k → ℝ)
    (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    if Nat.ble (aRaw zones m) i then
      if hm : m < k then
        if i = aRaw zones m then a ⟨m, hm⟩
        else if i = bRaw zones m then b ⟨m, hm⟩
        else
          let q := posOfOcc (2 * m) (i - (aRaw zones m + 1)) zones
          if hq : q < k then d ⟨q, hq⟩ else 0
      else 0
    else
      ptRealLoop zones a b d i m

private lemma aRaw_mono (zones : List ℕ) {m n : ℕ} (hmn : m ≤ n) :
    aRaw zones m ≤ aRaw zones n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [aRaw_succ]; omega)

private lemma ptRealLoop_eq_of_mem_block {k : ℕ} (zones : List ℕ) (a b d : Fin k → ℝ)
    {m n i : ℕ} (hmn : m < n) (hnk : n ≤ k)
    (hai : aRaw zones m ≤ i) (hib : i ≤ bRaw zones m) :
    ptRealLoop zones a b d i n =
      if i = aRaw zones m then a ⟨m, by omega⟩
      else if i = bRaw zones m then b ⟨m, by omega⟩
      else
        let q := posOfOcc (2 * m) (i - (aRaw zones m + 1)) zones
        if hq : q < k then d ⟨q, hq⟩ else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [ptRealLoop]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmn) with hlt | rfl
    · have ha_le : aRaw zones (m + 1) ≤ aRaw zones n := aRaw_mono zones hlt
      have hb_lt : bRaw zones m < aRaw zones (m + 1) := by rw [bRaw_eq, aRaw_succ]; omega
      have hble : ¬ (Nat.ble (aRaw zones n) i = true) := fun h ↦ by
        have := Nat.le_of_ble_eq_true h; omega
      rw [ite_eq_right hble]
      exact ih hlt (Nat.le_of_succ_le hnk)
    · have hm_lt : m < k := by omega
      rw [ite_eq_left (Nat.ble_eq.mpr hai), dite_eq_left hm_lt]

private lemma exists_block_of_lt_aRaw {k : ℕ} (zones : List ℕ) {i : ℕ} (hi : i < aRaw zones k) :
    ∃ m < k, aRaw zones m ≤ i ∧ i ≤ bRaw zones m := by
  induction k with
  | zero => rw [aRaw_zero] at hi; omega
  | succ k ih =>
    rcases lt_or_ge i (aRaw zones k) with hlt | hge
    · obtain ⟨m, hm, h1, h2⟩ := ih hlt
      exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
    · refine ⟨k, Nat.lt_succ_self k, hge, ?_⟩
      rw [aRaw_succ] at hi; rw [bRaw_eq]; omega

private lemma d_strictMono_of_minimal {k : ℕ} {a b c d : Fin k → ℝ}
    {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f) {q₁ q₂ : Fin k} (hq : q₁ < q₂) :
    d q₁ < d q₂ := by
  have hfields := isMinimalOrderedCovering_iff.mp hmin
  have hc_lt := hfields.2.2.2.2.1
  have hdc := hfields.2.2.2.2.2.1
  have hstep : ∀ i : ℕ, (hi : i + 1 < k) → d ⟨i, by omega⟩ < d ⟨i + 1, hi⟩ := fun i hi ↦
    (hdc ⟨i, by omega⟩).trans_lt (hc_lt ⟨i + 1, hi⟩)
  have hgen : ∀ n, 1 ≤ n → ∀ (hn : q₁.1 + n < k), d q₁ < d ⟨q₁.1 + n, hn⟩ := fun n ↦ by
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hn
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact hstep q₁.1 hn
      · exact (ih hn_pos (by omega)).trans (hstep (q₁.1 + n) hn)
  have hlt : q₁.1 < q₂.1 := Fin.lt_def.mp hq
  have hd_eq : (⟨q₁.1 + (q₂.1 - q₁.1), by omega⟩ : Fin k) = q₂ := Fin.ext (by dsimp only; omega)
  have := hgen (q₂.1 - q₁.1) (by omega) (by omega)
  rwa [hd_eq] at this

/-- Main extraction theorem: for any minimal ordered covering of size $k \ge 2$, if every
boundary-zone layout in `allZoneLists (2 * k - 1) (k - 1) 0` passes `checkZoneLayout k usePair2`,
then $\bigcup_m [a_m, b_m]$ contains a periodic point of period at most $k$. -/
theorem exists_periodicPt_of_minimalOrderedCovering {k : ℕ} (hk2 : 2 ≤ k)
    (usePair2 : Bool) (hpair2 : usePair2 = true → 4 ≤ k)
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f)
    (hcheck : ∀ z ∈ allZoneLists (2 * k - 1) (k - 1) 0,
      checkZoneLayout k usePair2 z = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  have hk0 : 0 < k := by omega
  have hfields := isMinimalOrderedCovering_iff.mp hmin
  have hab_lt := hfields.2.1
  have hab_sep := hfields.2.2.1
  have hbdry := hfields.2.2.2.2.2.2.1 hk0
  let zones : List ℕ := List.ofFn (fun q : Fin (k - 1) ↦ zoneOf a b c d q)
  have hzones_len : zones.length = k - 1 := List.length_ofFn
  have hzones_nth : ∀ q : Fin (k - 1), nthZero zones q.1 = zoneOf a b c d q := fun q ↦ by
    have heq : zones[q.1]'(by rw [hzones_len]; exact q.isLt) = zoneOf a b c d q := by
      dsimp only [zones]; rw [List.getElem_ofFn]
    clear hcheck
    have hge : ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length), xs[i] = nthZero xs i := by
      intro xs; induction xs with
      | nil => intro i hi; simp at hi
      | cons y ys ih =>
        intro i hi; cases i with
        | zero => rfl
        | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
    rw [← heq]; exact (hge zones q.1 (by rw [hzones_len]; exact q.isLt)).symm
  have hzones_mem : zones ∈ allZoneLists (2 * k - 1) (k - 1) 0 := by
    refine mem_allZoneLists_of_spec (2 * k - 1) (k - 1) 0 zones hzones_len
      (fun z hz ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _) ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have hi' : i < k - 1 := by rw [← hzones_len]; exact hi
      have hge : zones[i]'hi = zoneOf a b c d ⟨i, hi'⟩ := by
        dsimp only [zones]; rw [List.getElem_ofFn]
      rw [hge]
      exact (zoneOf_spec hmin ⟨i, hi'⟩).1
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hi1 : i + 1 < k - 1 := by rw [← hzones_len]; exact hi
      have hge1 : zones[i]'(Nat.lt_of_succ_lt hi) = zoneOf a b c d ⟨i, Nat.lt_of_succ_lt hi1⟩ := by
        dsimp only [zones]; rw [List.getElem_ofFn]
      have hge2 : zones[i + 1]'hi = zoneOf a b c d ⟨i + 1, hi1⟩ := by
        dsimp only [zones]; rw [List.getElem_ofFn]
      rw [hge1, hge2]
      exact zoneOf_step_le hmin ⟨i, Nat.lt_of_succ_lt hi1⟩ hi1
  let ptReal : ℕ → ℝ := fun i ↦ ptRealLoop zones a b d i k
  have hpt_a : ∀ m : Fin k, ptReal (aRaw zones m.1) = a m := fun m ↦ by
    dsimp only [ptReal]
    rw [ptRealLoop_eq_of_mem_block zones a b d m.isLt le_rfl le_rfl (by rw [bRaw_eq]; omega),
      ite_eq_left rfl]
  have hpt_b : ∀ m : Fin k, ptReal (bRaw zones m.1) = b m := fun m ↦ by
    dsimp only [ptReal]
    rw [ptRealLoop_eq_of_mem_block zones a b d m.isLt le_rfl (by rw [bRaw_eq]; omega) le_rfl,
      ite_eq_right (by rw [bRaw_eq]; omega), ite_eq_left rfl]
  have hpt_split : ∀ (m : Fin k) (t : ℕ) (ht : t < countEq (2 * m.1) zones),
      ptReal (aRaw zones m.1 + 1 + t) =
        d ⟨posOfOcc (2 * m.1) t zones,
          (posOfOcc_spec (2 * m.1) t zones ht).1.trans (by rw [hzones_len]; omega)⟩ :=
    fun m t ht ↦ by
      dsimp only [ptReal]
      have h1 : aRaw zones m.1 ≤ aRaw zones m.1 + 1 + t := by omega
      have h2 : aRaw zones m.1 + 1 + t ≤ bRaw zones m.1 := by rw [bRaw_eq]; omega
      have hsub : aRaw zones m.1 + 1 + t - (aRaw zones m.1 + 1) = t := by omega
      have hq : posOfOcc (2 * m.1) (aRaw zones m.1 + 1 + t - (aRaw zones m.1 + 1)) zones < k := by
        rw [hsub]; exact (posOfOcc_spec (2 * m.1) t zones ht).1.trans (by rw [hzones_len]; omega)
      rw [ptRealLoop_eq_of_mem_block zones a b d m.isLt le_rfl h1 h2,
        ite_eq_right (by omega), ite_eq_right (by rw [bRaw_eq]; omega)]
      dsimp only
      rw [dite_eq_left hq]
      congr 1; exact Fin.ext (by dsimp only; rw [hsub])
  have hpt_splitRaw : ∀ q : Fin (k - 1), (zoneOf a b c d q) % 2 = 0 →
      ptReal (splitRaw zones q.1) = d ⟨q.1, by omega⟩ ∧ splitRaw zones q.1 < aRaw zones k := by
    intro q hmod
    obtain ⟨_, heven, _⟩ := zoneOf_spec hmin q
    obtain ⟨hm, _, _, _⟩ := heven hmod
    have hzq : nthZero zones q.1 = 2 * (zoneOf a b c d q / 2) := by
      rw [hzones_nth q]; omega
    have hzq_div : nthZero zones q.1 / 2 = zoneOf a b c d q / 2 := by rw [hzones_nth q]
    have hq_len : q.1 < zones.length := by rw [hzones_len]; exact q.isLt
    have ht_lt : countEqBefore (2 * (zoneOf a b c d q / 2)) q.1 zones <
        countEq (2 * (zoneOf a b c d q / 2)) zones :=
      countEqBefore_lt_countEq _ q.1 zones hq_len hzq
    have hpos : posOfOcc (2 * (zoneOf a b c d q / 2))
        (countEqBefore (2 * (zoneOf a b c d q / 2)) q.1 zones) zones = q.1 :=
      posOfOcc_countEqBefore _ q.1 zones hq_len hzq
    have hsplit_eq : splitRaw zones q.1 =
        aRaw zones (zoneOf a b c d q / 2) + 1 +
          countEqBefore (2 * (zoneOf a b c d q / 2)) q.1 zones := by
      rw [splitRaw_eq]; dsimp only; rw [hzq_div, hzq]
    refine ⟨?_, ?_⟩
    · rw [hsplit_eq, hpt_split ⟨zoneOf a b c d q / 2, hm⟩ _ ht_lt]
      congr 1; exact Fin.ext hpos
    · rw [hsplit_eq]
      have hlt_b : aRaw zones (zoneOf a b c d q / 2) + 1 +
          countEqBefore (2 * (zoneOf a b c d q / 2)) q.1 zones <
          bRaw zones (zoneOf a b c d q / 2) := by
        rw [bRaw_eq]; omega
      exact hlt_b.trans ((by rw [bRaw_eq, aRaw_succ]; omega :
        bRaw zones (zoneOf a b c d q / 2) < aRaw zones (zoneOf a b c d q / 2 + 1)).trans_le
        (aRaw_mono zones hm))
  have hc_ok : ∀ q : Fin k, ptReal (cRawOf zones q.1) = c q ∧ cRawOf zones q.1 < aRaw zones k := by
    intro q
    rw [cRawOf_eq]
    cases hq0 : Nat.beq q.1 0
    · have hq0_ne : q.1 ≠ 0 := Nat.ne_of_beq_eq_false hq0
      dsimp only
      let q' : Fin (k - 1) := ⟨q.1 - 1, by omega⟩
      have hq1_eq : (⟨q'.1 + 1, by omega⟩ : Fin k) = q := Fin.ext (by dsimp only [q']; omega)
      rw [hzones_nth q']
      cases hmod : Nat.beq (zoneOf a b c d q' % 2) 0
      · dsimp only
        have hne : zoneOf a b c d q' % 2 ≠ 0 := by intro h; rw [h] at hmod; cases hmod
        obtain ⟨_, _, hod⟩ := zoneOf_spec hmin q'
        obtain ⟨hm, _, _, hca⟩ := hod hne
        have hlt_a : aRaw zones (zoneOf a b c d q' / 2 + 1) < aRaw zones k := by
          have h1 : aRaw zones (zoneOf a b c d q' / 2 + 1) <
              bRaw zones (zoneOf a b c d q' / 2 + 1) := by rw [bRaw_eq]; omega
          have h2 : bRaw zones (zoneOf a b c d q' / 2 + 1) <
              aRaw zones (zoneOf a b c d q' / 2 + 1 + 1) := by
            rw [aRaw_succ zones (zoneOf a b c d q' / 2 + 1), bRaw_eq]; omega
          exact (h1.trans h2).trans_le (aRaw_mono zones (by omega))
        refine ⟨?_, hlt_a⟩
        rw [hpt_a ⟨zoneOf a b c d q' / 2 + 1, by omega⟩, ← hca, hq1_eq]
      · simp only [Nat.beq_eq] at hmod
        obtain ⟨_, hev, _⟩ := zoneOf_spec hmin q'
        obtain ⟨_, hdc, _, _⟩ := hev hmod
        obtain ⟨hpt_s, hlt_s⟩ := hpt_splitRaw q' hmod
        exact ⟨hpt_s.trans (hdc.trans (congrArg c hq1_eq)), hlt_s⟩
    · simp only [Nat.beq_eq] at hq0
      have hq_zero : q = ⟨0, hk0⟩ := Fin.ext hq0
      have ha_lt : aRaw zones 0 < aRaw zones k :=
        (by rw [bRaw_eq]; omega : aRaw zones 0 < bRaw zones 0).trans
          ((by rw [bRaw_eq, aRaw_succ]; omega : bRaw zones 0 < aRaw zones 1).trans_le
            (aRaw_mono zones hk0))
      exact ⟨(hpt_a ⟨0, hk0⟩).trans (by rw [hq_zero]; exact hbdry.1.symm), ha_lt⟩
  have hd_ok : ∀ q : Fin k,
      ptReal (dRawOf k zones q.1) = d q ∧ dRawOf k zones q.1 < aRaw zones k := by
    intro q
    rw [dRawOf_eq]
    cases hqk : Nat.beq q.1 (k - 1)
    · have hqk_ne : q.1 ≠ k - 1 := Nat.ne_of_beq_eq_false hqk
      dsimp only
      let q' : Fin (k - 1) := ⟨q.1, by omega⟩
      have hq_eq : (⟨q'.1, by omega⟩ : Fin k) = q := Fin.ext rfl
      rw [hzones_nth q']
      cases hmod : Nat.beq (zoneOf a b c d q' % 2) 0
      · dsimp only
        have hne : zoneOf a b c d q' % 2 ≠ 0 := by intro h; rw [h] at hmod; cases hmod
        obtain ⟨_, _, hod⟩ := zoneOf_spec hmin q'
        obtain ⟨hm, _, hdb, _⟩ := hod hne
        have hlt_b : bRaw zones (zoneOf a b c d q' / 2) < aRaw zones k :=
          (by rw [bRaw_eq, aRaw_succ]; omega :
            bRaw zones (zoneOf a b c d q' / 2) < aRaw zones (zoneOf a b c d q' / 2 + 1)).trans_le
            (aRaw_mono zones (by omega))
        exact ⟨(hpt_b ⟨zoneOf a b c d q' / 2, by omega⟩).trans (hdb.symm.trans (congrArg d hq_eq)),
          hlt_b⟩
      · simp only [Nat.beq_eq] at hmod
        obtain ⟨hpt_s, hlt_s⟩ := hpt_splitRaw q' hmod
        exact ⟨hpt_s.trans (congrArg d hq_eq), hlt_s⟩
    · simp only [Nat.beq_eq] at hqk
      have hq_last : q = ⟨k - 1, by omega⟩ := Fin.ext hqk
      have hlt_b : bRaw zones (k - 1) < aRaw zones k := by
        have := (by rw [bRaw_eq, aRaw_succ]; omega :
          bRaw zones (k - 1) < aRaw zones ((k - 1) + 1))
        rwa [Nat.sub_add_cancel hk0] at this
      exact ⟨(hpt_b ⟨k - 1, by omega⟩).trans ((congrArg d hq_last).trans hbdry.2).symm, hlt_b⟩
  have hstep_mono : ∀ i, i + 1 < aRaw zones k → ptReal i < ptReal (i + 1) := by
    intro i hi
    obtain ⟨m, hm, hm_lo, hm_hi⟩ := exists_block_of_lt_aRaw zones (Nat.lt_of_succ_lt hi)
    let mf : Fin k := ⟨m, hm⟩
    let cnt := countEq (2 * m) zones
    rcases eq_or_lt_of_le hm_hi with rfl | hi_lt_b
    · have hm1 : m + 1 < k := by
        by_contra! hge
        have hmeq : m = k - 1 := by omega
        have ha_eq : aRaw zones ((k - 1) + 1) = aRaw zones k :=
          congrArg (aRaw zones) (Nat.sub_add_cancel hk0)
        rw [hmeq, bRaw_eq] at hi
        rw [aRaw_succ] at ha_eq
        omega
      have ha_succ : bRaw zones m + 1 = aRaw zones (m + 1) := by rw [bRaw_eq, aRaw_succ]; omega
      rw [ha_succ, hpt_b mf, hpt_a ⟨m + 1, hm1⟩]
      exact hab_sep (Fin.lt_def.mpr (Nat.lt_succ_self m))
    · have hi1_le_b : i + 1 ≤ bRaw zones m := hi_lt_b
      rcases eq_or_lt_of_le hm_lo with rfl | ha_lt_i
      · rcases Nat.eq_zero_or_pos cnt with hcnt0 | hcnt_pos
        · have hb_eq : aRaw zones m + 1 = bRaw zones m := by
            rw [bRaw_eq]; dsimp only [cnt] at hcnt0; rw [hcnt0]
          rw [hb_eq, hpt_a mf, hpt_b mf]
          exact hab_lt mf
        · have h0_lt : 0 < countEq (2 * m) zones := hcnt_pos
          have ha_eq : aRaw zones m + 1 = aRaw zones m + 1 + 0 := rfl
          rw [hpt_a mf, ha_eq, hpt_split mf 0 h0_lt]
          obtain ⟨hq_lt, hnth, _⟩ := posOfOcc_spec (2 * m) 0 zones h0_lt
          let q' : Fin (k - 1) := ⟨posOfOcc (2 * m) 0 zones, hzones_len ▸ hq_lt⟩
          have hz_eq : zoneOf a b c d q' = 2 * m := by rw [← hzones_nth q']; exact hnth
          obtain ⟨_, hev, _⟩ := zoneOf_spec hmin q'
          obtain ⟨hm', _, ha_lt_d, _⟩ := hev (by rw [hz_eq]; omega)
          have hm'_eq : (⟨zoneOf a b c d q' / 2, hm'⟩ : Fin k) = mf := by
            ext; dsimp only; rw [hz_eq, Nat.mul_div_right _ (by decide)]
          simpa only [hm'_eq] using ha_lt_d
      · let t := i - (aRaw zones m + 1)
        have ht_lt : t < countEq (2 * m) zones := by rw [bRaw_eq] at hi_lt_b; omega
        have hi_eq : i = aRaw zones m + 1 + t := by omega
        rw [hi_eq, hpt_split mf t ht_lt]
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht_lt) with ht1_lt | ht1_eq
        · have hi1_eq : aRaw zones m + 1 + t + 1 = aRaw zones m + 1 + (t + 1) := by omega
          rw [hi1_eq, hpt_split mf (t + 1) ht1_lt]
          exact d_strictMono_of_minimal hmin (Fin.lt_def.mpr
            (posOfOcc_strictMono (2 * m) (Nat.lt_succ_self t) ht1_lt))
        · have hi1_eq : aRaw zones m + 1 + t + 1 = bRaw zones m := by
            rw [bRaw_eq]; omega
          rw [hi1_eq, hpt_b mf]
          obtain ⟨hq_lt, hnth, _⟩ := posOfOcc_spec (2 * m) t zones ht_lt
          let q' : Fin (k - 1) := ⟨posOfOcc (2 * m) t zones, hzones_len ▸ hq_lt⟩
          have hz_eq : zoneOf a b c d q' = 2 * m := by rw [← hzones_nth q']; exact hnth
          obtain ⟨_, hev, _⟩ := zoneOf_spec hmin q'
          obtain ⟨hm', _, _, hd_lt_b⟩ := hev (by rw [hz_eq]; omega)
          have hm'_eq : (⟨zoneOf a b c d q' / 2, hm'⟩ : Fin k) = mf := by
            ext; dsimp only; rw [hz_eq, Nat.mul_div_right _ (by decide)]
          simpa only [hm'_eq] using hd_lt_b
  have hpt_mono : ∀ i j, i < j → j < aRaw zones k → ptReal i < ptReal j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hij'
      · exact hstep_mono i hj
      · exact (ih hij' (Nat.lt_of_succ_lt hj)).trans (hstep_mono j hj)
  exact checkZoneLayout_sound hk2 usePair2 hpair2 hmin ptReal hpt_mono hpt_a hpt_b
    (fun q ↦ (hc_ok q).1) (fun q ↦ (hd_ok q).1) (fun q ↦ (hc_ok q).2) (fun q ↦ (hd_ok q).2)
    (hcheck zones hzones_mem)

end Papers.arxiv_2205_07225
