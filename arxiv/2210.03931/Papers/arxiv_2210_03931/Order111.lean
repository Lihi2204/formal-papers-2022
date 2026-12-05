module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Djoković, "A few new orders for
   D-optimal matrices", arXiv:2210.03931, https://arxiv.org/abs/2210.03931. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03931.ParameterSets

/-!
# D-Optimal Matrices of Order 222 (`arXiv:2210.03931v1` §3, `v = 111`)

This module formalizes the `v = 111` constructions from Section 3 of Dragomir Ž. Djoković,
*"A few new orders for D-optimal matrices"* (`arXiv:2210.03931v1`), using standard Lean axioms
only. Using the order-3 multiplicative subgroup `H₁₁₁ = {1, 10, 100} ⊆ (ZMod 111)ˣ`, it defines
the five cyclic two-block difference families `df111A` for PS1 `(111; 51, 46; 42)` and the five
cyclic two-block difference families `df111B` for PS2 `(111; 55, 45; 45)`, proves all ten are valid
two-block difference families, computes their exact cross-difference cube sums, establishes pairwise
nonequivalence within PS1, within PS2, and between PS1 and PS2, and constructs explicit D-optimal
matrices of order `222` attaining `Matrix.ehlichBound 111`.

## Main declarations

- `Papers.«arxiv-2210.03931».H111`: the subgroup `{1, 10, 100} ⊆ ZMod 111`.
- `Papers.«arxiv-2210.03931».df111A`, `Papers.«arxiv-2210.03931».df111B`: the five PS1 and five PS2
  cyclic difference families in `ZMod 111`.
- `Papers.«arxiv-2210.03931».df111A_isTwoBlockDF`, `Papers.«arxiv-2210.03931».df111B_isTwoBlockDF`:
  difference-family certificates for all ten constructions.
- `Papers.«arxiv-2210.03931».df111A_pairwise_nonequiv`,
  `Papers.«arxiv-2210.03931».df111B_pairwise_nonequiv`,
  `Papers.«arxiv-2210.03931».df111A_B_nonequiv`: pairwise nonequivalence within and across PS1/PS2.
- `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_order_222_ps1`,
  `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_order_222_ps2`,
  `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_order_222`,
  `Papers.«arxiv-2210.03931».maxPmOneDet_222`: D-optimal matrices of order `222` attaining
  `Matrix.ehlichBound 111`.

## Source correspondence

- `main.tex` (`arXiv:2210.03931v1`), `\label{glavni}`
  (`main.tex:224-276`), case `v = 111`.
-/

public section

namespace Papers.arxiv_2210_03931

open Matrix Finset

section SubgroupAndRepresentatives

/-- The order-`3` subgroup `{1, 10, 100}` of `(ZMod 111)ˣ` (`main.tex:243, 261`). -/
def H111 : Finset (ZMod 111) := {1, 10, 100}

private lemma H111_def : H111 = {1, 10, 100} := by rfl

private def T111List : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 25, 26, 27, 37]

private def T111 : Finset (ZMod 111) := (T111List.map (Nat.cast : ℕ → ZMod 111)).toFinset

private lemma t111List_lt : ∀ a ∈ T111List, a < 111 := by decide

private lemma mem_T111_of_mem_list {n : ℕ} (hn : n ∈ T111List) : (n : ZMod 111) ∈ T111 :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨n, hn, rfl⟩)

private lemma zmod111_ten_mul_natCast (n : ℕ) :
    (10 : ZMod 111) * (n : ZMod 111) = (((10 * n) % 111 : ℕ) : ZMod 111) := by
  rw [show (10 : ZMod 111) = ((10 : ℕ) : ZMod 111) by rfl, ← Nat.cast_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val ((10 * n : ℕ) : ZMod 111), ZMod.val_natCast]

private lemma zmod111_hundred_mul_natCast (n : ℕ) :
    (100 : ZMod 111) * (n : ZMod 111) = (((100 * n) % 111 : ℕ) : ZMod 111) := by
  rw [show (100 : ZMod 111) = ((100 : ℕ) : ZMod 111) by rfl, ← Nat.cast_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val ((100 * n : ℕ) : ZMod 111), ZMod.val_natCast]

private lemma h111_inv : ∀ h ∈ H111, ∃ h' ∈ H111, h * h' = 1 := by
  intro h hh
  simp only [H111_def, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
  rcases hh with rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, by decide⟩
  · exact ⟨100, Or.inr (Or.inr rfl), by decide⟩
  · exact ⟨10, Or.inr (Or.inl rfl), by decide⟩

private lemma h111_mul : ∀ h₁ ∈ H111, ∀ h₂ ∈ H111, h₁ * h₂ ∈ H111 := by
  intro h₁ hh₁ h₂ hh₂
  simp only [H111_def, Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂ ⊢
  rcases hh₁ with rfl | rfl | rfl <;> rcases hh₂ with rfl | rfl | rfl <;> decide

private lemma h111_cov :
    ∀ d : ZMod 111, d ≠ 0 → ∃ t ∈ T111, ∃ h ∈ H111, d = h * t ∨ d = -(h * t) := by
  have hnat : (List.range 111).all (fun n ↦
      n == 0 ||
      decide (n ∈ T111List) || decide ((10 * n) % 111 ∈ T111List) ||
      decide ((100 * n) % 111 ∈ T111List) || decide (111 - n ∈ T111List) ||
      decide ((10 * (111 - n)) % 111 ∈ T111List) ||
      decide ((100 * (111 - n)) % 111 ∈ T111List)) = true := by decide
  intro d hd
  have hlt : d.val < 111 := ZMod.val_lt d
  have hne0 : d.val ≠ 0 := fun h0 ↦ hd (by rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero])
  have hd_eq : (d.val : ZMod 111) = d := ZMod.natCast_zmod_val d
  have hneg_eq : ((111 - d.val : ℕ) : ZMod 111) = -d := by
    have hsum : (d.val : ZMod 111) + ((111 - d.val : ℕ) : ZMod 111) = 0 := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le, ZMod.natCast_self]
    rw [hd_eq] at hsum
    exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm, hsum])
  have hrow := List.all_eq_true.mp hnat d.val (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  rcases hrow with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
  · exact absurd h0 hne0
  · refine ⟨d, hd_eq ▸ mem_T111_of_mem_list h1, 1, by decide, Or.inl (one_mul d).symm⟩
  · refine ⟨10 * d, ?_, 100, by decide, Or.inl ?_⟩
    · rw [← hd_eq, zmod111_ten_mul_natCast]; exact mem_T111_of_mem_list h2
    · rw [← mul_assoc, show (100 : ZMod 111) * 10 = 1 by decide, one_mul]
  · refine ⟨100 * d, ?_, 10, by decide, Or.inl ?_⟩
    · rw [← hd_eq, zmod111_hundred_mul_natCast]; exact mem_T111_of_mem_list h3
    · rw [← mul_assoc, show (10 : ZMod 111) * 100 = 1 by decide, one_mul]
  · refine ⟨-d, hneg_eq ▸ mem_T111_of_mem_list h4, 1, by decide, Or.inr ?_⟩
    rw [one_mul, neg_neg]
  · refine ⟨10 * (-d), ?_, 100, by decide, Or.inr ?_⟩
    · rw [← hneg_eq, zmod111_ten_mul_natCast]; exact mem_T111_of_mem_list h5
    · rw [← mul_assoc, show (100 : ZMod 111) * 10 = 1 by decide, one_mul, neg_neg]
  · refine ⟨100 * (-d), ?_, 10, by decide, Or.inr ?_⟩
    · rw [← hneg_eq, zmod111_hundred_mul_natCast]; exact mem_T111_of_mem_list h6
    · rw [← mul_assoc, show (10 : ZMod 111) * 100 = 1 by decide, one_mul, neg_neg]

private lemma mem_zmodOrbitUnion_H111_iff {I : Finset (ZMod 111)} {x : ZMod 111} :
    x ∈ Finset.zmodOrbitUnion H111 I ↔
      x ∈ I ∨ (10 : ZMod 111) * x ∈ I ∨ (100 : ZMod 111) * x ∈ I := by
  rw [Finset.mem_zmodOrbitUnion_iff]
  constructor
  · rintro ⟨h, hh, r, hr, rfl⟩
    have hh' : h = 1 ∨ h = 10 ∨ h = 100 := by simpa [H111_def] using hh
    rcases hh' with rfl | rfl | rfl
    · left; simpa using hr
    · right; right
      have hmul : (100 : ZMod 111) * ((10 : ZMod 111) * r) = r := by
        rw [← mul_assoc, show (100 : ZMod 111) * 10 = 1 by decide, one_mul]
      simpa [hmul] using hr
    · right; left
      have hmul : (10 : ZMod 111) * ((100 : ZMod 111) * r) = r := by
        rw [← mul_assoc, show (10 : ZMod 111) * 100 = 1 by decide, one_mul]
      simpa [hmul] using hr
  · rintro (hx | hx | hx)
    · exact ⟨1, by decide, x, hx, one_mul x⟩
    · refine ⟨100, by decide, (10 : ZMod 111) * x, hx, ?_⟩
      rw [← mul_assoc, show (100 : ZMod 111) * 10 = 1 by decide, one_mul]
    · refine ⟨10, by decide, (100 : ZMod 111) * x, hx, ?_⟩
      rw [← mul_assoc, show (10 : ZMod 111) * 100 = 1 by decide, one_mul]

private lemma mem_map_natCast_toFinset_iff {R : List ℕ} (hR : ∀ a ∈ R, a < 111)
    {n : ℕ} (hn : n < 111) :
    (n : ZMod 111) ∈ (R.map (Nat.cast : ℕ → ZMod 111)).toFinset ↔ n ∈ R := by
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, h_eq⟩
    have hv := congrArg ZMod.val h_eq
    rw [ZMod.val_natCast_of_lt (hR a ha), ZMod.val_natCast_of_lt hn] at hv
    exact hv ▸ ha
  · intro hnR
    exact ⟨n, hnR, rfl⟩

private lemma card_eq_length_of_mem_iff {v : ℕ} [NeZero v] (X : Finset (ZMod v))
    (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < v)
    (hmem : ∀ i : Fin v, (i.val : ZMod v) ∈ X ↔ i.val ∈ L) :
    X.card = L.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
  · intro x hx
    rw [List.mem_toFinset]
    exact (hmem ⟨x.val, ZMod.val_lt x⟩).mp (by simpa [ZMod.natCast_zmod_val] using hx)
  · intro x₁ _ x₂ _ h
    simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod v) h
  · intro a ha
    rw [List.mem_toFinset] at ha
    refine ⟨(a : ZMod v), ?_, ZMod.val_natCast_of_lt (hlt a ha)⟩
    exact (hmem ⟨a, hlt a ha⟩).mpr ha

private def balSumAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else f lo
  | k + 1, lo, len =>
    if len ≤ 1 then (if len = 0 then 0 else f lo)
    else
      let mid := len / 2
      balSumAux f k lo mid + balSumAux f k (lo + mid) (len - mid)

private lemma balSumAux_eq (f : ℕ → ℕ) (k lo len : ℕ) (hlen : len ≤ 2 ^ k) :
    balSumAux f k lo len = ((List.range len).map (fun i ↦ f (lo + i))).sum := by
  induction k generalizing lo len with
  | zero =>
    have h01 : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases h01 with rfl | rfl <;> simp [balSumAux]
  | succ k ih =>
    by_cases hle : len ≤ 1
    · have h01 : len = 0 ∨ len = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [balSumAux]
    · have hmid1 : len / 2 ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen; omega
      have hmid2 : len - len / 2 ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen; omega
      simp only [balSumAux, hle, ↓reduceIte]
      rw [ih lo (len / 2) hmid1, ih (lo + len / 2) (len - len / 2) hmid2]
      conv_rhs =>
        rw [← Nat.add_sub_of_le (Nat.div_le_self len 2), List.range_add, List.map_append,
          List.sum_append, List.map_map]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
      simp [Function.comp_apply, Nat.add_assoc]

private lemma foldl_add_eq_sum_map' (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc d ↦ acc + f d) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl_cons, ih (init + f a), Nat.add_assoc]

private lemma range111_foldl_eq_balSumAux (f : ℕ → ℕ) :
    (List.range 111).foldl (fun acc d ↦ acc + f d) 0 = balSumAux f 7 0 111 := by
  rw [foldl_add_eq_sum_map', zero_add, balSumAux_eq f 7 0 111 (by decide)]
  simp

private lemma verify_111_df
    (I J : Finset (ZMod 111)) (RI RJ : List ℕ)
    (hI : I = (RI.map (Nat.cast : ℕ → ZMod 111)).toFinset)
    (hJ : J = (RJ.map (Nat.cast : ℕ → ZMod 111)).toFinset)
    (hRI : ∀ a ∈ RI, a < 111) (hRJ : ∀ a ∈ RJ, a < 111)
    (r s l csum : ℕ) (Lx Ly : List ℕ) (maskX maskY : ℕ)
    (hr : Lx.length = r) (hs : Ly.length = s)
    (hndX : Lx.Nodup) (hltX : ∀ a ∈ Lx, a < 111)
    (hmemX : (List.range 111).all (fun n ↦
      (decide (n ∈ RI) || decide ((10 * n) % 111 ∈ RI) ||
        decide ((100 * n) % 111 ∈ RI)) == decide (n ∈ Lx)) = true)
    (hmaskX : (List.range 111).all (fun j ↦ decide (j ∈ Lx) == maskX.testBit j) = true)
    (hndY : Ly.Nodup) (hltY : ∀ a ∈ Ly, a < 111)
    (hmemY : (List.range 111).all (fun n ↦
      (decide (n ∈ RJ) || decide ((10 * n) % 111 ∈ RJ) ||
        decide ((100 * n) % 111 ∈ RJ)) == decide (n ∈ Ly)) = true)
    (hmaskY : (List.range 111).all (fun j ↦ decide (j ∈ Ly) == maskY.testBit j) = true)
    (ht : T111List.all (fun t ↦
      (Lx.countP fun a ↦ maskX.testBit ((a + (111 - t)) % 111)) +
      (Ly.countP fun a ↦ maskY.testBit ((a + (111 - t)) % 111)) == l) = true)
    (hcsum : balSumAux
      (fun d ↦ (Lx.countP fun a ↦ maskY.testBit ((a + (111 - d)) % 111)) ^ 3) 7 0 111 = csum) :
    Finset.IsTwoBlockDifferenceFamily 111 r s l
      (Finset.zmodOrbitUnion H111 I) (Finset.zmodOrbitUnion H111 J) ∧
    Finset.crossDiffCubeSum
      (Finset.zmodOrbitUnion H111 I) (Finset.zmodOrbitUnion H111 J) = csum := by
  have hX : ∀ i : Fin 111,
      (i.val : ZMod 111) ∈ Finset.zmodOrbitUnion H111 I ↔ i.val ∈ Lx := fun i ↦ by
    have hbeq := beq_iff_eq.mp (List.all_eq_true.mp hmemX i.val (List.mem_range.mpr i.isLt))
    have hiff : (decide (i.val ∈ RI) || decide ((10 * i.val) % 111 ∈ RI) ||
        decide ((100 * i.val) % 111 ∈ RI)) = true ↔ decide (i.val ∈ Lx) = true := by
      rw [hbeq]
    simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hiff
    rw [mem_zmodOrbitUnion_H111_iff, hI, zmod111_ten_mul_natCast,
      zmod111_hundred_mul_natCast, mem_map_natCast_toFinset_iff hRI i.isLt,
      mem_map_natCast_toFinset_iff hRI (Nat.mod_lt _ (by decide)),
      mem_map_natCast_toFinset_iff hRI (Nat.mod_lt _ (by decide))]
    exact hiff
  have hY : ∀ i : Fin 111,
      (i.val : ZMod 111) ∈ Finset.zmodOrbitUnion H111 J ↔ i.val ∈ Ly := fun i ↦ by
    have hbeq := beq_iff_eq.mp (List.all_eq_true.mp hmemY i.val (List.mem_range.mpr i.isLt))
    have hiff : (decide (i.val ∈ RJ) || decide ((10 * i.val) % 111 ∈ RJ) ||
        decide ((100 * i.val) % 111 ∈ RJ)) = true ↔ decide (i.val ∈ Ly) = true := by
      rw [hbeq]
    simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hiff
    rw [mem_zmodOrbitUnion_H111_iff, hJ, zmod111_ten_mul_natCast,
      zmod111_hundred_mul_natCast, mem_map_natCast_toFinset_iff hRJ i.isLt,
      mem_map_natCast_toFinset_iff hRJ (Nat.mod_lt _ (by decide)),
      mem_map_natCast_toFinset_iff hRJ (Nat.mod_lt _ (by decide))]
    exact hiff
  have hXm : ∀ j : Fin 111,
      (j.val : ZMod 111) ∈ Finset.zmodOrbitUnion H111 I ↔ maskX.testBit j.val = true := fun j ↦ by
    have hbeq := beq_iff_eq.mp (List.all_eq_true.mp hmaskX j.val (List.mem_range.mpr j.isLt))
    have hiff : decide (j.val ∈ Lx) = true ↔ maskX.testBit j.val = true := by rw [hbeq]
    rw [decide_eq_true_eq] at hiff
    exact (hX j).trans hiff
  have hYm : ∀ j : Fin 111,
      (j.val : ZMod 111) ∈ Finset.zmodOrbitUnion H111 J ↔ maskY.testBit j.val = true := fun j ↦ by
    have hbeq := beq_iff_eq.mp (List.all_eq_true.mp hmaskY j.val (List.mem_range.mpr j.isLt))
    have hiff : decide (j.val ∈ Ly) = true ↔ maskY.testBit j.val = true := by rw [hbeq]
    rw [decide_eq_true_eq] at hiff
    exact (hY j).trans hiff
  have hcardX : (Finset.zmodOrbitUnion H111 I).card = r :=
    (card_eq_length_of_mem_iff _ Lx hndX hltX hX).trans hr
  have hcardY : (Finset.zmodOrbitUnion H111 J).card = s :=
    (card_eq_length_of_mem_iff _ Ly hndY hltY hY).trans hs
  have ht_zmod : ∀ t ∈ T111,
      (Lx.countP fun a ↦ maskX.testBit ((a + (111 - t.val)) % 111)) +
      (Ly.countP fun a ↦ maskY.testBit ((a + (111 - t.val)) % 111)) = l := by
    intro t ht_mem
    rcases List.mem_map.mp (List.mem_toFinset.mp ht_mem) with ⟨t₀, ht₀, rfl⟩
    rw [ZMod.val_natCast_of_lt (t111List_lt t₀ ht₀)]
    exact beq_iff_eq.mp (List.all_eq_true.mp ht t₀ ht₀)
  refine ⟨isTwoBlockDF_zmodOrbitUnion_fast H111 I J T111
      (Finset.zmodOrbitUnion H111 I) (Finset.zmodOrbitUnion H111 J)
      Lx Ly maskX maskY rfl rfl h111_inv h111_mul hcardX hcardY h111_cov
      hndX hltX hX hXm hndY hltY hY hYm ht_zmod, ?_⟩
  rw [crossDiffCubeSum_eq_fastZMod _ _ Lx maskY hndX hltX hX hYm, fastZModCrossDiffCubeSum_def,
    range111_foldl_eq_balSumAux, hcsum]

/-- Orbit representatives `I₁, …, I₅` for PS1 `(111; 51, 46; 42)` (`main.tex:244-256`). -/
def ps1I (k : Fin 5) : Finset (ZMod 111) :=
  match k with
  | 0 => {3, 8, 13, 14, 15, 16, 21, 26, 31, 32, 43, 51, 52, 53, 55, 63, 64}
  | 1 => {1, 4, 8, 13, 15, 21, 22, 26, 27, 41, 42, 43, 44, 52, 53, 63, 64}
  | 2 => {1, 3, 5, 7, 9, 13, 14, 15, 17, 27, 31, 42, 44, 51, 52, 62, 63}
  | 3 => {1, 2, 6, 8, 13, 14, 15, 16, 21, 27, 31, 41, 43, 52, 53, 55, 63}
  | 4 => {1, 2, 4, 8, 9, 15, 16, 26, 31, 33, 42, 44, 51, 53, 54, 55, 63}

private lemma ps1I_def :
    ps1I = fun k : Fin 5 ↦ match k with
      | 0 => {3, 8, 13, 14, 15, 16, 21, 26, 31, 32, 43, 51, 52, 53, 55, 63, 64}
      | 1 => {1, 4, 8, 13, 15, 21, 22, 26, 27, 41, 42, 43, 44, 52, 53, 63, 64}
      | 2 => {1, 3, 5, 7, 9, 13, 14, 15, 17, 27, 31, 42, 44, 51, 52, 62, 63}
      | 3 => {1, 2, 6, 8, 13, 14, 15, 16, 21, 27, 31, 41, 43, 52, 53, 55, 63}
      | 4 => {1, 2, 4, 8, 9, 15, 16, 26, 31, 33, 42, 44, 51, 53, 54, 55, 63} := by rfl

private def ps1IList : Fin 5 → List ℕ
  | 0 => [3, 8, 13, 14, 15, 16, 21, 26, 31, 32, 43, 51, 52, 53, 55, 63, 64]
  | 1 => [1, 4, 8, 13, 15, 21, 22, 26, 27, 41, 42, 43, 44, 52, 53, 63, 64]
  | 2 => [1, 3, 5, 7, 9, 13, 14, 15, 17, 27, 31, 42, 44, 51, 52, 62, 63]
  | 3 => [1, 2, 6, 8, 13, 14, 15, 16, 21, 27, 31, 41, 43, 52, 53, 55, 63]
  | 4 => [1, 2, 4, 8, 9, 15, 16, 26, 31, 33, 42, 44, 51, 53, 54, 55, 63]

/-- Orbit representatives `J₁, …, J₅` for PS1 `(111; 51, 46; 42)` (`main.tex:245-257`). -/
def ps1J (k : Fin 5) : Finset (ZMod 111) :=
  match k with
  | 0 => {0, 2, 3, 5, 7, 13, 14, 15, 26, 31, 43, 52, 53, 54, 63, 64}
  | 1 => {0, 1, 2, 4, 11, 13, 14, 17, 21, 25, 33, 42, 52, 53, 62, 63}
  | 2 => {0, 1, 2, 4, 11, 17, 21, 25, 42, 43, 51, 53, 54, 55, 62, 64}
  | 3 => {0, 1, 2, 4, 5, 11, 16, 17, 21, 22, 32, 33, 43, 44, 54, 63}
  | 4 => {0, 2, 3, 4, 8, 13, 16, 21, 41, 44, 51, 52, 55, 62, 63, 64}

private lemma ps1J_def :
    ps1J = fun k : Fin 5 ↦ match k with
      | 0 => {0, 2, 3, 5, 7, 13, 14, 15, 26, 31, 43, 52, 53, 54, 63, 64}
      | 1 => {0, 1, 2, 4, 11, 13, 14, 17, 21, 25, 33, 42, 52, 53, 62, 63}
      | 2 => {0, 1, 2, 4, 11, 17, 21, 25, 42, 43, 51, 53, 54, 55, 62, 64}
      | 3 => {0, 1, 2, 4, 5, 11, 16, 17, 21, 22, 32, 33, 43, 44, 54, 63}
      | 4 => {0, 2, 3, 4, 8, 13, 16, 21, 41, 44, 51, 52, 55, 62, 63, 64} := by rfl

private def ps1JList : Fin 5 → List ℕ
  | 0 => [0, 2, 3, 5, 7, 13, 14, 15, 26, 31, 43, 52, 53, 54, 63, 64]
  | 1 => [0, 1, 2, 4, 11, 13, 14, 17, 21, 25, 33, 42, 52, 53, 62, 63]
  | 2 => [0, 1, 2, 4, 11, 17, 21, 25, 42, 43, 51, 53, 54, 55, 62, 64]
  | 3 => [0, 1, 2, 4, 5, 11, 16, 17, 21, 22, 32, 33, 43, 44, 54, 63]
  | 4 => [0, 2, 3, 4, 8, 13, 16, 21, 41, 44, 51, 52, 55, 62, 63, 64]

/-- Orbit representatives `I₁, …, I₅` for PS2 `(111; 55, 45; 45)` (`main.tex:262-274`). -/
def ps2I (k : Fin 5) : Finset (ZMod 111) :=
  match k with
  | 0 => {0, 2, 6, 13, 14, 16, 17, 18, 22, 26, 33, 43, 51, 52, 53, 54, 55, 63, 64}
  | 1 => {0, 3, 4, 6, 7, 8, 9, 13, 16, 25, 32, 41, 42, 44, 52, 54, 62, 63, 64}
  | 2 => {0, 5, 6, 9, 13, 14, 17, 21, 25, 31, 32, 33, 41, 42, 43, 53, 62, 63, 64}
  | 3 => {0, 3, 4, 5, 7, 14, 15, 18, 22, 26, 27, 32, 42, 43, 52, 55, 62, 63, 64}
  | 4 => {0, 3, 4, 5, 7, 9, 15, 16, 22, 25, 26, 32, 42, 44, 51, 53, 54, 55, 64}

private lemma ps2I_def :
    ps2I = fun k : Fin 5 ↦ match k with
      | 0 => {0, 2, 6, 13, 14, 16, 17, 18, 22, 26, 33, 43, 51, 52, 53, 54, 55, 63, 64}
      | 1 => {0, 3, 4, 6, 7, 8, 9, 13, 16, 25, 32, 41, 42, 44, 52, 54, 62, 63, 64}
      | 2 => {0, 5, 6, 9, 13, 14, 17, 21, 25, 31, 32, 33, 41, 42, 43, 53, 62, 63, 64}
      | 3 => {0, 3, 4, 5, 7, 14, 15, 18, 22, 26, 27, 32, 42, 43, 52, 55, 62, 63, 64}
      | 4 => {0, 3, 4, 5, 7, 9, 15, 16, 22, 25, 26, 32, 42, 44, 51, 53, 54, 55, 64} := by rfl

private def ps2IList : Fin 5 → List ℕ
  | 0 => [0, 2, 6, 13, 14, 16, 17, 18, 22, 26, 33, 43, 51, 52, 53, 54, 55, 63, 64]
  | 1 => [0, 3, 4, 6, 7, 8, 9, 13, 16, 25, 32, 41, 42, 44, 52, 54, 62, 63, 64]
  | 2 => [0, 5, 6, 9, 13, 14, 17, 21, 25, 31, 32, 33, 41, 42, 43, 53, 62, 63, 64]
  | 3 => [0, 3, 4, 5, 7, 14, 15, 18, 22, 26, 27, 32, 42, 43, 52, 55, 62, 63, 64]
  | 4 => [0, 3, 4, 5, 7, 9, 15, 16, 22, 25, 26, 32, 42, 44, 51, 53, 54, 55, 64]

/-- Orbit representatives `J₁, …, J₅` for PS2 `(111; 55, 45; 45)` (`main.tex:263-275`). -/
def ps2J (k : Fin 5) : Finset (ZMod 111) :=
  match k with
  | 0 => {2, 3, 4, 6, 13, 14, 17, 21, 25, 27, 41, 54, 55, 63, 64}
  | 1 => {2, 3, 5, 7, 13, 17, 21, 25, 41, 44, 51, 52, 55, 62, 63}
  | 2 => {2, 5, 6, 8, 13, 16, 18, 31, 33, 43, 51, 54, 55, 62, 63}
  | 3 => {2, 5, 9, 15, 18, 22, 25, 32, 33, 41, 42, 43, 44, 52, 53}
  | 4 => {2, 4, 14, 15, 17, 18, 21, 25, 41, 43, 51, 52, 54, 63, 64}

private lemma ps2J_def :
    ps2J = fun k : Fin 5 ↦ match k with
      | 0 => {2, 3, 4, 6, 13, 14, 17, 21, 25, 27, 41, 54, 55, 63, 64}
      | 1 => {2, 3, 5, 7, 13, 17, 21, 25, 41, 44, 51, 52, 55, 62, 63}
      | 2 => {2, 5, 6, 8, 13, 16, 18, 31, 33, 43, 51, 54, 55, 62, 63}
      | 3 => {2, 5, 9, 15, 18, 22, 25, 32, 33, 41, 42, 43, 44, 52, 53}
      | 4 => {2, 4, 14, 15, 17, 18, 21, 25, 41, 43, 51, 52, 54, 63, 64} := by rfl

private def ps2JList : Fin 5 → List ℕ
  | 0 => [2, 3, 4, 6, 13, 14, 17, 21, 25, 27, 41, 54, 55, 63, 64]
  | 1 => [2, 3, 5, 7, 13, 17, 21, 25, 41, 44, 51, 52, 55, 62, 63]
  | 2 => [2, 5, 6, 8, 13, 16, 18, 31, 33, 43, 51, 54, 55, 62, 63]
  | 3 => [2, 5, 9, 15, 18, 22, 25, 32, 33, 41, 42, 43, 44, 52, 53]
  | 4 => [2, 4, 14, 15, 17, 18, 21, 25, 41, 43, 51, 52, 54, 63, 64]

private lemma ps1I_eq (k : Fin 5) :
    ps1I k = ((ps1IList k).map (Nat.cast : ℕ → ZMod 111)).toFinset := by
  fin_cases k <;> (ext x; simp [ps1I, ps1IList, Nat.cast_ofNat])

private lemma ps1J_eq (k : Fin 5) :
    ps1J k = ((ps1JList k).map (Nat.cast : ℕ → ZMod 111)).toFinset := by
  fin_cases k <;> (ext x; simp [ps1J, ps1JList, Nat.cast_ofNat])

private lemma ps2I_eq (k : Fin 5) :
    ps2I k = ((ps2IList k).map (Nat.cast : ℕ → ZMod 111)).toFinset := by
  fin_cases k <;> (ext x; simp [ps2I, ps2IList, Nat.cast_ofNat])

private lemma ps2J_eq (k : Fin 5) :
    ps2J k = ((ps2JList k).map (Nat.cast : ℕ → ZMod 111)).toFinset := by
  fin_cases k <;> (ext x; simp [ps2J, ps2JList, Nat.cast_ofNat])

private lemma ps1IList_lt (k : Fin 5) : ∀ a ∈ ps1IList k, a < 111 := by
  fin_cases k <;> decide

private lemma ps1JList_lt (k : Fin 5) : ∀ a ∈ ps1JList k, a < 111 := by
  fin_cases k <;> decide

private lemma ps2IList_lt (k : Fin 5) : ∀ a ∈ ps2IList k, a < 111 := by
  fin_cases k <;> decide

private lemma ps2JList_lt (k : Fin 5) : ∀ a ∈ ps2JList k, a < 111 := by
  fin_cases k <;> decide

/-- The five D-optimal difference families for PS1 `(111; 51, 46; 42)` (`main.tex:243-257`). -/
def df111A (k : Fin 5) : Finset (ZMod 111) × Finset (ZMod 111) :=
  (Finset.zmodOrbitUnion H111 (ps1I k), Finset.zmodOrbitUnion H111 (ps1J k))

private lemma df111A_def (k : Fin 5) :
    df111A k = (Finset.zmodOrbitUnion H111 (ps1I k), Finset.zmodOrbitUnion H111 (ps1J k)) := by
  rfl

/-- The five D-optimal difference families for PS2 `(111; 55, 45; 45)` (`main.tex:261-275`). -/
def df111B (k : Fin 5) : Finset (ZMod 111) × Finset (ZMod 111) :=
  (Finset.zmodOrbitUnion H111 (ps2I k), Finset.zmodOrbitUnion H111 (ps2J k))

private lemma df111B_def (k : Fin 5) :
    df111B k = (Finset.zmodOrbitUnion H111 (ps2I k), Finset.zmodOrbitUnion H111 (ps2J k)) := by
  rfl

end SubgroupAndRepresentatives

section PS1Verification

private lemma ps1_df_csum_0 :
    Finset.IsTwoBlockDifferenceFamily 111 51 46 42 (df111A 0).1 (df111A 0).2 ∧
    Finset.crossDiffCubeSum (df111A 0).1 (df111A 0).2 = 1090158 := by
  exact verify_111_df (ps1I 0) (ps1J 0) (ps1IList 0) (ps1JList 0)
    (ps1I_eq 0) (ps1J_eq 0) (ps1IList_lt 0) (ps1JList_lt 0)
    51 46 42 1090158
    [3, 8, 13, 14, 15, 16, 19, 21, 23, 26, 29, 30, 31, 32, 38, 39, 43, 46, 47, 49, 51, 52, 53,
      55, 57, 61, 63, 64, 66, 68, 73, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 88, 92, 94, 97, 98,
      99, 102, 103, 105, 106]
    [0, 2, 3, 5, 7, 13, 14, 15, 19, 20, 26, 29, 30, 31, 34, 38, 39, 43, 47, 50, 52, 53, 54, 56,
      57, 63, 64, 68, 70, 72, 73, 75, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 94, 96, 97, 103]
    138040679531246457663612567281928 10399775727530208923094745669805
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ps1_df_csum_1 :
    Finset.IsTwoBlockDifferenceFamily 111 51 46 42 (df111A 1).1 (df111A 1).2 ∧
    Finset.crossDiffCubeSum (df111A 1).1 (df111A 1).2 = 1084686 := by
  refine verify_111_df (ps1I 1) (ps1J 1) (ps1IList 1) (ps1JList 1)
    (ps1I_eq 1) (ps1J_eq 1) (ps1IList_lt 1) (ps1JList_lt 1)
    51 46 42 1084686
    [1, 4, 8, 10, 13, 15, 19, 21, 22, 23, 26, 27, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 52, 53,
      57, 63, 64, 67, 71, 73, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 91, 93, 94, 97, 99, 100,
      102, 104, 107, 109]
    [0, 1, 2, 4, 10, 11, 13, 14, 17, 19, 20, 21, 25, 28, 29, 33, 35, 40, 42, 52, 53, 58, 59, 62,
      63, 65, 67, 68, 75, 76, 79, 81, 83, 84, 86, 87, 89, 93, 94, 95, 99, 100, 101, 102, 108, 110]
    838741821556152811360651762509074 1632170355670187688409323754122263
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma ps1_df_csum_2 :
    Finset.IsTwoBlockDifferenceFamily 111 51 46 42 (df111A 2).1 (df111A 2).2 ∧
    Finset.crossDiffCubeSum (df111A 2).1 (df111A 2).2 = 1077420 := by
  refine verify_111_df (ps1I 2) (ps1J 2) (ps1IList 2) (ps1JList 2)
    (ps1I_eq 2) (ps1J_eq 2) (ps1IList_lt 2) (ps1JList_lt 2)
    51 46 42 1077420
    [1, 3, 5, 7, 9, 10, 12, 13, 14, 15, 17, 19, 27, 29, 30, 31, 34, 35, 36, 39, 42, 44, 48, 50,
      51, 52, 56, 57, 59, 62, 63, 65, 66, 68, 70, 71, 75, 76, 78, 79, 84, 87, 88, 90, 93, 94, 95,
      100, 103, 105, 107]
    [0, 1, 2, 4, 10, 11, 17, 20, 21, 25, 28, 35, 40, 42, 43, 51, 53, 54, 55, 58, 59, 61, 62, 64,
      65, 66, 67, 72, 73, 82, 83, 85, 86, 87, 89, 93, 95, 96, 97, 99, 100, 101, 102, 105, 106,
      110]
    214303998615131280788927348930218 1429564158137407578300325729274903
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma ps1_df_csum_3 :
    Finset.IsTwoBlockDifferenceFamily 111 51 46 42 (df111A 3).1 (df111A 3).2 ∧
    Finset.crossDiffCubeSum (df111A 3).1 (df111A 3).2 = 1076796 := by
  refine verify_111_df (ps1I 3) (ps1J 3) (ps1IList 3) (ps1JList 3)
    (ps1I_eq 3) (ps1J_eq 3) (ps1IList_lt 3) (ps1JList_lt 3)
    51 46 42 1076796
    [1, 2, 6, 8, 10, 13, 14, 15, 16, 19, 20, 21, 23, 27, 29, 31, 36, 39, 41, 43, 45, 46, 48, 49,
      52, 53, 55, 57, 60, 61, 63, 68, 75, 76, 77, 79, 80, 82, 83, 84, 86, 88, 89, 94, 97, 99, 100,
      102, 103, 104, 106]
    [0, 1, 2, 4, 5, 10, 11, 16, 17, 20, 21, 22, 32, 33, 35, 40, 43, 44, 46, 49, 50, 54, 56, 59,
      63, 67, 71, 72, 75, 81, 82, 84, 89, 91, 92, 96, 97, 98, 99, 100, 101, 102, 107, 108, 109,
      110]
    118704636241350689501369838724422 2443959202329155355473065582726199
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma ps1_df_csum_4 :
    Finset.IsTwoBlockDifferenceFamily 111 51 46 42 (df111A 4).1 (df111A 4).2 ∧
    Finset.crossDiffCubeSum (df111A 4).1 (df111A 4).2 = 1079190 := by
  refine verify_111_df (ps1I 4) (ps1J 4) (ps1IList 4) (ps1JList 4)
    (ps1I_eq 4) (ps1J_eq 4) (ps1IList_lt 4) (ps1JList_lt 4)
    51 46 42 1079190
    [1, 2, 4, 8, 9, 10, 12, 15, 16, 20, 23, 26, 31, 33, 38, 39, 40, 42, 44, 46, 47, 49, 51, 53,
      54, 55, 57, 61, 63, 66, 67, 71, 72, 75, 80, 81, 83, 84, 86, 87, 88, 89, 90, 93, 96, 100,
      103, 105, 106, 107, 108]
    [0, 2, 3, 4, 8, 13, 16, 19, 20, 21, 23, 30, 40, 41, 44, 46, 49, 51, 52, 55, 61, 62, 63, 64,
      65, 66, 67, 71, 73, 75, 76, 77, 78, 79, 80, 84, 85, 89, 94, 95, 99, 102, 104, 105, 106, 107]
    619972706389351551677507201767190 310000672268318280185529331425565
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Each `df111A k` (`k : Fin 5`) is a `(111; 51, 46; 42)` two-block difference family in
`ZMod 111` (`main.tex:243-257`). -/
theorem df111A_isTwoBlockDF (k : Fin 5) :
    Finset.IsTwoBlockDifferenceFamily 111 51 46 42 (df111A k).1 (df111A k).2 := by
  fin_cases k
  · exact ps1_df_csum_0.1
  · exact ps1_df_csum_1.1
  · exact ps1_df_csum_2.1
  · exact ps1_df_csum_3.1
  · exact ps1_df_csum_4.1

/-- Exact cross-difference cube sums of the five PS1 difference families (`df111A`). -/
theorem df111A_crossDiffCubeSum (k : Fin 5) :
    Finset.crossDiffCubeSum (df111A k).1 (df111A k).2 =
      (![1090158, 1084686, 1077420, 1076796, 1079190] : Fin 5 → ℕ) k := by
  fin_cases k
  · exact ps1_df_csum_0.2
  · exact ps1_df_csum_1.2
  · exact ps1_df_csum_2.2
  · exact ps1_df_csum_3.2
  · exact ps1_df_csum_4.2

/-- The five PS1 `(111; 51, 46; 42)` difference families `df111A 0, …, df111A 4` are pairwise
nonequivalent (`main.tex:238`). -/
theorem df111A_pairwise_nonequiv :
    ∀ i j : Fin 5, i ≠ j →
      ¬ Finset.AreEquivalentTwoBlockDF (df111A i).1 (df111A i).2 (df111A j).1 (df111A j).2 := by
  intro i j hij
  refine Finset.not_areEquivalentTwoBlockDF_of_crossDiffCubeSum_ne ?_
  rw [df111A_crossDiffCubeSum i, df111A_crossDiffCubeSum j]
  revert i j hij
  decide

end PS1Verification

section PS2Verification

private lemma ps2_df_csum_0 :
    Finset.IsTwoBlockDifferenceFamily 111 55 45 45 (df111B 0).1 (df111B 0).2 ∧
    Finset.crossDiffCubeSum (df111B 0).1 (df111B 0).2 = 1264029 := by
  refine verify_111_df (ps2I 0) (ps2J 0) (ps2IList 0) (ps2JList 0)
    (ps2I_eq 0) (ps2J_eq 0) (ps2IList_lt 0) (ps2JList_lt 0)
    55 45 45 1264029
    [0, 2, 6, 13, 14, 16, 17, 18, 19, 20, 22, 24, 26, 29, 33, 35, 38, 43, 45, 46, 47, 49, 51, 52,
      53, 54, 55, 59, 60, 61, 63, 64, 66, 68, 69, 72, 73, 75, 76, 79, 81, 82, 83, 84, 85, 86, 89,
      91, 94, 96, 97, 105, 106, 108, 109]
    [2, 3, 4, 6, 13, 14, 17, 19, 20, 21, 25, 27, 28, 29, 30, 35, 36, 40, 41, 45, 48, 54, 55, 58,
      59, 60, 61, 63, 64, 67, 68, 72, 73, 75, 77, 78, 79, 84, 85, 89, 96, 99, 102, 104, 106]
    1095510858033070858386447771066437 107196381990489526223549836714076
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma ps2_df_csum_1 :
    Finset.IsTwoBlockDifferenceFamily 111 55 45 45 (df111B 1).1 (df111B 1).2 ∧
    Finset.crossDiffCubeSum (df111B 1).1 (df111B 1).2 = 1266783 := by
  refine verify_111_df (ps2I 1) (ps2J 1) (ps2IList 1) (ps2JList 1)
    (ps2I_eq 1) (ps2J_eq 1) (ps2IList_lt 1) (ps2JList_lt 1)
    55 45 45 1266783
    [0, 3, 4, 6, 7, 8, 9, 12, 13, 16, 19, 23, 25, 28, 30, 32, 34, 40, 41, 42, 44, 45, 46, 49, 52,
      54, 58, 60, 62, 63, 64, 65, 67, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 84, 85, 87, 90, 92,
      93, 94, 95, 96, 98, 104, 107]
    [2, 3, 5, 7, 13, 17, 19, 20, 21, 25, 28, 30, 34, 35, 41, 44, 50, 51, 52, 55, 56, 58, 59, 61,
      62, 63, 65, 66, 70, 71, 75, 76, 77, 78, 79, 84, 89, 94, 95, 99, 102, 104, 105, 106, 107]
    183013556756776811158618612773849 310000632365337008101337324986540
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma ps2_df_csum_2 :
    Finset.IsTwoBlockDifferenceFamily 111 55 45 45 (df111B 2).1 (df111B 2).2 ∧
    Finset.crossDiffCubeSum (df111B 2).1 (df111B 2).2 = 1270533 := by
  refine verify_111_df (ps2I 2) (ps2J 2) (ps2IList 2) (ps2JList 2)
    (ps2I_eq 2) (ps2J_eq 2) (ps2IList_lt 2) (ps2JList_lt 2)
    55 45 45 1270533
    [0, 5, 6, 9, 12, 13, 14, 17, 19, 21, 25, 28, 29, 31, 32, 33, 35, 41, 42, 43, 45, 50, 53, 56,
      58, 59, 60, 62, 63, 64, 65, 68, 73, 75, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93,
      95, 97, 98, 99, 102, 103, 104, 108]
    [2, 5, 6, 8, 13, 16, 18, 19, 20, 23, 24, 31, 33, 43, 45, 46, 49, 50, 51, 54, 55, 56, 60, 61,
      62, 63, 65, 66, 69, 72, 75, 79, 80, 81, 82, 84, 88, 89, 95, 96, 97, 103, 105, 106, 108]
    361178289397121421461872366482017 456632471558968433298378424394084
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma ps2_df_csum_3 :
    Finset.IsTwoBlockDifferenceFamily 111 55 45 45 (df111B 3).1 (df111B 3).2 ∧
    Finset.crossDiffCubeSum (df111B 3).1 (df111B 3).2 = 1266987 := by
  refine verify_111_df (ps2I 3) (ps2J 3) (ps2IList 3) (ps2JList 3)
    (ps2I_eq 3) (ps2J_eq 3) (ps2IList_lt 3) (ps2JList_lt 3)
    55 45 45 1266987
    [0, 3, 4, 5, 7, 14, 15, 18, 22, 24, 26, 27, 29, 30, 32, 34, 36, 38, 39, 40, 42, 43, 47, 48,
      50, 52, 55, 56, 57, 61, 62, 63, 64, 65, 67, 68, 69, 70, 73, 75, 76, 78, 82, 84, 85, 87, 91,
      92, 93, 94, 95, 97, 98, 106, 109]
    [2, 5, 9, 12, 15, 18, 20, 22, 24, 25, 28, 32, 33, 39, 41, 42, 43, 44, 50, 52, 53, 56, 57, 58,
      69, 71, 76, 77, 81, 82, 83, 86, 87, 89, 90, 91, 92, 93, 94, 97, 98, 104, 107, 108, 109]
    730719085022927277646857787195577 1156611960762812719585765765714468
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma ps2_df_csum_4 :
    Finset.IsTwoBlockDifferenceFamily 111 55 45 45 (df111B 4).1 (df111B 4).2 ∧
    Finset.crossDiffCubeSum (df111B 4).1 (df111B 4).2 = 1268889 := by
  refine verify_111_df (ps2I 4) (ps2J 4) (ps2IList 4) (ps2JList 4)
    (ps2I_eq 4) (ps2J_eq 4) (ps2IList_lt 4) (ps2JList_lt 4)
    55 45 45 1268889
    [0, 3, 4, 5, 7, 9, 12, 15, 16, 22, 25, 26, 28, 30, 32, 34, 38, 39, 40, 42, 44, 46, 47, 49,
      50, 51, 53, 54, 55, 56, 57, 58, 61, 64, 66, 67, 70, 71, 72, 73, 78, 83, 85, 86, 87, 90, 91,
      92, 93, 96, 98, 105, 106, 107, 109]
    [2, 4, 14, 15, 17, 18, 20, 21, 24, 25, 28, 29, 35, 39, 40, 41, 43, 51, 52, 54, 57, 58, 59, 63,
      64, 66, 67, 68, 69, 72, 73, 75, 76, 77, 82, 84, 85, 89, 94, 96, 97, 99, 102, 104, 105]
    933405832472110606847265453740729 66809830154070796165246759649300
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Each `df111B k` (`k : Fin 5`) is a `(111; 55, 45; 45)` two-block difference family in
`ZMod 111` (`main.tex:261-275`). -/
theorem df111B_isTwoBlockDF (k : Fin 5) :
    Finset.IsTwoBlockDifferenceFamily 111 55 45 45 (df111B k).1 (df111B k).2 := by
  fin_cases k
  · exact ps2_df_csum_0.1
  · exact ps2_df_csum_1.1
  · exact ps2_df_csum_2.1
  · exact ps2_df_csum_3.1
  · exact ps2_df_csum_4.1

/-- Exact cross-difference cube sums of the five PS2 difference families (`df111B`). -/
theorem df111B_crossDiffCubeSum (k : Fin 5) :
    Finset.crossDiffCubeSum (df111B k).1 (df111B k).2 =
      (![1264029, 1266783, 1270533, 1266987, 1268889] : Fin 5 → ℕ) k := by
  fin_cases k
  · exact ps2_df_csum_0.2
  · exact ps2_df_csum_1.2
  · exact ps2_df_csum_2.2
  · exact ps2_df_csum_3.2
  · exact ps2_df_csum_4.2

/-- The five PS2 `(111; 55, 45; 45)` difference families `df111B 0, …, df111B 4` are pairwise
nonequivalent (`main.tex:238`). -/
theorem df111B_pairwise_nonequiv :
    ∀ i j : Fin 5, i ≠ j →
      ¬ Finset.AreEquivalentTwoBlockDF (df111B i).1 (df111B i).2 (df111B j).1 (df111B j).2 := by
  intro i j hij
  refine Finset.not_areEquivalentTwoBlockDF_of_crossDiffCubeSum_ne ?_
  rw [df111B_crossDiffCubeSum i, df111B_crossDiffCubeSum j]
  revert i j hij
  decide

/-- Every PS1 difference family `df111A i` is nonequivalent to every PS2 difference family
`df111B j`, as `{51, 46} ≠ {55, 45}`. -/
theorem df111A_B_nonequiv :
    ∀ i j : Fin 5,
      ¬ Finset.AreEquivalentTwoBlockDF (df111A i).1 (df111A i).2 (df111B j).1 (df111B j).2 := by
  intro i j h
  have hA := (df111A_isTwoBlockDF i).card_left
  have hB1 := (df111B_isTwoBlockDF j).card_left
  have hB2 := (df111B_isTwoBlockDF j).card_right
  rcases Finset.areEquivalentTwoBlockDF_iff.mp h with ⟨e, a, b, ⟨hX, _⟩ | ⟨_, hY⟩⟩
  · have hcard := congrArg Finset.card hX
    rw [Finset.card_image_of_injective _ (add_left_injective a), Finset.card_map, hA,
      hB1] at hcard
    omega
  · have hcard := congrArg Finset.card hY
    rw [Finset.card_image_of_injective _ (add_left_injective b), Finset.card_map, hA,
      hB2] at hcard
    omega

end PS2Verification

section Order222Matrices

/-- Each PS1 difference family `df111A k` yields a D-optimal two-block array of order `222`
attaining `ehlichBound 111`. -/
theorem df111A_twoBlockArray_isDOptimal (k : Fin 5) :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix (df111A k).1)
      (Matrix.circulantPmOneMatrix (df111A k).2)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 := by
  have h := isDOptimalMatrix_twoBlockArray_of_df_zmod (df111A_isTwoBlockDF k)
    (by decide) (by decide)
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Each PS2 difference family `df111B k` yields a D-optimal two-block array of order `222`
attaining `ehlichBound 111`. -/
theorem df111B_twoBlockArray_isDOptimal (k : Fin 5) :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix (df111B k).1)
      (Matrix.circulantPmOneMatrix (df111B k).2)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 := by
  have h := isDOptimalMatrix_twoBlockArray_of_df_zmod (df111B_isTwoBlockDF k)
    (by decide) (by decide)
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Explicit D-optimal `222 × 222` integer matrix constructed from the `k`-th PS1 difference
family via `finSumFinEquiv` (`main.tex:224-258`). -/
theorem df111A_matrix_isDOptimal (k : Fin 5) :
    let M : Matrix (Fin 222) (Fin 222) ℤ := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix (df111A k).1)
        (Matrix.circulantPmOneMatrix (df111A k).2))
    M.IsDOptimalMatrix ∧ M.det = Matrix.ehlichBound 111 ∧
      Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 := by
  obtain ⟨hopt, hmax⟩ := df111A_twoBlockArray_isDOptimal k
  have hM : (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix (df111A k).1)
        (Matrix.circulantPmOneMatrix (df111A k).2))).IsDOptimalMatrix :=
    (Matrix.isDOptimalMatrix_reindex_iff finSumFinEquiv).mpr hopt
  refine ⟨hM, ?_, hmax⟩
  simpa [Fintype.card_fin] using hM.det_eq_maxPmOneDet.trans hmax

/-- Explicit D-optimal `222 × 222` integer matrix constructed from the `k`-th PS2 difference
family via `finSumFinEquiv` (`main.tex:224-276`). -/
theorem df111B_matrix_isDOptimal (k : Fin 5) :
    let M : Matrix (Fin 222) (Fin 222) ℤ := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix (df111B k).1)
        (Matrix.circulantPmOneMatrix (df111B k).2))
    M.IsDOptimalMatrix ∧ M.det = Matrix.ehlichBound 111 ∧
      Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 := by
  obtain ⟨hopt, hmax⟩ := df111B_twoBlockArray_isDOptimal k
  have hM : (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix (df111B k).1)
        (Matrix.circulantPmOneMatrix (df111B k).2))).IsDOptimalMatrix :=
    (Matrix.isDOptimalMatrix_reindex_iff finSumFinEquiv).mpr hopt
  refine ⟨hM, ?_, hmax⟩
  simpa [Fintype.card_fin] using hM.det_eq_maxPmOneDet.trans hmax

/-- Existence of a D-optimal matrix of order `222` from PS1 `(111; 51, 46; 42)`. -/
theorem exists_isDOptimalMatrix_order_222_ps1 :
    ∃ M : Matrix (Fin 222) (Fin 222) ℤ,
      M.IsDOptimalMatrix ∧ M.det = Matrix.ehlichBound 111 ∧
        Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 :=
  ⟨_, df111A_matrix_isDOptimal 0⟩

/-- Existence of a D-optimal matrix of order `222` from PS2 `(111; 55, 45; 45)`. -/
theorem exists_isDOptimalMatrix_order_222_ps2 :
    ∃ M : Matrix (Fin 222) (Fin 222) ℤ,
      M.IsDOptimalMatrix ∧ M.det = Matrix.ehlichBound 111 ∧
        Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 :=
  ⟨_, df111B_matrix_isDOptimal 0⟩

/-- Existence of a D-optimal matrix of order `222` attaining the Ehlich bound (`main.tex:227`). -/
theorem exists_isDOptimalMatrix_order_222 :
    ∃ M : Matrix (Fin 222) (Fin 222) ℤ,
      M.IsDOptimalMatrix ∧ M.det = Matrix.ehlichBound 111 ∧
        Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 :=
  exists_isDOptimalMatrix_order_222_ps1

/-- Exact maximum `{±1}`-determinant of order `222`: `α_{222} = ehlichBound 111`. -/
theorem maxPmOneDet_222 : Matrix.maxPmOneDet 222 = Matrix.ehlichBound 111 :=
  (df111A_twoBlockArray_isDOptimal 0).2

end Order222Matrices

end Papers.arxiv_2210_03931
