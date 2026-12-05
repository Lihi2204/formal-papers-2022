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
# Cyclic D-Optimal Difference Families and Matrices of Orders 234, 258, and 278 (`§3`)

This module formalizes the constructions in Section 3 (`main.tex:279-330`) of Dragomir Ž. Djoković,
*"A few new orders for D-optimal matrices"* (`arXiv:2210.03931v1`), for `v ∈ {117, 129, 139}`:

- `v = 117` (`2v = 234`): eight pairwise nonequivalent `(117; 56, 48; 46)` cyclic D-optimal
  difference families built from `H₁₁₇ = {1, 16, 22}`, together with their distinct
  cross-difference cube sums and D-optimal matrices of order `234`.
- `v = 129` (`2v = 258`): one `(129; 57, 56; 49)` cyclic D-optimal difference family built from
  `H₁₂₉ = {1, 49, 79}`, together with a D-optimal matrix of order `258`.
- `v = 139` (`2v = 278`): two nonequivalent `(139; 67, 58; 56)` cyclic D-optimal difference
  families built from `H₁₃₉ = {1, 42, 96}`, together with their distinct cross-difference cube
  sums and D-optimal matrices of order `278`.
- Combined existence of D-optimal matrices attaining the Ehlich bound at orders `234`, `258`, and
  `278` under standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2210.03931».df117`, `Papers.«arxiv-2210.03931».df117_isTwoBlockDF`,
  `Papers.«arxiv-2210.03931».df117_crossDiffCubeSum`,
  `Papers.«arxiv-2210.03931».df117_pairwise_nonequiv`,
  `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_order_234`.
- `Papers.«arxiv-2210.03931».df129`, `Papers.«arxiv-2210.03931».df129_isTwoBlockDF`,
  `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_order_258`.
- `Papers.«arxiv-2210.03931».df139₁`, `Papers.«arxiv-2210.03931».df139₂`,
  `Papers.«arxiv-2210.03931».df139₁_isTwoBlockDF`,
  `Papers.«arxiv-2210.03931».df139₂_isTwoBlockDF`,
  `Papers.«arxiv-2210.03931».df139_nonequiv`,
  `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_order_278`.
- `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_orders_234_258_278`.

## Source correspondence

- `main.tex` (`arXiv:2210.03931v1`, `\label{glavni}`,
  `main.tex:279-330`).
-/

public section

namespace Papers.arxiv_2210_03931

open Matrix Finset

section OrbitVerification

private lemma zmod_subgroup_spec {v : ℕ} [NeZero v] {H : Finset (ZMod v)} {Hnat : List ℕ}
    (hH₁ : ∀ h ∈ H, h.val ∈ Hnat) (hH₂ : ∀ a ∈ Hnat, (a : ZMod v) ∈ H) :
    ∀ h : ZMod v, h ∈ H ↔ h.val ∈ Hnat :=
  fun h ↦ ⟨hH₁ h, fun hh ↦ ZMod.natCast_zmod_val h ▸ hH₂ h.val hh⟩

private lemma zmod_subgroup_inv_of_witness {v : ℕ} [NeZero v]
    {H : Finset (ZMod v)} (Hnat : List ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ Hnat)
    (hHlt : ∀ h ∈ Hnat, h < v)
    (hinv : (Hnat.all fun a ↦ Hnat.any fun b ↦ (a * b) % v == 1 % v) = true) :
    ∀ h ∈ H, ∃ h' ∈ H, h * h' = 1 := by
  intro h hh
  have ha := List.all_eq_true.mp hinv h.val ((hH h).mp hh)
  rw [List.any_eq_true] at ha
  rcases ha with ⟨b, hb, hab⟩
  have hmod : (h.val * b) % v = 1 % v := beq_iff_eq.mp hab
  refine ⟨(b : ZMod v), (hH (b : ZMod v)).mpr ?_, ?_⟩
  · rwa [ZMod.val_natCast_of_lt (hHlt b hb)]
  · rw [← ZMod.natCast_zmod_val h, ← Nat.cast_mul, ← ZMod.natCast_mod, hmod,
      ZMod.natCast_mod, Nat.cast_one]

private lemma zmod_subgroup_mul_of_witness {v : ℕ} [NeZero v]
    {H : Finset (ZMod v)} (Hnat : List ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ Hnat)
    (hmul : (Hnat.all fun a ↦ Hnat.all fun b ↦ decide ((a * b) % v ∈ Hnat)) = true) :
    ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H := by
  intro h₁ hh₁ h₂ hh₂
  have h1 := List.all_eq_true.mp hmul h₁.val ((hH h₁).mp hh₁)
  have h2 := List.all_eq_true.mp h1 h₂.val ((hH h₂).mp hh₂)
  rw [decide_eq_true_eq] at h2
  rw [hH]
  have hval : (h₁ * h₂).val = (h₁.val * h₂.val) % v := by
    calc
      (h₁ * h₂).val = ((h₁.val : ZMod v) * (h₂.val : ZMod v)).val := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = ((h₁.val * h₂.val : ℕ) : ZMod v).val := by rw [Nat.cast_mul]
      _ = (h₁.val * h₂.val) % v := ZMod.val_natCast v (h₁.val * h₂.val)
  rwa [hval]

private lemma zmod_cov_of_witness {v : ℕ} [NeZero v]
    {H : Finset (ZMod v)} (Hnat Tnat : List ℕ)
    (hH : ∀ a ∈ Hnat, (a : ZMod v) ∈ H)
    (hTlt : ∀ a ∈ Tnat, a < v)
    (hcov : ((List.range v).all fun d ↦
      (d == 0) || Tnat.any fun t ↦ Hnat.any fun h ↦
        ((h * t) % v == d) || ((v - (h * t) % v) % v == d)) = true) :
    let T : Finset (ZMod v) := (Tnat.map (Nat.cast : ℕ → ZMod v)).toFinset
    (∀ t ∈ T, t.val ∈ Tnat) ∧
      (∀ d : ZMod v, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H, d = h * t ∨ d = -(h * t)) := by
  intro T
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [List.mem_toFinset, List.mem_map] at ht
    rcases ht with ⟨a, ha, rfl⟩
    rwa [ZMod.val_natCast_of_lt (hTlt a ha)]
  · intro d hd
    have hd_mem : d.val ∈ List.range v := List.mem_range.mpr (ZMod.val_lt d)
    have hrow := List.all_eq_true.mp hcov d.val hd_mem
    have hd0 : (d.val == 0) = false := beq_false_of_ne fun h0 ↦
      hd (by rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero])
    rw [hd0, Bool.false_or, List.any_eq_true] at hrow
    rcases hrow with ⟨t, htT, hrow'⟩
    rw [List.any_eq_true] at hrow'
    rcases hrow' with ⟨h, hhH, hcases⟩
    refine ⟨(t : ZMod v), List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htT, rfl⟩),
      (h : ZMod v), hH h hhH, ?_⟩
    rcases Bool.or_eq_true_iff.mp hcases with hpos | hneg
    · left
      have hval : (h * t) % v = d.val := beq_iff_eq.mp hpos
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, hval, ZMod.natCast_zmod_val]
    · right
      have hval : (v - (h * t) % v) % v = d.val := beq_iff_eq.mp hneg
      have hlt : (h * t) % v < v := Nat.mod_lt _ (NeZero.pos v)
      have hsum : (((h * t) % v : ℕ) : ZMod v) + ((v - (h * t) % v : ℕ) : ZMod v) = 0 := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le, ZMod.natCast_self]
      have hneg_eq : -((h : ZMod v) * (t : ZMod v)) = ((v - (h * t) % v : ℕ) : ZMod v) := by
        rw [← Nat.cast_mul, ← ZMod.natCast_mod]
        exact neg_eq_iff_add_eq_zero.mpr hsum
      rw [hneg_eq, ← ZMod.natCast_mod, hval, ZMod.natCast_zmod_val]

private def zmodFinsetOfList {v : ℕ} : List ℕ → Finset (ZMod v)
  | [] => ∅
  | [a] => {(a : ZMod v)}
  | a :: b :: t => insert (a : ZMod v) (zmodFinsetOfList (b :: t))

private lemma zmodFinsetOfList_mem₁ {v : ℕ} (L : List ℕ)
    (hlt : L.all (fun a ↦ decide (a < v)) = true)
    (S : Finset (ZMod v)) (hS : S = zmodFinsetOfList L) :
    ∀ x ∈ S, x.val ∈ L := by
  subst hS
  induction L with
  | nil => simp [zmodFinsetOfList]
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx
      simp only [zmodFinsetOfList, Finset.mem_singleton] at hx
      subst hx
      have ha : a < v := of_decide_eq_true (List.all_eq_true.mp hlt a List.mem_cons_self)
      simp [ZMod.val_natCast_of_lt ha]
    | cons b t' =>
      intro x hx
      simp only [zmodFinsetOfList, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have ha : a < v := of_decide_eq_true (List.all_eq_true.mp hlt a List.mem_cons_self)
        simp [ZMod.val_natCast_of_lt ha]
      · have hlt' : (b :: t').all (fun c ↦ decide (c < v)) = true :=
          List.all_eq_true.mpr fun c hc ↦
            List.all_eq_true.mp hlt c (List.mem_cons_of_mem a hc)
        exact List.mem_cons_of_mem a (ih hlt' x hx)

private lemma zmodFinsetOfList_mem₂ {v : ℕ} (L : List ℕ)
    (S : Finset (ZMod v)) (hS : S = zmodFinsetOfList L) :
    ∀ a ∈ L, (a : ZMod v) ∈ S := by
  subst hS
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp [zmodFinsetOfList]
    | cons b t' =>
      intro c hc
      rw [List.mem_cons] at hc
      simp only [zmodFinsetOfList, Finset.mem_insert]
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (ih c hc)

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

private lemma orbitBlockSpec_of_witness {v : ℕ} [NeZero v]
    {H I : Finset (ZMod v)} {Hnat Inat L : List ℕ} {mask : ℕ}
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ Hnat)
    (hHlt : ∀ h ∈ Hnat, h < v)
    (hI₁ : ∀ r ∈ I, r.val ∈ Inat)
    (hI₂ : ∀ a ∈ Inat, (a : ZMod v) ∈ I)
    (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < v)
    (hmask : ((List.range v).all fun j ↦ decide (j ∈ L) == mask.testBit j) = true)
    (horb₁ : (Hnat.all fun h ↦ Inat.all fun r ↦ mask.testBit ((h * r) % v)) = true)
    (horb₂ : (L.all fun x ↦ Hnat.any fun h ↦ Inat.any fun r ↦ (h * r) % v == x) = true) :
    let X := (L.map (Nat.cast : ℕ → ZMod v)).toFinset
    Finset.zmodOrbitUnion H I = X ∧
      X.card = L.length ∧
      (∀ i : Fin v, (i.val : ZMod v) ∈ X ↔ i.val ∈ L) ∧
      (∀ j : Fin v, (j.val : ZMod v) ∈ X ↔ mask.testBit j.val = true) := by
  intro X
  have hmemX : ∀ i : Fin v, (i.val : ZMod v) ∈ X ↔ i.val ∈ L := by
    intro i
    simp only [X, List.mem_toFinset, List.mem_map]
    refine ⟨?_, fun hi ↦ ⟨i.val, hi, rfl⟩⟩
    rintro ⟨a, ha, heq⟩
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt i.isLt] at hval
    exact hval ▸ ha
  have hXval : ∀ x : ZMod v, x ∈ X ↔ x.val ∈ L := fun x ↦ by
    have h := hmemX ⟨x.val, ZMod.val_lt x⟩
    simpa only [ZMod.natCast_zmod_val] using h
  have hndMap : (L.map (Nat.cast : ℕ → ZMod v)).Nodup :=
    hnd.map_on fun a ha b hb heq ↦ by
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] at hval
  have hcard : X.card = L.length := by
    rw [show X = (L.map (Nat.cast : ℕ → ZMod v)).toFinset from rfl,
      List.toFinset_card_of_nodup hndMap, List.length_map]
  have hmaskNat : ∀ j : ℕ, j < v → (j ∈ L ↔ mask.testBit j = true) := fun j hj ↦ by
    have hm := beq_iff_eq.mp (List.all_eq_true.mp hmask j (List.mem_range.mpr hj))
    rw [← hm, decide_eq_true_eq]
  have hmaskX : ∀ j : Fin v, (j.val : ZMod v) ∈ X ↔ mask.testBit j.val = true := fun j ↦
    (hmemX j).trans (hmaskNat j.val j.isLt)
  have hXeq : Finset.zmodOrbitUnion H I = X := by
    ext x
    rw [Finset.mem_zmodOrbitUnion_iff, hXval x]
    constructor
    · rintro ⟨h, hh, r, hr, rfl⟩
      have hh' : h.val ∈ Hnat := (hH h).mp hh
      have hr' : r.val ∈ Inat := hI₁ r hr
      have hbit : mask.testBit ((h.val * r.val) % v) = true :=
        List.all_eq_true.mp (List.all_eq_true.mp horb₁ h.val hh') r.val hr'
      have hltMod : (h.val * r.val) % v < v := Nat.mod_lt _ (NeZero.pos v)
      have hmemMod : (h.val * r.val) % v ∈ L := (hmaskNat _ hltMod).mpr hbit
      have hxval : (h * r).val = (h.val * r.val) % v := by
        calc
          (h * r).val = ((h.val : ZMod v) * (r.val : ZMod v)).val := by
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          _ = ((h.val * r.val : ℕ) : ZMod v).val := by rw [Nat.cast_mul]
          _ = (h.val * r.val) % v := ZMod.val_natCast v (h.val * r.val)
      exact hxval.symm ▸ hmemMod
    · intro hx
      have hrow := List.all_eq_true.mp horb₂ x.val hx
      rw [List.any_eq_true] at hrow
      rcases hrow with ⟨h, hhH, hrow'⟩
      rw [List.any_eq_true] at hrow'
      rcases hrow' with ⟨r, hrI, heq⟩
      have hmod : (h * r) % v = x.val := beq_iff_eq.mp heq
      have hh_mem : (h : ZMod v) ∈ H := (hH (h : ZMod v)).mpr (by
        rwa [ZMod.val_natCast_of_lt (hHlt h hhH)])
      refine ⟨(h : ZMod v), hh_mem, (r : ZMod v), hI₂ r hrI, ?_⟩
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod, ZMod.natCast_zmod_val]
  exact ⟨hXeq, hcard, hmemX, hmaskX⟩

private lemma df_of_witness {v r s l : ℕ} [NeZero v]
    {H T I J : Finset (ZMod v)} (Hnat Tnat Inat Jnat Lx Ly : List ℕ)
    (maskX maskY : ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ Hnat) (hHlt : ∀ h ∈ Hnat, h < v)
    (hHinv : ∀ h ∈ H, ∃ h' ∈ H, h * h' = 1)
    (hHmul : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H)
    (hT₁ : ∀ t ∈ T, t.val ∈ Tnat)
    (hcov : ∀ d : ZMod v, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H, d = h * t ∨ d = -(h * t))
    (hI₁ : ∀ x ∈ I, x.val ∈ Inat) (hI₂ : ∀ a ∈ Inat, (a : ZMod v) ∈ I)
    (hJ₁ : ∀ x ∈ J, x.val ∈ Jnat) (hJ₂ : ∀ a ∈ Jnat, (a : ZMod v) ∈ J)
    (hndX : Lx.Nodup) (hltX : ∀ a ∈ Lx, a < v) (hr : Lx.length = r)
    (hmaskX : ((List.range v).all fun j ↦ decide (j ∈ Lx) == maskX.testBit j) = true)
    (horbX₁ : (Hnat.all fun h ↦ Inat.all fun x ↦ maskX.testBit ((h * x) % v)) = true)
    (horbX₂ : (Lx.all fun x ↦ Hnat.any fun h ↦ Inat.any fun y ↦ (h * y) % v == x) = true)
    (hndY : Ly.Nodup) (hltY : ∀ a ∈ Ly, a < v) (hs : Ly.length = s)
    (hmaskY : ((List.range v).all fun j ↦ decide (j ∈ Ly) == maskY.testBit j) = true)
    (horbY₁ : (Hnat.all fun h ↦ Jnat.all fun y ↦ maskY.testBit ((h * y) % v)) = true)
    (horbY₂ : (Ly.all fun x ↦ Hnat.any fun h ↦ Jnat.any fun y ↦ (h * y) % v == x) = true)
    (ht : (Tnat.all fun t ↦
      (Lx.countP fun a ↦ maskX.testBit ((a + (v - t)) % v)) +
      (Ly.countP fun a ↦ maskY.testBit ((a + (v - t)) % v)) == l) = true) :
    Finset.IsTwoBlockDifferenceFamily v r s l
      (Finset.zmodOrbitUnion H I) (Finset.zmodOrbitUnion H J) := by
  obtain ⟨hXeq, hcardX, hmemX, hmaskX'⟩ := orbitBlockSpec_of_witness
    hH hHlt hI₁ hI₂ hndX hltX hmaskX horbX₁ horbX₂
  obtain ⟨hYeq, hcardY, hmemY, hmaskY'⟩ := orbitBlockSpec_of_witness
    hH hHlt hJ₁ hJ₂ hndY hltY hmaskY horbY₁ horbY₂
  let X := (Lx.map (Nat.cast : ℕ → ZMod v)).toFinset
  let Y := (Ly.map (Nat.cast : ℕ → ZMod v)).toFinset
  rw [hXeq, hYeq]
  refine isTwoBlockDF_zmodOrbitUnion_fast H I J T X Y Lx Ly maskX maskY
    hXeq hYeq hHinv hHmul (hcardX.trans hr) (hcardY.trans hs) hcov
    hndX hltX hmemX hmaskX' hndY hltY hmemY hmaskY' fun t htT ↦ ?_
  exact beq_iff_eq.mp (List.all_eq_true.mp ht t.val (hT₁ t htT))

private lemma df_and_cubeSum_of_witness {v r s l : ℕ} [NeZero v]
    {H T I J : Finset (ZMod v)} (Hnat Tnat Inat Jnat Lx Ly : List ℕ)
    (maskX maskY k expected : ℕ) (hlen : v ≤ 2 ^ k)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ Hnat) (hHlt : ∀ h ∈ Hnat, h < v)
    (hHinv : ∀ h ∈ H, ∃ h' ∈ H, h * h' = 1)
    (hHmul : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H)
    (hT₁ : ∀ t ∈ T, t.val ∈ Tnat)
    (hcov : ∀ d : ZMod v, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H, d = h * t ∨ d = -(h * t))
    (hI₁ : ∀ x ∈ I, x.val ∈ Inat) (hI₂ : ∀ a ∈ Inat, (a : ZMod v) ∈ I)
    (hJ₁ : ∀ x ∈ J, x.val ∈ Jnat) (hJ₂ : ∀ a ∈ Jnat, (a : ZMod v) ∈ J)
    (hndX : Lx.Nodup) (hltX : ∀ a ∈ Lx, a < v) (hr : Lx.length = r)
    (hmaskX : ((List.range v).all fun j ↦ decide (j ∈ Lx) == maskX.testBit j) = true)
    (horbX₁ : (Hnat.all fun h ↦ Inat.all fun x ↦ maskX.testBit ((h * x) % v)) = true)
    (horbX₂ : (Lx.all fun x ↦ Hnat.any fun h ↦ Inat.any fun y ↦ (h * y) % v == x) = true)
    (hndY : Ly.Nodup) (hltY : ∀ a ∈ Ly, a < v) (hs : Ly.length = s)
    (hmaskY : ((List.range v).all fun j ↦ decide (j ∈ Ly) == maskY.testBit j) = true)
    (horbY₁ : (Hnat.all fun h ↦ Jnat.all fun y ↦ maskY.testBit ((h * y) % v)) = true)
    (horbY₂ : (Ly.all fun x ↦ Hnat.any fun h ↦ Jnat.any fun y ↦ (h * y) % v == x) = true)
    (ht : (Tnat.all fun t ↦
      (Lx.countP fun a ↦ maskX.testBit ((a + (v - t)) % v)) +
      (Ly.countP fun a ↦ maskY.testBit ((a + (v - t)) % v)) == l) = true)
    (hcube : balSumAux
      (fun d ↦ (Lx.countP fun a ↦ maskY.testBit ((a + (v - d)) % v)) ^ 3) k 0 v =
      expected) :
    Finset.IsTwoBlockDifferenceFamily v r s l
      (Finset.zmodOrbitUnion H I) (Finset.zmodOrbitUnion H J) ∧
      Finset.crossDiffCubeSum
        (Finset.zmodOrbitUnion H I) (Finset.zmodOrbitUnion H J) = expected := by
  obtain ⟨hXeq, hcardX, hmemX, hmaskX'⟩ := orbitBlockSpec_of_witness
    hH hHlt hI₁ hI₂ hndX hltX hmaskX horbX₁ horbX₂
  obtain ⟨hYeq, hcardY, hmemY, hmaskY'⟩ := orbitBlockSpec_of_witness
    hH hHlt hJ₁ hJ₂ hndY hltY hmaskY horbY₁ horbY₂
  let X := (Lx.map (Nat.cast : ℕ → ZMod v)).toFinset
  let Y := (Ly.map (Nat.cast : ℕ → ZMod v)).toFinset
  have hDF : Finset.IsTwoBlockDifferenceFamily v r s l X Y := by
    refine isTwoBlockDF_zmodOrbitUnion_fast H I J T X Y Lx Ly maskX maskY
      hXeq hYeq hHinv hHmul (hcardX.trans hr) (hcardY.trans hs) hcov
      hndX hltX hmemX hmaskX' hndY hltY hmemY hmaskY' fun t htT ↦ ?_
    exact beq_iff_eq.mp (List.all_eq_true.mp ht t.val (hT₁ t htT))
  have hsum : Finset.crossDiffCubeSum X Y = expected := by
    have hbal := balSumAux_eq
      (fun d ↦ (Lx.countP fun a ↦ maskY.testBit ((a + (v - d)) % v)) ^ 3) k 0 v hlen
    simp only [Nat.zero_add] at hbal
    rw [crossDiffCubeSum_eq_fastZMod X Y Lx maskY hndX hltX hmemX hmaskY',
      fastZModCrossDiffCubeSum_def, foldl_add_eq_sum_map', zero_add, ← hbal]
    exact hcube
  rw [hXeq, hYeq]
  exact ⟨hDF, hsum⟩

private lemma twoBlockArray_isDOptimal_of_df_zmod {v r s l m : ℕ} [NeZero v]
    {X Y : Finset (ZMod v)} (hm : 2 * v = m)
    (hDF : Finset.IsTwoBlockDifferenceFamily v r s l X Y)
    (hl : l ≤ r + s) (hv : v = 2 * (r + s - l) + 1) :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X)
      (Matrix.circulantPmOneMatrix Y)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet m = Matrix.ehlichBound v := by
  subst hm
  have h := isDOptimalMatrix_twoBlockArray_of_df_zmod hDF hl hv
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

private lemma exists_isDOptimalMatrix_fin_two_mul_of_df_zmod {v r s l m : ℕ} [NeZero v]
    {X Y : Finset (ZMod v)} (hm : 2 * v = m)
    (hDF : Finset.IsTwoBlockDifferenceFamily v r s l X Y)
    (hl : l ≤ r + s) (hv : v = 2 * (r + s - l) + 1) :
    ∃ M : Matrix (Fin m) (Fin m) ℤ,
      M.IsDOptimalMatrix ∧ Matrix.maxPmOneDet m = Matrix.ehlichBound v := by
  subst hm
  obtain ⟨_, _, _, hopt, hmax⟩ := isDOptimalMatrix_twoBlockArray_of_df_zmod hDF hl hv
  let e : Fin v ⊕ Fin v ≃ Fin (2 * v) := finSumFinEquiv.trans (finCongr (two_mul v).symm)
  exact ⟨Matrix.reindex e e
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X) (Matrix.circulantPmOneMatrix Y)),
    hopt.reindex e, hmax⟩

end OrbitVerification

section Order234

/-- Order-3 unit subgroup `H₁₁₇ = {1, 16, 22} ⊆ (ZMod 117)ˣ` (`main.tex:282`). -/
def H₁₁₇ : Finset (ZMod 117) := {1, 16, 22}

/-- Orbit representatives `I₁, ..., I₈` for the first blocks of the eight `(117; 56, 48; 46)`
difference families (`main.tex:283-305`). -/
def I₁₁₇ : Fin 8 → Finset (ZMod 117)
  | 0 => {2, 7, 8, 9, 10, 13, 18, 19, 20, 39, 41, 47, 51, 56, 58, 63, 73, 78, 79, 95}
  | 1 => {3, 5, 6, 7, 18, 19, 21, 24, 25, 26, 28, 29, 39, 42, 47, 56, 57, 58, 78, 95}
  | 2 => {1, 3, 7, 13, 17, 19, 20, 24, 26, 28, 29, 39, 41, 47, 51, 57, 58, 78, 79, 95}
  | 3 => {1, 2, 3, 4, 5, 6, 10, 12, 13, 14, 19, 20, 24, 29, 35, 39, 47, 73, 78, 79}
  | 4 => {2, 3, 5, 7, 10, 13, 21, 24, 25, 26, 28, 35, 39, 42, 51, 56, 57, 58, 63, 78}
  | 5 => {3, 5, 9, 10, 13, 18, 20, 21, 25, 34, 35, 36, 39, 41, 51, 56, 58, 63, 78, 95}
  | 6 => {3, 4, 5, 6, 7, 12, 13, 17, 19, 24, 26, 36, 39, 41, 42, 47, 57, 73, 78, 79}
  | 7 => {1, 2, 6, 7, 9, 12, 17, 18, 20, 25, 28, 36, 39, 41, 51, 56, 58, 63, 78, 79}

/-- Orbit representatives `J₁, ..., J₈` for the second blocks of the eight `(117; 56, 48; 46)`
difference families (`main.tex:284-306`). -/
def J₁₁₇ : Fin 8 → Finset (ZMod 117)
  | 0 => {0, 1, 2, 5, 6, 8, 12, 19, 25, 34, 39, 41, 47, 56, 57, 63, 78, 79}
  | 1 => {0, 1, 3, 7, 14, 24, 25, 29, 34, 39, 41, 47, 51, 56, 57, 63, 78, 79}
  | 2 => {0, 4, 7, 9, 12, 13, 17, 18, 20, 25, 28, 29, 34, 35, 39, 51, 56, 78}
  | 3 => {0, 4, 6, 13, 14, 21, 26, 28, 29, 36, 39, 40, 56, 57, 58, 73, 78, 95}
  | 4 => {0, 3, 5, 13, 14, 17, 19, 20, 25, 34, 36, 39, 47, 51, 56, 63, 73, 78}
  | 5 => {0, 8, 9, 10, 12, 13, 14, 19, 26, 28, 35, 39, 51, 56, 57, 58, 63, 78}
  | 6 => {0, 3, 7, 13, 20, 25, 28, 34, 35, 36, 39, 47, 51, 56, 57, 73, 78, 95}
  | 7 => {0, 1, 2, 5, 9, 12, 13, 18, 28, 29, 39, 40, 41, 47, 51, 56, 73, 78}

/-- The eight cyclic `(117; 56, 48; 46)` difference families `df117 k` constructed as
`H₁₁₇`-orbit unions (`main.tex:282-306`). -/
def df117 (k : Fin 8) : Finset (ZMod 117) × Finset (ZMod 117) :=
  (Finset.zmodOrbitUnion H₁₁₇ (I₁₁₇ k), Finset.zmodOrbitUnion H₁₁₇ (J₁₁₇ k))

private lemma df117_def : df117 = fun k ↦
    (Finset.zmodOrbitUnion H₁₁₇ (I₁₁₇ k), Finset.zmodOrbitUnion H₁₁₇ (J₁₁₇ k)) := by rfl

@[simp] private lemma df117_apply (k : Fin 8) :
    df117 k = (Finset.zmodOrbitUnion H₁₁₇ (I₁₁₇ k),
      Finset.zmodOrbitUnion H₁₁₇ (J₁₁₇ k)) := by rfl

private def H117nat : List ℕ := [1, 16, 22]

private def T117nat : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 17, 18, 19, 20, 24, 25, 34, 39, 40]

private lemma h117_mem₁ : ∀ h ∈ H₁₁₇, h.val ∈ H117nat :=
  zmodFinsetOfList_mem₁ H117nat (by decide) H₁₁₇ rfl

private lemma h117_mem₂ : ∀ a ∈ H117nat, (a : ZMod 117) ∈ H₁₁₇ :=
  zmodFinsetOfList_mem₂ H117nat H₁₁₇ rfl

private lemma h117_mem : ∀ h : ZMod 117, h ∈ H₁₁₇ ↔ h.val ∈ H117nat :=
  zmod_subgroup_spec h117_mem₁ h117_mem₂

private lemma h117_lt : ∀ h ∈ H117nat, h < 117 := by decide

private lemma h117_inv : ∀ h ∈ H₁₁₇, ∃ h' ∈ H₁₁₇, h * h' = 1 :=
  zmod_subgroup_inv_of_witness H117nat h117_mem h117_lt (by decide)

private lemma h117_mul : ∀ h₁ ∈ H₁₁₇, ∀ h₂ ∈ H₁₁₇, h₁ * h₂ ∈ H₁₁₇ :=
  zmod_subgroup_mul_of_witness H117nat h117_mem (by decide)

private lemma h117_cov_spec :
    let T : Finset (ZMod 117) := (T117nat.map (Nat.cast : ℕ → ZMod 117)).toFinset
    (∀ t ∈ T, t.val ∈ T117nat) ∧
      (∀ d : ZMod 117, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H₁₁₇, d = h * t ∨ d = -(h * t)) :=
  zmod_cov_of_witness H117nat T117nat h117_mem₂ (by decide) (by decide)

private def I117nat : Fin 8 → List ℕ
  | 0 => [2, 7, 8, 9, 10, 13, 18, 19, 20, 39, 41, 47, 51, 56, 58, 63, 73, 78, 79, 95]
  | 1 => [3, 5, 6, 7, 18, 19, 21, 24, 25, 26, 28, 29, 39, 42, 47, 56, 57, 58, 78, 95]
  | 2 => [1, 3, 7, 13, 17, 19, 20, 24, 26, 28, 29, 39, 41, 47, 51, 57, 58, 78, 79, 95]
  | 3 => [1, 2, 3, 4, 5, 6, 10, 12, 13, 14, 19, 20, 24, 29, 35, 39, 47, 73, 78, 79]
  | 4 => [2, 3, 5, 7, 10, 13, 21, 24, 25, 26, 28, 35, 39, 42, 51, 56, 57, 58, 63, 78]
  | 5 => [3, 5, 9, 10, 13, 18, 20, 21, 25, 34, 35, 36, 39, 41, 51, 56, 58, 63, 78, 95]
  | 6 => [3, 4, 5, 6, 7, 12, 13, 17, 19, 24, 26, 36, 39, 41, 42, 47, 57, 73, 78, 79]
  | 7 => [1, 2, 6, 7, 9, 12, 17, 18, 20, 25, 28, 36, 39, 41, 51, 56, 58, 63, 78, 79]

private def J117nat : Fin 8 → List ℕ
  | 0 => [0, 1, 2, 5, 6, 8, 12, 19, 25, 34, 39, 41, 47, 56, 57, 63, 78, 79]
  | 1 => [0, 1, 3, 7, 14, 24, 25, 29, 34, 39, 41, 47, 51, 56, 57, 63, 78, 79]
  | 2 => [0, 4, 7, 9, 12, 13, 17, 18, 20, 25, 28, 29, 34, 35, 39, 51, 56, 78]
  | 3 => [0, 4, 6, 13, 14, 21, 26, 28, 29, 36, 39, 40, 56, 57, 58, 73, 78, 95]
  | 4 => [0, 3, 5, 13, 14, 17, 19, 20, 25, 34, 36, 39, 47, 51, 56, 63, 73, 78]
  | 5 => [0, 8, 9, 10, 12, 13, 14, 19, 26, 28, 35, 39, 51, 56, 57, 58, 63, 78]
  | 6 => [0, 3, 7, 13, 20, 25, 28, 34, 35, 36, 39, 47, 51, 56, 57, 73, 78, 95]
  | 7 => [0, 1, 2, 5, 9, 12, 13, 18, 28, 29, 39, 40, 41, 47, 51, 56, 73, 78]

private def Lx117 : Fin 8 → List ℕ
  | 0 => [2, 7, 8, 9, 10, 11, 13, 18, 19, 20, 27, 32, 37, 39, 41, 43, 44, 45, 47, 50,
    51, 52, 54, 56, 58, 59, 62, 63, 67, 69, 70, 71, 72, 73, 77, 78, 79, 81, 83, 85,
    86, 89, 91, 94, 95, 98, 99, 100, 101, 103, 106, 109, 112, 114, 115, 116]
  | 1 => [3, 5, 6, 7, 15, 18, 19, 21, 24, 25, 26, 28, 29, 31, 33, 37, 39, 42, 45, 47,
    48, 49, 50, 53, 54, 56, 57, 58, 60, 62, 65, 66, 67, 70, 77, 78, 80, 82, 84, 87,
    93, 95, 96, 97, 98, 101, 102, 104, 105, 106, 109, 110, 111, 112, 113, 116]
  | 2 => [1, 3, 7, 13, 16, 17, 19, 20, 22, 23, 24, 26, 28, 29, 31, 33, 37, 38, 39, 41,
    47, 48, 50, 51, 52, 53, 57, 58, 60, 65, 66, 67, 69, 70, 71, 78, 79, 83, 84, 86,
    89, 91, 93, 94, 95, 97, 98, 100, 101, 104, 106, 109, 112, 113, 114, 116]
  | 3 => [1, 2, 3, 4, 5, 6, 10, 12, 13, 14, 15, 16, 19, 20, 22, 24, 29, 30, 32, 33,
    35, 39, 43, 44, 47, 48, 50, 52, 53, 60, 64, 66, 67, 68, 70, 73, 74, 75, 78, 79,
    80, 85, 86, 88, 89, 91, 92, 94, 96, 98, 100, 103, 107, 110, 113, 115]
  | 4 => [2, 3, 5, 7, 10, 13, 21, 24, 25, 26, 28, 31, 32, 33, 35, 37, 39, 42, 43, 44,
    48, 49, 51, 52, 56, 57, 58, 60, 62, 63, 65, 66, 68, 69, 72, 77, 78, 80, 82, 84,
    87, 91, 92, 93, 97, 99, 102, 103, 104, 105, 106, 109, 110, 111, 112, 114]
  | 5 => [3, 5, 9, 10, 13, 18, 20, 21, 25, 27, 34, 35, 36, 39, 41, 43, 45, 46, 48, 49,
    51, 52, 54, 56, 58, 62, 63, 66, 68, 69, 71, 72, 76, 77, 78, 80, 81, 82, 83, 86,
    89, 90, 91, 92, 95, 99, 101, 102, 103, 106, 108, 109, 110, 111, 114, 116]
  | 6 => [3, 4, 5, 6, 7, 12, 13, 15, 17, 19, 23, 24, 26, 30, 33, 36, 37, 38, 39, 41,
    42, 47, 48, 50, 52, 57, 60, 64, 65, 66, 67, 70, 71, 73, 75, 78, 79, 80, 83, 84,
    85, 87, 88, 90, 91, 93, 94, 96, 98, 100, 104, 105, 108, 110, 112, 115]
  | 7 => [1, 2, 6, 7, 9, 12, 15, 16, 17, 18, 20, 22, 23, 25, 27, 28, 30, 31, 32, 36,
    37, 38, 39, 41, 44, 45, 49, 51, 54, 56, 58, 62, 63, 69, 71, 72, 75, 77, 78, 79,
    81, 82, 83, 86, 89, 90, 94, 96, 97, 99, 100, 106, 108, 109, 112, 114]

private def Ly117 : Fin 8 → List ℕ
  | 0 => [0, 1, 2, 5, 6, 8, 11, 12, 15, 16, 19, 22, 25, 30, 32, 34, 39, 41, 44, 46,
    47, 49, 50, 56, 57, 59, 62, 63, 67, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83,
    84, 93, 94, 96, 98, 99, 100, 110]
  | 1 => [0, 1, 3, 7, 14, 16, 22, 24, 25, 29, 33, 34, 37, 39, 41, 46, 47, 48, 49, 50,
    51, 53, 56, 57, 60, 62, 63, 66, 69, 71, 72, 74, 76, 77, 78, 79, 82, 83, 84, 93,
    94, 98, 99, 100, 107, 112, 113, 114]
  | 2 => [0, 4, 7, 9, 12, 13, 17, 18, 20, 23, 25, 27, 28, 29, 30, 31, 34, 35, 37, 38,
    39, 45, 46, 49, 51, 52, 53, 54, 56, 62, 64, 68, 69, 75, 76, 77, 78, 81, 82, 86,
    88, 89, 91, 92, 97, 112, 113, 114]
  | 3 => [0, 4, 6, 13, 14, 15, 21, 26, 28, 29, 31, 36, 39, 40, 52, 53, 55, 56, 57, 58,
    61, 62, 64, 65, 73, 74, 77, 78, 84, 85, 88, 90, 91, 93, 95, 96, 97, 101, 102, 104,
    106, 107, 108, 109, 111, 113, 115, 116]
  | 4 => [0, 3, 5, 13, 14, 17, 19, 20, 23, 25, 34, 36, 38, 39, 46, 47, 48, 49, 50, 51,
    52, 56, 62, 63, 66, 67, 69, 70, 72, 73, 74, 76, 77, 78, 80, 82, 85, 86, 89, 90,
    91, 98, 99, 107, 108, 110, 114, 115]
  | 5 => [0, 8, 9, 10, 11, 12, 13, 14, 19, 26, 27, 28, 30, 31, 35, 39, 43, 51, 52, 56,
    57, 58, 59, 62, 63, 65, 67, 68, 69, 70, 72, 74, 75, 77, 78, 81, 84, 91, 92, 93,
    97, 99, 103, 104, 106, 107, 109, 114]
  | 6 => [0, 3, 7, 13, 20, 25, 28, 31, 34, 35, 36, 37, 39, 46, 47, 48, 49, 50, 51, 52,
    56, 57, 62, 66, 68, 69, 73, 76, 77, 78, 82, 84, 85, 86, 89, 90, 91, 92, 93, 95,
    97, 98, 101, 108, 112, 114, 115, 116]
  | 7 => [0, 1, 2, 5, 9, 12, 13, 16, 18, 22, 27, 28, 29, 30, 31, 32, 39, 40, 41, 44,
    45, 47, 50, 51, 52, 53, 54, 55, 56, 61, 62, 69, 71, 73, 75, 77, 78, 80, 81, 83,
    85, 91, 97, 98, 110, 113, 114, 115]

private def maskX117 : Fin 8 → ℕ
  | 0 => 151321733182988535483112842281627524
  | 1 => 103347087129530540901150981276598504
  | 2 => 120177627749200774149332431609208970
  | 3 => 53395135354402044397828292010964094
  | 4 => 30662742511695133697714189917758636
  | 5 => 108813275042364523050026325811406376
  | 6 => 48415809473804421817029410075357432
  | 7 => 27018330511802088651700259712897734

private def maskY117 : Fin 8 → ℕ
  | 0 => 1300401578145985423534873415096679
  | 1 => 36510585420694292234820722180046987
  | 2 => 36346244907356487064323658941346449
  | 3 => 138840990924501478848498213433958481
  | 4 => 64093369540945062767507784202870825
  | 5 => 21692846706168822282271227508195073
  | 6 => 150904197064270544976391559619551369
  | 7 => 73990708131463797493726400794145319

private def cubeSum117Expected : Fin 8 → ℕ
  | 0 => 1461108
  | 1 => 1456800
  | 2 => 1454796
  | 3 => 1463526
  | 4 => 1459176
  | 5 => 1456590
  | 6 => 1457784
  | 7 => 1454340

private lemma I117_mem₁ (k : Fin 8) : ∀ x ∈ I₁₁₇ k, x.val ∈ I117nat k :=
  zmodFinsetOfList_mem₁ (I117nat k)
    ((by decide : ∀ i : Fin 8, (I117nat i).all (fun a ↦ decide (a < 117)) = true) k)
    (I₁₁₇ k) (by fin_cases k <;> rfl)

private lemma I117_mem₂ (k : Fin 8) : ∀ a ∈ I117nat k, (a : ZMod 117) ∈ I₁₁₇ k :=
  zmodFinsetOfList_mem₂ (I117nat k) (I₁₁₇ k) (by fin_cases k <;> rfl)

private lemma J117_mem₁ (k : Fin 8) : ∀ x ∈ J₁₁₇ k, x.val ∈ J117nat k :=
  zmodFinsetOfList_mem₁ (J117nat k)
    ((by decide : ∀ i : Fin 8, (J117nat i).all (fun a ↦ decide (a < 117)) = true) k)
    (J₁₁₇ k) (by fin_cases k <;> rfl)

private lemma J117_mem₂ (k : Fin 8) : ∀ a ∈ J117nat k, (a : ZMod 117) ∈ J₁₁₇ k :=
  zmodFinsetOfList_mem₂ (J117nat k) (J₁₁₇ k) (by fin_cases k <;> rfl)

private lemma df117_spec (k : Fin 8) :
    Finset.IsTwoBlockDifferenceFamily 117 56 48 46 (df117 k).1 (df117 k).2 ∧
      Finset.crossDiffCubeSum (df117 k).1 (df117 k).2 = cubeSum117Expected k :=
  df_and_cubeSum_of_witness H117nat T117nat (I117nat k) (J117nat k)
    (Lx117 k) (Ly117 k) (maskX117 k) (maskY117 k) 7 (cubeSum117Expected k) (by decide)
    h117_mem h117_lt h117_inv h117_mul h117_cov_spec.1 h117_cov_spec.2
    (I117_mem₁ k) (I117_mem₂ k) (J117_mem₁ k) (J117_mem₂ k)
    ((by decide : ∀ i : Fin 8, (Lx117 i).Nodup) k)
    ((by decide : ∀ i : Fin 8, ∀ a ∈ Lx117 i, a < 117) k)
    ((by decide : ∀ i : Fin 8, (Lx117 i).length = 56) k)
    ((by decide : ∀ i : Fin 8, ((List.range 117).all fun j ↦
      decide (j ∈ Lx117 i) == (maskX117 i).testBit j) = true) k)
    ((by decide : ∀ i : Fin 8, (H117nat.all fun h ↦
      (I117nat i).all fun x ↦ (maskX117 i).testBit ((h * x) % 117)) = true) k)
    ((by decide : ∀ i : Fin 8, ((Lx117 i).all fun x ↦ H117nat.any fun h ↦
      (I117nat i).any fun y ↦ (h * y) % 117 == x) = true) k)
    ((by decide : ∀ i : Fin 8, (Ly117 i).Nodup) k)
    ((by decide : ∀ i : Fin 8, ∀ a ∈ Ly117 i, a < 117) k)
    ((by decide : ∀ i : Fin 8, (Ly117 i).length = 48) k)
    ((by decide : ∀ i : Fin 8, ((List.range 117).all fun j ↦
      decide (j ∈ Ly117 i) == (maskY117 i).testBit j) = true) k)
    ((by decide : ∀ i : Fin 8, (H117nat.all fun h ↦
      (J117nat i).all fun y ↦ (maskY117 i).testBit ((h * y) % 117)) = true) k)
    ((by decide : ∀ i : Fin 8, ((Ly117 i).all fun x ↦ H117nat.any fun h ↦
      (J117nat i).any fun y ↦ (h * y) % 117 == x) = true) k)
    ((by decide : ∀ i : Fin 8, (T117nat.all fun t ↦
      ((Lx117 i).countP fun a ↦ (maskX117 i).testBit ((a + (117 - t)) % 117)) +
      ((Ly117 i).countP fun a ↦ (maskY117 i).testBit ((a + (117 - t)) % 117)) == 46) = true) k)
    ((by decide : ∀ i : Fin 8, balSumAux
      (fun d ↦ ((Lx117 i).countP fun a ↦ (maskY117 i).testBit ((a + (117 - d)) % 117)) ^ 3)
      7 0 117 = cubeSum117Expected i) k)

/-- Every `df117 k` (`k : Fin 8`) is a cyclic `(117; 56, 48; 46)` two-block difference family
(`main.tex:282-306`). -/
theorem df117_isTwoBlockDF (k : Fin 8) :
    Finset.IsTwoBlockDifferenceFamily 117 56 48 46 (df117 k).1 (df117 k).2 :=
  (df117_spec k).1

/-- Cross-difference cube sums of the eight `(117; 56, 48; 46)` difference families
(`main.tex:238, 282-306`). -/
theorem df117_crossDiffCubeSum (k : Fin 8) :
    Finset.crossDiffCubeSum (df117 k).1 (df117 k).2 =
      ![1461108, 1456800, 1454796, 1463526, 1459176, 1456590, 1457784, 1454340] k := by
  rw [(df117_spec k).2]
  fin_cases k <;> rfl

private lemma cubeSum117_inj :
    Function.Injective
      (![1461108, 1456800, 1454796, 1463526, 1459176, 1456590, 1457784, 1454340] :
        Fin 8 → ℕ) := by
  decide

/-- The eight `(117; 56, 48; 46)` difference families are pairwise nonequivalent
(`main.tex:238`). -/
theorem df117_pairwise_nonequiv :
    ∀ i j : Fin 8, i ≠ j →
      ¬ Finset.AreEquivalentTwoBlockDF (df117 i).1 (df117 i).2 (df117 j).1 (df117 j).2 := by
  intro i j hij
  refine Finset.not_areEquivalentTwoBlockDF_of_crossDiffCubeSum_ne ?_
  rw [df117_crossDiffCubeSum i, df117_crossDiffCubeSum j]
  exact fun heq ↦ hij (cubeSum117_inj heq)

/-- Every `df117 k` yields a D-optimal two-block array of order `234` attaining
`ehlichBound 117`. -/
theorem df117_isDOptimalMatrix (k : Fin 8) :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix (df117 k).1)
      (Matrix.circulantPmOneMatrix (df117 k).2)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 234 = Matrix.ehlichBound 117 :=
  twoBlockArray_isDOptimal_of_df_zmod rfl (df117_isTwoBlockDF k) (by decide) (by decide)

/-- Existence of a D-optimal `{±1}`-matrix of order `234` attaining the Ehlich bound
(`main.tex:53, 138-139, 224, 281-284`). -/
theorem exists_isDOptimalMatrix_order_234 :
    ∃ M : Matrix (Fin 234) (Fin 234) ℤ,
      M.IsDOptimalMatrix ∧ Matrix.maxPmOneDet 234 = Matrix.ehlichBound 117 :=
  exists_isDOptimalMatrix_fin_two_mul_of_df_zmod rfl (df117_isTwoBlockDF 0) (by decide) (by decide)

end Order234

section Order258

/-- Order-3 unit subgroup `H₁₂₉ = {1, 49, 79} ⊆ (ZMod 129)ˣ` (`main.tex:311`). -/
def H₁₂₉ : Finset (ZMod 129) := {1, 49, 79}

/-- Orbit representatives `I₁` for the first block of the `(129; 57, 56; 49)` difference family
(`main.tex:312`). -/
def I₁₂₉ : Finset (ZMod 129) :=
  {1, 6, 7, 17, 20, 21, 22, 26, 31, 35, 39, 42, 44, 57, 60, 62, 63, 68, 73}

/-- Orbit representatives `J₁` for the second block of the `(129; 57, 56; 49)` difference family
(`main.tex:313`). -/
def J₁₂₉ : Finset (ZMod 129) :=
  {0, 1, 3, 11, 12, 19, 20, 22, 31, 35, 39, 44, 50, 63, 65, 68, 70, 73, 78, 86}

/-- The cyclic `(129; 57, 56; 49)` difference family constructed as `H₁₂₉`-orbit unions
(`main.tex:311-313`). -/
def df129 : Finset (ZMod 129) × Finset (ZMod 129) :=
  (Finset.zmodOrbitUnion H₁₂₉ I₁₂₉, Finset.zmodOrbitUnion H₁₂₉ J₁₂₉)

private lemma df129_def :
    df129 = (Finset.zmodOrbitUnion H₁₂₉ I₁₂₉, Finset.zmodOrbitUnion H₁₂₉ J₁₂₉) := by rfl

private def H129nat : List ℕ := [1, 49, 79]

private def T129nat : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 19, 20, 22, 25, 27, 30, 35, 43]

private def I129nat : List ℕ :=
  [1, 6, 7, 17, 20, 21, 22, 26, 31, 35, 39, 42, 44, 57, 60, 62, 63, 68, 73]

private def J129nat : List ℕ :=
  [0, 1, 3, 11, 12, 19, 20, 22, 31, 35, 39, 44, 50, 63, 65, 68, 70, 73, 78, 86]

private def Lx129 : List ℕ :=
  [1, 6, 7, 17, 20, 21, 22, 26, 31, 32, 35, 36, 37, 38, 39, 42, 44, 46, 49, 53, 56, 57,
   59, 60, 61, 62, 63, 68, 71, 73, 75, 77, 79, 83, 84, 85, 87, 91, 92, 93, 94, 96, 100,
   102, 105, 107, 111, 113, 114, 117, 119, 120, 122, 123, 125, 126, 127]

private def Ly129 : List ℕ :=
  [0, 1, 3, 11, 12, 18, 19, 20, 22, 23, 28, 31, 32, 35, 38, 39, 44, 45, 46, 49, 50, 56,
   61, 63, 65, 68, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 89, 91, 92, 94, 95,
   99, 100, 104, 105, 107, 108, 112, 114, 120, 122, 127, 128]

private def maskX129 : ℕ := 315891761706909759856568039627184799938
private def maskY129 : ℕ := 517096201438724571754195228264463341579

private lemma h129_mem₁ : ∀ h ∈ H₁₂₉, h.val ∈ H129nat :=
  zmodFinsetOfList_mem₁ H129nat (by decide) H₁₂₉ rfl

private lemma h129_mem₂ : ∀ a ∈ H129nat, (a : ZMod 129) ∈ H₁₂₉ :=
  zmodFinsetOfList_mem₂ H129nat H₁₂₉ rfl

private lemma h129_mem : ∀ h : ZMod 129, h ∈ H₁₂₉ ↔ h.val ∈ H129nat :=
  zmod_subgroup_spec h129_mem₁ h129_mem₂

private lemma h129_lt : ∀ h ∈ H129nat, h < 129 := by decide

private lemma h129_inv : ∀ h ∈ H₁₂₉, ∃ h' ∈ H₁₂₉, h * h' = 1 :=
  zmod_subgroup_inv_of_witness H129nat h129_mem h129_lt (by decide)

private lemma h129_mul : ∀ h₁ ∈ H₁₂₉, ∀ h₂ ∈ H₁₂₉, h₁ * h₂ ∈ H₁₂₉ :=
  zmod_subgroup_mul_of_witness H129nat h129_mem (by decide)

private lemma h129_cov_spec :
    let T : Finset (ZMod 129) := (T129nat.map (Nat.cast : ℕ → ZMod 129)).toFinset
    (∀ t ∈ T, t.val ∈ T129nat) ∧
      (∀ d : ZMod 129, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H₁₂₉, d = h * t ∨ d = -(h * t)) :=
  zmod_cov_of_witness H129nat T129nat h129_mem₂ (by decide) (by decide)

private lemma I129_mem₁ : ∀ x ∈ I₁₂₉, x.val ∈ I129nat :=
  zmodFinsetOfList_mem₁ I129nat (by decide) I₁₂₉ rfl

private lemma I129_mem₂ : ∀ a ∈ I129nat, (a : ZMod 129) ∈ I₁₂₉ :=
  zmodFinsetOfList_mem₂ I129nat I₁₂₉ rfl

private lemma J129_mem₁ : ∀ x ∈ J₁₂₉, x.val ∈ J129nat :=
  zmodFinsetOfList_mem₁ J129nat (by decide) J₁₂₉ rfl

private lemma J129_mem₂ : ∀ a ∈ J129nat, (a : ZMod 129) ∈ J₁₂₉ :=
  zmodFinsetOfList_mem₂ J129nat J₁₂₉ rfl

/-- `df129` is a cyclic `(129; 57, 56; 49)` two-block difference family (`main.tex:311-313`). -/
theorem df129_isTwoBlockDF :
    Finset.IsTwoBlockDifferenceFamily 129 57 56 49 df129.1 df129.2 :=
  df_of_witness H129nat T129nat I129nat J129nat Lx129 Ly129 maskX129 maskY129
    h129_mem h129_lt h129_inv h129_mul h129_cov_spec.1 h129_cov_spec.2
    I129_mem₁ I129_mem₂ J129_mem₁ J129_mem₂
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- `df129` yields a D-optimal two-block array of order `258` attaining `ehlichBound 129`. -/
theorem df129_isDOptimalMatrix :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix df129.1)
      (Matrix.circulantPmOneMatrix df129.2)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 258 = Matrix.ehlichBound 129 :=
  twoBlockArray_isDOptimal_of_df_zmod rfl df129_isTwoBlockDF (by decide) (by decide)

/-- Existence of a D-optimal `{±1}`-matrix of order `258` attaining the Ehlich bound
(`main.tex:53, 138-139, 224, 308-314`). -/
theorem exists_isDOptimalMatrix_order_258 :
    ∃ M : Matrix (Fin 258) (Fin 258) ℤ,
      M.IsDOptimalMatrix ∧ Matrix.maxPmOneDet 258 = Matrix.ehlichBound 129 :=
  exists_isDOptimalMatrix_fin_two_mul_of_df_zmod rfl df129_isTwoBlockDF (by decide) (by decide)

end Order258

section Order278

/-- Order-3 unit subgroup `H₁₃₉ = {1, 42, 96} ⊆ (ZMod 139)ˣ` (`main.tex:323`). -/
def H₁₃₉ : Finset (ZMod 139) := {1, 42, 96}

/-- Orbit representatives `I₁` for the first `(139; 67, 58; 56)` difference family
(`main.tex:324`). -/
def I₁₃₉₁ : Finset (ZMod 139) :=
  {0, 3, 5, 8, 9, 15, 21, 22, 23, 24, 25, 34, 39, 41, 46, 49, 62, 66, 69, 72, 75, 82, 85}

/-- Orbit representatives `J₁` for the first `(139; 67, 58; 56)` difference family
(`main.tex:325`). -/
def J₁₃₉₁ : Finset (ZMod 139) :=
  {0, 4, 6, 8, 9, 11, 12, 18, 23, 26, 33, 34, 36, 39, 41, 49, 59, 65, 66, 78}

/-- Orbit representatives `I₂` for the second `(139; 67, 58; 56)` difference family
(`main.tex:327`). -/
def I₁₃₉₂ : Finset (ZMod 139) :=
  {0, 2, 4, 11, 13, 14, 17, 21, 22, 25, 26, 28, 34, 41, 43, 56, 59, 62, 65, 66, 72, 82, 85}

/-- Orbit representatives `J₂` for the second `(139; 67, 58; 56)` difference family
(`main.tex:328`). -/
def J₁₃₉₂ : Finset (ZMod 139) :=
  {0, 1, 3, 11, 12, 13, 15, 17, 21, 23, 25, 26, 31, 33, 36, 41, 65, 68, 69, 75}

/-- First cyclic `(139; 67, 58; 56)` difference family (`main.tex:323-325`). -/
def df139₁ : Finset (ZMod 139) × Finset (ZMod 139) :=
  (Finset.zmodOrbitUnion H₁₃₉ I₁₃₉₁, Finset.zmodOrbitUnion H₁₃₉ J₁₃₉₁)

private lemma df139₁_def :
    df139₁ = (Finset.zmodOrbitUnion H₁₃₉ I₁₃₉₁, Finset.zmodOrbitUnion H₁₃₉ J₁₃₉₁) := by rfl

/-- Second cyclic `(139; 67, 58; 56)` difference family (`main.tex:323, 327-328`). -/
def df139₂ : Finset (ZMod 139) × Finset (ZMod 139) :=
  (Finset.zmodOrbitUnion H₁₃₉ I₁₃₉₂, Finset.zmodOrbitUnion H₁₃₉ J₁₃₉₂)

private lemma df139₂_def :
    df139₂ = (Finset.zmodOrbitUnion H₁₃₉ I₁₃₉₂, Finset.zmodOrbitUnion H₁₃₉ J₁₃₉₂) := by rfl

private def H139nat : List ℕ := [1, 42, 96]

private def T139nat : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 21, 22, 24, 25, 28, 31, 34, 41]

private lemma h139_mem₁ : ∀ h ∈ H₁₃₉, h.val ∈ H139nat :=
  zmodFinsetOfList_mem₁ H139nat (by decide) H₁₃₉ rfl

private lemma h139_mem₂ : ∀ a ∈ H139nat, (a : ZMod 139) ∈ H₁₃₉ :=
  zmodFinsetOfList_mem₂ H139nat H₁₃₉ rfl

private lemma h139_mem : ∀ h : ZMod 139, h ∈ H₁₃₉ ↔ h.val ∈ H139nat :=
  zmod_subgroup_spec h139_mem₁ h139_mem₂

private lemma h139_lt : ∀ h ∈ H139nat, h < 139 := by decide

private lemma h139_inv : ∀ h ∈ H₁₃₉, ∃ h' ∈ H₁₃₉, h * h' = 1 :=
  zmod_subgroup_inv_of_witness H139nat h139_mem h139_lt (by decide)

private lemma h139_mul : ∀ h₁ ∈ H₁₃₉, ∀ h₂ ∈ H₁₃₉, h₁ * h₂ ∈ H₁₃₉ :=
  zmod_subgroup_mul_of_witness H139nat h139_mem (by decide)

private lemma h139_cov_spec :
    let T : Finset (ZMod 139) := (T139nat.map (Nat.cast : ℕ → ZMod 139)).toFinset
    (∀ t ∈ T, t.val ∈ T139nat) ∧
      (∀ d : ZMod 139, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H₁₃₉, d = h * t ∨ d = -(h * t)) :=
  zmod_cov_of_witness H139nat T139nat h139_mem₂ (by decide) (by decide)

private def I139nat₁ : List ℕ :=
  [0, 3, 5, 8, 9, 15, 21, 22, 23, 24, 25, 34, 39, 41, 46, 49, 62, 66, 69, 72, 75, 82, 85]

private def J139nat₁ : List ℕ :=
  [0, 4, 6, 8, 9, 11, 12, 18, 23, 26, 33, 34, 36, 39, 41, 49, 59, 65, 66, 78]

private def I139nat₂ : List ℕ :=
  [0, 2, 4, 11, 13, 14, 17, 21, 22, 25, 26, 28, 34, 41, 43, 56, 59, 62, 65, 66, 72, 82, 85]

private def J139nat₂ : List ℕ :=
  [0, 1, 3, 11, 12, 13, 15, 17, 21, 23, 25, 26, 31, 33, 36, 41, 65, 68, 69, 75]

private def Lx139₁ : List ℕ :=
  [0, 3, 5, 8, 9, 10, 15, 21, 22, 23, 24, 25, 27, 30, 34, 35, 37, 38, 39, 41, 44, 46,
   48, 49, 50, 54, 58, 62, 63, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 80, 81, 82, 85,
   88, 90, 91, 92, 95, 98, 100, 101, 102, 105, 107, 108, 109, 111, 112, 114, 117, 118,
   123, 125, 126, 130, 131, 132]

private def Ly139₁ : List ℕ :=
  [0, 4, 6, 8, 9, 11, 12, 18, 20, 23, 26, 29, 30, 33, 34, 36, 38, 39, 40, 41, 44, 45,
   49, 54, 58, 59, 60, 61, 65, 66, 67, 73, 78, 79, 81, 83, 87, 89, 100, 104, 106, 109,
   110, 112, 113, 115, 117, 119, 120, 121, 122, 123, 124, 130, 131, 132, 133, 135]

private def Lx139₂ : List ℕ :=
  [0, 2, 4, 11, 13, 14, 17, 19, 21, 22, 25, 26, 27, 28, 29, 32, 34, 37, 38, 41, 43, 44,
   45, 47, 48, 53, 54, 56, 59, 62, 64, 65, 66, 67, 70, 72, 77, 81, 82, 83, 84, 85, 88,
   89, 90, 93, 94, 95, 97, 98, 101, 102, 103, 104, 105, 106, 108, 114, 115, 119, 124,
   128, 129, 131, 133, 136, 138]

private def Ly139₂ : List ℕ :=
  [0, 1, 3, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 26, 31, 33, 36, 37, 40, 41, 42, 44,
   45, 48, 50, 51, 54, 57, 65, 68, 69, 70, 74, 75, 76, 77, 83, 87, 89, 91, 92, 96, 103,
   110, 111, 118, 119, 120, 122, 123, 124, 126, 129, 132, 133, 134, 135, 136]

private def maskX139₁ : ℕ := 9666674189097909897180044344453756913449
private def maskY139₁ : ℕ := 64015180981560380265930308843775800384337
private def maskX139₂ : ℕ := 450215566490683805102118499458768922372117
private def maskY139₂ : ℕ := 169585237755683478842918013567748903975947

private lemma df139₁_spec :
    Finset.IsTwoBlockDifferenceFamily 139 67 58 56 df139₁.1 df139₁.2 ∧
      Finset.crossDiffCubeSum df139₁.1 df139₁.2 = 3103354 :=
  df_and_cubeSum_of_witness H139nat T139nat I139nat₁ J139nat₁ Lx139₁ Ly139₁
    maskX139₁ maskY139₁ 8 3103354 (by decide)
    h139_mem h139_lt h139_inv h139_mul h139_cov_spec.1 h139_cov_spec.2
    (zmodFinsetOfList_mem₁ I139nat₁ (by decide) I₁₃₉₁ rfl)
    (zmodFinsetOfList_mem₂ I139nat₁ I₁₃₉₁ rfl)
    (zmodFinsetOfList_mem₁ J139nat₁ (by decide) J₁₃₉₁ rfl)
    (zmodFinsetOfList_mem₂ J139nat₁ J₁₃₉₁ rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (by decide : balSumAux
      (fun d ↦ (Lx139₁.countP fun a ↦ maskY139₁.testBit ((a + (139 - d)) % 139)) ^ 3)
      8 0 139 = 3103354)

private lemma df139₂_spec :
    Finset.IsTwoBlockDifferenceFamily 139 67 58 56 df139₂.1 df139₂.2 ∧
      Finset.crossDiffCubeSum df139₂.1 df139₂.2 = 3107674 :=
  df_and_cubeSum_of_witness H139nat T139nat I139nat₂ J139nat₂ Lx139₂ Ly139₂
    maskX139₂ maskY139₂ 8 3107674 (by decide)
    h139_mem h139_lt h139_inv h139_mul h139_cov_spec.1 h139_cov_spec.2
    (zmodFinsetOfList_mem₁ I139nat₂ (by decide) I₁₃₉₂ rfl)
    (zmodFinsetOfList_mem₂ I139nat₂ I₁₃₉₂ rfl)
    (zmodFinsetOfList_mem₁ J139nat₂ (by decide) J₁₃₉₂ rfl)
    (zmodFinsetOfList_mem₂ J139nat₂ J₁₃₉₂ rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (by decide : balSumAux
      (fun d ↦ (Lx139₂.countP fun a ↦ maskY139₂.testBit ((a + (139 - d)) % 139)) ^ 3)
      8 0 139 = 3107674)

/-- `df139₁` is a cyclic `(139; 67, 58; 56)` two-block difference family (`main.tex:323-325`). -/
theorem df139₁_isTwoBlockDF :
    Finset.IsTwoBlockDifferenceFamily 139 67 58 56 df139₁.1 df139₁.2 :=
  df139₁_spec.1

/-- `df139₂` is a cyclic `(139; 67, 58; 56)` two-block difference family
(`main.tex:323, 327-328`). -/
theorem df139₂_isTwoBlockDF :
    Finset.IsTwoBlockDifferenceFamily 139 67 58 56 df139₂.1 df139₂.2 :=
  df139₂_spec.1

/-- Cross-difference cube sum of `df139₁` equals `3103354`. -/
theorem df139₁_crossDiffCubeSum :
    Finset.crossDiffCubeSum df139₁.1 df139₁.2 = 3103354 :=
  df139₁_spec.2

/-- Cross-difference cube sum of `df139₂` equals `3107674`. -/
theorem df139₂_crossDiffCubeSum :
    Finset.crossDiffCubeSum df139₂.1 df139₂.2 = 3107674 :=
  df139₂_spec.2

/-- The two `(139; 67, 58; 56)` difference families are nonequivalent (`main.tex:238, 320-329`). -/
theorem df139_nonequiv :
    ¬ Finset.AreEquivalentTwoBlockDF df139₁.1 df139₁.2 df139₂.1 df139₂.2 := by
  refine Finset.not_areEquivalentTwoBlockDF_of_crossDiffCubeSum_ne ?_
  rw [df139₁_crossDiffCubeSum, df139₂_crossDiffCubeSum]
  decide

/-- `df139₁` yields a D-optimal two-block array of order `278` attaining `ehlichBound 139`. -/
theorem df139₁_isDOptimalMatrix :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix df139₁.1)
      (Matrix.circulantPmOneMatrix df139₁.2)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 278 = Matrix.ehlichBound 139 :=
  twoBlockArray_isDOptimal_of_df_zmod rfl df139₁_isTwoBlockDF (by decide) (by decide)

/-- `df139₂` yields a D-optimal two-block array of order `278` attaining `ehlichBound 139`. -/
theorem df139₂_isDOptimalMatrix :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix df139₂.1)
      (Matrix.circulantPmOneMatrix df139₂.2)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 278 = Matrix.ehlichBound 139 :=
  twoBlockArray_isDOptimal_of_df_zmod rfl df139₂_isTwoBlockDF (by decide) (by decide)

/-- Existence of a D-optimal `{±1}`-matrix of order `278` attaining the Ehlich bound
(`main.tex:53, 138-139, 224, 320-329`). -/
theorem exists_isDOptimalMatrix_order_278 :
    ∃ M : Matrix (Fin 278) (Fin 278) ℤ,
      M.IsDOptimalMatrix ∧ Matrix.maxPmOneDet 278 = Matrix.ehlichBound 139 :=
  exists_isDOptimalMatrix_fin_two_mul_of_df_zmod rfl df139₁_isTwoBlockDF (by decide) (by decide)

end Order278

section CombinedOrders

/-- Simultaneous existence of D-optimal `{±1}`-matrices attaining the Ehlich determinant bound at
orders `234`, `258`, and `278` (`main.tex:52-54, 138-143, 224-228`). -/
theorem exists_isDOptimalMatrix_orders_234_258_278 :
    (∃ M : Matrix (Fin 234) (Fin 234) ℤ,
      M.IsDOptimalMatrix ∧ Matrix.maxPmOneDet 234 = Matrix.ehlichBound 117) ∧
    (∃ M : Matrix (Fin 258) (Fin 258) ℤ,
      M.IsDOptimalMatrix ∧ Matrix.maxPmOneDet 258 = Matrix.ehlichBound 129) ∧
    (∃ M : Matrix (Fin 278) (Fin 278) ℤ,
      M.IsDOptimalMatrix ∧ Matrix.maxPmOneDet 278 = Matrix.ehlichBound 139) :=
  ⟨exists_isDOptimalMatrix_order_234,
   exists_isDOptimalMatrix_order_258,
   exists_isDOptimalMatrix_order_278⟩

end CombinedOrders

end Papers.arxiv_2210_03931
