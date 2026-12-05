module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14495.TangentHomology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tangent Superalgebra Homology (Weight `2`, Degree `6`) and Proposition 2.1

Formalizes the weight-`2`, degree-`6` tangent superalgebra homology separating generic `Type 5`
(`kerDim 6 2 = 1`, `betti 6 2 = 1`) from generic `Type 6` (`kerDim 6 2 = 2`, `betti 6 2 = 2`)
and Proposition 2.1 (`engel-like-w3.tex:600-665, 812-823`) partitioning the six generic Engel-like
families into four mutually non-isomorphic classes `{Type 1}`, `{Type 2, Type 3, Type 4}`,
`{Type 5}`, `{Type 6}` via tangent Betti numbers.

Uses a lightweight column-wise sparse triangular certificate engine via `boundaryTuple_apply_dec`
and `finrank_range_and_ker_of_triangular`. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

section Wt2SparseEngine

variable {K : Type*} [Field K]

private abbrev Mon4 := ℕ × ℕ × ℕ × ℕ
private abbrev Poly4 := List (ℤ × Mon4)
private abbrev SparseVec := List (ℕ × Poly4)

private def mon4Add (a b : Mon4) : Mon4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
private def mon4Cmp (a b : Mon4) : Ordering :=
  if a.1 < b.1 then .lt else if b.1 < a.1 then .gt
  else if a.2.1 < b.2.1 then .lt else if b.2.1 < a.2.1 then .gt
  else if a.2.2.1 < b.2.2.1 then .lt else if b.2.2.1 < a.2.2.1 then .gt
  else if a.2.2.2 < b.2.2.2 then .lt else if b.2.2.2 < a.2.2.2 then .gt else .eq
private lemma mon4Cmp_eq {a b : Mon4} (h : mon4Cmp a b = .eq) : a = b := by
  rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; unfold mon4Cmp at h; split_ifs at h
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
private def poly4Insert (c : ℤ) (m : Mon4) : Poly4 → Poly4
  | [] => if c == 0 then [] else [(c, m)]
  | (c', m') :: rest => match mon4Cmp m m' with
    | .lt => if c == 0 then (c', m') :: rest else (c, m) :: (c', m') :: rest
    | .eq => let s := Int.add c c'; if s == 0 then rest else (s, m') :: rest
    | .gt => (c', m') :: poly4Insert c m rest
private def poly4AddMulScaled (k : ℤ) (p q acc : Poly4) : Poly4 :=
  if k == 0 then acc else p.foldl (fun a cm => q.foldl (fun a' cm' =>
    poly4Insert (Int.mul k (Int.mul cm.1 cm'.1)) (mon4Add cm.2 cm'.2) a') a) acc
private def pConst (n : ℤ) : Poly4 := if n == 0 then [] else [(n, (0, 0, 0, 0))]
private def poly4Add (p q : Poly4) : Poly4 := poly4AddMulScaled 1 [(1, (0, 0, 0, 0))] p q
private def evalMon4 (x : Fin 4 → K) (m : Mon4) : K :=
  x 0 ^ m.1 * x 1 ^ m.2.1 * x 2 ^ m.2.2.1 * x 3 ^ m.2.2.2
private def evalPoly4 (x : Fin 4 → K) (p : Poly4) : K :=
  (p.map fun cm => (cm.1 : K) * evalMon4 x cm.2).sum
private lemma evalMon4_add (x : Fin 4 → K) (a b : Mon4) :
    evalMon4 x (mon4Add a b) = evalMon4 x a * evalMon4 x b := by
  simp only [evalMon4, mon4Add, pow_add]; ring
private lemma list_mul_sum {α : Type*} (a : K) (l : List α) (f : α → K) :
    a * (l.map f).sum = (l.map fun x => a * f x).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, mul_add]
private lemma evalPoly4_insert (x : Fin 4 → K) (c : ℤ) (m : Mon4) (p : Poly4) :
    evalPoly4 x (poly4Insert c m p) = (c : K) * evalMon4 x m + evalPoly4 x p := by
  induction p with
  | nil =>
    unfold poly4Insert; split_ifs with h
    · simp [evalPoly4, beq_iff_eq.mp h]
    · simp [evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨c', m'⟩; unfold poly4Insert; cases hcmp : mon4Cmp m m'
    · split_ifs with h
      · simp [evalPoly4, beq_iff_eq.mp h]
      · simp [evalPoly4]
    · have hm := mon4Cmp_eq hcmp; subst hm; dsimp only; split_ifs with h
      · have hs : (c : K) + (c' : K) = 0 := by
          rw [← Int.cast_add, show c + c' = Int.add c c' from rfl, beq_iff_eq.mp h, Int.cast_zero]
        simp only [evalPoly4, List.map_cons, List.sum_cons]; linear_combination -evalMon4 x m * hs
      · simp only [evalPoly4, List.map_cons, List.sum_cons]
        change ((c + c' : ℤ) : K) * _ + _ = _; push_cast; ring
    · simp only [evalPoly4, List.map_cons, List.sum_cons]
      rw [show (List.map (fun cm => (cm.1 : K) * evalMon4 x cm.2) (poly4Insert c m tl)).sum =
        evalPoly4 x (poly4Insert c m tl) from rfl, ih]; unfold evalPoly4; ring
private lemma evalPoly4_foldl_step {α : Type*} (x : Fin 4 → K) (l : List α)
    (step : Poly4 → α → Poly4) (g : α → K)
    (hstep : ∀ acc a, evalPoly4 x (step acc a) = evalPoly4 x acc + g a) (init : Poly4) :
    evalPoly4 x (l.foldl step init) = evalPoly4 x init + (l.map g).sum := by
  induction l generalizing init with | nil => simp | cons _ _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hstep]; ring
private lemma evalPoly4_addMulScaled (x : Fin 4 → K) (k : ℤ) (p q acc : Poly4) :
    evalPoly4 x (poly4AddMulScaled k p q acc) =
      evalPoly4 x acc + (k : K) * evalPoly4 x p * evalPoly4 x q := by
  unfold poly4AddMulScaled; split_ifs with hk; · simp [beq_iff_eq.mp hk]
  rw [evalPoly4_foldl_step x p _
    (fun cm => (k : K) * (cm.1 : K) * evalMon4 x cm.2 * evalPoly4 x q)]
  · congr 1; rw [mul_right_comm, show evalPoly4 x p =
      (p.map fun cm => (cm.1 : K) * evalMon4 x cm.2).sum from rfl, list_mul_sum]
    exact congrArg List.sum (List.map_congr_left fun _ _ => by ring)
  · intro _ cm; rw [evalPoly4_foldl_step x q _
      (fun cm' => (k : K) * (cm.1 : K) * (cm'.1 : K) * (evalMon4 x cm.2 * evalMon4 x cm'.2))]
    · congr 1; rw [evalPoly4, list_mul_sum]
      exact congrArg List.sum (List.map_congr_left fun _ _ => by ring)
    · intro _ cm'; rw [evalPoly4_insert, evalMon4_add]
      change ((k * (cm.1 * cm'.1) : ℤ) : K) * _ + _ = _; push_cast; ring
private lemma evalPoly4_add (x : Fin 4 → K) (p q : Poly4) :
    evalPoly4 x (poly4Add p q) = evalPoly4 x p + evalPoly4 x q := by
  rw [poly4Add, evalPoly4_addMulScaled]; simp [evalPoly4, evalMon4]; ring
private lemma evalPoly4_of_isEmpty (x : Fin 4 → K) {p : Poly4} (h : p.isEmpty = true) :
    evalPoly4 x p = 0 := by rw [List.isEmpty_iff.mp h, evalPoly4]; rfl
private def assocAdd (k : ℕ) (p : Poly4) : SparseVec → SparseVec
  | [] => if p.isEmpty then [] else [(k, p)]
  | (k', p') :: tl =>
    if k < k' then if p.isEmpty then (k', p') :: tl else (k, p) :: (k', p') :: tl
    else if k == k' then let s := poly4Add p p'; if s.isEmpty then tl else (k', s) :: tl
    else (k', p') :: assocAdd k p tl
private def assocLookup (k : ℕ) : SparseVec → Poly4
  | [] => []
  | (k', p') :: tl => if k' == k then poly4Add p' (assocLookup k tl) else assocLookup k tl
private lemma evalPoly4_assocLookup_assocAdd (x : Fin 4 → K) (k₁ k₂ : ℕ) (p : Poly4)
    (v : SparseVec) :
    evalPoly4 x (assocLookup k₂ (assocAdd k₁ p v)) =
      evalPoly4 x (assocLookup k₂ v) + if k₁ = k₂ then evalPoly4 x p else 0 := by
  have hcons (k' : ℕ) (p' : Poly4) (tl : SparseVec) :
      evalPoly4 x (assocLookup k₂ ((k', p') :: tl)) =
        (if k' = k₂ then evalPoly4 x p' else 0) + evalPoly4 x (assocLookup k₂ tl) := by
    (conv_lhs => unfold assocLookup); simp only [beq_iff_eq]; split_ifs <;> simp [evalPoly4_add]
  induction v with
  | nil =>
    unfold assocAdd; by_cases hp : p.isEmpty = true
    · simp only [hp, ↓reduceIte, assocLookup, evalPoly4, List.map_nil, List.sum_nil, zero_add]
      split_ifs <;> first | exact (evalPoly4_of_isEmpty x hp).symm | rfl
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, assocLookup, beq_iff_eq]; split_ifs
      · change evalPoly4 x (poly4Add p []) = 0 + evalPoly4 x p
        rw [evalPoly4_add, show evalPoly4 x [] = 0 from rfl]; ring
      · exact (add_zero _).symm
  | cons hd tl ih =>
    rcases hd with ⟨k', p'⟩; unfold assocAdd; by_cases hlt : k₁ < k'
    · simp only [hlt, ↓reduceIte]; by_cases hp : p.isEmpty = true
      · simp [hp, evalPoly4_of_isEmpty x hp]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [hcons, hcons]; ring
    · by_cases heq : k₁ = k'
      · subst heq; simp only [hlt, ↓reduceIte, beq_self_eq_true]
        by_cases hs : (poly4Add p p').isEmpty = true
        · have h0 := (evalPoly4_add x p p').symm.trans (evalPoly4_of_isEmpty x hs)
          simp only [hs, ↓reduceIte]; rw [hcons]
          split_ifs <;> first | linear_combination -h0 | simp
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; rw [hcons, hcons, evalPoly4_add]
          split_ifs <;> ring
      · simp only [hlt, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        rw [hcons, hcons, ih]; ring
private lemma evalPoly4_assocLookup_zero_of_all (x : Fin 4 → K) {v : SparseVec}
    (h : v.all (fun p => p.2.isEmpty) = true) (k : ℕ) : evalPoly4 x (assocLookup k v) = 0 := by
  induction v with | nil => rfl | cons _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h; unfold assocLookup; split_ifs
    · rw [evalPoly4_add, evalPoly4_of_isEmpty x h.1, ih h.2, add_zero]
    · exact ih h.2
private def tupCode5 (v : Fin 5 → Fin 15) : ℕ :=
  ((((v 0).1 * 16 + (v 1).1) * 16 + (v 2).1) * 16 + (v 3).1) * 16 + (v 4).1
private lemma tupCode5_inj {u v : Fin 5 → Fin 15} (h : tupCode5 u = tupCode5 v) : u = v := by
  have hu0 := (u 0).2; have hu1 := (u 1).2; have hu2 := (u 2).2; have hu3 := (u 3).2
  have hu4 := (u 4).2; have hv0 := (v 0).2; have hv1 := (v 1).2; have hv2 := (v 2).2
  have hv3 := (v 3).2; have hv4 := (v 4).2; unfold tupCode5 at h
  have hp : (u 0).1 = (v 0).1 ∧ (u 1).1 = (v 1).1 ∧ (u 2).1 = (v 2).1 ∧
    (u 3).1 = (v 3).1 ∧ (u 4).1 = (v 4).1 := by omega
  funext k; fin_cases k <;>
    (first | exact Fin.ext hp.1 | exact Fin.ext hp.2.1 | exact Fin.ext hp.2.2.1
           | exact Fin.ext hp.2.2.2.1 | exact Fin.ext hp.2.2.2.2)
private def tupCode6 (v : Fin 6 → Fin 15) : ℕ :=
  (((((v 0).1 * 16 + (v 1).1) * 16 + (v 2).1) * 16 + (v 3).1) * 16 + (v 4).1) * 16 + (v 5).1
private def swapAdj5 (k : ℕ) (hk : k + 1 < 5) (t : Fin 5 → Fin 15) : Fin 5 → Fin 15 :=
  fun i => if i.1 == k then t ⟨k + 1, hk⟩ else if i.1 == k + 1 then t ⟨k, by omega⟩ else t i
private lemma swapAdj5_eq_comp (k : ℕ) (hk : k + 1 < 5) (t : Fin 5 → Fin 15) :
    swapAdj5 k hk t = t ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  ext i; unfold swapAdj5; simp only [Function.comp_apply]; by_cases h1 : i.1 = k
  · rw [show i = ⟨k, by omega⟩ from Fin.ext h1]; simp
  · by_cases h2 : i.1 = k + 1
    · rw [show i = ⟨k + 1, hk⟩ from Fin.ext h2]; simp [beq_false_of_ne (show k + 1 ≠ k by omega)]
    · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne
        (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))]
private def bubbleFrom5 : ℕ → ℕ → (Fin 5 → Fin 15) → ℤ → Option ((Fin 5 → Fin 15) × ℤ)
  | 0, _, t, s => some (t, s)
  | fuel + 1, k, t, s =>
    if hk : k + 1 < 5 then
      let a := t ⟨k, by omega⟩; let b := t ⟨k + 1, hk⟩
      if b < a then bubbleFrom5 fuel (k + 1) (swapAdj5 k hk t)
        (s * chainSwapSign (tangentSuperDeg a) (tangentSuperDeg b))
      else if a == b && shiftParity (tangentSuperDeg a) == 1 then none else some (t, s)
    else some (t, s)
private def AlmostValid5 (k : ℕ) (t : Fin 5 → Fin 15) : Prop :=
  (∀ i j : Fin 5, i < j → i.1 ≠ k → j.1 ≠ k →
    t i ≤ t j ∧ (t i = t j → shiftParity (tangentSuperDeg (t i)) = 0)) ∧
  (∀ i : Fin 5, i.1 < k → ∀ hk : k < 5,
    t i ≤ t ⟨k, hk⟩ ∧ (t i = t ⟨k, hk⟩ → shiftParity (tangentSuperDeg (t i)) = 0))
private lemma almostValid5_contractTuple (u : Fin 6 → Fin 15)
    (hu : IsValidWord tangentSuperDeg u) {a b : Fin 6} (hab : a < b) (q : Fin 15) :
    AlmostValid5 0 (contractTuple u hab q) := by
  refine ⟨fun i j hij hi0 hj0 => ?_, fun _ hi => by omega⟩
  rw [contractTuple_apply, contractTuple_apply]; simp only [hi0, hj0, ↓reduceIte]
  split_ifs <;> first | (exfalso; have := Fin.lt_def.mp hij; omega) |
    exact ⟨hu.1 _ _ (Fin.lt_def.mpr (by dsimp; omega)),
      hu.2 _ _ (Fin.lt_def.mpr (by dsimp; omega))⟩
private lemma almostValid5_isValid_of_stop {k : ℕ} {t : Fin 5 → Fin 15} (hav : AlmostValid5 k t)
    (hstop : ∀ hk : k + 1 < 5, t ⟨k, by omega⟩ ≤ t ⟨k + 1, hk⟩ ∧
      (t ⟨k, by omega⟩ = t ⟨k + 1, hk⟩ → shiftParity (tangentSuperDeg (t ⟨k, by omega⟩)) = 0)) :
    IsValidWord tangentSuperDeg t := by
  have hall : ∀ i j : Fin 5, i < j →
      t i ≤ t j ∧ (t i = t j → shiftParity (tangentSuperDeg (t i)) = 0) := fun i j hij => by
    by_cases hi : i.1 = k
    · have hk1 : k + 1 < 5 := by have := Fin.lt_def.mp hij; omega
      rw [show i = ⟨k, by omega⟩ from Fin.ext hi]; by_cases hj : j.1 = k + 1
      · exact (show j = ⟨k + 1, hk1⟩ from Fin.ext hj) ▸ hstop hk1
      · have hp := hav.1 ⟨k + 1, hk1⟩ j
          (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp; omega))
          (by dsimp; omega) (by have := Fin.lt_def.mp hij; omega)
        exact ⟨(hstop hk1).1.trans hp.1,
          fun heq => (hstop hk1).2 (le_antisymm (hstop hk1).1 (heq ▸ hp.1))⟩
    · by_cases hj : j.1 = k
      · rw [show j = ⟨k, by omega⟩ from Fin.ext hj]
        exact hav.2 i (by have := Fin.lt_def.mp hij; omega) (by omega)
      · exact hav.1 i j hij hi hj
  exact ⟨fun i j h => (hall i j h).1, fun i j h => (hall i j h).2⟩
private lemma almostValid5_swapAdj {k : ℕ} (hk : k + 1 < 5) {t : Fin 5 → Fin 15}
    (hav : AlmostValid5 k t) (hlt : t ⟨k + 1, hk⟩ < t ⟨k, by omega⟩) :
    AlmostValid5 (k + 1) (swapAdj5 k hk t) := by
  let a : Fin 5 := ⟨k, by omega⟩; let b : Fin 5 := ⟨k + 1, hk⟩
  have hsw : swapAdj5 k hk t a = t b ∧ swapAdj5 k hk t b = t a ∧
      ∀ u : Fin 5, u.1 ≠ k → u.1 ≠ k + 1 → swapAdj5 k hk t u = t u :=
    ⟨by simp [swapAdj5, a, b], by simp [swapAdj5, a, b],
      fun u h1 h2 => by simp [swapAdj5, beq_false_of_ne h1, beq_false_of_ne h2]⟩
  refine ⟨fun i j hij hi hj => ?_, fun i hi hk' => ?_⟩
  · by_cases hik : i.1 = k
    · have hjne : j.1 ≠ k := by have := Fin.lt_def.mp hij; omega
      rw [show i = a from Fin.ext hik, hsw.1, hsw.2.2 j hjne hj]
      exact hav.1 b j (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp [b]; omega))
        (by dsimp [b]; omega) hjne
    · by_cases hjk : j.1 = k
      · rw [hsw.2.2 i hik hi, show j = a from Fin.ext hjk, hsw.1]
        exact hav.1 i b (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp [b]; omega))
          hik (by dsimp [b]; omega)
      · rw [hsw.2.2 i hik hi, hsw.2.2 j hjk hj]; exact hav.1 i j hij hik hjk
  · rw [show (⟨k + 1, hk'⟩ : Fin 5) = b from rfl, hsw.2.1]; by_cases hik : i.1 = k
    · rw [show i = a from Fin.ext hik, hsw.1]; exact ⟨hlt.le, fun h => absurd h hlt.ne⟩
    · rw [hsw.2.2 i hik (by omega)]; exact hav.2 i (by omega) (by omega)
private lemma wordEval_of_valid5 (c : StructConst4 K) (hc : c.IsJacobi) {w : ℤ}
    {t : Fin 5 → Fin 15} (ht : ∑ r, (tangentSuper c hc).deg (t r) = w)
    (hvalid : IsValidWord tangentSuperDeg t) (y : SuperWord (tangentSuper c hc).deg 5 w) :
    wordEval (tangentSuper c hc) t ht y = if t = y.1 then 1 else 0 := by
  let tW : SuperWord (tangentSuper c hc).deg 5 w :=
    ⟨t, by rw [tangentSuper_deg]; exact hvalid, ht⟩
  rw [congrFun (wordEval_superWord (tangentSuper c hc) tW) y]; by_cases h : t = y.1
  · simp [h, show tW = y from Subtype.ext h]
  · rw [ite_eq_right_iff.mpr fun h' => (h h').elim,
      Pi.single_eq_of_ne (fun h' => h (congrArg Subtype.val h').symm)]
private lemma bubbleFrom5_correct (c : StructConst4 K) (hc : c.IsJacobi) {w : ℤ} :
    ∀ (fuel k : ℕ) (_ : 5 ≤ k + fuel) (t : Fin 5 → Fin 15)
      (ht : ∑ r, (tangentSuper c hc).deg (t r) = w) (_ : AlmostValid5 k t) (s : ℤ)
      (y : SuperWord (tangentSuper c hc).deg 5 w),
      (s : K) * wordEval (tangentSuper c hc) t ht y =
        match bubbleFrom5 fuel k t s with
        | none => 0 | some (v, s') => if v = y.1 then (s' : K) else 0
  | 0, k, hfk, t, ht, hav, s, y => by
    rw [wordEval_of_valid5 c hc ht (almostValid5_isValid_of_stop hav fun hk => by omega) y]
    simp only [bubbleFrom5]; split_ifs <;> simp
  | fuel + 1, k, hfk, t, ht, hav, s, y => by
    unfold bubbleFrom5; by_cases hk : k + 1 < 5
    · simp only [hk, ↓reduceDIte]; by_cases hlt : t ⟨k + 1, hk⟩ < t ⟨k, by omega⟩
      · simp only [hlt, ↓reduceIte]
        set sg := chainSwapSign (tangentSuperDeg (t ⟨k, by omega⟩))
          (tangentSuperDeg (t ⟨k + 1, hk⟩))
        have ht' : ∑ r, (tangentSuper c hc).deg (swapAdj5 k hk t r) = w := by
          simpa [swapAdj5_eq_comp] using (Equiv.sum_comp (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
            (fun r => (tangentSuper c hc).deg (t r))).trans ht
        have hsw : wordEval (tangentSuper c hc) (swapAdj5 k hk t) ht' y =
            (sg : K) * wordEval (tangentSuper c hc) t ht y := by
          simpa [sg, swapAdj5_eq_comp, tangentSuper_deg, Pi.smul_apply, zsmul_eq_mul] using
            congrFun (wordEval_comp_adjSwap (tangentSuper c hc) t ⟨k, by omega⟩ hk ht) y
        have hsq : sg * sg = 1 := by
          dsimp [sg]; rw [chainSwapSign_eq_neg_one_pow, ← mul_pow]; norm_num
        rw [← bubbleFrom5_correct c hc fuel (k + 1) (by omega) (swapAdj5 k hk t) ht'
          (almostValid5_swapAdj hk hav hlt) (s * sg) y, Int.cast_mul, hsw, mul_assoc]
        conv_rhs => rhs; rw [← mul_assoc, ← Int.cast_mul, hsq, Int.cast_one, one_mul]
      · simp only [hlt, ↓reduceIte]
        by_cases hrep : (t ⟨k, by omega⟩ == t ⟨k + 1, hk⟩ &&
            (shiftParity (tangentSuperDeg (t ⟨k, by omega⟩)) == 1)) = true
        · simp only [hrep, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hrep
          rw [wordEval_eq_zero_of_hasEvenRepeat (tangentSuper c hc) ht ⟨⟨k, by omega⟩,
            ⟨k + 1, hk⟩, Fin.lt_def.mpr (by dsimp; omega), hrep.1,
            by rw [tangentSuper_deg]; exact hrep.2⟩, Pi.zero_apply, mul_zero]
        · simp only [hrep, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hrep
          have hvalid : IsValidWord tangentSuperDeg t := almostValid5_isValid_of_stop hav fun _ =>
            ⟨not_lt.mp hlt, fun heq => by
              have := hrep heq; have := shiftParity_lt_two (tangentSuperDeg (t ⟨k, by omega⟩))
              omega⟩
          rw [wordEval_of_valid5 c hc ht hvalid y]; split_ifs <;> simp
    · simp only [hk, ↓reduceDIte]
      rw [wordEval_of_valid5 c hc ht
        (almostValid5_isValid_of_stop hav fun hk' => absurd hk' hk) y]; split_ifs <;> simp
private def koszulPrefixZ6 (u : Fin 6 → Fin 15) (a b : Fin 6) : ℤ :=
  ((List.finRange 6).foldl (fun acc t => Int.mul acc (if t.1 < a.1 then
    chainSwapSign (tangentSuperDeg (u t)) (tangentSuperDeg (u a)) else 1)) 1) *
  ((List.finRange 6).foldl (fun acc t => Int.mul acc (if t.1 < b.1 ∧ t.1 ≠ a.1 then
    chainSwapSign (tangentSuperDeg (u t)) (tangentSuperDeg (u b)) else 1)) 1)
private lemma foldl_int_mul' {α : Type*} (l : List α) (f : α → ℤ) (a : ℤ) :
    l.foldl (fun acc x => Int.mul acc (f x)) a = a * (l.map f).prod := by
  induction l generalizing a with | nil => simp | cons _ _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; exact Int.mul_assoc _ _ _
private lemma koszulPrefixZ6_eq (c : StructConst4 K) (hc : c.IsJacobi)
    (u : Fin 6 → Fin 15) (a b : Fin 6) :
    (koszulPrefix (tangentSuper c hc) u a b : K) = (koszulPrefixZ6 u a b : K) := by
  rw [koszulPrefix_def, koszulPrefixZ6, foldl_int_mul', foldl_int_mul', one_mul, one_mul]
  simp only [← Fin.prod_univ_def, Finset.prod_filter, tangentSuper_deg, Fin.lt_def, ne_eq,
    Fin.ext_iff]
private def bracketSignZ (d : ℤ) : ℤ := if d % 2 ≠ 0 then -1 else 1
private def contractTuple5 (u : Fin 6 → Fin 15) (a b : Fin 6) (k : Fin 15) : Fin 5 → Fin 15 :=
  fun i => if i.1 == 0 then k else if i.1 - 1 < a.1 then u ⟨i.1 - 1, by omega⟩
    else if i.1 < b.1 then u ⟨i.1, by omega⟩ else u ⟨i.1 + 1, by omega⟩
private lemma contractTuple5_eq (u : Fin 6 → Fin 15) {a b : Fin 6} (hab : a < b) (k : Fin 15) :
    contractTuple5 u a b k = contractTuple u hab k := by
  ext i; rw [contractTuple_apply]; unfold contractTuple5
  by_cases h0 : i.1 = 0; · simp [h0]
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, h0]; split_ifs <;> rfl
private lemma extWedgeUnion_singleton_ne_zero (r : Fin 4) (uIJ : Fin 16) :
    (extWedgeUnion (extSingleton r) uIJ).1 ≠ 0 := by revert r uIJ; decide
private def schoutenOut (p q r : Fin 4) (I J : Fin 16) : Fin 16 :=
  extWedgeUnion (extSingleton r) (extWedgeUnion (extInteriorRem p I) (extInteriorRem q J))
private def schoutenSgn (p q r : Fin 4) (I J : Fin 16) : ℤ :=
  let rI := extInteriorRem p I; let rJ := extInteriorRem q J; let uIJ := extWedgeUnion rI rJ
  Int.mul (Int.mul (extInteriorSign p I) (extInteriorSign q J))
    (Int.mul (extWedgeSign rI rJ) (extWedgeSign (extSingleton r) uIJ))
private def skewBBList (l : List (Fin 4 × Fin 4 × Fin 4 × Poly4)) :
    List (Fin 4 × Fin 4 × Fin 4 × Poly4) :=
  l ++ l.map fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2.map fun cm => (-cm.1, cm.2))
private lemma evalPoly4_neg (x : Fin 4 → K) (p : Poly4) :
    evalPoly4 x (p.map fun cm => (-cm.1, cm.2)) = -evalPoly4 x p := by
  induction p with | nil => simp [evalPoly4] | cons _ _ ih =>
    simp only [evalPoly4, List.map_cons, List.sum_cons, Int.cast_neg] at ih ⊢; rw [ih]; ring
private lemma skewBBList_ok (c : StructConst4 K) (x : Fin 4 → K)
    (l : List (Fin 4 × Fin 4 × Fin 4 × Poly4))
    (hl : l.all (fun t => decide (t.1 < t.2.1)) = true)
    (h : ∀ p q : Fin 4, p < q → ∀ r : Fin 4, c.bracket (stdVec p) (stdVec q) r =
      (l.map fun t => if t.1 = p ∧ t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 x t.2.2.2 else 0).sum)
    (p q r : Fin 4) :
    c.basisBracket p q r = ((skewBBList l).map fun t =>
      if t.1 = p ∧ t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 x t.2.2.2 else 0).sum := by
  have hl_lt : ∀ t ∈ l, t.1 < t.2.1 := fun t ht => of_decide_eq_true (List.all_eq_true.mp hl t ht)
  have hsum0 (P : Fin 4 × Fin 4 × Fin 4 × Poly4 → Prop) [DecidablePred P]
      (g : Fin 4 × Fin 4 × Fin 4 × Poly4 → K) (hnp : ∀ t ∈ l, ¬ P t) :
      (l.map fun t => if P t then g t else 0).sum = 0 :=
    List.sum_eq_zero fun _ hy => by rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩; simp [hnp t ht]
  unfold skewBBList; rw [List.map_append, List.sum_append, List.map_map]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rw [← c.bracket_stdVec, h p q hpq r]; dsimp only [Function.comp_def]
    conv_rhs => rhs; rw [hsum0 _ _ fun t ht ⟨h1, h2, _⟩ => lt_asymm (hl_lt t ht) (h2 ▸ h1 ▸ hpq)]
    rw [add_zero]
  · rw [c.basisBracket_self, Pi.zero_apply]; dsimp only [Function.comp_def]
    rw [hsum0 _ _ fun t ht ⟨h1, h2, _⟩ => lt_irrefl _ (h1 ▸ h2 ▸ hl_lt t ht),
      hsum0 _ _ fun t ht ⟨h1, h2, _⟩ => lt_irrefl _ (h1 ▸ h2 ▸ hl_lt t ht), add_zero]
  · rw [c.basisBracket_skew, Pi.neg_apply, ← c.bracket_stdVec, h q p hqp r]
    dsimp only [Function.comp_def]
    conv_rhs => lhs; rw [hsum0 _ _ fun t ht ⟨h1, h2, _⟩ => lt_asymm (hl_lt t ht) (h1 ▸ h2 ▸ hqp)]
    rw [zero_add, show (l.map fun t => if t.2.1 = p ∧ t.1 = q ∧ t.2.2.1 = r then
        evalPoly4 x (t.2.2.2.map fun cm => (-cm.1, cm.2)) else 0) = l.map fun t =>
        -(if t.1 = q ∧ t.2.1 = p ∧ t.2.2.1 = r then evalPoly4 x t.2.2.2 else 0) from
      List.map_congr_left fun t _ => by
        by_cases h1 : t.2.1 = p ∧ t.1 = q ∧ t.2.2.1 = r
        · simp [h1.1, h1.2.1, h1.2.2, evalPoly4_neg]
        · have h1' : ¬ (t.1 = q ∧ t.2.1 = p ∧ t.2.2.1 = r) := fun ⟨a, b, d⟩ => h1 ⟨b, a, d⟩
          simp [h1, h1']]
    clear hl h hl_lt hsum0; induction l with | nil => simp | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
private def bdyColStep (u : Fin 6 → Fin 15) (a b : Fin 6) (acc : SparseVec)
    (t : Fin 4 × Fin 4 × Fin 4 × Poly4) : SparseVec :=
  let kpbs := koszulPrefixZ6 u a b * bracketSignZ (tangentSuperDeg (u a))
  let sg := schoutenSgn t.1 t.2.1 t.2.2.1 (u a).succ (u b).succ; if sg == 0 then acc else
    let L := schoutenOut t.1 t.2.1 t.2.2.1 (u a).succ (u b).succ; if hL : L.1 = 0 then acc else
      let k : Fin 15 := ⟨L.1 - 1, by have := L.2; omega⟩
      if tangentSuperDeg k != tangentSuperDeg (u a) + tangentSuperDeg (u b) then acc
      else match bubbleFrom5 5 0 (contractTuple5 u a b k) 1 with
        | none => acc
        | some (v, bsgn) => assocAdd (tupCode5 v) (poly4AddMulScaled
            (Int.mul (Int.mul kpbs sg) bsgn) [(1, (0, 0, 0, 0))] t.2.2.2 []) acc
private def bdyColB (bb : List (Fin 4 × Fin 4 × Fin 4 × Poly4)) (u : Fin 6 → Fin 15) (a : Fin 6)
    (acc : SparseVec) (b : Fin 6) : SparseVec :=
  if a.1 < b.1 then bb.foldl (bdyColStep u a b) acc else acc
private def bdyColFast (bb : List (Fin 4 × Fin 4 × Fin 4 × Poly4)) (u : Fin 6 → Fin 15) :
    SparseVec :=
  (List.finRange 6).foldl (fun acc a => (List.finRange 6).foldl (bdyColB bb u a) acc) []
private lemma sum_fin4_mul_bbList (x : Fin 4 → K)
    (l : List (Fin 4 × Fin 4 × Fin 4 × Poly4)) (g : Fin 4 → Fin 4 → Fin 4 → K) :
    (∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, g p q r *
      (l.map fun t => if t.1 = p ∧ t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 x t.2.2.2 else 0).sum) =
      (l.map fun t => g t.1 t.2.1 t.2.2.1 * evalPoly4 x t.2.2.2).sum := by
  induction l with | nil => simp | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]; congr 1
    rw [Finset.sum_eq_single_of_mem hd.1 (Finset.mem_univ _) (fun _ _ hp => by simp [hp.symm]),
      Finset.sum_eq_single_of_mem hd.2.1 (Finset.mem_univ _) (fun _ _ hq => by simp [hq.symm]),
      Finset.sum_eq_single_of_mem hd.2.2.1 (Finset.mem_univ _) (fun _ _ hr => by simp [hr.symm])]
    simp
private lemma evalPoly4_foldl_bdy {α : Type} (x : Fin 4 → K) (y : Fin 5 → Fin 15) (l : List α)
    (step : SparseVec → α → SparseVec) (g : α → K)
    (hstep : ∀ acc a, evalPoly4 x (assocLookup (tupCode5 y) (step acc a)) =
      evalPoly4 x (assocLookup (tupCode5 y) acc) + g a) (init : SparseVec) :
    evalPoly4 x (assocLookup (tupCode5 y) (l.foldl step init)) =
      evalPoly4 x (assocLookup (tupCode5 y) init) + (l.map g).sum := by
  induction l generalizing init with | nil => simp | cons _ _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hstep]; ring
private lemma int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl
private lemma sc_eq_schoutenSgn (c : StructConst4 K) (hc : c.IsJacobi) (i j k : Fin 15) :
    (tangentSuper c hc).sc i j k = ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
      (schoutenSgn p q r i.succ j.succ : K) *
        (if k.succ = schoutenOut p q r i.succ j.succ then c.basisBracket p q r else 0) := by
  rw [tangentSuper_sc, schoutenBasis_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extVec_def, extMul_single, map_sum,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, Pi.single_apply,
    Int.cast_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  unfold schoutenSgn schoutenOut; split_ifs
  · simp only [int_mul_eq, Int.cast_mul, mul_one]; ring
  · simp
private noncomputable def bdyTerm (c : StructConst4 K) (hc : c.IsJacobi)
    (u : SuperWord (tangentSuper c hc).deg 6 2) (y : SuperWord (tangentSuper c hc).deg 5 2)
    (a b : Fin 6) (hab : a < b) (k : Fin 15) : K :=
  if hdeg : (tangentSuper c hc).deg k =
      (tangentSuper c hc).deg (u.1 a) + (tangentSuper c hc).deg (u.1 b) then
    (koszulPrefix (tangentSuper c hc) u.1 a b : K) *
      bracketSign ((tangentSuper c hc).deg (u.1 a)) * (tangentSuper c hc).sc (u.1 a) (u.1 b) k *
      wordEval (tangentSuper c hc) (contractTuple u.1 hab k)
        (sum_deg_contractTuple_of_deg _ u.1 u.2.2 hab hdeg) y
  else 0
private lemma bdyColFast_correct (c : StructConst4 K) (hc : c.IsJacobi) (x : Fin 4 → K)
    (bb : List (Fin 4 × Fin 4 × Fin 4 × Poly4))
    (hbb : ∀ p q r, c.basisBracket p q r =
      (bb.map fun t => if t.1 = p ∧ t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 x t.2.2.2 else 0).sum)
    (u : SuperWord (tangentSuper c hc).deg 6 2) (y : SuperWord (tangentSuper c hc).deg 5 2) :
    boundary (tangentSuper c hc) 5 2 (Pi.single u 1) y =
      evalPoly4 x (assocLookup (tupCode5 y.1) (bdyColFast bb u.1)) := by
  rw [boundary_apply_single, boundaryTuple_apply_dec]
  change (∑ a : Fin 6, ∑ b : Fin 6, if hab : a < b then
    ∑ k : Fin 15, bdyTerm c hc u y a b hab k else 0) = _
  have hsub16 : ∀ {n : ℕ}, n < 16 → n - 1 < 15 := fun h => by omega
  have hbs : ∀ d : ℤ, bracketSign (K := K) d = (bracketSignZ d : K) := fun d => by
    rw [bracketSign_def]; unfold bracketSignZ; split_ifs <;> simp
  have hu_v : IsValidWord tangentSuperDeg u.1 := by rw [← tangentSuper_deg c hc]; exact u.2.1
  have hterm_ab : ∀ (a b : Fin 6) (acc : SparseVec),
      evalPoly4 x (assocLookup (tupCode5 y.1) (bdyColB bb u.1 a acc b)) =
      evalPoly4 x (assocLookup (tupCode5 y.1) acc) +
        if hab : a < b then ∑ k : Fin 15, bdyTerm c hc u y a b hab k else 0 := fun a b acc => by
    unfold bdyColB; by_cases hab : a < b
    · have hab' : a.1 < b.1 := Fin.lt_def.mp hab; simp only [hab, hab', ↓reduceIte, ↓reduceDIte]
      let kpbs := koszulPrefixZ6 u.1 a b * bracketSignZ (tangentSuperDeg (u.1 a))
      let fP (p q r : Fin 4) : K :=
        let L := schoutenOut p q r (u.1 a).succ (u.1 b).succ
        let k₀ : Fin 15 := ⟨L.1 - 1, hsub16 L.2⟩
        if hdeg : tangentSuperDeg k₀ = tangentSuperDeg (u.1 a) + tangentSuperDeg (u.1 b) then
          (kpbs : K) * (schoutenSgn p q r (u.1 a).succ (u.1 b).succ : K) *
            wordEval (tangentSuper c hc) (contractTuple u.1 hab k₀)
              (sum_deg_contractTuple_of_deg _ u.1 u.2.2 hab
                (by simpa [tangentSuper_deg] using hdeg)) y else 0
      rw [evalPoly4_foldl_bdy x y.1 bb (bdyColStep u.1 a b)
        (fun t => fP t.1 t.2.1 t.2.2.1 * evalPoly4 x t.2.2.2)]
      · congr 1; symm; rw [← sum_fin4_mul_bbList x bb fP]
        have hL_k {k : Fin 15} {L : Fin 16} (hkL : k.succ = L) : k = ⟨L.1 - 1, hsub16 L.2⟩ :=
          Fin.ext (by have h := congrArg Fin.val hkL; simp only [Fin.val_succ] at h; dsimp; omega)
        have hterm_k : ∀ k : Fin 15, bdyTerm c hc u y a b hab k = ∑ p : Fin 4, ∑ q : Fin 4,
            ∑ r : Fin 4, (if k.succ = schoutenOut p q r (u.1 a).succ (u.1 b).succ then
              fP p q r else 0) * c.basisBracket p q r := fun k => by
          unfold bdyTerm
          by_cases hdeg : (tangentSuper c hc).deg k =
              (tangentSuper c hc).deg (u.1 a) + (tangentSuper c hc).deg (u.1 b)
          · simp only [hdeg, ↓reduceDIte, sc_eq_schoutenSgn c hc, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun r _ => ?_
            by_cases hkL : k.succ = schoutenOut p q r (u.1 a).succ (u.1 b).succ
            · have hk_eq := hL_k hkL; subst hk_eq; simp only [tangentSuper_deg] at hdeg
              simp only [hkL, ↓reduceIte, fP, hdeg, ↓reduceDIte, koszulPrefixZ6_eq, hbs,
                tangentSuper_deg, Int.cast_mul, kpbs]; ring
            · simp [hkL]
          · simp only [hdeg, ↓reduceDIte]; symm
            refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
              Finset.sum_eq_zero fun r _ => ?_
            by_cases hkL : k.succ = schoutenOut p q r (u.1 a).succ (u.1 b).succ
            · have hk_eq := hL_k hkL; subst hk_eq; simp only [tangentSuper_deg] at hdeg
              simp [fP, hdeg]
            · simp [hkL]
        simp_rw [hterm_k]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_mul, hbb p q r]; congr 1
        let L := schoutenOut p q r (u.1 a).succ (u.1 b).succ
        have hL0 : L.1 ≠ 0 := extWedgeUnion_singleton_ne_zero r _
        let k₀ : Fin 15 := ⟨L.1 - 1, hsub16 L.2⟩
        rw [Finset.sum_eq_single k₀ (fun k _ hkne => ite_eq_right_iff.mpr fun hkL =>
            absurd (hL_k hkL) hkne) (fun h => (h (Finset.mem_univ _)).elim)]
        exact ite_eq_left_iff.mpr fun h => (h (Fin.ext (by dsimp [k₀]; omega))).elim
      · intro acc3 t; unfold bdyColStep; dsimp only [fP]
        by_cases hsg : schoutenSgn t.1 t.2.1 t.2.2.1 (u.1 a).succ (u.1 b).succ = 0
        · simp [hsg]
        · have hL0 : (schoutenOut t.1 t.2.1 t.2.2.1 (u.1 a).succ (u.1 b).succ).1 ≠ 0 :=
            extWedgeUnion_singleton_ne_zero t.2.2.1 _
          simp only [beq_false_of_ne hsg, Bool.false_eq_true, ↓reduceIte, hL0, ↓reduceDIte]
          set k₀ : Fin 15 := ⟨(schoutenOut t.1 t.2.1 t.2.2.1 (u.1 a).succ (u.1 b).succ).1 - 1,
            hsub16 (schoutenOut t.1 t.2.1 t.2.2.1 (u.1 a).succ (u.1 b).succ).2⟩
          by_cases hdeg : tangentSuperDeg k₀ = tangentSuperDeg (u.1 a) + tangentSuperDeg (u.1 b)
          · simp only [bne_iff_ne, ne_eq, hdeg, not_true_eq_false, ↓reduceIte, ↓reduceDIte]
            have hbub := bubbleFrom5_correct c hc 5 0 le_rfl (contractTuple u.1 hab k₀)
              (sum_deg_contractTuple_of_deg (tangentSuper c hc) u.1 u.2.2 hab
                (by simpa [tangentSuper_deg] using hdeg))
              (almostValid5_contractTuple u.1 hu_v hab k₀) 1 y
            rw [contractTuple5_eq u.1 hab k₀]
            cases hbf : bubbleFrom5 5 0 (contractTuple u.1 hab k₀) 1 with
            | none =>
              rw [hbf] at hbub; simp only [Int.cast_one, one_mul] at hbub
              simp only [hbub, mul_zero, zero_mul, add_zero]
            | some vs =>
              rcases vs with ⟨v, bsgn⟩; rw [hbf] at hbub
              simp only [Int.cast_one, one_mul] at hbub
              rw [evalPoly4_assocLookup_assocAdd, evalPoly4_addMulScaled,
                show evalPoly4 x ([] : Poly4) = 0 from rfl,
                show evalPoly4 x [(1, (0, 0, 0, 0))] = 1 by simp [evalPoly4, evalMon4],
                zero_add, hbub]
              by_cases hvy : v = y.1
              · subst hvy; dsimp only [kpbs]
                simp only [int_mul_eq, Int.cast_mul, ↓reduceIte, mul_one]
              · have htc : tupCode5 v ≠ tupCode5 y.1 := fun h => hvy (tupCode5_inj h)
                simp [hvy, htc]
          · simp [bne_iff_ne, hdeg]
    · have hab' : ¬ a.1 < b.1 := fun h => hab (Fin.lt_def.mpr h); simp [hab, hab']
  unfold bdyColFast; rw [evalPoly4_foldl_bdy x y.1 (List.finRange 6) _ (fun a => ∑ b : Fin 6,
      if hab : a < b then ∑ k : Fin 15, bdyTerm c hc u y a b hab k else 0)
    (fun acc a => by rw [evalPoly4_foldl_bdy x y.1 (List.finRange 6) _ _
      (fun acc b => hterm_ab a b acc) acc, ← Fin.sum_univ_def]) []]
  rw [assocLookup, evalPoly4, List.map_nil, List.sum_nil, zero_add, ← Fin.sum_univ_def]

private def applySparseCols (cols : List SparseVec) (vec : List (Fin 21 × Poly4)) : SparseVec :=
  vec.foldl (fun acc jp => (cols[jp.1.1]!).foldl (fun acc2 cp =>
    assocAdd cp.1 (poly4AddMulScaled 1 jp.2 cp.2 []) acc2) acc) []
private def lookupCol (k : Fin 21) : List (Fin 21 × Poly4) → Poly4
  | [] => []
  | (j, p) :: tl => if j == k then poly4Add p (lookupCol k tl) else lookupCol k tl
private lemma list_sum_apply {α β : Type*} [AddCommMonoid β] (l : List (α → β)) (z : α) :
    l.sum z = (l.map fun f => f z).sum := by
  induction l with | nil => rfl | cons _ _ ih => simp [List.sum_cons, ih]
private def vecOfCol {c : StructConst4 K} {hc : c.IsJacobi} (x : Fin 4 → K)
    (eDom : Fin 21 ≃ SuperWord (tangentSuper c hc).deg 6 2)
    (vec : List (Fin 21 × Poly4)) : ChainSpace (tangentSuper c hc) 6 2 :=
  (vec.map fun jp => evalPoly4 x jp.2 • Pi.single (eDom jp.1) 1).sum
private def vecFin (x : Fin 4 → K) (vec : List (Fin 21 × Poly4)) : Fin 21 → K :=
  (vec.map fun jp => evalPoly4 x jp.2 • Pi.single jp.1 1).sum
private lemma vecFin_apply (x : Fin 4 → K) (vec : List (Fin 21 × Poly4)) (k : Fin 21) :
    vecFin x vec k = evalPoly4 x (lookupCol k vec) := by
  unfold vecFin; rw [list_sum_apply, List.map_map]; induction vec with
  | nil => simp [lookupCol, evalPoly4]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, lookupCol, ih]
    by_cases h : hd.1 = k
    · subst h; simp [evalPoly4_add]
    · simp [beq_false_of_ne h, Ne.symm h]
private lemma piCongrLeft'_vecFin {c : StructConst4 K} {hc : c.IsJacobi} (x : Fin 4 → K)
    (eDom : Fin 21 ≃ SuperWord (tangentSuper c hc).deg 6 2) (vec : List (Fin 21 × Poly4)) :
    LinearEquiv.piCongrLeft' K (fun _ : Fin 21 => K) eDom (vecFin x vec) =
      vecOfCol x eDom vec := by
  ext u; obtain ⟨k, rfl⟩ := eDom.surjective u
  simp only [vecFin, vecOfCol, LinearEquiv.piCongrLeft'_apply, Equiv.symm_apply_apply,
    list_sum_apply, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun jp _ => by
    simp [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply])
private lemma applySparseCols_correct (c : StructConst4 K) (hc : c.IsJacobi) (x : Fin 4 → K)
    (bb : List (Fin 4 × Fin 4 × Fin 4 × Poly4))
    (hbb : ∀ p q r, c.basisBracket p q r =
      (bb.map fun t => if t.1 = p ∧ t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 x t.2.2.2 else 0).sum)
    (eDom : Fin 21 ≃ SuperWord (tangentSuper c hc).deg 6 2) (cols : List SparseVec)
    (hcols : ∀ j : Fin 21, cols[j.1]! = bdyColFast bb (eDom j).1)
    (vec : List (Fin 21 × Poly4)) (y : SuperWord (tangentSuper c hc).deg 5 2) :
    boundary (tangentSuper c hc) 5 2 (vecOfCol x eDom vec) y =
      evalPoly4 x (assocLookup (tupCode5 y.1) (applySparseCols cols vec)) := by
  have hinner (jp : Fin 21 × Poly4) (cl init2 : SparseVec) :
      evalPoly4 x (assocLookup (tupCode5 y.1) (cl.foldl (fun acc2 cp =>
        assocAdd cp.1 (poly4AddMulScaled 1 jp.2 cp.2 []) acc2) init2)) =
      evalPoly4 x (assocLookup (tupCode5 y.1) init2) +
        evalPoly4 x jp.2 * evalPoly4 x (assocLookup (tupCode5 y.1) cl) := by
    induction cl generalizing init2 with | nil => simp [assocLookup, evalPoly4] | cons cp _ ihc =>
      rw [List.foldl_cons, ihc, evalPoly4_assocLookup_assocAdd, evalPoly4_addMulScaled,
        show evalPoly4 x ([] : Poly4) = 0 from rfl]
      simp only [assocLookup, beq_iff_eq, Int.cast_one, one_mul, zero_add]
      split_ifs <;> first | (rw [evalPoly4_add]; ring) | ring
  have hfold_v (l : List (Fin 21 × Poly4)) (init : SparseVec) :
      evalPoly4 x (assocLookup (tupCode5 y.1) (l.foldl (fun acc jp => (cols[jp.1.1]!).foldl
        (fun acc2 cp => assocAdd cp.1 (poly4AddMulScaled 1 jp.2 cp.2 []) acc2) acc) init)) =
      evalPoly4 x (assocLookup (tupCode5 y.1) init) + (l.map fun jp => evalPoly4 x jp.2 *
        boundary (tangentSuper c hc) 5 2 (Pi.single (eDom jp.1) 1) y).sum := by
    induction l generalizing init with | nil => simp | cons jp _ ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      rw [hinner, hcols jp.1, ← bdyColFast_correct c hc x bb hbb (eDom jp.1) y]; ring
  unfold applySparseCols vecOfCol
  rw [map_list_sum, list_sum_apply, List.map_map, List.map_map, hfold_v, assocLookup,
    evalPoly4, List.map_nil, List.sum_nil, zero_add]
  exact congrArg List.sum (List.map_congr_left fun jp _ => by
    simp only [Function.comp_apply, map_smul, Pi.smul_apply, smul_eq_mul])

private def isValidAdjWt2 (m : ℕ) (u : Fin (m + 1) → Fin 15) : Bool :=
  ((List.finRange m).all fun i => (u i.castSucc).1 ≤ (u i.succ).1 &&
    (!(u i.castSucc == u i.succ) || shiftParity (tangentSuperDeg (u i.castSucc)) == 0)) &&
  ((List.finRange (m + 1)).foldl (fun acc r => Int.add acc (tangentSuperDeg (u r))) 0 == 2)
private lemma foldl_int_add' {α : Type*} (l : List α) (f : α → ℤ) (a : ℤ) :
    l.foldl (fun acc x => Int.add acc (f x)) a = a + (l.map f).sum := by
  induction l generalizing a with | nil => simp | cons _ _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; exact Int.add_assoc _ _ _
private lemma isValidAdjWt2_spec {m : ℕ} {u : Fin (m + 1) → Fin 15}
    (h : isValidAdjWt2 m u = true) :
    IsValidWord tangentSuperDeg u ∧ ∑ r : Fin (m + 1), tangentSuperDeg (u r) = 2 := by
  unfold isValidAdjWt2 at h; rw [Bool.and_eq_true] at h; rcases h with ⟨hadj, hsum⟩
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    beq_iff_eq] at hadj
  have hmono : Monotone u := Fin.monotone_iff_le_succ.mpr fun i => Fin.le_def.mpr (hadj i).1
  refine ⟨⟨fun _ _ hab => hmono (le_of_lt hab), fun a b hab heq => ?_⟩, by
    rw [beq_iff_eq, foldl_int_add', zero_add, ← Fin.sum_univ_def] at hsum; exact hsum⟩
  let a0 : Fin m := ⟨a.1, by have := Fin.lt_def.mp hab; omega⟩
  have h1 : u a0.succ ≤ u b :=
    hmono (Fin.le_def.mpr (by have := Fin.lt_def.mp hab; dsimp [a0]; omega))
  have heq0 : u a0.castSucc = u a0.succ := le_antisymm
    (hmono (Fin.le_def.mpr (by dsimp [a0]; omega))) (h1.trans (le_of_eq heq.symm))
  rcases (hadj a0).2 with hne | hsp
  · exact (hne heq0).elim
  · rw [show a = a0.castSucc from Fin.ext rfl]; exact hsp

private def checkCertWt2 (r k : ℕ) (bb : List (Fin 4 × Fin 4 × Fin 4 × Poly4))
    (domWords : List (Fin 6 → Fin 15)) (codWords : List (Fin 5 → Fin 15))
    (pivCols : List (List (Fin 21 × Poly4))) (pivRowIdx : List ℕ) (pivDiag : List Poly4)
    (kerCols : List (List (Fin 21 × Poly4))) (kerColIdx : List (Fin 21)) (kerDiag : List Poly4) :
    Bool :=
  let cols := domWords.map (bdyColFast bb)
  (domWords.length == 21) && (pivCols.length == r) && (pivRowIdx.length == r) &&
  (pivDiag.length == r) && (kerCols.length == k) && (kerColIdx.length == k) &&
  (kerDiag.length == k) && (r + k == 21) && (pivRowIdx.all fun idx => idx < codWords.length) &&
  ((List.finRange r).all fun j => let img := applySparseCols cols (pivCols[j.1]!)
    (assocLookup (tupCode5 (codWords[pivRowIdx[j.1]!]!)) img == pivDiag[j.1]!) &&
    ((List.finRange j.1).all fun i =>
      (assocLookup (tupCode5 (codWords[pivRowIdx[i.1]!]!)) img).isEmpty)) &&
  (kerCols.all fun kv => (applySparseCols cols kv).all fun p => p.2.isEmpty) &&
  ((List.finRange k).all fun j => let kv := kerCols[j.1]!
    (lookupCol (kerColIdx[j.1]!) kv == kerDiag[j.1]!) &&
    ((List.finRange j.1).all fun i => (lookupCol (kerColIdx[i.1]!) kv).isEmpty))
private lemma getElemBang_eq {α : Type*} [Inhabited α] (l : List α) {i : ℕ} (h : i < l.length) :
    l[i]! = l[i] := by simp [h]
private lemma finrank_ker_comp_linearEquiv {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (e : V₁ ≃ₗ[K] V₂) (f : V₂ →ₗ[K] V₃) :
    Module.finrank K (LinearMap.ker (f.comp e.toLinearMap)) =
      Module.finrank K (LinearMap.ker f) :=
  LinearEquiv.finrank_eq
    { toFun := fun x => ⟨e x.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun y => ⟨e.symm y.1, by simp [LinearMap.mem_ker.mp y.2]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul e _ _) }
private noncomputable def eDomOfWt2 (c : StructConst4 K) (hc : c.IsJacobi)
    (domWords : List (Fin 6 → Fin 15)) (hdl : domWords.length = 21)
    (hdomV : domWords.all (isValidAdjWt2 5) = true)
    (hdomMono : ((List.finRange 20).all fun i =>
      decide (tupCode6 (domWords[i.1]!) < tupCode6 (domWords[i.1 + 1]!))) = true) :
    Fin 21 ≃ SuperWord (tangentSuper c hc).deg 6 2 :=
  have hcard : Fintype.card (SuperWord (tangentSuper c hc).deg 6 2) = 21 := by
    rw [← spaceDim_eq_card]; exact (tangentSuper_spaceDim_wt2 c hc).2.2.2.2.2.2.1
  have hdom_all (j : Fin 21) : IsValidWord (tangentSuper c hc).deg domWords[j.1]! ∧
      ∑ r, (tangentSuper c hc).deg (domWords[j.1]! r) = 2 := by
    have hj : j.1 < domWords.length := hdl.symm ▸ j.2
    simpa only [tangentSuper_deg] using isValidAdjWt2_spec
      (List.all_eq_true.mp hdomV _ (getElemBang_eq domWords hj ▸ List.getElem_mem hj))
  have hsm : StrictMono (fun j : Fin 21 => tupCode6 domWords[j.1]!) :=
    Fin.strictMono_iff_lt_succ.mpr fun i =>
      of_decide_eq_true (List.all_eq_true.mp hdomMono i (List.mem_finRange _))
  let f : Fin 21 → SuperWord (tangentSuper c hc).deg 6 2 :=
    fun j => ⟨domWords[j.1]!, (hdom_all j).1, (hdom_all j).2⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ hab => hsm.injective (congrArg tupCode6 (congrArg Subtype.val hab)),
      by rw [Fintype.card_fin, hcard]⟩)
private def pivRowOfWt2 (c : StructConst4 K) (hc : c.IsJacobi)
    (codWords : List (Fin 5 → Fin 15)) (hcodV : codWords.all (isValidAdjWt2 4) = true)
    (idx : ℕ) (hidx : idx < codWords.length) : SuperWord (tangentSuper c hc).deg 5 2 :=
  have hv := isValidAdjWt2_spec (List.all_eq_true.mp hcodV _
    (getElemBang_eq codWords hidx ▸ List.getElem_mem hidx))
  ⟨codWords[idx]!, by rw [tangentSuper_deg]; exact hv.1, by simp only [tangentSuper_deg, hv.2]⟩
private lemma kerDim_and_betti_wt2_6_of_cert (c : StructConst4 K) (hc : c.IsJacobi)
    (x : Fin 4 → K) (bb : List (Fin 4 × Fin 4 × Fin 4 × Poly4))
    (hbb : ∀ p q r, c.basisBracket p q r = (bb.map fun t =>
      if t.1 = p ∧ t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 x t.2.2.2 else 0).sum)
    (r k : ℕ) (domWords : List (Fin 6 → Fin 15)) (codWords : List (Fin 5 → Fin 15))
    (hdomV : domWords.all (isValidAdjWt2 5) = true) (hdomMono : ((List.finRange 20).all fun i =>
      decide (tupCode6 (domWords[i.1]!) < tupCode6 (domWords[i.1 + 1]!))) = true)
    (hcodV : codWords.all (isValidAdjWt2 4) = true) (pivCols : List (List (Fin 21 × Poly4)))
    (pivRowIdx : List ℕ) (pivDiag : List Poly4) (kerCols : List (List (Fin 21 × Poly4)))
    (kerColIdx : List (Fin 21)) (kerDiag : List Poly4)
    (hcert : checkCertWt2 r k bb domWords codWords pivCols pivRowIdx pivDiag
      kerCols kerColIdx kerDiag = true)
    (hpivNZ : ∀ p ∈ pivDiag, evalPoly4 x p ≠ 0) (hkerNZ : ∀ p ∈ kerDiag, evalPoly4 x p ≠ 0) :
    kerDim (tangentSuper c hc) 6 2 = k ∧ betti (tangentSuper c hc) 6 2 = k := by
  unfold checkCertWt2 at hcert; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, _⟩, hprl⟩, hpdl⟩, hkl⟩, _⟩, hkdl⟩, hrk⟩, hpr_lt⟩, hpiv⟩,
    hkmem⟩, hker⟩
  let cols := domWords.map (bdyColFast bb)
  let eDom := eDomOfWt2 c hc domWords hdl hdomV hdomMono
  have hcols (j : Fin 21) : cols[j.1]! = bdyColFast bb (eDom j).1 := by
    have hj : j.1 < domWords.length := hdl.symm ▸ j.2
    rw [getElemBang_eq _ (by simp [cols, hj]), List.getElem_map, ← getElemBang_eq domWords hj]
    rfl
  let pivRows : Fin r → SuperWord (tangentSuper c hc).deg 5 2 := fun i =>
    have hi : i.1 < pivRowIdx.length := hprl.symm ▸ i.2
    pivRowOfWt2 c hc codWords hcodV (pivRowIdx[i.1]!)
      (getElemBang_eq pivRowIdx hi ▸ hpr_lt _ (List.getElem_mem hi))
  let φ := LinearEquiv.piCongrLeft' K (fun _ : Fin 21 => K) eDom
  let bdy := (boundary (tangentSuper c hc) 5 2).comp φ.toLinearMap
  have hbdy_eq (v : List (Fin 21 × Poly4)) :
      bdy (vecFin x v) = boundary (tangentSuper c hc) 5 2 (vecOfCol x eDom v) :=
    congrArg (boundary (tangentSuper c hc) 5 2) (piCongrLeft'_vecFin x eDom v)
  have hk_fin : Fintype.card (Fin 21) - r = k := by rw [Fintype.card_fin]; omega
  have hres := finrank_range_and_ker_of_triangular bdy r
    (fun j => vecFin x (pivCols[j.1]!)) pivRows
    (fun j => by
      have hjd : j.1 < pivDiag.length := hpdl.symm ▸ j.2
      rw [hbdy_eq, applySparseCols_correct c hc x bb hbb eDom cols hcols]
      change evalPoly4 x (assocLookup (tupCode5 codWords[pivRowIdx[j.1]!]!) _) ≠ 0
      rw [(hpiv j).1, getElemBang_eq pivDiag hjd]; exact hpivNZ _ (List.getElem_mem hjd))
    (fun i j hij => by
      rw [hbdy_eq, applySparseCols_correct c hc x bb hbb eDom cols hcols]
      exact evalPoly4_of_isEmpty x ((hpiv j).2 ⟨i.1, Fin.lt_def.mp hij⟩))
    (fun j => vecFin x (kerCols[j.1]!))
    (fun j => by
      have hjc : j.1 < kerCols.length := hkl.symm ▸ hk_fin ▸ j.2
      rw [hbdy_eq]; ext y; rw [applySparseCols_correct c hc x bb hbb eDom cols hcols,
        Pi.zero_apply, getElemBang_eq kerCols hjc]
      exact evalPoly4_assocLookup_zero_of_all x
        (List.all_eq_true.mpr (hkmem _ (List.getElem_mem hjc))) _)
    (fun j => kerColIdx[j.1]!)
    (fun j => by
      have hjd : j.1 < kerDiag.length := hkdl.symm ▸ hk_fin ▸ j.2
      rw [vecFin_apply, (hker ⟨j.1, hk_fin ▸ j.2⟩).1, getElemBang_eq kerDiag hjd]
      exact hkerNZ _ (List.getElem_mem hjd))
    (fun i j hij => by
      rw [vecFin_apply]
      exact evalPoly4_of_isEmpty x ((hker ⟨j.1, hk_fin ▸ j.2⟩).2 ⟨i.1, Fin.lt_def.mp hij⟩))
  have hk6 : kerDim (tangentSuper c hc) 6 2 = k := by
    rw [kerDim_succ, ← finrank_ker_comp_linearEquiv φ _]; exact hres.2.trans hk_fin
  have hsp := tangentSuper_spaceDim_wt2 c hc
  have hk7 : kerDim (tangentSuper c hc) 7 2 = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (boundary (tangentSuper c hc) 6 2)
    rw [← spaceDim_def, hsp.2.2.2.2.2.2.2] at hrn; rw [kerDim_succ]; omega
  exact ⟨hk6, by rw [betti_eq_sub_kerDim, hk6, hk7, hsp.2.2.2.2.2.2.2]; simp⟩

end Wt2SparseEngine

/-! ### Weight-`2`, Degree-`6` Separation of `Type 5` and `Type 6` -/

section Wt2Certificates

variable {K : Type*} [Field K]

private def mk5 (a b c d e : Fin 15) : Fin 5 → Fin 15
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e
private def mk6 (a b c d e f : Fin 15) : Fin 6 → Fin 15
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f
private def wt2List6 : List (Fin 6 → Fin 15) :=
  [mk6 0 1 2 2 3 7, mk6 0 1 2 3 4 7, mk6 0 1 2 3 5 7, mk6 0 1 2 3 7 8, mk6 0 1 2 3 7 9,
   mk6 0 1 2 3 7 11, mk6 0 1 3 4 4 7, mk6 0 1 3 4 5 7, mk6 0 1 3 4 7 8, mk6 0 1 3 4 7 9,
   mk6 0 1 3 4 7 11, mk6 0 1 3 5 5 7, mk6 0 1 3 5 7 8, mk6 0 1 3 5 7 9, mk6 0 1 3 5 7 11,
   mk6 0 1 3 7 8 8, mk6 0 1 3 7 8 9, mk6 0 1 3 7 8 11, mk6 0 1 3 7 9 9, mk6 0 1 3 7 9 11,
   mk6 0 1 3 7 11 11]
private def wt2List5 : List (Fin 5 → Fin 15) :=
  [mk5 0 1 2 2 3, mk5 0 1 2 2 7, mk5 0 1 2 3 4, mk5 0 1 2 3 5, mk5 0 1 2 3 8, mk5 0 1 2 3 9,
   mk5 0 1 2 3 11, mk5 0 1 2 4 7, mk5 0 1 2 5 7, mk5 0 1 2 7 8, mk5 0 1 2 7 9, mk5 0 1 2 7 11,
   mk5 0 1 3 4 4, mk5 0 1 3 4 5, mk5 0 1 3 4 8, mk5 0 1 3 4 9, mk5 0 1 3 4 11, mk5 0 1 3 5 5,
   mk5 0 1 3 5 8, mk5 0 1 3 5 9, mk5 0 1 3 5 11, mk5 0 1 3 6 7, mk5 0 1 3 7 10, mk5 0 1 3 7 12,
   mk5 0 1 3 7 13, mk5 0 1 3 8 8, mk5 0 1 3 8 9, mk5 0 1 3 8 11, mk5 0 1 3 9 9, mk5 0 1 3 9 11,
   mk5 0 1 3 11 11, mk5 0 1 4 4 7, mk5 0 1 4 5 7, mk5 0 1 4 7 8, mk5 0 1 4 7 9, mk5 0 1 4 7 11,
   mk5 0 1 5 5 7, mk5 0 1 5 7 8, mk5 0 1 5 7 9, mk5 0 1 5 7 11, mk5 0 1 7 8 8, mk5 0 1 7 8 9,
   mk5 0 1 7 8 11, mk5 0 1 7 9 9, mk5 0 1 7 9 11, mk5 0 1 7 11 11, mk5 0 2 2 3 7, mk5 0 2 3 4 7,
   mk5 0 2 3 5 7, mk5 0 2 3 7 8, mk5 0 2 3 7 9, mk5 0 2 3 7 11, mk5 0 3 4 4 7, mk5 0 3 4 5 7,
   mk5 0 3 4 7 8, mk5 0 3 4 7 9, mk5 0 3 4 7 11, mk5 0 3 5 5 7, mk5 0 3 5 7 8, mk5 0 3 5 7 9,
   mk5 0 3 5 7 11, mk5 0 3 7 8 8, mk5 0 3 7 8 9, mk5 0 3 7 8 11, mk5 0 3 7 9 9, mk5 0 3 7 9 11,
   mk5 0 3 7 11 11, mk5 1 2 2 3 7, mk5 1 2 3 4 7, mk5 1 2 3 5 7, mk5 1 2 3 7 8, mk5 1 2 3 7 9,
   mk5 1 2 3 7 11, mk5 1 3 4 4 7, mk5 1 3 4 5 7, mk5 1 3 4 7 8, mk5 1 3 4 7 9, mk5 1 3 4 7 11,
   mk5 1 3 5 5 7, mk5 1 3 5 7 8, mk5 1 3 5 7 9, mk5 1 3 5 7 11, mk5 1 3 7 8 8, mk5 1 3 7 8 9,
   mk5 1 3 7 8 11, mk5 1 3 7 9 9, mk5 1 3 7 9 11, mk5 1 3 7 11 11]
private def t5UpperBB : List (Fin 4 × Fin 4 × Fin 4 × Poly4) := [(0, 1, 2, pConst 1),
  (0, 2, 3, pConst 1), (0, 3, 0, [(-1, (1, 0, 1, 0))]), (0, 3, 1, [(1, (1, 0, 0, 0))]),
  (0, 3, 2, [(1, (0, 1, 0, 0))]), (1, 2, 3, [(1, (0, 0, 1, 0))]), (1, 3, 0, [(-1, (1, 0, 2, 0))]),
  (1, 3, 1, [(1, (1, 0, 1, 0))]), (1, 3, 2, [(1, (0, 1, 1, 0))])]
private def t5BB : List (Fin 4 × Fin 4 × Fin 4 × Poly4) := skewBBList t5UpperBB
private def t6UpperBB : List (Fin 4 × Fin 4 × Fin 4 × Poly4) :=
  [(0, 1, 2, pConst 1), (0, 2, 3, pConst 1), (0, 3, 2, [(1, (1, 0, 0, 0))]),
   (1, 2, 0, [(1, (0, 1, 0, 0))]), (1, 2, 1, [(1, (0, 0, 0, 1))]), (1, 2, 3, [(1, (0, 0, 1, 0))]),
   (1, 3, 2, [(1, (0, 0, 0, 1)), (1, (1, 0, 1, 0))]), (2, 3, 0, [(-1, (1, 1, 0, 0))]),
   (2, 3, 1, [(-1, (1, 0, 0, 1))]), (2, 3, 3, [(1, (0, 0, 0, 1))])]
private def t6BB : List (Fin 4 × Fin 4 × Fin 4 × Poly4) := skewBBList t6UpperBB
private def t5Ker0 : List (Fin 21 × Poly4) := [(5, pConst 1), (9, pConst (-1)), (12, pConst 1)]
private def t5PivCols : List (List (Fin 21 × Poly4)) := ([0,1,2,4,3,17,8,13,9,12,19,14,10,15,
  16,6,7,18,11,20] : List (Fin 21)).map (fun j => [(j, pConst 1)])
private def t5PivRows : List ℕ := [10,34,38,43,41,66,82,85,44,83,87,78,45,63,65,75,76,86,80,81]
private def t5DiagExp : List Poly4 := ([2,1,1,1,1,1,1,1,1,1,1] : List ℤ).map pConst ++
  [[(-1, (1, 0, 0, 0))]] ++ ([1,2,1,2,1,2,2] : List ℤ).map pConst ++ [[(-2, (1, 0, 0, 0))]]
private def t6Ker1 : List (Fin 21 × Poly4) :=
  [(0, [(1, (1, 0, 0, 2)), (1, (2, 0, 1, 1)), (1, (2, 1, 0, 0))]),
   (3, [(-2, (0, 0, 0, 2)), (-2, (1, 0, 1, 1)), (-2, (1, 1, 0, 0))]),
   (6, [(1, (0, 0, 0, 2)), (2, (1, 0, 1, 1)), (1, (2, 0, 2, 0))]),
   (7, [(-2, (1, 0, 0, 1)), (-2, (2, 0, 1, 0))]), (10, [(-2, (0, 0, 0, 1)), (-2, (1, 0, 1, 0))]),
   (11, [(1, (2, 0, 0, 0))]), (14, [(2, (1, 0, 0, 0))]),
   (15, [(-1, (0, 0, 1, 1)), (1, (0, 1, 0, 0)), (-1, (1, 0, 2, 0))]),
   (16, [(2, (0, 0, 0, 1)), (2, (1, 0, 1, 0))]), (18, [(-1, (1, 0, 0, 0))]), (20, pConst 1)]
private def t6P17 : List (Fin 21 × Poly4) :=
  [(14, pConst 2), (10, [(-2, (0, 0, 1, 0))]), (15, [(-1, (0, 0, 2, 0))]),
   (16, [(2, (0, 0, 1, 0))]), (3, [(-2, (0, 0, 1, 1)), (-2, (0, 1, 0, 0))]),
   (0, [(1, (1, 0, 1, 1)), (1, (1, 1, 0, 0))]),
   (6, [(1, (0, 0, 1, 1)), (1, (0, 1, 0, 0)), (1, (1, 0, 2, 0))])]
private def t6P18 : List (Fin 21 × Poly4) := [(18, pConst 1), (11, [(-1, (1, 0, 0, 0))]),
  (7, [(2, (1, 0, 1, 0))])] ++ t6P17.map fun jp => (jp.1, jp.2.map fun cm => (-cm.1, cm.2))
private def t6PivCols : List (List (Fin 21 × Poly4)) := ([4, 17, 8, 1, 2, 9, 12, 13, 19, 7, 10, 0,
  15] : List (Fin 21)).map (fun j => [(j, pConst 1)]) ++
  [[(11, pConst 1), (7, [(-2, (0, 0, 1, 0))])], [(16, pConst 1)],
   [(3, pConst 2), (0, [(-1, (1, 0, 0, 0))])], [(6, pConst 1)], t6P17, t6P18]
private def t6PivRows (last : ℕ) : List ℕ :=
  [43, 66, 56, 70, 71, 77, 83, 85, 87, 39, 45, 68, 63, 80, 65, 51, 75, 86, last]
private def t6DiagPrefix := ([1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,2,2] : List ℤ).map pConst
private def t6DiagExp (last : Poly4) : List Poly4 := t6DiagPrefix ++ [last]
private lemma wt2List6_valid : wt2List6.all (isValidAdjWt2 5) = true := by decide +kernel
private lemma wt2List6_mono : ((List.finRange 20).all fun i =>
    decide (tupCode6 (wt2List6[i.1]!) < tupCode6 (wt2List6[i.1 + 1]!))) = true := by
  decide +kernel
private lemma wt2List5_valid : wt2List5.all (isValidAdjWt2 4) = true := by decide +kernel
private lemma t5_cert_ok : checkCertWt2 20 1 t5BB wt2List6 wt2List5 t5PivCols t5PivRows
    t5DiagExp [t5Ker0] [5] [pConst 1] = true := by decide +kernel
private lemma t6_certA_ok : checkCertWt2 19 2 t6BB wt2List6 wt2List5 t6PivCols (t6PivRows 23)
    (t6DiagExp [(6, (0, 1, 0, 0))]) [t5Ker0, t6Ker1] [5, 20] [pConst 1, pConst 1] = true := by
  decide +kernel
private lemma t6_certB_ok : checkCertWt2 19 2 t6BB wt2List6 wt2List5 t6PivCols (t6PivRows 24)
    (t6DiagExp [(6, (0, 0, 0, 1))]) [t5Ker0, t6Ker1] [5, 20] [pConst 1, pConst 1] = true := by
  decide +kernel
private lemma t5Diag_ok : t5DiagExp.all (fun p => p == pConst 1 || p == pConst 2 ||
    p == [(-1, (1, 0, 0, 0))] || p == [(-2, (1, 0, 0, 0))]) = true := by decide
private lemma t6DiagPrefix_ok :
    t6DiagPrefix.all (fun p => p == pConst 1 || p == pConst 2) = true := by decide
private lemma t5BB_ok (c142 c143 c234 : K) (p q r : Fin 4) :
    (type5Struct c142 c143 c234).basisBracket p q r = (t5BB.map fun t => if t.1 = p ∧
      t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 ![c142, c143, c234, 0] t.2.2.2 else 0).sum := by
  refine skewBBList_ok _ _ _ (by decide) (fun p q hpq r => ?_) p q r
  fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | (fin_cases r <;>
    simp [StructConst4.bracket_apply, stdVec_apply, t5UpperBB, pConst, evalPoly4, evalMon4])
private lemma t6BB_ok (c143 c231 c234 c344 : K) (p q r : Fin 4) :
    (type6Struct c143 c231 c234 c344).basisBracket p q r = (t6BB.map fun t => if t.1 = p ∧
      t.2.1 = q ∧ t.2.2.1 = r then evalPoly4 ![c143, c231, c234, c344] t.2.2.2 else 0).sum := by
  refine skewBBList_ok _ _ _ (by decide) (fun p q hpq r => ?_) p q r
  (fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | (fin_cases r <;>
    simp [StructConst4.bracket_apply, stdVec_apply, t6UpperBB, pConst, evalPoly4, evalMon4]))
  ring

/-- Table 1, Weight `2`, degree `6`, Type 5 (`engel-like-w3.tex:626-628`): over any field `K`
with `2 ≠ 0`, for every `Type 5` with `c142 ≠ 0`, `kerDim 6 2 = 1` and `betti 6 2 = 1`. -/
theorem tangentSuper_wt2_m6_type5 (c142 c143 c234 : K) (h2 : (2 : K) ≠ 0) (hc142 : c142 ≠ 0) :
    let S := tangentSuper (type5Struct c142 c143 c234) (type5_isJacobi c142 c143 c234)
    kerDim S 6 2 = 1 ∧ betti S 6 2 = 1 := by
  dsimp only
  refine kerDim_and_betti_wt2_6_of_cert _ (type5_isJacobi c142 c143 c234)
    ![c142, c143, c234, 0] t5BB (t5BB_ok c142 c143 c234) 20 1 wt2List6 wt2List5
    wt2List6_valid wt2List6_mono wt2List5_valid t5PivCols t5PivRows t5DiagExp
    [t5Ker0] [5] [pConst 1] t5_cert_ok (fun p hp => ?_) (fun p hp => ?_)
  · have h := List.all_eq_true.mp t5Diag_ok p hp
    simp only [Bool.or_eq_true, beq_iff_eq] at h; rcases h with ((rfl | rfl) | rfl) | rfl <;>
      simp [pConst, evalPoly4, evalMon4, h2, hc142]
  · simp only [List.mem_singleton] at hp; subst hp; simp [pConst, evalPoly4, evalMon4]

/-- Table 1, Weight `2`, degree `6`, Type 6 (`engel-like-w3.tex:657-659`): over any field `K`
with `2 ≠ 0` and `3 ≠ 0`, for every `Type 6` with `c231 ≠ 0 ∨ c344 ≠ 0`,
`kerDim 6 2 = 2` and `betti 6 2 = 2`. -/
theorem tangentSuper_wt2_m6_type6 (c143 c231 c234 c344 : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h : c231 ≠ 0 ∨ c344 ≠ 0) :
    let S := tangentSuper (type6Struct c143 c231 c234 c344) (type6_isJacobi c143 c231 c234 c344)
    kerDim S 6 2 = 2 ∧ betti S 6 2 = 2 := by
  dsimp only
  have h6 : (6 : K) ≠ 0 := by rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  let S := tangentSuper (type6Struct c143 c231 c234 c344) (type6_isJacobi c143 c231 c234 c344)
  have hgo (lastRow : ℕ) (lastDiag : Poly4)
      (hok : checkCertWt2 19 2 t6BB wt2List6 wt2List5 t6PivCols (t6PivRows lastRow)
        (t6DiagExp lastDiag) [t5Ker0, t6Ker1] [5, 20] [pConst 1, pConst 1] = true)
      (hlast : evalPoly4 ![c143, c231, c234, c344] lastDiag ≠ 0) :
      kerDim S 6 2 = 2 ∧ betti S 6 2 = 2 := by
    refine kerDim_and_betti_wt2_6_of_cert _ (type6_isJacobi c143 c231 c234 c344)
      ![c143, c231, c234, c344] t6BB (t6BB_ok c143 c231 c234 c344) 19 2 wt2List6 wt2List5
      wt2List6_valid wt2List6_mono wt2List5_valid t6PivCols (t6PivRows lastRow)
      (t6DiagExp lastDiag) [t5Ker0, t6Ker1] [5, 20] [pConst 1, pConst 1] hok
      (fun p hp => ?_) (fun p hp => ?_)
    · simp only [t6DiagExp, List.mem_append, List.mem_singleton] at hp; rcases hp with hp | rfl
      · have h' := List.all_eq_true.mp t6DiagPrefix_ok p hp
        simp only [Bool.or_eq_true, beq_iff_eq] at h'
        rcases h' with rfl | rfl <;> simp [pConst, evalPoly4, evalMon4, h2]
      · exact hlast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [pConst, evalPoly4, evalMon4]
  rcases h with hc231 | hc344
  · exact hgo 23 [(6, (0, 1, 0, 0))] t6_certA_ok
      (by simpa [evalPoly4, evalMon4] using mul_ne_zero h6 hc231)
  · exact hgo 24 [(6, (0, 0, 0, 1))] t6_certB_ok
      (by simpa [evalPoly4, evalMon4] using mul_ne_zero h6 hc344)

end Wt2Certificates

/-! ### Proposition 2.1: Classification into Four Non-Isomorphic Classes via Betti Numbers -/

section Proposition21

variable {K : Type*} [Field K]

private lemma lieNe {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi} {hc₂ : c₂.IsJacobi}
    (h2 : (2 : K) ≠ 0) (m : ℕ) (w : ℤ)
    (hne : betti (tangentSuper c₁ hc₁) m w ≠ betti (tangentSuper c₂ hc₂) m w) :
    IsEmpty (Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) := ⟨fun e => hne (tangentSuper_betti_eq e h2 m w)⟩

/-- Proposition 2.1 (`engel-like-w3.tex:812-823`, correcting the printed `Type(4)` typo on line
815 to `Type(5)`): over any field `K` with `2 ≠ 0` and `3 ≠ 0`, the tangent superalgebra Betti
numbers at `(m, w) ∈ {(1, 0), (4, 0), (6, 2)}` partition the six generic Engel-like families into
four mutually non-isomorphic classes `{Type 1}`, `{Type 2, Type 3, Type 4}`, `{Type 5}`,
`{Type 6}`. -/
theorem proposition_2_1 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a143 a144 a234 a244 : K) (ha1 : a144 ≠ 0 ∨ a144 * a234 - 2 * a244 ≠ 0)
    (ha2 : a143 ≠ 0 ∨ a144 * a234 - a244 ≠ 0)
    (b143 b144 b234 b244 : K) (hb144 : b144 ≠ 0) (hbD : b144 ^ 2 + 4 * b143 ≠ 0)
    (hbA : b144 * b234 - b244 ≠ 0) (hbD' : b144 ^ 2 - 4 * b143 ≠ 0)
    (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) (hc142 : c142 ≠ 0) (hcG : c142 + c143 * c144 ≠ 0)
    (d231 d234 d244 : K) (hd231 : d231 ≠ 0) (hd244 : d244 ≠ 0) (hdG : d231 + 2 * d244 ^ 2 ≠ 0)
    (e142 e143 e234 : K) (he142 : e142 ≠ 0)
    (f143 f231 f234 f344 : K) (hf : f231 ≠ 0 ∨ f344 ≠ 0) :
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type2Lie b143 b144 b234 b244 h2 hb144) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type3Lie c142 c143 c144 c244 hc144) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type4Lie d231 d234 d244) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type2Lie b143 b144 b234 b244 h2 hb144 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type2Lie b143 b144 b234 b244 h2 hb144 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type4Lie d231 d234 d244 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type4Lie d231 d234 d244 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type5Lie e142 e143 e234 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) := by
  have h1 := tangentSuper_wt0_type1 a143 a144 a234 a244 ha1 ha2
  have h2t := tangentSuper_wt0_type2 b143 b144 b234 b244 h2 hb144 hbD hbA hbD'
  have h3t := tangentSuper_wt0_type3 c142 c143 c144 c244 hc144 hc142 hcG
  have h4t := tangentSuper_wt0_type4 d231 d234 d244 h2 hd231 hd244 hdG
  have h5t := tangentSuper_wt0_type5 e142 e143 e234 he142
  have h6t := tangentSuper_wt0_type6 f143 f231 f234 f344 hf
  have h5w2 := tangentSuper_wt2_m6_type5 e142 e143 e234 h2 he142
  have h6w2 := tangentSuper_wt2_m6_type6 f143 f231 f234 f344 h2 h3 hf
  exact ⟨lieNe h2 1 0 (by omega), lieNe h2 1 0 (by omega), lieNe h2 1 0 (by omega),
    lieNe h2 1 0 (by omega), lieNe h2 1 0 (by omega), lieNe h2 4 0 (by omega),
    lieNe h2 4 0 (by omega), lieNe h2 4 0 (by omega), lieNe h2 4 0 (by omega),
    lieNe h2 4 0 (by omega), lieNe h2 4 0 (by omega), lieNe h2 6 2 (by omega)⟩

/-- Non-vacuity witness for `proposition_2_1`: concrete rational parameters for all six families
simultaneously satisfying every generic hypothesis of Proposition 2.1. -/
theorem proposition_2_1_nonvacuity :
    IsEmpty (Type1Lie (1 : ℚ) 1 1 1 ≃ₗ⁅ℚ⁆ Type2Lie (1 : ℚ) 1 2 1 (by norm_num) one_ne_zero) ∧
    IsEmpty (Type1Lie (1 : ℚ) 1 1 1 ≃ₗ⁅ℚ⁆ Type3Lie (1 : ℚ) 1 1 1 one_ne_zero) ∧
    IsEmpty (Type1Lie (1 : ℚ) 1 1 1 ≃ₗ⁅ℚ⁆ Type4Lie (1 : ℚ) 1 1) ∧
    IsEmpty (Type1Lie (1 : ℚ) 1 1 1 ≃ₗ⁅ℚ⁆ Type5Lie (1 : ℚ) 1 1) ∧
    IsEmpty (Type1Lie (1 : ℚ) 1 1 1 ≃ₗ⁅ℚ⁆ Type6Lie (1 : ℚ) 1 1 1) ∧
    IsEmpty (Type2Lie (1 : ℚ) 1 2 1 (by norm_num) one_ne_zero ≃ₗ⁅ℚ⁆ Type5Lie (1 : ℚ) 1 1) ∧
    IsEmpty (Type2Lie (1 : ℚ) 1 2 1 (by norm_num) one_ne_zero ≃ₗ⁅ℚ⁆ Type6Lie (1 : ℚ) 1 1 1) ∧
    IsEmpty (Type3Lie (1 : ℚ) 1 1 1 one_ne_zero ≃ₗ⁅ℚ⁆ Type5Lie (1 : ℚ) 1 1) ∧
    IsEmpty (Type3Lie (1 : ℚ) 1 1 1 one_ne_zero ≃ₗ⁅ℚ⁆ Type6Lie (1 : ℚ) 1 1 1) ∧
    IsEmpty (Type4Lie (1 : ℚ) 1 1 ≃ₗ⁅ℚ⁆ Type5Lie (1 : ℚ) 1 1) ∧
    IsEmpty (Type4Lie (1 : ℚ) 1 1 ≃ₗ⁅ℚ⁆ Type6Lie (1 : ℚ) 1 1 1) ∧
    IsEmpty (Type5Lie (1 : ℚ) 1 1 ≃ₗ⁅ℚ⁆ Type6Lie (1 : ℚ) 1 1 1) :=
  proposition_2_1 (by norm_num) (by norm_num) 1 1 1 1 (Or.inl one_ne_zero) (Or.inl one_ne_zero)
    1 1 2 1 one_ne_zero (by norm_num) (by norm_num) (by norm_num) 1 1 1 1 one_ne_zero one_ne_zero
    (by norm_num) 1 1 1 one_ne_zero one_ne_zero (by norm_num) 1 1 1 one_ne_zero 1 1 1 1
    (Or.inl one_ne_zero)

end Proposition21

end Papers.arxiv_2212_14495
