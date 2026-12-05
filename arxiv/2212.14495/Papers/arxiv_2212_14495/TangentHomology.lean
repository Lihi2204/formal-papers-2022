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

public import Papers.arxiv_2212_14495.TangentSuper
public import Papers.arxiv_2212_14495.IsomorphismClassification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tangent Superalgebra Homology (Weight `0`), Table 1, and Remark 2.1

Formalizes the weight-`0` tangent superalgebra homology and Remark 2.1 of Section 2
(`engel-like-w3.tex:424-665, 826-841`) for `tangentSuper c hc` on `⊕_{ℓ=1}^4 Λ^ℓ g`:
1. Weight-`0` Euler characteristic (`tangentSuper_euler_wt0`).
2. Computable integer boundary tensor (`bdZ`) and exact symbolic `wt = 0` Table 1 cycle and Betti
   dimensions for all six families (`tangentSuper_wt0_type1` .. `tangentSuper_wt0_type6`, with
   Type 2 derived functorially from Type 4 via `type2_iso_type4`).
3. Remark 2.1 (`remark_2_1_linear_system`, `type1_wt0_degenerate_jump`): kernel-dimension jumps at
   nongeneric parameter specializations.

Weight-`2` separation of `Type 5` vs. `Type 6` and Proposition 2.1 are formalized in
`Papers/arxiv_2212_14495/TangentHomologyWt2.lean`. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

section EulerWt0

variable {K : Type*} [Field K]

/-- Weight-`0` Euler characteristic of `tangentSuper c hc` vanishes (`engel-like-w3.tex:438`):
`∑_{m=0}^4 (-1)^m b_{m,0} = 1 - 4 + 6 - 4 + 1 = 0`. -/
theorem tangentSuper_euler_wt0 (c : StructConst4 K) (hc : c.IsJacobi) (h2 : (2 : K) ≠ 0) :
    ∑ m ∈ Finset.range 5, ((-1 : ℤ) ^ m) * (betti (tangentSuper c hc) m 0 : ℤ) = 0 := by
  have hsp := tangentSuper_spaceDim_wt0 c hc
  rw [euler_eq_alternating_spaceDim (tangentSuper c hc) h2 0 4 hsp.2.2.2.2.2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hsp.1, hsp.2.1, hsp.2.2.1,
    hsp.2.2.2.1, hsp.2.2.2.2.1]
  norm_num

end EulerWt0

/-! ### Computable Integer Boundary Engine for `tangentSuper` -/

section ComputableBoundary

variable {K : Type*} [Field K]

private lemma sum4_swap {A B C D M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid M] (f : A → B → C → D → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
private def scCoord (c : StructConst4 K) (e : Fin 6) (r : Fin 4) : K :=
  match e.1 with
  | 0 => c.c12 r | 1 => c.c13 r | 2 => c.c14 r | 3 => c.c23 r | 4 => c.c24 r | _ => c.c34 r
private def pairOfFin6 (e : Fin 6) : Fin 4 × Fin 4 :=
  match e.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)
private def schoutenTermZ (I J L : Fin 16) (a b r : Fin 4) : ℤ :=
  let sI := extInteriorSign a I; let sJ := extInteriorSign b J
  if sI = 0 ∨ sJ = 0 then 0 else
    let rI := extInteriorRem a I; let rJ := extInteriorRem b J; let wIJ := extWedgeSign rI rJ
    if wIJ = 0 then 0 else
      let uIJ := extWedgeUnion rI rJ; let wR := extWedgeSign (extSingleton r) uIJ
      if wR = 0 ∨ L ≠ extWedgeUnion (extSingleton r) uIJ then 0 else sI * sJ * wIJ * wR
private def schoutenZ (I J L : Fin 16) (e : Fin 6) (r : Fin 4) : ℤ :=
  let pq := pairOfFin6 e; schoutenTermZ I J L pq.1 pq.2 r - schoutenTermZ I J L pq.2 pq.1 r
private lemma extMul_extVec_single_apply (v : Fin 4 → K) (A B L : Fin 16) :
    extMul (extVec v) (extMul (Pi.single A 1) (Pi.single B 1)) L =
      ∑ r : Fin 4, v r * (if L = extWedgeUnion (extSingleton r) (extWedgeUnion A B) then
        ((extWedgeSign A B * extWedgeSign (extSingleton r) (extWedgeUnion A B) : ℤ) : K)
        else 0) := by
  rw [extVec_def, extMul_single, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, extMul_single,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  split_ifs <;> first | (simp only [Int.cast_mul, mul_one]; ring) | simp
private lemma schoutenBasis_eq_sum (c : StructConst4 K) (I J L : Fin 16) :
    schoutenBasis c I J L =
      ∑ e : Fin 6, ∑ r : Fin 4, (schoutenZ I J L e r : K) * scCoord c e r := by
  rw [schoutenBasis_def, Finset.sum_apply]
  have hterm : ∀ p q : Fin 4,
      (((extInteriorSign p I * extInteriorSign q J : ℤ) : K) •
        extMul (extVec (c.basisBracket p q))
          (extMul (Pi.single (extInteriorRem p I) 1) (Pi.single (extInteriorRem q J) 1))) L =
      ∑ r : Fin 4, (schoutenTermZ I J L p q r : K) * c.basisBracket p q r := fun p q => by
    rw [Pi.smul_apply, smul_eq_mul, extMul_extVec_single_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_; unfold schoutenTermZ
    by_cases h1 : extInteriorSign p I = 0 ∨ extInteriorSign q J = 0
    · rcases h1 with h | h <;> simp [h]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : extWedgeSign (extInteriorRem p I) (extInteriorRem q J) = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : extWedgeSign (extSingleton r)
            (extWedgeUnion (extInteriorRem p I) (extInteriorRem q J)) = 0 ∨
            L ≠ extWedgeUnion (extSingleton r)
              (extWedgeUnion (extInteriorRem p I) (extInteriorRem q J))
        · rcases h3 with h | h <;> simp [h]
        · have h3' := h3; push Not at h3'
          rw [ite_eq_right_iff.mpr (fun h => (h3 h).elim),
            ite_eq_left_iff.mpr (fun h => (h h3'.2).elim)]; simp only [Int.cast_mul]; ring
  simp_rw [Finset.sum_apply, hterm]
  rw [show (∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        (schoutenTermZ I J L p q r : K) * c.basisBracket p q r) =
      ∑ r : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        (schoutenTermZ I J L p q r : K) * c.basisBracket p q r from
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, schoutenZ, pairOfFin6, scCoord,
    ← StructConst4.bracket_stdVec, StructConst4.bracket_apply, stdVec_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
    show (5 : Fin 6).1 = 5 from rfl, Int.cast_sub, sub_self, mul_zero, zero_mul, one_mul,
    zero_add, add_zero, zero_sub]; ring
private def findMismatch {n m : ℕ} (rem : Fin m → Fin n) (y : Fin (m + 1) → Fin n) : Fin (m + 1) :=
  go 0 (Nat.zero_le m)
where
  go (i : ℕ) (hi : i ≤ m) : Fin (m + 1) :=
    if hlt : i < m then
      if rem ⟨i, hlt⟩ = y ⟨i, Nat.lt_succ_of_lt hlt⟩ then go (i + 1) hlt
      else ⟨i, Nat.lt_succ_of_lt hlt⟩
    else ⟨m, Nat.lt_succ_self m⟩
private lemma findMismatch_spec {n m : ℕ} (rem : Fin m → Fin n) (y : Fin (m + 1) → Fin n) :
    let q := findMismatch rem y
    (∀ j : Fin m, j.1 < q.1 → rem j = y j.castSucc) ∧ (∀ hq : q.1 < m, rem ⟨q.1, hq⟩ ≠ y q) := by
  suffices h : ∀ (i : ℕ) (hi : i ≤ m), (∀ j : Fin m, j.1 < i → rem j = y j.castSucc) →
      let q := findMismatch.go rem y i hi
      (∀ j : Fin m, j.1 < q.1 → rem j = y j.castSucc) ∧ (∀ hq : q.1 < m, rem ⟨q.1, hq⟩ ≠ y q) from
    h 0 (Nat.zero_le m) (fun _ h => (Nat.not_lt_zero _ h).elim)
  intro i hi hprev; induction k : m - i generalizing i with
  | zero =>
    have him : i = m := by omega
    subst him; simp only [findMismatch.go, lt_irrefl, ↓reduceDIte]; exact ⟨hprev, fun h => h.elim⟩
  | succ k ih =>
    have hlt : i < m := by omega
    unfold findMismatch.go; simp only [hlt, ↓reduceDIte]; split_ifs with heq
    · exact ih (i + 1) hlt (fun j hj => by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
        · exact hprev j hjlt
        · have : j = ⟨i, hlt⟩ := Fin.ext hjeq; subst this; exact heq) (by omega)
    · exact ⟨hprev, fun _ => heq⟩
private def shiftLeftPerm {m : ℕ} (pos : Fin (m + 1)) (r : ℕ) (hr : r ≤ pos.1) :
    Equiv.Perm (Fin (m + 1)) where
  toFun i := if h1 : i.1 = pos.1 - r then pos
    else if h2 : pos.1 - r < i.1 ∧ i.1 ≤ pos.1 then ⟨i.1 - 1, by omega⟩ else i
  invFun j := if h1 : j.1 = pos.1 then ⟨pos.1 - r, by omega⟩
    else if h2 : pos.1 - r ≤ j.1 ∧ j.1 < pos.1 then ⟨j.1 + 1, by omega⟩ else j
  left_inv i := by
    ext; dsimp only
    by_cases h1 : i.1 = pos.1 - r
    · simp [h1]
    · by_cases h2 : pos.1 - r < i.1 ∧ i.1 ≤ pos.1
      · simp only [h1, h2.1, h2.2, and_self, ↓reduceDIte]; split_ifs <;> dsimp only at * <;> omega
      · simp only [h1, h2, ↓reduceDIte]; split_ifs <;> dsimp only at * <;> omega
  right_inv j := by
    ext; dsimp only
    by_cases h1 : j.1 = pos.1
    · simp [h1]
    · by_cases h2 : pos.1 - r ≤ j.1 ∧ j.1 < pos.1
      · simp only [h1, h2.1, h2.2, and_self, ↓reduceDIte]
        split_ifs <;> (try dsimp only at *) <;> omega
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> (try dsimp only at *) <;> omega
private lemma shiftLeftPerm_zero {m : ℕ} (pos : Fin (m + 1)) :
    shiftLeftPerm pos 0 (Nat.zero_le _) = 1 := by
  ext i; change (shiftLeftPerm pos 0 (Nat.zero_le _) i).1 = i.1
  dsimp only [shiftLeftPerm, Equiv.coe_fn_mk]; split_ifs <;> (try dsimp only) <;> omega
private lemma shiftLeftPerm_succ {m : ℕ} (pos : Fin (m + 1)) (r : ℕ) (hr : r + 1 ≤ pos.1) :
    shiftLeftPerm pos (r + 1) hr = shiftLeftPerm pos r (by omega) *
      Equiv.swap ⟨pos.1 - (r + 1), by omega⟩ ⟨pos.1 - (r + 1) + 1, by omega⟩ := by
  ext i; let a : Fin (m + 1) := ⟨pos.1 - (r + 1), by omega⟩
  let b : Fin (m + 1) := ⟨pos.1 - (r + 1) + 1, by omega⟩
  change (shiftLeftPerm pos (r + 1) hr i).1 = (shiftLeftPerm pos r (by omega) (Equiv.swap a b i)).1
  by_cases hia : i = a
  · subst hia; rw [Equiv.swap_apply_left]; dsimp only [shiftLeftPerm, Equiv.coe_fn_mk, a, b]
    split_ifs <;> dsimp only <;> omega
  · by_cases hib : i = b
    · subst hib; rw [Equiv.swap_apply_right]; dsimp only [shiftLeftPerm, Equiv.coe_fn_mk, a, b]
      split_ifs <;> dsimp only <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
      have : i.1 ≠ pos.1 - (r + 1) := fun h => hia (Fin.ext h)
      have : i.1 ≠ pos.1 - (r + 1) + 1 := fun h => hib (Fin.ext h)
      dsimp only [shiftLeftPerm, Equiv.coe_fn_mk]; split_ifs <;> (try dsimp only) <;> omega
private lemma shiftLeftPerm_full_zero {m : ℕ} (pos : Fin (m + 1)) :
    shiftLeftPerm pos pos.1 le_rfl 0 = pos := by
  ext; dsimp only [shiftLeftPerm, Equiv.coe_fn_mk]
  simp only [Fin.val_zero, Nat.sub_self, ↓reduceDIte]
private lemma shiftLeftPerm_full_succ {m : ℕ} (pos : Fin (m + 1)) (i : Fin m) :
    shiftLeftPerm pos pos.1 le_rfl i.succ = pos.succAbove i := by
  ext; dsimp only [shiftLeftPerm, Equiv.coe_fn_mk, Fin.succAbove]
  split_ifs <;> (try dsimp only at *) <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
private lemma foldl_int_add {α : Type*} (l : List α) (f : α → ℤ) (a : ℤ) :
    l.foldl (fun acc x => Int.add acc (f x)) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    exact Int.add_assoc _ _ _
private lemma foldl_int_mul {α : Type*} (l : List α) (f : α → ℤ) (a : ℤ) :
    l.foldl (fun acc x => Int.mul acc (f x)) a = a * (l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    exact Int.mul_assoc _ _ _
private def insSignZ {n m : ℕ} (deg : Fin n → ℤ) (y : Fin (m + 1) →
    Fin n) (pos : Fin (m + 1)) : ℤ :=
  (List.finRange (m + 1)).foldl (fun acc b =>
    Int.mul acc (if b.1 < pos.1 then chainSwapSign (deg (y b)) (deg (y pos)) else 1)) 1
private lemma insSignZ_eq_prod {n m : ℕ} (deg : Fin n → ℤ) (y : Fin (m + 1) → Fin n)
    (pos : Fin (m + 1)) : insSignZ deg y pos =
      ∏ b : Fin (m + 1), if b.1 < pos.1 then chainSwapSign (deg (y b)) (deg (y pos)) else 1 := by
  rw [insSignZ, foldl_int_mul, one_mul, ← Fin.prod_univ_def]
private lemma wordEval_comp_shiftLeft_full {n m : ℕ} {w : ℤ} (S : ZGradedLieSuper K n)
    (y : SuperWord S.deg (m + 1) w) (pos : Fin (m + 1)) :
    wordEval S (y.1 ∘ shiftLeftPerm pos pos.1 le_rfl)
        ((Equiv.sum_comp (shiftLeftPerm pos pos.1 le_rfl) (fun t => S.deg (y.1 t))).trans y.2.2) =
      insSignZ S.deg y.1 pos • Pi.single y 1 := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ pos.1),
      wordEval S (y.1 ∘ shiftLeftPerm pos r hr)
          ((Equiv.sum_comp (shiftLeftPerm pos r hr) (fun t => S.deg (y.1 t))).trans y.2.2) =
        (∏ b : Fin (m + 1), if pos.1 - r ≤ b.1 ∧ b.1 < pos.1 then
          chainSwapSign (S.deg (y.1 b)) (S.deg (y.1 pos)) else 1) • Pi.single y 1 by
    simpa [insSignZ_eq_prod] using h pos.1 le_rfl
  intro r; induction r with
  | zero =>
    intro hr; rw [Finset.prod_eq_one fun _ _ => by simp, one_smul]
    exact (show ∀ (u : Fin (m + 1) → Fin n) (hu : ∑ t, S.deg (u t) = w), u = y.1 →
      wordEval S u hu = Pi.single y 1 from fun _ _ h => h ▸ wordEval_superWord S y)
      _ _ (by rw [shiftLeftPerm_zero]; rfl)
  | succ r ih =>
    intro hr; have hr' : r ≤ pos.1 := by omega
    let a : Fin (m + 1) := ⟨pos.1 - (r + 1), by omega⟩
    let b : Fin (m + 1) := ⟨pos.1 - (r + 1) + 1, by omega⟩
    have hwe : ∀ (u : Fin (m + 1) → Fin n) (hu : ∑ t, S.deg (u t) = w),
        u = (y.1 ∘ shiftLeftPerm pos r hr') ∘ Equiv.swap a b →
        wordEval S u hu = chainSwapSign (S.deg ((y.1 ∘ shiftLeftPerm pos r hr') a))
          (S.deg ((y.1 ∘ shiftLeftPerm pos r hr') b)) • wordEval S (y.1 ∘ shiftLeftPerm pos r hr')
            ((Equiv.sum_comp (shiftLeftPerm pos r hr') (fun t => S.deg (y.1 t))).trans y.2.2) := by
      rintro _ _ rfl
      exact wordEval_comp_adjSwap S (y.1 ∘ shiftLeftPerm pos r hr') a (by dsimp [a]; omega) _
    rw [hwe _ _ (by rw [shiftLeftPerm_succ pos r hr]; rfl), ih hr', smul_smul]
    have ha : (y.1 ∘ shiftLeftPerm pos r hr') a = y.1 a := congrArg y.1 (Fin.ext (by
      dsimp only [shiftLeftPerm, Equiv.coe_fn_mk, a]; split_ifs <;> (try dsimp only) <;> omega))
    have hb : (y.1 ∘ shiftLeftPerm pos r hr') b = y.1 pos := congrArg y.1 (Fin.ext (by
      dsimp only [shiftLeftPerm, Equiv.coe_fn_mk, b]; split_ifs <;> dsimp only <;> omega))
    rw [ha, hb]; congr 1
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    rw [ite_eq_left_iff.mpr (fun h => (h ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩).elim)]
    congr 1; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    rw [ite_eq_right_iff.mpr (fun h => by dsimp [a] at h; omega), one_mul]
    refine Finset.prod_congr rfl fun t ht => ?_
    have : t.1 ≠ pos.1 - (r + 1) := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    exact if_congr (by omega) rfl rfl
private lemma wordEval_eq_zero_of_no_perm {n m : ℕ} {w : ℤ} (S : ZGradedLieSuper K n)
    (t : Fin m → Fin n) (hw : ∑ r, S.deg (t r) = w) (y : SuperWord S.deg m w)
    (hno : ∀ σ : Equiv.Perm (Fin m), y.1 ∘ σ ≠ t) : wordEval S t hw y = 0 := by
  by_cases hrep : HasEvenRepeat S.deg t
  · rw [wordEval_eq_zero_of_hasEvenRepeat S hw hrep]; rfl
  · have hvalid : IsValidWord S.deg (t ∘ Tuple.sort t) :=
      ⟨fun _ _ hab => Tuple.monotone_sort t (le_of_lt hab), fun a b hab heq => by
        by_contra hne
        have h1 : shiftParity (S.deg ((t ∘ Tuple.sort t) a)) = 1 := by
          have := shiftParity_lt_two (S.deg ((t ∘ Tuple.sort t) a)); omega
        rcases lt_or_gt_of_ne ((Tuple.sort t).injective.ne hab.ne) with hlt | hlt
        · exact hrep ⟨Tuple.sort t a, Tuple.sort t b, hlt, heq, h1⟩
        · exact hrep ⟨Tuple.sort t b, Tuple.sort t a, hlt, heq.symm, by
            change shiftParity (S.deg ((t ∘ Tuple.sort t) b)) = 1; rw [← heq]; exact h1⟩⟩
    let v : SuperWord S.deg m w :=
      ⟨t ∘ Tuple.sort t, hvalid, (Equiv.sum_comp (Tuple.sort t) _).trans hw⟩
    have hv_eq : v.1 ∘ (Tuple.sort t).symm = t := funext fun r => by simp [v]
    have hwe : ∀ (u : Fin m → Fin n) (hu : ∑ r, S.deg (u r) = w),
        u = v.1 ∘ (Tuple.sort t).symm → wordEval S u hu y =
          (((-1 : ℤ) ^ permParity S.deg v.1 (Tuple.sort t).symm) •
            (Pi.single v (1 : K) : ChainSpace S m w)) y := by
      rintro _ _ rfl; have h := congrFun (wordEval_comp_perm S v.1 (Tuple.sort t).symm v.2.2) y
      rw [wordEval_superWord S v] at h; exact h
    rw [hwe t hw hv_eq.symm, Pi.smul_apply,
      Pi.single_eq_of_ne (fun h => hno (Tuple.sort t).symm (by rw [h]; exact hv_eq)), smul_zero]
private lemma monotone_not_lt_of_count_le {α : Type*} [LinearOrder α] {m : ℕ}
    {f g : Fin m → α} (hf : Monotone f) (hg : Monotone g)
    (hcnt : ∀ x : α, (∑ i : Fin m, if f i ≤ x then (1 : ℕ) else 0) =
      ∑ i : Fin m, if g i ≤ x then (1 : ℕ) else 0) (i : Fin m) : ¬ f i < g i := by
  intro hlt
  have h1 : (Finset.univ.filter fun j : Fin m => j ≤ i).card ≤
      (Finset.univ.filter fun j : Fin m => f j ≤ f i).card :=
    Finset.card_le_card fun j hj => by simpa using hf (by simpa using hj)
  have h2 : (Finset.univ.filter fun j : Fin m => g j ≤ f i).card ≤
      (Finset.univ.filter fun j : Fin m => j < i).card :=
    Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; push Not at hge; exact not_lt_of_ge (le_trans (hg hge) hj) hlt
  have hltc : (Finset.univ.filter fun j : Fin m => j < i).card <
      (Finset.univ.filter fun j : Fin m => j ≤ i).card :=
    Finset.card_lt_card ⟨fun j hj => by simpa using le_of_lt (by simpa using hj),
      fun hsub => by have := hsub (show i ∈ Finset.univ.filter (· ≤ i) by simp); simp at this⟩
  have heq := hcnt (f i); simp only [Finset.sum_boole, Nat.cast_id] at heq; omega
private lemma shiftLeft_match_of_perm {n m : ℕ} {t y : Fin (m + 1) → Fin n}
    (ht : Monotone (Fin.tail t)) (hy : Monotone y) (σ : Equiv.Perm (Fin (m + 1))) (hσ : y ∘ σ = t) :
    let q := findMismatch (Fin.tail t) y
    (∀ i : Fin m, Fin.tail t i = y (q.succAbove i)) ∧ t 0 = y q := by
  have hcnt : ∀ x : Fin n, (∑ i : Fin m, if Fin.tail t i ≤ x then (1 : ℕ) else 0) =
      ∑ i : Fin m, if y ((σ 0).succAbove i) ≤ x then (1 : ℕ) else 0 := fun x => by
    have htot : (∑ r : Fin (m + 1), if t r ≤ x then (1 : ℕ) else 0) =
        ∑ r : Fin (m + 1), if y r ≤ x then (1 : ℕ) else 0 := by
      rw [← hσ]; exact Equiv.sum_comp σ (fun r => if y r ≤ x then (1 : ℕ) else 0)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ (σ 0), (congrFun hσ 0).symm] at htot
    exact Nat.add_left_cancel htot
  have htail : Fin.tail t = y ∘ (σ 0).succAbove := funext fun i => le_antisymm
    (not_lt.mp (monotone_not_lt_of_count_le (hy.comp (σ 0).strictMono_succAbove.monotone)
      ht (fun x => (hcnt x).symm) i))
    (not_lt.mp (monotone_not_lt_of_count_le ht
      (hy.comp (σ 0).strictMono_succAbove.monotone) hcnt i))
  set p := σ 0; set q := findMismatch (Fin.tail t) y; have hq := findMismatch_spec (Fin.tail t) y
  have hpq : p.1 ≤ q.1 := by
    by_contra hlt; push Not at hlt; have hqm : q.1 < m := by omega
    have h1 := congrFun htail ⟨q.1, hqm⟩
    rw [Function.comp_apply,
      Fin.succAbove_of_castSucc_lt p _ (Fin.lt_def.mpr (by simpa using hlt))] at h1
    exact hq.2 hqm h1
  have hconst : ∀ j : Fin (m + 1), p.1 ≤ j.1 → j.1 ≤ q.1 → y j = y p := by
    intro j hpj hjq; induction k : j.1 - p.1 generalizing j with
    | zero => exact congrArg y (Fin.ext (by omega))
    | succ k ih =>
      have hjm : j.1 - 1 < m := by omega
      let j' : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
      have h1 : y j' = y p :=
        ih j' (by dsimp [j']; omega) (by dsimp [j']; omega) (by dsimp [j']; omega)
      have h2 := hq.1 ⟨j.1 - 1, hjm⟩ (by dsimp; omega); have h3 := congrFun htail ⟨j.1 - 1, hjm⟩
      rw [Function.comp_apply, Fin.succAbove_of_le_castSucc p _ (Fin.le_def.mpr (by dsimp; omega)),
        show (⟨j.1 - 1, hjm⟩ : Fin m).succ = j from Fin.ext (by dsimp; omega)] at h3
      rw [show (⟨j.1 - 1, hjm⟩ : Fin m).castSucc = j' from Fin.ext rfl] at h2
      rw [← h1, ← h2, h3]
  refine ⟨fun i => ?_, by rw [← congrFun hσ 0]; exact (hconst q hpq le_rfl).symm⟩
  by_cases hi : i.1 < q.1
  · rw [Fin.succAbove_of_castSucc_lt q i (Fin.lt_def.mpr hi)]; exact hq.1 i hi
  · rw [Fin.succAbove_of_le_castSucc q i (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]
    have h3 := congrFun htail i
    rwa [Function.comp_apply, Fin.succAbove_of_le_castSucc p i
      (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))] at h3
private lemma wordEval_contract_apply {n m : ℕ} {w : ℤ} (S : ZGradedLieSuper K n)
    (t : Fin (m + 1) → Fin n) (ht : Monotone (Fin.tail t)) (hw : ∑ r, S.deg (t r) = w)
    (y : SuperWord S.deg (m + 1) w) : wordEval S t hw y =
      let q := findMismatch (Fin.tail t) y.1
      if (∀ i : Fin m, Fin.tail t i = y.1 (q.succAbove i)) ∧ t 0 = y.1 q then
        (insSignZ S.deg y.1 q : K) else 0 := by
  dsimp only; set q := findMismatch (Fin.tail t) y.1; split_ifs with hmatch
  · have hcomp : y.1 ∘ shiftLeftPerm q q.1 le_rfl = t := funext fun r => Fin.cases
      (by simp [shiftLeftPerm_full_zero, hmatch.2])
      (fun i => by simp [shiftLeftPerm_full_succ, ← hmatch.1 i, Fin.tail]) r
    exact (show ∀ (u : Fin (m + 1) → Fin n) (hu : ∑ r, S.deg (u r) = w),
        u = y.1 ∘ shiftLeftPerm q q.1 le_rfl →
          wordEval S u hu y = (insSignZ S.deg y.1 q : K) from by
      rintro _ _ rfl
      simpa [Pi.smul_apply, zsmul_eq_mul, Pi.single_eq_same] using
        congrFun (wordEval_comp_shiftLeft_full S y q) y) t hw hcomp.symm
  · exact wordEval_eq_zero_of_no_perm S t hw y fun σ hσ =>
      hmatch (shiftLeft_match_of_perm ht y.2.1.monotone σ hσ)
private def remTuple {n m : ℕ} (u : Fin (m + 2) → Fin n) (a b : Fin (m + 2)) (i : Fin m) : Fin n :=
  if _ : i.1 < a.1 then u ⟨i.1, by omega⟩
  else if _ : i.1 + 1 < b.1 then u ⟨i.1 + 1, by omega⟩ else u ⟨i.1 + 2, by omega⟩
private lemma tail_contractTuple_eq_remTuple {n m : ℕ} (u : Fin (m + 2) → Fin n)
    {a b : Fin (m + 2)} (hab : a < b) (k : Fin n) :
    Fin.tail (contractTuple u hab k) = remTuple u a b := funext fun i => by
  simp only [Fin.tail, contractTuple_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel, remTuple]
private lemma monotone_remTuple {n m : ℕ} {u : Fin (m + 2) → Fin n} (hu : Monotone u)
    {a b : Fin (m + 2)} (hab : a < b) : Monotone (remTuple u a b) := fun i j hij => by
  unfold remTuple; have := Fin.lt_def.mp hab; have := Fin.le_def.mp hij
  split_ifs <;> exact hu (Fin.le_def.mpr (by dsimp only; omega))
private def koszulPrefixZ {m : ℕ} (u : Fin (m + 1) → Fin 15) (a b : Fin (m + 1)) : ℤ := Int.mul
  ((List.finRange (m + 1)).foldl (fun acc t => Int.mul acc (if t.1 < a.1 then
    chainSwapSign (tangentSuperDeg (u t)) (tangentSuperDeg (u a)) else 1)) 1)
  ((List.finRange (m + 1)).foldl (fun acc t => Int.mul acc (if t.1 < b.1 ∧ t.1 ≠ a.1 then
    chainSwapSign (tangentSuperDeg (u t)) (tangentSuperDeg (u b)) else 1)) 1)
private lemma koszulPrefixZ_eq (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ}
    (u : Fin (m + 1) → Fin 15) (a b : Fin (m + 1)) :
    (koszulPrefix (tangentSuper c hc) u a b : K) = (koszulPrefixZ u a b : K) := by
  rw [koszulPrefix_def, koszulPrefixZ, foldl_int_mul, foldl_int_mul, one_mul, one_mul]
  change _ = ((_ * _ : ℤ) : K)
  simp only [← Fin.prod_univ_def, Finset.prod_filter, tangentSuper_deg, Fin.lt_def, ne_eq,
    Fin.ext_iff]
private def bracketSignZ (d : ℤ) : ℤ := if d % 2 ≠ 0 then -1 else 1
private def bdPairSgn {m : ℕ} (u : Fin (m + 2) → Fin 15) (y : Fin (m + 1) → Fin 15)
    (a b : Fin (m + 2)) : Fin 15 × ℤ :=
  if a.1 < b.1 then
    let rem := remTuple u a b; let q := findMismatch rem y
    if ((List.finRange m).all fun i => rem i == y (q.succAbove i)) &&
        (tangentSuperDeg (y q) == tangentSuperDeg (u a) + tangentSuperDeg (u b)) then
      (y q, Int.mul (Int.mul (koszulPrefixZ u a b) (bracketSignZ (tangentSuperDeg (u a))))
        (insSignZ tangentSuperDeg y q))
    else (0, 0)
  else (0, 0)
private def bdTermZ {m : ℕ} (u : Fin (m + 2) → Fin 15) (y : Fin (m + 1) → Fin 15)
    (a b : Fin (m + 2)) (e : Fin 6) (r : Fin 4) : ℤ :=
  let ks := bdPairSgn u y a b
  if ks.2 == 0 then 0 else Int.mul ks.2 (schoutenZ (u a).succ (u b).succ ks.1.succ e r)
private def bdZ {m : ℕ} (u : Fin (m + 2) → Fin 15) (y : Fin (m + 1) → Fin 15)
    (e : Fin 6) (r : Fin 4) : ℤ :=
  (List.finRange (m + 2)).foldl (fun acc a => Int.add acc ((List.finRange (m + 2)).foldl
    (fun acc2 b => Int.add acc2 (bdTermZ u y a b e r)) 0)) 0
private lemma bdZ_eq_sum {m : ℕ} (u : Fin (m + 2) → Fin 15) (y : Fin (m + 1) → Fin 15)
    (e : Fin 6) (r : Fin 4) :
    bdZ u y e r = ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), bdTermZ u y a b e r := by
  simp only [bdZ, foldl_int_add, zero_add, ← Fin.sum_univ_def]
private lemma tangentSuper_boundary_single_apply (c : StructConst4 K) (hc : c.IsJacobi)
    {m : ℕ} {w : ℤ} (u : SuperWord (tangentSuper c hc).deg (m + 2) w)
    (y : SuperWord (tangentSuper c hc).deg (m + 1) w) :
    boundary (tangentSuper c hc) (m + 1) w (Pi.single u 1) y =
      ∑ e : Fin 6, ∑ r : Fin 4, (bdZ u.1 y.1 e r : K) * scCoord c e r := by
  rw [boundary_apply_single, boundaryTuple_apply_dec]
  have hbs : ∀ d : ℤ, bracketSign (K := K) d = (bracketSignZ d : K) := fun d => by
    rw [bracketSign_def]; unfold bracketSignZ; split_ifs <;> simp
  have hinner : ∀ a b : Fin (m + 2),
      (if hab : a < b then
        ∑ k : Fin 15, if hdeg : (tangentSuper c hc).deg k =
            (tangentSuper c hc).deg (u.1 a) + (tangentSuper c hc).deg (u.1 b) then
          (koszulPrefix (tangentSuper c hc) u.1 a b : K) *
          bracketSign ((tangentSuper c hc).deg (u.1 a)) * (tangentSuper c hc).sc (u.1 a) (u.1 b) k *
          wordEval (tangentSuper c hc) (contractTuple u.1 hab k)
            (sum_deg_contractTuple_of_deg _ u.1 u.2.2 hab hdeg) y
        else 0 else 0) =
      ∑ e : Fin 6, ∑ r : Fin 4, (bdTermZ u.1 y.1 a b e r : K) * scCoord c e r := fun a b => by
    have hcond_iff : ∀ (rem : Fin m → Fin 15) (q : Fin (m + 1)),
        (((List.finRange m).all fun i => rem i == y.1 (q.succAbove i)) &&
          (tangentSuperDeg (y.1 q) == tangentSuperDeg (u.1 a) + tangentSuperDeg (u.1 b))) = true ↔
        ((∀ i : Fin m, rem i = y.1 (q.succAbove i)) ∧
          tangentSuperDeg (y.1 q) = tangentSuperDeg (u.1 a) + tangentSuperDeg (u.1 b)) := by
      intro rem q; simp
    by_cases hab : a < b
    · have hab' : a.1 < b.1 := Fin.lt_def.mp hab; simp only [hab, ↓reduceDIte]
      set rem := remTuple u.1 a b; set q := findMismatch rem y.1
      have hwe_ct : ∀ (k : Fin 15) (hdeg : (tangentSuper c hc).deg k =
            (tangentSuper c hc).deg (u.1 a) + (tangentSuper c hc).deg (u.1 b)),
          wordEval (tangentSuper c hc) (contractTuple u.1 hab k)
            (sum_deg_contractTuple_of_deg _ u.1 u.2.2 hab hdeg) y =
          if (∀ i : Fin m, rem i = y.1 (q.succAbove i)) ∧ k = y.1 q then
            (insSignZ tangentSuperDeg y.1 q : K) else 0 := fun k hdeg => by
        have htail := tail_contractTuple_eq_remTuple u.1 hab k
        have hc0 : contractTuple u.1 hab k 0 = k := by simp [contractTuple_apply]
        simpa only [htail, hc0, tangentSuper_deg] using wordEval_contract_apply (tangentSuper c hc)
          (contractTuple u.1 hab k) (htail ▸ monotone_remTuple u.2.1.monotone hab)
          (sum_deg_contractTuple_of_deg _ u.1 u.2.2 hab hdeg) y
      by_cases hcond : (∀ i : Fin m, rem i = y.1 (q.succAbove i)) ∧
          tangentSuperDeg (y.1 q) = tangentSuperDeg (u.1 a) + tangentSuperDeg (u.1 b)
      · have hbd : ∀ e r, (bdTermZ u.1 y.1 a b e r : K) =
            ((koszulPrefixZ u.1 a b * bracketSignZ (tangentSuperDeg (u.1 a)) *
              insSignZ tangentSuperDeg y.1 q *
              schoutenZ (u.1 a).succ (u.1 b).succ (y.1 q).succ e r : ℤ) : K) := fun e r => by
          have hps : bdPairSgn u.1 y.1 a b = (y.1 q, koszulPrefixZ u.1 a b *
              bracketSignZ (tangentSuperDeg (u.1 a)) * insSignZ tangentSuperDeg y.1 q) := by
            unfold bdPairSgn; simp only [hab', ↓reduceIte]
            rw [ite_eq_left_iff.mpr (fun h => (h ((hcond_iff rem q).mpr hcond)).elim)]; rfl
          unfold bdTermZ; rw [hps]; dsimp only
          split_ifs with hz; · rw [beq_iff_eq.mp hz, zero_mul]
          · rfl
        simp_rw [hbd]; rw [Finset.sum_eq_single (y.1 q)]
        · have hdeg : (tangentSuper c hc).deg (y.1 q) =
              (tangentSuper c hc).deg (u.1 a) + (tangentSuper c hc).deg (u.1 b) := by
            simpa using hcond.2
          simp only [hdeg, ↓reduceDIte, tangentSuper_deg, tangentSuper_sc, koszulPrefixZ_eq, hbs]
          rw [hwe_ct (y.1 q) hdeg, ite_eq_left_iff.mpr (fun h => (h ⟨hcond.1, rfl⟩).elim),
            schoutenBasis_eq_sum]
          simp only [Finset.mul_sum, Finset.sum_mul, Int.cast_mul]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · intro k _ hk; split_ifs with hdeg
          · rw [hwe_ct k hdeg, ite_eq_right_iff.mpr (fun h => (hk h.2).elim), mul_zero]
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hbd0 : ∀ e r, bdTermZ u.1 y.1 a b e r = 0 := fun e r => by
          have hb := Bool.eq_false_iff.mpr (mt (hcond_iff rem q).mp hcond)
          unfold bdTermZ bdPairSgn; simp [hab', rem, q, hb]
        simp_rw [hbd0, Int.cast_zero, zero_mul, Finset.sum_const_zero]
        refine Finset.sum_eq_zero fun k _ => ?_; split_ifs with hdeg
        · rw [hwe_ct k hdeg, ite_eq_right_iff.mpr (fun h =>
            (hcond ⟨h.1, by rw [← h.2]; simpa using hdeg⟩).elim), mul_zero]
        · rfl
    · have hab' : ¬ a.1 < b.1 := fun h => hab (Fin.lt_def.mpr h)
      have hbd0 : ∀ e r, bdTermZ u.1 y.1 a b e r = 0 := fun e r => by
        unfold bdTermZ bdPairSgn; simp [hab']
      simp [hab, hbd0]
  simp_rw [hinner, bdZ_eq_sum, Int.cast_sum, Finset.sum_mul]; exact sum4_swap _
private noncomputable def equivOfInjCard {α : Type*} [Fintype α] {N : ℕ} (f : Fin N → α)
    (hinj : Function.Injective f) (hcard : Fintype.card α = N) : Fin N ≃ α :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)
private lemma kerDim_eq_finrank_ker_matrix (c : StructConst4 K) (hc : c.IsJacobi)
    {m n₁ n₀ : ℕ} {w : ℤ} (e₁ : Fin n₁ ≃ SuperWord tangentSuperDeg (m + 2) w)
    (e₀ : Fin n₀ ≃ SuperWord tangentSuperDeg (m + 1) w) (M : Matrix (Fin n₀) (Fin n₁) K)
    (hM : ∀ i j,
      ∑ e : Fin 6, ∑ r : Fin 4, (bdZ (e₁ j).1 (e₀ i).1 e r : K) * scCoord c e r = M i j) :
    kerDim (tangentSuper c hc) (m + 2) w = Module.finrank K (LinearMap.ker M.mulVecLin) := by
  rw [kerDim_succ]
  let castW {k : ℕ} : SuperWord tangentSuperDeg k w ≃ SuperWord (tangentSuper c hc).deg k w :=
    Equiv.subtypeEquivRight fun _ => by simp [tangentSuper_deg]
  let e₁' := e₁.trans castW; let e₀' := e₀.trans castW
  let φ₁ := LinearEquiv.piCongrLeft' K (fun _ : Fin n₁ => K) e₁'
  let φ₀ := LinearEquiv.piCongrLeft' K (fun _ : Fin n₀ => K) e₀'
  have hM' : ∀ i j, boundary (tangentSuper c hc) (m + 1) w (Pi.single (e₁' j) 1) (e₀' i) = M i j :=
    fun i j => by rw [tangentSuper_boundary_single_apply]; exact hM i j
  have hcomm : ∀ v : Fin n₁ → K,
      boundary (tangentSuper c hc) (m + 1) w (φ₁ v) = φ₀ (M.mulVecLin v) := fun v => by
    have hv : φ₁ v = ∑ j : Fin n₁, v j • Pi.single (e₁' j) (1 : K) := by
      ext u; simp only [φ₁, LinearEquiv.piCongrLeft'_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (e₁'.symm u) (fun j _ hj => ite_eq_right_iff.mpr fun heq =>
        (hj (by rw [heq, Equiv.symm_apply_apply])).elim) (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    rw [hv, map_sum]; ext u; obtain ⟨i, rfl⟩ := e₀'.surjective u
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hM', φ₀,
      LinearEquiv.piCongrLeft'_apply, Equiv.symm_apply_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  symm; refine (LinearEquiv.ofLinearMap
    { toFun := fun x => ⟨φ₁ x.1, by
        rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add φ₁ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul φ₁ _ _) }
    { toFun := fun y => ⟨φ₁.symm y.1, by
        rw [LinearMap.mem_ker]; apply φ₀.injective
        rw [map_zero, ← hcomm, φ₁.apply_symm_apply, LinearMap.mem_ker.mp y.2]⟩
      map_add' := fun _ _ => Subtype.ext (map_add φ₁.symm _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul φ₁.symm _ _) }
    (LinearMap.ext fun y => Subtype.ext (φ₁.apply_symm_apply y.1))
    (LinearMap.ext fun x => Subtype.ext (φ₁.symm_apply_apply x.1))).finrank_eq

end ComputableBoundary

/-! ### Exact Symbolic Weight-`0` Table 1 Homology for All Six Families -/

section Wt0Table1

variable {K : Type*} [Field K]

private def wt0Raw1 : Fin 4 → Fin 1 → Fin 15 := ![![0], ![1], ![3], ![7]]
private def wt0Raw2 : Fin 6 → Fin 2 → Fin 15 :=
  ![![0, 1], ![0, 3], ![0, 7], ![1, 3], ![1, 7], ![3, 7]]
private def wt0Raw3 : Fin 4 → Fin 3 → Fin 15 :=
  ![![0, 1, 3], ![0, 1, 7], ![0, 3, 7], ![1, 3, 7]]
private def wt0Raw4 : Fin 1 → Fin 4 → Fin 15 := ![![0, 1, 3, 7]]
private def wt0W1 (i : Fin 4) : SuperWord tangentSuperDeg 1 0 := ⟨wt0Raw1 i, by revert i; decide⟩
private def wt0W2 (i : Fin 6) : SuperWord tangentSuperDeg 2 0 := ⟨wt0Raw2 i, by revert i; decide⟩
private def wt0W3 (i : Fin 4) : SuperWord tangentSuperDeg 3 0 := ⟨wt0Raw3 i, by revert i; decide⟩
private def wt0W4 (i : Fin 1) : SuperWord tangentSuperDeg 4 0 := ⟨wt0Raw4 i, by revert i; decide⟩
private lemma card_wt0 : Fintype.card (SuperWord tangentSuperDeg 1 0) = 4 ∧
    Fintype.card (SuperWord tangentSuperDeg 2 0) = 6 ∧
    Fintype.card (SuperWord tangentSuperDeg 3 0) = 4 ∧
    Fintype.card (SuperWord tangentSuperDeg 4 0) = 1 := by
  have h := tangentSuper_spaceDim_wt0 (type1Struct (0 : ℚ) 0 0 0) (type1_isJacobi 0 0 0 0)
  simp only [spaceDim_eq_card, tangentSuper_deg] at h; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1⟩
private noncomputable def wt0E1 : Fin 4 ≃ SuperWord tangentSuperDeg 1 0 := equivOfInjCard wt0W1
  (fun a b h => by have : wt0Raw1 a = wt0Raw1 b := congrArg Subtype.val h; revert a b this; decide)
  card_wt0.1
private noncomputable def wt0E2 : Fin 6 ≃ SuperWord tangentSuperDeg 2 0 := equivOfInjCard wt0W2
  (fun a b h => by have : wt0Raw2 a = wt0Raw2 b := congrArg Subtype.val h; revert a b this; decide)
  card_wt0.2.1
private noncomputable def wt0E3 : Fin 4 ≃ SuperWord tangentSuperDeg 3 0 := equivOfInjCard wt0W3
  (fun a b h => by have : wt0Raw3 a = wt0Raw3 b := congrArg Subtype.val h; revert a b this; decide)
  card_wt0.2.2.1
private noncomputable def wt0E4 : Fin 1 ≃ SuperWord tangentSuperDeg 4 0 :=
  equivOfInjCard wt0W4 (fun a b _ => Subsingleton.elim a b) card_wt0.2.2.2
private def wt0Mat1 (c : StructConst4 K) : Matrix (Fin 4) (Fin 6) K := fun i j => scCoord c j i
private def wt0Mat2 (c : StructConst4 K) : Matrix (Fin 6) (Fin 4) K := Matrix.of
  ![![-c.c13 0 - c.c23 1, -c.c14 0 - c.c24 1, -c.c34 1, c.c34 0],
    ![c.c12 0 - c.c23 2, -c.c24 2, -c.c14 0 - c.c34 2, -c.c24 0],
    ![-c.c23 3, c.c12 0 - c.c24 3, c.c13 0 - c.c34 3, c.c23 0],
    ![c.c12 1 + c.c13 2, c.c14 2, -c.c14 1, -c.c24 1 - c.c34 2],
    ![c.c13 3, c.c12 1 + c.c14 3, c.c13 1, c.c23 1 - c.c34 3],
    ![-c.c12 3, c.c12 2, c.c13 2 + c.c14 3, c.c23 2 + c.c24 3]]
private def wt0Mat3 (c : StructConst4 K) : Matrix (Fin 4) (Fin 1) K := Matrix.of
  ![![c.c14 0 + c.c24 1 + c.c34 2], ![-c.c13 0 - c.c23 1 + c.c34 3],
    ![c.c12 0 - c.c23 2 - c.c24 3], ![c.c12 1 + c.c13 2 + c.c14 3]]
private def lin24 (c : StructConst4 K) (l : List (ℤ × Fin 6 × Fin 4)) : K :=
  (l.map fun t => (t.1 : K) * scCoord c t.2.1 t.2.2).sum
private def lin24Coeff (l : List (ℤ × Fin 6 × Fin 4)) (e : Fin 6) (r : Fin 4) : ℤ :=
  l.foldl (fun acc t => Int.add acc (if t.2.1 == e && t.2.2 == r then t.1 else 0)) 0
private lemma sum24_eq_lin24 (c : StructConst4 K) (l : List (ℤ × Fin 6 × Fin 4)) :
    (∑ e : Fin 6, ∑ r : Fin 4, (lin24Coeff l e r : K) * scCoord c e r) = lin24 c l := by
  simp_rw [lin24Coeff, foldl_int_add, zero_add]
  induction l with
  | nil => simp [lin24]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, ih,
      lin24]; congr 1
    rw [Finset.sum_eq_single hd.2.1 (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h.symm])
      (fun h => (h (Finset.mem_univ _)).elim), Finset.sum_eq_single hd.2.2
      (fun _ _ h => by simp [h.symm]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
private def wt0Terms2 (i : Fin 6) (j : Fin 4) : List (ℤ × Fin 6 × Fin 4) :=
  match i.1, j.1 with
  | 0, 0 => [(-1, 1, 0), (-1, 3, 1)] | 0, 1 => [(-1, 2, 0), (-1, 4, 1)] | 0, 2 => [(-1, 5, 1)]
  | 0, 3 => [(1, 5, 0)] | 1, 0 => [(1, 0, 0), (-1, 3, 2)] | 1, 1 => [(-1, 4, 2)]
  | 1, 2 => [(-1, 2, 0), (-1, 5, 2)] | 1, 3 => [(-1, 4, 0)] | 2, 0 => [(-1, 3, 3)]
  | 2, 1 => [(1, 0, 0), (-1, 4, 3)] | 2, 2 => [(1, 1, 0), (-1, 5, 3)] | 2, 3 => [(1, 3, 0)]
  | 3, 0 => [(1, 0, 1), (1, 1, 2)] | 3, 1 => [(1, 2, 2)] | 3, 2 => [(-1, 2, 1)]
  | 3, 3 => [(-1, 4, 1), (-1, 5, 2)] | 4, 0 => [(1, 1, 3)] | 4, 1 => [(1, 0, 1), (1, 2, 3)]
  | 4, 2 => [(1, 1, 1)] | 4, 3 => [(1, 3, 1), (-1, 5, 3)] | 5, 0 => [(-1, 0, 3)]
  | 5, 1 => [(1, 0, 2)] | 5, 2 => [(1, 1, 2), (1, 2, 3)] | _, _ => [(1, 3, 2), (1, 4, 3)]
private def wt0Terms3 (i : Fin 4) : List (ℤ × Fin 6 × Fin 4) :=
  match i.1 with
  | 0 => [(1, 2, 0), (1, 4, 1), (1, 5, 2)] | 1 => [(-1, 1, 0), (-1, 3, 1), (1, 5, 3)]
  | 2 => [(1, 0, 0), (-1, 3, 2), (-1, 4, 3)] | _ => [(1, 0, 1), (1, 1, 2), (1, 2, 3)]
private lemma fin_all4_eq {n₁ n₂ : ℕ} {f g : Fin n₁ → Fin n₂ → Fin 6 → Fin 4 → ℤ}
    (h : ((List.finRange n₁).all fun i => (List.finRange n₂).all fun j =>
      (List.finRange 6).all fun e => (List.finRange 4).all fun r => f i j e r == g i j e r) =
        true) :
    ∀ i j e r, f i j e r = g i j e r := by
  simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at h; exact h
private lemma bdZ_wt0_1 :
    ∀ i j e r, bdZ (wt0Raw2 j) (wt0Raw1 i) e r = lin24Coeff [(1, j, i)] e r :=
  fin_all4_eq (f := fun i j e r => bdZ (wt0Raw2 j) (wt0Raw1 i) e r) (by decide +kernel)
private lemma bdZ_wt0_2 :
    ∀ i j e r, bdZ (wt0Raw3 j) (wt0Raw2 i) e r = lin24Coeff (wt0Terms2 i j) e r :=
  fin_all4_eq (f := fun i j e r => bdZ (wt0Raw3 j) (wt0Raw2 i) e r) (by decide +kernel)
private lemma bdZ_wt0_3 :
    ∀ i j e r, bdZ (wt0Raw4 j) (wt0Raw3 i) e r = lin24Coeff (wt0Terms3 i) e r :=
  fin_all4_eq (f := fun i j e r => bdZ (wt0Raw4 j) (wt0Raw3 i) e r) (by decide +kernel)
private lemma mulVec_single {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (k : Fin n) (i : Fin m) :
    M.mulVec (Pi.single k 1) i = M i k := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
private lemma lt_fin2_cases {P : Fin 2 → Fin 2 → Prop} (h01 : P 0 1) (i j : Fin 2) (hij : i < j) :
    P i j := by fin_cases i <;> fin_cases j <;> first | exact h01 | exact absurd hij (by decide)
private lemma lt_fin3_cases {P : Fin 3 → Fin 3 → Prop} (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2)
    (i j : Fin 3) (hij : i < j) : P i j := by
  fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i <;> assumption
private lemma kerDim_wt0_1_eq (c : StructConst4 K) (hc : c.IsJacobi) :
    kerDim (tangentSuper c hc) 1 0 = 4 := by
  have hb0 : boundary (tangentSuper c hc) 0 0 = 0 := LinearMap.ext fun x => by
    have hx : x = ∑ u : SuperWord (tangentSuper c hc).deg 1 0, x u • Pi.single u 1 := by
      ext v; simp [Pi.single_apply]
    rw [hx, map_sum]; refine Finset.sum_eq_zero fun u _ => ?_
    rw [map_smul, boundary_apply_single]; ext y; rw [Pi.smul_apply, boundaryTuple_apply_dec]
    have h0 : ∀ a b : Fin 1, ¬ a < b := fun a b => by rw [Subsingleton.elim a b]; exact lt_irrefl _
    simp [h0]
  rw [kerDim_succ, hb0, LinearMap.ker_zero, finrank_top, ← spaceDim_def]
  exact (tangentSuper_spaceDim_wt0 c hc).2.1
private lemma kerDim_wt0_2_eq (c : StructConst4 K) (hc : c.IsJacobi) :
    kerDim (tangentSuper c hc) 2 0 = Module.finrank K (LinearMap.ker (wt0Mat1 c).mulVecLin) := by
  refine kerDim_eq_finrank_ker_matrix c hc wt0E2 wt0E1 (wt0Mat1 c) fun i j => ?_
  change (∑ e : Fin 6, ∑ r : Fin 4, (bdZ (wt0Raw2 j) (wt0Raw1 i) e r : K) * scCoord c e r) = _
  simp_rw [bdZ_wt0_1, sum24_eq_lin24]; simp [lin24, wt0Mat1]
private lemma kerDim_wt0_3_eq (c : StructConst4 K) (hc : c.IsJacobi) :
    kerDim (tangentSuper c hc) 3 0 = Module.finrank K (LinearMap.ker (wt0Mat2 c).mulVecLin) := by
  refine kerDim_eq_finrank_ker_matrix c hc wt0E3 wt0E2 (wt0Mat2 c) fun i j => ?_
  change (∑ e : Fin 6, ∑ r : Fin 4, (bdZ (wt0Raw3 j) (wt0Raw2 i) e r : K) * scCoord c e r) = _
  simp_rw [bdZ_wt0_2, sum24_eq_lin24]; fin_cases i <;> fin_cases j <;>
    first | (simp [wt0Terms2, lin24, scCoord, wt0Mat2]; done) |
      (simp [wt0Terms2, lin24, scCoord, wt0Mat2]; ring)
private lemma kerDim_wt0_4_eq (c : StructConst4 K) (hc : c.IsJacobi) :
    kerDim (tangentSuper c hc) 4 0 = Module.finrank K (LinearMap.ker (wt0Mat3 c).mulVecLin) := by
  refine kerDim_eq_finrank_ker_matrix c hc wt0E4 wt0E3 (wt0Mat3 c) fun i j => ?_
  change (∑ e : Fin 6, ∑ r : Fin 4, (bdZ (wt0Raw4 j) (wt0Raw3 i) e r : K) * scCoord c e r) = _
  simp_rw [bdZ_wt0_3, sum24_eq_lin24]; have hj : j = 0 := Subsingleton.elim j 0; subst hj
  fin_cases i <;> first | (simp [wt0Terms3, lin24, scCoord, wt0Mat3]; done) |
    (simp [wt0Terms3, lin24, scCoord, wt0Mat3]; ring)
private lemma wt0_summary {c : StructConst4 K} {hc : c.IsJacobi} {k2 k3 k4 : ℕ}
    (hk2 : kerDim (tangentSuper c hc) 2 0 = k2) (hk3 : kerDim (tangentSuper c hc) 3 0 = k3)
    (hk4 : kerDim (tangentSuper c hc) 4 0 = k4) :
    kerDim (tangentSuper c hc) 0 0 = 1 ∧ kerDim (tangentSuper c hc) 1 0 = 4 ∧
    kerDim (tangentSuper c hc) 2 0 = k2 ∧ kerDim (tangentSuper c hc) 3 0 = k3 ∧
    kerDim (tangentSuper c hc) 4 0 = k4 ∧ betti (tangentSuper c hc) 0 0 = 1 ∧
    betti (tangentSuper c hc) 1 0 = 4 - (6 - k2) ∧ betti (tangentSuper c hc) 2 0 = k2 - (4 - k3) ∧
    betti (tangentSuper c hc) 3 0 = k3 - (1 - k4) ∧ betti (tangentSuper c hc) 4 0 = k4 := by
  have hsp := tangentSuper_spaceDim_wt0 c hc
  have hk0 : kerDim (tangentSuper c hc) 0 0 = 1 := by rw [kerDim_zero]; exact hsp.1
  have hk1 : kerDim (tangentSuper c hc) 1 0 = 4 := kerDim_wt0_1_eq c hc
  have hk5 : kerDim (tangentSuper c hc) 5 0 = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (boundary (tangentSuper c hc) 4 0)
    rw [← spaceDim_def, hsp.2.2.2.2.2] at hrn; rw [kerDim_succ]; omega
  refine ⟨hk0, hk1, hk2, hk3, hk4, by rw [betti_eq_sub_kerDim, hk0, hk1, hsp.2.1],
    by rw [betti_eq_sub_kerDim, hk1, hk2, hsp.2.2.1],
    by rw [betti_eq_sub_kerDim, hk2, hk3, hsp.2.2.2.1],
    by rw [betti_eq_sub_kerDim, hk3, hk4, hsp.2.2.2.2.1],
    by rw [betti_eq_sub_kerDim, hk4, hk5, hsp.2.2.2.2.2]; simp⟩
private lemma finrank_ker_mat_of_tri {m n r : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (pivCols : Fin r → Fin n → K) (pivRows : Fin r → Fin m)
    (hdiag : ∀ i, M.mulVec (pivCols i) (pivRows i) ≠ 0)
    (htri : ∀ i j, i < j → M.mulVec (pivCols j) (pivRows i) = 0)
    (kerVecs : Fin (n - r) → Fin n → K) (hker : ∀ j i, M.mulVec (kerVecs j) i = 0)
    (kerRows : Fin (n - r) → Fin n) (hkdiag : ∀ j, kerVecs j (kerRows j) ≠ 0)
    (hktri : ∀ i j, i < j → kerVecs j (kerRows i) = 0) :
    Module.finrank K (LinearMap.ker M.mulVecLin) = n - r := by
  have hc : Fintype.card (Fin n) - r = n - r := by simp
  have h := finrank_range_and_ker_of_triangular M.mulVecLin r pivCols pivRows hdiag htri
    (fun j => kerVecs (j.cast hc)) (fun j => funext (hker (j.cast hc)))
    (fun j => kerRows (j.cast hc)) (fun j => hkdiag (j.cast hc))
    (fun i j hij => hktri (i.cast hc) (j.cast hc) (Fin.lt_def.mpr (Fin.lt_def.mp hij)))
  simpa [Fintype.card_fin] using h.2
private lemma finrank_ker_colMat_zero {m : ℕ} (M : Matrix (Fin m) (Fin 1) K)
    (h0 : ∀ i, M i 0 = 0) : Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by
  have hm : M.mulVecLin = 0 := LinearMap.ext fun _ => funext fun i => by
    simp [Matrix.mulVec, dotProduct, h0]
  rw [hm, LinearMap.ker_zero, finrank_top, Module.finrank_pi]; simp
private lemma finrank_ker_colMat_ne_zero {m : ℕ} (M : Matrix (Fin m) (Fin 1) K)
    (r : Fin m) (hr : M r 0 ≠ 0) : Module.finrank K (LinearMap.ker M.mulVecLin) = 0 :=
  finrank_ker_mat_of_tri (r := 1) M ![fun _ => 1] ![r]
    (fun i => by fin_cases i; simpa [Matrix.mulVec, dotProduct] using hr)
    (fun _ _ hij => by omega) Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0
    (fun j => Fin.elim0 j) (fun i => Fin.elim0 i)
private lemma wt0Mat1_mulVec (c : StructConst4 K) (v : Fin 6 → K) (i : Fin 4) :
    (wt0Mat1 c).mulVec v i = v 0 * c.c12 i + v 1 * c.c13 i + v 2 * c.c14 i +
      v 3 * c.c23 i + v 4 * c.c24 i + v 5 * c.c34 i := by
  simp only [wt0Mat1, scCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 from rfl,
    show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl]; ring

/-- Table 1, Weight `0`, Type 1 (`engel-like-w3.tex:476-489`): over any field `K`, for any
non-unimodular generic `Type 1` (`c144 ≠ 0 ∨ c144 * c234 - 2 * c244 ≠ 0` and
`c143 ≠ 0 ∨ c144 * c234 - c244 ≠ 0`), `KerD = [1, 4, 4, 1, 0]` and `Bett = [1, 2, 1, 0, 0]`. -/
theorem tangentSuper_wt0_type1 (c143 c144 c234 c244 : K)
    (hnonunim : c144 ≠ 0 ∨ c144 * c234 - 2 * c244 ≠ 0)
    (hgen : c143 ≠ 0 ∨ c144 * c234 - c244 ≠ 0) :
    let S := tangentSuper (type1Struct c143 c144 c234 c244) (type1_isJacobi c143 c144 c234 c244)
    kerDim S 0 0 = 1 ∧ kerDim S 1 0 = 4 ∧ kerDim S 2 0 = 4 ∧ kerDim S 3 0 = 1 ∧ kerDim S 4 0 = 0 ∧
    betti S 0 0 = 1 ∧ betti S 1 0 = 2 ∧ betti S 2 0 = 1 ∧ betti S 3 0 = 0 ∧ betti S 4 0 = 0 := by
  dsimp only; let c := type1Struct c143 c144 c234 c244; let hc := type1_isJacobi c143 c144 c234 c244
  have hk2 : kerDim (tangentSuper c hc) 2 0 = 4 := by
    rw [kerDim_wt0_2_eq]
    refine finrank_ker_mat_of_tri (r := 2) _ ![Pi.single 0 1, Pi.single 1 1] ![2, 3]
      (fun i => by fin_cases i <;> simp [c, mulVec_single, wt0Mat1, scCoord])
      (lt_fin2_cases (by simp [c, mulVec_single, wt0Mat1, scCoord]))
      ![![-c143, -c144, 1, 0, 0, 0], ![c144 * c234 - c244, -c234, 0, 1, 0, 0],
        ![-c143 * c234, -c244, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
      (fun j i => by fin_cases j <;> fin_cases i <;> simp [c, wt0Mat1_mulVec])
      ![2, 3, 4, 5] (fun j => by fin_cases j <;> simp)
      (fun i j hij => by fin_cases i <;> fin_cases j <;>
        first | (simp; done) | exact absurd hij (by decide))
  have hk3 : kerDim (tangentSuper c hc) 3 0 = 1 := by
    rw [kerDim_wt0_3_eq]
    have hker : ∀ i : Fin 6, (wt0Mat2 c).mulVec ![0, 0, c144 * c234 - 2 * c244, c144] i = 0 :=
      fun i => by fin_cases i <;> first | (simp [c, wt0Mat2]; done) | (simp [c, wt0Mat2]; ring)
    have hr1 : ∃ r1 : Fin 6, (wt0Mat2 c).mulVec ![-c144, 1, 0, 0] r1 ≠ 0 ∧
        (wt0Mat2 c).mulVec ![0, 0, 1, 0] r1 = 0 ∧ (wt0Mat2 c).mulVec ![0, 0, 0, 1] r1 = 0 := by
      rcases hgen with hc143 | hA
      · exact ⟨3, by simpa [c, wt0Mat2] using hc143, by simp [c, wt0Mat2], by simp [c, wt0Mat2]⟩
      · exact ⟨2, fun h => hA (by simp [c, wt0Mat2] at h; linear_combination h),
          by simp [c, wt0Mat2], by simp [c, wt0Mat2]⟩
    rcases hr1 with ⟨r1, hd1, hz1a, hz1b⟩
    have hv2 : ∃ (v2 : Fin 4 → K) (kr : Fin 4), (wt0Mat2 c).mulVec v2 4 = 0 ∧
        (wt0Mat2 c).mulVec v2 r1 = 0 ∧ (wt0Mat2 c).mulVec v2 5 ≠ 0 ∧
        (![0, 0, c144 * c234 - 2 * c244, c144] : Fin 4 → K) kr ≠ 0 := by
      rcases hnonunim with hc144 | htr
      · exact ⟨![0, 0, 1, 0], 3, by simp [c, wt0Mat2], hz1a,
          by simpa [c, wt0Mat2] using hc144, by simpa using hc144⟩
      · exact ⟨![0, 0, 0, 1], 2, by simp [c, wt0Mat2], hz1b,
          fun h => htr (by simp [c, wt0Mat2] at h; linear_combination -h), by simpa using htr⟩
    rcases hv2 with ⟨v2, kr, hz4, hzr1, hd2, hkd⟩
    exact finrank_ker_mat_of_tri (r := 3) _ ![![1, 0, 0, 0], ![-c144, 1, 0, 0], v2] ![4, r1, 5]
      (fin3_cases (by simp [c, wt0Mat2]) hd1 hd2) (lt_fin3_cases (by simp [c, wt0Mat2]) hz4 hzr1)
      ![![0, 0, c144 * c234 - 2 * c244, c144]] (fun j i => by fin_cases j; exact hker i)
      ![kr] (fun j => by fin_cases j; exact hkd) (fun _ _ hij => by omega)
  have hk4 : kerDim (tangentSuper c hc) 4 0 = 0 := by
    rw [kerDim_wt0_4_eq]; rcases hnonunim with hc144 | htr
    · exact finrank_ker_colMat_ne_zero _ 3 (by simpa [c, wt0Mat3] using hc144)
    · exact finrank_ker_colMat_ne_zero _ 2 fun h => htr (by
        simp [c, wt0Mat3] at h; linear_combination h)
  exact wt0_summary hk2 hk3 hk4

/-- Table 1, Weight `0`, Type 4 (`engel-like-w3.tex:569-583`): over any field `K` with `2 ≠ 0`,
for generic `Type 4` (`c231 ≠ 0`, `c244 ≠ 0`, `c231 + 2 * c244 ^ 2 ≠ 0`),
`KerD = [1, 4, 3, 1, 0]` and `Bett = [1, 1, 0, 0, 0]`. -/
theorem tangentSuper_wt0_type4 (c231 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc231 : c231 ≠ 0) (hc244 : c244 ≠ 0) (hgen : c231 + 2 * c244 ^ 2 ≠ 0) :
    let S := tangentSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)
    kerDim S 0 0 = 1 ∧ kerDim S 1 0 = 4 ∧ kerDim S 2 0 = 3 ∧ kerDim S 3 0 = 1 ∧ kerDim S 4 0 = 0 ∧
    betti S 0 0 = 1 ∧ betti S 1 0 = 1 ∧ betti S 2 0 = 0 ∧ betti S 3 0 = 0 ∧ betti S 4 0 = 0 := by
  dsimp only; let c := type4Struct c231 c234 c244; let hc := type4_isJacobi c231 c234 c244
  have hk2 : kerDim (tangentSuper c hc) 2 0 = 3 := by
    rw [kerDim_wt0_2_eq]
    refine finrank_ker_mat_of_tri (r :=
      3) _ ![Pi.single 3 1, Pi.single 0 1, Pi.single 1 1] ![0, 2, 3]
      (fun i => by fin_cases i <;> simp [c, mulVec_single, wt0Mat1, scCoord, hc231])
      (fun i j hij => by fin_cases i <;> fin_cases j <;>
        first | (simp [c, mulVec_single, wt0Mat1, scCoord]; done) | exact absurd hij (by decide))
      ![![0, 0, 1, 0, 0, 0], ![0, -c244, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
      (fun j i => by fin_cases j <;> fin_cases i <;> simp [c, wt0Mat1_mulVec])
      ![2, 4, 5] (fun j => by fin_cases j <;> simp) (lt_fin3_cases (by simp) (by simp) (by simp))
  have hk3 : kerDim (tangentSuper c hc) 3 0 = 1 := by
    rw [kerDim_wt0_3_eq]
    refine finrank_ker_mat_of_tri (r := 3) _
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, -(2 * c244), 0, 1]] ![4, 5, 2]
      (fin3_cases (by simp [c, wt0Mat2]) (by simp [c, wt0Mat2])
        (fun h => hgen (by simp [c, wt0Mat2] at h; linear_combination h)))
      (lt_fin3_cases (by simp [c, wt0Mat2]) (by simp [c, wt0Mat2]) (by simp [c, wt0Mat2]; ring))
      ![![0, 0, 1, 0]] (fun j i => by fin_cases j; fin_cases i <;> simp [c, wt0Mat2])
      ![2] (fun j => by fin_cases j; simp) (fun _ _ hij => by omega)
  have hk4 : kerDim (tangentSuper c hc) 4 0 = 0 := by
    rw [kerDim_wt0_4_eq]; exact finrank_ker_colMat_ne_zero _ 2 fun h => mul_ne_zero h2 hc244
      (by simp [c, wt0Mat3] at h; linear_combination -h)
  exact wt0_summary hk2 hk3 hk4

/-- Table 1, Weight `0`, Type 2 (`engel-like-w3.tex:507-520`): derived functorially from
`tangentSuper_wt0_type4` via `type2_iso_type4`. -/
theorem tangentSuper_wt0_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0)
    (hD : c144 ^ 2 + 4 * c143 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) (hD' : c144 ^ 2 - 4 * c143 ≠ 0) :
    let S := tangentSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)
    kerDim S 0 0 = 1 ∧ kerDim S 1 0 = 4 ∧ kerDim S 2 0 = 3 ∧ kerDim S 3 0 = 1 ∧ kerDim S 4 0 = 0 ∧
    betti S 0 0 = 1 ∧ betti S 1 0 = 1 ∧ betti S 2 0 = 0 ∧ betti S 3 0 = 0 ∧ betti S 4 0 = 0 := by
  let e := type2_iso_type4 c143 c144 c234 c244 h2 hc144 hA
  have hgen' : -(c144 ^ 2 + 4 * c143) / c144 ^ 2 + 2 * (1 : K) ^ 2 ≠ 0 := by
    rw [show -(c144 ^ 2 + 4 * c143) / c144 ^ 2 + 2 * (1 : K) ^ 2 =
      (c144 ^ 2 - 4 * c143) / c144 ^ 2 by field_simp [hc144]; ring]
    exact div_ne_zero hD' (pow_ne_zero 2 hc144)
  have ht4 := tangentSuper_wt0_type4 (-(c144 ^ 2 + 4 * c143) / c144 ^ 2)
    (1 / (c144 * c234 - c244)) 1 h2 (div_ne_zero (neg_ne_zero.mpr hD) (pow_ne_zero 2 hc144))
    one_ne_zero hgen'
  simp only [tangentSuper_kerDim_eq e h2, tangentSuper_betti_eq e h2]; exact ht4

/-- Table 1, Weight `0`, Type 3 (`engel-like-w3.tex:538-551`): over any field `K`, for generic
`Type 3` (`c144 ≠ 0`, `c142 ≠ 0`, `c142 + c143 * c144 ≠ 0`),
`KerD = [1, 4, 3, 1, 0]` and `Bett = [1, 1, 0, 0, 0]`. -/
theorem tangentSuper_wt0_type3 (c142 c143 c144 c244 : K)
    (hc144 : c144 ≠ 0) (hc142 : c142 ≠ 0) (hgen : c142 + c143 * c144 ≠ 0) :
    let S := tangentSuper (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144)
    kerDim S 0 0 = 1 ∧ kerDim S 1 0 = 4 ∧ kerDim S 2 0 = 3 ∧ kerDim S 3 0 = 1 ∧ kerDim S 4 0 = 0 ∧
    betti S 0 0 = 1 ∧ betti S 1 0 = 1 ∧ betti S 2 0 = 0 ∧ betti S 3 0 = 0 ∧ betti S 4 0 = 0 := by
  dsimp only; let c := type3Struct c142 c143 c144 c244
  let hc := type3_isJacobi c142 c143 c144 c244 hc144
  have hk2 : kerDim (tangentSuper c hc) 2 0 = 3 := by
    rw [kerDim_wt0_2_eq]
    refine finrank_ker_mat_of_tri (r :=
      3) _ ![Pi.single 2 1, Pi.single 0 1, Pi.single 1 1] ![1, 2, 3]
      (fun i => by fin_cases i <;> simp [c, mulVec_single, wt0Mat1, scCoord, hc142])
      (fun i j hij => by fin_cases i <;> fin_cases j <;>
        first | (simp [c, mulVec_single, wt0Mat1, scCoord]; done) | exact absurd hij (by decide))
      ![![0, -c244 / c144, 0, 1, 0, 0], ![0, 0, -c244 / c144, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
      (fun j i => by fin_cases j <;> fin_cases i <;> first | (simp [c, wt0Mat1_mulVec]; done) |
        (rw [wt0Mat1_mulVec]; simp [c]; field_simp [hc144]; ring))
      ![3, 4, 5] (fun j => by fin_cases j <;> simp) (lt_fin3_cases (by simp) (by simp) (by simp))
  have hk3 : kerDim (tangentSuper c hc) 3 0 = 1 := by
    rw [kerDim_wt0_3_eq]
    refine finrank_ker_mat_of_tri (r := 3) _
      ![![1, 0, 0, 0], ![-c144, 1, 0, 0], ![c144 ^ 2, -c144, 1, 0]] ![4, 5, 3]
      (fin3_cases (by simp [c, wt0Mat2]) (by simp [c, wt0Mat2])
        (fun h => hgen (by simp [c, wt0Mat2] at h; linear_combination -h)))
      (lt_fin3_cases (by simp [c, wt0Mat2]) (by simp [c, wt0Mat2]; ring) (by simp [c, wt0Mat2]))
      ![![0, 0, -c244, c144]]
      (fun j i => by fin_cases j; fin_cases i <;>
        first | (simp [c, wt0Mat2]; done) | (simp [c, wt0Mat2]; field_simp [hc144]; ring))
      ![3] (fun j => by fin_cases j; simpa using hc144) (fun _ _ hij => by omega)
  have hk4 : kerDim (tangentSuper c hc) 4 0 = 0 := by
    rw [kerDim_wt0_4_eq]; exact finrank_ker_colMat_ne_zero _ 3 (by simpa [c, wt0Mat3] using hc144)
  exact wt0_summary hk2 hk3 hk4

/-- Table 1, Weight `0`, Type 5 (`engel-like-w3.tex:600-613`): over any field `K`, for every
`Type 5` with `c142 ≠ 0`, `KerD = [1, 4, 3, 1, 1]` and `Bett = [1, 1, 0, 1, 1]`. -/
theorem tangentSuper_wt0_type5 (c142 c143 c234 : K) (hc142 : c142 ≠ 0) :
    let S := tangentSuper (type5Struct c142 c143 c234) (type5_isJacobi c142 c143 c234)
    kerDim S 0 0 = 1 ∧ kerDim S 1 0 = 4 ∧ kerDim S 2 0 = 3 ∧ kerDim S 3 0 = 1 ∧ kerDim S 4 0 = 1 ∧
    betti S 0 0 = 1 ∧ betti S 1 0 = 1 ∧ betti S 2 0 = 0 ∧ betti S 3 0 = 1 ∧ betti S 4 0 = 1 := by
  dsimp only; let c := type5Struct c142 c143 c234; let hc := type5_isJacobi c142 c143 c234
  have hk2 : kerDim (tangentSuper c hc) 2 0 = 3 := by
    rw [kerDim_wt0_2_eq]
    refine finrank_ker_mat_of_tri (r :=
      3) _ ![Pi.single 2 1, Pi.single 0 1, Pi.single 1 1] ![1, 2, 3]
      (fun i => by fin_cases i <;> simp [c, mulVec_single, wt0Mat1, scCoord, hc142])
      (fun i j hij => by fin_cases i <;> fin_cases j <;>
        first | (simp [c, mulVec_single, wt0Mat1, scCoord]; done) | exact absurd hij (by decide))
      ![![0, -c234, 0, 1, 0, 0], ![0, 0, -c234, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
      (fun j i => by fin_cases j <;> fin_cases i <;>
        first | (simp [c, wt0Mat1_mulVec]; done) | (simp [c, wt0Mat1_mulVec]; ring))
      ![3, 4, 5] (fun j => by fin_cases j <;> simp) (lt_fin3_cases (by simp) (by simp) (by simp))
  have hk3 : kerDim (tangentSuper c hc) 3 0 = 1 := by
    rw [kerDim_wt0_3_eq]
    refine finrank_ker_mat_of_tri (r :=
      3) _ ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]] ![4, 5, 3]
      (fun i => by fin_cases i <;> simp [c, wt0Mat2, hc142])
      (fun i j hij => by fin_cases i <;> fin_cases j <;>
        first | (simp [c, wt0Mat2]; done) | exact absurd hij (by decide))
      ![![0, 0, -c234, 1]]
      (fun j i => by fin_cases j; fin_cases i <;>
        first | (simp [c, wt0Mat2]; done) | (simp [c, wt0Mat2]; ring))
      ![3] (fun j => by fin_cases j; simp) (fun _ _ hij => by omega)
  have hk4 : kerDim (tangentSuper c hc) 4 0 = 1 := by
    rw [kerDim_wt0_4_eq]
    exact finrank_ker_colMat_zero _ fun i => by fin_cases i <;> simp [c, wt0Mat3]
  exact wt0_summary hk2 hk3 hk4

/-- Table 1, Weight `0`, Type 6 (`engel-like-w3.tex:631-644`): over any field `K`, for every
`Type 6` with `c231 ≠ 0 ∨ c344 ≠ 0`, `KerD = [1, 4, 3, 1, 1]` and `Bett = [1, 1, 0, 1, 1]`. -/
theorem tangentSuper_wt0_type6 (c143 c231 c234 c344 : K) (h : c231 ≠ 0 ∨ c344 ≠ 0) :
    let S := tangentSuper (type6Struct c143 c231 c234 c344) (type6_isJacobi c143 c231 c234 c344)
    kerDim S 0 0 = 1 ∧ kerDim S 1 0 = 4 ∧ kerDim S 2 0 = 3 ∧ kerDim S 3 0 = 1 ∧ kerDim S 4 0 = 1 ∧
    betti S 0 0 = 1 ∧ betti S 1 0 = 1 ∧ betti S 2 0 = 0 ∧ betti S 3 0 = 1 ∧ betti S 4 0 = 1 := by
  dsimp only; let c := type6Struct c143 c231 c234 c344; let hc := type6_isJacobi c143 c231 c234 c344
  have hk2 : kerDim (tangentSuper c hc) 2 0 = 3 := by
    rw [kerDim_wt0_2_eq]
    have hr0 : ∃ r0 : Fin 4, (wt0Mat1 c).mulVec (Pi.single 3 1) r0 ≠ 0 ∧
        (wt0Mat1 c).mulVec (Pi.single 0 1) r0 = 0 ∧ (wt0Mat1 c).mulVec (Pi.single 1 1) r0 = 0 := by
      rcases h with hc231 | hc344
      · exact ⟨0, by simpa [c, mulVec_single, wt0Mat1, scCoord] using hc231,
          by simp [c, mulVec_single, wt0Mat1, scCoord], by simp [c, mulVec_single, wt0Mat1,
            scCoord]⟩
      · exact ⟨1, by simpa [c, mulVec_single, wt0Mat1, scCoord] using hc344,
          by simp [c, mulVec_single, wt0Mat1, scCoord], by simp [c, mulVec_single, wt0Mat1,
            scCoord]⟩
    rcases hr0 with ⟨r0, hd0, hz0, hz1⟩
    exact finrank_ker_mat_of_tri (r := 3) _ ![Pi.single 3 1, Pi.single 0 1, Pi.single 1 1]
      ![r0, 2, 3] (fin3_cases hd0 (by simp [c, mulVec_single, wt0Mat1, scCoord])
        (by simp [c, mulVec_single, wt0Mat1, scCoord]))
      (lt_fin3_cases hz0 hz1 (by simp [c, mulVec_single, wt0Mat1, scCoord]))
      ![![-c143, 0, 1, 0, 0, 0], ![-c143 * c234 - c344, 0, 0, 0, 1, 0],
        ![0, -c143 * c234 - c344, 0, c143, 0, 1]]
      (fun j i => by fin_cases j <;> fin_cases i <;>
        first | (simp [c, wt0Mat1_mulVec]; done) | (simp [c, wt0Mat1_mulVec]; ring))
      ![2, 4, 5] (fun j => by fin_cases j <;> simp) (lt_fin3_cases (by simp) (by simp) (by simp))
  have hk3 : kerDim (tangentSuper c hc) 3 0 = 1 := by
    rw [kerDim_wt0_3_eq]
    have hv2 : ∃ (v2 : Fin 4 → K) (kr : Fin 4), (wt0Mat2 c).mulVec v2 4 = 0 ∧
        (wt0Mat2 c).mulVec v2 5 = 0 ∧ (wt0Mat2 c).mulVec v2 2 ≠ 0 ∧
        (![0, 0, c231, c344] : Fin 4 → K) kr ≠ 0 := by
      rcases h with hc231 | hc344
      · exact ⟨![0, 0, 0, 1], 2, by simp [c, wt0Mat2], by simp [c, wt0Mat2],
          by simpa [c, wt0Mat2] using hc231, by simpa using hc231⟩
      · exact ⟨![0, 0, 1, 0], 3, by simp [c, wt0Mat2], by simp [c, wt0Mat2],
          by simpa [c, wt0Mat2] using hc344, by simpa using hc344⟩
    rcases hv2 with ⟨v2, kr, hz4, hz5, hd2, hkd⟩
    exact finrank_ker_mat_of_tri (r := 3) _ ![![1, 0, 0, 0], ![0, 1, 0, 0], v2] ![4, 5, 2]
      (fin3_cases (by simp [c, wt0Mat2]) (by simp [c, wt0Mat2]) hd2)
      (lt_fin3_cases (by simp [c, wt0Mat2]) hz4 hz5) ![![0, 0, c231, c344]]
      (fun j i => by fin_cases j; fin_cases i <;>
        first | (simp [c, wt0Mat2]; done) | (simp [c, wt0Mat2]; ring))
      ![kr] (fun j => by fin_cases j; exact hkd) (fun _ _ hij => by omega)
  have hk4 : kerDim (tangentSuper c hc) 4 0 = 1 := by
    rw [kerDim_wt0_4_eq]
    exact finrank_ker_colMat_zero _ fun i => by fin_cases i <;> simp [c, wt0Mat3]
  exact wt0_summary hk2 hk3 hk4

end Wt0Table1

/-! ### Remark 2.1: Generic vs. Nongeneric Kernel Dimension Jumps -/

section Remark21

variable {K : Type*} [Field K]

/-- Linear functional `v ↦ a * v 0 + b * v 1` on `K²` from Remark 2.1 (`engel-like-w3.tex:833`). -/
def remark21Map (a b : K) : (Fin 2 → K) →ₗ[K] K where
  toFun v := a * v 0 + b * v 1
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem remark21Map_apply (a b : K) (v : Fin 2 → K) :
    remark21Map a b v = a * v 0 + b * v 1 := by unfold remark21Map; rfl

/-- Remark 2.1 (`engel-like-w3.tex:833-840`): `Module.finrank K (LinearMap.ker (remark21Map a b))`
equals `1` if `a ≠ 0 ∨ b ≠ 0` and jumps to `2` if `a = 0 ∧ b = 0`. -/
theorem remark_2_1_linear_system (a b : K) :
    ((a ≠ 0 ∨ b ≠ 0) → Module.finrank K (LinearMap.ker (remark21Map a b)) = 1) ∧
    ((a = 0 ∧ b = 0) → Module.finrank K (LinearMap.ker (remark21Map a b)) = 2) := by
  refine ⟨fun hne => ?_, fun ⟨ha, hb⟩ => ?_⟩
  · have htop : LinearMap.range (remark21Map a b) = ⊤ := eq_top_iff.mpr fun y _ => by
      rcases hne with ha | hb
      · exact ⟨![y / a, 0], by simp [mul_div_cancel₀ _ ha]⟩
      · exact ⟨![0, y / b], by simp [mul_div_cancel₀ _ hb]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (remark21Map a b)
    rw [htop, finrank_top, Module.finrank_self, Module.finrank_pi] at hrn
    simp only [Fintype.card_fin] at hrn; omega
  · rw [show remark21Map a b = 0 from LinearMap.ext fun _ => by simp [ha, hb],
      LinearMap.ker_zero, finrank_top, Module.finrank_pi]; simp

/-- Remark 2.1 concrete superhomology jump: at the unimodular Type 1 specialization
`c143 = 1, c144 = 0, c234 = 1, c244 = 0`, `kerDim 4 0` jumps from generic `0` to `1`. -/
theorem type1_wt0_degenerate_jump :
    kerDim (tangentSuper (type1Struct (1 : K) 0 1 0) (type1_isJacobi 1 0 1 0)) 4 0 = 1 := by
  rw [kerDim_wt0_4_eq]; exact finrank_ker_colMat_zero _ fun i => by fin_cases i <;> simp [wt0Mat3]

end Remark21

end Papers.arxiv_2212_14495
