module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Pebbling.Pyramid
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.NullstellensatzDesign
public import Papers.arxiv_2205_02168.SoLReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Explicit `SoD` CNF and Characteristic-Independent `F`-NS Lower Bound

This module defines the explicit `O(log n)`-width CNF contradiction `sodCNF n` for `SoD_n`, and
proves the characteristic-independent `Ω(h)` `R`-Nullstellensatz degree lower bound
`sodCNF_not_ns_refutable` by pulling back the pyramid pebbling design of `NullstellensatzDesign`
via a degree-2 substitution (`main.tex:815`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.Pebbling

public section

/-! ## Explicit CNF encoding `sodCNF` and `Ω(h)` `F`-NS lower bound -/

/-- Variable accessor for the successor block of grid node `u` in `SoDVar n`. -/
@[expose] public def sodSuccVar {n : ℕ} (u : Fin n × Fin n) : Fin (ptrBits n) → SoDVar n :=
  fun t => (u, t)

public theorem sodSuccVar_apply {n : ℕ} (u : Fin n × Fin n) (t : Fin (ptrBits n)) :
    sodSuccVar u t = (u, t) := rfl

/-- Values `w < 2 ^ ptrBits n` that decode to `none` under `decodeOpt n`. -/
@[expose] public def sodNullVals (n : ℕ) : List ℕ :=
  0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v)

public theorem sodNullVals_eq_cons (n : ℕ) :
    sodNullVals n = 0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v) := rfl

/-- Explicit `O(log n)`-width CNF encoding `sodCNF n` of `SoD_n` (`main.tex:815`, `856`). -/
@[expose] public def sodCNF (n : ℕ) [NeZero n] : CNF (SoDVar n) :=
  let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let srcClauses : CNF (SoDVar n) :=
    (sodNullVals n).map fun w => blockNeClause (sodSuccVar (z, z)) w
  let lastRowClauses : CNF (SoDVar n) :=
    (List.finRange n).flatMap fun j =>
      (List.finRange n).map fun k => blockNeClause (sodSuccVar (last, j)) (k.val + 1)
  let noProperSink : CNF (SoDVar n) :=
    (List.finRange n).flatMap fun i =>
      if hi : i.val + 1 < n then
        let i1 : Fin n := ⟨i.val + 1, hi⟩
        (List.finRange n).flatMap fun j =>
          (List.finRange n).flatMap fun k =>
            (sodNullVals n).map fun w =>
              blockNeClause (sodSuccVar (i, j)) (k.val + 1) ++
              blockNeClause (sodSuccVar (i1, k)) w
      else []
  srcClauses ++ lastRowClauses ++ noProperSink

public theorem sodCNF_eq_append (n : ℕ) [NeZero n] :
    sodCNF n =
      let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      let z : Fin n := ⟨0, hn⟩
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      let srcClauses : CNF (SoDVar n) :=
        (sodNullVals n).map fun w => blockNeClause (sodSuccVar (z, z)) w
      let lastRowClauses : CNF (SoDVar n) :=
        (List.finRange n).flatMap fun j =>
          (List.finRange n).map fun k => blockNeClause (sodSuccVar (last, j)) (k.val + 1)
      let noProperSink : CNF (SoDVar n) :=
        (List.finRange n).flatMap fun i =>
          if hi : i.val + 1 < n then
            let i1 : Fin n := ⟨i.val + 1, hi⟩
            (List.finRange n).flatMap fun j =>
              (List.finRange n).flatMap fun k =>
                (sodNullVals n).map fun w =>
                  blockNeClause (sodSuccVar (i, j)) (k.val + 1) ++
                  blockNeClause (sodSuccVar (i1, k)) w
          else []
      srcClauses ++ lastRowClauses ++ noProperSink := rfl

public theorem sodCNF_width_le (n : ℕ) [NeZero n] {c : Clause (SoDVar n)}
    (hc : c ∈ sodCNF n) :
    c.length ≤ 2 * ptrBits n := by
  unfold sodCNF at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
  rcases hc with (⟨w, _, rfl⟩ | ⟨j, k, rfl⟩) | ⟨i, hi⟩
  · simp [length_blockNeClause]; omega
  · simp [length_blockNeClause]; omega
  · split_ifs at hi with hlt
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hi
      rcases hi with ⟨j, k, w, _, rfl⟩
      simp [length_blockNeClause]; omega
    · simp at hi

/-- A Boolean input satisfies `sodCNF n` iff it has no `SoD_n` solution. -/
public theorem eval_sodCNF_eq_true_iff (n : ℕ) [NeZero n] (x : SoDVar n → Bool) :
    (sodCNF n).eval x = true ↔ ∀ u : Fin n × Fin n, ¬ sodRel x u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  constructor
  · intro hsat u hsol
    rw [CNF.eval_eq_true_iff] at hsat
    rcases hsol with ⟨hu1, hu2, hna⟩ | ⟨hulast, hact⟩ | ⟨hilt, k, hsk, hna⟩
    · have hu : u = (z, z) := Prod.ext (Fin.ext hu1) (Fin.ext hu2)
      subst hu
      apply hna
      rw [sodActive_iff, sodSucc_eq_decodeOpt]
      change (decodeOpt n fun t => x (sodSuccVar (z, z) t)).isSome = true
      rw [← eval_blockNeClause_outVals_iff (sodSuccVar (z, z))]
      intro w hw
      apply hsat
      unfold sodCNF
      simp only [List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩))
    · have hu : u = (last, u.2) := Prod.ext (Fin.ext (by simp [last]; omega)) rfl
      simp only [sodActive_iff] at hact
      cases hs : sodSucc x u with
      | none => simp [hs] at hact
      | some k =>
        have hmem : blockNeClause (sodSuccVar (last, u.2)) (k.val + 1) ∈ sodCNF n := by
          unfold sodCNF
          simp only [List.mem_append]
          refine Or.inl (Or.inr ?_)
          simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨u.2, k, rfl⟩
        have hev := hsat _ hmem
        rw [eval_blockNeClause_decodeOpt_eq_some] at hev
        apply hev
        change sodSucc x (last, u.2) = some k
        rw [← hu]
        exact hs
    · apply hna
      rw [sodActive_iff, sodSucc_eq_decodeOpt]
      change (decodeOpt n fun t => x (sodSuccVar (⟨u.1.val + 1, hilt⟩, k) t)).isSome = true
      rw [← eval_blockNeClause_outVals_iff (sodSuccVar (⟨u.1.val + 1, hilt⟩, k))]
      intro w hw
      have hmem :
          blockNeClause (sodSuccVar u) (k.val + 1) ++
            blockNeClause (sodSuccVar (⟨u.1.val + 1, hilt⟩, k)) w ∈ sodCNF n := by
        unfold sodCNF
        simp only [List.mem_append]
        refine Or.inr ?_
        simp only [List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨u.1, ?_⟩
        simp only [hilt, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨u.2, k, w, hw, rfl⟩
      have hev := hsat _ hmem
      rw [Clause.eval_eq_true_iff] at hev
      rcases hev with ⟨l, hl, hxl⟩
      rcases List.mem_append.mp hl with hl | hl
      · have ht : (blockNeClause (sodSuccVar u) (k.val + 1)).eval x = true :=
          (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
        rw [eval_blockNeClause_decodeOpt_eq_some] at ht
        exact (ht hsk).elim
      · exact (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
  · intro hno
    exfalso
    rcases exists_sodRel x with ⟨u, hu⟩
    exact hno u hu

/-- Degree-2 polynomial substitution embedding `pyramidPebblingCNF h` into `sodCNF (h + 1)`. -/
public noncomputable def sodSubstVar (R : Type*) [CommRing R] (h : ℕ) :
    SoDVar (h + 1) → MvPolynomial (PyramidVertex h) R
  | ((r, j), t) =>
    if hjr : j.val ≤ r.val then
      let v : PyramidVertex h := ⟨h - r.val, j.val, by omega⟩
      if hr : r.val < h then
        let u₁ : PyramidVertex h := ⟨h - r.val - 1, j.val, by omega⟩
        let e₁ : MvPolynomial (PyramidVertex h) R :=
          (1 - MvPolynomial.X v) * (1 - MvPolynomial.X u₁)
        let e₂ : MvPolynomial (PyramidVertex h) R := (1 - MvPolynomial.X v) * MvPolynomial.X u₁
        (if bitOfNat (ptrBits (h + 1)) (j.val + 1) t then e₁ else 0) +
        (if bitOfNat (ptrBits (h + 1)) (j.val + 2) t then e₂ else 0)
      else
        if bitOfNat (ptrBits (h + 1)) 1 t then 1 - MvPolynomial.X v else 0
    else 0

private theorem totalDegree_sodSubstVar_le (R : Type*) [CommRing R] (h : ℕ) (x : SoDVar (h + 1)) :
    (sodSubstVar R h x).totalDegree ≤ 2 := by
  rcases x with ⟨⟨r, j⟩, t⟩
  unfold sodSubstVar
  have hX : ∀ w : PyramidVertex h,
      (MvPolynomial.X w : MvPolynomial (PyramidVertex h) R).totalDegree ≤ 1 :=
    fun w => (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have h1X : ∀ w : PyramidVertex h,
      (1 - MvPolynomial.X w : MvPolynomial (PyramidVertex h) R).totalDegree ≤ 1 := fun w =>
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (hX w))
  by_cases hjr : j.val ≤ r.val
  · simp only [hjr, ↓reduceDIte]
    by_cases hr : r.val < h
    · simp only [hr, ↓reduceDIte]
      have he1 : ((1 - MvPolynomial.X (⟨h - r.val, j.val, by omega⟩ : PyramidVertex h) :
          MvPolynomial (PyramidVertex h) R) *
          (1 - MvPolynomial.X (⟨h - r.val - 1, j.val, by omega⟩ : PyramidVertex h))).totalDegree
          ≤ 2 := by
        have := MvPolynomial.totalDegree_mul
          (1 - MvPolynomial.X (⟨h - r.val, j.val, by omega⟩ : PyramidVertex h) :
            MvPolynomial (PyramidVertex h) R)
          (1 - MvPolynomial.X (⟨h - r.val - 1, j.val, by omega⟩ : PyramidVertex h))
        have := h1X ⟨h - r.val, j.val, by omega⟩
        have := h1X ⟨h - r.val - 1, j.val, by omega⟩
        omega
      have he2 : ((1 - MvPolynomial.X (⟨h - r.val, j.val, by omega⟩ : PyramidVertex h) :
          MvPolynomial (PyramidVertex h) R) *
          MvPolynomial.X (⟨h - r.val - 1, j.val, by omega⟩ : PyramidVertex h)).totalDegree
          ≤ 2 := by
        have := MvPolynomial.totalDegree_mul
          (1 - MvPolynomial.X (⟨h - r.val, j.val, by omega⟩ : PyramidVertex h) :
            MvPolynomial (PyramidVertex h) R)
          (MvPolynomial.X (⟨h - r.val - 1, j.val, by omega⟩ : PyramidVertex h))
        have := h1X ⟨h - r.val, j.val, by omega⟩
        have := hX ⟨h - r.val - 1, j.val, by omega⟩
        omega
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · by_cases hb1 : bitOfNat (ptrBits (h + 1)) (j.val + 1) t = true
        · simpa [hb1] using he1
        · simp [hb1]
      · by_cases hb2 : bitOfNat (ptrBits (h + 1)) (j.val + 2) t = true
        · simpa [hb2] using he2
        · simp [hb2]
    · simp only [hr, ↓reduceDIte]
      by_cases hb : bitOfNat (ptrBits (h + 1)) 1 t = true
      · simp only [hb, ↓reduceIte]
        exact le_trans (h1X _) (by omega)
      · simp [hb]
  · simp [hjr]

/-- Pullback of `pyramidPebblingDesign` to `sodCNF (h + 1)`: universal `(d + 1)`-design whenever
`2 * d + 4 * ptrBits (h + 1) + 6 ≤ h + 1` (`h ≠ 0`). -/
public noncomputable def sodCNFDesign (R : Type*) [CommRing R] (h d : ℕ) (hh : h ≠ 0)
    (hd : 2 * d + 4 * ptrBits (h + 1) + 6 ≤ h + 1) :
    NSDesign ((sodCNF (h + 1)).toBoolPolys R ++ Algebraic.boolAxioms (SoDVar (h + 1)) R)
      (d + 1) := by
  classical
  let _ := fintypePyramidVertex h
  let φ : NSDesign ((pyramidPebblingCNF h).toBoolPolys R ++
      Algebraic.boolAxioms (PyramidVertex h) R) (h + 2) :=
    pyramidPebblingDesign R h (h + 1) hh le_rfl
  let sub : MvPolynomial (SoDVar (h + 1)) R →ₐ[R] MvPolynomial (PyramidVertex h) R :=
    MvPolynomial.bind₁ (sodSubstVar R h)
  have hsub_deg : ∀ p : MvPolynomial (SoDVar (h + 1)) R, (sub p).totalDegree ≤ 2 * p.totalDegree :=
    totalDegree_bind₁_le (sodSubstVar R h) (totalDegree_sodSubstVar_le R h)
  have hXdeg : ∀ w : PyramidVertex h,
      (MvPolynomial.X w : MvPolynomial (PyramidVertex h) R).totalDegree ≤ 1 :=
    fun w => (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have h1Xdeg : ∀ w : PyramidVertex h,
      (1 - MvPolynomial.X w : MvPolynomial (PyramidVertex h) R).totalDegree ≤ 1 := fun w =>
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (hXdeg w))
  have hbool_zero : ∀ (w : PyramidVertex h) (m : MvPolynomial (PyramidVertex h) R),
      m.totalDegree + 2 ≤ h + 1 →
      φ.lin (m * (MvPolynomial.X w * MvPolynomial.X w - MvPolynomial.X w)) = 0 := by
    intro w m hm
    have hmem : Algebraic.boolAxiom (R := R) w ∈
        (pyramidPebblingCNF h).toBoolPolys R ++ Algebraic.boolAxioms (PyramidVertex h) R :=
      List.mem_append_right _ (Algebraic.boolAxiom_mem_boolAxioms w)
    have hax : MvPolynomial.X w * MvPolynomial.X w - MvPolynomial.X w =
        Algebraic.boolAxiom (R := R) w := by simp [Algebraic.boolAxiom, sq]
    rw [hax]
    have hdeg_ax : (Algebraic.boolAxiom (R := R) w).totalDegree ≤ 2 := by
      unfold Algebraic.boolAxiom
      refine le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le ?_ (le_trans (hXdeg w) (by omega)))
      rw [sq]
      have := MvPolynomial.totalDegree_mul
        (MvPolynomial.X w : MvPolynomial (PyramidVertex h) R) (MvPolynomial.X w)
      have := hXdeg w
      omega
    exact φ.map_mul_axiom _ hmem m (by omega)
  -- Block reduction for an internal pyramid node u = (r, j) with j ≤ r < h
  have hblock_int : ∀ (r j : Fin (h + 1)) (hjr : j.val ≤ r.val) (hr : r.val < h)
      (w : ℕ) (hw : w < 2 ^ ptrBits (h + 1)) (m : MvPolynomial (PyramidVertex h) R),
      m.totalDegree + 2 * ptrBits (h + 1) + 4 ≤ h + 1 →
      let v : PyramidVertex h := ⟨h - r.val, j.val, by omega⟩
      let u₁ : PyramidVertex h := ⟨h - r.val - 1, j.val, by omega⟩
      let e0 : MvPolynomial (PyramidVertex h) R := MvPolynomial.X v
      let e1 : MvPolynomial (PyramidVertex h) R := (1 - MvPolynomial.X v) * (1 - MvPolynomial.X u₁)
      let e2 : MvPolynomial (PyramidVertex h) R := (1 - MvPolynomial.X v) * MvPolynomial.X u₁
      let target : MvPolynomial (PyramidVertex h) R :=
        if w = 0 then e0 else if w = j.val + 1 then e1 else if w = j.val + 2 then e2 else 0
      φ.lin (m * (sub ((blockNeClause (sodSuccVar (r, j)) w).toBoolPoly R) - target)) = 0 := by
    intro r j hjr hr w hw m hm v u₁ e0 e1 e2 target
    let e : Fin 3 → MvPolynomial (PyramidVertex h) R := ![e0, e1, e2]
    let val : Fin 3 → ℕ := ![0, j.val + 1, j.val + 2]
    have he_deg : ∀ a ∈ (Finset.univ : Finset (Fin 3)), (e a).totalDegree ≤ 2 := by
      intro a _
      fin_cases a
      · exact le_trans (hXdeg v) (by omega)
      · dsimp [e, e1]
        have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v : MvPolynomial _ R)
          (1 - MvPolynomial.X u₁)
        have := h1Xdeg v; have := h1Xdeg u₁; omega
      · dsimp [e, e2]
        have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v : MvPolynomial _ R)
          (MvPolynomial.X u₁)
        have := h1Xdeg v; have := hXdeg u₁; omega
    have hkill_b : ∀ (a : PyramidVertex h) (p : MvPolynomial (PyramidVertex h) R),
        p.totalDegree + 2 ≤ h + 1 →
        φ.lin (p * (MvPolynomial.X a * MvPolynomial.X a - MvPolynomial.X a)) = 0 :=
      fun a p hp => hbool_zero a p hp
    have hidem : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
        ∀ p : MvPolynomial (PyramidVertex h) R, p.totalDegree + 2 + 2 ≤ h + 1 →
        φ.lin (p * (e a * e a - e a)) = 0 := by
      intro a _ p hp
      fin_cases a
      · exact hkill_b v p (by omega)
      · have halg : p * (e1 * e1 - e1) =
            (p * ((1 - MvPolynomial.X u₁) * (1 - MvPolynomial.X u₁))) *
              (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) +
            (p * (1 - MvPolynomial.X v)) *
              (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by
          dsimp [e1]; ring
        change φ.lin (p * (e1 * e1 - e1)) = 0
        rw [halg, map_add]
        have hd1 : (p * ((1 - MvPolynomial.X u₁) * (1 - MvPolynomial.X u₁))).totalDegree + 2 ≤
            h + 1 := by
          have := MvPolynomial.totalDegree_mul p
            ((1 - MvPolynomial.X u₁) * (1 - MvPolynomial.X u₁))
          have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X u₁ : MvPolynomial _ R)
            (1 - MvPolynomial.X u₁)
          have := h1Xdeg u₁; omega
        have hd2 : (p * (1 - MvPolynomial.X v)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul p (1 - MvPolynomial.X v)
          have := h1Xdeg v; omega
        rw [hkill_b v _ hd1, hkill_b u₁ _ hd2, add_zero]
      · have halg : p * (e2 * e2 - e2) =
            (p * (MvPolynomial.X u₁ * MvPolynomial.X u₁)) *
              (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) +
            (p * (1 - MvPolynomial.X v)) *
              (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by
          dsimp [e2]; ring
        change φ.lin (p * (e2 * e2 - e2)) = 0
        rw [halg, map_add]
        have hd1 : (p * (MvPolynomial.X u₁ * MvPolynomial.X u₁)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul p (MvPolynomial.X u₁ * MvPolynomial.X u₁)
          have := MvPolynomial.totalDegree_mul (MvPolynomial.X u₁ : MvPolynomial _ R)
            (MvPolynomial.X u₁)
          have := hXdeg u₁; omega
        have hd2 : (p * (1 - MvPolynomial.X v)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul p (1 - MvPolynomial.X v)
          have := h1Xdeg v; omega
        rw [hkill_b v _ hd1, hkill_b u₁ _ hd2, add_zero]
    have horth : ∀ a ∈ (Finset.univ : Finset (Fin 3)), ∀ b ∈ (Finset.univ : Finset (Fin 3)),
        a ≠ b → ∀ p : MvPolynomial (PyramidVertex h) R, p.totalDegree + 2 + 2 ≤ h + 1 →
        φ.lin (p * (e a * e b)) = 0 := by
      intro a _ b _ hab p hp
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · have halg : e0 * e1 = -(1 - MvPolynomial.X u₁) *
            (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) := by dsimp [e0, e1]; ring
        change φ.lin (p * (e0 * e1)) = 0
        rw [halg, ← mul_assoc]
        have hd1 : (p * -(1 - MvPolynomial.X u₁)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul p (-(1 - MvPolynomial.X u₁))
          rw [MvPolynomial.totalDegree_neg] at this
          have := h1Xdeg u₁; omega
        exact hkill_b v _ hd1
      · have halg : e0 * e2 = -MvPolynomial.X u₁ *
            (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) := by dsimp [e0, e2]; ring
        change φ.lin (p * (e0 * e2)) = 0
        rw [halg, ← mul_assoc]
        have hd1 : (p * -MvPolynomial.X u₁).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul p (-MvPolynomial.X u₁)
          rw [MvPolynomial.totalDegree_neg] at this
          have := hXdeg u₁; omega
        exact hkill_b v _ hd1
      · have halg : e1 * e0 = -(1 - MvPolynomial.X u₁) *
            (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) := by dsimp [e0, e1]; ring
        change φ.lin (p * (e1 * e0)) = 0
        rw [halg, ← mul_assoc]
        have hd1 : (p * -(1 - MvPolynomial.X u₁)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul p (-(1 - MvPolynomial.X u₁))
          rw [MvPolynomial.totalDegree_neg] at this
          have := h1Xdeg u₁; omega
        exact hkill_b v _ hd1
      · exact (hab rfl).elim
      · have halg : e1 * e2 = -((1 - MvPolynomial.X v) * (1 - MvPolynomial.X v)) *
            (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by dsimp [e1, e2]; ring
        change φ.lin (p * (e1 * e2)) = 0
        rw [halg, ← mul_assoc]
        have hd1 : (p * -((1 - MvPolynomial.X v) * (1 - MvPolynomial.X v))).totalDegree + 2 ≤
            h + 1 := by
          have := MvPolynomial.totalDegree_mul p
            (-((1 - MvPolynomial.X v) * (1 - MvPolynomial.X v)))
          rw [MvPolynomial.totalDegree_neg] at this
          have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v : MvPolynomial _ R)
            (1 - MvPolynomial.X v)
          have := h1Xdeg v; omega
        exact hkill_b u₁ _ hd1
      · have halg : e2 * e0 = -MvPolynomial.X u₁ *
            (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) := by dsimp [e0, e2]; ring
        change φ.lin (p * (e2 * e0)) = 0
        rw [halg, ← mul_assoc]
        have hd1 : (p * -MvPolynomial.X u₁).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul p (-MvPolynomial.X u₁)
          rw [MvPolynomial.totalDegree_neg] at this
          have := hXdeg u₁; omega
        exact hkill_b v _ hd1
      · have halg : e2 * e1 = -((1 - MvPolynomial.X v) * (1 - MvPolynomial.X v)) *
            (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by dsimp [e1, e2]; ring
        change φ.lin (p * (e2 * e1)) = 0
        rw [halg, ← mul_assoc]
        have hd1 : (p * -((1 - MvPolynomial.X v) * (1 - MvPolynomial.X v))).totalDegree + 2 ≤
            h + 1 := by
          have := MvPolynomial.totalDegree_mul p
            (-((1 - MvPolynomial.X v) * (1 - MvPolynomial.X v)))
          rw [MvPolynomial.totalDegree_neg] at this
          have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v : MvPolynomial _ R)
            (1 - MvPolynomial.X v)
          have := h1Xdeg v; omega
        exact hkill_b u₁ _ hd1
      · exact (hab rfl).elim
    have hsum1 : (∑ a : Fin 3, e a) = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [e, e0, e1, e2]
      ring
    have hbf := nsDesign_orthog_bit_filter φ (S := Finset.univ) (e := e) (d₀ := 2)
      he_deg hidem horth val w (List.finRange (ptrBits (h + 1))) Finset.univ le_rfl m
      (by simp only [List.length_finRange]; omega)
    dsimp only at hbf
    rw [hsum1, one_mul] at hbf
    have hg_eq : ∀ t : Fin (ptrBits (h + 1)),
        (∑ a ∈ Finset.univ.filter (fun a : Fin 3 => bitOfNat (ptrBits (h + 1)) (val a) t), e a) =
        sodSubstVar R h (sodSuccVar (r, j) t) := by
      intro t
      rw [Finset.sum_filter, Fin.sum_univ_three]
      have hb0 : bitOfNat (ptrBits (h + 1)) 0 t = false := by simp [bitOfNat_apply]
      simp [e, val, hb0, sodSubstVar, sodSuccVar, hjr, hr, e1, e2, v, u₁]
      split_ifs <;> abel
    have hprod_eq :
        ((List.finRange (ptrBits (h + 1))).map fun t =>
          if bitOfNat (ptrBits (h + 1)) w t then
            ∑ a ∈ Finset.univ.filter (fun a : Fin 3 => bitOfNat (ptrBits (h + 1)) (val a) t), e a
          else
            1 - ∑ a ∈ Finset.univ.filter (fun a : Fin 3 => bitOfNat (ptrBits (h + 1)) (val a) t),
              e a).prod =
        sub ((blockNeClause (sodSuccVar (r, j)) w).toBoolPoly R) := by
      rw [toBoolPoly_blockNeClause, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_def]
      rw [hg_eq t]
      split_ifs <;> simp [sub, MvPolynomial.bind₁_X_right]
    have htarg_eq :
        (∑ a ∈ Finset.univ.filter (fun a : Fin 3 =>
          ∀ t ∈ List.finRange (ptrBits (h + 1)),
            bitOfNat (ptrBits (h + 1)) (val a) t = bitOfNat (ptrBits (h + 1)) w t), e a) =
        target := by
      rw [Finset.sum_filter, Fin.sum_univ_three]
      have hbit_iff : ∀ a : Fin 3,
          (∀ t ∈ List.finRange (ptrBits (h + 1)),
            bitOfNat (ptrBits (h + 1)) (val a) t = bitOfNat (ptrBits (h + 1)) w t) ↔
          val a = w := by
        intro a
        have halt : val a < 2 ^ ptrBits (h + 1) := by
          have hp := lt_two_pow_ptrBits (h + 1)
          fin_cases a <;> dsimp [val] <;> omega
        constructor
        · intro hall
          have heq : bitOfNat (ptrBits (h + 1)) (val a) = bitOfNat (ptrBits (h + 1)) w :=
            funext fun t => hall t (List.mem_finRange t)
          have := congrArg decodeNat heq
          rwa [decodeNat_bitOfNat halt, decodeNat_bitOfNat hw] at this
        · intro heq t _; rw [heq]
      simp_rw [hbit_iff]
      dsimp [e, val, target]
      by_cases hw0 : w = 0
      · subst hw0; simp
      · by_cases hw1 : w = j.val + 1
        · subst hw1; simp
        · by_cases hw2 : w = j.val + 2
          · subst hw2; simp
          · simp [hw0, hw1, hw2, Ne.symm hw0, Ne.symm hw1, Ne.symm hw2]
    rw [hprod_eq, htarg_eq] at hbf
    exact hbf
  -- Block reduction for last row u = (h, j) with j ≤ h
  have hblock_last : ∀ (j : Fin (h + 1)) (w : ℕ) (hw : w < 2 ^ ptrBits (h + 1))
      (m : MvPolynomial (PyramidVertex h) R),
      m.totalDegree + ptrBits (h + 1) + 2 ≤ h + 1 →
      let last : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
      let v : PyramidVertex h := ⟨0, j.val, by omega⟩
      let target : MvPolynomial (PyramidVertex h) R :=
        if w = 0 then MvPolynomial.X v else if w = 1 then 1 - MvPolynomial.X v else 0
      φ.lin (m * (sub ((blockNeClause (sodSuccVar (last, j)) w).toBoolPoly R) - target)) = 0 := by
    intro j w hw m hm last v target
    let e : Fin 2 → MvPolynomial (PyramidVertex h) R := ![MvPolynomial.X v, 1 - MvPolynomial.X v]
    let val : Fin 2 → ℕ := ![0, 1]
    have he_deg : ∀ a ∈ (Finset.univ : Finset (Fin 2)), (e a).totalDegree ≤ 1 := by
      intro a _
      fin_cases a
      · exact hXdeg v
      · exact h1Xdeg v
    have hidem : ∀ a ∈ (Finset.univ : Finset (Fin 2)),
        ∀ p : MvPolynomial (PyramidVertex h) R, p.totalDegree + 1 + 1 ≤ h + 1 →
        φ.lin (p * (e a * e a - e a)) = 0 := by
      intro a _ p hp
      fin_cases a
      · exact hbool_zero v p (by omega)
      · have halg : (1 - MvPolynomial.X v : MvPolynomial _ R) * (1 - MvPolynomial.X v) -
            (1 - MvPolynomial.X v) = MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v := by
          ring
        change φ.lin (p * ((1 - MvPolynomial.X v) * (1 - MvPolynomial.X v) -
          (1 - MvPolynomial.X v))) = 0
        rw [halg]; exact hbool_zero v p (by omega)
    have horth : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ b ∈ (Finset.univ : Finset (Fin 2)),
        a ≠ b → ∀ p : MvPolynomial (PyramidVertex h) R, p.totalDegree + 1 + 1 ≤ h + 1 →
        φ.lin (p * (e a * e b)) = 0 := by
      intro a _ b _ hab p hp
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · have halg : MvPolynomial.X v * (1 - MvPolynomial.X v : MvPolynomial _ R) =
            -(MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) := by ring
        change φ.lin (p * (MvPolynomial.X v * (1 - MvPolynomial.X v))) = 0
        rw [halg, mul_neg, map_neg, hbool_zero v p (by omega), neg_zero]
      · have halg : (1 - MvPolynomial.X v : MvPolynomial _ R) * MvPolynomial.X v =
            -(MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) := by ring
        change φ.lin (p * ((1 - MvPolynomial.X v) * MvPolynomial.X v)) = 0
        rw [halg, mul_neg, map_neg, hbool_zero v p (by omega), neg_zero]
      · exact (hab rfl).elim
    have hsum1 : (∑ a : Fin 2, e a) = 1 := by rw [Fin.sum_univ_two]; dsimp [e]; ring
    have hbf := nsDesign_orthog_bit_filter φ (S := Finset.univ) (e := e) (d₀ := 1)
      he_deg hidem horth val w (List.finRange (ptrBits (h + 1))) Finset.univ le_rfl m
      (by simp only [List.length_finRange]; omega)
    dsimp only at hbf
    rw [hsum1, one_mul] at hbf
    have hjle : j.val ≤ last.val := by dsimp [last]; omega
    have hnotlt : ¬ last.val < h := by dsimp [last]; omega
    have hprod_eq :
        ((List.finRange (ptrBits (h + 1))).map fun t =>
          if bitOfNat (ptrBits (h + 1)) w t then
            ∑ a ∈ Finset.univ.filter (fun a : Fin 2 => bitOfNat (ptrBits (h + 1)) (val a) t), e a
          else
            1 - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 => bitOfNat (ptrBits (h + 1)) (val a) t),
              e a).prod =
        sub ((blockNeClause (sodSuccVar (last, j)) w).toBoolPoly R) := by
      rw [toBoolPoly_blockNeClause, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      have hg : (∑ a ∈ Finset.univ.filter
          (fun a : Fin 2 => bitOfNat (ptrBits (h + 1)) (val a) t), e a) =
          sodSubstVar R h (sodSuccVar (last, j) t) := by
        rw [Finset.sum_filter, Fin.sum_univ_two]
        have hb0 : bitOfNat (ptrBits (h + 1)) 0 t = false := by simp [bitOfNat_apply]
        have hv_eq : (⟨h - last.val, j.val, by omega⟩ : PyramidVertex h) = v := by
          ext <;> dsimp [last, v]; omega
        simp [e, val, hb0, sodSubstVar, sodSuccVar, hjle, hnotlt, hv_eq]
      dsimp only [Function.comp_def]
      rw [hg]
      split_ifs <;> simp [sub, MvPolynomial.bind₁_X_right]
    have htarg_eq :
        (∑ a ∈ Finset.univ.filter (fun a : Fin 2 =>
          ∀ t ∈ List.finRange (ptrBits (h + 1)),
            bitOfNat (ptrBits (h + 1)) (val a) t = bitOfNat (ptrBits (h + 1)) w t), e a) =
        target := by
      rw [Finset.sum_filter, Fin.sum_univ_two]
      have hbit_iff : ∀ a : Fin 2,
          (∀ t ∈ List.finRange (ptrBits (h + 1)),
            bitOfNat (ptrBits (h + 1)) (val a) t = bitOfNat (ptrBits (h + 1)) w t) ↔
          val a = w := by
        intro a
        have halt : val a < 2 ^ ptrBits (h + 1) := by
          have hp := lt_two_pow_ptrBits (h + 1)
          fin_cases a <;> dsimp [val] <;> omega
        constructor
        · intro hall
          have heq : bitOfNat (ptrBits (h + 1)) (val a) = bitOfNat (ptrBits (h + 1)) w :=
            funext fun t => hall t (List.mem_finRange t)
          have := congrArg decodeNat heq
          rwa [decodeNat_bitOfNat halt, decodeNat_bitOfNat hw] at this
        · intro heq t _; rw [heq]
      simp_rw [hbit_iff]
      dsimp [e, val, target]
      by_cases hw0 : w = 0
      · subst hw0; simp
      · by_cases hw1 : w = 1
        · subst hw1; simp
        · simp [hw0, hw1, Ne.symm hw0, Ne.symm hw1]
    rw [hprod_eq, htarg_eq] at hbf
    exact hbf
  -- Block reduction for out-of-pyramid node j > r
  have hblock_out : ∀ (r j : Fin (h + 1)) (hjr : ¬ j.val ≤ r.val)
      (w : ℕ) (hw : w < 2 ^ ptrBits (h + 1)),
      sub ((blockNeClause (sodSuccVar (r, j)) w).toBoolPoly R) = if w = 0 then 1 else 0 := by
    intro r j hjr w hw
    rw [toBoolPoly_blockNeClause, map_list_prod, List.map_map]
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      refine List.prod_eq_one fun p hp => ?_
      rw [List.mem_map] at hp
      rcases hp with ⟨t, _, rfl⟩
      have hb0 : bitOfNat (ptrBits (h + 1)) 0 t = false := by simp [bitOfNat_apply]
      simp [hb0, sub, MvPolynomial.bind₁_X_right, sodSubstVar, sodSuccVar, hjr]
    · rw [ite_eq_right_iff.mpr (fun h => (hw0 h).elim)]
      have hex : ∃ t : Fin (ptrBits (h + 1)), bitOfNat (ptrBits (h + 1)) w t = true := by
        by_contra hno
        push Not at hno
        have hall0 : bitOfNat (ptrBits (h + 1)) w = fun _ => false :=
          funext fun t => Bool.eq_false_iff.mpr (hno t)
        have hdec := decodeNat_bitOfNat hw
        rw [hall0] at hdec
        simp [decodeNat_eq_sum] at hdec
        exact hw0 hdec.symm
      rcases hex with ⟨t₀, ht₀⟩
      refine List.prod_eq_zero ?_
      rw [List.mem_map]
      refine ⟨t₀, List.mem_finRange t₀, ?_⟩
      simp [ht₀, sub, MvPolynomial.bind₁_X_right, sodSubstVar, sodSuccVar, hjr]
  -- Helper: pyramid pebbling clauses vanish under φ.lin
  have hpeb_top : ∀ m : MvPolynomial (PyramidVertex h) R, m.totalDegree + 1 ≤ h + 1 →
      φ.lin (m * MvPolynomial.X (PyramidVertex.top h)) = 0 := by
    intro m hm
    have hmem : Clause.toBoolPoly R [(PyramidVertex.top h, false)] ∈
        (pyramidPebblingCNF h).toBoolPolys R ++ Algebraic.boolAxioms (PyramidVertex h) R :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_pyramidPebblingCNF_top h, rfl⟩)
    have hpoly : Clause.toBoolPoly R [(PyramidVertex.top h, false)] =
        MvPolynomial.X (PyramidVertex.top h) := by
      simp [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly]
    rw [← hpoly]
    have hdeg_c := Clause.totalDegree_toBoolPoly_le (R := R) [(PyramidVertex.top h, false)]
    simp only [List.length_cons, List.length_nil] at hdeg_c
    exact φ.map_mul_axiom _ hmem m (by omega)
  have hpeb_src : ∀ (v : PyramidVertex h), v.level = 0 →
      ∀ m : MvPolynomial (PyramidVertex h) R, m.totalDegree + 1 ≤ h + 1 →
      φ.lin (m * (1 - MvPolynomial.X v)) = 0 := by
    intro v hlv m hm
    have hmem : Clause.toBoolPoly R [(v, true)] ∈
        (pyramidPebblingCNF h).toBoolPolys R ++ Algebraic.boolAxioms (PyramidVertex h) R :=
      List.mem_append_left _ (List.mem_map.mpr ⟨[(v, true)], mem_pyramidPebblingCNF_src v hlv, rfl⟩)
    have hpoly : Clause.toBoolPoly R [(v, true)] = 1 - MvPolynomial.X v := by
      simp [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly]
    rw [← hpoly]
    have hdeg_c := Clause.totalDegree_toBoolPoly_le (R := R) [(v, true)]
    simp only [List.length_cons, List.length_nil] at hdeg_c
    exact φ.map_mul_axiom _ hmem m (by omega)
  have hpeb_int : ∀ (v : PyramidVertex h) (hlv : 0 < v.level)
      (m : MvPolynomial (PyramidVertex h) R), m.totalDegree + 3 ≤ h + 1 →
      let u₁ : PyramidVertex h := ⟨v.level - 1, v.pos, by have := v.le; omega⟩
      let u₂ : PyramidVertex h := ⟨v.level - 1, v.pos + 1, by have := v.le; omega⟩
      φ.lin (m * ((1 - MvPolynomial.X v) * MvPolynomial.X u₁ * MvPolynomial.X u₂)) = 0 := by
    intro v hlv m hm u₁ u₂
    have hmem : Clause.toBoolPoly R [(u₁, false), (u₂, false), (v, true)] ∈
        (pyramidPebblingCNF h).toBoolPolys R ++ Algebraic.boolAxioms (PyramidVertex h) R :=
      List.mem_append_left _ (List.mem_map.mpr
        ⟨[(u₁, false), (u₂, false), (v, true)], mem_pyramidPebblingCNF_int v hlv, rfl⟩)
    have hpoly : Clause.toBoolPoly R [(u₁, false), (u₂, false), (v, true)] =
        (1 - MvPolynomial.X v) * MvPolynomial.X u₁ * MvPolynomial.X u₂ := by
      simp only [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly,
        Bool.false_eq_true, ↓reduceIte]
      ring
    rw [← hpoly]
    have hdeg_c := Clause.totalDegree_toBoolPoly_le (R := R) [(u₁, false), (u₂, false), (v, true)]
    simp only [List.length_cons, List.length_nil] at hdeg_c
    exact φ.map_mul_axiom _ hmem m (by omega)
  refine ⟨φ.lin.comp sub.toLinearMap, ?_, ?_⟩
  · simp [φ.map_one]
  · intro f hf q hdeg
    have hqdeg : (sub q).totalDegree ≤ 2 * d := le_trans (hsub_deg q) (by omega)
    change φ.lin (sub (q * f)) = 0
    rw [map_mul]
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · simp only [CNF.toBoolPolys, List.mem_map] at hf
      rcases hf with ⟨c, hc, rfl⟩
      unfold sodCNF at hc
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with (⟨w, hw, rfl⟩ | ⟨j, k, rfl⟩) | ⟨r, hr⟩
      · -- Source clause at (0, 0)
        have hwlt : w < 2 ^ ptrBits (h + 1) := by
          simp only [sodNullVals, List.mem_cons, List.mem_filter, List.mem_range] at hw
          rcases hw with rfl | ⟨h1, _⟩
          · exact Nat.two_pow_pos _
          · exact h1
        have hbi := hblock_int ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩ le_rfl
          (Nat.pos_of_ne_zero hh)
          w hwlt (sub q) (by omega)
        have htop_eq : (⟨h - 0, 0, by omega⟩ : PyramidVertex h) = PyramidVertex.top h := by
          ext <;> simp [PyramidVertex.top]
        have hnot1 : w ≠ 1 := by
          simp only [sodNullVals, List.mem_cons, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at hw
          rcases hw with rfl | ⟨_, hgt⟩ <;> omega
        have hnot2 : w ≠ 2 := by
          simp only [sodNullVals, List.mem_cons, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at hw
          rcases hw with rfl | ⟨_, hgt⟩ <;> omega
        by_cases hw0 : w = 0
        · subst hw0
          simp only [↓reduceIte, htop_eq] at hbi
          have hcomb : sub q * sub ((blockNeClause (sodSuccVar (⟨0, Nat.succ_pos h⟩,
                ⟨0, Nat.succ_pos h⟩)) 0).toBoolPoly R) =
              sub q * (sub ((blockNeClause (sodSuccVar (⟨0, Nat.succ_pos h⟩,
                ⟨0, Nat.succ_pos h⟩)) 0).toBoolPoly R) - MvPolynomial.X (PyramidVertex.top h)) +
              sub q * MvPolynomial.X (PyramidVertex.top h) := by ring
          rw [hcomb, map_add, hbi, hpeb_top (sub q) (by omega), add_zero]
        · simp only [hw0, hnot1, hnot2, ↓reduceIte, sub_zero] at hbi
          exact hbi
      · -- Last row clause at (h, j), value k + 1
        have hklt : k.val + 1 < 2 ^ ptrBits (h + 1) :=
          lt_of_le_of_lt k.isLt (lt_two_pow_ptrBits (h + 1))
        have hbl := hblock_last j (k.val + 1) hklt (sub q) (by omega)
        have hlast_eq : (⟨h + 1 - 1, Nat.sub_lt (Nat.succ_pos h) zero_lt_one⟩ : Fin (h + 1)) =
            ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (by simp)
        rw [hlast_eq]
        by_cases hk0 : k.val = 0
        · simp only [hk0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hbl ⊢
          have hcomb : sub q * sub ((blockNeClause (sodSuccVar (⟨h, Nat.lt_succ_self h⟩, j))
                (0 + 1)).toBoolPoly R) =
              sub q * (sub ((blockNeClause (sodSuccVar (⟨h, Nat.lt_succ_self h⟩, j))
                (0 + 1)).toBoolPoly R) - (1 - MvPolynomial.X ⟨0, j.val, by omega⟩)) +
              sub q * (1 - MvPolynomial.X ⟨0, j.val, by omega⟩) := by ring
          rw [hcomb, map_add, hbl, hpeb_src ⟨0, j.val, by omega⟩ rfl (sub q) (by omega), add_zero]
        · have hne0 : k.val + 1 ≠ 0 := by omega
          have hne1 : k.val + 1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceIte, sub_zero] at hbl
          exact hbl
      · -- Proper sink clause on row r < h
        split_ifs at hr with hrlt
        · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hr
          rcases hr with ⟨j, k, w, hw, rfl⟩
          rw [Clause.toBoolPoly_append, map_mul sub]
          have hklt : k.val + 1 < 2 ^ ptrBits (h + 1) :=
            lt_of_le_of_lt k.isLt (lt_two_pow_ptrBits (h + 1))
          have hwlt : w < 2 ^ ptrBits (h + 1) := by
            simp only [sodNullVals, List.mem_cons, List.mem_filter, List.mem_range] at hw
            rcases hw with rfl | ⟨h1, _⟩
            · exact Nat.two_pow_pos _
            · exact h1
          have hdeg_w :
              (sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)).totalDegree
                ≤ 2 * ptrBits (h + 1) := by
            have h1 := hsub_deg ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)
            have h2 := Clause.totalDegree_toBoolPoly_le (R := R)
              (blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w)
            rw [length_blockNeClause] at h2
            omega
          by_cases hjr : j.val ≤ r.val
          · have hbi := hblock_int r j hjr (by omega) (k.val + 1) hklt
              (sub q * sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R))
              (by
                have := MvPolynomial.totalDegree_mul (sub q)
                  (sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R))
                omega)
            let v : PyramidVertex h := ⟨h - r.val, j.val, by omega⟩
            let u₁ : PyramidVertex h := ⟨h - r.val - 1, j.val, by omega⟩
            let e1 : MvPolynomial (PyramidVertex h) R :=
              (1 - MvPolynomial.X v) * (1 - MvPolynomial.X u₁)
            let e2 : MvPolynomial (PyramidVertex h) R :=
              (1 - MvPolynomial.X v) * MvPolynomial.X u₁
            have hne0 : k.val + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte] at hbi
            -- Split on k = j, k = j + 1, or neither
            by_cases hkj : k.val = j.val
            · have hkj1 : k.val + 1 = j.val + 1 := by omega
              rw [ite_eq_left_iff.mpr (fun h => (h hkj1).elim)] at hbi
              -- Now reduce the second block at (r + 1, k) for w ∈ sodNullVals!
              have hsecond :
                  φ.lin ((sub q * e1) *
                    sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) =
                  0 := by
                have he1_deg : (sub q * e1).totalDegree ≤ 2 * d + 2 := by
                  have h1 := MvPolynomial.totalDegree_mul (sub q) e1
                  have he1_td : e1.totalDegree ≤ 2 := by
                    dsimp only [e1]
                    have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v : MvPolynomial _ R)
                      (1 - MvPolynomial.X u₁)
                    have := h1Xdeg v; have := h1Xdeg u₁; omega
                  omega
                have hk_next : k.val ≤ r.val + 1 := by omega
                have hnot12 : ∀ a : ℕ, a ≤ h + 1 → a > 0 → w ≠ a := by
                  intro a ha ha0
                  simp only [sodNullVals, List.mem_cons, List.mem_filter, List.mem_range,
                    decide_eq_true_eq] at hw
                  rcases hw with rfl | ⟨_, hgt⟩ <;> omega
                by_cases hr1 : r.val + 1 < h
                · have hb2 := hblock_int ⟨r.val + 1, hrlt⟩ k hk_next hr1 w hwlt (sub q * e1)
                    (by omega)
                  have hu1_eq : (⟨h - (r.val + 1), k.val, by omega⟩ : PyramidVertex h) = u₁ := by
                    ext <;> dsimp [u₁] <;> omega
                  by_cases hw0 : w = 0
                  · subst hw0
                    simp only [↓reduceIte, hu1_eq] at hb2
                    have hkill : φ.lin ((sub q * e1) * MvPolynomial.X u₁) = 0 := by
                      have halg : (sub q * e1) * MvPolynomial.X u₁ =
                          (-(sub q * (1 - MvPolynomial.X v))) *
                            (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by
                        dsimp [e1]; ring
                      rw [halg]
                      have hd1 : (-(sub q * (1 - MvPolynomial.X v))).totalDegree + 2 ≤ h + 1 := by
                        rw [MvPolynomial.totalDegree_neg]
                        have := MvPolynomial.totalDegree_mul (sub q) (1 - MvPolynomial.X v)
                        have := h1Xdeg v; omega
                      exact hbool_zero u₁ _ hd1
                    have hcomb : (sub q * e1) *
                          sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) 0).toBoolPoly R) =
                        (sub q * e1) * (sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k))
                          0).toBoolPoly R) - MvPolynomial.X u₁) +
                        (sub q * e1) * MvPolynomial.X u₁ := by ring
                    rw [hcomb, map_add, hb2, hkill, add_zero]
                  · have hne1 := hnot12 (k.val + 1) (by omega) (by omega)
                    have hne2 := hnot12 (k.val + 2) (by omega) (by omega)
                    simp only [hw0, hne1, hne2, ↓reduceIte, sub_zero] at hb2
                    exact hb2
                · have hr_eq : (⟨r.val + 1, hrlt⟩ : Fin (h + 1)) = ⟨h, Nat.lt_succ_self h⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hr_eq]
                  have hb2 := hblock_last k w hwlt (sub q * e1) (by omega)
                  have hu1_eq : (⟨0, k.val, by omega⟩ : PyramidVertex h) = u₁ := by
                    ext <;> dsimp [u₁] <;> omega
                  by_cases hw0 : w = 0
                  · subst hw0
                    simp only [↓reduceIte, hu1_eq] at hb2
                    have hkill : φ.lin ((sub q * e1) * MvPolynomial.X u₁) = 0 := by
                      have halg : (sub q * e1) * MvPolynomial.X u₁ =
                          (-(sub q * (1 - MvPolynomial.X v))) *
                            (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by
                        dsimp [e1]; ring
                      rw [halg]
                      have hd1 : (-(sub q * (1 - MvPolynomial.X v))).totalDegree + 2 ≤ h + 1 := by
                        rw [MvPolynomial.totalDegree_neg]
                        have := MvPolynomial.totalDegree_mul (sub q) (1 - MvPolynomial.X v)
                        have := h1Xdeg v; omega
                      exact hbool_zero u₁ _ hd1
                    have hcomb : (sub q * e1) *
                          sub ((blockNeClause (sodSuccVar (⟨h, Nat.lt_succ_self h⟩, k))
                            0).toBoolPoly R) =
                        (sub q * e1) *
                          (sub ((blockNeClause (sodSuccVar (⟨h, Nat.lt_succ_self h⟩, k))
                            0).toBoolPoly R) - MvPolynomial.X u₁) +
                        (sub q * e1) * MvPolynomial.X u₁ := by ring
                    rw [hcomb, map_add, hb2, hkill, add_zero]
                  · have hne1 := hnot12 1 (by omega) (by omega)
                    simp only [hw0, hne1, ↓reduceIte, sub_zero] at hb2
                    exact hb2
              have hcomb :
                  sub q * (sub ((blockNeClause (sodSuccVar (r, j)) (k.val + 1)).toBoolPoly R) *
                    sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) =
                  (sub q *
                    sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) *
                    (sub ((blockNeClause (sodSuccVar (r, j)) (k.val + 1)).toBoolPoly R) - e1) +
                  (sub q * e1) *
                    sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R) := by
                ring
              rw [hcomb, map_add, hbi, hsecond, add_zero]
            · by_cases hkj2 : k.val = j.val + 1
              · have hne1 : k.val + 1 ≠ j.val + 1 := by omega
                have heq2 : k.val + 1 = j.val + 2 := by omega
                rw [ite_eq_right_iff.mpr (fun h => (hne1 h).elim),
                  ite_eq_left_iff.mpr (fun h => (h heq2).elim)] at hbi
                let u₂ : PyramidVertex h := ⟨h - r.val - 1, j.val + 1, by omega⟩
                have hsecond :
                    φ.lin ((sub q * e2) *
                      sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) =
                    0 := by
                  have he2_deg : (sub q * e2).totalDegree ≤ 2 * d + 2 := by
                    have h1 := MvPolynomial.totalDegree_mul (sub q) e2
                    have he2_td : e2.totalDegree ≤ 2 := by
                      dsimp only [e2]
                      have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v : MvPolynomial _ R)
                        (MvPolynomial.X u₁)
                      have := h1Xdeg v; have := hXdeg u₁; omega
                    omega
                  have hk_next : k.val ≤ r.val + 1 := by omega
                  have hnot12 : ∀ a : ℕ, a ≤ h + 1 → a > 0 → w ≠ a := by
                    intro a ha ha0
                    simp only [sodNullVals, List.mem_cons, List.mem_filter, List.mem_range,
                      decide_eq_true_eq] at hw
                    rcases hw with rfl | ⟨_, hgt⟩ <;> omega
                  have hkill_u2 : φ.lin ((sub q * e2) * MvPolynomial.X u₂) = 0 := by
                    have hvpos : 0 < v.level := by dsimp [v]; omega
                    rw [mul_assoc]
                    have hu1_eq : (⟨v.level - 1, v.pos, by have := v.le; omega⟩ : PyramidVertex h) =
                        u₁ := by ext <;> dsimp [v, u₁]
                    have hu2_eq : (⟨v.level - 1, v.pos + 1, by have := v.le; omega⟩ :
                        PyramidVertex h) = u₂ := by ext <;> dsimp [v, u₂]
                    simpa [e2, hu1_eq, hu2_eq] using hpeb_int v hvpos (sub q) (by omega)
                  by_cases hr1 : r.val + 1 < h
                  · have hb2 := hblock_int ⟨r.val + 1, hrlt⟩ k hk_next hr1 w hwlt (sub q * e2)
                      (by omega)
                    have hu2_eq : (⟨h - (r.val + 1), k.val, by omega⟩ : PyramidVertex h) = u₂ := by
                      ext <;> dsimp [u₂] <;> omega
                    by_cases hw0 : w = 0
                    · subst hw0
                      simp only [↓reduceIte, hu2_eq] at hb2
                      have hcomb : (sub q * e2) *
                            sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k))
                              0).toBoolPoly R) =
                          (sub q * e2) *
                            (sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k))
                              0).toBoolPoly R) - MvPolynomial.X u₂) +
                          (sub q * e2) * MvPolynomial.X u₂ := by ring
                      rw [hcomb, map_add, hb2, hkill_u2, add_zero]
                    · have hne1' := hnot12 (k.val + 1) (by omega) (by omega)
                      have hne2' := hnot12 (k.val + 2) (by omega) (by omega)
                      simp only [hw0, hne1', hne2', ↓reduceIte, sub_zero] at hb2
                      exact hb2
                  · have hr_eq : (⟨r.val + 1, hrlt⟩ : Fin (h + 1)) = ⟨h, Nat.lt_succ_self h⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [hr_eq]
                    have hb2 := hblock_last k w hwlt (sub q * e2) (by omega)
                    have hu2_eq : (⟨0, k.val, by omega⟩ : PyramidVertex h) = u₂ := by
                      ext <;> dsimp [u₂] <;> omega
                    by_cases hw0 : w = 0
                    · subst hw0
                      simp only [↓reduceIte, hu2_eq] at hb2
                      have hcomb : (sub q * e2) *
                            sub ((blockNeClause (sodSuccVar (⟨h, Nat.lt_succ_self h⟩, k))
                              0).toBoolPoly R) =
                          (sub q * e2) *
                            (sub ((blockNeClause (sodSuccVar (⟨h, Nat.lt_succ_self h⟩, k))
                              0).toBoolPoly R) - MvPolynomial.X u₂) +
                          (sub q * e2) * MvPolynomial.X u₂ := by ring
                      rw [hcomb, map_add, hb2, hkill_u2, add_zero]
                    · have hne1' := hnot12 1 (by omega) (by omega)
                      simp only [hw0, hne1', ↓reduceIte, sub_zero] at hb2
                      exact hb2
                have hcomb :
                    sub q * (sub ((blockNeClause (sodSuccVar (r, j)) (k.val + 1)).toBoolPoly R) *
                      sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) =
                    (sub q *
                      sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) *
                      (sub ((blockNeClause (sodSuccVar (r, j)) (k.val + 1)).toBoolPoly R) - e2) +
                    (sub q * e2) *
                      sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R) := by
                  ring
                rw [hcomb, map_add, hbi, hsecond, add_zero]
              · have hne1 : k.val + 1 ≠ j.val + 1 := by omega
                have hne2 : k.val + 1 ≠ j.val + 2 := by omega
                simp only [hne1, hne2, ↓reduceIte, sub_zero] at hbi
                have hcomm :
                    sub q * (sub ((blockNeClause (sodSuccVar (r, j)) (k.val + 1)).toBoolPoly R) *
                      sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) =
                    (sub q *
                      sub ((blockNeClause (sodSuccVar (⟨r.val + 1, hrlt⟩, k)) w).toBoolPoly R)) *
                      sub ((blockNeClause (sodSuccVar (r, j)) (k.val + 1)).toBoolPoly R) := by ring
                rw [hcomm]; exact hbi
          · -- Out of pyramid: j > r ⟹ first block evaluates identically to 0!
            rw [hblock_out r j hjr (k.val + 1) hklt]
            simp
        · simp at hr
    · -- Boolean axiom X (u, t)^2 - X (u, t)
      rw [Algebraic.mem_boolAxioms] at hf
      rcases hf with ⟨⟨⟨r, j⟩, t⟩, rfl⟩
      have hsubX : sub (MvPolynomial.X ((r, j), t)) = sodSubstVar R h ((r, j), t) :=
        MvPolynomial.bind₁_X_right _ _
      simp only [Algebraic.boolAxiom, sq, map_sub, map_mul, hsubX]
      dsimp only [sodSubstVar]
      split_ifs with hjr hr hb1 hb2
      all_goals try simp only [mul_zero, sub_self, map_zero, add_zero, zero_add]
      · -- (e1 + e2)^2 - (e1 + e2) where e1 + e2 = 1 - X v!
        set v : PyramidVertex h := ⟨h - r.val, j.val, by omega⟩
        set u₁ : PyramidVertex h := ⟨h - r.val - 1, j.val, by omega⟩
        have halg :
            ((1 - (MvPolynomial.X v : MvPolynomial (PyramidVertex h) R)) * (1 - MvPolynomial.X u₁) +
              (1 - MvPolynomial.X v) * MvPolynomial.X u₁) *
            ((1 - MvPolynomial.X v) * (1 - MvPolynomial.X u₁) +
              (1 - MvPolynomial.X v) * MvPolynomial.X u₁) -
            ((1 - MvPolynomial.X v) * (1 - MvPolynomial.X u₁) +
              (1 - MvPolynomial.X v) * MvPolynomial.X u₁) =
            MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v := by ring
        rw [halg]
        exact hbool_zero v (sub q) (by omega)
      · -- e1^2 - e1
        set v : PyramidVertex h := ⟨h - r.val, j.val, by omega⟩
        set u₁ : PyramidVertex h := ⟨h - r.val - 1, j.val, by omega⟩
        have halg :
            sub q * (((1 - (MvPolynomial.X v : MvPolynomial (PyramidVertex h) R)) *
                (1 - MvPolynomial.X u₁)) *
              ((1 - MvPolynomial.X v) * (1 - MvPolynomial.X u₁)) -
              (1 - MvPolynomial.X v) * (1 - MvPolynomial.X u₁)) =
            (sub q * ((1 - MvPolynomial.X u₁) * (1 - MvPolynomial.X u₁))) *
              (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) +
            (sub q * (1 - MvPolynomial.X v)) *
              (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by ring
        rw [halg, map_add]
        have hd1 : (sub q *
            ((1 - MvPolynomial.X u₁) * (1 - MvPolynomial.X u₁))).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul (sub q)
            ((1 - MvPolynomial.X u₁) * (1 - MvPolynomial.X u₁))
          have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X u₁ : MvPolynomial _ R)
            (1 - MvPolynomial.X u₁)
          have := h1Xdeg u₁; omega
        have hd2 : (sub q * (1 - MvPolynomial.X v)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul (sub q) (1 - MvPolynomial.X v)
          have := h1Xdeg v; omega
        rw [hbool_zero v _ hd1, hbool_zero u₁ _ hd2, add_zero]
      · -- e2^2 - e2
        set v : PyramidVertex h := ⟨h - r.val, j.val, by omega⟩
        set u₁ : PyramidVertex h := ⟨h - r.val - 1, j.val, by omega⟩
        have halg :
            sub q * (((1 - (MvPolynomial.X v : MvPolynomial (PyramidVertex h) R)) *
                MvPolynomial.X u₁) *
              ((1 - MvPolynomial.X v) * MvPolynomial.X u₁) -
              (1 - MvPolynomial.X v) * MvPolynomial.X u₁) =
            (sub q * (MvPolynomial.X u₁ * MvPolynomial.X u₁)) *
              (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) +
            (sub q * (1 - MvPolynomial.X v)) *
              (MvPolynomial.X u₁ * MvPolynomial.X u₁ - MvPolynomial.X u₁) := by ring
        rw [halg, map_add]
        have hd1 : (sub q * (MvPolynomial.X u₁ * MvPolynomial.X u₁)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul (sub q) (MvPolynomial.X u₁ * MvPolynomial.X u₁)
          have := MvPolynomial.totalDegree_mul (MvPolynomial.X u₁ : MvPolynomial _ R)
            (MvPolynomial.X u₁)
          have := hXdeg u₁; omega
        have hd2 : (sub q * (1 - MvPolynomial.X v)).totalDegree + 2 ≤ h + 1 := by
          have := MvPolynomial.totalDegree_mul (sub q) (1 - MvPolynomial.X v)
          have := h1Xdeg v; omega
        rw [hbool_zero v _ hd1, hbool_zero u₁ _ hd2, add_zero]
      · -- (1 - X v)^2 - (1 - X v) = X v^2 - X v
        set v : PyramidVertex h := ⟨h - r.val, j.val, by omega⟩
        have halg : (1 - MvPolynomial.X v : MvPolynomial _ R) * (1 - MvPolynomial.X v) -
            (1 - MvPolynomial.X v) = MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v := by
          ring
        rw [halg]
        exact hbool_zero v (sub q) (by omega)

/-- Characteristic-independent `F`-NS degree lower bound for `sodCNF (h + 1)` (`Ω(h)`). -/
public theorem sodCNF_not_ns_refutable (R : Type*) [CommRing R] [Nontrivial R]
    (h d : ℕ) (hh : h ≠ 0) (hd : 2 * d + 4 * ptrBits (h + 1) + 6 ≤ h + 1) :
    ¬ NS.RefutableInDegree
        ((sodCNF (h + 1)).toBoolPolys R ++ Algebraic.boolAxioms (SoDVar (h + 1)) R) d :=
  not_refutableInDegree_of_nsDesign (sodCNFDesign R h d hh hd) (Nat.lt_succ_self d)

end

end Papers.arxiv_2205_02168
