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

public import Papers.arxiv_2210_15642.SingleConstant
public import Papers.arxiv_2210_15642.DiophantineCM3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import TauCeti.ModelTheory.Encoding.BoundedFormula

/-!
# Diophantine sets in `Σ₁` over a binary alphabet and Observation `thm:magicConstantUndecidable`

This module derives the binary-alphabet (`|A| ≥ 2`) undecidability results used in Section 5 of
Baumann–Ganardi–Thinniyam–Zetzsche unconditionally under standard Lean axioms:

* `sigma1_of_dioph_basicConsts`, `sigma1_of_dioph_magicWord`,
  `exists_undecidable_unary_sigma1_single_const`: every Diophantine set `K ⊆ ℕ` yields a
  `Σ₁`-definable unary language `{a^n | n ∈ K}` over `(A*, ≼, W)` for a single magic constant `W`
  (Halfon–Schnoebelen–Zetzsche 2017, Theorem 3.5).
* `orderBoundedFormulaCode`, `orderFormulaCode`, `orderFormulaCode_injective`: canonical Gödel
  encoding of pure `Language.order` formulas via `TauCeti.ModelTheory.Encoding.BoundedFormula`.
* `exists_magicConstant_sigma1_pure_undecidable` (**Observation `thm:magicConstantUndecidable`**):
  for every finite alphabet `A` with `|A| ≥ 2`, there exists `W ∈ A*` such that deciding whether
  `W` satisfies a given pure `Σ₁`-formula `φ(x)` over `(A*, ≼)` is undecidable.
-/

public section

namespace Papers.arxiv_2210_15642

open FirstOrder FirstOrder.Language

section DiophToSigma1

/-- Non-negative polynomial expressions over `m` variables. -/
private inductive NatPoly (m : ℕ) where
  | var (i : Fin m) : NatPoly m
  | const (c : ℕ) : NatPoly m
  | add (p q : NatPoly m) : NatPoly m
  | mul (p q : NatPoly m) : NatPoly m

private def NatPoly.eval {m : ℕ} : NatPoly m → (Fin m → ℕ) → ℕ
  | .var i, v => v i
  | .const c, _ => c
  | .add p q, v => p.eval v + q.eval v
  | .mul p q, v => p.eval v * q.eval v

private def NatPoly.mapVars {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) : NatPoly m₁ → NatPoly m₂
  | .var i => .var (f i)
  | .const c => .const c
  | .add p q => .add (p.mapVars f) (q.mapVars f)
  | .mul p q => .mul (p.mapVars f) (q.mapVars f)

private theorem NatPoly.eval_mapVars {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) (p : NatPoly m₁)
    (v : Fin m₂ → ℕ) : (p.mapVars f).eval v = p.eval (v ∘ f) := by
  induction p with
  | var i => rfl
  | const c => rfl
  | add p q ihp ihq => simp [NatPoly.mapVars, NatPoly.eval, ihp, ihq]
  | mul p q ihp ihq => simp [NatPoly.mapVars, NatPoly.eval, ihp, ihq]

/-- Every `Dioph.Poly γ` depends on finitely many coordinates and splits as `P - Q` for two
non-negative `NatPoly` expressions. -/
private theorem poly_eq_natPoly_sub {γ : Type*} (p : Poly γ) :
    ∃ (m : ℕ) (idx : Fin m → γ) (P Q : NatPoly m),
      ∀ v : γ → ℕ, p v = (P.eval (v ∘ idx) : ℤ) - (Q.eval (v ∘ idx) : ℤ) := by
  refine Poly.induction
    (C := fun p => ∃ (m : ℕ) (idx : Fin m → γ) (P Q : NatPoly m),
      ∀ v : γ → ℕ, p v = (P.eval (v ∘ idx) : ℤ) - (Q.eval (v ∘ idx) : ℤ))
    ?_ ?_ ?_ ?_ p
  · intro i
    exact ⟨1, ![i], .var 0, .const 0, fun v => by simp [NatPoly.eval]⟩
  · intro n
    by_cases hn : 0 ≤ n
    · refine ⟨0, Fin.elim0, .const n.toNat, .const 0, fun v => ?_⟩
      simp [NatPoly.eval, Int.toNat_of_nonneg hn]
    · refine ⟨0, Fin.elim0, .const 0, .const (-n).toNat, fun v => ?_⟩
      simp [NatPoly.eval, Int.toNat_of_nonneg (by omega : 0 ≤ -n)]
  · rintro f g ⟨m₁, idx₁, P₁, Q₁, h₁⟩ ⟨m₂, idx₂, P₂, Q₂, h₂⟩
    refine ⟨m₁ + m₂, Fin.append idx₁ idx₂,
      .add (P₁.mapVars (Fin.castAdd m₂)) (Q₂.mapVars (Fin.natAdd m₁)),
      .add (Q₁.mapVars (Fin.castAdd m₂)) (P₂.mapVars (Fin.natAdd m₁)), fun v => ?_⟩
    have hcomp1 : v ∘ Fin.append idx₁ idx₂ ∘ Fin.castAdd m₂ = v ∘ idx₁ :=
      funext fun i => by simp [Fin.append_left]
    have hcomp2 : v ∘ Fin.append idx₁ idx₂ ∘ Fin.natAdd m₁ = v ∘ idx₂ :=
      funext fun i => by simp [Fin.append_right]
    simp only [sub_apply, h₁ v, h₂ v, NatPoly.eval, NatPoly.eval_mapVars,
      Function.comp_assoc, hcomp1, hcomp2, Nat.cast_add]
    ring
  · rintro f g ⟨m₁, idx₁, P₁, Q₁, h₁⟩ ⟨m₂, idx₂, P₂, Q₂, h₂⟩
    let P₁' := P₁.mapVars (Fin.castAdd m₂)
    let Q₁' := Q₁.mapVars (Fin.castAdd m₂)
    let P₂' := P₂.mapVars (Fin.natAdd m₁)
    let Q₂' := Q₂.mapVars (Fin.natAdd m₁)
    refine ⟨m₁ + m₂, Fin.append idx₁ idx₂,
      .add (.mul P₁' P₂') (.mul Q₁' Q₂'),
      .add (.mul P₁' Q₂') (.mul Q₁' P₂'), fun v => ?_⟩
    have hcomp1 : v ∘ Fin.append idx₁ idx₂ ∘ Fin.castAdd m₂ = v ∘ idx₁ :=
      funext fun i => by simp [Fin.append_left]
    have hcomp2 : v ∘ Fin.append idx₁ idx₂ ∘ Fin.natAdd m₁ = v ∘ idx₂ :=
      funext fun i => by simp [Fin.append_right]
    simp only [mul_apply, h₁ v, h₂ v, P₁', Q₁', P₂', Q₂', NatPoly.eval, NatPoly.eval_mapVars,
      Function.comp_assoc, hcomp1, hcomp2, Nat.cast_add, Nat.cast_mul]
    ring

private theorem dioph_fin_iff_natPoly {k : ℕ} {D : Set (Fin k → ℕ)} (hD : Dioph D) :
    ∃ (r : ℕ) (P Q : NatPoly (k + r)),
      ∀ x : Fin k → ℕ,
        x ∈ D ↔ ∃ y : Fin r → ℕ, P.eval (Fin.append x y) = Q.eval (Fin.append x y) := by
  classical
  obtain ⟨β, p, hp⟩ := hD
  obtain ⟨m, idx, P₀, Q₀, hPQ⟩ := poly_eq_natPoly_sub p
  let bs : List β :=
    ((List.finRange m).filterMap fun i =>
      match idx i with | Sum.inl _ => none | Sum.inr b => some b).dedup
  have hbs_mem : ∀ (i : Fin m) (b : β), idx i = Sum.inr b → b ∈ bs := by
    intro i b hb
    rw [List.mem_dedup, List.mem_filterMap]
    exact ⟨i, List.mem_finRange i, by simp [hb]⟩
  let remap : Fin m → Fin (k + bs.length) := fun i =>
    match h : idx i with
    | Sum.inl a => Fin.castAdd bs.length a
    | Sum.inr b => Fin.natAdd k ⟨bs.idxOf b, List.idxOf_lt_length_iff.mpr (hbs_mem i b h)⟩
  refine ⟨bs.length, P₀.mapVars remap, Q₀.mapVars remap, fun x => ?_⟩
  rw [hp x]
  constructor
  · rintro ⟨t, ht⟩
    let y : Fin bs.length → ℕ := fun j => t (bs.get j)
    refine ⟨y, ?_⟩
    have hcomp : Fin.append x y ∘ remap = Sum.elim x t ∘ idx := by
      funext i
      dsimp only [Function.comp_apply, remap]
      split
      · rename_i a ha
        simp [ha, Fin.append_left]
      · rename_i b hb
        simp only [hb, Fin.append_right, y, List.get_eq_getElem, List.getElem_idxOf]
        rfl
    have heq : (P₀.eval (Sum.elim x t ∘ idx) : ℤ) = (Q₀.eval (Sum.elim x t ∘ idx) : ℤ) := by
      have h0 := hPQ (Sum.elim x t)
      omega
    rw [NatPoly.eval_mapVars, NatPoly.eval_mapVars, hcomp]
    exact Int.ofNat.inj heq
  · rintro ⟨y, hy⟩
    let t : β → ℕ := fun b =>
      if h : b ∈ bs then y ⟨bs.idxOf b, List.idxOf_lt_length_iff.mpr h⟩ else 0
    refine ⟨t, ?_⟩
    have hcomp : Fin.append x y ∘ remap = Sum.elim x t ∘ idx := by
      funext i
      dsimp only [Function.comp_apply, remap]
      split
      · rename_i a ha
        simp [ha, Fin.append_left]
      · rename_i b hb
        have hmem : b ∈ bs := hbs_mem i b hb
        simp only [hb, Fin.append_right, Sum.elim_inr, t, hmem, dite_true]
    rw [hPQ (Sum.elim x t), ← hcomp]
    rw [NatPoly.eval_mapVars, NatPoly.eval_mapVars] at hy
    rw [hy, sub_self]

variable {A : Type*}

/-- Every fixed unary power `a^c` is `Σ₁`-definable over `basicConsts A` whenever `a ≠ b`. -/
private theorem sigma1_const_replicate [Finite A] {a b : A} (hab : a ≠ b) (c : ℕ) :
    SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 1 → List A => v 0 = List.replicate c a) := by
  induction c with
  | zero =>
    exact SigmaDefinableWith.var_eq_const (0 : Fin 1) ⟨[], by simp [mem_basicConsts_iff]⟩
  | succ c ih =>
    have hBody := (ih.comp (k := 2) ![1]).and ((sigma1_succ_unary hab).comp (k := 2) ![1, 0])
    refine hBody.exists_last.of_iff fun v => ?_
    have hsnoc0 : ∀ w : List A, Fin.snoc (α := fun _ => List A) v w 0 = v 0 := fun w =>
      Fin.snoc_castSucc (α := fun _ => List A) w v 0
    have hsnoc1 : ∀ w : List A, Fin.snoc (α := fun _ => List A) v w 1 = w := fun w =>
      Fin.snoc_last (α := fun _ => List A) w v
    constructor
    · rintro ⟨w, hw, _, hsucc⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        hsnoc0, hsnoc1] at hw hsucc
      rw [hsucc, hw, ← List.replicate_succ']
    · intro hv
      refine ⟨List.replicate c a, ?_, ?_⟩
      · simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, hsnoc1]
      · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          hsnoc0, hsnoc1]
        exact ⟨(mem_star_singleton_iff a _).mpr ⟨c, rfl⟩, by rw [hv, List.replicate_succ']⟩

/-- The unary-length graph of any `NatPoly m` is `Σ₁`-definable over `basicConsts A` for
`|A| ≥ 2`. -/
private theorem sigma1_natPoly_eval [Finite A] {a b : A} (hab : a ≠ b) {m : ℕ} (E : NatPoly m) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin (m + 1) → List A =>
        (∀ j : Fin m, v j.castSucc ∈ Subalphabet ({a} : Set A)) ∧
        v (Fin.last m) ∈ Subalphabet ({a} : Set A) ∧
        (v (Fin.last m)).length = E.eval (fun j => (v j.castSucc).length)) := by
  have hAllA : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin (m + 1) → List A => ∀ j : Fin m, v j.castSucc ∈ Subalphabet ({a} : Set A)) := by
    refine (SigmaDefinableWith.finset_all (Finset.univ : Finset (Fin m)) fun j _ =>
      (sigma1_subalphabet ({a} : Set A)).comp (k := m + 1) ![j.castSucc]).of_iff fun v => by simp
  induction E with
  | var i =>
    refine (hAllA.and (SigmaDefinableWith.var_eq (Fin.last m) i.castSucc)).of_iff fun v => ?_
    constructor
    · rintro ⟨hall, heq⟩
      exact ⟨hall, heq ▸ hall i, by simp [NatPoly.eval, heq]⟩
    · rintro ⟨hall, hlast, hlen⟩
      refine ⟨hall, ?_⟩
      obtain ⟨n₁, h1⟩ := (mem_star_singleton_iff a _).mp hlast
      obtain ⟨n₂, h2⟩ := (mem_star_singleton_iff a _).mp (hall i)
      simp only [NatPoly.eval, h1, h2, List.length_replicate] at hlen
      rw [h1, h2, hlen]
  | const c =>
    refine (hAllA.and ((sigma1_const_replicate hab c).comp (k := m + 1) ![Fin.last m])).of_iff
      fun v => ?_
    constructor
    · rintro ⟨hall, hlast⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue] at hlast
      exact ⟨hall, hlast ▸ (mem_star_singleton_iff a _).mpr ⟨c, rfl⟩, by
        simp [NatPoly.eval, hlast]⟩
    · rintro ⟨hall, hlast, hlen⟩
      refine ⟨hall, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue]
      obtain ⟨n₁, h1⟩ := (mem_star_singleton_iff a _).mp hlast
      rw [h1] at hlen ⊢
      simp only [NatPoly.eval, List.length_replicate] at hlen
      rw [hlen]
  | add p q ihp ihq =>
    let idxP : Fin (m + 1) → Fin ((m + 1) + 2) :=
      Fin.lastCases (Fin.natAdd (m + 1) 0) (fun j => Fin.castAdd 2 j.castSucc)
    let idxQ : Fin (m + 1) → Fin ((m + 1) + 2) :=
      Fin.lastCases (Fin.natAdd (m + 1) 1) (fun j => Fin.castAdd 2 j.castSucc)
    let idxOp : Fin 3 → Fin ((m + 1) + 2) :=
      ![Fin.natAdd (m + 1) 0, Fin.natAdd (m + 1) 1, Fin.castAdd 2 (Fin.last m)]
    have hBody := (ihp.comp idxP).and ((ihq.comp idxQ).and ((sigma1_add_unary hab).comp idxOp))
    refine (hBody.exists_append (m := 2)).of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨hall, _, hp⟩, ⟨_, _, hq⟩, _, _, hlast, hadd⟩
      simp only [Function.comp_apply, idxP, idxQ, idxOp, Fin.lastCases_last,
        Fin.lastCases_castSucc, Fin.append_left, Fin.append_right, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue] at hall hp hq hlast hadd
      exact ⟨hall, hlast, by simp [NatPoly.eval, hadd, hp, hq]⟩
    · rintro ⟨hall, hlast, hlen⟩
      let z : Fin 2 → List A :=
        ![List.replicate (p.eval fun j => (v j.castSucc).length) a,
          List.replicate (q.eval fun j => (v j.castSucc).length) a]
      refine ⟨z, ?_, ?_, ?_⟩
      · simp only [Function.comp_apply, idxP, Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.append_left, Fin.append_right, z, Matrix.cons_val_zero, Fin.isValue]
        exact ⟨hall, (mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, by simp⟩
      · simp only [Function.comp_apply, idxQ, Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.append_left, Fin.append_right, z, Matrix.cons_val_one, Fin.isValue]
        exact ⟨hall, (mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, by simp⟩
      · simp only [Function.comp_apply, idxOp, Fin.append_left, Fin.append_right, z,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.isValue]
        exact ⟨(mem_star_singleton_iff a _).mpr ⟨_, rfl⟩,
          (mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, hlast, by simpa [NatPoly.eval] using hlen⟩
  | mul p q ihp ihq =>
    let idxP : Fin (m + 1) → Fin ((m + 1) + 2) :=
      Fin.lastCases (Fin.natAdd (m + 1) 0) (fun j => Fin.castAdd 2 j.castSucc)
    let idxQ : Fin (m + 1) → Fin ((m + 1) + 2) :=
      Fin.lastCases (Fin.natAdd (m + 1) 1) (fun j => Fin.castAdd 2 j.castSucc)
    let idxOp : Fin 3 → Fin ((m + 1) + 2) :=
      ![Fin.natAdd (m + 1) 0, Fin.natAdd (m + 1) 1, Fin.castAdd 2 (Fin.last m)]
    have hBody := (ihp.comp idxP).and ((ihq.comp idxQ).and ((sigma1_mult_unary hab).comp idxOp))
    refine (hBody.exists_append (m := 2)).of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨hall, _, hp⟩, ⟨_, _, hq⟩, _, _, hlast, hmul⟩
      simp only [Function.comp_apply, idxP, idxQ, idxOp, Fin.lastCases_last,
        Fin.lastCases_castSucc, Fin.append_left, Fin.append_right, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue] at hall hp hq hlast hmul
      exact ⟨hall, hlast, by simp [NatPoly.eval, hmul, hp, hq]⟩
    · rintro ⟨hall, hlast, hlen⟩
      let z : Fin 2 → List A :=
        ![List.replicate (p.eval fun j => (v j.castSucc).length) a,
          List.replicate (q.eval fun j => (v j.castSucc).length) a]
      refine ⟨z, ?_, ?_, ?_⟩
      · simp only [Function.comp_apply, idxP, Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.append_left, Fin.append_right, z, Matrix.cons_val_zero, Fin.isValue]
        exact ⟨hall, (mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, by simp⟩
      · simp only [Function.comp_apply, idxQ, Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.append_left, Fin.append_right, z, Matrix.cons_val_one, Fin.isValue]
        exact ⟨hall, (mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, by simp⟩
      · simp only [Function.comp_apply, idxOp, Fin.append_left, Fin.append_right, z,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.isValue]
        exact ⟨(mem_star_singleton_iff a _).mpr ⟨_, rfl⟩,
          (mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, hlast, by simpa [NatPoly.eval] using hlen⟩

/-- Every `k`-ary Diophantine set `D ⊆ ℕ^k` yields a `Σ₁`-definable unary-encoded relation
`{(a^{n_0}, ..., a^{n_{k-1}}) | n ∈ D}` over `basicConsts A` whenever `a ≠ b`. -/
theorem sigma1_of_dioph_fin_basicConsts [Finite A] {a b : A} (hab : a ≠ b)
    {k : ℕ} {D : Set (Fin k → ℕ)} (hD : Dioph D) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin k → List A =>
        ∃ n : Fin k → ℕ, n ∈ D ∧ ∀ i : Fin k, v i = List.replicate (n i) a) := by
  obtain ⟨r, P, Q, hPQ⟩ := dioph_fin_iff_natPoly hD
  have hP := sigma1_natPoly_eval hab P
  have hQ := sigma1_natPoly_eval hab Q
  let idx : Fin ((k + r) + 1) → Fin (k + (r + 1)) := fun j =>
    Fin.lastCases (Fin.natAdd k (Fin.last r))
      (fun i => Fin.addCases (fun c => Fin.castAdd (r + 1) c)
        (fun t => Fin.natAdd k t.castSucc) i) j
  have hidxL : ∀ c : Fin k, idx (Fin.castAdd r c).castSucc = Fin.castAdd (r + 1) c := fun c => by
    dsimp only [idx]; rw [Fin.lastCases_castSucc, Fin.addCases_left]
  have hidxR : ∀ t : Fin r, idx (Fin.natAdd k t).castSucc = Fin.natAdd k t.castSucc := fun t => by
    dsimp only [idx]; rw [Fin.lastCases_castSucc, Fin.addCases_right]
  have hidxLast : idx (Fin.last (k + r)) = Fin.natAdd k (Fin.last r) := by
    dsimp only [idx]; exact Fin.lastCases_last
  have hJoint := (hP.and hQ).comp idx
  refine (hJoint.exists_append (m := r + 1)).of_iff fun v => ?_
  constructor
  · rintro ⟨z, ⟨hall, _, hp⟩, _, _, hq⟩
    have hv_mem : ∀ c : Fin k, v c ∈ Subalphabet ({a} : Set A) := fun c => by
      have hc := hall (Fin.castAdd r c)
      simp only [Function.comp_apply, hidxL c, Fin.append_left] at hc
      exact hc
    have hv_rep : ∀ c : Fin k, v c = List.replicate (v c).length a := fun c => by
      obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v c)).mp (hv_mem c)
      rw [hn, List.length_replicate]
    refine ⟨fun c => (v c).length, (hPQ _).mpr ?_, hv_rep⟩
    refine ⟨fun t => (z t.castSucc).length, ?_⟩
    have harg : (fun j : Fin (k + r) => (Fin.append v z (idx j.castSucc)).length) =
        Fin.append (fun c => (v c).length) (fun t : Fin r => (z t.castSucc).length) := by
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro c; rw [hidxL c, Fin.append_left, Fin.append_left]
      · intro t; rw [hidxR t, Fin.append_right, Fin.append_right]
    simp only [Function.comp_apply] at hp hq
    rw [harg] at hp hq
    omega
  · rintro ⟨n, hnD, hvn⟩
    obtain ⟨y, hy⟩ := (hPQ n).mp hnD
    let z : Fin (r + 1) → List A :=
      Fin.snoc (fun t : Fin r => List.replicate (y t) a)
        (List.replicate (P.eval (Fin.append n y)) a)
    have harg : (fun j : Fin (k + r) => (Fin.append v z (idx j.castSucc)).length) =
        Fin.append n y := by
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro c
        rw [hidxL c, Fin.append_left, Fin.append_left]
        simp [hvn c]
      · intro t
        rw [hidxR t, Fin.append_right, Fin.append_right]
        simp [z, Fin.snoc_castSucc]
    have hall : ∀ j : Fin (k + r),
        Fin.append v z (idx j.castSucc) ∈ Subalphabet ({a} : Set A) := by
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro c
        rw [hidxL c, Fin.append_left]
        exact (mem_star_singleton_iff a _).mpr ⟨n c, hvn c⟩
      · intro t
        rw [hidxR t, Fin.append_right]
        exact (mem_star_singleton_iff a _).mpr ⟨y t, by simp [z, Fin.snoc_castSucc]⟩
    have hlast_mem : Fin.append v z (idx (Fin.last (k + r))) ∈ Subalphabet ({a} : Set A) := by
      rw [hidxLast, Fin.append_right]
      exact (mem_star_singleton_iff a _).mpr
        ⟨P.eval (Fin.append n y), by simp [z, Fin.snoc_last]⟩
    have hlast_len : (Fin.append v z (idx (Fin.last (k + r)))).length =
        P.eval (Fin.append n y) := by
      rw [hidxLast, Fin.append_right]
      simp [z, Fin.snoc_last]
    refine ⟨z, ⟨hall, hlast_mem, ?_⟩, ⟨hall, hlast_mem, ?_⟩⟩
    · simp only [Function.comp_apply, harg, hlast_len]
    · simp only [Function.comp_apply, harg, hlast_len, hy]

/-- Every Diophantine set `K ⊆ ℕ` yields a `Σ₁`-definable unary language `{a^n | n ∈ K}` over
`basicConsts A` whenever `a ≠ b`. -/
theorem sigma1_of_dioph_basicConsts [Finite A] {a b : A} (hab : a ≠ b)
    {K : ℕ → Prop} (hK : Dioph {v : Fin 1 → ℕ | K (v 0)}) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => ∃ n : ℕ, K n ∧ v 0 = List.replicate n a) := by
  refine (sigma1_of_dioph_fin_basicConsts hab hK).of_iff fun v => ?_
  constructor
  · rintro ⟨n, hnK, hvn⟩; exact ⟨n 0, hnK, hvn 0⟩
  · rintro ⟨n, hKn, hv0⟩; exact ⟨fun _ => n, hKn, fun i => by rw [Fin.eq_zero i]; exact hv0⟩

/-- Every Diophantine set `K ⊆ ℕ` yields a `Σ₁`-definable unary language `{a^n | n ∈ K}` over
`{magicWord e m}` for any `|A| ≥ 2` and `m ≥ 5` (Halfon–Schnoebelen–Zetzsche 2017, Thm. 3.5). -/
theorem sigma1_of_dioph_magicWord [Fintype A] (hcard : 2 ≤ Fintype.card A)
    (e : Fin (Fintype.card A) ≃ A) {m : ℕ} (hm : 5 ≤ m) (a : A)
    {K : ℕ → Prop} (hK : Dioph {v : Fin 1 → ℕ | K (v 0)}) :
    SigmaDefinableWith ({magicWord e m} : Set (List A)) 1
      (fun v : Fin 1 → List A => ∃ n : ℕ, K n ∧ v 0 = List.replicate n a) := by
  classical
  have hlt : ({a} : Finset A).card < Fintype.card A := by simp; omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hab : a ≠ b := fun h => hb (by simp [h])
  exact sigma1_of_basicConsts_magicWord e hm (sigma1_of_dioph_basicConsts hab hK)

/-- Halfon–Schnoebelen–Zetzsche (2017, Theorem 3.5) for `|A| ≥ 2`: there exists a word `W ∈ A*`
and an undecidable set `K ⊆ ℕ` such that `{a^n | n ∈ K}` is `Σ₁`-definable over `(A*, ≼, W)`. -/
theorem exists_undecidable_unary_sigma1_single_const [Fintype A]
    (hcard : 2 ≤ Fintype.card A) (a : A) :
    ∃ (W : List A) (K : ℕ → Prop),
      ¬ ComputablePred K ∧
      SigmaDefinableWith ({W} : Set (List A)) 1
        (fun v : Fin 1 → List A => ∃ n : ℕ, K n ∧ v 0 = List.replicate n a) := by
  obtain ⟨K, hK_dioph, hK_undec⟩ := exists_undecidable_dioph
  exact ⟨magicWord (Fintype.equivFin A).symm 5, K, hK_undec,
    sigma1_of_dioph_magicWord hcard (Fintype.equivFin A).symm le_rfl a hK_dioph⟩

end DiophToSigma1

section MagicConstantUndecidable

/-- Canonical encoding of the empty function signature of `Language.order`. -/
@[instance_reducible]
private def orderFunctionsEncodable : Encodable (Σ i, Language.order.Functions i) :=
  Encodable.ofEquiv Empty
    ⟨fun ⟨_, f⟩ => Empty.elim f, Empty.elim, fun ⟨_, f⟩ => Empty.elim f, fun x => Empty.elim x⟩

/-- Canonical encoding of the singleton relation signature `{≤}` of `Language.order`. -/
@[instance_reducible]
private def orderRelationsEncodable : Encodable (Σ i, Language.order.Relations i) :=
  Encodable.ofEquiv Unit
    ⟨fun _ => (), fun _ => ⟨2, Language.orderRel.le⟩,
     fun ⟨_, r⟩ => by cases r; rfl, fun () => rfl⟩

/-- Canonical Gödel code of a pure bounded formula over `Language.order` via
`TauCeti.ModelTheory.Encoding.BoundedFormula.code`. -/
def orderBoundedFormulaCode {k n : ℕ} (φ : Language.order.BoundedFormula (Fin k) n) : ℕ :=
  @BoundedFormula.code Language.order (Fin k) n _
    orderFunctionsEncodable orderRelationsEncodable φ

/-- Canonical Gödel code of a pure formula over `Language.order`. -/
abbrev orderFormulaCode {k : ℕ} (φ : Language.order.Formula (Fin k)) : ℕ :=
  orderBoundedFormulaCode φ

theorem orderBoundedFormulaCode_injective {k n : ℕ} :
    Function.Injective (@orderBoundedFormulaCode k n) :=
  @BoundedFormula.code_injective Language.order (Fin k) n _
    orderFunctionsEncodable orderRelationsEncodable

theorem orderFormulaCode_injective {k : ℕ} :
    Function.Injective (@orderFormulaCode k) :=
  orderBoundedFormulaCode_injective

private theorem orderBoundedFormulaCode_bot {k n : ℕ} :
    orderBoundedFormulaCode (⊥ : Language.order.BoundedFormula (Fin k) n) =
      TauCeti.FormulaCode.bot n :=
  @BoundedFormula.code_bot Language.order (Fin k) n _
    orderFunctionsEncodable orderRelationsEncodable

private theorem orderBoundedFormulaCode_imp {k n : ℕ}
    (φ ψ : Language.order.BoundedFormula (Fin k) n) :
    orderBoundedFormulaCode (φ.imp ψ) =
      TauCeti.FormulaCode.imp (orderBoundedFormulaCode φ) (orderBoundedFormulaCode ψ) :=
  @BoundedFormula.code_imp Language.order (Fin k) n _
    orderFunctionsEncodable orderRelationsEncodable φ ψ

private theorem orderBoundedFormulaCode_inf {k n : ℕ}
    (φ ψ : Language.order.BoundedFormula (Fin k) n) :
    orderBoundedFormulaCode (φ ⊓ ψ) =
      TauCeti.FormulaCode.inf (orderBoundedFormulaCode φ) (orderBoundedFormulaCode ψ) :=
  @BoundedFormula.code_inf Language.order (Fin k) n _
    orderFunctionsEncodable orderRelationsEncodable φ ψ

private theorem orderBoundedFormulaCode_ex {k n : ℕ}
    (φ : Language.order.BoundedFormula (Fin k) (n + 1)) :
    orderBoundedFormulaCode φ.ex = TauCeti.FormulaCode.ex (orderBoundedFormulaCode φ) :=
  @BoundedFormula.code_ex Language.order (Fin k) n _
    orderFunctionsEncodable orderRelationsEncodable φ

private theorem orderBoundedFormulaCode_top {k n : ℕ} :
    orderBoundedFormulaCode (⊤ : Language.order.BoundedFormula (Fin k) n) =
      TauCeti.FormulaCode.top n :=
  @BoundedFormula.code_top Language.order (Fin k) n _
    orderFunctionsEncodable orderRelationsEncodable

private theorem realizeBoundedPure_top {A α : Type*} {n : ℕ}
    (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure (⊤ : Language.order.BoundedFormula α n) v xs ↔ True := by
  change RealizeBoundedPure ((⊥ : Language.order.BoundedFormula α n).imp ⊥) v xs ↔ True
  simp [realizeBoundedPure_imp, realizeBoundedPure_falsum]

private theorem realizeBoundedPure_inf {A α : Type*} {n : ℕ}
    (φ ψ : Language.order.BoundedFormula α n) (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure (φ ⊓ ψ) v xs ↔
      RealizeBoundedPure φ v xs ∧ RealizeBoundedPure ψ v xs := by
  change RealizeBoundedPure ((φ.imp (ψ.imp ⊥)).imp ⊥) v xs ↔ _
  simp only [realizeBoundedPure_imp, realizeBoundedPure_falsum]
  tauto

/-- Extract the underlying variable index from a term over `Language.order`. -/
private def orderTermVar {α : Type*} : Language.order.Term α → α
  | .var a => a
  | .func f _ => nomatch f

private theorem orderTerm_eq_var_of {α : Type*} (t : Language.order.Term α) :
    t = Term.var (orderTermVar t) := by
  cases t with
  | var a => rfl
  | func f _ => exact nomatch f

/-- Map free and bound variables of a quantifier-free `Language.order`-bounded formula. -/
private def mapVarsQF {k₁ k₂ m N : ℕ} (f : Fin k₁ ⊕ Fin m → Fin k₂ ⊕ Fin N) :
    Language.order.BoundedFormula (Fin k₁) m → Language.order.BoundedFormula (Fin k₂) N
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (.var (f (orderTermVar t₁))) (.var (f (orderTermVar t₂)))
  | .rel r ts => .rel r (fun i => .var (f (orderTermVar (ts i))))
  | .imp φ ψ => .imp (mapVarsQF f φ) (mapVarsQF f ψ)
  | .all _ => .falsum

private theorem mapVarsQF_isQF {k₁ k₂ m N : ℕ} (f : Fin k₁ ⊕ Fin m → Fin k₂ ⊕ Fin N)
    {φ : Language.order.BoundedFormula (Fin k₁) m} (h : φ.IsQF) :
    (mapVarsQF f φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem realizeBoundedPure_mapVarsQF {A : Type*} {k₁ k₂ m N : ℕ}
    (f : Fin k₁ ⊕ Fin m → Fin k₂ ⊕ Fin N)
    {φ : Language.order.BoundedFormula (Fin k₁) m} (h : φ.IsQF)
    (v : Fin k₁ → List A) (xs : Fin m → List A)
    (v' : Fin k₂ → List A) (ys : Fin N → List A)
    (hmatch : ∀ i : Fin k₁ ⊕ Fin m, Sum.elim v' ys (f i) = Sum.elim v xs i) :
    RealizeBoundedPure (mapVarsQF f φ) v' ys ↔ RealizeBoundedPure φ v xs := by
  induction h with
  | falsum =>
    change RealizeBoundedPure (⊥ : Language.order.BoundedFormula (Fin k₂) N) v' ys ↔
      RealizeBoundedPure (⊥ : Language.order.BoundedFormula (Fin k₁) m) v xs
    simp only [realizeBoundedPure_falsum]
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      have ht1 := orderTerm_eq_var_of t₁
      have ht2 := orderTerm_eq_var_of t₂
      rw [ht1, ht2]
      change RealizeBoundedPure ((Term.var (f (orderTermVar (Term.var (orderTermVar t₁))))).bdEqual
          (Term.var (f (orderTermVar (Term.var (orderTermVar t₂)))))) v' ys ↔
        RealizeBoundedPure ((Term.var (orderTermVar t₁)).bdEqual (Term.var (orderTermVar t₂))) v xs
      simp only [orderTermVar, realizeBoundedPure_var_equal, hmatch]
    | rel R ts =>
      cases R
      have hts : ts = fun j => Term.var (orderTermVar (ts j)) :=
        funext fun j => orderTerm_eq_var_of (ts j)
      conv_rhs => rw [hts]
      change RealizeBoundedPure (BoundedFormula.rel Language.orderRel.le
          (fun j => Term.var (f (orderTermVar (ts j))))) v' ys ↔
        RealizeBoundedPure (BoundedFormula.rel Language.orderRel.le
          (fun j => Term.var (orderTermVar (ts j)))) v xs
      simp only [realizeBoundedPure_var_rel, hmatch]
  | imp _ _ ih₁ ih₂ =>
    simp only [mapVarsQF, realizeBoundedPure_imp, ih₁, ih₂]

/-- Iterate `BoundedFormula.ex` `N` times to close all `N` bound variables. -/
private def exIter {k : ℕ} : ∀ (N : ℕ), Language.order.BoundedFormula (Fin k) N →
    Language.order.Formula (Fin k)
  | 0, φ => φ
  | N + 1, φ => exIter N φ.ex

private theorem isSigmaFormula_exIter {k : ℕ} :
    ∀ (N : ℕ) {φ : Language.order.BoundedFormula (Fin k) N},
      φ.IsQF → IsSigmaFormula 1 (exIter N φ) := by
  suffices ∀ (M : ℕ) {φ : Language.order.BoundedFormula (Fin k) M},
      IsSigmaFormula 1 φ → IsSigmaFormula 1 (exIter M φ) from
    fun N φ hq =>
      this N (isSigmaFormula_succ_iff.mpr (ExClosure.base (isPiFormula_zero_iff.mpr hq)))
  intro M
  induction M with
  | zero => intro φ h; exact h
  | succ M ih =>
    intro φ h
    exact ih (isSigmaFormula_succ_iff.mpr (ExClosure.ex (isSigmaFormula_succ_iff.mp h)))

private theorem realizePure_exIter {A : Type*} {k : ℕ} :
    ∀ (N : ℕ) (φ : Language.order.BoundedFormula (Fin k) N) (v : Fin k → List A),
      RealizePure (exIter N φ) v ↔ ∃ ys : Fin N → List A, RealizeBoundedPure φ v ys := by
  intro N
  induction N with
  | zero =>
    intro φ v
    simp only [exIter, realizePure_iff_bounded]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨ys, hys⟩ => by convert hys using 1⟩
  | succ N ih =>
    intro φ v
    rw [exIter, ih φ.ex]
    constructor
    · rintro ⟨ys, hys⟩
      obtain ⟨z, hz⟩ := (realizeBoundedPure_ex φ v ys).mp hys
      exact ⟨Fin.snoc ys z, hz⟩
    · rintro ⟨ys, hys⟩
      refine ⟨Fin.init ys, (realizeBoundedPure_ex φ v (Fin.init ys)).mpr ⟨ys (Fin.last N), ?_⟩⟩
      rwa [Fin.snoc_init_self]

private theorem orderFormulaCode_exIter {k : ℕ} :
    ∀ (N : ℕ) (φ : Language.order.BoundedFormula (Fin k) N),
      orderFormulaCode (exIter N φ) = (TauCeti.FormulaCode.ex)^[N] (orderBoundedFormulaCode φ) := by
  intro N
  induction N with
  | zero => intro φ; rfl
  | succ N ih =>
    intro φ
    rw [exIter, ih φ.ex, orderBoundedFormulaCode_ex, Function.iterate_succ_apply]

/-- Strip outer existential quantifiers from a pure `Σ₁` formula into a quantifier-free matrix. -/
private theorem strip_ex_pure {A : Type*} {k : ℕ} :
    ∀ {m : ℕ} (φ : Language.order.BoundedFormula (Fin k) m),
      IsSigmaFormula 1 φ →
      ∃ (e : ℕ) (θ : Language.order.BoundedFormula (Fin k) (m + e)),
        θ.IsQF ∧
        ∀ (v : Fin k → List A) (xs : Fin m → List A),
          RealizeBoundedPure φ v xs ↔
            ∃ ys : Fin e → List A, RealizeBoundedPure θ v (Fin.append xs ys) := by
  intro m φ h
  have h' := isSigmaFormula_succ_iff.mp h
  clear h
  induction h' with
  | @base m ψ hψ =>
    refine ⟨0, ψ, isPiFormula_zero_iff.mp hψ, fun v xs => ?_⟩
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 1
      funext j; exact Fin.append_left xs Fin.elim0 j
    · rintro ⟨ys, hys⟩
      convert hys using 1
      funext j; exact (Fin.append_left xs ys j).symm
  | @ex m ψ _ ih =>
    obtain ⟨e, θ, hθqf, hθ⟩ := ih
    let g : Fin k ⊕ Fin ((m + 1) + e) → Fin k ⊕ Fin (m + (e + 1)) :=
      Sum.elim Sum.inl fun j =>
        Sum.inr (Fin.addCases (m := m + 1) (n := e)
          (Fin.lastCases (Fin.natAdd m (0 : Fin (e + 1))) (fun i' => Fin.castAdd (e + 1) i'))
          (fun r => Fin.natAdd m r.succ) j)
    refine ⟨e + 1, mapVarsQF g θ, mapVarsQF_isQF g hθqf, fun v xs => ?_⟩
    rw [realizeBoundedPure_ex]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨ys, hys⟩ := (hθ v (Fin.snoc xs z)).mp hz
      refine ⟨Fin.cons z ys, (realizeBoundedPure_mapVarsQF g hθqf v (Fin.snoc xs z |> fun u =>
        Fin.append u ys) v (Fin.append xs (Fin.cons z ys)) ?_).mpr hys⟩
      intro s
      cases s with
      | inl i => rfl
      | inr j =>
        refine Fin.addCases (m := m + 1) (n := e) ?_ ?_ j
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [g, Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.cons_zero]
          · intro i'
            simp [g, Fin.append_left, Fin.snoc_castSucc]
        · intro r
          simp [g, Fin.append_right, Fin.cons_succ]
    · rintro ⟨ys, hys⟩
      refine ⟨ys 0, (hθ v (Fin.snoc xs (ys 0))).mpr ⟨Fin.tail ys, ?_⟩⟩
      refine (realizeBoundedPure_mapVarsQF g hθqf v (Fin.append (Fin.snoc xs (ys 0)) (Fin.tail ys))
        v (Fin.append xs ys) ?_).mp hys
      intro s
      cases s with
      | inl i => rfl
      | inr j =>
        refine Fin.addCases (m := m + 1) (n := e) ?_ ?_ j
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [g, Fin.append_left, Fin.append_right, Fin.snoc_last]
          · intro i'
            simp [g, Fin.append_left, Fin.snoc_castSucc]
        · intro r
          simp [g, Fin.append_right, Fin.tail_def]

/-- Compute the Gödel code of a `Term.var` symbol inside `BoundedFormula.listEncode`. -/
private def varSymCode (N : ℕ) (s : Fin 1 ⊕ Fin N) : ℕ :=
  let _ := orderFunctionsEncodable
  let _ := orderRelationsEncodable
  Encodable.encode
    (Sum.inl ⟨N, Term.var s⟩ :
      (Σ k, Language.order.Term (Fin 1 ⊕ Fin k)) ⊕
        ((Σ n, Language.order.Relations n) ⊕ ℕ))

private theorem varSymCode_eq (N : ℕ) (s : Fin 1 ⊕ Fin N) :
    varSymCode N s =
      Nat.bit false (Nat.pair N (Nat.pair (Nat.bit false (Encodable.encode s)) 0 + 1)) := by
  let _ := orderFunctionsEncodable
  let _ := orderRelationsEncodable
  dsimp only [varSymCode]
  change Nat.bit false (Nat.pair N (Encodable.encode ([Sum.inl s] :
    List ((Fin 1 ⊕ Fin N) ⊕ Σ i, Language.order.Functions i)))) = _
  rfl

private theorem primrec_varSymCode {N : ℕ → ℕ} (hN : Primrec N)
    {s : ∀ n, Fin 1 ⊕ Fin (N n)} (hs : Primrec fun n => Encodable.encode (s n)) :
    Primrec fun n => varSymCode (N n) (s n) := by
  have hbit : Primrec fun m : ℕ => Nat.bit false m :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun m => by
      simp [Nat.bit]
  refine (hbit.comp (Primrec₂.natPair.comp hN
    (Primrec.succ.comp (Primrec₂.natPair.comp (hbit.comp hs) (Primrec.const 0))))).of_eq fun n => ?_
  exact (varSymCode_eq (N n) (s n)).symm

/-- Mapping variables of a fixed quantifier-free formula `θ` along a primitive-recursive family
of variable reindexings produces a primitive-recursive sequence of Gödel codes. -/
private theorem primrec_orderBoundedFormulaCode_mapVarsQF {k m : ℕ}
    (θ : Language.order.BoundedFormula (Fin k) m) (hθ : θ.IsQF)
    {N : ℕ → ℕ} (hN : Primrec N)
    (f : ∀ n, Fin k ⊕ Fin m → Fin 1 ⊕ Fin (N n))
    (hf : ∀ i : Fin k ⊕ Fin m, Primrec fun n => Encodable.encode (f n i)) :
    Primrec fun n => orderBoundedFormulaCode (mapVarsQF (f n) θ) := by
  induction hθ with
  | falsum =>
    exact (TauCeti.FormulaCode.primrec_bot.comp hN).of_eq fun n => by
      change TauCeti.FormulaCode.bot (N n) =
        orderBoundedFormulaCode (⊥ : Language.order.BoundedFormula (Fin 1) (N n))
      exact orderBoundedFormulaCode_bot.symm
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      have h1 := primrec_varSymCode hN (hf (orderTermVar t₁))
      have h2 := primrec_varSymCode hN (hf (orderTermVar t₂))
      have hpair : Primrec fun n =>
          Nat.pair (N n)
            (Nat.pair (varSymCode (N n) (f n (orderTermVar t₁)))
              (Nat.pair (varSymCode (N n) (f n (orderTermVar t₂))) 0 + 1) + 1) :=
        Primrec₂.natPair.comp hN
          (Primrec.succ.comp (Primrec₂.natPair.comp h1
            (Primrec.succ.comp (Primrec₂.natPair.comp h2 (Primrec.const 0)))))
      refine hpair.of_eq fun n => ?_
      let _ := orderFunctionsEncodable
      let _ := orderRelationsEncodable
      rw [orderBoundedFormulaCode, BoundedFormula.code_def]
      rfl
    | rel r ts =>
      cases r
      have h1 := primrec_varSymCode hN (hf (orderTermVar (ts 0)))
      have h2 := primrec_varSymCode hN (hf (orderTermVar (ts 1)))
      let cRel : ℕ :=
        let _ := orderFunctionsEncodable
        let _ := orderRelationsEncodable
        Encodable.encode
          (Sum.inr (Sum.inl ⟨2, Language.orderRel.le⟩) :
            (Σ k, Language.order.Term (Fin 1 ⊕ Fin k)) ⊕
              ((Σ n, Language.order.Relations n) ⊕ ℕ))
      have hNsym : Primrec fun n => 4 * N n + 3 :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hN) (Primrec.const 3)
      have hpair : Primrec fun n =>
          Nat.pair (N n)
            (Nat.pair cRel
              (Nat.pair (4 * N n + 3)
                (Nat.pair (varSymCode (N n) (f n (orderTermVar (ts 0))))
                  (Nat.pair (varSymCode (N n) (f n (orderTermVar (ts 1)))) 0 + 1) + 1) + 1) + 1) :=
        Primrec₂.natPair.comp hN
          (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const cRel)
            (Primrec.succ.comp (Primrec₂.natPair.comp hNsym
              (Primrec.succ.comp (Primrec₂.natPair.comp h1
                (Primrec.succ.comp (Primrec₂.natPair.comp h2 (Primrec.const 0)))))))))
      refine hpair.of_eq fun n => ?_
      let _ := orderFunctionsEncodable
      let _ := orderRelationsEncodable
      have hNsym_eq : Encodable.encode
          (Sum.inr (Sum.inr (N n)) :
            (Σ k, Language.order.Term (Fin 1 ⊕ Fin k)) ⊕
              ((Σ n, Language.order.Relations n) ⊕ ℕ)) = 4 * N n + 3 := by
        change Nat.bit true (Nat.bit true (N n)) = 4 * N n + 3
        simp [Nat.bit]; ring
      rw [orderBoundedFormulaCode, BoundedFormula.code_def]
      change Nat.pair (N n) _ =
        Nat.pair (N n) (Encodable.encode ([Sum.inr (Sum.inl ⟨2, Language.orderRel.le⟩),
          Sum.inr (Sum.inr (N n)), Sum.inl ⟨N n, Term.var (f n (orderTermVar (ts 0)))⟩,
          Sum.inl ⟨N n, Term.var (f n (orderTermVar (ts 1)))⟩] :
          List ((Σ k, Language.order.Term (Fin 1 ⊕ Fin k)) ⊕
            ((Σ n, Language.order.Relations n) ⊕ ℕ))))
      rw [← hNsym_eq]
      rfl
  | imp _ _ ih₁ ih₂ =>
    exact (TauCeti.FormulaCode.primrec₂_imp.comp ih₁ ih₂).of_eq fun n => by
      simp [mapVarsQF, orderBoundedFormulaCode_imp]

/-- Extract a pure `Σ₁` formula on `Fin (k + 1)` from a `Σ₁`-definable relation over a single
constant `{W}`, with coordinate `Fin.last k` representing `W`. -/
theorem exists_pure_sigma1_of_single_const {A : Type*} {W : List A} {k : ℕ}
    {R : (Fin k → List A) → Prop} (hR : SigmaDefinableWith ({W} : Set (List A)) 1 R) :
    ∃ ψ : Language.order.Formula (Fin (k + 1)),
      IsSigmaFormula 1 ψ ∧
      ∀ v : Fin k → List A, R v ↔ RealizePure ψ (Fin.snoc v W) := by
  classical
  obtain ⟨φ, hsig, hφ⟩ := hR.exists_formula
  obtain ⟨cs, ψ₀, hψ₀, hreal⟩ := exists_pure_formula_of_withConstants φ hsig
  let g : Fin (k + cs.length) → Fin (k + 1) :=
    Fin.addCases (fun i => i.castSucc) (fun _ => Fin.last k)
  have hPure : SigmaDefinablePure 1
      (fun u : Fin (k + cs.length) → List A => RealizePure ψ₀ u) :=
    SigmaDefinablePure.of_formula ψ₀ hψ₀ fun _ => Iff.rfl
  obtain ⟨ψ, hψ_sig, hψ⟩ := (hPure.comp g).exists_formula
  refine ⟨ψ, hψ_sig, fun v => ?_⟩
  have hcomp : Fin.snoc (α := fun _ => List A) v W ∘ g =
      Fin.append v (fun j : Fin cs.length => (cs.get j : List A)) := by
    funext t
    refine Fin.addCases ?_ ?_ t
    · intro i; simp [g, Fin.snoc_castSucc, Fin.append_left]
    · intro j
      have hW : (cs.get j : List A) = W := (cs.get j).2
      rw [List.get_eq_getElem] at hW
      simp [g, Fin.snoc_last, Fin.append_right, hW]
  rw [hφ v, hreal v, ← hcomp]
  exact hψ (Fin.snoc v W)

/-- **Observation `thm:magicConstantUndecidable`** (Section 5):
For any finite alphabet `A` with `|A| ≥ 2`, there exists a word `W ∈ A*` such that deciding,
given (the Gödel code of) a pure `Σ₁`-formula `φ(x)` over `(A*, ≼)`, whether `W` satisfies `φ(x)`
is undecidable. -/
theorem exists_magicConstant_sigma1_pure_undecidable {A : Type*} [Fintype A]
    (hcard : 2 ≤ Fintype.card A) :
    ∃ W : List A, ¬ ComputablePred fun c : ℕ =>
      ∃ φ : Language.order.Formula (Fin 1),
        IsSigmaFormula 1 φ ∧ orderFormulaCode φ = c ∧ RealizePure φ ![W] := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let a : A := e ⟨0, by omega⟩
  let b : A := e ⟨1, by omega⟩
  have hab : a ≠ b := fun h => by
    have := e.injective h; simp [Fin.ext_iff] at this
  let W : List A := magicWord e 5
  obtain ⟨K, hK_dioph, hK_undec⟩ := exists_undecidable_dioph
  have hDefK : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun v : Fin 1 → List A => ∃ n : ℕ, K n ∧ v 0 = List.replicate n a) :=
    sigma1_of_dioph_magicWord hcard e le_rfl a hK_dioph
  have hDef0 : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun v : Fin 1 → List A => v 0 = []) :=
    sigma1_const_le_of_magicWord e 5 [] (by simp)
  have hDefS : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun v : Fin 2 → List A => v 0 ∈ Subalphabet ({a} : Set A) ∧ v 1 = v 0 ++ [a]) :=
    sigma1_of_basicConsts_magicWord e le_rfl (sigma1_succ_unary hab)
  obtain ⟨ψK, hψK_sig, hψK⟩ := exists_pure_sigma1_of_single_const hDefK
  obtain ⟨ψ0, hψ0_sig, hψ0⟩ := exists_pure_sigma1_of_single_const hDef0
  obtain ⟨ψS, hψS_sig, hψS⟩ := exists_pure_sigma1_of_single_const hDefS
  obtain ⟨eK, θK, hθK_qf, hθK⟩ := strip_ex_pure (A := A) ψK hψK_sig
  obtain ⟨e0, θ0, hθ0_qf, hθ0⟩ := strip_ex_pure (A := A) ψ0 hψ0_sig
  obtain ⟨eS, θS, hθS_qf, hθS⟩ := strip_ex_pure (A := A) ψS hψS_sig
  let N : ℕ → ℕ := fun n => (n + 1) + e0 + n * eS + eK
  have hN_prim : Primrec N := by
    have h1 : Primrec fun n => n + 1 := Primrec.succ
    have h2 : Primrec fun n => (n + 1) + e0 := Primrec.nat_add.comp h1 (Primrec.const e0)
    have h3 : Primrec fun n => n * eS := Primrec.nat_mul.comp Primrec.id (Primrec.const eS)
    exact Primrec.nat_add.comp (Primrec.nat_add.comp h2 h3) (Primrec.const eK)
  let f0 : ∀ n, Fin 2 ⊕ Fin (0 + e0) → Fin 1 ⊕ Fin (N n) := fun n s =>
    match s with
    | Sum.inl ⟨0, _⟩ => Sum.inr ⟨0, by dsimp [N]; omega⟩
    | Sum.inl ⟨1, _⟩ => Sum.inl 0
    | Sum.inr r => Sum.inr ⟨(n + 1) + r.val, by dsimp [N]; omega⟩
  let fS : ∀ n (j : ℕ), j < n → Fin 3 ⊕ Fin (0 + eS) → Fin 1 ⊕ Fin (N n) := fun n j hj s =>
    match s with
    | Sum.inl ⟨0, _⟩ => Sum.inr ⟨j, by dsimp [N]; omega⟩
    | Sum.inl ⟨1, _⟩ => Sum.inr ⟨j + 1, by dsimp [N]; omega⟩
    | Sum.inl ⟨2, _⟩ => Sum.inl 0
    | Sum.inr r =>
      Sum.inr ⟨(n + 1) + e0 + j * eS + r.val, by
        dsimp [N]
        have hmul : j * eS + r.val < n * eS := by
          have hr : r.val < eS := by simpa using r.isLt
          have hle : (j + 1) * eS ≤ n * eS := Nat.mul_le_mul_right eS (by omega)
          rw [add_mul, one_mul] at hle
          omega
        omega⟩
  let fK : ∀ n, Fin 2 ⊕ Fin (0 + eK) → Fin 1 ⊕ Fin (N n) := fun n s =>
    match s with
    | Sum.inl ⟨0, _⟩ => Sum.inr ⟨n, by dsimp [N]; omega⟩
    | Sum.inl ⟨1, _⟩ => Sum.inl 0
    | Sum.inr r => Sum.inr ⟨(n + 1) + e0 + n * eS + r.val, by dsimp [N]; omega⟩
  let stepConj : ∀ (n m : ℕ), m ≤ n → Language.order.BoundedFormula (Fin 1) (N n) := fun n =>
    Nat.rec (fun _ => ⊤) fun m ih hm =>
      ih (Nat.le_of_succ_le hm) ⊓ mapVarsQF (fS n m hm) θS
  let matrix : ∀ n, Language.order.BoundedFormula (Fin 1) (N n) := fun n =>
    mapVarsQF (f0 n) θ0 ⊓ stepConj n n le_rfl ⊓ mapVarsQF (fK n) θK
  let φ : ℕ → Language.order.Formula (Fin 1) := fun n => exIter (N n) (matrix n)
  have hφ_sig : ∀ n, IsSigmaFormula 1 (φ n) := by
    intro n
    refine isSigmaFormula_exIter (N n) ?_
    have hstep_qf : ∀ m (hm : m ≤ n), (stepConj n m hm).IsQF := by
      intro m
      induction m with
      | zero => intro _; exact BoundedFormula.IsQF.top
      | succ m ih =>
        intro hm
        exact (ih (Nat.le_of_succ_le hm)).inf (mapVarsQF_isQF _ hθS_qf)
    exact ((mapVarsQF_isQF _ hθ0_qf).inf (hstep_qf n le_rfl)).inf (mapVarsQF_isQF _ hθK_qf)
  have hφ_sem : ∀ n, RealizePure (φ n) ![W] ↔ K n := by
    intro n
    rw [realizePure_exIter]
    have hstep_sem : ∀ (ys : Fin (N n) → List A) (m : ℕ) (hm : m ≤ n),
        RealizeBoundedPure (stepConj n m hm) ![W] ys ↔
          ∀ j (hj : j < m),
            RealizeBoundedPure θS ![ys ⟨j, by dsimp [N]; omega⟩,
              ys ⟨j + 1, by dsimp [N]; omega⟩, W]
              (fun r : Fin (0 + eS) => ys ⟨(n + 1) + e0 + j * eS + r.val, by
                dsimp [N]
                have hmul : j * eS + r.val < n * eS := by
                  have hr : r.val < eS := by simpa using r.isLt
                  have hle : (j + 1) * eS ≤ n * eS := Nat.mul_le_mul_right eS (by omega)
                  rw [add_mul, one_mul] at hle; omega
                omega⟩) := by
      intro ys m
      induction m with
      | zero =>
        intro _
        simp [stepConj, realizeBoundedPure_top]
      | succ m ih =>
        intro hm
        dsimp only [stepConj]
        rw [realizeBoundedPure_inf, ih (Nat.le_of_succ_le hm)]
        have hm_sem := realizeBoundedPure_mapVarsQF (A := A) (fS n m hm) hθS_qf
          ![ys ⟨m, by dsimp [N]; omega⟩, ys ⟨m + 1, by dsimp [N]; omega⟩, W]
          (fun r : Fin (0 + eS) => ys ⟨(n + 1) + e0 + m * eS + r.val, by
            dsimp [N]
            have hmul : m * eS + r.val < n * eS := by
              have hr : r.val < eS := by simpa using r.isLt
              have hle : (m + 1) * eS ≤ n * eS := Nat.mul_le_mul_right eS (by omega)
              rw [add_mul, one_mul] at hle; omega
            omega⟩)
          ![W] ys (by
            intro s
            cases s with
            | inl i => fin_cases i <;> rfl
            | inr r => rfl)
        rw [hm_sem]
        constructor
        · rintro ⟨hprev, hcur⟩ j hj
          by_cases hjm : j = m
          · subst hjm; exact hcur
          · exact hprev j (by omega)
        · intro hall
          exact ⟨fun j hj => hall j (by omega), hall m (Nat.lt_succ_self m)⟩
    constructor
    · rintro ⟨ys, hmat⟩
      have hmat' : RealizeBoundedPure (mapVarsQF (f0 n) θ0) ![W] ys ∧
          RealizeBoundedPure (stepConj n n le_rfl) ![W] ys ∧
          RealizeBoundedPure (mapVarsQF (fK n) θK) ![W] ys := by
        have h1 := (realizeBoundedPure_inf _ _ ![W] ys).mp hmat
        have h2 := (realizeBoundedPure_inf _ _ ![W] ys).mp h1.1
        exact ⟨h2.1, h2.2, h1.2⟩
      have h0_val : ys ⟨0, by dsimp [N]; omega⟩ = [] := by
        have h := (realizeBoundedPure_mapVarsQF (A := A) (f0 n) hθ0_qf
          ![ys ⟨0, by dsimp [N]; omega⟩, W]
          (fun r : Fin (0 + e0) => ys ⟨(n + 1) + r.val, by dsimp [N]; omega⟩)
          ![W] ys (by intro s; cases s with | inl i => fin_cases i <;> rfl | inr r => rfl)).mp
          hmat'.1
        have hreal : RealizePure ψ0 (Fin.snoc ![ys ⟨0, by dsimp [N]; omega⟩] W) := by
          rw [realizePure_iff_bounded, hθ0]
          refine ⟨fun r => ys ⟨(n + 1) + r.val, by dsimp [N]; omega⟩, ?_⟩
          convert h using 1
          · funext i; fin_cases i <;> rfl
          · funext r
            have hr : r = Fin.natAdd 0 ⟨r.val, by omega⟩ := by ext; simp
            conv_lhs => rw [hr, Fin.append_right]
        exact (hψ0 ![ys ⟨0, by dsimp [N]; omega⟩]).mpr hreal
      have hsteps := (hstep_sem ys n le_rfl).mp hmat'.2.1
      have hchain : ∀ j (hj : j ≤ n),
          ys ⟨j, by dsimp [N]; omega⟩ = List.replicate j a := by
        intro j
        induction j with
        | zero => intro _; exact h0_val
        | succ j ihj =>
          intro hj
          have hjprev := ihj (by omega)
          have hsj := hsteps j (by omega)
          have hreal : RealizePure ψS
              (Fin.snoc ![ys ⟨j, by dsimp [N]; omega⟩, ys ⟨j + 1, by dsimp [N]; omega⟩] W) := by
            rw [realizePure_iff_bounded, hθS]
            refine ⟨fun r => ys ⟨(n + 1) + e0 + j * eS + r.val, by
              dsimp [N]
              have hle : (j + 1) * eS ≤ n * eS := Nat.mul_le_mul_right eS (by omega)
              rw [add_mul, one_mul] at hle; omega⟩, ?_⟩
            convert hsj using 1
            · funext i; fin_cases i <;> rfl
            · funext r
              have hr : r = Fin.natAdd 0 ⟨r.val, by omega⟩ := by ext; simp
              conv_lhs => rw [hr, Fin.append_right]
          have hsucc := (hψS ![ys ⟨j, by dsimp [N]; omega⟩, ys ⟨j + 1, by dsimp [N]; omega⟩]).mpr
            hreal
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hsucc
          rw [hsucc.2, hjprev, ← List.replicate_succ']
      have hK_real : RealizePure ψK (Fin.snoc ![List.replicate n a] W) := by
        have h := (realizeBoundedPure_mapVarsQF (A := A) (fK n) hθK_qf
          ![ys ⟨n, by dsimp [N]; omega⟩, W]
          (fun r : Fin (0 + eK) => ys ⟨(n + 1) + e0 + n * eS + r.val, by dsimp [N]; omega⟩)
          ![W] ys (by intro s; cases s with | inl i => fin_cases i <;> rfl | inr r => rfl)).mp
          hmat'.2.2
        rw [realizePure_iff_bounded, hθK]
        refine ⟨fun r => ys ⟨(n + 1) + e0 + n * eS + r.val, by dsimp [N]; omega⟩, ?_⟩
        convert h using 1
        · funext i; fin_cases i
          · simp [hchain n le_rfl]
          · rfl
        · funext r
          have hr : r = Fin.natAdd 0 ⟨r.val, by omega⟩ := by ext; simp
          conv_lhs => rw [hr, Fin.append_right]
      obtain ⟨m', hKm', heq⟩ := (hψK ![List.replicate n a]).mpr hK_real
      have hmn : n = m' := by
        have := congrArg List.length heq
        simpa using this
      rwa [hmn]
    · intro hKn
      have h0_ex : ∃ w0 : Fin e0 → List A,
          RealizeBoundedPure θ0 ![([]: List A), W] (Fin.append Fin.elim0 w0) := by
        have h := (hψ0 ![([] : List A)]).mp rfl
        rw [realizePure_iff_bounded, hθ0] at h
        obtain ⟨w0, hw0⟩ := h
        exact ⟨w0, by convert hw0 using 1; funext i; fin_cases i <;> rfl⟩
      obtain ⟨w0, hw0⟩ := h0_ex
      have hS_ex : ∀ j : Fin n, ∃ wS : Fin eS → List A,
          RealizeBoundedPure θS ![List.replicate j.val a, List.replicate (j.val + 1) a, W]
            (Fin.append Fin.elim0 wS) := by
        intro j
        have h := (hψS ![List.replicate j.val a, List.replicate (j.val + 1) a]).mp
          ⟨(mem_star_singleton_iff a _).mpr ⟨j.val, rfl⟩, List.replicate_succ'⟩
        rw [realizePure_iff_bounded, hθS] at h
        obtain ⟨wS, hwS⟩ := h
        exact ⟨wS, by convert hwS using 1; funext i; fin_cases i <;> rfl⟩
      choose wS hwS using hS_ex
      have hK_ex : ∃ wK : Fin eK → List A,
          RealizeBoundedPure θK ![List.replicate n a, W] (Fin.append Fin.elim0 wK) := by
        have h := (hψK ![List.replicate n a]).mp ⟨n, hKn, rfl⟩
        rw [realizePure_iff_bounded, hθK] at h
        obtain ⟨wK, hwK⟩ := h
        exact ⟨wK, by convert hwK using 1; funext i; fin_cases i <;> rfl⟩
      obtain ⟨wK, hwK⟩ := hK_ex
      let ys : Fin (N n) → List A := fun idx =>
        if h1 : idx.val < n + 1 then List.replicate idx.val a
        else if h2 : idx.val < (n + 1) + e0 then w0 ⟨idx.val - (n + 1), by omega⟩
        else if h3 : idx.val < (n + 1) + e0 + n * eS then
          if heS : 0 < eS then
            let off := idx.val - ((n + 1) + e0)
            wS ⟨off / eS, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ ⟨off % eS,
              Nat.mod_lt _ heS⟩
          else []
        else wK ⟨idx.val - ((n + 1) + e0 + n * eS), by
          have hlt := idx.isLt; dsimp [N] at hlt; omega⟩
      have hys_chain : ∀ j (hj : j ≤ n),
          ys ⟨j, by dsimp [N]; omega⟩ = List.replicate j a := fun j hj => by
        simp only [ys, show j < n + 1 by omega, dite_true]
      have hys_w0 : ∀ r : Fin (0 + e0),
          ys ⟨(n + 1) + r.val, by dsimp [N]; omega⟩ = Fin.append Fin.elim0 w0 r := fun r => by
        simp only [ys, show ¬ ((n + 1) + r.val < n + 1) by omega,
          show (n + 1) + r.val < (n + 1) + e0 by have := r.isLt; omega, dite_true, dite_false]
        have hr : r = Fin.natAdd 0 ⟨r.val, by omega⟩ := by ext; simp
        conv_rhs => rw [hr, Fin.append_right]
        simp only [Nat.add_sub_cancel_left]
      have hys_wS : ∀ j (hj : j < n) (r : Fin (0 + eS)),
          ys ⟨(n + 1) + e0 + j * eS + r.val, by
            dsimp [N]
            have hr : r.val < eS := by simpa using r.isLt
            have hle : (j + 1) * eS ≤ n * eS := Nat.mul_le_mul_right eS (by omega)
            rw [add_mul, one_mul] at hle; omega⟩ =
          Fin.append Fin.elim0 (wS ⟨j, hj⟩) r := by
        intro j hj r
        have hr : r.val < eS := by simpa using r.isLt
        have heS : 0 < eS := by omega
        have hle : (j + 1) * eS ≤ n * eS := Nat.mul_le_mul_right eS (by omega)
        rw [add_mul, one_mul] at hle
        simp only [ys, show ¬ ((n + 1) + e0 + j * eS + r.val < n + 1) by omega,
          show ¬ ((n + 1) + e0 + j * eS + r.val < (n + 1) + e0) by omega,
          show (n + 1) + e0 + j * eS + r.val < (n + 1) + e0 + n * eS by omega, heS,
          dite_true, dite_false]
        have hoff : (n + 1) + e0 + j * eS + r.val - ((n + 1) + e0) = r.val + j * eS := by omega
        have hdiv : (r.val + j * eS) / eS = j := by
          rw [Nat.add_mul_div_right _ _ heS, Nat.div_eq_of_lt hr, Nat.zero_add]
        have hmod : (r.val + j * eS) % eS = r.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        have hr' : r = Fin.natAdd 0 ⟨r.val, hr⟩ := by ext; simp
        conv_rhs => rw [hr', Fin.append_right]
        simp only [hoff, hdiv, hmod]
      have hys_wK : ∀ r : Fin (0 + eK),
          ys ⟨(n + 1) + e0 + n * eS + r.val, by dsimp [N]; omega⟩ =
            Fin.append Fin.elim0 wK r := fun r => by
        simp only [ys, show ¬ ((n + 1) + e0 + n * eS + r.val < n + 1) by omega,
          show ¬ ((n + 1) + e0 + n * eS + r.val < (n + 1) + e0) by omega,
          show ¬ ((n + 1) + e0 + n * eS + r.val < (n + 1) + e0 + n * eS) by omega, dite_false]
        have hr : r = Fin.natAdd 0 ⟨r.val, by omega⟩ := by ext; simp
        conv_rhs => rw [hr, Fin.append_right]
        simp only [Nat.add_sub_cancel_left]
      refine ⟨ys, ?_⟩
      refine (realizeBoundedPure_inf _ _ ![W] ys).mpr
        ⟨(realizeBoundedPure_inf _ _ ![W] ys).mpr ⟨?_, ?_⟩, ?_⟩
      · exact (realizeBoundedPure_mapVarsQF (A := A) (f0 n) hθ0_qf ![([]: List A), W]
          (Fin.append Fin.elim0 w0) ![W] ys (by
            intro s; cases s with
            | inl i =>
              fin_cases i
              · exact hys_chain 0 (Nat.zero_le n)
              · rfl
            | inr r => exact hys_w0 r)).mpr hw0
      · refine (hstep_sem ys n le_rfl).mpr fun j hj => ?_
        have h := hwS ⟨j, hj⟩
        convert h using 1
        · funext i; fin_cases i
          · exact hys_chain j (le_of_lt hj)
          · exact hys_chain (j + 1) hj
          · rfl
        · funext r; exact hys_wS j hj r
      · exact (realizeBoundedPure_mapVarsQF (A := A) (fK n) hθK_qf ![List.replicate n a, W]
          (Fin.append Fin.elim0 wK) ![W] ys (by
            intro s; cases s with
            | inl i =>
              fin_cases i
              · exact hys_chain n le_rfl
              · rfl
            | inr r => exact hys_wK r)).mpr hwK
  have hcode_prim : Primrec fun n => orderFormulaCode (φ n) := by
    have hbit_t : Primrec fun m : ℕ => Nat.bit true m :=
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq fun m => by
        simp [Nat.bit]
    have hcode0 : Primrec fun n => orderBoundedFormulaCode (mapVarsQF (f0 n) θ0) := by
      refine primrec_orderBoundedFormulaCode_mapVarsQF θ0 hθ0_qf hN_prim f0 fun i => ?_
      cases i with
      | inl j =>
        fin_cases j
        · exact Primrec.const (Nat.bit true 0)
        · exact Primrec.const (Nat.bit false 0)
      | inr r =>
        exact (hbit_t.comp (Primrec.nat_add.comp Primrec.succ (Primrec.const r.val))).of_eq
          fun n => rfl
    have hcodeK : Primrec fun n => orderBoundedFormulaCode (mapVarsQF (fK n) θK) := by
      refine primrec_orderBoundedFormulaCode_mapVarsQF θK hθK_qf hN_prim fK fun i => ?_
      cases i with
      | inl j =>
        fin_cases j
        · exact (hbit_t.comp Primrec.id).of_eq fun n => rfl
        · exact Primrec.const (Nat.bit false 0)
      | inr r =>
        have hidx : Primrec fun n => (n + 1) + e0 + n * eS + r.val :=
          Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp Primrec.succ (Primrec.const e0))
              (Primrec.nat_mul.comp Primrec.id (Primrec.const eS)))
            (Primrec.const r.val)
        exact (hbit_t.comp hidx).of_eq fun n => rfl
    let Np : ℕ → ℕ := fun u => N u.unpair.1
    have hNp : Primrec Np := hN_prim.comp (Primrec.fst.comp Primrec.unpair)
    let fS_tot : ∀ u, Fin 3 ⊕ Fin (0 + eS) → Fin 1 ⊕ Fin (Np u) := fun u s =>
      let n := u.unpair.1
      let j := u.unpair.2
      if hj : j < n then fS n j hj s else Sum.inl 0
    have hcodeS_pair : Primrec fun u => orderBoundedFormulaCode (mapVarsQF (fS_tot u) θS) := by
      refine primrec_orderBoundedFormulaCode_mapVarsQF θS hθS_qf hNp fS_tot fun i => ?_
      have hlt : PrimrecPred fun u : ℕ => u.unpair.2 < u.unpair.1 :=
        Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair)
      cases i with
      | inl q =>
        fin_cases q
        · refine (Primrec.ite hlt
            (hbit_t.comp (Primrec.snd.comp Primrec.unpair))
            (Primrec.const (Nat.bit false 0))).of_eq fun u => ?_
          dsimp only [fS_tot]; split_ifs <;> rfl
        · refine (Primrec.ite hlt
            (hbit_t.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)))
            (Primrec.const (Nat.bit false 0))).of_eq fun u => ?_
          dsimp only [fS_tot]; split_ifs <;> rfl
        · refine (Primrec.const (Nat.bit false 0)).of_eq fun u => ?_
          dsimp only [fS_tot]; split_ifs <;> rfl
      | inr r =>
        have hidx : Primrec fun u : ℕ =>
            (u.unpair.1 + 1) + e0 + u.unpair.2 * eS + r.val :=
          Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp
                (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair))
                (Primrec.const e0))
              (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const eS)))
            (Primrec.const r.val)
        refine (Primrec.ite hlt (hbit_t.comp hidx) (Primrec.const (Nat.bit false 0))).of_eq
          fun u => ?_
        dsimp only [fS_tot]; split_ifs <;> rfl
    let stepCode : ℕ → ℕ → ℕ := fun n =>
      Nat.rec (TauCeti.FormulaCode.top (N n)) fun j acc =>
        TauCeti.FormulaCode.inf acc
          (orderBoundedFormulaCode (mapVarsQF (fS_tot (Nat.pair n j)) θS))
    let stepPair : ℕ → ℕ × ℕ → ℕ × ℕ := fun n p =>
      (p.1 + 1, TauCeti.FormulaCode.inf p.2
        (orderBoundedFormulaCode (mapVarsQF (fS_tot (Nat.pair n p.1)) θS)))
    have hstepPair_prim : Primrec₂ stepPair := by
      have hcur : Primrec fun q : ℕ × (ℕ × ℕ) =>
          orderBoundedFormulaCode (mapVarsQF (fS_tot (Nat.pair q.1 q.2.1)) θS) :=
        hcodeS_pair.comp (Primrec₂.natPair.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      exact (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (TauCeti.FormulaCode.primrec₂_inf.comp (Primrec.snd.comp Primrec.snd) hcur)).to₂
    have hstepPair_iter : ∀ n k,
        (stepPair n)^[k] (0, TauCeti.FormulaCode.top (N n)) = (k, stepCode n k) := by
      intro n k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
    have hsc : Primrec fun n => stepCode n n := by
      refine (Primrec.snd.comp (Primrec.nat_iterate Primrec.id
        (Primrec.pair (Primrec.const 0) (TauCeti.FormulaCode.primrec_top.comp hN_prim))
        hstepPair_prim)).of_eq fun n => ?_
      dsimp only [id]
      rw [hstepPair_iter n n]
    have hstepCode_eq : ∀ n m (hm : m ≤ n),
        orderBoundedFormulaCode (stepConj n m hm) = stepCode n m := by
      have hf_eq : ∀ u n m (hm : m < n), u.unpair.1 = n → u.unpair.2 = m →
          orderBoundedFormulaCode (mapVarsQF (fS n m hm) θS) =
            orderBoundedFormulaCode (mapVarsQF (fS_tot u) θS) := by
        intro u n m hm h1 h2
        subst h1; subst h2
        congr 2
        funext s
        dsimp only [fS_tot]
        simp only [hm, dite_true]
      intro n m
      induction m with
      | zero =>
        intro _
        simp [stepConj, stepCode, orderBoundedFormulaCode_top]
      | succ m ih =>
        intro hm
        dsimp only [stepConj, stepCode]
        rw [orderBoundedFormulaCode_inf, ih (Nat.le_of_succ_le hm)]
        congr 1
        exact hf_eq (Nat.pair n m) n m hm (by simp) (by simp)
    have hmat_prim : Primrec fun n => orderBoundedFormulaCode (matrix n) := by
      refine (TauCeti.FormulaCode.primrec₂_inf.comp
        (TauCeti.FormulaCode.primrec₂_inf.comp hcode0 hsc) hcodeK).of_eq fun n => ?_
      simp [matrix, orderBoundedFormulaCode_inf, hstepCode_eq n n le_rfl]
    have hex_iter_prim : Primrec₂ (fun (k c : ℕ) => (TauCeti.FormulaCode.ex)^[k] c) :=
      Primrec.nat_iterate Primrec.fst Primrec.snd
        (TauCeti.FormulaCode.primrec_ex.comp Primrec.snd).to₂
    refine (hex_iter_prim.comp hN_prim hmat_prim).of_eq fun n => ?_
    exact (orderFormulaCode_exIter (N n) (matrix n)).symm
  refine ⟨W, fun hdec => hK_undec ?_⟩
  obtain ⟨inst, hf⟩ := hdec
  let _ : DecidablePred fun n => ∃ ψ : Language.order.Formula (Fin 1),
      IsSigmaFormula 1 ψ ∧ orderFormulaCode ψ = orderFormulaCode (φ n) ∧ RealizePure ψ ![W] :=
    fun n => inst (orderFormulaCode (φ n))
  have h1 : ComputablePred fun n => ∃ ψ : Language.order.Formula (Fin 1),
      IsSigmaFormula 1 ψ ∧ orderFormulaCode ψ = orderFormulaCode (φ n) ∧ RealizePure ψ ![W] :=
    ⟨inferInstance, hf.comp hcode_prim.to_comp⟩
  refine h1.of_eq fun n => ?_
  constructor
  · rintro ⟨ψ, _, hcode_eq, hreal⟩
    have hEq : ψ = φ n := orderFormulaCode_injective hcode_eq
    rw [hEq] at hreal
    exact (hφ_sem n).mp hreal
  · intro hKn
    exact ⟨φ n, hφ_sig n, rfl, (hφ_sem n).mpr hKn⟩

end MagicConstantUndecidable

end Papers.arxiv_2210_15642
