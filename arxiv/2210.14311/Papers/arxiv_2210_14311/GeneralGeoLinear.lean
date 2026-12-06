module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14311.TreeTools
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# General Geometric and Linear Composite Ramsey Theorems for `arxiv-2210.14311`

Formalization of Section 4 in Matt Bowen's *Composite Ramsey theorems via trees*
(`main.tex`, lines 396–475):
- Prop 4.1 / Claim 4.2 (`geo proof`, `geo`): `claim_geo`, `geo_proof_ambient`, `geo_proof`,
  `geomPolySet_eval_mem`, `RadoSystem.geomPolySet_isAmbientCompositeRamsey`.
- Prop 4.3 / Claim 4.4 (`linear proof`, `arith claim`): `claim_linear`,
  `linear_proof_ambient`, `IsLinearRamseySystem.isAmbientCompositeRamsey`, `linear_proof`.
-/

namespace Papers.arxiv_2210_14311

public section
noncomputable section

/-! ### 1. Shared tree-focusing infrastructure -/

/-- Descendant-tuple query index at tree level `r` for `P : ℕ → Finset (PolySpace (n + 1))`
up to depth `R`. -/
@[expose] def SubtreeQuery {n : ℕ} (R : ℕ) (P : ℕ → Finset (PolySpace (n + 1))) (r : ℕ) : Type :=
  Unit ⊕ (Σ k : {k : ℕ // r < k ∧ k ≤ R}, ∀ j : {j : ℕ // r < j ∧ j ≤ k}, P j.1)

/-- Explicit definitional unfolding for `SubtreeQuery`. -/
lemma subtreeQuery_def {n : ℕ} (R : ℕ) (P : ℕ → Finset (PolySpace (n + 1))) (r : ℕ) :
    SubtreeQuery R P r =
      (Unit ⊕ (Σ k : {k : ℕ // r < k ∧ k ≤ R}, ∀ j : {j : ℕ // r < j ∧ j ≤ k}, P j.1)) :=
  rfl

private lemma subtreeQuery_finite {n : ℕ} (R : ℕ) (P : ℕ → Finset (PolySpace (n + 1)))
    (r : ℕ) : Finite (SubtreeQuery R P r) := by
  refine Finite.of_injective (fun q : SubtreeQuery R P r ↦ match q with
    | Sum.inl () => (none : Option (Fin (R + 1) × ∀ j : Fin (R + 1), Option ↥(P j.1)))
    | Sum.inr ⟨k, f⟩ => some (⟨k.1, Nat.lt_succ_of_le k.2.2⟩, fun j ↦
        if hj : r < j.1 ∧ j.1 ≤ k.1 then some (f ⟨j.1, hj⟩) else none)) fun q₁ q₂ h ↦ ?_
  rcases q₁ with ⟨⟩ | ⟨k₁, f₁⟩ <;> rcases q₂ with ⟨⟩ | ⟨k₂, f₂⟩ <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq] at h <;> try rfl
  obtain rfl := Subtype.ext h.1; congr 2; funext j; simpa only [j.2, and_self, ↓reduceDIte,
    Option.some.injEq] using congrFun h.2 ⟨j.1, Nat.lt_succ_of_le (j.2.2.trans k₁.2.2)⟩

private def subtreeQueryMap {n R : ℕ} {P₁ P₂ : ℕ → Finset (PolySpace (n + 1))} {r : ℕ}
    (hEq : ∀ j, r < j → j ≤ R → P₁ j = P₂ j) : SubtreeQuery R P₁ r → SubtreeQuery R P₂ r
  | Sum.inl u => Sum.inl u
  | Sum.inr ⟨k, f⟩ => Sum.inr ⟨k, fun j ↦ ⟨(f j).1, hEq j.1 j.2.1 (j.2.2.trans k.2.2) ▸ (f j).2⟩⟩

private def treeFn {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))}
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) {m : Fin (R + 2)}
    (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) (s : ℕ) : PolySpace n :=
  if hs : s < m.1 then ev s (t ⟨s, hs⟩).1 else Classical.arbitrary (PolySpace n)

private def treeProd {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))}
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) {m : Fin (R + 2)}
    (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) : PolySpace n :=
  intervalProd (treeFn ev t) 0 (m.1 - 1)

private lemma treeProd_eq {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))}
    {ev₁ ev₂ : ℕ → PolySpace (n + 1) → PolySpace n} {m₁ m₂ : Fin (R + 2)} (hm0 : 0 < m₁.1)
    (hm : m₁.1 = m₂.1) (hEv : ∀ s, s < m₁.1 → ev₁ s = ev₂ s)
    (t₁ : LevelTree R (fun s ↦ ↥(P_fin s.1)) m₁) (t₂ : LevelTree R (fun s ↦ ↥(P_fin s.1)) m₂)
    (ht : ∀ (j : ℕ) (h₁ : j < m₁.1) (h₂ : j < m₂.1), (t₁ ⟨j, h₁⟩).1 = (t₂ ⟨j, h₂⟩).1) :
    treeProd ev₁ t₁ = treeProd ev₂ t₂ := by
  obtain rfl := Fin.ext hm; exact intervalProd_congr (Nat.zero_le _) fun s _ _ ↦ by
    simp only [treeFn, show s < m₁.1 by omega, ↓reduceDIte, hEv s (by omega), ht s _ _]

private def extendPrefix {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))} {m k : ℕ}
    (_ : m ≤ k) (_ : k ≤ R) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
    (q : ℕ → PolySpace (n + 1)) (hq : ∀ s, m ≤ s → s ≤ k → q s ∈ P_fin s) :
    LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨k + 1, by omega⟩ :=
  fun j ↦ if hj : j.1 < m then t ⟨j.1, hj⟩
    else ⟨q j.1, hq j.1 (by omega) (by have hj' : j.1 < k + 1 := j.isLt; omega)⟩

private lemma levelTree_eq_snoc {R : ℕ} {F : Fin (R + 1) → Type*} {k : ℕ} (hk : k < R + 1)
    (t₁ : LevelTree R F ⟨k + 1, Nat.succ_lt_succ hk⟩)
    (t₀ : LevelTree R F ⟨k, Nat.lt_succ_of_lt hk⟩) (x : F ⟨k, hk⟩)
    (hLt : ∀ j (hj : j < k), t₁ ⟨j, Nat.lt_succ_of_lt hj⟩ = t₀ ⟨j, hj⟩)
    (hLast : t₁ ⟨k, Nat.lt_succ_self k⟩ = x) : t₁ = LevelTree.snoc hk t₀ x := funext fun j ↦
  if hj : j.1 < k then (hLt j.1 hj).trans (LevelTree.snoc_castLT hk t₀ x ⟨j.1, hj⟩).symm
  else (Fin.ext (show j.1 = k by have hj' : j.1 < k + 1 := j.isLt; omega) :
    j = ⟨k, Nat.lt_succ_self k⟩) ▸ hLast.trans (LevelTree.snoc_last hk t₀ x).symm

private def clearedTerm {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))}
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) (i : ℕ) (_ : i ≤ R) (p : PolyAmbient (n + 1))
    (a : Fin (i + 1)) (u : LevelTree R (fun q ↦ ↥(P_fin q.1)) ⟨i + 1, by omega⟩) :
    PolyAmbient (n + 1) :=
  let num := compAmbient p <| if a.1 < i then mulByLowerPos
    (intervalProd (treeFn ev u) a.1 (i - 1)) (u ⟨i, Nat.lt_succ_self i⟩).1
    else (u ⟨i, Nat.lt_succ_self i⟩).1
  if 0 < a.1 then let D := intervalProd (treeFn ev u) 0 (a.1 - 1)
    smulPosDenom (ambientToFrac n D.1)⁻¹ D.2.isPosFrac_ambientToFrac.inv.isPosDenom num else num

private lemma clearedTerm_spec {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))}
    (ev : ℕ → PolySpace (n + 1) → PolySpace n) (i : ℕ) (hi : i ≤ R) (d_i : PolySpace n)
    (p : PolyAmbient (n + 1)) (a : Fin (i + 1))
    (u : LevelTree R (fun q ↦ ↥(P_fin q.1)) ⟨i + 1, by omega⟩)
    (heval_i : evalFrac (u ⟨i, Nat.lt_succ_self i⟩).1.1 d_i.1 =
      ambientToFrac n (ev i (u ⟨i, Nat.lt_succ_self i⟩).1).1) :
    (IsPosPoly p → IsPosPoly (clearedTerm ev i hi p a u)) ∧
    (a.1 = 0 → evalFrac (clearedTerm ev i hi p a u) d_i.1 =
      evalFrac p (intervalProd (treeFn ev u) a.1 i).1) ∧
    (0 < a.1 → ambientToFrac n (intervalProd (treeFn ev u) 0 (a.1 - 1)).1 *
      evalFrac (clearedTerm ev i hi p a u) d_i.1 =
        evalFrac p (intervalProd (treeFn ev u) a.1 i).1) := by
  dsimp only [clearedTerm]; let D := intervalProd (treeFn ev u) 0 (a.1 - 1)
  let tail := if a.1 < i then mulByLowerPos (intervalProd (treeFn ev u) a.1 (i - 1))
    (u ⟨i, Nat.lt_succ_self i⟩).1 else (u ⟨i, Nat.lt_succ_self i⟩).1
  have hnum : evalFrac (compAmbient p tail) d_i.1 =
      evalFrac p (intervalProd (treeFn ev u) a.1 i).1 := by
    dsimp only [tail]; split_ifs
    · have hsp := intervalProd_succ_right (treeFn ev u) (show a.1 ≤ i - 1 by omega)
      rw [show (i - 1) + 1 = i by omega] at hsp
      simp only [hsp, evalFrac_compAmbient, evalFrac_mulByLowerPos, treeFn, Nat.lt_succ_self,
        ↓reduceDIte, heval_i, ← map_mul, ← polySpace_coe_mul, ← evalFrac_def]
    · simp only [show a.1 = i by omega, intervalProd_self, evalFrac_compAmbient, treeFn,
        Nat.lt_succ_self, ↓reduceDIte, heval_i, ← evalFrac_def]
  have hpos : IsPosPoly tail := by dsimp only [tail]; split_ifs; exacts
    [(mulByLowerPosSpace_coe _ _).symm ▸ (mulByLowerPosSpace _ _).2, (u ⟨i, _⟩).1.2]
  dsimp only [tail] at hnum hpos; refine ⟨fun hp ↦ ?_,
    fun h0 ↦ by simpa only [h0, lt_self_iff_false, ↓reduceIte] using hnum, fun ha0 ↦ by
      simp only [ha0, ↓reduceIte, evalFrac_smulPosDenom, ← mul_assoc]
      rw [mul_inv_cancel₀ D.2.isPosFrac_ambientToFrac.ne_zero, one_mul, hnum]⟩
  by_cases ha0 : 0 < a.1 <;> simp only [ha0, ↓reduceIte]
  exacts [(hp.compAmbient hpos).smulPosDenom D.2.isPosFrac_ambientToFrac.inv, hp.compAmbient hpos]

private lemma exists_infinite_monochromatic {n R : ℕ} (c : PolySpace n → Fin R) :
    ∃ col₀ : Fin R, Set.IsAddPiecewiseSyndeticSet {a : PolySpace n | c a = col₀} :=
  let ⟨col₀, _, hA0⟩ := lemma_tech PaperLib.Set.isAddCentralSet_univ.isAddPiecewiseSyndeticSet
    (fun a _ ↦ Set.mem_iUnion₂.mpr ⟨c a, Finset.mem_univ _, rfl⟩ :
      (Set.univ : Set (PolySpace n)) ⊆ ⋃ col ∈ (Finset.univ : Finset (Fin R)), {a | c a = col})
  ⟨col₀, by rwa [Set.univ_inter] at hA0⟩

private def chooseEval {n : ℕ} (p : PolyAmbient (n + 1)) (z : PolySpace n) : PolyAmbient n :=
  let _ := Classical.propDecidable (∃ w : PolyAmbient n, evalFrac p z.1 = ambientToFrac n w)
  if h : ∃ w : PolyAmbient n, evalFrac p z.1 = ambientToFrac n w then h.choose else 0

private lemma chooseEval_eq {n : ℕ} {p : PolyAmbient (n + 1)} {z : PolySpace n}
    {w : PolyAmbient n} (hw : evalFrac p z.1 = ambientToFrac n w) : chooseEval p z = w := by
  dsimp only [chooseEval]; split_ifs with h
  exacts [ambientToFrac_injective n (h.choose_spec.symm.trans hw), absurd ⟨w, hw⟩ h]

private lemma buildForwardFocusTree {n R : ℕ} (c : PolySpace n → Fin R)
    (P : Finset (PolyAmbient (n + 1))) (P_fin : ℕ → Finset (PolySpace (n + 1))) :
    ∃ (d : ℕ → PolySpace n) (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (A_tree : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Set (PolySpace n))
      (color_of : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Fin R),
      (∀ s ≤ R, ∀ p ∈ P_fin s,
        evalFrac p.1 (d s).1 = ambientToFrac n (ev s p).1 ∧ ambientToFrac n (ev s p).1 ≠ 1) ∧
      (∀ m t, (A_tree m t).Infinite) ∧ (∀ m t, ∀ x ∈ A_tree m t, c x = color_of m t) ∧
      (∀ (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) (k : ℕ), m.1 ≤ k → k ≤ R →
        ∀ q : ℕ → PolySpace (n + 1), (∀ s, m.1 ≤ s → s ≤ k → q s ∈ P_fin s) →
        ∀ x ∈ A_tree m t, ∀ p ∈ P, ∃ w : PolyAmbient n,
          evalFrac p (intervalProd (fun s ↦ ev s (q s)) m.1 k).1 = ambientToFrac n w ∧
          (IsPosPoly p → IsPosPoly w) ∧ ∃ y : PolySpace n, y.1 = x.1 + w ∧ c y = color_of m t) ∧
      (∀ (m : ℕ) (hm : m < R + 1) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
        (p : ↥(P_fin m)), (fun x ↦ ev m p.1 * x) '' A_tree ⟨m, by omega⟩ t =
          A_tree ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p)) := by
  classical
  obtain ⟨col₀, hA0_PS⟩ := exists_infinite_monochromatic c
  let clearedSet (ev : ℕ → PolySpace (n + 1) → PolySpace n) (i : ℕ) (hi : i ≤ R) :=
    (P_fin i).image Subtype.val ∪ (Finset.univ : Finset (↥P × Fin (i + 1) ×
      LevelTree R (fun q ↦ ↥(P_fin q.1)) ⟨i + 1, by omega⟩)).image
      fun v ↦ clearedTerm ev i hi v.1.1 v.2.1 v.2.2
  have hCleared_congr {ev₁ ev₂} (i : ℕ) (hi : i ≤ R) (hEv : ∀ s, s < i → ev₁ s = ev₂ s) :
      clearedSet ev₁ i hi = clearedSet ev₂ i hi := by
    dsimp only [clearedSet]; refine congrArg _ (Finset.image_congr fun v _ ↦ ?_)
    have hip l h (h1 : l ≤ h) (h2 : h < i) :
        intervalProd (treeFn ev₁ v.2.2) l h = intervalProd (treeFn ev₂ v.2.2) l h :=
      intervalProd_congr h1 fun s _ hs ↦ by simp only [treeFn,
        Nat.lt_succ_of_lt (lt_of_le_of_lt hs h2), ↓reduceDIte, hEv s (lt_of_le_of_lt hs h2)]
    dsimp only [clearedTerm]; split_ifs
    exacts [by simp only [hip 0 (v.2.1.1 - 1) (Nat.zero_le _) (by omega),
        hip v.2.1.1 (i - 1) (by omega) (by omega)],
      by simp only [hip 0 (v.2.1.1 - 1) (Nat.zero_le _) (by omega)],
      by rw [hip v.2.1.1 (i - 1) (by omega) (by omega)], rfl]
  have hStepInv : ∀ (u : ℕ) (hu : u ≤ R + 1), ∃ (d : ℕ → PolySpace n)
      (ev : ℕ → PolySpace (n + 1) → PolySpace n) (A' : ℕ → Set (PolySpace n)),
      Set.IsAddPiecewiseSyndeticSet (A' u) ∧ A' 0 = {a | c a = col₀} ∧ ∀ s (hs : s < u),
      A' (s + 1) ⊆ A' s ∧
      (∀ p ∈ P_fin s, evalFrac p.1 (d s).1 = ambientToFrac n (ev s p).1 ∧
        ambientToFrac n (ev s p).1 ≠ 1) ∧
      (∀ p' ∈ clearedSet ev s (by omega),
        evalFrac p' (d s).1 = ambientToFrac n (chooseEval p' (d s)) ∧
        (IsPosPoly p' → IsPosPoly (chooseEval p' (d s))) ∧
        ∀ a ∈ A' (s + 1), ∃ b ∈ A' s, b.1 = a.1 + chooseEval p' (d s)) ∧
      (∀ (m : ℕ) (_ : 0 < m) (_ : m ≤ s + 1)
        (t : LevelTree R (fun q ↦ ↥(P_fin q.1)) ⟨m, by omega⟩), ∀ a₁ ∈ A' (s + 1),
        ∀ a₂ ∈ A' (s + 1), c (a₁ * treeProd ev t) = c (a₂ * treeProd ev t)) := by
    intro u hu; induction u with
    | zero => exact ⟨fun _ ↦ Classical.arbitrary _, fun _ _ ↦ Classical.arbitrary _,
        fun _ ↦ {a | c a = col₀}, hA0_PS, rfl, fun _ h ↦ by omega⟩
    | succ u ih =>
      obtain ⟨d_p, ev_p, A'_p, hA'u, hA0_p, hPrev⟩ := ih (by omega)
      let P'_i := clearedSet ev_p u (by omega)
      obtain ⟨d_i, w_i, _, _, hclr_i, hne_i, hAiPS⟩ := pvd_ambient_ne_one P'_i hA'u ∅
      let A_i := A'_p u ∩ ⋂ p' ∈ P'_i, {a : PolySpace n | ∃ b ∈ A'_p u, b.1 = a.1 + w_i p'}
      let ev_i : PolySpace (n + 1) → PolySpace n := fun p ↦ if hp : p ∈ P_fin u then
        ⟨w_i p.1, (hclr_i p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))).2 p.2⟩
        else Classical.arbitrary _
      let d_new s := if s = u then d_i else d_p s; let ev_new s := if s = u then ev_i else ev_p s
      let Idx := Σ j : Fin (u + 1), LevelTree R (fun q ↦ ↥(P_fin q.1)) ⟨j.1 + 1, by omega⟩
      have _ : ∀ j : Fin (u + 1), Finite (LevelTree R (fun q ↦ ↥(P_fin q.1))
        ⟨j.1 + 1, by omega⟩) := fun _ ↦ Pi.finite
      have _ : Fintype (Idx → Fin R) := Fintype.ofFinite _
      let colTup (a : PolySpace n) (v : Idx) := c (a * treeProd ev_new v.2)
      obtain ⟨col_i, _, hAnew⟩ := lemma_tech hAiPS (fun a _ ↦ Set.mem_iUnion₂.mpr
        ⟨colTup a, Finset.mem_univ _, rfl⟩ : A_i ⊆ ⋃ col ∈ Finset.univ, {a | colTup a = col})
      let A'_new k := if k = u + 1 then A_i ∩ {a | colTup a = col_i} else A'_p k
      refine ⟨d_new, ev_new, A'_new, by simpa only [A'_new, ↓reduceIte] using hAnew,
        by simpa only [A'_new, Nat.zero_ne_add_one u, ↓reduceIte] using hA0_p, fun s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hPrev s h
        have h1' := Nat.succ_ne_succ_iff.mpr h.ne; have h0' := Nat.ne_of_lt (Nat.lt_succ_of_lt h)
        refine ⟨by simpa only [A'_new, h.ne, h1', h0', ↓reduceIte] using h1,
          by simpa only [d_new, ev_new, h.ne, ↓reduceIte] using h2, fun p' hp' ↦ by
            simpa only [d_new, A'_new, h.ne, h1', h0', ↓reduceIte] using h3 p'
              ((hCleared_congr (ev₁ := ev_new) (ev₂ := ev_p) s (by omega) fun k _ ↦ by
                simp only [ev_new, show k ≠ u by omega, ↓reduceIte]) ▸ hp'),
          fun m hm0 hms t a₁ ha₁ a₂ ha₂ ↦ by
            simp only [A'_new, h1', ↓reduceIte] at ha₁ ha₂
            exact (treeProd_eq (ev₁ := ev_new) (ev₂ := ev_p) hm0 rfl (fun k hk ↦ by
              have : k < m := hk; simp only [ev_new, show k ≠ u by omega, ↓reduceIte])
              t t fun _ _ _ ↦ rfl).symm ▸ h4 m hm0 hms t a₁ ha₁ a₂ ha₂⟩
      · refine ⟨fun _ x ↦ by simp only [A'_new, ↓reduceIte,
            Nat.ne_of_lt (Nat.lt_succ_self s)] at x ⊢; exact x.1.1,
          fun p hp ↦ ⟨by simpa only [d_new, ev_new, ↓reduceIte, ev_i, hp, ↓reduceDIte] using
            (hclr_i p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))).1,
            by simpa only [ev_new, ↓reduceIte, ev_i, hp, ↓reduceDIte] using
              hne_i p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))⟩,
          fun p' hp' ↦ by
            rw [hCleared_congr (ev₁ := ev_new) (ev₂ := ev_p) s (by omega) fun k _ ↦ by
              simp only [ev_new, show k ≠ s by omega, ↓reduceIte]] at hp'
            simpa only [d_new, A'_new, ↓reduceIte, show s ≠ s + 1 by omega,
              chooseEval_eq (hclr_i p' hp').1] using ⟨(hclr_i p' hp').1, (hclr_i p' hp').2,
                fun _ x ↦ Set.mem_iInter₂.mp x.1.2 p' hp'⟩,
          fun m hm0 hms t a₁ ha₁ a₂ ha₂ ↦ by
            simp only [A'_new, ↓reduceIte] at ha₁ ha₂; let j : Fin (s + 1) := ⟨m - 1, by omega⟩
            let t_j : LevelTree R (fun q ↦ ↥(P_fin q.1)) ⟨j.1 + 1, by omega⟩ :=
              fun q ↦ t ⟨q.1, Nat.lt_of_lt_of_eq q.isLt (Nat.sub_add_cancel hm0)⟩
            simpa only [colTup, treeProd_eq (ev₁ := ev_new) (ev₂ := ev_new) (Nat.succ_pos j.1)
              (Nat.sub_add_cancel hm0) (fun _ _ ↦ rfl) t_j t fun _ _ _ ↦ rfl] using
              (congrFun ha₁.2 ⟨j, t_j⟩).trans (congrFun ha₂.2 ⟨j, t_j⟩).symm⟩
  obtain ⟨d, ev, A', hA'_top, hA0_eq', hInv⟩ := hStepInv (R + 1) le_rfl
  have hSub : ∀ j k, j ≤ k → k ≤ R + 1 → A' k ⊆ A' j := fun j k hjk ↦ by induction hjk with
    | refl => exact fun _ ↦ Set.Subset.rfl
    | step _ ih => exact fun _ x hx ↦ ih (by omega) ((hInv _ (by omega)).1 hx)
  let A_empty := A' (R + 1); have hA_inf := isAddPiecewiseSyndeticSet_infinite hA'_top
  let a₀ := hA_inf.nonempty.some; have ha₀ : a₀ ∈ A_empty := hA_inf.nonempty.some_mem
  let A_tree (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) :=
    if m.1 = 0 then A_empty else (fun a : PolySpace n ↦ treeProd ev t * a) '' A_empty
  let color_of (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) :=
    if m.1 = 0 then col₀ else c (a₀ * treeProd ev t)
  refine ⟨d, ev, A_tree, color_of, fun s hs ↦ (hInv s (by omega)).2.1, fun m t ↦ by
      dsimp [A_tree]; split_ifs
      exacts [hA_inf, hA_inf.image (mul_right_injective_polySpace (treeProd ev t)).injOn],
    fun m t x hx ↦ ?_, fun m t k hmk hkR q hq x hx p hpP ↦ ?_, fun m hm t p ↦ ?_⟩
  · dsimp only [A_tree, color_of] at hx ⊢; split_ifs at hx ⊢ with hm
    · exact hA0_eq'.subset (hSub 0 (R + 1) (Nat.zero_le _) le_rfl hx)
    · obtain ⟨a, ha, rfl⟩ := hx; simpa only [mul_comm a] using (hInv R (Nat.lt_succ_self R)).2.2.2
        m.1 (Nat.pos_of_ne_zero hm) (Nat.lt_succ_iff.mp m.isLt) t a ha a₀ ha₀
  · let u := extendPrefix hmk hkR (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m.1, by omega⟩) q hq
    let a : Fin (k + 1) := ⟨m.1, Nat.lt_succ_of_le hmk⟩; let p' := clearedTerm ev k hkR p a u
    obtain ⟨hwE, hwP, hwS⟩ := (hInv k (Nat.lt_succ_of_le hkR)).2.2.1 p' (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(⟨p, hpP⟩, a, u), Finset.mem_univ _, rfl⟩))
    have hPq : intervalProd (treeFn ev u) a.1 k = intervalProd (fun s ↦ ev s (q s)) m.1 k :=
      intervalProd_congr hmk fun s hms hsk ↦ by dsimp only [a] at hms; simp only [treeFn,
        Nat.lt_succ_of_le hsk, ↓reduceDIte, u, extendPrefix, show ¬ s < m.1 by omega]
    obtain ⟨hpPos, hE0, hEP⟩ := clearedTerm_spec ev k hkR (d k) p a u
      ((hInv k (Nat.lt_succ_of_le hkR)).2.1 _ (u ⟨k, Nat.lt_succ_self k⟩).2).1
    rw [hPq] at hE0 hEP; by_cases hm0 : m.1 = 0
    · simp only [A_tree, hm0, ↓reduceIte] at hx
      obtain ⟨y, hyA, hyE⟩ := hwS x (hSub (k + 1) (R + 1) (by omega) le_rfl hx)
      exact ⟨chooseEval p' (d k), by rw [← hwE, hE0 hm0], fun h ↦ hwP (hpPos h), y, hyE, by
        simp only [color_of, hm0, ↓reduceIte]
        exact hA0_eq'.subset (hSub 0 k (by omega) (by omega) hyA)⟩
    · have ha0 : 0 < a.1 := Nat.pos_of_ne_zero hm0
      simp only [A_tree, color_of, hm0, ↓reduceIte] at hx ⊢; obtain ⟨v, hvA, rfl⟩ := hx
      obtain ⟨b, hbA, hbE⟩ := hwS v (hSub (k + 1) (R + 1) (by omega) le_rfl hvA)
      set D := treeProd ev t; have hs1 := Nat.sub_add_cancel (lt_of_lt_of_le ha0 hmk)
      have hD : intervalProd (treeFn ev u) 0 (a.1 - 1) = D := intervalProd_congr (Nat.zero_le _)
        fun s _ hsa ↦ by
          have hsm : s < m.1 := Nat.lt_of_le_of_lt hsa (Nat.sub_lt ha0 one_pos)
          simp only [treeFn, hsm, lt_of_lt_of_le hsm (Nat.le_succ_of_le hmk),
            ↓reduceDIte, u, extendPrefix]
      exact ⟨D.1 * chooseEval p' (d k), by rw [map_mul, ← hwE, ← hD]; exact (hEP ha0).symm,
        fun h ↦ D.2.mul (hwP (hpPos h)), D * b, by
          rw [polySpace_coe_mul, polySpace_coe_mul, hbE, mul_add], by
          simpa only [D, mul_comm b] using (hInv (k - 1) (by omega)).2.2.2 m.1 ha0 (by omega) t
            b (hs1.symm ▸ hbA) a₀ (hs1.symm ▸ hSub k (R + 1) (by omega) le_rfl ha₀)⟩
  · dsimp only [A_tree]; by_cases hm0 : m = 0
    · subst hm0; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, treeProd,
        intervalProd_self, treeFn, Nat.lt_succ_self, ↓reduceDIte, LevelTree.snoc_last]
    · have hProd : treeProd ev (m := ⟨m + 1, Nat.succ_lt_succ hm⟩) (LevelTree.snoc hm t p) =
          treeProd ev (m := ⟨m, by omega⟩) t * ev m p.1 := by
        rw [treeProd, show (m + 1) - 1 = (m - 1) + 1 by omega, intervalProd_succ_right _
          (Nat.zero_le _), Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
        exact congrArg₂ (· * ·) (intervalProd_congr (Nat.zero_le _) fun s _ hsm ↦ by
          simp only [treeFn, show s < m by omega, show s < m + 1 by omega, ↓reduceDIte,
            LevelTree.snoc_castLT hm t p ⟨s, by omega⟩])
          (by simp only [treeFn, Nat.lt_succ_self, ↓reduceDIte, LevelTree.snoc_last])
      simp only [hm0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hProd]
      rw [Set.image_image]; simp only [mul_left_comm (ev m p.1) (treeProd ev t), mul_assoc]

private lemma extendTree_mul_mem {n R : ℕ} {P_fin : ℕ → Finset (PolySpace (n + 1))}
    {ev : ℕ → PolySpace (n + 1) → PolySpace n}
    {A_tree : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Set (PolySpace n)}
    (hSnoc : ∀ m (hm : m < R + 1) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
      (p : ↥(P_fin m)), (fun x ↦ ev m p.1 * x) '' A_tree ⟨m, by omega⟩ t =
        A_tree ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p))
    {m k : ℕ} (hmk : m ≤ k) (hkR : k ≤ R) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
    (q : ℕ → PolySpace (n + 1)) (hq : ∀ s, m ≤ s → s ≤ k → q s ∈ P_fin s) {x : PolySpace n}
    (hx : x ∈ A_tree ⟨m, by omega⟩ t) :
    intervalProd (fun s ↦ ev s (q s)) m k * x ∈
      A_tree ⟨k + 1, by omega⟩ (extendPrefix hmk hkR t q hq) := by
  induction k, hmk using Nat.le_induction with
  | base => rw [intervalProd_self, levelTree_eq_snoc (by omega)
      (extendPrefix le_rfl hkR t q hq) t ⟨q m, hq m le_rfl le_rfl⟩
      (fun j hj ↦ Subtype.ext <| by simp [extendPrefix, hj]) (Subtype.ext <| by
        simp [extendPrefix])]; exact hSnoc m (by omega) t _ ▸ Set.mem_image_of_mem _ hx
  | succ k hmk ih =>
    let t_p := extendPrefix hmk (Nat.le_of_succ_le hkR) t q fun s hs1 _ ↦ hq s hs1 (by omega)
    let p_t : ↥(P_fin (k + 1)) := ⟨q (k + 1), hq (k + 1) (by omega) le_rfl⟩
    rw [intervalProd_succ_right _ hmk, mul_comm _ (ev (k + 1) _), mul_assoc,
      levelTree_eq_snoc (by omega) (extendPrefix (Nat.le_succ_of_le hmk) hkR t q hq) t_p p_t
        (fun j hj ↦ Subtype.ext <| by simp [extendPrefix, t_p])
        (Subtype.ext <| by simp [extendPrefix, p_t, show ¬ k + 1 < m by omega])]
    exact hSnoc (k + 1) (by omega) t_p p_t ▸ Set.mem_image_of_mem _
      (ih (by omega) t (fun s hs1 _ ↦ hq s hs1 (by omega)) hx)

private lemma shift_extract_goals {n R : ℕ} {X : Set (PolySpace n)} (hX : X.Infinite)
    {P : Finset (PolyAmbient (n + 1))} {col : Fin R} {c : PolySpace n → Fin R} {z : PolySpace n}
    (hSh : ∀ x ∈ X, ∀ p ∈ P, ∃ w : PolyAmbient n, evalFrac p z.1 = ambientToFrac n w ∧
      (IsPosPoly p → IsPosPoly w) ∧ ∃ y : PolySpace n, y.1 = x.1 + w ∧ c y = col) :
    (∀ p ∈ P, evalFrac p z.1 = ambientToFrac n (chooseEval p z)) ∧
    (∀ p ∈ P, IsPosPoly p → IsPosPoly (chooseEval p z)) ∧
    (∀ x ∈ X, ∀ p ∈ P, ∃ y : PolySpace n, y.1 = x.1 + chooseEval p z ∧ c y = col) :=
  let ⟨x₀, hx₀⟩ := hX.nonempty
  ⟨fun p hp ↦ let ⟨_, hw, _⟩ := hSh x₀ hx₀ p hp; by rwa [chooseEval_eq hw],
   fun p hp h ↦ let ⟨_, hw, hwP, _⟩ := hSh x₀ hx₀ p hp; by rw [chooseEval_eq hw]; exact hwP h,
   fun x hx p hp ↦ let ⟨_, hw, _, y, hE, hc⟩ := hSh x hx p hp; ⟨y, by rwa [chooseEval_eq hw], hc⟩⟩

private lemma ambient_to_pos_evP {n R : ℕ} {κ : Type*} (P : Finset (PolySpace (n + 1)))
    (P_amb : Finset (PolyAmbient (n + 1))) (hP : ∀ p ∈ P, p.1 ∈ P_amb)
    (b : κ → PolySpace n) (X : Set (PolySpace n)) (col : Fin R) (c : PolySpace n → Fin R)
    (evP_amb : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n)
    (hEv : ∀ p ∈ P_amb, ∀ i, evalFrac p (b i).1 = ambientToFrac n (evP_amb p (b i)))
    (hPos : ∀ p ∈ P_amb, ∀ i, IsPosPoly p → IsPosPoly (evP_amb p (b i)))
    (hAdd : ∀ x ∈ X, ∀ i, ∀ p ∈ P_amb,
      ∃ y : PolySpace n, y.1 = x.1 + evP_amb p (b i) ∧ c y = col) :
    ∃ evP : PolySpace (n + 1) → PolySpace n → PolySpace n,
      (∀ p ∈ P, ∀ i, evalFrac p.1 (b i).1 = ambientToFrac n (evP p (b i)).1) ∧
      (∀ x ∈ X, ∀ i, ∀ p ∈ P, c (x + evP p (b i)) = col) := by
  classical
  let evP (p : PolySpace (n + 1)) (z : PolySpace n) : PolySpace n :=
    if h : IsPosPoly (evP_amb p.1 z) then ⟨evP_amb p.1 z, h⟩ else Classical.arbitrary _
  exact ⟨evP, fun p hp i ↦ by
      simpa only [evP, hPos p.1 (hP p hp) i p.2, ↓reduceDIte] using hEv p.1 (hP p hp) i,
    fun x hx i p hp ↦ let ⟨y, hyEq, hyc⟩ := hAdd x hx i p.1 (hP p hp)
      (Subtype.ext (by simpa only [evP, hPos p.1 (hP p hp) i p.2, ↓reduceDIte,
        polySpace_coe_add] using hyEq) : y = x + evP p (b i)) ▸ hyc⟩

/-! ### 2. Geometric composite Ramsey theorem (Proposition 4.1 & Claim 4.2) -/

private lemma subtreeQuery_ramsey_lift {n R r : ℕ} {ι : Type*}
    {ℬ : Set (ι → PolySpace (n + 1))} {P_fin P_tail : ℕ → Finset (PolySpace (n + 1))}
    {P_base : Finset (PolySpace (n + 1))} (hEq : ∀ j, r < j → j ≤ R → P_fin j = P_tail j)
    (hSub : P_base ⊆ P_fin r) (hRam : ∀ g : PolySpace (n + 1) → SubtreeQuery R P_tail r → Fin R,
      ∃ b ∈ ℬ, (∀ i, b i ∈ P_base) ∧ ∃ col, ∀ i, g (b i) = col)
    (g : PolySpace (n + 1) → SubtreeQuery R P_fin r → Fin R) :
    ∃ b ∈ ℬ, (∀ i, b i ∈ P_fin r) ∧ ∃ col, ∀ i, g (b i) = col :=
  let ⟨b, hbℬ, hbP, col, hcol⟩ := hRam fun x q ↦
    g x (subtreeQueryMap (fun j h1 h2 ↦ (hEq j h1 h2).symm) q)
  ⟨b, hbℬ, fun i ↦ hSub (hbP i), fun q ↦ col (subtreeQueryMap hEq q), fun i ↦ funext fun q ↦
    (congrArg (g (b i)) (by cases q <;> rfl : q = _)).trans (congrFun (hcol i) _)⟩

private lemma fin_color_cast {R : ℕ} {F : Fin (R + 1) → Type*}
    (color_of : ∀ m : Fin (R + 2), LevelTree R F m → Fin R) {m₁ m₂ : Fin (R + 2)}
    (hm : m₁.1 = m₂.1) (t₁ : LevelTree R F m₁) (t₂ : LevelTree R F m₂)
    (ht : ∀ j : Fin m₁.1, t₁ j = t₂ ⟨j.1, hm ▸ j.isLt⟩) : color_of m₁ t₁ = color_of m₂ t₂ := by
  obtain rfl : m₁ = m₂ := Fin.ext hm; exact congrArg (color_of m₁) (funext ht)

private lemma fin_pigeonhole_lt {R : ℕ} (f : Fin (R + 2) → Fin R) :
    ∃ m₁ m₂ : Fin (R + 2), m₁.1 < m₂.1 ∧ f m₁ = f m₂ := by
  obtain ⟨m₁, m₂, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hm | hm
  exacts [⟨m₁, m₂, hm, h⟩, ⟨m₂, m₁, hm, h.symm⟩]

private lemma claim_geo_ne_one {n : ℕ} {ι : Type*} [Finite ι]
    {ℬ : ∀ m : ℕ, Set (ι → PolySpace m)} (hℬ : IsGeomRamseySystem ι ℬ)
    (P : Finset (PolyAmbient (n + 1))) {R : ℕ} (hR : 1 ≤ R) (c : PolySpace n → Fin R) :
    ∃ (P_fin : ℕ → Finset (PolySpace (n + 1))) (d : ℕ → PolySpace n)
      (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (A_tree : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Set (PolySpace n))
      (color_of : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Fin R),
      (∀ r ≤ R, ∀ g : PolySpace (n + 1) → SubtreeQuery R P_fin r → Fin R,
        ∃ b ∈ ℬ (n + 1), (∀ i, b i ∈ P_fin r) ∧ ∃ col, ∀ i, g (b i) = col) ∧
      (∀ s ≤ R, ∀ p ∈ P_fin s,
        evalFrac p.1 (d s).1 = ambientToFrac n (ev s p).1 ∧ ambientToFrac n (ev s p).1 ≠ 1) ∧
      (∀ m : Fin (R + 2), ∀ t, (A_tree m t).Infinite) ∧
      (∀ m : Fin (R + 2), ∀ t, ∀ x ∈ A_tree m t, c x = color_of m t) ∧
      (∀ (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) (k : ℕ), m.1 ≤ k → k ≤ R →
        ∀ q : ℕ → PolySpace (n + 1), (∀ s, m.1 ≤ s → s ≤ k → q s ∈ P_fin s) →
        ∀ x ∈ A_tree m t, ∀ p ∈ P, ∃ w : PolyAmbient n,
          evalFrac p (intervalProd (fun s ↦ ev s (q s)) m.1 k).1 = ambientToFrac n w ∧
          (IsPosPoly p → IsPosPoly w) ∧ ∃ y : PolySpace n, y.1 = x.1 + w ∧ c y = color_of m t) ∧
      (∀ (m : ℕ) (hm : m < R + 1) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
        (p : ↥(P_fin m)), (fun x ↦ ev m p.1 * x) '' A_tree ⟨m, by omega⟩ t =
          A_tree ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p)) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have hQuery (P_tail : ℕ → Finset (PolySpace (n + 1))) (r : ℕ) :
      ∃ P₀ : Finset (PolySpace (n + 1)), ∀ g : PolySpace (n + 1) → SubtreeQuery R P_tail r →
        Fin R, ∃ b ∈ ℬ (n + 1), (∀ i, b i ∈ P₀) ∧ ∃ col, ∀ i, g (b i) = col := by
    have _ := subtreeQuery_finite R P_tail r
    have _ : Nonempty (SubtreeQuery R P_tail r → Fin R) := ⟨fun _ ↦ ⟨0, hR⟩⟩
    obtain ⟨P₀, hP₀⟩ := ((isFinsetRamseyOn_def {B : Finset (PolySpace (n + 1)) |
        ∃ b ∈ ℬ (n + 1), B = Finset.univ.image b}).mpr fun m hm c' ↦
      let ⟨b, hbℬ, col, hcol⟩ := hℬ.ramsey_succ n m hm c'
      ⟨Finset.univ.image b, ⟨b, hbℬ, rfl⟩, col, fun _ hx ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hcol i⟩).exists_finset_ramsey_fintype
      (γ := SubtreeQuery R P_tail r → Fin R)
    exact ⟨P₀, fun g ↦ let ⟨_, ⟨b, hbℬ, rfl⟩, hBP, col, hcol⟩ := hP₀ g
      ⟨b, hbℬ, fun i ↦ hBP (by simp), col, fun i ↦ hcol (b i) (by simp)⟩⟩
  have hBack : ∀ u ≤ R, ∃ P_fin : ℕ → Finset (PolySpace (n + 1)), ∀ r, R - u ≤ r → r ≤ R →
      ∀ g : PolySpace (n + 1) → SubtreeQuery R P_fin r → Fin R,
        ∃ b ∈ ℬ (n + 1), (∀ i, b i ∈ P_fin r) ∧ ∃ col, ∀ i, g (b i) = col := fun u hu ↦ by
    induction u with
    | zero =>
      obtain ⟨P_R, hPR⟩ := hQuery (fun _ ↦ ∅) R
      exact ⟨fun _ ↦ P_R, fun r _ _ g ↦ by
        obtain rfl : r = R := by omega
        exact subtreeQuery_ramsey_lift (P_tail := fun _ ↦ ∅) (fun _ _ _ ↦ by omega)
          Finset.Subset.rfl hPR g⟩
    | succ u ih =>
      obtain ⟨P_tail, hTail⟩ := ih (by omega); let r₀ := R - (u + 1)
      obtain ⟨P₀, hP₀⟩ := hQuery P_tail r₀; let P_fin s := if s = r₀ then P₀ else P_tail s
      refine ⟨P_fin, fun r _ hr2 g ↦ ?_⟩
      have h12 j (hj : r < j) (_ : j ≤ R) : P_fin j = P_tail j := by
        simp [P_fin, show j ≠ r₀ by omega]
      by_cases hrr : r = r₀
      · subst hrr; exact subtreeQuery_ramsey_lift h12 (fun _ h ↦ by simpa [P_fin] using h) hP₀ g
      · exact subtreeQuery_ramsey_lift h12 (fun _ h ↦ by simpa [P_fin, hrr] using h)
          (hTail r (by omega) hr2) g
  obtain ⟨P_fin, hP_fin⟩ := hBack R le_rfl
  obtain ⟨d, ev, A_tree, color_of, hRest⟩ := buildForwardFocusTree c P P_fin
  exact ⟨P_fin, d, ev, A_tree, color_of, fun r hr ↦ hP_fin r (by omega) hr, hRest⟩

/-- **Claim 4.2 (`geo`)**: geometric color-focusing tree of depth `R + 1` for an abstract
geometric Ramsey system `ℬ`. -/
theorem claim_geo {n : ℕ} {ι : Type*} [Finite ι]
    {ℬ : ∀ m : ℕ, Set (ι → PolySpace m)} (hℬ : IsGeomRamseySystem ι ℬ)
    (P : Finset (PolyAmbient (n + 1))) {R : ℕ} (hR : 1 ≤ R) (c : PolySpace n → Fin R) :
    ∃ (P_fin : ℕ → Finset (PolySpace (n + 1))) (d : ℕ → PolySpace n)
      (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (A_tree : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Set (PolySpace n))
      (color_of : ∀ m : Fin (R + 2), LevelTree R (fun s ↦ ↥(P_fin s.1)) m → Fin R),
      (∀ r ≤ R, ∀ g : PolySpace (n + 1) → SubtreeQuery R P_fin r → Fin R,
        ∃ b ∈ ℬ (n + 1), (∀ i, b i ∈ P_fin r) ∧ ∃ col, ∀ i, g (b i) = col) ∧
      (∀ s ≤ R, ∀ p ∈ P_fin s, evalFrac p.1 (d s).1 = ambientToFrac n (ev s p).1) ∧
      (∀ m : Fin (R + 2), ∀ t, (A_tree m t).Infinite) ∧
      (∀ m : Fin (R + 2), ∀ t, ∀ x ∈ A_tree m t, c x = color_of m t) ∧
      (∀ (m : Fin (R + 2)) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) m) (k : ℕ), m.1 ≤ k → k ≤ R →
        ∀ q : ℕ → PolySpace (n + 1), (∀ s, m.1 ≤ s → s ≤ k → q s ∈ P_fin s) →
        ∀ x ∈ A_tree m t, ∀ p ∈ P, ∃ w : PolyAmbient n,
          evalFrac p (intervalProd (fun s ↦ ev s (q s)) m.1 k).1 = ambientToFrac n w ∧
          (IsPosPoly p → IsPosPoly w) ∧ ∃ y : PolySpace n, y.1 = x.1 + w ∧ c y = color_of m t) ∧
      (∀ (m : ℕ) (hm : m < R + 1) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩)
        (p : ↥(P_fin m)), (fun x ↦ ev m p.1 * x) '' A_tree ⟨m, by omega⟩ t =
          A_tree ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p)) :=
  let ⟨P_fin, d, ev, A_tree, color_of, hRam, hEv, hRest⟩ := claim_geo_ne_one hℬ P hR c
  ⟨P_fin, d, ev, A_tree, color_of, hRam, fun s hs p hp ↦ (hEv s hs p hp).1, hRest⟩

/-- Generalized **Proposition 4.1 (`geo proof`)** for finite ambient polynomial sets
`P : Finset (PolyAmbient (n + 1))`. -/
theorem geo_proof_ambient {n : ℕ} {ι : Type*} [Finite ι]
    {ℬ : ∀ m : ℕ, Set (ι → PolySpace m)} (hℬ : IsGeomRamseySystem ι ℬ)
    (P : Finset (PolyAmbient (n + 1))) {R : ℕ} (hR : 1 ≤ R) (c : PolySpace n → Fin R) :
    ∃ (X : Set (PolySpace n)) (b : ι → PolySpace n) (col : Fin R)
      (evP : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n),
      X.Infinite ∧ b ∈ ℬ n ∧ (∀ x ∈ X, c x = col) ∧ (∀ x ∈ X, ∀ i : ι, c (x * b i) = col) ∧
      (∀ p ∈ P, ∀ i : ι, evalFrac p (b i).1 = ambientToFrac n (evP p (b i))) ∧
      (∀ p ∈ P, ∀ i : ι, IsPosPoly p → IsPosPoly (evP p (b i))) ∧
      (∀ x ∈ X, ∀ i : ι, ∀ p ∈ P, ∃ y : PolySpace n, y.1 = x.1 + evP p (b i) ∧ c y = col) := by
  classical
  by_cases hι : IsEmpty ι
  · obtain ⟨col₀, hA0⟩ := exists_infinite_monochromatic c
    obtain ⟨b₀, hb₀, _⟩ := hℬ.ramsey_succ n 1 le_rfl (fun _ ↦ 0)
    exact ⟨{a | c a = col₀}, isEmptyElim, col₀, fun _ _ ↦ 0,
      isAddPiecewiseSyndeticSet_infinite hA0, hℬ.eval_mem n hb₀ (d := Classical.arbitrary _)
        isEmptyElim isEmptyElim, fun _ h ↦ h, fun _ _ ↦ isEmptyElim, fun _ _ ↦ isEmptyElim,
      fun _ _ ↦ isEmptyElim, fun _ _ ↦ isEmptyElim⟩
  have _ : Nonempty ι := not_isEmpty_iff.mp hι; let iStar : ι := Classical.arbitrary ι
  obtain ⟨P_fin, d, ev, A_tree, color_of, hRamsey, hEv, hInf, hCol, hShift, hSnoc⟩ :=
    claim_geo_ne_one hℬ P hR c
  have hFocus : ∀ u ≤ R + 1, ∃ b_seq : ℕ → ι → PolySpace (n + 1),
      ∃ (hb : ∀ s < u, b_seq s ∈ ℬ (n + 1) ∧ ∀ i, b_seq s i ∈ P_fin s),
        ∀ m (hm : m ≤ R + 1) (t : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨m, by omega⟩),
          (∀ j (hjm : j < m), j < u → ∃ i : ι, (t ⟨j, hjm⟩).1 = b_seq j i) →
          color_of ⟨m, by omega⟩ t = color_of ⟨m, by omega⟩ (fun j ↦
            if hju : j.1 < u then ⟨b_seq j.1 iStar, (hb j.1 hju).2 iStar⟩ else t j) := by
    intro u hu; induction u with
    | zero => exact ⟨fun _ _ ↦ Classical.arbitrary _, fun _ h ↦ by omega, fun _ _ _ _ ↦ by simp⟩
    | succ u ih =>
      obtain ⟨b_p, hb_p, hEq_p⟩ := ih (by omega)
      let t_u : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨u, by omega⟩ := fun j ↦
        ⟨b_p j.1 iStar, (hb_p j.1 (by have hj : j.1 < u := j.isLt; omega)).2 iStar⟩
      let g : PolySpace (n + 1) → SubtreeQuery R P_fin u → Fin R := fun x q ↦
        if hx : x ∈ P_fin u then match q with
          | Sum.inl () => color_of ⟨u + 1, by omega⟩ (LevelTree.snoc (by omega) t_u ⟨x, hx⟩)
          | Sum.inr ⟨k, f⟩ => color_of ⟨k.1 + 1, by omega⟩ fun j ↦
              if hju : j.1 < u then ⟨b_p j.1 iStar, (hb_p j.1 hju).2 iStar⟩
              else if hjeq : j.1 = u then ⟨x, hjeq ▸ hx⟩ else
                f ⟨j.1, by omega, Nat.lt_succ_iff.mp j.isLt⟩
        else ⟨0, hR⟩
      obtain ⟨b_u, hb_uℬ, hb_uP, col_u, hcol_u⟩ := hRamsey u (by omega) g
      let b_new s := if s = u then b_u else b_p s
      have hb_new : ∀ s < u + 1, b_new s ∈ ℬ (n + 1) ∧ ∀ i, b_new s i ∈ P_fin s := fun s hs ↦ by
        by_cases hsu : s = u <;> simp only [b_new, hsu, ↓reduceIte]
        exacts [⟨hb_uℬ, hb_uP⟩, hb_p s (by omega)]
      refine ⟨b_new, hb_new, fun m hm t ht ↦ ?_⟩
      rw [hEq_p m hm t fun j hjm hju ↦ by simpa [b_new, hju.ne] using ht j hjm (by omega)]
      by_cases hmu : m ≤ u
      · congr 1; funext j; have hj1 : j.1 < u := lt_of_lt_of_le (show j.1 < m from j.isLt) hmu
        simp only [hj1, Nat.lt_succ_of_lt hj1, ↓reduceDIte, b_new, hj1.ne, ↓reduceIte]
      · obtain ⟨i₀, hi₀⟩ := ht u (by omega) (Nat.lt_succ_self u)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        let mkT x (hx : x ∈ P_fin u) : LevelTree R (fun s ↦ ↥(P_fin s.1)) ⟨k + 1, by omega⟩ :=
          fun j ↦ if hju : j.1 < u then ⟨b_p j.1 iStar, (hb_p j.1 hju).2 iStar⟩
            else if hjeq : j.1 = u then ⟨x, hjeq ▸ hx⟩ else t j
        let q₀ : SubtreeQuery R P_fin u := if huk : u = k then Sum.inl ()
          else Sum.inr ⟨⟨k, by omega, by omega⟩, fun j ↦ t ⟨j.1, Nat.lt_succ_of_le j.2.2⟩⟩
        have h_mk x (hx : x ∈ P_fin u) : color_of ⟨k + 1, by omega⟩ (mkT x hx) = g x q₀ := by
          by_cases huk : u = k
          · subst huk; simp only [g, q₀, ↓reduceDIte, hx]; congr 1
            exact levelTree_eq_snoc (by omega) (mkT x hx) t_u ⟨x, hx⟩
              (fun j hj ↦ Subtype.ext <| by simp [mkT, t_u, hj]) (Subtype.ext <| by simp [mkT])
          · simp only [g, q₀, huk, ↓reduceDIte, hx]; congr 1
        have hM : (fun j ↦ if hju : j.1 < u then ⟨b_p j.1 iStar, (hb_p j.1 hju).2 iStar⟩ else
            t j) = mkT (b_u i₀) (hb_uP i₀) := funext fun j ↦ Subtype.ext <| by
          dsimp [mkT]; split_ifs with h1 h2; exacts [rfl, (congrArg (fun v : Fin (k + 1) ↦
            (t v).1) (Fin.ext h2)).trans (by simpa [b_new] using hi₀), rfl]
        have hC : (fun j ↦ if hju : j.1 < u + 1 then ⟨b_new j.1 iStar, (hb_new j.1 hju).2 iStar⟩
            else t j) = mkT (b_u iStar) (hb_uP iStar) := funext fun j ↦ Subtype.ext <| by
          dsimp only [mkT, b_new]; by_cases hju : j.1 < u
          · simp [hju, Nat.lt_succ_of_lt hju, hju.ne]
          · by_cases hjeq : j.1 = u <;> simp [hju, hjeq, show j.1 < u + 1 ↔ j.1 = u by omega]
        rw [hM, hC, h_mk _ (hb_uP i₀), h_mk _ (hb_uP iStar), hcol_u i₀, hcol_u iStar]
  obtain ⟨b_seq, hb, hEq⟩ := hFocus (R + 1) le_rfl
  let canon (m : Fin (R + 2)) : LevelTree R (fun s ↦ ↥(P_fin s.1)) m :=
    fun j ↦ ⟨b_seq j.1 iStar, (hb j.1 (by have := j.isLt; omega)).2 iStar⟩
  let levelCol (m : Fin (R + 2)) := color_of m (canon m)
  obtain ⟨m₁, m₂, hm_lt, hcol_eq⟩ := fin_pigeonhole_lt levelCol
  let k₂ := m₂.1 - 1; have hmk : m₁.1 ≤ k₂ := Nat.le_pred_of_lt hm_lt
  have hkR : k₂ ≤ R := Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp m₂.isLt)
  let b_out : ι → PolySpace n := fun i ↦ intervalProd (fun s ↦ ev s (b_seq s i)) m₁.1 k₂
  have hb_mem : ∀ k, m₁.1 ≤ k → k ≤ R →
      (fun i ↦ intervalProd (fun s ↦ ev s (b_seq s i)) m₁.1 k) ∈ ℬ n := fun k h1 ↦ by
    induction k, h1 using Nat.le_induction with
    | base =>
      intro hR'; simpa only [intervalProd_self] using hℬ.eval_mem n
        (hb m₁.1 (by omega)).1
        (fun i ↦ (hEv m₁.1 hR' _ ((hb m₁.1 (by omega)).2 i)).1)
        (fun i ↦ (hEv m₁.1 hR' _ ((hb m₁.1 (by omega)).2 i)).2)
    | succ k hk1 ih =>
      intro hR'
      exact (funext fun i ↦ intervalProd_succ_right _ hk1 : (fun i ↦
          intervalProd (fun s ↦ ev s (b_seq s i)) m₁.1 (k + 1)) = _).symm ▸ hℬ.mul_mem n
        (ih (by omega)) (hℬ.eval_mem n (hb (k + 1) (by omega)).1
          (fun i ↦ (hEv (k + 1) hR' _ ((hb (k + 1) (by omega)).2 i)).1)
          (fun i ↦ (hEv (k + 1) hR' _ ((hb (k + 1) (by omega)).2 i)).2))
  have hSh i := shift_extract_goals (hInf m₁ (canon m₁)) (z := b_out i) (col := levelCol m₁)
    (c := c) (P := P) fun x hx p hp ↦ hShift m₁ (canon m₁) k₂ hmk hkR (fun s ↦ b_seq s i)
      (fun s _ _ ↦ (hb s (by omega)).2 i) x hx p hp
  refine ⟨A_tree m₁ (canon m₁), b_out, levelCol m₁, chooseEval, hInf m₁ (canon m₁),
    hb_mem k₂ hmk hkR, fun x hx ↦ hCol m₁ (canon m₁) x hx, fun x hx i ↦ ?_,
    fun p hp i ↦ (hSh i).1 p hp, fun p hp i ↦ (hSh i).2.1 p hp,
    fun x hx i p hp ↦ (hSh i).2.2 x hx p hp⟩
  rw [mul_comm x (b_out i), hCol ⟨k₂ + 1, by omega⟩ _ _ (extendTree_mul_mem hSnoc hmk hkR
    (canon m₁) (fun s ↦ b_seq s i) (fun s _ _ ↦ (hb s (by omega)).2 i) hx),
    hEq (k₂ + 1) (by omega) _ (fun j _ _ ↦ by
      dsimp [extendPrefix]; split_ifs; exacts [⟨iStar, rfl⟩, ⟨i, rfl⟩])]
  exact (fin_color_cast color_of (m₁ := ⟨k₂ + 1, by omega⟩) (m₂ := m₂) (by dsimp [k₂]; omega) _
    (canon m₂) fun j ↦ by simp [canon, show j.1 < R + 1 by have := j.isLt; omega]).trans
    hcol_eq.symm

/-- **Proposition 4.1 (`geo proof`)**: positive-polynomial composite Ramsey theorem for any
geometric Ramsey system `ℬ`. -/
theorem geo_proof {n : ℕ} {ι : Type*} [Finite ι]
    {ℬ : ∀ m : ℕ, Set (ι → PolySpace m)} (hℬ : IsGeomRamseySystem ι ℬ)
    (P : Finset (PolySpace (n + 1))) {R : ℕ} (hR : 1 ≤ R) (c : PolySpace n → Fin R) :
    ∃ (X : Set (PolySpace n)) (b : ι → PolySpace n) (col : Fin R)
      (evP : PolySpace (n + 1) → PolySpace n → PolySpace n),
      X.Infinite ∧ b ∈ ℬ n ∧ (∀ x ∈ X, c x = col) ∧ (∀ x ∈ X, ∀ i : ι, c (x * b i) = col) ∧
      (∀ p ∈ P, ∀ i : ι, evalFrac p.1 (b i).1 = ambientToFrac n (evP p (b i)).1) ∧
      (∀ x ∈ X, ∀ i : ι, ∀ p ∈ P, c (x + evP p (b i)) = col) := by
  classical
  obtain ⟨X, b, col, evP_amb, hX, hb, hXc, hXbc, hEv, hPos, hAdd⟩ :=
    geo_proof_ambient hℬ (P.image Subtype.val) hR c
  let ⟨evP, hEv', hAdd'⟩ := ambient_to_pos_evP P (P.image Subtype.val)
    (fun _ hp ↦ Finset.mem_image_of_mem _ hp) b X col c evP_amb hEv hPos hAdd
  exact ⟨X, b, col, evP, hX, hb, hXc, hXbc, hEv', hAdd'⟩

/-- `S.geomPolySet` is preserved under evaluation at `d : PolySpace n` avoiding `1`. -/
theorem geomPolySet_eval_mem (S : RadoSystem) {n : ℕ} [DecidableEq (PolySpace n)]
    {B : Finset (PolySpace (n + 1))} (hB : B ∈ S.geomPolySet (n + 1)) {d : PolySpace n}
    {f : PolySpace (n + 1) → PolySpace n}
    (hf : ∀ b ∈ B, evalFrac b.1 d.1 = ambientToFrac n (f b).1)
    (hf_ne : ∀ b ∈ B, ambientToFrac n (f b).1 ≠ 1) :
    B.image f ∈ S.geomPolySet n := by
  rw [S.mem_geomPolySet_iff] at hB ⊢; obtain ⟨t, ht, htB⟩ := hB
  refine ⟨fun j ↦ f (t j), S.geomTuplePred_eval ht
    (fun j ↦ hf (t j) (Finset.mem_coe.mp (htB ▸ Set.mem_range_self j)))
    (fun j ↦ hf_ne (t j) (Finset.mem_coe.mp (htB ▸ Set.mem_range_self j))), ?_⟩
  ext z; simp only [Finset.coe_image, Set.mem_image, htB, Set.mem_range]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨t j, ⟨j, rfl⟩, h⟩⟩

/-- Every geometric Rado system satisfies `IsAmbientCompositeRamsey`. -/
theorem RadoSystem.geomPolySet_isAmbientCompositeRamsey (S : RadoSystem) :
    IsAmbientCompositeRamsey S.geomPolySet := isAmbientCompositeRamsey_iff.mpr fun n P _ hr c ↦ by
  classical
  obtain ⟨X, b, col, evP, hX, hb, hXc, hXbc, hEv, _, hAdd⟩ :=
    geo_proof_ambient S.isGeomRamseySystem P hr c
  refine ⟨X, Finset.univ.image b, col, evP, hX, (S.mem_geomPolySet_iff).mpr
    ⟨b, hb, by ext z; simp⟩, hXc, ?_, ?_, ?_⟩ <;> simp only [Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff] <;>
    first | exact hXbc | exact hEv | exact hAdd

/-! ### 3. Linear composite Ramsey theorem (Proposition 4.3 & Claim 4.4) -/

/-- **Claim 4.4 (`arith claim`)**: linear color-focusing tree of depth `R + 1` for an abstract
linear Ramsey system `ℬ`. -/
theorem claim_linear {n : ℕ} {ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))}
    (hℬ : IsLinearRamseySystem ℬ) (P : Finset (PolyAmbient (n + 1))) {R : ℕ} (hR : 1 ≤ R)
    (c : PolySpace n → Fin R) :
    ∃ (P_star : Finset (PolySpace (n + 1))) (d : ℕ → PolySpace n)
      (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (A_tree : ∀ m : Fin (R + 2), LevelTree R (fun _ ↦ ↥P_star) m → Set (PolySpace n))
      (color_of : ∀ m : Fin (R + 2), LevelTree R (fun _ ↦ ↥P_star) m → Fin R),
      (∀ g : PolySpace (n + 1) → Fin R,
        ∃ B ∈ ℬ (n + 1), B ⊆ P_star ∧ ∃ col : Fin R, ∀ p ∈ B, g p = col) ∧
      (∀ s ≤ R, ∀ p ∈ P_star, evalFrac p.1 (d s).1 = ambientToFrac n (ev s p).1) ∧
      (∀ m : Fin (R + 2), ∀ t, (A_tree m t).Infinite) ∧
      (∀ m : Fin (R + 2), ∀ t, ∀ x ∈ A_tree m t, c x = color_of m t) ∧
      (∀ (m : Fin (R + 2)) (t : LevelTree R (fun _ ↦ ↥P_star) m) (k : ℕ), m.1 ≤ k → k ≤ R →
        ∀ q : ℕ → PolySpace (n + 1), (∀ s, m.1 ≤ s → s ≤ k → q s ∈ P_star) →
        ∀ x ∈ A_tree m t, ∀ p ∈ P, ∃ w : PolyAmbient n,
          evalFrac p (intervalProd (fun s ↦ ev s (q s)) m.1 k).1 = ambientToFrac n w ∧
          (IsPosPoly p → IsPosPoly w) ∧ ∃ y : PolySpace n, y.1 = x.1 + w ∧ c y = color_of m t) ∧
      (∀ (m : ℕ) (hm : m < R + 1) (t : LevelTree R (fun _ ↦ ↥P_star) ⟨m, by omega⟩) (p : ↥P_star),
        (fun x ↦ ev m p.1 * x) '' A_tree ⟨m, by omega⟩ t =
          A_tree ⟨m + 1, Nat.succ_lt_succ hm⟩ (LevelTree.snoc hm t p)) :=
  let ⟨P_star, hP_star⟩ := ((isFinsetRamseyOn_def {B : Finset (PolySpace (n + 1)) |
    B ∈ ℬ (n + 1)}).mpr fun r hr c' ↦ hℬ.ramsey_succ n r hr c').exists_finset_ramsey hR
  let ⟨d, ev, A_tree, color_of, hEv, hRest⟩ := buildForwardFocusTree c P (fun _ ↦ P_star)
  ⟨P_star, d, ev, A_tree, color_of, hP_star, fun s hs p hp ↦ (hEv s hs p hp).1, hRest⟩

/-- Generalized **Proposition 4.3 (`linear proof`)** for finite ambient polynomial sets
`P : Finset (PolyAmbient (n + 1))`. -/
theorem linear_proof_ambient {n : ℕ} {ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))}
    (hℬ : IsLinearRamseySystem ℬ) (P : Finset (PolyAmbient (n + 1))) {R : ℕ} (hR : 1 ≤ R)
    (c : PolySpace n → Fin R) :
    ∃ (X : Set (PolySpace n)) (B : Finset (PolySpace n)) (col : Fin R)
      (evP : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n),
      X.Infinite ∧ B ∈ ℬ n ∧ (∀ x ∈ X, c x = col) ∧ (∀ x ∈ X, ∀ b ∈ B, c (x * b) = col) ∧
      (∀ p ∈ P, ∀ b ∈ B, evalFrac p b.1 = ambientToFrac n (evP p b)) ∧
      (∀ p ∈ P, ∀ b ∈ B, IsPosPoly p → IsPosPoly (evP p b)) ∧
      (∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, ∃ y : PolySpace n, y.1 = x.1 + evP p b ∧ c y = col) := by
  classical
  by_cases hEmpty : (∅ : Finset (PolySpace (n + 1))) ∈ ℬ (n + 1)
  · obtain ⟨col₀, hA0⟩ := exists_infinite_monochromatic c
    exact ⟨{a | c a = col₀}, ∅, col₀, fun _ _ ↦ 0, isAddPiecewiseSyndeticSet_infinite hA0, by
        simpa using hℬ.eval_mem n (d := Classical.arbitrary _)
          (f := fun _ ↦ Classical.arbitrary _) hEmpty (by simp),
      fun _ hx ↦ hx, by simp, by simp, by simp, by simp⟩
  have hNE B (hB : B ∈ ℬ (n + 1)) : B.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hEmpty (h ▸ hB)
  obtain ⟨P_star, d, ev, A_tree, color_of, hRamsey, hEv, hInf, hCol, hShift, hSnoc⟩ :=
    claim_linear hℬ P hR c
  have hStep : ∀ (u : ℕ) (hu : u ≤ R + 1), ∃ (b₀ : ℕ → ↥P_star)
      (B_seq : ℕ → Finset (PolySpace (n + 1))) (col_seq : ℕ → Fin R),
      ∀ s (hs : s < u), B_seq s ∈ ℬ (n + 1) ∧ B_seq s ⊆ P_star ∧ (b₀ s).1 ∈ B_seq s ∧
        ∀ p (hp : p ∈ P_star), p ∈ B_seq s → color_of ⟨s + 1, by omega⟩
          (LevelTree.snoc (by omega) (fun j : Fin s ↦ b₀ j.1) ⟨p, hp⟩) = col_seq s := by
    intro u hu; induction u with
    | zero =>
      obtain ⟨B₀, hB₀, hB₀P, _⟩ := hRamsey (fun _ ↦ ⟨0, hR⟩); obtain ⟨b₀₀, hb₀₀⟩ := hNE B₀ hB₀
      exact ⟨fun _ ↦ ⟨b₀₀, hB₀P hb₀₀⟩, fun _ ↦ ∅, fun _ ↦ ⟨0, hR⟩, fun _ h ↦ by omega⟩
    | succ u ih =>
      obtain ⟨b_prev, B_prev, col_prev, hPrev⟩ := ih (by omega)
      let t_u : LevelTree R (fun _ ↦ ↥P_star) ⟨u, by omega⟩ := fun j ↦ b_prev j.1
      obtain ⟨B_u, hB_uℬ, hB_uP, col_u, hcol_u⟩ := hRamsey fun x ↦ if hx : x ∈ P_star
        then color_of ⟨u + 1, by omega⟩ (LevelTree.snoc (by omega) t_u ⟨x, hx⟩) else ⟨0, hR⟩
      obtain ⟨b_u, hb_u⟩ := hNE B_u hB_uℬ
      let b_new s := if s = u then ⟨b_u, hB_uP hb_u⟩ else b_prev s
      have hEq_t {s} (hs : s ≤ u) : (fun j : Fin s ↦ b_new j.1) = fun j : Fin s ↦ b_prev j.1 :=
        funext fun j ↦ by simp [b_new, show j.1 ≠ u by omega]
      refine ⟨b_new, fun s ↦ if s = u then B_u else B_prev s,
        fun s ↦ if s = u then col_u else col_prev s, fun s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hPrev s h
        exact ⟨by simpa [h.ne] using h1, by simpa [h.ne] using h2,
          by simpa [b_new, h.ne] using h3, fun p hp hpB ↦
            by simpa [h.ne, hEq_t h.le] using h4 p hp (by simpa [h.ne] using hpB)⟩
      · exact ⟨by simpa using hB_uℬ, by simpa using hB_uP, by simpa [b_new] using hb_u,
          fun p hp hpB ↦ by simpa [hp, hEq_t le_rfl, t_u] using hcol_u p (by simpa using hpB)⟩
  obtain ⟨b₀, B_seq, col_seq, hSeq⟩ := hStep (R + 1) le_rfl
  let col_lvl (m : Fin (R + 2)) : Fin R :=
    if hm : m.1 = 0 then color_of ⟨0, by omega⟩ Fin.elim0 else col_seq (m.1 - 1)
  obtain ⟨m₁, m₂, hm_lt, hcol_eq⟩ := fin_pigeonhole_lt col_lvl
  let k₂ := m₂.1 - 1; have hmk : m₁.1 ≤ k₂ := Nat.le_pred_of_lt hm_lt
  have hkR : k₂ ≤ R := Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp m₂.isLt)
  obtain ⟨hBk₂, hSub_k₂, _, hCol_k₂⟩ := hSeq k₂ (by omega)
  let t₁ : LevelTree R (fun _ ↦ ↥P_star) m₁ := fun j ↦ b₀ j.1
  let B_eval := (B_seq k₂).image (ev k₂)
  have hB_eval : B_eval ∈ ℬ n := hℬ.eval_mem n hBk₂ fun b hb ↦ hEv k₂ hkR b (hSub_k₂ hb)
  let B_out := if m₁.1 = k₂ then B_eval
    else B_eval.image (intervalProd (fun s ↦ ev s (b₀ s).1) m₁.1 (k₂ - 1) * ·)
  have hB_out : B_out ∈ ℬ n := if h : m₁.1 = k₂ then by simpa [B_out, h] using hB_eval
    else by simpa [B_out, h] using hℬ.smul_mem n _ hB_eval
  let q_of (p_k : PolySpace (n + 1)) (s : ℕ) := if s = k₂ then p_k else (b₀ s).1
  have hqP {p_k} (hp_k : p_k ∈ B_seq k₂) s : m₁.1 ≤ s → s ≤ k₂ → q_of p_k s ∈ P_star :=
    fun _ _ ↦ by by_cases hs : s = k₂ <;> simp [q_of, hs, hSub_k₂ hp_k]
  have hB_rep : ∀ b ∈ B_out, ∃ p_k ∈ B_seq k₂,
      b = intervalProd (fun s ↦ ev s (q_of p_k s)) m₁.1 k₂ := fun b hb ↦ by
    by_cases h : m₁.1 = k₂ <;>
      simp only [B_out, h, ↓reduceIte, B_eval, Finset.mem_image] at hb
    · obtain ⟨p_k, hp_k, rfl⟩ := hb; exact ⟨p_k, hp_k, by simp [h, q_of]⟩
    · obtain ⟨_, ⟨p_k, hp_k, rfl⟩, rfl⟩ := hb
      have hsp := intervalProd_succ_right (fun s ↦ ev s (q_of p_k s))
        (show m₁.1 ≤ k₂ - 1 by omega)
      rw [show (k₂ - 1) + 1 = k₂ by omega] at hsp; exact ⟨p_k, hp_k, hsp ▸ by
        simp only [q_of, ↓reduceIte]; exact congrArg (· * ev k₂ p_k)
          (intervalProd_congr (by omega) fun s _ hsk ↦ by simp [show s ≠ k₂ by omega])⟩
  have hCol_m₁ : color_of m₁ t₁ = col_lvl m₁ := by
    by_cases hm1 : m₁.1 = 0
    · simpa only [col_lvl, hm1, ↓reduceDIte] using fin_color_cast color_of (m₂ := ⟨0, by omega⟩)
        hm1 t₁ Fin.elim0 fun j ↦ by have := j.isLt; omega
    · let k₁ := m₁.1 - 1; obtain ⟨_, hSub_k₁, hb₀_k₁, hCol_k₁⟩ := hSeq k₁ (by omega)
      let t' : LevelTree R (fun _ ↦ ↥P_star) ⟨k₁ + 1, by have := m₁.isLt; omega⟩ := fun j ↦ b₀ j.1
      simpa only [col_lvl, hm1, ↓reduceDIte] using (fin_color_cast color_of (m₂ := ⟨k₁ + 1, by
        have := m₁.isLt; omega⟩) (show m₁.1 = k₁ + 1 by omega) t₁ t' fun _ ↦ rfl).trans
        ((levelTree_eq_snoc (by have := m₁.isLt; omega) t' (fun j : Fin k₁ ↦ b₀ j.1)
          ⟨(b₀ k₁).1, hSub_k₁ hb₀_k₁⟩ (fun _ _ ↦ rfl) (Subtype.ext rfl)) ▸
          hCol_k₁ _ (hSub_k₁ hb₀_k₁) hb₀_k₁)
  let hSh b (hb : b ∈ B_out) := shift_extract_goals (hInf m₁ t₁) (col := col_lvl m₁) (c := c)
    (P := P) (z := b) fun x hx p hp ↦ by
      obtain ⟨p_k, hp_k, rfl⟩ := hB_rep b hb
      obtain ⟨w, hw, hwP, y, hyE, hyc⟩ := hShift m₁ t₁ k₂ hmk hkR (q_of p_k) (hqP hp_k) x hx p hp
      exact ⟨w, hw, hwP, y, hyE, hyc.trans hCol_m₁⟩
  refine ⟨A_tree m₁ t₁, B_out, col_lvl m₁, chooseEval, hInf m₁ t₁, hB_out,
    fun x hx ↦ (hCol m₁ t₁ x hx).trans hCol_m₁, fun x hx b hb ↦ ?_,
    fun p hp b hb ↦ (hSh b hb).1 p hp, fun p hp b hb ↦ (hSh b hb).2.1 p hp,
    fun x hx b hb p hp ↦ (hSh b hb).2.2 x hx p hp⟩
  obtain ⟨p_k, hp_k, rfl⟩ := hB_rep b hb
  rw [mul_comm x _, hCol ⟨k₂ + 1, by omega⟩ _ _ (extendTree_mul_mem hSnoc hmk hkR t₁ (q_of p_k)
    (hqP hp_k) hx), levelTree_eq_snoc (by omega) (extendPrefix hmk hkR t₁ (q_of p_k) (hqP hp_k))
      (fun j : Fin k₂ ↦ b₀ j.1) ⟨p_k, hSub_k₂ hp_k⟩
      (fun j hj ↦ Subtype.ext <| by dsimp [extendPrefix]; split_ifs <;> simp [t₁, q_of, hj.ne])
      (Subtype.ext <| by simp [extendPrefix, show ¬ k₂ < m₁.1 by omega, q_of]),
    hCol_k₂ p_k (hSub_k₂ hp_k) hp_k, hcol_eq]
  simp only [col_lvl, show m₂.1 ≠ 0 by omega, ↓reduceDIte]; rfl

/-- Every linear Ramsey system satisfies `IsAmbientCompositeRamsey`. -/
theorem IsLinearRamseySystem.isAmbientCompositeRamsey
    {ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))} (hℬ : IsLinearRamseySystem ℬ) :
    IsAmbientCompositeRamsey ℬ := isAmbientCompositeRamsey_iff.mpr fun _ P _ hr c ↦
  let ⟨X, B, col, evP, hX, hB, hXc, hXbc, hEv, _, hAdd⟩ := linear_proof_ambient hℬ P hr c
  ⟨X, B, col, evP, hX, hB, hXc, hXbc, hEv, hAdd⟩

/-- **Proposition 4.3 (`linear proof`)**: positive-polynomial composite Ramsey theorem for any
linear Ramsey system `ℬ`. -/
theorem linear_proof {n : ℕ} {ℬ : ∀ m : ℕ, Set (Finset (PolySpace m))}
    (hℬ : IsLinearRamseySystem ℬ) (P : Finset (PolySpace (n + 1))) {R : ℕ} (hR : 1 ≤ R)
    (c : PolySpace n → Fin R) :
    ∃ (X : Set (PolySpace n)) (B : Finset (PolySpace n)) (col : Fin R)
      (evP : PolySpace (n + 1) → PolySpace n → PolySpace n),
      X.Infinite ∧ B ∈ ℬ n ∧ (∀ x ∈ X, c x = col) ∧ (∀ x ∈ X, ∀ b ∈ B, c (x * b) = col) ∧
      (∀ p ∈ P, ∀ b ∈ B, evalFrac p.1 b.1 = ambientToFrac n (evP p b).1) ∧
      (∀ x ∈ X, ∀ b ∈ B, ∀ p ∈ P, c (x + evP p b) = col) := by
  classical
  obtain ⟨X, B, col, evP_amb, hX, hB, hXc, hXbc, hEv, hPos, hAdd⟩ :=
    linear_proof_ambient hℬ (P.image Subtype.val) hR c
  let ⟨evP, hEv', hAdd'⟩ := ambient_to_pos_evP P (P.image Subtype.val)
    (fun _ hp ↦ Finset.mem_image_of_mem _ hp) (fun z : ↥B ↦ z.1) X col c evP_amb
    (fun p hp i ↦ hEv p hp i.1 i.2) (fun p hp i ↦ hPos p hp i.1 i.2)
    (fun x hx i p hp ↦ hAdd x hx i.1 i.2 p hp)
  exact ⟨X, B, col, evP, hX, hB, hXc, hXbc, fun p hp b hb ↦ hEv' p hp ⟨b, hb⟩,
    fun x hx b hb p hp ↦ hAdd' x hx ⟨b, hb⟩ p hp⟩

end
end
end Papers.arxiv_2210_14311
