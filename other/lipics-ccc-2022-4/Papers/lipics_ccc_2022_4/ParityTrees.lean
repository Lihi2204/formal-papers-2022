module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors",
   lipics-ccc-2022-4, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_4.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases

/-!
# Parity Decision Trees and Strongly Read-Once Transformation (Lemma 4)

This module proves Lemma 4 of Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard,
*Linear Branching Programs and Directional Affine Extractors* (LIPIcs CCC 2022, Vol. 234,
pp. 4:1--4:16, DOI: `10.4230/LIPIcs.CCC.2022.4`):

- Equivalence between `T.toLinearBP.eval` and `T.eval`.
- Every parity decision tree `T` admits an equivalent parity decision tree `T'` of no larger size
  whose underlying `LinearBP` is strongly read-once (`parityDecisionTree_to_stronglyReadOnce` /
  `lemma_4`).
-/

public section

namespace Papers.lipics_ccc_2022_4

private theorem pt_zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
private theorem pt_zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private theorem pt_zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem pt_linearForm_eq_sum_proj {n : ℕ} (q : LinearForm n) :
    q = ∑ i : Fin n, q (Pi.single i 1) • LinearMap.proj i := by
  refine LinearMap.ext fun x => ?_
  have hx : x = ∑ i : Fin n, x i • (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, Finset.sum_apply, mul_comm]

private theorem pt_eval_eq_dual_apply {n : ℕ} (F : LinearForm n →ₗ[ZMod 2] ZMod 2)
    (q : LinearForm n) : q (fun i => F (LinearMap.proj i)) = F q := by
  conv_rhs => rw [pt_linearForm_eq_sum_proj q]
  rw [map_sum]
  conv_lhs => rw [pt_linearForm_eq_sum_proj q]
  simp [Finset.sum_apply]

private theorem pt_exists_vec_vanish_and_eval_one {n : ℕ}
    (U : Submodule (ZMod 2) (LinearForm n)) (q : LinearForm n) (hq : q ∉ U) :
    ∃ v : Fin n → ZMod 2, (∀ u ∈ U, u v = 0) ∧ q v = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q : Submodule (ZMod 2) (LinearForm n) :=
    Submodule.span (ZMod 2) (Set.range fun _ : Unit => q)
  have hQeq : Q = Submodule.span (ZMod 2) {q} := by simp [Q, Set.range_const]
  have hQU : Q ⊓ U = ⊥ := le_antisymm (fun x hx => by
    obtain ⟨hxQ, hxU⟩ := Submodule.mem_inf.mp hx
    rw [hQeq] at hxQ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxQ
    rcases pt_zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hxU; exact absurd hxU hq) bot_le
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Q ⊔ U)
  have hcompl : IsCompl Q (U ⊔ C) := ⟨disjoint_iff.mpr (le_antisymm (fun x hx => by
    obtain ⟨hxQ, hxUC⟩ := Submodule.mem_inf.mp hx
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hxUC
    have hc0 : c = 0 := by
      have : c ∈ (Q ⊔ U) ⊓ C := ⟨by
        simpa using Submodule.sub_mem _ (Submodule.mem_sup_left hxQ) (Submodule.mem_sup_right hu),
        hc⟩
      rwa [hC.inf_eq_bot] at this
    subst hc0; rw [add_zero] at hxQ ⊢; have : u ∈ Q ⊓ U := ⟨hxQ, hu⟩; rwa [hQU] at this) bot_le),
    codisjoint_iff.mpr (by rw [← sup_assoc, hC.sup_eq_top])⟩
  have hq_ne : q ≠ 0 := fun h0 => hq (h0 ▸ U.zero_mem)
  have hli : LinearIndependent (ZMod 2) (fun _ : Unit => q) :=
    linearIndependent_unique_iff.mpr hq_ne
  let B := Module.Basis.span hli
  let fQ : Q →ₗ[ZMod 2] ZMod 2 := B.constr (ZMod 2) (fun _ => (1 : ZMod 2))
  let F : LinearForm n →ₗ[ZMod 2] ZMod 2 := fQ.comp (Submodule.projectionOnto Q (U ⊔ C) hcompl)
  refine ⟨fun i => F (LinearMap.proj i), fun u hu => ?_, ?_⟩
  · rw [pt_eval_eq_dual_apply]
    change fQ (Submodule.projectionOnto Q (U ⊔ C) hcompl u) = 0
    rw [Submodule.projectionOnto_apply_right hcompl ⟨u, Submodule.mem_sup_left hu⟩, map_zero]
  · rw [pt_eval_eq_dual_apply]
    have hmem : q ∈ Q := Submodule.subset_span ⟨(), rfl⟩
    change fQ (Submodule.projectionOnto Q (U ⊔ C) hcompl q) = 1
    rw [Submodule.projectionOnto_apply_left hcompl ⟨q, hmem⟩]
    have hB : B () = ⟨q, hmem⟩ := by ext; simp [B, Module.Basis.span_apply]
    rw [← hB]; exact B.constr_basis (ZMod 2) (fun _ => (1 : ZMod 2)) ()

namespace ParityDecisionTree

variable {n : ℕ}

private def mapStep {m1 m2 : ℕ} (f : Fin m1 → Fin m2) :
    BPStep n (Fin m1) (ZMod 2) → BPStep n (Fin m2) (ZMod 2)
  | .sink b => .sink b
  | .query q c0 c1 => .query q (f c0) (f c1)

private theorem embed_evalAt {P Q : LinearBP n (ZMod 2)} (emb : Fin Q.size → Fin P.size)
    (hstep : ∀ v, P.step (emb v) = mapStep emb (Q.step v))
    (v : Fin Q.size) (x : Fin n → ZMod 2) : P.evalAt (emb v) x = Q.evalAt v x := by
  induction hr : Q.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have hsP := hstep v
    match hs : Q.step v with
    | .sink _ => rw [hs] at hsP; rw [P.evalAt_sink hsP, Q.evalAt_sink hs]
    | .query q' c0 c1 =>
      rw [hs] at hsP
      by_cases hq : q' x = 0
      · rw [P.evalAt_query_zero hsP hq, Q.evalAt_query_zero hs hq]
        exact ih _ (hr ▸ Q.rank_lt_zero v q' c0 c1 hs) c0 rfl
      · rw [P.evalAt_query_one hsP hq, Q.evalAt_query_one hs hq]
        exact ih _ (hr ▸ Q.rank_lt_one v q' c0 c1 hs) c1 rfl

private theorem embed_path {P Q : LinearBP n (ZMod 2)} (emb : Fin Q.size → Fin P.size)
    (hstep : ∀ v, P.step (emb v) = mapStep emb (Q.step v))
    {u' w : Fin P.size} (p : P.PathFrom u' w) {u : Fin Q.size} (hu : u' = emb u) :
    ∃ (v : Fin Q.size) (q : Q.PathFrom u v), emb v = w ∧ q.queries = p.queries := by
  induction p generalizing u with
  | nil _ => exact ⟨u, .nil u, hu.symm, rfl⟩
  | step q' c0 c1 b hs hw rest ih =>
    subst hu; rw [hstep u] at hs
    cases hq : Q.step u with
    | sink _ => rw [hq] at hs; cases hs
    | query q'' a0 a1 =>
      rw [hq] at hs; obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs
      obtain ⟨v, qrest, hv, hqr⟩ := ih (hw.trans (apply_ite emb _ _ _).symm)
      exact ⟨v, .step q'' a0 a1 b hq rfl qrest, hv, by simp [hqr]⟩

private theorem embed_post {P Q : LinearBP n (ZMod 2)} (emb : Fin Q.size → Fin P.size)
    (hstep : ∀ v, P.step (emb v) = mapStep emb (Q.step v)) (u : Fin Q.size) :
    P.Post (emb u) ≤ Q.Post u :=
  Submodule.span_le.mpr fun _ ⟨w, _, _, ⟨p⟩, hsw⟩ => by
    obtain ⟨v, q, rfl, _⟩ := embed_path emb hstep p rfl
    rw [hstep v] at hsw
    cases hq : Q.step v with
    | sink _ => rw [hq] at hsw; cases hsw
    | query _ a0 a1 =>
      rw [hq] at hsw; obtain ⟨rfl, _, _⟩ := BPStep.query.inj hsw
      exact Submodule.subset_span ⟨v, a0, a1, ⟨q⟩, hq⟩

private theorem node_val_lt {q : LinearForm n} {l r : ParityDecisionTree n}
    (v : Fin (ParityDecisionTree.node q l r).toLinearBP.size) :
    v.1 < 1 + l.toLinearBP.size + r.toLinearBP.size := by
  simpa [toLinearBP_size, size] using v.2

private abbrev toL (q : LinearForm n) (l r : ParityDecisionTree n)
    (i : Fin l.toLinearBP.size) : Fin (ParityDecisionTree.node q l r).toLinearBP.size :=
  ⟨1 + i.1, by
    have hi : i.1 < l.toLinearBP.size := i.2
    have hl : l.toLinearBP.size = l.size := toLinearBP_size l
    have hsz : (ParityDecisionTree.node q l r).toLinearBP.size =
        (ParityDecisionTree.node q l r).size := toLinearBP_size _
    simp only [size] at hsz; omega⟩

private abbrev toR (q : LinearForm n) (l r : ParityDecisionTree n)
    (j : Fin r.toLinearBP.size) : Fin (ParityDecisionTree.node q l r).toLinearBP.size :=
  ⟨1 + l.toLinearBP.size + j.1, by
    have hj : j.1 < r.toLinearBP.size := j.2
    have hr : r.toLinearBP.size = r.size := toLinearBP_size r
    have hl : l.toLinearBP.size = l.size := toLinearBP_size l
    have hsz : (ParityDecisionTree.node q l r).toLinearBP.size =
        (ParityDecisionTree.node q l r).size := toLinearBP_size _
    simp only [size] at hsz; omega⟩

private theorem node_step_zero (q : LinearForm n) (l r : ParityDecisionTree n)
    (v : Fin (ParityDecisionTree.node q l r).toLinearBP.size) (hv : v.1 = 0) :
    (ParityDecisionTree.node q l r).toLinearBP.step v =
      .query q (toL q l r l.toLinearBP.source) (toR q l r r.toLinearBP.source) :=
  toLinearBP_node_step_zero q l r v hv

private theorem node_step_toL (q : LinearForm n) (l r : ParityDecisionTree n)
    (i : Fin l.toLinearBP.size) :
    (ParityDecisionTree.node q l r).toLinearBP.step (toL q l r i) =
      mapStep (toL q l r) (l.toLinearBP.step i) := by
  change (ParityDecisionTree.node q l r).toLinearBP.step ⟨1 + i.1, _⟩ = _
  rw [toLinearBP_node_step_left]
  cases l.toLinearBP.step i <;> rfl

private theorem node_step_toR (q : LinearForm n) (l r : ParityDecisionTree n)
    (j : Fin r.toLinearBP.size) :
    (ParityDecisionTree.node q l r).toLinearBP.step (toR q l r j) =
      mapStep (toR q l r) (r.toLinearBP.step j) := by
  change (ParityDecisionTree.node q l r).toLinearBP.step ⟨1 + l.toLinearBP.size + j.1, _⟩ = _
  rw [toLinearBP_node_step_right]
  cases r.toLinearBP.step j <;> rfl

/-- Evaluating `T.toLinearBP` agrees with `T.eval` on every input. -/
theorem eval_toLinearBP (T : ParityDecisionTree n) (x : Fin n → ZMod 2) :
    T.toLinearBP.eval x = T.eval x := by
  induction T with
  | leaf val =>
    rw [LinearBP.eval_eq_evalAt]
    exact (ParityDecisionTree.leaf val).toLinearBP.evalAt_sink (toLinearBP_leaf_step val _) x
  | node q l r ihl ihr =>
    have hs := node_step_zero q l r (ParityDecisionTree.node q l r).toLinearBP.source rfl
    rw [LinearBP.eval_eq_evalAt, eval]
    by_cases hq : q x = 0
    · rw [LinearBP.evalAt_query_zero _ hs hq, ite_eq_left_iff.mpr fun h => absurd hq h]
      exact (embed_evalAt (toL q l r) (node_step_toL q l r) l.toLinearBP.source x).trans ihl
    · rw [LinearBP.evalAt_query_one _ hs hq, ite_eq_right_iff.mpr fun h => absurd h hq]
      exact (embed_evalAt (toR q l r) (node_step_toR q l r) r.toLinearBP.source x).trans ihr

private def querySubspace : ParityDecisionTree n → Submodule (ZMod 2) (LinearForm n)
  | .leaf _ => ⊥
  | .node q l r => Submodule.span (ZMod 2) {q} ⊔ l.querySubspace ⊔ r.querySubspace

private def IsTreeStronglyReadOnce : ParityDecisionTree n → Prop
  | .leaf _ => True
  | .node q l r =>
    Submodule.span (ZMod 2) {q} ⊓ l.querySubspace = ⊥ ∧
    Submodule.span (ZMod 2) {q} ⊓ r.querySubspace = ⊥ ∧
    l.IsTreeStronglyReadOnce ∧ r.IsTreeStronglyReadOnce

private theorem step_query_mem_querySubspace (T : ParityDecisionTree n)
    {v c0 c1 : Fin T.toLinearBP.size} {q : LinearForm n}
    (hs : T.toLinearBP.step v = .query q c0 c1) : q ∈ T.querySubspace := by
  induction T with
  | leaf val => rw [toLinearBP_leaf_step val v] at hs; cases hs
  | node q0 l r ihl ihr =>
    by_cases h0 : v.1 = 0
    · rw [node_step_zero q0 l r v h0] at hs; obtain ⟨rfl, _, _⟩ := BPStep.query.inj hs
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span rfl))
    · by_cases h1 : v.1 < 1 + l.toLinearBP.size
      · have hv : v = toL q0 l r ⟨v.1 - 1, by omega⟩ := by ext; simp; omega
        rw [hv, node_step_toL] at hs
        cases hsl : l.toLinearBP.step ⟨v.1 - 1, by omega⟩ with
        | sink _ => rw [hsl] at hs; cases hs
        | query _ _ _ =>
          rw [hsl] at hs; obtain ⟨rfl, _, _⟩ := BPStep.query.inj hs
          exact Submodule.mem_sup_left (Submodule.mem_sup_right (ihl hsl))
      · have hv : v = toR q0 l r ⟨v.1 - 1 - l.toLinearBP.size,
            by have := node_val_lt v; omega⟩ := by ext; simp; omega
        rw [hv, node_step_toR] at hs
        cases hsr : r.toLinearBP.step ⟨v.1 - 1 - l.toLinearBP.size,
            by have := node_val_lt v; omega⟩ with
        | sink _ => rw [hsr] at hs; cases hs
        | query _ _ _ =>
          rw [hsr] at hs; obtain ⟨rfl, _, _⟩ := BPStep.query.inj hs
          exact Submodule.mem_sup_right (ihr hsr)

private theorem pre_le_querySubspace (T : ParityDecisionTree n) (v : Fin T.toLinearBP.size) :
    T.toLinearBP.Pre v ≤ T.querySubspace := by
  have hpath : ∀ {u w : Fin T.toLinearBP.size} (p : T.toLinearBP.PathFrom u w)
      {q : LinearForm n}, q ∈ p.queries → q ∈ T.querySubspace := by
    intro u w p; induction p with
    | nil _ => intro _ h; simp at h
    | step _ _ _ _ hs _ _ ih =>
      intro _ h; simp only [LinearBP.PathFrom.queries_step, List.mem_cons] at h
      exact h.elim (fun h => h ▸ step_query_mem_querySubspace T hs) ih
  exact Submodule.span_le.mpr fun _ ⟨p, hq⟩ => hpath p hq

private theorem post_le_querySubspace (T : ParityDecisionTree n) (v : Fin T.toLinearBP.size) :
    T.toLinearBP.Post v ≤ T.querySubspace :=
  Submodule.span_le.mpr fun _ ⟨_, _, _, _, hs⟩ => step_query_mem_querySubspace T hs

private theorem isTreeStronglyReadOnce_toLinearBP {T : ParityDecisionTree n}
    (h : T.IsTreeStronglyReadOnce) : T.toLinearBP.IsStronglyReadOnce := by
  induction T with
  | leaf val =>
    intro v
    have hpost : (ParityDecisionTree.leaf val).toLinearBP.Post v = ⊥ :=
      Submodule.span_eq_bot.mpr fun _ ⟨w, _, _, _, hs⟩ => by
        rw [toLinearBP_leaf_step val w] at hs; cases hs
    rw [hpost, inf_bot_eq]
  | node q l r ihl ihr =>
    obtain ⟨hql, hqr, hl, hr⟩ := h
    let P := (ParityDecisionTree.node q l r).toLinearBP
    have hdisjLR : ∀ i j, toL q l r i ≠ toR q l r j := fun _ _ h => by
      have := congrArg Fin.val h; change 1 + _ = 1 + _ + _ at this; omega
    have hchild : ∀ (T1 T2 : ParityDecisionTree n)
        (e1 : Fin T1.toLinearBP.size → Fin P.size) (e2 : Fin T2.toLinearBP.size → Fin P.size),
        Function.Injective e1 →
        (∀ v, P.step (e1 v) = mapStep e1 (T1.toLinearBP.step v)) →
        (∀ v, P.step (e2 v) = mapStep e2 (T2.toLinearBP.step v)) →
        (∀ i j, e1 i ≠ e2 j) →
        (∀ b : ZMod 2, (if b = 0 then toL q l r l.toLinearBP.source
          else toR q l r r.toLinearBP.source) = e1 T1.toLinearBP.source ∨
          (if b = 0 then toL q l r l.toLinearBP.source
            else toR q l r r.toLinearBP.source) = e2 T2.toLinearBP.source) →
        Submodule.span (ZMod 2) {q} ⊓ T1.querySubspace = ⊥ → T1.toLinearBP.IsStronglyReadOnce →
        ∀ v1, P.Pre (e1 v1) ⊓ P.Post (e1 v1) = ⊥ :=
      fun T1 T2 e1 e2 hinj1 hs1 hs2 hdisj hbranch hq1 hsro1 v1 => by
        have hpre : P.Pre (e1 v1) ≤ Submodule.span (ZMod 2) {q} ⊔ T1.toLinearBP.Pre v1 :=
          Submodule.span_le.mpr fun q' ⟨p, hmem⟩ => by
            generalize hv : e1 v1 = v0 at p
            cases p with
            | nil _ => simp at hmem
            | step _ _ _ b hs hw rest =>
              rw [node_step_zero q l r P.source rfl] at hs
              obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs
              simp only [LinearBP.PathFrom.queries_step, List.mem_cons] at hmem
              rcases hmem with rfl | hrest
              · exact Submodule.mem_sup_left (Submodule.subset_span rfl)
              · rcases hbranch b with h1 | h2
                · obtain ⟨v1', p1, hv1', hp1⟩ := embed_path e1 hs1 rest (hw.trans h1)
                  have heq : v1' = v1 := hinj1 (hv1'.trans hv.symm); subst heq
                  exact Submodule.mem_sup_right (Submodule.subset_span ⟨p1, hp1.symm ▸ hrest⟩)
                · obtain ⟨v2', _, hv2', _⟩ := embed_path e2 hs2 rest (hw.trans h2)
                  exact absurd (hv.trans hv2'.symm) (hdisj v1 v2')
        apply le_antisymm _ bot_le; intro y hy
        obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp (inf_le_inf hpre (embed_post e1 hs1 v1) hy)
        obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hy1
        have hu0 : u = 0 := by
          have huQ : u ∈ T1.querySubspace := by
            simpa using Submodule.sub_mem _ (post_le_querySubspace T1 v1 hy2)
              (pre_le_querySubspace T1 v1 hz)
          have : u ∈ Submodule.span (ZMod 2) {q} ⊓ T1.querySubspace := ⟨hu, huQ⟩
          rwa [hq1] at this
        subst hu0; rw [zero_add] at hy2 ⊢
        have : z ∈ T1.toLinearBP.Pre v1 ⊓ T1.toLinearBP.Post v1 := ⟨hz, hy2⟩
        rwa [hsro1 v1] at this
    intro v
    by_cases hv0 : v.1 = 0
    · have hpre : P.Pre v = ⊥ := Submodule.span_eq_bot.mpr fun _ ⟨p, hmem⟩ => by
        cases p with
        | nil _ => simp at hmem
        | step _ _ _ b hs hw rest =>
          rw [node_step_zero q l r P.source rfl] at hs; obtain ⟨_, rfl, rfl⟩ := BPStep.query.inj hs
          by_cases hb : b = 0 <;> (simp only [hb, ↓reduceIte] at hw; subst hw)
          · obtain ⟨_, _, hv', _⟩ := embed_path (toL q l r) (node_step_toL q l r) rest rfl
            have := congrArg Fin.val hv'; simp [hv0] at this
          · obtain ⟨_, _, hv', _⟩ := embed_path (toR q l r) (node_step_toR q l r) rest rfl
            have := congrArg Fin.val hv'; simp [hv0] at this
      rw [hpre, bot_inf_eq]
    · by_cases hv1 : v.1 < 1 + l.toLinearBP.size
      · rw [show v = toL q l r ⟨v.1 - 1, by omega⟩ by ext; simp; omega]
        exact hchild l r (toL q l r) (toR q l r)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          (node_step_toL q l r) (node_step_toR q l r) hdisjLR
          (fun b => by by_cases hb : b = 0 <;> simp [hb]) hql (ihl hl) _
      · rw [show v = toR q l r ⟨v.1 - 1 - l.toLinearBP.size,
            by have := node_val_lt v; omega⟩ by ext; simp; omega]
        exact hchild r l (toR q l r) (toL q l r)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          (node_step_toR q l r) (node_step_toL q l r) (fun i j => (hdisjLR j i).symm)
          (fun b => by by_cases hb : b = 0 <;> simp [hb]) hqr (ihr hr) _

private theorem split_complement_step {U W : Submodule (ZMod 2) (LinearForm n)}
    (hUW : IsCompl U W) {qW : LinearForm n} (hqW : qW ∈ W) :
    ∃ W' : Submodule (ZMod 2) (LinearForm n),
      W' ≤ W ∧ Submodule.span (ZMod 2) {qW} ⊓ W' = ⊥ ∧
      IsCompl (U ⊔ Submodule.span (ZMod 2) {qW}) W' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) {qW})
  refine ⟨W ⊓ C, inf_le_left,
    le_antisymm ((inf_le_inf_left _ inf_le_right).trans hC.inf_eq_bot.le) bot_le,
    disjoint_iff.mpr (le_antisymm (fun y hy => by
      obtain ⟨hyU', hyW, hyC⟩ := Submodule.mem_inf.mp hy
      obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.mp hyU'
      have hsW : s ∈ W := by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs; exact Submodule.smul_mem W c hqW
      have hu0 : u = 0 := by
        have : u ∈ U ⊓ W := ⟨hu, by simpa using Submodule.sub_mem W hyW hsW⟩
        rwa [hUW.inf_eq_bot] at this
      subst hu0; rw [zero_add] at hyC ⊢
      have : s ∈ Submodule.span (ZMod 2) {qW} ⊓ C := ⟨hs, hyC⟩
      rwa [hC.inf_eq_bot] at this) bot_le),
    codisjoint_iff.mpr (eq_top_iff.mpr fun y _ => by
      obtain ⟨u, hu, w, hw, rfl⟩ :=
        Submodule.mem_sup.mp (by rw [hUW.sup_eq_top]; trivial : y ∈ U ⊔ W)
      obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.mp
        (by rw [hC.sup_eq_top]; trivial : w ∈ Submodule.span (ZMod 2) {qW} ⊔ C)
      have hsW : s ∈ W := by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs; exact Submodule.smul_mem W a hqW
      rw [← add_assoc]
      exact Submodule.add_mem _ (Submodule.mem_sup_left
        (Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hs)))
        (Submodule.mem_sup_right ⟨by simpa using Submodule.sub_mem W hw hsW, hc⟩))⟩

private theorem simplify_exists (T : ParityDecisionTree n) :
    ∀ (U W : Submodule (ZMod 2) (LinearForm n)), IsCompl U W →
      ∀ (x0 : Fin n → ZMod 2),
        ∃ T' : ParityDecisionTree n,
          (∀ x, (∀ u ∈ U, u x = u x0) → T'.eval x = T.eval x) ∧
          T'.querySubspace ≤ W ∧ T'.IsTreeStronglyReadOnce ∧ T'.size ≤ T.size := by
  induction T with
  | leaf val => intro U W _ _; exact ⟨.leaf val, fun _ _ => rfl, bot_le, trivial, le_rfl⟩
  | node q l r ihl ihr =>
    intro U W hUW x0
    obtain ⟨qU, hqU, qW, hqW, hq_decomp⟩ :=
      Submodule.mem_sup.mp (by rw [hUW.sup_eq_top]; trivial : q ∈ U ⊔ W)
    by_cases hqW0 : qW = 0
    · have hq_eq : q = qU := by rw [← hq_decomp, hqW0, add_zero]
      by_cases hval : qU x0 = 0
      · obtain ⟨Tl, h1, h2, h3, h4⟩ := ihl U W hUW x0
        exact ⟨Tl, fun x hx => by simp [eval, hq_eq, hx qU hqU, hval, h1 x hx], h2, h3,
          by simp [size]; omega⟩
      · obtain ⟨Tr, h1, h2, h3, h4⟩ := ihr U W hUW x0
        exact ⟨Tr, fun x hx => by simp [eval, hq_eq, hx qU hqU, hval, h1 x hx], h2, h3,
          by simp [size]; omega⟩
    · have hqW_notU : qW ∉ U := fun hm =>
        hqW0 (by have : qW ∈ U ⊓ W := ⟨hm, hqW⟩; rwa [hUW.inf_eq_bot] at this)
      obtain ⟨v, hvU, hvqW⟩ := pt_exists_vec_vanish_and_eval_one U qW hqW_notU
      obtain ⟨W', hW'_le, hqW_W', hU'W'⟩ := split_complement_step hUW hqW
      let U' := U ⊔ Submodule.span (ZMod 2) {qW}
      let xZero : Fin n → ZMod 2 := if qW x0 = 0 then x0 else x0 + v
      let xOne : Fin n → ZMod 2 := if qW x0 = 1 then x0 else x0 + v
      have hxU : ∀ (x : Fin n → ZMod 2) (b : ZMod 2), (∀ u ∈ U, u x = u x0) →
          qW x = b → ∀ u ∈ U', u x = u (if b = 0 then xZero else xOne) := fun x b hx hq u hu => by
        have hxbU : ∀ u ∈ U, u (if b = 0 then xZero else xOne) = u x0 := fun u hu => by
          split_ifs <;> simp only [xZero, xOne] <;> split_ifs <;> simp [hvU u hu]
        have hqxb : qW (if b = 0 then xZero else xOne) = b := by
          rcases pt_zmod2_eq_zero_or_one b with rfl | rfl
          · simp only [↓reduceIte, xZero]; split_ifs with h0
            · exact h0
            · rw [map_add, (pt_zmod2_eq_zero_or_one (qW x0)).resolve_left h0,
                hvqW, pt_zmod2_add_self]
          · simp only [pt_zmod2_one_ne_zero, ↓reduceIte, xOne]; split_ifs with h1
            · exact h1
            · rw [map_add, (pt_zmod2_eq_zero_or_one (qW x0)).resolve_right h1, hvqW, zero_add]
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu2
        simp [hx u1 hu1, hxbU u1 hu1, hq, hqxb]
      have hbuild : ∀ {l' r' Tl Tr : ParityDecisionTree n},
          (∀ x, (∀ u ∈ U, u x = u x0) →
            (if qW x = 0 then l'.eval x else r'.eval x) = (ParityDecisionTree.node q l r).eval x) →
          l'.size + r'.size = l.size + r.size →
          (∀ x, (∀ u ∈ U', u x = u xZero) → Tl.eval x = l'.eval x) →
          Tl.querySubspace ≤ W' → Tl.IsTreeStronglyReadOnce → Tl.size ≤ l'.size →
          (∀ x, (∀ u ∈ U', u x = u xOne) → Tr.eval x = r'.eval x) →
          Tr.querySubspace ≤ W' → Tr.IsTreeStronglyReadOnce → Tr.size ≤ r'.size →
          ∃ T' : ParityDecisionTree n,
            (∀ x, (∀ u ∈ U, u x = u x0) → T'.eval x = (ParityDecisionTree.node q l r).eval x) ∧
            T'.querySubspace ≤ W ∧ T'.IsTreeStronglyReadOnce ∧
            T'.size ≤ (ParityDecisionTree.node q l r).size :=
        fun hsw hsz hTl_e hTl_s hTl_r hTl_z hTr_e hTr_s hTr_r hTr_z =>
          ⟨.node qW _ _, fun x hx => by
            rw [← hsw x hx, eval]
            by_cases h0 : qW x = 0
            · simp only [h0, ↓reduceIte]; exact hTl_e x (by simpa using hxU x 0 hx h0)
            · simp only [h0, ↓reduceIte]
              exact hTr_e x (by
                simpa [pt_zmod2_one_ne_zero] using
                  hxU x 1 hx ((pt_zmod2_eq_zero_or_one (qW x)).resolve_left h0)),
          sup_le (sup_le (Submodule.span_le.mpr (by simpa using hqW)) (hTl_s.trans hW'_le))
            (hTr_s.trans hW'_le),
          ⟨le_antisymm ((inf_le_inf_left _ hTl_s).trans hqW_W'.le) bot_le,
            le_antisymm ((inf_le_inf_left _ hTr_s).trans hqW_W'.le) bot_le, hTl_r, hTr_r⟩,
          by simp [size]; omega⟩
      by_cases hval : qU x0 = 0
      · obtain ⟨Tl, h1, h2, h3, h4⟩ := ihl U' W' hU'W' xZero
        obtain ⟨Tr, k1, k2, k3, k4⟩ := ihr U' W' hU'W' xOne
        exact hbuild (fun x hx => by
          rw [eval, show q x = qW x by
            rw [← hq_decomp, LinearMap.add_apply, hx qU hqU, hval, zero_add]])
          rfl h1 h2 h3 h4 k1 k2 k3 k4
      · have hval1 := (pt_zmod2_eq_zero_or_one (qU x0)).resolve_left hval
        obtain ⟨Tl, h1, h2, h3, h4⟩ := ihr U' W' hU'W' xZero
        obtain ⟨Tr, k1, k2, k3, k4⟩ := ihl U' W' hU'W' xOne
        exact hbuild (fun x hx => by
          rw [eval, show q x = 1 + qW x by
            rw [← hq_decomp, LinearMap.add_apply, hx qU hqU, hval1]]
          rcases pt_zmod2_eq_zero_or_one (qW x) with h0 | h1
          · simp [h0]
          · simp [h1, pt_zmod2_add_self]) (add_comm _ _) h1 h2 h3 h4 k1 k2 k3 k4

end ParityDecisionTree

/-- **Lemma 4**: Every parity decision tree `T` admits an equivalent parity decision tree `T'` of
no larger size whose underlying linear branching program is strongly read-once. -/
theorem parityDecisionTree_to_stronglyReadOnce {n : ℕ} (T : ParityDecisionTree n) :
    ∃ T' : ParityDecisionTree n,
      (∀ x, T'.eval x = T.eval x) ∧ T'.toLinearBP.IsStronglyReadOnce ∧ T'.size ≤ T.size := by
  obtain ⟨T', heval, _, hsro, hsz⟩ := ParityDecisionTree.simplify_exists T ⊥ ⊤ isCompl_bot_top 0
  exact ⟨T', fun x => heval x fun u hu => by rw [Submodule.mem_bot] at hu; simp [hu],
    ParityDecisionTree.isTreeStronglyReadOnce_toLinearBP hsro, hsz⟩

/-- **Lemma 4** (numbered alias for `parityDecisionTree_to_stronglyReadOnce`). -/
theorem lemma_4 {n : ℕ} (T : ParityDecisionTree n) :
    ∃ T' : ParityDecisionTree n,
      (∀ x, T'.eval x = T.eval x) ∧ T'.toLinearBP.IsStronglyReadOnce ∧ T'.size ≤ T.size :=
  parityDecisionTree_to_stronglyReadOnce T

end Papers.lipics_ccc_2022_4
