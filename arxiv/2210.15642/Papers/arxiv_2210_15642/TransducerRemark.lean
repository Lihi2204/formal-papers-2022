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

public import Papers.arxiv_2210_15642.MagicConstantUndecidable

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Section 3 Remark: Rational transductions without `|B| ≥ 3`

This module formalizes the Section 3 Remark of Baumann–Ganardi–Thinniyam–Zetzsche (`main.tex`
L571–586) unconditionally under standard Lean axioms:

* `rePred_fin_dioph`: `k`-ary MRDP on `Fin k → ℕ` (every recursively enumerable relation on
  `Fin k → ℕ` is Diophantine), derived from unary `rePred_nat_dioph` (`DiophantineCM3`) via
  iterated Cantor pairing.
* `sigma1_rational_transduction_unary_coords`: for any finite alphabet `B` with `|B| ≥ 2` and any
  tuple of letters `a : Fin k → B`, every `k`-ary rational transduction on
  `{a_0}* × ⋯ × {a_{k-1}}*` is `Σ₁`-definable over `basicConsts B`.
* `sigma1_rational_transduction_without_card_three`: **Lemma `lem:transductions`** holds without
  the assumption `|B| ≥ 3`, requiring only a proper subalphabet `Sub ⊊ B`.
-/

public section

namespace Papers.arxiv_2210_15642

section TransductionRemark

private def pairTuple : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (pairTuple (Fin.tail v))

private def unpairTuple : (k : ℕ) → ℕ → (Fin k → ℕ)
  | 0, _ => Fin.elim0
  | k + 1, n => Fin.cons n.unpair.1 (unpairTuple k n.unpair.2)

private theorem unpairTuple_pairTuple {k : ℕ} (v : Fin k → ℕ) :
    unpairTuple k (pairTuple v) = v := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [pairTuple, unpairTuple]
    · intro j
      simp [pairTuple, unpairTuple, ih (Fin.tail v), Fin.tail]

private theorem primrec_unpairTuple (k : ℕ) : Primrec (unpairTuple k) := by
  induction k with
  | zero =>
    have hcoord : ∀ i : Fin 0, Primrec fun _ : ℕ => (Fin.elim0 i : ℕ) := fun i => Fin.elim0 i
    exact (Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap).of_eq fun _ =>
      funext fun i => Fin.elim0 i
  | succ k ih =>
    have hcoord : ∀ j : Fin (k + 1), Primrec fun n : ℕ => unpairTuple (k + 1) n j := by
      intro j
      refine Fin.cases ?_ ?_ j
      · exact (Primrec.fst.comp Primrec.unpair).of_eq fun _ => rfl
      · intro i
        exact (Primrec.fin_app.comp (ih.comp (Primrec.snd.comp Primrec.unpair))
          (Primrec.const i)).of_eq fun _ => rfl
    exact Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap

private theorem diophFn_natPair {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : Dioph.DiophFn f) (hg : Dioph.DiophFn g) :
    Dioph.DiophFn (fun v => Nat.pair (f v) (g v)) := by
  have hf' : Dioph.DiophFn (fun v : Option α → ℕ => f (v ∘ some)) :=
    Dioph.reindex_diophFn some hf
  have hg' : Dioph.DiophFn (fun v : Option α → ℕ => g (v ∘ some)) :=
    Dioph.reindex_diophFn some hg
  have hlt : Dioph {v : Option α → ℕ |
      f (v ∘ some) < g (v ∘ some) ∧
      v none = g (v ∘ some) * g (v ∘ some) + f (v ∘ some)} :=
    (Dioph.lt_dioph hf' hg').inter
      (Dioph.eq_dioph (Dioph.proj_dioph none)
        (Dioph.add_dioph (Dioph.mul_dioph hg' hg') hf'))
  have hge : Dioph {v : Option α → ℕ |
      g (v ∘ some) ≤ f (v ∘ some) ∧
      v none = f (v ∘ some) * f (v ∘ some) + f (v ∘ some) + g (v ∘ some)} :=
    (Dioph.le_dioph hg' hf').inter
      (Dioph.eq_dioph (Dioph.proj_dioph none)
        (Dioph.add_dioph (Dioph.add_dioph (Dioph.mul_dioph hf' hf') hf') hg'))
  refine (hlt.union hge).ext fun v => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq, Nat.pair]
  split_ifs with h
  · constructor
    · rintro (⟨_, heq⟩ | ⟨hge', _⟩)
      · exact heq.symm
      · omega
    · intro heq; exact Or.inl ⟨h, heq.symm⟩
  · constructor
    · rintro (⟨hlt', _⟩ | ⟨_, heq⟩)
      · omega
      · exact heq.symm
    · intro heq; exact Or.inr ⟨by omega, heq.symm⟩

private theorem diophFn_pairTuple (k : ℕ) : Dioph.DiophFn (@pairTuple k) := by
  induction k with
  | zero => exact Dioph.const_dioph 0
  | succ k ih =>
    have htail : Dioph.DiophFn (fun v : Fin (k + 1) → ℕ => pairTuple (Fin.tail v)) :=
      Dioph.reindex_diophFn Fin.succ ih
    exact diophFn_natPair (Dioph.proj_dioph 0) htail

/-- Every recursively enumerable `k`-ary relation on `ℕ` is Diophantine (unconditional `k`-ary
MRDP under standard Lean axioms). -/
theorem rePred_fin_dioph {k : ℕ} {R : (Fin k → ℕ) → Prop} (hR : REPred R) :
    Dioph {v : Fin k → ℕ | R v} := by
  let K : ℕ → Prop := fun n => R (unpairTuple k n)
  have hK : REPred K := hR.comp (primrec_unpairTuple k).to_comp
  have hK_dioph : Dioph {v : Fin 1 → ℕ | K (v 0)} := rePred_nat_dioph hK
  have hK_opt : Dioph {v : Option (Fin k) → ℕ | K (v none)} :=
    Dioph.reindex_dioph (Option (Fin k)) (fun _ : Fin 1 => (none : Option (Fin k))) hK_dioph
  refine (Dioph.diophFn_comp1 hK_opt (diophFn_pairTuple k)).ext fun v => ?_
  simp only [Set.mem_ofPred_eq, Option.elim'_none, K, unpairTuple_pairTuple]

private def listAdjBool {α : Type*} (r : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => r x y && listAdjBool r (y :: t)

private theorem rePred_transducer_unary_coords {B : Type*} [Finite B] {qN k : ℕ}
    (T : Transducer (Fin qN) B k) (a : Fin k → B) :
    REPred (fun n : Fin k → ℕ => T.Recognizes (fun i => List.replicate (n i) (a i))) := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let bN := Fintype.card B
  let eB : B ≃ Fin bN := Fintype.equivFin B
  let StepTy := Fin qN × (Fin k → Option (Fin bN)) × Fin qN
  let validSteps : List StepTy :=
    (Finset.univ.filter fun s : StepTy =>
      T.trans s.1 (fun i => (s.2.1 i).map eB.symm) s.2.2).toList
  have hmem_vs : ∀ s : StepTy,
      s ∈ validSteps ↔ T.trans s.1 (fun i => (s.2.1 i).map eB.symm) s.2.2 := by
    intro s; simp [validSteps]
  let N := validSteps.length
  let qInit : Fin qN := T.init
  let isFin : Fin qN → Bool := fun q => decide (q ∈ T.final)
  let stepSrc : Fin N → Fin qN := fun j => (validSteps[j]).1
  let stepDst : Fin N → Fin qN := fun j => (validSteps[j]).2.2
  let stepLbl : Fin N → Fin k → Option (Fin bN) := fun j => (validSteps[j]).2.1
  let stepOkA : Fin N → Bool := fun j =>
    (List.finRange k).all fun i =>
      match stepLbl j i with
      | none => true
      | some c => decide (c = eB (a i))
  let stepInc : Fin k → Fin N → ℕ := fun i j =>
    match stepLbl j i with
    | some _ => 1
    | none => 0
  let adjBool : Fin N → Fin N → Bool := fun j₁ j₂ => decide (stepDst j₁ = stepSrc j₂)
  let runOk : (Fin k → ℕ) × List (Fin N) → Bool := fun p =>
    match p.2 with
    | [] => isFin qInit && (List.finRange k).all fun i => decide (p.1 i = 0)
    | j₀ :: rest =>
      decide (stepSrc j₀ = qInit) &&
      isFin (stepDst ((j₀ :: rest).getLast (List.cons_ne_nil _ _))) &&
      (j₀ :: rest).all stepOkA &&
      listAdjBool adjBool (j₀ :: rest) &&
      (List.finRange k).all fun i => decide (((j₀ :: rest).map (stepInc i)).sum = p.1 i)
  have hrunOk_iff : ∀ n : Fin k → ℕ,
      T.Recognizes (fun i => List.replicate (n i) (a i)) ↔
        ∃ js : List (Fin N), runOk (n, js) = true := by
    intro n
    rw [Transducer.recognizes_iff]
    constructor
    · rintro ⟨qf, hqf, hreach⟩
      have hex : ∀ (q₁ q₂ : Fin qN) (w : Fin k → List B), T.Reach q₁ w q₂ →
          ∃ js : List (Fin N),
            (js = [] → q₁ = q₂ ∧ ∀ i, w i = []) ∧
            (∀ hne : js ≠ [],
              stepSrc (js.head hne) = q₁ ∧
              stepDst (js.getLast hne) = q₂ ∧
              listAdjBool adjBool js = true ∧
              ∀ i, w i = (js.map fun j => optWord ((stepLbl j i).map eB.symm)).flatten) := by
        intro q₁ q₂ w h
        induction h with
        | refl q =>
          exact ⟨[], fun _ => ⟨rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
        | @step q₁ q₂ q₃ lbl w htr _ ih =>
          let s : StepTy := (q₁, fun i => (lbl i).map eB, q₂)
          have hs : s ∈ validSteps := by
            rw [hmem_vs]
            simpa [s, Option.map_map, Function.comp_def] using htr
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hs
          let j₀ : Fin N := ⟨idx, hidx⟩
          have hj0_src : stepSrc j₀ = q₁ := by simp [stepSrc, j₀, hget, s]
          have hj0_dst : stepDst j₀ = q₂ := by simp [stepDst, j₀, hget, s]
          have hj0_lbl : ∀ i, (stepLbl j₀ i).map eB.symm = lbl i := fun i => by
            simp [stepLbl, j₀, hget, s, Option.map_map, Function.comp_def]
          obtain ⟨js, hnil, hcons⟩ := ih
          refine ⟨j₀ :: js, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ?_⟩
          cases js with
          | nil =>
            obtain ⟨rfl, hw0⟩ := hnil rfl
            refine ⟨hj0_src, hj0_dst, rfl, fun i => ?_⟩
            simp [hj0_lbl i, hw0 i]
          | cons j₁ rest =>
            obtain ⟨hhead, hlast, hch, hout⟩ := hcons (List.cons_ne_nil j₁ rest)
            refine ⟨hj0_src, hlast, ?_, fun i => ?_⟩
            · simp only [listAdjBool, Bool.and_eq_true, adjBool, decide_eq_true_eq]
              exact ⟨hj0_dst.trans hhead.symm, hch⟩
            · simp only [List.map_cons, List.flatten_cons, hj0_lbl i, hout i]
      obtain ⟨js, hnil, hcons⟩ := hex T.init qf _ hreach
      refine ⟨js, ?_⟩
      cases js with
      | nil =>
        obtain ⟨rfl, hw0⟩ := hnil rfl
        simp only [runOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
          isFin, decide_eq_true_eq]
        refine ⟨hqf, fun i => ?_⟩
        simpa using congrArg List.length (hw0 i)
      | cons j₀ rest =>
        obtain ⟨hhead, hlast, hch, hout⟩ := hcons (List.cons_ne_nil j₀ rest)
        have hok : ∀ j ∈ j₀ :: rest, stepOkA j = true := by
          intro j hj
          simp only [stepOkA, List.all_eq_true, List.mem_finRange, true_implies]
          intro i
          cases hlbl : stepLbl j i with
          | none => rfl
          | some c =>
            have hsub : [eB.symm c] ∈ (j₀ :: rest).map fun t =>
                optWord ((stepLbl t i).map eB.symm) :=
              List.mem_map.mpr ⟨j, hj, by simp [hlbl]⟩
            have hmem : eB.symm c ∈ List.replicate (n i) (a i) := by
              rw [hout i]
              exact List.mem_flatten.mpr ⟨[eB.symm c], hsub, List.mem_cons_self⟩
            have hca : eB.symm c = a i := (List.mem_replicate.mp hmem).2
            simp [← hca]
        have hcnt : ∀ i : Fin k, ((j₀ :: rest).map (stepInc i)).sum = n i := by
          intro i
          have hlen := congrArg List.length (hout i)
          simp only [List.length_replicate, List.length_flatten, List.map_map,
            Function.comp_def] at hlen
          rw [hlen]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          dsimp only [stepInc]
          cases stepLbl j i <;> rfl
        simp only [runOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
          isFin, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hhead, by simpa [hlast] using hqf⟩, hok⟩, hch⟩, hcnt⟩
    · rintro ⟨js, hjs⟩
      cases js with
      | nil =>
        simp only [runOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
          isFin, decide_eq_true_eq] at hjs
        refine ⟨T.init, hjs.1, ?_⟩
        have hzero : (fun i => List.replicate (n i) (a i)) = fun _ => [] :=
          funext fun i => by simp [hjs.2 i]
        rw [hzero]
        exact Transducer.Reach.refl T.init
      | cons j₀ rest =>
        simp only [runOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
          isFin, decide_eq_true_eq] at hjs
        rcases hjs with ⟨⟨⟨⟨hsrc, hfin⟩, hok⟩, hch⟩, hcnt⟩
        have hreach_list : ∀ (l : List (Fin N)) (hne : l ≠ []),
            listAdjBool adjBool l = true →
            T.Reach (stepSrc (l.head hne))
              (fun i => (l.map fun j => optWord ((stepLbl j i).map eB.symm)).flatten)
              (stepDst (l.getLast hne)) := by
          intro l
          induction l with
          | nil => intro hne; exact absurd rfl hne
          | cons j t ih =>
            intro _ hchain
            have htr : T.trans (stepSrc j)
                (fun i => (stepLbl j i).map eB.symm) (stepDst j) :=
              (hmem_vs validSteps[j]).mp (List.getElem_mem j.isLt)
            cases t with
            | nil =>
              simpa using Transducer.Reach.step htr (Transducer.Reach.refl _)
            | cons j' t' =>
              simp only [listAdjBool, Bool.and_eq_true, adjBool, decide_eq_true_eq] at hchain
              have ih' := ih (List.cons_ne_nil j' t') hchain.2
              simp only [List.head_cons] at ih'
              rw [← hchain.1] at ih'
              exact Transducer.Reach.step htr ih'
        have hr := hreach_list (j₀ :: rest) (List.cons_ne_nil _ _) hch
        simp only [List.head_cons] at hr
        rw [hsrc] at hr
        refine ⟨stepDst ((j₀ :: rest).getLast (List.cons_ne_nil _ _)), hfin, ?_⟩
        have heq_out : (fun i => ((j₀ :: rest).map fun j =>
            optWord ((stepLbl j i).map eB.symm)).flatten) =
            fun i => List.replicate (n i) (a i) := by
          funext i
          have hmem_a : ∀ c ∈ ((j₀ :: rest).map fun j =>
              optWord ((stepLbl j i).map eB.symm)).flatten, c = a i := by
            intro c hc
            obtain ⟨w, hw, hcw⟩ := List.mem_flatten.mp hc
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
            have hj_ok := hok j hj
            simp only [stepOkA, List.all_eq_true, List.mem_finRange, true_implies] at hj_ok
            have hi_ok := hj_ok i
            cases hlbl : stepLbl j i with
            | none => simp [hlbl] at hcw
            | some x =>
              simp only [hlbl, decide_eq_true_eq] at hi_ok
              simp only [hlbl, Option.map_some, optWord_some, List.mem_singleton] at hcw
              rw [hcw, hi_ok, Equiv.symm_apply_apply]
          have hlen_a : (((j₀ :: rest).map fun j =>
              optWord ((stepLbl j i).map eB.symm)).flatten).length = n i := by
            rw [← hcnt i, List.length_flatten, List.map_map]
            congr 1
            refine List.map_congr_left fun j _ => ?_
            dsimp only [stepInc, Function.comp_apply]
            cases stepLbl j i <;> rfl
          exact List.eq_replicate_iff.mpr ⟨hlen_a, hmem_a⟩
        rwa [heq_out] at hr
  -- Show `runOk` is primitive recursive via finite lookup tables on `Fin N`.
  have hfin_bool : ∀ {γ : Type} [Primcodable γ] [Fintype γ] (f : γ → Bool), Primrec f := by
    intro γ _ _ f
    let L : List γ := (Finset.univ.filter fun x => f x = true).toList
    have hL : ∀ x : γ, (x ∈ L) ↔ f x = true := fun x => by simp [L]
    have hmem_p : Primrec fun x : γ =>
        L.foldl (fun acc y => acc || decide (y = x)) false := by
      have hstep : Primrec₂ (fun (x : γ) (p : Bool × γ) => p.1 || decide (p.2 = x)) := by
        refine (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
            (Primrec.const true) (Primrec.const false))).of_eq fun q => ?_
        by_cases h : q.2.2 = q.1 <;> simp [h]
      exact Primrec.list_foldl (Primrec.const L) (Primrec.const false) hstep
    refine hmem_p.of_eq fun x => ?_
    have hfl : ∀ (l : List γ) (b : Bool),
        l.foldl (fun acc y => acc || decide (y = x)) b = (b || decide (x ∈ l)) := by
      intro l
      induction l with
      | nil => intro b; simp
      | cons y ys ih =>
        intro b
        simp only [List.foldl_cons, ih, List.mem_cons, Bool.or_assoc]
        congr 1
        by_cases h : y = x
        · subst h; simp
        · simp [h, Ne.symm h]
    rw [hfl L false, Bool.false_or]
    by_cases hx : x ∈ L
    · simp [hx, (hL x).mp hx]
    · have hfx : f x = false := Bool.eq_false_iff.mpr fun h => hx ((hL x).mpr h)
      simp [hx, hfx]
  have hfin_nat : ∀ {γ : Type} [Primcodable γ] [Fintype γ] (f : γ → ℕ), Primrec f := by
    intro γ _ _ f
    let tbl : List (γ × ℕ) := (Finset.univ : Finset γ).toList.map fun x => (x, f x)
    have hlookup : Primrec fun x : γ =>
        (tbl.foldl (fun acc p => if p.1 = x then p.2 else acc) 0) := by
      have hstep : Primrec₂ (fun (x : γ) (p : ℕ × (γ × ℕ)) =>
          if p.2.1 = x then p.2.2 else p.1) :=
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.snd)).to₂
      exact Primrec.list_foldl (Primrec.const tbl) (Primrec.const 0) hstep
    refine hlookup.of_eq fun x => ?_
    have hnodup : (Finset.univ : Finset γ).toList.Nodup := Finset.nodup_toList _
    have hfold : ∀ (l : List γ) (acc : ℕ), l.Nodup →
        ((l.map fun y => (y, f y)).foldl (fun a p => if p.1 = x then p.2 else a) acc) =
          if x ∈ l then f x else acc := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons y ys ih =>
        intro acc hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.foldl_cons, ih _ hnd.2, List.mem_cons]
        by_cases hyx : y = x
        · subst hyx; simp [hnd.1]
        · simp [hyx, Ne.symm hyx]
    simpa [tbl] using hfold (Finset.univ : Finset γ).toList 0 hnodup
  have hstepOkA_p : Primrec stepOkA := hfin_bool stepOkA
  have hstepInc_p : ∀ i : Fin k, Primrec (stepInc i) := fun i => hfin_nat (stepInc i)
  have hstepSrc_p : Primrec (fun j : Fin N => (stepSrc j).val) := hfin_nat fun j => (stepSrc j).val
  have hstepFin_p : Primrec (fun j : Fin N => isFin (stepDst j)) :=
    hfin_bool fun j => isFin (stepDst j)
  have hadj_p : Primrec₂ adjBool := (hfin_bool (fun p : Fin N × Fin N => adjBool p.1 p.2)).to₂
  have hrunOk_p : Primrec runOk := by
    have hnil : Primrec fun p : (Fin k → ℕ) × List (Fin N) =>
        isFin qInit && (List.finRange k).all fun i => decide (p.1 i = 0) := by
      have hall : Primrec fun n : Fin k → ℕ =>
          (List.finRange k).all fun i => decide (n i = 0) := by
        have hpred : PrimrecPred fun n : Fin k → ℕ => ∀ i ∈ (Finset.univ : Finset (Fin k)),
            n i = 0 := by
          have hfin_all : ∀ s : Finset (Fin k),
              PrimrecPred fun n : Fin k → ℕ => ∀ i ∈ s, n i = 0 := by
            intro s
            induction s using Finset.induction with
            | empty =>
              exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp
            | @insert i t _ ih =>
              exact ((Primrec.eq.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i))
                (Primrec.const 0)).and ih).of_eq fun n => by simp
          exact hfin_all Finset.univ
        exact (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).of_eq fun n => by
          by_cases h : ∀ i ∈ (Finset.univ : Finset (Fin k)), n i = 0
          · simp [h]
          · simp only [h, ite_false]
            symm
            rw [Bool.eq_false_iff]
            intro hall_t
            exact h fun i _ => by
              have hi := List.all_eq_true.mp hall_t i (List.mem_finRange i)
              exact of_decide_eq_true hi
      exact Primrec.and.comp (Primrec.const (isFin qInit)) (hall.comp Primrec.fst)
    have hcons : Primrec₂ (fun (p : (Fin k → ℕ) × List (Fin N)) (jr : Fin N × List (Fin N)) =>
        decide (stepSrc jr.1 = qInit) &&
        isFin (stepDst ((jr.1 :: jr.2).getLast (List.cons_ne_nil _ _))) &&
        (jr.1 :: jr.2).all stepOkA &&
        listAdjBool adjBool (jr.1 :: jr.2) &&
        (List.finRange k).all fun i => decide (((jr.1 :: jr.2).map (stepInc i)).sum = p.1 i)) := by
      have hlist : Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
          q.2.1 :: q.2.2 :=
        Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      have hc1 : Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
          decide (stepSrc q.2.1 = qInit) :=
        (Primrec.ite (Primrec.eq.comp (hstepSrc_p.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const qInit.val)) (Primrec.const true) (Primrec.const false)).of_eq fun q => by
          by_cases h : (stepSrc q.2.1).val = qInit.val
          · have h' : stepSrc q.2.1 = qInit := Fin.ext h; simp [h']
          · have h' : stepSrc q.2.1 ≠ qInit := fun heq => h (congrArg Fin.val heq); simp [h, h']
      have hlast : Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
          (q.2.1 :: q.2.2).getLast (List.cons_ne_nil _ _) := by
        refine (Primrec.list_foldl (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd).to₂).of_eq fun q => ?_
        have hfl : ∀ (x : Fin N) (l : List (Fin N)),
            l.foldl (fun _ y => y) x = (x :: l).getLast (List.cons_ne_nil _ _) := by
          intro x l
          induction l generalizing x with
          | nil => rfl
          | cons y ys ih => simp [List.foldl_cons, ih y]
        exact hfl q.2.1 q.2.2
      have hc2 : Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
          isFin (stepDst ((q.2.1 :: q.2.2).getLast (List.cons_ne_nil _ _))) :=
        hstepFin_p.comp hlast
      have hc3 : Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
          (q.2.1 :: q.2.2).all stepOkA := by
        refine (Primrec.list_foldl hlist (Primrec.const true)
          (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
            (hstepOkA_p.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun q => ?_
        have hfl : ∀ (l : List (Fin N)) (b : Bool),
            l.foldl (fun acc x => acc && stepOkA x) b = (b && l.all stepOkA) := by
          intro l; induction l with
          | nil => intro b; simp
          | cons x xs ih => intro b; simp [List.foldl_cons, ih, Bool.and_assoc]
        simpa using hfl (q.2.1 :: q.2.2) true
      have hc4 : Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
          listAdjBool adjBool (q.2.1 :: q.2.2) := by
        let st : Fin N × Bool → Fin N → Fin N × Bool := fun p y => (y, p.2 && adjBool p.1 y)
        have hst : Primrec₂ st :=
          (Primrec.pair Primrec.snd (Primrec.and.comp (Primrec.snd.comp Primrec.fst)
            (hadj_p.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).to₂
        refine (Primrec.snd.comp (Primrec.list_foldl (Primrec.snd.comp Primrec.snd)
          (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const true))
          (hst.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).of_eq
          fun q => ?_
        have hfl : ∀ (x : Fin N) (l : List (Fin N)) (b : Bool),
            (l.foldl st (x, b)).2 = (b && listAdjBool adjBool (x :: l)) := by
          intro x l
          induction l generalizing x with
          | nil => intro b; simp [listAdjBool]
          | cons y ys ih =>
            intro b
            simp only [List.foldl_cons, st, ih y, listAdjBool, Bool.and_assoc]
        simpa using hfl q.2.1 q.2.2 true
      have hc5 : Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
          (List.finRange k).all fun i => decide (((q.2.1 :: q.2.2).map (stepInc i)).sum =
            q.1.1 i) := by
        have hsum_i : ∀ i : Fin k,
            Primrec fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
              ((q.2.1 :: q.2.2).map (stepInc i)).sum := fun i => by
          refine (Primrec.list_foldl hlist (Primrec.const 0)
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
              ((hstepInc_p i).comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun q => ?_
          have hfl : ∀ (l : List (Fin N)) (acc : ℕ),
              l.foldl (fun a x => a + stepInc i x) acc = acc + (l.map (stepInc i)).sum := by
            intro l; induction l with
            | nil => intro acc; simp
            | cons x xs ih => intro acc; simp [List.foldl_cons, ih, Nat.add_assoc]
          simpa using hfl (q.2.1 :: q.2.2) 0
        have hpred : PrimrecPred
            fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
              ∀ i ∈ (Finset.univ : Finset (Fin k)),
                ((q.2.1 :: q.2.2).map (stepInc i)).sum = q.1.1 i := by
          have hfin_all : ∀ s : Finset (Fin k),
              PrimrecPred fun q : ((Fin k → ℕ) × List (Fin N)) × (Fin N × List (Fin N)) =>
                ∀ i ∈ s, ((q.2.1 :: q.2.2).map (stepInc i)).sum = q.1.1 i := by
            intro s
            induction s using Finset.induction with
            | empty =>
              exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp
            | @insert i t _ ih =>
              exact ((Primrec.eq.comp (hsum_i i)
                (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) (Primrec.const i))).and
                ih).of_eq fun _ => by simp
          exact hfin_all Finset.univ
        exact (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).of_eq fun q => by
          split_ifs with h
          · symm
            rw [List.all_eq_true]
            intro i _
            exact decide_eq_true (h i (Finset.mem_univ i))
          · symm
            rw [Bool.eq_false_iff]
            intro hall_t
            exact h fun i _ => by
              have hi := List.all_eq_true.mp hall_t i (List.mem_finRange i)
              exact of_decide_eq_true hi
      exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3)
        hc4) hc5).to₂
    refine (Primrec.list_casesOn Primrec.snd hnil hcons).of_eq fun p => ?_
    rcases p with ⟨n, l⟩
    cases l <;> rfl
  have hSig1 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1
      (fun n : Fin k → ℕ => ∃ js : List (Fin N), runOk (n, js) = true) := by
    let g : ℕ → List (Fin N) := fun c => (Encodable.decode c).getD []
    have hg : Primrec g := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
    refine TauCeti.ArithmeticalHierarchy.isSigma_one_iff.mpr
      ⟨fun p : (Fin k → ℕ) × ℕ => runOk (p.1, g p.2),
       (hrunOk_p.comp (Primrec.fst.pair (hg.comp Primrec.snd))).computableIn, fun n => ?_⟩
    constructor
    · rintro ⟨js, hjs⟩
      exact ⟨Encodable.encode js, by simpa [g, Encodable.encodek] using hjs⟩
    · rintro ⟨c, hc⟩
      exact ⟨g c, hc⟩
  exact TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.mp
    (hSig1.of_eq fun n => (hrunOk_iff n).symm)

/-- **Section 3 Remark** (unary-coordinate form, `main.tex` L571–586):
For any finite alphabet `B` with `|B| ≥ 2` and any choice of (not necessarily distinct) letters
`a : Fin k → B`, every `k`-ary rational transduction `R ⊆ {a_0}* × ⋯ × {a_{k-1}}*` is
`Σ₁`-definable over `basicConsts B`. -/
theorem sigma1_rational_transduction_unary_coords {B : Type*} [Fintype B]
    (hcard : 2 ≤ Fintype.card B) {k : ℕ} (a : Fin k → B) {R : (Fin k → List B) → Prop}
    (hsub : ∀ w, R w → ∀ i : Fin k, w i ∈ Subalphabet ({a i} : Set B))
    (hR : RationalTransduction R) :
    SigmaDefinableWith (basicConsts B) 1 R := by
  classical
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let a₀ : B := e ⟨0, by omega⟩
  let b₀ : B := e ⟨1, by omega⟩
  have hab : a₀ ≠ b₀ := fun h => by have := e.injective h; simp [Fin.ext_iff] at this
  obtain ⟨qN, T, hT⟩ := (rationalTransduction_iff R).mp hR
  have hRE : REPred (fun n : Fin k → ℕ => T.Recognizes (fun i => List.replicate (n i) (a i))) :=
    rePred_transducer_unary_coords T a
  have hDioph : Dioph {n : Fin k → ℕ | T.Recognizes (fun i => List.replicate (n i) (a i))} :=
    rePred_fin_dioph hRE
  have hDefA0 := sigma1_of_dioph_fin_basicConsts hab hDioph
  have hEqLen : ∀ i : Fin k, SigmaDefinableWith (basicConsts B) 1
      (fun p : Fin 2 → List B =>
        p 0 ∈ Subalphabet ({a i} : Set B) ∧
        p 1 ∈ Subalphabet ({a₀} : Set B) ∧
        (p 0).length = (p 1).length) := by
    intro i
    have h1 := (sigma1_subalphabet (A := B) ({a i} : Set B)).comp (k := 2) ![0]
    have h2 := (sigma1_subalphabet (A := B) ({a₀} : Set B)).comp (k := 2) ![1]
    have h3 : SigmaDefinableWith (basicConsts B) 1
        (fun p : Fin 2 → List B => (p 0).count (a i) = (p 1).count a₀) :=
      sigma1_count_eq hcard (a i) a₀
    refine (h1.and (h2.and h3)).of_iff fun p => ?_
    simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue]
    constructor
    · rintro ⟨hp0, hp1, hcnt⟩
      refine ⟨hp0, hp1, ?_⟩
      obtain ⟨n₀, hn0⟩ := (mem_star_singleton_iff (a i) (p 0)).mp hp0
      obtain ⟨n₁, hn1⟩ := (mem_star_singleton_iff a₀ (p 1)).mp hp1
      rw [hn0, hn1] at hcnt ⊢
      simpa using hcnt
    · rintro ⟨hp0, hp1, hlen⟩
      refine ⟨hp0, hp1, ?_⟩
      obtain ⟨n₀, hn0⟩ := (mem_star_singleton_iff (a i) (p 0)).mp hp0
      obtain ⟨n₁, hn1⟩ := (mem_star_singleton_iff a₀ (p 1)).mp hp1
      rw [hn0, hn1] at hlen ⊢
      simpa using hlen
  have hBody : SigmaDefinableWith (basicConsts B) 1
      (fun w : Fin (k + k) → List B =>
        (∃ n : Fin k → ℕ, T.Recognizes (fun i => List.replicate (n i) (a i)) ∧
          ∀ i : Fin k, w (Fin.natAdd k i) = List.replicate (n i) a₀) ∧
        ∀ i : Fin k,
          w (Fin.castAdd k i) ∈ Subalphabet ({a i} : Set B) ∧
          w (Fin.natAdd k i) ∈ Subalphabet ({a₀} : Set B) ∧
          (w (Fin.castAdd k i)).length = (w (Fin.natAdd k i)).length) := by
    have hRight := hDefA0.comp (fun i : Fin k => Fin.natAdd k i)
    have hMatch : SigmaDefinableWith (basicConsts B) 1
        (fun w : Fin (k + k) → List B =>
          ∀ i : Fin k,
            w (Fin.castAdd k i) ∈ Subalphabet ({a i} : Set B) ∧
            w (Fin.natAdd k i) ∈ Subalphabet ({a₀} : Set B) ∧
            (w (Fin.castAdd k i)).length = (w (Fin.natAdd k i)).length) :=
      (SigmaDefinableWith.finset_all (Finset.univ : Finset (Fin k)) fun i _ =>
        (hEqLen i).comp ![Fin.castAdd k i, Fin.natAdd k i]).of_iff fun w => by simp
    exact hRight.and hMatch
  refine (hBody.exists_append (m := k)).of_iff fun v => ?_
  constructor
  · rintro ⟨u, ⟨n, hTn, hun⟩, hmatch⟩
    have hv_eq : v = fun i => List.replicate (n i) (a i) := by
      funext i
      obtain ⟨hvi, _, hlen⟩ := hmatch i
      simp only [Fin.append_left, Fin.append_right] at hvi hlen
      have hni := hun i
      simp only [Fin.append_right] at hni
      obtain ⟨m, hm⟩ := (mem_star_singleton_iff (a i) (v i)).mp hvi
      rw [hm, hni, List.length_replicate, List.length_replicate] at hlen
      rw [hm, hlen]
    rw [hv_eq]
    exact (hT _).mpr hTn
  · intro hRv
    have hv_rep : ∀ i : Fin k, v i = List.replicate (v i).length (a i) := fun i => by
      obtain ⟨m, hm⟩ := (mem_star_singleton_iff (a i) (v i)).mp (hsub v hRv i)
      rw [hm, List.length_replicate]
    let n : Fin k → ℕ := fun i => (v i).length
    refine ⟨fun i => List.replicate (n i) a₀, ⟨n, ?_, fun i => by
        rw [Fin.append_right]⟩,
      fun i => ?_⟩
    · have hveq : (fun i => List.replicate (n i) (a i)) = v := funext fun i => (hv_rep i).symm
      rw [hveq]
      exact (hT v).mp hRv
    · simp only [Fin.append_left, Fin.append_right, List.length_replicate]
      exact ⟨hsub v hRv i, (mem_star_singleton_iff a₀ _).mpr ⟨n i, rfl⟩, rfl⟩

/-- **Section 3 Remark** (`main.tex` L571–586):
**Lemma `lem:transductions`** holds without the hypothesis `|B| ≥ 3`: for any finite alphabet `B`
and proper subalphabet `Sub ⊊ B`, every `k`-ary rational transduction `R ⊆ (Sub*)^k` is
`Σ₁`-definable over `basicConsts B`. -/
theorem sigma1_rational_transduction_without_card_three {B : Type*} [Finite B]
    (Sub : Set B) (hsep_ex : ∃ sep : B, sep ∉ Sub)
    {k : ℕ} {R : (Fin k → List B) → Prop}
    (hsub : ∀ w, R w → ∀ i, w i ∈ Subalphabet Sub)
    (hR : RationalTransduction R) :
    SigmaDefinableWith (basicConsts B) 1 R := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  by_cases h3 : 3 ≤ Fintype.card B
  · exact sigma1_rational_transduction h3 Sub hsep_ex hsub hR
  · by_cases hSubEmpty : ¬ Sub.Nonempty
    · have hFalse : SigmaDefinableWith (basicConsts B) 1 (fun _ : Fin k → List B => False) :=
        SigmaDefinableWith.const_false
      have hAllNil : SigmaDefinableWith (basicConsts B) 1
          (fun w : Fin k → List B => ∀ i : Fin k, w i = []) := by
        have hnil_def : SigmaDefinableWith (basicConsts B) 1
            (fun v : Fin 1 → List B => v 0 = []) :=
          SigmaDefinableWith.var_eq_const (0 : Fin 1) ⟨[], mem_basicConsts_iff.mpr (by simp)⟩
        exact (SigmaDefinableWith.finset_all Finset.univ fun i _ =>
          hnil_def.comp (k := k) ![i]).of_iff fun w => by simp
      by_cases hEx : ∃ w, R w
      · refine hAllNil.of_iff fun w => ?_
        constructor
        · intro hnil
          obtain ⟨w₀, hw₀⟩ := hEx
          have hw₀_eq : w₀ = w := by
            funext i
            rw [hnil i]
            cases hwi : w₀ i with
            | nil => rfl
            | cons c _ =>
              exfalso
              exact hSubEmpty ⟨c, mem_subalphabet_iff.mp (hsub w₀ hw₀ i) c (by simp [hwi])⟩
          rwa [← hw₀_eq]
        · intro hw i
          cases hwi : w i with
          | nil => rfl
          | cons c _ =>
            exfalso
            exact hSubEmpty ⟨c, mem_subalphabet_iff.mp (hsub w hw i) c (by simp [hwi])⟩
      · exact hFalse.of_iff fun w => ⟨False.elim, fun hw => hEx ⟨w, hw⟩⟩
    · push Not at hSubEmpty
      obtain ⟨a, ha⟩ := hSubEmpty
      obtain ⟨sep, hsep⟩ := hsep_ex
      have has : a ≠ sep := fun h => hsep (h ▸ ha)
      have hcard2 : 2 ≤ Fintype.card B := by
        have hsub2 : ({a, sep} : Finset B).card ≤ Fintype.card B := Finset.card_le_univ _
        rw [Finset.card_pair has] at hsub2
        exact hsub2
      have hSub_eq : Sub = {a} := by
        ext x
        constructor
        · intro hx
          by_contra hxa
          have hxs : x ≠ sep := fun h => hsep (h ▸ hx)
          have h3' : ({a, sep, x} : Finset B).card ≤ Fintype.card B := Finset.card_le_univ _
          have hcard3 : ({a, sep, x} : Finset B).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hxs.symm]
            simp [has, Ne.symm hxa]
          omega
        · intro hx; rw [Set.mem_singleton_iff.mp hx]; exact ha
      exact sigma1_rational_transduction_unary_coords hcard2 (fun _ => a)
        (fun w hw i => hSub_eq ▸ hsub w hw i) hR

end TransductionRemark

end Papers.arxiv_2210_15642
