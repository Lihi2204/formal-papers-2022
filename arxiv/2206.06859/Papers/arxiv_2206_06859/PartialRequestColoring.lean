module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import Mathlib.Computability.RE
public import Mathlib.Computability.RecursiveIn
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2206_06859.Defs
public import Papers.arxiv_2206_06859.TreeColoring
public import TauCeti.Computability.SingleOracle.Code

import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RecursiveIn

/-!
# Uniform Request-Tree Colorings for Partial Functions on Recursive Domains

This module proves the uniform single-oracle-code and computable coloring results for partial
request functions with recursive domains from Sections 2 and 3 of Yuke Liao's paper
(`arXiv:2206.06859v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `lem_main_uniform` and `lem_main`: given a partial request function
  $R : \mathbb{N}^2 \rightharpoonup \mathbb{N}$ whose domain is recursive and whose defined outputs
  lie in $B^n$, construct a coloring $c : \mathbb{N} \to \mathrm{Fin}\, r$ computable in $R$
  (uniformly via a single oracle program on a fixed recursive domain $D$) satisfying
  $c(w + y) \equiv c(w) + 1 \pmod r$ whenever $n < \lambda(w)$ and $R(n, w) = y$.
- `lem_main0_uniform` and `lem_main0`: the two-color specialization $c(w) \neq c(y + w)$ of
  Lemma 2.3.
- `col_pre1_uniform`, `col_pre1`, and `col_pre1_total`: Corollary 1 for partial and total
  three-variable request functions $Q(n, \lambda(w), \mu(w)) \in B^n$.

## Main declarations

- `Papers.arxiv_2206_06859.lem_main_uniform`, `Papers.arxiv_2206_06859.lem_main`:
  uniform oracle-code and partial-request `r`-coloring theorems.
- `Papers.arxiv_2206_06859.lem_main0_uniform`, `Papers.arxiv_2206_06859.lem_main0`:
  two-color separation theorems on recursive partial domains.
- `Papers.arxiv_2206_06859.col_pre1_uniform`, `Papers.arxiv_2206_06859.col_pre1`,
  `Papers.arxiv_2206_06859.col_pre1_total`: uniform and total three-variable coloring
  corollaries.

## Source correspondence

- Lemma 2.3 (`\label{lem:main0}`, `mypaper_test.tex:215–220`, `arXiv:2206.06859v1`):
  `lem_main0_uniform`, `lem_main0`.
- Lemma 3.1 (`\label{lem_main}`, `mypaper_test.tex:426–441`, `arXiv:2206.06859v1`):
  `lem_main_uniform`, `lem_main`.
- Corollary 1 (`\label{col:pre1}`, `mypaper_test.tex:450–452`, `arXiv:2206.06859v1`):
  `col_pre1_uniform`, `col_pre1`, `col_pre1_total`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

private theorem two_pow_succ_eq_add (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  ring

private lemma pfun_bind_some {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a :=
  Part.bind_some a (fun x ↦ f x)

private theorem nat_pair_lt_sq (a b : ℕ) : Nat.pair a b < (a + b + 1) * (a + b + 1) := by
  rw [Nat.pair]
  split_ifs with h <;> nlinarith

private noncomputable def extendPartialRequest (R : ℕ × ℕ →. ℕ) (n w : ℕ) : ℕ := by
  classical
  exact if h : (R (n, w)).Dom then (R (n, w)).get h else 2 ^ n

private theorem extendPartialRequest_mem_bitBlock {R : ℕ × ℕ →. ℕ}
    (hR : ∀ n w y, y ∈ R (n, w) → y ∈ bitBlock n) (n w : ℕ) :
    extendPartialRequest R n w ∈ bitBlock n := by
  classical
  rw [extendPartialRequest]
  split_ifs with h
  · exact hR n w _ (Part.get_mem h)
  · exact two_pow_mem_bitBlock n

private theorem extendPartialRequest_eq_of_mem {R : ℕ × ℕ →. ℕ} {n w y : ℕ}
    (hy : y ∈ R (n, w)) : extendPartialRequest R n w = y := by
  classical
  obtain ⟨hdom, rfl⟩ := hy
  simp [extendPartialRequest, hdom]

private def substOracleCode (c_idx : TauCeti.Oracle.Single.Code) :
    TauCeti.Oracle.Single.Code → TauCeti.Oracle.Single.Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => .comp .oracle c_idx
  | .pair cf cg => .pair (substOracleCode c_idx cf) (substOracleCode c_idx cg)
  | .comp cf cg => .comp (substOracleCode c_idx cf) (substOracleCode c_idx cg)
  | .prec cf cg => .prec (substOracleCode c_idx cf) (substOracleCode c_idx cg)
  | .rfind' cf => .rfind' (substOracleCode c_idx cf)

private theorem eval_substOracleCode {c_idx : TauCeti.Oracle.Single.Code} {idxFn : ℕ → ℕ}
    (hc_idx : ∀ O, TauCeti.Oracle.Single.Code.eval O c_idx = fun k ↦ Part.some (idxFn k))
    (c₀ : TauCeti.Oracle.Single.Code) (O : ℕ →. ℕ) :
    TauCeti.Oracle.Single.Code.eval O (substOracleCode c_idx c₀) =
      TauCeti.Oracle.Single.Code.eval (fun k ↦ O (idxFn k) : ℕ →. ℕ) c₀ := by
  open TauCeti.Oracle.Single in
  induction c₀ with
  | zero =>
    funext k
    exact (Code.eval_zero k).trans (Code.eval_zero k).symm
  | succ =>
    funext k
    exact (Code.eval_succ k).trans (Code.eval_succ k).symm
  | left =>
    funext k
    exact (Code.eval_left k).trans (Code.eval_left k).symm
  | right =>
    funext k
    exact (Code.eval_right k).trans (Code.eval_right k).symm
  | oracle =>
    funext k
    refine (Code.eval_comp Code.oracle c_idx k).trans ?_
    have hc : Code.eval O c_idx k = Part.some (idxFn k) := congrFun (hc_idx O) k
    refine (congrArg (· >>= Code.eval O Code.oracle) hc).trans ?_
    change (Part.some (idxFn k)).bind (Code.eval O Code.oracle) = _
    refine (Part.bind_some (idxFn k) (Code.eval O Code.oracle)).trans ?_
    exact (congrFun Code.eval_oracle (idxFn k)).trans
      (congrFun (Code.eval_oracle (O := fun m ↦ O (idxFn m))) k).symm
  | pair cf cg ihf ihg =>
    funext k
    refine (Code.eval_pair _ _ k).trans ?_
    have h1 : Code.eval O (substOracleCode c_idx cf) k =
        Code.eval (fun m ↦ O (idxFn m) : ℕ →. ℕ) cf k := congrFun ihf k
    have h2 : Code.eval O (substOracleCode c_idx cg) k =
        Code.eval (fun m ↦ O (idxFn m) : ℕ →. ℕ) cg k := congrFun ihg k
    refine (congrArg₂ (· <*> ·) (congrArg (Nat.pair <$> ·) h1) h2).trans ?_
    exact (Code.eval_pair cf cg k).symm
  | comp cf cg ihf ihg =>
    funext k
    refine (Code.eval_comp _ _ k).trans ?_
    refine (congrArg₂ (· >>= ·) (congrFun ihg k) ihf).trans ?_
    exact (Code.eval_comp cf cg k).symm
  | prec cf cg ihf ihg =>
    funext p
    rw [← Nat.pair_unpair p]
    generalize p.unpair.1 = a, p.unpair.2 = n
    induction n with
    | zero =>
      exact (Code.eval_prec_zero (substOracleCode c_idx cf) (substOracleCode c_idx cg) a).trans
        ((congrFun ihf a).trans (Code.eval_prec_zero cf cg a).symm)
    | succ n ihn =>
      refine (Code.eval_prec_succ (substOracleCode c_idx cf)
        (substOracleCode c_idx cg) a n).trans ?_
      refine (congrArg₂ (· >>= ·) ihn (funext fun i ↦ congrFun ihg _)).trans ?_
      exact (Code.eval_prec_succ cf cg a n).symm
  | rfind' cf ihf =>
    funext p
    rw [← Nat.pair_unpair p]
    refine (Code.eval_rfind' (substOracleCode c_idx cf) p.unpair.1 p.unpair.2).trans ?_
    refine (congrArg (fun f : ℕ →. ℕ ↦ (Nat.rfind fun n ↦
        (fun m ↦ decide (m = 0)) <$> f (Nat.pair p.unpair.1 (n + p.unpair.2))).map
      (· + p.unpair.2)) ihf).trans ?_
    exact (Code.eval_rfind' cf p.unpair.1 p.unpair.2).symm

private theorem exists_uniform_code_on_domain (r : ℕ) {D : Set (ℕ × ℕ)}
    (hD : ComputablePred (· ∈ D)) :
    ∃ code : TauCeti.Oracle.Single.Code,
      ∀ (R : ℕ × ℕ →. ℕ), (∀ p, p ∈ D ↔ (R p).Dom) →
        ∀ w : ℕ, TauCeti.Oracle.Single.Code.eval (fun k ↦ R k.unpair : ℕ →. ℕ) code w =
          Part.some (treeColoringNat r (extendPartialRequest R) w) := by
  classical
  open TauCeti.Oracle.Single in
  have hdec : Computable (fun k : ℕ ↦ decide (k.unpair ∈ D)) :=
    ((computablePred_iff_computable_decide (p := (· ∈ D))).1 hD).comp Primrec.unpair.to_comp
  have hprep_comp : Computable (fun k : ℕ ↦
      Nat.pair (Nat.pair k (2 ^ k.unpair.1)) (cond (decide (k.unpair ∈ D)) 1 0)) := by
    have pleft : Computable (fun k : ℕ ↦ Nat.pair k (2 ^ k.unpair.1)) :=
      (Primrec₂.natPair.comp Primrec.id
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.unpair))).to_comp
    have pright : Computable (fun k : ℕ ↦ cond (decide (k.unpair ∈ D)) 1 0) :=
      Computable.cond hdec (Computable.const 1) (Computable.const 0)
    exact Primrec₂.natPair.to_comp.comp pleft pright
  obtain ⟨c_prep, hc_prep⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.1 hprep_comp)
  have hproj_prim : Primrec (fun q : ℕ ↦ q.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  obtain ⟨c_proj, hc_proj⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1 hproj_prim.to_comp)
  let c_ext : Code := Code.comp (Code.prec Code.right (Code.comp Code.oracle c_proj)) c_prep
  have hc_ext : ∀ (R : ℕ × ℕ →. ℕ), (∀ p, p ∈ D ↔ (R p).Dom) → ∀ k : ℕ,
      Code.eval (fun m ↦ R m.unpair : ℕ →. ℕ) c_ext k =
        Part.some (extendPartialRequest R k.unpair.1 k.unpair.2) := by
    intro R hdom k
    let O : ℕ →. ℕ := fun m ↦ R m.unpair
    have hprep_eval : Code.eval O c_prep k =
        Part.some (Nat.pair (Nat.pair k (2 ^ k.unpair.1)) (cond (decide (k.unpair ∈ D)) 1 0)) := by
      rw [hc_prep O]; rfl
    change Code.eval O c_ext k = _
    rw [Code.eval_comp, hprep_eval, pfun_bind_some]
    by_cases hk : k.unpair ∈ D
    · have hk_dom : (R k.unpair).Dom := (hdom k.unpair).1 hk
      have hcond : cond (decide (k.unpair ∈ D)) 1 0 = 1 := by simp [hk]
      rw [hcond, Code.eval_prec_succ, Code.eval_prec_zero, Code.eval_right, Nat.unpair_pair]
      change (Part.some (2 ^ k.unpair.1)).bind _ = _
      have hproj_eval : Code.eval O c_proj
          (Nat.pair (Nat.pair k (2 ^ k.unpair.1)) (Nat.pair 0 (2 ^ k.unpair.1))) =
          Part.some k := by
        rw [hc_proj O]; simp [Nat.unpair_pair]
      rw [Part.bind_some, Code.eval_comp, hproj_eval, pfun_bind_some, Code.eval_oracle]
      exact Part.eq_some_iff.2 (by
        simp [extendPartialRequest, hk_dom] :
          extendPartialRequest R k.unpair.1 k.unpair.2 ∈ R k.unpair)
    · have hk_ndom : ¬ (R k.unpair).Dom := fun hd ↦ hk ((hdom k.unpair).2 hd)
      have hcond : cond (decide (k.unpair ∈ D)) 1 0 = 0 := by simp [hk]
      rw [hcond, Code.eval_prec_zero, Code.eval_right, Nat.unpair_pair]
      simp [extendPartialRequest, hk_ndom]
  obtain ⟨c_nil, hc_nil⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1 (Primrec.const (Encodable.encode ([] : List ℕ))).to_comp)
  obtain ⟨c_y, hc_y⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp)
  obtain ⟨c_acc, hc_acc⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp)
  have h_snoc_prim : Primrec (fun p : ℕ ↦
      Encodable.encode ((Encodable.decode (α := List ℕ) p.unpair.1).getD [] ++ [p.unpair.2])) :=
    Primrec.encode.comp (Primrec.list_concat.comp
      (Primrec.option_getD.comp
        (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const []))
      (Primrec.snd.comp Primrec.unpair))
  obtain ⟨c_snoc, hc_snoc⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1 h_snoc_prim.to_comp)
  let c_step : Code := Code.comp c_snoc (Code.pair c_acc (Code.comp c_ext c_y))
  obtain ⟨c_pair0, hc_pair0⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1 (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id).to_comp)
  let c_seq : Code := Code.comp (Code.prec c_nil c_step) c_pair0
  have hc_seq : ∀ (R : ℕ × ℕ →. ℕ), (∀ p, p ∈ D ↔ (R p).Dom) → ∀ m : ℕ,
      Code.eval (fun k ↦ R k.unpair : ℕ →. ℕ) c_seq m =
        Part.some (Encodable.encode ((List.range m).map
          fun k ↦ extendPartialRequest R k.unpair.1 k.unpair.2)) := by
    intro R hdom m
    let O : ℕ →. ℕ := fun k ↦ R k.unpair
    have hpair0_eval : ∀ n, Code.eval O c_pair0 n = Part.some (Nat.pair 0 n) := fun n ↦ by
      rw [hc_pair0 O]; rfl
    have hlhs : ∀ n : ℕ, Code.eval O (Code.prec c_nil c_step) (Nat.pair 0 n) =
        Part.some (Encodable.encode ((List.range n).map
          fun k ↦ extendPartialRequest R k.unpair.1 k.unpair.2)) := by
      intro n
      induction n with
      | zero => rw [Code.eval_prec_zero, hc_nil O]; rfl
      | succ n ihn =>
        rw [Code.eval_prec_succ, ihn]
        change (Part.some _).bind (fun i ↦ Code.eval O c_step (Nat.pair 0 (Nat.pair n i))) = _
        rw [Part.bind_some]
        let prevEnc := Encodable.encode ((List.range n).map
          fun k ↦ extendPartialRequest R k.unpair.1 k.unpair.2)
        have hacc_eval : Code.eval O c_acc (Nat.pair 0 (Nat.pair n prevEnc)) =
            Part.some prevEnc := by
          rw [hc_acc O]; simp [Nat.unpair_pair]
        have hy_eval : Code.eval O c_y (Nat.pair 0 (Nat.pair n prevEnc)) = Part.some n := by
          rw [hc_y O]; simp [Nat.unpair_pair]
        change Code.eval O (Code.comp c_snoc (Code.pair c_acc (Code.comp c_ext c_y)))
          (Nat.pair 0 (Nat.pair n prevEnc)) = _
        rw [Code.eval_comp, Code.eval_pair, hacc_eval, Code.eval_comp, hy_eval,
          pfun_bind_some, hc_ext R hdom n]
        have hpair_step : (Nat.pair <$> Part.some prevEnc <*>
            Part.some (extendPartialRequest R n.unpair.1 n.unpair.2)) =
            Part.some (Nat.pair prevEnc (extendPartialRequest R n.unpair.1 n.unpair.2)) := by
          change Part.bind (Part.map Nat.pair (Part.some prevEnc))
            (fun y ↦ Part.some (y (extendPartialRequest R n.unpair.1 n.unpair.2))) = _
          rw [Part.map_some, Part.bind_some]
        rw [hpair_step, pfun_bind_some, hc_snoc O]
        change Part.some (Encodable.encode
          ((Encodable.decode (α := List ℕ) (Nat.pair prevEnc
            (extendPartialRequest R n.unpair.1 n.unpair.2)).unpair.1).getD [] ++
            [(Nat.pair prevEnc (extendPartialRequest R n.unpair.1 n.unpair.2)).unpair.2])) = _
        simp [prevEnc, List.range_succ]
    change Code.eval O c_seq m = _
    rw [show c_seq = Code.comp (Code.prec c_nil c_step) c_pair0 from rfl,
      Code.eval_comp, hpair0_eval m, pfun_bind_some]
    exact hlhs m
  let boundFn : ℕ → ℕ := fun w ↦
    (mu w + 2 ^ (mu w + 1) + 1) * (mu w + 2 ^ (mu w + 1) + 1)
  have hbound_prim : Primrec boundFn := by
    have psum : Primrec (fun w : ℕ ↦ mu w + 2 ^ (mu w + 1) + 1) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp primrec_mu
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp primrec_mu))) (Primrec.const 1)
    exact Primrec.nat_mul.comp psum psum
  obtain ⟨c_bound, hc_bound⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1 hbound_prim.to_comp)
  let evalFromEnc : ℕ → ℕ := fun p ↦
    let L := (Encodable.decode (α := List ℕ) p.unpair.2).getD []
    treeColoringNat r (fun n u ↦ L.getD (Nat.pair n u) 0) p.unpair.1
  have heval_comp : Computable evalFromEnc := by
    have pL : Primrec (fun q : ℕ × ℕ × ℕ ↦
        (Encodable.decode (α := List ℕ) q.1.unpair.2).getD []) :=
      Primrec.option_getD.comp
        (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
        (Primrec.const [])
    have ppair : Primrec (fun q : ℕ × ℕ × ℕ ↦ Nat.pair q.2.1 q.2.2) :=
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    have pw0 : Primrec (fun p : ℕ ↦ p.unpair.1) := Primrec.fst.comp Primrec.unpair
    exact recursiveIn_empty_iff.1 <| computableIn_treeColoringNat (ComputableIn.const r)
      ((Primrec.list_getD 0).comp pL ppair).computableIn pw0.computableIn
  obtain ⟨c_eval, hc_eval⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.1 heval_comp)
  obtain ⟨c_id, hc_id⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1 Primrec.id.to_comp)
  let code : Code := Code.comp c_eval (Code.pair c_id (Code.comp c_seq c_bound))
  refine ⟨code, fun R hdom w ↦ ?_⟩
  let O : ℕ →. ℕ := fun k ↦ R k.unpair
  change Code.eval O code w = _
  have hid_eval : Code.eval O c_id w = Part.some w := by rw [hc_id O]; rfl
  have hb_eval : Code.eval O c_bound w = Part.some (boundFn w) := by rw [hc_bound O]; rfl
  rw [show code = Code.comp c_eval (Code.pair c_id (Code.comp c_seq c_bound)) from rfl,
    Code.eval_comp, Code.eval_pair, hid_eval, Code.eval_comp, hb_eval]
  have hseq_eval : (Part.some (boundFn w) >>= Code.eval O c_seq) =
      Part.some (Encodable.encode ((List.range (boundFn w)).map
        fun k ↦ extendPartialRequest R k.unpair.1 k.unpair.2)) :=
    (pfun_bind_some _ _).trans (hc_seq R hdom (boundFn w))
  rw [hseq_eval]
  have hpair_eval :
      (Nat.pair <$> Part.some w <*> Part.some (Encodable.encode ((List.range (boundFn w)).map
        fun k ↦ extendPartialRequest R k.unpair.1 k.unpair.2))) =
        Part.some (Nat.pair w (Encodable.encode ((List.range (boundFn w)).map
          fun k ↦ extendPartialRequest R k.unpair.1 k.unpair.2))) := by
    change Part.bind (Part.map Nat.pair (Part.some w)) (fun y ↦ Part.some (y _)) = _
    rw [Part.map_some, Part.bind_some]
    rfl
  rw [hpair_eval, pfun_bind_some, hc_eval O]
  change Part.some (evalFromEnc _) = _
  congr 1
  dsimp only [evalFromEnc]
  rw [Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  by_cases hw : w = 0 ∨ r = 0
  · simp [treeColoringNat_apply, hw]
  · push Not at hw
    simp only [treeColoringNat_apply, hw, or_self, ↓reduceIte]
    have hpow2 := two_pow_succ_eq_add (mu w)
    refine (intervalPot_congr r (s := mu w) (m := mu w) (base := 2 ^ mu w)
      (by omega) fun k u hk hu ↦ ?_).symm
    have hpair_lt : Nat.pair k u < boundFn w := by
      have h1 : k + u + 1 ≤ mu w + 2 ^ (mu w + 1) + 1 := by omega
      exact lt_of_lt_of_le (nat_pair_lt_sq k u) (Nat.mul_le_mul h1 h1)
    simp [List.getD_eq_getElem?_getD, hpair_lt]

/-- Uniform single-oracle-code form of the general `r`-coloring theorem on a fixed recursive
domain `D ⊆ ℕ × ℕ`: a single oracle program `code` (independent of `R`) computes a total coloring
`c : ℕ → Fin r` for every partial request function `R` with domain `D` and values in `bitBlock`. -/
theorem lem_main_uniform {r : ℕ} (hr : 1 < r) {D : Set (ℕ × ℕ)}
    (hD : ComputablePred (· ∈ D)) :
    ∃ code : TauCeti.Oracle.Single.Code,
      ∀ (R : ℕ × ℕ →. ℕ), (∀ p, p ∈ D ↔ (R p).Dom) →
        (∀ n w y, y ∈ R (n, w) → y ∈ bitBlock n) →
        ∃ c : ℕ → Fin r,
          (∀ w, TauCeti.Oracle.Single.Code.eval (fun k ↦ R k.unpair : ℕ →. ℕ) code w =
            Part.some (c w).1) ∧
          ComputableIn {(fun k ↦ R k.unpair : ℕ →. ℕ)} c ∧
          ∀ w n y, n < lam w → y ∈ R (n, w) → (c (w + y)).1 ≡ (c w).1 + 1 [MOD r] := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨code, hcode⟩ := exists_uniform_code_on_domain r hD
  refine ⟨code, fun R hdom hR ↦ ?_⟩
  let R' := extendPartialRequest R
  let O : ℕ →. ℕ := fun k ↦ R k.unpair
  have hR' : ∀ n w, R' n w ∈ bitBlock n := extendPartialRequest_mem_bitBlock hR
  refine ⟨treeColoring r R',
    fun w ↦ (hcode R hdom w).trans (congrArg Part.some (val_treeColoring r R' w).symm),
    ?_, fun w n y hn hy ↦ ?_⟩
  · have hrec_nat : ComputableIn {O} (treeColoringNat r R') :=
      RecursiveIn.iff_nat.mpr
        ((TauCeti.Oracle.Single.Code.recursiveIn_eval O code).of_eq fun w ↦ hcode R hdom w)
    refine RecursiveIn.of_eq ((primrec_natToFinMod r).computableIn.comp hrec_nat) fun w ↦ ?_
    congr 1
    ext
    dsimp only [Function.comp_def]
    rw [val_natToFinMod, val_treeColoring,
      Nat.mod_eq_of_lt (treeColoringNat_lt (NeZero.pos r) R' w)]
  · rw [← extendPartialRequest_eq_of_mem hy]
    exact treeColoring_modEq_step hr hR' hn

/-- For any partial request function `R : ℕ × ℕ →. ℕ` with recursive domain satisfying
`y ∈ R (n, w) → y ∈ bitBlock n` and any `1 < r`, there exists a coloring `c : ℕ → Fin r`
computable in `R` such that `(c (w + y)).1 ≡ (c w).1 + 1 [MOD r]` whenever `n < lam w` and
`y ∈ R (n, w)`. -/
theorem lem_main {r : ℕ} (hr : 1 < r) (R : ℕ × ℕ →. ℕ)
    (hdom : ComputablePred fun p : ℕ × ℕ ↦ (R p).Dom)
    (hR : ∀ n w y, y ∈ R (n, w) → y ∈ bitBlock n) :
    ∃ c : ℕ → Fin r,
      ComputableIn {(fun k ↦ R k.unpair : ℕ →. ℕ)} c ∧
      ∀ w n y, n < lam w → y ∈ R (n, w) → (c (w + y)).1 ≡ (c w).1 + 1 [MOD r] := by
  obtain ⟨_, h⟩ := lem_main_uniform hr (D := {p | (R p).Dom}) hdom
  obtain ⟨c, _, hc_comp, hc_step⟩ := h R (fun _ ↦ Iff.rfl) hR
  exact ⟨c, hc_comp, hc_step⟩

/-- Uniform single-oracle-code form of the two-color separation theorem on a fixed recursive
domain `D ⊆ ℕ × ℕ`. -/
theorem lem_main0_uniform {D : Set (ℕ × ℕ)} (hD : ComputablePred (· ∈ D)) :
    ∃ code : TauCeti.Oracle.Single.Code,
      ∀ (R : ℕ × ℕ →. ℕ), (∀ p, p ∈ D ↔ (R p).Dom) →
        (∀ n w y, y ∈ R (n, w) → y ∈ bitBlock n) →
        ∃ c : ℕ → Fin 2,
          (∀ w, TauCeti.Oracle.Single.Code.eval (fun k ↦ R k.unpair : ℕ →. ℕ) code w =
            Part.some (c w).1) ∧
          ComputableIn {(fun k ↦ R k.unpair : ℕ →. ℕ)} c ∧
          ∀ w n y, n < lam w → y ∈ R (n, w) → c w ≠ c (y + w) := by
  obtain ⟨code, hcode⟩ := lem_main_uniform Nat.one_lt_two hD
  refine ⟨code, fun R hdom hR ↦ ?_⟩
  obtain ⟨c, hc_eval, hc_comp, hc_step⟩ := hcode R hdom hR
  refine ⟨c, hc_eval, hc_comp, fun w n y hn hy heq ↦ ?_⟩
  have hmod := hc_step w n y hn hy
  rw [Nat.ModEq, add_comm w y, ← heq] at hmod
  have hlt := (c w).2
  omega

/-- For any partial request function `R : ℕ × ℕ →. ℕ` with recursive domain satisfying
`y ∈ R (n, w) → y ∈ bitBlock n`, there exists a `{0, 1}`-coloring `c : ℕ → Fin 2` computable in
`R` such that `c w ≠ c (y + w)` whenever `n < lam w` and `y ∈ R (n, w)`. -/
theorem lem_main0 (R : ℕ × ℕ →. ℕ)
    (hdom : ComputablePred fun p : ℕ × ℕ ↦ (R p).Dom)
    (hR : ∀ n w y, y ∈ R (n, w) → y ∈ bitBlock n) :
    ∃ c : ℕ → Fin 2,
      ComputableIn {(fun k ↦ R k.unpair : ℕ →. ℕ)} c ∧
      ∀ w n y, n < lam w → y ∈ R (n, w) → c w ≠ c (y + w) := by
  obtain ⟨_, h⟩ := lem_main0_uniform (D := {p | (R p).Dom}) hdom
  obtain ⟨c, _, hc_comp, hc_sep⟩ := h R (fun _ ↦ Iff.rfl) hR
  exact ⟨c, hc_comp, hc_sep⟩

/-- Uniform single-oracle-code form of the `(n, lam w, mu w)`-indexed three-variable coloring
corollary on a fixed recursive subset `D ⊆ ℕ × ℕ × ℕ`. -/
theorem col_pre1_uniform {r : ℕ} (hr : 1 < r) {D : Set (ℕ × ℕ × ℕ)}
    (hD : ComputablePred (· ∈ D)) :
    ∃ code : TauCeti.Oracle.Single.Code,
      ∀ (Q : ℕ × ℕ × ℕ →. ℕ), (∀ p, p ∈ D ↔ (Q p).Dom) →
        (∀ n k s y, y ∈ Q (n, k, s) → y ∈ bitBlock n) →
        ∃ c : ℕ → Fin r,
          (∀ w, TauCeti.Oracle.Single.Code.eval
            (fun m ↦ Q (m.unpair.1, m.unpair.2.unpair.1, m.unpair.2.unpair.2) : ℕ →. ℕ)
              code w = Part.some (c w).1) ∧
          ComputableIn
            {(fun m ↦ Q (m.unpair.1, m.unpair.2.unpair.1, m.unpair.2.unpair.2) : ℕ →. ℕ)} c ∧
          ∀ w n y, n < lam w → y ∈ Q (n, lam w, mu w) →
            (c (w + y)).1 ≡ (c w).1 + 1 [MOD r] := by
  classical
  have : NeZero r := ⟨by omega⟩
  open TauCeti.Oracle.Single in
  have htrans_prim : Primrec (fun p : ℕ × ℕ ↦ (p.1, lam p.2, mu p.2)) :=
    Primrec.fst.pair ((primrec_lam.comp Primrec.snd).pair (primrec_mu.comp Primrec.snd))
  let D₂ : Set (ℕ × ℕ) := {p | (p.1, lam p.2, mu p.2) ∈ D}
  have hD₂ : ComputablePred (· ∈ D₂) := by
    rw [computablePred_iff_computable_decide]
    exact ((computablePred_iff_computable_decide (p := (· ∈ D))).1 hD).comp htrans_prim.to_comp
  obtain ⟨code₂, hcode₂⟩ := lem_main_uniform hr hD₂
  let idxFn : ℕ → ℕ := fun k ↦ Nat.pair k.unpair.1 (Nat.pair (lam k.unpair.2) (mu k.unpair.2))
  have hidx_prim : Primrec idxFn :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec₂.natPair.comp (primrec_lam.comp (Primrec.snd.comp Primrec.unpair))
        (primrec_mu.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨c_idx, hc_idx⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.1 hidx_prim.to_comp)
  have hc_idx' : ∀ O, Code.eval O c_idx = fun k ↦ Part.some (idxFn k) := fun O ↦ by
    rw [hc_idx O]; rfl
  refine ⟨substOracleCode c_idx code₂, fun Q hdomQ hQ ↦ ?_⟩
  let R : ℕ × ℕ →. ℕ := fun p ↦ Q (p.1, lam p.2, mu p.2)
  have hdomR : ∀ p, p ∈ D₂ ↔ (R p).Dom := fun p ↦ hdomQ (p.1, lam p.2, mu p.2)
  have hR_blk : ∀ n w y, y ∈ R (n, w) → y ∈ bitBlock n := fun n w y hy ↦ hQ n (lam w) (mu w) y hy
  obtain ⟨c, hc_eval, _, hc_step⟩ := hcode₂ R hdomR hR_blk
  let O_Q : ℕ →. ℕ := fun m ↦ Q (m.unpair.1, m.unpair.2.unpair.1, m.unpair.2.unpair.2)
  have hevalQ : ∀ w, Code.eval O_Q (substOracleCode c_idx code₂) w = Part.some (c w).1 := by
    intro w
    rw [eval_substOracleCode hc_idx' code₂ O_Q]
    simpa [O_Q, R, idxFn] using hc_eval w
  have hcompQ : ComputableIn {O_Q} c := by
    have hnat : ComputableIn {O_Q} (fun w ↦ (c w).1) :=
      RecursiveIn.iff_nat.mpr
        ((Code.recursiveIn_eval O_Q (substOracleCode c_idx code₂)).of_eq hevalQ)
    refine RecursiveIn.of_eq ((primrec_natToFinMod r).computableIn.comp hnat) fun w ↦ ?_
    congr 1
    ext
    dsimp only [Function.comp_def]
    rw [val_natToFinMod, Nat.mod_eq_of_lt (c w).2]
  exact ⟨c, hevalQ, hcompQ, hc_step⟩

/-- For any partial function `Q : ℕ × ℕ × ℕ →. ℕ` with recursive domain satisfying
`y ∈ Q (n, k, s) → y ∈ bitBlock n` and any `1 < r`, there exists a coloring `c : ℕ → Fin r`
computable in `Q` such that `(c (w + y)).1 ≡ (c w).1 + 1 [MOD r]` whenever `n < lam w` and
`y ∈ Q (n, lam w, mu w)`. -/
theorem col_pre1 {r : ℕ} (hr : 1 < r) (Q : ℕ × ℕ × ℕ →. ℕ)
    (hdom : ComputablePred fun p : ℕ × ℕ × ℕ ↦ (Q p).Dom)
    (hQ : ∀ n k s y, y ∈ Q (n, k, s) → y ∈ bitBlock n) :
    ∃ c : ℕ → Fin r,
      ComputableIn
        {(fun m ↦ Q (m.unpair.1, m.unpair.2.unpair.1, m.unpair.2.unpair.2) : ℕ →. ℕ)} c ∧
      ∀ w n y, n < lam w → y ∈ Q (n, lam w, mu w) →
        (c (w + y)).1 ≡ (c w).1 + 1 [MOD r] := by
  obtain ⟨_, h⟩ := col_pre1_uniform hr (D := {p | (Q p).Dom}) hdom
  obtain ⟨c, _, hc_comp, hc_step⟩ := h Q (fun _ ↦ Iff.rfl) hQ
  exact ⟨c, hc_comp, hc_step⟩

/-- Total-function specialization of `col_pre1`: for any total computable `Q : ℕ → ℕ → ℕ → ℕ`
satisfying `Q n k s ∈ bitBlock n` and any `1 < r`, `treeColoring r (fun n w ↦ Q n (lam w) (mu w))`
is total computable and satisfies `(c (w + Q n (lam w) (mu w))).1 ≡ (c w).1 + 1 [MOD r]` for all
`n < lam w`. -/
theorem col_pre1_total {r : ℕ} (hr : 1 < r) {Q : ℕ → ℕ → ℕ → ℕ}
    (hQ_comp : Computable (fun p : ℕ × ℕ × ℕ ↦ Q p.1 p.2.1 p.2.2))
    (hQ_blk : ∀ n k s, Q n k s ∈ bitBlock n) :
    ∃ c : ℕ → Fin r,
      Computable c ∧
      ∀ w n, n < lam w →
        (c (w + Q n (lam w) (mu w))).1 ≡ (c w).1 + 1 [MOD r] := by
  have : NeZero r := ⟨by omega⟩
  let R : ℕ → ℕ → ℕ := fun n w ↦ Q n (lam w) (mu w)
  have hR_comp : Computable₂ R := by
    have htrans : Primrec (fun p : ℕ × ℕ ↦ (p.1, lam p.2, mu p.2)) :=
      Primrec.fst.pair ((primrec_lam.comp Primrec.snd).pair (primrec_mu.comp Primrec.snd))
    exact hQ_comp.comp htrans.to_comp
  refine ⟨treeColoring r R, computable_treeColoring hR_comp, fun w n hn ↦ ?_⟩
  exact treeColoring_modEq_step hr (fun n' w' ↦ hQ_blk n' (lam w') (mu w')) hn

end Papers.arxiv_2206_06859
