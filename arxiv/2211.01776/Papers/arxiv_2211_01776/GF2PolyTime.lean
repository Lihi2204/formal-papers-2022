module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2211_01776.GF2LinearAlgebra
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Certificates for `𝔽₂` Linear Algebra

Proves `ComputableInPolyTime` on `CslibFrontier` multi-tape Turing machines for the Zassenhaus
subspace intersection, affine coset intersection, and coordinate-hyperplane restriction routines
defined in `Papers.arxiv_2211_01776.GF2LinearAlgebra`.

## Main definitions

* `Papers.arxiv_2211_01776.encZState`: encoding for Zassenhaus echelon state `(pivU, pivC)`.

## Main results

* `Papers.arxiv_2211_01776.computableInPolyTime_zassenhausReduce`
* `Papers.arxiv_2211_01776.computableInPolyTime_gf2InterBasis`
* `Papers.arxiv_2211_01776.computableInPolyTime_gf2AffineInter`
* `Papers.arxiv_2211_01776.computableInPolyTime_gf2RestrictZero`
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-- Encoding for Zassenhaus echelon reduction state `(pivU, pivC)`. -/
abbrev encZState :
    (List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool)) ↪ List Bool :=
  encPair (encList (encPair encUnary (encPair encBits encBits)))
    (encList (encPair encUnary encBits))

/-- Polynomial-time lookup `u.getD i false` in a raw bit string at a unary index. -/
theorem computableInPolyTime_bitsGetD {α : Type} {enc : α ↪ List Bool}
    {u : α → List Bool} {i : α → ℕ}
    (hu : ComputableInPolyTime u enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => (u a).getD (i a) false) enc encBool := by
  have h := optionGetDWithInput (bitsGetElem? hu hi) (const false)
  convert h using 1
  funext a
  exact List.getD_eq_getElem?_getD ..

/-- Polynomial-time fixed-width XOR `gf2Xor`. -/
theorem computableInPolyTime_gf2Xor {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u v : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => gf2Xor (n a) (u a) (v a)) enc encBits := by
  have heq : (fun a => BitString.listXor (n a) [u a, v a]) =
      (fun a => gf2Xor (n a) (u a) (v a)) := funext fun a => (gf2Xor_eq_listXor ..).symm
  exact heq ▸ bitsXorWithInput hn (cons' hu (cons' hv (const [])))

private theorem computableInPolyTime_gf2FirstOne :
    ComputableInPolyTime (fun p : ℕ × List Bool => gf2FirstOne p.1 p.2)
      (encPair encUnary encBits) (encOption encUnary) := by
  have hrange : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1)
      (encPair encUnary encBits) (encList encUnary) := by fun_prop
  have htest : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encUnary encBits) encUnary) encBool :=
    computableInPolyTime_bitsGetD (fst _ _).snd' (snd _ _)
  have heq : (fun p : ℕ × List Bool => (List.range p.1).find? fun i => p.2.getD i false) =
      (fun p => gf2FirstOne p.1 p.2) := funext fun p => (gf2FirstOne_eq_find? p.1 p.2).symm
  exact heq ▸ findWithInput hrange htest

private theorem computableInPolyTime_gf2ReduceVec :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List Bool)) × List Bool => gf2ReduceVec q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList (encPair encUnary encBits))) encBits) encBits := by
  let encA := encPair encUnary encBits
  let encIn := encPair (encPair encUnary (encList encA)) encBits
  have hpar : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List Bool)) × List Bool => q.1.1)
      encIn encUnary := (fst _ _).fst'
  have hlist : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List Bool)) × List Bool => q.1.2)
      encIn (encList encA) := (fst _ _).snd'
  have hinit : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List Bool)) × List Bool => q.2)
      encIn encBits := snd _ _
  let stepFn : ℕ → List Bool → ℕ × List Bool → List Bool :=
    fun n acc entry => if acc.getD entry.1 false then gf2Xor n acc entry.2 else acc
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × List Bool) => stepFn p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encA) encBits := by
    have hn := (fst (encPair encUnary encBits) encA).fst'
    have hacc := (fst (encPair encUnary encBits) encA).snd'
    have hidx := (snd (encPair encUnary encBits) encA).fst'
    have hrow := (snd (encPair encUnary encBits) encA).snd'
    exact ite' (computableInPolyTime_bitsGetD hacc hidx)
      (computableInPolyTime_gf2Xor hn hacc hrow) hacc
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List Bool)) × List Bool => q.1.2.foldl (stepFn q.1.1) q.2)
      encIn encBits := by
    refine foldlWith (encA := encA) (step := stepFn) hpar hlist hinit hstep
      (B := fun q => q.2.length + q.1.1) ?_ ?_
    · have hlen1 : PolyBounded (fun q => (encIn q).length) (fun q => q.2.length) := by
        simpa only [encBits_apply] using hinit.polyBounded_length
      have hlen2 : PolyBounded (fun q => (encIn q).length) (fun q => q.1.1) := by
        simpa only [encUnary_apply, List.length_replicate] using hpar.polyBounded_length
      exact hlen1.add hlen2
    · intro q i _
      simp only [encBits_apply]
      suffices h : ∀ (l : List (ℕ × List Bool)) (acc : List Bool),
          acc.length ≤ q.2.length + q.1.1 →
          (l.foldl (stepFn q.1.1) acc).length ≤ q.2.length + q.1.1 from
        h (q.1.2.take i) q.2 (by omega)
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons e es ih =>
        intro acc hacc
        simp only [List.foldl_cons, stepFn]
        split_ifs
        · exact ih _ (by rw [length_gf2Xor]; omega)
        · exact ih _ hacc
  have heq : (fun q : (ℕ × List (ℕ × List Bool)) × List Bool => q.1.2.foldl (stepFn q.1.1) q.2) =
      (fun q => gf2ReduceVec q.1.1 q.1.2 q.2) :=
    funext fun q => (gf2ReduceVec_eq_foldl q.1.1 q.1.2 q.2).symm
  exact heq ▸ hfold

private theorem computableInPolyTime_gf2ReducePair :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (List Bool × List Bool))) × (List Bool × List Bool) =>
        gf2ReducePair q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList (encPair encUnary (encPair encBits encBits))))
        (encPair encBits encBits))
      (encPair encBits encBits) := by
  let encB := encPair encBits encBits
  let encA := encPair encUnary encB
  let encP := encPair encUnary (encList encA)
  let encIn := encPair encP encB
  have hpar : ComputableInPolyTime (fun q : (ℕ × _) × (List Bool × List Bool) => q.1.1)
      encIn encUnary := (fst _ _).fst'
  have hlist : ComputableInPolyTime (fun q : (ℕ × _) × (List Bool × List Bool) => q.1.2)
      encIn (encList encA) := (fst _ _).snd'
  have hinit : ComputableInPolyTime (fun q : (ℕ × _) × (List Bool × List Bool) => q.2)
      encIn encB := snd _ _
  let stepFn : ℕ → (List Bool × List Bool) → (ℕ × (List Bool × List Bool)) →
      (List Bool × List Bool) :=
    fun n acc entry =>
      if acc.1.getD entry.1 false then
        (gf2Xor n acc.1 entry.2.1, gf2Xor n acc.2 entry.2.2)
      else acc
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List Bool)) × (ℕ × (List Bool × List Bool)) =>
        stepFn p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encB) encA) encB := by
    have hn := (fst (encPair encUnary encB) encA).fst'
    have hacc := (fst (encPair encUnary encB) encA).snd'
    have hidx := (snd (encPair encUnary encB) encA).fst'
    have hrow := (snd (encPair encUnary encB) encA).snd'
    exact ite' (computableInPolyTime_bitsGetD hacc.fst' hidx)
      ((computableInPolyTime_gf2Xor hn hacc.fst' hrow.fst').prod
        (computableInPolyTime_gf2Xor hn hacc.snd' hrow.snd'))
      hacc
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (List Bool × List Bool))) × (List Bool × List Bool) =>
        q.1.2.foldl (stepFn q.1.1) q.2)
      encIn encB := by
    refine foldlWith (encA := encA) (step := stepFn) hpar hlist hinit hstep
      (B := fun q => 2 * (q.2.1.length + q.1.1) + 1 + (q.2.2.length + q.1.1)) ?_ ?_
    · have h1 : PolyBounded (fun q => (encIn q).length) (fun q => q.2.1.length) := by
        simpa only [encBits_apply] using hinit.fst'.polyBounded_length
      have h2 : PolyBounded (fun q => (encIn q).length) (fun q => q.2.2.length) := by
        simpa only [encBits_apply] using hinit.snd'.polyBounded_length
      have h3 : PolyBounded (fun q => (encIn q).length) (fun q => q.1.1) := by
        simpa only [encUnary_apply, List.length_replicate] using hpar.polyBounded_length
      exact (((PolyBounded.const 2).mul (h1.add h3)).add (.const 1)).add (h2.add h3)
    · intro q i _
      suffices h : ∀ (l : List (ℕ × (List Bool × List Bool))) (acc : List Bool × List Bool),
          acc.1.length ≤ q.2.1.length + q.1.1 → acc.2.length ≤ q.2.2.length + q.1.1 →
          (encB (l.foldl (stepFn q.1.1) acc)).length ≤
            2 * (q.2.1.length + q.1.1) + 1 + (q.2.2.length + q.1.1) from
        h (q.1.2.take i) q.2 (by omega) (by omega)
      intro l
      induction l with
      | nil =>
        intro acc h1 h2
        simp only [List.foldl_nil, encB, length_encPair, encBits_apply]
        omega
      | cons e es ih =>
        intro acc h1 h2
        simp only [List.foldl_cons, stepFn]
        split_ifs
        · exact ih _ (by rw [length_gf2Xor]; omega) (by rw [length_gf2Xor]; omega)
        · exact ih _ h1 h2
  have heq : (fun q : (ℕ × List (ℕ × (List Bool × List Bool))) × (List Bool × List Bool) =>
      q.1.2.foldl (stepFn q.1.1) q.2) =
      (fun q => gf2ReducePair q.1.1 q.1.2 q.2) :=
    funext fun q => (gf2ReducePair_eq_foldl q.1.1 q.1.2 q.2).symm
  exact heq ▸ hfold

/-- Composition of `ComputableInPolyTime` avoiding kernel `whnf` unfolding of `Function.comp`. -/
private theorem polyComp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β} {h : α → γ}
    (hf : ComputableInPolyTime f encB encC) (hg : ComputableInPolyTime g encA encB)
    (heq : ∀ x, f (g x) = h x) : ComputableInPolyTime h encA encC :=
  (funext heq) ▸ hf.comp hg

private theorem computableInPolyTime_zassenhausStep :
    ComputableInPolyTime
      (fun p : (ℕ × (List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool))) ×
          (List Bool × List Bool) => zassenhausStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encZState) (encPair encBits encBits)) encZState := by
  let encSt := encPair encUnary encZState
  let encUC := encPair encBits encBits
  let encTop := encPair encSt encUC
  have hn : ComputableInPolyTime (fun p : (ℕ × _) × _ => p.1.1) encTop encUnary := (fst _ _).fst'
  have hst : ComputableInPolyTime (fun p : (ℕ × _) × _ => p.1.2) encTop encZState := (fst _ _).snd'
  have hst1 : ComputableInPolyTime (fun p : (ℕ × _) × _ => p.1.2.1) encTop
      (encList (encPair encUnary (encPair encBits encBits))) := hst.fst'
  have hst2 : ComputableInPolyTime (fun p : (ℕ × _) × _ => p.1.2.2) encTop
      (encList (encPair encUnary encBits)) := hst.snd'
  have huc : ComputableInPolyTime (fun p : (ℕ × _) × _ => p.2) encTop encUC := snd _ _
  have hzero : ComputableInPolyTime (fun p : (ℕ × _) × _ => List.replicate p.1.1 false)
      encTop encBits := polyComp (bitsReplicate false) hn fun _ => rfl
  have hnorm : ComputableInPolyTime
      (fun p : (ℕ × _) × _ => (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2)) encTop encUC :=
    (computableInPolyTime_gf2Xor hn huc.fst' hzero).prod
      (computableInPolyTime_gf2Xor hn huc.snd' hzero)
  have hred : ComputableInPolyTime
      (fun p : (ℕ × _) × _ =>
        gf2ReducePair p.1.1 p.1.2.1 (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2))
      encTop encUC :=
    polyComp computableInPolyTime_gf2ReducePair ((hn.prod hst1).prod hnorm) fun _ => rfl
  have hfirst1 : ComputableInPolyTime
      (fun p : (ℕ × _) × _ =>
        gf2FirstOne p.1.1
          (gf2ReducePair p.1.1 p.1.2.1 (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2)).1)
      encTop (encOption encUnary) :=
    polyComp computableInPolyTime_gf2FirstOne (hn.prod hred.fst') fun _ => rfl
  have hc' : ComputableInPolyTime
      (fun p : (ℕ × _) × _ =>
        gf2ReduceVec p.1.1 p.1.2.2
          (gf2ReducePair p.1.1 p.1.2.1 (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2)).2)
      encTop encBits :=
    polyComp computableInPolyTime_gf2ReduceVec ((hn.prod hst2).prod hred.snd') fun _ => rfl
  have hfirst2 : ComputableInPolyTime
      (fun p : (ℕ × _) × _ =>
        gf2FirstOne p.1.1
          (gf2ReduceVec p.1.1 p.1.2.2
            (gf2ReducePair p.1.1 p.1.2.1 (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2)).2))
      encTop (encOption encUnary) :=
    polyComp computableInPolyTime_gf2FirstOne (hn.prod hc') fun _ => rfl
  have hfallback : ComputableInPolyTime
      (fun p : (ℕ × _) × _ =>
        let red := gf2ReducePair p.1.1 p.1.2.1 (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2)
        let c' := gf2ReduceVec p.1.1 p.1.2.2 red.2;
        (gf2FirstOne p.1.1 c').elim p.1.2 fun q => (p.1.2.1, p.1.2.2 ++ [(q, c')]))
      encTop encZState := by
    refine optionElimWithInput hfirst2 hst ?_
    have hst1' := polyComp hst1 (fst encTop encUnary) fun _ => rfl
    have hst2' := polyComp hst2 (fst encTop encUnary) fun _ => rfl
    have hc'' := polyComp hc' (fst encTop encUnary) fun _ => rfl
    have hq := snd encTop encUnary
    exact hst1'.prod (listAppend' hst2' (cons' (hq.prod hc'') (const [])))
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × _) × _) × ℕ =>
        (q.1.1.2.1 ++ [(q.2, gf2ReducePair q.1.1.1 q.1.1.2.1
          (gf2Norm q.1.1.1 q.1.2.1, gf2Norm q.1.1.1 q.1.2.2))], q.1.1.2.2))
      (encPair encTop encUnary) encZState := by
    have hst1' := polyComp hst1 (fst encTop encUnary) fun _ => rfl
    have hst2' := polyComp hst2 (fst encTop encUnary) fun _ => rfl
    have hred' := polyComp hred (fst encTop encUnary) fun _ => rfl
    have hp := snd encTop encUnary
    exact (listAppend' hst1' (cons' (hp.prod hred') (const []))).prod hst2'
  have hstep := optionElimWithInput (body := fun p q =>
      (p.1.2.1 ++ [(q, gf2ReducePair p.1.1 p.1.2.1 (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2))],
        p.1.2.2))
    hfirst1 hfallback hbody
  have heq : (fun p : (ℕ × (List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool))) ×
      (List Bool × List Bool) =>
      (gf2FirstOne p.1.1 (gf2ReducePair p.1.1 p.1.2.1
        (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2)).1).elim
        (let red := gf2ReducePair p.1.1 p.1.2.1 (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2)
         let c' := gf2ReduceVec p.1.1 p.1.2.2 red.2
         (gf2FirstOne p.1.1 c').elim p.1.2 fun q => (p.1.2.1, p.1.2.2 ++ [(q, c')]))
        fun q => (p.1.2.1 ++ [(q, gf2ReducePair p.1.1 p.1.2.1
          (gf2Norm p.1.1 p.2.1, gf2Norm p.1.1 p.2.2))], p.1.2.2)) =
      (fun p => zassenhausStep p.1.1 p.1.2 p.2) := by
    funext p
    rfl
  exact heq ▸ hstep

/-- Length bound on `encZState st` when `ZassenhausInv` holds. -/
private theorem length_encZState_le_of_inv {n : ℕ}
    {Z : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    {consumed : List (List Bool × List Bool)}
    {st : List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool)}
    (hinv : ZassenhausInv n Z consumed st) :
    (encZState st).length ≤ 2 * (n * (2 * (6 * n + 4) + 1)) + 1 + n * (2 * (4 * n + 2) + 1) := by
  obtain ⟨hechU, hechC, hlenC, _, _, _⟩ := hinv
  have hlen1 : st.1.length ≤ n := by
    simpa using isEchelon_length_le hechU
  have hlen2 : st.2.length ≤ n := isEchelon_length_le hechC
  have hb1 : (encList (encPair encUnary (encPair encBits encBits)) st.1).length ≤
      n * (2 * (6 * n + 4) + 1) := by
    have hitem : ∀ e ∈ st.1,
        (encPair encUnary (encPair encBits encBits) e).length ≤ 6 * n + 4 := by
      intro e he
      have hp := isEchelon_mem_props hechU (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hc := hlenC e he
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
        hp.1, hc]
      omega
    exact (length_encList_le _ st.1 hitem).trans (Nat.mul_le_mul_right _ hlen1)
  have hb2 : (encList (encPair encUnary encBits) st.2).length ≤ n * (2 * (4 * n + 2) + 1) := by
    have hitem : ∀ e ∈ st.2, (encPair encUnary encBits e).length ≤ 4 * n + 2 := by
      intro e he
      have hp := isEchelon_mem_props hechC e he
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply, hp.1]
      omega
    exact (length_encList_le _ st.2 hitem).trans (Nat.mul_le_mul_right _ hlen2)
  change (encPair (encList (encPair encUnary (encPair encBits encBits)))
    (encList (encPair encUnary encBits)) st).length ≤ _
  rw [length_encPair]
  omega

/-- `zassenhausReduce` is computable in polynomial time. -/
theorem computableInPolyTime_zassenhausReduce :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool × List Bool) => zassenhausReduce p.1 p.2)
      (encPair encUnary (encList (encPair encBits encBits))) encZState := by
  let encIn := encPair encUnary (encList (encPair encBits encBits))
  have hpar : ComputableInPolyTime (fun p : ℕ × List (List Bool × List Bool) => p.1)
      encIn encUnary := fst _ _
  have hlist : ComputableInPolyTime (fun p : ℕ × List (List Bool × List Bool) => p.2)
      encIn (encList (encPair encBits encBits)) := snd _ _
  have hinit : ComputableInPolyTime
      (fun _ : ℕ × List (List Bool × List Bool) =>
        (([] : List (ℕ × (List Bool × List Bool))), ([] : List (ℕ × List Bool))))
      encIn encZState := const ([], [])
  refine (foldlWith_spec hpar hlist hinit computableInPolyTime_zassenhausStep
    (fun p consumed st => ZassenhausInv p.1 ⊤ consumed st)
    (fun _ => ⟨trivial, trivial, nofun, nofun, nofun, nofun⟩)
    (fun p consumed st uc _ hinv =>
      zassenhausStep_preserves p.1 ⊤ consumed st uc hinv (Submodule.mem_top))
    (size := fun p =>
      2 * (p.1 * (2 * (6 * p.1 + 4) + 1)) + 1 + p.1 * (2 * (4 * p.1 + 2) + 1)) ?_
    (fun p _ _ _ hinv => length_encZState_le_of_inv hinv)).1
  have hn : PolyBounded (fun p => (encIn p).length) (fun p : ℕ × _ => p.1) := by
    simpa only [encUnary_apply, List.length_replicate] using hpar.polyBounded_length
  have hA : PolyBounded (fun p => (encIn p).length) (fun p => 6 * p.1 + 4) :=
    ((PolyBounded.const 6).mul hn).add (.const 4)
  have hB : PolyBounded (fun p => (encIn p).length) (fun p => 4 * p.1 + 2) :=
    ((PolyBounded.const 4).mul hn).add (.const 2)
  have h1 := ((PolyBounded.const 2).mul
    (hn.mul (((PolyBounded.const 2).mul hA).add (.const 1)))).add (.const 1)
  exact h1.add (hn.mul (((PolyBounded.const 2).mul hB).add (.const 1)))

/-- `zassenhausPairs` is computable in polynomial time. -/
theorem computableInPolyTime_zassenhausPairs :
    ComputableInPolyTime
      (fun p : ℕ × (List (List Bool) × List (List Bool)) => zassenhausPairs p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) (encList encBits)))
      (encList (encPair encBits encBits)) := by
  let encIn := encPair encUnary (encPair (encList encBits) (encList encBits))
  have hn : ComputableInPolyTime (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.1)
      encIn encUnary := fst _ _
  have hb1 : ComputableInPolyTime (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.2.1)
      encIn (encList encBits) := (snd _ _).fst'
  have hb2 : ComputableInPolyTime (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.2.2)
      encIn (encList encBits) := (snd _ _).snd'
  have hmap1 : ComputableInPolyTime
      (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.2.1.map fun v => (v, v))
      encIn (encList (encPair encBits encBits)) :=
    (map (id'.prod id')).comp hb1
  have hzero : ComputableInPolyTime
      (fun p : ℕ × (List (List Bool) × List (List Bool)) => List.replicate p.1 false)
      encIn encBits := (bitsReplicate false).comp hn
  have hmap2 : ComputableInPolyTime
      (fun p : ℕ × (List (List Bool) × List (List Bool)) =>
        p.2.2.map fun w => (w, List.replicate p.1 false))
      encIn (encList (encPair encBits encBits)) :=
    mapWith ((snd encBits encBits).prod (fst encBits encBits)) hzero hb2
  exact listAppend' hmap1 hmap2

/-- **Polynomial-time Zassenhaus subspace intersection**: `gf2InterBasis` is computable in
polynomial time. -/
theorem computableInPolyTime_gf2InterBasis :
    ComputableInPolyTime
      (fun p : ℕ × (List (List Bool) × List (List Bool)) => gf2InterBasis p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) (encList encBits)))
      (encList encBits) := by
  let encIn := encPair encUnary (encPair (encList encBits) (encList encBits))
  have hn : ComputableInPolyTime (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.1)
      encIn encUnary := fst _ _
  have hred := computableInPolyTime_zassenhausReduce.comp
    (hn.prod computableInPolyTime_zassenhausPairs)
  exact (map (snd encUnary encBits)).comp hred.snd'

/-- **Polynomial-time affine coset intersection**: `gf2AffineInter` is computable in polynomial
time. -/
theorem computableInPolyTime_gf2AffineInter :
    ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List (List Bool))) × (List Bool × List (List Bool)) =>
        gf2AffineInter p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encPair encBits (encList encBits)))
        (encPair encBits (encList encBits)))
      (encOption encBits) := by
  let encL := encPair encUnary (encPair encBits (encList encBits))
  let encR := encPair encBits (encList encBits)
  let encIn := encPair encL encR
  have hn := (fst encL encR).fst'
  have hs1 := (fst encL encR).snd'.fst'
  have hb1 := (fst encL encR).snd'.snd'
  have hs2 := (snd encL encR).fst'
  have hb2 := (snd encL encR).snd'
  have hpairs : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List (List Bool))) × (List Bool × List (List Bool)) =>
        zassenhausPairs p.1.1 p.1.2.2 p.2.2)
      encIn (encList (encPair encBits encBits)) :=
    polyComp computableInPolyTime_zassenhausPairs (hn.prod (hb1.prod hb2)) fun _ => rfl
  have hpivU : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List (List Bool))) × (List Bool × List (List Bool)) =>
        (zassenhausReduce p.1.1 (zassenhausPairs p.1.1 p.1.2.2 p.2.2)).1)
      encIn (encList (encPair encUnary (encPair encBits encBits))) :=
    (polyComp computableInPolyTime_zassenhausReduce (hn.prod hpairs) fun _ => rfl).fst'
  have hzero : ComputableInPolyTime (fun p : (ℕ × _) × _ => List.replicate p.1.1 false)
      encIn encBits := polyComp (bitsReplicate false) hn fun _ => rfl
  have hred : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List (List Bool))) × (List Bool × List (List Bool)) =>
        gf2ReducePair p.1.1
          (zassenhausReduce p.1.1 (zassenhausPairs p.1.1 p.1.2.2 p.2.2)).1
          (gf2Xor p.1.1 p.1.2.1 p.2.1, List.replicate p.1.1 false))
      encIn (encPair encBits encBits) :=
    polyComp computableInPolyTime_gf2ReducePair
      ((hn.prod hpivU).prod ((computableInPolyTime_gf2Xor hn hs1 hs2).prod hzero)) fun _ => rfl
  have hfirst : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List (List Bool))) × (List Bool × List (List Bool)) =>
        gf2FirstOne p.1.1
          (gf2ReducePair p.1.1
            (zassenhausReduce p.1.1 (zassenhausPairs p.1.1 p.1.2.2 p.2.2)).1
            (gf2Xor p.1.1 p.1.2.1 p.2.1, List.replicate p.1.1 false)).1)
      encIn (encOption encUnary) :=
    polyComp computableInPolyTime_gf2FirstOne (hn.prod hred.fst') fun _ => rfl
  have hsome : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List (List Bool))) × (List Bool × List (List Bool)) =>
        some (gf2Xor p.1.1 p.1.2.1
          (gf2ReducePair p.1.1
            (zassenhausReduce p.1.1 (zassenhausPairs p.1.1 p.1.2.2 p.2.2)).1
            (gf2Xor p.1.1 p.1.2.1 p.2.1, List.replicate p.1.1 false)).2))
      encIn (encOption encBits) :=
    polyComp (optionSome encBits) (computableInPolyTime_gf2Xor hn hs1 hred.snd') fun _ => rfl
  have hres := optionElimWithInput (body := fun _ _ => (none : Option (List Bool))) hfirst hsome
    (const none)
  have heq : (fun p : (ℕ × (List Bool × List (List Bool))) × (List Bool × List (List Bool)) =>
      (gf2FirstOne p.1.1
        (gf2ReducePair p.1.1 (zassenhausReduce p.1.1 (zassenhausPairs p.1.1 p.1.2.2 p.2.2)).1
          (gf2Xor p.1.1 p.1.2.1 p.2.1, List.replicate p.1.1 false)).1).elim
        (some (gf2Xor p.1.1 p.1.2.1
          (gf2ReducePair p.1.1 (zassenhausReduce p.1.1 (zassenhausPairs p.1.1 p.1.2.2 p.2.2)).1
            (gf2Xor p.1.1 p.1.2.1 p.2.1, List.replicate p.1.1 false)).2))
        (fun _ => none)) =
      (fun p => gf2AffineInter p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
    funext p
    rfl
  exact heq ▸ hres

/-- **Polynomial-time hyperplane restriction**: `gf2RestrictZero` is computable in polynomial
time. -/
theorem computableInPolyTime_gf2RestrictZero :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => gf2RestrictZero p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encBits))
      (encList encBits) := by
  let encIn := encPair (encPair encUnary encUnary) (encList encBits)
  have hn := (fst (encPair encUnary encUnary) (encList encBits)).fst'
  have hi := (fst (encPair encUnary encUnary) (encList encBits)).snd'
  have hb := snd (encPair encUnary encUnary) (encList encBits)
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => List.range p.1.1)
      encIn (encList encUnary) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => (List.range p.1.1).filter (fun j => j != p.1.2))
      encIn (encList encUnary) := by
    have htest : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ => q.2 != q.1.1.2)
        (encPair encIn encUnary) encBool := by
      have heq := unary_beq (snd encIn encUnary) (hi.comp (fst encIn encUnary))
      exact bool_not.comp heq
    exact filterWithInput hrange htest
  have hbasis : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) =>
        ((List.range p.1.1).filter (fun j => j != p.1.2)).map (BitString.listSingle p.1.1))
      encIn (encList encBits) :=
    mapWith bitsSingle hn hfilt
  have hres := computableInPolyTime_gf2InterBasis.comp (hn.prod (hb.prod hbasis))
  have heq : ((fun p : ℕ × (List (List Bool) × List (List Bool)) => gf2InterBasis p.1 p.2.1 p.2.2) ∘
      fun p : (ℕ × ℕ) × List (List Bool) =>
        (p.1.1, p.2, ((List.range p.1.1).filter (fun j => j != p.1.2)).map
          (BitString.listSingle p.1.1))) =
      (fun p => gf2RestrictZero p.1.1 p.1.2 p.2) := by
    funext p
    rfl
  exact heq ▸ hres

end Papers.arxiv_2211_01776
