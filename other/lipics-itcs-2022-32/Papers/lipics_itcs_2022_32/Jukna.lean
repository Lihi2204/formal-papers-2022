module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bund, Christoph Lenzen, and Moti
   Medina, "Small Hazard-Free Transducers", lipics-itcs-2022-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_itcs_2022_32.Circuits
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hazard-Free Circuit Synthesis in `O(2^n / n)` Size and `O(n)` Depth (Theorem 19)

This module proves Theorem 19 (Jukna's hazard-free Lupanov/Shannon upper bound) of Bund, Lenzen,
and Medina ("Small Hazard-Free Transducers", LIPIcs ITCS 2022,
DOI: 10.4230/LIPIcs.ITCS.2022.32): every Boolean function `f : B^n → B` (`n ≥ 1`) is computed by
a hazard-free De Morgan circuit of size `O(2^n / n)` (explicitly `≤ 48 * 2^n / n`) and depth
`O(n)` (explicitly `≤ 3 * n + 1 ≤ 4 * n`).

The construction uses:
1. A bottom universal hazard-free DAG `univHazardFreeDag m` simultaneously computing `g_u` for
   all `2^(2^m)` Boolean functions `g : B^m → B`, built inductively via `mux1Circuit` in size
   `≤ 12 * 2^(2^m)` and depth `≤ 3 * m + 1`.
2. A top hazard-free binary multiplexer tree `mux1BitCircuit (n - m)` selecting among the `2^(n-m)`
   residual functions on the first `m` variables, wired directly into `univHazardFreeDag m`.
3. Choosing `m = 0` for `n < 4` and `m = Nat.log 2 n - 1` for `n ≥ 4` balances both terms below
   `24 * 2^n / n`, yielding total size `≤ 48 * 2^n / n` and depth `≤ 3 * n + 1`.
-/

public section

namespace Papers.lipics_itcs_2022_32

open Cslib.Logic.Kleene
open Cslib.Circuits

/-- Arithmetic identity `2^(2^m) * 2^(2^m) = 2^(2^(m+1))`. -/
private theorem pow_two_pow_mul_self (m : ℕ) :
    2 ^ (2 ^ m) * 2 ^ (2 ^ m) = 2 ^ (2 ^ (m + 1)) := by
  rw [← pow_add, ← two_mul, ← pow_succ']

/-- Canonical enumeration of all `2^(2^m)` Boolean functions `B^m → B`, recursively pairing the
`x (Fin.last m) = false` and `x (Fin.last m) = true` restrictions. -/
def boolFunOfFin : (m : ℕ) → Fin (2 ^ (2 ^ m)) → (Cslib.BitString m → Bool)
  | 0, j, _ => decide (j.val = 1)
  | m + 1, j, x =>
    let p := finProdFinEquiv.symm (Fin.cast (pow_two_pow_mul_self m).symm j)
    if x (Fin.last m) then
      boolFunOfFin m p.2 (x ∘ Fin.castSucc)
    else
      boolFunOfFin m p.1 (x ∘ Fin.castSucc)

/-- Inverse encoding of a Boolean function `f : B^m → B` into `Fin (2^(2^m))`. -/
def finOfBoolFun : (m : ℕ) → (Cslib.BitString m → Bool) → Fin (2 ^ (2 ^ m))
  | 0, f => if f Fin.elim0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  | m + 1, f =>
    let lo := finOfBoolFun m (fun y ↦ f (Fin.snoc y false))
    let hi := finOfBoolFun m (fun y ↦ f (Fin.snoc y true))
    Fin.cast (pow_two_pow_mul_self m) (finProdFinEquiv (lo, hi))

/-- `boolFunOfFin` is a left inverse of `finOfBoolFun`. -/
theorem boolFunOfFin_finOfBoolFun (m : ℕ) (f : Cslib.BitString m → Bool) :
    boolFunOfFin m (finOfBoolFun m f) = f := by
  induction m with
  | zero =>
    funext x
    have hx : x = Fin.elim0 := funext fun i ↦ i.elim0
    rw [hx]
    cases hf : f Fin.elim0 <;> simp [boolFunOfFin, finOfBoolFun, hf]
  | succ m ih =>
    funext x
    conv_lhs => unfold boolFunOfFin finOfBoolFun
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
    have hsnoc : Fin.snoc (x ∘ Fin.castSucc) (x (Fin.last m)) = x := by
      funext i
      refine Fin.lastCases (by simp) (fun j ↦ by simp) i
    cases hx : x (Fin.last m)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simpa [hx] using congrArg f hsnoc
    · simp only [↓reduceIte]
      rw [ih]
      simpa [hx] using congrArg f hsnoc

/-- Universal hazard-free DAG on `m` inputs computing the hazard-free extension of every
Boolean function `boolFunOfFin m j` simultaneously. -/
def univHazardFreeDag : (m : ℕ) → Circuit Boolean.signature m (2 ^ (2 ^ m))
  | 0 => Circuit.pi fun j : Fin (2 ^ (2 ^ 0)) ↦
      Circuit.oneGate (.const (decide (j.val = 1))) Fin.elim0
  | m + 1 =>
    let prev : Circuit Boolean.signature (m + 1) (2 ^ (2 ^ m) + 1) :=
      ((univHazardFreeDag m).comp (Circuit.wiring Boolean.signature Fin.castSucc)).append
        (Circuit.wiring Boolean.signature (fun _ ↦ Fin.last m))
    let muxLayer : Circuit Boolean.signature (2 ^ (2 ^ m) + 1) (2 ^ (2 ^ (m + 1))) :=
      Circuit.pi fun j : Fin (2 ^ (2 ^ (m + 1))) ↦
        let p := finProdFinEquiv.symm (Fin.cast (pow_two_pow_mul_self m).symm j)
        mux1Circuit.comp (Circuit.wiring Boolean.signature
          ![Fin.castAdd 1 p.1, Fin.castAdd 1 p.2, Fin.natAdd (2 ^ (2 ^ m)) 0])
    muxLayer.comp prev

/-- Size of `univHazardFreeDag m` is at most `12 * 2 ^ (2 ^ m)`. -/
theorem size_univHazardFreeDag_le (m : ℕ) :
    (univHazardFreeDag m).size ≤ 12 * 2 ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp [univHazardFreeDag]
  | succ m ih =>
    conv_lhs => unfold univHazardFreeDag
    simp only [Circuit.size_comp, Circuit.size_pi, Circuit.size_append, Circuit.size_wiring,
      size_mux1Circuit, Nat.add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hge : 2 ≤ 2 ^ (2 ^ m) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      exact (show 2 ^ 1 ≤ 2 ^ (2 ^ m) from Nat.pow_le_pow_right (by omega) this)
    have hsq : 2 * 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ (m + 1)) := by
      rw [← pow_two_pow_mul_self]
      exact Nat.mul_le_mul_right _ hge
    omega

/-- Depth of `univHazardFreeDag m` is at most `3 * m + 1`. -/
theorem depth_univHazardFreeDag_le (m : ℕ) :
    (univHazardFreeDag m).depth ≤ 3 * m + 1 := by
  induction m with
  | zero =>
    unfold univHazardFreeDag
    refine Circuit.depth_pi_le _ fun _ ↦ ?_
    rw [Circuit.depth_oneGate]
  | succ m ih =>
    conv_lhs => unfold univHazardFreeDag
    refine (Circuit.depth_comp_le _ _).trans ?_
    refine (Nat.add_le_add (b := 3) (d := 3 * m + 1) ?_ ?_).trans (by omega)
    · refine Circuit.depth_pi_le _ fun _ ↦ ?_
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [depth_mux1Circuit, Circuit.depth_wiring]
    · refine (Circuit.depth_append_le _ _).trans (max_le ?_ (by rw [Circuit.depth_wiring]; omega))
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_wiring]
      omega

/-- Local helper splitting `res x` on `Fin (m + 1)` when `x (Fin.last m) = Value.ofBool b`. -/
private theorem res_succ_ofBool_aux {m : ℕ} (x : TernaryString (m + 1)) (b : Bool)
    (hb : x (Fin.last m) = Value.ofBool b) :
    res x = (res (x ∘ Fin.castSucc)).image (fun t ↦ Fin.snoc t b) := by
  ext y
  simp only [mem_res_iff_infoLE, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨y ∘ Fin.castSucc, fun i ↦ hy i.castSucc, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ by simp) i
    have hlast := hy (Fin.last m)
    rw [hb, Value.ofBool_infoLE_iff, Value.ofBool_inj] at hlast
    simp [hlast]
  · rintro ⟨t, ht, rfl⟩ i
    refine Fin.lastCases ?_ (fun j ↦ by simpa using ht j) i
    simp [hb, Value.InfoLE.refl]

/-- Local helper splitting `res x` on `Fin (m + 1)` when `x (Fin.last m) = .unknown`. -/
private theorem res_succ_unknown_aux {m : ℕ} (x : TernaryString (m + 1))
    (hu : x (Fin.last m) = .unknown) :
    res x = (res (x ∘ Fin.castSucc)).image (fun t ↦ Fin.snoc t false) ∪
      (res (x ∘ Fin.castSucc)).image (fun t ↦ Fin.snoc t true) := by
  ext y
  simp only [mem_res_iff_infoLE, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hy
    cases hlast : y (Fin.last m)
    · left
      refine ⟨y ∘ Fin.castSucc, fun i ↦ hy i.castSucc, ?_⟩
      funext i
      refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp) i
    · right
      refine ⟨y ∘ Fin.castSucc, fun i ↦ hy i.castSucc, ?_⟩
      funext i
      refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp) i
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) i
    · refine Fin.lastCases (by rw [hu]; exact Value.unknown_infoLE _)
        (fun j ↦ by simpa using ht j) i
    · refine Fin.lastCases (by rw [hu]; exact Value.unknown_infoLE _)
        (fun j ↦ by simpa using ht j) i

/-- Kleene evaluation of `univHazardFreeDag m` at wire `j` computes the exact hazard-free
extension of `boolFunOfFin m j`. -/
theorem eval_univHazardFreeDag_kleene (m : ℕ) (x : TernaryString m)
    (j : Fin (2 ^ (2 ^ m))) :
    (univHazardFreeDag m).eval kleeneInterpretation x j =
      superposeFamily (res x) (fun y ↦ Value.ofBool (boolFunOfFin m j y)) := by
  induction m with
  | zero =>
    have hx : res x = {Fin.elim0} := by
      ext y
      simp only [mem_res_iff_infoLE, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    rw [hx, superposeFamily_singleton]
    simp [univHazardFreeDag, boolFunOfFin]
  | succ m ih =>
    set p := finProdFinEquiv.symm (Fin.cast (pow_two_pow_mul_self m).symm j)
    let xLo : TernaryString m := x ∘ Fin.castSucc
    have heval : (univHazardFreeDag (m + 1)).eval kleeneInterpretation x j =
        mux1Op ((univHazardFreeDag m).eval kleeneInterpretation xLo p.1)
          ((univHazardFreeDag m).eval kleeneInterpretation xLo p.2)
          (x (Fin.last m)) := by
      conv_lhs => unfold univHazardFreeDag
      simp only [Circuit.eval_comp, Circuit.eval_pi, eval_mux1Circuit_kleene,
        Circuit.eval_wiring, Circuit.eval_append, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.append_left, Fin.append_right]
      rfl
    rw [heval, ih xLo p.1, ih xLo p.2]
    have hsnoc_false (t : Cslib.BitString m) :
        boolFunOfFin (m + 1) j (Fin.snoc t false) = boolFunOfFin m p.1 t := by
      have hcast : Fin.snoc t false ∘ Fin.castSucc = t := by funext i; simp
      simp [boolFunOfFin, p, hcast]
    have hsnoc_true (t : Cslib.BitString m) :
        boolFunOfFin (m + 1) j (Fin.snoc t true) = boolFunOfFin m p.2 t := by
      have hcast : Fin.snoc t true ∘ Fin.castSucc = t := by funext i; simp
      simp [boolFunOfFin, p, hcast]
    cases hx : x (Fin.last m) with
    | false =>
      rw [mux1Op_false, res_succ_ofBool_aux x false hx,
        superposeFamily_image (res_nonempty xLo)]
      exact superposeFamily_congr fun t _ ↦ by rw [hsnoc_false]
    | true =>
      rw [mux1Op_true, res_succ_ofBool_aux x true hx,
        superposeFamily_image (res_nonempty xLo)]
      exact superposeFamily_congr fun t _ ↦ by rw [hsnoc_true]
    | unknown =>
      rw [mux1Op_unknown, res_succ_unknown_aux x hx,
        superposeFamily_union ((res_nonempty xLo).image _) ((res_nonempty xLo).image _),
        superposeFamily_image (res_nonempty xLo), superposeFamily_image (res_nonempty xLo)]
      congr 1
      · exact superposeFamily_congr fun t _ ↦ by rw [hsnoc_false]
      · exact superposeFamily_congr fun t _ ↦ by rw [hsnoc_true]

/-- Inverse of `decodeBin : BitString d → Fin (2 ^ d)`. -/
noncomputable def encodeBin {d : ℕ} : Fin (2 ^ d) → Cslib.BitString d :=
  (Equiv.ofBijective decodeBin decodeBin_bijective).symm

/-- `encodeBin (decodeBin s) = s`. -/
@[simp]
theorem encodeBin_decodeBin {d : ℕ} (s : Cslib.BitString d) :
    encodeBin (decodeBin s) = s :=
  (Equiv.ofBijective decodeBin decodeBin_bijective).symm_apply_apply s

/-- Parameterized Jukna hazard-free circuit for `f : B^n → B` splitting into `m` bottom
variables (universal DAG) and `d = n - m` top variables (hazard-free multiplexer tree). -/
noncomputable def juknaSplitCircuit {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (f : Cslib.BitString n → Bool) : Circuit Boolean.signature n 1 :=
  let d := n - m
  have hsum : m + d = n := Nat.add_sub_of_le hm
  let bottom : Circuit Boolean.signature n (2 ^ (2 ^ m) + d) :=
    ((univHazardFreeDag m).comp (Circuit.wiring Boolean.signature
        (fun i : Fin m ↦ Fin.cast hsum (Fin.castAdd d i)))).append
      (Circuit.wiring Boolean.signature
        (fun j : Fin d ↦ Fin.cast hsum (Fin.natAdd m j)))
  let topWire : Fin (2 ^ d + d) → Fin (2 ^ (2 ^ m) + d) :=
    Fin.addCases
      (fun idx : Fin (2 ^ d) ↦
        Fin.castAdd d
          (finOfBoolFun m fun u ↦ f (Fin.append u (encodeBin idx) ∘ Fin.cast hsum.symm)))
      (fun j : Fin d ↦ Fin.natAdd (2 ^ (2 ^ m)) j)
  ((mux1BitCircuit d).comp (Circuit.wiring Boolean.signature topWire)).comp bottom

/-- Size of `juknaSplitCircuit m hm f` is at most `12 * 2 ^ (2 ^ m) + 6 * 2 ^ (n - m)`. -/
theorem size_juknaSplitCircuit_le {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (f : Cslib.BitString n → Bool) :
    (juknaSplitCircuit m hm f).size ≤ 12 * 2 ^ (2 ^ m) + 6 * 2 ^ (n - m) := by
  unfold juknaSplitCircuit
  simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, size_mux1BitCircuit,
    Nat.add_zero]
  have h1 := size_univHazardFreeDag_le m
  have h2 : 6 * (2 ^ (n - m) - 1) ≤ 6 * 2 ^ (n - m) := Nat.mul_le_mul_left 6 (Nat.sub_le _ _)
  omega

/-- Depth of `juknaSplitCircuit m hm f` is at most `3 * n + 1`. -/
theorem depth_juknaSplitCircuit_le {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (f : Cslib.BitString n → Bool) :
    (juknaSplitCircuit m hm f).depth ≤ 3 * n + 1 := by
  unfold juknaSplitCircuit
  refine (Circuit.depth_comp_le _ _).trans ?_
  refine (Nat.add_le_add (b := 3 * (n - m)) (d := 3 * m + 1) ?_ ?_).trans (by omega)
  · refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.add_zero]
    exact depth_mux1BitCircuit_le (n - m)
  · refine (Circuit.depth_append_le _ _).trans (max_le ?_ (by rw [Circuit.depth_wiring]; omega))
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.add_zero]
    exact depth_univHazardFreeDag_le m

/-- `juknaSplitCircuit m hm f` is fully hazard-free for `fun x _ ↦ f x`. -/
theorem juknaSplitCircuit_isHazardFree {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (f : Cslib.BitString n → Bool) :
    IsHazardFree (juknaSplitCircuit m hm f) (fun x _ ↦ f x) := by
  rw [isHazardFree_iff]
  intro x
  funext out
  fin_cases out
  let d := n - m
  have hsum : m + d = n := Nat.add_sub_of_le hm
  let u : TernaryString m := fun i ↦ x (Fin.cast hsum (Fin.castAdd d i))
  let v : TernaryString d := fun j ↦ x (Fin.cast hsum (Fin.natAdd m j))
  change (juknaSplitCircuit m hm f).eval kleeneInterpretation x 0 =
    hazardFreeExt (fun z _ ↦ f z) x 0
  unfold juknaSplitCircuit
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_wiring]
  let data : TernaryString (2 ^ d) :=
    fun idx ↦ (univHazardFreeDag m).eval kleeneInterpretation u
      (finOfBoolFun m fun a ↦ f (Fin.append a (encodeBin idx) ∘ Fin.cast hsum.symm))
  have harg : (Fin.append ((univHazardFreeDag m).eval kleeneInterpretation
      (x ∘ fun i ↦ Fin.cast hsum (Fin.castAdd d i)))
      (x ∘ fun j ↦ Fin.cast hsum (Fin.natAdd m j))) ∘
      Fin.addCases
        (fun idx : Fin (2 ^ d) ↦
          Fin.castAdd d
            (finOfBoolFun m fun a ↦ f (Fin.append a (encodeBin idx) ∘ Fin.cast hsum.symm)))
        (fun j : Fin d ↦ Fin.natAdd (2 ^ (2 ^ m)) j) =
      Fin.append data v := by
    funext t
    refine Fin.addCases (fun idx ↦ ?_) (fun j ↦ ?_) t
    · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, data, u]
      rfl
    · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, v]
  rw [harg, eval_mux1BitCircuit_kleene, hazardFreeExt_apply]
  have hdata : ∀ s' : Cslib.BitString d,
      data (decodeBin s') =
        superposeFamily (res u)
          (fun a ↦ Value.ofBool (f (Fin.append a s' ∘ Fin.cast hsum.symm))) := by
    intro s'
    simp only [data, eval_univHazardFreeDag_kleene, boolFunOfFin_finOfBoolFun, encodeBin_decodeBin]
  rw [superposeFamily_congr fun s' _ ↦ hdata s']
  rw [← superposeFamily_product (res_nonempty v) (res_nonempty u)
    (f := fun s' a ↦ Value.ofBool (f (Fin.append a s' ∘ Fin.cast hsum.symm)))]
  have hres : res x = (res v ×ˢ res u).image
      (fun p ↦ Fin.append p.2 p.1 ∘ Fin.cast hsum.symm) := by
    ext y
    simp only [mem_res_iff_infoLE, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hy
      refine ⟨(fun j ↦ y (Fin.cast hsum (Fin.natAdd m j)),
               fun i ↦ y (Fin.cast hsum (Fin.castAdd d i))),
        ⟨fun j ↦ hy (Fin.cast hsum (Fin.natAdd m j)),
         fun i ↦ hy (Fin.cast hsum (Fin.castAdd d i))⟩, ?_⟩
      funext i
      have hi : i = Fin.cast hsum (Fin.cast hsum.symm i) := by simp
      generalize Fin.cast hsum.symm i = t at hi ⊢
      rw [hi]
      refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) t
    · rintro ⟨⟨b, a⟩, ⟨hb, ha⟩, rfl⟩ i
      have hi : i = Fin.cast hsum (Fin.cast hsum.symm i) := by simp
      generalize Fin.cast hsum.symm i = t at hi ⊢
      rw [hi]
      refine Fin.addCases (fun r ↦ by simpa [u] using ha r)
        (fun r ↦ by simpa [v] using hb r) t
  rw [hres, superposeFamily_image ((res_nonempty v).product (res_nonempty u))]

/-- Optimal bottom-layer width `m(n)`: `0` for `n < 4` and `Nat.log 2 n - 1` for `n ≥ 4`. -/
def juknaSplitParam (n : ℕ) : ℕ :=
  if n < 4 then 0 else Nat.log 2 n - 1

/-- `juknaSplitParam n ≤ n` for all `n`. -/
theorem juknaSplitParam_le (n : ℕ) : juknaSplitParam n ≤ n := by
  unfold juknaSplitParam
  split_ifs with h
  · exact Nat.zero_le n
  · exact (Nat.sub_le _ _).trans (Nat.log_le_self 2 n)

/-- Jukna's hazard-free circuit for `f : B^n → B` (Theorem 19). -/
noncomputable def juknaCircuit (n : ℕ) (f : Cslib.BitString n → Bool) :
    Circuit Boolean.signature n 1 :=
  juknaSplitCircuit (juknaSplitParam n) (juknaSplitParam_le n) f

/-- Elementary inequality `n ≤ 2 * 2 ^ ((n + 1) / 2)` for all `n : ℕ`. -/
private theorem le_two_mul_pow_half (n : ℕ) : n ≤ 2 * 2 ^ ((n + 1) / 2) := by
  have hk : (n + 1) / 2 ≤ 2 ^ ((n + 1) / 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
  omega

/-- Key arithmetic bound for Jukna's parameter choice:
`(12 * 2^(2^m) + 6 * 2^(n - m)) * n ≤ 48 * 2^n` for all `n ≥ 1`. -/
theorem jukna_size_arith {n : ℕ} (hn : 1 ≤ n) :
    (12 * 2 ^ (2 ^ juknaSplitParam n) + 6 * 2 ^ (n - juknaSplitParam n)) * n ≤ 48 * 2 ^ n := by
  unfold juknaSplitParam
  split_ifs with hlt
  · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl <;> decide
  · push Not at hlt
    set L := Nat.log 2 n
    set m := L - 1
    have hL2 : 2 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    have hLm : L = m + 1 := by omega
    have hpow_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have h2m_le : 2 ^ m ≤ n / 2 := by
      have h2L : 2 ^ L = 2 * 2 ^ m := by rw [hLm, pow_succ, mul_comm]
      omega
    have hn_lt : n < 4 * 2 ^ m := by
      have h2L1 : 2 ^ (L + 1) = 4 * 2 ^ m := by
        rw [hLm, pow_succ, pow_succ]
        ring
      omega
    have hm_le : m ≤ n := (Nat.sub_le _ _).trans (Nat.log_le_self 2 n)
    have hterm1 : 12 * 2 ^ (2 ^ m) * n ≤ 24 * 2 ^ n := by
      have h1 : 2 ^ (2 ^ m) ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) h2m_le
      have h2 : n ≤ 2 * 2 ^ ((n + 1) / 2) := le_two_mul_pow_half n
      have hprod : 2 ^ (n / 2) * (2 * 2 ^ ((n + 1) / 2)) = 2 * 2 ^ n := by
        have hadd : n / 2 + (n + 1) / 2 = n := by omega
        calc 2 ^ (n / 2) * (2 * 2 ^ ((n + 1) / 2))
            = 2 * (2 ^ (n / 2) * 2 ^ ((n + 1) / 2)) := by ring
          _ = 2 * 2 ^ (n / 2 + (n + 1) / 2) := by rw [pow_add]
          _ = 2 * 2 ^ n := by rw [hadd]
      calc 12 * 2 ^ (2 ^ m) * n
          ≤ 12 * 2 ^ (n / 2) * (2 * 2 ^ ((n + 1) / 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 12 h1) h2
        _ = 24 * 2 ^ n := by
            calc 12 * 2 ^ (n / 2) * (2 * 2 ^ ((n + 1) / 2))
                = 12 * (2 ^ (n / 2) * (2 * 2 ^ ((n + 1) / 2))) := by ring
              _ = 12 * (2 * 2 ^ n) := by rw [hprod]
              _ = 24 * 2 ^ n := by ring
    have hterm2 : 6 * 2 ^ (n - m) * n ≤ 24 * 2 ^ n := by
      have hsub : 2 ^ (n - m) * 2 ^ m = 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
      calc 6 * 2 ^ (n - m) * n
          ≤ 6 * 2 ^ (n - m) * (4 * 2 ^ m) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt hn_lt)
        _ = 24 * (2 ^ (n - m) * 2 ^ m) := by ring
        _ = 24 * 2 ^ n := by rw [hsub]
    calc (12 * 2 ^ (2 ^ m) + 6 * 2 ^ (n - m)) * n
        = 12 * 2 ^ (2 ^ m) * n + 6 * 2 ^ (n - m) * n := by ring
      _ ≤ 24 * 2 ^ n + 24 * 2 ^ n := Nat.add_le_add hterm1 hterm2
      _ = 48 * 2 ^ n := by ring

/-- **Theorem 19 (Hazard-Free Synthesis, Natural-Number Form)**: Every Boolean function
`f : B^n → B` (`n ≥ 1`) is implemented by a hazard-free circuit `c = juknaCircuit n f` satisfying
`c.size * n ≤ 48 * 2 ^ n` and `c.depth ≤ 3 * n + 1 ≤ 4 * n`. -/
theorem theorem_19_nat {n : ℕ} (hn : 1 ≤ n) (f : Cslib.BitString n → Bool) :
    IsHazardFree (juknaCircuit n f) (fun x _ ↦ f x) ∧
      (juknaCircuit n f).size * n ≤ 48 * 2 ^ n ∧
      (juknaCircuit n f).depth ≤ 3 * n + 1 := by
  refine ⟨juknaSplitCircuit_isHazardFree _ _ f, ?_, depth_juknaSplitCircuit_le _ _ f⟩
  have hsz := size_juknaSplitCircuit_le (juknaSplitParam n) (juknaSplitParam_le n) f
  exact (Nat.mul_le_mul_right n hsz).trans (jukna_size_arith hn)

/-- **Theorem 19 (Hazard-Free Synthesis, Jukna)**: For every `n ≥ 1` and every `f : B^n → B`,
there exists a hazard-free De Morgan circuit computing `f` of size `O(2^n / n)` (explicitly
`≤ 48 * 2^n / n`) and depth `O(n)` (explicitly `≤ 4 * n`). -/
theorem theorem_19 {n : ℕ} (hn : 1 ≤ n) (f : Cslib.BitString n → Bool) :
    ∃ c : Circuit Boolean.signature n 1,
      IsHazardFree c (fun x _ ↦ f x) ∧
      (c.size : ℝ) ≤ 48 * (2 ^ n : ℝ) / (n : ℝ) ∧
      c.depth ≤ 4 * n := by
  obtain ⟨hhf, hsz, hd⟩ := theorem_19_nat hn f
  refine ⟨juknaCircuit n f, hhf, ?_, by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [le_div_iff₀ hn_pos]
  exact_mod_cast hsz

/-- Multi-output hazard-free synthesis: `b` parallel copies of `juknaCircuit n` for
`f : B^n → B^b`, with `size * n ≤ 48 * 2^n * b` and `depth ≤ 3 * n + 1`. -/
noncomputable def juknaMultiCircuit (n b : ℕ) (f : Cslib.BitString n → Cslib.BitString b) :
    Circuit Boolean.signature n b :=
  Circuit.pi fun j : Fin b ↦ juknaCircuit n (fun x ↦ f x j)

/-- Correctness, size, and depth bounds for `juknaMultiCircuit`. -/
theorem juknaMultiCircuit_spec {n b : ℕ} (hn : 1 ≤ n)
    (f : Cslib.BitString n → Cslib.BitString b) :
    IsHazardFree (juknaMultiCircuit n b f) f ∧
      (juknaMultiCircuit n b f).size * n ≤ 48 * 2 ^ n * b ∧
      (juknaMultiCircuit n b f).depth ≤ 3 * n + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isHazardFree_iff]
    intro x
    funext j
    have hj := (isHazardFree_iff _ _).mp (theorem_19_nat hn (fun y ↦ f y j)).1 x
    have hj0 := congrFun hj 0
    simp only [juknaMultiCircuit, Circuit.eval_pi]
    rw [hj0, hazardFreeExt_apply, hazardFreeExt_apply]
  · simp only [juknaMultiCircuit, Circuit.size_pi]
    rw [Finset.sum_mul]
    calc ∑ j : Fin b, (juknaCircuit n (fun x ↦ f x j)).size * n
        ≤ ∑ _j : Fin b, (48 * 2 ^ n) :=
          Finset.sum_le_sum fun j _ ↦ (theorem_19_nat hn (fun x ↦ f x j)).2.1
      _ = 48 * 2 ^ n * b := by
          simp [Finset.sum_const, smul_eq_mul, mul_comm]
  · unfold juknaMultiCircuit
    exact Circuit.depth_pi_le _ fun j ↦ (theorem_19_nat hn (fun x ↦ f x j)).2.2

end Papers.lipics_itcs_2022_32
