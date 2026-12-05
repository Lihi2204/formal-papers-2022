module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2210_14206.Defs

/-!
# Section 2: Flattened Parking Functions, Catalan Bijection, and Maximum Number of Runs

This module formalizes Section 2 (together with Table 1 small values from Section 1) of Elder,
Harris, Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`), using
standard Lean axioms.

## Main declarations

* **Monotone parking functions and Catalan bijection (`thm:CatalanBijection`)**:
  * `isParkingFunction_of_injective`, `isParkingFunction_of_monotone_iff`,
    `flatParkingFunctionsOfRuns_one_eq_filter_monotone`:
    characterization of $\mathrm{flat}_1(\mathrm{PF}_n)$ as weakly increasing parking functions.
  * `monotonePFEquivDyckWord`, `flatParkingFunctionsOfRunsOneEquivDyckWord`,
    `card_flatParkingFunctionsOfRuns_one`:
    explicit bijection with Dyck words of semilength $n$ and proof that
    $|\mathrm{flat}_1(\mathrm{PF}_n)| = C_n$ for all $n \ge 1$.
* **Maximum number of runs (`thm:MaxNumberofRuns`)**:
  * `not_isRunStart_and_succ_of_isFlattened`, `runCount_le_of_isFlattened`,
    `runCount_le_of_mem_flatParkingFunctions`:
    no two consecutive positions can both begin runs in a flattened word, so
    $\mathrm{run}(w) \le (n + 1) / 2$.
  * `maxRunWitness`, `max_runCount_flatParkingFunctions`,
    `max_runCount_flatParkingFunctions_ceil`:
    explicit flattened permutation witness achieving $\lceil n / 2 \rceil = (n + 1) / 2$ runs.
* **Concrete examples and Table 1 small checks**:
  * `112233456`, `14224222`, and `7654321` witnesses, plus exact cardinalities for $n = 1, 2, 3$.

## Source correspondence

* `main.tex`:
  * Section 1 Table 1 (`\label{flattenedpf}`, lines 166–184): small checks for $n = 1, 2, 3$.
  * Section 2 (lines 231–274): concrete examples (line 243), `\label{thm:CatalanBijection}`
    (lines 247–253), and `\label{thm:MaxNumberofRuns}` (lines 255–272).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

open Combinatorics

public section

/-! ### Permutations, monotone parking functions, and boundary sets -/

/-- Every injective vector `x : Fin n → Fin n` (in particular every permutation) is a parking
function. -/
theorem isParkingFunction_of_injective {n : ℕ} {x : Fin n → Fin n} (hx : Function.Injective x) :
    IsParkingFunction x := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective x (Finite.injective_iff_bijective.mp hx)
  have hcomp : x = id ∘ σ := rfl
  have hid : IsParkingFunction (id : Fin n → Fin n) :=
    (isParkingFunction_iff_exists_perm_le id).mpr ⟨Equiv.refl _, fun _ ↦ le_rfl⟩
  rw [hcomp, isParkingFunction_comp_equiv]
  exact hid

private theorem card_filter_lt_fin' {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k < j).card = j.1 := by
  rw [← Finset.card_range j.1]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

/-- A weakly increasing vector `x : Fin n → Fin n` is a parking function if and only if
`x i ≤ i` for all `i : Fin n`. -/
theorem isParkingFunction_of_monotone_iff {n : ℕ} {x : Fin n → Fin n} (hx : Monotone x) :
    IsParkingFunction x ↔ ∀ i : Fin n, x i ≤ i := by
  constructor
  · intro hpf i
    by_contra hnot
    have hlt : i < x i := lt_of_not_ge hnot
    have hsub : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkge
      exact not_lt_of_ge ((hx (le_of_not_gt hkge)).trans hk) hlt
    have hcard := (isParkingFunction_iff.mp hpf i).trans (Finset.card_le_card hsub)
    rw [card_filter_lt_fin'] at hcard
    omega
  · intro hle
    exact (isParkingFunction_iff_exists_perm_le x).mpr ⟨Equiv.refl _, hle⟩

/-- For `1 ≤ n`, the set $\mathrm{flat}_1(\mathrm{PF}_n)$ consists precisely of the weakly
increasing parking functions of length `n`. -/
theorem flatParkingFunctionsOfRuns_one_eq_filter_monotone {n : ℕ} (hn : 1 ≤ n) :
    flatParkingFunctionsOfRuns n 1 =
      (Finset.univ : Finset (Fin n → Fin n)).filter fun x ↦ Monotone x ∧ ∀ i, x i ≤ i := by
  ext x
  rw [mem_flatParkingFunctionsOfRuns, Finset.mem_filter,
    isFlattened_and_runCount_eq_one_iff hn x]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun ⟨hpf, hm⟩ ↦ ⟨hm, (isParkingFunction_of_monotone_iff hm).mp hpf⟩,
    fun ⟨hm, hle⟩ ↦ ⟨(isParkingFunction_of_monotone_iff hm).mpr hle, hm⟩⟩

@[simp] theorem flatParkingFunctions_zero :
    flatParkingFunctions 0 = {Fin.elim0} := by
  ext x
  rw [mem_flatParkingFunctions, Finset.mem_singleton, Subsingleton.elim x Fin.elim0]
  simp [isParkingFunction_iff]

theorem card_flatParkingFunctions_zero : (flatParkingFunctions 0).card = 1 := by
  rw [flatParkingFunctions_zero, Finset.card_singleton]

@[simp] theorem flatParkingFunctionsOfRuns_zero_succ (k : ℕ) :
    flatParkingFunctionsOfRuns 0 (k + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h := (mem_flatParkingFunctionsOfRuns.mp hx).2.2
  simp at h

/-! ### Bijection with Dyck words and Catalan enumeration (`thm:CatalanBijection`) -/

private theorem list_dyckStep_count_add_count (L : List DyckStep) :
    L.count DyckStep.U + L.count DyckStep.D = L.length := by
  induction L with
  | nil => rfl
  | cons s xs ih => cases s <;> simp <;> omega

private theorem card_filter_fin_succ (l : ℕ) (p : Fin (l + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (Finset.univ.filter fun j : Fin l ↦ p j.succ).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]

private theorem list_count_take_eq_card_filter {α : Type*} [DecidableEq α]
    {M : ℕ} (L : List α) (hL : L.length = M) (m : ℕ) (a : α) :
    (L.take m).count a =
      (Finset.univ.filter fun t : Fin M ↦
        t.1 < m ∧ L[t.1]'(Nat.lt_of_lt_of_eq t.2 hL.symm) = a).card := by
  subst hL
  induction L generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => simp
    | succ k =>
      change ((x :: xs).take (k + 1)).count a =
        (Finset.univ.filter fun t : Fin (xs.length + 1) ↦
          t.1 < k + 1 ∧ (x :: xs)[t.1]'t.2 = a).card
      rw [card_filter_fin_succ xs.length, List.take_succ_cons, List.count_cons, ih k]
      simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, List.getElem_cons_zero, Fin.val_succ,
        Nat.add_lt_add_iff_right, List.getElem_cons_succ, beq_iff_eq]
      split_ifs <;> omega

private def monotonePFUpMap {n : ℕ} (x : Fin n → Fin n) (hx : ∀ i, x i ≤ i) :
    Fin n → Fin (2 * n) :=
  fun i ↦ ⟨(x i).1 + i.1, by
    have h1 : (x i).1 ≤ i.1 := hx i
    have h2 : i.1 < n := i.2
    omega⟩

private theorem monotonePFUpMap_strictMono {n : ℕ} {x : Fin n → Fin n}
    (hm : Monotone x) (hx : ∀ i, x i ≤ i) :
    StrictMono (monotonePFUpMap x hx) := by
  intro i j hij
  have hxi : (x i).1 ≤ (x j).1 := hm (le_of_lt hij)
  have hij' : i.1 < j.1 := hij
  simp only [Fin.lt_def, monotonePFUpMap]
  omega

private def monotonePFToDyckWord {n : ℕ} (x : Fin n → Fin n)
    (hm : Monotone x) (hx : ∀ i, x i ≤ i) : {p : DyckWord // p.semilength = n} :=
  let f : Fin n → Fin (2 * n) := monotonePFUpMap x hx
  let U : Finset (Fin (2 * n)) := Finset.univ.image f
  let L : List DyckStep := List.ofFn fun t : Fin (2 * n) ↦
    if t ∈ U then DyckStep.U else DyckStep.D
  have hLlen : L.length = 2 * n := List.length_ofFn
  have hfinj : Function.Injective f := (monotonePFUpMap_strictMono hm hx).injective
  have hcount_take : ∀ m : ℕ, (L.take m).count DyckStep.U =
      (Finset.univ.filter fun i : Fin n ↦ (f i).1 < m).card := fun m ↦ by
    rw [list_count_take_eq_card_filter L hLlen m DyckStep.U]
    refine (Finset.card_bij (fun i _ ↦ f i)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hfinj h) (fun t ht ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨hi, ?_⟩
      simp [L, List.getElem_ofFn, U]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hget : (if t ∈ U then DyckStep.U else DyckStep.D) = DyckStep.U := by
        simpa [L, List.getElem_ofFn] using ht.2
      have htU : t ∈ U := by
        by_contra hnot
        simp [hnot] at hget
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp htU
      exact ⟨i, by simp [hi, ht.1]⟩
  have hUtotal : L.count DyckStep.U = n := by
    have htake : L.take (2 * n) = L := List.take_of_length_le hLlen.le
    rw [← htake, hcount_take (2 * n)]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (f i).1 < 2 * n) = Finset.univ := by
      ext i; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hDtotal : L.count DyckStep.D = n := by
    have hsum := list_dyckStep_count_add_count L
    omega
  have hpref : ∀ m : ℕ, (L.take m).count DyckStep.D ≤ (L.take m).count DyckStep.U := by
    intro m
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hLnil : L = [] := List.length_eq_zero_iff.mp (by simpa using hLlen)
      simp [hLnil]
    · have hsum := list_dyckStep_count_add_count (L.take m)
      rw [List.length_take, hLlen, hcount_take m] at hsum
      rw [hcount_take m]
      have hk_le_m : min m (2 * n) ≤ m := min_le_left m (2 * n)
      have hk_le_2n : min m (2 * n) ≤ 2 * n := min_le_right m (2 * n)
      have hsub : (Finset.range ((min m (2 * n) + 1) / 2)).card ≤
          (Finset.univ.filter fun i : Fin n ↦ (f i).1 < m).card := by
        refine Finset.card_le_card_of_injOn
          (fun j ↦ if hj : j < n then ⟨j, hj⟩ else ⟨0, hn⟩) (fun j hj ↦ ?_)
          (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        · have hjlt : j < (min m (2 * n) + 1) / 2 := Finset.mem_range.mp hj
          have hjn : j < n := by omega
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs
          dsimp only [f, monotonePFUpMap]
          have hxle : (x ⟨j, hjn⟩).1 ≤ j := Fin.le_def.mp (hx ⟨j, hjn⟩)
          omega
        · have hj1 : j₁ < n := by
            have := Finset.mem_range.mp (Finset.mem_coe.mp hj₁)
            omega
          have hj2 : j₂ < n := by
            have := Finset.mem_range.mp (Finset.mem_coe.mp hj₂)
            omega
          dsimp only at h
          split_ifs at h
          exact congrArg Fin.val h
      rw [Finset.card_range] at hsub
      omega
  ⟨⟨L, hUtotal.trans hDtotal.symm, hpref⟩, by simpa [DyckWord.semilength] using hUtotal⟩

private theorem monotonePFToDyckWord_toList {n : ℕ} (x : Fin n → Fin n)
    (hm : Monotone x) (hx : ∀ i, x i ≤ i) :
    (monotonePFToDyckWord x hm hx).1.toList =
      List.ofFn fun t : Fin (2 * n) ↦
        if t ∈ Finset.univ.image (monotonePFUpMap x hx) then DyckStep.U else DyckStep.D :=
  rfl

private def dyckWordUpPos {n : ℕ} (p : DyckWord) (hp : p.semilength = n) :
    Finset (Fin (2 * n)) :=
  have hplen : p.toList.length = 2 * n := by rw [← p.two_mul_semilength_eq_length, hp]
  Finset.univ.filter fun t : Fin (2 * n) ↦
    p.toList[t.1]'(Nat.lt_of_lt_of_eq t.2 hplen.symm) = DyckStep.U

private theorem card_dyckWordUpPos {n : ℕ} (p : DyckWord) (hp : p.semilength = n) :
    (dyckWordUpPos p hp).card = n := by
  have hplen : p.toList.length = 2 * n := by rw [← p.two_mul_semilength_eq_length, hp]
  have htake : p.toList.take (2 * n) = p.toList := List.take_of_length_le hplen.le
  have hcount := list_count_take_eq_card_filter p.toList hplen (2 * n) DyckStep.U
  rw [htake] at hcount
  change p.semilength = _ at hcount
  rw [hp] at hcount
  have hfilt : (Finset.univ.filter fun t : Fin (2 * n) ↦
      t.1 < 2 * n ∧ p.toList[t.1]'(Nat.lt_of_lt_of_eq t.2 hplen.symm) = DyckStep.U) =
      dyckWordUpPos p hp := by
    ext t
    simp [dyckWordUpPos]
  rw [hfilt] at hcount
  exact hcount.symm

private theorem monotonePFToDyckWord_upPos {n : ℕ} (x : Fin n → Fin n)
    (hm : Monotone x) (hx : ∀ i, x i ≤ i) :
    dyckWordUpPos (monotonePFToDyckWord x hm hx).1 (monotonePFToDyckWord x hm hx).2 =
      Finset.univ.image (monotonePFUpMap x hx) := by
  ext t
  simp only [dyckWordUpPos, monotonePFToDyckWord_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, List.getElem_ofFn]
  split_ifs <;> simp_all

private theorem orderEmbOfFin_id_le {n M : ℕ} (e : Fin n ↪o Fin M) (i : Fin n) :
    i.1 ≤ (e i).1 := by
  obtain ⟨k, hk⟩ := i
  change k ≤ (e ⟨k, hk⟩).1
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hlt : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have h1 := ih hk'
    have h2 : (e ⟨k, hk'⟩).1 < (e ⟨k + 1, hk⟩).1 := hlt
    omega

private theorem dyckWord_upPos_le_two_mul {n : ℕ} (p : DyckWord) (hp : p.semilength = n)
    (i : Fin n) :
    ((dyckWordUpPos p hp).orderEmbOfFin (card_dyckWordUpPos p hp) i).1 ≤ 2 * i.1 := by
  let e := (dyckWordUpPos p hp).orderEmbOfFin (card_dyckWordUpPos p hp)
  change (e i).1 ≤ 2 * i.1
  have hplen : p.toList.length = 2 * n := by rw [← p.two_mul_semilength_eq_length, hp]
  have hcount_take : (p.toList.take (e i).1).count DyckStep.U = i.1 := by
    rw [list_count_take_eq_card_filter p.toList hplen (e i).1 DyckStep.U, ← card_filter_lt_fin' i]
    refine (Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun t ht ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hmem : e j ∈ dyckWordUpPos p hp := Finset.orderEmbOfFin_mem _ _ j
      simp only [dyckWordUpPos, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨e.lt_iff_lt.mpr hj, hmem⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htmem : t ∈ dyckWordUpPos p hp := by
        simp only [dyckWordUpPos, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht.2
      have htrange : t ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact htmem
      obtain ⟨j, hj⟩ := htrange
      refine ⟨j, ?_, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← e.lt_iff_lt, hj]
      exact ht.1
  have hDle : (p.toList.take (e i).1).count DyckStep.D ≤ i.1 := by
    rw [← hcount_take]
    exact p.count_D_le_count_U (e i).1
  have hlen : (p.toList.take (e i).1).length = (e i).1 := by
    rw [List.length_take, hplen, min_eq_left (e i).2.le]
  have hsum := list_dyckStep_count_add_count (p.toList.take (e i).1)
  omega

private def dyckWordToMonotonePF {n : ℕ} (p : DyckWord) (hp : p.semilength = n) :
    {x : Fin n → Fin n // Monotone x ∧ ∀ i, x i ≤ i} :=
  let e := (dyckWordUpPos p hp).orderEmbOfFin (card_dyckWordUpPos p hp)
  let x : Fin n → Fin n := fun i ↦ ⟨(e i).1 - i.1, by
    have h1 : (e i).1 ≤ 2 * i.1 := dyckWord_upPos_le_two_mul p hp i
    have h2 : i.1 < n := i.2
    omega⟩
  have hle : ∀ i : Fin n, x i ≤ i := fun i ↦ by
    have h1 : (e i).1 ≤ 2 * i.1 := dyckWord_upPos_le_two_mul p hp i
    refine Fin.mk_le_mk.mpr ?_
    omega
  have hstep : ∀ (a : Fin n) (d : ℕ) (had : a.1 + d < n),
      (e a).1 + d ≤ (e ⟨a.1 + d, had⟩).1 := fun a d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro had
      have had' : a.1 + d < n := Nat.lt_of_succ_lt had
      have hlt : e ⟨a.1 + d, had'⟩ < e ⟨a.1 + d + 1, had⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have h1 := ih had'
      have h2 : (e ⟨a.1 + d, had'⟩).1 < (e ⟨a.1 + d + 1, had⟩).1 := hlt
      have hsub : (⟨a.1 + (d + 1), had⟩ : Fin n) = ⟨a.1 + d + 1, had⟩ :=
        Fin.ext (Nat.add_assoc a.1 d 1).symm
      rw [hsub]
      omega
  have hmono : Monotone x := fun a b hab ↦ by
    have ha : a.1 ≤ (e a).1 := orderEmbOfFin_id_le e a
    have hb : b.1 ≤ (e b).1 := orderEmbOfFin_id_le e b
    have hab' : a.1 ≤ b.1 := hab
    have hdiff := hstep a (b.1 - a.1) (by omega)
    have hsub : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin n) = b :=
      Fin.ext (by dsimp only; omega)
    rw [hsub] at hdiff
    refine Fin.mk_le_mk.mpr ?_
    omega
  ⟨x, hmono, hle⟩

/-- Explicit bijection between monotone parking functions of length `n` and Dyck words of
semilength `n`. -/
def monotonePFEquivDyckWord (n : ℕ) :
    {x : Fin n → Fin n // Monotone x ∧ ∀ i, x i ≤ i} ≃ {p : DyckWord // p.semilength = n} where
  toFun x := monotonePFToDyckWord x.1 x.2.1 x.2.2
  invFun p := dyckWordToMonotonePF p.1 p.2
  left_inv := by
    rintro ⟨x, hm, hx⟩
    ext i
    have heq : monotonePFUpMap x hx =
        ⇑((dyckWordUpPos (monotonePFToDyckWord x hm hx).1
          (monotonePFToDyckWord x hm hx).2).orderEmbOfFin (card_dyckWordUpPos _ _)) :=
      Finset.orderEmbOfFin_unique
        (s := dyckWordUpPos (monotonePFToDyckWord x hm hx).1
          (monotonePFToDyckWord x hm hx).2)
        (h := card_dyckWordUpPos _ _)
        (hfs := fun j ↦ by
          rw [monotonePFToDyckWord_upPos]
          exact Finset.mem_image_of_mem (monotonePFUpMap x hx) (Finset.mem_univ j))
        (hmono := monotonePFUpMap_strictMono hm hx)
    have hei := congrArg (fun g : Fin n → Fin (2 * n) ↦ (g i).1) heq
    change ((dyckWordUpPos (monotonePFToDyckWord x hm hx).1
      (monotonePFToDyckWord x hm hx).2).orderEmbOfFin
      (card_dyckWordUpPos _ _) i).1 - i.1 = (x i).1
    rw [← hei]
    dsimp only [monotonePFUpMap]
    omega
  right_inv := by
    rintro ⟨p, hp⟩
    ext1
    rw [DyckWord.ext_iff]
    have hplen : p.toList.length = 2 * n := by rw [← p.two_mul_semilength_eq_length, hp]
    change (monotonePFToDyckWord (dyckWordToMonotonePF p hp).1
      (dyckWordToMonotonePF p hp).2.1 (dyckWordToMonotonePF p hp).2.2).1.toList = p.toList
    rw [monotonePFToDyckWord_toList]
    refine List.ext_getElem (by rw [List.length_ofFn, hplen]) fun k hk1 hk2 ↦ ?_
    let e := (dyckWordUpPos p hp).orderEmbOfFin (card_dyckWordUpPos p hp)
    have hf_eq : monotonePFUpMap (dyckWordToMonotonePF p hp).1
        (dyckWordToMonotonePF p hp).2.2 = e := by
      funext j
      ext
      have hle : j.1 ≤ (e j).1 := orderEmbOfFin_id_le e j
      change ((e j).1 - j.1) + j.1 = (e j).1
      omega
    have hU_eq : Finset.univ.image (monotonePFUpMap (dyckWordToMonotonePF p hp).1
        (dyckWordToMonotonePF p hp).2.2) = dyckWordUpPos p hp := by
      rw [hf_eq, Finset.image_orderEmbOfFin_univ]
    simp only [List.getElem_ofFn, hU_eq, dyckWordUpPos, Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs with hU
    · exact hU.symm
    · exact ((p.toList[k]'hk2).dichotomy.resolve_left hU).symm

/-- Explicit bijection between `flatParkingFunctionsOfRuns n 1` and Dyck words of semilength `n`
for all `1 ≤ n`. -/
def flatParkingFunctionsOfRunsOneEquivDyckWord {n : ℕ} (hn : 1 ≤ n) :
    flatParkingFunctionsOfRuns n 1 ≃ {p : DyckWord // p.semilength = n} :=
  (Equiv.subtypeEquivRight fun x ↦ by
    rw [flatParkingFunctionsOfRuns_one_eq_filter_monotone hn,
      Finset.mem_filter, and_iff_right (Finset.mem_univ _)]).trans (monotonePFEquivDyckWord n)

/-- **Theorem (`thm:CatalanBijection`)**: for every `1 ≤ n`, the number of flattened parking
functions of length `n` with `1` run equals the `n`-th Catalan number `catalan n`. -/
theorem card_flatParkingFunctionsOfRuns_one {n : ℕ} (hn : 1 ≤ n) :
    (flatParkingFunctionsOfRuns n 1).card = catalan n := by
  rw [← Fintype.card_coe (flatParkingFunctionsOfRuns n 1),
    Fintype.card_congr (flatParkingFunctionsOfRunsOneEquivDyckWord hn),
    DyckWord.card_dyckWord_semilength_eq_catalan n]

/-! ### Maximum number of runs (`thm:MaxNumberofRuns`) -/

/-- No two consecutive positions in a flattened word can both begin maximal weakly increasing
runs. -/
theorem not_isRunStart_and_succ_of_isFlattened {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin (n + 1) → α} (hw : IsFlattened w) (j : Fin n) :
    ¬ (IsRunStart w j.castSucc ∧ IsRunStart w j.succ) := by
  rintro ⟨h1, h2⟩
  have hle : w j.castSucc ≤ w j.succ := hw h1 h2 (Fin.castSucc_le_succ j)
  have hlt : w j.succ < w j.castSucc := (isRunStart_succ_iff w j).mp h2
  exact not_lt_of_ge hle hlt

/-- Every flattened word of length `n` has at most `(n + 1) / 2` runs. -/
theorem runCount_le_of_isFlattened {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} (hw : IsFlattened w) : runCount w ≤ (n + 1) / 2 := by
  have step : ∀ {a b : Fin n}, a ∈ runStartFinset w → b ∈ runStartFinset w →
      a.1 / 2 = b.1 / 2 → a.1 < b.1 → False := by
    intro a b ha hb hdiv hlt
    have hba : b.1 = a.1 + 1 := by omega
    have hbpos : 0 < b.1 := by omega
    have hra : IsRunStart w a := mem_runStartFinset.mp ha
    have hrb : IsRunStart w b := mem_runStartFinset.mp hb
    have hle : w a ≤ w b := hw hra hrb (Fin.le_def.mpr (by omega))
    rw [isRunStart_iff] at hrb
    rcases hrb with h0 | ⟨_, hltw⟩
    · omega
    · have hprev : (⟨b.1 - 1, (Nat.sub_lt hbpos Nat.one_pos).trans b.isLt⟩ : Fin n) = a :=
        Fin.ext (by dsimp only; omega)
      rw [hprev] at hltw
      exact not_lt_of_ge hle hltw
  rw [runCount_def, ← Finset.card_range ((n + 1) / 2)]
  refine Finset.card_le_card_of_injOn (fun i ↦ i.1 / 2) ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (by have := i.2; dsimp only; omega)
  · intro i hi j hj hdiv
    dsimp only at hdiv
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (step (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj) hdiv hlt)
    · exact Fin.ext heq
    · exact False.elim (step (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hi) hdiv.symm hgt)

/-- Every flattened parking function of length `n` has at most `(n + 1) / 2` runs. -/
theorem runCount_le_of_mem_flatParkingFunctions {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ flatParkingFunctions n) : runCount x ≤ (n + 1) / 2 :=
  runCount_le_of_isFlattened (mem_flatParkingFunctions.mp hx).2

/-- If `(n + 1) / 2 < k`, there are no flattened parking functions of length `n` with `k` runs. -/
theorem flatParkingFunctionsOfRuns_eq_empty_of_lt {n k : ℕ} (hk : (n + 1) / 2 < k) :
    flatParkingFunctionsOfRuns n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hle := runCount_le_of_isFlattened (mem_flatParkingFunctionsOfRuns.mp hx).2.1
  rw [(mem_flatParkingFunctionsOfRuns.mp hx).2.2] at hle
  omega

/-- If `(n + 1) / 2 < k`, then `|(flatParkingFunctionsOfRuns n k)| = 0`. -/
theorem card_flatParkingFunctionsOfRuns_eq_zero_of_lt {n k : ℕ} (hk : (n + 1) / 2 < k) :
    (flatParkingFunctionsOfRuns n k).card = 0 := by
  rw [flatParkingFunctionsOfRuns_eq_empty_of_lt hk, Finset.card_empty]

/-- Explicit flattened permutation of length `n` achieving `(n + 1) / 2` runs by placing
`0, 1, ..., (n - 1) / 2` at even indices and `(n + 1) / 2, ..., n - 1` at odd indices. -/
def maxRunWitness (n : ℕ) (i : Fin n) : Fin n :=
  if h : i.1 % 2 = 0 then ⟨i.1 / 2, by have := i.2; omega⟩
  else ⟨(n + 1) / 2 + i.1 / 2, by have := i.2; omega⟩

/-- The underlying natural-number value of `maxRunWitness n i`. -/
theorem maxRunWitness_val (n : ℕ) (i : Fin n) :
    (maxRunWitness n i).1 =
      if i.1 % 2 = 0 then i.1 / 2 else (n + 1) / 2 + i.1 / 2 := by
  change (if h : i.1 % 2 = 0 then (⟨i.1 / 2, _⟩ : Fin n)
    else ⟨(n + 1) / 2 + i.1 / 2, _⟩).1 = _
  split_ifs <;> rfl

/-- The witness `maxRunWitness n` is injective (hence a permutation of `Fin n`). -/
theorem maxRunWitness_injective (n : ℕ) : Function.Injective (maxRunWitness n) := by
  intro i j h
  have hv := congrArg Fin.val h
  rw [maxRunWitness_val, maxRunWitness_val] at hv
  split_ifs at hv <;> exact Fin.ext (by have := i.2; have := j.2; omega)

/-- The witness `maxRunWitness n` is a parking function. -/
theorem isParkingFunction_maxRunWitness (n : ℕ) : IsParkingFunction (maxRunWitness n) :=
  isParkingFunction_of_injective (maxRunWitness_injective n)

/-- A position `i : Fin n` is a run start of `maxRunWitness n` if and only if `i` is even. -/
@[simp]
theorem isRunStart_maxRunWitness_iff {n : ℕ} (i : Fin n) :
    IsRunStart (maxRunWitness n) i ↔ i.1 % 2 = 0 := by
  rw [isRunStart_iff]
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    let prev : Fin n := ⟨i.1 - 1, (Nat.sub_lt hipos Nat.one_pos).trans i.isLt⟩
    have hprev : prev.1 = i.1 - 1 := rfl
    constructor
    · rintro (hi0' | ⟨_, hlt⟩)
      · exact False.elim (hi0 hi0')
      · have hlt' : (maxRunWitness n i).1 < (maxRunWitness n prev).1 := hlt
        rw [maxRunWitness_val, maxRunWitness_val, hprev] at hlt'
        split_ifs at hlt' <;> omega
    · intro heven
      refine Or.inr ⟨hipos, ?_⟩
      change (maxRunWitness n i).1 < (maxRunWitness n prev).1
      rw [maxRunWitness_val, maxRunWitness_val, hprev]
      split_ifs <;> (have := i.2; omega)

/-- The witness `maxRunWitness n` is flattened. -/
theorem isFlattened_maxRunWitness (n : ℕ) : IsFlattened (maxRunWitness n) := by
  intro i j hi hj hij
  rw [isRunStart_maxRunWitness_iff] at hi hj
  change (maxRunWitness n i).1 ≤ (maxRunWitness n j).1
  rw [maxRunWitness_val, maxRunWitness_val]
  split_ifs
  exact Nat.div_le_div_right hij

/-- The witness `maxRunWitness n` has `(n + 1) / 2` runs. -/
theorem runCount_maxRunWitness (n : ℕ) : runCount (maxRunWitness n) = (n + 1) / 2 := by
  rw [runCount_def, ← Finset.card_range ((n + 1) / 2)]
  refine Finset.card_bij (fun i _ ↦ i.1 / 2) (fun i _ ↦ Finset.mem_range.mpr (by
    have := i.2; omega)) ?_ ?_
  · intro i hi j hj hdiv
    have hi' := (isRunStart_maxRunWitness_iff i).mp (mem_runStartFinset.mp hi)
    have hj' := (isRunStart_maxRunWitness_iff j).mp (mem_runStartFinset.mp hj)
    exact Fin.ext (by omega)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨⟨2 * k, by omega⟩, mem_runStartFinset.mpr ?_, by dsimp only; omega⟩
    rw [isRunStart_maxRunWitness_iff]
    dsimp only
    omega

/-- The witness `maxRunWitness n` belongs to `flatParkingFunctions n`. -/
theorem maxRunWitness_mem_flatParkingFunctions (n : ℕ) :
    maxRunWitness n ∈ flatParkingFunctions n :=
  mem_flatParkingFunctions.mpr ⟨isParkingFunction_maxRunWitness n, isFlattened_maxRunWitness n⟩

/-- **Theorem (`thm:MaxNumberofRuns`, integer-division form)**: every flattened parking function
of length `n` has at most `(n + 1) / 2` runs, and this bound is attained. -/
theorem max_runCount_flatParkingFunctions (n : ℕ) :
    (∀ x ∈ flatParkingFunctions n, runCount x ≤ (n + 1) / 2) ∧
      (∃ x ∈ flatParkingFunctions n, runCount x = (n + 1) / 2) :=
  ⟨fun _ hx ↦ runCount_le_of_mem_flatParkingFunctions hx,
    ⟨maxRunWitness n, maxRunWitness_mem_flatParkingFunctions n, runCount_maxRunWitness n⟩⟩

/-- For every `n : ℕ`, `Nat.ceil ((n : ℚ) / 2) = (n + 1) / 2`. -/
theorem nat_ceil_div_two (n : ℕ) : Nat.ceil ((n : ℚ) / 2) = (n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have h1 : 2 * ((n + 1) / 2 - 1) < n := by omega
    have h2 : n ≤ 2 * ((n + 1) / 2) := by omega
    have h1q : ((2 * ((n + 1) / 2 - 1) : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast h1
    have h2q : (n : ℚ) ≤ ((2 * ((n + 1) / 2) : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h1q h2q
    constructor <;> linarith

/-- **Theorem (`thm:MaxNumberofRuns`, ceiling form)**: the maximum number of runs of a flattened
parking function of length `n` is `Nat.ceil ((n : ℚ) / 2)`. -/
theorem max_runCount_flatParkingFunctions_ceil (n : ℕ) :
    (∀ x ∈ flatParkingFunctions n, runCount x ≤ Nat.ceil ((n : ℚ) / 2)) ∧
      (∃ x ∈ flatParkingFunctions n, runCount x = Nat.ceil ((n : ℚ) / 2)) := by
  rw [nat_ceil_div_two n]
  exact max_runCount_flatParkingFunctions n

/-! ### Concrete Section 2 examples and Table 1 small checks -/

/-- Section 2 example (`112233456`): `![0, 0, 1, 1, 2, 2, 3, 4, 5]` is a parking function. -/
theorem isParkingFunction_witness_nine :
    IsParkingFunction (![0, 0, 1, 1, 2, 2, 3, 4, 5] : Fin 9 → Fin 9) := by
  rw [isParkingFunction_iff]
  decide

/-- Section 2 example (`112233456`): `![0, 0, 1, 1, 2, 2, 3, 4, 5]` is flattened with `1` run. -/
theorem witness_nine_mem_flatParkingFunctionsOfRuns :
    (![0, 0, 1, 1, 2, 2, 3, 4, 5] : Fin 9 → Fin 9) ∈ flatParkingFunctionsOfRuns 9 1 := by
  rw [mem_flatParkingFunctionsOfRuns]
  exact ⟨isParkingFunction_witness_nine, by decide, by decide⟩

/-- Section 2 example (`14224222`): `![0, 3, 1, 1, 3, 1, 1, 1]` is a parking function. -/
theorem isParkingFunction_witness_eight :
    IsParkingFunction (![0, 3, 1, 1, 3, 1, 1, 1] : Fin 8 → Fin 8) := by
  rw [isParkingFunction_iff]
  decide

/-- Section 2 example (`14224222`): `![0, 3, 1, 1, 3, 1, 1, 1]` is flattened with `3` runs. -/
theorem witness_eight_mem_flatParkingFunctionsOfRuns :
    (![0, 3, 1, 1, 3, 1, 1, 1] : Fin 8 → Fin 8) ∈ flatParkingFunctionsOfRuns 8 3 := by
  rw [mem_flatParkingFunctionsOfRuns]
  exact ⟨isParkingFunction_witness_eight, by decide, by decide⟩

/-- Section 2 example (`7654321`): `![6, 5, 4, 3, 2, 1, 0]` is a parking function. -/
theorem isParkingFunction_witness_seven_dec :
    IsParkingFunction (![6, 5, 4, 3, 2, 1, 0] : Fin 7 → Fin 7) := by
  rw [isParkingFunction_iff]
  decide

/-- Section 2 example (`7654321`): `![6, 5, 4, 3, 2, 1, 0]` is not flattened and has `7` runs. -/
theorem witness_seven_dec_notMem_flatParkingFunctions :
    (![6, 5, 4, 3, 2, 1, 0] : Fin 7 → Fin 7) ∉ flatParkingFunctions 7 ∧
      runCount (![6, 5, 4, 3, 2, 1, 0] : Fin 7 → Fin 7) = 7 := by
  rw [mem_flatParkingFunctions]
  exact ⟨fun ⟨_, hf⟩ ↦ (by decide : ¬ IsFlattened (![6, 5, 4, 3, 2, 1, 0] : Fin 7 → Fin 7)) hf,
    by decide⟩

private theorem card_flatParkingFunctions_eq_sum (n : ℕ) :
    (flatParkingFunctions n).card =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1), (flatParkingFunctionsOfRuns n k).card := by
  simp only [flatParkingFunctionsOfRuns_def]
  exact Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → Fin n ↦ runCount x)
    (s := flatParkingFunctions n) (t := Finset.range ((n + 1) / 2 + 1))
    fun x hx ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (runCount_le_of_mem_flatParkingFunctions hx))

private theorem card_flatParkingFunctionsOfRuns_zero_pos (n : ℕ) (hn : 1 ≤ n) :
    (flatParkingFunctionsOfRuns n 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hpos := runCount_pos_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) x
  rw [(mem_flatParkingFunctionsOfRuns.mp hx).2.2] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Table 1 check (`n = 1`): `|(flatParkingFunctionsOfRuns 1 1)| = 1`. -/
theorem card_flatParkingFunctionsOfRuns_one_one :
    (flatParkingFunctionsOfRuns 1 1).card = 1 := by
  rw [card_flatParkingFunctionsOfRuns_one le_rfl, catalan_one]

/-- Table 1 check (`n = 1`): `|(flatParkingFunctions 1)| = 1`. -/
theorem card_flatParkingFunctions_one : (flatParkingFunctions 1).card = 1 := by
  rw [card_flatParkingFunctions_eq_sum 1, show (1 + 1) / 2 + 1 = 2 by decide]
  simp [Finset.sum_range_succ, card_flatParkingFunctionsOfRuns_zero_pos 1 le_rfl,
    card_flatParkingFunctionsOfRuns_one_one]

/-- Table 1 check (`n = 2`): `|(flatParkingFunctionsOfRuns 2 1)| = 2`. -/
theorem card_flatParkingFunctionsOfRuns_two_one :
    (flatParkingFunctionsOfRuns 2 1).card = 2 := by
  rw [card_flatParkingFunctionsOfRuns_one (by omega), catalan_two]

/-- Table 1 check (`n = 2`): `|(flatParkingFunctions 2)| = 2`. -/
theorem card_flatParkingFunctions_two : (flatParkingFunctions 2).card = 2 := by
  rw [card_flatParkingFunctions_eq_sum 2, show (2 + 1) / 2 + 1 = 2 by decide]
  simp [Finset.sum_range_succ, card_flatParkingFunctionsOfRuns_zero_pos 2 (by decide),
    card_flatParkingFunctionsOfRuns_two_one]

/-- Table 1 check (`n = 3`): `|(flatParkingFunctionsOfRuns 3 1)| = 5`. -/
theorem card_flatParkingFunctionsOfRuns_three_one :
    (flatParkingFunctionsOfRuns 3 1).card = 5 := by
  rw [card_flatParkingFunctionsOfRuns_one (by omega), catalan_three]

/-- Explicit enumeration of `flatParkingFunctionsOfRuns 3 2`. -/
theorem flatParkingFunctionsOfRuns_three_two_eq :
    flatParkingFunctionsOfRuns 3 2 = {![0, 1, 0], ![0, 2, 0], ![0, 2, 1]} := by
  ext x
  rw [mem_flatParkingFunctionsOfRuns, isParkingFunction_iff]
  have hx : x = ![x 0, x 1, x 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hx]
  have hmem : ∀ a b c : Fin 3,
      ((∀ j : Fin 3,
          j.1 + 1 ≤ (Finset.univ.filter fun i : Fin 3 ↦ (![a, b, c] : Fin 3 → Fin 3) i ≤ j).card) ∧
        IsFlattened (![a, b, c] : Fin 3 → Fin 3) ∧
        runCount (![a, b, c] : Fin 3 → Fin 3) = 2) ↔
      (![a, b, c] : Fin 3 → Fin 3) ∈
        ({![0, 1, 0], ![0, 2, 0], ![0, 2, 1]} : Finset (Fin 3 → Fin 3)) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact hmem (x 0) (x 1) (x 2)

/-- Table 1 check (`n = 3`): `|(flatParkingFunctionsOfRuns 3 2)| = 3`. -/
theorem card_flatParkingFunctionsOfRuns_three_two :
    (flatParkingFunctionsOfRuns 3 2).card = 3 := by
  rw [flatParkingFunctionsOfRuns_three_two_eq]
  decide

/-- Table 1 check (`n = 3`): `|(flatParkingFunctions 3)| = 8`. -/
theorem card_flatParkingFunctions_three : (flatParkingFunctions 3).card = 8 := by
  rw [card_flatParkingFunctions_eq_sum 3, show (3 + 1) / 2 + 1 = 3 by decide]
  simp [Finset.sum_range_succ, card_flatParkingFunctionsOfRuns_zero_pos 3 (by decide),
    card_flatParkingFunctionsOfRuns_three_one, card_flatParkingFunctionsOfRuns_three_two]

end

end Papers.arxiv_2210_14206
