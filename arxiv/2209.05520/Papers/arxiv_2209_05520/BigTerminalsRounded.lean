module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.BigTerminalsAlg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm for Big Terminals Only (Section 4 & Theorem 2)

Formalizes Section 4 (`main.tex:320-405`) and Theorem 2 (`main.tex:127-130`) of
Grandoni–Mathieu–Zhou:

- `BigParams.roundedInstance`: the rounded CVRP instance `I'` produced by Algorithm 1 after
  moving terminals to closest polar centers and adaptively rounding demands in `G` groups.
- `lem_big_demands_1` (Lemma 7, `main.tex:356-382`): `opt I' ≤ (1 + δ) * opt I`.
- `lem_big_demands_2` (Lemma 8, `main.tex:385-395`): polynomial-time `(1 + η)`-optimal solution
  of `I'` via `algBigTerminals` (using integer-scaled distances to avoid sum-of-square-roots
  comparison), together with exact existence of an optimal solution `S'` to `I'`.
- `lem_big_demands_conversion` (Lemma 9, `main.tex:397-403`):
  `solCost I S ≤ (1 + δ / 2) * solCost I' S`.
- `lem_big_demands_general_C` & `lem_big_demands` (Lemma 6, `main.tex:325-328`): polynomial-time
  `(1 + ε)`-approximation for big bounded-distance instances (also parameterized by arbitrary
  ratio bound `C ≥ 1` for reuse in Section 5.1).
- `thm_big_demands` (Theorem 2, `main.tex:127-130`): polynomial-time `(1 + ε)`-approximation
  scheme for all big-terminal unsplittable Euclidean CVRP instances for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Structural Properties of `BigParams` Partitions and Rounded Instance `I'` -/

namespace BigParams

private theorem list_flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a List.mem_cons_self, ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))]
    ring

theorem typedGroups_length (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    (bp.typedGroups x dminHat).length = bp.numTypes := by
  rw [typedGroups_eq, numTypes_eq]
  rw [list_flatMap_length_const _ _ bp.G (fun _ _ => by simp), List.length_range]

theorem typedBuckets_length (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    (bp.typedBuckets x dminHat).length = bp.numTypes := by
  simp [typedBuckets_eq, typedGroups_length]

theorem typedDemands_length (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    (bp.typedDemands x dminHat).length = bp.numTypes := by
  simp [typedDemands_eq, typedGroups_length]

theorem typedPositions_length (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) :
    (bp.typedPositions depot dminHat).length = bp.numTypes := by
  simp [typedPositions_eq]

/-- Sorted list of `(origIdx, demand)` entries assigned to center `c`. -/
@[expose] def centerSorted (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) (c : ℕ) :
    List (ℕ × ℚ) :=
  let entries := x.2.zipIdx.map fun p =>
    (bp.closestCenterIdx x.1 dminHat p.1.1, (p.2, p.1.2))
  sortByKey Prod.snd ((entries.filter fun e => decide (e.1 = c)).map Prod.snd)

theorem typedGroups_getElem (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ)
    {c g : ℕ} (hc : c < bp.numCenters) (hg : g < bp.G) :
    (bp.typedGroups x dminHat)[c * bp.G + g]'(by
      rw [typedGroups_length]; unfold numTypes
      have : (c + 1) * bp.G ≤ bp.numCenters * bp.G := Nat.mul_le_mul_right bp.G (by omega)
      nlinarith) = takeGroup bp.G (bp.centerSorted x dminHat c) g := by
  have hgen : ∀ (n : ℕ) (f : ℕ → List (List (ℕ × ℚ)))
      (hf : ∀ k < n, (f k).length = bp.G) {c g : ℕ} (hc : c < n) (hg : g < bp.G),
        ((List.range n).flatMap f)[c * bp.G + g]'(by
          rw [list_flatMap_length_const _ _ bp.G (fun k hk => hf k (List.mem_range.mp hk)),
            List.length_range]
          have : (c + 1) * bp.G ≤ n * bp.G := Nat.mul_le_mul_right bp.G (by omega)
          nlinarith) = (f c)[g]'(by rw [hf c hc]; exact hg) := by
    intro n f hf
    induction n with
    | zero => intro c _ hc; omega
    | succ n ih =>
      intro c g hc hg
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen_l : ((List.range n).flatMap f).length = n * bp.G := by
        rw [list_flatMap_length_const _ _ bp.G
          (fun k hk => hf k (Nat.lt_succ_of_lt (List.mem_range.mp hk))), List.length_range]
      by_cases hcn : c < n
      · have hlt : c * bp.G + g < ((List.range n).flatMap f).length := by
          rw [hlen_l]
          have : (c + 1) * bp.G ≤ n * bp.G := Nat.mul_le_mul_right bp.G (by omega)
          nlinarith
        rw [List.getElem_append_left hlt]
        exact ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)) hcn hg
      · have hce : c = n := by omega
        subst hce
        have hge : ((List.range c).flatMap f).length ≤ c * bp.G + g := by omega
        rw [List.getElem_append_right hge]
        congr 1; omega
  have h := hgen bp.numCenters
    (fun c => (List.range bp.G).map fun g => takeGroup bp.G (bp.centerSorted x dminHat c) g)
    (fun _ _ => by simp) hc hg
  simpa [typedGroups_eq, centerSorted] using h

theorem typedGroups_flatten_perm (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    (bp.typedGroups x dminHat).flatten.Perm
      (x.2.zipIdx.map fun p => (p.2, p.1.2)) := by
  let entries := x.2.zipIdx.map fun p =>
    (bp.closestCenterIdx x.1 dminHat p.1.1, (p.2, p.1.2))
  have hflat : (bp.typedGroups x dminHat).flatten =
      (List.range bp.numCenters).flatMap fun c => bp.centerSorted x dminHat c := by
    dsimp only [centerSorted]; rw [typedGroups_eq]
    have hfl_fm : ∀ (L : List ℕ) (f : ℕ → List (List (ℕ × ℚ))),
        (L.flatMap f).flatten = L.flatMap fun a => (f a).flatten := by
      intro L f; induction L with
      | nil => simp
      | cons a as ih => simp only [List.flatMap_cons, List.flatten_append, ih]
    rw [hfl_fm]
    refine List.flatMap_congr fun c _ => ?_
    exact takeGroup_flatten_eq bp.hG _
  rw [hflat]
  have hp1 : ((List.range bp.numCenters).flatMap fun c => bp.centerSorted x dminHat c).Perm
      ((List.range bp.numCenters).flatMap fun c =>
        (entries.filter fun e => decide (e.1 = c)).map Prod.snd) := by
    have hgen : ∀ L : List ℕ,
        (L.flatMap fun c => bp.centerSorted x dminHat c).Perm
          (L.flatMap fun c => (entries.filter fun e => decide (e.1 = c)).map Prod.snd) := by
      intro L; induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons]
        exact (sortByKey_perm Prod.snd _).append ih
    exact hgen _
  have hp2 : ((List.range bp.numCenters).flatMap fun c =>
        entries.filter fun e => decide (e.1 = c)).Perm entries := by
    rw [List.perm_iff_count]
    intro e
    have hsum : ∀ R : List ℕ,
        (R.flatMap fun c => entries.filter fun y => decide (y.1 = c)).count e =
          (R.map fun c => (entries.filter fun y => decide (y.1 = c)).count e).sum := by
      intro R; induction R with
      | nil => simp
      | cons a as ih => simp [List.count_append, ih]
    rw [hsum]
    by_cases he : e ∈ entries
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      have hlt : bp.closestCenterIdx x.1 dminHat p.1.1 < bp.numCenters :=
        bp.closestCenterIdx_lt x.1 dminHat p.1.1
      have hterm : ∀ c ∈ List.range bp.numCenters,
          (entries.filter fun y => decide (y.1 = c)).count
            (bp.closestCenterIdx x.1 dminHat p.1.1, (p.2, p.1.2)) =
            if c = bp.closestCenterIdx x.1 dminHat p.1.1 then
              entries.count (bp.closestCenterIdx x.1 dminHat p.1.1, (p.2, p.1.2)) else 0 := by
        intro c _
        by_cases h1 : c = bp.closestCenterIdx x.1 dminHat p.1.1
        · subst h1; simp [List.count_filter]
        · simp only [h1, ↓reduceIte, List.count_eq_zero]
          intro hmem
          exact h1 (of_decide_eq_true (List.mem_filter.mp hmem).2).symm
      rw [← List.sum_toFinset _ List.nodup_range,
        Finset.sum_congr rfl (fun c hc => hterm c (List.mem_toFinset.mp hc)),
        Finset.sum_ite_eq' (List.range bp.numCenters).toFinset _]
      simp [List.mem_toFinset, hlt]
    · have hzero : ∀ c ∈ List.range bp.numCenters,
          (entries.filter fun y => decide (y.1 = c)).count e = 0 := fun c _ =>
        List.count_eq_zero.mpr fun hmem => he (List.mem_filter.mp hmem).1
      rw [← List.sum_toFinset _ List.nodup_range,
        Finset.sum_congr rfl (fun c hc => hzero c (List.mem_toFinset.mp hc)),
        Finset.sum_const_zero, List.count_eq_zero.mpr he]
  have hp3 := hp2.map Prod.snd
  rw [List.map_flatMap] at hp3
  have hent_snd : entries.map Prod.snd = x.2.zipIdx.map fun p => (p.2, p.1.2) := by
    simp [entries, List.map_map, Function.comp_def]
  exact hp1.trans (hp3.trans (by rw [hent_snd]))

theorem typedBuckets_flatten_perm (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    (bp.typedBuckets x dminHat).flatten.Perm (List.range x.2.length) := by
  have hfm : ∀ (L : List (List (ℕ × ℚ))),
      (L.map (List.map Prod.fst)).flatten = L.flatten.map Prod.fst := by
    intro L; induction L with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  rw [typedBuckets_eq]
  rw [hfm]
  have hp := (bp.typedGroups_flatten_perm x dminHat).map Prod.fst
  have hrhs : (x.2.zipIdx.map fun p => (p.2, p.1.2)).map Prod.fst = List.range x.2.length := by
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  rwa [hrhs] at hp

theorem typedBuckets_flatten_nodup (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    (bp.typedBuckets x dminHat).flatten.Nodup :=
  (bp.typedBuckets_flatten_perm x dminHat).nodup_iff.mpr List.nodup_range

/-- Unique terminal type `τ ∈ {0, ..., numTypes - 1}` of terminal `i < x.2.length`. -/
@[expose] def typeOf (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) (i : ℕ) : ℕ :=
  (bp.typedBuckets x dminHat).findIdx fun b => decide (i ∈ b)

theorem typeOf_spec (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ)
    {i : ℕ} (hi : i < x.2.length) :
    bp.typeOf x dminHat i < bp.numTypes ∧
      i ∈ (bp.typedBuckets x dminHat).getD (bp.typeOf x dminHat i) [] ∧
      ∀ τ < bp.numTypes, i ∈ (bp.typedBuckets x dminHat).getD τ [] →
        τ = bp.typeOf x dminHat i := by
  set B := bp.typedBuckets x dminHat
  have hlen : B.length = bp.numTypes := bp.typedBuckets_length x dminHat
  have hmem_flat : i ∈ B.flatten :=
    (bp.typedBuckets_flatten_perm x dminHat).mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨b0, hb0_mem, hi_b0⟩ := List.mem_flatten.mp hmem_flat
  have hex : ∃ b ∈ B, decide (i ∈ b) = true := ⟨b0, hb0_mem, decide_eq_true hi_b0⟩
  have hlt : B.findIdx (fun b => decide (i ∈ b)) < B.length := List.findIdx_lt_length.mpr hex
  have hlt' : bp.typeOf x dminHat i < bp.numTypes := hlen ▸ hlt
  have hsat : i ∈ B[bp.typeOf x dminHat i]'hlt :=
    of_decide_eq_true (List.findIdx_getElem (w := hlt))
  have hlt_t : bp.typeOf x dminHat i < B.length := hlt
  have hmem_getD : i ∈ B.getD (bp.typeOf x dminHat i) [] := by
    rw [getD_of_lt _ _ hlt_t]; exact hsat
  refine ⟨hlt', hmem_getD, ?_⟩
  intro τ hτ hiτ
  have hτB : τ < B.length := hlen.symm ▸ hτ
  rw [getD_of_lt _ _ hτB] at hiτ
  by_contra hne
  have hnd := bp.typedBuckets_flatten_nodup x dminHat
  -- Two distinct indices in `B` both contain `i`, contradicting `B.flatten.Nodup`.
  have hdisj : ∀ (L : List (List ℕ)), L.flatten.Nodup →
      ∀ {p q : ℕ} (hp : p < L.length) (hq : q < L.length),
        p ≠ q → i ∈ L[p]'hp → i ∉ L[q]'hq := by
    intro L
    induction L with
    | nil => intro _ p _ hp; simp at hp
    | cons a as ih =>
      intro hndL p q hp hq hpq hip hiq
      rw [List.flatten_cons, List.nodup_append] at hndL
      cases p with
      | zero =>
        cases q with
        | zero => exact hpq rfl
        | succ q =>
          exact hndL.2.2 i hip i (List.mem_flatten.mpr ⟨as[q]'(by simpa using hq),
            List.getElem_mem _, hiq⟩) rfl
      | succ p =>
        cases q with
        | zero =>
          exact hndL.2.2 i hiq i (List.mem_flatten.mpr ⟨as[p]'(by simpa using hp),
            List.getElem_mem _, hip⟩) rfl
        | succ q =>
          exact ih hndL.2.1 (by simpa using hp) (by simpa using hq) (by omega) hip hiq
  exact hdisj B hnd hτB hlt hne hiτ hsat

theorem mem_typedGroups_of_typeOf (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ)
    {i : ℕ} (hi : i < x.2.length) :
    let τ := bp.typeOf x dminHat i
    (i, (x.2[i]'hi).2) ∈ (bp.typedGroups x dminHat).getD τ [] ∧
      τ / bp.G = bp.closestCenterIdx x.1 dminHat (x.2[i]'hi).1 := by
  intro τ
  have hsp := bp.typeOf_spec x dminHat hi
  have hτ_lt : τ < bp.numTypes := hsp.1
  have hτ_grp : τ < (bp.typedGroups x dminHat).length := by
    rw [typedGroups_length]; exact hτ_lt
  have hmem_b : i ∈ ((bp.typedGroups x dminHat)[τ]'hτ_grp).map Prod.fst := by
    have h1 := hsp.2.1
    rw [getD_of_lt _ _ (by rw [typedBuckets_length]; exact hτ_lt)] at h1
    simpa [typedBuckets_eq] using h1
  obtain ⟨⟨i', d'⟩, hmem_g, rfl⟩ := List.mem_map.mp hmem_b
  have hc_lt : τ / bp.G < bp.numCenters := by
    rw [numTypes_eq] at hτ_lt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hg_lt : τ % bp.G < bp.G := Nat.mod_lt τ (by have := bp.hG; omega)
  have hdiv : (τ / bp.G) * bp.G + τ % bp.G = τ := by
    have := Nat.div_add_mod τ bp.G; linarith
  have hgrp_eq : (bp.typedGroups x dminHat)[τ]'hτ_grp =
      takeGroup bp.G (bp.centerSorted x dminHat (τ / bp.G)) (τ % bp.G) := by
    have h := bp.typedGroups_getElem x dminHat hc_lt hg_lt
    simpa [hdiv] using h
  rw [hgrp_eq] at hmem_g
  have hmem_qc : (i', d') ∈ bp.centerSorted x dminHat (τ / bp.G) :=
    (List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hmem_g)
  have hmem_flt : (i', d') ∈ ((x.2.zipIdx.map fun p =>
      (bp.closestCenterIdx x.1 dminHat p.1.1, (p.2, p.1.2))).filter
        fun e => decide (e.1 = τ / bp.G)).map Prod.snd :=
    (sortByKey_perm Prod.snd _).mem_iff.mp hmem_qc
  obtain ⟨e, he_flt, he_snd⟩ := List.mem_map.mp hmem_flt
  have he_c : e.1 = τ / bp.G := of_decide_eq_true (List.mem_filter.mp he_flt).2
  obtain ⟨p, hp_zi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he_flt).1
  obtain ⟨idx, hidx, hget_zi⟩ := List.getElem_of_mem hp_zi
  simp only [List.length_zipIdx] at hidx
  simp only [List.getElem_zipIdx, Nat.zero_add] at hget_zi
  have hp_eq : p = (x.2[idx]'hidx, idx) := hget_zi.symm
  subst hp_eq
  simp only [Prod.mk.injEq] at he_snd
  obtain ⟨rfl, rfl⟩ := he_snd
  refine ⟨?_, he_c.symm⟩
  rw [getD_of_lt _ _ hτ_grp, hgrp_eq]
  exact hmem_g

theorem typedDemands_bounds (bp : BigParams) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (dminHat : ℚ) (τ : ℕ) :
    (0 : ℚ) ≤ (bp.typedDemands x dminHat).getD τ 0 ∧
      (bp.typedDemands x dminHat).getD τ 0 ≤ 1 := by
  by_cases hτ : τ < (bp.typedGroups x dminHat).length
  · rw [getD_of_lt _ _ (by simp [typedDemands_eq, hτ])]
    simp only [typedDemands_eq, List.getElem_map]
    set grp := (bp.typedGroups x dminHat)[τ]'hτ
    cases hgrp : grp using List.reverseRecOn with
    | nil => simp
    | append_singleton xs a =>
      have hlast : (xs ++ [a]).getLastD (0, 0) = a := by simp
      rw [hlast]
      have ha_mem : a ∈ (bp.typedGroups x dminHat).flatten :=
        List.mem_flatten.mpr ⟨grp, List.getElem_mem hτ, by rw [hgrp]; simp⟩
      have ha_zi := (bp.typedGroups_flatten_perm x dminHat).mem_iff.mp ha_mem
      obtain ⟨p, hp_zi, ha_eq⟩ := List.mem_map.mp ha_zi
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp_zi
      simp only [List.length_zipIdx] at hk
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      have ha2 : a.2 = (x.2[k]'hk).2 := by rw [← ha_eq, ← hget]
      rw [ha2]
      exact hx _ (List.getElem_mem hk)
  · rw [getD_of_ge _ _ (by simp [typedDemands_eq]; omega)]
    exact ⟨le_rfl, zero_le_one⟩

theorem demand_le_typedDemand (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ)
    {i : ℕ} (hi : i < x.2.length) :
    (x.2[i]'hi).2 ≤ (bp.typedDemands x dminHat).getD (bp.typeOf x dminHat i) 0 := by
  set τ := bp.typeOf x dminHat i
  have hsp := bp.typeOf_spec x dminHat hi
  have hτ_lt : τ < bp.numTypes := hsp.1
  have hτ_grp : τ < (bp.typedGroups x dminHat).length := by rw [typedGroups_length]; exact hτ_lt
  have hmem := (bp.mem_typedGroups_of_typeOf x dminHat hi).1
  rw [getD_of_lt _ _ hτ_grp] at hmem
  have hc_lt : τ / bp.G < bp.numCenters := by
    rw [numTypes_eq] at hτ_lt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hg_lt : τ % bp.G < bp.G := Nat.mod_lt τ (by have := bp.hG; omega)
  have hdiv : (τ / bp.G) * bp.G + τ % bp.G = τ := by have := Nat.div_add_mod τ bp.G; linarith
  have hgrp_eq : (bp.typedGroups x dminHat)[τ]'hτ_grp =
      takeGroup bp.G (bp.centerSorted x dminHat (τ / bp.G)) (τ % bp.G) := by
    simpa [hdiv] using bp.typedGroups_getElem x dminHat hc_lt hg_lt
  rw [getD_of_lt _ _ (by rw [typedDemands_length]; exact hτ_lt)]
  simp only [typedDemands_eq, List.getElem_map]
  rw [hgrp_eq] at hmem ⊢
  exact takeGroup_le_getLast (sortByKey_pairwise Prod.snd _) _ hmem (0, 0)

/-- The rounded CVRP instance `I'` produced by Algorithm 1 (`main.tex:343`): every terminal `v`
is placed at its closest rational polar center and assigned its adaptively rounded group demand. -/
@[expose] noncomputable def roundedInstance (bp : BigParams) (x : RatCVRPInput)
    (hx : x.ValidNonneg) (dminHat : ℚ) : CVRPInstance where
  n := x.2.length
  depot := ratPointToPlane x.1
  pos := fun v => ratPointToPlane ((bp.typedPositions x.1 dminHat).getD
    (bp.typeOf x dminHat v.1) x.1)
  demand := fun v => (((bp.typedDemands x dminHat).getD (bp.typeOf x dminHat v.1) 0 : ℚ) : ℝ)
  demand_nonneg := fun v => by
    exact_mod_cast (bp.typedDemands_bounds x hx dminHat (bp.typeOf x dminHat v.1)).1
  demand_le_one := fun v => by
    exact_mod_cast (bp.typedDemands_bounds x hx dminHat (bp.typeOf x dminHat v.1)).2

theorem demand_le_roundedInstance (bp : BigParams) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (dminHat : ℚ) (v : Fin x.2.length) :
    (x.toInstance hx).demand v ≤ (bp.roundedInstance x hx dminHat).demand v := by
  change ((x.2[v.1]'v.2).2 : ℝ) ≤
    (((bp.typedDemands x dminHat).getD (bp.typeOf x dminHat v.1) 0 : ℚ) : ℝ)
  exact_mod_cast bp.demand_le_typedDemand x dminHat v.2

theorem demandNat_le_roundedInstance (bp : BigParams) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (dminHat : ℚ) {i : ℕ} (hi : i < x.2.length) :
    (x.toInstance hx).demandNat i ≤ (bp.roundedInstance x hx dminHat).demandNat i := by
  rw [(x.toInstance hx).demandNat_of_lt hi, (bp.roundedInstance x hx dminHat).demandNat_of_lt hi]
  exact bp.demand_le_roundedInstance x hx dminHat ⟨i, hi⟩

theorem feasible_of_feasible_rounded (bp : BigParams) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (dminHat : ℚ) {S : CVRPSolution} (hS : Feasible (bp.roundedInstance x hx dminHat) S) :
    Feasible (x.toInstance hx) S := by
  refine ⟨hS.nonempty_tours, hS.covers_exact, fun t ht => ?_⟩
  rw [tourDemand_eq]
  have hle : (t.map (x.toInstance hx).demandNat).sum ≤
      (t.map (bp.roundedInstance x hx dminHat).demandNat).sum :=
    List.sum_le_sum fun i hi => bp.demandNat_le_roundedInstance x hx dminHat (hS.mem_lt ht hi)
  have hcap := hS.cap t ht
  rw [tourDemand_eq] at hcap
  exact hle.trans hcap

theorem dist_to_roundedInstance_le {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (bp : BigParams) (hrp : bp.rp = RatPolarParams.ofEpsC ε C)
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hDmin : 0 < (x.toInstance hx).minDist hpos)
    (hDmax : (x.toInstance hx).maxDist hpos ≤ C * (x.toInstance hx).minDist hpos)
    (v : Fin x.2.length) :
    let dminHat := ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)
    dist ((x.toInstance hx).pos v) ((bp.roundedInstance x hx dminHat).pos v) ≤
      ε ^ 2 * (x.toInstance hx).minDist hpos / 4 := by
  rcases bp with ⟨rp, Gp, hGp, Lp, hLp, precp, hprecp⟩
  dsimp only at hrp ⊢
  subst hrp
  set bp : BigParams := ⟨RatPolarParams.ofEpsC ε C, Gp, hGp, Lp, hLp, precp, hprecp⟩
  set dminHat := ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)
  set I := x.toInstance hx
  set Dmin := I.minDist hpos
  set Dmax := I.maxDist hpos
  have hdminSq : (minRatSqDist x : ℝ) = Dmin ^ 2 := minRatSqDist_eq_minDist_sq x hx hpos
  have hprops := RatPolarParams.ofEpsC_grid_props hε0 hε1 hC hDmin hDmax x.1 hdminSq
  obtain ⟨hd, hrad0, hrad_last, hrad_step, hang_step⟩ := hprops
  set G := bp.rp.toPolarGrid x.1 dminHat hd
  have hp_min : Dmin ≤ dist (I.pos v) G.depot :=
    (I.minDist_le hpos v).trans_eq (I.depotDist_eq v)
  have hp_max : dist (I.pos v) G.depot ≤ Dmax :=
    (I.depotDist_eq v).symm.trans_le (I.le_maxDist hpos v)
  obtain ⟨idx_close, hclose⟩ :=
    G.exists_close_pt hDmin hε0 hε1 hC hDmax hrad0 hrad_last hrad_step hang_step hp_min hp_max
  -- Show `(bp.roundedInstance x hx dminHat).pos v = G.pt closestIdx`
  set τ := bp.typeOf x dminHat v.1
  have hτ_lt : τ < bp.numTypes := (bp.typeOf_spec x dminHat v.2).1
  have hc_eq : τ / bp.G = bp.closestCenterIdx x.1 dminHat (x.2[v.1]'v.2).1 :=
    (bp.mem_typedGroups_of_typeOf x dminHat v.2).2
  set best := bp.rp.closestRatCenter x.1 dminHat (x.2[v.1]'v.2).1
  have hbest_mem : best ∈ bp.rp.allIdxs :=
    (bp.rp.mem_allIdxs_iff _).mpr (bp.rp.closestRatCenter_lt x.1 dminHat (x.2[v.1]'v.2).1)
  have hc_lt : bp.closestCenterIdx x.1 dminHat (x.2[v.1]'v.2).1 < bp.rp.allIdxs.length :=
    List.idxOf_lt_length_iff.mpr hbest_mem
  have hidx_get : bp.rp.allIdxs[bp.closestCenterIdx x.1 dminHat (x.2[v.1]'v.2).1]'hc_lt = best :=
    List.getElem_idxOf hc_lt
  have hpos_eq : (bp.roundedInstance x hx dminHat).pos v =
      ratPointToPlane (bp.rp.ratCenter x.1 dminHat best.1 best.2) := by
    change ratPointToPlane ((bp.typedPositions x.1 dminHat).getD τ x.1) = _
    rw [getD_of_lt _ _ (by rw [typedPositions_length]; exact hτ_lt)]
    simp only [typedPositions_eq, List.getElem_map, List.getElem_range, hc_eq]
    rw [getD_of_lt _ _ (by simp [centerPoints_eq, hc_lt])]
    simp only [centerPoints_eq, List.getElem_map, hidx_get]
  have hbest_lt := bp.rp.closestRatCenter_lt x.1 dminHat (x.2[v.1]'v.2).1
  have hpt_eq : ratPointToPlane (bp.rp.ratCenter x.1 dminHat best.1 best.2) =
      G.pt (⟨best.1, hbest_lt.1⟩, ⟨best.2, hbest_lt.2⟩) :=
    bp.rp.ratPointToPlane_ratCenter x.1 dminHat hd (⟨best.1, hbest_lt.1⟩, ⟨best.2, hbest_lt.2⟩)
  rw [hpos_eq, hpt_eq]
  have hmin := bp.rp.closestRatCenter_min_dist x.1 dminHat hd (x.2[v.1]'v.2).1 idx_close
  exact hmin.trans hclose

/-! ### Integer-Scaled Tour-Points Cost Bounds -/

private theorem walkCostPoints_eq_zip_sum_aux (O p0 : RatPoint) (ps : List RatPoint) :
    tourCostPoints (ratPointToPlane O) ((p0 :: ps).map ratPointToPlane) =
      dist (ratPointToPlane O) (ratPointToPlane p0) +
        (((p0 :: ps).zip (ps ++ [O])).map
          fun e => dist (ratPointToPlane e.1) (ratPointToPlane e.2)).sum := by
  rw [List.map_cons, tourCostPoints_cons, walkCostPoints_cons]
  congr 1
  induction ps generalizing p0 with
  | nil => simp
  | cons p1 ps ih =>
    simp only [List.map_cons, walkCostPoints_cons, List.cons_append, List.zip_cons_cons,
      List.sum_cons]
    rw [ih p1]

theorem intTourPointsCost_bounds {M D : ℕ} (hM : 2 ≤ M) (hD : 1 ≤ D)
    (depot : RatPoint) (hdep1 : depot.1.den ∣ D) (hdep2 : depot.2.den ∣ D)
    (pts : List RatPoint) (hpts : ∀ p ∈ pts, p.1.den ∣ D ∧ p.2.den ∣ D) :
    (1 - 1 / (M : ℝ)) * ((M : ℝ) * (D : ℝ)) *
        tourCostPoints (ratPointToPlane depot) (pts.map ratPointToPlane) ≤
      (intTourPointsCost M D depot pts : ℝ) ∧
    (intTourPointsCost M D depot pts : ℝ) ≤
      ((M : ℝ) * (D : ℝ)) *
        tourCostPoints (ratPointToPlane depot) (pts.map ratPointToPlane) := by
  cases pts with
  | nil => simp [intTourPointsCost]
  | cons p0 ps =>
    have htour := walkCostPoints_eq_zip_sum_aux depot p0 ps
    have hint : (intTourPointsCost M D depot (p0 :: ps) : ℝ) =
        (intScaledDist M D depot p0 : ℝ) +
          (((p0 :: ps).zip (ps ++ [depot])).map
            fun e => (intScaledDist M D e.1 e.2 : ℝ)).sum := by
      unfold intTourPointsCost
      simp [List.map_map, Function.comp_def]
    have hp0 := hpts p0 List.mem_cons_self
    have hfirst := intScaledDist_bounds hM hD hdep1 hdep2 hp0.1 hp0.2
    have hedges : ∀ e ∈ (p0 :: ps).zip (ps ++ [depot]),
        (1 - 1 / (M : ℝ)) * ((M : ℝ) * (D : ℝ)) *
            dist (ratPointToPlane e.1) (ratPointToPlane e.2) ≤
          (intScaledDist M D e.1 e.2 : ℝ) ∧
        (intScaledDist M D e.1 e.2 : ℝ) ≤
          ((M : ℝ) * (D : ℝ)) * dist (ratPointToPlane e.1) (ratPointToPlane e.2) := by
      intro e he
      have h1 := hpts e.1 (List.of_mem_zip he).1
      have h2 : e.2.1.den ∣ D ∧ e.2.2.den ∣ D := by
        rcases List.mem_append.mp (List.of_mem_zip he).2 with hm | hm
        · exact hpts e.2 (List.mem_cons_of_mem _ hm)
        · rw [List.mem_singleton.mp hm]; exact ⟨hdep1, hdep2⟩
      exact intScaledDist_bounds hM hD h1.1 h1.2 h2.1 h2.2
    have hsum_lo : (1 - 1 / (M : ℝ)) * ((M : ℝ) * (D : ℝ)) *
        (((p0 :: ps).zip (ps ++ [depot])).map
          fun e => dist (ratPointToPlane e.1) (ratPointToPlane e.2)).sum ≤
        (((p0 :: ps).zip (ps ++ [depot])).map
          fun e => (intScaledDist M D e.1 e.2 : ℝ)).sum := by
      rw [list_sum_mul_left_real, List.map_map]
      exact List.sum_le_sum fun e he => (hedges e he).1
    have hsum_hi :
        (((p0 :: ps).zip (ps ++ [depot])).map
          fun e => (intScaledDist M D e.1 e.2 : ℝ)).sum ≤
        ((M : ℝ) * (D : ℝ)) *
          (((p0 :: ps).zip (ps ++ [depot])).map
            fun e => dist (ratPointToPlane e.1) (ratPointToPlane e.2)).sum := by
      rw [list_sum_mul_left_real, List.map_map]
      exact List.sum_le_sum fun e he => (hedges e he).2
    rw [htour, hint]
    constructor <;> linarith

/-! ### Lemma 8 (`lem:big-demands-2`, `main.tex:385-395`): Solving the Rounded Instance `I'` -/

theorem tour_len_le_of_allBig {ε : ℝ} (hε : 0 < ε) {I : CVRPInstance}
    (hbig : AllBig ε I) {S : CVRPSolution} (hS : Feasible I S) {t : List ℕ} (ht : t ∈ S) :
    t.length ≤ Nat.floor (1 / ε) := by
  have hsum : (t.length : ℝ) * ε ≤ tourDemand I t := by
    rw [tourDemand_eq]
    have h1 : (t.map fun _ => ε).sum ≤ (t.map I.demandNat).sum :=
      List.sum_le_sum fun i hi => by
        have hilt := hS.mem_lt ht hi
        rw [I.demandNat_of_lt hilt]
        exact hbig ⟨i, hilt⟩
    simpa [List.sum_replicate, nsmul_eq_mul] using h1
  have hle : (t.length : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    exact hsum.trans (hS.cap t ht)
  exact Nat.le_floor hle

private theorem list_count_flatMap_replicate {α : Type*} [DecidableEq α]
    (L : List (List α × ℕ)) (a : α) :
    ((L.flatMap fun p => List.replicate p.2 p.1).flatten).count a =
      (L.map fun p => p.2 * p.1.count a).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.count_append, List.map_cons,
      List.sum_cons, ih]
    congr 1
    induction p.2 with
    | zero => simp
    | succ k ihk =>
      simp only [List.replicate_succ, List.flatten_cons, List.count_append, ihk]
      ring

private theorem sum_count_mul_eq_count {α : Type*} [DecidableEq α]
    (U : List (List α)) (hU : U.Nodup) (S : List (List α))
    (hsub : ∀ t ∈ S, t ∈ U) (a : α) :
    (U.map fun w => S.count w * w.count a).sum = S.flatten.count a := by
  induction S with
  | nil => simp
  | cons t ts ih =>
    have htU : t ∈ U := hsub t List.mem_cons_self
    have hts : ∀ w ∈ ts, w ∈ U := fun w hw => hsub w (List.mem_cons_of_mem _ hw)
    rw [List.flatten_cons, List.count_append, ← ih hts]
    have hsplit : (U.map fun w => (t :: ts).count w * w.count a).sum =
        (U.map fun w => (if w = t then w.count a else 0)).sum +
          (U.map fun w => ts.count w * w.count a).sum := by
      have hpoint : ∀ w : List α,
          (t :: ts).count w * w.count a =
            (if w = t then w.count a else 0) + ts.count w * w.count a := by
        intro w
        by_cases h : w = t
        · subst h; simp; ring
        · simp [List.count_cons, beq_false_of_ne (Ne.symm h), h]
      simp_rw [hpoint]
      clear hpoint ih htU hts hsub hU
      induction U with
      | nil => simp
      | cons u us ihu => simp only [List.map_cons, List.sum_cons, ihu]; omega
    rw [hsplit]
    congr 1
    rw [← List.sum_toFinset _ hU, Finset.sum_ite_eq' U.toFinset t]
    simp [List.mem_toFinset, htU]

/-- Core correctness guarantee of `algBigTerminals` on the rounded instance `I'`:
under `AllBig ε_big`, `0 < x.2.length`, `0 < minRatSqDist x`, and `⌊1 / ε_big⌋₊ ≤ bp.L`,
`algBigTerminals bp x` is feasible for `I'` and `(1 - 1 / bp.prec)`-optimal for `I'`. -/
theorem algBigTerminals_rounded_spec {ε_big : ℝ} (hεb : 0 < ε_big)
    (bp : BigParams) (hL : Nat.floor (1 / ε_big) ≤ bp.L)
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hdmin_pos : 0 < minRatSqDist x) (hbig : AllBig ε_big (x.toInstance hx)) :
    let dminHat := ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)
    let I' := bp.roundedInstance x hx dminHat
    Feasible I' (bp.algBigTerminals x) ∧
      (1 - 1 / (bp.prec : ℝ)) * solCost I' (bp.algBigTerminals x) ≤ opt I' := by
  intro dminHat I'
  have hne : x.2.isEmpty = false := by cases h : x.2 <;> simp [h] at hpos ⊢
  have hnotle : decide (minRatSqDist x ≤ 0) = false :=
    decide_eq_false (not_le.mpr hdmin_pos)
  set buckets := bp.typedBuckets x dminHat
  set counts := buckets.map List.length
  set valids := bp.tourTypeValids x dminHat
  set costs := bp.tourTypeCosts x.1 dminHat
  set initV := bp.singletonVec counts
  set validVecs := (boundedVecs x.2.length bp.numTourTypes).filter (bp.vecFeasible counts valids)
  set vBest := argminBy (vecCost costs) (fun a b => decide (a < b)) initV validVecs
  set chosenTours := (bp.tourTypes.zip vBest).flatMap fun p => List.replicate p.2 p.1
  have halg_eq : bp.algBigTerminals x = realizeTours buckets chosenTours := by
    rw [algBigTerminals_eq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hnotle]
    rfl
  rw [halg_eq]
  have hbuck_len : buckets.length = bp.numTypes := bp.typedBuckets_length x dminHat
  have hcnt_len : counts.length = bp.numTypes := by simp [counts, hbuck_len]
  have hval_len : valids.length = bp.numTourTypes := by
    simp [valids, tourTypeValids_eq, numTourTypes_eq]
  have hcost_len : costs.length = bp.numTourTypes := by
    simp [costs, tourTypeCosts_eq, numTourTypes_eq]
  have hD_pos : 1 ≤ commonDen (x.1, (bp.centerPoints x.1 dminHat).map fun p => (p, 0)) :=
    commonDen_pos _
  set D := commonDen (x.1, (bp.centerPoints x.1 dminHat).map fun p => (p, 0))
  have hdep_dvd : x.1.1.den ∣ D ∧ x.1.2.den ∣ D :=
    dvd_commonDen_of_mem (x := (x.1, (bp.centerPoints x.1 dminHat).map fun p => (p, 0)))
      List.mem_cons_self
  have htpos_dvd : ∀ τ : ℕ,
      ((bp.typedPositions x.1 dminHat).getD τ x.1).1.den ∣ D ∧
        ((bp.typedPositions x.1 dminHat).getD τ x.1).2.den ∣ D := by
    intro τ
    by_cases hτ : τ < (bp.typedPositions x.1 dminHat).length
    · rw [getD_of_lt _ _ hτ]
      simp only [typedPositions_eq, List.getElem_map, List.getElem_range]
      by_cases hc : τ / bp.G < (bp.centerPoints x.1 dminHat).length
      · rw [getD_of_lt _ _ hc]
        exact dvd_commonDen_of_mem
          (x := (x.1, (bp.centerPoints x.1 dminHat).map fun p => (p, 0)))
          (List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨((bp.centerPoints x.1 dminHat)[τ / bp.G]'hc, 0),
              List.mem_map.mpr ⟨_, List.getElem_mem hc, rfl⟩, rfl⟩))
      · rw [getD_of_ge _ _ (not_lt.mp hc)]; exact hdep_dvd
    · rw [getD_of_ge _ _ (not_lt.mp hτ)]; exact hdep_dvd
  -- Helper: `initV` is feasible (`bp.vecFeasible counts valids initV = true`) and length matches.
  have hinit_len : initV.length = bp.numTourTypes := by
    simp [initV, singletonVec_eq, numTourTypes_eq]
  have hinit_feas : bp.vecFeasible counts valids initV = true := by
    rw [vecFeasible_eq]
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · intro p hp
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp
      simp only [List.length_zip, hval_len, hinit_len, min_self] at hj
      have hget' : p = (valids[j]'(hval_len.symm ▸ hj), initV[j]'(hinit_len.symm ▸ hj)) := by
        simpa [List.getElem_zip] using hget.symm
      rw [hget']
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases h0 : initV[j]'(hinit_len.symm ▸ hj) = 0
      · exact Or.inl h0
      · right
        have hj_tt : j < bp.tourTypes.length := hj
        have hlen1 : (bp.tourTypes[j]'hj_tt).length = 1 := by
          simp only [initV, singletonVec_eq, List.getElem_map] at h0
          by_contra hne1; simp [hne1] at h0
        obtain ⟨τ, hτ_eq⟩ := List.length_eq_one_iff.mp hlen1
        simp only [valids, tourTypeValids_eq, List.getElem_map, hτ_eq, List.map_singleton,
          List.sum_singleton, decide_eq_true_eq]
        exact (bp.typedDemands_bounds x hx dminHat τ).2
    · intro τ hτ
      have hτ_lt : τ < bp.numTypes := List.mem_range.mp hτ
      rw [decide_eq_true_eq]
      have hzip_eq : (bp.tourTypes.zip initV).map (fun p => p.2 * p.1.count τ) =
          bp.tourTypes.map fun w => if w = [τ] then counts.getD τ 0 else 0 := by
        refine List.ext_getElem (by simp [initV, singletonVec_eq]) fun j h1 h2 => ?_
        simp only [List.length_map] at h2
        simp only [List.getElem_map, List.getElem_zip, initV, singletonVec_eq]
        by_cases h1len : (bp.tourTypes[j]'h2).length = 1
        · obtain ⟨τ', hτ'_eq⟩ := List.length_eq_one_iff.mp h1len
          rw [hτ'_eq]
          by_cases heq : τ' = τ
          · subst heq; simp
          · simp [heq]
        · have hne : bp.tourTypes[j]'h2 ≠ [τ] := fun h => h1len (by simp [h])
          simp [h1len, hne]
      have hnd_tt : bp.tourTypes.Nodup := nodup_allTourTypes _ _
      rw [hzip_eq, ← List.sum_toFinset _ hnd_tt,
        Finset.sum_ite_eq' bp.tourTypes.toFinset [τ]]
      have hmem : [τ] ∈ bp.tourTypes :=
        mem_allTourTypes.mpr ⟨by simp, bp.hL, fun a ha => by simpa [List.mem_singleton.mp ha]⟩
      simp [List.mem_toFinset, hmem]
  -- Hence `vBest` has length `bp.numTourTypes` and `bp.vecFeasible counts valids vBest = true`.
  have hvBest_props : vBest.length = bp.numTourTypes ∧
      bp.vecFeasible counts valids vBest = true := by
    rcases argminBy_mem (vecCost costs) (fun a b => decide (a < b)) initV validVecs with h0 | hm
    · have h0' : vBest = initV := h0
      rw [h0']; exact ⟨hinit_len, hinit_feas⟩
    · have hmem_bv := (List.mem_filter.mp hm).1
      have hfeas := (List.mem_filter.mp hm).2
      exact ⟨(mem_boundedVecs.mp hmem_bv).1, hfeas⟩
  have hchosen_cnt : ∀ τ < buckets.length,
      chosenTours.flatten.count τ = (buckets.getD τ []).length := by
    intro τ hτ
    rw [hbuck_len] at hτ
    have h2 := (Bool.and_eq_true _ _).mp hvBest_props.2 |>.2
    have hτ_eq := of_decide_eq_true (List.all_eq_true.mp h2 τ (List.mem_range.mpr hτ))
    rw [list_count_flatMap_replicate, hτ_eq]
    rw [getD_of_lt _ _ (by rw [hcnt_len]; exact hτ)]
    simp only [counts, List.getElem_map]
    rw [getD_of_lt _ _ (by rw [hbuck_len]; exact hτ)]
  have hchosen_mem : ∀ w ∈ chosenTours, w ∈ bp.tourTypes ∧
      decide ((w.map fun τ => (bp.typedDemands x dminHat).getD τ 0).sum ≤ 1) = true := by
    intro w hw
    obtain ⟨p, hp_zip, hw_rep⟩ := List.mem_flatMap.mp hw
    have hw_eq : w = p.1 := List.eq_of_mem_replicate hw_rep
    have hp2_ne : p.2 ≠ 0 := by intro h0; rw [h0] at hw_rep; simp at hw_rep
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp_zip
    simp only [List.length_zip, hvBest_props.1, numTourTypes_eq, min_self] at hj
    have hp1 : p.1 = bp.tourTypes[j]'hj := by
      simpa [List.getElem_zip] using congrArg Prod.fst hget.symm
    have hp2 : p.2 = vBest[j]'(hvBest_props.1.symm ▸ hj) := by
      simpa [List.getElem_zip] using congrArg Prod.snd hget.symm
    have h1 := (Bool.and_eq_true _ _).mp hvBest_props.2 |>.1
    have hval_j := List.all_eq_true.mp h1 (valids[j]'(hval_len.symm ▸ hj),
      vBest[j]'(hvBest_props.1.symm ▸ hj))
      (by
        refine List.mem_iff_getElem.mpr
          ⟨j, by simp [hval_len, hvBest_props.1, numTourTypes_eq, hj], ?_⟩
        simp [List.getElem_zip])
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hval_j
    have hvj : valids[j]'(hval_len.symm ▸ hj) = true :=
      hval_j.resolve_left (by rwa [← hp2])
    rw [hw_eq, hp1]
    refine ⟨List.getElem_mem hj, ?_⟩
    simpa [valids, tourTypeValids_eq] using hvj
  have hchosen_lt : ∀ τ ∈ chosenTours.flatten, τ < buckets.length := by
    intro τ hτ
    obtain ⟨w, hw, hτw⟩ := List.mem_flatten.mp hτ
    rw [hbuck_len]
    exact (mem_allTourTypes.mp (hchosen_mem w hw).1).2.2 τ hτw
  -- 1. Feasibility of `realizeTours buckets chosenTours` for `I'`.
  have hfeas_out : Feasible I' (realizeTours buckets chosenTours) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      rw [realizeTours_length] at hk
      intro hnil
      have hlen0 : ((realizeTours buckets chosenTours)[k]'(by
          rwa [realizeTours_length])).length = 0 := by rw [hnil]; rfl
      rw [realizeTours_getElem_length buckets chosenTours hk] at hlen0
      have hge1 := (mem_allTourTypes.mp (hchosen_mem _ (List.getElem_mem hk)).1).1
      omega
    · exact (realizeTours_flatten_perm buckets chosenTours hchosen_cnt hchosen_lt).trans
        (bp.typedBuckets_flatten_perm x dminHat)
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      rw [realizeTours_length] at hk
      have hval := of_decide_eq_true (hchosen_mem _ (List.getElem_mem hk)).2
      have hdem_eq : (((realizeTours buckets chosenTours)[k]'(by
            rwa [realizeTours_length])).map I'.demandNat) =
          (chosenTours[k]'hk).map fun τ =>
            (((bp.typedDemands x dminHat).getD τ 0 : ℚ) : ℝ) := by
        refine List.ext_getElem (by
          simp only [List.length_map, realizeTours_getElem_length buckets chosenTours hk])
          fun r h1 h2 => ?_
        simp only [List.length_map] at h2
        simp only [List.getElem_map]
        set idx := ((realizeTours buckets chosenTours)[k]'(by rwa [realizeTours_length]))[r]'(by
          rw [realizeTours_getElem_length buckets chosenTours hk]; exact h2)
        have hmem_b := realizeTours_getElem_mem buckets chosenTours hchosen_cnt hchosen_lt hk h2
        have hτ_lt : (chosenTours[k]'hk)[r]'h2 < bp.numTypes := by
          rw [← hbuck_len]
          exact hchosen_lt _ (List.mem_flatten.mpr ⟨chosenTours[k]'hk, List.getElem_mem hk,
            List.getElem_mem h2⟩)
        have hidx_lt : idx < x.2.length := by
          have hmf : idx ∈ buckets.flatten := List.mem_flatten.mpr
            ⟨buckets.getD ((chosenTours[k]'hk)[r]'h2) [],
              by rw [getD_of_lt _ _ (by rw [hbuck_len]; exact hτ_lt)]; exact List.getElem_mem _,
              hmem_b⟩
          exact List.mem_range.mp ((bp.typedBuckets_flatten_perm x dminHat).mem_iff.mp hmf)
        have htype_eq : (chosenTours[k]'hk)[r]'h2 = bp.typeOf x dminHat idx :=
          (bp.typeOf_spec x dminHat hidx_lt).2.2 _ hτ_lt hmem_b
        rw [I'.demandNat_of_lt hidx_lt]
        change (((bp.typedDemands x dminHat).getD (bp.typeOf x dminHat idx) 0 : ℚ) : ℝ) = _
        rw [htype_eq]
      rw [tourDemand_eq, hdem_eq]
      have hcast : ((chosenTours[k]'hk).map fun τ =>
          (((bp.typedDemands x dminHat).getD τ 0 : ℚ) : ℝ)).sum =
          (((chosenTours[k]'hk).map fun τ => (bp.typedDemands x dminHat).getD τ 0).sum : ℝ) := by
        rw [Rat.cast_list_sum, List.map_map]; rfl
      rw [hcast]
      exact_mod_cast hval
  -- 2. Optimality bound via integer-scaled costs.
  obtain ⟨S_opt, hS_opt_feas, hS_opt_cost⟩ := exists_optimal I'
  -- Build type-sequence list `optTypes` and count vector `v_opt` for `S_opt`.
  let optTypes : List (List ℕ) := S_opt.map fun t => t.map (bp.typeOf x dminHat)
  have hopt_mem : ∀ w ∈ optTypes, w ∈ bp.tourTypes := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have hfeas_I : Feasible (x.toInstance hx) S_opt :=
      bp.feasible_of_feasible_rounded x hx dminHat hS_opt_feas
    have hlen_le : t.length ≤ bp.L :=
      (tour_len_le_of_allBig hεb hbig hfeas_I ht).trans hL
    have hne_t : 1 ≤ t.length := List.length_pos_of_ne_nil (hS_opt_feas.nonempty_tours t ht)
    refine mem_allTourTypes.mpr ⟨by simpa using hne_t, by simpa using hlen_le, ?_⟩
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hτ
    exact (bp.typeOf_spec x dminHat (hS_opt_feas.mem_lt ht hi)).1
  let v_opt : List ℕ := bp.tourTypes.map fun w => optTypes.count w
  have hv_opt_mem : v_opt ∈ validVecs := by
    refine List.mem_filter.mpr
      ⟨mem_boundedVecs.mpr ⟨by simp [v_opt, numTourTypes_eq], ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      have h1 : optTypes.count w ≤ optTypes.length := List.count_le_length
      have h2 : S_opt.length ≤ x.2.length := by
        have hlen := hS_opt_feas.covers_exact.length_eq
        rw [List.length_range, List.length_flatten] at hlen
        have hle : S_opt.length ≤ (S_opt.map List.length).sum := by
          have : ∀ L : List (List ℕ),
              (∀ t ∈ L, 1 ≤ t.length) → L.length ≤ (L.map List.length).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons t ts ih =>
              intro h
              have h1 := h t List.mem_cons_self
              have h2 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
              simp; omega
          exact this S_opt fun t ht => List.length_pos_of_ne_nil (hS_opt_feas.nonempty_tours t ht)
        exact hle.trans_eq hlen
      have h1' : optTypes.count w ≤ S_opt.length := by simpa [optTypes] using h1
      exact h1'.trans h2
    · rw [vecFeasible_eq]
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      constructor
      · intro p hp
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp
        simp only [List.length_zip, hval_len, v_opt, List.length_map, numTourTypes_eq,
          min_self] at hj
        have hget' : p = (valids[j]'(hval_len.symm ▸ hj),
            optTypes.count (bp.tourTypes[j]'hj)) := by
          simpa [List.getElem_zip, v_opt] using hget.symm
        rw [hget']
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases h0 : optTypes.count (bp.tourTypes[j]'hj) = 0
        · exact Or.inl h0
        · right
          have hmem_opt : bp.tourTypes[j]'hj ∈ optTypes := List.count_pos_iff.mp (by omega)
          obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hmem_opt
          simp only [valids, tourTypeValids_eq, List.getElem_map, decide_eq_true_eq]
          have hcap := hS_opt_feas.cap t ht
          rw [tourDemand_eq] at hcap
          have hdem : (((bp.tourTypes[j]'hj).map fun τ =>
              (bp.typedDemands x dminHat).getD τ 0).sum : ℝ) = (t.map I'.demandNat).sum := by
            rw [← ht_eq, Rat.cast_list_sum, List.map_map, List.map_map]
            congr 1
            refine List.map_congr_left fun i hi => ?_
            simp only [Function.comp_apply]
            rw [I'.demandNat_of_lt (hS_opt_feas.mem_lt ht hi)]
            rfl
          have hcap' : (((bp.tourTypes[j]'hj).map fun τ =>
              (bp.typedDemands x dminHat).getD τ 0).sum : ℝ) ≤ ((1 : ℚ) : ℝ) := by
            rw [hdem, Rat.cast_one]; exact hcap
          exact_mod_cast hcap'
      · intro τ hτ
        have hτ_lt : τ < bp.numTypes := List.mem_range.mp hτ
        rw [decide_eq_true_eq]
        have hzip_map : ((bp.tourTypes.zip v_opt).map fun p => p.2 * p.1.count τ).sum =
            (bp.tourTypes.map fun w => optTypes.count w * w.count τ).sum := by
          congr 1
          refine List.ext_getElem (by simp [v_opt]) fun j h1 h2 => by simp [v_opt]
        rw [hzip_map, sum_count_mul_eq_count bp.tourTypes (nodup_allTourTypes _ _) optTypes
          hopt_mem τ]
        have hopt_flat : optTypes.flatten = S_opt.flatten.map (bp.typeOf x dminHat) := by
          dsimp only [optTypes]
          have hgen : ∀ L : List (List ℕ),
              (L.map (List.map (bp.typeOf x dminHat))).flatten =
                L.flatten.map (bp.typeOf x dminHat) := by
            intro L; induction L with
            | nil => simp
            | cons t ts ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
          exact hgen S_opt
        rw [hopt_flat, (hS_opt_feas.covers_exact.map (bp.typeOf x dminHat)).count_eq]
        -- Count of `τ` in `(List.range x.2.length).map typeOf` equals `(buckets.getD τ []).length`.
        rw [getD_of_lt _ _ (by rw [hcnt_len]; exact hτ_lt)]
        simp only [counts, List.getElem_map]
        have hcnt_b : ((List.range x.2.length).map (bp.typeOf x dminHat)).count τ =
            (buckets[τ]'(hbuck_len.symm ▸ hτ_lt)).length := by
          rw [← (bp.typedBuckets_flatten_perm x dminHat).map (bp.typeOf x dminHat) |>.count_eq]
          have hmap_fl : buckets.flatten.map (bp.typeOf x dminHat) =
              (buckets.map (List.map (bp.typeOf x dminHat))).flatten := by
            have hgen : ∀ L : List (List ℕ),
                (L.map (List.map (bp.typeOf x dminHat))).flatten =
                  L.flatten.map (bp.typeOf x dminHat) := by
              intro L; induction L with
              | nil => simp
              | cons t ts ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
            exact (hgen buckets).symm
          rw [hmap_fl]
          have hrepl : buckets.map (List.map (bp.typeOf x dminHat)) =
              (List.range bp.numTypes).map fun τ' =>
                List.replicate (buckets.getD τ' []).length τ' := by
            refine List.ext_getElem (by simp [hbuck_len]) fun τ' h1 h2 => ?_
            simp only [List.length_map, List.length_range] at h2
            simp only [List.getElem_map, List.getElem_range]
            rw [getD_of_lt _ _ (by rw [hbuck_len]; exact h2)]
            refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
            intro t' ht'
            obtain ⟨i, hi_b, rfl⟩ := List.mem_map.mp ht'
            have hi_lt : i < x.2.length := List.mem_range.mp
              ((bp.typedBuckets_flatten_perm x dminHat).mem_iff.mp
                (List.mem_flatten.mpr
                  ⟨buckets[τ']'(hbuck_len.symm ▸ h2), List.getElem_mem _, hi_b⟩))
            exact ((bp.typeOf_spec x dminHat hi_lt).2.2 τ' h2
              (by rw [getD_of_lt _ _ (by rw [hbuck_len]; exact h2)]; exact hi_b)).symm
          rw [hrepl]
          have hsum_rep : ∀ R : List ℕ,
              ((R.map fun τ' => List.replicate (buckets.getD τ' []).length τ').flatten).count τ =
                (R.map fun τ' => if τ' = τ then (buckets.getD τ' []).length else 0).sum := by
            intro R; induction R with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.flatten_cons, List.count_append, List.sum_cons, ih]
              congr 1
              by_cases h : a = τ
              · subst h; simp
              · simp [h, List.count_replicate, beq_false_of_ne h]
          rw [hsum_rep, ← List.sum_toFinset _ List.nodup_range,
            Finset.sum_ite_eq' (List.range bp.numTypes).toFinset τ]
          simp only [List.mem_toFinset, List.mem_range, hτ_lt, ↓reduceIte]
          rw [getD_of_lt _ _ (hbuck_len.symm ▸ hτ_lt)]
        exact hcnt_b
  -- `vecCost costs vBest ≤ vecCost costs v_opt`
  have harg_le : vecCost costs vBest ≤ vecCost costs v_opt :=
    (argminBy_le_init_and_mem (vecCost costs) initV validVecs).2 v_opt hv_opt_mem
  -- Relate `vecCost costs vBest` to `solCost I' (realizeTours buckets chosenTours)`
  have hreal_lower : (1 - 1 / (bp.prec : ℝ)) * ((bp.prec : ℝ) * (D : ℝ)) *
      solCost I' (realizeTours buckets chosenTours) ≤ (vecCost costs vBest : ℝ) := by
    have hvc : vecCost costs vBest = (chosenTours.map fun w =>
        intTourPointsCost bp.prec D x.1
          (w.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1)).sum := by
      rw [vecCost_eq]
      have hzip : costs.zip vBest = (bp.tourTypes.zip vBest).map fun p =>
          (intTourPointsCost bp.prec D x.1
            (p.1.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1), p.2) := by
        refine List.ext_getElem (by simp [hcost_len, hvBest_props.1, numTourTypes_eq])
          fun j h1 h2 => by simp [costs, tourTypeCosts_eq, D]
      rw [hzip, List.map_map]
      dsimp only [chosenTours]
      rw [List.map_flatMap]
      have hgen : ∀ (L : List (List ℕ × ℕ)) (f : List ℕ → ℕ),
          (L.map fun p => f p.1 * p.2).sum =
            (L.flatMap fun p => (List.replicate p.2 p.1).map f).sum := by
        intro L f; induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, ih,
            List.map_replicate, List.sum_replicate, smul_eq_mul]
          ring
      dsimp only [Function.comp_def]
      exact hgen (bp.tourTypes.zip vBest) fun w =>
        intTourPointsCost bp.prec D x.1
          (w.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1)
    rw [hvc, solCost_eq, Nat.cast_list_sum, list_sum_mul_left_real, List.map_map, List.map_map]
    -- Compare elementwise for `k < chosenTours.length`
    have hsum_le : ∀ (L₁ L₂ : List ℝ), L₁.length = L₂.length →
        (∀ (k : ℕ) (h1 : k < L₁.length) (h2 : k < L₂.length), L₁[k]'h1 ≤ L₂[k]'h2) →
        L₁.sum ≤ L₂.sum := by
      intro L₁ L₂
      induction L₁ generalizing L₂ with
      | nil => intro hl _; cases L₂ <;> simp at hl ⊢
      | cons a as ih =>
        intro hl hle
        cases L₂ with
        | nil => simp at hl
        | cons b bs =>
          simp only [List.sum_cons]
          have h0 : a ≤ b := hle 0 (by simp) (by simp)
          have htl := ih bs (by simpa using hl) fun k h1 h2 => hle (k + 1) (by simpa using h1)
            (by simpa using h2)
          linarith
    refine hsum_le _ _ (by simp [realizeTours_length]) fun k h1 h2 => ?_
    simp only [List.length_map] at h2
    simp only [List.getElem_map, Function.comp_apply]
    have hpos_eq : ((realizeTours buckets chosenTours)[k]'(by
          rwa [realizeTours_length])).map I'.posNat =
        ((chosenTours[k]'h2).map fun τ =>
          (bp.typedPositions x.1 dminHat).getD τ x.1).map ratPointToPlane := by
      rw [List.map_map]
      refine List.ext_getElem (by
        simp only [List.length_map, realizeTours_getElem_length buckets chosenTours h2])
        fun r hr1 hr2 => ?_
      simp only [List.length_map] at hr2
      simp only [List.getElem_map, Function.comp_apply]
      set idx := ((realizeTours buckets chosenTours)[k]'(by rwa [realizeTours_length]))[r]'(by
        rw [realizeTours_getElem_length buckets chosenTours h2]; exact hr2)
      have hmem_b := realizeTours_getElem_mem buckets chosenTours hchosen_cnt hchosen_lt h2 hr2
      have hτ_lt : (chosenTours[k]'h2)[r]'hr2 < bp.numTypes := by
        rw [← hbuck_len]
        exact hchosen_lt _ (List.mem_flatten.mpr ⟨chosenTours[k]'h2, List.getElem_mem h2,
          List.getElem_mem hr2⟩)
      have hidx_lt : idx < x.2.length := List.mem_range.mp
        ((bp.typedBuckets_flatten_perm x dminHat).mem_iff.mp
          (List.mem_flatten.mpr ⟨buckets.getD ((chosenTours[k]'h2)[r]'hr2) [],
            by rw [getD_of_lt _ _ (by rw [hbuck_len]; exact hτ_lt)]; exact List.getElem_mem _,
            hmem_b⟩))
      have htype_eq : (chosenTours[k]'h2)[r]'hr2 = bp.typeOf x dminHat idx :=
        (bp.typeOf_spec x dminHat hidx_lt).2.2 _ hτ_lt hmem_b
      rw [I'.posNat_of_lt hidx_lt]
      change ratPointToPlane
        ((bp.typedPositions x.1 dminHat).getD (bp.typeOf x dminHat idx) x.1) = _
      rw [htype_eq]
    rw [tourCost_eq, hpos_eq]
    exact (intTourPointsCost_bounds bp.hprec hD_pos x.1 hdep_dvd.1 hdep_dvd.2
      ((chosenTours[k]'h2).map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1)
      (fun p hp => by obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hp; exact htpos_dvd τ)).1
  -- Relate `vecCost costs v_opt` to `solCost I' S_opt = opt I'`
  have hopt_upper : (vecCost costs v_opt : ℝ) ≤
      ((bp.prec : ℝ) * (D : ℝ)) * opt I' := by
    rw [← hS_opt_cost]
    have hvc : vecCost costs v_opt = (optTypes.map fun w =>
        intTourPointsCost bp.prec D x.1
          (w.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1)).sum := by
      rw [vecCost_eq]
      have hzip : (costs.zip v_opt).map (fun p => p.1 * p.2) =
          bp.tourTypes.map fun w =>
            intTourPointsCost bp.prec D x.1
              (w.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1) * optTypes.count w := by
        refine List.ext_getElem (by simp [hcost_len, v_opt, numTourTypes_eq]) fun j h1 h2 => by
          simp [costs, tourTypeCosts_eq, v_opt, D]
      rw [hzip]
      -- General identity: `∑_{w ∈ U} f w * S.count w = (S.map f).sum` when `U.Nodup` and `S ⊆ U`.
      have hgen : ∀ (L : List (List ℕ)), (∀ w ∈ L, w ∈ bp.tourTypes) →
          (bp.tourTypes.map fun w =>
            intTourPointsCost bp.prec D x.1
              (w.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1) * L.count w).sum =
          (L.map fun w => intTourPointsCost bp.prec D x.1
            (w.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons w0 ws ih =>
          intro hL
          have hw0 : w0 ∈ bp.tourTypes := hL w0 List.mem_cons_self
          have hws : ∀ w ∈ ws, w ∈ bp.tourTypes := fun w hw => hL w (List.mem_cons_of_mem _ hw)
          simp only [List.map_cons, List.sum_cons, ← ih hws]
          set f : List ℕ → ℕ := fun w => intTourPointsCost bp.prec D x.1
            (w.map fun τ => (bp.typedPositions x.1 dminHat).getD τ x.1)
          have hsp : (bp.tourTypes.map fun w => f w * (w0 :: ws).count w).sum =
              (bp.tourTypes.map fun w => if w = w0 then f w else 0).sum +
                (bp.tourTypes.map fun w => f w * ws.count w).sum := by
            have hp : ∀ w : List ℕ,
                f w * (w0 :: ws).count w = (if w = w0 then f w else 0) + f w * ws.count w := by
              intro w; by_cases h : w = w0
              · subst h; simp; ring
              · simp [List.count_cons, beq_false_of_ne (Ne.symm h), h]
            simp_rw [hp]
            clear hp ih hw0 hws hL
            induction bp.tourTypes with
            | nil => simp
            | cons u us ihu => simp only [List.map_cons, List.sum_cons, ihu]; omega
          rw [hsp]
          congr 1
          have hnd_tt : bp.tourTypes.Nodup := nodup_allTourTypes _ _
          rw [← List.sum_toFinset _ hnd_tt,
            Finset.sum_ite_eq' bp.tourTypes.toFinset w0]
          simp only [List.mem_toFinset, hw0, ↓reduceIte]
          rfl
      exact hgen optTypes hopt_mem
    rw [hvc, solCost_eq, Nat.cast_list_sum, list_sum_mul_left_real, List.map_map, List.map_map]
    rw [List.map_map]
    refine List.sum_le_sum fun t ht => ?_
    simp only [Function.comp_apply]
    have hpos_eq : t.map I'.posNat =
        ((t.map (bp.typeOf x dminHat)).map fun τ =>
          (bp.typedPositions x.1 dminHat).getD τ x.1).map ratPointToPlane := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      simp only [Function.comp_apply]
      rw [I'.posNat_of_lt (hS_opt_feas.mem_lt ht hi)]
      rfl
    rw [tourCost_eq, hpos_eq]
    exact (intTourPointsCost_bounds bp.hprec hD_pos x.1 hdep_dvd.1 hdep_dvd.2 _
      (fun p hp => by obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hp; exact htpos_dvd τ)).2
  have hscale_pos : (0 : ℝ) < (bp.prec : ℝ) * (D : ℝ) := by
    have := bp.hprec; positivity
  have hargR : (vecCost costs vBest : ℝ) ≤ (vecCost costs v_opt : ℝ) := by exact_mod_cast harg_le
  refine ⟨hfeas_out, ?_⟩
  nlinarith

end BigParams

end Papers.arxiv_2209_05520
