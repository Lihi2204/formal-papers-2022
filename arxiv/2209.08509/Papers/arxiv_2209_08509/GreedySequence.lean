module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess

/-!
# Greedy Super-Lacunary Sequence and Modular Covering Properties

This module formalizes the unshifted-modulus obstruction and the repaired greedy super-lacunary
construction of Jin-Hui Fang and Csaba Sándor, *"Additive completition of thin sets"*
(`arXiv:2209.08509v1`), in Lean with standard axioms:

1. **Modulus-step counterexamples**: `not_completeResidue_of_mod_eq_term` and
   `not_exists_step_k_one_mod_four` show that setting `n_{k+1} = a_{n_k}` makes
   `a_{n_k} ∣ a_{n_{k+1}}` incompatible with `{a_1, …, a_{n_{k+1}}}` forming a complete residue
   system modulo `n_{k+1}`.
2. **Repaired greedy construction**: `fangSandorBlock`, `fangSandorSeq`, `fangSandorMod`, and
   `fangSandorA` construct the 0-indexed sequence (`a_1 = 1, a_2 = 4, …`) and shifted moduli
   (`n_1 = 2`, `n_{k+1} = a_{n_k} + 1`), establishing quartic super-lacunary growth,
   non-divisibility `¬ ((j + 1) ^ 4 * fangSandorSeq j ∣ fangSandorSeq (j + 1))` for `1 ≤ j`,
   `IsSuperLacunary`, and `L(a_{n_k}) = a_{n_k} / n_k`.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2209_08509

/-! ### 1. Obstruction to the unshifted modulus recurrence `n_{k+1} = a_{n_k}` -/

section ModulusCounterexample

/-- For any sequence `a : ℕ → ℕ` and index `1 ≤ n_k` with `n_k < a n_k`, if `a n_k ∣ a (a n_k)` then
`{a i | i ∈ [1, a n_k]}` cannot cover every residue class in `ZMod (a n_k)`, since the distinct
indices `n_k` and `a n_k` in `[1, a n_k]` both map to `0 : ZMod (a n_k)`. -/
theorem not_completeResidue_of_mod_eq_term {a : ℕ → ℕ} {n_k : ℕ}
    (hn_pos : 1 ≤ n_k) (hlt : n_k < a n_k) (hdvd : a n_k ∣ a (a n_k)) :
    ¬ ∀ r : ZMod (a n_k), ∃ i ∈ Set.Icc 1 (a n_k), (a i : ZMod (a n_k)) = r := by
  intro hcrs
  set N := a n_k
  have hN_pos : 1 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  let f : Finset.Icc 1 N → ZMod N := fun x ↦ (a x.1 : ZMod N)
  have hsurj : Function.Surjective f := fun r ↦ by
    obtain ⟨i, hi, hir⟩ := hcrs r
    exact ⟨⟨i, Finset.mem_Icc.mpr hi⟩, hir⟩
  have hcard : Fintype.card (Finset.Icc 1 N) = Fintype.card (ZMod N) := by
    rw [Fintype.card_coe, Nat.card_Icc, ZMod.card]
    omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
  let x₁ : Finset.Icc 1 N := ⟨n_k, Finset.mem_Icc.mpr ⟨hn_pos, hlt.le⟩⟩
  let x₂ : Finset.Icc 1 N := ⟨N, Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩⟩
  have hx1 : f x₁ = 0 := ZMod.natCast_self N
  have hx2 : f x₂ = 0 := (ZMod.natCast_eq_zero_iff (a N) N).mpr hdvd
  have heq : x₁ = x₂ := hbij.1 (hx1.trans hx2.symm)
  have hval : n_k = N := congrArg Subtype.val heq
  omega

/-- Specialization at `a 1 = 1, a 2 = 4, n_1 = 2`: no choice of `4 < a 3 < a 4` can satisfy both
`4 ∣ a 4` and `{a 1, a 2, a 3, a 4}` forming a complete residue system modulo `4`. -/
theorem not_exists_step_k_one_mod_four :
    ¬ ∃ a : ℕ → ℕ, a 1 = 1 ∧ a 2 = 4 ∧ 4 < a 3 ∧ a 3 < a 4 ∧ 4 ∣ a 4 ∧
      ∀ r : ZMod 4, ∃ i ∈ Set.Icc 1 4, (a i : ZMod 4) = r := by
  rintro ⟨a, _, ha2, _, _, hdvd4, hcrs4⟩
  have hdvd : a 2 ∣ a (a 2) := by rwa [ha2]
  have hcrs : ∀ r : ZMod (a 2), ∃ i ∈ Set.Icc 1 (a 2), (a i : ZMod (a 2)) = r := by
    rwa [ha2]
  exact not_completeResidue_of_mod_eq_term (n_k := 2) (by omega) (by omega) hdvd hcrs

end ModulusCounterexample

/-! ### 2. Repaired greedy super-lacunary sequence -/

section GreedyConstruction

/-- Prefix block `[a_1, …, a_{n_{k+1}}]` of the Fang–Sándor greedy construction at stage `k`,
starting from `[1, 4]` at `k = 0` and extending at stage `k + 1` to length `N = a_{n_k} + 1` by
appending elements congruent modulo `N` to each unused residue in `[1, N - 1]` followed by `N`. -/
@[expose] def fangSandorBlock : ℕ → List ℕ
  | 0 => [1, 4]
  | k + 1 =>
    let L := fangSandorBlock k
    let N := L.getD (L.length - 1) 0 + 1
    let unused := ((List.range (N - 1)).map (· + 1)).filter (· ∉ L)
    (unused ++ [N]).foldl
      (fun acc rem ↦
        acc ++ [((acc.length + 4) ^ 2 * acc.length ^ 4 * acc.getD (acc.length - 1) 0) * N + rem]) L

@[simp, grind =]
theorem fangSandorBlock_zero : fangSandorBlock 0 = [1, 4] := rfl

/-- One-step unfolding of `fangSandorBlock`. -/
theorem fangSandorBlock_succ (k : ℕ) :
    fangSandorBlock (k + 1) =
      let L := fangSandorBlock k
      let N := L.getD (L.length - 1) 0 + 1
      let unused := ((List.range (N - 1)).map (· + 1)).filter (· ∉ L)
      (unused ++ [N]).foldl
        (fun acc rem ↦
          acc ++ [((acc.length + 4) ^ 2 * acc.length ^ 4 *
            acc.getD (acc.length - 1) 0) * N + rem]) L := rfl

/-- Zero-indexed Fang–Sándor greedy sequence `fangSandorSeq m` (corresponding to `a_{m+1}` in
1-indexed notation), with `fangSandorSeq 0 = 1` and `fangSandorSeq 1 = 4`. -/
@[expose] def fangSandorSeq (m : ℕ) : ℕ :=
  (fangSandorBlock m).getD m 0

/-- Definitional unfolding of `fangSandorSeq`. -/
theorem fangSandorSeq_def (m : ℕ) : fangSandorSeq m = (fangSandorBlock m).getD m 0 := rfl

@[simp, grind =]
theorem fangSandorSeq_zero : fangSandorSeq 0 = 1 := rfl

@[simp, grind =]
theorem fangSandorSeq_one : fangSandorSeq 1 = 4 := rfl

/-- Zero-indexed modulus sequence `fangSandorMod k = (fangSandorBlock k).length` (corresponding to
`n_{k+1}` in 1-indexed notation), starting at `fangSandorMod 0 = 2`. -/
@[expose] def fangSandorMod (k : ℕ) : ℕ :=
  (fangSandorBlock k).length

/-- Definitional unfolding of `fangSandorMod`. -/
theorem fangSandorMod_def (k : ℕ) : fangSandorMod k = (fangSandorBlock k).length := rfl

@[simp, grind =]
theorem fangSandorMod_zero : fangSandorMod 0 = 2 := rfl

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private def blockStep (N : ℕ) (acc : List ℕ) (rem : ℕ) : List ℕ :=
  acc ++ [((acc.length + 4) ^ 2 * acc.length ^ 4 * acc.getD (acc.length - 1) 0) * N + rem]

private lemma foldl_blockStep_prefix (N : ℕ) (acc : List ℕ) (rs : List ℕ) :
    acc <+: rs.foldl (blockStep N) acc := by
  induction rs generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons r rs ih => exact (List.prefix_append acc _).trans (ih (blockStep N acc r))

private lemma foldl_blockStep_length (N : ℕ) (acc : List ℕ) (rs : List ℕ) :
    (rs.foldl (blockStep N) acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, blockStep, List.length_append, List.length_cons,
      List.length_nil]
    omega

private lemma foldl_blockStep_growth {N : ℕ} (hN : 1 ≤ N) :
    ∀ (acc : List ℕ) (rs : List ℕ),
      2 ≤ acc.length →
      acc.getD 0 0 = 1 →
      (∀ r ∈ rs, 1 ≤ r) →
      (∀ j, j + 1 < acc.length →
        max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * acc.getD j 0) ≤ acc.getD (j + 1) 0) →
      (rs.foldl (blockStep N) acc).getD 0 0 = 1 ∧
        ∀ j, j + 1 < (rs.foldl (blockStep N) acc).length →
          max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * (rs.foldl (blockStep N) acc).getD j 0) ≤
            (rs.foldl (blockStep N) acc).getD (j + 1) 0 := by
  intro acc rs hlen h0 hrs hgrow
  induction rs generalizing acc with
  | nil => exact ⟨h0, hgrow⟩
  | cons r rs ih =>
    have hr1 : 1 ≤ r := hrs r List.mem_cons_self
    have hrs' : ∀ x ∈ rs, 1 ≤ x := fun x hx ↦ hrs x (List.mem_cons_of_mem r hx)
    set m := acc.length
    set v := ((m + 4) ^ 2 * m ^ 4 * acc.getD (m - 1) 0) * N + r
    have hstep_len : 2 ≤ (blockStep N acc r).length := by
      simp only [blockStep, List.length_append, List.length_singleton]
      omega
    have hstep_0 : (blockStep N acc r).getD 0 0 = 1 := by
      rw [blockStep, list_getD_append_left acc [v] 0 (by omega), h0]
    have hstep_grow : ∀ j, j + 1 < (blockStep N acc r).length →
        max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * (blockStep N acc r).getD j 0) ≤
          (blockStep N acc r).getD (j + 1) 0 := fun j hj ↦ by
      simp only [blockStep, List.length_append, List.length_singleton] at hj
      by_cases hlt : j + 1 < m
      · rw [blockStep, list_getD_append_left acc [v] 0 (by omega),
          list_getD_append_left acc [v] 0 hlt]
        exact hgrow j hlt
      · have hjm : j + 1 = m := by omega
        have hj_eq : j = m - 1 := by omega
        have hsub : j + 1 - acc.length = 0 := by omega
        rw [blockStep, list_getD_append_left acc [v] 0 (by omega),
          list_getD_append_right acc [v] 0 (by omega), hsub]
        simp only [List.getD_cons_zero]
        have hmax : max 4 (m ^ 2) ≤ (m + 4) ^ 2 :=
          max_le (by nlinarith) (by nlinarith)
        have hmul1 : max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * acc.getD j 0) ≤
            (m + 4) ^ 2 * (m ^ 4 * acc.getD (m - 1) 0) := by
          rw [hjm, hj_eq]
          exact Nat.mul_le_mul_right _ hmax
        have hmul2 : (m + 4) ^ 2 * (m ^ 4 * acc.getD (m - 1) 0) ≤
            ((m + 4) ^ 2 * m ^ 4 * acc.getD (m - 1) 0) * N := by
          rw [← mul_assoc]
          exact Nat.le_mul_of_pos_right _ hN
        dsimp only [v]
        omega
    exact ih (blockStep N acc r) hstep_len hstep_0 hrs' hstep_grow

private lemma foldl_blockStep_mod_mem (N : ℕ) :
    ∀ (acc : List ℕ) (rs : List ℕ), ∀ r ∈ rs,
      ∃ x ∈ rs.foldl (blockStep N) acc, (x : ZMod N) = (r : ZMod N) := by
  intro acc rs
  induction rs generalizing acc with
  | nil => simp
  | cons r₀ rs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hrs
    · set v := ((acc.length + 4) ^ 2 * acc.length ^ 4 * acc.getD (acc.length - 1) 0) * N + r
      have hv_mem : v ∈ rs.foldl (blockStep N) (blockStep N acc r) :=
        (foldl_blockStep_prefix N (blockStep N acc r) rs).subset
          (List.mem_append_right acc (List.mem_singleton_self v))
      refine ⟨v, hv_mem, ?_⟩
      dsimp only [v]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    · exact ih (blockStep N acc r₀) r hrs

private lemma strictMono_getD_of_growth {L : List ℕ} (h0 : L.getD 0 0 = 1)
    (hgrow : ∀ j, j + 1 < L.length →
      max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * L.getD j 0) ≤ L.getD (j + 1) 0) :
    (∀ i < L.length, 1 ≤ L.getD i 0) ∧
      ∀ ⦃i j⦄, i < j → j < L.length → L.getD i 0 < L.getD j 0 := by
  have hmul4 : ∀ j, j + 1 < L.length → 4 * L.getD j 0 ≤ L.getD (j + 1) 0 := fun j hj ↦
    calc 4 * L.getD j 0
        ≤ max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * L.getD j 0) :=
          Nat.mul_le_mul (le_max_left _ _)
            (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 4 (j + 1) (Nat.succ_pos j)))
      _ ≤ L.getD (j + 1) 0 := hgrow j hj
  have hpos : ∀ i, i < L.length → 1 ≤ L.getD i 0 := fun i ↦ by
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi1
      have h1 := ih (by omega)
      have h2 := hmul4 i hi1
      omega
  refine ⟨hpos, fun i j hij hj ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  revert hj
  induction d with
  | zero =>
    intro hj
    simp only [Nat.add_zero] at hj ⊢
    have h1 := hpos i (by omega)
    have h2 := hmul4 i hj
    omega
  | succ d ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hpos (i + d + 1) (by omega)
    have h3 := hmul4 (i + d + 1) (by omega)
    rw [show i + (d + 1) + 1 = i + d + 1 + 1 by omega]
    omega

private lemma nodup_and_bounds_of_growth {L : List ℕ} (hlen : 1 ≤ L.length) (h0 : L.getD 0 0 = 1)
    (hgrow : ∀ j, j + 1 < L.length →
      max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * L.getD j 0) ≤ L.getD (j + 1) 0) :
    L.Nodup ∧ ∀ x ∈ L, 1 ≤ x ∧ x ≤ L.getD (L.length - 1) 0 := by
  obtain ⟨hpos, hmono⟩ := strictMono_getD_of_growth h0 hgrow
  refine ⟨List.nodup_iff_injective_getElem.mpr fun a b hab ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have hlt_v := hmono hlt b.2
      rw [list_getD_eq_getElem L 0 a.2, list_getD_eq_getElem L 0 b.2] at hlt_v
      exact absurd hab hlt_v.ne
    · exact Fin.ext heq
    · have hgt_v := hmono hgt a.2
      rw [list_getD_eq_getElem L 0 b.2, list_getD_eq_getElem L 0 a.2] at hgt_v
      exact absurd hab.symm hgt_v.ne
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← list_getD_eq_getElem L 0 hi]
    refine ⟨hpos i hi, ?_⟩
    by_cases hilast : i = L.length - 1
    · rw [hilast]
    · exact (hmono (by omega : i < L.length - 1) (by omega)).le

private lemma unused_length_add_eq {L : List ℕ} {N : ℕ} (hN : 2 ≤ N) (hnodup : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ N - 1) :
    (((List.range (N - 1)).map (· + 1)).filter (· ∉ L)).length + L.length = N - 1 := by
  let S := (List.range (N - 1)).map (· + 1)
  let U := S.filter (· ∉ L)
  have hSnodup : S.Nodup := List.nodup_range.map (fun _ _ h ↦ by omega)
  have hStoFin : S.toFinset = Finset.Icc 1 (N - 1) := by
    ext x
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ by omega, fun ⟨hx1, hx2⟩ ↦ ⟨x - 1, by omega, by omega⟩⟩
  have hUtoFin : U.toFinset = S.toFinset \ L.toFinset := by ext x; simp [U]
  have hLsub : L.toFinset ⊆ S.toFinset :=
    fun x hx ↦ hStoFin ▸ Finset.mem_Icc.mpr (hsub x (List.mem_toFinset.mp hx))
  rw [← List.toFinset_card_of_nodup (hSnodup.filter _), ← List.toFinset_card_of_nodup hnodup,
    hUtoFin, Finset.card_sdiff_add_card_eq_card hLsub, hStoFin, Nat.card_Icc]
  omega

/-- Structural invariants of the `k`-th prefix block `fangSandorBlock k`: length lower bound
`k + 2 ≤ n`, initial values `1, 4`, super-lacunary step growth, divisibility `n ∣ a_n`, strict
inequality `n < a_n`, and complete residue coverage modulo `n`. -/
theorem fangSandorBlock_props (k : ℕ) :
    let L := fangSandorBlock k
    let n := L.length
    k + 2 ≤ n ∧
      L.getD 0 0 = 1 ∧
      L.getD 1 0 = 4 ∧
      (∀ j, j + 1 < n → max 4 ((j + 1) ^ 2) * ((j + 1) ^ 4 * L.getD j 0) ≤ L.getD (j + 1) 0) ∧
      n ∣ L.getD (n - 1) 0 ∧
      n < L.getD (n - 1) 0 ∧
      ∀ r : ZMod n, ∃ i < n, (L.getD i 0 : ZMod n) = r := by
  induction k with
  | zero =>
    refine ⟨le_rfl, rfl, rfl, ?_, ⟨2, rfl⟩, by decide, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by
        simp only [fangSandorBlock_zero, List.length_cons, List.length_nil] at hj; omega
      subst hj0; decide
    · dsimp only [fangSandorBlock, List.length_cons, List.length_nil]
      intro r
      by_cases hr0 : r.val = 0
      · exact ⟨1, by omega, by rw [← ZMod.natCast_zmod_val r, hr0]; decide⟩
      · have hr1 : r.val = 1 := by have := ZMod.val_lt r; omega
        exact ⟨0, by omega, by rw [← ZMod.natCast_zmod_val r, hr1]; decide⟩
  | succ k ih =>
    obtain ⟨hk_len, h0, h1, hgrow, _, hn_lt, _⟩ := ih
    set L := fangSandorBlock k
    set N := L.getD (L.length - 1) 0 + 1
    set unused := ((List.range (N - 1)).map (· + 1)).filter (· ∉ L)
    have hN_ge4 : 4 ≤ N := by dsimp only [N]; omega
    obtain ⟨hnodup_L, hsub_L'⟩ := nodup_and_bounds_of_growth (by omega : 1 ≤ L.length) h0 hgrow
    have hsub_L : ∀ x ∈ L, 1 ≤ x ∧ x ≤ N - 1 := fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := hsub_L' x hx; dsimp only [N] at hx2 ⊢; omega
    have hunused_len : unused.length + L.length = N - 1 :=
      unused_length_add_eq (by omega) hnodup_L hsub_L
    have hL'_eq : fangSandorBlock (k + 1) = (unused ++ [N]).foldl (blockStep N) L := rfl
    have hL'_len : (fangSandorBlock (k + 1)).length = N := by
      rw [hL'_eq, foldl_blockStep_length, List.length_append, List.length_singleton]; omega
    have hrs_pos : ∀ r ∈ unused ++ [N], 1 ≤ r := fun r hr ↦ by
      rcases List.mem_append.mp hr with hu | hN_mem
      · simp only [unused, List.mem_filter, List.mem_map, List.mem_range] at hu; omega
      · simp only [List.mem_singleton] at hN_mem; omega
    obtain ⟨hL'_0, hL'_grow⟩ :=
      foldl_blockStep_growth (by omega : 1 ≤ N) L (unused ++ [N]) (by omega) h0 hrs_pos hgrow
    rw [← hL'_eq] at hL'_0 hL'_grow
    obtain ⟨t_pref, ht_pref⟩ := foldl_blockStep_prefix N L (unused ++ [N])
    rw [← hL'_eq] at ht_pref
    have hL'_1 : (fangSandorBlock (k + 1)).getD 1 0 = 4 := by
      rw [← ht_pref, list_getD_append_left L t_pref 0 (by omega), h1]
    set M := unused.foldl (blockStep N) L
    have hM_len : M.length = N - 1 := by
      rw [show M = unused.foldl (blockStep N) L from rfl, foldl_blockStep_length]; omega
    have hL'_last_step : fangSandorBlock (k + 1) = blockStep N M N := by
      rw [hL'_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hM_0, hM_grow⟩ := foldl_blockStep_growth (by omega : 1 ≤ N) L unused (by omega) h0
      (fun r hr ↦ hrs_pos r (List.mem_append_left [N] hr)) hgrow
    obtain ⟨hM_pos, _⟩ := strictMono_getD_of_growth hM_0 hM_grow
    have hlast_eq : (fangSandorBlock (k + 1)).getD (N - 1) 0 =
        (((M.length + 4) ^ 2 * M.length ^ 4 * M.getD (M.length - 1) 0) + 1) * N := by
      rw [hL'_last_step, blockStep, ← hM_len, list_getD_append_right M _ 0 le_rfl,
        Nat.sub_self, List.getD_cons_zero]; ring
    have hm1 : 1 ≤ M.length := by rw [hM_len]; dsimp only [N]; omega
    rw [← show M = unused.foldl (blockStep N) L from rfl] at hM_pos
    have hM_prev_pos : 1 ≤ M.getD (M.length - 1) 0 := hM_pos (M.length - 1) (by omega)
    have hcoef_pos : 1 ≤ (M.length + 4) ^ 2 * M.length ^ 4 * M.getD (M.length - 1) 0 :=
      Nat.mul_pos (Nat.mul_pos (by nlinarith) (Nat.one_le_pow 4 M.length hm1)) hM_prev_pos
    have hk_next : k + 1 + 2 ≤ N := by dsimp only [N]; omega
    refine ⟨by rw [hL'_len]; exact hk_next, hL'_0, hL'_1, hL'_grow, ?_, ?_, ?_⟩
    · rw [hL'_len, hlast_eq]; exact ⟨_, mul_comm _ _⟩
    · rw [hL'_len, hlast_eq]; nlinarith
    · rw [hL'_len]
      have : NeZero N := ⟨by omega⟩
      intro r
      have hmem_to_idx : ∀ x ∈ fangSandorBlock (k + 1),
          ∃ i < N, (fangSandorBlock (k + 1)).getD i 0 = x := fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        exact ⟨i, hL'_len ▸ hi, list_getD_eq_getElem _ 0 hi⟩
      by_cases hval0 : r.val = 0
      · have hr0 : r = (N : ZMod N) := by
          rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val r, hval0, Nat.cast_zero]
        obtain ⟨x, hx_mem, hx_mod⟩ := foldl_blockStep_mod_mem N L (unused ++ [N]) N
          (List.mem_append_right unused (List.mem_singleton_self N))
        rw [← hL'_eq] at hx_mem
        obtain ⟨i, hi, hgi⟩ := hmem_to_idx x hx_mem
        exact ⟨i, hi, by rw [hgi, hx_mod, ← hr0]⟩
      · have hval_lt : r.val < N := ZMod.val_lt r
        by_cases hmemL : r.val ∈ L
        · obtain ⟨i, hi, hgi⟩ := hmem_to_idx r.val (ht_pref ▸ List.mem_append_left t_pref hmemL)
          exact ⟨i, hi, by rw [hgi, ZMod.natCast_zmod_val]⟩
        · have hmemU : r.val ∈ unused := by
            simp only [unused, List.mem_filter, List.mem_map, List.mem_range]
            exact ⟨⟨r.val - 1, by omega, by omega⟩, by simpa using hmemL⟩
          obtain ⟨x, hx_mem, hx_mod⟩ := foldl_blockStep_mod_mem N L (unused ++ [N]) r.val
            (List.mem_append_left [N] hmemU)
          rw [← hL'_eq] at hx_mem
          obtain ⟨i, hi, hgi⟩ := hmem_to_idx x hx_mem
          exact ⟨i, hi, by rw [hgi, hx_mod, ZMod.natCast_zmod_val]⟩

private lemma fangSandorBlock_prefix {k l : ℕ} (hkl : k ≤ l) :
    fangSandorBlock k <+: fangSandorBlock l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (foldl_blockStep_prefix _ (fangSandorBlock (k + d)) _)

/-- Coherence of the greedy block tower: for every stage `k` and index `m < fangSandorMod k`, the
`m`-th entry of `fangSandorBlock k` agrees with `fangSandorSeq m`. -/
theorem fangSandorBlock_getD_eq_seq {k m : ℕ} (hm : m < (fangSandorBlock k).length) :
    (fangSandorBlock k).getD m 0 = fangSandorSeq m := by
  rw [fangSandorSeq_def]
  have hm_len : m < (fangSandorBlock m).length := by have := (fangSandorBlock_props m).1; omega
  rcases le_total k m with hkm | hmk
  · obtain ⟨t, ht⟩ := fangSandorBlock_prefix hkm
    rw [← ht, list_getD_append_left (fangSandorBlock k) t 0 hm]
  · obtain ⟨t, ht⟩ := fangSandorBlock_prefix hmk
    rw [← ht, list_getD_append_left (fangSandorBlock m) t 0 hm_len]

@[simp, grind =]
theorem fangSandorMod_succ (k : ℕ) :
    fangSandorMod (k + 1) = fangSandorSeq (fangSandorMod k - 1) + 1 := by
  obtain ⟨hk_len, h0, _, hgrow, _, hn_lt, _⟩ := fangSandorBlock_props k
  set L := fangSandorBlock k
  set N := L.getD (L.length - 1) 0 + 1
  set unused := ((List.range (N - 1)).map (· + 1)).filter (· ∉ L)
  obtain ⟨hnodup_L, hsub_L'⟩ := nodup_and_bounds_of_growth (by omega : 1 ≤ L.length) h0 hgrow
  have hunused : unused.length + L.length = N - 1 :=
    unused_length_add_eq (by dsimp only [N]; omega : 2 ≤ N) hnodup_L
      (fun x hx ↦ by obtain ⟨hx1, hx2⟩ := hsub_L' x hx; dsimp only [N] at hx2 ⊢; omega)
  have hlen_succ : (fangSandorBlock (k + 1)).length = N := by
    change ((unused ++ [N]).foldl (blockStep N) L).length = N
    rw [foldl_blockStep_length, List.length_append, List.length_singleton]; omega
  rw [fangSandorMod_def, fangSandorMod_def, hlen_succ]
  dsimp only [N, L] at hk_len ⊢
  exact congrArg (· + 1) (fangSandorBlock_getD_eq_seq (k := k) (by omega))

/-- Combined quadratic-and-quartic step growth bound for `fangSandorSeq`. -/
theorem max_four_sq_mul_pow_four_le_fangSandorSeq_succ (m : ℕ) :
    max 4 ((m + 1) ^ 2) * ((m + 1) ^ 4 * fangSandorSeq m) ≤ fangSandorSeq (m + 1) := by
  have hm_len : m + 2 ≤ (fangSandorBlock (m + 1)).length := by
    have := (fangSandorBlock_props (m + 1)).1; omega
  rw [← fangSandorBlock_getD_eq_seq (k := m + 1) (by omega : m < (fangSandorBlock (m + 1)).length),
    ← fangSandorBlock_getD_eq_seq (k := m + 1)
      (by omega : m + 1 < (fangSandorBlock (m + 1)).length)]
  exact (fangSandorBlock_props (m + 1)).2.2.2.1 m (by omega)

/-- Quartic super-lacunary growth `((m + 1) ^ 4) * fangSandorSeq m ≤ fangSandorSeq (m + 1)` for all
`m : ℕ`. -/
theorem pow_four_mul_le_fangSandorSeq_succ (m : ℕ) :
    (m + 1) ^ 4 * fangSandorSeq m ≤ fangSandorSeq (m + 1) :=
  (Nat.le_mul_of_pos_left _ (le_trans (by decide : 1 ≤ 4) (le_max_left _ _))).trans
    (max_four_sq_mul_pow_four_le_fangSandorSeq_succ m)

/-- Every entry `fangSandorSeq m` is positive (`1 ≤ fangSandorSeq m`). -/
theorem one_le_fangSandorSeq (m : ℕ) : 1 ≤ fangSandorSeq m := by
  induction m with
  | zero => decide
  | succ m ih =>
    exact le_trans ih ((Nat.le_mul_of_pos_left _ (Nat.one_le_pow 4 (m + 1) (Nat.succ_pos m))).trans
      (pow_four_mul_le_fangSandorSeq_succ m))

/-- `fangSandorSeq` is strictly increasing on `ℕ`. -/
theorem strictMono_fangSandorSeq : StrictMono fangSandorSeq :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have h := max_four_sq_mul_pow_four_le_fangSandorSeq_succ m
    have h4 : 4 ≤ max 4 ((m + 1) ^ 2) := le_max_left _ _
    have hp : 1 ≤ (m + 1) ^ 4 := Nat.one_le_pow 4 (m + 1) (Nat.succ_pos m)
    have hm1 := one_le_fangSandorSeq m
    have hmul : 4 * fangSandorSeq m ≤ fangSandorSeq (m + 1) :=
      (Nat.mul_le_mul h4 (Nat.le_mul_of_pos_left _ hp)).trans h
    omega

private lemma foldl_blockStep_getD_step (N : ℕ) :
    ∀ (acc : List ℕ) (rs : List ℕ) {i : ℕ},
      1 ≤ i → acc.length ≤ i → i < acc.length + rs.length →
      ∃ rem ∈ rs,
        (rs.foldl (blockStep N) acc).getD i 0 =
          ((i + 4) ^ 2 * i ^ 4 * (rs.foldl (blockStep N) acc).getD (i - 1) 0) * N + rem := by
  intro acc rs
  induction rs generalizing acc with
  | nil => intro i _ _ hlt; simp at hlt; omega
  | cons r rs ih =>
    intro i hi1 hle hlt
    set acc₁ := blockStep N acc r
    have hacc₁_len : acc₁.length = acc.length + 1 := by
      simp only [acc₁, blockStep, List.length_append, List.length_singleton]
    by_cases heq : i = acc.length
    · obtain ⟨t, ht⟩ := foldl_blockStep_prefix N acc₁ rs
      have hget_i : (rs.foldl (blockStep N) acc₁).getD i 0 = acc₁.getD i 0 := by
        rw [← ht, list_getD_append_left acc₁ t 0 (by omega)]
      have hget_im1 : (rs.foldl (blockStep N) acc₁).getD (i - 1) 0 = acc.getD (i - 1) 0 := by
        rw [← ht, list_getD_append_left acc₁ t 0 (by omega)]
        dsimp only [acc₁]
        rw [blockStep, list_getD_append_left acc _ 0 (by omega)]
      refine ⟨r, List.mem_cons_self, ?_⟩
      simp only [List.foldl_cons]
      rw [hget_i, hget_im1]
      dsimp only [acc₁]
      rw [blockStep, list_getD_append_right acc _ 0 (by omega), heq, Nat.sub_self,
        List.getD_cons_zero]
    · simp only [List.length_cons] at hlt
      obtain ⟨rem, hrem, hform⟩ := ih acc₁ hi1 (by omega) (by omega)
      exact ⟨rem, List.mem_cons_of_mem r hrem, hform⟩

private lemma foldl_blockStep_pos_ne (N : ℕ) :
    ∀ (acc : List ℕ) (rs : List ℕ),
      1 ≤ acc.length →
      (∀ x ∈ acc, 1 ≤ x ∧ x ≠ N) →
      (∀ r ∈ rs, 1 ≤ r) →
      ∀ x ∈ rs.foldl (blockStep N) acc, 1 ≤ x ∧ x ≠ N := by
  intro acc rs
  induction rs generalizing acc with
  | nil => intro _ hacc _; exact hacc
  | cons r rs ih =>
    intro hlen hacc hrs
    have hr1 : 1 ≤ r := hrs r List.mem_cons_self
    set acc₁ := blockStep N acc r
    have hacc₁_len : 1 ≤ acc₁.length := by
      simp only [acc₁, blockStep, List.length_append, List.length_singleton]; omega
    have hacc₁ : ∀ x ∈ acc₁, 1 ≤ x ∧ x ≠ N := fun x hx ↦ by
      simp only [acc₁, blockStep, List.mem_append, List.mem_singleton] at hx
      rcases hx with hxL | rfl
      · exact hacc x hxL
      · have hlt : acc.length - 1 < acc.length := Nat.sub_lt hlen Nat.one_pos
        have hlast_pos : 1 ≤ acc.getD (acc.length - 1) 0 := by
          rw [list_getD_eq_getElem acc 0 hlt]; exact (hacc _ (List.getElem_mem hlt)).1
        have hcoef : 1 ≤ (acc.length + 4) ^ 2 * acc.length ^ 4 * acc.getD (acc.length - 1) 0 :=
          Nat.mul_pos (Nat.mul_pos (by nlinarith) (Nat.one_le_pow 4 acc.length hlen)) hlast_pos
        have hge : N + 1 ≤
            ((acc.length + 4) ^ 2 * acc.length ^ 4 * acc.getD (acc.length - 1) 0) * N + r := by
          nlinarith
        exact ⟨by omega, by omega⟩
    exact ih acc₁ hacc₁_len hacc₁ (fun y hy ↦ hrs y (List.mem_cons_of_mem r hy))

/-- Non-divisibility `(j + 1) ^ 4 * fangSandorSeq j ∤ fangSandorSeq (j + 1)` for every `1 ≤ j`
(at `j = 0`, `1 ^ 4 * 1 ∣ 4`). -/
theorem fangSandorSeq_succ_not_dvd_of_pos {j : ℕ} (hj : 1 ≤ j) :
    ¬ ((j + 1) ^ 4 * fangSandorSeq j ∣ fangSandorSeq (j + 1)) := by
  classical
  have hex : ∃ m, j + 1 < (fangSandorBlock m).length :=
    ⟨j + 1, by have := (fangSandorBlock_props (j + 1)).1; omega⟩
  set k₁ := Nat.find hex
  have hk₁_lt : j + 1 < (fangSandorBlock k₁).length := Nat.find_spec hex
  have hk₁_ne0 : k₁ ≠ 0 := fun h0 ↦ by
    rw [h0, fangSandorBlock_zero, List.length_cons, List.length_cons, List.length_nil] at hk₁_lt
    omega
  obtain ⟨k, hk₁_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₁_ne0
  have hk_le : (fangSandorBlock k).length ≤ j + 1 := by
    by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega : k < k₁) hlt
  have hk_succ_lt : j + 1 < (fangSandorBlock (k + 1)).length := by simpa only [hk₁_eq] using hk₁_lt
  obtain ⟨hk_len, h0, _, hgrow, _, hn_lt, _⟩ := fangSandorBlock_props k
  set L := fangSandorBlock k
  set N := L.getD (L.length - 1) 0 + 1
  set unused := ((List.range (N - 1)).map (· + 1)).filter (· ∉ L)
  have hN_ge4 : 4 ≤ N := by dsimp only [N]; omega
  obtain ⟨_, hsub_L'⟩ := nodup_and_bounds_of_growth (by omega : 1 ≤ L.length) h0 hgrow
  have hrs_pos : ∀ r ∈ unused ++ [N], 1 ≤ r := fun r hr ↦ by
    rcases List.mem_append.mp hr with hu | hN_mem
    · simp only [unused, List.mem_filter, List.mem_map, List.mem_range] at hu; omega
    · simp only [List.mem_singleton] at hN_mem; omega
  have hL'_eq : fangSandorBlock (k + 1) = (unused ++ [N]).foldl (blockStep N) L := rfl
  have hL'_len : L.length + (unused ++ [N]).length = (fangSandorBlock (k + 1)).length := by
    rw [hL'_eq, foldl_blockStep_length]
  obtain ⟨rem, hrem_mem, hform⟩ :=
    foldl_blockStep_getD_step N L (unused ++ [N]) (by omega) hk_le (by omega)
  simp only [Nat.add_sub_cancel] at hform
  rw [← hL'_eq, fangSandorBlock_getD_eq_seq hk_succ_lt,
    fangSandorBlock_getD_eq_seq (by omega : j < (fangSandorBlock (k + 1)).length)] at hform
  intro hdvd
  rw [hform] at hdvd
  have hseq_dvd_rem : fangSandorSeq j ∣ rem :=
    dvd_trans (dvd_mul_left _ _) ((Nat.dvd_add_right ⟨(j + 1 + 4) ^ 2 * N, by ring⟩).mp hdvd)
  have hrem_pos : 1 ≤ rem := hrs_pos rem hrem_mem
  have hlast_seq : fangSandorSeq (L.length - 1) = N - 1 := by
    dsimp only [N]
    rw [← fangSandorBlock_getD_eq_seq (by omega : L.length - 1 < L.length)]
    dsimp only [L]; omega
  by_cases hj_last : j = L.length - 1
  · have hseq_j : fangSandorSeq j = N - 1 := by rw [hj_last]; exact hlast_seq
    rw [hseq_j] at hseq_dvd_rem
    rcases List.mem_append.mp hrem_mem with hu | hN_mem
    · simp only [unused, List.mem_filter, List.mem_map, List.mem_range] at hu
      have hidx : L.length - 1 < L.length := by omega
      have hlast_mem : N - 1 ∈ L := by
        have heq : L.getD (L.length - 1) 0 = N - 1 := by dsimp only [N]; omega
        rw [← heq, list_getD_eq_getElem L 0 hidx]; exact List.getElem_mem hidx
      have hrem_ne : rem ≠ N - 1 := fun h ↦ by simp [h, hlast_mem] at hu
      have := Nat.le_of_dvd (by omega) hseq_dvd_rem; omega
    · simp only [List.mem_singleton] at hN_mem; rw [hN_mem] at hseq_dvd_rem
      have hdvd1 := Nat.dvd_sub hseq_dvd_rem (dvd_refl (N - 1))
      rw [show N - (N - 1) = 1 by omega, Nat.dvd_one] at hdvd1; omega
  · have hgt_N1 : N - 1 < fangSandorSeq j := hlast_seq ▸ strictMono_fangSandorSeq (by omega)
    have hrem_le : rem ≤ N := by
      rcases List.mem_append.mp hrem_mem with hu | hN_mem
      · simp only [unused, List.mem_filter, List.mem_map, List.mem_range] at hu; omega
      · simp only [List.mem_singleton] at hN_mem; omega
    have := Nat.le_of_dvd (by omega) hseq_dvd_rem
    have hseq_eq_N : fangSandorSeq j = N := by omega
    have hj_lt' : j < (fangSandorBlock (k + 1)).length := by omega
    have hmem_L' : N ∈ fangSandorBlock (k + 1) := by
      rw [← hseq_eq_N, ← fangSandorBlock_getD_eq_seq hj_lt', list_getD_eq_getElem _ 0 hj_lt']
      exact List.getElem_mem hj_lt'
    have hL_ne : ∀ x ∈ L, 1 ≤ x ∧ x ≠ N := fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := hsub_L' x hx; dsimp only [N] at hx2 ⊢; exact ⟨hx1, by omega⟩
    exact (foldl_blockStep_pos_ne N L (unused ++ [N]) (by omega) hL_ne
      hrs_pos N (hL'_eq ▸ hmem_L')).2 rfl

/-- Every shifted greedy modulus satisfies `2 ≤ fangSandorMod k`. -/
theorem two_le_fangSandorMod (k : ℕ) : 2 ≤ fangSandorMod k := by
  rw [fangSandorMod_def]; have := (fangSandorBlock_props k).1; omega

/-- Divisibility `fangSandorMod k ∣ fangSandorSeq (fangSandorMod k - 1)` at every greedy stage `k`.
-/
theorem fangSandorMod_dvd_seq (k : ℕ) :
    fangSandorMod k ∣ fangSandorSeq (fangSandorMod k - 1) := by
  have hk2 := two_le_fangSandorMod k
  rw [fangSandorMod_def] at hk2 ⊢
  rw [← fangSandorBlock_getD_eq_seq (k := k) (by omega)]
  exact (fangSandorBlock_props k).2.2.2.2.1

/-- Strict inequality `fangSandorMod k < fangSandorSeq (fangSandorMod k - 1)` at every greedy stage
`k`. -/
theorem fangSandorMod_lt_seq (k : ℕ) :
    fangSandorMod k < fangSandorSeq (fangSandorMod k - 1) := by
  have hk2 := two_le_fangSandorMod k
  rw [fangSandorMod_def] at hk2 ⊢
  rw [← fangSandorBlock_getD_eq_seq (k := k) (by omega)]
  exact (fangSandorBlock_props k).2.2.2.2.2.1

/-- `fangSandorMod` is strictly increasing on `ℕ`. -/
theorem strictMono_fangSandorMod : StrictMono fangSandorMod :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [fangSandorMod_succ]
    have hlt := fangSandorMod_lt_seq k
    omega

/-- The first `fangSandorMod k` terms of `fangSandorSeq` form a complete residue system modulo
`fangSandorMod k`. -/
theorem fangSandorSeq_completeResidue_mod (k : ℕ) (r : ZMod (fangSandorMod k)) :
    ∃ i < fangSandorMod k, (fangSandorSeq i : ZMod (fangSandorMod k)) = r := by
  obtain ⟨i, hi, hir⟩ := (fangSandorBlock_props k).2.2.2.2.2.2 r
  exact ⟨i, hi, by rwa [← fangSandorBlock_getD_eq_seq hi]⟩

/-- The Fang–Sándor thin positive-integer set `A = Set.range fangSandorSeq`. -/
@[expose] def fangSandorA : Set ℕ :=
  Set.range fangSandorSeq

/-- Definitional unfolding of `fangSandorA`. -/
theorem fangSandorA_def : fangSandorA = Set.range fangSandorSeq := rfl

@[simp, grind =]
theorem mem_fangSandorA {n : ℕ} : n ∈ fangSandorA ↔ ∃ m, fangSandorSeq m = n := Iff.rfl

/-- `fangSandorA` consists exclusively of positive integers (`fangSandorA ⊆ Set.Ici 1`). -/
theorem fangSandorA_subset_Ici_one : fangSandorA ⊆ Set.Ici 1 := by
  rintro _ ⟨m, rfl⟩
  exact Set.mem_Ici.mpr (one_le_fangSandorSeq m)

/-- `fangSandorA` is infinite. -/
theorem infinite_fangSandorA : fangSandorA.Infinite :=
  Set.infinite_range_of_injective strictMono_fangSandorSeq.injective

@[simp, grind =]
theorem natCount_fangSandorA_seq (m : ℕ) : fangSandorA.natCount (fangSandorSeq m) = m + 1 := by
  rw [fangSandorA_def, (Set.range fangSandorSeq).natCount_def]
  have hset : Set.range fangSandorSeq ∩ Set.Iic (fangSandorSeq m) =
      fangSandorSeq '' Set.Iic m := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iic, Set.mem_image]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, strictMono_fangSandorSeq.le_iff_le.mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, strictMono_fangSandorSeq.monotone hi⟩
  have hcoe : ((Finset.Iic m : Finset ℕ) : Set ℕ) = Set.Iic m := by ext i; simp
  rw [hset, Set.ncard_image_of_injective _ strictMono_fangSandorSeq.injective, ← hcoe,
    Set.ncard_coe_finset, Nat.card_Iic]

@[simp, grind =]
theorem natMaxLe_fangSandorA_seq (m : ℕ) :
    fangSandorA.natMaxLe (fangSandorSeq m) = fangSandorSeq m :=
  le_antisymm (fangSandorA.natMaxLe_le _) (Set.le_natMaxLe ⟨m, rfl⟩ le_rfl)

/-- The `m`-th element of `fangSandorA` in increasing order equals `fangSandorSeq m`. -/
theorem nth_fangSandorA (m : ℕ) : Nat.nth (· ∈ fangSandorA) m = fangSandorSeq m := by
  have hmem : Nat.nth (· ∈ fangSandorA) m ∈ fangSandorA :=
    Nat.nth_mem_of_infinite infinite_fangSandorA m
  obtain ⟨j, hj⟩ := hmem
  have hc1 := natCount_fangSandorA_seq j
  have hc2 : fangSandorA.natCount (fangSandorSeq j) = m + 1 :=
    hj ▸ Set.natCount_nth_of_infinite infinite_fangSandorA m
  rw [← hj, show j = m by omega]

/-- `fangSandorA` satisfies the super-lacunary condition `IsSuperLacunary` (`a_{n+1} /
(n * a_n) → +∞`). -/
theorem isSuperLacunary_fangSandorA : IsSuperLacunary fangSandorA := by
  rw [isSuperLacunary_iff]
  refine ⟨infinite_fangSandorA, Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈max B 0⌉₊, fun n hn ↦ ?_⟩⟩
  rw [nth_fangSandorA (n + 1), nth_fangSandorA n]
  have han_pos : (0 : ℝ) < (fangSandorSeq n : ℝ) := by exact_mod_cast one_le_fangSandorSeq n
  rw [le_div_iff₀ (mul_pos (by positivity) han_pos)]
  have hgrow : ((n + 1 : ℕ) : ℝ) ^ 4 * (fangSandorSeq n : ℝ) ≤ (fangSandorSeq (n + 1) : ℝ) := by
    exact_mod_cast pow_four_mul_le_fangSandorSeq_succ n
  have hB_le : B ≤ (n : ℝ) + 1 := by
    have h1 : max B 0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith [le_max_left B 0]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hB_le3 : B ≤ ((n : ℝ) + 1) ^ 3 :=
    hB_le.trans (by nlinarith [mul_le_mul_of_nonneg_right hsq (by linarith : 0 ≤ (n : ℝ) + 1)])
  calc B * (((n : ℝ) + 1) * (fangSandorSeq n : ℝ))
      ≤ ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * (fangSandorSeq n : ℝ)) :=
        mul_le_mul_of_nonneg_right hB_le3 (mul_nonneg (by positivity) han_pos.le)
    _ = ((n + 1 : ℕ) : ℝ) ^ 4 * (fangSandorSeq n : ℝ) := by push_cast; ring
    _ ≤ (fangSandorSeq (n + 1) : ℝ) := hgrow

/-- Exact modular covering identity `L(a_{n_k}) = a_{n_k} / n_k` along the greedy modulus sequence
`fangSandorMod`. -/
theorem modCoverNum_fangSandorA_mod (k : ℕ) :
    fangSandorA.modCoverNum (fangSandorSeq (fangSandorMod k - 1)) =
      fangSandorSeq (fangSandorMod k - 1) / fangSandorMod k := by
  have hk2 := two_le_fangSandorMod k
  refine Set.modCoverNum_eq_div_of_completeResidue (by omega) (one_le_fangSandorSeq _)
    (fangSandorMod_dvd_seq k) ?_ ?_
  · rw [natCount_fangSandorA_seq]; omega
  · intro r
    obtain ⟨i, hi, hir⟩ := fangSandorSeq_completeResidue_mod k r
    exact ⟨fangSandorSeq i, ⟨⟨i, rfl⟩, Set.mem_Iic.mpr (strictMono_fangSandorSeq.monotone
      (by omega))⟩, hir⟩

end GreedyConstruction

end Papers.arxiv_2209_08509
