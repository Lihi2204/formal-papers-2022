module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee Ern Tan, "Counting rotational subsets
   of the circle $\mathbb{R}/\mathbb{Z}$ under the angle multiplying map $t\mapsto dt$",
   arXiv:2207.03594, https://arxiv.org/abs/2207.03594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MonotoneSequence
public import PaperLib.Dynamics.Circle.PeriodicExpansion

/-!
# Section 2 Supporting Lemmas for Rotational Circle Subsets

Formalization of the supporting results in Section 2 from Yee Ern Tan, *Counting rotational subsets
of the circle $\mathbb{R}/\mathbb{Z}$ under the angle-multiplying map $t \mapsto dt$*,
arXiv:2207.03594 (`main.tex`, `\date{June 24, 2023}`).

## Main declarations

- **Shift equivariance**:
  - `Papers.arxiv_2207_03594.eq_1_shift_periodicTuple`,
    `Papers.arxiv_2207_03594.eq_1_shift_periodicTuple_val`,
    `Papers.arxiv_2207_03594.eq_1_shift_periodicTuple_int`,
    `Papers.arxiv_2207_03594.exists_digit_lt_of_periodicTuple_ne_zero`.
- **Preimage open intervals and leading-digit separation**:
  - `Papers.arxiv_2207_03594.preimageOpenInterval`,
    `Papers.arxiv_2207_03594.mem_preimageOpenInterval_iff`,
    `Papers.arxiv_2207_03594.isOpen_preimageOpenInterval`,
    `Papers.arxiv_2207_03594.mem_preimageOpenInterval_iff_unitCircleRep`,
    `Papers.arxiv_2207_03594.pairwise_disjoint_preimageOpenInterval`,
    `Papers.arxiv_2207_03594.compl_iUnion_preimageOpenInterval_eq_preimage_zero`,
    `Papers.arxiv_2207_03594.mem_preimage_zero_iff_not_mem_iUnion`,
    `Papers.arxiv_2207_03594.periodicTuple_mem_preimageOpenInterval_iff`,
    `Papers.arxiv_2207_03594.lemma_2_2_leading_digit_lt_iff`.
- **Modified lexicographic comparison**:
  - `Papers.arxiv_2207_03594.lemma_2_3_periodicTupleNat_lt`,
    `Papers.arxiv_2207_03594.lemma_2_3_periodicTuple_lt`,
    `Papers.arxiv_2207_03594.lemma_2_3_periodicTuple_lt_of_ne_zero`,
    `Papers.arxiv_2207_03594.counterexample_lemma_2_3_all_max`.
- **$r$-sequences and strict-jump bijection**:
  - `Papers.arxiv_2207_03594.RSequence`, `Papers.arxiv_2207_03594.IsRSequence`,
    `Papers.arxiv_2207_03594.rSequenceEquivIsRSequence`,
    `Papers.arxiv_2207_03594.card_rSequence`, `Papers.arxiv_2207_03594.card_rSequence_zero`,
    `Papers.arxiv_2207_03594.rSequenceJumpEquiv`,
    `Papers.arxiv_2207_03594.lemma_2_4_jump_bijection`,
    `Papers.arxiv_2207_03594.card_rSequence_jump_eq`,
    `Papers.arxiv_2207_03594.card_rSequence_jump_one`,
    `Papers.arxiv_2207_03594.counterexample_lemma_2_4_index_bound`.

## Source correspondence

- `main.tex` (Section 2, lines 78–123):
  - Definition and Eq. (1) (`\label{shift}`, lines 79–87):
    `eq_1_shift_periodicTuple`, `eq_1_shift_periodicTuple_val`, `eq_1_shift_periodicTuple_int`.
  - Open preimage intervals $I_j$ and $\sigma_d^{-1}(0)$ (line 96):
    `preimageOpenInterval`, `isOpen_preimageOpenInterval`, `pairwise_disjoint_preimageOpenInterval`,
    `compl_iUnion_preimageOpenInterval_eq_preimage_zero`,
    `periodicTuple_mem_preimageOpenInterval_iff`.
  - Lemma 2.2 (`\label{d}`, lines 97–103): `lemma_2_2_leading_digit_lt_iff`.
  - Lemma 2.3 (`\label{lex}`, lines 105–110): `lemma_2_3_periodicTupleNat_lt`,
    `lemma_2_3_periodicTuple_lt`, `lemma_2_3_periodicTuple_lt_of_ne_zero`.
  - Definition (lines 112–114): `RSequence`, `IsRSequence`, `card_rSequence`.
  - Lemma 2.4 (`\label{bij}`, lines 116–122): `rSequenceJumpEquiv`, `lemma_2_4_jump_bijection`,
    `card_rSequence_jump_eq`.

## Formalization Notes

- **All-$(d - 1)$ tuple identification at $0 \in \mathbb{R}/\mathbb{Z}$ (lines 83, 105–110)**:
  The prose remark after `\label{def}` (line 83) and Lemma 2.3 (`\label{lex}`, lines 105–110)
  state without restriction that lexicographical order on base-$d$ periodic $q$-tuples agrees
  with the $[0, 1)$ order on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. However, $(d - 1, \dots, d - 1)$
  represents $0.\overline{(d-1)} = 1 \equiv 0 \in \mathbb{T}$, which has $[0, 1)$-representative
  $0$. Thus at $d = 2, q = 2, m = 1$, $s = (0, 1)$ and $t = (1, 1)$ satisfy all hypotheses of
  Lemma 2.3, yet $t = 0 < 1/3 = s$ in $\mathbb{T}$ (`counterexample_lemma_2_3_all_max`). Requiring
  $b$ to omit $(d - 1, \dots, d - 1)$ (equivalently `periodicTuple d q b ≠ 0`) makes Lemma 2.3
  unconditional (`lemma_2_3_periodicTuple_lt`), while `lemma_2_3_periodicTupleNat_lt` holds
  unconditionally.
- **Index-bound typo in Lemma 2.4 (`\label{bij}`, line 117)**:
  `main.tex` states the strict-jump condition $a_i < a_{i+1}$ `"for some fixed 1 \le i \le r - 1"`
  instead of $1 \le i \le k - 1$: when $k < r$ (e.g. $r = 4, k = 2, i = 2$), $1 \le i \le r - 1$
  does not index an entry $a_{i+1}$ of a length-$k$ sequence
  (`counterexample_lemma_2_4_index_bound`), whereas the bijection holds for all
  $1 \le i \le k - 1$ (including positions $i > r - 1$ used later, e.g. $r = 2, k = 4, i = 3$).
-/

public section

namespace Papers.arxiv_2207_03594

open Dynamics Function Set
open scoped Combinatorics

/-! ### Periodic tuples and shift equivariance -/

section PeriodicTuplesAndShift

/-- Modular shift equivariance for periodic base-$d$ $q$-tuples under any nonnegative integer
representative `k'` of `k : ZMod q`. -/
theorem eq_1_shift_periodicTuple {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) {k : ZMod q} {k' : ℕ} (hk : (k' : ZMod q) = k) :
    (circleMulMap d)^[k'] (periodicTuple d q a) = periodicTuple d q (fun i ↦ a (i + k)) := by
  rw [iterate_circleMulMap_periodicTuple hd a k', hk]

/-- Canonical `ZMod.val` shift equivariance for periodic base-$d$ $q$-tuples. -/
theorem eq_1_shift_periodicTuple_val {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) (k : ZMod q) :
    (circleMulMap d)^[k.val] (periodicTuple d q a) = periodicTuple d q (fun i ↦ a (i + k)) :=
  eq_1_shift_periodicTuple hd a (ZMod.natCast_zmod_val k)

/-- Integer-representative shift equivariance for periodic base-$d$ $q$-tuples using the
canonical nonnegative remainder `(k % q).toNat`. -/
theorem eq_1_shift_periodicTuple_int {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) (k : ℤ) :
    (circleMulMap d)^[(k % (q : ℤ)).toNat] (periodicTuple d q a) =
      periodicTuple d q (fun i ↦ a (i + (k : ZMod q))) := by
  refine eq_1_shift_periodicTuple hd a ?_
  have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr (NeZero.pos q)
  have hmod_nonneg : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k hq_pos.ne'
  have hcast : (((k % (q : ℤ)).toNat : ℕ) : ZMod q) = ((k % (q : ℤ) : ℤ) : ZMod q) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod_nonneg]
  rw [hcast, ZMod.intCast_mod]

/-- Whenever `periodicTuple d q a ≠ 0` (for $2 \le d$ and $q \ne 0$), at least one digit of `a`
is strictly less than $d - 1$. -/
theorem exists_digit_lt_of_periodicTuple_ne_zero {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a : ZMod q → Fin d} (ha : periodicTuple d q a ≠ 0) :
    ∃ i : ZMod q, (a i : ℕ) < d - 1 := by
  by_contra h
  push Not at h
  have hmax : ∀ i : ZMod q, (a i : ℕ) = d - 1 := fun i ↦
    le_antisymm (Nat.le_sub_one_of_lt (a i).isLt) (h i)
  exact ha ((periodicTuple_eq_zero_iff hd a).mpr (Or.inr hmax))

end PeriodicTuplesAndShift

/-! ### Open preimage intervals and leading-digit separation -/

section PreimageOpenIntervals

/-- The $j$-th open preimage interval $(j/d, (j+1)/d)_{\mathbb{S}}$ in `UnitAddCircle` avoiding
the preimage of $0$ under `circleMulMap d`. -/
noncomputable def preimageOpenInterval (d : ℕ) (j : Fin d) : Set UnitAddCircle :=
  circleIoo ((j.val : ℝ) / d) (((j.val : ℝ) + 1) / d)

/-- Definitional equality for `preimageOpenInterval`. -/
lemma preimageOpenInterval_def (d : ℕ) (j : Fin d) :
    preimageOpenInterval d j = circleIoo ((j.val : ℝ) / d) (((j.val : ℝ) + 1) / d) := by
  rfl

/-- Membership characterization for `preimageOpenInterval`. -/
@[simp, grind =]
lemma mem_preimageOpenInterval_iff (d : ℕ) (j : Fin d) (t : UnitAddCircle) :
    t ∈ preimageOpenInterval d j ↔
      ∃ x ∈ Set.Ioo ((j.val : ℝ) / d) (((j.val : ℝ) + 1) / d), (x : UnitAddCircle) = t := by
  rw [preimageOpenInterval_def, mem_circleIoo_iff]

/-- Every preimage interval `preimageOpenInterval d j` is open in `UnitAddCircle`. -/
theorem isOpen_preimageOpenInterval (d : ℕ) (j : Fin d) : IsOpen (preimageOpenInterval d j) := by
  rw [preimageOpenInterval_def]
  exact isOpen_circleIoo _ _

/-- Membership in `preimageOpenInterval d j` expressed in fundamental-domain coordinates
`unitCircleRep t`. -/
theorem mem_preimageOpenInterval_iff_unitCircleRep (d : ℕ) (j : Fin d) (t : UnitAddCircle) :
    t ∈ preimageOpenInterval d j ↔
      (j.val : ℝ) / d < unitCircleRep t ∧ unitCircleRep t < ((j.val : ℝ) + 1) / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  constructor
  · intro ht
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_preimageOpenInterval_iff d j t).mp ht
    have hlo : (0 : ℝ) ≤ (j.val : ℝ) / d := by positivity
    have hhi : ((j.val : ℝ) + 1) / d ≤ 1 := by
      rw [div_le_one hd_pos]
      exact_mod_cast j.isLt
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hlo.trans hx1.le, hx2.trans_le hhi⟩
    rw [unitCircleRep_coe_of_mem_Ico hxIco]
    exact ⟨hx1, hx2⟩
  · rintro ⟨h1, h2⟩
    exact (mem_preimageOpenInterval_iff d j t).mpr ⟨unitCircleRep t, ⟨h1, h2⟩, coe_unitCircleRep t⟩

/-- Distinct open preimage intervals `preimageOpenInterval d j` are pairwise disjoint. -/
theorem pairwise_disjoint_preimageOpenInterval (d : ℕ) :
    Pairwise (Disjoint on preimageOpenInterval d) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro t hti htj
  have hi := (mem_preimageOpenInterval_iff_unitCircleRep d i t).mp hti
  have hj := (mem_preimageOpenInterval_iff_unitCircleRep d j t).mp htj
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have h1 : (i.val : ℝ) < (j.val : ℝ) + 1 := by
    have h := hi.1.trans hj.2
    exact (div_lt_div_iff_of_pos_right hd_pos).mp h
  have h2 : (j.val : ℝ) < (i.val : ℝ) + 1 := by
    have h := hj.1.trans hi.2
    exact (div_lt_div_iff_of_pos_right hd_pos).mp h
  have h1_nat : i.val < j.val + 1 := by exact_mod_cast h1
  have h2_nat : j.val < i.val + 1 := by exact_mod_cast h2
  exact hij (Fin.ext (by omega))

/-- For $1 \le d$, the complement of $\bigcup_{j < d} I_j$ in `UnitAddCircle` is the
`circleMulMap d`-preimage of $0$. -/
theorem compl_iUnion_preimageOpenInterval_eq_preimage_zero {d : ℕ} (hd : 1 ≤ d) :
    (⋃ j : Fin d, preimageOpenInterval d j)ᶜ = { r : UnitAddCircle | circleMulMap d r = 0 } := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  ext r
  rw [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hnot
    have hx_mem := unitCircleRep_mem_Ico r
    have hdx_nonneg : 0 ≤ (d : ℝ) * unitCircleRep r := mul_nonneg hd_pos.le hx_mem.1
    have hdx_lt : (d : ℝ) * unitCircleRep r < d := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hx_mem.2 hd_pos
    have hfl_nonneg : 0 ≤ ⌊(d : ℝ) * unitCircleRep r⌋ := Int.floor_nonneg.mpr hdx_nonneg
    have hfl_lt : ⌊(d : ℝ) * unitCircleRep r⌋ < (d : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hdx_lt)
    let k : ℕ := Int.toNat ⌊(d : ℝ) * unitCircleRep r⌋
    have hk_eq : (k : ℤ) = ⌊(d : ℝ) * unitCircleRep r⌋ := Int.toNat_of_nonneg hfl_nonneg
    have hk_lt : k < d := by omega
    let j : Fin d := ⟨k, hk_lt⟩
    have hk_le : (k : ℝ) ≤ (d : ℝ) * unitCircleRep r := by
      have : ((k : ℤ) : ℝ) ≤ (d : ℝ) * unitCircleRep r := by
        rw [hk_eq]
        exact Int.floor_le _
      exact_mod_cast this
    have hlt_succ : (d : ℝ) * unitCircleRep r < (k : ℝ) + 1 := by
      have : (d : ℝ) * unitCircleRep r < ((k : ℤ) : ℝ) + 1 := by
        rw [hk_eq]
        exact Int.lt_floor_add_one _
      exact_mod_cast this
    have hmem_hi : unitCircleRep r < ((j.val : ℝ) + 1) / d := (lt_div_iff₀' hd_pos).mpr hlt_succ
    have hnot_j : ¬ ((j.val : ℝ) / d < unitCircleRep r ∧
        unitCircleRep r < ((j.val : ℝ) + 1) / d) :=
      fun h ↦ hnot ⟨j, (mem_preimageOpenInterval_iff_unitCircleRep d j r).mpr h⟩
    have hle_lo : unitCircleRep r ≤ (j.val : ℝ) / d := by
      by_contra hgt
      exact hnot_j ⟨lt_of_not_ge hgt, hmem_hi⟩
    have hmul_le : (d : ℝ) * unitCircleRep r ≤ k := (le_div_iff₀' hd_pos).mp hle_lo
    have hmul_eq : (d : ℝ) * unitCircleRep r = (k : ℝ) := le_antisymm hmul_le hk_le
    rw [← coe_unitCircleRep r, circleMulMap_coe, hmul_eq]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨k, by simp⟩
  · intro hr0 ⟨j, hj⟩
    have hbounds := (mem_preimageOpenInterval_iff_unitCircleRep d j r).mp hj
    have hcoe0 : (((d : ℝ) * unitCircleRep r : ℝ) : UnitAddCircle) = 0 := by
      rw [← circleMulMap_coe, coe_unitCircleRep, hr0]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hcoe0
    rw [zsmul_one] at hm
    have hmul1 : (j.val : ℝ) < (m : ℝ) := by
      rw [hm]
      exact (div_lt_iff₀' hd_pos).mp hbounds.1
    have hmul2 : (m : ℝ) < (j.val : ℝ) + 1 := by
      rw [hm]
      exact (lt_div_iff₀' hd_pos).mp hbounds.2
    have hm1 : (j.val : ℤ) < m := by exact_mod_cast hmul1
    have hm2 : m < (j.val : ℤ) + 1 := by exact_mod_cast hmul2
    omega

/-- For $1 \le d$, `circleMulMap d r = 0` iff `r` lies outside every open preimage interval
`preimageOpenInterval d j`. -/
theorem mem_preimage_zero_iff_not_mem_iUnion {d : ℕ} (hd : 1 ≤ d) (r : UnitAddCircle) :
    circleMulMap d r = 0 ↔ r ∉ ⋃ j : Fin d, preimageOpenInterval d j := by
  have h := Set.ext_iff.mp (compl_iUnion_preimageOpenInterval_eq_preimage_zero hd) r
  simpa [Set.mem_compl_iff] using h.symm

/-- If `circleMulMap d (periodicTuple d q a) ≠ 0`, then `periodicTuple d q a` belongs to
`preimageOpenInterval d j` if and only if `j = a 0`. -/
theorem periodicTuple_mem_preimageOpenInterval_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a : ZMod q → Fin d} (ha1 : circleMulMap d (periodicTuple d q a) ≠ 0) (j : Fin d) :
    periodicTuple d q a ∈ preimageOpenInterval d j ↔ j = a 0 := by
  have ha0 : periodicTuple d q a ≠ 0 := fun h0 ↦ ha1 (by rw [h0, circleMulMap_zero])
  have ha_lt : ∃ i : ZMod q, (a i : ℕ) < d - 1 :=
    exists_digit_lt_of_periodicTuple_ne_zero hd ha0
  have hmem0 : periodicTuple d q a ∈ preimageOpenInterval d (a 0) := by
    rw [mem_preimageOpenInterval_iff_unitCircleRep, unitCircleRep_periodicTuple hd ha_lt]
    exact periodicTupleReal_mem_Ioo_of_circleMulMap_ne_zero hd ha0 ha1
  refine ⟨fun hmem ↦ ?_, fun hj ↦ hj ▸ hmem0⟩
  by_contra hne
  exact (pairwise_disjoint_preimageOpenInterval d hne).le_bot ⟨hmem, hmem0⟩

/-- Leading-digit separation for base-$d$ periodic tuples avoiding $\sigma_d^{-1}(0)$:
$a_0 < b_0$ if and only if there exists $r \in \mathbb{T}$ strictly between `s` and `t`
in $[0, 1)$-order with `circleMulMap d r = 0`. -/
theorem lemma_2_2_leading_digit_lt_iff {d q₁ q₂ : ℕ} (hd : 2 ≤ d) [NeZero q₁] [NeZero q₂]
    {a : ZMod q₁ → Fin d} {b : ZMod q₂ → Fin d}
    (ha : circleMulMap d (periodicTuple d q₁ a) ≠ 0)
    (hb : circleMulMap d (periodicTuple d q₂ b) ≠ 0) :
    (a 0 : ℕ) < (b 0 : ℕ) ↔
      ∃ r : UnitAddCircle,
        unitCircleLt (periodicTuple d q₁ a) r ∧
        unitCircleLt r (periodicTuple d q₂ b) ∧
        circleMulMap d r = 0 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hs_mem : periodicTuple d q₁ a ∈ preimageOpenInterval d (a 0) :=
    (periodicTuple_mem_preimageOpenInterval_iff hd ha (a 0)).mpr rfl
  have ht_mem : periodicTuple d q₂ b ∈ preimageOpenInterval d (b 0) :=
    (periodicTuple_mem_preimageOpenInterval_iff hd hb (b 0)).mpr rfl
  have hs_rep := (mem_preimageOpenInterval_iff_unitCircleRep d (a 0) _).mp hs_mem
  have ht_rep := (mem_preimageOpenInterval_iff_unitCircleRep d (b 0) _).mp ht_mem
  constructor
  · intro hab
    let k : ℕ := (a 0 : ℕ) + 1
    let r : UnitAddCircle := (((k : ℝ) / d : ℝ) : UnitAddCircle)
    have hk_le : k ≤ (b 0 : ℕ) := hab
    have hk_lt_d : k < d := lt_of_le_of_lt hk_le (b 0).isLt
    have hr_Ico : (k : ℝ) / d ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hd_pos]
      exact_mod_cast hk_lt_d
    have hr_rep : unitCircleRep r = (k : ℝ) / d := unitCircleRep_coe_of_mem_Ico hr_Ico
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [unitCircleLt_iff, hr_rep]
      simpa [k] using hs_rep.2
    · rw [unitCircleLt_iff, hr_rep]
      have hle : (k : ℝ) / d ≤ ((b 0 : ℕ) : ℝ) / d :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk_le) hd_pos.le
      exact hle.trans_lt ht_rep.1
    · rw [circleMulMap_coe]
      have hmul : (d : ℝ) * ((k : ℝ) / d) = (k : ℝ) := mul_div_cancel₀ _ hd_pos.ne'
      change (((d : ℝ) * ((k : ℝ) / d) : ℝ) : UnitAddCircle) = 0
      rw [hmul]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨k, by simp⟩
  · rintro ⟨r, hsr, hrt, hr0⟩
    have hcoe0 : (((d : ℝ) * unitCircleRep r : ℝ) : UnitAddCircle) = 0 := by
      rw [← circleMulMap_coe, coe_unitCircleRep, hr0]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hcoe0
    rw [zsmul_one] at hm
    have hsr_rep : unitCircleRep (periodicTuple d q₁ a) < unitCircleRep r :=
      (unitCircleLt_iff _ _).mp hsr
    have hrt_rep : unitCircleRep r < unitCircleRep (periodicTuple d q₂ b) :=
      (unitCircleLt_iff _ _).mp hrt
    have hlo : ((a 0 : ℕ) : ℝ) / d < (m : ℝ) / d := by
      have hm_div : unitCircleRep r = (m : ℝ) / d := eq_div_of_mul_eq hd_pos.ne' (by linarith)
      rw [← hm_div]
      exact hs_rep.1.trans hsr_rep
    have hhi : (m : ℝ) / d < ((b 0 : ℕ) + 1 : ℝ) / d := by
      have hm_div : unitCircleRep r = (m : ℝ) / d := eq_div_of_mul_eq hd_pos.ne' (by linarith)
      rw [← hm_div]
      exact hrt_rep.trans ht_rep.2
    have hm_lo : ((a 0 : ℕ) : ℝ) < (m : ℝ) := (div_lt_div_iff_of_pos_right hd_pos).mp hlo
    have hm_hi : (m : ℝ) < ((b 0 : ℕ) : ℝ) + 1 := (div_lt_div_iff_of_pos_right hd_pos).mp hhi
    have hm_lo_int : ((a 0 : ℕ) : ℤ) < m := by exact_mod_cast hm_lo
    have hm_hi_int : m < ((b 0 : ℕ) : ℤ) + 1 := by exact_mod_cast hm_hi
    omega

end PreimageOpenIntervals

/-! ### Modified lexicographic comparison -/

section LexicographicComparison

private lemma lex_of_forall_ne_le_of_pred_lt {d q : ℕ} [NeZero q] {a b : ZMod q → Fin d}
    {m : ZMod q} (hm : m ≠ 0) (hle : ∀ i : ZMod q, i ≠ m → a i ≤ b i)
    (hlt : a (m - 1) < b (m - 1)) :
    ∃ j : Fin q, (∀ i < j, a i.val = b i.val) ∧ a j.val < b j.val := by
  have hm_pos : 0 < m.val := by
    by_contra h0
    have hm0 : m.val = 0 := Nat.eq_zero_of_not_pos h0
    apply hm
    rw [← ZMod.natCast_zmod_val m, hm0, Nat.cast_zero]
  let j₀ : Fin q := ⟨m.val - 1, Nat.lt_trans (Nat.sub_lt hm_pos Nat.zero_lt_one) (ZMod.val_lt m)⟩
  have hj₀_cast : (j₀.val : ZMod q) = m - 1 := by
    apply eq_sub_of_add_eq
    have hj₀_add : j₀.val + 1 = m.val := Nat.sub_add_cancel hm_pos
    rw [← Nat.cast_one, ← Nat.cast_add, hj₀_add, ZMod.natCast_zmod_val]
  have hcast_ne : ∀ i : Fin q, i ≤ j₀ → (i.val : ZMod q) ≠ m := by
    intro i hij heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt i.isLt] at hval
    have hij_val : i.val ≤ j₀.val := hij
    have hj₀_lt : j₀.val < m.val := Nat.sub_lt hm_pos Nat.zero_lt_one
    omega
  let S : Finset (Fin q) := Finset.univ.filter (fun i : Fin q ↦ i ≤ j₀ ∧ a i.val < b i.val)
  have hj₀_mem : j₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, le_rfl, ?_⟩
    rw [hj₀_cast]
    exact hlt
  let j : Fin q := S.min' ⟨j₀, hj₀_mem⟩
  have hj_mem : j ∈ S := Finset.min'_mem S ⟨j₀, hj₀_mem⟩
  have hj_le : j ≤ j₀ := (Finset.mem_filter.mp hj_mem).2.1
  have hj_lt : a j.val < b j.val := (Finset.mem_filter.mp hj_mem).2.2
  refine ⟨j, fun i hij ↦ ?_, hj_lt⟩
  have hi_le : i ≤ j₀ := hij.le.trans hj_le
  have hle_i : a i.val ≤ b i.val := hle i.val (hcast_ne i hi_le)
  have hnot_lt : ¬ a i.val < b i.val := fun hilt ↦
    (not_le_of_gt hij) (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_le, hilt⟩))
  exact le_antisymm hle_i (not_lt.mp hnot_lt)

/-- Modified lexicographic comparison on base-$d$ numerators `periodicTupleNat`: if `m ≠ 0` in
`ZMod q`, `a i ≤ b i` for all `i ≠ m`, and `a (m - 1) < b (m - 1)`, then
`periodicTupleNat d q a < periodicTupleNat d q b` unconditionally. -/
theorem lemma_2_3_periodicTupleNat_lt {d q : ℕ} [NeZero q] {a b : ZMod q → Fin d}
    {m : ZMod q} (hm : m ≠ 0) (hle : ∀ i : ZMod q, i ≠ m → a i ≤ b i)
    (hlt : a (m - 1) < b (m - 1)) :
    periodicTupleNat d q a < periodicTupleNat d q b :=
  (periodicTupleNat_lt_iff_lex a b).mpr (lex_of_forall_ne_le_of_pred_lt hm hle hlt)

/-- Modified lexicographic comparison on `UnitAddCircle`: when `b` omits the all-$(d - 1)$ tuple,
`m ≠ 0` in `ZMod q`, `a i ≤ b i` for all `i ≠ m`, and `a (m - 1) < b (m - 1)`, we have
`unitCircleLt (periodicTuple d q a) (periodicTuple d q b)`. -/
theorem lemma_2_3_periodicTuple_lt {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a b : ZMod q → Fin d} (hb : ∃ j : ZMod q, (b j : ℕ) < d - 1)
    {m : ZMod q} (hm : m ≠ 0) (hle : ∀ i : ZMod q, i ≠ m → a i ≤ b i)
    (hlt : a (m - 1) < b (m - 1)) :
    unitCircleLt (periodicTuple d q a) (periodicTuple d q b) :=
  unitCircleLt_periodicTuple_of_lex hd hb (lex_of_forall_ne_le_of_pred_lt hm hle hlt)

/-- Modified lexicographic comparison on `UnitAddCircle` whenever `periodicTuple d q b ≠ 0`. -/
theorem lemma_2_3_periodicTuple_lt_of_ne_zero {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a b : ZMod q → Fin d} (hb : periodicTuple d q b ≠ 0)
    {m : ZMod q} (hm : m ≠ 0) (hle : ∀ i : ZMod q, i ≠ m → a i ≤ b i)
    (hlt : a (m - 1) < b (m - 1)) :
    unitCircleLt (periodicTuple d q a) (periodicTuple d q b) :=
  lemma_2_3_periodicTuple_lt hd (exists_digit_lt_of_periodicTuple_ne_zero hd hb) hm hle hlt

/-- Sharpness counterexample showing the necessity of excluding the all-$(d - 1)$ tuple in
circle-order digit comparisons: at $d = 2, q = 2, m = 1$, $a = (0, 1)$ and $b = (1, 1)$ satisfy
$m \ne 0$, $a_i \le b_i$ for $i \ne m$, $a_{m - 1} < b_{m - 1}$, and
`periodicTupleNat 2 2 a < periodicTupleNat 2 2 b`, yet `periodicTuple 2 2 b = 0`, so
`¬ unitCircleLt (periodicTuple 2 2 a) (periodicTuple 2 2 b)`. -/
theorem counterexample_lemma_2_3_all_max :
    ∃ (a b : ZMod 2 → Fin 2) (m : ZMod 2),
      m ≠ 0 ∧
      (∀ i : ZMod 2, i ≠ m → a i ≤ b i) ∧
      a (m - 1) < b (m - 1) ∧
      periodicTupleNat 2 2 a < periodicTupleNat 2 2 b ∧
      ¬ unitCircleLt (periodicTuple 2 2 a) (periodicTuple 2 2 b) := by
  let a : ZMod 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  let b : ZMod 2 → Fin 2 := fun _ ↦ 1
  have hm : (1 : ZMod 2) ≠ 0 := by decide
  have hle : ∀ i : ZMod 2, i ≠ 1 → a i ≤ b i := fun i _ ↦ Fin.le_last (a i)
  have hlt : a ((1 : ZMod 2) - 1) < b ((1 : ZMod 2) - 1) := by decide
  refine ⟨a, b, 1, hm, hle, hlt, lemma_2_3_periodicTupleNat_lt hm hle hlt,
    not_unitCircleLt_periodicTuple_zero_one_one_one⟩

end LexicographicComparison

/-! ### Nondecreasing $r$-sequences and strict-jump bijection -/

section RSequences

/-- An $r$-sequence of length $k$: a nondecreasing sequence `Fin k →o Fin r`. -/
abbrev RSequence (r k : ℕ) : Type := Fin k →o Fin r

/-- Predicate characterizing an $r$-sequence of length $k$ represented as a function
`Fin k → ℕ`. -/
def IsRSequence (r : ℕ) {k : ℕ} (a : Fin k → ℕ) : Prop :=
  Monotone a ∧ ∀ i : Fin k, a i < r

/-- Definitional equality for `IsRSequence`. -/
lemma isRSequence_def (r : ℕ) {k : ℕ} (a : Fin k → ℕ) :
    IsRSequence r a = (Monotone a ∧ ∀ i : Fin k, a i < r) := by
  rfl

/-- Characterization of `IsRSequence`. -/
@[simp, grind =]
lemma isRSequence_iff (r : ℕ) {k : ℕ} (a : Fin k → ℕ) :
    IsRSequence r a ↔ Monotone a ∧ ∀ i : Fin k, a i < r := by
  exact Iff.rfl

/-- Canonical equivalence between `RSequence r k` and functions `Fin k → ℕ` satisfying
`IsRSequence r`. -/
def rSequenceEquivIsRSequence (r k : ℕ) :
    RSequence r k ≃ { a : Fin k → ℕ // IsRSequence r a } where
  toFun f := ⟨fun i ↦ (f i).val, fun _ _ hij ↦ f.monotone hij, fun i ↦ (f i).isLt⟩
  invFun a := ⟨fun i ↦ ⟨a.1 i, ((isRSequence_iff r a.1).mp a.2).2 i⟩,
    fun _ _ hij ↦ ((isRSequence_iff r a.1).mp a.2).1 hij⟩
  left_inv _ := DFunLike.ext _ _ fun _ ↦ Fin.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `rSequenceEquivIsRSequence` at index `i`. -/
@[simp, grind =]
lemma rSequenceEquivIsRSequence_apply (r k : ℕ) (f : RSequence r k) (i : Fin k) :
    (rSequenceEquivIsRSequence r k f).1 i = (f i).val := by
  rfl

/-- Evaluation of `(rSequenceEquivIsRSequence).symm` at index `i`. -/
@[simp, grind =]
lemma rSequenceEquivIsRSequence_symm_apply (r k : ℕ)
    (a : { a : Fin k → ℕ // IsRSequence r a }) (i : Fin k) :
    ((rSequenceEquivIsRSequence r k).symm a i).val = a.1 i := by
  rfl

/-- Stars-and-bars count: for $1 \le r$, there are $\binom{r - 1 + k}{r - 1}$ $r$-sequences of
length $k$. -/
theorem card_rSequence (r k : ℕ) (hr : 1 ≤ r) [Fintype (RSequence r k)] :
    Fintype.card (RSequence r k) = (r - 1 + k).choose (r - 1) :=
  Combinatorics.card_orderHom_fin k r hr

/-- For $1 \le k$, there are no $0$-sequences of length $k$. -/
theorem card_rSequence_zero {k : ℕ} (hk : 1 ≤ k) [Fintype (RSequence 0 k)] :
    Fintype.card (RSequence 0 k) = 0 :=
  Combinatorics.card_orderHom_fin_zero_of_pos hk

/-- Explicit shift bijection between $r$-sequences of length $k$ with a strict jump at
$i : \mathrm{Fin}\, k$ ($i + 1 < k$) and $(r - 1)$-sequences of length $k$, subtracting $1$ from
all entries strictly past index $i$. -/
def rSequenceJumpEquiv (r k : ℕ) (hr : 1 ≤ r) (i : Fin k) (hi : i.val + 1 < k) :
    { a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ } ≃ RSequence (r - 1) k where
  toFun a :=
    Combinatorics.jumpShiftEquiv k (r - 1) i hi
      ⟨{ toFun := fun j ↦ (a.1 j).cast (Nat.sub_add_cancel hr).symm
         monotone' := fun _ _ h ↦ a.1.monotone h }, a.2⟩
  invFun b :=
    ⟨{ toFun := fun j ↦
          (((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b).1 j).cast
            (Nat.sub_add_cancel hr)
       monotone' := fun _ _ h ↦
          ((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b).1.monotone h },
      ((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b).2⟩
  left_inv a := by
    refine Subtype.ext (DFunLike.ext _ _ fun j ↦ Fin.ext ?_)
    let a' : { f : Fin k →o Fin (r - 1 + 1) // f i < f ⟨i.val + 1, hi⟩ } :=
      ⟨{ toFun := fun t ↦ (a.1 t).cast (Nat.sub_add_cancel hr).symm
         monotone' := fun _ _ h ↦ a.1.monotone h }, a.2⟩
    have hinv : (((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm
        (Combinatorics.jumpShiftEquiv k (r - 1) i hi a')).1 j).val = (a'.1 j).val :=
      congrArg (fun x ↦ (x.1 j).val)
        ((Combinatorics.jumpShiftEquiv k (r - 1) i hi).left_inv a')
    exact hinv
  right_inv b := by
    refine DFunLike.ext _ _ fun j ↦ Fin.ext ?_
    let b' : Fin k →o Fin (r - 1 + 1) :=
      { toFun := fun t ↦
          ((((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b).1 t).cast
            (Nat.sub_add_cancel hr)).cast (Nat.sub_add_cancel hr).symm
        monotone' := fun _ _ h ↦
          ((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b).1.monotone h }
    have hb'_eq : (⟨b', ((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b).2⟩ :
        { f : Fin k →o Fin (r - 1 + 1) // f i < f ⟨i.val + 1, hi⟩ }) =
        (Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b :=
      Subtype.ext (DFunLike.ext _ _ fun _ ↦ Fin.ext rfl)
    have hinv : (Combinatorics.jumpShiftEquiv k (r - 1) i hi
        ((Combinatorics.jumpShiftEquiv k (r - 1) i hi).symm b) j).val = (b j).val :=
      congrArg (fun x ↦ (x j).val)
        ((Combinatorics.jumpShiftEquiv k (r - 1) i hi).right_inv b)
    rw [← hb'_eq] at hinv
    exact hinv

/-- Definitional expansion of `rSequenceJumpEquiv` at index `j`. -/
theorem rSequenceJumpEquiv_def (r k : ℕ) (hr : 1 ≤ r) (i : Fin k) (hi : i.val + 1 < k)
    (a : { a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ }) (j : Fin k) :
    (rSequenceJumpEquiv r k hr i hi a j).val =
      if j ≤ i then (a.1 j).val else (a.1 j).val - 1 := by
  let a' : { f : Fin k →o Fin (r - 1 + 1) // f i < f ⟨i.val + 1, hi⟩ } :=
    ⟨{ toFun := fun t ↦ (a.1 t).cast (Nat.sub_add_cancel hr).symm
       monotone' := fun _ _ h ↦ a.1.monotone h }, a.2⟩
  exact Combinatorics.jumpShiftEquiv_apply_val k (r - 1) i hi a' j

/-- Forward evaluation of `rSequenceJumpEquiv` at index `j`. -/
@[simp, grind =]
theorem rSequenceJumpEquiv_apply_val (r k : ℕ) (hr : 1 ≤ r) (i : Fin k) (hi : i.val + 1 < k)
    (a : { a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ }) (j : Fin k) :
    (rSequenceJumpEquiv r k hr i hi a j).val =
      if j ≤ i then (a.1 j).val else (a.1 j).val - 1 :=
  rSequenceJumpEquiv_def r k hr i hi a j

/-- Inverse evaluation of `rSequenceJumpEquiv` at index `j`. -/
@[simp, grind =]
theorem rSequenceJumpEquiv_symm_apply_val (r k : ℕ) (hr : 1 ≤ r) (i : Fin k) (hi : i.val + 1 < k)
    (b : RSequence (r - 1) k) (j : Fin k) :
    (((rSequenceJumpEquiv r k hr i hi).symm b).1 j).val =
      if j ≤ i then (b j).val else (b j).val + 1 :=
  Combinatorics.jumpShiftEquiv_symm_apply_val k (r - 1) i hi b j

/-- Forward evaluation of `rSequenceJumpEquiv` for `j ≤ i`. -/
theorem rSequenceJumpEquiv_apply_of_le {r k : ℕ} (hr : 1 ≤ r) {i : Fin k} (hi : i.val + 1 < k)
    (a : { a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ }) {j : Fin k} (hj : j ≤ i) :
    (rSequenceJumpEquiv r k hr i hi a j).val = (a.1 j).val := by
  simp [hj]

/-- Forward evaluation of `rSequenceJumpEquiv` for `i < j`. -/
theorem rSequenceJumpEquiv_apply_of_lt {r k : ℕ} (hr : 1 ≤ r) {i : Fin k} (hi : i.val + 1 < k)
    (a : { a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ }) {j : Fin k} (hj : i < j) :
    (rSequenceJumpEquiv r k hr i hi a j).val = (a.1 j).val - 1 := by
  simp [not_le.mpr hj]

/-- Inverse evaluation of `rSequenceJumpEquiv` for `j ≤ i`. -/
theorem rSequenceJumpEquiv_symm_apply_of_le {r k : ℕ} (hr : 1 ≤ r) {i : Fin k} (hi : i.val + 1 < k)
    (b : RSequence (r - 1) k) {j : Fin k} (hj : j ≤ i) :
    (((rSequenceJumpEquiv r k hr i hi).symm b).1 j).val = (b j).val := by
  simp [hj]

/-- Inverse evaluation of `rSequenceJumpEquiv` for `i < j`. -/
theorem rSequenceJumpEquiv_symm_apply_of_lt {r k : ℕ} (hr : 1 ≤ r) {i : Fin k} (hi : i.val + 1 < k)
    (b : RSequence (r - 1) k) {j : Fin k} (hj : i < j) :
    (((rSequenceJumpEquiv r k hr i hi).symm b).1 j).val = (b j).val + 1 := by
  simp [not_le.mpr hj]

/-- Existence of a bijection between $r$-sequences of length $k$ having a strict jump at
$i$ ($i + 1 < k$) and $(r - 1)$-sequences of length $k$, for every $r \ge 1$. -/
theorem lemma_2_4_jump_bijection (r k : ℕ) (hr : 1 ≤ r) (i : Fin k) (hi : i.val + 1 < k) :
    Nonempty ({ a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ } ≃ RSequence (r - 1) k) :=
  ⟨rSequenceJumpEquiv r k hr i hi⟩

/-- For $2 \le r$ and $i + 1 < k$, there are $\binom{r - 2 + k}{r - 2}$ $r$-sequences of
length $k$ with a strict jump at $i$. -/
theorem card_rSequence_jump_eq (r k : ℕ) (hr : 2 ≤ r) (i : Fin k) (hi : i.val + 1 < k)
    [Fintype { a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ }] :
    Fintype.card { a : RSequence r k // a i < a ⟨i.val + 1, hi⟩ } =
      (r - 2 + k).choose (r - 2) :=
  Combinatorics.card_orderHom_jump_eq hr i hi

/-- No $1$-sequence of length $k$ has a strict jump at $i$ ($i + 1 < k$). -/
theorem card_rSequence_jump_one (k : ℕ) (i : Fin k) (hi : i.val + 1 < k)
    [Fintype { a : RSequence 1 k // a i < a ⟨i.val + 1, hi⟩ }] :
    Fintype.card { a : RSequence 1 k // a i < a ⟨i.val + 1, hi⟩ } = 0 :=
  Combinatorics.card_orderHom_jump_one i hi

/-- Witness showing that the upper index bound $1 \le i \le r - 1$ for strict-jump bijections
is mismatched with the sequence length $k$: at $r = 4, k = 2$, the 1-based index $i = 2$
satisfies $1 \le i \le r - 1$ yet $i \ge k$ is out of bounds for length-$2$ sequences, whereas
at $r = 2, k = 4$, the 0-based index $2$ (1-based index $3 > r - 1$) yields a valid strict-jump
bijection sending $(0, 0, 0, 1)$ to $(0, 0, 0, 0)$. -/
theorem counterexample_lemma_2_4_index_bound :
    (1 ≤ 2 ∧ 2 ≤ 4 - 1 ∧ ¬ (2 < (2 : ℕ))) ∧
      ∃ f : { a : RSequence 2 4 // a 2 < a ⟨(2 : Fin 4).val + 1, by decide⟩ },
        f.1 = ⟨fun j ↦ if j.val < 3 then 0 else 1,
          fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩ ∧
        rSequenceJumpEquiv 2 4 (by decide) 2 (by decide) f =
          ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ := by
  refine ⟨by decide, ?_⟩
  let f₀ : RSequence 2 4 :=
    ⟨fun j ↦ if j.val < 3 then 0 else 1,
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hf₀ : f₀ 2 < f₀ ⟨(2 : Fin 4).val + 1, by decide⟩ := by decide
  refine ⟨⟨f₀, hf₀⟩, rfl, DFunLike.ext _ _ fun j ↦ Fin.ext ?_⟩
  fin_cases j <;> simp [f₀]

end RSequences

end Papers.arxiv_2207_03594
