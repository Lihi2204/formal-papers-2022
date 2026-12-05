module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02879.BijectionEven

/-!
# General-$d$ Bijection, Bijective Proof of $\mathrm{dif}_d \ge \mathrm{mod}'_d$, and Fu--Tang

This module formalizes Section 3.3 (`main.tex:736-812`) and the bijective proofs of Theorems
`thm:ineq` (`main.tex:269-271, 548`) and `thm:FT` (Fu--Tang, `main.tex:168-171, 748-750`) of
Lin--Xiong--Yan (`arXiv:2204.02879`) under standard Lean axioms, building on the general-$d$
recursive bijection `phi d n hd` constructed in `BijectionEven`.

## Main declarations

- `seqModCompl_tildePhiWord_le_seqDif`, `seqModCompl_tildePhi_le_seqDif`,
  `modComplCount_phi_le_difCount`: inequality $\mathrm{mod}'_d(\phi_d(\lambda)) \le
  \mathrm{dif}_d(\lambda)$ (`eq:statd`, `main.tex:743, 762`).
- `seqDif_tildePhiInvWord_eq_zero_of_seqModCompl_eq_zero`,
  `seqDif_eq_zero_iff_seqModCompl_tildePhiWord_eq_zero`,
  `seqDif_eq_zero_iff_seqModCompl_tildePhi_eq_zero`,
  `difCount_eq_zero_iff_modComplCount_phi_eq_zero`: zero characterization
  $\mathrm{dif}_d(\lambda) = 0 \iff \mathrm{mod}'_d(\phi_d(\lambda)) = 0$ (`main.tex:745,
  800-810`).
- `thm_bijd`: Theorem `thm:bijd` (`main.tex:740-746`).
- `tildePhiWord_two_examples`: orbit verification for $\tilde\phi_2$ (`main.tex:772-776`).
- `sum_modComplCount_le_sum_difCount_bijective`: bijective proof of Theorem `thm:ineq`.
- `thm_fu_tang`, `thm_stra_of_fu_tang`: Theorem `thm:FT` (Fu--Tang) and its $d = 1$ recovery of
  Theorem `thm:stra` (Straub).

## Source correspondence

Corresponds to Theorem `thm:FT` (`main.tex:168-171`), Theorem `thm:ineq` (`main.tex:269-271`), and
Section 3.3 (`main.tex:736-812`) of `arXiv:2204.02879`.

## Formalization Notes

None in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

private theorem listLengthRec (P : List Bool → Prop) (w : List Bool)
    (step : ∀ w, (∀ w', w'.length < w.length → P w') → P w) : P w := by
  suffices h : ∀ n w, w.length ≤ n → P w from h w.length w le_rfl
  intro n
  induction n with
  | zero => intro w hw; exact step w fun w' hw' ↦ by omega
  | succ n ih => intro w hw; exact step w fun w' hw' ↦ ih w' (by omega)

private theorem seqModCompl_eq_zero_of_length_le_two (d : ℕ) {w : List Bool}
    (hw : w.length ≤ 2) : seqModCompl d w = 0 := by
  rw [seqModCompl_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have := i.isLt
  omega

private theorem seqDif_eq_zero_of_length_le_two (d : ℕ) {w : List Bool}
    (hw : w.length ≤ 2) : seqDif d w = 0 := by
  rw [seqDif_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have := i.isLt
  omega

private theorem listBool_length_eq_count (u : List Bool) :
    u.length = u.count false + u.count true := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp [ih] <;> omega

private theorem eq_replicate_false_of_count_true_eq_zero {u : List Bool}
    (hu : u.count true = 0) : u = List.replicate u.length false := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ ?_⟩
  cases b with
  | false => rfl
  | true => exact absurd (List.count_pos_iff.mpr hb) (by omega)

private theorem hasTrueWithin_replicate_false (d k : ℕ) :
    hasTrueWithin d (List.replicate k false) = false := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    cases k with
    | zero => simp
    | succ k => simpa [List.replicate_succ] using ih k

private theorem hasTrueWithin_replicate_false_append (d : ℕ) (r : List Bool) :
    hasTrueWithin d (List.replicate d false ++ r) = false := by
  induction d with
  | zero => simp
  | succ d ih => simpa [List.replicate_succ, List.cons_append] using ih

private theorem count_true_eq_zero_of_seqModCompl_false_false {d : ℕ} (hd : 1 ≤ d)
    {u v : List Bool} (hu : u.count false < d)
    (hmod : seqModCompl d (false :: false :: (u ++ v)) = 0) :
    u.count true = 0 := by
  by_contra hne
  have hmem : true ∈ u := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
  rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjt⟩
  let w := false :: false :: (u ++ v)
  let i : Fin w.length := ⟨j + 2, by simp [w]; omega⟩
  have hwi : w[i.val] = true := by
    simp [w, i, List.getElem_append_left hj, hjt]
  have hzb : zerosBefore w i.val = zerosBefore u j + 2 := by
    simp only [w, i, zerosBefore_cons_false]
    rw [zerosBefore_append_of_le (le_of_lt hj)]
  have hle : zerosBefore u j ≤ u.count false := zerosBefore_le u j
  have hnot : ¬ (zerosBefore w i.val ≡ 1 [MOD d + 1]) := by
    rw [hzb]
    intro hcong
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at hcong
    rcases eq_or_lt_of_le (show zerosBefore u j + 2 ≤ d + 1 from by omega) with heq | hlt
    · rw [heq, Nat.mod_self] at hcong; omega
    · rw [Nat.mod_eq_of_lt hlt] at hcong; omega
  have hpos : 0 < seqModCompl d w := by
    rw [seqModCompl_def]
    have hi2 : 2 ≤ i.val := by simp [i]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2, hwi, hnot⟩⟩
  exact absurd hmod (Nat.ne_of_gt hpos)

/-! ### Inequality `eq:statd`: `seqModCompl` vs `seqDif` -/

/-- For every `d ≥ 1` and every `01`-sequence `w` starting with `false`,
$\widetilde{\mathrm{mod}}'_d(\tilde\phi_d(w)) \le \widetilde{\mathrm{dif}}_d(w)$
(`eq:statd`, `main.tex:762`). -/
theorem seqModCompl_tildePhiWord_le_seqDif {d : ℕ} (hd : 1 ≤ d) {w : List Bool}
    (hw : w.head? = some false) :
    seqModCompl d (tildePhiWord d w) ≤ seqDif d w := by
  revert hw
  refine listLengthRec
    (fun w ↦ w.head? = some false → seqModCompl d (tildePhiWord d w) ≤ seqDif d w)
    w fun w ih hw ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩
  · simp [seqModCompl_eq_zero_of_length_le_two]
  · simp [seqModCompl_eq_zero_of_length_le_two]
  · rcases List.head?_eq_some_iff.mp
        (tildePhiWord_head?_false d (w := false :: c :: s) rfl) with ⟨r, hr⟩
    rw [tildePhiWord_false_false_eq (List.cons_ne_nil c s) hr, seqModCompl_false_true, ← hr,
      seqDif_false_false]
    exact ih (false :: c :: s) (by simp) rfl
  · simp [seqModCompl_eq_zero_of_length_le_two]
  · rw [tildePhiWord_false_true_cons]
    set p := splitAtZeroCount d (c :: s)
    have hcnt_lt : p.1.count false < d := splitAtZeroCount_fst_count_false_lt hd (c :: s)
    rcases eq_or_ne p.2 [] with hv0 | hvne
    · have happ := splitAtZeroCount_append d (c :: s)
      rw [hv0, List.append_nil] at happ
      rw [hv0, tildePhiWord_nil, List.append_nil,
        seqModCompl_false_false_of_count_false_lt hd hcnt_lt, ← happ,
        seqDif_false_true_of_count_false_lt hd hcnt_lt]
    · have hcnt_eq : p.1.count false = d - 1 := splitAtZeroCount_fst_count_false_eq hd hvne
      have hvhd : p.2.head? = some false := splitAtZeroCount_snd_head? hd hvne
      have hphd : (tildePhiWord d p.2).head? = some false := tildePhiWord_head?_false d hvhd
      have hcnt2 : (false :: false :: p.1).count false = d + 1 := by
        simp [hcnt_eq]; omega
      have hlhs :
          seqModCompl d (false :: false :: p.1 ++ tildePhiWord d p.2) =
            p.1.count true + seqModCompl d (tildePhiWord d p.2) := by
        rw [List.cons_append, List.cons_append, ← List.cons_append, ← List.cons_append,
          seqModCompl_append_of_count_false hd hcnt2 hphd,
          seqModCompl_false_false_of_count_false_lt hd hcnt_lt]
      have hih := ih p.2
        (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp)) hvhd
      have hrhs : p.1.count true + seqDif d p.2 ≤ seqDif d (false :: true :: c :: s) := by
        have happ := splitAtZeroCount_append d (c :: s)
        rw [← happ, ← seqDif_false_true_of_count_false_lt hd hcnt_lt]
        exact seqDif_append_le (u := false :: true :: p.1) (v := p.2) rfl hvhd
      exact hlhs ▸ (Nat.add_le_add_left hih _).trans hrhs

/-- Sequence-level form of `eq:statd` on `LambdaSeq n`. -/
theorem seqModCompl_tildePhi_le_seqDif {d n : ℕ} (hd : 1 ≤ d) (w : LambdaSeq n) :
    seqModCompl d (tildePhi d n hd w).1 ≤ seqDif d w.1 := by
  rw [tildePhi_apply_val]
  exact seqModCompl_tildePhiWord_le_seqDif hd w.2.2.1

/-- **Theorem `thm:bijd`, first claim (`main.tex:743`)**: for all `d ≥ 1` and every
$\lambda \in \mathcal{H}_n$, $\mathrm{mod}'_d(\phi_d(\lambda)) \le \mathrm{dif}_d(\lambda)$. -/
theorem modComplCount_phi_le_difCount (d n : ℕ) (hd : 1 ≤ d)
    (lam : { lam : SizedPartition // lam ∈ H n }) :
    modComplCount d (phi d n hd lam).1.2 ≤ difCount d lam.1.2 := by
  rw [modComplCount_eq_seqModCompl, difCount_eq_seqDif, equivLambdaSeq_phi, tildePhi_apply_val]
  exact seqModCompl_tildePhiWord_le_seqDif hd (equivLambdaSeq n lam).2.2.1

/-! ### Zero-value characterization and Theorem `thm:bijd` -/

/-- For every `d ≥ 1` and every `01`-sequence `w` starting with `false`, if
$\widetilde{\mathrm{mod}}'_d(w) = 0$ then $\widetilde{\mathrm{dif}}_d(\tilde\phi_d^{-1}(w)) = 0$
(`main.tex:800-810`). -/
theorem seqDif_tildePhiInvWord_eq_zero_of_seqModCompl_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {w : List Bool} (hw : w.head? = some false) (hmod : seqModCompl d w = 0) :
    seqDif d (tildePhiInvWord d w) = 0 := by
  revert hw hmod
  refine listLengthRec
    (fun w ↦ w.head? = some false → seqModCompl d w = 0 → seqDif d (tildePhiInvWord d w) = 0)
    w fun w ih hw hmod ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩
  · simp [seqDif_eq_zero_of_length_le_two]
  · simp [seqDif_eq_zero_of_length_le_two]
  · rw [tildePhiInvWord_false_false_cons]
    set p := splitAtZeroCount d (c :: s)
    have happ := splitAtZeroCount_append d (c :: s)
    have hcnt_lt : p.1.count false < d := splitAtZeroCount_fst_count_false_lt hd (c :: s)
    have hmod' : seqModCompl d (false :: false :: (p.1 ++ p.2)) = 0 := by
      dsimp only [p] at happ ⊢
      rwa [happ]
    have htrue0 : p.1.count true = 0 :=
      count_true_eq_zero_of_seqModCompl_false_false hd hcnt_lt hmod'
    have hrep : p.1 = List.replicate p.1.length false :=
      eq_replicate_false_of_count_true_eq_zero htrue0
    rcases eq_or_ne p.2 [] with hv0 | hvne
    · rw [hv0, tildePhiInvWord_nil, List.append_nil]
      conv_lhs => rw [hrep]
      rw [seqDif_cons, listBoolDifAll_cons_true, hasTrueWithin_replicate_false,
        ← List.append_nil (List.replicate p.1.length false),
        listBoolDifAll_replicate_false_append, listBoolDifAll_nil]
      simp
    · have hcnt_eq : p.1.count false = d - 1 := splitAtZeroCount_fst_count_false_eq hd hvne
      have hlen_p1 : p.1.length = d - 1 := by
        have := listBool_length_eq_count p.1
        omega
      have hrep_d : p.1 = List.replicate (d - 1) false := hlen_p1 ▸ hrep
      have hvhd : p.2.head? = some false := splitAtZeroCount_snd_head? hd hvne
      have hcnt2 : (false :: false :: p.1).count false = d + 1 := by
        simp [hcnt_eq]; omega
      have hmod_p2 : seqModCompl d p.2 = 0 := by
        have hsp := seqModCompl_append_of_count_false hd hcnt2 hvhd
        rw [List.cons_append, List.cons_append, hmod'] at hsp
        omega
      have hih := ih p.2
        (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp)) hvhd hmod_p2
      rcases List.head?_eq_some_iff.mp (tildePhiInvWord_head?_false d hvhd) with ⟨r, hr⟩
      have hrep_app :
          List.replicate (d - 1) false ++ false :: r = List.replicate d false ++ r := by
        conv_rhs => rw [show d = (d - 1) + 1 from by omega, List.replicate_add, List.replicate_one]
        simp [List.append_assoc]
      rw [hr, List.cons_append, List.cons_append, hrep_d, hrep_app, seqDif_cons,
        listBoolDifAll_cons_true, hasTrueWithin_replicate_false_append,
        listBoolDifAll_replicate_false_append, ← seqDif_cons d false r, ← hr, hih]
      simp
  · simp [seqDif_eq_zero_of_length_le_two]
  · rcases List.head?_eq_some_iff.mp
        (tildePhiInvWord_head?_false d (w := false :: c :: s) rfl) with ⟨r, hr⟩
    rw [tildePhiInvWord_false_true_eq (List.cons_ne_nil c s) hr, seqDif_false_false, ← hr]
    rw [seqModCompl_false_true] at hmod
    exact ih (false :: c :: s) (by simp) rfl hmod

/-- Word-level equivalence $\widetilde{\mathrm{dif}}_d(w) = 0 \iff
\widetilde{\mathrm{mod}}'_d(\tilde\phi_d(w)) = 0$. -/
theorem seqDif_eq_zero_iff_seqModCompl_tildePhiWord_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {w : List Bool} (hw : w.head? = some false) :
    seqDif d w = 0 ↔ seqModCompl d (tildePhiWord d w) = 0 := by
  constructor
  · intro hdif
    have hle := seqModCompl_tildePhiWord_le_seqDif hd hw
    omega
  · intro hmod
    have hseq := seqDif_tildePhiInvWord_eq_zero_of_seqModCompl_eq_zero hd
      (tildePhiWord_head?_false d hw) hmod
    rwa [tildePhiInvWord_tildePhiWord hd] at hseq

/-- Sequence-level zero equivalence on `LambdaSeq n`. -/
theorem seqDif_eq_zero_iff_seqModCompl_tildePhi_eq_zero {d n : ℕ} (hd : 1 ≤ d)
    (w : LambdaSeq n) :
    seqDif d w.1 = 0 ↔ seqModCompl d (tildePhi d n hd w).1 = 0 := by
  rw [tildePhi_apply_val]
  exact seqDif_eq_zero_iff_seqModCompl_tildePhiWord_eq_zero hd w.2.2.1

/-- **Theorem `thm:bijd`, second claim (`main.tex:745`)**: for all `d ≥ 1` and every
$\lambda \in \mathcal{H}_n$, $\mathrm{dif}_d(\lambda) = 0 \iff
\mathrm{mod}'_d(\phi_d(\lambda)) = 0$. -/
theorem difCount_eq_zero_iff_modComplCount_phi_eq_zero (d n : ℕ) (hd : 1 ≤ d)
    (lam : { lam : SizedPartition // lam ∈ H n }) :
    difCount d lam.1.2 = 0 ↔ modComplCount d (phi d n hd lam).1.2 = 0 := by
  rw [difCount_eq_seqDif, modComplCount_eq_seqModCompl, equivLambdaSeq_phi, tildePhi_apply_val]
  exact seqDif_eq_zero_iff_seqModCompl_tildePhiWord_eq_zero hd (equivLambdaSeq n lam).2.2.1

/-- **Theorem `thm:bijd` (`main.tex:740-746`)**: for every `d ≥ 1` and `n : ℕ`, there exists a
bijection $\phi_d : \mathcal{H}_n \simeq \mathcal{H}_n$ satisfying
$\mathrm{mod}'_d(\phi_d(\lambda)) \le \mathrm{dif}_d(\lambda)$ and
$\mathrm{dif}_d(\lambda) = 0 \iff \mathrm{mod}'_d(\phi_d(\lambda)) = 0$ for every
$\lambda \in \mathcal{H}_n$. -/
theorem thm_bijd (d n : ℕ) (hd : 1 ≤ d) :
    ∃ e : { lam : SizedPartition // lam ∈ H n } ≃ { lam : SizedPartition // lam ∈ H n },
      ∀ lam, modComplCount d (e lam).1.2 ≤ difCount d lam.1.2 ∧
        (difCount d lam.1.2 = 0 ↔ modComplCount d (e lam).1.2 = 0) :=
  ⟨phi d n hd, fun lam ↦
    ⟨modComplCount_phi_le_difCount d n hd lam,
      difCount_eq_zero_iff_modComplCount_phi_eq_zero d n hd lam⟩⟩

/-! ### Orbit examples under $\tilde\phi_2$ (`main.tex:772-776`) -/

/-- Orbit examples from `main.tex:772-776` under $\tilde\phi_2$:
`001 ↦ 011 ↦ 001`, `0101 ↦ 0001 ↦ 0111 ↦ 0011 ↦ 0101`, and
`00001 ↦ 01111 ↦ 00111 ↦ 01011 ↦ 00011 ↦ 01101 ↦ 00101 ↦ 01001 ↦ 00001`. -/
theorem tildePhiWord_two_examples :
    tildePhiWord 2 [false, false, true] = [false, true, true] ∧
    tildePhiWord 2 [false, true, true] = [false, false, true] ∧
    tildePhiWord 2 [false, true, false, true] = [false, false, false, true] ∧
    tildePhiWord 2 [false, false, false, true] = [false, true, true, true] ∧
    tildePhiWord 2 [false, true, true, true] = [false, false, true, true] ∧
    tildePhiWord 2 [false, false, true, true] = [false, true, false, true] ∧
    tildePhiWord 2 [false, false, false, false, true] = [false, true, true, true, true] ∧
    tildePhiWord 2 [false, true, true, true, true] = [false, false, true, true, true] ∧
    tildePhiWord 2 [false, false, true, true, true] = [false, true, false, true, true] ∧
    tildePhiWord 2 [false, true, false, true, true] = [false, false, false, true, true] ∧
    tildePhiWord 2 [false, false, false, true, true] = [false, true, true, false, true] ∧
    tildePhiWord 2 [false, true, true, false, true] = [false, false, true, false, true] ∧
    tildePhiWord 2 [false, false, true, false, true] = [false, true, false, false, true] ∧
    tildePhiWord 2 [false, true, false, false, true] = [false, false, false, false, true] := by
  simp only [tildePhiWord_false_false_cons, tildePhiWord_false_true_cons,
    tildePhiWord_pair_false_true, tildePhiWord_nil, splitAtZeroCount_succ_true,
    splitAtZeroCount_succ_nil, splitAtZeroCount_add_two_false, Nat.zero_add,
    splitAtZeroCount_one_false, List.append_nil, List.nil_append, List.cons_append, and_self]

/-! ### Bijective proofs of Theorem `thm:ineq` and Theorem `thm:FT` (Fu--Tang) -/

/-- **Theorem `thm:ineq` (`main.tex:269-271, 548`), bijective proof**: for all `d ≥ 1` and
`n : ℕ`, $\sum_{\lambda \in \mathcal{H}_n} \mathrm{mod}'_d(\lambda) \le
\sum_{\lambda \in \mathcal{H}_n} \mathrm{dif}_d(\lambda)$. -/
theorem sum_modComplCount_le_sum_difCount_bijective {n d : ℕ} (hd : 1 ≤ d) :
    ∑ lam ∈ H n, modComplCount d lam.2 ≤ ∑ lam ∈ H n, difCount d lam.2 := by
  calc ∑ lam ∈ H n, modComplCount d lam.2
      = ∑ lam : { lam : SizedPartition // lam ∈ H n }, modComplCount d lam.1.2 :=
        (Finset.sum_coe_sort (H n) fun lam ↦ modComplCount d lam.2).symm
    _ = ∑ lam : { lam : SizedPartition // lam ∈ H n },
          modComplCount d (phi d n hd lam).1.2 :=
        (Fintype.sum_equiv (phi d n hd) _ _ fun _ ↦ rfl).symm
    _ ≤ ∑ lam : { lam : SizedPartition // lam ∈ H n }, difCount d lam.1.2 :=
        Finset.sum_le_sum fun lam _ ↦ modComplCount_phi_le_difCount d n hd lam
    _ = ∑ lam ∈ H n, difCount d lam.2 :=
        Finset.sum_coe_sort (H n) fun lam ↦ difCount d lam.2

/-- **Theorem `thm:FT` (Fu--Tang, `main.tex:168-171, 748-750`)**: for `d ≥ 1` and `n : ℕ`,
there are as many partitions in $\mathcal{H}_n$ with all parts congruent to `1` modulo `d + 1` as
with minimal part-difference at least `d`. -/
theorem thm_fu_tang {n d : ℕ} (hd : 1 ≤ d) :
    #{ lam ∈ H n | ∀ a ∈ lam.2.parts, a ≡ 1 [MOD d + 1] } =
      #{ lam ∈ H n | MinPartDiffGe d lam.2 } := by
  refine Finset.card_bij
    (fun lam hlam ↦ ((phi d n hd).symm ⟨lam, (Finset.mem_filter.mp hlam).1⟩).1)
    ?_ ?_ ?_
  · intro lam hlam
    have hmem := (Finset.mem_filter.mp hlam).1
    have hmod : ∀ a ∈ lam.2.parts, a ≡ 1 [MOD d + 1] := (Finset.mem_filter.mp hlam).2
    let pre := (phi d n hd).symm ⟨lam, hmem⟩
    have hphi : (phi d n hd pre).1 = lam := by simp [pre]
    have hzero : modComplCount d (phi d n hd pre).1.2 = 0 := by
      rw [hphi]
      exact modComplCount_eq_zero_iff.mpr hmod
    have hdif : difCount d pre.1.2 = 0 :=
      (difCount_eq_zero_iff_modComplCount_phi_eq_zero d n hd pre).mpr hzero
    exact Finset.mem_filter.mpr ⟨pre.2, minPartDiffGe_iff_difCount_eq_zero.mpr hdif⟩
  · intro lam₁ hlam₁ lam₂ hlam₂ heq
    have hsub :
        (phi d n hd).symm ⟨lam₁, (Finset.mem_filter.mp hlam₁).1⟩ =
          (phi d n hd).symm ⟨lam₂, (Finset.mem_filter.mp hlam₂).1⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((phi d n hd).symm.injective hsub)
  · intro pre hpre
    have hmem := (Finset.mem_filter.mp hpre).1
    have hmin : MinPartDiffGe d pre.2 := (Finset.mem_filter.mp hpre).2
    have hdif : difCount d pre.2 = 0 := minPartDiffGe_iff_difCount_eq_zero.mp hmin
    let img := phi d n hd ⟨pre, hmem⟩
    have hzero : modComplCount d img.1.2 = 0 :=
      (difCount_eq_zero_iff_modComplCount_phi_eq_zero d n hd ⟨pre, hmem⟩).mp hdif
    refine ⟨img.1, Finset.mem_filter.mpr ⟨img.2, modComplCount_eq_zero_iff.mp hzero⟩, ?_⟩
    simp [img]

/-- Specialization of `thm_fu_tang` at `d = 1` recovering **Theorem `thm:stra` (Straub)**:
$\mathcal{H}_n$ contains as many partitions with odd parts as with distinct parts. -/
theorem thm_stra_of_fu_tang (n : ℕ) :
    #{ lam ∈ H n | ∀ a ∈ lam.2.parts, Odd a } =
      #{ lam ∈ H n | lam.2 ∈ Nat.Partition.distincts lam.1 } := by
  have hft := thm_fu_tang (n := n) (d := 1) le_rfl
  have hlhs :
      (H n).filter (fun lam ↦ ∀ a ∈ lam.2.parts, Odd a) =
        (H n).filter (fun lam ↦ ∀ a ∈ lam.2.parts, a ≡ 1 [MOD 1 + 1]) := by
    ext lam
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact forall₂_congr fun a _ ↦ by simp [Nat.ModEq, Nat.odd_iff]
  have hrhs :
      (H n).filter (fun lam ↦ lam.2 ∈ Nat.Partition.distincts lam.1) =
        (H n).filter (fun lam ↦ MinPartDiffGe 1 lam.2) := by
    ext lam
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [minPartDiffGe_iff_difCount_eq_zero, difCount_one, rep_eq_zero_iff_mem_distincts]
  rw [hlhs, hrhs, hft]

end Papers.arxiv_2204_02879
