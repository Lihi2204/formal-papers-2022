module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Larger Greedy Sums for
   Reverse Partially Greedy Bases", arXiv:2208.13291, https://arxiv.org/abs/2208.13291. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13291.EnlargedRPG

/-!
# Isometric `1-(1, RPGII)` and `1`-Reverse Partially Greedy Characterizations

Formalizes the constant-`1` characterizations in Section 3 of Hung Viet Chu, *Larger greedy sums
for reverse partially greedy bases* (`arXiv:2208.13291`) on canonical
`GreedyBasis.BiorthogonalBasis` carriers over `𝕜 ∈ {ℝ, ℂ}`:
1. Theorem `\ref{m6}` (`isEnlargedRPGIIWith_one_one_iff_isRPSLCWith_one_one`): a basis is
   `1-(1, RPGII)` if and only if it is `1-(1, RPSLC)`.
2. Theorem `\ref{m7}` (`isEnlargedRPGIIWith_one_one_iff_oneAdd_and_oneSwap`): a basis is
   `1-(1, RPGII)` if and only if it satisfies `\eqref{e15}` (`SatisfiesOneAddCondition`) and
   `\eqref{e16}` (`SatisfiesOneSwapCondition`).
3. Direct formalization of Dilworth–Khurana Theorem 3.4
   (`isReversePartiallyGreedyWith_one_iff_oneAdd_and_oneSwap`), Corollary `\ref{ca2}`
   (`one_rpgII_tfae`), and Corollary `\ref{ca1}`
   (`isReversePartiallyGreedyWith_one_iff_isEnlargedRPGIIWith_one_one`).
4. Concrete isometric witness on `ZeroAtInftyContinuousMap.biorthogonalBasis`.

## Main declarations

- `Papers.arxiv_2208_13291.isSuppressionQuasiGreedyWith_one_of_oneAddCondition`
- `Papers.arxiv_2208_13291.isEnlargedRPGIIWith_one_one_iff_isRPSLCWith_one_one`
- `Papers.arxiv_2208_13291.isEnlargedRPGIIWith_one_one_iff_oneAdd_and_oneSwap`
- `Papers.arxiv_2208_13291.isReversePartiallyGreedyWith_one_iff_oneAdd_and_oneSwap`
- `Papers.arxiv_2208_13291.one_rpgII_tfae`
- `Papers.arxiv_2208_13291.isReversePartiallyGreedyWith_one_iff_isEnlargedRPGIIWith_one_one`
- `Papers.arxiv_2208_13291.c0_biorthogonalBasis_isEnlargedRPGIIWith_one_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.13291`):
Theorem `\ref{m6}`, Theorem `\ref{m7}` (`\eqref{e15}`–`\eqref{e16}`), Corollary `\ref{ca2}`
(including the cited Dilworth–Khurana Theorem 3.4 proved directly from `\eqref{e15}`–`\eqref{e16}`),
and Corollary `\ref{ca1}`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set GreedyBasis
open scoped Topology

namespace Papers.arxiv_2208_13291

section IsometricCharacterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma indicatorSum_eq_on_one {b : BiorthogonalBasis 𝕜 X} {ε ε' : ℕ → 𝕜} {A : Finset ℕ}
    (h : ∀ n ∈ A, ε n = ε' n) : b.indicatorSum ε A = b.indicatorSum ε' A := by
  rw [b.indicatorSum_def, b.indicatorSum_def]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

/-- Condition `\eqref{e15}` (`SatisfiesOneAddCondition`) implies suppression
`1`-quasi-greediness. -/
theorem isSuppressionQuasiGreedyWith_one_of_oneAddCondition {b : BiorthogonalBasis 𝕜 X}
    (h : SatisfiesOneAddCondition b) : b.IsSuppressionQuasiGreedyWith 1 :=
  b.isSuppressionQuasiGreedyWith_one_of_norm_le_norm_add_basis fun x j hsup _ hj ↦
    (satisfiesOneAddCondition_iff b).mp h x j hsup hj

private lemma oneAddCondition_of_isRPSLCWith_one_one {b : BiorthogonalBasis 𝕜 X}
    (h : IsRPSLCWith b 1 1) : SatisfiesOneAddCondition b :=
  (satisfiesOneAddCondition_iff b).mpr fun x k hsup hk ↦ by
    have hdisj : Disjoint (({k} : Finset ℕ) : Set ℕ) (b.support x) :=
      b.disjoint_coe_support_iff.mpr fun n hn ↦ by
        rw [Finset.mem_singleton.mp hn]
        exact not_not.mp (mt b.mem_support.mpr hk)
    have hlt : FinsetLt {k} ∅ := (finsetLt_iff {k} ∅).mpr fun _ _ _ hb ↦ by simp at hb
    have hle := ((isRPSLCWith_iff b 1 1).mp h).2 x (fun _ ↦ 1) (fun _ ↦ 1) ∅ {k}
      hsup isUnitSign_const_one isUnitSign_const_one (by simp) hdisj hlt (surrounds_empty b x)
    simpa [b.indicatorSum_def] using hle

private lemma oneSwapCondition_of_isRPSLCWith_one_one {b : BiorthogonalBasis 𝕜 X}
    (h : IsRPSLCWith b 1 1) : SatisfiesOneSwapCondition b :=
  (satisfiesOneSwapCondition_iff b).mpr fun x s t j k hsup hs ht hjk hj hk ↦ by
    classical
    let ε : ℕ → 𝕜 := fun _ ↦ t
    let δ : ℕ → 𝕜 := fun _ ↦ s
    have hε : IsUnitSign ε := (isUnitSign_iff ε).mpr fun _ ↦ ht
    have hδ : IsUnitSign δ := (isUnitSign_iff δ).mpr fun _ ↦ hs
    have hdisj : Disjoint (({j} : Finset ℕ) : Set ℕ) (b.support x) :=
      b.disjoint_coe_support_iff.mpr fun n hn ↦ by
        rw [Finset.mem_singleton.mp hn]
        exact not_not.mp (mt b.mem_support.mpr hj)
    have hlt : FinsetLt {j} {k} := (finsetLt_iff {j} {k}).mpr fun a ha c hc ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hc]
      exact hjk
    have hsur : Surrounds b x {k} := (surrounds_iff b x {k}).mpr fun hne n hmin hmax ↦ by
      have hk_min : ({k} : Finset ℕ).min' hne = k := by simp
      have hk_max : ({k} : Finset ℕ).max' hne = k := by simp
      rw [hk_min] at hmin; rw [hk_max] at hmax
      have hnk : n = k := le_antisymm hmax hmin
      exact hnk ▸ not_not.mp (mt b.mem_support.mpr hk)
    have hle := ((isRPSLCWith_iff b 1 1).mp h).2 x ε δ {k} {j}
      hsup hε hδ (by simp) hdisj hlt hsur
    simpa [b.indicatorSum_def, ε, δ] using hle

/-- **Theorem `\ref{m6}`**: a basis satisfies `\eqref{e1}` with constant `1` (`1-(1, RPGII)`) if
and only if it is `1-(1, RPSLC)`. -/
theorem isEnlargedRPGIIWith_one_one_iff_isRPSLCWith_one_one (b : BiorthogonalBasis 𝕜 X) :
    IsEnlargedRPGIIWith b 1 1 ↔ IsRPSLCWith b 1 1 := by
  constructor
  · exact isRPSLCWith_one_of_isEnlargedRPGIIWith_one
  · intro h
    have hℓ : b.IsSuppressionQuasiGreedyWith 1 :=
      isSuppressionQuasiGreedyWith_one_of_oneAddCondition (oneAddCondition_of_isRPSLCWith_one_one h)
    simpa only [one_mul] using isEnlargedRPGIIWith_of_isRPSLCWith le_rfl hℓ h

private lemma norm_le_norm_add_unit_smul_of_oneAdd {b : BiorthogonalBasis 𝕜 X}
    (hadd : SatisfiesOneAddCondition b) {y : X} {k : ℕ} {c : 𝕜}
    (hy : b.coordSupNorm y ≤ 1) (hc : ‖c‖ = 1) (hk : k ∉ b.support y) :
    ‖y‖ ≤ ‖y + c • b k‖ := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hy_sup : b.coordSupNorm (c⁻¹ • y) ≤ 1 := by
    rw [b.coordSupNorm_smul, norm_inv, hc, inv_one, one_mul]; exact hy
  have hk' : k ∉ b.support (c⁻¹ • y) := fun hmem ↦ by
    rw [b.mem_support, map_smul, smul_eq_mul] at hmem
    exact hk (b.mem_support.mpr (right_ne_zero_of_mul hmem))
  have hstep := (satisfiesOneAddCondition_iff b).mp hadd (c⁻¹ • y) k hy_sup hk'
  have hmul := mul_le_mul_of_nonneg_left hstep (norm_nonneg c)
  rwa [← norm_smul, ← norm_smul, smul_add, smul_inv_smul₀ hc0] at hmul

private lemma norm_le_norm_add_indicatorSum_of_oneAdd {b : BiorthogonalBasis 𝕜 X}
    (hadd : SatisfiesOneAddCondition b) {x : X} {δ : ℕ → 𝕜} (B : Finset ℕ)
    (hx : b.coordSupNorm x ≤ 1) (hδ : IsUnitSign δ)
    (hBsupp : Disjoint (B : Set ℕ) (b.support x)) :
    ‖x‖ ≤ ‖x + b.indicatorSum δ B‖ := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B' hqB ih =>
    have hB'supp : Disjoint (B' : Set ℕ) (b.support x) :=
      hBsupp.mono_left (Finset.coe_subset.mpr (Finset.subset_insert q B'))
    have hih := ih hB'supp
    let y : X := x + b.indicatorSum δ B'
    have hysup : b.coordSupNorm y ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
      dsimp only [y]; rw [map_add, b.coord_indicatorSum]
      split_ifs with hnB
      · have hnx : b.coord n x = 0 := b.disjoint_coe_support_iff.mp hB'supp n hnB
        rw [hnx, zero_add]
        exact ((isUnitSign_iff δ).mp hδ n).le
      · rw [add_zero]; exact (b.norm_coord_le_coordSupNorm x n).trans hx
    have hq_not_y : q ∉ b.support y := fun hmem ↦ by
      rw [b.mem_support] at hmem; apply hmem
      have hqx : b.coord q x = 0 :=
        b.disjoint_coe_support_iff.mp hBsupp q (Finset.mem_insert_self q B')
      dsimp only [y]
      rw [map_add, hqx, zero_add, b.coord_indicatorSum, ite_eq_right hqB]
    have hstep := norm_le_norm_add_unit_smul_of_oneAdd hadd hysup ((isUnitSign_iff δ).mp hδ q)
      hq_not_y
    have heq : y + δ q • b q = x + b.indicatorSum δ (insert q B') := by
      dsimp only [y]
      rw [b.indicatorSum_def, b.indicatorSum_def, Finset.sum_insert hqB]; abel
    exact hih.trans (hstep.trans_eq (congrArg norm heq))

private lemma norm_add_indicatorSum_le_of_oneAdd_and_oneSwap {b : BiorthogonalBasis 𝕜 X}
    (hadd : SatisfiesOneAddCondition b) (hswap : SatisfiesOneSwapCondition b) :
    ∀ (n : ℕ) (x : X) (ε δ : ℕ → 𝕜) (A B : Finset ℕ),
      B.card = n → b.coordSupNorm x ≤ 1 → IsUnitSign ε → IsUnitSign δ →
      A.card ≤ B.card → Disjoint (A : Set ℕ) (b.support x) →
      Disjoint (B : Set ℕ) (b.support x) → FinsetLt B A →
      ‖x + b.indicatorSum ε A‖ ≤ ‖x + b.indicatorSum δ B‖ := by
  classical
  intro n
  induction n with
  | zero =>
    intro x ε δ A B hBcard _ _ _ hcard _ _ _
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hBcard
    have hAempty : A = ∅ := Finset.card_eq_zero.mp (by rw [hBcard] at hcard; omega)
    simp only [hAempty, hBempty, b.indicatorSum_empty, add_zero, le_rfl]
  | succ n ih =>
    intro x ε δ A B hBcard hx hε hδ hcard hAsupp hBsupp hBA
    by_cases hAne : A.Nonempty
    · obtain ⟨p, hp⟩ := hAne
      have hBne : B.Nonempty := Finset.card_pos.mp (hBcard ▸ Nat.succ_pos n)
      obtain ⟨q, hq⟩ := hBne
      let A' : Finset ℕ := A.erase p
      let B' : Finset ℕ := B.erase q
      let x' : X := x + ε p • b p
      have hB'card : B'.card = n := by
        rw [Finset.card_erase_of_mem hq, hBcard]; simp
      have hcard' : A'.card ≤ B'.card := by
        rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hq]; omega
      have hx'sup : b.coordSupNorm x' ≤ 1 := b.coordSupNorm_le_iff.mpr fun m ↦ by
        dsimp only [x']
        rw [map_add, map_smul, smul_eq_mul, b.biorthogonal]
        split_ifs with hmp
        · subst hmp
          have hpx : b.coord m x = 0 := b.disjoint_coe_support_iff.mp hAsupp m hp
          rw [hpx, mul_one, zero_add]
          exact ((isUnitSign_iff ε).mp hε m).le
        · rw [mul_zero, add_zero]
          exact (b.norm_coord_le_coordSupNorm x m).trans hx
      have hA'supp : Disjoint (A' : Set ℕ) (b.support x') :=
        b.disjoint_coe_support_iff.mpr fun m hm ↦ by
          have hmp : m ≠ p := (Finset.mem_erase.mp hm).1
          have hmA : m ∈ A := (Finset.mem_erase.mp hm).2
          have hmx : b.coord m x = 0 := b.disjoint_coe_support_iff.mp hAsupp m hmA
          dsimp only [x']
          rw [map_add, hmx, zero_add, map_smul, smul_eq_mul, b.biorthogonal, ite_eq_right hmp,
            mul_zero]
      have hB'supp : Disjoint (B' : Set ℕ) (b.support x') :=
        b.disjoint_coe_support_iff.mpr fun m hm ↦ by
          have hmB : m ∈ B := (Finset.mem_erase.mp hm).2
          have hlt : m < p := (finsetLt_iff B A).mp hBA m hmB p hp
          have hmp : m ≠ p := hlt.ne
          have hmx : b.coord m x = 0 := b.disjoint_coe_support_iff.mp hBsupp m hmB
          dsimp only [x']
          rw [map_add, hmx, zero_add, map_smul, smul_eq_mul, b.biorthogonal, ite_eq_right hmp,
            mul_zero]
      have hB'A' : FinsetLt B' A' := (finsetLt_iff B' A').mpr fun u hu v hv ↦
        (finsetLt_iff B A).mp hBA u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
      have hih := ih x' ε δ A' B' hB'card hx'sup hε hδ hcard' hA'supp hB'supp hB'A'
      have hsplit_left : x + b.indicatorSum ε A = x' + b.indicatorSum ε A' := by
        dsimp only [x']
        rw [b.indicatorSum_def, b.indicatorSum_def, ← Finset.add_sum_erase A _ hp]; abel
      let z : X := x + b.indicatorSum δ B'
      have hzsup : b.coordSupNorm z ≤ 1 := b.coordSupNorm_le_iff.mpr fun m ↦ by
        dsimp only [z]; rw [map_add, b.coord_indicatorSum]
        split_ifs with hmB'
        · have hmB : m ∈ B := (Finset.mem_erase.mp hmB').2
          have hmx : b.coord m x = 0 := b.disjoint_coe_support_iff.mp hBsupp m hmB
          rw [hmx, zero_add]; exact ((isUnitSign_iff δ).mp hδ m).le
        · rw [add_zero]; exact (b.norm_coord_le_coordSupNorm x m).trans hx
      have hqp : q < p := (finsetLt_iff B A).mp hBA q hq p hp
      have hqz : q ∉ b.support z := fun hmem ↦ by
        rw [b.mem_support] at hmem; apply hmem
        have hqx : b.coord q x = 0 := b.disjoint_coe_support_iff.mp hBsupp q hq
        have hqB' : q ∉ B' := Finset.notMem_erase q B
        dsimp only [z]; rw [map_add, hqx, zero_add, b.coord_indicatorSum, ite_eq_right hqB']
      have hpz : p ∉ b.support z := fun hmem ↦ by
        rw [b.mem_support] at hmem; apply hmem
        have hpx : b.coord p x = 0 := b.disjoint_coe_support_iff.mp hAsupp p hp
        have hpB' : p ∉ B' := fun hp' ↦
          Nat.lt_irrefl p ((finsetLt_iff B A).mp hBA p (Finset.mem_erase.mp hp').2 p hp)
        dsimp only [z]; rw [map_add, hpx, zero_add, b.coord_indicatorSum, ite_eq_right hpB']
      have hswap_step := (satisfiesOneSwapCondition_iff b).mp hswap z (δ q) (ε p) q p
        hzsup ((isUnitSign_iff δ).mp hδ q) ((isUnitSign_iff ε).mp hε p) hqp hqz hpz
      have hmid_eq : x' + b.indicatorSum δ B' = z + ε p • b p := by
        dsimp only [x', z]; abel
      have hrhs_eq : z + δ q • b q = x + b.indicatorSum δ B := by
        dsimp only [z]
        rw [b.indicatorSum_def, b.indicatorSum_def, ← Finset.add_sum_erase B _ hq]; abel
      rw [hsplit_left]
      exact hih.trans (hmid_eq ▸ hrhs_eq ▸ hswap_step)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.indicatorSum_empty, add_zero]
      exact norm_le_norm_add_indicatorSum_of_oneAdd hadd B hx hδ hBsupp

/-- **Theorem `\ref{m7}`**: a basis is `1-(1, RPGII)` if and only if it satisfies `\eqref{e15}`
(`SatisfiesOneAddCondition`) and `\eqref{e16}` (`SatisfiesOneSwapCondition`). -/
theorem isEnlargedRPGIIWith_one_one_iff_oneAdd_and_oneSwap (b : BiorthogonalBasis 𝕜 X) :
    IsEnlargedRPGIIWith b 1 1 ↔ SatisfiesOneAddCondition b ∧ SatisfiesOneSwapCondition b := by
  rw [isEnlargedRPGIIWith_one_one_iff_isRPSLCWith_one_one]
  constructor
  · intro h
    exact ⟨oneAddCondition_of_isRPSLCWith_one_one h, oneSwapCondition_of_isRPSLCWith_one_one h⟩
  · rintro ⟨hadd, hswap⟩
    refine (isRPSLCWith_iff b 1 1).mpr ⟨le_rfl, fun x ε δ A B hx hε hδ hcard hBsupp hBA hsur ↦ ?_⟩
    rw [one_mul]
    have hcard' : A.card ≤ B.card := by simpa using hcard
    exact norm_add_indicatorSum_le_of_oneAdd_and_oneSwap hadd hswap B.card x ε δ A B rfl
      hx hε hδ hcard' hsur.disjoint_support hBsupp hBA

/-- **Dilworth–Khurana Theorem 3.4** (proved directly without external axioms): a basis is
`1`-reverse partially greedy if and only if it satisfies `\eqref{e15}` (`SatisfiesOneAddCondition`)
and `\eqref{e16}` (`SatisfiesOneSwapCondition`). -/
theorem isReversePartiallyGreedyWith_one_iff_oneAdd_and_oneSwap (b : BiorthogonalBasis 𝕜 X) :
    b.IsReversePartiallyGreedyWith 1 ↔
      SatisfiesOneAddCondition b ∧ SatisfiesOneSwapCondition b := by
  classical
  constructor
  · intro h
    refine ⟨(satisfiesOneAddCondition_iff b).mpr fun x k hsup hk ↦ ?_,
      (satisfiesOneSwapCondition_iff b).mpr fun x s t j k hsup hs ht hjk hj hk ↦ ?_⟩
    · let y : X := x + b k
      have hy_g : b.IsGreedySet y {k} := (b.isGreedySet_iff y {k}).mpr fun n hn m hm ↦ by
        rw [Finset.mem_singleton.mp hn]
        have hmk : m ≠ k := fun heq ↦ hm (Finset.mem_singleton.mpr heq)
        have hkx : b.coord k x = 0 := not_not.mp (mt b.mem_support.mpr hk)
        dsimp only [y]
        rw [map_add, map_add, hkx, zero_add, b.biorthogonal, b.biorthogonal,
          ite_eq_left rfl, ite_eq_right hmk, norm_one, add_zero]
        exact (b.norm_coord_le_coordSupNorm x m).trans hsup
      have hproj_k : b.proj {k} y = b k := by
        have hkx : b.coord k x = 0 := not_not.mp (mt b.mem_support.mpr hk)
        dsimp only [y]
        rw [b.proj_def, Finset.sum_singleton, map_add, hkx, zero_add, b.biorthogonal,
          ite_eq_left rfl, one_smul]
      have hlt : FinsetLt {k} ∅ := (finsetLt_iff {k} ∅).mpr fun _ _ _ hb ↦ by simp at hb
      have hbound := ((b.isReversePartiallyGreedyWith_iff 1).mp h).2 y 1 {k} rfl hy_g
        ∅ (Nat.zero_le 1) hlt
      simpa [y, hproj_k] using hbound
    · let y : X := x + s • b j + t • b k
      have hjk_ne : j ≠ k := hjk.ne
      have hy_g : b.IsGreedySet y {j} := (b.isGreedySet_iff y {j}).mpr fun n hn m hm ↦ by
        rw [Finset.mem_singleton.mp hn]
        have hmj : m ≠ j := fun heq ↦ hm (Finset.mem_singleton.mpr heq)
        have hjx : b.coord j x = 0 := not_not.mp (mt b.mem_support.mpr hj)
        have hj_norm : ‖b.coord j y‖ = 1 := by
          dsimp only [y]
          rw [map_add, map_add, hjx, zero_add, map_smul, smul_eq_mul, b.biorthogonal,
            ite_eq_left rfl, mul_one, map_smul, smul_eq_mul, b.biorthogonal, ite_eq_right hjk_ne,
            mul_zero, add_zero, hs]
        rw [hj_norm]
        dsimp only [y]
        rw [map_add, map_add, map_smul, smul_eq_mul, b.biorthogonal, ite_eq_right hmj, mul_zero,
          add_zero, map_smul, smul_eq_mul, b.biorthogonal]
        split_ifs with hmk
        · subst hmk
          have hkx : b.coord m x = 0 := not_not.mp (mt b.mem_support.mpr hk)
          rw [hkx, mul_one, zero_add, ht]
        · rw [mul_zero, add_zero]
          exact (b.norm_coord_le_coordSupNorm x m).trans hsup
      have hjx : b.coord j x = 0 := not_not.mp (mt b.mem_support.mpr hj)
      have hkx : b.coord k x = 0 := not_not.mp (mt b.mem_support.mpr hk)
      have hproj_j : b.proj {j} y = s • b j := by
        dsimp only [y]
        rw [b.proj_def, Finset.sum_singleton, map_add, map_add, hjx, zero_add, map_smul,
          b.biorthogonal, ite_eq_left rfl, smul_eq_mul, mul_one, map_smul, b.biorthogonal,
          ite_eq_right hjk_ne, smul_eq_mul, mul_zero, add_zero]
      have hproj_k : b.proj {k} y = t • b k := by
        dsimp only [y]
        rw [b.proj_def, Finset.sum_singleton, map_add, map_add, hkx, zero_add, map_smul,
          b.biorthogonal, ite_eq_right hjk_ne.symm, smul_eq_mul, mul_zero, zero_add, map_smul,
          b.biorthogonal, ite_eq_left rfl, smul_eq_mul, mul_one]
      have hlt : FinsetLt {j} {k} := (finsetLt_iff {j} {k}).mpr fun a ha c hc ↦ by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hc]
        exact hjk
      have hbound := ((b.isReversePartiallyGreedyWith_iff 1).mp h).2 y 1 {j} rfl hy_g
        {k} le_rfl hlt
      rw [one_mul, hproj_j, hproj_k] at hbound
      simpa only [y, show x + s • b j + t • b k - s • b j = x + t • b k by abel,
        show x + s • b j + t • b k - t • b k = x + s • b j by abel] using hbound
  · rintro ⟨hadd, hswap⟩
    have hℓ : b.IsSuppressionQuasiGreedyWith 1 :=
      isSuppressionQuasiGreedyWith_one_of_oneAddCondition hadd
    refine (b.isReversePartiallyGreedyWith_iff 1).mpr
      ⟨one_pos, fun x m Λ hΛcard hΛ A hAcard hΛA ↦ ?_⟩
    rw [one_mul]
    by_cases hΛne : Λ.Nonempty
    · have hdisj : Disjoint Λ A := Finset.disjoint_left.mpr fun n hnΛ hnA ↦
        Nat.lt_irrefl n ((finsetLt_iff Λ A).mp hΛA n hnΛ n hnA)
      obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image Λ (fun n ↦ ‖b.coord n x‖) hΛne
      let α : ℝ := ‖b.coord n₀ x‖
      have hα_nn : 0 ≤ α := norm_nonneg _
      rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
      · have hAx_zero : b.proj A x = 0 := b.proj_def A x ▸ Finset.sum_eq_zero fun n hn ↦ by
          have hnΛ : n ∉ Λ := Finset.disjoint_right.mp hdisj hn
          have hle : ‖b.coord n x‖ ≤ 0 := hα0 ▸ (b.isGreedySet_iff x Λ).mp hΛ n₀ hn₀ n hnΛ
          rw [norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)), zero_smul]
        have hΛ_greedy_y : b.IsGreedySet (x - b.proj A x) Λ := by
          have heq : Λ \ A = Λ := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj
          exact heq ▸ b.isGreedySet_sub_proj_sdiff hΛ A
        have hΛ_proj_eq : (x - b.proj A x) - b.proj Λ (x - b.proj A x) = x - b.proj Λ x := by
          have heq : Λ \ A = Λ := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj
          rw [b.proj_sub_proj_apply, heq, hAx_zero, sub_zero]
        have hbound := ((b.isSuppressionQuasiGreedyWith_iff 1).mp hℓ).2 _ _ hΛ_greedy_y
        rwa [one_mul, hΛ_proj_eq] at hbound
      · let y₀ : X := x - b.proj Λ x - b.proj A x
        have hsplit : x - b.proj Λ x = y₀ + ∑ n ∈ A, b.coord n x • b n := by
          dsimp only [y₀]; rw [← b.proj_def A x]; abel
        have hc : ∀ n ∈ A, ‖b.coord n x‖ ≤ α := fun n hn ↦
          (b.isGreedySet_iff x Λ).mp hΛ n₀ hn₀ n (Finset.disjoint_right.mp hdisj hn)
        obtain ⟨ε, hε, hconv⟩ := b.norm_add_sum_le_exists_unitSign y₀ hαpos.le A
          (fun n ↦ b.coord n x) hc
        let ε' : ℕ → 𝕜 := fun n ↦ if n ∈ A then ε n else 1
        have hε' : IsUnitSign ε' := (isUnitSign_iff ε').mpr fun n ↦ by
          dsimp [ε']; split_ifs with hn; exacts [(isUnitSignOn_iff ε A).mp hε n hn, norm_one]
        have hε_eq : b.indicatorSum ε A = b.indicatorSum ε' A :=
          indicatorSum_eq_on_one fun n hn ↦ by simp [ε', hn]
        let δ : ℕ → 𝕜 := fun n ↦ unitSign (b.coord n x)
        have hδ : IsUnitSign δ := (isUnitSign_iff δ).mpr fun n ↦ norm_unitSign _
        let w : X := ((α⁻¹ : ℝ) : 𝕜) • y₀
        have hy₀_zero : ∀ n ∈ Λ ∪ A, b.coord n y₀ = 0 := fun n hn ↦ by
          dsimp only [y₀]
          rw [map_sub, map_sub, b.coord_proj, b.coord_proj]
          rcases Finset.mem_union.mp hn with hnΛ | hnA
          · have hnA : n ∉ A := Finset.disjoint_left.mp hdisj hnΛ
            simp [hnΛ, hnA]
          · have hnΛ : n ∉ Λ := Finset.disjoint_right.mp hdisj hnA
            simp [hnΛ, hnA]
        have hwsup : b.coordSupNorm w ≤ 1 := b.coordSupNorm_le_iff.mpr fun k ↦ by
          dsimp only [w]
          rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hαpos),
            inv_mul_le_iff₀ hαpos, mul_one]
          by_cases hk : k ∈ Λ ∪ A
          · rw [hy₀_zero k hk, norm_zero]; exact hαpos.le
          · have hkΛ : k ∉ Λ := fun h' ↦ hk (Finset.mem_union_left A h')
            have hkA : k ∉ A := fun h' ↦ hk (Finset.mem_union_right Λ h')
            have hck : b.coord k y₀ = b.coord k x := by
              dsimp only [y₀]; rw [map_sub, map_sub, b.coord_proj, b.coord_proj,
                ite_eq_right hkΛ, ite_eq_right hkA, sub_zero, sub_zero]
            rw [hck]
            exact (b.isGreedySet_iff x Λ).mp hΛ n₀ hn₀ k hkΛ
        have hAsupp : Disjoint (A : Set ℕ) (b.support w) :=
          b.disjoint_coe_support_iff.mpr fun n hn ↦ by
            dsimp only [w]
            rw [map_smul, hy₀_zero n (Finset.mem_union_right Λ hn), smul_zero]
        have hΛsupp : Disjoint (Λ : Set ℕ) (b.support w) :=
          b.disjoint_coe_support_iff.mpr fun n hn ↦ by
            dsimp only [w]
            rw [map_smul, hy₀_zero n (Finset.mem_union_left A hn), smul_zero]
        have hswap_step := norm_add_indicatorSum_le_of_oneAdd_and_oneSwap hadd hswap Λ.card w
          ε' δ A Λ rfl hwsup hε' hδ (hΛcard ▸ hAcard) hAsupp hΛsupp hΛA
        have hmul_step : ‖y₀ + (α : 𝕜) • b.indicatorSum ε A‖ ≤
            ‖y₀ + (α : 𝕜) • b.indicatorSum δ Λ‖ := by
          have hα_inv_norm : (α⁻¹ : ℝ) = ‖((α⁻¹ : ℝ) : 𝕜)‖ := by
            rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hαpos)]
          have h1 : ‖w + b.indicatorSum ε' A‖ = α⁻¹ * ‖y₀ + (α : 𝕜) • b.indicatorSum ε A‖ := by
            rw [hε_eq, hα_inv_norm, ← norm_smul]
            congr 1; dsimp only [w]
            rw [smul_add, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hαpos.ne',
              RCLike.ofReal_one, one_smul]
          have h2 : ‖w + b.indicatorSum δ Λ‖ = α⁻¹ * ‖y₀ + (α : 𝕜) • b.indicatorSum δ Λ‖ := by
            rw [hα_inv_norm, ← norm_smul]
            congr 1; dsimp only [w]
            rw [smul_add, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hαpos.ne',
              RCLike.ofReal_one, one_smul]
          rw [h1, h2] at hswap_step
          have hm := mul_le_mul_of_nonneg_left hswap_step hαpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul,
            ← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul] at hm
        have htrunc_eq : y₀ + (α : 𝕜) • b.indicatorSum δ Λ =
            b.levelTruncation α (x - b.proj A x) Λ := by
          have hsub : (x - b.proj A x) - b.proj Λ (x - b.proj A x) = y₀ := by
            have heq : Λ \ A = Λ := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj
            rw [b.proj_sub_proj_apply, heq]; dsimp only [y₀]; abel
          have hind : b.indicatorSum (fun n ↦ unitSign (b.coord n (x - b.proj A x))) Λ =
              b.indicatorSum δ Λ := indicatorSum_eq_on_one fun n hn ↦ by
            rw [b.coord_sub_proj, ite_eq_right (Finset.disjoint_left.mp hdisj hn)]
          rw [b.levelTruncation_def, hsub, hind, add_comm]
        have hΛ_greedy_y : b.IsGreedySet (x - b.proj A x) Λ := by
          have heq : Λ \ A = Λ := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj
          exact heq ▸ b.isGreedySet_sub_proj_sdiff hΛ A
        have hΛ_ge : ∀ n ∈ Λ, α ≤ ‖b.coord n (x - b.proj A x)‖ := fun n hn ↦ by
          rw [b.coord_sub_proj, ite_eq_right (Finset.disjoint_left.mp hdisj hn)]
          exact hmin n hn
        have htrunc_le := hℓ.norm_levelTruncation_le_of_isGreedySet hαpos.le (x - b.proj A x)
          hΛ_greedy_y hΛ_ge
        rw [one_mul, ← htrunc_eq] at htrunc_le
        exact (congrArg norm hsplit).trans_le (hconv.trans (hmul_step.trans htrunc_le))
    · have hΛempty : Λ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΛne
      have hm0 : m = 0 := by rw [← hΛcard, hΛempty, Finset.card_empty]
      have hAempty : A = ∅ := Finset.card_eq_zero.mp (by omega)
      simp only [hΛempty, hAempty, le_rfl]

/-- **Corollary `\ref{ca2}`**: four-way equivalence for `1-(1, RPGII)` and `1`-reverse
partially greedy bases. -/
theorem one_rpgII_tfae (b : BiorthogonalBasis 𝕜 X) :
    List.TFAE
      [IsEnlargedRPGIIWith b 1 1,
       IsRPSLCWith b 1 1,
       SatisfiesOneAddCondition b ∧ SatisfiesOneSwapCondition b,
       b.IsReversePartiallyGreedyWith 1] := by
  tfae_have 1 ↔ 2 := isEnlargedRPGIIWith_one_one_iff_isRPSLCWith_one_one b
  tfae_have 1 ↔ 3 := isEnlargedRPGIIWith_one_one_iff_oneAdd_and_oneSwap b
  tfae_have 4 ↔ 3 := isReversePartiallyGreedyWith_one_iff_oneAdd_and_oneSwap b
  tfae_finish

/-- **Corollary `\ref{ca1}`**: a basis is `1`-reverse partially greedy (`\eqref{e12}` with
constant `1`) if and only if it is `1-(1, RPGII)` (`\eqref{e1}` with constant `1`). -/
theorem isReversePartiallyGreedyWith_one_iff_isEnlargedRPGIIWith_one_one
    (b : BiorthogonalBasis 𝕜 X) :
    b.IsReversePartiallyGreedyWith 1 ↔ IsEnlargedRPGIIWith b 1 1 :=
  (one_rpgII_tfae b).out 4 1

/-- Joint non-vacuity witness: `C₀(ℕ, ℝ)`'s canonical basis satisfies `1-(1, RPGII)`,
`1-(1, RPSLC)`, `\eqref{e15}`, `\eqref{e16}`, and `1`-reverse partial greediness. -/
theorem c0_biorthogonalBasis_isEnlargedRPGIIWith_one_one :
    IsEnlargedRPGIIWith ZeroAtInftyContinuousMap.biorthogonalBasis 1 1 :=
  (isReversePartiallyGreedyWith_one_iff_isEnlargedRPGIIWith_one_one _).mp
    ZeroAtInftyContinuousMap.biorthogonalBasis_isReversePartiallyGreedyWith_one

end IsometricCharacterizations

end Papers.arxiv_2208_13291
