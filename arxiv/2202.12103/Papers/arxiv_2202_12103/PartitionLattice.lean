module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Order.Partition.Mobius
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2202_12103.Defs

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.Order.MobiusInversion.Inversion
import PaperLib.Order.Partition.Coarsening
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Order.Partition.Finpartition

/-!
# Set Partition Lattice $\Pi_n$, Stirling Numbers, and Characteristic Polynomial

This module formalizes the graded poset structure, rank generating function, and characteristic
polynomial of the finite set partition lattice `Finpartition s` (in particular
$\Pi_n = \mathrm{Finpartition}(\mathrm{univ} : \mathrm{Finset}(\mathrm{Fin}\ n))$) inside
`namespace Papers.arxiv_2202_12103`, proved strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_12103.instGradeOrderFinpartition` and
  `Papers.arxiv_2202_12103.instGradeMinOrderFinpartition`: scoped `GradeMinOrder ℕ` grading
  `grade ℕ P = #s - #P.parts` on `Finpartition s`, with `grade_finpartition` and
  `grade_top_finpartition`.
- `Papers.arxiv_2202_12103.card_rankLevelFinset_finpartition_of_nonempty`,
  `Papers.arxiv_2202_12103.card_rankLevelFinset_finpartition`,
  `Papers.arxiv_2202_12103.card_rankLevelFinset_finpartition_fin`,
  `Papers.arxiv_2202_12103.coeff_rankGenFun_finpartition_eq_stirlingSecond`, and
  `Papers.arxiv_2202_12103.coeff_sub_rankGenFun_finpartition_eq_stirlingSecond`: rank level
  counts and rank generating function coefficients of $\Pi_n$ as Stirling numbers of the second
  kind $S(n, k)$.
- `Papers.arxiv_2202_12103.descPochhammer_eq_sum_mu_finpartition` and
  `Papers.arxiv_2202_12103.sum_mu_bot_finpartition_eq_signedStirlingFirst`: polynomial identity
  $X^{\underline{n}} = \sum_{\pi \in \Pi_n} \mu(\hat{0}, \pi) X^{|\pi|}$ via Möbius inversion on
  kernel partitions and identification with signed Stirling numbers of the first kind $s(n, k)$.
- `Papers.arxiv_2202_12103.coeff_charPoly_finpartition_eq_signedStirlingFirst`,
  `Papers.arxiv_2202_12103.coeff_sub_charPoly_finpartition_eq_signedStirlingFirst`,
  `Papers.arxiv_2202_12103.charPoly_finpartition_zero`,
  `Papers.arxiv_2202_12103.charPoly_finpartition_eq_prod`, and
  `Papers.arxiv_2202_12103.charGenFun_finpartition_eq_prod`: characteristic polynomial
  coefficients of $\Pi_n$ and the product formula
  $\chi_{\Pi_{n+1}}(x) = \prod_{j=1}^n (1 - j x)$.

## Source correspondence

- `upho_moebius.tex`:
  - Set partition lattice $\Pi_n$ and Stirling-number coefficients of $F_{\Pi_n}(x)$ and
    $\chi_{\Pi_n}(x)$ (l. 71).
  - Characteristic polynomial of $\Pi_{n+1}$ (, l. 92) and uniform poset
    context (`Remark 5`, l. 149).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2202_12103

/-! ### 1. Scoped `GradeMinOrder ℕ` grading on `Finpartition s` -/

section Grading

/-- Scoped `ℕ`-grading on the finite set partition lattice `Finpartition s`, given by
`grade ℕ P = #s - #P.parts`. -/
scoped instance instGradeOrderFinpartition {α : Type*} [DecidableEq α] (s : Finset α) :
    GradeOrder ℕ (Finpartition s) where
  grade P := #s - #P.parts
  grade_strictMono P Q hPQ := by
    dsimp only
    have hlt : #Q.parts < #P.parts := Finpartition.card_parts_lt_of_lt hPQ
    have hle : #P.parts ≤ #s := P.card_parts_le_card
    omega
  covBy_grade P Q hPQ := by
    rw [Nat.covBy_iff_add_one_eq]
    have hlt : #Q.parts < #P.parts := Finpartition.card_parts_lt_of_lt hPQ.lt
    have hex : ∃ C ∈ Q.parts, 1 < P.subpartCount C := by
      by_contra hnot
      push Not at hnot
      have hle : ∑ C ∈ Q.parts, P.subpartCount C ≤ ∑ _C ∈ Q.parts, 1 :=
        Finset.sum_le_sum fun C hC ↦ hnot C hC
      rw [Finpartition.sum_subpartCount_eq_card_parts hPQ.le, Finset.sum_const, smul_eq_mul,
        mul_one] at hle
      omega
    obtain ⟨C, hC, hsub⟩ := hex
    obtain ⟨I, hIC_sub, J, hJC_sub, hIJ⟩ := Finset.one_lt_card.mp hsub
    obtain ⟨hI, hIC⟩ := Finpartition.mem_subparts_iff.mp hIC_sub
    obtain ⟨hJ, hJC⟩ := Finpartition.mem_subparts_iff.mp hJC_sub
    let M : Finpartition s := P.mergeParts hI hJ
    have hPM : P < M := P.lt_mergeParts hI hJ hIJ
    have hMQ : M ≤ Q := by
      intro K hK
      rw [Finpartition.parts_mergeParts] at hK
      rcases Finset.mem_insert.mp hK with rfl | hK_erase
      · exact ⟨C, hC, sup_le hIC hJC⟩
      · exact hPQ.le (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK_erase))
    have hMeqQ : M = Q := (lt_or_eq_of_le hMQ).resolve_left fun hlt' ↦ hPQ.2 hPM hlt'
    have hcard : #M.parts + 1 = #P.parts := P.card_parts_mergeParts_add_one hI hJ hIJ
    have hPle : #P.parts ≤ #s := P.card_parts_le_card
    rw [hMeqQ] at hcard
    omega

/-- Scoped `GradeMinOrder ℕ` on `Finpartition s`. -/
scoped instance instGradeMinOrderFinpartition {α : Type*} [DecidableEq α] (s : Finset α) :
    GradeMinOrder ℕ (Finpartition s) :=
  { instGradeOrderFinpartition s with
    isMin_grade := fun P hP ↦ by
      have hbot : P = ⊥ := hP.eq_bot
      change IsMin (#s - #P.parts)
      rw [hbot, Finpartition.card_bot, Nat.sub_self]
      exact isMin_bot }

/-- Explicit grade formula on `Finpartition s`: `grade ℕ P = #s - #P.parts`. -/
@[scoped simp, scoped grind =]
theorem grade_finpartition {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) :
    grade ℕ P = #s - #P.parts := rfl

/-- On a nonempty finite set `s`, the indiscrete partition `⊤` has grade `#s - 1`. -/
theorem grade_top_finpartition {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) :
    grade ℕ (⊤ : Finpartition s) = #s - 1 := by
  rw [grade_finpartition, Finpartition.parts_top hs.ne_empty, Finset.card_singleton]

end Grading

/-! ### 2. Rank level counts and rank generating function coefficients -/

section RankGenFun

/-- On a nonempty finite set `s`, the `i`-th rank level of `Finpartition s` has cardinality equal
to the Stirling number of the second kind `(#s).stirlingSecond (#s - i)`. -/
theorem card_rankLevelFinset_finpartition_of_nonempty {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) (i : ℕ) :
    (rankLevelFinset (Finpartition s) i).card = (#s).stirlingSecond (#s - i) := by
  by_cases hi : i < #s
  · have hfilt :
        rankLevelFinset (Finpartition s) i =
          Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = #s - i) := by
      ext P
      simp only [mem_rankLevelFinset, grade_finpartition, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hle : #P.parts ≤ #s := P.card_parts_le_card
      omega
    rw [hfilt, Finpartition.card_filter_card_parts_eq]
  · have hempty : rankLevelFinset (Finpartition s) i = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun P hP ↦ ?_
      rw [mem_rankLevelFinset, grade_finpartition] at hP
      have hpos : 0 < #P.parts := (P.parts_nonempty hs.ne_empty).card_pos
      have hle : #P.parts ≤ #s := P.card_parts_le_card
      omega
    have hsub : #s - i = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hi)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs.card_pos.ne'
    rw [hempty, Finset.card_empty, hsub, hm, Nat.stirlingSecond_succ_zero]

/-- For any finite set `s`, the `i`-th rank level of `Finpartition s` has cardinality
`(#s).stirlingSecond (#s - i)` whenever `i < #s` or `#s = 0 ∧ i = 0`. -/
theorem card_rankLevelFinset_finpartition {α : Type*} [DecidableEq α] (s : Finset α) {i : ℕ}
    (hi : i < #s ∨ (#s = 0 ∧ i = 0)) :
    (rankLevelFinset (Finpartition s) i).card = (#s).stirlingSecond (#s - i) := by
  rcases hi with hlt | ⟨hs0, rfl⟩
  · exact card_rankLevelFinset_finpartition_of_nonempty (Finset.card_pos.mp (by omega)) i
  · have hempty : s = ∅ := Finset.card_eq_zero.mp hs0
    subst hempty
    rw [rankLevelFinset_zero_eq_singleton_bot, Finset.card_singleton, Finset.card_empty,
      Nat.sub_zero, Nat.stirlingSecond_zero]

/-- On `Fin n` with `1 ≤ n`, the `i`-th rank level of the partition lattice $\Pi_n$ has
cardinality `Nat.stirlingSecond n (n - i)` for every `i : ℕ`. -/
theorem card_rankLevelFinset_finpartition_fin {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (rankLevelFinset (Finpartition (Finset.univ : Finset (Fin n))) i).card =
      Nat.stirlingSecond n (n - i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  simpa [Finset.card_univ, Fintype.card_fin] using
    card_rankLevelFinset_finpartition_of_nonempty hne i

/-- Over any semiring `R`, for `1 ≤ n`, the coefficient of `X^i` in the rank generating function
of $\Pi_n$ is the Stirling number of the second kind `Nat.stirlingSecond n (n - i)`. -/
theorem coeff_rankGenFun_finpartition_eq_stirlingSecond {R : Type*} [Semiring R] {n : ℕ}
    (hn : 1 ≤ n) (i : ℕ) :
    PowerSeries.coeff i (rankGenFun R (Finpartition (Finset.univ : Finset (Fin n)))) =
      (Nat.stirlingSecond n (n - i) : R) := by
  rw [coeff_rankGenFun, card_rankLevelFinset_finpartition_fin hn i]

/-- Over any semiring `R`, for `1 ≤ k ≤ n`, the coefficient of `X^(n - k)` in the rank generating
function of $\Pi_n$ is `Nat.stirlingSecond n k`. -/
theorem coeff_sub_rankGenFun_finpartition_eq_stirlingSecond {R : Type*} [Semiring R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    PowerSeries.coeff (n - k) (rankGenFun R (Finpartition (Finset.univ : Finset (Fin n)))) =
      (Nat.stirlingSecond n k : R) := by
  rw [coeff_rankGenFun_finpartition_eq_stirlingSecond (hk.trans hkn) (n - k),
    Nat.sub_sub_self hkn]

/-- On `Fin 0`, the rank generating function of $\Pi_0$ is `1`. -/
theorem rankGenFun_finpartition_zero (R : Type*) [Semiring R] :
    rankGenFun R (Finpartition (Finset.univ : Finset (Fin 0))) = 1 := by
  ext i
  rw [coeff_rankGenFun, PowerSeries.coeff_one]
  cases i with
  | zero =>
    rw [rankLevelFinset_zero_eq_singleton_bot, Finset.card_singleton, Nat.cast_one,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  | succ k =>
    have hempty : rankLevelFinset (Finpartition (Finset.univ : Finset (Fin 0))) (k + 1) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun P hP ↦ ?_
      rw [mem_rankLevelFinset, grade_finpartition, Finset.card_univ, Fintype.card_fin] at hP
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]

end RankGenFun

/-! ### 3. Characteristic polynomial via Möbius inversion and Stirling numbers of the 1st kind -/

section CharPoly

private lemma ker_eq_bot_iff_injective {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : ι → α) : Finpartition.ker s = ⊥ ↔ Function.Injective s := by
  constructor
  · intro hker i j hij
    have hmem : j ∈ (Finpartition.ker s).part i := Finpartition.mem_part_ker_iff.mpr hij
    rw [hker, Finpartition.part_bot (Finset.mem_univ i), Finset.mem_singleton] at hmem
    exact hmem.symm
  · intro hinj
    refine Finpartition.ext_of_part fun i hi ↦ ?_
    rw [Finpartition.part_bot hi]
    ext j
    rw [Finpartition.mem_part_ker_iff, Finset.mem_singleton, hinj.eq_iff, eq_comm]

private lemma card_filter_le_ker_eq (n m : ℕ)
    (κ : Finpartition (Finset.univ : Finset (Fin n))) :
    #{s : Fin n → Fin m | κ ≤ Finpartition.ker s} = m ^ #κ.parts := by
  rw [← Fintype.card_subtype, Fintype.card_congr κ.constOnPartsEquiv, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin]

/-- Falling-factorial polynomial identity on $\Pi_n$ via Möbius inversion:
`descPochhammer ℤ n = ∑ π : Finpartition univ, C (mu ℤ ⊥ π) * X ^ #π.parts`. -/
theorem descPochhammer_eq_sum_mu_finpartition (n : ℕ) :
    descPochhammer ℤ n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        Polynomial.C
            (IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin n))) π) *
          Polynomial.X ^ #π.parts := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨m, rfl⟩
  change Polynomial.eval (m : ℤ) (descPochhammer ℤ n) =
    Polynomial.eval (m : ℤ)
      (∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        Polynomial.C
            (IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin n))) π) *
          Polynomial.X ^ #π.parts)
  let P := Finpartition (Finset.univ : Finset (Fin n))
  let f : P → ℤ := fun κ ↦ (#{s : Fin n → Fin m | Finpartition.ker s = κ} : ℤ)
  let g : P → ℤ := fun κ ↦ (m : ℤ) ^ #κ.parts
  have hfg : ∀ κ : P, g κ = ∑ π ∈ Finset.Ici κ, f π := by
    intro κ
    have hmaps :
        ∀ s ∈ Finset.univ.filter (fun s : Fin n → Fin m ↦ κ ≤ Finpartition.ker s),
          Finpartition.ker s ∈ Finset.Ici κ := fun s hs ↦
      Finset.mem_Ici.mpr (Finset.mem_filter.mp hs).2
    have hcard :
        #{s : Fin n → Fin m | κ ≤ Finpartition.ker s} =
          ∑ π ∈ Finset.Ici κ, #{s : Fin n → Fin m | Finpartition.ker s = π} := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun π hπ ↦ congrArg Finset.card ?_
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hker
      rw [hker]
      exact Finset.mem_Ici.mp hπ
    have hcast := congrArg (Nat.cast (R := ℤ)) ((card_filter_le_ker_eq n m κ).symm.trans hcard)
    simpa [f, g] using hcast
  have hinv := (IncidenceAlgebra.moebius_inversion_top_iff (α := P) (M := ℤ) (f := f)
    (g := g)).mp hfg (⊥ : P)
  have hfbot : f (⊥ : P) = (m.descFactorial n : ℤ) := by
    dsimp only [f]
    have heq :
        Finset.univ.filter (fun s : Fin n → Fin m ↦ Finpartition.ker s = ⊥) =
          Finset.univ.filter (fun s : Fin n → Fin m ↦ Function.Injective s) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ker_eq_bot_iff_injective]
    let eEmb : {s : Fin n → Fin m // Function.Injective s} ≃ (Fin n ↪ Fin m) :=
      { toFun := fun s ↦ ⟨s.1, s.2⟩
        invFun := fun e ↦ ⟨e, e.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [heq, ← Fintype.card_subtype, Fintype.card_congr eEmb, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  rw [hfbot, ← descPochhammer_eval_eq_descFactorial (R := ℤ) m n] at hinv
  rw [hinv, Finset.Ici_bot, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  dsimp only [g]
  rw [smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- The sum of `IncidenceAlgebra.mu ℤ ⊥ π` over all `k`-block partitions `π` of `Fin n` equals the
signed Stirling number of the first kind `Nat.signedStirlingFirst n k`. -/
theorem sum_mu_bot_finpartition_eq_signedStirlingFirst (n k : ℕ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin n)) with #π.parts = k,
        IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin n))) π =
      Nat.signedStirlingFirst n k := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) (descPochhammer_eq_sum_mu_finpartition n)
  rw [coeff_descPochhammer, Int.cast_id, Polynomial.finsetSum_coeff] at h
  have hterm :
      ∀ π : Finpartition (Finset.univ : Finset (Fin n)),
        (Polynomial.C
            (IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin n))) π) *
          Polynomial.X ^ #π.parts).coeff k =
          if #π.parts = k then
            IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin n))) π
          else 0 := by
    intro π
    rw [Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hterm, ← Finset.sum_filter] at h
  exact h.symm

/-- Over any ring `R`, for `1 ≤ n`, the coefficient of `X^i` in the characteristic polynomial of
$\Pi_n$ is the signed Stirling number of the first kind `Nat.signedStirlingFirst n (n - i)`. -/
theorem coeff_charPoly_finpartition_eq_signedStirlingFirst {R : Type*} [Ring R] {n : ℕ}
    (hn : 1 ≤ n) (i : ℕ) :
    (charPoly R (Finpartition (Finset.univ : Finset (Fin n)))).coeff i =
      (Nat.signedStirlingFirst n (n - i) : R) := by
  rw [coeff_charPoly]
  by_cases hi : i < n
  · have hfilt :
        rankLevelFinset (Finpartition (Finset.univ : Finset (Fin n))) i =
          Finset.univ.filter
            (fun π : Finpartition (Finset.univ : Finset (Fin n)) ↦ #π.parts = n - i) := by
      ext π
      simp only [mem_rankLevelFinset, grade_finpartition, Finset.card_univ, Fintype.card_fin,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : #π.parts ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using π.card_parts_le_card
      omega
    rw [hfilt]
    have hcast :
        ∑ π : Finpartition (Finset.univ : Finset (Fin n)) with #π.parts = n - i,
            IncidenceAlgebra.mu R (⊥ : Finpartition (Finset.univ : Finset (Fin n))) π =
          ((∑ π : Finpartition (Finset.univ : Finset (Fin n)) with #π.parts = n - i,
              IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin n))) π : ℤ) :
            R) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      exact (IncidenceAlgebra.intCast_mu _ _).symm
    rw [hcast, sum_mu_bot_finpartition_eq_signedStirlingFirst]
  · have hempty : rankLevelFinset (Finpartition (Finset.univ : Finset (Fin n))) i = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun π hπ ↦ ?_
      rw [mem_rankLevelFinset, grade_finpartition, Finset.card_univ, Fintype.card_fin] at hπ
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      have hpos : 0 < #π.parts := (π.parts_nonempty hne.ne_empty).card_pos
      omega
    have hsub : n - i = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hi)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hempty, Finset.sum_empty, hsub, hm, Nat.signedStirlingFirst_succ_zero, Int.cast_zero]

/-- Over any ring `R`, for `1 ≤ k ≤ n`, the coefficient of `X^(n - k)` in the characteristic
polynomial of $\Pi_n$ is `Nat.signedStirlingFirst n k`. -/
theorem coeff_sub_charPoly_finpartition_eq_signedStirlingFirst {R : Type*} [Ring R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (charPoly R (Finpartition (Finset.univ : Finset (Fin n)))).coeff (n - k) =
      (Nat.signedStirlingFirst n k : R) := by
  rw [coeff_charPoly_finpartition_eq_signedStirlingFirst (hk.trans hkn) (n - k),
    Nat.sub_sub_self hkn]

/-- On `Fin 0`, the characteristic polynomial of $\Pi_0$ is `1`. -/
theorem charPoly_finpartition_zero (R : Type*) [Ring R] :
    charPoly R (Finpartition (Finset.univ : Finset (Fin 0))) = 1 := by
  have huniv : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 0)))) = {⊥} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finpartition.ext_of_part fun a _ ↦ Fin.elim0 a
  have hdec :
      Classical.decEq (Finpartition (Finset.univ : Finset (Fin 0))) =
        (inferInstance : DecidableEq _) :=
    Subsingleton.elim _ _
  rw [charPoly_def, huniv, Finset.sum_singleton, grade_finpartition, Finpartition.card_bot,
    Nat.sub_self, pow_zero, mul_one, hdec, IncidenceAlgebra.mu_self, map_one]

/-- Over any commutative ring `R`, the characteristic polynomial of $\Pi_{n+1}$ factors as
`∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • Polynomial.X)`. -/
theorem charPoly_finpartition_eq_prod (R : Type*) [CommRing R] (n : ℕ) :
    charPoly R (Finpartition (Finset.univ : Finset (Fin (n + 1)))) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • Polynomial.X) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    ext i
    rw [coeff_charPoly_finpartition_eq_signedStirlingFirst (Nat.le_refl 1) i]
    cases i with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih]
    set P : Polynomial R := charPoly R (Finpartition (Finset.univ : Finset (Fin (n + 1))))
    have hmul :
        P * (1 - ((n + 1 : ℕ) : R) • Polynomial.X) =
          P - ((n + 1 : ℕ) : R) • (P * Polynomial.X) := by
      rw [mul_sub, mul_one, Algebra.mul_smul_comm]
    ext i
    rw [hmul, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      coeff_charPoly_finpartition_eq_signedStirlingFirst (by omega : 1 ≤ n + 2) i]
    cases i with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero, mul_zero, sub_zero,
        coeff_charPoly_finpartition_eq_signedStirlingFirst (by omega : 1 ≤ n + 1) 0]
      simp
    | succ m =>
      rw [Polynomial.coeff_mul_X,
        coeff_charPoly_finpartition_eq_signedStirlingFirst (by omega : 1 ≤ n + 1) (m + 1),
        coeff_charPoly_finpartition_eq_signedStirlingFirst (by omega : 1 ≤ n + 1) m]
      by_cases hm : m ≤ n
      · have h1 : n + 2 - (m + 1) = (n - m) + 1 := by omega
        have h2 : n + 1 - (m + 1) = n - m := by omega
        have h3 : n + 1 - m = (n - m) + 1 := by omega
        rw [h1, h2, h3, Nat.signedStirlingFirst_succ_succ (n + 1) (n - m)]
        push_cast
        rfl
      · have h1 : n + 2 - (m + 1) = 0 := by omega
        have h2 : n + 1 - (m + 1) = 0 := by omega
        have h3 : n + 1 - m = 0 := by omega
        rw [h1, h2, h3]
        simp only [Nat.signedStirlingFirst_succ_zero, Int.cast_zero, mul_zero, sub_zero]

/-- Over any commutative ring `R`, the characteristic generating function of $\Pi_{n+1}$ factors
as `∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X)`. -/
theorem charGenFun_finpartition_eq_prod (R : Type*) [CommRing R] (n : ℕ) :
    charGenFun R (Finpartition (Finset.univ : Finset (Fin (n + 1)))) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X) := by
  rw [← toPowerSeries_charPoly_eq_charGenFun, charPoly_finpartition_eq_prod,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_smul, Polynomial.coe_X]

end CharPoly

/-! ### 4. Nontriviality witness on $\Pi_3$ -/

section Witnesses

/-- Concrete witness on $\Pi_3$: verifies nontriviality, rank-level Stirling counts `(1, 3, 1)`,
signed Stirling characteristic coefficients `(1, -3, 2)`, and the factored polynomial
`(1 - X) * (1 - 2 • X)`. -/
theorem exists_partitionLattice_witness_fin_three :
    Nontrivial (Finpartition (Finset.univ : Finset (Fin 3))) ∧
      (rankLevelFinset (Finpartition (Finset.univ : Finset (Fin 3))) 1).card = 3 ∧
      (charPoly ℤ (Finpartition (Finset.univ : Finset (Fin 3)))).coeff 1 = -3 ∧
      (charPoly ℤ (Finpartition (Finset.univ : Finset (Fin 3)))).coeff 2 = 2 ∧
      charPoly ℤ (Finpartition (Finset.univ : Finset (Fin 3))) =
        (1 - Polynomial.X) * (1 - (2 : ℤ) • Polynomial.X) := by
  refine ⟨Finpartition.nontrivial_fin_three, ?_, ?_, ?_, ?_⟩
  · rw [card_rankLevelFinset_finpartition_fin (by omega) 1]
    decide
  · rw [coeff_charPoly_finpartition_eq_signedStirlingFirst (by omega) 1]
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  · rw [coeff_charPoly_finpartition_eq_signedStirlingFirst (by omega) 2]
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  · rw [charPoly_finpartition_eq_prod ℤ 2, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.prod_pair (by decide)]
    simp

end Witnesses

end Papers.arxiv_2202_12103
