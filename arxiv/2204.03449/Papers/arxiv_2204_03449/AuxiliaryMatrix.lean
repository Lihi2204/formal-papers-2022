module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "Column
   competent tensors and tensor complementarity problem", arXiv:2204.03449,
   https://arxiv.org/abs/2204.03449. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Basic
public import Papers.arxiv_2204_03449.ColumnCompetent
public import Papers.arxiv_2204_03449.Preliminaries

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card

/-!
# Section 3.1: Auxiliary Matrix Construction and Local `ω`-Uniqueness

This module formalizes Subsection 3.1 (*Results related to auxiliary matrix*) of A. Dutta,
R. Deb, and A. K. Das, *"Column competent tensors and tensor complementarity problem"*
(`arXiv:2204.03449v1`).

## Main declarations

- **Auxiliary monomial space and block matrix construction**:
  `auxDim`, `OffDiagMonomial`, `symEquivDiagSumOffDiag`, `auxIndexEquiv`, `tailSym`,
  `monomialProd`, `monomialVec`, `auxTopSum`, `auxOffDiagBlock`, `auxMatrixBlock`, `auxMatrix`,
  `auxVec`, `auxMatrix_mulVec_monomialVec_inl`, `auxMatrix_mulVec_apply_inr`,
  `auxOffDiagBlock_eq_zero_of_isRowDiagonal`.
- **Main Subsection 3.1 results**:
  - `thm_3_7_tcpSolution_to_auxLCP` (Theorem 3.7: `x ∈ SOL(q, 𝒜) → y ∈ SOL(qBar, Ā)`).
  - `lem_3_2_auxLCP_to_tcpSolution` (Lemma 3.2: lifting solutions back when `B = 0`).
  - `thm_3_8_isColumnCompetent_of_auxMatrix` (Theorem 3.8: `Ā` column competent → `𝒜` column
    competent).
  - `thm_3_9_finite_omegaSolutionSet_of_auxLCP` (Theorem 3.9: finiteness of `w`-solutions of
    `LCP(qBar, Ā)` for all `qBar` implies finiteness of `ω`-solutions of `TCP(q, 𝒜)` for all `q`).
  - `thm_3_10_auxMatrix_isColumnCompetent_iff` (Theorem 3.10: `Ā` is column competent ↔ `M(𝒜)` is
    column competent and `B = 0`).
  - `thm_3_11_even_rowDiagonal_tfae` (Theorem 3.11: 3-way TFAE for even-order row-diagonal `𝒜`).
  - `cor_3_3_locallyOmegaUnique_of_even_rowDiagonal` (Corollary 3.3: local `ω`-uniqueness for
    even-order row-diagonal column competent `𝒜`).
  - `thm_3_12_even_auxBlockZero_tfae` (Theorem 3.12: 3-way TFAE for even-order `𝒜` with `B = 0`).
  - `thm_3_13_auxBlockZero_finite_tfae` (Theorem 3.13: 3-way TFAE linking column
    competence of `Ā` with finiteness of `w`-solutions and `ω`-solutions when `B = 0`, for all
    orders `2 ≤ m`).
  - `cor_3_4_locallyOmegaUnique_of_even_auxBlockZero` (Corollary 3.4: local `ω`-uniqueness for
    even-order column competent `𝒜` with `B = 0`).

## Source correspondence

- `Competent-1.tex`, Subsection 3.1:
  - Auxiliary matrix setup `N = choose(m + n - 2, n - 1)`, `y`, `Ā`, `qBar`:
    `auxDim`, `auxIndexEquiv`, `monomialVec`, `auxMatrix`, `auxVec`.
  - Theorem 3.7:
    `thm_3_7_tcpSolution_to_auxLCP`.
  - Lemma 3.2: `lem_3_2_auxLCP_to_tcpSolution`.
  - Theorem 3.8:
    `thm_3_8_isColumnCompetent_of_auxMatrix`.
  - Definition 3.2 (Local `ω`-uniqueness): `CubicTensor.IsLocallyOmegaUnique`.
  - Theorem 3.9: `thm_3_9_finite_omegaSolutionSet_of_auxLCP`.
  - Theorem 3.10:
    `thm_3_10_auxMatrix_isColumnCompetent_iff`.
  - Theorem 3.11: `thm_3_11_even_rowDiagonal_tfae`.
  - Corollary 3.3: `cor_3_3_locallyOmegaUnique_of_even_rowDiagonal`.
  - Theorem 3.12:
    `thm_3_12_even_auxBlockZero_tfae`.
  - Theorem 3.13:
    `thm_3_13_auxBlockZero_finite_tfae`.
  - Corollary 3.4: `cor_3_4_locallyOmegaUnique_of_even_auxBlockZero`.

## Formalization Notes

Theorem 3.13 generalizes the source paper's even-order hypothesis to all `2 ≤ m`. Discrepancies
in Example 3.6 and the block dimension and necessity proof step of Theorem 3.10 are documented
in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2204_03449

open Matrix

@[expose] public section

/-! ### Auxiliary monomial space and block matrix construction -/

/-- The auxiliary dimension `N = Nat.choose (m + n - 2) (n - 1)` counting degree-`(m - 1)`
monomials in `n` variables. -/
def auxDim (m n : ℕ) : ℕ :=
  Nat.choose (m + n - 2) (n - 1)

theorem auxDim_def (m n : ℕ) : auxDim m n = Nat.choose (m + n - 2) (n - 1) :=
  rfl

/-- Degree-`(m - 1)` monomials in `n` variables that are not pure powers `x_j^{m-1}`. -/
def OffDiagMonomial (m n : ℕ) : Type :=
  { s : Sym (Fin n) (m - 1) // ∀ j : Fin n, s ≠ Sym.replicate (m - 1) j }

/-- `Fintype` instance for `OffDiagMonomial m n`. -/
instance instFintypeOffDiagMonomial (m n : ℕ) : Fintype (OffDiagMonomial m n) :=
  Subtype.fintype (fun s : Sym (Fin n) (m - 1) ↦ ∀ j : Fin n, s ≠ Sym.replicate (m - 1) j)

/-- `DecidableEq` instance for `OffDiagMonomial m n`. -/
instance instDecidableEqOffDiagMonomial (m n : ℕ) : DecidableEq (OffDiagMonomial m n) :=
  Subtype.instDecidableEq

end

public section

private def offDiagSort {m n : ℕ} (s : OffDiagMonomial m n) : List (Fin n) :=
  Multiset.sort s.1.1 (· ≤ ·)

private lemma offDiagSort_injective (m n : ℕ) : Function.Injective (@offDiagSort m n) := by
  intro s₁ s₂ h
  have h1 : (offDiagSort s₁ : Multiset (Fin n)) = (offDiagSort s₂ : Multiset (Fin n)) :=
    congrArg Multiset.ofList h
  rw [offDiagSort, offDiagSort, Multiset.sort_eq, Multiset.sort_eq] at h1
  exact Subtype.ext (Subtype.ext h1)

@[instance_reducible]
private noncomputable def offDiagLinearOrder (m n : ℕ) : LinearOrder (OffDiagMonomial m n) :=
  LinearOrder.lift' offDiagSort (offDiagSort_injective m n)

/-- Decomposition of degree-`(m - 1)` monomials into pure powers `x_j^{m-1}` (`Fin n`) and
off-diagonal mixed monomials (`OffDiagMonomial m n`). -/
noncomputable def symEquivDiagSumOffDiag {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    Sym (Fin n) (m - 1) ≃ Fin n ⊕ OffDiagMonomial m n where
  toFun s :=
    if h : ∃ j : Fin n, s = Sym.replicate (m - 1) j then
      Sum.inl h.choose
    else
      Sum.inr ⟨s, fun j hj ↦ h ⟨j, hj⟩⟩
  invFun := Sum.elim (fun j ↦ Sym.replicate (m - 1) j) Subtype.val
  left_inv s := by
    by_cases h : ∃ j : Fin n, s = Sym.replicate (m - 1) j
    · simp only [h, ↓reduceDIte]
      exact h.choose_spec.symm
    · simp only [h, ↓reduceDIte]
      rfl
  right_inv x := by
    rcases x with j | ⟨s, hs⟩
    · have h : ∃ j' : Fin n, Sym.replicate (m - 1) j = Sym.replicate (m - 1) j' := ⟨j, rfl⟩
      change (if h' : ∃ j' : Fin n, Sym.replicate (m - 1) j = Sym.replicate (m - 1) j' then
        Sum.inl h'.choose else _) = Sum.inl j
      simp only [h, ↓reduceDIte]
      exact congrArg Sum.inl (Sym.replicate_right_injective (by omega) h.choose_spec.symm)
    · have h : ¬ ∃ j : Fin n, s = Sym.replicate (m - 1) j := fun ⟨j, hj⟩ ↦ hs j hj
      dsimp only
      split_ifs with h'
      · exact absurd h' h
      · rfl

@[simp]
private lemma symEquivDiagSumOffDiag_symm_inl {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (j : Fin n) :
    (symEquivDiagSumOffDiag hm n).symm (Sum.inl j) = Sym.replicate (m - 1) j :=
  rfl

@[simp]
private lemma symEquivDiagSumOffDiag_symm_inr {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (s : OffDiagMonomial m n) :
    (symEquivDiagSumOffDiag hm n).symm (Sum.inr s) = s.1 :=
  rfl

private lemma auxDim_eq_add_offDiagCard {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    auxDim m n = n + (Finset.univ : Finset (OffDiagMonomial m n)).card := by
  let _ := offDiagLinearOrder m n
  have hcard1 : Fintype.card (Sym (Fin n) (m - 1)) = auxDim m n := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    have h1 : n + (m - 1) - 1 = m + n - 2 := by omega
    have h2 : m - 1 ≤ m + n - 2 := by omega
    have h3 : m + n - 2 - (m - 1) = n - 1 := by omega
    rw [h1, ← Nat.choose_symm h2, h3, auxDim]
  have hcard2 : Fintype.card (Sym (Fin n) (m - 1)) =
      n + (Finset.univ : Finset (OffDiagMonomial m n)).card := by
    rw [Fintype.card_congr (symEquivDiagSumOffDiag hm n), Fintype.card_sum,
      Fintype.card_fin, Finset.card_univ]
  exact hcard1.symm.trans hcard2

/-- Modified graded lexicographic indexing `Fin N ≃ Fin n ⊕ OffDiagMonomial m n` placing pure
powers `x₁^{m-1}, …, xₙ^{m-1}` in the first `n` coordinates followed by the lexicographically
ordered mixed monomials. -/
noncomputable def auxIndexEquiv {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    Fin (auxDim m n) ≃ Fin n ⊕ OffDiagMonomial m n :=
  let _ := offDiagLinearOrder m n
  let finsetUnivEquiv : ↥(Finset.univ : Finset (OffDiagMonomial m n)) ≃ OffDiagMonomial m n :=
    { toFun := Subtype.val
      invFun := fun s ↦ ⟨s, Finset.mem_univ s⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (finCongr (auxDim_eq_add_offDiagCard hm hn)).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin n))
        ((Finset.univ.orderIsoOfFin rfl).toEquiv.trans finsetUnivEquiv)))

@[simp]
theorem auxIndexEquiv_inl_nat {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i : Fin n)
    (hi : i.1 < auxDim m n) :
    auxIndexEquiv hm hn ⟨i.1, hi⟩ = Sum.inl i := by
  have hcast : (finCongr (auxDim_eq_add_offDiagCard hm hn)) ⟨i.1, hi⟩ =
      Fin.castAdd (Finset.univ : Finset (OffDiagMonomial m n)).card i := Fin.ext rfl
  simp only [auxIndexEquiv, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]

theorem auxIndexEquiv_inr_subsingleton {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    [Subsingleton (OffDiagMonomial m n)] (s : OffDiagMonomial m n)
    (hN : auxDim m n = n + 1) :
    auxIndexEquiv hm hn ⟨n, by omega⟩ = Sum.inr s := by
  have h : ∃ s' : OffDiagMonomial m n,
      auxIndexEquiv hm hn ⟨n, by omega⟩ = Sum.inr s' := by
    simp only [auxIndexEquiv, Equiv.trans_apply, finCongr_apply]
    have hn_lt : n < n + (Finset.univ : Finset (OffDiagMonomial m n)).card := by
      have := auxDim_eq_add_offDiagCard hm hn; omega
    have hadd : (Fin.cast (auxDim_eq_add_offDiagCard hm hn) ⟨n, by omega⟩ :
        Fin (n + (Finset.univ : Finset (OffDiagMonomial m n)).card)) =
        Fin.natAdd n ⟨0, by omega⟩ := Fin.ext (by simp only [Fin.val_cast]; rfl)
    rw [hadd, finSumFinEquiv_symm_apply_natAdd]
    exact ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ := h
  rw [hs', Subsingleton.elim s' s]

end

@[expose] public section

/-- The multiset of tail indices `(i₂, …, i_m)` of a multi-index `idx : Fin m → Fin n`. -/
def tailSym {m n : ℕ} (idx : Fin m → Fin n) : Sym (Fin n) (m - 1) :=
  ⟨Multiset.ofList (List.ofFn fun s : Fin (m - 1) ↦ idx ⟨s.1 + 1, by omega⟩), by simp⟩

theorem tailSym_def {m n : ℕ} (idx : Fin m → Fin n) :
    tailSym idx =
      ⟨Multiset.ofList (List.ofFn fun s : Fin (m - 1) ↦ idx ⟨s.1 + 1, by omega⟩), by simp⟩ :=
  rfl

@[simp, grind =]
theorem coe_tailSym {m n : ℕ} (idx : Fin m → Fin n) :
    (tailSym idx : Multiset (Fin n)) =
      Multiset.ofList (List.ofFn fun s : Fin (m - 1) ↦ idx ⟨s.1 + 1, by omega⟩) :=
  rfl

/-- Evaluation of the degree-`(m - 1)` monomial `s : Sym (Fin n) (m - 1)` at `x : Fin n → ℝ`. -/
def monomialProd {m n : ℕ} (s : Sym (Fin n) (m - 1)) (x : Fin n → ℝ) : ℝ :=
  (s.1.map x).prod

theorem monomialProd_def {m n : ℕ} (s : Sym (Fin n) (m - 1)) (x : Fin n → ℝ) :
    monomialProd s x = (s.1.map x).prod :=
  rfl

@[simp, grind =]
lemma monomialProd_replicate {m n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    monomialProd (Sym.replicate (m - 1) j) x = x j ^ (m - 1) := by
  simp [monomialProd, Sym.coe_replicate]

/-- Nonnegativity of monomial evaluation on nonnegative vectors. -/
lemma monomialProd_nonneg {m n : ℕ} (s : Sym (Fin n) (m - 1))
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ monomialProd s x := by
  refine Multiset.prod_nonneg fun r hr ↦ ?_
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hr
  exact hx j

private lemma prod_erase_eq_monomialProd_tailSym {m n : ℕ} (hm : 2 ≤ m)
    (idx : Fin m → Fin n) (x : Fin n → ℝ) :
    (∏ k ∈ Finset.univ.erase ⟨0, Nat.zero_lt_two.trans_le hm⟩, x (idx k)) =
      monomialProd (tailSym idx) x := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  have hmono : monomialProd (tailSym idx) x =
      ∏ s : Fin (m - 1), x (idx ⟨s.1 + 1, by omega⟩) := by
    simp [monomialProd, tailSym, List.map_ofFn, List.prod_ofFn]
  rw [hmono]
  refine (Finset.prod_bij (M := ℝ)
    (fun (s : Fin (m - 1)) _ ↦ (⟨s.1 + 1, by omega⟩ : Fin m))
    (fun s _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero s.1), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun k hk ↦ ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _,
      Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h ↦
        (Finset.mem_erase.mp hk).1 (Fin.ext h : k = ⟨0, hm0⟩)))⟩)
    fun _ _ ↦ rfl).symm

/-- The lifted degree-`(m - 1)` monomial vector `y ∈ ℝ^N` associated with `x ∈ ℝⁿ`. -/
noncomputable def monomialVec {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (x : Fin n → ℝ) :
    Fin (auxDim m n) → ℝ :=
  fun k ↦ monomialProd ((symEquivDiagSumOffDiag hm n).symm (auxIndexEquiv hm hn k)) x

@[simp]
lemma monomialVec_inl {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (x : Fin n → ℝ) (j : Fin n) :
    monomialVec hm hn x ((auxIndexEquiv hm hn).symm (Sum.inl j)) = x j ^ (m - 1) := by
  simp only [monomialVec, Equiv.apply_symm_apply, symEquivDiagSumOffDiag_symm_inl]
  exact monomialProd_replicate j x

@[simp]
lemma monomialVec_inr {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (x : Fin n → ℝ)
    (s : OffDiagMonomial m n) :
    monomialVec hm hn x ((auxIndexEquiv hm hn).symm (Sum.inr s)) = monomialProd s.1 x := by
  simp only [monomialVec, Equiv.apply_symm_apply, symEquivDiagSumOffDiag_symm_inr]

/-- Nonnegativity of the lifted monomial vector on nonnegative vectors. -/
lemma monomialVec_nonneg {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (k : Fin (auxDim m n)) :
    0 ≤ monomialVec hm hn x k :=
  monomialProd_nonneg _ hx

/-- Entry of the rectangular auxiliary matrix `A ∈ ℝ^{n × N}` in row `i` and monomial column `s`,
summing `𝒜_{i, i₂, …, i_m}` over all `(i₂, …, i_m)` whose multiset is `s`. -/
def auxTopSum {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) (i : Fin n)
    (s : Sym (Fin n) (m - 1)) : ℝ :=
  ∑ idx : Fin m → Fin n,
    if idx ⟨0, Nat.zero_lt_two.trans_le hm⟩ = i ∧ tailSym idx = s then A idx else 0

theorem auxTopSum_def {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) (i : Fin n)
    (s : Sym (Fin n) (m - 1)) :
    auxTopSum hm A i s =
      ∑ idx : Fin m → Fin n,
        if idx ⟨0, Nat.zero_lt_two.trans_le hm⟩ = i ∧ tailSym idx = s then A idx else 0 :=
  rfl

/-- Evaluating `auxTopSum` at a pure-power monomial `Sym.replicate (m - 1) j` recovers the
`(i, j)` entry of the majorization matrix `M(𝒜)`. -/
lemma auxTopSum_replicate {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) (i j : Fin n) :
    auxTopSum hm A i (Sym.replicate (m - 1) j) = A.majorizationMatrix i j := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  let idx₀ : Fin m → Fin n := fun k ↦ if (k : ℕ) = 0 then i else j
  rw [auxTopSum, Finset.sum_eq_single idx₀]
  · have hcond : idx₀ ⟨0, hm0⟩ = i ∧ tailSym idx₀ = Sym.replicate (m - 1) j := by
      refine ⟨rfl, Sym.eq_replicate_iff.mpr fun b hb ↦ ?_⟩
      change b ∈ Multiset.ofList (List.ofFn fun s : Fin (m - 1) ↦ idx₀ ⟨s.1 + 1, by omega⟩)
        at hb
      rw [Multiset.mem_coe, List.mem_ofFn] at hb
      obtain ⟨s, rfl⟩ := hb
      simp [idx₀]
    rw [A.majorizationMatrix_apply_ite]
    simp only [hcond, and_self, ↓reduceIte]
    rfl
  · intro idx _ hne
    split_ifs with hc
    · exfalso
      apply hne
      ext k
      by_cases hk0 : (k : ℕ) = 0
      · have hk0' : k = ⟨0, hm0⟩ := Fin.ext hk0
        dsimp only [idx₀]
        rw [hk0']
        simp only [↓reduceIte]
        exact congrArg Fin.val hc.1
      · simp only [idx₀, hk0, ↓reduceIte]
        have hb : idx k ∈ tailSym idx := by
          change idx k ∈
            Multiset.ofList (List.ofFn fun s : Fin (m - 1) ↦ idx ⟨s.1 + 1, by omega⟩)
          rw [Multiset.mem_coe, List.mem_ofFn]
          refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
          congr 1
          exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0))
        rw [hc.2] at hb
        have hkj : idx k = j := (Sym.mem_replicate.mp hb).2
        rw [hkj]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Summing `auxTopSum` weighted by monomial evaluations over all degree-`(m - 1)` multisets
recovers `(𝒜 x^{m-1})_i`. -/
lemma sum_auxTopSum_mul_monomialProd {m n : ℕ} (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (i : Fin n) (x : Fin n → ℝ) :
    (∑ s : Sym (Fin n) (m - 1), auxTopSum hm A i s * monomialProd s x) =
      A.vecContract x i := by
  let hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  simp only [auxTopSum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, A.vecContract_apply_of_pos hm0]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hi : idx ⟨0, hm0⟩ = i
  · have hsingle : (∑ s : Sym (Fin n) (m - 1),
        if idx ⟨0, hm0⟩ = i ∧ tailSym idx = s then A idx * monomialProd s x else 0) =
        A idx * monomialProd (tailSym idx) x := by
      rw [Finset.sum_eq_single (tailSym idx)]
      · simp [hi]
      · intro s _ hs; simp [hs.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsingle]
    simp only [hi, ↓reduceIte, prod_erase_eq_monomialProd_tailSym hm idx x]
  · simp [hi]

/-- The off-diagonal top-right block `B ∈ ℝ^{n × (N - n)}` of the auxiliary matrix `Ā`. -/
def auxOffDiagBlock {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) :
    Matrix (Fin n) (OffDiagMonomial m n) ℝ :=
  fun i s ↦ auxTopSum hm A i s.1

@[simp, grind =]
theorem auxOffDiagBlock_apply {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) (i : Fin n)
    (s : OffDiagMonomial m n) :
    auxOffDiagBlock hm A i s = auxTopSum hm A i s.1 :=
  rfl

/-- For any row-diagonal tensor `𝒜`, the off-diagonal block `B = auxOffDiagBlock hm 𝒜` vanishes. -/
theorem auxOffDiagBlock_eq_zero_of_isRowDiagonal {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal) :
    auxOffDiagBlock hm A = 0 := by
  ext i ⟨s, hs⟩
  change auxOffDiagBlock hm A i ⟨s, hs⟩ = 0
  simp only [auxOffDiagBlock, auxTopSum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs with hc
  · apply hrow idx
    by_contra hall
    push Not at hall
    apply hs (idx ⟨1, hm⟩)
    rw [← hc.2, Sym.eq_replicate_iff]
    intro b hb
    change b ∈ Multiset.ofList (List.ofFn fun t : Fin (m - 1) ↦ idx ⟨t.1 + 1, by omega⟩) at hb
    rw [Multiset.mem_coe, List.mem_ofFn] at hb
    obtain ⟨t, rfl⟩ := hb
    exact hall ⟨t.1 + 1, by omega⟩ ⟨1, hm⟩ (Nat.succ_ne_zero t.1) Nat.one_ne_zero
  · rfl

/-- The block auxiliary matrix `fromBlocks M(𝒜) B 0 0` before reindexing to `Fin N`. -/
def auxMatrixBlock {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) :
    Matrix (Fin n ⊕ OffDiagMonomial m n) (Fin n ⊕ OffDiagMonomial m n) ℝ :=
  Matrix.fromBlocks A.majorizationMatrix (auxOffDiagBlock hm A) 0 0

theorem auxMatrixBlock_def {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) :
    auxMatrixBlock hm A = Matrix.fromBlocks A.majorizationMatrix (auxOffDiagBlock hm A) 0 0 :=
  rfl

/-- The `N × N` auxiliary matrix `Ā` of `𝒜 ∈ T_{m, n}` (`2 ≤ m`, `1 ≤ n`). -/
noncomputable def auxMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n ℝ) :
    Matrix (Fin (auxDim m n)) (Fin (auxDim m n)) ℝ :=
  Matrix.reindex (auxIndexEquiv hm hn).symm (auxIndexEquiv hm hn).symm (auxMatrixBlock hm A)

theorem auxMatrix_def {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (A : CubicTensor m n ℝ) :
    auxMatrix hm hn A =
      Matrix.reindex (auxIndexEquiv hm hn).symm (auxIndexEquiv hm hn).symm (auxMatrixBlock hm A) :=
  rfl

/-- The lifted vector `qBar = (q, 0)ᵀ ∈ ℝ^N` associated with `q ∈ ℝⁿ`. -/
noncomputable def auxVec {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (q : Fin n → ℝ) :
    Fin (auxDim m n) → ℝ :=
  Sum.elim q 0 ∘ auxIndexEquiv hm hn

@[simp]
lemma auxVec_inl {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (q : Fin n → ℝ) (i : Fin n) :
    auxVec hm hn q ((auxIndexEquiv hm hn).symm (Sum.inl i)) = q i := by
  simp [auxVec]

@[simp]
lemma auxVec_inr {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (q : Fin n → ℝ) (s : OffDiagMonomial m n) :
    auxVec hm hn q ((auxIndexEquiv hm hn).symm (Sum.inr s)) = 0 := by
  simp [auxVec]

private lemma reindex_mulVec_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) (y : κ → ℝ) (a : ι) :
    ((Matrix.reindex e e M) *ᵥ y) (e a) = (M *ᵥ (y ∘ e)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  exact (Fintype.sum_equiv e (fun b ↦ M a b * y (e b))
    (fun k ↦ M a (e.symm k) * y k) (fun b ↦ by simp)).symm

/-- First `n` coordinates of `Ā *ᵥ y`: `(Ā *ᵥ y)_i = (M(𝒜) *ᵥ y_inl)_i + (B *ᵥ y_inr)_i`. -/
lemma auxMatrix_mulVec_apply_inl {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (A : CubicTensor m n ℝ) (y : Fin (auxDim m n) → ℝ) (i : Fin n) :
    (auxMatrix hm hn A *ᵥ y) ((auxIndexEquiv hm hn).symm (Sum.inl i)) =
      (A.majorizationMatrix *ᵥ (fun j ↦ y ((auxIndexEquiv hm hn).symm (Sum.inl j)))) i +
        (auxOffDiagBlock hm A *ᵥ (fun s ↦ y ((auxIndexEquiv hm hn).symm (Sum.inr s)))) i := by
  rw [auxMatrix, reindex_mulVec_apply]
  simp [auxMatrixBlock, Matrix.mulVec, dotProduct]

/-- Bottom `N - n` coordinates of `Ā *ᵥ y`: `(Ā *ᵥ y)_s = 0`. -/
lemma auxMatrix_mulVec_apply_inr {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (A : CubicTensor m n ℝ) (y : Fin (auxDim m n) → ℝ) (s : OffDiagMonomial m n) :
    (auxMatrix hm hn A *ᵥ y) ((auxIndexEquiv hm hn).symm (Sum.inr s)) = 0 := by
  rw [auxMatrix, reindex_mulVec_apply]
  simp [auxMatrixBlock, Matrix.mulVec, dotProduct]

/-- Fundamental identity `(Ā y)_i = (𝒜 x^{m-1})_i` on the first `n` coordinates when
`y = monomialVec hm hn x`. -/
theorem auxMatrix_mulVec_monomialVec_inl {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (auxMatrix hm hn A *ᵥ monomialVec hm hn x) ((auxIndexEquiv hm hn).symm (Sum.inl i)) =
      A.vecContract x i := by
  rw [auxMatrix_mulVec_apply_inl]
  simp only [monomialVec_inl, monomialVec_inr, Matrix.mulVec, dotProduct]
  have hsum : (∑ j : Fin n, A.majorizationMatrix i j * x j ^ (m - 1)) +
      (∑ s : OffDiagMonomial m n, auxOffDiagBlock hm A i s * monomialProd s.1 x) =
      ∑ u : Fin n ⊕ OffDiagMonomial m n,
        auxTopSum hm A i ((symEquivDiagSumOffDiag hm n).symm u) *
          monomialProd ((symEquivDiagSumOffDiag hm n).symm u) x := by
    rw [Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [auxTopSum_replicate]
  rw [hsum, Fintype.sum_equiv (symEquivDiagSumOffDiag hm n).symm
    (fun u ↦ auxTopSum hm A i ((symEquivDiagSumOffDiag hm n).symm u) *
      monomialProd ((symEquivDiagSumOffDiag hm n).symm u) x)
    (fun s ↦ auxTopSum hm A i s * monomialProd s x) (fun _ ↦ rfl)]
  exact sum_auxTopSum_mul_monomialProd hm A i x

/-! ### Subsection 3.1 Main Theorems and Corollaries -/

/-- **Theorem 3.7** (Dutta–Deb–Das 2022): if `x ∈ SOL(q, 𝒜)`, then the lifted monomial vector
`y = monomialVec hm hn x` belongs to `SOL(qBar, Ā)`. -/
theorem thm_3_7_tcpSolution_to_auxLCP {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) (hx : x ∈ A.tcpSolutionSet q) :
    monomialVec hm hn x ∈
      lcpSolutionSet (auxMatrix hm hn A) (auxVec hm hn q) := by
  rcases hx with ⟨hx0, hAx0, hmul⟩
  refine ⟨monomialVec_nonneg hm hn hx0, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (auxIndexEquiv hm hn).symm.surjective k
    rcases u with i | s
    · simp only [Pi.add_apply, auxMatrix_mulVec_monomialVec_inl, auxVec_inl]
      exact hAx0 i
    · simp only [Pi.add_apply, auxMatrix_mulVec_apply_inr, auxVec_inr, add_zero, le_rfl]
  · obtain ⟨u, rfl⟩ := (auxIndexEquiv hm hn).symm.surjective k
    rcases u with i | s
    · simp only [Pi.add_apply, monomialVec_inl, auxMatrix_mulVec_monomialVec_inl, auxVec_inl]
      rcases (hx0 i).eq_or_lt with hi | hi
      · have hm1 : m - 1 ≠ 0 := by omega
        simp [← hi, hm1]
      · have h0 := (mul_eq_zero.mp (hmul i)).resolve_left hi.ne'
        simp only [Pi.add_apply] at h0
        rw [h0, mul_zero]
    · simp only [Pi.add_apply, auxMatrix_mulVec_apply_inr, auxVec_inr, add_zero, mul_zero]

/-- **Lemma 3.2** (Dutta–Deb–Das 2022): if `Ā = fromBlocks M(𝒜) 0 0 0` (i.e., `B = 0`), then
for every `y ∈ SOL(qBar, Ā)`, the vector `x` defined by `x_i = y_i^{1/(m-1)}` satisfies
`x ∈ SOL(q, 𝒜)`. -/
theorem lem_3_2_auxLCP_to_tcpSolution {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : CubicTensor m n ℝ} (hB : auxOffDiagBlock hm A = 0) (q : Fin n → ℝ)
    {y : Fin (auxDim m n) → ℝ}
    (hy : y ∈ lcpSolutionSet (auxMatrix hm hn A) (auxVec hm hn q)) :
    let x : Fin n → ℝ :=
      fun i ↦ (y ((auxIndexEquiv hm hn).symm (Sum.inl i))) ^ ((1 : ℝ) / ((m - 1 : ℕ) : ℝ))
    x ∈ A.tcpSolutionSet q := by
  intro x
  rcases hy with ⟨hy0, hAy0, hmul⟩
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ j : Fin n, x j ^ (m - 1) = y ((auxIndexEquiv hm hn).symm (Sum.inl j)) := fun j ↦ by
    have hj0 : 0 ≤ y ((auxIndexEquiv hm hn).symm (Sum.inl j)) := hy0 _
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj0, one_div_mul_cancel hm1_ne, Real.rpow_one]
  have hvec : A.vecContract x =
      A.majorizationMatrix *ᵥ (fun j ↦ y ((auxIndexEquiv hm hn).symm (Sum.inl j))) := by
    ext i
    rw [← auxMatrix_mulVec_monomialVec_inl hm hn A x i, auxMatrix_mulVec_apply_inl, hB]
    simp [hpow]
  have hy_inl : ∀ i : Fin n,
      (auxMatrix hm hn A *ᵥ y + auxVec hm hn q) ((auxIndexEquiv hm hn).symm (Sum.inl i)) =
        A.vecContract x i + q i := fun i ↦ by
    simp only [Pi.add_apply, auxMatrix_mulVec_apply_inl, hB, Matrix.zero_mulVec, Pi.zero_apply,
      add_zero, auxVec_inl, hvec]
  refine ⟨fun i ↦ Real.rpow_nonneg (hy0 _) _, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply]
    rw [← hy_inl i]
    exact hAy0 _
  · simp only [Pi.add_apply]
    rcases (hy0 ((auxIndexEquiv hm hn).symm (Sum.inl i))).eq_or_lt with hi | hi
    · have hxi : x i = 0 := by
        dsimp only [x]
        rw [← hi, Real.zero_rpow (one_div_ne_zero hm1_ne)]
      rw [hxi, zero_mul]
    · have h0 :=
        (mul_eq_zero.mp (hmul ((auxIndexEquiv hm hn).symm (Sum.inl i)))).resolve_left hi.ne'
      simp only [Pi.add_apply] at h0
      rw [← hy_inl i]
      simp only [Pi.add_apply, h0, mul_zero]

/-- **Theorem 3.8**: let `𝒜 ∈ T_{m, n}` (`2 ≤ m`, `1 ≤ n`). If the auxiliary matrix `Ā` is column
competent, then `𝒜` is a column competent tensor. -/
theorem thm_3_8_isColumnCompetent_of_auxMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : CubicTensor m n ℝ} (hĀ : (auxMatrix hm hn A).IsColumnCompetent) :
    A.IsColumnCompetent := by
  intro x hx
  let y := monomialVec hm hn x
  have hm1 : m - 1 ≠ 0 := by omega
  have hy_comp : ∀ k : Fin (auxDim m n), y k * (auxMatrix hm hn A *ᵥ y) k = 0 := fun k ↦ by
    obtain ⟨u, rfl⟩ := (auxIndexEquiv hm hn).symm.surjective k
    rcases u with i | s
    · simp only [y, monomialVec_inl, auxMatrix_mulVec_monomialVec_inl]
      rcases eq_or_ne (x i) 0 with hxi | hxi
      · simp [hxi, hm1]
      · rw [(mul_eq_zero.mp (hx i)).resolve_left hxi, mul_zero]
    · rw [auxMatrix_mulVec_apply_inr, mul_zero]
  have hĀy : auxMatrix hm hn A *ᵥ y = 0 := hĀ y hy_comp
  ext i
  have hi := congrFun hĀy ((auxIndexEquiv hm hn).symm (Sum.inl i))
  simpa [y, auxMatrix_mulVec_monomialVec_inl] using hi

/-- **Theorem 3.9**: if for every `qBar ∈ ℝ^N`, `LCP(qBar, Ā)` has finitely many `w`-solutions, then
for every `q ∈ ℝⁿ`, `TCP(q, 𝒜)` has finitely many `ω`-solutions. -/
theorem thm_3_9_finite_omegaSolutionSet_of_auxLCP {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (A : CubicTensor m n ℝ)
    (hfin : ∀ qBar : Fin (auxDim m n) → ℝ,
      (Complementarity.wSolutionSet (auxMatrix hm hn A) qBar).Finite)
    (q : Fin n → ℝ) :
    (A.omegaSolutionSet q).Finite := by
  let liftW : (Fin n → ℝ) → (Fin (auxDim m n) → ℝ) :=
    fun ω ↦ Sum.elim ω 0 ∘ auxIndexEquiv hm hn
  have hinj : Function.Injective liftW := fun ω₁ ω₂ h ↦ by
    ext i
    have hi := congrFun h ((auxIndexEquiv hm hn).symm (Sum.inl i))
    simpa [liftW] using hi
  refine Set.Finite.of_finite_image (Set.Finite.subset (hfin (auxVec hm hn q)) ?_)
    hinj.injOn
  rintro w ⟨ω, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨monomialVec hm hn x, thm_3_7_tcpSolution_to_auxLCP hm hn A q x hx, ?_⟩
  ext k
  obtain ⟨u, rfl⟩ := (auxIndexEquiv hm hn).symm.surjective k
  rcases u with i | s
  · simp [liftW, auxMatrix_mulVec_monomialVec_inl]
  · simp [liftW, auxMatrix_mulVec_apply_inr]

private lemma isColumnCompetent_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (Matrix.reindex e e M).IsColumnCompetent ↔ M.IsColumnCompetent := by
  constructor
  · intro hM z hz
    have hz' : ∀ k : κ, (z ∘ e.symm) k * (Matrix.reindex e e M *ᵥ (z ∘ e.symm)) k = 0 := fun k ↦ by
      obtain ⟨a, rfl⟩ := e.surjective k
      rw [reindex_mulVec_apply]
      have hcomp : (z ∘ e.symm) ∘ e = z := funext fun b ↦ by simp
      simpa [hcomp] using hz a
    have h0 := hM (z ∘ e.symm) hz'
    ext a
    have ha := congrFun h0 (e a)
    rw [reindex_mulVec_apply] at ha
    have hcomp : (z ∘ e.symm) ∘ e = z := funext fun b ↦ by simp
    simpa [hcomp] using ha
  · intro hM y hy
    have hy' : ∀ a : ι, (y ∘ e) a * (M *ᵥ (y ∘ e)) a = 0 := fun a ↦ by
      have ha := hy (e a)
      rwa [reindex_mulVec_apply] at ha
    have h0 := hM (y ∘ e) hy'
    ext k
    obtain ⟨a, rfl⟩ := e.surjective k
    rw [reindex_mulVec_apply]
    exact congrFun h0 a

/-- **Theorem 3.10**: `Ā` is a column competent matrix if and only if `M(𝒜)` is column competent and
`B = auxOffDiagBlock hm 𝒜 = 0`. -/
theorem thm_3_10_auxMatrix_isColumnCompetent_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (A : CubicTensor m n ℝ) :
    (auxMatrix hm hn A).IsColumnCompetent ↔
      A.majorizationMatrix.IsColumnCompetent ∧ auxOffDiagBlock hm A = 0 := by
  rw [auxMatrix, isColumnCompetent_reindex_iff, auxMatrixBlock]
  exact Matrix.isColumnCompetent_fromBlocks_zero_left A.majorizationMatrix (auxOffDiagBlock hm A)

/-- **Theorem 3.11**: for even-order row-diagonal `𝒜 ∈ T_{m, n}` (`2 ≤ m`), the following are
equivalent:
(a) `M(𝒜)` is a column competent matrix;
(b) `𝒜` is a column competent tensor;
(c) for every `q ∈ ℝⁿ`, `TCP(q, 𝒜)` has finitely many `ω`-solutions. -/
theorem thm_3_11_even_rowDiagonal_tfae {m n : ℕ} (hm : 2 ≤ m) (he : Even m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal) :
    List.TFAE [
      A.majorizationMatrix.IsColumnCompetent,
      A.IsColumnCompetent,
      ∀ q : Fin n → ℝ, (A.omegaSolutionSet q).Finite
    ] :=
  hrow.even_tfae_omegaSolution hm he

/-- **Corollary 3.3**: for even-order row-diagonal column competent `𝒜 ∈ T_{m, n}` (`2 ≤ m`), for
every `q ∈ ℝⁿ`, any `ω`-solution of `TCP(q, 𝒜)` is locally `ω`-unique. -/
theorem cor_3_3_locallyOmegaUnique_of_even_rowDiagonal {m n : ℕ} (hm : 2 ≤ m) (he : Even m)
    {A : CubicTensor m n ℝ} (hrow : A.IsRowDiagonal) (hcomp : A.IsColumnCompetent)
    (q ω : Fin n → ℝ) (hω : A.IsOmegaSolution q ω) :
    A.IsLocallyOmegaUnique q ω :=
  hrow.isLocallyOmegaUnique_of_isColumnCompetent hm he hcomp q ω hω

private noncomputable def evenOddRoot (d : ℕ) (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ ((1 : ℝ) / (d : ℝ)) else -((-r) ^ ((1 : ℝ) / (d : ℝ)))

private lemma evenOddRoot_pow {d : ℕ} (hd : Odd d) (r : ℝ) : (evenOddRoot d r) ^ d = r := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  by_cases hr : 0 ≤ r
  · simp only [evenOddRoot, hr, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, one_div_mul_cancel hd0, Real.rpow_one]
  · simp only [evenOddRoot, hr, ↓reduceIte]
    have hrneg : 0 ≤ -r := by linarith
    rw [neg_pow, hd.neg_one_pow, neg_one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hrneg,
      one_div_mul_cancel hd0, Real.rpow_one, neg_neg]

/-- **Theorem 3.12**: let `𝒜 ∈ T_{m, n}` (`2 ≤ m`, `1 ≤ n`) be of even order such that
`B = auxOffDiagBlock hm 𝒜 = 0`. Then the following are equivalent:
(a) `M(𝒜)` is a column competent matrix;
(b) `Ā` is a column competent matrix;
(c) `𝒜` is a column competent tensor. -/
theorem thm_3_12_even_auxBlockZero_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (he : Even m)
    {A : CubicTensor m n ℝ} (hB : auxOffDiagBlock hm A = 0) :
    List.TFAE [
      A.majorizationMatrix.IsColumnCompetent,
      (auxMatrix hm hn A).IsColumnCompetent,
      A.IsColumnCompetent
    ] := by
  have h12 : A.majorizationMatrix.IsColumnCompetent ↔ (auxMatrix hm hn A).IsColumnCompetent := by
    rw [thm_3_10_auxMatrix_isColumnCompetent_iff hm hn A]
    exact ⟨fun h ↦ ⟨h, hB⟩, fun h ↦ h.1⟩
  have h23 : (auxMatrix hm hn A).IsColumnCompetent → A.IsColumnCompetent :=
    thm_3_8_isColumnCompetent_of_auxMatrix hm hn
  have h31 : A.IsColumnCompetent → A.majorizationMatrix.IsColumnCompetent := by
    intro hA z hz
    have hodd : Odd (m - 1) := by obtain ⟨k, rfl⟩ := he; exact ⟨k - 1, by omega⟩
    let x : Fin n → ℝ := fun i ↦ evenOddRoot (m - 1) (z i)
    have hxz : (fun j ↦ x j ^ (m - 1)) = z := funext fun j ↦ evenOddRoot_pow hodd (z j)
    have hvec : A.vecContract x = A.majorizationMatrix *ᵥ z := by
      ext i
      rw [← auxMatrix_mulVec_monomialVec_inl hm hn A x i, auxMatrix_mulVec_apply_inl, hB]
      simp [hxz]
    have hx_comp : ∀ i, x i * A.vecContract x i = 0 := fun i ↦ by
      rw [hvec]
      rcases eq_or_ne (z i) 0 with hzi | hzi
      · have hxi : x i = 0 := eq_zero_of_pow_eq_zero ((evenOddRoot_pow hodd (z i)).trans hzi)
        rw [hxi, zero_mul]
      · rw [(mul_eq_zero.mp (hz i)).resolve_left hzi, mul_zero]
    rw [← hvec]
    exact hA x hx_comp
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- **Theorem 3.13**: let `𝒜 ∈ T_{m, n}` (`2 ≤ m`, `1 ≤ n`; generalizing the source paper's
even-order assumption) satisfy `B = auxOffDiagBlock hm 𝒜 = 0`. Then the following are equivalent:
(a) `Ā` is a column competent matrix;
(b) for every `qBar ∈ ℝ^N`, `LCP(qBar, Ā)` has finitely many `w`-solutions;
(c) for every `q ∈ ℝⁿ`, `TCP(q, 𝒜)` has finitely many `ω`-solutions. -/
theorem thm_3_13_auxBlockZero_finite_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : CubicTensor m n ℝ} (hB : auxOffDiagBlock hm A = 0) :
    List.TFAE [
      (auxMatrix hm hn A).IsColumnCompetent,
      ∀ qBar : Fin (auxDim m n) → ℝ,
        (Complementarity.wSolutionSet (auxMatrix hm hn A) qBar).Finite,
      ∀ q : Fin n → ℝ, (A.omegaSolutionSet q).Finite
    ] := by
  have h12 : (auxMatrix hm hn A).IsColumnCompetent ↔
      ∀ qBar : Fin (auxDim m n) → ℝ,
        (Complementarity.wSolutionSet (auxMatrix hm hn A) qBar).Finite :=
    (Matrix.isColumnCompetent_tfae (auxMatrix hm hn A)).out 1 2
  have h23 : (∀ qBar : Fin (auxDim m n) → ℝ,
        (Complementarity.wSolutionSet (auxMatrix hm hn A) qBar).Finite) →
      ∀ q : Fin n → ℝ, (A.omegaSolutionSet q).Finite :=
    thm_3_9_finite_omegaSolutionSet_of_auxLCP hm hn A
  have h32 : (∀ q : Fin n → ℝ, (A.omegaSolutionSet q).Finite) →
      ∀ qBar : Fin (auxDim m n) → ℝ,
        (Complementarity.wSolutionSet (auxMatrix hm hn A) qBar).Finite := by
    intro htcp qBar
    let q : Fin n → ℝ := fun i ↦ qBar ((auxIndexEquiv hm hn).symm (Sum.inl i))
    let proj : (Fin (auxDim m n) → ℝ) → (Fin n → ℝ) :=
      fun w i ↦ w ((auxIndexEquiv hm hn).symm (Sum.inl i))
    have hinj : Set.InjOn proj (Complementarity.wSolutionSet (auxMatrix hm hn A) qBar) := by
      rintro w₁ ⟨y₁, _, rfl⟩ w₂ ⟨y₂, _, rfl⟩ hproj
      ext k
      obtain ⟨u, rfl⟩ := (auxIndexEquiv hm hn).symm.surjective k
      rcases u with i | s
      · exact congrFun hproj i
      · simp [auxMatrix_mulVec_apply_inr]
    refine Set.Finite.of_finite_image (Set.Finite.subset (htcp q) ?_) hinj
    rintro ω ⟨w, ⟨y, ⟨hy0, hAy0, hmul⟩, rfl⟩, rfl⟩
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let x : Fin n → ℝ :=
      fun i ↦ (y ((auxIndexEquiv hm hn).symm (Sum.inl i))) ^ ((1 : ℝ) / ((m - 1 : ℕ) : ℝ))
    have hpow : ∀ j : Fin n, x j ^ (m - 1) = y ((auxIndexEquiv hm hn).symm (Sum.inl j)) :=
      fun j ↦ by
        have hj0 : 0 ≤ y ((auxIndexEquiv hm hn).symm (Sum.inl j)) := hy0 _
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hj0, one_div_mul_cancel hm1_ne, Real.rpow_one]
    have hvec : A.vecContract x =
        A.majorizationMatrix *ᵥ (fun j ↦ y ((auxIndexEquiv hm hn).symm (Sum.inl j))) := by
      ext i
      rw [← auxMatrix_mulVec_monomialVec_inl hm hn A x i, auxMatrix_mulVec_apply_inl, hB]
      simp [hpow]
    have hproj_eq : proj (auxMatrix hm hn A *ᵥ y + qBar) = A.vecContract x + q := by
      ext i
      dsimp only [proj]
      rw [Pi.add_apply, auxMatrix_mulVec_apply_inl, hB]
      simp only [Matrix.zero_mulVec, Pi.zero_apply, add_zero, hvec, q]
      rfl
    refine ⟨x, ⟨fun i ↦ Real.rpow_nonneg (hy0 _) _, fun i ↦ ?_, fun i ↦ ?_⟩, hproj_eq⟩
    · have hi := hAy0 ((auxIndexEquiv hm hn).symm (Sum.inl i))
      simpa only [proj, Pi.add_apply] using (congrFun hproj_eq i ▸ hi :
        0 ≤ (A.vecContract x + q) i)
    · rcases (hy0 ((auxIndexEquiv hm hn).symm (Sum.inl i))).eq_or_lt with hi | hi
      · have hxi : x i = 0 := by
          dsimp only [x]
          rw [← hi, Real.zero_rpow (one_div_ne_zero hm1_ne)]
        rw [hxi, zero_mul]
      · have h0 := (mul_eq_zero.mp
          (hmul ((auxIndexEquiv hm hn).symm (Sum.inl i)))).resolve_left hi.ne'
        have h0' : (A.vecContract x + q) i = 0 := by
          rw [← congrFun hproj_eq i]
          exact h0
        simpa [Pi.add_apply] using congrArg (x i * ·) h0'
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 2 := h32
  tfae_finish

/-- **Corollary 3.4**: let `𝒜 ∈ T_{m, n}` (`2 ≤ m`, `1 ≤ n`) be an even-order column competent
tensor such that `B = auxOffDiagBlock hm 𝒜 = 0`. Then for every `q ∈ ℝⁿ`, any `ω`-solution of
`TCP(q, 𝒜)` is locally `ω`-unique. -/
theorem cor_3_4_locallyOmegaUnique_of_even_auxBlockZero {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (he : Even m) {A : CubicTensor m n ℝ} (hcomp : A.IsColumnCompetent)
    (hB : auxOffDiagBlock hm A = 0) (q ω : Fin n → ℝ) (hω : A.IsOmegaSolution q ω) :
    A.IsLocallyOmegaUnique q ω := by
  have h13 : A.IsColumnCompetent ↔ (auxMatrix hm hn A).IsColumnCompetent :=
    ((thm_3_12_even_auxBlockZero_tfae hm hn he hB).out 2 3).symm
  have h13' : (auxMatrix hm hn A).IsColumnCompetent ↔
      ∀ q' : Fin n → ℝ, (A.omegaSolutionSet q').Finite :=
    (thm_3_13_auxBlockZero_finite_tfae hm hn hB).out 1 3
  exact CubicTensor.isLocallyOmegaUnique_of_finite_omegaSolutionSet
    ((h13'.mp (h13.mp hcomp)) q) hω

end

end Papers.arxiv_2204_03449
