module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.Basic
public import Papers.arxiv_2206_06675.ShiftedAdditionWord
public import Papers.arxiv_2206_06675.SalemTrace
public import Papers.arxiv_2206_06675.TorusEquidistribution

/-!
# Sextic Multiplier Polynomials and Period Cells (Section 4 & Appendix 1)

Formalizes the $40$ self-reciprocal multiplier polynomials $R_1, \dots, R_{33}$ and
$L_1, \dots, L_7$ in $\mathbb{Z}[X]$, their central coefficient triples $(A_i, B_i, C_i)$,
interior period-cell membership `inStr2Cell` (`\ref{DefIneq}`, `\ref{Str2}`), the general-degree
shifted-addition bridge `inStr2Cell_imp_isMinimalPeriodic`, explicit boundary inequalities for
$\mathcal{R}_1$ and $\mathcal{L}_1$, and the Appendix 1 boundary verification for
$\mathcal{L}_6$ and $\mathcal{L}_7$.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Polynomial Set Topology UnitAddTorus
open scoped BigOperators ENNReal Real Topology

section MultiplierPolynomials

/-- Build a polynomial in `ℤ[X]` from its list of coefficients `[a₀, a₁, ..., aₘ]`. -/
noncomputable def polyOfCoeffs (cs : List ℤ) : ℤ[X] :=
  cs.foldr (fun c p ↦ C c + X * p) 0

theorem coeff_polyOfCoeffs (cs : List ℤ) (i : ℕ) :
    (polyOfCoeffs cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [polyOfCoeffs]
  | cons c cs ih =>
    cases i with
    | zero => simp [polyOfCoeffs]
    | succ i =>
      rw [polyOfCoeffs, List.foldr_cons, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      exact ih i

/-- Coefficient lists of the $33$ multiplier polynomials $R_1, \dots, R_{33}$. -/
def coeffsRList : List (List ℤ) :=
  [ [1], [1, 1], [1, 0, 1], [1, 2, 1], [1, 1, 1, 1], [1, 2, 2, 1],
    [1, -1, 1, -1, 1], [1, 2, 2, 2, 2, 1], [1, 1, -1, -1, 1, 1],
    [1, 0, 2, 0, 2, 0, 1], [1, 1, 1, 2, 1, 1, 1], [1, 1, 1, 2, 2, 1, 1, 1],
    [1, 1, 2, 2, 2, 2, 1, 1], [1, 2, 1, -1, -1, 1, 2, 1],
    [1, 0, 1, -1, 1, -1, 1, 0, 1],
    [1, -2, 2, -1, 1, -2, 3, -2, 1, -1, 2, -2, 1],
    [1, 3, 4, 3, 1], [1, 3, 4, 2, -2, -4, -2, 2, 4, 3, 1],
    [1, 3, 5, 5, 3, 1], [1, 3, 5, 6, 5, 3, 1], [1, 3, 5, 6, 6, 5, 3, 1],
    [1, 3, 5, 6, 6, 6, 6, 5, 3, 1], [1, 3, 4, 4, 4, 4, 3, 1],
    [1, 3, 4, 3, 2, 3, 4, 3, 1], [1, 1, 1, 2, 2, 2, 2, 1, 1, 1],
    [1, 1, 1, 2, 2, 2, 3, 2, 2, 2, 1, 1, 1], [1, 4, 8, 11, 11, 8, 4, 1],
    [1, 1, 2, 2, 2, 3, 2, 2, 2, 1, 1], [1, 1, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1],
    [1, 1, 2, 3, 3, 4, 4, 4, 4, 3, 3, 2, 1, 1],
    [1, 0, 2, -1, 2, -2, 2, -2, 2, -1, 2, 0, 1],
    [1, 2, 2, 2, 3, 3, 2, 2, 2, 1],
    [1, 2, 2, 3, 4, 4, 4, 4, 3, 2, 2, 1] ]

/-- Coefficient lists of the $7$ multiplier polynomials $L_1, \dots, L_7$. -/
def coeffsLList : List (List ℤ) :=
  [ [1, 0, -1, 1, 1, -1, 0, 1], [1, -1, 0, 1, 0, -1, 1],
    [1, 0, -1, 1, 0, 0, 1, -1, 0, 1], [1, -2, 2, 0, -2, 3, -2, 0, 2, -2, 1],
    [1, -1, 0, 1, 0, 0, -1, 1, 1, -1, 0, 0, 1, 0, -1, 1],
    [1, -3, 5, -5, 3, 0, -2, 2, 0, -2, 3, -2, 0, 2, -2, 0, 3, -5, 5, -3, 1],
    [1, -3, 6, -8, 8, -5, 0, 5, -7, 5, 0, -5, 8, -8, 6, -3, 1] ]

/-- Combined coefficient lists for all $40$ multiplier polynomials ($R_1..R_{33}, L_1..L_7$). -/
def coeffsRLList : List (List ℤ) := coeffsRList ++ coeffsLList

/-- The $33$ multiplier polynomials $R_1, \dots, R_{33} \in \mathbb{Z}[X]$. -/
noncomputable def polyR (i : Fin 33) : ℤ[X] := polyOfCoeffs (coeffsRList.getD i.1 [])

/-- The $7$ multiplier polynomials $L_1, \dots, L_7 \in \mathbb{Z}[X]$. -/
noncomputable def polyL (i : Fin 7) : ℤ[X] := polyOfCoeffs (coeffsLList.getD i.1 [])

/-- Combined indexing of all $40$ multiplier polynomials ($R_1..R_{33}$ followed by $L_1..L_7$). -/
noncomputable def polyRL (k : Fin 40) : ℤ[X] := polyOfCoeffs (coeffsRLList.getD k.1 [])

/-- Coefficient triple $(A_i, B_i, C_i)$ expressing $g_i(\alpha_1, \alpha_2) =
A_i + B_i(\alpha_1 + \alpha_2) + C_i(\alpha_1\alpha_2 + 2)$ for $1 \le i \le \deg R + 3$. -/
def buildTriples (cs : List ℤ) : List (ℤ × ℤ × ℤ) :=
  (List.range (cs.length + 2)).map fun j ↦
    let i := j + 1
    let a := cs.getD i 0 + (if 4 ≤ i then cs.getD (i - 4) 0 else 0)
    let b := (if 1 ≤ i then cs.getD (i - 1) 0 else 0) +
      (if 3 ≤ i then cs.getD (i - 3) 0 else 0)
    let c := if 2 ≤ i then cs.getD (i - 2) 0 else 0
    (a, b, c)

/-- Precomputed central coefficient triples $(A_i, B_i, C_i)$ for each of the $40$ polynomials. -/
def sexticTriples (k : Fin 40) : List (ℤ × ℤ × ℤ) := buildTriples (coeffsRLList.getD k.1 [])

/-- Evaluate $A + B(x + y) + C(xy + 2)$ for a triple $(A, B, C)$. -/
def sexticTripleEval (t : ℤ × ℤ × ℤ) (x y : ℝ) : ℝ :=
  (t.1 : ℝ) + (t.2.1 : ℝ) * (x + y) + (t.2.2 : ℝ) * (x * y + 2)

/-- Definitional unfolding of `sexticTripleEval`. -/
theorem sexticTripleEval_def (t : ℤ × ℤ × ℤ) (x y : ℝ) :
    sexticTripleEval t x y =
      (t.1 : ℝ) + (t.2.1 : ℝ) * (x + y) + (t.2.2 : ℝ) * (x * y + 2) := rfl

private lemma polyOfCoeffs_props {cs : List ℤ} (hlen : 1 ≤ cs.length)
    (h0 : cs.getD 0 0 = 1) (hlast : cs.getD (cs.length - 1) 0 = 1)
    (hrev : cs.reverse = cs) :
    (polyOfCoeffs cs).Monic ∧ (polyOfCoeffs cs).natDegree = cs.length - 1 ∧
      (polyOfCoeffs cs).coeff 0 = 1 ∧ (polyOfCoeffs cs).reverse = polyOfCoeffs cs := by
  have hdeg_le : (polyOfCoeffs cs).natDegree ≤ cs.length - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_polyOfCoeffs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none]
  have htop : (polyOfCoeffs cs).coeff (cs.length - 1) = 1 := by
    rw [coeff_polyOfCoeffs]; exact hlast
  have hdeg : (polyOfCoeffs cs).natDegree = cs.length - 1 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  refine ⟨?_, hdeg, ?_, ?_⟩
  · rw [Monic, leadingCoeff, hdeg]; exact htop
  · rw [coeff_polyOfCoeffs]; exact h0
  · ext n; rw [coeff_reverse]
    by_cases hn : n ≤ cs.length - 1
    · rw [revAt_le (hdeg ▸ hn), hdeg, coeff_polyOfCoeffs, coeff_polyOfCoeffs,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hidx : cs.length - 1 - n < cs.length := by omega
      have hn' : n < cs.length := by omega
      rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hn']
      have hrev_el := congrArg (fun l : List ℤ ↦ l[n]?) hrev
      rw [List.getElem?_reverse hn', List.getElem?_eq_getElem hidx,
        List.getElem?_eq_getElem hn'] at hrev_el
      exact Option.some.inj hrev_el
    · rw [revAt_eq_self_of_lt (hdeg ▸ (not_le.mp hn)),
        coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem coeffsRLList_props (k : Fin 40) :
    let cs := coeffsRLList.getD k.1 []
    1 ≤ cs.length ∧ cs.getD 0 0 = 1 ∧ cs.getD (cs.length - 1) 0 = 1 ∧ cs.reverse = cs := by
  fin_cases k <;> decide

/-- Every multiplier polynomial `polyRL k` ($k \in \mathrm{Fin}\ 40$) is monic, self-reciprocal,
with constant term $1$. -/
theorem polyRL_monic_and_selfReciprocal (k : Fin 40) :
    (polyRL k).Monic ∧ (polyRL k).coeff 0 = 1 ∧ (polyRL k).reverse = polyRL k := by
  obtain ⟨h1, h2, h3, h4⟩ := coeffsRLList_props k
  obtain ⟨hm, _, hc0, hr⟩ := polyOfCoeffs_props h1 h2 h3 h4
  exact ⟨hm, hc0, hr⟩

private lemma quartic_mul_polyOfCoeffs_coeff (cs : List ℤ) (x y : ℝ) (i : ℕ) :
    ((X ^ 4 + C (x + y) * X ^ 3 + C (x * y + 2) * X ^ 2 + C (x + y) * X + 1) *
      (polyOfCoeffs cs).map (algebraMap ℤ ℝ)).coeff i =
      ((cs.getD i 0 + (if 4 ≤ i then cs.getD (i - 4) 0 else 0) : ℤ) : ℝ) +
      (((if 1 ≤ i then cs.getD (i - 1) 0 else 0) +
        (if 3 ≤ i then cs.getD (i - 3) 0 else 0) : ℤ) : ℝ) * (x + y) +
      ((if 2 ≤ i then cs.getD (i - 2) 0 else 0 : ℤ) : ℝ) * (x * y + 2) := by
  set P := (polyOfCoeffs cs).map (algebraMap ℤ ℝ)
  have hP (j : ℕ) : P.coeff j = (cs.getD j 0 : ℝ) := by
    rw [coeff_map, coeff_polyOfCoeffs, eq_intCast]
  rw [add_mul, add_mul, add_mul, add_mul, one_mul, coeff_add, coeff_add, coeff_add, coeff_add,
    coeff_X_pow_mul', mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_assoc, coeff_C_mul,
    ← pow_one X, coeff_X_pow_mul', hP i]
  have h4 : (if 4 ≤ i then P.coeff (i - 4) else 0) =
      ((if 4 ≤ i then cs.getD (i - 4) 0 else 0 : ℤ) : ℝ) := by split_ifs <;> simp [hP]
  have h3 : (if 3 ≤ i then P.coeff (i - 3) else 0) =
      ((if 3 ≤ i then cs.getD (i - 3) 0 else 0 : ℤ) : ℝ) := by split_ifs <;> simp [hP]
  have h2 : (if 2 ≤ i then P.coeff (i - 2) else 0) =
      ((if 2 ≤ i then cs.getD (i - 2) 0 else 0 : ℤ) : ℝ) := by split_ifs <;> simp [hP]
  have h1 : (if 1 ≤ i then P.coeff (i - 1) else 0) =
      ((if 1 ≤ i then cs.getD (i - 1) 0 else 0 : ℤ) : ℝ) := by split_ifs <;> simp [hP]
  rw [h4, h3, h2, h1]; push_cast; ring

end MultiplierPolynomials

section PeriodCellsAndGeneralStr2

/-- Interior-margin membership predicate `inStr2Cell k ε α₁ α₂` (`\ref{DefIneq}`, `\ref{Str2}`)
for multiplier polynomial `polyRL k` at parameter $(\alpha_1, \alpha_2) \in (-2, 2)^2$. -/
def inStr2Cell (k : Fin 40) (ε α₁ α₂ : ℝ) : Prop :=
  -2 < α₁ ∧ α₁ < 2 ∧ -2 < α₂ ∧ α₂ < 2 ∧
    let ts := sexticTriples k
    let g1 := sexticTripleEval (ts.getD 0 (1, 0, 0)) α₁ α₂
    ∀ idx : Fin ts.length,
      let t := ts[idx]
      let gi := sexticTripleEval t α₁ α₂
      (ε < gi ∧ gi < 1 - ε) ∨
        (t = (1, 0, 0) ∧
          let tp := if 0 < idx.1 then ts.getD (idx.1 - 1) (1, 0, 0) else (1, 0, 0)
          let tn := if idx.1 + 1 < ts.length then ts.getD (idx.1 + 1) (1, 0, 0) else (1, 0, 0)
          let gp := sexticTripleEval tp α₁ α₂
          let gn := sexticTripleEval tn α₁ α₂
          (g1 + ε < gp + gn ∨
            (ts.getD 0 (1, 0, 0) = (tp.1 + tn.1, tp.2.1 + tn.2.1, tp.2.2 + tn.2.2) ∧
              ε < g1 - gn)))

/-- Definitional unfolding of `inStr2Cell`. -/
theorem inStr2Cell_def (k : Fin 40) (ε α₁ α₂ : ℝ) :
    inStr2Cell k ε α₁ α₂ ↔
      -2 < α₁ ∧ α₁ < 2 ∧ -2 < α₂ ∧ α₂ < 2 ∧
        let ts := sexticTriples k
        let g1 := sexticTripleEval (ts.getD 0 (1, 0, 0)) α₁ α₂
        ∀ idx : Fin ts.length,
          let t := ts[idx]
          let gi := sexticTripleEval t α₁ α₂
          (ε < gi ∧ gi < 1 - ε) ∨
            (t = (1, 0, 0) ∧
              let tp := if 0 < idx.1 then ts.getD (idx.1 - 1) (1, 0, 0) else (1, 0, 0)
              let tn := if idx.1 + 1 < ts.length then ts.getD (idx.1 + 1) (1, 0, 0) else (1, 0, 0)
              let gp := sexticTripleEval tp α₁ α₂
              let gn := sexticTripleEval tn α₁ α₂
              (g1 + ε < gp + gn ∨
                (ts.getD 0 (1, 0, 0) = (tp.1 + tn.1, tp.2.1 + tn.2.1, tp.2.2 + tn.2.2) ∧
                  ε < g1 - gn))) := Iff.rfl

/-- **Bridge lemma (`SalemParryFRev.tex:304–366, 685–708`)**: if `inStr2Cell k ε α₁ α₂` holds for
$0 < \varepsilon$ and $\beta$ is a sextic Salem number with trace roots $\{\alpha_1, \alpha_2\}$
and $\beta > \max(2 / \varepsilon, 8)$, then $d_\beta(1)$ is $(1, p)$-periodic ($p \ge 1$). -/
theorem inStr2Cell_imp_isMinimalPeriodic {k : Fin 40} {ε α₁ α₂ β : ℝ} (hε : 0 < ε)
    (hcell : inStr2Cell k ε α₁ α₂) (hβ : β.IsSalem) (hdeg : (minpoly ℤ β).natDegree = 6)
    (hroots : ({α₁, α₂} : Set ℝ) =
      {salemAlpha β ⟨0, by omega⟩, salemAlpha β ⟨1, by omega⟩})
    (hβ_large : max (2 / ε) 8 < β) :
    ∃ p, IsMinimalPeriodic (betaExpansionOneDigit β) 1 p := by
  let u : ℝ := min ε (1 / 4)
  let v : ℝ := 1 - u
  have hu : 0 < u := lt_min hε (by norm_num)
  have hu_le_ε : u ≤ ε := min_le_left _ _
  have huv : u < v := by dsimp [v]; linarith [min_le_right ε (1 / 4)]
  have hv : v < 1 := by dsimp [v]; linarith
  have hβu : 2 / u < β := by
    rcases le_or_gt ε (1 / 4) with hle | hgt
    · have : u = ε := min_eq_left hle; rw [this]; exact lt_of_le_of_lt (le_max_left _ _) hβ_large
    · have : u = 1 / 4 := min_eq_right hgt.le
      rw [this]; norm_num; exact lt_of_le_of_lt (le_max_right _ _) hβ_large
  have hβv : 1 / (1 - v) < β := by
    have : 1 - v = u := by dsimp [v]; ring
    rw [this]; exact lt_trans ((div_lt_div_iff_of_pos_right hu).mpr (by norm_num)) hβu
  let R := polyRL k
  obtain ⟨hR_mon, hR0, _⟩ := polyRL_monic_and_selfReciprocal k
  have hcs_props := coeffsRLList_props k
  dsimp only at hcs_props
  set cs := coeffsRLList.getD k.1 []
  have hR_deg : R.natDegree = cs.length - 1 :=
    (polyOfCoeffs_props hcs_props.1 hcs_props.2.1 hcs_props.2.2.1 hcs_props.2.2.2).2.1
  let f : ℤ[X] := R * minpoly ℤ β
  have hf_mon : f.Monic := hR_mon.mul (minpoly.monic hβ.isIntegral)
  have hf_deg : f.natDegree = (R.natDegree + 4) + 2 := by
    dsimp only [f]
    rw [hR_mon.natDegree_mul (minpoly.monic hβ.isIntegral), hdeg]
  have hβ_c0 : (minpoly ℤ β).coeff 0 = 1 := by
    rw [← minpoly_int_reverse_eq hβ, coeff_zero_reverse]
    exact (minpoly.monic hβ.isIntegral).leadingCoeff
  have hf0 : f.coeff 0 = 1 := by rw [mul_coeff_zero, hR0, hβ_c0, one_mul]
  let M := R.natDegree + 4
  have hM : 2 ≤ M := by omega
  let g : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i = M then 1 else
    sexticTripleEval ((sexticTriples k).getD (i - 1) (1, 0, 0)) α₁ α₂
  have hfac_P : (minpoly ℤ β).map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        (X ^ 4 + C (α₁ + α₂) * X ^ 3 + C (α₁ * α₂ + 2) * X ^ 2 + C (α₁ + α₂) * X + 1) := by
    rw [salem_minpoly_factorization hβ]; congr 1
    have hd1 : (minpoly ℤ β).natDegree / 2 - 1 = 2 := by omega
    have hprod2 : (∏ i : Fin ((minpoly ℤ β).natDegree / 2 - 1),
        (X ^ 2 + C (salemAlpha β i) * X + 1)) =
        (X ^ 2 + C (salemAlpha β ⟨0, by omega⟩) * X + 1) *
          (X ^ 2 + C (salemAlpha β ⟨1, by omega⟩) * X + 1) := by
      let e := finCongr hd1
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_two]; rfl
    rw [hprod2]
    have hne_sa : salemAlpha β ⟨0, by omega⟩ ≠ salemAlpha β ⟨1, by omega⟩ := fun h ↦ by
      have := salemAlpha_injective hβ h; simp at this
    have hmem0 : salemAlpha β ⟨0, by omega⟩ ∈ ({α₁, α₂} : Set ℝ) := by
      rw [hroots]; exact Or.inl rfl
    have hmem1 : salemAlpha β ⟨1, by omega⟩ ∈ ({α₁, α₂} : Set ℝ) := by
      rw [hroots]; exact Or.inr rfl
    simp only [mem_insert_iff, mem_singleton_iff] at hmem0 hmem1
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
    · exact (hne_sa (h0.trans h1.symm)).elim
    · rw [h0, h1, map_add, map_add, map_mul, map_ofNat]; ring
    · rw [h0, h1, map_add, map_add, map_mul, map_ofNat]; ring
    · exact (hne_sa (h0.trans h1.symm)).elim
  have hfac : f.map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        (X ^ M + 1 + ∑ i ∈ Finset.Icc 1 (M - 1), C (g i) * X ^ i) := by
    dsimp only [f]
    rw [Polynomial.map_mul, hfac_P, ← mul_assoc, mul_comm (R.map (algebraMap ℤ ℝ)), mul_assoc]
    congr 1; ext i
    dsimp only [R, polyRL]
    rw [mul_comm, quartic_mul_polyOfCoeffs_coeff cs α₁ α₂ i, coeff_add, coeff_add, coeff_X_pow,
      coeff_one]
    have hcsum : (∑ j ∈ Finset.Icc 1 (M - 1), C (g j) * X ^ j).coeff i =
        ∑ j ∈ Finset.Icc 1 (M - 1), (C (g j) * X ^ j).coeff i := by
      classical
      induction (Finset.Icc 1 (M - 1)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hcsum]; simp only [coeff_C_mul_X_pow]
    by_cases hi0 : i = 0
    · subst hi0
      have hz : (∑ j ∈ Finset.Icc 1 (M - 1), if (0 : ℕ) = j then g j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := (Finset.mem_Icc.mp hj).1; omega
      rw [hz, hcs_props.2.1]; simp
    · by_cases hiM : i = M
      · subst hiM
        have hz : (∑ j ∈ Finset.Icc 1 (M - 1), if M = j then g j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
            have := (Finset.mem_Icc.mp hj).2; omega
        rw [hz]
        have hgt_cs : cs.length ≤ M := by omega
        have hgetM : cs.getD M 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hgetM4 : cs.getD (M - 4) 0 = 1 := by
          rw [show M - 4 = cs.length - 1 by omega]; exact hcs_props.2.2.1
        have hgetM1 : cs.getD (M - 1) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hgetM3 : cs.getD (M - 3) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hgetM2 : cs.getD (M - 2) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hgetM, hgetM4, hgetM1, hgetM3, hgetM2]
        simp [show 4 ≤ M by omega, show 1 ≤ M by omega, show 3 ≤ M by omega,
          show 2 ≤ M by omega]
      · by_cases hi_lt : i < M
        · simp only [hi0, hiM, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            dsimp only [g]
            simp only [hi0, hiM, ↓reduceIte]
            have htr : (sexticTriples k).getD (i - 1) (1, 0, 0) =
                (cs.getD i 0 + (if 4 ≤ i then cs.getD (i - 4) 0 else 0),
                 (if 1 ≤ i then cs.getD (i - 1) 0 else 0) +
                   (if 3 ≤ i then cs.getD (i - 3) 0 else 0),
                 if 2 ≤ i then cs.getD (i - 2) 0 else 0) := by
              have hidx_r : i - 1 < (coeffsRLList.getD k.1 []).length + 2 := by
                change i - 1 < cs.length + 2; omega
              dsimp only [sexticTriples, buildTriples]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_r,
                Option.map_some, Option.getD_some]
              rw [show i - 1 + 1 = i by omega]
            rw [htr]; rfl
          · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ (hj h.symm).elim
          · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
        · have hz : (∑ j ∈ Finset.Icc 1 (M - 1), if i = j then g j else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
              have := (Finset.mem_Icc.mp hj).2; omega
          rw [hz]
          dsimp only [M] at hi_lt
          have hgt_cs : cs.length ≤ i - 4 := by omega
          have hg0' : cs.getD i 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hg4' : cs.getD (i - 4) 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hg1' : cs.getD (i - 1) 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hg3' : cs.getD (i - 3) 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hg2' : cs.getD (i - 2) 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          rw [hg0', hg4', hg1', hg3', hg2']
          simp [hi0, hiM]
  obtain ⟨_, _, _, _, hcell_i⟩ := hcell
  have hts_len : (sexticTriples k).length = M - 1 := by
    dsimp only [sexticTriples, buildTriples, M]
    rw [List.length_map, List.length_range]
    change cs.length + 2 = R.natDegree + 4 - 1
    omega
  have hg_step : ∀ j, 1 ≤ j → j ≤ M - 1 →
      g j = sexticTripleEval ((sexticTriples k).getD (j - 1) (1, 0, 0)) α₁ α₂ := by
    intro j hj1 hj2; dsimp only [g]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hg_cond : ∀ i, 1 ≤ i → i ≤ M - 1 →
      (u < g i ∧ g i < v) ∨
      (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
      (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ u < g 1 - g (i + 1)) := by
    intro i hi1 hi2
    have hidx : i - 1 < (sexticTriples k).length := by omega
    have hci := hcell_i ⟨i - 1, hidx⟩
    dsimp only at hci
    rw [hg_step i hi1 hi2]
    have hget : (sexticTriples k)[i - 1] = (sexticTriples k).getD (i - 1) (1, 0, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [← hget]
    rcases hci with ⟨hlo, hhi⟩ | ⟨ht1, hdisj⟩
    · left; refine ⟨lt_of_le_of_lt hu_le_ε hlo, lt_of_lt_of_le hhi ?_⟩; dsimp [v]; linarith
    · right
      simp only [Fin.getElem_fin] at ht1
      have hgi1 : sexticTripleEval (sexticTriples k)[i - 1] α₁ α₂ = 1 := by
        rw [ht1]; simp [sexticTripleEval]
      have hg1_eq : sexticTripleEval ((sexticTriples k).getD 0 (1, 0, 0)) α₁ α₂ = g 1 :=
        (hg_step 1 le_rfl (by omega)).symm
      have hgp_eq : sexticTripleEval
          (if 0 < i - 1 then (sexticTriples k).getD (i - 1 - 1) (1, 0, 0) else (1, 0, 0)) α₁ α₂ =
          g (i - 1) := by
        by_cases hi_eq1 : i = 1
        · subst hi_eq1; simp [g, sexticTripleEval]
        · have hpos : 0 < i - 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim), hg_step (i - 1) (by omega) (by omega)]
      have hgn_eq : sexticTripleEval
          (if i - 1 + 1 < (sexticTriples k).length then
            (sexticTriples k).getD (i - 1 + 1) (1, 0, 0) else (1, 0, 0)) α₁ α₂ =
          g (i + 1) := by
        by_cases hi_last : i = M - 1
        · subst hi_last
          have hnot : ¬ M - 1 - 1 + 1 < (sexticTriples k).length := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
          dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
          simp [sexticTripleEval]
        · have hlt_len : i - 1 + 1 < (sexticTriples k).length := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt_len).elim), hg_step (i + 1) (by omega) (by omega)]
          congr 2; omega
      rw [hg1_eq, hgp_eq, hgn_eq] at hdisj
      rcases hdisj with hstrict | ⟨htrip_eq, hsub_gt⟩
      · left; exact ⟨hgi1, by linarith⟩
      · right
        have hg1_sum : g 1 = g (i - 1) + g (i + 1) := by
          rw [← hg1_eq, ← hgp_eq, ← hgn_eq, htrip_eq]; simp [sexticTripleEval]; ring
        exact ⟨hgi1, hg1_sum, lt_of_le_of_lt hu_le_ε hsub_gt⟩
  have hg0 : g 0 = 1 := rfl
  have hgM : g M = 1 := by
    dsimp only [g]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  obtain ⟨_, _, ⟨p, _, _, hmin⟩, _⟩ :=
    lemma_str2_any_deg (g := g) hM hf_mon hf_deg hf0 hu huv hv hβu hβv hg0 hgM hg_cond hfac
  exact ⟨p, hmin⟩

end PeriodCellsAndGeneralStr2

section ExplicitRegionsAndSingleton

/-- Explicit region $\mathcal{R}_1$ (`SalemParryFRev.tex:751–759`) in $(x, y)$ with $y < x$. -/
def regionR1 (x y : ℝ) : Prop :=
  1 ≤ x ∧ x < 2 ∧ y < x ∧
    (x ≤ (1 + Real.sqrt 5) / 2 → y ≤ -1 / x) ∧
    ((1 + Real.sqrt 5) / 2 ≤ x → y ≤ 1 - x) ∧
    (x ≤ Real.sqrt 2 → -x < y) ∧
    (Real.sqrt 2 ≤ x → -2 / x < y)

/-- Explicit region $\mathcal{L}_1$ (`SalemParryFRev.tex:955–959`) in $(x, y)$ with $y < x$. -/
def regionL1 (x y : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 ∧ y < x ∧ -x < y ∧ y ≤ 1

/-- Open-interior equivalence for $\mathcal{R}_1$ (`polyRL ⟨0, _⟩ = R_1`). -/
theorem exists_inStr2Cell_R1_iff {x y : ℝ} (hyx : y < x) :
    (∃ ε > 0, inStr2Cell ⟨0, by decide⟩ ε x y) ↔
      1 < x ∧ x < 2 ∧ y < x ∧
        (x ≤ (1 + Real.sqrt 5) / 2 → y < -1 / x) ∧
        ((1 + Real.sqrt 5) / 2 ≤ x → y < 1 - x) ∧
        (x ≤ Real.sqrt 2 → -x < y) ∧
        (Real.sqrt 2 ≤ x → -2 / x < y) := by
  have hts : sexticTriples ⟨0, by decide⟩ = [(0, 1, 0), (0, 0, 1), (0, 1, 0)] := by decide
  constructor
  · rintro ⟨ε, hε, hx0, hx1, hy0, hy1, hall⟩
    have h0 := hall ⟨0, by rw [hts]; simp⟩
    have h1 := hall ⟨1, by rw [hts]; simp⟩
    simp only [hts, sexticTripleEval] at h0 h1
    norm_num at h0 h1
    obtain ⟨h0a, h0b⟩ := h0
    obtain ⟨h1a, h1b⟩ := h1
    have hxpos : 0 < x := by linarith
    refine ⟨by nlinarith, hx1, hyx, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ by linarith, fun _ ↦ ?_⟩
    · rw [lt_div_iff₀ hxpos]; nlinarith
    · linarith
    · rw [div_lt_iff₀ hxpos]; nlinarith
  · rintro ⟨hx1, hx2, _, h_le1, h_le2, h_gt1, h_gt2⟩
    have hxpos : 0 < x := by linarith
    have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hxy_lt1 : x * y < -1 := by
      rcases le_or_gt x ((1 + Real.sqrt 5) / 2) with hle | hgt
      · have hyl := (lt_div_iff₀ hxpos).mp (h_le1 hle); linarith
      · have hyl := h_le2 hgt.le
        have hquad : 0 < x ^ 2 - x - 1 := by
          have : 1 + Real.sqrt 5 < 2 * x := by linarith
          nlinarith [Real.sqrt_nonneg 5]
        nlinarith
    have hxy_gt2 : -2 < x * y := by
      rcases le_or_gt x (Real.sqrt 2) with hle | hgt
      · have hyu := h_gt1 hle
        have hquad : x ^ 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
        nlinarith
      · have hyu := (div_lt_iff₀ hxpos).mp (h_gt2 hgt.le); linarith
    have hy_gt_neg2 : -2 < y := by nlinarith
    have hsum_pos : 0 < x + y := by
      rcases le_or_gt x (Real.sqrt 2) with hle | hgt
      · linarith [h_gt1 hle]
      · have hyu := (div_lt_iff₀ hxpos).mp (h_gt2 hgt.le)
        have hquad : 2 ≤ x ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
        nlinarith
    have hsum_lt1 : x + y < 1 := by
      rcases le_or_gt x ((1 + Real.sqrt 5) / 2) with hle | hgt
      · have hyl := (lt_div_iff₀ hxpos).mp (h_le1 hle)
        nlinarith
      · linarith [h_le2 hgt.le]
    let m := min (min (x + 2) (2 - x))
      (min (min (y + 2) (2 - y)) (min (min (x + y) (1 - (x + y)))
        (min (x * y + 2) (1 - (x * y + 2)))))
    have hm : 0 < m := by
      dsimp only [m]
      refine lt_min (lt_min (by linarith) (by linarith))
        (lt_min (lt_min (by linarith) (by linarith))
          (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))))
    refine ⟨m / 2, half_pos hm, by linarith [min_le_left (x + 2) (2 - x)],
      by linarith [min_le_right (x + 2) (2 - x)], ?_, ?_, fun idx ↦ ?_⟩
    · have : m ≤ y + 2 := by
        dsimp only [m]; exact min_le_of_right_le (min_le_of_left_le (min_le_left _ _))
      linarith
    · have : m ≤ 2 - y := by
        dsimp only [m]; exact min_le_of_right_le (min_le_of_left_le (min_le_right _ _))
      linarith
    · have hlen : (sexticTriples ⟨0, by decide⟩).length = 3 := by rw [hts]; simp
      have hidx3 : idx.1 < 3 := by omega
      have hsum_bnds : m / 2 < x + y ∧ x + y < 1 - m / 2 := by
        have h1 : m ≤ x + y := by
          dsimp only [m]
          exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le (min_le_left _ _)))
        have h2 : m ≤ 1 - (x + y) := by
          dsimp only [m]
          exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le (min_le_right _ _)))
        constructor <;> linarith
      have hprod_bnds : m / 2 < x * y + 2 ∧ x * y + 2 < 1 - m / 2 := by
        have h1 : m ≤ x * y + 2 := by
          dsimp only [m]
          exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
        have h2 : m ≤ 1 - (x * y + 2) := by
          dsimp only [m]
          exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
        constructor <;> linarith
      rcases idx with ⟨_ | _ | _ | k, hk⟩
      · left; simp only [Fin.getElem_fin, hts, List.getElem_cons_zero, sexticTripleEval]
        norm_num; exact hsum_bnds
      · left
        simp only [Fin.getElem_fin, hts, List.getElem_cons_succ, List.getElem_cons_zero,
          sexticTripleEval]
        norm_num; exact hprod_bnds
      · left
        simp only [Fin.getElem_fin, hts, List.getElem_cons_succ, List.getElem_cons_zero,
          sexticTripleEval]
        norm_num; exact hsum_bnds
      · omega

/-- Compiling disproof for the typographical denominator in Appendix 1
(`SalemParryFRev.tex:1261`): $(11 - \sqrt{2})/2 > 2$, so the literal pair
$((11 + \sqrt{2})/7, (11 - \sqrt{2})/2)$ lies outside $(-2, 2)^2$. -/
theorem appendix1_endpoint_typo_out_of_bounds : (2 : ℝ) < (11 - Real.sqrt 2) / 2 := by
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **Appendix 1 common boundary singleton (`SalemParryFRev.tex:1261`)**: the point
$((11 + \sqrt{2})/7, (11 - \sqrt{2})/7)$ lies in $(-2, 2)^2$ with $y < x$, yet belongs to neither
$\mathcal{L}_6(\varepsilon)$ nor $\mathcal{L}_7(\varepsilon)$ for any $\varepsilon \ge 0$. -/
theorem appendix1_singleton_not_in_L6_L7 :
    let x₀ : ℝ := (11 + Real.sqrt 2) / 7;
    let y₀ : ℝ := (11 - Real.sqrt 2) / 7;
    -2 < x₀ ∧ x₀ < 2 ∧ -2 < y₀ ∧ y₀ < 2 ∧ y₀ < x₀ ∧
      (∀ ε ≥ 0, ¬ inStr2Cell ⟨38, by decide⟩ ε x₀ y₀) ∧
      (∀ ε ≥ 0, ¬ inStr2Cell ⟨39, by decide⟩ ε x₀ y₀) := by
  intro x₀ y₀
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : x₀ + y₀ = 22 / 7 := by dsimp [x₀, y₀]; ring
  have hprod : x₀ * y₀ + 2 = 31 / 7 := by
    dsimp [x₀, y₀]
    have : ((11 + Real.sqrt 2) / 7) * ((11 - Real.sqrt 2) / 7) + 2 =
        (219 - Real.sqrt 2 ^ 2) / 49 := by ring
    rw [this, hs2_sq]; norm_num
  refine ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith,
    by dsimp [y₀]; linarith, by dsimp [y₀]; linarith, by dsimp [x₀, y₀]; linarith, ?_, ?_⟩
  · intro ε hε hcell
    let k38 : Fin 40 := ⟨38, by decide⟩
    have h1 := hcell.2.2.2.2 ⟨1, by decide⟩
    dsimp only at h1
    simp only [Fin.getElem_fin] at h1
    have ht1 : (sexticTriples k38)[1]'(by decide) = (5, -3, 1) := by decide
    rw [ht1] at h1
    simp only [sexticTripleEval] at h1
    norm_num at h1
    linarith
  · intro ε hε hcell
    let k39 : Fin 40 := ⟨39, by decide⟩
    have h6 := hcell.2.2.2.2 ⟨6, by decide⟩
    dsimp only at h6
    simp only [Fin.getElem_fin] at h6
    have ht6 : (sexticTriples k39)[6]'(by decide) = (-3, 8, -5) := by decide
    rw [ht6] at h6
    simp only [sexticTripleEval] at h6
    norm_num at h6
    linarith

end ExplicitRegionsAndSingleton

end Papers.arxiv_2206_06675
