module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08164.PeanoIVP
public import Papers.arxiv_2209_08164.ContinuousDependence
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Variational Boundary Matrix, Cramer Slope Limit & Joint Jet Smoothness (`arXiv:2209.08164`)

Core variational matrix and joint IVP jet differentiability results for Section 3
(, `main.tex:197-433`) of `arXiv:2209.08164`:
- `reducedRowEquiv`, `variationalBoundaryMatrix`, `det_variationalBoundaryMatrix_ne_zero`, and
  `cramer_slope_limit`: the `(n - m_l) × (n - m_l)` variational boundary matrix `M`
  (`main.tex:348-365`), proof that `det M ≠ 0` under Condition `(v)` (`main.tex:367-405`), and
  Cramer's rule convergence `ν_i(h)/h → det M_i / det M` (`main.tex:406-425`).
- `continuousOn_fderiv_jetVec_ivpSol`, `contDiffAt_jetVec_ivpSol_joint`, and
  `fderiv_jetVec_ivpSol_single`: joint `C^1` smoothness of `(s, γ) ↦ jetVec n (ivpSol ... γ) s`
  and identification of all `n` components of `D_γ (jetVec ...) (e_j)` with `iteratedDeriv r α_j`.

## Main declarations

- `Papers.arxiv_2209_08164.reducedRowEquiv`
- `Papers.arxiv_2209_08164.variationalBoundaryMatrix`
- `Papers.arxiv_2209_08164.det_variationalBoundaryMatrix_ne_zero`
- `Papers.arxiv_2209_08164.cramer_slope_limit`
- `Papers.arxiv_2209_08164.continuousOn_fderiv_jetVec_ivpSol`
- `Papers.arxiv_2209_08164.contDiffAt_jetVec_ivpSol_joint`
- `Papers.arxiv_2209_08164.fderiv_jetVec_ivpSol_single`

## Source correspondence

- `main.tex` (`arXiv:2209.08164`):
  - Matrix `M` (`main.tex:348-365`): `variationalBoundaryMatrix`.
  - Non-singularity `det M ≠ 0` (`main.tex:367-405`): `det_variationalBoundaryMatrix_ne_zero`.
  - Cramer's rule slope limit (`main.tex:406-425`): `cramer_slope_limit`.
-/

public section

open Filter Function intervalIntegral Matrix MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. Variational Boundary Matrix and Cramer's Rule Slope Limit (`main.tex:348-425`) -/

section CramerMatrix

/-- Reindexing equivalence between `{p : (j : Fin k) × Fin (m j) // p.1 ≠ l}` and
`Fin (n - m l)` when `∑ j : Fin k, m j = n`. -/
noncomputable def reducedRowEquiv {k n : ℕ} (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    (l : Fin k) :
    {p : (j : Fin k) × Fin (m j) // p.1 ≠ l} ≃ Fin (n - m l) :=
  Fintype.equivFinOfCardEq (by
    have hsplit : m l + ∑ j ∈ Finset.univ.erase l, m j = ∑ j : Fin k, m j :=
      Finset.add_sum_erase Finset.univ m (Finset.mem_univ l)
    have hcard : Fintype.card {p : (j : Fin k) × Fin (m j) // p.1 ≠ l} =
        ∑ j ∈ Finset.univ.erase l, m j := by
      have heq : {p : (j : Fin k) × Fin (m j) // p.1 ≠ l} ≃
          (j : {j : Fin k // j ≠ l}) × Fin (m j.1) :=
        { toFun := fun ⟨⟨j, i⟩, hj⟩ ↦ ⟨⟨j, hj⟩, i⟩
          invFun := fun ⟨⟨j, hj⟩, i⟩ ↦ ⟨⟨j, i⟩, hj⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [← Finset.sum_attach (s := Finset.univ.erase l) (f := m)]
      refine Finset.sum_equiv
        { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    omega)

/-- The `(n - m_l) × (n - m_l)` variational boundary matrix `M` along `y(x; x_l, γ_l)`
(`main.tex:348-365`) for `l : Fin k`. -/
noncomputable def variationalBoundaryMatrix {n k : ℕ} (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    (f : ℝ → (Fin n → ℝ) → ℝ) (a b : ℝ) (x : Fin k → ℝ) (c d p : ℝ)
    (l : Fin k) (γ_l : Fin n → ℝ) :
    Matrix (Fin (n - m l)) (Fin (n - m l)) ℝ :=
  fun row col ↦
    let ⟨⟨j, i⟩, _⟩ := (reducedRowEquiv m hm l).symm row
    let r : Fin n := ⟨m l + (col : ℕ), by omega⟩
    let α_r := alphaSol n f a b (x l) γ_l r
    if (j : ℕ) < k - 1 then
      iteratedDeriv (i : ℕ) α_r (x j)
    else
      iteratedDeriv (i : ℕ) α_r (x ⟨k - 1, by omega⟩) + ∫ s in c..d, p * α_r s

/-- **Non-singularity of `M`** (`main.tex:367-405`): assuming `(i)–(iii)` and `(v)` at
`(x, c, d, p)`, `det M ≠ 0` along any solution `y = ivpSol n f a b (x l) γ_l`. -/
theorem det_variationalBoundaryMatrix_ne_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    (l : Fin k) (hl : (l : ℕ) < k - 1) (γ_l : Fin n → ℝ) :
    (variationalBoundaryMatrix hk m hm f a b x c d p l γ_l).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let M := variationalBoundaryMatrix hk m hm f a b x c d p l γ_l
  let w : ℝ → ℝ := ∑ col : Fin (n - m l),
    v col • alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩
  have hderiv_w : ∀ (r : ℕ), r < n → ∀ t ∈ Ioo a b,
      iteratedDeriv r w t = ∑ col : Fin (n - m l), v col *
        iteratedDeriv r (alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩) t := by
    intro r hr t ht
    have hcd : ∀ col ∈ (Finset.univ : Finset (Fin (n - m l))),
        ContDiffAt ℝ r
          (v col • alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩) t := fun col _ ↦
      ((isOpen_Ioo.contDiffOn_iff.mp
        (peano_part_a hn hI hII hIII (hx l) γ_l ⟨m l + (col : ℕ), by omega⟩).2.1.1) ht).of_le
        (Nat.cast_le.mpr hr.le) |>.const_smul (v col)
    rw [iteratedDeriv_sum hcd]
    simp only [iteratedDeriv_const_smul_field, smul_eq_mul]
  have hw_var : IsVariationalSol n f a b (ivpSol n f a b (x l) γ_l) w :=
    IsVariationalSol.sum Finset.univ fun col _ ↦
      ((peano_part_a hn hI hII hIII (hx l) γ_l ⟨m l + (col : ℕ), by omega⟩).2.1).smul _
  have hw_bc : SatisfiesBoundaryConds k hk m x c d p 0 w := by
    rw [satisfiesBoundaryConds_iff]
    refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
    · have hi_n : (i : ℕ) < n := by
        have hle_sum : m j ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      by_cases hjl : j = l
      · subst hjl
        rw [hderiv_w (i : ℕ) hi_n (x j) (hx j)]
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        have hinit := (peano_part_a hn hI hII hIII (hx j) γ_l
          ⟨m j + (col : ℕ), by omega⟩).2.2 ⟨(i : ℕ), hi_n⟩
        have hne : (⟨(i : ℕ), hi_n⟩ : Fin n) ≠ ⟨m j + (col : ℕ), by omega⟩ := by
          intro heq
          have hval : (i : ℕ) = m j + (col : ℕ) := congrArg Fin.val heq
          have hi_lt : (i : ℕ) < m j := i.isLt
          omega
        simp [hinit, hne]
      · let row := reducedRowEquiv m hm l ⟨⟨j, i⟩, hjl⟩
        have hrow : (M *ᵥ v) row = 0 := congrFun hv_mul row
        have hsymm : (reducedRowEquiv m hm l).symm row = ⟨⟨j, i⟩, hjl⟩ :=
          (reducedRowEquiv m hm l).symm_apply_apply _
        rw [hderiv_w (i : ℕ) hi_n (x j) (hx j)]
        simp only [M, Matrix.mulVec, dotProduct, variationalBoundaryMatrix] at hrow
        rw [hsymm] at hrow
        simp only [hlt, ↓reduceIte] at hrow
        convert hrow using 2 with col
        ring
    · let j_last : Fin k := ⟨k - 1, by omega⟩
      have hj_ne : j_last ≠ l := by
        intro heq
        have hval : k - 1 = (l : ℕ) := congrArg Fin.val heq
        omega
      have hi_n : (i : ℕ) < n := by
        have hle_sum : m j_last ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j_last)
        have hi_lt : (i : ℕ) < m j_last := i.isLt
        omega
      let row := reducedRowEquiv m hm l ⟨⟨j_last, i⟩, hj_ne⟩
      have hrow : (M *ᵥ v) row = 0 := congrFun hv_mul row
      have hsymm : (reducedRowEquiv m hm l).symm row = ⟨⟨j_last, i⟩, hj_ne⟩ :=
        (reducedRowEquiv m hm l).symm_apply_apply _
      have hint_sum : ∫ s in c..d, p * w s = ∑ col : Fin (n - m l),
          v col * ∫ s in c..d,
            p * alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩ s := by
        have h_ind : ∀ s : Finset (Fin (n - m l)),
            (∫ t in c..d,
              p * ∑ col ∈ s, v col * alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩ t) =
            ∑ col ∈ s, v col * ∫ t in c..d,
              p * alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩ t := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert col s' hnot_mem ih =>
            simp only [Finset.sum_insert hnot_mem, mul_add]
            have hi1 : IntervalIntegrable
                (fun t ↦ p * (v col * alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩ t))
                volume c d := by
              have hc1 := ((peano_part_a hn hI hII hIII (hx l) γ_l
                ⟨m l + (col : ℕ), by omega⟩).2.1.1).continuousOn
              exact ((continuousOn_const.mul (continuousOn_const.mul hc1)).mono
                (ordConnected_Ioo.uIcc_subset hc hd)).intervalIntegrable
            have hi2 : IntervalIntegrable
                (fun t ↦ p * ∑ col' ∈ s',
                  v col' * alphaSol n f a b (x l) γ_l ⟨m l + (col' : ℕ), by omega⟩ t)
                volume c d := by
              refine IntervalIntegrable.const_mul ?_ p
              have hsum_cont : ∀ s₀ : Finset (Fin (n - m l)), ContinuousOn
                  (fun t ↦ ∑ col' ∈ s₀,
                    v col' * alphaSol n f a b (x l) γ_l ⟨m l + (col' : ℕ), by omega⟩ t)
                  (Ioo a b) := by
                intro s₀
                induction s₀ using Finset.induction_on with
                | empty => simp [continuousOn_const]
                | @insert col' s'' hnm ih_c =>
                  simp only [Finset.sum_insert hnm]
                  exact (continuousOn_const.mul
                    ((peano_part_a hn hI hII hIII (hx l) γ_l
                      ⟨m l + (col' : ℕ), by omega⟩).2.1.1).continuousOn).add ih_c
              exact ((hsum_cont s').mono (ordConnected_Ioo.uIcc_subset hc hd)).intervalIntegrable
            rw [intervalIntegral.integral_add hi1 hi2, ih]
            congr 1
            have hmul : (fun t : ℝ ↦
                p * (v col * alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩ t)) =
                fun t : ℝ ↦
                  v col * (p * alphaSol n f a b (x l) γ_l ⟨m l + (col : ℕ), by omega⟩ t) := by
              ext t; ring
            rw [hmul, intervalIntegral.integral_const_mul]
        simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_ind Finset.univ
      have hnot : ¬ ((j_last : ℕ) < k - 1) := by simp [j_last]
      rw [hderiv_w (i : ℕ) hi_n (x j_last) (hx j_last), hint_sum, ← Finset.sum_add_distrib]
      simp only [M, Matrix.mulVec, dotProduct, variationalBoundaryMatrix] at hrow
      rw [hsymm] at hrow
      simp only [hnot, ↓reduceIte, j_last] at hrow
      convert hrow using 2 with col
      ring
  have hw_zero : EqOn w 0 (Ioo a b) :=
    hV (ivpSol n f a b (x l) γ_l) w (isNthOrderODESol_ivpSol hIII (hx l) γ_l) hw_var hw_bc
  have hev_xl : w =ᶠ[𝓝 (x l)] 0 :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hx l).1 (hx l).2) hw_zero
  apply hv_ne
  ext col
  let r : Fin n := ⟨m l + (col : ℕ), by omega⟩
  have hr_deriv : iteratedDeriv (r : ℕ) w (x l) = 0 := by
    simpa using (hev_xl.iteratedDeriv (r : ℕ)).eq_of_nhds
  rw [hderiv_w (r : ℕ) r.isLt (x l) (hx l)] at hr_deriv
  have hsum_col : (∑ col' : Fin (n - m l),
      v col' * iteratedDeriv (r : ℕ)
        (alphaSol n f a b (x l) γ_l ⟨m l + (col' : ℕ), by omega⟩) (x l)) = v col := by
    rw [Finset.sum_eq_single col]
    · have hinit := (peano_part_a hn hI hII hIII (hx l) γ_l r).2.2 r
      simp [r, hinit]
    · intro col' _ hne
      have hinit := (peano_part_a hn hI hII hIII (hx l) γ_l
        ⟨m l + (col' : ℕ), by omega⟩).2.2 r
      have hne_fin : r ≠ ⟨m l + (col' : ℕ), by omega⟩ := by
        intro heq
        apply hne
        ext
        have hval : m l + (col : ℕ) = m l + (col' : ℕ) := congrArg Fin.val heq
        omega
      simp [hinit, hne_fin]
    · intro hmem; exact absurd (Finset.mem_univ col) hmem
  rw [hsum_col] at hr_deriv
  exact hr_deriv

/-- **Cramer's rule slope limit** (`main.tex:406-425`): along any differentiable curve
`γ : ℝ → Fin n → ℝ` at `0` with `γ 0 = γ_l` whose tangent vector `dγ` lies in the kernel of the
linearized reduced boundary operator (whose trailing `(n - m_l)` columns form `M`), the missing
initial derivatives `ν_i(h) = γ(h)_i - γ_l_i` (`m_l ≤ i ≤ n - 1`) satisfy
`lim_{h → 0} ν_i(h) / h = det M_i / det M`. -/
theorem cramer_slope_limit {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m x c d p)
    (l : Fin k) (hl : (l : ℕ) < k - 1) (γ_l : Fin n → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin (n - m l) → ℝ))
    (hL_mat : ∀ (col row : Fin (n - m l)),
      L (Pi.single ⟨m l + (col : ℕ), by omega⟩ 1) row =
        variationalBoundaryMatrix hk m hm f a b x c d p l γ_l row col)
    {γ : ℝ → Fin n → ℝ} {dγ : Fin n → ℝ}
    (hγ0 : γ 0 = γ_l) (hγ_deriv : HasDerivAt γ dγ 0) (hL_ker : L dγ = 0) :
    let M := variationalBoundaryMatrix hk m hm f a b x c d p l γ_l
    let rhs : Fin (n - m l) → ℝ :=
      -∑ q : Fin (m l),
        let idx : Fin n := ⟨(q : ℕ), lt_of_lt_of_le q.isLt
          (hm ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ l))⟩
        dγ idx • L (Pi.single idx 1)
    ∀ col : Fin (n - m l),
      dγ ⟨m l + (col : ℕ), by omega⟩ = (M.updateCol col rhs).det / M.det ∧
      Tendsto (fun h : ℝ ↦
        (γ h ⟨m l + (col : ℕ), by omega⟩ - γ_l ⟨m l + (col : ℕ), by omega⟩) / h)
        (𝓝[≠] 0) (𝓝 ((M.updateCol col rhs).det / M.det)) := by
  intro M rhs
  have hml_le_n : m l ≤ n := by
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ l)
    omega
  have hdet_ne : M.det ≠ 0 :=
    det_variationalBoundaryMatrix_ne_zero hn hk m hm hI hII hIII hx hc hd hV l hl γ_l
  let v_tail : Fin (n - m l) → ℝ := fun col ↦ dγ ⟨m l + (col : ℕ), by omega⟩
  have hv_split : dγ =
      (∑ q : Fin (m l),
        dγ ⟨(q : ℕ), lt_of_lt_of_le q.isLt hml_le_n⟩ •
          Pi.single ⟨(q : ℕ), lt_of_lt_of_le q.isLt hml_le_n⟩ 1) +
      (∑ col : Fin (n - m l), v_tail col • Pi.single ⟨m l + (col : ℕ), by omega⟩ 1) := by
    ext r
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hr : (r : ℕ) < m l
    · let q₀ : Fin (m l) := ⟨(r : ℕ), hr⟩
      have hs1 : (∑ q : Fin (m l),
          if r = ⟨(q : ℕ), lt_of_lt_of_le q.isLt hml_le_n⟩ then
            dγ ⟨(q : ℕ), lt_of_lt_of_le q.isLt hml_le_n⟩
          else 0) = dγ r := by
        rw [Finset.sum_eq_single q₀]
        · simp [q₀]
        · intro q _ hne
          have hne_val : (r : ℕ) ≠ (q : ℕ) := fun h ↦ hne (Fin.ext h.symm)
          simp [Fin.ext_iff, hne_val]
        · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
      have hs2 : (∑ col : Fin (n - m l),
          if r = ⟨m l + (col : ℕ), by omega⟩ then v_tail col else 0) = 0 := by
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        have hne : (r : ℕ) ≠ m l + (col : ℕ) := by omega
        simp [Fin.ext_iff, hne]
      rw [hs1, hs2, add_zero]
    · let col₀ : Fin (n - m l) := ⟨(r : ℕ) - m l, by omega⟩
      have hs1 : (∑ q : Fin (m l),
          if r = ⟨(q : ℕ), lt_of_lt_of_le q.isLt hml_le_n⟩ then
            dγ ⟨(q : ℕ), lt_of_lt_of_le q.isLt hml_le_n⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hne_val : (r : ℕ) ≠ (q : ℕ) := by have := q.isLt; omega
        simp [Fin.ext_iff, hne_val]
      have hs2 : (∑ col : Fin (n - m l),
          if r = ⟨m l + (col : ℕ), by omega⟩ then v_tail col else 0) = dγ r := by
        rw [Finset.sum_eq_single col₀]
        · have hval : m l + (col₀ : ℕ) = (r : ℕ) := by simp [col₀]; omega
          simp [v_tail, hval]
        · intro col _ hne
          have hne_val : (r : ℕ) ≠ m l + (col : ℕ) := by
            intro h
            apply hne
            ext
            simp only [col₀]; omega
          simp [Fin.ext_iff, hne_val]
        · intro hmem; exact absurd (Finset.mem_univ col₀) hmem
      rw [hs1, hs2, zero_add]
  have hMv : M *ᵥ v_tail = rhs := by
    have hL0 : L dγ = 0 := hL_ker
    rw [hv_split, map_add, map_sum, map_sum] at hL0
    ext row
    have hrow := congrFun hL0 row
    simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hrow
    simp only [rhs, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    have hsum_eq : (∑ col : Fin (n - m l),
        v_tail col * L (Pi.single ⟨m l + (col : ℕ), by omega⟩ 1) row) =
        ∑ col : Fin (n - m l), M row col * v_tail col := by
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      rw [hL_mat col row, mul_comm]
    linarith
  have hcramer_eq : M.cramer rhs = M.det • v_tail := by
    have hker : M *ᵥ (M.cramer rhs - M.det • v_tail) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_cramer, Matrix.mulVec_smul, hMv, sub_self]
    by_contra hne
    have hdet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, sub_ne_zero.mpr hne, hker⟩
    exact hdet_ne hdet0
  intro col
  have hcol_val : dγ ⟨m l + (col : ℕ), by omega⟩ = (M.updateCol col rhs).det / M.det := by
    have h1 := congrFun hcramer_eq col
    rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h1' : (M.updateCol col rhs).det = M.det * dγ ⟨m l + (col : ℕ), by omega⟩ := h1
    exact (eq_div_iff hdet_ne).mpr (by linarith)
  refine ⟨hcol_val, ?_⟩
  let r : Fin n := ⟨m l + (col : ℕ), by omega⟩
  have hcoord : HasDerivAt (fun h : ℝ ↦ γ h r) (dγ r) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt.comp_hasDerivAt
      0 hγ_deriv
  have hslope := hasDerivAt_iff_tendsto_slope.mp hcoord
  have hslope_eq : slope (fun h : ℝ ↦ γ h r) 0 = fun h : ℝ ↦ (γ h r - γ_l r) / h := by
    ext h
    simp [slope_def_field, hγ0]
  rw [hslope_eq, hcol_val] at hslope
  exact hslope

end CramerMatrix

/-! ### 2. Joint `C^1` Smoothness of IVP Jets -/

section JointJetSmoothness

/-- Total `HasFDerivAt` on an open product `U ×ˢ V` from continuous partial Fréchet derivatives. -/
lemma hasFDerivAt_of_continuous_partials
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {U : Set E₁} {V : Set E₂} (hU : IsOpen U) (hV : IsOpen V)
    {Lx : E₁ × E₂ → E₁ →L[ℝ] F} {Ly : E₁ × E₂ → E₂ →L[ℝ] F}
    (hx : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun x ↦ g (x, p.2)) (Lx p) p.1)
    (hy : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ g (p.1, y)) (Ly p) p.2)
    (hLx_cont : ContinuousOn Lx (U ×ˢ V))
    {p₀ : E₁ × E₂} (hp₀ : p₀ ∈ U ×ˢ V) :
    HasFDerivAt g ((Lx p₀).coprod (Ly p₀)) p₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp ((hU.prod hV).mem_nhds hp₀)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_cont⟩ := Metric.continuousWithinAt_iff.mp
    (hLx_cont.continuousWithinAt hp₀) (c / 2) hc2
  obtain ⟨δ₃, hδ₃_pos, hδ₃_y⟩ := Metric.mem_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hy p₀ hp₀)) hc2)
  set δ := min (min δ₁ δ₂) δ₃
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hδ_pos) fun p hp ↦ ?_
  have hp_dist : dist p p₀ < δ := hp
  have h_decomp : g p - g p₀ - ((Lx p₀).coprod (Ly p₀)) (p - p₀) =
      (g (p.1, p.2) - g (p₀.1, p.2) - Lx p₀ (p.1 - p₀.1)) +
      (g (p₀.1, p.2) - g (p₀.1, p₀.2) - Ly p₀ (p.2 - p₀.2)) := by
    simp only [ContinuousLinearMap.coprod_apply, Prod.fst_sub, Prod.snd_sub]
    abel
  have h_term1 : ‖g (p.1, p.2) - g (p₀.1, p.2) - Lx p₀ (p.1 - p₀.1)‖ ≤
      (c / 2) * ‖p - p₀‖ := by
    let φ : E₁ → F := fun x ↦ g (x, p.2) - Lx p₀ x
    have hconv : Convex ℝ (Metric.ball p₀.1 δ) := convex_ball p₀.1 δ
    have hdiff_φ : ∀ x ∈ Metric.ball p₀.1 δ,
        HasFDerivWithinAt φ (Lx (x, p.2) - Lx p₀) (Metric.ball p₀.1 δ) x := by
      intro x hx_ball
      have hx_mem : (x, p.2) ∈ U ×ˢ V := by
        refine hδ₁_sub ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨(Metric.mem_ball.mp hx_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
          ?_⟩
        exact ((le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt
          (by simpa only [Prod.dist_eq] using hp_dist)).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
      exact ((hx (x, p.2) hx_mem).sub (Lx p₀).hasFDerivAt).hasFDerivWithinAt
    have hbound_φ : ∀ x ∈ Metric.ball p₀.1 δ, ‖Lx (x, p.2) - Lx p₀‖ ≤ c / 2 := by
      intro x hx_ball
      have hx_mem : (x, p.2) ∈ U ×ˢ V := by
        refine hδ₁_sub ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨(Metric.mem_ball.mp hx_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
          ?_⟩
        exact ((le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt
          (by simpa only [Prod.dist_eq] using hp_dist)).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
      have hdist_pair : dist (x, p.2) p₀ < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨(Metric.mem_ball.mp hx_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
          ?_⟩
        exact ((le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt
          (by simpa only [Prod.dist_eq] using hp_dist)).trans_le
          ((min_le_left _ _).trans (min_le_right _ _))
      simpa only [dist_eq_norm] using (hδ₂_cont hx_mem hdist_pair).le
    have hp1_ball : p.1 ∈ Metric.ball p₀.1 δ := by
      rw [Metric.mem_ball]
      exact (le_max_left (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt
        (by simpa only [Prod.dist_eq] using hp_dist)
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff_φ hbound_φ
      (Metric.mem_ball_self hδ_pos) hp1_ball
    have hφ_sub : φ p.1 - φ p₀.1 = g (p.1, p.2) - g (p₀.1, p.2) - Lx p₀ (p.1 - p₀.1) := by
      simp only [φ, map_sub]
      abel
    rw [hφ_sub] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p₀)) hc2.le)
  have h_term2 : ‖g (p₀.1, p.2) - g (p₀.1, p₀.2) - Ly p₀ (p.2 - p₀.2)‖ ≤
      (c / 2) * ‖p - p₀‖ := by
    have hp2_dist : dist p.2 p₀.2 < δ₃ :=
      ((le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt
        (by simpa only [Prod.dist_eq] using hp_dist)).trans_le (min_le_right _ _)
    exact (hδ₃_y (Metric.mem_ball.mpr hp2_dist)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (p - p₀)) hc2.le)
  rw [h_decomp]
  calc ‖(g (p.1, p.2) - g (p₀.1, p.2) - Lx p₀ (p.1 - p₀.1)) +
        (g (p₀.1, p.2) - g (p₀.1, p₀.2) - Ly p₀ (p.2 - p₀.2))‖
      ≤ ‖g (p.1, p.2) - g (p₀.1, p.2) - Lx p₀ (p.1 - p₀.1)‖ +
        ‖g (p₀.1, p.2) - g (p₀.1, p₀.2) - Ly p₀ (p.2 - p₀.2)‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖p - p₀‖ + (c / 2) * ‖p - p₀‖ := add_le_add h_term1 h_term2
    _ = c * ‖p - p₀‖ := by ring

lemma isBoundedLinearMap_toSpanSingleton
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsBoundedLinearMap ℝ (fun y : F ↦ ContinuousLinearMap.toSpanSingleton ℝ y) :=
  { map_add := fun y₁ y₂ ↦ ContinuousLinearMap.ext fun r ↦ by simp [smul_add]
    map_smul := fun c y ↦ ContinuousLinearMap.ext fun r ↦ by simp [smul_comm r c y]
    bound := ⟨1, zero_lt_one, fun y ↦ by simp⟩ }

/-- Joint continuity of `(s, γ) ↦ fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') s) γ`
on `Ioo a b ×ˢ univ`. -/
theorem continuousOn_fderiv_jetVec_ivpSol {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨⟨s₀, γ₀⟩, ⟨hs₀, _⟩⟩ ↦ ?_
  let α : ℝ := (a + min x₀ s₀) / 2
  let β : ℝ := (max x₀ s₀ + b) / 2
  have hmin : a < min x₀ s₀ := lt_min hx₀.1 hs₀.1
  have hmax : max x₀ s₀ < b := max_lt hx₀.2 hs₀.2
  have hαβ : Icc α β ⊆ Ioo a b := fun t ⟨ht1, ht2⟩ ↦ by
    dsimp only [α, β] at ht1 ht2
    exact ⟨by linarith, by linarith⟩
  have hx₀_oo : x₀ ∈ Ioo α β := by
    dsimp only [α, β]
    exact ⟨by linarith [min_le_left x₀ s₀], by linarith [le_max_left x₀ s₀]⟩
  have hs₀_oo : s₀ ∈ Ioo α β := by
    dsimp only [α, β]
    exact ⟨by linarith [min_le_right x₀ s₀], by linarith [le_max_right x₀ s₀]⟩
  have hab_le : α ≤ β := (hx₀_oo.1.trans hx₀_oo.2).le
  obtain ⟨R, _, _, hev⟩ :=
    jetVec_ivpSol_eventually_eq_nonautFlow hn hI hII hIII hαβ hx₀_oo γ₀
  obtain ⟨hF_cont, hF_smooth, hF_iter, _, hF_lip⟩ := cutoffCompanionField_regular hI hII hαβ
  let F_cut := cutoffCompanionField n f R
  let path : (Fin n → ℝ) → C(Icc α β, Fin n → ℝ) := fun γ ↦
    ⟨fun t : Icc α β ↦ ODE.nonautFlow F_cut α β x₀ γ t,
      ContinuousOn.comp_continuous
        (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip γ)
        continuous_subtype_val fun t ↦ t.2⟩
  have hpath : ContDiff ℝ (0 + 1 : ℕ) path :=
    ODE.contDiff_nonautFlow_path (n := 0) (Ioo_subset_Icc_self hx₀_oo)
      hF_cont (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
      (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip
  let D := ↥(Ioo a b ×ˢ (univ : Set (Fin n → ℝ)))
  let L_flow : D → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun q ↦
    (ContinuousMap.evalCLM (R := ℝ) (projIcc α β hab_le q.1.1)).comp (fderiv ℝ path q.1.2)
  have hL_flow_cont : Continuous L_flow := by
    rw [continuous_iff_continuousAt]
    intro q₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hε' : 0 < ε / (2 * (n : ℝ)) :=
      div_pos hε (mul_pos two_pos (by exact_mod_cast (by omega : 0 < n)))
    have hcol_cont : ∀ j : Fin n,
        Continuous (fun q : D ↦ L_flow q (Pi.single j 1)) := by
      intro j
      have heq : (fun q : D ↦ L_flow q (Pi.single j 1)) =
          fun q : D ↦
            ((fderiv ℝ path q.1.2) (Pi.single j 1)) (projIcc α β hab_le q.1.1) := funext fun _ ↦ rfl
      rw [heq]
      have h1 : Continuous (fun q : D ↦ (fderiv ℝ path q.1.2) (Pi.single j 1)) :=
        (hpath.continuous_fderiv_apply one_ne_zero).comp
          ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)
      have h2 : Continuous (fun q : D ↦ projIcc α β hab_le q.1.1) :=
        (continuous_projIcc (h := hab_le)).comp (continuous_fst.comp continuous_subtype_val)
      exact continuous_eval.comp (h1.prodMk h2)
    choose δ hδ_pos hδ_bound using fun j : Fin n ↦
      Metric.continuousAt_iff.mp ((hcol_cont j).continuousAt (x := q₀)) (ε / (2 * (n : ℝ))) hε'
    let δ_min : ℝ := if hne : (Finset.univ : Finset (Fin n)).Nonempty then
      (Finset.univ : Finset (Fin n)).inf' hne δ else 1
    have hδ_min_pos : 0 < δ_min := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      simp only [δ_min, hne, ↓reduceDIte, Finset.lt_inf'_iff]
      intro j _
      exact hδ_pos j
    refine ⟨δ_min, hδ_min_pos, fun q hq ↦ ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans_lt
      (half_lt_self hε)
    have hv_expand : v = ∑ j : Fin n, v j • Pi.single j 1 := by
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hdiff_apply : (L_flow q - L_flow q₀) v =
        ∑ j : Fin n, v j • (L_flow q (Pi.single j 1) - L_flow q₀ (Pi.single j 1)) := by
      conv_lhs => rw [hv_expand]
      simp [map_sum, map_smul, sub_eq_add_neg, Finset.sum_add_distrib, smul_add]
    rw [hdiff_apply]
    have hsum_le : ‖∑ j : Fin n, v j • (L_flow q (Pi.single j 1) - L_flow q₀ (Pi.single j 1))‖ ≤
        ∑ j : Fin n, ‖v‖ * (ε / (2 * (n : ℝ))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hq_j : dist q q₀ < δ j :=
        hq.trans_le (by
          simp only [δ_min, hne, ↓reduceDIte]
          exact Finset.inf'_le δ (Finset.mem_univ j))
      have hj_lt : ‖L_flow q (Pi.single j 1) - L_flow q₀ (Pi.single j 1)‖ ≤
          ε / (2 * (n : ℝ)) := by
        simpa only [dist_eq_norm] using (hδ_bound j hq_j).le
      have hvi_le : |v j| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
      exact mul_le_mul hvi_le hj_lt (norm_nonneg _) (norm_nonneg v)
    have hsum_eq : (∑ _ : Fin n, ‖v‖ * (ε / (2 * (n : ℝ)))) = (ε / 2) * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
    exact hsum_le.trans_eq hsum_eq
  have hslice_γ : Tendsto (fun γ : Fin n → ℝ ↦ (x₀, γ)) (𝓝 γ₀) (𝓝 (x₀, γ₀)) :=
    tendsto_const_nhds.prodMk_nhds continuous_id.continuousAt
  have hev_γ₀ : ∀ᶠ γ' : Fin n → ℝ in 𝓝 γ₀,
      x₀ ∈ Ioo α β ∧
        ∀ t ∈ Icc α β,
          jetVec n (ivpSol n f a b x₀ γ') t = ODE.nonautFlow F_cut α β x₀ γ' t :=
    hslice_γ.eventually hev
  have hq_snd : Tendsto (fun q : D ↦ q.1.2)
      (𝓝 ⟨(s₀, γ₀), ⟨hs₀, mem_univ _⟩⟩) (𝓝 γ₀) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hev_curry := hq_snd.eventually hev_γ₀.eventually_nhds
  have hev_eq : (fun q : D ↦ fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') q.1.1) q.1.2) =ᶠ[
      𝓝 ⟨(s₀, γ₀), ⟨hs₀, mem_univ _⟩⟩] L_flow := by
    have hs_nhds : ∀ᶠ q : D in 𝓝 ⟨(s₀, γ₀), ⟨hs₀, mem_univ _⟩⟩, q.1.1 ∈ Icc α β :=
      ((continuous_fst.comp continuous_subtype_val).continuousAt).eventually
        (Icc_mem_nhds hs₀_oo.1 hs₀_oo.2)
    filter_upwards [hs_nhds, hev_curry] with q hq1 hq2
    have hfun_ev : (fun γ' : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ') q.1.1) =ᶠ[𝓝 q.1.2]
        fun γ' : Fin n → ℝ ↦ ODE.nonautFlow F_cut α β x₀ γ' (projIcc α β hab_le q.1.1) := by
      filter_upwards [hq2] with γ' hγ'
      rw [hγ'.2 q.1.1 hq1, projIcc_of_mem hab_le hq1]
    rw [hfun_ev.fderiv_eq]
    have hdiff_path : DifferentiableAt ℝ path q.1.2 := hpath.differentiable one_ne_zero q.1.2
    let evCLM : C(Icc α β, Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
      ContinuousMap.evalCLM (R := ℝ) (projIcc α β hab_le q.1.1)
    have hcomp_eq : (fun γ' : Fin n → ℝ ↦
        ODE.nonautFlow F_cut α β x₀ γ' (projIcc α β hab_le q.1.1)) = evCLM ∘ path := rfl
    rw [hcomp_eq, (evCLM.hasFDerivAt.comp q.1.2 hdiff_path.hasFDerivAt).fderiv]
  exact hL_flow_cont.continuousAt.congr_of_eventuallyEq hev_eq

/-- Joint `C^1` smoothness and total Fréchet derivative of
`(s, γ) ↦ jetVec n (ivpSol n f a b x₀ γ) s` on `Ioo a b ×ˢ univ`. -/
theorem contDiffAt_jetVec_ivpSol_joint {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) (γ₀ : Fin n → ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ jetVec n (ivpSol n f a b x₀ p.2) p.1) (s₀, γ₀) ∧
    HasFDerivAt (fun p : ℝ × (Fin n → ℝ) ↦ jetVec n (ivpSol n f a b x₀ p.2) p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ
          (companionField n f s₀ (jetVec n (ivpSol n f a b x₀ γ₀) s₀))).coprod
        (fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') s₀) γ₀)) (s₀, γ₀) := by
  let Lx : ℝ × (Fin n → ℝ) → ℝ →L[ℝ] (Fin n → ℝ) := fun p ↦
    ContinuousLinearMap.toSpanSingleton ℝ
      (companionField n f p.1 (jetVec n (ivpSol n f a b x₀ p.2) p.1))
  let Ly : ℝ × (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun p ↦
    fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') p.1) p.2
  have hjet_cont := continuousOn_jetVec_ivpSol hn hI hII hIII hx₀
  have hcomp_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦
      companionField n f p.1 (jetVec n (ivpSol n f a b x₀ p.2) p.1)) (Ioo a b ×ˢ univ) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp only [companionField_apply]
    split_ifs with hlt
    · exact (continuous_apply ⟨(i : ℕ) + 1, hlt⟩).comp_continuousOn hjet_cont
    · exact hI.comp (continuousOn_fst.prodMk hjet_cont) fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hLx_cont : ContinuousOn Lx (Ioo a b ×ˢ univ) :=
    isBoundedLinearMap_toSpanSingleton.continuous.comp_continuousOn hcomp_cont
  have hLy_cont : ContinuousOn Ly (Ioo a b ×ˢ univ) :=
    continuousOn_fderiv_jetVec_ivpSol hn hI hII hIII hx₀
  have hx_fderiv : ∀ p ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ)),
      HasFDerivAt (fun s : ℝ ↦ jetVec n (ivpSol n f a b x₀ p.2) s) (Lx p) p.1 := fun p hp ↦
    (hasDerivAt_jetVec_of_isNthOrderODESol (isNthOrderODESol_ivpSol hIII hx₀ p.2) hp.1).hasFDerivAt
  have hy_fderiv : ∀ p ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ)),
      HasFDerivAt (fun γ' : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ') p.1) (Ly p) p.2 :=
    fun p hp ↦
      ((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hp.1 p.2).differentiableAt
        one_ne_zero).hasFDerivAt
  have htot : ∀ p ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ)),
      HasFDerivAt (fun q : ℝ × (Fin n → ℝ) ↦ jetVec n (ivpSol n f a b x₀ q.2) q.1)
        ((Lx p).coprod (Ly p)) p := fun p hp ↦
    hasFDerivAt_of_continuous_partials isOpen_Ioo isOpen_univ hx_fderiv hy_fderiv hLx_cont hp
  have hL_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ (Lx p).coprod (Ly p))
      (Ioo a b ×ˢ univ) :=
    (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp_continuousOn
      (hLx_cont.prodMk hLy_cont)
  refine ⟨contDiffAt_one_iff.mpr ⟨fun p ↦ (Lx p).coprod (Ly p), Ioo a b ×ˢ univ,
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs₀, mem_univ _⟩, hL_cont, htot⟩,
    htot (s₀, γ₀) ⟨hs₀, mem_univ _⟩⟩

/-- Every `r`-th component (`0 ≤ r ≤ n - 1`) of the directional derivative
`D_γ(jetVec n (ivpSol n f a b x₀ ·) x) c (e_j)` equals
`iteratedDeriv r (alphaSol n f a b x₀ c j) x`. -/
theorem fderiv_jetVec_ivpSol_single {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    {x : ℝ} (hx : x ∈ Ioo a b) (c : Fin n → ℝ) (j r : Fin n) :
    (fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c (Pi.single j 1)) r =
      iteratedDeriv (r : ℕ) (alphaSol n f a b x₀ c j) x := by
  let Φ : ℝ → Fin n → ℝ := fun t ↦
    fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) t) c (Pi.single j 1)
  have hΦ_cont : ContinuousOn Φ (Ioo a b) :=
    ((continuousOn_fderiv_jetVec_ivpSol hn hI hII hIII hx₀).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, mem_univ _⟩).clm_apply
      continuousOn_const
  suffices hrec : ∀ (m : ℕ) (hm : m < n) (t : ℝ), t ∈ Ioo a b →
      Φ t ⟨m, hm⟩ = iteratedDeriv m (alphaSol n f a b x₀ c j) t from
    hrec (r : ℕ) r.isLt x hx
  intro m
  induction m with
  | zero =>
    intro hm t ht
    have hd0 := (peano_part_a hn hI hII hIII hx₀ c j).1 t ht
    have hcd := contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ ht c
    have hfd' : HasFDerivAt (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) t)
        (fderiv ℝ (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) t) c)
        (Function.update c j (c j)) := by
      simpa only [Function.update_eq_self] using (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update c j s) (Pi.single j 1) (c j) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ c + (s - c j) • Pi.single j 1) (Pi.single j 1) (c j) := by
        simpa using (((hasDerivAt_id' (c j)).sub_const (c j)).smul_const
          (Pi.single j (1 : ℝ))).const_add c
      have heq_u : (fun s : ℝ ↦ c + (s - c j) • Pi.single j 1) =
          fun s : ℝ ↦ Function.update c j s := by
        ext s i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Function.update_apply, smul_eq_mul]
        split_ifs with h <;> simp [h]
      rwa [heq_u] at hlin
    have hd_Φ0 : HasDerivAt (fun s : ℝ ↦ ivpSol n f a b x₀ (Function.update c j s) t)
        (Φ t ⟨0, hm⟩) (c j) := by
      have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        ⟨0, hm⟩).hasFDerivAt.comp_hasDerivAt (c j) (hfd'.comp_hasDerivAt (c j) hupd)
      simpa only [Φ, Function.comp_def, ContinuousLinearMap.proj_apply, jetVec_apply,
        Fin.val_zero, iteratedDeriv_zero] using hd
    rw [iteratedDeriv_zero]
    exact hd_Φ0.unique hd0
  | succ m ih =>
    intro hm t ht
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hΦ_m_eq : EqOn (fun s ↦ Φ s ⟨m, hm'⟩) (iteratedDeriv m (alphaSol n f a b x₀ c j))
        (Ioo a b) := fun s hs ↦ ih hm' s hs
    have h_int_rel : ∀ s ∈ Ioo a b,
        Φ s ⟨m, hm'⟩ = Φ t ⟨m, hm'⟩ + ∫ τ in t..s, Φ τ ⟨m + 1, hm⟩ := by
      intro s hs
      let ray : ℝ → Fin n → ℝ := fun h ↦ c + h • Pi.single j 1
      have hray_deriv : ∀ h : ℝ, HasDerivAt ray (Pi.single j 1) h := fun h ↦ by
        simpa [ray] using ((hasDerivAt_id' h).smul_const (Pi.single j (1 : ℝ))).const_add c
      let G : ℝ → ℝ → ℝ := fun h τ ↦
        jetVec n (ivpSol n f a b x₀ (ray h)) τ ⟨m + 1, hm⟩
      let G' : ℝ → ℝ → ℝ := fun h τ ↦
        (fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) τ) (ray h) (Pi.single j 1)) ⟨m + 1, hm⟩
      have hG_deriv : ∀ h : ℝ, ∀ τ ∈ Ioo a b, HasDerivAt (fun h' ↦ G h' τ) (G' h τ) h := by
        intro h τ hτ
        have hd := ((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hτ (ray h)).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt h (hray_deriv h)
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨m + 1, hm⟩).hasFDerivAt.comp_hasDerivAt h hd
      have hG'_cont_Ioo : ContinuousOn (uncurry G') (univ ×ˢ Ioo a b) := by
        have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.2, ray q.1)) :=
          continuous_snd.prodMk (continuous_const.add (continuous_fst.smul continuous_const))
        have hclm := (continuousOn_fderiv_jetVec_ivpSol hn hI hII hIII hx₀).comp
          hmap.continuousOn fun q (hq : q ∈ (univ : Set ℝ) ×ˢ Ioo a b) ↦ ⟨hq.2, mem_univ _⟩
        exact (continuous_apply ⟨m + 1, hm⟩).comp_continuousOn (hclm.clm_apply continuousOn_const)
      have huIcc_sub : uIcc t s ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset ht hs
      have hc_G : ∀ h : ℝ, ContinuousOn (G h) (Ioo a b) := fun h ↦
        (continuous_apply (⟨m + 1, hm⟩ : Fin n)).comp_continuousOn
          ((continuousOn_jetVec_ivpSol hn hI hII hIII hx₀).comp
            (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        isCompact_uIcc).exists_bound_of_continuousOn
        (hG'_cont_Ioo.mono (Set.prod_mono (subset_univ _) huIcc_sub))
      have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (F := G) (F' := G') (x₀ := (0 : ℝ)) (a := t) (b := s)
        (s := Ioo (-1 : ℝ) 1) (bound := fun _ ↦ max M 0)
        (Ioo_mem_nhds (by norm_num) (by norm_num))
        (Filter.Eventually.of_forall fun h ↦
          (((hc_G h).mono (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable
            measurableSet_uIoc))
        (((hc_G 0).mono huIcc_sub).intervalIntegrable)
        (by
          have hc_G'0 : ContinuousOn (G' 0) (Ioo a b) :=
            hG'_cont_Ioo.comp (continuous_const.prodMk continuous_id).continuousOn
              fun τ hτ ↦ ⟨mem_univ _, hτ⟩
          exact ((hc_G'0.mono (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable
            measurableSet_uIoc))
        (Filter.Eventually.of_forall fun τ hτ h hh ↦
          (hM (h, τ) ⟨Ioo_subset_Icc_self hh, uIoc_subset_uIcc hτ⟩).trans (le_max_left _ _))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun τ hτ h _ ↦ hG_deriv h τ (huIcc_sub (uIoc_subset_uIcc hτ)))
      have h_ftc : ∀ h : ℝ,
          jetVec n (ivpSol n f a b x₀ (ray h)) s ⟨m, hm'⟩ =
            jetVec n (ivpSol n f a b x₀ (ray h)) t ⟨m, hm'⟩ + ∫ τ in t..s, G h τ := by
        intro h
        have hsol := isNthOrderODESol_ivpSol hIII hx₀ (ray h)
        have hderiv_G : ∀ τ ∈ uIcc t s,
            HasDerivAt (fun τ' ↦ jetVec n (ivpSol n f a b x₀ (ray h)) τ' ⟨m, hm'⟩) (G h τ) τ := by
          intro τ hτ
          have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            ⟨m, hm'⟩).hasFDerivAt.comp_hasDerivAt τ
            (hasDerivAt_jetVec_of_isNthOrderODESol hsol (huIcc_sub hτ))
          simpa only [G, Function.comp_def, ContinuousLinearMap.proj_apply, jetVec_apply,
            companionField_apply, hm, ↓reduceDIte] using hd
        have hsub_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G
          (((hc_G h).mono huIcc_sub).intervalIntegrable)
        linarith
      have hd_lhs : HasDerivAt (fun h : ℝ ↦ jetVec n (ivpSol n f a b x₀ (ray h)) s ⟨m, hm'⟩)
          (Φ s ⟨m, hm'⟩) 0 := by
        have hd := ((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hs (ray 0)).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (hray_deriv 0)
        have hray0 : ray 0 = c := by simp [ray]
        rw [hray0] at hd
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨m, hm'⟩).hasFDerivAt.comp_hasDerivAt 0 hd
      have hd_t : HasDerivAt (fun h : ℝ ↦ jetVec n (ivpSol n f a b x₀ (ray h)) t ⟨m, hm'⟩)
          (Φ t ⟨m, hm'⟩) 0 := by
        have hd := ((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ ht (ray 0)).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (hray_deriv 0)
        have hray0 : ray 0 = c := by simp [ray]
        rw [hray0] at hd
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨m, hm'⟩).hasFDerivAt.comp_hasDerivAt 0 hd
      have hd_rhs := hd_t.add hint_deriv.2
      have hfun_eq : (fun h : ℝ ↦ jetVec n (ivpSol n f a b x₀ (ray h)) s ⟨m, hm'⟩) =
          fun h : ℝ ↦ jetVec n (ivpSol n f a b x₀ (ray h)) t ⟨m, hm'⟩ + ∫ τ in t..s, G h τ :=
        funext h_ftc
      rw [hfun_eq] at hd_lhs
      have huniq := hd_lhs.unique hd_rhs
      have hG'0 : G' 0 = fun τ ↦ Φ τ ⟨m + 1, hm⟩ := by
        ext τ
        simp [G', Φ, ray]
      rwa [hG'0] at huniq
    have hcont_m1 : ContinuousOn (fun τ : ℝ ↦ Φ τ ⟨m + 1, hm⟩) (Ioo a b) :=
      (continuous_apply (⟨m + 1, hm⟩ : Fin n)).comp_continuousOn hΦ_cont
    have hftc_Φ : HasDerivAt (fun s ↦ Φ t ⟨m, hm'⟩ + ∫ τ in t..s, Φ τ ⟨m + 1, hm⟩)
        (Φ t ⟨m + 1, hm⟩) t := by
      have hs_ftc := intervalIntegral.integral_hasStrictDerivAt_right
        ((hcont_m1.mono (ordConnected_Ioo.uIcc_subset ht ht)).intervalIntegrable)
        (hcont_m1.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hcont_m1.continuousAt (Ioo_mem_nhds ht.1 ht.2))
      exact hs_ftc.hasDerivAt.const_add _
    have hcongr_Φ : (fun s ↦ Φ t ⟨m, hm'⟩ + ∫ τ in t..s, Φ τ ⟨m + 1, hm⟩) =ᶠ[𝓝 t]
        iteratedDeriv m (alphaSol n f a b x₀ c j) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h1 := hΦ_m_eq hs
      dsimp only at h1
      rw [← h_int_rel s hs, h1]
    have hd_iter : HasDerivAt (iteratedDeriv m (alphaSol n f a b x₀ c j)) (Φ t ⟨m + 1, hm⟩) t :=
      hftc_Φ.congr_of_eventuallyEq hcongr_Φ.symm
    rw [iteratedDeriv_succ, hd_iter.deriv]

end JointJetSmoothness

end Papers.arxiv_2209_08164
