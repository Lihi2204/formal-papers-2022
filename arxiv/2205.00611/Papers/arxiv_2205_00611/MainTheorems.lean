module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", arXiv:2205.00611,
   https://arxiv.org/abs/2205.00611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00611.BoundedDepth
public import Papers.arxiv_2205_00611.UnboundedDepth

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Theorems (Theorems 1 and 2) and Non-Vacuity Witnesses

Formalizes the headline introduction theorems of Deepanshu Kush and Shubhangi Saraf,
*Improved Low-Depth Set-Multilinear Circuit Lower Bounds* (`arXiv:2205.00611`):

* **Theorem 1 (`thm-intro:main-bd-depth`, `main.tex:109-112`)**: for all sufficiently large `n`
  (setting `N = n ^ 2`, `d = n`) and all `Δ ≥ 1` (in particular all `1 ≤ Δ ≤ log N / log log N`),
  the explicit degree-`n` set-multilinear polynomial `paddedNwPoly K n hn` over `N = n ^ 2`
  variables requires size at least `N ^ ((1 / 240) * (d ^ (1 / Δ) / Δ))` for any semantically
  set-multilinear formula of product-depth at most `Δ`.
* **Theorem 2 (`thm-intro:main-gen-depth`, `main.tex:130-133`)**: for all sufficiently large `n`
  (setting `N = n ^ 2`, `d = n`), any semantically set-multilinear formula computing
  `paddedNwPoly K n hn` has size at least `N ^ ((1 / 1920) * log₂ N)`.
* **Non-vacuity witnesses**: explicit syntactically (and semantically) set-multilinear formulas of
  product-depth `≤ 1` computing `nwPolyFin` and `paddedNwPoly`, establishing joint satisfiability
  of all lower-bound hypotheses on non-degenerate intended-domain objects.
-/

public section

namespace Papers.arxiv_2205_00611

open Cslib.Circuits Cslib.Circuits.Arithmetic Function MvPolynomial

section PaddedReduction

variable {K : Type*} [Field K]

/-- Restrict a syntactically set-multilinear formula on `Fin n × Fin n` to `Fin n' × Fin n'`
(`n' = 2 ^ k ≤ n`) by setting variables `(j, 0)` with `j ≥ n'` to `1` and all other unused
variables to `0`, preserving set-multilinearity on the first `n'` blocks without increasing
`nodeCount`, `leafSize`, or `productDepth`. -/
private theorem restrict_padded_formula {n k : ℕ} (hk : 1 ≤ k) (hle : 2 ^ k ≤ n)
    (e : Fin (n * n) ≃ Fin n × Fin n) {F : SPFormula K (n * n)}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hFP : MvPolynomial.rename e F.polynomial = paddedNwPoly K n (by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
      omega))
    (hk_eq : k = Nat.log 2 n) :
    ∃ G : SPFormula K (2 ^ k * 2 ^ k),
      G.IsSetMultilinear (fun v => (finProdFinEquiv.symm v).1) Finset.univ ∧
      G.nodeCount ≤ F.nodeCount ∧
      G.leafSize ≤ F.leafSize ∧
      G.productDepth ≤ F.productDepth ∧
      MvPolynomial.rename finProdFinEquiv.symm G.polynomial = nwPolyFin K hk le_rfl := by
  classical
  let ρ : Fin (n * n) → SPFormula K (2 ^ k * 2 ^ k) := fun v =>
    let p := e v
    if hj : (p.1 : ℕ) < 2 ^ k then
      if hi : (p.2 : ℕ) < 2 ^ k then
        .input (finProdFinEquiv (⟨p.1.1, hj⟩, ⟨p.2.1, hi⟩))
      else SPFormula.zero
    else
      if p.2.1 = 0 then SPFormula.const 1 else SPFormula.zero
  -- Map a block subset `S : Finset (Fin n)` to its restriction in `Fin (2 ^ k)`.
  let restrictSet : Finset (Fin n) → Finset (Fin (2 ^ k)) := fun S =>
    Finset.univ.filter fun j : Fin (2 ^ k) => Fin.castLE hle j ∈ S
  have hρ_node : ∀ v, (ρ v).nodeCount = 1 := fun v => by
    dsimp [ρ]; split_ifs <;> simp
  have hρ_leaf : ∀ v, (ρ v).leafSize ≤ 1 := fun v => by
    dsimp [ρ]; split_ifs <;> simp [SPFormula.zero, Formula.leafSize_gate, Formula.leafSize_input]
  have hρ_depth : ∀ v, (ρ v).productDepth = 0 := fun v => by
    dsimp [ρ]; split_ifs <;> simp
  have hbind_node : ∀ H : SPFormula K (n * n), (H.bind ρ).nodeCount = H.nodeCount := by
    intro H
    induction H with
    | input v => simpa [Formula.bind] using hρ_node v
    | gate op args ih =>
      simp only [Formula.bind, Formula.nodeCount_gate, ih]
  have hbind_depth : ∀ H : SPFormula K (n * n),
      SPFormula.productDepth (H.bind ρ) = H.productDepth := by
    intro H
    induction H with
    | input v => simpa [Formula.bind, SPFormula.productDepth] using hρ_depth v
    | gate op args ih =>
      rw [Formula.bind]
      simp only [SPFormula.productDepth, Formula.depthWith] at ih ⊢
      simp only [ih]
  have hbind_sm : ∀ {H : SPFormula K (n * n)} {S : Finset (Fin n)},
      H.IsSetMultilinear (fun v => (e v).1) S →
      SPFormula.IsSetMultilinear (fun v => (finProdFinEquiv.symm v).1) (H.bind ρ)
        (restrictSet S) := by
    intro H S hH
    induction hH with
    | input v =>
      change (ρ v).IsSetMultilinear (fun w => (finProdFinEquiv.symm w).1) (restrictSet {(e v).1})
      dsimp [ρ]
      split_ifs with hj hi
      · refine SPFormula.isSetMultilinear_input_iff.mpr ?_
        ext j
        simp only [restrictSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Equiv.symm_apply_apply, Fin.ext_iff, Fin.val_castLE]
      · exact SPFormula.isSetMultilinear_zero _
      · refine SPFormula.isSetMultilinear_const_iff.mpr ?_
        ext j
        simp only [restrictSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, Fin.ext_iff, Fin.val_castLE]
        omega
      · exact SPFormula.isSetMultilinear_zero _
    | const a =>
      have hconst : (SPFormula.const a : SPFormula K (n * n)).bind ρ = SPFormula.const a := by
        simp only [SPFormula.const, Formula.bind]
        congr 1
        exact Subsingleton.elim _ _
      rw [hconst]
      have hemp : restrictSet ∅ = ∅ := by ext j; simp [restrictSet]
      rw [hemp]
      exact .const a
    | add c G S' _ ih =>
      exact .add c (fun j => (G j).bind ρ) (restrictSet S') ih
    | mul G T hT _ ih =>
      have hdisj' : Pairwise (Disjoint on fun j => restrictSet (T j)) := by
        intro a b hne
        change Disjoint (restrictSet (T a)) (restrictSet (T b))
        rw [Finset.disjoint_left]
        intro j hja hjb
        exact Finset.disjoint_left.mp (hT hne) (Finset.mem_filter.mp hja).2
          (Finset.mem_filter.mp hjb).2
      have hU' : restrictSet (Finset.univ.biUnion T) =
          Finset.univ.biUnion fun j => restrictSet (T j) := by
        ext j
        simp [restrictSet]
      rw [hU']
      exact .mul (fun j => (G j).bind ρ) (fun j => restrictSet (T j)) hdisj' ih
  refine ⟨F.bind ρ, ?_, (hbind_node F).le, Formula.leafSize_bind_le hρ_leaf F,
    (hbind_depth F).le, ?_⟩
  · have huniv : restrictSet Finset.univ = Finset.univ := by ext j; simp [restrictSet]
    simpa [huniv] using hbind_sm hF
  · -- Compute `rename finProdFinEquiv.symm (F.bind ρ).polynomial = nwPolyFin K hk le_rfl`.
    let evalMap : Fin n × Fin n → MvPolynomial (Fin (2 ^ k) × Fin (2 ^ k)) K := fun p =>
      if hj : (p.1 : ℕ) < 2 ^ k then
        if hi : (p.2 : ℕ) < 2 ^ k then
          MvPolynomial.X (⟨p.1.1, hj⟩, ⟨p.2.1, hi⟩)
        else 0
      else if p.2.1 = 0 then 1 else 0
    have hpoly_bind :
        MvPolynomial.rename finProdFinEquiv.symm (SPFormula.polynomial (F.bind ρ)) =
          MvPolynomial.aeval evalMap (MvPolynomial.rename e F.polynomial) := by
      have h1 : ∀ H : SPFormula K (n * n),
          SPFormula.polynomial (H.bind ρ) =
            MvPolynomial.aeval (fun v => (ρ v).polynomial) H.polynomial := by
        intro H
        induction H with
        | input v => simp [Formula.bind]
        | gate op args ih =>
          cases op with
          | const a =>
            have hc : Formula.gate (SigmaPiOp.const a) args = SPFormula.const a := by
              simp only [SPFormula.const]
              congr 1
              exact Subsingleton.elim _ _
            have hcb : (Formula.gate (SigmaPiOp.const a) args).bind ρ = SPFormula.const a := by
              simp only [SPFormula.const, Formula.bind]
              congr 1
              exact Subsingleton.elim _ _
            rw [hcb, hc, SPFormula.polynomial_const, SPFormula.polynomial_const,
              MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          | add m c =>
            change SPFormula.polynomial (SPFormula.add c fun j => (args j).bind ρ) =
              MvPolynomial.aeval (fun v => (ρ v).polynomial)
                (SPFormula.polynomial (SPFormula.add c args))
            simp only [SPFormula.polynomial_add, map_sum, map_mul, MvPolynomial.aeval_C,
              MvPolynomial.algebraMap_eq]
            refine Finset.sum_congr rfl fun j _ => by rw [ih j]
          | mul m =>
            change SPFormula.polynomial (SPFormula.mul fun j => (args j).bind ρ) =
              MvPolynomial.aeval (fun v => (ρ v).polynomial)
                (SPFormula.polynomial (SPFormula.mul args))
            simp only [SPFormula.polynomial_mul, map_prod]
            refine Finset.prod_congr rfl fun j _ => ih j
      rw [h1 F, MvPolynomial.aeval_rename]
      change ((MvPolynomial.rename finProdFinEquiv.symm).comp
        (MvPolynomial.aeval fun v => (ρ v).polynomial)) F.polynomial =
        (MvPolynomial.aeval (evalMap ∘ e)) F.polynomial
      congr 1
      refine MvPolynomial.algHom_ext fun v => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Function.comp_apply, ρ, evalMap]
      split_ifs <;> simp
    rw [hpoly_bind, hFP]
    refine aeval_paddedNwPoly_restrict hk hle hk_eq _ evalMap ?_ ?_
    · intro p
      simp only [evalMap, Fin.val_castLE, p.1.2, p.2.2, dite_true, Fin.eta]
    · intro j hj
      have hnot : ¬ j.val < 2 ^ k := by omega
      simp [evalMap, hnot]

end PaddedReduction

/-! ### Theorems 1 and 2 (`thm-intro:main-bd-depth`, `thm-intro:main-gen-depth`) -/

section MainIntroTheorems

variable {K : Type*} [Field K]

/-- **Theorem 1 (`thm-intro:main-bd-depth`, `main.tex:109-112`)**:
there exists an absolute threshold `N₀` such that for all `n ≥ N₀` (setting `N = n ^ 2`, `d = n`)
and all `Δ ≥ 1` (in particular all `1 ≤ Δ ≤ log N / log log N`), the explicit degree-`n`
set-multilinear polynomial `P_N = paddedNwPoly K n hn` over `N = n ^ 2` variables (partitioned into
`n` blocks of size `n`) requires size at least `N ^ ((1 / 240) * (d ^ (1 / Δ) / Δ))` for every
semantically (or syntactically) set-multilinear formula of product-depth at most `Δ`. -/
theorem thm_intro_main_bd_depth :
    ∃ (N₀ : ℕ) (hN₀ : 2 ≤ N₀), ∀ (n Δ : ℕ) (hn : N₀ ≤ n), 1 ≤ Δ →
      ∀ (e : Fin (n * n) ≃ Fin n × Fin n) (F : SPFormula K (n * n)),
        IsSemSetMultilinear (fun v => (e v).1) F →
        F.productDepth ≤ Δ →
        MvPolynomial.rename e F.polynomial = paddedNwPoly K n (hN₀.trans hn) →
        ((n * n : ℕ) : ℝ) ^ ((1 / 240 : ℝ) * ((n : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ))) ≤
          (F.nodeCount : ℝ) := by
  obtain ⟨D₀, hD₀⟩ := thm_main_bd_depth (K := K)
  let M₀ : ℕ := max (max (2 * D₀) (2 ^ 242)) 16
  refine ⟨M₀, by omega, fun n Δ hn hΔ e F hsem hFΔ hFP => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  set k := Nat.log 2 n
  have hk : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn2)
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt2 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  set n' : ℕ := 2 ^ k
  have hn'_gt : (n : ℝ) / 2 < (n' : ℝ) := by
    have : n < 2 * n' := by simpa [n', pow_succ, mul_comm] using hlt2
    have hR : (n : ℝ) < 2 * (n' : ℝ) := by exact_mod_cast this
    linarith
  have hn'_ge_D₀ : D₀ ≤ n' := by
    have : n < 2 * n' := by simpa [n', pow_succ, mul_comm] using hlt2
    omega
  have hn'_ge_241 : 2 ^ 241 ≤ n' := by
    have : n < 2 * n' := by simpa [n', pow_succ, mul_comm] using hlt2
    have : 2 ^ 242 ≤ n := by omega
    omega
  -- Normalize `F` to syntactic set-multilinearity, then restrict to `nwPolyFin K hk le_rfl`.
  have hFsm : MvPolynomial.IsSetMultilinear (fun v => (e v).1) Finset.univ F.polynomial := by
    have hpad := isSetMultilinear_paddedNwPoly (K := K) n hn2
    rw [← hFP] at hpad
    intro m hm
    have hm' : Finsupp.mapDomain e m ∈ (MvPolynomial.rename e F.polynomial).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain e e.injective]
      exact MvPolynomial.mem_support_iff.mp hm
    obtain ⟨x, hx⟩ := hpad _ hm'
    refine ⟨blockChoiceCongr (blk := Prod.fst) (blk' := fun v => (e v).1) e.symm
      (fun _ => by simp) Finset.univ x, ?_⟩
    rw [blockMonomial_blockChoiceCongr, hx, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self,
      Finsupp.mapDomain_id]
  obtain ⟨F', hF'sm, hF'poly, hF'node, -, hF'Δ⟩ :=
    exists_isSetMultilinear_of_isSemSetMultilinear hsem hFsm
  obtain ⟨G, hGsm, hGnode, -, hGΔ, hGpoly⟩ :=
    restrict_padded_formula hk hle e hF'sm (by rw [hF'poly, hFP]) rfl
  have hGnode_le : (G.nodeCount : ℝ) ≤ (F.nodeCount : ℝ) := by
    exact_mod_cast hGnode.trans hF'node
  have hGsem : IsSemSetMultilinear (fun v => (finProdFinEquiv.symm v).1) G :=
    isSemSetMultilinear_of_isSetMultilinear hGsm
  have hn'_ge4 : 4 ≤ n' := le_trans (by norm_num) hn'_ge_241
  have hn'_pos : (0 : ℝ) < n' := by exact_mod_cast (by omega : 0 < n')
  have hn'_gt1 : (1 : ℝ) < n' := by exact_mod_cast (by omega : 1 < n')
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hnn_le : ((n * n : ℕ) : ℝ) ≤ (n' : ℝ) ^ (3 : ℝ) := by
    have h1 : (n : ℝ) ≤ 2 * (n' : ℝ) := by linarith
    have h4 : (4 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge4
    have hpow3 : (n' : ℝ) ^ (3 : ℝ) = (n' : ℝ) * n' * n' := by norm_cast; ring
    rw [Nat.cast_mul, hpow3]
    nlinarith
  have hn_rpow_le : (n : ℝ) ^ (1 / (Δ : ℝ)) ≤ 2 * (n' : ℝ) ^ (1 / (Δ : ℝ)) := by
    have h1 : (n : ℝ) ≤ 2 * (n' : ℝ) := by linarith
    calc (n : ℝ) ^ (1 / (Δ : ℝ))
        ≤ (2 * (n' : ℝ)) ^ (1 / (Δ : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) h1 (by positivity)
      _ = (2 : ℝ) ^ (1 / (Δ : ℝ)) * (n' : ℝ) ^ (1 / (Δ : ℝ)) :=
          Real.mul_rpow zero_le_two hn'_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (n' : ℝ) ^ (1 / (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two
              (div_le_one_of_le₀ (show (1 : ℝ) ≤ Δ by exact_mod_cast hΔ) hΔpos.le))
            (by positivity)
      _ = 2 * (n' : ℝ) ^ (1 / (Δ : ℝ)) := by rw [Real.rpow_one]
  have hbase_step :
      ((n * n : ℕ) : ℝ) ^ ((1 / 240 : ℝ) * ((n : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ))) ≤
        (n' : ℝ) ^ ((1 / 40 : ℝ) * ((n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ))) := by
    calc ((n * n : ℕ) : ℝ) ^ ((1 / 240 : ℝ) * ((n : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)))
        ≤ ((n' : ℝ) ^ (3 : ℝ)) ^ ((1 / 240 : ℝ) * ((n : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ))) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hnn_le (by positivity)
      _ = (n' : ℝ) ^ ((3 : ℝ) * ((1 / 240 : ℝ) * ((n : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)))) := by
          rw [← Real.rpow_mul hn'_pos.le]
      _ ≤ (n' : ℝ) ^ ((1 / 40 : ℝ) * ((n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le hn'_gt1.le ?_
          have hdiv : (n : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ) ≤
              2 * ((n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hn_rpow_le hΔpos.le
          linarith
  by_cases hΔ_small : (Δ : ℝ) ≤ Real.log n' / Real.log (Real.log n')
  · -- Regime 1: bounded depth `Δ ≤ log n' / log log n'`, apply Theorem 4 (`thm_main_bd_depth`).
    have hbd := hD₀ hk le_rfl hn'_ge_D₀ hΔ hΔ_small finProdFinEquiv.symm G hGsem
      (hGΔ.trans (hF'Δ.trans hFΔ)) hGpoly
    refine hbase_step.trans (le_trans ?_ (hbd.trans hGnode_le))
    refine Real.rpow_le_rpow_of_exponent_le hn'_gt1.le ?_
    have hnn : 0 ≤ (n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ) := by positivity
    have : (1 / 40 : ℝ) * ((n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)) ≤
        (1 / 24 : ℝ) * ((n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)) := by nlinarith
    linarith [show (n' : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)) =
      (1 / 24 : ℝ) * ((n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)) by ring]
  · -- Regime 2: large depth `Δ > log n' / log log n'`, apply Theorem 7 (`thm_main_gen_depth`).
    push Not at hΔ_small
    have hgen := (thm_main_gen_depth hk le_rfl hn'_ge_241 finProdFinEquiv.symm hGsem hGpoly).2
    refine hbase_step.trans (le_trans ?_ (hgen.trans hGnode_le))
    refine Real.rpow_le_rpow_of_exponent_le hn'_gt1.le ?_
    -- Show `3 * ((n') ^ (1 / Δ) / Δ) ≤ log₂ n'`.
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [this]
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_lt_log (Real.exp_pos _) hexp_half
      rwa [Real.log_exp] at h
    have hlog2_lt : Real.log 2 < 1 := by
      have h := Real.log_lt_log two_pos (lt_trans (by norm_num) Real.exp_one_gt_d9)
      rwa [Real.log_exp] at h
    have hlog_n'_ge : (120 : ℝ) ≤ Real.log n' := by
      have h241 : ((2 : ℝ) ^ (241 : ℕ)) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge_241
      have hlog := Real.log_le_log (by positivity) h241
      rw [Real.log_pow] at hlog
      push_cast at hlog
      nlinarith
    have hlog_n'_pos : 0 < Real.log n' := by linarith
    have hloglog_pos : 0 < Real.log (Real.log n') :=
      Real.log_pos (by linarith)
    have hlog_div_lt : Real.log n' / (Δ : ℝ) < Real.log (Real.log n') := by
      rw [div_lt_iff₀ hΔpos]
      rw [div_lt_iff₀ hloglog_pos] at hΔ_small
      linarith
    have hrpow_le_log : (n' : ℝ) ^ (1 / (Δ : ℝ)) ≤ Real.log n' := by
      rw [Real.rpow_def_of_pos hn'_pos, mul_one_div]
      calc Real.exp (Real.log n' / (Δ : ℝ))
          ≤ Real.exp (Real.log (Real.log n')) := Real.exp_le_exp.mpr hlog_div_lt.le
        _ = Real.log n' := Real.exp_log hlog_n'_pos
    have hinv_Δ : (1 : ℝ) / (Δ : ℝ) ≤ Real.log (Real.log n') / Real.log n' := by
      rw [div_le_div_iff₀ hΔpos hlog_n'_pos]
      rw [div_lt_iff₀ hloglog_pos] at hΔ_small
      linarith
    have hratio_le : (n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ) ≤ Real.log (Real.log n') := by
      calc (n' : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)
          = (n' : ℝ) ^ (1 / (Δ : ℝ)) * (1 / (Δ : ℝ)) := by ring
        _ ≤ Real.log n' * (Real.log (Real.log n') / Real.log n') :=
            mul_le_mul hrpow_le_log hinv_Δ (by positivity) hlog_n'_pos.le
        _ = Real.log (Real.log n') := by field_simp
    have hlog10_lt : Real.log 10 < 3 := by
      have hexp3 : (10 : ℝ) < Real.exp 3 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        calc (10 : ℝ) < (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
          _ < (Real.exp 1) ^ (3 : ℕ) := by gcongr
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h := Real.log_lt_log (by norm_num) hexp3
      rwa [Real.log_exp] at h
    have hloglog_le : Real.log (Real.log n') ≤ Real.log n' / 10 + 2 := by
      have hsplit : Real.log n' = (Real.log n' / 10) * 10 := by ring
      rw [hsplit, Real.log_mul (by positivity) (by norm_num)]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log n' / 10 by positivity)
      linarith
    have hlog_le_logb : Real.log n' ≤ Real.logb 2 n' := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      nlinarith
    linarith

/-- **Theorem 2 (`thm-intro:main-gen-depth`, `main.tex:130-133`)**:
for every `n ≥ 2 ^ 242` (setting `N = n ^ 2`, `d = n`), any semantically (or syntactically)
set-multilinear formula `F` over any field `K` computing the explicit degree-`n` set-multilinear
polynomial `P_N = paddedNwPoly K n hn` over `N = n ^ 2` variables has leaf size (and hence node
count) at least `N ^ ((1 / 1920) * log₂ N)`. -/
theorem thm_intro_main_gen_depth {n : ℕ} (hn : 2 ^ 242 ≤ n)
    (e : Fin (n * n) ≃ Fin n × Fin n) {F : SPFormula K (n * n)}
    (hsem : IsSemSetMultilinear (fun v => (e v).1) F)
    (hFP : MvPolynomial.rename e F.polynomial = paddedNwPoly K n (by omega)) :
    ((n * n : ℕ) : ℝ) ^ ((1 / 1920 : ℝ) * Real.logb 2 (n * n : ℕ)) ≤ (F.leafSize : ℝ) ∧
      ((n * n : ℕ) : ℝ) ^ ((1 / 1920 : ℝ) * Real.logb 2 (n * n : ℕ)) ≤ (F.nodeCount : ℝ) := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  set k := Nat.log 2 n
  have hk : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn2)
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt2 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  set n' : ℕ := 2 ^ k
  have hn'_gt : (n : ℝ) / 2 < (n' : ℝ) := by
    have : n < 2 * n' := by simpa [n', pow_succ, mul_comm] using hlt2
    have hR : (n : ℝ) < 2 * (n' : ℝ) := by exact_mod_cast this
    linarith
  have hn'_ge_241 : 2 ^ 241 ≤ n' := by
    have : n < 2 * n' := by simpa [n', pow_succ, mul_comm] using hlt2
    omega
  have hn'_ge4 : 4 ≤ n' := le_trans (by norm_num) hn'_ge_241
  have hn'_pos : (0 : ℝ) < n' := by exact_mod_cast (by omega : 0 < n')
  have hn'_gt1 : (1 : ℝ) < n' := by exact_mod_cast (by omega : 1 < n')
  -- Normalize `F` to syntactic set-multilinearity, then restrict to `nwPolyFin K hk le_rfl`.
  have hFsm : MvPolynomial.IsSetMultilinear (fun v => (e v).1) Finset.univ F.polynomial := by
    have hpad := isSetMultilinear_paddedNwPoly (K := K) n hn2
    rw [← hFP] at hpad
    intro m hm
    have hm' : Finsupp.mapDomain e m ∈ (MvPolynomial.rename e F.polynomial).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain e e.injective]
      exact MvPolynomial.mem_support_iff.mp hm
    obtain ⟨x, hx⟩ := hpad _ hm'
    refine ⟨blockChoiceCongr (blk := Prod.fst) (blk' := fun v => (e v).1) e.symm
      (fun _ => by simp) Finset.univ x, ?_⟩
    rw [blockMonomial_blockChoiceCongr, hx, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self,
      Finsupp.mapDomain_id]
  obtain ⟨F', hF'sm, hF'poly, hF'node, hF'leaf, -⟩ :=
    exists_isSetMultilinear_of_isSemSetMultilinear hsem hFsm
  obtain ⟨G, hGsm, hGnode, hGleaf, -, hGpoly⟩ :=
    restrict_padded_formula hk hle e hF'sm (by rw [hF'poly, hFP]) rfl
  have hGsem : IsSemSetMultilinear (fun v => (finProdFinEquiv.symm v).1) G :=
    isSemSetMultilinear_of_isSetMultilinear hGsm
  have hgen := thm_main_gen_depth hk le_rfl hn'_ge_241 finProdFinEquiv.symm hGsem hGpoly
  have hnn_le : ((n * n : ℕ) : ℝ) ≤ (n' : ℝ) ^ (3 : ℝ) := by
    have h1 : (n : ℝ) ≤ 2 * (n' : ℝ) := by linarith
    have h4 : (4 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge4
    have hpow3 : (n' : ℝ) ^ (3 : ℝ) = (n' : ℝ) * n' * n' := by norm_cast; ring
    rw [Nat.cast_mul, hpow3]
    nlinarith
  have hnn_pos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by
    have : 0 < n * n := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hlog_le : Real.logb 2 ((n * n : ℕ) : ℝ) ≤ 3 * Real.logb 2 n' := by
    calc Real.logb 2 ((n * n : ℕ) : ℝ)
        ≤ Real.logb 2 ((n' : ℝ) ^ (3 : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two hnn_pos hnn_le
      _ = 3 * Real.logb 2 n' := by
          rw [Real.logb_rpow_eq_mul_logb_of_pos hn'_pos]
  have hlogb_nonneg : 0 ≤ Real.logb 2 n' :=
    Real.logb_nonneg one_lt_two hn'_gt1.le
  have hlogb_nn_nonneg : 0 ≤ Real.logb 2 ((n * n : ℕ) : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by nlinarith : 1 ≤ n * n))
  have hbound : ((n * n : ℕ) : ℝ) ^ ((1 / 1920 : ℝ) * Real.logb 2 ((n * n : ℕ) : ℝ)) ≤
      (n' : ℝ) ^ (Real.logb 2 n' / 120) := by
    calc ((n * n : ℕ) : ℝ) ^ ((1 / 1920 : ℝ) * Real.logb 2 ((n * n : ℕ) : ℝ))
        ≤ ((n' : ℝ) ^ (3 : ℝ)) ^ ((1 / 1920 : ℝ) * Real.logb 2 ((n * n : ℕ) : ℝ)) :=
          Real.rpow_le_rpow hnn_pos.le hnn_le (by positivity)
      _ = (n' : ℝ) ^ ((3 : ℝ) * ((1 / 1920 : ℝ) * Real.logb 2 ((n * n : ℕ) : ℝ))) := by
          rw [← Real.rpow_mul hn'_pos.le]
      _ ≤ (n' : ℝ) ^ (Real.logb 2 n' / 120) := by
          refine Real.rpow_le_rpow_of_exponent_le hn'_gt1.le ?_
          linarith
  exact ⟨hbound.trans (hgen.1.trans (by exact_mod_cast hGleaf.trans hF'leaf)),
    hbound.trans (hgen.2.trans (by exact_mod_cast hGnode.trans hF'node))⟩

end MainIntroTheorems

/-! ### Unconditional Non-Vacuity Witnesses -/

section NonVacuity

variable {K : Type*}

/-- Non-vacuity witness for `nwPolyFin` (Theorems 4 and 7, Lemmas 5, 8, and 9): for every
commutative semiring `K`, `k ≥ 1`, and `d ≤ 2 ^ k`, there exists a syntactically (hence
semantically) set-multilinear formula of product-depth `≤ 1` computing `nwPolyFin K hk hd`. -/
theorem exists_setMultilinear_formula_nwPolyFin [CommSemiring K] {k d : ℕ} (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) :
    ∃ F : SPFormula K (d * 2 ^ k),
      F.IsSetMultilinear (fun v => (finProdFinEquiv.symm v).1) Finset.univ ∧
      IsSemSetMultilinear (fun v => (finProdFinEquiv.symm v).1) F ∧
      F.productDepth ≤ 1 ∧
      MvPolynomial.rename finProdFinEquiv.symm F.polynomial = nwPolyFin K hk hd := by
  obtain ⟨hsm, hdepth, hpoly⟩ := nwPolyFinFormula_spec (K := K) hk hd
  exact ⟨nwPolyFinFormula K hk hd, hsm, isSemSetMultilinear_of_isSetMultilinear hsm, hdepth, hpoly⟩

/-- Non-vacuity witness for `paddedNwPoly` (Theorems 1 and 2): for every commutative semiring `K`
and `n ≥ 2`, there exists a syntactically (hence semantically) set-multilinear formula of
product-depth `≤ 1` computing `paddedNwPoly K n hn`. -/
theorem exists_setMultilinear_formula_paddedNwPoly [CommSemiring K] (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : SPFormula K (n * n),
      F.IsSetMultilinear (fun v => (finProdFinEquiv.symm v).1) Finset.univ ∧
      IsSemSetMultilinear (fun v => (finProdFinEquiv.symm v).1) F ∧
      F.productDepth ≤ 1 ∧
      MvPolynomial.rename finProdFinEquiv.symm F.polynomial = paddedNwPoly K n hn := by
  obtain ⟨hsm, hdepth, hpoly⟩ := paddedNwPolyFormula_spec (K := K) n hn
  exact ⟨paddedNwPolyFormula K n hn, hsm, isSemSetMultilinear_of_isSetMultilinear hsm, hdepth,
    hpoly⟩

end NonVacuity

end Papers.arxiv_2205_00611
