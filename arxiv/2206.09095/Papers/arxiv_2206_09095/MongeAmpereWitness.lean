module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Canonical Monge–Ampère Operator Witness

Constructs the Monge–Ampère operator `(f, Γ) = (σ_n^{1/n}, Γ_n)` on the positive orthant
`Γ_n = {λ ∈ ℝⁿ | ∀ j, λ_j > 0}` as an unconditional non-vacuity witness for
`IsEllipticHessianOperator`, `NonDegenerateCone`, and `HasUnitDiagonalValue` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2206_09095.mongeAmpereCone`: the positive orthant cone `Γ_n ⊆ ℝⁿ`.
- `Papers.arxiv_2206_09095.mongeAmpereOp`: the continuous extension
  `λ ↦ (∏ j, max 0 (λ j))^(1/n)` of the geometric mean `σ_n^{1/n}`.
- `Papers.arxiv_2206_09095.openConvexSymmetricCone_mongeAmpereCone`: `Γ_n` satisfies
  `OpenConvexSymmetricCone` for `1 ≤ n`.
- `Papers.arxiv_2206_09095.nonDegenerateCone_mongeAmpereCone`: `Γ_n` satisfies
  `NonDegenerateCone` for `2 ≤ n`.
- `Papers.arxiv_2206_09095.isEllipticHessianOperator_mongeAmpereOp`: `(Γ_n, σ_n^{1/n})`
  satisfies `IsEllipticHessianOperator` for `1 ≤ n`.
- `Papers.arxiv_2206_09095.hasUnitDiagonalValue_mongeAmpereOp`: `(Γ_n, σ_n^{1/n})` satisfies
  `HasUnitDiagonalValue` with `c_* = 1`.
- `Papers.arxiv_2206_09095.exists_nonDegenerate_ellipticHessianOperator`: joint existential
  non-vacuity witness for all `2 ≤ n`.

## Source correspondence

- `main.tex`, line 95: canonical example `(f, Γ) = (σ_n^{1/n}, Γ_n)`.
-/

public section

namespace Papers.arxiv_2206_09095

/-- The positive orthant cone `Γ_n = {λ ∈ ℝⁿ | ∀ j, 0 < λ_j}`. -/
def mongeAmpereCone (n : ℕ) : Set (Fin n → ℝ) :=
  {lam : Fin n → ℝ | ∀ j, 0 < lam j}

/-- Definitional unfolding of `mongeAmpereCone`. -/
theorem mongeAmpereCone_def (n : ℕ) :
    mongeAmpereCone n = {lam : Fin n → ℝ | ∀ j, 0 < lam j} := by
  rfl

/-- Membership characterization for `mongeAmpereCone`. -/
@[simp]
theorem mem_mongeAmpereCone_iff {n : ℕ} {lam : Fin n → ℝ} :
    lam ∈ mongeAmpereCone n ↔ ∀ j, 0 < lam j := by
  rfl

/-- The Monge–Ampère geometric-mean operator `λ ↦ (∏ j, max 0 (λ j))^(1/n)`, extending `σ_n^{1/n}`
continuously to `ℝⁿ` with value `0` on `∂Γ_n`. -/
noncomputable def mongeAmpereOp (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  (∏ j, max 0 (lam j)) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `mongeAmpereOp`. -/
theorem mongeAmpereOp_def (n : ℕ) :
    mongeAmpereOp n = fun lam : Fin n → ℝ ↦ (∏ j, max 0 (lam j)) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- Pointwise evaluation of `mongeAmpereOp`. -/
@[simp]
theorem mongeAmpereOp_apply (n : ℕ) (lam : Fin n → ℝ) :
    mongeAmpereOp n lam = (∏ j, max 0 (lam j)) ^ ((n : ℝ)⁻¹) := by
  rfl

private theorem mongeAmpereCone_eq_univ_pi (n : ℕ) :
    mongeAmpereCone n = Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) := by
  ext lam
  simp

private theorem isOpen_mongeAmpereCone (n : ℕ) : IsOpen (mongeAmpereCone n) := by
  rw [mongeAmpereCone_eq_univ_pi]
  exact isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioi)

private theorem convex_mongeAmpereCone (n : ℕ) : Convex ℝ (mongeAmpereCone n) := by
  rw [mongeAmpereCone_eq_univ_pi]
  exact convex_pi (fun _ _ ↦ convex_Ioi (0 : ℝ))

private theorem mongeAmpereOp_eq_prod_rpow_of_mem {n : ℕ} {lam : Fin n → ℝ}
    (hlam : lam ∈ mongeAmpereCone n) :
    mongeAmpereOp n lam = (∏ j, lam j) ^ ((n : ℝ)⁻¹) := by
  rw [mongeAmpereOp_apply]
  congr 1
  refine Finset.prod_congr rfl (fun j _ ↦ ?_)
  exact max_eq_right (le_of_lt (hlam j))

/-- The positive orthant `Γ_n` is an open convex symmetric cone for every `1 ≤ n`. -/
theorem openConvexSymmetricCone_mongeAmpereCone {n : ℕ} (hn : 1 ≤ n) :
    OpenConvexSymmetricCone n (mongeAmpereCone n) := by
  refine ⟨isOpen_mongeAmpereCone n, convex_mongeAmpereCone n, ?_, ?_, ?_, ?_⟩
  · intro σ lam hlam j
    exact hlam (σ j)
  · intro t ht lam hlam j
    exact mul_pos ht (hlam j)
  · exact Set.Subset.rfl
  · intro lam hlam
    exact Finset.sum_pos (fun j _ ↦ hlam j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- The positive orthant `Γ_n` satisfies the non-degeneracy condition `(1, 0, …, 0) ∉ Γ_n` for all
`2 ≤ n`. -/
theorem nonDegenerateCone_mongeAmpereCone {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    NonDegenerateCone n (mongeAmpereCone n) := by
  rw [nonDegenerateCone_def]
  intro hmem
  have h1 := hmem ⟨1, by omega⟩
  have hne : (⟨1, by omega⟩ : Fin n) ≠ 0 := by
    intro h0
    have : (1 : ℕ) = 0 := congrArg Fin.val h0
    omega
  rw [Pi.single_eq_of_ne hne] at h1
  exact lt_irrefl 0 h1

private theorem contDiffAt_finsetProd_apply {n : ℕ} (s : Finset (Fin n)) (lam : Fin n → ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ ↦ ∏ j ∈ s, x j) lam := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiffAt_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have hmul : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : Fin n → ℝ ↦ x a * ∏ j ∈ s, x j) lam :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) a).contDiffAt.mul ih
    simpa only [Finset.prod_insert ha] using hmul

private theorem contDiffAt_mongeAmpereOp {n : ℕ} {lam : Fin n → ℝ}
    (hlam : lam ∈ mongeAmpereCone n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mongeAmpereOp n) lam := by
  have heq : mongeAmpereOp n =ᶠ[nhds lam] fun x : Fin n → ℝ ↦ (∏ j, x j) ^ ((n : ℝ)⁻¹) := by
    filter_upwards [(isOpen_mongeAmpereCone n).mem_nhds hlam] with x hx
    exact mongeAmpereOp_eq_prod_rpow_of_mem hx
  have hprod_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ ↦ ∏ j, x j) lam :=
    contDiffAt_finsetProd_apply Finset.univ lam
  have hprod_ne : (∏ j, lam j) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun j _ ↦ hlam j))
  exact (hprod_cd.rpow_const_of_ne hprod_ne).congr_of_eventuallyEq heq

private theorem continuous_finsetProd_max_apply {n : ℕ} (s : Finset (Fin n)) :
    Continuous (fun lam : Fin n → ℝ ↦ ∏ j ∈ s, max 0 (lam j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const (y := (1 : ℝ)))
  | @insert a s ha ih =>
    have hmul : Continuous (fun lam : Fin n → ℝ ↦ max 0 (lam a) * ∏ j ∈ s, max 0 (lam j)) :=
      (continuous_const.max (continuous_apply a)).mul ih
    simpa only [Finset.prod_insert ha] using hmul

private theorem continuous_mongeAmpereOp (n : ℕ) : Continuous (mongeAmpereOp n) := by
  rw [mongeAmpereOp_def]
  have hprod : Continuous (fun lam : Fin n → ℝ ↦ ∏ j, max 0 (lam j)) :=
    continuous_finsetProd_max_apply Finset.univ
  exact hprod.rpow_const (fun _ ↦ Or.inr (inv_nonneg.mpr (Nat.cast_nonneg n)))

private theorem concaveOn_mongeAmpereOp {n : ℕ} (hn : 1 ≤ n) :
    ConcaveOn ℝ (mongeAmpereCone n) (mongeAmpereOp n) := by
  refine ⟨convex_mongeAmpereCone n, ?_⟩
  intro x hx y hy a b ha hb hab
  set z : Fin n → ℝ := a • x + b • y
  have hz : z ∈ mongeAmpereCone n := convex_mongeAmpereCone n hx hy ha hb hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr (le_of_lt hn_pos)
  have hw_sum : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [hn_ne]
  have hprod_z_pos : 0 < ∏ j, z j := Finset.prod_pos (fun j _ ↦ hz j)
  have hfz_pos : 0 < mongeAmpereOp n z := by
    rw [mongeAmpereOp_eq_prod_rpow_of_mem hz]
    exact Real.rpow_pos_of_pos hprod_z_pos _
  have hratio : ∀ u ∈ mongeAmpereCone n,
      mongeAmpereOp n u / mongeAmpereOp n z ≤ ∑ j, (n : ℝ)⁻¹ * (u j / z j) := by
    intro u hu
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun j ↦ u j / z j) hw_nonneg hw_sum
      (fun j _ ↦ div_nonneg (le_of_lt (hu j)) (le_of_lt (hz j)))
    have hprod_u_nonneg : 0 ≤ ∏ j, u j :=
      Finset.prod_nonneg (fun j _ ↦ le_of_lt (hu j))
    have heq : ∏ j, (u j / z j) ^ ((n : ℝ)⁻¹) = mongeAmpereOp n u / mongeAmpereOp n z := by
      rw [mongeAmpereOp_eq_prod_rpow_of_mem hu, mongeAmpereOp_eq_prod_rpow_of_mem hz,
        Real.finsetProd_rpow _ _ (fun j _ ↦ div_nonneg (le_of_lt (hu j)) (le_of_lt (hz j))),
        Finset.prod_div_distrib, Real.div_rpow hprod_u_nonneg (le_of_lt hprod_z_pos)]
    rwa [heq] at hgm
  have hcomb :
      a * (mongeAmpereOp n x / mongeAmpereOp n z) +
        b * (mongeAmpereOp n y / mongeAmpereOp n z) ≤ 1 := by
    calc
      a * (mongeAmpereOp n x / mongeAmpereOp n z) +
          b * (mongeAmpereOp n y / mongeAmpereOp n z)
        ≤ a * (∑ j, (n : ℝ)⁻¹ * (x j / z j)) + b * (∑ j, (n : ℝ)⁻¹ * (y j / z j)) := by
          gcongr
          · exact hratio x hx
          · exact hratio y hy
      _ = ∑ j, (n : ℝ)⁻¹ * ((a * x j + b * y j) / z j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          ring
      _ = ∑ j, (n : ℝ)⁻¹ * 1 := by
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          have hzj : z j = a * x j + b * y j := rfl
          have hzj_ne : z j ≠ 0 := ne_of_gt (hz j)
          rw [← hzj, div_self hzj_ne]
      _ = 1 := by
          simp [hw_sum]
  have hmul :
      (a * (mongeAmpereOp n x / mongeAmpereOp n z) +
        b * (mongeAmpereOp n y / mongeAmpereOp n z)) * mongeAmpereOp n z ≤
        1 * mongeAmpereOp n z :=
    mul_le_mul_of_nonneg_right hcomb (le_of_lt hfz_pos)
  have hfz_ne : mongeAmpereOp n z ≠ 0 := ne_of_gt hfz_pos
  have hlhs :
      (a * (mongeAmpereOp n x / mongeAmpereOp n z) +
        b * (mongeAmpereOp n y / mongeAmpereOp n z)) * mongeAmpereOp n z =
        a * mongeAmpereOp n x + b * mongeAmpereOp n y := by
    field_simp [hfz_ne]
  rw [hlhs, one_mul] at hmul
  simpa only [smul_eq_mul] using hmul

private theorem fderiv_single_pos_mongeAmpereOp {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {lam : Fin n → ℝ} (hlam : lam ∈ mongeAmpereCone n) :
    0 < fderiv ℝ (mongeAmpereOp n) lam (Pi.single j 1) := by
  let P : ℝ := ∏ k ∈ Finset.univ.erase j, lam k
  have hP_pos : 0 < P := Finset.prod_pos (fun k _ ↦ hlam k)
  let γ : ℝ → Fin n → ℝ := fun t ↦ lam + t • Pi.single j 1
  have hγ_cont : ContinuousAt γ 0 := by
    have : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact this.continuousAt
  have hγ0 : γ 0 = lam := by simp [γ]
  have hev : (mongeAmpereOp n ∘ γ) =ᶠ[nhds (0 : ℝ)] fun t ↦ ((lam j + t) * P) ^ ((n : ℝ)⁻¹) := by
    have hmem : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ mongeAmpereCone n :=
      hγ_cont.preimage_mem_nhds ((isOpen_mongeAmpereCone n).mem_nhds (by rwa [hγ0]))
    filter_upwards [hmem] with t ht
    change mongeAmpereOp n (γ t) = ((lam j + t) * P) ^ ((n : ℝ)⁻¹)
    rw [mongeAmpereOp_eq_prod_rpow_of_mem ht]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ γ t k) (Finset.mem_univ j)]
    have hj_val : γ t j = lam j + t := by simp [γ]
    have herase : ∏ k ∈ Finset.univ.erase j, γ t k = P := by
      refine Finset.prod_congr rfl (fun k hk ↦ ?_)
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp [γ, Pi.single_eq_of_ne hne]
    rw [hj_val, herase]
  have hlin : HasDerivAt (fun t : ℝ ↦ (lam j + t) * P) (1 * P) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (lam j)).mul_const P
  have hbase_pos : 0 < (lam j + 0) * P := mul_pos (by simpa using hlam j) hP_pos
  have hg_deriv :
      HasDerivAt (fun t : ℝ ↦ ((lam j + t) * P) ^ ((n : ℝ)⁻¹))
        (1 * P * (n : ℝ)⁻¹ * ((lam j + 0) * P) ^ ((n : ℝ)⁻¹ - 1)) 0 :=
    hlin.rpow_const (Or.inl (ne_of_gt hbase_pos))
  have hcomp_deriv1 :
      HasDerivAt (mongeAmpereOp n ∘ γ)
        (1 * P * (n : ℝ)⁻¹ * ((lam j + 0) * P) ^ ((n : ℝ)⁻¹ - 1)) 0 :=
    hg_deriv.congr_of_eventuallyEq hev
  have hdiff : DifferentiableAt ℝ (mongeAmpereOp n) lam :=
    (contDiffAt_mongeAmpereOp hlam).differentiableAt (by simp)
  have hγ_deriv : HasDerivAt γ (Pi.single j 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (Pi.single j (1 : ℝ) : Fin n → ℝ))
        ((1 : ℝ) • Pi.single j 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)
    simpa [γ] using h1.const_add lam
  have hcomp_deriv2 :
      HasDerivAt (mongeAmpereOp n ∘ γ) (fderiv ℝ (mongeAmpereOp n) lam (Pi.single j 1)) 0 := by
    have hf : HasFDerivAt (mongeAmpereOp n) (fderiv ℝ (mongeAmpereOp n) lam) (γ 0) := by
      simpa [hγ0] using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hval := hcomp_deriv2.unique hcomp_deriv1
  rw [hval]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow_pos : 0 < ((lam j + 0) * P) ^ ((n : ℝ)⁻¹ - 1) :=
    Real.rpow_pos_of_pos hbase_pos _
  positivity

/-- The Monge–Ampère operator `(Γ_n, σ_n^{1/n})` satisfies all elliptic Hessian operator hypotheses
`IsEllipticHessianOperator` for every `1 ≤ n`. -/
theorem isEllipticHessianOperator_mongeAmpereOp {n : ℕ} (hn : 1 ≤ n) :
    IsEllipticHessianOperator n (mongeAmpereCone n) (mongeAmpereOp n) := by
  refine ⟨openConvexSymmetricCone_mongeAmpereCone hn, ?_, ?_, concaveOn_mongeAmpereOp hn,
    ?_, ?_, ?_, ?_⟩
  · intro lam hlam
    exact (contDiffAt_mongeAmpereOp hlam).contDiffWithinAt
  · exact (continuous_mongeAmpereOp n).continuousOn
  · intro σ lam _
    rw [mongeAmpereOp_apply, mongeAmpereOp_apply]
    congr 1
    exact Equiv.prod_comp σ (fun j ↦ max 0 (lam j))
  · intro lam hlam
    rw [mongeAmpereOp_eq_prod_rpow_of_mem hlam]
    exact Real.rpow_pos_of_pos (Finset.prod_pos (fun j _ ↦ hlam j)) _
  · intro lam hlam
    have hnot : lam ∉ mongeAmpereCone n := by
      have hfr := hlam.2
      rwa [(isOpen_mongeAmpereCone n).interior_eq] at hfr
    rw [mem_mongeAmpereCone_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨j, hj⟩
    rw [mongeAmpereOp_apply]
    have hprod0 : ∏ k : Fin n, max 0 (lam k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (max_eq_left hj)
    have hinv_ne : ((n : ℝ)⁻¹) ≠ 0 := by positivity
    rw [hprod0, Real.zero_rpow hinv_ne]
  · intro j lam hlam
    exact fderiv_single_pos_mongeAmpereOp hn j hlam

/-- The Monge–Ampère operator satisfies the unit diagonal normalization with `c_* = 1`. -/
theorem hasUnitDiagonalValue_mongeAmpereOp {n : ℕ} :
    HasUnitDiagonalValue n (mongeAmpereCone n) (mongeAmpereOp n) 1 := by
  refine ⟨fun _ ↦ zero_lt_one, ?_⟩
  rw [mongeAmpereOp_apply]
  simp

/-- Unconditional joint non-vacuity witness showing that `IsEllipticHessianOperator`,
`NonDegenerateCone`, and `HasUnitDiagonalValue` are simultaneously satisfied for every `2 ≤ n`. -/
theorem exists_nonDegenerate_ellipticHessianOperator {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∃ (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (cStar : ℝ),
      IsEllipticHessianOperator n Γ f ∧
      NonDegenerateCone n Γ ∧
      HasUnitDiagonalValue n Γ f cStar :=
  ⟨mongeAmpereCone n, mongeAmpereOp n, 1,
    isEllipticHessianOperator_mongeAmpereOp (by omega),
    nonDegenerateCone_mongeAmpereCone hn,
    hasUnitDiagonalValue_mongeAmpereOp⟩

end Papers.arxiv_2206_09095
