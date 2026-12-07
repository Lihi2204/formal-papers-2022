module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v2),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08078.BurerMonteiro
public import Papers.arxiv_2205_08078.FourierNeuralOperator
public import Papers.arxiv_2205_08078.MLPMixer
public import Papers.arxiv_2205_08078.SelfAttention

/-!
# Counterexamples for Statement Discrepancies and Intended-Domain Non-Vacuity

Compiling genuine-carrier counterexamples for the four statement discrepancies documented in
`README.md#formalization-notes` together with concrete multi-sample, multi-token,
multi-feature, multi-class joint non-vacuity instantiations of the main duality and qualification
theorems of *Unraveling Attention via Convex Duality: Analysis and Interpretations of Vision
Transformers* (`arXiv:2205.08078v2`).

## Main declarations

- `squaredFrobLoss`, `squaredFrobLoss_def`, `convexOn_frobNorm_sub_sq`, `convexOn_squaredFrobLoss`:
  half-squared Frobenius data-fitting loss `(1 / 2) * frobNorm (R - Y) ^ 2` and its convexity.
- `errata_stanley_bound_single_sample_mlp`, `errata_stanley_bound_multi_row_fno`: counterexamples to
  the `2 r (e (n - 1) / r) ^ r` hyperplane-arrangement count formula on single-sample MLPs and
  multi-token stacked FNO circulant matrices.
- `errata_relu_fno_head_bound_omits_tokens`: counterexample showing a strict primal-to-convex gap at
  `m = 1` when `n * min(s * d, c) = 1 < n * s * c = 2` on a two-token ReLU FNO problem.
- `errata_gated_mlp_unit_multiplicity_gap`: counterexample showing a strict nuclear-norm relaxation
  gap at unit gate multiplicity (`m = 1`) when `min(d, c) = 2`, contrasted with exact strong duality
  at per-gate multiplicity `r = 2`.
- `errata_mhsa_beta_zero_multi_sample_neq_mlp`: two-sample counterexample separating unregularized
  (`β = 0`) linear self-attention from a linear two-layer MLP.
- `nonvacuity_mhsa_linear_and_relu`, `nonvacuity_cor_lin_attention_uncorrelated`,
  `nonvacuity_mlpmixer_poolformer_fnet`, `nonvacuity_fno_and_bfno_2d`,
  `nonvacuity_burer_monteiro_stationary`: concrete non-degenerate intended-domain instantiations
  certifying joint consistency of all hypotheses across MHSA, block-diagonal MHSA, MLP-Mixer,
  PoolFormer, FNet, 2D FNO / B-FNO, and Burer–Monteiro stationarity qualification.

## Source correspondence

- §2.1 (`icml2022.tex:235, 255–257`), §3 (`theo:lin_attention`, L291 remark, `cor:lin_attention`,
  `theo:relu_attention`, `icml2022.tex:283–325`), §4.1 (`theo:linear_mlpmixer`,
  `theo:relu_mlpmixer`, `icml2022.tex:352–384`), §4.2 (`theo:relu_fno`, `theo:relu_bfno`,
  `icml2022.tex:442–507`), Appendix B (`icml2022.tex:1163–1176`), Appendix C.2–C.3
  (`icml2022.tex:1225–1590`).

## Formalization Notes

Provides the compiling genuine-carrier counterexamples cited in Items 1–4 of
`README.md#formalization-notes` for `arXiv:2205.08078v2`.
-/

@[expose] public section
namespace Papers.arxiv_2205_08078

section OperatorNormBound
open scoped Matrix.Norms.L2Operator
private lemma l2OpNorm_le_nuclearNorm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) : l2OpNorm A ≤ A.nuclearNorm :=
  l2OpNorm_def A ▸ Matrix.l2_opNorm_le_nuclearNorm A
end OperatorNormBound

open scoped Matrix BigOperators Kronecker Matrix.Norms.Elementwise

/-! ### 1. Convex Squared Frobenius Loss -/
section SquaredFrobLoss

/-- Half-squared Frobenius data-fitting loss `(1 / 2) * frobNorm (R - Y) ^ 2` on real matrices. -/
noncomputable def squaredFrobLoss {α β : Type*} [Fintype α] [Fintype β]
    (R Y : Matrix α β ℝ) : ℝ := (1 / 2 : ℝ) * frobNorm (R - Y) ^ 2

theorem squaredFrobLoss_def {α β : Type*} [Fintype α] [Fintype β] (R Y : Matrix α β ℝ) :
    squaredFrobLoss R Y = (1 / 2 : ℝ) * frobNorm (R - Y) ^ 2 := rfl

/-- Convexity of the squared Frobenius residual `R ↦ frobNorm (R - Y) ^ 2` on the space of real
matrices. -/
theorem convexOn_frobNorm_sub_sq {α β : Type*} [Fintype α] [Fintype β] (Y : Matrix α β ℝ) :
    ConvexOn ℝ Set.univ (fun R : Matrix α β ℝ ↦ frobNorm (R - Y) ^ 2) := by
  refine ⟨convex_univ, fun R₁ _ R₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, frobNorm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hident : (1 - b) * (R₁ i j - Y i j) ^ 2 + b * (R₂ i j - Y i j) ^ 2 -
      ((1 - b) * R₁ i j + b * R₂ i j - Y i j) ^ 2 = (1 - b) * b * (R₁ i j - R₂ i j) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (R₁ i j - R₂ i j))]

/-- Convexity of the half-squared Frobenius loss `R ↦ squaredFrobLoss R Y` on the space of real
matrices. -/
theorem convexOn_squaredFrobLoss {α β : Type*} [Fintype α] [Fintype β] (Y : Matrix α β ℝ) :
    ConvexOn ℝ Set.univ (fun R : Matrix α β ℝ ↦ squaredFrobLoss R Y) := by
  simpa only [squaredFrobLoss_def, smul_eq_mul] using
    (convexOn_frobNorm_sub_sq Y).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

end SquaredFrobLoss

/-! ### 2. Genuine-Carrier Counterexamples for Statement Discrepancies -/
section ErrataCounterexamples

private lemma card_hyperplanePatterns_eq_two_pow {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ}
    (hrealize : ∀ b : ι → Bool, ∃ u : κ → ℝ, ∀ i : ι, (A *ᵥ u) i = if b i then 1 else -1) :
    (hyperplanePatterns A).card = 2 ^ Fintype.card ι := by
  classical
  have huniv : hyperplanePatterns A = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun b ↦ mem_hyperplanePatterns_iff.mpr ?_
    obtain ⟨u, hu⟩ := hrealize b
    refine ⟨u, funext fun i ↦ ?_⟩
    cases hb : b i
    · exact (signPatternOf_eq_false_iff A u i).mpr (by rw [hu i, hb]; norm_num)
    · exact (signPatternOf_eq_true_iff A u i).mpr (by rw [hu i, hb]; norm_num)
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

private lemma norm_toLp_sq_eq_sum {α : Type*} [Fintype α] (v : α → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ a : α, v a ^ 2 := by
  open scoped RealInnerProductSpace in
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : ∑ p : ZMod 2, f p = f 0 + f 1 := Fin.sum_univ_two f

/-- Single-sample counterexample to the inhomogeneous Stanley hyperplane bound
`2 * r * (e * (n - 1) / r) ^ r`: on the `1 × 1` matrix `X = [1]` (`n = 1`, `r = 1`), the formula
evaluates to `0` whereas `hyperplanePatterns X` has cardinality `2`. -/
theorem errata_stanley_bound_single_sample_mlp :
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    X.rank = 1 ∧ (hyperplanePatterns X).card = 2 ∧
    2 * (X.rank : ℝ) *
      (Real.exp 1 * ((Fintype.card (Fin 1) : ℝ) - 1) / (X.rank : ℝ)) ^ X.rank <
      ((hyperplanePatterns X).card : ℝ) := by
  intro X
  have hX1 : X = 1 := by ext i j; fin_cases i; fin_cases j; simp [X]
  have hrank : X.rank = 1 := by rw [hX1, Matrix.rank_one, Fintype.card_fin]
  have hcard : (hyperplanePatterns X).card = 2 := by
    simpa using card_hyperplanePatterns_eq_two_pow (A := X) fun b ↦
      ⟨fun _ ↦ if b 0 then 1 else -1, fun i ↦ by fin_cases i; simp [X, Matrix.mulVec, dotProduct]⟩
  refine ⟨hrank, hcard, ?_⟩
  rw [hrank, hcard, Fintype.card_fin]; norm_num

/-- Multi-token FNO counterexample at `n = 2 ≥ 2` to the sample-count arrangement formula
`2 * r * (e * (n - 1) / r) ^ r`: for `n = 2` (`Fin 2`) samples on `S = ZMod 2` (`2` spatial tokens)
and `d = 2` (`Fin 2`) channels, `fnoStackedCirc X` has rank `4` and `16` hyperplane sign patterns,
whereas `2 * 4 * (e * (2 - 1) / 4) ^ 4 ≤ 8 < 16`. -/
theorem errata_stanley_bound_multi_row_fno :
    let X : Fin 2 → Matrix (ZMod 2) (Fin 2) ℝ :=
      fun i ↦ Matrix.of fun p k ↦ if p = 0 ∧ k = i then 1 else 0
    2 ≤ Fintype.card (Fin 2) ∧
    (fnoStackedCirc X).rank = 4 ∧ (hyperplanePatterns (fnoStackedCirc X)).card = 16 ∧
    2 * ((fnoStackedCirc X).rank : ℝ) *
      (Real.exp 1 * ((Fintype.card (Fin 2) : ℝ) - 1) / ((fnoStackedCirc X).rank : ℝ)) ^
        (fnoStackedCirc X).rank < ((hyperplanePatterns (fnoStackedCirc X)).card : ℝ) := by
  intro X
  have hmulVec (u : ZMod 2 × Fin 2 → ℝ) (ip : Fin 2 × ZMod 2) :
      (fnoStackedCirc X *ᵥ u) ip = u (ip.2, ip.1) := by
    rcases ip with ⟨i, p⟩; fin_cases i <;>
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp [fnoStackedCirc_apply, circShiftMat_apply, X, sub_eq_zero]
  have hsub_one :
      (fnoStackedCirc X).submatrix (Equiv.prodComm (ZMod 2) (Fin 2)) (Equiv.refl _) = 1 := by
    ext ⟨p, i⟩ ⟨q, k⟩
    simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Equiv.refl_apply, fnoStackedCirc_apply, circShiftMat_apply, X, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, sub_eq_zero]
    fin_cases i <;> fin_cases k <;> by_cases hpq : p = q <;> simp [hpq]
  have hrank : (fnoStackedCirc X).rank = 4 := by
    have hr := congrArg Matrix.rank hsub_one
    rw [Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      at hr
    exact hr
  have hcard : (hyperplanePatterns (fnoStackedCirc X)).card = 16 := by
    have hpow := card_hyperplanePatterns_eq_two_pow (A := fnoStackedCirc X) fun b ↦
      ⟨fun qk ↦ if b (qk.2, qk.1) then 1 else -1, fun ip ↦ by rw [hmulVec]⟩
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hpow; norm_num at hpow; exact hpow
  have hexp_le_four : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by norm_num) h1
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * Real.exp 1)
    have he1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  refine ⟨by simp, hrank, hcard, ?_⟩
  rw [hrank, hcard, Fintype.card_fin]
  have hbase_nn : 0 ≤ Real.exp 1 * ((2 : ℝ) - 1) / 4 := by positivity
  have hbase_le : Real.exp 1 * ((2 : ℝ) - 1) / 4 ≤ 1 := by linarith
  have hpow_le : (Real.exp 1 * ((2 : ℝ) - 1) / 4) ^ 4 ≤ 1 ^ 4 :=
    pow_le_pow_left₀ hbase_nn hbase_le 4
  linarith

/-- Two-token ReLU FNO counterexample demonstrating that the critical head-count threshold requires
the spatial token factor `s`: on `n = 1` (`Unit`), `s = 2` (`ZMod 2`), `d = 1` (`Unit`), and
`c = 1` (`Unit`) with `β = 1 / 10` and convex squared Frobenius loss, `n * min(s * d, c) = 1` holds
at `m = 1`, yet the `1`-head primal infimum is at least `1` while the convex optimal value is at
most `1 / 5` (with exact primal-to-convex equality restored at `m = 2 = n * s * c`). -/
theorem errata_relu_fno_head_bound_omits_tokens :
    let X : Unit → Matrix (ZMod 2) Unit ℝ := fun _ ↦ Matrix.of fun p _ ↦ if p = 0 then 1 else 0
    let Y : Unit → Matrix (ZMod 2) Unit ℝ := fun _ ↦ Matrix.of fun p _ ↦ if p = 0 then 1 else -1
    let L : Matrix (ZMod 2) Unit ℝ → Matrix (ZMod 2) Unit ℝ → ℝ := fun R Y₀ ↦ frobNorm (R - Y₀) ^ 2
    (0 : ℝ) < 1 / 10 ∧
    (∀ i : Unit, ConvexOn ℝ Set.univ (fun R : Matrix (ZMod 2) Unit ℝ ↦ L R (Y i))) ∧
    Fintype.card Unit * min (Fintype.card (ZMod 2) * Fintype.card Unit) (Fintype.card Unit) ≤ 1 ∧
    reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y L (1 / 10) ≤
      ((1 / 5 : ℝ) : EReal) ∧
    ((1 : ℝ) : EReal) ≤ (⨅ P : (Fin 1 → ZMod 2 × Unit → ℝ) × (Fin 1 → Unit → ℝ),
      (fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L (1 / 10) P.1 P.2 :
        EReal)) ∧
    reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y L (1 / 10) <
      (⨅ P : (Fin 1 → ZMod 2 × Unit → ℝ) × (Fin 1 → Unit → ℝ),
        (fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L (1 / 10) P.1 P.2 :
          EReal)) ∧
    (⨅ P : (Fin 2 → ZMod 2 × Unit → ℝ) × (Fin 2 → Unit → ℝ),
      (fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L (1 / 10) P.1 P.2 :
        EReal)) = reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y L (1 / 10) := by
  intro X Y L
  have hm2 : Fintype.card Unit * Fintype.card (ZMod 2) * Fintype.card Unit ≤ 2 := by
    simp [ZMod.card]
  have heq2 := theo_relu_fno X Y L (by norm_num : (0 : ℝ) ≤ 1 / 10) (m := 2) hm2
  have hcirc (f : ZMod 2 × Unit → ℝ) (p : ZMod 2) :
      (circShiftMat (X ()) *ᵥ f) p = f (p, ()) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [circShiftMat_apply, X, sub_eq_zero]
  have hcvx_ub : reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y L (1 / 10) ≤
      ((1 / 5 : ℝ) : EReal) := by
    rw [← heq2]
    let w₁ : Fin 2 → ZMod 2 × Unit → ℝ :=
      ![fun ua ↦ if ua.1 = 0 then 1 else 0, fun ua ↦ if ua.1 = 0 then 0 else 1]
    let w₂ : Fin 2 → Unit → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
    refine iInf_le_of_le (w₁, w₂) (EReal.coe_le_coe_iff.mpr ?_)
    rw [fnoPrimalObj_def, Fintype.sum_unique]
    have hpred :
        (∑ j : Fin 2, Matrix.vecMulVec (reluVec (circShiftMat (X ()) *ᵥ w₁ j)) (w₂ j)) = Y () := by
      ext p ⟨⟩
      rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
        reluVec_apply, reluVec_apply, hcirc, hcirc]
      have hp01 : p = 0 ∨ p = 1 := by
        fin_cases p
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hp01 with rfl | rfl
      · simp [w₁, w₂, Y, Real.relu_of_nonneg zero_le_one]
      · simp [w₁, w₂, Y, (by decide : (1 : ZMod 2) ≠ 0), Real.relu_of_nonneg zero_le_one]
    have hreg : ∑ j : Fin 2, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2) = 4 := by
      rw [Fin.sum_univ_two, norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum,
        norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum]
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, sum_zmod_two, w₁, w₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0)]
      norm_num
    rw [hpred, hreg]; dsimp only [L]; rw [sub_self, frobNorm_zero]; norm_num
  have hprim_lb : ((1 : ℝ) : EReal) ≤ ⨅ P : (Fin 1 → ZMod 2 × Unit → ℝ) × (Fin 1 → Unit → ℝ),
      (fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L (1 / 10) P.1 P.2 :
        EReal) := by
    refine le_iInf fun P ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [fnoPrimalObj_def, Fintype.sum_unique, Fin.sum_univ_one]
    have hreg_nn : 0 ≤ (1 / 10 / 2 : ℝ) *
        ∑ j : Fin 1, (‖WithLp.toLp 2 (P.1 j)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 j)‖ ^ 2) := by positivity
    dsimp only [L]
    rw [frobNorm_sq, sum_zmod_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Y, Matrix.of_apply, ↓reduceIte,
      (by decide : (1 : ZMod 2) ≠ 0), sub_neg_eq_add]
    set a₀ : ℝ := reluVec (circShiftMat (X ()) *ᵥ P.1 0) 0
    set a₁ : ℝ := reluVec (circShiftMat (X ()) *ᵥ P.1 0) 1
    set v : ℝ := P.2 0 ()
    have ha₀ : 0 ≤ a₀ := Real.relu_nonneg _
    have ha₁ : 0 ≤ a₁ := Real.relu_nonneg _
    have hloss_lb : 1 ≤ (a₀ * v - 1) ^ 2 + (a₁ * v + 1) ^ 2 := by
      rcases le_total 0 v with hv | hv
      · nlinarith [mul_nonneg ha₁ hv, sq_nonneg (a₀ * v - 1)]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha₀ hv, sq_nonneg (a₁ * v + 1)]
    linarith
  have hstrict := lt_of_le_of_lt hcvx_ub
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 / 5 : ℝ) < 1)) hprim_lb)
  exact ⟨by norm_num, fun i ↦ convexOn_frobNorm_sub_sq (Y i), by simp [ZMod.card],
    hcvx_ub, hprim_lb, hstrict, heq2⟩

/-- Counterexample demonstrating a strict relaxation gap for unit-multiplicity Gated-ReLU MLPs when
`min(d, c) ≥ 2`: on `X = 1`, `Y = 1` in `Matrix (Fin 2) (Fin 2) ℝ` with `β = 1 / 10`, convex
squared Frobenius loss, and a single all-active gate `gates 0 = ![1, 1]`, the nuclear-norm convex
infimum is at most `1 / 5` whereas every rank-one single-neuron primal prediction incurs objective
at least `1` (while gate multiplicity `r = 2 = min(d, c)` achieves exact equality). -/
theorem errata_gated_mlp_unit_multiplicity_gap :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun R Y₀ ↦ frobNorm (R - Y₀) ^ 2
    let gates : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    (0 : ℝ) < 1 / 10 ∧ ConvexOn ℝ Set.univ (fun R : Matrix (Fin 2) (Fin 2) ℝ ↦ L R Y) ∧
    (⨅ Z : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ, (gatedMLPConvexObj X Y L (1 / 10) gates Z : EReal)) ≤
      ((1 / 5 : ℝ) : EReal) ∧
    ((1 : ℝ) : EReal) ≤ (⨅ P : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ),
      (gatedMLPPrimalObj X Y L (1 / 10) gates P.1 P.2 : EReal)) ∧
    (⨅ Z : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ, (gatedMLPConvexObj X Y L (1 / 10) gates Z : EReal)) <
      (⨅ P : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ),
        (gatedMLPPrimalObj X Y L (1 / 10) gates P.1 P.2 : EReal)) ∧
    (⨅ P : (Fin 1 → Fin 2 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → Fin 2 → ℝ),
      ((L (∑ g : Fin 1, ∑ k : Fin 2,
          Matrix.vecMulVec (gatedMask X (gates g) *ᵥ (X *ᵥ P.1 g k)) (P.2 g k)) Y +
        (1 / 10 / 2 : ℝ) * ∑ g : Fin 1, ∑ k : Fin 2,
          (‖WithLp.toLp 2 (P.1 g k)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 g k)‖ ^ 2) : ℝ) : EReal)) =
      ⨅ Z : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
        (gatedMLPConvexObj X Y L (1 / 10) gates Z : EReal) := by
  intro X Y L gates
  have hmask : gatedMask X (gates 0) = 1 := by
    rw [gatedMask_def]
    have hpat : signPatternOf X (gates 0) = fun _ ↦ true := by
      ext i; refine (signPatternOf_eq_true_iff X (gates 0) i).mpr ?_
      fin_cases i <;> simp [X, gates]
    rw [hpat]; ext i j; simp [diagMask_apply, Matrix.one_apply]
  have hcvx_ub : (⨅ Z : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
      (gatedMLPConvexObj X Y L (1 / 10) gates Z : EReal)) ≤ ((1 / 5 : ℝ) : EReal) := by
    refine iInf_le_of_le (fun _ ↦ 1) (EReal.coe_le_coe_iff.mpr ?_)
    rw [gatedMLPConvexObj_def, Fin.sum_univ_one, Fin.sum_univ_one, hmask]
    have hnn : (1 : Matrix (Fin 2) (Fin 2) ℝ).nuclearNorm = 2 := by
      rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from
        (Matrix.diagonal_one).symm, Matrix.nuclearNorm_diagonal]; norm_num
    dsimp only [X, Y, L]
    rw [Matrix.mul_one, Matrix.mul_one, sub_self, frobNorm_zero, hnn]; norm_num
  have hprim_lb : ((1 : ℝ) : EReal) ≤ ⨅ P : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ),
      (gatedMLPPrimalObj X Y L (1 / 10) gates P.1 P.2 : EReal) := by
    refine le_iInf fun P ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [gatedMLPPrimalObj_def, Fin.sum_univ_one, Fin.sum_univ_one, hmask]
    have hreg_nn : 0 ≤ (1 / 10 / 2 : ℝ) *
        (‖WithLp.toLp 2 (P.1 0)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 0)‖ ^ 2) := by positivity
    dsimp only [X, Y, L]
    rw [Matrix.one_mulVec, Matrix.one_mulVec, frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.one_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, sub_zero]
    set a : ℝ := P.1 0 0; set b : ℝ := P.1 0 1; set x : ℝ := P.2 0 0; set y : ℝ := P.2 0 1
    have hident : (a * x - 1) ^ 2 + (a * y) ^ 2 + ((b * x) ^ 2 + (b * y - 1) ^ 2) - 1 =
        (a * x + b * y - 1) ^ 2 + (a * y - b * x) ^ 2 := by ring
    nlinarith [sq_nonneg (a * x + b * y - 1), sq_nonneg (a * y - b * x)]
  have hstrict := lt_of_le_of_lt hcvx_ub
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 / 5 : ℝ) < 1)) hprim_lb)
  have hmult := gatedMLP_multiplicity_eq_convex X Y L (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (gCount := 1) (r := 2) (by decide) gates
  exact ⟨by norm_num, convexOn_frobNorm_sub_sq Y, hcvx_ub, hprim_lb, hstrict, hmult⟩

/-- Two-sample counterexample separating unregularized (`β = 0`) linear self-attention from a
multi-sample linear two-layer MLP: on `X_0 = [1]`, `X_1 = [2]` and `Y_0 = [1]`, `Y_1 = [8]`,
cubic Gram scaling `X_i (X_iᵀ X_i) Z` achieves zero squared-Frobenius error, whereas every linear
predictor `X_i W` incurs cumulative loss at least `36 / 5`. -/
theorem errata_mhsa_beta_zero_multi_sample_neq_mlp :
    let X : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![Matrix.of (fun _ _ ↦ 1), Matrix.of (fun _ _ ↦ 2)]
    let Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![Matrix.of (fun _ _ ↦ 1), Matrix.of (fun _ _ ↦ 8)]
    let L : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun R Y₀ ↦ frobNorm (R - Y₀) ^ 2
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (fun R : Matrix (Fin 1) (Fin 1) ℝ ↦ L R (Y i))) ∧
    (⨅ Z : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ, (mhsaLinearConvexObj X Y L 0 Z : EReal)) =
      ((0 : ℝ) : EReal) ∧
    ((36 / 5 : ℝ) : EReal) ≤
      (⨅ W : Matrix (Fin 1) (Fin 1) ℝ, ((∑ i : Fin 2, L (X i * W) (Y i) : ℝ) : EReal)) ∧
    (⨅ Z : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ, (mhsaLinearConvexObj X Y L 0 Z : EReal)) <
      (⨅ W : Matrix (Fin 1) (Fin 1) ℝ, ((∑ i : Fin 2, L (X i * W) (Y i) : ℝ) : EReal)) := by
  intro X Y L
  have hmhsa_zero :
      (⨅ Z : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ, (mhsaLinearConvexObj X Y L 0 Z : EReal)) =
        ((0 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_iInf fun Z ↦ EReal.coe_le_coe_iff.mpr ?_)
    · let Z₀ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
      refine iInf_le_of_le Z₀ (EReal.coe_le_coe_iff.mpr ?_)
      rw [mhsaLinearConvexObj_def, zero_mul, add_zero, Fin.sum_univ_two]
      have h0 : mhsaLinearMap (X 0) Z₀ = Y 0 := by
        ext i j; fin_cases i; fin_cases j
        simp [mhsaLinearMap_apply, gramMatrix_apply, Matrix.mul_apply, mhsaBlock_apply, X, Y, Z₀]
      have h1 : mhsaLinearMap (X 1) Z₀ = Y 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [mhsaLinearMap_apply, gramMatrix_apply, Matrix.mul_apply, mhsaBlock_apply, X, Y, Z₀]
        norm_num
      dsimp only [L]; rw [h0, h1, sub_self, frobNorm_zero]; norm_num
    · rw [mhsaLinearConvexObj_def, zero_mul, add_zero]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hmlp_lb : ((36 / 5 : ℝ) : EReal) ≤
      ⨅ W : Matrix (Fin 1) (Fin 1) ℝ, ((∑ i : Fin 2, L (X i * W) (Y i) : ℝ) : EReal) := by
    refine le_iInf fun W ↦ EReal.coe_le_coe_iff.mpr ?_
    dsimp only [L]; rw [Fin.sum_univ_two, frobNorm_sq, frobNorm_sq]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply, X, Y, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    set w : ℝ := W 0 0
    have hident : (1 * w - 1) ^ 2 + (2 * w - 8) ^ 2 - 36 / 5 = 5 * (w - 17 / 5) ^ 2 := by ring
    nlinarith [sq_nonneg (w - 17 / 5)]
  have hstrict :
      (⨅ Z : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ, (mhsaLinearConvexObj X Y L 0 Z : EReal)) <
        ⨅ W : Matrix (Fin 1) (Fin 1) ℝ, ((∑ i : Fin 2, L (X i * W) (Y i) : ℝ) : EReal) := by
    rw [hmhsa_zero]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 36 / 5)) hmlp_lb
  exact ⟨fun i ↦ convexOn_frobNorm_sub_sq (Y i), hmhsa_zero, hmlp_lb, hstrict⟩

end ErrataCounterexamples

/-! ### 3. Concrete Non-Degenerate Intended-Domain Joint Non-Vacuity Checks -/
section NonVacuityChecks

/-- Concrete non-degenerate multi-sample, multi-token, multi-feature, multi-class instantiation of
both the linear (`m = 4`) and ReLU (`m = 8`) Multi-Head Self-Attention four-way strong duality
chains under `squaredFrobLoss` and `β = 1 / 2`. -/
theorem nonvacuity_mhsa_linear_and_relu :
    let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 2], ![0, 1]], Matrix.of ![![2, -1], ![1, 3]]]
    let Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 0], ![-1, 2]], Matrix.of ![![0, 1], ![2, -1]]]
    (0 : ℝ) < 1 / 2 ∧ X 0 ≠ 0 ∧ X 0 ≠ X 1 ∧
    (primalWeightDecayVal mhsaLinearFeature X Y squaredFrobLoss (1 / 2) 4 =
        primalRescaledVal mhsaLinearFeature X Y squaredFrobLoss (1 / 2) 4 ∧
      primalRescaledVal mhsaLinearFeature X Y squaredFrobLoss (1 / 2) 4 =
        linearArchConvexVal (fun i ↦ mhsaLinearMap (X i)) Y squaredFrobLoss (1 / 2) ∧
      linearArchConvexVal (fun i ↦ mhsaLinearMap (X i)) Y squaredFrobLoss (1 / 2) =
        fenchelDualVal mhsaLinearFeature X Y squaredFrobLoss (1 / 2)) ∧
    (primalWeightDecayVal mhsaReluFeature X Y squaredFrobLoss (1 / 2) 8 =
        primalRescaledVal mhsaReluFeature X Y squaredFrobLoss (1 / 2) 8 ∧
      primalRescaledVal mhsaReluFeature X Y squaredFrobLoss (1 / 2) 8 =
        reluArchConvexVal (fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
          (mhsaStackedKron X) Y squaredFrobLoss (1 / 2) ∧
      reluArchConvexVal (fun i b ↦ mhsaMaskedMap (X i) (fun tr ↦ b (i, tr.1, tr.2)))
          (mhsaStackedKron X) Y squaredFrobLoss (1 / 2) =
        fenchelDualVal mhsaReluFeature X Y squaredFrobLoss (1 / 2)) := by
  intro X Y
  have hX0 : X 0 ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [X] at h00
  have hX01 : X 0 ≠ X 1 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [X] at h00
  exact ⟨by norm_num, hX0, hX01,
    mhsaLinear_duality_chain X Y squaredFrobLoss (fun i ↦ convexOn_squaredFrobLoss (Y i))
      (by norm_num) (m := 4) (by decide),
    mhsaRelu_duality_chain X Y squaredFrobLoss (fun i ↦ convexOn_squaredFrobLoss (Y i))
      (by norm_num) (m := 8) (by decide)⟩

/-- Concrete non-degenerate two-group instantiation of `cor_lin_attention` on `Σ _ : Fin 2, Fin 2`
features where both feature groups carry non-zero diagonal Gram energy while cross-group Gram
blocks vanish identically across all samples. -/
theorem nonvacuity_cor_lin_attention_uncorrelated :
    let X : Fin 2 → Matrix (Fin 2) (Σ _ : Fin 2, Fin 2) ℝ :=
      fun i ↦ Matrix.of fun t bk ↦ if t = bk.1 then ((i.1 : ℝ) + (bk.2.1 : ℝ) + 1) else 0
    let Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, -1], ![0, 2]], Matrix.of ![![2, 1], ![-1, 0]]]
    gramMatrix (X 0) ⟨0, 0⟩ ⟨0, 0⟩ ≠ 0 ∧ gramMatrix (X 0) ⟨1, 0⟩ ⟨1, 0⟩ ≠ 0 ∧
    (∀ (i b₁ b₂ k ℓ : Fin 2), b₁ ≠ b₂ → gramMatrix (X i) ⟨b₁, k⟩ ⟨b₂, ℓ⟩ = 0) ∧
    ((⨅ P : (Fin 8 → Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ) ×
          (Fin 8 → Matrix (Σ _ : Fin 2, Fin 2) (Fin 2) ℝ),
        (mhsaLinearPrimalObj X Y squaredFrobLoss (1 / 2) P.1 P.2 : EReal)) =
      (⨅ Z_blk : ∀ _ : Fin 2, Matrix (Fin 2 × (Σ _ : Fin 2, Fin 2)) (Fin 2 × Fin 2) ℝ,
        (mhsaBlockDiagConvexObj X Y squaredFrobLoss (1 / 2) Z_blk : EReal)) ∧
      (⨅ Z : Matrix ((Σ _ : Fin 2, Fin 2) × (Σ _ : Fin 2, Fin 2))
          ((Σ _ : Fin 2, Fin 2) × Fin 2) ℝ,
        (mhsaLinearConvexObj X Y squaredFrobLoss (1 / 2) Z : EReal)) =
      ⨅ Z_blk : ∀ _ : Fin 2, Matrix (Fin 2 × (Σ _ : Fin 2, Fin 2)) (Fin 2 × Fin 2) ℝ,
        (mhsaBlockDiagConvexObj X Y squaredFrobLoss (1 / 2) Z_blk : EReal)) := by
  intro X Y
  have hg0 : gramMatrix (X 0) ⟨0, 0⟩ ⟨0, 0⟩ ≠ 0 := by
    rw [gramMatrix_apply, Fin.sum_univ_two]; norm_num [X]
  have hg1 : gramMatrix (X 0) ⟨1, 0⟩ ⟨1, 0⟩ ≠ 0 := by
    rw [gramMatrix_apply, Fin.sum_univ_two]; norm_num [X]
  have hUncorr (i b₁ b₂ k ℓ : Fin 2) (hb : b₁ ≠ b₂) : gramMatrix (X i) ⟨b₁, k⟩ ⟨b₂, ℓ⟩ = 0 := by
    rw [gramMatrix_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases ht : t = b₁
    · subst ht; simp [X, hb]
    · simp [X, ht]
  have hm : min (Fintype.card (Σ _ : Fin 2, Fin 2) ^ 2)
      (Fintype.card (Σ _ : Fin 2, Fin 2) * Fintype.card (Fin 2)) ≤ 8 := by simp [Fintype.card_sigma]
  exact ⟨hg0, hg1, hUncorr,
    cor_lin_attention X Y squaredFrobLoss hUncorr (by norm_num) (m := 8) hm⟩

/-- Concrete non-degenerate `Fin 2` multi-sample, multi-token, multi-feature, multi-class
instantiation of linear MLP-Mixer (`m = 4`), ReLU MLP-Mixer (`m = 8`), ReLU PoolFormer (`m = 8`),
and ReLU FNet (`m = 8`) strong duality under `squaredFrobLoss` and `β = 1 / 2`. -/
theorem nonvacuity_mlpmixer_poolformer_fnet :
    let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 2], ![0, 1]], Matrix.of ![![2, -1], ![1, 3]]]
    let Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 0], ![-1, 2]], Matrix.of ![![0, 1], ![2, -1]]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![0, 1]]
    let F_s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    let F_d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    X 0 ≠ 0 ∧ X 0 ≠ X 1 ∧
    (primalWeightDecayVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ W₁ * X_i)
          X Y squaredFrobLoss (1 / 2) 4 =
        primalRescaledVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ W₁ * X_i)
          X Y squaredFrobLoss (1 / 2) 4 ∧
      primalRescaledVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ W₁ * X_i)
          X Y squaredFrobLoss (1 / 2) 4 =
        linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y squaredFrobLoss (1 / 2) ∧
      linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y squaredFrobLoss (1 / 2) =
        linearArchConvexVal (mixerLinearPermMap ∘ X) Y squaredFrobLoss (1 / 2) ∧
      linearArchConvexVal (mixerLinearUnpermMap ∘ X) Y squaredFrobLoss (1 / 2) =
        fenchelDualVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ W₁ * X_i)
          X Y squaredFrobLoss (1 / 2)) ∧
    (primalWeightDecayVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ reluMatrix (W₁ * X_i))
          X Y squaredFrobLoss (1 / 2) 8 =
        primalRescaledVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ reluMatrix (W₁ * X_i))
          X Y squaredFrobLoss (1 / 2) 8 ∧
      primalRescaledVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ reluMatrix (W₁ * X_i))
          X Y squaredFrobLoss (1 / 2) 8 =
        reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y squaredFrobLoss (1 / 2) ∧
      reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y squaredFrobLoss (1 / 2) =
        reluArchConvexVal (mixerReluPermPsi X) (mixerStackedKron X) Y squaredFrobLoss (1 / 2) ∧
      reluArchConvexVal (mixerReluUnpermPsi X) (mixerStackedKron X) Y squaredFrobLoss (1 / 2) =
        fenchelDualVal (fun X_i (W₁ : Matrix (Fin 2) (Fin 2) ℝ) ↦ reluMatrix (W₁ * X_i))
          X Y squaredFrobLoss (1 / 2)) ∧
    (⨅ W : (Fin 8 → Fin 2 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        (permuteformerPrimalObj (poolFormerTransform P) X Y squaredFrobLoss reluVec (1 / 2)
          W.1 W.2 : EReal)) =
      reluArchConvexVal
        (fun i b ↦ permuteformerLin (diagMask (fun r₀ : Fin 2 ↦ b (i, r₀)) * (P * X i)))
        (permuteformerStackedData (poolFormerTransform P) X) Y squaredFrobLoss (1 / 2) ∧
    (⨅ W : (Fin 8 → Fin 2 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        (permuteformerPrimalObj (fnetTransform F_s F_d) X Y squaredFrobLoss reluVec (1 / 2)
          W.1 W.2 : EReal)) =
      reluArchConvexVal
        (fun i b ↦ permuteformerLin (diagMask (fun r₀ : Fin 2 ↦ b (i, r₀)) * (F_s * X i * F_dᵀ)))
        (permuteformerStackedData (fnetTransform F_s F_d) X) Y squaredFrobLoss (1 / 2) := by
  intro X Y P F_s F_d
  have hX0 : X 0 ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [X] at h00
  have hX01 : X 0 ≠ X 1 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [X] at h00
  exact ⟨hX0, hX01,
    mixerLinear_duality_chain X Y squaredFrobLoss (fun i ↦ convexOn_squaredFrobLoss (Y i))
      (by norm_num) (m := 4) (by decide),
    mixerRelu_duality_chain X Y squaredFrobLoss (fun i ↦ convexOn_squaredFrobLoss (Y i))
      (by norm_num) (m := 8) (by decide),
    poolFormer_relu_primal_eq_convex X Y squaredFrobLoss P (by norm_num) (m := 8) (by decide),
    fnet_relu_primal_eq_convex X Y squaredFrobLoss F_s F_d (by norm_num) (m := 8) (by decide)⟩

/-- Concrete two-dimensional spatial torus (`S = ZMod 2 × ZMod 2`, `4` tokens) instantiation of
four-way ReLU FNO strong duality (`m = 16`) and ReLU B-FNO primal–convex equivalence (`m = 16`)
under `squaredFrobLoss` and `β = 1 / 2`. -/
theorem nonvacuity_fno_and_bfno_2d :
    let X : Fin 2 → Matrix (ZMod 2 × ZMod 2) (Fin 2) ℝ :=
      fun i ↦ Matrix.of fun p k ↦ if p = (0, 0) then ((i.1 : ℝ) + (k.1 : ℝ) + 1) else 0
    let Y_fno : Fin 2 → Matrix (ZMod 2 × ZMod 2) (Fin 2) ℝ :=
      fun i ↦ Matrix.of fun p c₀ ↦ if p = (0, 0) ∧ c₀ = i then 1 else 0
    let X_blk : Fin 2 → Fin 2 → Matrix (ZMod 2 × ZMod 2) (Fin 2) ℝ := fun i b ↦
      Matrix.of fun p k ↦ if p = (0, 0) then ((i.1 : ℝ) + (b.1 : ℝ) + (k.1 : ℝ) + 1) else 0
    let Y_bfno : Fin 2 → Matrix (ZMod 2 × ZMod 2) (Fin 2 × Fin 2) ℝ :=
      fun i ↦ Matrix.of fun p bc ↦ if p = (0, 0) ∧ bc.1 = i then 1 else 0
    X 0 ≠ 0 ∧ X_blk 0 0 ≠ 0 ∧
    (primalWeightDecayVal fnoReluAct X Y_fno squaredFrobLoss (1 / 2) 16 =
        primalRescaledVal fnoReluAct X Y_fno squaredFrobLoss (1 / 2) 16 ∧
      primalRescaledVal fnoReluAct X Y_fno squaredFrobLoss (1 / 2) 16 =
        reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y_fno squaredFrobLoss (1 / 2) ∧
      reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y_fno squaredFrobLoss (1 / 2) =
        fenchelDualVal fnoReluAct X Y_fno squaredFrobLoss (1 / 2)) ∧
    (⨅ P : (Fin 2 → Fin 16 → (ZMod 2 × ZMod 2) × Fin 2 → ℝ) × (Fin 2 → Fin 16 → Fin 2 → ℝ),
        (bfnoPrimalObj (fun b i _ w ↦ reluVec (circShiftMat (X_blk i b) *ᵥ w)) Y_bfno
          squaredFrobLoss (1 / 2) P.1 P.2 : EReal)) =
      blockReluConvexVal (fun b ↦ fnoReluLinearMap fun i ↦ X_blk i b)
        (fun b ↦ fnoStackedCirc fun i ↦ X_blk i b) Y_bfno squaredFrobLoss (1 / 2) := by
  intro X Y_fno X_blk Y_bfno
  have hX0 : X 0 ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h (0, 0)) 0; norm_num [X] at h00
  have hXblk0 : X_blk 0 0 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h (0, 0)) 0; norm_num [X_blk] at h00
  have hm16 : Fintype.card (Fin 2) * Fintype.card (ZMod 2 × ZMod 2) * Fintype.card (Fin 2) ≤ 16 :=
    by simp [Fintype.card_prod, ZMod.card]
  exact ⟨hX0, hXblk0,
    theo_relu_fno_four_way_duality X Y_fno squaredFrobLoss
      (fun i ↦ convexOn_squaredFrobLoss (Y_fno i)) (by norm_num) (m := 16) hm16,
    theo_relu_bfno X_blk Y_bfno squaredFrobLoss (by norm_num) (m := 16) hm16⟩

private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :=
  ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix m n ℝ →ₗ[ℝ] ℝ).mkContinuous 1
    (fun A ↦ by change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_norm A)

@[simp] private lemma matrixEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) (A : Matrix m n ℝ) : matrixEntryCLM i j A = A i j := rfl

private noncomputable def prodFstEntryCLM {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] (i : m) (j : n) :=
  ({ toFun := fun P ↦ P.1 i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (Matrix m n ℝ × Matrix p q ℝ) →ₗ[ℝ] ℝ).mkContinuous 1 (fun P ↦ by
      change ‖P.1 i j‖ ≤ 1 * ‖P‖; rw [one_mul]
      exact (Matrix.norm_apply_le_norm P.1).trans (norm_fst_le P))

@[simp] private lemma prodFstEntryCLM_apply {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] (i : m) (j : n) (P : Matrix m n ℝ × Matrix p q ℝ) :
    prodFstEntryCLM i j P = P.1 i j := rfl

private noncomputable def prodSndEntryCLM {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] (i : p) (j : q) :=
  ({ toFun := fun P ↦ P.2 i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (Matrix m n ℝ × Matrix p q ℝ) →ₗ[ℝ] ℝ).mkContinuous 1 (fun P ↦ by
      change ‖P.2 i j‖ ≤ 1 * ‖P‖; rw [one_mul]
      exact (Matrix.norm_apply_le_norm P.2).trans (norm_snd_le P))

@[simp] private lemma prodSndEntryCLM_apply {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] (i : p) (j : q) (P : Matrix m n ℝ × Matrix p q ℝ) :
    prodSndEntryCLM i j P = P.2 i j := rfl

private lemma hasFDerivAt_sub_const_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E} (hg : HasFDerivAt g g' x) (c : ℝ) :
    HasFDerivAt (fun z ↦ (g z - c) ^ 2) ((2 * (g x - c)) • g') x := by
  have hsub : HasFDerivAt (fun z ↦ g z - c) g' x := hg.sub_const c
  exact ((hsub.mul hsub).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.mul_apply]; exact sq (g z - c))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp; ring)

/-- Concrete non-degenerate stationary point `(U₀, V₀) = (E_{00}, E_{00})` on `Fin 2 × Fin 1`
factors satisfying every hypothesis of `bm_globalMin_of_stationary_and_opNorm_grad_le`
(`U₀ V₀ᵀ ≠ 0`, zero Fréchet derivative of `bmNcvxObj`, and unit operator norm of the data-loss
gradient at `β = 1`), certifying simultaneous global optimality of `U₀ V₀ᵀ` and `(U₀, V₀)`. -/
theorem nonvacuity_burer_monteiro_stationary :
    let f : Unit → Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ LinearMap.id
    let Y : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.single 0 0 2
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.single 0 0 1
    let V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.single 0 0 1
    U₀ * V₀ᵀ ≠ 0 ∧
    HasFDerivAt (𝕜 := ℝ)
      (fun P : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
        bmNcvxObj f Y squaredFrobLoss 1 P.1 P.2) 0 (U₀, V₀) ∧
    l2OpNorm (∑ i : Unit, matrixGrad (fun Z ↦ squaredFrobLoss (f i Z) (Y i)) (U₀ * V₀ᵀ)) ≤ 1 ∧
    (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      bmOrigObj f Y squaredFrobLoss 1 (U₀ * V₀ᵀ) ≤ bmOrigObj f Y squaredFrobLoss 1 Z) ∧
    bmOrigObj f Y squaredFrobLoss 1 (U₀ * V₀ᵀ) = bmNcvxObj f Y squaredFrobLoss 1 U₀ V₀ ∧
    (∀ (U V : Matrix (Fin 2) (Fin 1) ℝ),
      bmNcvxObj f Y squaredFrobLoss 1 U₀ V₀ ≤ bmNcvxObj f Y squaredFrobLoss 1 U V) := by
  intro f Y U₀ V₀
  have hUV : U₀ * V₀ᵀ = Matrix.single 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, V₀, Matrix.mul_apply, Matrix.single_apply]
  have hUV_ne : U₀ * V₀ᵀ ≠ 0 := by
    rw [hUV]; intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00
  have hloss_fderiv : HasFDerivAt (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ squaredFrobLoss Z (Y ()))
      (-matrixEntryCLM 0 0) (U₀ * V₀ᵀ) := by
    have h00 := hasFDerivAt_sub_const_sq ((matrixEntryCLM 0 0).hasFDerivAt (x := U₀ * V₀ᵀ)) 2
    have h01 := hasFDerivAt_sub_const_sq ((matrixEntryCLM 0 1).hasFDerivAt (x := U₀ * V₀ᵀ)) 0
    have h10 := hasFDerivAt_sub_const_sq ((matrixEntryCLM 1 0).hasFDerivAt (x := U₀ * V₀ᵀ)) 0
    have h11 := hasFDerivAt_sub_const_sq ((matrixEntryCLM 1 1).hasFDerivAt (x := U₀ * V₀ᵀ)) 0
    have hsum := ((h00.add h01).add (h10.add h11)).const_mul (1 / 2 : ℝ)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun W ↦ ?_)
    · rw [squaredFrobLoss_def, frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Y]
    · simp [hUV]; ring
  have hstat : HasFDerivAt (𝕜 := ℝ)
      (fun P : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
        bmNcvxObj f Y squaredFrobLoss 1 P.1 P.2) 0 (U₀, V₀) := by
    have hu₀ := (prodFstEntryCLM (p := Fin 2) (q := Fin 1) 0 0).hasFDerivAt (x := (U₀, V₀))
    have hu₁ := (prodFstEntryCLM (p := Fin 2) (q := Fin 1) 1 0).hasFDerivAt (x := (U₀, V₀))
    have hv₀ := (prodSndEntryCLM (m := Fin 2) (n := Fin 1) 0 0).hasFDerivAt (x := (U₀, V₀))
    have hv₁ := (prodSndEntryCLM (m := Fin 2) (n := Fin 1) 1 0).hasFDerivAt (x := (U₀, V₀))
    have hd00 := hasFDerivAt_sub_const_sq (hu₀.mul hv₀) 2
    have hd01 := hasFDerivAt_sub_const_sq (hu₀.mul hv₁) 0
    have hd10 := hasFDerivAt_sub_const_sq (hu₁.mul hv₀) 0
    have hd11 := hasFDerivAt_sub_const_sq (hu₁.mul hv₁) 0
    have hru₀ := hasFDerivAt_sub_const_sq hu₀ 0
    have hru₁ := hasFDerivAt_sub_const_sq hu₁ 0
    have hrv₀ := hasFDerivAt_sub_const_sq hv₀ 0
    have hrv₁ := hasFDerivAt_sub_const_sq hv₁ 0
    have hcomb := (((hd00.add hd01).add (hd10.add hd11)).const_mul (1 / 2 : ℝ)).add
      (((hru₀.add hru₁).add (hrv₀.add hrv₁)).const_mul (1 / 2 : ℝ))
    refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun P ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun W ↦ ?_)
    · rw [bmNcvxObj_def, Fintype.sum_unique, squaredFrobLoss_def, frobNorm_sq, frobNorm_sq,
        frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [f, Y, Matrix.mul_apply]
    · change _ = (0 : ℝ); simp [U₀, V₀]; ring
  have hgrad_eq :
      (∑ i : Unit, matrixGrad (fun Z ↦ squaredFrobLoss (f i Z) (Y i)) (U₀ * V₀ᵀ)) =
        Matrix.diagonal ![-1, 0] := by
    have hf_eq : (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ squaredFrobLoss (f () Z) (Y ())) =
        (fun Z ↦ squaredFrobLoss Z (Y ())) := rfl
    rw [Fintype.sum_unique, hf_eq, matrixGrad_def]
    ext p q; rw [Matrix.of_apply, Matrix.diagonal_apply]
    exact (DFunLike.congr_fun hloss_fderiv.fderiv (Matrix.single p q 1)).trans
      (by fin_cases p <;> fin_cases q <;> simp)
  have hqual :
      l2OpNorm (∑ i : Unit, matrixGrad (fun Z ↦ squaredFrobLoss (f i Z) (Y i)) (U₀ * V₀ᵀ)) ≤ 1 := by
    rw [hgrad_eq]; refine (l2OpNorm_le_nuclearNorm _).trans ?_
    rw [Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num
  obtain ⟨hmin_orig, heq_val, hmin_ncvx⟩ :=
    bm_globalMin_of_stationary_and_opNorm_grad_le f Y squaredFrobLoss zero_le_one
      (fun _ ↦ convexOn_squaredFrobLoss (Y ())) (fun _ ↦ hloss_fderiv.differentiableAt) hstat hqual
  exact ⟨hUV_ne, hstat, hqual, hmin_orig, heq_val, hmin_ncvx⟩

end NonVacuityChecks

end Papers.arxiv_2205_08078
