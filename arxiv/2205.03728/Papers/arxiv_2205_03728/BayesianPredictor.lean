module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03728.Preliminaries

/-!
# Bayesian Predictor and Finite-Class Regret Bounds (`arXiv:2205.03728v1`, Section 2 & Appendix A)

Formalizes the Bayesian predictor (Algorithm 1 `\label{alg:1}`), the general posterior integral
log-loss bound (Lemma 2 `\label{lem1}`), its finite-index uniform-prior specialization, and the
$\log |\mathcal{G}|$ sequential minimax regret upper bound for finite classes of sequential and
static experts (Lemma 3 `\label{lem2}`) from Section 2 and Appendix A of
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **General measure-theoretic Bayesian predictor (Algorithm 1 & Lemma 2)**:
  `Papers.«arxiv-2205.03728».bayesWeight`,
  `Papers.«arxiv-2205.03728».bayesPrefixWeight`,
  `Papers.«arxiv-2205.03728».bayesStrategy`,
  `Papers.«arxiv-2205.03728».bernProb_bayesStrategy_mul_integral`,
  `Papers.«arxiv-2205.03728».seqProb_evalOnlineStrategy_bayesStrategy`,
  `Papers.«arxiv-2205.03728».sum_binaryLogLoss_bayesStrategy_le`.
- **Finite-index uniform-prior Bayesian predictor & Lemma 3**:
  `Papers.«arxiv-2205.03728».finBayesWeight`,
  `Papers.«arxiv-2205.03728».finBayesStrategy`,
  `Papers.«arxiv-2205.03728».finBayesStrategy_mem_Ioo`,
  `Papers.«arxiv-2205.03728».seqProb_evalOnlineStrategy_finBayesStrategy`,
  `Papers.«arxiv-2205.03728».sum_binaryLogLoss_finBayesStrategy_le`,
  `Papers.«arxiv-2205.03728».seqClassRegret_le_log_card`,
  `Papers.«arxiv-2205.03728».seqRegret_le_log_card`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - `\label{alg:1}` (lines 600–635): `bayesWeight`, `bayesStrategy`, `finBayesWeight`,
    `finBayesStrategy`.
  - `\label{lem1}` (lines 638–646, Appendix A lines 1111–1147):
    `sum_binaryLogLoss_bayesStrategy_le`, `sum_binaryLogLoss_finBayesStrategy_le`.
  - `\label{lem2}` (lines 652–655, Appendix A lines 1151–1170):
    `seqClassRegret_le_log_card`, `seqRegret_le_log_card`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. General Measure-Theoretic Bayesian Predictor (Algorithm 1 & Lemma 2) -/

/-- Prefix posterior weight $p_w(y^n \mid \mathbf{x}^n) =
\prod_{s < n} g_w(\mathbf{x}^s)^{y_s} (1 - g_w(\mathbf{x}^s))^{1 - y_s}$ in Algorithm 1
(`\label{alg:1}`). -/
def bayesWeight {T : ℕ} {X W : Type*} (g : W → SeqFun T X)
    (x : Fin T → X) (y : Fin T → Bool) (n : ℕ) (w : W) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < n),
    bernProb (g w s (prefixOf x s)) (y s)

@[simp, grind =]
lemma bayesWeight_zero {T : ℕ} {X W : Type*} (g : W → SeqFun T X)
    (x : Fin T → X) (y : Fin T → Bool) (w : W) :
    bayesWeight g x y 0 w = 1 := by
  simp [bayesWeight]

@[simp, grind =]
lemma bayesWeight_horizon {T : ℕ} {X W : Type*} (g : W → SeqFun T X)
    (x : Fin T → X) (y : Fin T → Bool) (w : W) :
    bayesWeight g x y T w = seqFunProb (g w) x y := by
  rw [seqFunProb_def, seqProb_def]
  dsimp [bayesWeight]
  congr 1
  ext s
  simp

/-- Step 6 update equation of Algorithm 1 (`\label{alg:1}`, line 613):
$p_w(y^{t+1} \mid \mathbf{x}^{t+1}) = \mathrm{bernProb}(g_w(\mathbf{x}^t), y_t) \,
p_w(y^t \mid \mathbf{x}^t)$. -/
lemma bayesWeight_succ {T : ℕ} {X W : Type*} (g : W → SeqFun T X)
    (x : Fin T → X) (y : Fin T → Bool) (t : Fin T) (w : W) :
    bayesWeight g x y (t.1 + 1) w =
      bernProb (g w t (prefixOf x t)) (y t) * bayesWeight g x y t.1 w := by
  dsimp [bayesWeight]
  have hFilter :
      Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1 + 1) =
        insert t (Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
  have htNotMem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1) := by
    simp
  rw [hFilter, Finset.prod_insert htNotMem]

lemma bayesWeight_nonneg {T : ℕ} {X W : Type*} {g : W → SeqFun T X}
    (hg : ∀ w t xPref, g w t xPref ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) (n : ℕ) (w : W) :
    0 ≤ bayesWeight g x y n w :=
  Finset.prod_nonneg fun s _ ↦ bernProb_nonneg (hg w s (prefixOf x s)) (y s)

lemma bayesWeight_le_one {T : ℕ} {X W : Type*} {g : W → SeqFun T X}
    (hg : ∀ w t xPref, g w t xPref ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) (n : ℕ) (w : W) :
    bayesWeight g x y n w ≤ 1 := by
  dsimp [bayesWeight]
  induction (Finset.univ.filter (fun s : Fin T ↦ s.1 < n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc
      bernProb (g w a (prefixOf x a)) (y a) * ∏ t ∈ s, bernProb (g w t (prefixOf x t)) (y t) ≤
          1 * ∏ t ∈ s, bernProb (g w t (prefixOf x t)) (y t) :=
        mul_le_mul_of_nonneg_right (bernProb_le_one (hg w a (prefixOf x a)) (y a))
          (Finset.prod_nonneg fun t _ ↦ bernProb_nonneg (hg w t (prefixOf x t)) (y t))
      _ ≤ 1 := by simpa using ih

/-- Prefix posterior weight expressed solely in terms of the round-`t` observable prefix
`xPref : Fin (t.1 + 1) → X` and `yPrev : Fin t.1 → Bool`. -/
def bayesPrefixWeight {T : ℕ} {X W : Type*} (g : W → SeqFun T X)
    (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool) (w : W) : ℝ :=
  ∏ s : Fin t.1,
    bernProb (g w ⟨s.1, Nat.lt_trans s.2 t.2⟩
      (fun u ↦ xPref ⟨u.1, Nat.lt_of_lt_of_le u.2 (Nat.succ_le_succ (Nat.le_of_lt s.2))⟩))
      (yPrev s)

lemma bayesPrefixWeight_eq_bayesWeight {T : ℕ} {X W : Type*} (g : W → SeqFun T X)
    (x : Fin T → X) (y : Fin T → Bool) (t : Fin T) (w : W) :
    bayesPrefixWeight g t (prefixOf x t) (strictPrefixOf y t) w =
      bayesWeight g x y t.1 w := by
  dsimp [bayesPrefixWeight, bayesWeight]
  let e : Fin t.1 ≃ {s : Fin T // s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1)} :=
    { toFun := fun s ↦ ⟨⟨s.1, Nat.lt_trans s.2 t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1.1, (Finset.mem_filter.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.prod_coe_sort (Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1))]
  exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

/-- The Bayesian predictor (Algorithm 1 `\label{alg:1}`, Step 4, line 609) with prior measure `μ`
over `W`:
$$\hat{y}_t = \frac{\int_{\mathcal{W}} g_w(\mathbf{x}^t) p_w(y^{t-1} \mid \mathbf{x}^{t-1})\,
\mathrm{d}\mu}{\int_{\mathcal{W}} p_w(y^{t-1} \mid \mathbf{x}^{t-1})\,\mathrm{d}\mu}.$$ -/
noncomputable def bayesStrategy {T : ℕ} {X W : Type*} [MeasurableSpace W]
    (g : W → SeqFun T X) (μ : Measure W) : OnlineStrategy T X Bool ℝ :=
  fun t xPref yPrev ↦
    (∫ w, g w t xPref * bayesPrefixWeight g t xPref yPrev w ∂μ) /
      (∫ w, bayesPrefixWeight g t xPref yPrev w ∂μ)

lemma evalOnlineStrategy_bayesStrategy {T : ℕ} {X W : Type*} [MeasurableSpace W]
    (g : W → SeqFun T X) (μ : Measure W) (x : Fin T → X) (y : Fin T → Bool) (t : Fin T) :
    evalOnlineStrategy (bayesStrategy g μ) x y t =
      (∫ w, g w t (prefixOf x t) * bayesWeight g x y t.1 w ∂μ) /
        (∫ w, bayesWeight g x y t.1 w ∂μ) := by
  simp only [evalOnlineStrategy_apply, bayesStrategy, bayesPrefixWeight_eq_bayesWeight]

/-- Single-step telescoping identity for the Bayesian predictor (Algorithm 1):
$\mathrm{bernProb}(\hat{y}_t, y_t) \int_{\mathcal{W}} p_w(y^{t-1} \mid \mathbf{x}^{t-1})\,
\mathrm{d}\mu = \int_{\mathcal{W}} p_w(y^t \mid \mathbf{x}^t)\,\mathrm{d}\mu$. -/
lemma bernProb_bayesStrategy_mul_integral {T : ℕ} {X W : Type*} [MeasurableSpace W]
    (g : W → SeqFun T X) (μ : Measure W) (x : Fin T → X) (y : Fin T → Bool) (t : Fin T)
    (hIntWeight : Integrable (fun w ↦ bayesWeight g x y t.1 w) μ)
    (hIntProd : Integrable (fun w ↦ g w t (prefixOf x t) * bayesWeight g x y t.1 w) μ)
    (hDenom : (∫ w, bayesWeight g x y t.1 w ∂μ) ≠ 0) :
    bernProb (evalOnlineStrategy (bayesStrategy g μ) x y t) (y t) *
        (∫ w, bayesWeight g x y t.1 w ∂μ) =
      ∫ w, bayesWeight g x y (t.1 + 1) w ∂μ := by
  rw [evalOnlineStrategy_bayesStrategy]
  have hStep : ∀ w, bayesWeight g x y (t.1 + 1) w =
      bernProb (g w t (prefixOf x t)) (y t) * bayesWeight g x y t.1 w :=
    bayesWeight_succ g x y t
  simp_rw [hStep]
  cases hy : y t
  · simp only [bernProb_false]
    have hSub : (fun w ↦ (1 - g w t (prefixOf x t)) * bayesWeight g x y t.1 w) =
        (fun w ↦ bayesWeight g x y t.1 w - g w t (prefixOf x t) * bayesWeight g x y t.1 w) := by
      ext w; ring
    rw [hSub, integral_sub hIntWeight hIntProd]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hDenom]
  · simp only [bernProb_true, div_mul_cancel₀ _ hDenom]

/-- Telescoping likelihood identity for the Bayesian predictor (Algorithm 1):
$P_{\hat{y}^T}(y^T \mid \mathbf{x}^T) =
\frac{\int_{\mathcal{W}} p_w(y^T \mid \mathbf{x}^T)\,\mathrm{d}\mu}
{\int_{\mathcal{W}} 1\,\mathrm{d}\mu}$. -/
theorem seqProb_evalOnlineStrategy_bayesStrategy {T : ℕ} {X W : Type*} [MeasurableSpace W]
    (g : W → SeqFun T X) (μ : Measure W) (x : Fin T → X) (y : Fin T → Bool)
    (hIntWeight : ∀ n ≤ T, Integrable (fun w ↦ bayesWeight g x y n w) μ)
    (hIntProd : ∀ t : Fin T,
      Integrable (fun w ↦ g w t (prefixOf x t) * bayesWeight g x y t.1 w) μ)
    (hDenom : ∀ n ≤ T, (∫ w, bayesWeight g x y n w ∂μ) ≠ 0) :
    seqProb (evalOnlineStrategy (bayesStrategy g μ) x y) y =
      (∫ w, seqFunProb (g w) x y ∂μ) / (∫ _ : W, (1 : ℝ) ∂μ) := by
  have hTelescope : ∀ n ≤ T,
      (∏ t ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < n),
        bernProb (evalOnlineStrategy (bayesStrategy g μ) x y t) (y t)) *
        (∫ _ : W, (1 : ℝ) ∂μ) =
      ∫ w, bayesWeight g x y n w ∂μ := by
    intro n hn
    induction n with
    | zero =>
      simp
    | succ m ih =>
      have hm : m < T := hn
      let t : Fin T := ⟨m, hm⟩
      have hFilter :
          Finset.univ.filter (fun s : Fin T ↦ s.1 < m + 1) =
            insert t (Finset.univ.filter (fun s : Fin T ↦ s.1 < m)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, t, or_comm]
      have htNotMem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s.1 < m) := by
        simp [t]
      rw [hFilter, Finset.prod_insert htNotMem, mul_assoc, ih hm.le]
      exact bernProb_bayesStrategy_mul_integral g μ x y t
        (hIntWeight m hm.le) (hIntProd t) (hDenom m hm.le)
  have hT := hTelescope T le_rfl
  have hUniv : Finset.univ.filter (fun s : Fin T ↦ s.1 < T) = Finset.univ := by
    ext s; simp
  rw [hUniv] at hT
  simp_rw [bayesWeight_horizon] at hT
  rw [seqProb_def]
  rw [eq_div_iff (by simpa using hDenom 0 (Nat.zero_le T))]
  exact hT

/-- Lemma 2 (`\label{lem1}`, lines 638–646 & Appendix A lines 1111–1147): for any reference class
$\mathcal{G} = \{g_w : w \in \mathcal{W}\}$ and prior measure $\mu$ on $\mathcal{W}$, the Bayesian
prediction rule $\hat{y}_t$ of Algorithm 1 satisfies
$$\sum_{t=1}^T \ell(\hat{y}_t, y_t) \le
-\log \frac{\int_{\mathcal{W}} p_w(y^T \mid \mathbf{x}^T)\,\mathrm{d}\mu}
{\int_{\mathcal{W}} 1\,\mathrm{d}\mu}.$$ -/
theorem sum_binaryLogLoss_bayesStrategy_le {T : ℕ} {X W : Type*} [MeasurableSpace W]
    (g : W → SeqFun T X) (μ : Measure W) (x : Fin T → X) (y : Fin T → Bool)
    (hIntWeight : ∀ n ≤ T, Integrable (fun w ↦ bayesWeight g x y n w) μ)
    (hIntProd : ∀ t : Fin T,
      Integrable (fun w ↦ g w t (prefixOf x t) * bayesWeight g x y t.1 w) μ)
    (hPosWeight : ∀ n ≤ T, 0 < ∫ w, bayesWeight g x y n w ∂μ) :
    (∑ t : Fin T, binaryLogLoss (evalOnlineStrategy (bayesStrategy g μ) x y t) (y t)) ≤
      -Real.log ((∫ w, seqFunProb (g w) x y ∂μ) / (∫ _ : W, (1 : ℝ) ∂μ)) := by
  have hPosPred : ∀ t : Fin T,
      0 < bernProb (evalOnlineStrategy (bayesStrategy g μ) x y t) (y t) := by
    intro t
    have hMul := bernProb_bayesStrategy_mul_integral g μ x y t
      (hIntWeight t.1 t.2.le) (hIntProd t) (hPosWeight t.1 t.2.le).ne'
    have hProdPos : 0 < bernProb (evalOnlineStrategy (bayesStrategy g μ) x y t) (y t) *
        (∫ w, bayesWeight g x y t.1 w ∂μ) := by
      rw [hMul]
      exact hPosWeight (t.1 + 1) t.2
    exact pos_of_mul_pos_left hProdPos (hPosWeight t.1 t.2.le).le
  rw [sum_binaryLogLoss_eq_neg_log_seqProb hPosPred,
    seqProb_evalOnlineStrategy_bayesStrategy g μ x y hIntWeight hIntProd
      (fun n hn ↦ (hPosWeight n hn).ne')]

/-! ### 2. Finite-Index Bayesian Predictor and Lemma 3 (`\label{lem2}`) -/

/-- Finite-index Bayesian posterior weight for a finite index set `W : Finset α` with uniform
counting weights. -/
def finBayesWeight {T : ℕ} {X α : Type*} (g : α → SeqFun T X)
    (x : Fin T → X) (y : Fin T → Bool) (n : ℕ) (w : α) : ℝ :=
  bayesWeight g x y n w

/-- Finite-index Bayesian prediction strategy (Algorithm 1 with uniform prior over a finite index
set `W : Finset α`):
$$\hat{y}_t = \frac{\sum_{w \in W} g_w(\mathbf{x}^t) p_w(y^{t-1} \mid \mathbf{x}^{t-1})}
{\sum_{w \in W} p_w(y^{t-1} \mid \mathbf{x}^{t-1})}.$$ -/
noncomputable def finBayesStrategy {T : ℕ} {X α : Type*} (W : Finset α)
    (g : α → SeqFun T X) : OnlineStrategy T X Bool ℝ :=
  fun t xPref yPrev ↦
    (∑ w ∈ W, g w t xPref * bayesPrefixWeight g t xPref yPrev w) /
      (∑ w ∈ W, bayesPrefixWeight g t xPref yPrev w)

lemma evalOnlineStrategy_finBayesStrategy {T : ℕ} {X α : Type*} (W : Finset α)
    (g : α → SeqFun T X) (x : Fin T → X) (y : Fin T → Bool) (t : Fin T) :
    evalOnlineStrategy (finBayesStrategy W g) x y t =
      (∑ w ∈ W, g w t (prefixOf x t) * bayesWeight g x y t.1 w) /
        (∑ w ∈ W, bayesWeight g x y t.1 w) := by
  simp only [evalOnlineStrategy_apply, finBayesStrategy, bayesPrefixWeight_eq_bayesWeight]

lemma finBayesStrategy_mem_Ioo {T : ℕ} {X α : Type*} {W : Finset α} (hW : W.Nonempty)
    {g : α → SeqFun T X} (hg : ∀ w ∈ W, ∀ t xPref, g w t xPref ∈ Set.Ioo (0 : ℝ) 1)
    (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool) :
    finBayesStrategy W g t xPref yPrev ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp [finBayesStrategy]
  have hWeightPos : ∀ w ∈ W, 0 < bayesPrefixWeight g t xPref yPrev w := by
    intro w hw
    exact Finset.prod_pos fun s _ ↦ bernProb_pos (hg w hw _ _) (yPrev s)
  have hDenomPos : 0 < ∑ w ∈ W, bayesPrefixWeight g t xPref yPrev w :=
    Finset.sum_pos hWeightPos hW
  refine ⟨div_pos ?_ hDenomPos, (div_lt_one hDenomPos).mpr ?_⟩
  · refine Finset.sum_pos (fun w hw ↦ ?_) hW
    exact mul_pos (hg w hw t xPref).1 (hWeightPos w hw)
  · refine Finset.sum_lt_sum_of_nonempty hW fun w hw ↦ ?_
    exact mul_lt_of_lt_one_left (hWeightPos w hw) (hg w hw t xPref).2

/-- Telescoping likelihood identity for the finite-class Bayesian predictor with uniform prior:
$P_{\hat{y}^T}(y^T \mid \mathbf{x}^T) = \frac{1}{|W|} \sum_{w \in W} p_w(y^T \mid \mathbf{x}^T)$. -/
theorem seqProb_evalOnlineStrategy_finBayesStrategy {T : ℕ} {X α : Type*} {W : Finset α}
    (hW : W.Nonempty) {g : α → SeqFun T X}
    (hg : ∀ w ∈ W, ∀ t xPref, g w t xPref ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) :
    seqProb (evalOnlineStrategy (finBayesStrategy W g) x y) y =
      (∑ w ∈ W, seqFunProb (g w) x y) / W.card := by
  have hDenomPos : ∀ n ≤ T, 0 < ∑ w ∈ W, bayesWeight g x y n w := by
    intro n _
    refine Finset.sum_pos (fun w hw ↦ ?_) hW
    exact Finset.prod_pos fun s _ ↦ bernProb_pos (hg w hw s (prefixOf x s)) (y s)
  have hStep : ∀ t : Fin T,
      bernProb (evalOnlineStrategy (finBayesStrategy W g) x y t) (y t) *
        (∑ w ∈ W, bayesWeight g x y t.1 w) =
      ∑ w ∈ W, bayesWeight g x y (t.1 + 1) w := by
    intro t
    rw [evalOnlineStrategy_finBayesStrategy]
    simp_rw [bayesWeight_succ]
    have hD := (hDenomPos t.1 t.2.le).ne'
    cases hy : y t
    · simp only [bernProb_false]
      have hSub : ∀ w, (1 - g w t (prefixOf x t)) * bayesWeight g x y t.1 w =
          bayesWeight g x y t.1 w - g w t (prefixOf x t) * bayesWeight g x y t.1 w := by
        intro w; ring
      simp_rw [hSub, Finset.sum_sub_distrib]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hD]
    · simp only [bernProb_true, div_mul_cancel₀ _ hD]
  have hTelescope : ∀ n ≤ T,
      (∏ t ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < n),
        bernProb (evalOnlineStrategy (finBayesStrategy W g) x y t) (y t)) * W.card =
      ∑ w ∈ W, bayesWeight g x y n w := by
    intro n hn
    induction n with
    | zero =>
      simp
    | succ m ih =>
      have hm : m < T := hn
      let t : Fin T := ⟨m, hm⟩
      have hFilter :
          Finset.univ.filter (fun s : Fin T ↦ s.1 < m + 1) =
            insert t (Finset.univ.filter (fun s : Fin T ↦ s.1 < m)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, t, or_comm]
      have htNotMem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s.1 < m) := by
        simp [t]
      rw [hFilter, Finset.prod_insert htNotMem, mul_assoc, ih hm.le]
      exact hStep t
  have hT := hTelescope T le_rfl
  have hUniv : Finset.univ.filter (fun s : Fin T ↦ s.1 < T) = Finset.univ := by
    ext s; simp
  rw [hUniv] at hT
  simp_rw [bayesWeight_horizon] at hT
  rw [seqProb_def]
  have hCardNe : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.card_pos.ne'
  rw [eq_div_iff hCardNe]
  exact hT

/-- Finite-index specialization of Lemma 2 (`\label{lem1}`):
$\sum_{t=1}^T \ell(\hat{y}_t, y_t) \le -\log\left(\frac{1}{|W|} \sum_{w \in W}
p_w(y^T \mid \mathbf{x}^T)\right)$. -/
theorem sum_binaryLogLoss_finBayesStrategy_le {T : ℕ} {X α : Type*} {W : Finset α}
    (hW : W.Nonempty) {g : α → SeqFun T X}
    (hg : ∀ w ∈ W, ∀ t xPref, g w t xPref ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) :
    (∑ t : Fin T, binaryLogLoss (evalOnlineStrategy (finBayesStrategy W g) x y t) (y t)) ≤
      -Real.log ((∑ w ∈ W, seqFunProb (g w) x y) / W.card) := by
  have hPosPred : ∀ t : Fin T,
      0 < bernProb (evalOnlineStrategy (finBayesStrategy W g) x y t) (y t) :=
    fun t ↦ bernProb_pos (finBayesStrategy_mem_Ioo hW hg t _ _) (y t)
  rw [sum_binaryLogLoss_eq_neg_log_seqProb hPosPred,
    seqProb_evalOnlineStrategy_finBayesStrategy hW hg x y]

/-- Lemma 3 (`\label{lem2}`, line 652 & Appendix A lines 1151–1170) for any finite class of
sequential experts $\mathcal{G}$: $r_T^a(\mathcal{G}) \le \log |\mathcal{G}|$. -/
theorem seqClassRegret_le_log_card {T : ℕ} {X : Type*} [Nonempty X]
    (G : Finset (SeqFun T X)) (hG : G.Nonempty)
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1) :
    seqClassRegret T (G : Set (SeqFun T X)) ≤ Real.log G.card := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hT : T = 0
  · subst hT
    have hCard : (1 : ℝ) ≤ G.card := Nat.one_le_cast.mpr hG.card_pos
    have hLogNonneg : 0 ≤ Real.log G.card := Real.log_nonneg hCard
    have hReg0 : seqClassRegret 0 (G : Set (SeqFun 0 X)) ≤ 0 := by
      refine seqClassRegret_le_of_strategy (Finset.coe_nonempty.mpr hG)
        (by intro g hg; exact hG_bound g hg)
        (fun t _ _ ↦ Fin.elim0 t) (fun t _ _ ↦ Fin.elim0 t) fun x y g _ ↦ ?_
      simp [seqFunProb_def, seqProb_def]
    linarith
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    let α := min (1 / 2 : ℝ) (δ / (2 * T))
    have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hδ (by linarith))
    let gTrunc : SeqFun T X → SeqFun T X :=
      fun g t xPref ↦ (g t xPref + α) / (1 + 2 * α)
    have hgTrunc_mem : ∀ g ∈ G, ∀ t xPref, gTrunc g t xPref ∈ Set.Ioo (0 : ℝ) 1 := by
      intro g hg t xPref
      have h01 := hG_bound g hg t xPref
      dsimp [gTrunc]
      refine ⟨div_pos (by linarith [h01.1]) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith [h01.2])⟩
    have hStepBound : ∀ g ∈ G, ∀ (x : Fin T → X) (y : Fin T → Bool) (t : Fin T),
        bernProb (g t (prefixOf x t)) (y t) ≤
          (1 + 2 * α) * bernProb (gTrunc g t (prefixOf x t)) (y t) := by
      intro g hg x y t
      have h01 := hG_bound g hg t (prefixOf x t)
      dsimp [gTrunc]
      cases y t
      · simp only [bernProb_false]
        have hEq : (1 + 2 * α) * (1 - (g t (prefixOf x t) + α) / (1 + 2 * α)) =
            1 - g t (prefixOf x t) + α := by
          have hne : (1 : ℝ) + 2 * α ≠ 0 := by linarith
          field_simp
          ring
        linarith
      · simp only [bernProb_true]
        have hEq : (1 + 2 * α) * ((g t (prefixOf x t) + α) / (1 + 2 * α)) =
            g t (prefixOf x t) + α :=
          mul_div_cancel₀ _ (by linarith)
        linarith
    have hProdBound : ∀ g ∈ G, ∀ (x : Fin T → X) (y : Fin T → Bool),
        seqFunProb g x y ≤ (1 + 2 * α) ^ T * seqFunProb (gTrunc g) x y := by
      intro g hg x y
      rw [seqFunProb_def, seqFunProb_def, seqProb_def, seqProb_def]
      have hInd : ∀ s : Finset (Fin T),
          (∏ t ∈ s, bernProb (g t (prefixOf x t)) (y t)) ≤
            ∏ t ∈ s, ((1 + 2 * α) * bernProb (gTrunc g t (prefixOf x t)) (y t)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hStepBound g hg x y a) ih
            (Finset.prod_nonneg fun t _ ↦ bernProb_nonneg (hG_bound g hg t _) _)
            (mul_nonneg (by linarith)
              (bernProb_nonneg ⟨(hgTrunc_mem g hg a _).1.le, (hgTrunc_mem g hg a _).2.le⟩ _))
      calc
        ∏ t : Fin T, bernProb (g t (prefixOf x t)) (y t) ≤
            ∏ t : Fin T, ((1 + 2 * α) * bernProb (gTrunc g t (prefixOf x t)) (y t)) :=
          hInd Finset.univ
        _ = (1 + 2 * α) ^ T * ∏ t : Fin T, bernProb (gTrunc g t (prefixOf x t)) (y t) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hRegretLe :
        seqClassRegret T (G : Set (SeqFun T X)) ≤ Real.log G.card + 2 * α * T := by
      refine seqClassRegret_le_of_strategy (Finset.coe_nonempty.mpr hG)
        (by intro g hg; exact hG_bound g hg)
        (finBayesStrategy G gTrunc)
        (fun t xPref yPrev ↦ finBayesStrategy_mem_Ioo hG hgTrunc_mem t xPref yPrev)
        fun x y g hg ↦ ?_
      rw [seqProb_evalOnlineStrategy_finBayesStrategy hG hgTrunc_mem x y]
      have hSumGe : seqFunProb (gTrunc g) x y ≤ ∑ w ∈ G, seqFunProb (gTrunc w) x y :=
        Finset.single_le_sum
          (fun w hw ↦ seqFunProb_nonneg (fun t xPref ↦
            ⟨(hgTrunc_mem w hw t xPref).1.le, (hgTrunc_mem w hw t xPref).2.le⟩) x y) hg
      have hCardPos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
      have hExpCard : Real.exp (Real.log G.card + 2 * α * T) =
          G.card * Real.exp (2 * α * T) := by
        rw [Real.exp_add, Real.exp_log hCardPos]
      rw [hExpCard]
      have hPowLeExp : (1 + 2 * α) ^ T ≤ Real.exp (2 * α * T) := by
        calc
          (1 + 2 * α) ^ T ≤ (Real.exp (2 * α)) ^ T :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * α)]) T
          _ = Real.exp (2 * α * T) := by
            rw [← Real.exp_nat_mul, mul_comm]
      calc
        seqFunProb g x y ≤ (1 + 2 * α) ^ T * seqFunProb (gTrunc g) x y := hProdBound g hg x y
        _ ≤ Real.exp (2 * α * T) * seqFunProb (gTrunc g) x y :=
          mul_le_mul_of_nonneg_right hPowLeExp
            (seqFunProb_nonneg (fun t xPref ↦
              ⟨(hgTrunc_mem g hg t xPref).1.le, (hgTrunc_mem g hg t xPref).2.le⟩) x y)
        _ ≤ Real.exp (2 * α * T) * (∑ w ∈ G, seqFunProb (gTrunc w) x y) :=
          mul_le_mul_of_nonneg_left hSumGe (Real.exp_pos _).le
        _ = (G.card * Real.exp (2 * α * T)) *
              ((∑ w ∈ G, seqFunProb (gTrunc w) x y) / G.card) := by
          field_simp [hCardPos.ne']
    have h2αT : 2 * α * T ≤ δ := by
      have : α ≤ δ / (2 * T) := min_le_right _ _
      have h2T : (0 : ℝ) < 2 * T := by linarith
      have := (le_div_iff₀ h2T).mp this
      linarith
    linarith

/-- Lemma 3 (`\label{lem2}`, line 652) specialized to any finite class of static experts
$\mathcal{H}$: $r_T^a(\mathcal{H}) \le \log |\mathcal{H}|$. -/
theorem seqRegret_le_log_card {T : ℕ} {X : Type*} [Nonempty X]
    (H : Finset (X → ℝ)) (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    seqRegret T (H : Set (X → ℝ)) ≤ Real.log H.card := by
  classical
  let G : Finset (SeqFun T X) := H.image ofStaticFun
  have hG : G.Nonempty := hH.image ofStaticFun
  have hCoe : (G : Set (SeqFun T X)) = ofStaticFun '' (H : Set (X → ℝ)) := Finset.coe_image
  rw [← seqClassRegret_image_ofStaticFun, ← hCoe]
  refine (seqClassRegret_le_log_card G hG ?_).trans ?_
  · intro g hg t xPref
    rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
    exact hH_bound h hh _
  · exact Real.log_le_log (Nat.cast_pos.mpr hG.card_pos)
      (Nat.cast_le.mpr Finset.card_image_le)

end Papers.arxiv_2205_03728
