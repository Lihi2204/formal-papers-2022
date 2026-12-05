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

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2205_03728.SequentialGames

/-!
# Logarithmic Loss, Shtarkov Sum, and Minimax Regret (`arXiv:2205.03728v1`, Sections 1–2)

Formalizes the logarithmic loss function, Bernoulli sequential likelihoods, static and sequential
expert classes, the Shtarkov sum representation of fixed-design minimax regret (Equation (5)
`\label{eq-shtarkov}`), sequential minimax regret under logarithmic loss, Lemma 1
(`\label{th-general}`) specialized to logarithmic loss, and the constructive online-strategy upper
bound principle from Sections 1–2 of
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Logarithmic loss, sequential functions, likelihoods & Shtarkov sum**:
  `Papers.«arxiv-2205.03728».labelToReal`, `Papers.«arxiv-2205.03728».logLoss`,
  `Papers.«arxiv-2205.03728».binaryLogLoss`, `Papers.«arxiv-2205.03728».bernProb`,
  `Papers.«arxiv-2205.03728».SeqFun`, `Papers.«arxiv-2205.03728».ofStaticFun`,
  `Papers.«arxiv-2205.03728».seqProb`, `Papers.«arxiv-2205.03728».seqFunProb`,
  `Papers.«arxiv-2205.03728».expertProb`,
  `Papers.«arxiv-2205.03728».sum_seqProb_evalFixedStrategy`,
  `Papers.«arxiv-2205.03728».sum_expertProb`, `Papers.«arxiv-2205.03728».sum_seqFunProb`,
  `Papers.«arxiv-2205.03728».shtarkovSum`, `Papers.«arxiv-2205.03728».seqShtarkovSum`.
- **Log-loss minimax regret, Equation (5), Lemma 1 & strategy upper bounds**:
  `Papers.«arxiv-2205.03728».pointwiseRegret`,
  `Papers.«arxiv-2205.03728».pointwiseRegret_eq_generalPointwiseRegret`,
  `Papers.«arxiv-2205.03728».seqRatioGiven`, `Papers.«arxiv-2205.03728».seqRatio`,
  `Papers.«arxiv-2205.03728».seqRatioGiven_eq_sum`,
  `Papers.«arxiv-2205.03728».iInf_fixedStrategy_ratio_eq_sum`,
  `Papers.«arxiv-2205.03728».fixedDesignRegretGiven`,
  `Papers.«arxiv-2205.03728».fixedDesignRegret`,
  `Papers.«arxiv-2205.03728».seqRegretGiven`, `Papers.«arxiv-2205.03728».seqRegret`,
  `Papers.«arxiv-2205.03728».seqClassRegret`,
  `Papers.«arxiv-2205.03728».fixedDesignRegretGiven_eq_iInf_iSup_pointwiseRegret`,
  `Papers.«arxiv-2205.03728».seqRegret_eq_seqGame_pointwiseRegret`,
  `Papers.«arxiv-2205.03728».fixedDesignRegretGiven_eq_log_shtarkovSum`,
  `Papers.«arxiv-2205.03728».fixedDesignRegret_eq_iSup_log_shtarkovSum`,
  `Papers.«arxiv-2205.03728».seqRegretGiven_eq_fixedDesignRegretGiven`,
  `Papers.«arxiv-2205.03728».fixedDesignRegret_le_seqRegret`,
  `Papers.«arxiv-2205.03728».log_shtarkovSum_le_fixedDesignRegret`,
  `Papers.«arxiv-2205.03728».log_shtarkovSum_le_seqRegret`,
  `Papers.«arxiv-2205.03728».seqClassRegret_le_of_strategy`,
  `Papers.«arxiv-2205.03728».seqRegret_le_of_strategy`,
  `Papers.«arxiv-2205.03728».seqRegret_le_mul_log_two`,
  `Papers.«arxiv-2205.03728».seqRegret_le_horizon`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - `\label{logloss}` (line 274): `logLoss`, `binaryLogLoss`.
  - `\label{eq-regret-fd1}` (line 298): `fixedDesignRegretGiven`,
    `fixedDesignRegretGiven_eq_iInf_iSup_pointwiseRegret`.
  - `\label{eq-mx}` (line 304): `fixedDesignRegret`.
  - `\label{eq-regret-fxm}` (line 321): `seqRegret`, `seqClassRegret`,
    `seqRegret_eq_seqGame_pointwiseRegret`.
  - `\label{th-general}` (lines 554–565): `seqRegretGiven_eq_fixedDesignRegretGiven`,
    `fixedDesignRegret_le_seqRegret`.
  - `\label{eq-shtarkov}` (lines 576–582): `shtarkovSum`,
    `fixedDesignRegretGiven_eq_log_shtarkovSum`, `fixedDesignRegret_eq_iSup_log_shtarkovSum`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. Logarithmic Loss, Sequential Functions, Likelihoods, and Shtarkov Sum -/

/-- Embedding of boolean labels `{false, true}` into `{0, 1} ⊂ ℝ`. -/
def labelToReal (y : Bool) : ℝ :=
  if y then 1 else 0

@[simp, grind =]
lemma labelToReal_true : labelToReal true = 1 := rfl

@[simp, grind =]
lemma labelToReal_false : labelToReal false = 0 := rfl

lemma labelToReal_nonneg (y : Bool) : 0 ≤ labelToReal y := by
  cases y <;> simp [labelToReal]

lemma labelToReal_le_one (y : Bool) : labelToReal y ≤ 1 := by
  cases y <;> simp [labelToReal]

/-- Logarithmic loss $\ell(\hat{y}, y) = -y \log(\hat{y}) - (1 - y) \log(1 - \hat{y})$ from
Equation (1) (`\label{logloss}`). -/
noncomputable def logLoss (ŷ y : ℝ) : ℝ :=
  -y * Real.log ŷ - (1 - y) * Real.log (1 - ŷ)

lemma logLoss_def (ŷ y : ℝ) :
    logLoss ŷ y = -y * Real.log ŷ - (1 - y) * Real.log (1 - ŷ) :=
  rfl

/-- Binary logarithmic loss for boolean label `y : Bool`. -/
noncomputable def binaryLogLoss (ŷ : ℝ) (y : Bool) : ℝ :=
  logLoss ŷ (labelToReal y)

@[grind =]
lemma binaryLogLoss_true (ŷ : ℝ) : binaryLogLoss ŷ true = -Real.log ŷ := by
  simp [binaryLogLoss, logLoss]

@[grind =]
lemma binaryLogLoss_false (ŷ : ℝ) : binaryLogLoss ŷ false = -Real.log (1 - ŷ) := by
  simp [binaryLogLoss, logLoss]

@[grind =]
lemma binaryLogLoss_half (y : Bool) : binaryLogLoss (1 / 2 : ℝ) y = Real.log 2 := by
  cases y <;> simp [binaryLogLoss, logLoss, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]

/-- Single-round Bernoulli probability $p^y (1 - p)^{1 - y}$ assigned by prediction $p \in [0, 1]$
to label $y \in \{0, 1\}$. -/
def bernProb (p : ℝ) (y : Bool) : ℝ :=
  if y then p else 1 - p

@[simp, grind =]
lemma bernProb_true (p : ℝ) : bernProb p true = p := rfl

@[simp, grind =]
lemma bernProb_false (p : ℝ) : bernProb p false = 1 - p := rfl

@[grind =]
lemma bernProb_half (y : Bool) : bernProb (1 / 2 : ℝ) y = 1 / 2 := by
  cases y <;> norm_num [bernProb]

/-- Representation of `bernProb p y` as the power product $p^y (1 - p)^{1 - y}$. -/
lemma bernProb_eq_rpow (p : ℝ) (y : Bool) :
    bernProb p y = p ^ labelToReal y * (1 - p) ^ (1 - labelToReal y) := by
  cases y <;> simp [bernProb, labelToReal]

lemma bernProb_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (y : Bool) :
    0 ≤ bernProb p y := by
  rcases hp with ⟨hp0, hp1⟩
  cases y <;> simp [bernProb] <;> linarith

lemma bernProb_le_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (y : Bool) :
    bernProb p y ≤ 1 := by
  rcases hp with ⟨hp0, hp1⟩
  cases y <;> simp [bernProb] <;> linarith

lemma bernProb_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y : Bool) :
    0 < bernProb p y := by
  rcases hp with ⟨hp0, hp1⟩
  cases y <;> simp [bernProb] <;> linarith

@[grind =]
lemma sum_bernProb (p : ℝ) : (∑ y : Bool, bernProb p y) = 1 := by
  simp [bernProb]

@[simp, grind =]
lemma binaryLogLoss_eq_neg_log_bernProb (ŷ : ℝ) (y : Bool) :
    binaryLogLoss ŷ y = -Real.log (bernProb ŷ y) := by
  cases y <;> simp [binaryLogLoss_true, binaryLogLoss_false]

lemma exp_neg_binaryLogLoss {ŷ : ℝ} (y : Bool) (h : 0 < bernProb ŷ y) :
    Real.exp (-binaryLogLoss ŷ y) = bernProb ŷ y := by
  rw [binaryLogLoss_eq_neg_log_bernProb, neg_neg, Real.exp_log h]

lemma binaryLogLoss_nonneg {ŷ : ℝ} (hŷ : ŷ ∈ Set.Icc (0 : ℝ) 1) (y : Bool) :
    0 ≤ binaryLogLoss ŷ y := by
  rw [binaryLogLoss_eq_neg_log_bernProb, Left.nonneg_neg_iff]
  exact Real.log_nonpos (bernProb_nonneg hŷ y) (bernProb_le_one hŷ y)

/-- A sequential function $g : \mathcal{X}^* \to \mathbb{R}$ over horizon $T$: at each round
$t \in \mathrm{Fin}\, T$, $g_t$ maps the observed feature prefix $\mathbf{x}^t$ to a real value. -/
def SeqFun (T : ℕ) (X : Type*) : Type _ :=
  (t : Fin T) → (Fin (t.1 + 1) → X) → ℝ

/-- Embedding of a static hypothesis $h : \mathcal{X} \to \mathbb{R}$ as a sequential function
$g(\mathbf{x}^t) = h(\mathbf{x}_t)$. -/
def ofStaticFun {T : ℕ} {X : Type*} (h : X → ℝ) : SeqFun T X :=
  fun t xPref ↦ h (xPref (Fin.last t.1))

@[simp, grind =]
lemma ofStaticFun_prefixOf {T : ℕ} {X : Type*} (h : X → ℝ) (x : Fin T → X) (t : Fin T) :
    ofStaticFun h t (prefixOf x t) = h (x t) :=
  rfl

/-- Product likelihood $\prod_{t=1}^T \hat{y}_t^{y_t} (1 - \hat{y}_t)^{1 - y_t}$ of a prediction
sequence $\hat{y}^T$ on a label sequence $y^T$. -/
def seqProb {T : ℕ} (ŷ : Fin T → ℝ) (y : Fin T → Bool) : ℝ :=
  ∏ t : Fin T, bernProb (ŷ t) (y t)

lemma seqProb_def {T : ℕ} (ŷ : Fin T → ℝ) (y : Fin T → Bool) :
    seqProb ŷ y = ∏ t : Fin T, bernProb (ŷ t) (y t) :=
  rfl

/-- Product likelihood $p_g(y^T \mid \mathbf{x}^T) = \prod_{t=1}^T g(\mathbf{x}^t)^{y_t}
(1 - g(\mathbf{x}^t))^{1 - y_t}$ of a sequential function $g$ on $(\mathbf{x}^T, y^T)$. -/
def seqFunProb {T : ℕ} {X : Type*} (g : SeqFun T X) (x : Fin T → X) (y : Fin T → Bool) : ℝ :=
  seqProb (fun t ↦ g t (prefixOf x t)) y

lemma seqFunProb_def {T : ℕ} {X : Type*} (g : SeqFun T X) (x : Fin T → X) (y : Fin T → Bool) :
    seqFunProb g x y = seqProb (fun t ↦ g t (prefixOf x t)) y :=
  rfl

/-- Product likelihood $P_h(y^T \mid \mathbf{x}^T) = \prod_{t=1}^T h(\mathbf{x}_t)^{y_t}
(1 - h(\mathbf{x}_t))^{1 - y_t}$ of a static expert $h : \mathcal{X} \to \mathbb{R}$. -/
def expertProb {T : ℕ} {X : Type*} (h : X → ℝ) (x : Fin T → X) (y : Fin T → Bool) : ℝ :=
  seqProb (fun t ↦ h (x t)) y

lemma expertProb_def {T : ℕ} {X : Type*} (h : X → ℝ) (x : Fin T → X) (y : Fin T → Bool) :
    expertProb h x y = seqProb (fun t ↦ h (x t)) y :=
  rfl

@[simp, grind =]
lemma seqFunProb_ofStaticFun {T : ℕ} {X : Type*} (h : X → ℝ) (x : Fin T → X)
    (y : Fin T → Bool) :
    seqFunProb (ofStaticFun h) x y = expertProb h x y :=
  rfl

lemma seqProb_nonneg {T : ℕ} {ŷ : Fin T → ℝ} (hŷ : ∀ t, ŷ t ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin T → Bool) : 0 ≤ seqProb ŷ y :=
  Finset.prod_nonneg fun t _ ↦ bernProb_nonneg (hŷ t) (y t)

lemma seqProb_le_one {T : ℕ} {ŷ : Fin T → ℝ} (hŷ : ∀ t, ŷ t ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin T → Bool) : seqProb ŷ y ≤ 1 := by
  dsimp [seqProb]
  induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc
      bernProb (ŷ a) (y a) * ∏ t ∈ s, bernProb (ŷ t) (y t) ≤
          1 * ∏ t ∈ s, bernProb (ŷ t) (y t) :=
        mul_le_mul_of_nonneg_right (bernProb_le_one (hŷ a) (y a))
          (Finset.prod_nonneg fun t _ ↦ bernProb_nonneg (hŷ t) (y t))
      _ ≤ 1 := by simpa using ih

lemma seqProb_pos {T : ℕ} {ŷ : Fin T → ℝ} (hŷ : ∀ t, ŷ t ∈ Set.Ioo (0 : ℝ) 1)
    (y : Fin T → Bool) : 0 < seqProb ŷ y :=
  Finset.prod_pos fun t _ ↦ bernProb_pos (hŷ t) (y t)

lemma expertProb_nonneg {T : ℕ} {X : Type*} {h : X → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) (y : Fin T → Bool) :
    0 ≤ expertProb h x y :=
  seqProb_nonneg (fun t ↦ hh (x t)) y

lemma expertProb_le_one {T : ℕ} {X : Type*} {h : X → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) (y : Fin T → Bool) :
    expertProb h x y ≤ 1 :=
  seqProb_le_one (fun t ↦ hh (x t)) y

lemma seqFunProb_nonneg {T : ℕ} {X : Type*} {g : SeqFun T X}
    (hg : ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) (y : Fin T → Bool) :
    0 ≤ seqFunProb g x y :=
  seqProb_nonneg (fun t ↦ hg t (prefixOf x t)) y

lemma seqFunProb_le_one {T : ℕ} {X : Type*} {g : SeqFun T X}
    (hg : ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) (y : Fin T → Bool) :
    seqFunProb g x y ≤ 1 :=
  seqProb_le_one (fun t ↦ hg t (prefixOf x t)) y

/-- The cumulative log-loss of a prediction sequence `ŷ` with positive likelihood equals
`-log (seqProb ŷ y)`. -/
lemma sum_binaryLogLoss_eq_neg_log_seqProb {T : ℕ} {ŷ : Fin T → ℝ} {y : Fin T → Bool}
    (hpos : ∀ t, 0 < bernProb (ŷ t) (y t)) :
    (∑ t : Fin T, binaryLogLoss (ŷ t) (y t)) = -Real.log (seqProb ŷ y) := by
  simp only [binaryLogLoss_eq_neg_log_bernProb, seqProb, Finset.sum_neg_distrib]
  rw [Real.log_prod fun t _ ↦ (hpos t).ne']

lemma exp_neg_sum_binaryLogLoss_eq_seqProb {T : ℕ} {ŷ : Fin T → ℝ} {y : Fin T → Bool}
    (hpos : ∀ t, 0 < bernProb (ŷ t) (y t)) :
    Real.exp (-(∑ t : Fin T, binaryLogLoss (ŷ t) (y t))) = seqProb ŷ y := by
  rw [sum_binaryLogLoss_eq_neg_log_seqProb hpos, neg_neg]
  exact Real.exp_log (Finset.prod_pos fun t _ ↦ hpos t)

/-- For any causal fixed-design strategy `φ : FixedDesignStrategy T Bool ℝ`, the induced likelihoods
`seqProb (evalFixedStrategy φ y) y` sum to `1` over all label sequences `y ∈ {0, 1}^T`. -/
theorem sum_seqProb_evalFixedStrategy :
    ∀ {T : ℕ} (φ : FixedDesignStrategy T Bool ℝ),
      (∑ y : Fin T → Bool, seqProb (evalFixedStrategy φ y) y) = 1
  | 0, _ => by
    simp [seqProb]
  | n + 1, φ => by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    have hStep : ∀ y₀ : Bool,
        (∑ y : Fin n → Bool,
          seqProb (evalFixedStrategy φ (Fin.cons y₀ y)) (Fin.cons y₀ y)) =
        bernProb (headFixedStrategy φ) y₀ := by
      intro y₀
      have hFactor : ∀ y : Fin n → Bool,
          seqProb (evalFixedStrategy φ (Fin.cons y₀ y)) (Fin.cons y₀ y) =
            bernProb (headFixedStrategy φ) y₀ *
              seqProb (evalFixedStrategy (tailFixedStrategy φ y₀) y) y := by
        intro y
        rw [evalFixedStrategy_head_tail, seqProb, Fin.prod_univ_succ]
        rfl
      simp_rw [hFactor, ← Finset.mul_sum,
        sum_seqProb_evalFixedStrategy (tailFixedStrategy φ y₀), mul_one]
    simp_rw [Fin.consEquiv_apply, hStep, sum_bernProb]

/-- In particular, for any static expert $h : \mathcal{X} \to \mathbb{R}$,
$\sum_{y^T \in \{0, 1\}^T} P_h(y^T \mid \mathbf{x}^T) = 1$. -/
@[simp, grind =]
theorem sum_expertProb {T : ℕ} {X : Type*} (h : X → ℝ) (x : Fin T → X) :
    (∑ y : Fin T → Bool, expertProb h x y) = 1 :=
  sum_seqProb_evalFixedStrategy (fun t _ ↦ h (x t))

/-- For any sequential function $g : \mathcal{X}^* \to \mathbb{R}$,
$\sum_{y^T \in \{0, 1\}^T} p_g(y^T \mid \mathbf{x}^T) = 1$. -/
@[simp, grind =]
theorem sum_seqFunProb {T : ℕ} {X : Type*} (g : SeqFun T X) (x : Fin T → X) :
    (∑ y : Fin T → Bool, seqFunProb g x y) = 1 :=
  sum_seqProb_evalFixedStrategy (fun t _ ↦ g t (prefixOf x t))

/-- Shtarkov sum $S_T(\mathcal{H} \mid \mathbf{x}^T) = \sum_{y^T \in \{0, 1\}^T}
\sup_{h \in \mathcal{H}} P_h(y^T \mid \mathbf{x}^T)$ conditioned on $\mathbf{x}^T$. -/
noncomputable def shtarkovSum (T : ℕ) {X : Type*} (H : Set (X → ℝ)) (x : Fin T → X) : ℝ :=
  ∑ y : Fin T → Bool, ⨆ h : H, expertProb h.1 x y

/-- Shtarkov sum $S_T(\mathcal{G} \mid \mathbf{x}^T) = \sum_{y^T \in \{0, 1\}^T}
\sup_{g \in \mathcal{G}} p_g(y^T \mid \mathbf{x}^T)$ for a class of sequential functions
$\mathcal{G}$. -/
noncomputable def seqShtarkovSum (T : ℕ) {X : Type*} (G : Set (SeqFun T X))
    (x : Fin T → X) : ℝ :=
  ∑ y : Fin T → Bool, ⨆ g : G, seqFunProb g.1 x y

lemma iSup_seqFunProb_image_ofStaticFun {T : ℕ} {X : Type*} (H : Set (X → ℝ))
    (x : Fin T → X) (y : Fin T → Bool) :
    (⨆ g : ofStaticFun '' H, seqFunProb g.1 x y) = ⨆ h : H, expertProb h.1 x y := by
  rw [← sSup_range, ← sSup_range]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨_, h, hh, rfl⟩, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  · rintro ⟨⟨h, hh⟩, rfl⟩
    exact ⟨⟨ofStaticFun h, h, hh, rfl⟩, rfl⟩

@[simp, grind =]
lemma seqShtarkovSum_image_ofStaticFun (T : ℕ) {X : Type*} (H : Set (X → ℝ))
    (x : Fin T → X) :
    seqShtarkovSum T (ofStaticFun '' H) x = shtarkovSum T H x := by
  simp only [seqShtarkovSum, shtarkovSum]
  exact Finset.sum_congr rfl fun y _ ↦ iSup_seqFunProb_image_ofStaticFun H x y

lemma bddAbove_expertProb {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) (y : Fin T → Bool) :
    BddAbove (Set.range fun h : H ↦ expertProb h.1 x y) :=
  ⟨1, Set.forall_mem_range.2 fun h ↦ expertProb_le_one (hH_bound h.1 h.2) x y⟩

lemma bddAbove_seqFunProb {T : ℕ} {X : Type*} {G : Set (SeqFun T X)}
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) :
    BddAbove (Set.range fun g : G ↦ seqFunProb g.1 x y) :=
  ⟨1, Set.forall_mem_range.2 fun g ↦ seqFunProb_le_one (hG_bound g.1 g.2) x y⟩

lemma iSup_seqFunProb_nonneg {T : ℕ} {X : Type*} {G : Set (SeqFun T X)}
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) :
    0 ≤ ⨆ g : G, seqFunProb g.1 x y := by
  by_cases hG : G.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hG
    exact le_ciSup_of_le (bddAbove_seqFunProb hG_bound x y) ⟨g₀, hg₀⟩
      (seqFunProb_nonneg (hG_bound g₀ hg₀) x y)
  · have : IsEmpty G := ⟨fun g ↦ hG ⟨g.1, g.2⟩⟩
    simp

lemma iSup_seqFunProb_le_one {T : ℕ} {X : Type*} {G : Set (SeqFun T X)}
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) :
    (⨆ g : G, seqFunProb g.1 x y) ≤ 1 := by
  by_cases hG : G.Nonempty
  · have : Nonempty G := hG.to_subtype
    exact ciSup_le fun g ↦ seqFunProb_le_one (hG_bound g.1 g.2) x y
  · have : IsEmpty G := ⟨fun g ↦ hG ⟨g.1, g.2⟩⟩
    simp

lemma iSup_expertProb_nonneg {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) :
    0 ≤ ⨆ h : H, expertProb h.1 x y := by
  rw [← iSup_seqFunProb_image_ofStaticFun]
  refine iSup_seqFunProb_nonneg ?_ x y
  rintro _ ⟨h, hh, rfl⟩ t xPref
  exact hH_bound h hh _

lemma iSup_expertProb_le_one {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (y : Fin T → Bool) :
    (⨆ h : H, expertProb h.1 x y) ≤ 1 := by
  rw [← iSup_seqFunProb_image_ofStaticFun]
  refine iSup_seqFunProb_le_one ?_ x y
  rintro _ ⟨h, hh, rfl⟩ t xPref
  exact hH_bound h hh _

lemma one_le_seqShtarkovSum {T : ℕ} {X : Type*} {G : Set (SeqFun T X)}
    (hG : G.Nonempty) (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) :
    1 ≤ seqShtarkovSum T G x := by
  obtain ⟨g₀, hg₀⟩ := hG
  rw [← sum_seqFunProb g₀ x]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  exact le_ciSup (bddAbove_seqFunProb hG_bound x y) ⟨g₀, hg₀⟩

lemma seqShtarkovSum_le_two_pow {T : ℕ} {X : Type*} {G : Set (SeqFun T X)}
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) :
    seqShtarkovSum T G x ≤ (2 : ℝ) ^ T := by
  calc
    seqShtarkovSum T G x ≤ ∑ _ : Fin T → Bool, (1 : ℝ) :=
      Finset.sum_le_sum fun y _ ↦ iSup_seqFunProb_le_one hG_bound x y
    _ = (2 : ℝ) ^ T := by simp

lemma one_le_shtarkovSum {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH : H.Nonempty) (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) :
    1 ≤ shtarkovSum T H x := by
  rw [← seqShtarkovSum_image_ofStaticFun]
  refine one_le_seqShtarkovSum (hH.image _) ?_ x
  rintro _ ⟨h, hh, rfl⟩ t xPref
  exact hH_bound h hh _

lemma shtarkovSum_le_two_pow {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) :
    shtarkovSum T H x ≤ (2 : ℝ) ^ T := by
  rw [← seqShtarkovSum_image_ofStaticFun]
  refine seqShtarkovSum_le_two_pow ?_ x
  rintro _ ⟨h, hh, rfl⟩ t xPref
  exact hH_bound h hh _

/-! ### 2. Log-Loss Pointwise Regret and Shtarkov Identity (`\label{eq-shtarkov}`) -/

/-- The open unit interval $(0, 1) \subset \mathbb{R}$ of non-degenerate probability predictions. -/
abbrev Ioo01 : Type := Set.Ioo (0 : ℝ) 1

noncomputable instance : Inhabited Ioo01 :=
  ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩

/-- Pointwise regret under logarithmic loss of a prediction sequence $\hat{y}^T$ against a
hypothesis class $\mathcal{H}$ on $(\mathbf{x}^T, y^T)$:
$$R(\hat{y}^T, y^T, \mathcal{H} \mid \mathbf{x}^T) = \sum_{t=1}^T \ell(\hat{y}_t, y_t)
- \left(-\log \sup_{h \in \mathcal{H}} P_h(y^T \mid \mathbf{x}^T)\right).$$
Defining the expert benchmark via $-\log \sup_{h \in \mathcal{H}} P_h(y^T \mid \mathbf{x}^T)$
correctly assigns infinite loss ($P_h = 0$) to experts that predict $0$ on $y_t = 1$ or $1$ on
$y_t = 0$ rather than Mathlib's totalized `Real.log 0 = 0`, while coinciding with
$\inf_{h \in \mathcal{H}} \sum_{t=1}^T \ell(h(\mathbf{x}_t), y_t)$ on interior-valued expert
classes (`pointwiseRegret_eq_generalPointwiseRegret`). -/
noncomputable def pointwiseRegret {T : ℕ} {X : Type*} (H : Set (X → ℝ))
    (x : Fin T → X) (ŷ : Fin T → ℝ) (y : Fin T → Bool) : ℝ :=
  (∑ t : Fin T, binaryLogLoss (ŷ t) (y t)) - (-Real.log (⨆ h : H, expertProb h.1 x y))

/-- For any nonempty class of interior-valued experts $h : \mathcal{X} \to (0, 1)$,
$-\log \sup_{h \in \mathcal{H}} P_h(y^T \mid \mathbf{x}^T) =
\inf_{h \in \mathcal{H}} \sum_{t=1}^T \ell(h(\mathbf{x}_t), y_t)$, so `pointwiseRegret` is
identical to `generalPointwiseRegret binaryLogLoss`. -/
theorem pointwiseRegret_eq_generalPointwiseRegret {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (x : Fin T → X) (ŷ : Fin T → ℝ) (y : Fin T → Bool)
    (hH : H.Nonempty) (hH_pos : ∀ h ∈ H, ∀ t, 0 < bernProb (h (x t)) (y t))
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    pointwiseRegret H x ŷ y = generalPointwiseRegret binaryLogLoss H x ŷ y := by
  have : Nonempty H := hH.to_subtype
  rw [generalPointwiseRegret_def]
  dsimp [pointwiseRegret]
  congr 1
  have hEq : ∀ h : H, (∑ t : Fin T, binaryLogLoss (h.1 (x t)) (y t)) =
      -Real.log (expertProb h.1 x y) :=
    fun h ↦ sum_binaryLogLoss_eq_neg_log_seqProb (hH_pos h.1 h.2)
  obtain ⟨h₀, hh₀⟩ := hH
  have hSupPos : 0 < ⨆ h : H, expertProb h.1 x y := by
    refine lt_of_lt_of_le ?_ (le_ciSup (bddAbove_expertProb hH_bound x y) ⟨h₀, hh₀⟩)
    rw [expertProb_def, seqProb_def]
    exact Finset.prod_pos fun t _ ↦ hH_pos h₀ hh₀ t
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun h ↦ ?_
    rw [hEq h, neg_le_neg_iff]
    refine Real.log_le_log ?_ ?_
    · rw [expertProb_def, seqProb_def]
      exact Finset.prod_pos fun t _ ↦ hH_pos h.1 h.2 t
    · exact le_ciSup (bddAbove_expertProb hH_bound x y) h
  · have hBddLoss : BddBelow (Set.range fun h : H ↦
        ∑ t : Fin T, binaryLogLoss (h.1 (x t)) (y t)) :=
      ⟨0, Set.forall_mem_range.2 fun h ↦
        Finset.sum_nonneg fun t _ ↦ binaryLogLoss_nonneg (hH_bound h.1 h.2 (x t)) (y t)⟩
    rw [← Real.exp_le_exp, Real.exp_neg, Real.exp_log hSupPos]
    refine le_inv_of_le_inv₀ hSupPos ?_
    refine ciSup_le (α := ℝ) fun (h : H) ↦ ?_
    rw [expertProb_def, ← exp_neg_sum_binaryLogLoss_eq_seqProb (hH_pos h.1 h.2), ← Real.exp_neg,
      Real.exp_le_exp, neg_le_neg_iff]
    exact ciInf_le hBddLoss h

/-- Single-step minimax identity for the multiplicative regret ratio:
for any $V_0, V_1 \ge 0$, $\inf_{p \in (0, 1)} \max(V_0 / (1 - p), V_1 / p) = V_0 + V₁$. -/
lemma ciInf_max_div_bernProb {V₀ V₁ : ℝ} (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) :
    (⨅ p : Ioo01, ⨆ y : Bool, (if y then V₁ else V₀) / bernProb p.1 y) = V₀ + V₁ := by
  have hMaxEq : ∀ p : Ioo01,
      (⨆ y : Bool, (if y then V₁ else V₀) / bernProb p.1 y) =
        max (V₀ / (1 - p.1)) (V₁ / p.1) := by
    intro p
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun y ↦ ?_
      cases y
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine max_le ?_ ?_
      · exact le_ciSup_of_le (Set.finite_range _).bddAbove false le_rfl
      · exact le_ciSup_of_le (Set.finite_range _).bddAbove true le_rfl
  simp_rw [hMaxEq]
  have hLower : ∀ p : Ioo01, V₀ + V₁ ≤ max (V₀ / (1 - p.1)) (V₁ / p.1) := by
    intro p
    rcases p with ⟨p, hp0, hp1⟩
    have hp1' : 0 < 1 - p := sub_pos.mpr hp1
    let M := max (V₀ / (1 - p)) (V₁ / p)
    have h0 : V₀ ≤ (1 - p) * M := by
      have : V₀ / (1 - p) ≤ M := le_max_left _ _
      rwa [div_le_iff₀ hp1', mul_comm] at this
    have h1 : V₁ ≤ p * M := by
      have : V₁ / p ≤ M := le_max_right _ _
      rwa [div_le_iff₀ hp0, mul_comm] at this
    linarith
  have hBdd : BddBelow (Set.range fun p : Ioo01 ↦ max (V₀ / (1 - p.1)) (V₁ / p.1)) :=
    ⟨V₀ + V₁, Set.forall_mem_range.2 hLower⟩
  refine le_antisymm ?_ (le_ciInf hLower)
  by_cases hPos : 0 < V₀ ∧ 0 < V₁
  · rcases hPos with ⟨h0, h1⟩
    let pStar : Ioo01 := ⟨V₁ / (V₀ + V₁),
      div_pos h1 (add_pos h0 h1),
      (div_lt_one (add_pos h0 h1)).mpr (lt_add_of_pos_left V₁ h0)⟩
    refine (ciInf_le hBdd pStar).trans ?_
    have h1mp : 1 - pStar.1 = V₀ / (V₀ + V₁) := by
      dsimp [pStar]
      field_simp
      ring
    have hL : V₀ / (1 - pStar.1) = V₀ + V₁ := by
      rw [h1mp, div_div_eq_mul_div, mul_div_cancel_left₀ _ h0.ne']
    have hR : V₁ / pStar.1 = V₀ + V₁ := by
      dsimp [pStar]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h1.ne']
    rw [hL, hR, max_self]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases h0 : V₀ = 0
    · subst h0
      by_cases h1 : V₁ = 0
      · subst h1
        refine (ciInf_le hBdd default).trans ?_
        simp [hε.le]
      · have h1pos : 0 < V₁ := lt_of_le_of_ne hV₁ (Ne.symm h1)
        let δ := min (1 / 2 : ℝ) (ε / (2 * (V₁ + ε)))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
        have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let pδ : Ioo01 := ⟨1 - δ, by linarith, by linarith⟩
        refine (ciInf_le hBdd pδ).trans ?_
        simp only [zero_div, zero_add]
        refine max_le (by linarith) ?_
        dsimp [pδ]
        rw [div_le_iff₀ (by linarith)]
        have hδ_le : δ ≤ ε / (2 * (V₁ + ε)) := min_le_right _ _
        have : δ * (V₁ + ε) ≤ ε / 2 := by
          have h2 : 0 < (2 : ℝ) * (V₁ + ε) := by linarith
          have := (le_div_iff₀ h2).mp hδ_le
          linarith
        linarith
    · have h0pos : 0 < V₀ := lt_of_le_of_ne hV₀ (Ne.symm h0)
      have h1 : V₁ = 0 := by
        by_contra h1ne
        exact hPos ⟨h0pos, lt_of_le_of_ne hV₁ (Ne.symm h1ne)⟩
      subst h1
      let δ := min (1 / 2 : ℝ) (ε / (2 * (V₀ + ε)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
      have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let pδ : Ioo01 := ⟨δ, hδ_pos, hδ_lt⟩
      refine (ciInf_le hBdd pδ).trans ?_
      simp only [zero_div, add_zero]
      refine max_le ?_ (by linarith)
      dsimp [pδ]
      rw [div_le_iff₀ (by linarith)]
      have hδ_le : δ ≤ ε / (2 * (V₀ + ε)) := min_le_right _ _
      have : δ * (V₀ + ε) ≤ ε / 2 := by
        have h2 : 0 < (2 : ℝ) * (V₀ + ε) := by linarith
        have := (le_div_iff₀ h2).mp hδ_le
        linarith
      linarith

/-- Recursive sequential minimax likelihood ratio
$\inf_{\hat{y}_1 \in (0, 1)} \max_{y_1} \cdots \inf_{\hat{y}_n \in (0, 1)} \max_{y_n}
\frac{A(y^n)}{\prod_{t=1}^n \mathrm{bernProb}(\hat{y}_t, y_t)}$ for a fixed feature sequence. -/
noncomputable def seqRatioGiven :
    {n : ℕ} → ((Fin n → Bool) → ℝ) → ℝ
  | 0, A => A Fin.elim0
  | _ + 1, A =>
    ⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool,
      seqRatioGiven (fun y ↦ A (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀

/-- Recursive sequential minimax likelihood ratio
$\sup_{x_1} \inf_{\hat{y}_1 \in (0, 1)} \max_{y_1} \cdots
\sup_{x_n} \inf_{\hat{y}_n \in (0, 1)} \max_{y_n}
\frac{A(x^n, y^n)}{\prod_{t=1}^n \mathrm{bernProb}(\hat{y}_t, y_t)}$. -/
noncomputable def seqRatio {X : Type*} :
    {n : ℕ} → ((Fin n → X) → (Fin n → Bool) → ℝ) → ℝ
  | 0, A => A Fin.elim0 Fin.elim0
  | _ + 1, A =>
    ⨆ x₀ : X, ⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool,
      seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀

/-- Exact evaluation of `seqRatioGiven A`: for any nonnegative table `A : (Fin n → Bool) → ℝ`,
the sequential minimax likelihood ratio equals the sum $\sum_{y \in \{0, 1\}^n} A(y)$. -/
theorem seqRatioGiven_eq_sum :
    ∀ {n : ℕ} (A : (Fin n → Bool) → ℝ),
      (∀ y, 0 ≤ A y) →
      seqRatioGiven A = ∑ y : Fin n → Bool, A y
  | 0, A, _ => by
    simp only [seqRatioGiven, Fintype.sum_unique]
    congr 1
  | n + 1, A, hA => by
    simp only [seqRatioGiven]
    have hIH : ∀ y₀ : Bool,
        seqRatioGiven (fun y ↦ A (Fin.cons y₀ y)) = ∑ y : Fin n → Bool, A (Fin.cons y₀ y) :=
      fun y₀ ↦ seqRatioGiven_eq_sum _ (fun y ↦ hA (Fin.cons y₀ y))
    simp_rw [hIH]
    have hV₀ : 0 ≤ ∑ y : Fin n → Bool, A (Fin.cons false y) :=
      Finset.sum_nonneg fun y _ ↦ hA _
    have hV₁ : 0 ≤ ∑ y : Fin n → Bool, A (Fin.cons true y) :=
      Finset.sum_nonneg fun y _ ↦ hA _
    have hStep := ciInf_max_div_bernProb hV₀ hV₁
    have hRewrite :
        (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
          (∑ y : Fin n → Bool, A (Fin.cons y₀ y)) / bernProb p.1 y₀) =
        (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
          (if y₀ then ∑ y : Fin n → Bool, A (Fin.cons true y)
           else ∑ y : Fin n → Bool, A (Fin.cons false y)) / bernProb p.1 y₀) := by
      ext p
      congr 1
      ext y₀
      cases y₀ <;> rfl
    rw [hRewrite, hStep]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl

/-- Strategic fixed-design minimax characterization of the Shtarkov sum:
$\inf_{\phi} \max_{y^T} \frac{A(y^T)}{\mathrm{seqProb}(\phi(y^T), y^T)} = \sum_{y^T} A(y^T)$. -/
theorem iInf_fixedStrategy_ratio_eq_sum {T : ℕ} (A : (Fin T → Bool) → ℝ)
    (hA : ∀ y, 0 ≤ A y) :
    (⨅ φ : FixedDesignStrategy T Bool Ioo01, ⨆ y : Fin T → Bool,
      A y / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y) =
    ∑ y : Fin T → Bool, A y := by
  have hLower : ∀ φ : FixedDesignStrategy T Bool Ioo01,
      (∑ y : Fin T → Bool, A y) ≤
        ⨆ y : Fin T → Bool, A y / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y := by
    intro φ
    let M := ⨆ y : Fin T → Bool, A y / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y
    have hBound : ∀ y : Fin T → Bool,
        A y ≤ M * seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y := by
      intro y
      have hpos : 0 < seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y :=
        seqProb_pos (fun t ↦ (evalFixedStrategy φ y t).2) y
      rw [← div_le_iff₀ hpos]
      exact le_ciSup (f := fun y' : Fin T → Bool ↦
        A y' / seqProb (fun t ↦ (evalFixedStrategy φ y' t).1) y')
        (Set.finite_range _).bddAbove y
    calc
      (∑ y : Fin T → Bool, A y) ≤
          ∑ y : Fin T → Bool, M * seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y :=
        Finset.sum_le_sum fun y _ ↦ hBound y
      _ = M * ∑ y : Fin T → Bool,
            seqProb (evalFixedStrategy (fun t yPrev ↦ (φ t yPrev).1) y) y := by
        rw [← Finset.mul_sum]
        rfl
      _ = M := by
        rw [sum_seqProb_evalFixedStrategy (fun t yPrev ↦ (φ t yPrev).1), mul_one]
  refine le_antisymm ?_ (le_ciInf hLower)
  rw [← seqRatioGiven_eq_sum A hA]
  induction T with
  | zero =>
    simp only [seqRatioGiven, seqProb, Finset.univ_eq_empty, Finset.prod_empty, div_one,
      ciSup_unique, ciInf_const]
    exact le_of_eq (congrArg A (Subsingleton.elim _ _))
  | succ n ih =>
    have hBdd : BddBelow (Set.range fun φ : FixedDesignStrategy (n + 1) Bool Ioo01 ↦
        ⨆ y : Fin (n + 1) → Bool, A y / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y) :=
      ⟨∑ y, A y, Set.forall_mem_range.2 hLower⟩
    simp only [seqRatioGiven]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h_ex0 : ∃ ŷ₀ : Ioo01,
        (⨆ y₀ : Bool, seqRatioGiven (fun y ↦ A (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀) <
        (⨅ p : Ioo01, ⨆ y₀ : Bool,
          seqRatioGiven (fun y ↦ A (Fin.cons y₀ y)) / bernProb p.1 y₀) + ε / 2 :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (half_pos hε))
    rcases h_ex0 with ⟨ŷ₀, hŷ₀⟩
    have h_exTail : ∀ y₀ : Bool, ∃ ψ : FixedDesignStrategy n Bool Ioo01,
        (⨆ y : Fin n → Bool,
          A (Fin.cons y₀ y) / seqProb (fun t ↦ (evalFixedStrategy ψ y t).1) y) <
        seqRatioGiven (fun y ↦ A (Fin.cons y₀ y)) +
          (ε / 2) * bernProb ŷ₀.1 y₀ := by
      intro y₀
      have hpos : 0 < (ε / 2) * bernProb ŷ₀.1 y₀ :=
        mul_pos (half_pos hε) (bernProb_pos ŷ₀.2 y₀)
      have hIH_le := ih (fun y ↦ A (Fin.cons y₀ y)) (fun y ↦ hA _)
        (fun φ ↦ by
          let M := ⨆ y : Fin n → Bool,
            A (Fin.cons y₀ y) / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y
          calc
            (∑ y : Fin n → Bool, A (Fin.cons y₀ y)) ≤
                ∑ y : Fin n → Bool, M * seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              have hp : 0 < seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y :=
                seqProb_pos (fun t ↦ (evalFixedStrategy φ y t).2) y
              rw [← div_le_iff₀ hp]
              exact le_ciSup (f := fun y' : Fin n → Bool ↦
                A (Fin.cons y₀ y') / seqProb (fun t ↦ (evalFixedStrategy φ y' t).1) y')
                (Set.finite_range _).bddAbove y
            _ = M * ∑ y : Fin n → Bool,
                  seqProb (evalFixedStrategy (fun t yPrev ↦ (φ t yPrev).1) y) y := by
              rw [← Finset.mul_sum]
              rfl
            _ = M := by
              rw [sum_seqProb_evalFixedStrategy (fun t yPrev ↦ (φ t yPrev).1), mul_one])
      exact exists_lt_of_ciInf_lt (lt_of_le_of_lt hIH_le (lt_add_of_pos_right _ hpos))
    choose Φ hΦ using h_exTail
    refine (ciInf_le hBdd (consFixedStrategy ŷ₀ Φ)).trans ?_
    refine ciSup_le fun yFull ↦ ?_
    rw [← Fin.cons_self_tail yFull]
    have hFactor :
        seqProb (fun t ↦ (evalFixedStrategy (consFixedStrategy ŷ₀ Φ)
          (Fin.cons (yFull 0) (Fin.tail yFull)) t).1)
          (Fin.cons (yFull 0) (Fin.tail yFull)) =
        bernProb ŷ₀.1 (yFull 0) *
          seqProb (fun t ↦ (evalFixedStrategy (Φ (yFull 0)) (Fin.tail yFull) t).1)
            (Fin.tail yFull) := by
      rw [evalFixedStrategy_consFixedStrategy, seqProb, Fin.prod_univ_succ]
      rfl
    have hDivComm :
        A (Fin.cons (yFull 0) (Fin.tail yFull)) /
          (bernProb ŷ₀.1 (yFull 0) *
            seqProb (fun t ↦ (evalFixedStrategy (Φ (yFull 0)) (Fin.tail yFull) t).1)
              (Fin.tail yFull)) =
        (A (Fin.cons (yFull 0) (Fin.tail yFull)) /
          seqProb (fun t ↦ (evalFixedStrategy (Φ (yFull 0)) (Fin.tail yFull) t).1)
            (Fin.tail yFull)) / bernProb ŷ₀.1 (yFull 0) := by
      ring
    rw [hFactor, hDivComm]
    have hTailLe :
        A (Fin.cons (yFull 0) (Fin.tail yFull)) /
          seqProb (fun t ↦ (evalFixedStrategy (Φ (yFull 0)) (Fin.tail yFull) t).1)
            (Fin.tail yFull) ≤
        seqRatioGiven (fun y ↦ A (Fin.cons (yFull 0) y)) +
          (ε / 2) * bernProb ŷ₀.1 (yFull 0) :=
      (le_ciSup (f := fun y' : Fin n → Bool ↦
        A (Fin.cons (yFull 0) y') / seqProb (fun t ↦ (evalFixedStrategy (Φ (yFull 0)) y' t).1) y')
        (Set.finite_range _).bddAbove (Fin.tail yFull)).trans (hΦ (yFull 0)).le
    have hDiv :
        (A (Fin.cons (yFull 0) (Fin.tail yFull)) /
          seqProb (fun t ↦ (evalFixedStrategy (Φ (yFull 0)) (Fin.tail yFull) t).1)
            (Fin.tail yFull)) / bernProb ŷ₀.1 (yFull 0) ≤
        seqRatioGiven (fun y ↦ A (Fin.cons (yFull 0) y)) / bernProb ŷ₀.1 (yFull 0) + ε / 2 := by
      have hpos : 0 < bernProb ŷ₀.1 (yFull 0) := bernProb_pos ŷ₀.2 (yFull 0)
      calc
        _ ≤ (seqRatioGiven (fun y ↦ A (Fin.cons (yFull 0) y)) +
              (ε / 2) * bernProb ŷ₀.1 (yFull 0)) / bernProb ŷ₀.1 (yFull 0) :=
          div_le_div_of_nonneg_right hTailLe hpos.le
        _ = seqRatioGiven (fun y ↦ A (Fin.cons (yFull 0) y)) / bernProb ŷ₀.1 (yFull 0) +
              ε / 2 := by
          rw [add_div, mul_div_cancel_right₀ _ hpos.ne']
    have hSup0 :
        seqRatioGiven (fun y ↦ A (Fin.cons (yFull 0) y)) / bernProb ŷ₀.1 (yFull 0) ≤
        ⨆ y₀ : Bool, seqRatioGiven (fun y ↦ A (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀ :=
      le_ciSup (f := fun y₀ : Bool ↦
        seqRatioGiven (fun y ↦ A (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀)
        (Set.finite_range _).bddAbove (yFull 0)
    linarith

lemma seqRatio_mem_Icc {X : Type*} [Nonempty X] :
    ∀ {n : ℕ} {A : (Fin n → X) → (Fin n → Bool) → ℝ} {b : ℝ},
      (∀ x y, A x y ∈ Set.Icc (0 : ℝ) b) →
      seqRatio A ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ n * b)
  | 0, A, _, hA => by
    dsimp [seqRatio]
    simpa using hA Fin.elim0 Fin.elim0
  | n + 1, A, b, hA => by
    simp only [seqRatio]
    have hchild : ∀ x₀ y₀,
        seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) ∈
          Set.Icc (0 : ℝ) ((2 : ℝ) ^ n * b) :=
      fun x₀ y₀ ↦ seqRatio_mem_Icc (fun x y ↦ hA (Fin.cons x₀ x) (Fin.cons y₀ y))
    have hinf : ∀ x₀ : X,
        (⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool,
          seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀) ∈
          Set.Icc (0 : ℝ) ((2 : ℝ) ^ (n + 1) * b) := by
      intro x₀
      have hRewrite :
          (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
            seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) / bernProb p.1 y₀) =
          (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
            (if y₀ then seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons true y))
             else seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons false y))) /
              bernProb p.1 y₀) := by
        ext p; congr 1; ext y₀; cases y₀ <;> rfl
      rw [hRewrite, ciInf_max_div_bernProb (hchild x₀ false).1 (hchild x₀ true).1]
      refine ⟨add_nonneg (hchild x₀ false).1 (hchild x₀ true).1, ?_⟩
      have h0 := (hchild x₀ false).2
      have h1 := (hchild x₀ true).2
      calc
        seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons false y)) +
            seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons true y)) ≤
          (2 : ℝ) ^ n * b + (2 : ℝ) ^ n * b := add_le_add h0 h1
        _ = (2 : ℝ) ^ (n + 1) * b := by ring
    refine ⟨?_, ciSup_le fun x₀ ↦ (hinf x₀).2⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact le_ciSup_of_le ⟨(2 : ℝ) ^ (n + 1) * b, Set.forall_mem_range.2 fun x₁ ↦ (hinf x₁).2⟩
      x₀ (hinf x₀).1

lemma seqRatioGiven_le_seqRatio {X : Type*} :
    ∀ {n : ℕ} {A : (Fin n → X) → (Fin n → Bool) → ℝ} {b : ℝ},
      (∀ x y, A x y ∈ Set.Icc (0 : ℝ) b) →
      ∀ x : Fin n → X, seqRatioGiven (A x) ≤ seqRatio A
  | 0, A, _, _, x => by
    simp [seqRatioGiven, seqRatio, Subsingleton.elim x Fin.elim0]
  | n + 1, A, b, hA, x => by
    have : Nonempty X := ⟨x 0⟩
    simp only [seqRatioGiven, seqRatio]
    have hRewrite₁ :
        (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
          seqRatioGiven (fun y ↦ A x (Fin.cons y₀ y)) / bernProb p.1 y₀) =
        (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
          (if y₀ then seqRatioGiven (fun y ↦ A x (Fin.cons true y))
           else seqRatioGiven (fun y ↦ A x (Fin.cons false y))) / bernProb p.1 y₀) := by
      ext p; congr 1; ext y₀; cases y₀ <;> rfl
    have hRewrite₂ : ∀ x₀ : X,
        (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
          seqRatio (fun x' y ↦ A (Fin.cons x₀ x') (Fin.cons y₀ y)) / bernProb p.1 y₀) =
        (fun p : Ioo01 ↦ ⨆ y₀ : Bool,
          (if y₀ then seqRatio (fun x' y ↦ A (Fin.cons x₀ x') (Fin.cons true y))
           else seqRatio (fun x' y ↦ A (Fin.cons x₀ x') (Fin.cons false y))) /
            bernProb p.1 y₀) := by
      intro x₀; ext p; congr 1; ext y₀; cases y₀ <;> rfl
    have hNonnegGiven : ∀ y₀ : Bool, 0 ≤ seqRatioGiven (fun y ↦ A x (Fin.cons y₀ y)) := by
      intro y₀
      rw [seqRatioGiven_eq_sum _ (fun y ↦ (hA x (Fin.cons y₀ y)).1)]
      exact Finset.sum_nonneg fun y _ ↦ (hA x (Fin.cons y₀ y)).1
    have hChild : ∀ x₀ y₀,
        seqRatio (fun x' y ↦ A (Fin.cons x₀ x') (Fin.cons y₀ y)) ∈
          Set.Icc (0 : ℝ) ((2 : ℝ) ^ n * b) :=
      fun x₀ y₀ ↦ seqRatio_mem_Icc (fun x' y ↦ hA (Fin.cons x₀ x') (Fin.cons y₀ y))
    rw [hRewrite₁, ciInf_max_div_bernProb (hNonnegGiven false) (hNonnegGiven true)]
    have hIH : ∀ y₀ : Bool,
        seqRatioGiven (fun y ↦ A x (Fin.cons y₀ y)) ≤
          seqRatio (fun x' y ↦ A (Fin.cons (x 0) x') (Fin.cons y₀ y)) := by
      intro y₀
      have hx : A x = A (Fin.cons (x 0) (Fin.tail x)) := by rw [Fin.cons_self_tail]
      rw [hx]
      exact seqRatioGiven_le_seqRatio
        (fun x' y ↦ hA (Fin.cons (x 0) x') (Fin.cons y₀ y)) (Fin.tail x)
    calc
      seqRatioGiven (fun y ↦ A x (Fin.cons false y)) +
          seqRatioGiven (fun y ↦ A x (Fin.cons true y)) ≤
        seqRatio (fun x' y ↦ A (Fin.cons (x 0) x') (Fin.cons false y)) +
          seqRatio (fun x' y ↦ A (Fin.cons (x 0) x') (Fin.cons true y)) :=
        add_le_add (hIH false) (hIH true)
      _ = ⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool,
            seqRatio (fun x' y ↦ A (Fin.cons (x 0) x') (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀ := by
        rw [hRewrite₂ (x 0), ciInf_max_div_bernProb (hChild (x 0) false).1 (hChild (x 0) true).1]
      _ ≤ _ := by
        refine le_ciSup_of_le
          ⟨(2 : ℝ) ^ (n + 1) * b, Set.forall_mem_range.2 fun x₀ ↦ ?_⟩ (x 0) le_rfl
        rw [hRewrite₂ x₀, ciInf_max_div_bernProb (hChild x₀ false).1 (hChild x₀ true).1]
        have h0 := (hChild x₀ false).2
        have h1 := (hChild x₀ true).2
        calc
          seqRatio (fun x' y ↦ A (Fin.cons x₀ x') (Fin.cons false y)) +
              seqRatio (fun x' y ↦ A (Fin.cons x₀ x') (Fin.cons true y)) ≤
            (2 : ℝ) ^ n * b + (2 : ℝ) ^ n * b := add_le_add h0 h1
          _ = (2 : ℝ) ^ (n + 1) * b := by ring

/-- Any concrete online strategy `φ` with predictions in `(0, 1)` upper-bounds `seqRatio A`:
if $A(x^n, y^n) \le C \cdot \mathrm{seqProb}(\phi(x^n, y^n), y^n)$ for all $x^n, y^n$, then
$\mathrm{seqRatio}(A) \le C$. -/
theorem seqRatio_le_of_onlineStrategy {X : Type*} [Nonempty X] :
    ∀ {n : ℕ} (A : (Fin n → X) → (Fin n → Bool) → ℝ)
      (φ : OnlineStrategy n X Bool ℝ) {b C : ℝ},
      (∀ x y, A x y ∈ Set.Icc (0 : ℝ) b) →
      (∀ t xPref yPrev, φ t xPref yPrev ∈ Set.Ioo (0 : ℝ) 1) →
      (∀ x y, A x y ≤ C * seqProb (evalOnlineStrategy φ x y) y) →
      seqRatio A ≤ C
  | 0, A, φ, _, C, _, _, hC => by
    have h0 := hC Fin.elim0 Fin.elim0
    simpa [seqRatio, seqProb] using h0
  | n + 1, A, φ, b, C, hA, hφ, hC => by
    simp only [seqRatio]
    refine ciSup_le fun x₀ ↦ ?_
    let ŷ₀ : Ioo01 := ⟨φ 0 (fun _ ↦ x₀) Fin.elim0, hφ 0 (fun _ ↦ x₀) Fin.elim0⟩
    have hChild : ∀ y₀,
        seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) ∈
          Set.Icc (0 : ℝ) ((2 : ℝ) ^ n * b) :=
      fun y₀ ↦ seqRatio_mem_Icc (fun x y ↦ hA (Fin.cons x₀ x) (Fin.cons y₀ y))
    have hBdd : BddBelow (Set.range fun p : Ioo01 ↦
        ⨆ y₀ : Bool,
          seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) / bernProb p.1 y₀) := by
      refine ⟨0, Set.forall_mem_range.2 fun p ↦ ?_⟩
      exact le_ciSup_of_le (Set.finite_range _).bddAbove false
        (div_nonneg (hChild false).1 (bernProb_pos p.2 false).le)
    refine (ciInf_le hBdd ŷ₀).trans ?_
    refine ciSup_le fun y₀ ↦ ?_
    have hpos : 0 < bernProb ŷ₀.1 y₀ := bernProb_pos ŷ₀.2 y₀
    rw [div_le_iff₀ hpos]
    let φTail : OnlineStrategy n X Bool ℝ :=
      fun t xPref yPrev ↦ φ t.succ (Fin.cons x₀ xPref) (Fin.cons y₀ yPrev)
    refine seqRatio_le_of_onlineStrategy
      (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) φTail
      (fun x y ↦ hA (Fin.cons x₀ x) (Fin.cons y₀ y))
      (fun t xPref yPrev ↦ hφ t.succ (Fin.cons x₀ xPref) (Fin.cons y₀ yPrev))
      (fun x y ↦ ?_)
    have hRoll :
        Fin.cons ŷ₀.1 (evalOnlineStrategy φTail x y) =
          evalOnlineStrategy φ (Fin.cons x₀ x) (Fin.cons y₀ y) := by
      ext t
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · rw [Fin.cons_zero, evalOnlineStrategy_apply, prefixOf_cons_zero, strictPrefixOf_zero]
      · rw [Fin.cons_succ, evalOnlineStrategy_apply, evalOnlineStrategy_apply,
          prefixOf_cons_succ, strictPrefixOf_cons_succ]
    have hFactor :
        seqProb (evalOnlineStrategy φ (Fin.cons x₀ x) (Fin.cons y₀ y)) (Fin.cons y₀ y) =
          bernProb ŷ₀.1 y₀ * seqProb (evalOnlineStrategy φTail x y) y := by
      rw [← hRoll, seqProb, Fin.prod_univ_succ]
      rfl
    have hBound := hC (Fin.cons x₀ x) (Fin.cons y₀ y)
    rw [hFactor] at hBound
    linarith

/-- Fixed-design minimax regret $r_T^*(\mathcal{H} \mid \mathbf{x}^T)$ under logarithmic loss
(Equation (2) `\label{eq-regret-fd1}`):
$$r_T^*(\mathcal{H} \mid \mathbf{x}^T) =
\log \inf_{\phi^T} \sup_{y^T} \frac{\sup_{h \in \mathcal{H}} P_h(y^T \mid \mathbf{x}^T)}
{P_{\phi^T}(y^T \mid \mathbf{x}^T)}.$$ -/
noncomputable def fixedDesignRegretGiven (T : ℕ) {X : Type*} (H : Set (X → ℝ))
    (x : Fin T → X) : ℝ :=
  Real.log (⨅ φ : FixedDesignStrategy T Bool Ioo01, ⨆ y : Fin T → Bool,
    (⨆ h : H, expertProb h.1 x y) / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y)

/-- Fixed-design maximal minimax regret $r_T^*(\mathcal{H}) =
\sup_{\mathbf{x}^T} r_T^*(\mathcal{H} \mid \mathbf{x}^T)$ under logarithmic loss
(Equation (3) `\label{eq-mx}`). -/
noncomputable def fixedDesignRegret (T : ℕ) {X : Type*} (H : Set (X → ℝ)) : ℝ :=
  ⨆ x : Fin T → X, fixedDesignRegretGiven T H x

/-- Sequential minimax regret $r_T^a(\mathcal{H} \mid \mathbf{x}^T)$ conditioned on $\mathbf{x}^T$
under logarithmic loss. -/
noncomputable def seqRegretGiven (T : ℕ) {X : Type*} (H : Set (X → ℝ)) (x : Fin T → X) : ℝ :=
  Real.log (seqRatioGiven (fun y ↦ ⨆ h : H, expertProb h.1 x y))

/-- Sequential (agnostic) maximal minimax regret $r_T^a(\mathcal{H})$ under logarithmic loss
(Equation (4) `\label{eq-regret-fxm}`). -/
noncomputable def seqRegret (T : ℕ) {X : Type*} (H : Set (X → ℝ)) : ℝ :=
  Real.log (seqRatio (fun (x : Fin T → X) (y : Fin T → Bool) ↦ ⨆ h : H, expertProb h.1 x y))

/-- Sequential (agnostic) maximal minimax regret $r_T^a(\mathcal{G})$ under logarithmic loss for
a class of sequential functions $\mathcal{G} \subset [0, 1]^{\mathcal{X}^*}$. -/
noncomputable def seqClassRegret (T : ℕ) {X : Type*} (G : Set (SeqFun T X)) : ℝ :=
  Real.log (seqRatio (fun (x : Fin T → X) (y : Fin T → Bool) ↦ ⨆ g : G, seqFunProb g.1 x y))

lemma seqClassRegret_def (T : ℕ) {X : Type*} (G : Set (SeqFun T X)) :
    seqClassRegret T G =
      Real.log (seqRatio (fun (x : Fin T → X) (y : Fin T → Bool) ↦ ⨆ g : G, seqFunProb g.1 x y)) :=
  rfl

lemma seqRegret_def (T : ℕ) {X : Type*} (H : Set (X → ℝ)) :
    seqRegret T H =
      Real.log (seqRatio (fun (x : Fin T → X) (y : Fin T → Bool) ↦ ⨆ h : H, expertProb h.1 x y)) :=
  rfl

@[simp, grind =]
lemma seqClassRegret_image_ofStaticFun (T : ℕ) {X : Type*} (H : Set (X → ℝ)) :
    seqClassRegret T (ofStaticFun '' H) = seqRegret T H := by
  rw [seqClassRegret_def, seqRegret_def]
  congr 2
  ext x y
  exact iSup_seqFunProb_image_ofStaticFun H x y

/-- Bridge theorem: on any fixed-design strategy `φ` with predictions in `(0, 1)`, when every
label branch `y` has positive best-expert likelihood, `fixedDesignRegretGiven` equals the literal
additive minimax expression
$\inf_{\phi^T} \sup_{y^T} R(\phi^T, y^T, \mathcal{H} \mid \mathbf{x}^T)$. -/
theorem fixedDesignRegretGiven_eq_iInf_iSup_pointwiseRegret {T : ℕ} {X : Type*}
    {H : Set (X → ℝ)} (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin T → X) (hPos : ∀ y : Fin T → Bool, 0 < ⨆ h : H, expertProb h.1 x y) :
    fixedDesignRegretGiven T H x =
      ⨅ φ : FixedDesignStrategy T Bool Ioo01, ⨆ y : Fin T → Bool,
        pointwiseRegret H x (fun t ↦ (evalFixedStrategy φ y t).1) y := by
  unfold fixedDesignRegretGiven
  have hPoint : ∀ (φ : FixedDesignStrategy T Bool Ioo01) (y : Fin T → Bool),
      pointwiseRegret H x (fun t ↦ (evalFixedStrategy φ y t).1) y =
        Real.log ((⨆ h : H, expertProb h.1 x y) /
          seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y) := by
    intro φ y
    unfold pointwiseRegret
    rw [sum_binaryLogLoss_eq_neg_log_seqProb
      (fun t ↦ bernProb_pos (evalFixedStrategy φ y t).2 (y t)),
      Real.log_div (hPos y).ne'
        (seqProb_pos (fun t ↦ (evalFixedStrategy φ y t).2) y).ne']
    ring
  simp_rw [hPoint]
  have hSupLog : ∀ φ : FixedDesignStrategy T Bool Ioo01,
      (⨆ y : Fin T → Bool,
        Real.log ((⨆ h : H, expertProb h.1 x y) /
          seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y)) =
      Real.log (⨆ y : Fin T → Bool,
        (⨆ h : H, expertProb h.1 x y) /
          seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y) := by
    intro φ
    let g : (Fin T → Bool) → ℝ := fun y ↦
      (⨆ h : H, expertProb h.1 x y) / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y
    have hRatioPos : ∀ y : Fin T → Bool, 0 < g y :=
      fun y ↦ div_pos (hPos y) (seqProb_pos (fun t ↦ (evalFixedStrategy φ y t).2) y)
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun y ↦ Real.log_le_log (hRatioPos y) ?_
      exact le_ciSup (f := g) (Set.finite_range g).bddAbove y
    · obtain ⟨yStar, hyStar⟩ := Finite.exists_max g
      have hMax : (⨆ y : Fin T → Bool, g y) = g yStar :=
        le_antisymm (ciSup_le hyStar) (le_ciSup (f := g) (Set.finite_range g).bddAbove yStar)
      rw [hMax]
      exact le_ciSup (f := fun y : Fin T → Bool ↦ Real.log (g y))
        (Set.finite_range _).bddAbove yStar
  simp_rw [hSupLog]
  have hNonneg : ∀ y : Fin T → Bool, 0 ≤ ⨆ h : H, expertProb h.1 x y :=
    fun y ↦ (hPos y).le
  have hInfEq := iInf_fixedStrategy_ratio_eq_sum (fun y ↦ ⨆ h : H, expertProb h.1 x y) hNonneg
  have hSumGeOne : 1 ≤ ∑ y : Fin T → Bool, ⨆ h : H, expertProb h.1 x y :=
    one_le_shtarkovSum hH hH_bound x
  let G : FixedDesignStrategy T Bool Ioo01 → ℝ := fun ψ ↦
    ⨆ y : Fin T → Bool,
      (⨆ h : H, expertProb h.1 x y) / seqProb (fun t ↦ (evalFixedStrategy ψ y t).1) y
  have hGBdd : BddBelow (Set.range G) := by
    refine ⟨0, Set.forall_mem_range.2 fun ψ ↦ ?_⟩
    let gψ : (Fin T → Bool) → ℝ := fun y ↦
      (⨆ h : H, expertProb h.1 x y) / seqProb (fun t ↦ (evalFixedStrategy ψ y t).1) y
    exact le_ciSup_of_le (f := gψ) (Set.finite_range gψ).bddAbove default
      (div_nonneg (hNonneg default)
        (seqProb_pos (fun t ↦ (evalFixedStrategy ψ default t).2) default).le)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun φ ↦ Real.log_le_log (by linarith) ?_
    exact ciInf_le hGBdd φ
  · rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
    refine le_ciInf (α := ℝ) fun (φ : FixedDesignStrategy T Bool Ioo01) ↦ ?_
    let gφ : (Fin T → Bool) → ℝ := fun y ↦
      (⨆ h : H, expertProb h.1 x y) / seqProb (fun t ↦ (evalFixedStrategy φ y t).1) y
    have hSupPos : 0 < G φ :=
      lt_of_lt_of_le (div_pos (hPos default)
        (seqProb_pos (fun t ↦ (evalFixedStrategy φ default t).2) default))
        (le_ciSup (f := gφ) (Set.finite_range gφ).bddAbove default)
    have hLogBdd : BddBelow (Set.range fun ψ : FixedDesignStrategy T Bool Ioo01 ↦
        Real.log (G ψ)) := by
      refine ⟨0, Set.forall_mem_range.2 fun ψ ↦ ?_⟩
      let gψ : (Fin T → Bool) → ℝ := fun y ↦
        (⨆ h : H, expertProb h.1 x y) / seqProb (fun t ↦ (evalFixedStrategy ψ y t).1) y
      have hPsiGeOne : 1 ≤ G ψ := by
        by_contra hLt
        push Not at hLt
        have hSumLt : (∑ y : Fin T → Bool, ⨆ h : H, expertProb h.1 x y) < 1 := by
          calc
            (∑ y : Fin T → Bool, ⨆ h : H, expertProb h.1 x y) <
                ∑ y : Fin T → Bool, seqProb (fun t ↦ (evalFixedStrategy ψ y t).1) y := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ ?_
              have hDivLt : gψ y < 1 := lt_of_le_of_lt
                (le_ciSup (f := gψ) (Set.finite_range gψ).bddAbove y) hLt
              rwa [div_lt_one (seqProb_pos (fun t ↦ (evalFixedStrategy ψ y t).2) y)] at hDivLt
            _ = 1 := sum_seqProb_evalFixedStrategy (fun t yPrev ↦ (ψ t yPrev).1)
        linarith
      exact Real.log_nonneg hPsiGeOne
    calc
      Real.exp (⨅ ψ : FixedDesignStrategy T Bool Ioo01, Real.log (G ψ)) ≤
          Real.exp (Real.log (G φ)) :=
        Real.exp_le_exp.mpr (ciInf_le hLogBdd φ)
      _ = G φ := Real.exp_log hSupPos

private lemma ciInf_iSup_div_bernProb (f : Bool → ℝ) (hf0 : 0 ≤ f false) (hf1 : 0 ≤ f true) :
    (⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool, f y₀ / bernProb ŷ₀.1 y₀) = f false + f true := by
  have hRw : (fun p : Ioo01 ↦ ⨆ y₀ : Bool, f y₀ / bernProb p.1 y₀) =
      (fun p : Ioo01 ↦ ⨆ y₀ : Bool, (if y₀ then f true else f false) / bernProb p.1 y₀) := by
    ext p; congr 1; ext y₀; cases y₀ <;> rfl
  rw [hRw, ciInf_max_div_bernProb hf0 hf1]

private lemma seqRatio_pos {X : Type*} [Nonempty X] {n : ℕ}
    {A : (Fin n → X) → (Fin n → Bool) → ℝ} {b : ℝ}
    (hPos : ∀ x y, 0 < A x y) (hLe : ∀ x y, A x y ≤ b) :
    0 < seqRatio A := by
  let x₀ : Fin n → X := fun _ ↦ Classical.arbitrary X
  let y₀ : Fin n → Bool := fun _ ↦ false
  have hIcc : ∀ x y, A x y ∈ Set.Icc (0 : ℝ) b := fun x y ↦ ⟨(hPos x y).le, hLe x y⟩
  have hSumPos : 0 < ∑ y : Fin n → Bool, A x₀ y :=
    lt_of_lt_of_le (hPos x₀ y₀)
      (Finset.single_le_sum (fun y _ ↦ (hPos x₀ y).le) (Finset.mem_univ y₀))
  rw [← seqRatioGiven_eq_sum (A x₀) (fun y ↦ (hPos x₀ y).le)] at hSumPos
  exact lt_of_lt_of_le hSumPos (seqRatioGiven_le_seqRatio hIcc x₀)

private lemma seqRatio_div_const {X : Type*} [Nonempty X] :
    ∀ {n : ℕ} (A : (Fin n → X) → (Fin n → Bool) → ℝ) {b c : ℝ},
      0 < c → (∀ x y, A x y ∈ Set.Icc (0 : ℝ) b) →
      seqRatio (fun x y ↦ A x y / c) = seqRatio A / c
  | 0, _, _, _, _, _ => rfl
  | n + 1, A, b, c, hc, hA => by
    simp only [seqRatio]
    have hChild : ∀ x₀ y₀,
        seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) ∈
          Set.Icc (0 : ℝ) ((2 : ℝ) ^ n * b) :=
      fun x₀ y₀ ↦ seqRatio_mem_Icc (fun x y ↦ hA (Fin.cons x₀ x) (Fin.cons y₀ y))
    have hIH : ∀ x₀ y₀,
        seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y) / c) =
          seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) / c :=
      fun x₀ y₀ ↦ seqRatio_div_const _ hc (fun x y ↦ hA (Fin.cons x₀ x) (Fin.cons y₀ y))
    have hLHS : ∀ x₀ : X,
        (⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool,
          seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y) / c) / bernProb ŷ₀.1 y₀) =
        (seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons false y)) +
          seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons true y))) / c := by
      intro x₀
      simp_rw [hIH x₀]
      rw [ciInf_iSup_div_bernProb _ (div_nonneg (hChild x₀ false).1 hc.le)
        (div_nonneg (hChild x₀ true).1 hc.le), add_div]
    have hRHS : ∀ x₀ : X,
        (⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool,
          seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀) =
        seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons false y)) +
          seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons true y)) :=
      fun x₀ ↦ ciInf_iSup_div_bernProb _ (hChild x₀ false).1 (hChild x₀ true).1
    simp_rw [hLHS, hRHS]
    let S : X → ℝ := fun x₀ ↦
      seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons false y)) +
        seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons true y))
    have hSLe : ∀ x₀ : X, S x₀ ≤ (2 : ℝ) ^ (n + 1) * b := fun x₀ ↦ by
      have h0 := (hChild x₀ false).2; have h1 := (hChild x₀ true).2
      dsimp [S]
      linarith [show (2 : ℝ) ^ (n + 1) * b = (2 : ℝ) ^ n * b + (2 : ℝ) ^ n * b by ring]
    have hSBdd : BddAbove (Set.range S) := ⟨_, Set.forall_mem_range.2 hSLe⟩
    have hSDivBdd : BddAbove (Set.range fun x₀ ↦ S x₀ / c) :=
      ⟨_, Set.forall_mem_range.2 fun x₀ ↦ div_le_div_of_nonneg_right (hSLe x₀) hc.le⟩
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun x₀ ↦ div_le_div_of_nonneg_right (le_ciSup hSBdd x₀) hc.le
    · rw [div_le_iff₀ hc]
      refine ciSup_le fun x₀ ↦ ?_
      rw [← div_le_iff₀ hc]
      exact le_ciSup hSDivBdd x₀

private lemma seqGame_log_div_seqProb {X : Type*} [Nonempty X] :
    ∀ {n : ℕ} (A : (Fin n → X) → (Fin n → Bool) → ℝ) {b : ℝ},
      (∀ x y, 0 < A x y) → (∀ x y, A x y ≤ b) →
      seqGame (fun (x : Fin n → X) (ŷ : Fin n → Ioo01) (y : Fin n → Bool) ↦
        Real.log (A x y / seqProb (fun t ↦ (ŷ t).1) y)) = Real.log (seqRatio A)
  | 0, A, _, _, _ => by
    simp [seqGame_zero, seqRatio, seqProb]
  | n + 1, A, b, hPos, hLe => by
    rw [seqGame_succ]
    simp only [seqRatio]
    have hStep : ∀ (x₀ : X) (ŷ₀ : Ioo01) (y₀ : Bool),
        seqGame (fun (x : Fin n → X) (ŷ : Fin n → Ioo01) (y : Fin n → Bool) ↦
          Real.log (A (Fin.cons x₀ x) (Fin.cons y₀ y) /
            seqProb (fun t ↦ ((Fin.cons ŷ₀ ŷ : Fin (n + 1) → Ioo01) t).1) (Fin.cons y₀ y))) =
        Real.log (seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y)) / bernProb ŷ₀.1 y₀) := by
      intro x₀ ŷ₀ y₀
      have hFactor : ∀ (x : Fin n → X) (ŷ : Fin n → Ioo01) (y : Fin n → Bool),
          A (Fin.cons x₀ x) (Fin.cons y₀ y) /
            seqProb (fun t ↦ ((Fin.cons ŷ₀ ŷ : Fin (n + 1) → Ioo01) t).1) (Fin.cons y₀ y) =
          (A (Fin.cons x₀ x) (Fin.cons y₀ y) / bernProb ŷ₀.1 y₀) /
            seqProb (fun t ↦ (ŷ t).1) y := by
        intro x ŷ y
        have hP : seqProb (fun t ↦ ((Fin.cons ŷ₀ ŷ : Fin (n + 1) → Ioo01) t).1) (Fin.cons y₀ y) =
            bernProb ŷ₀.1 y₀ * seqProb (fun t ↦ (ŷ t).1) y := by
          rw [seqProb_def, Fin.prod_univ_succ]; rfl
        rw [hP, div_div]
      simp_rw [hFactor]
      have hbp : 0 < bernProb ŷ₀.1 y₀ := bernProb_pos ŷ₀.2 y₀
      rw [seqGame_log_div_seqProb (b := b / bernProb ŷ₀.1 y₀) _
        (fun x y ↦ div_pos (hPos _ _) hbp)
        (fun x y ↦ div_le_div_of_nonneg_right (hLe _ _) hbp.le),
        seqRatio_div_const _ hbp (fun x y ↦ ⟨(hPos _ _).le, hLe _ _⟩)]
    simp_rw [hStep]
    let V : X → Bool → ℝ := fun x₀ y₀ ↦
      seqRatio (fun x y ↦ A (Fin.cons x₀ x) (Fin.cons y₀ y))
    change (⨆ x₀ : X, ⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool, Real.log (V x₀ y₀ / bernProb ŷ₀.1 y₀)) =
      Real.log (⨆ x₀ : X, ⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool, V x₀ y₀ / bernProb ŷ₀.1 y₀)
    have hVPos : ∀ x₀ y₀, 0 < V x₀ y₀ :=
      fun x₀ y₀ ↦ seqRatio_pos (fun x y ↦ hPos _ _) (fun x y ↦ hLe _ _)
    have hVLe : ∀ x₀ y₀, V x₀ y₀ ≤ (2 : ℝ) ^ n * b := fun x₀ y₀ ↦
      (seqRatio_mem_Icc (fun x y ↦ ⟨(hPos (Fin.cons x₀ x) (Fin.cons y₀ y)).le,
        hLe (Fin.cons x₀ x) (Fin.cons y₀ y)⟩)).2
    have hBool : ∀ (x₀ : X) (ŷ₀ : Ioo01),
        (⨆ y₀ : Bool, Real.log (V x₀ y₀ / bernProb ŷ₀.1 y₀)) =
          Real.log (⨆ y₀ : Bool, V x₀ y₀ / bernProb ŷ₀.1 y₀) := by
      intro x₀ ŷ₀
      let g : Bool → ℝ := fun y₀ ↦ V x₀ y₀ / bernProb ŷ₀.1 y₀
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun y₀ ↦ Real.log_le_log (div_pos (hVPos x₀ y₀) (bernProb_pos ŷ₀.2 y₀)) ?_
        exact le_ciSup (f := g) (Set.finite_range g).bddAbove y₀
      · obtain ⟨yStar, hyStar⟩ := Finite.exists_max g
        have hMax : (⨆ y₀ : Bool, g y₀) = g yStar :=
          le_antisymm (ciSup_le hyStar) (le_ciSup (f := g) (Set.finite_range g).bddAbove yStar)
        rw [hMax]
        exact le_ciSup (f := fun y₀ : Bool ↦ Real.log (g y₀)) (Set.finite_range _).bddAbove yStar
    simp_rw [hBool]
    have hInf : ∀ x₀ : X,
        (⨅ ŷ₀ : Ioo01, Real.log (⨆ y₀ : Bool, V x₀ y₀ / bernProb ŷ₀.1 y₀)) =
          Real.log (⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool, V x₀ y₀ / bernProb ŷ₀.1 y₀) := by
      intro x₀
      let G : Ioo01 → ℝ := fun ŷ₀ ↦ ⨆ y₀ : Bool, V x₀ y₀ / bernProb ŷ₀.1 y₀
      have hInfVal : (⨅ ŷ₀ : Ioo01, G ŷ₀) = V x₀ false + V x₀ true :=
        ciInf_iSup_div_bernProb (V x₀) (hVPos x₀ false).le (hVPos x₀ true).le
      have hInfPos : 0 < ⨅ ŷ₀ : Ioo01, G ŷ₀ := by
        rw [hInfVal]; exact add_pos (hVPos x₀ false) (hVPos x₀ true)
      have hGBdd : BddBelow (Set.range G) :=
        ⟨0, Set.forall_mem_range.2 fun ŷ₀ ↦
          le_ciSup_of_le (Set.finite_range _).bddAbove false
            (div_nonneg (hVPos x₀ false).le (bernProb_pos ŷ₀.2 false).le)⟩
      have hLogBdd : BddBelow (Set.range fun ŷ₀ : Ioo01 ↦ Real.log (G ŷ₀)) :=
        ⟨Real.log (⨅ ŷ₀ : Ioo01, G ŷ₀), Set.forall_mem_range.2 fun ŷ₀ ↦
          Real.log_le_log hInfPos (ciInf_le hGBdd ŷ₀)⟩
      refine le_antisymm ?_ (le_ciInf fun ŷ₀ ↦ Real.log_le_log hInfPos (ciInf_le hGBdd ŷ₀))
      rw [← Real.exp_le_exp, Real.exp_log hInfPos]
      refine le_ciInf fun ŷ₀ ↦ ?_
      calc
        Real.exp (⨅ p : Ioo01, Real.log (G p)) ≤ Real.exp (Real.log (G ŷ₀)) :=
          Real.exp_le_exp.mpr (ciInf_le hLogBdd ŷ₀)
        _ = G ŷ₀ := Real.exp_log (lt_of_lt_of_le hInfPos (ciInf_le hGBdd ŷ₀))
    simp_rw [hInf]
    let Hx : X → ℝ := fun x₀ ↦ ⨅ ŷ₀ : Ioo01, ⨆ y₀ : Bool, V x₀ y₀ / bernProb ŷ₀.1 y₀
    change (⨆ x₀ : X, Real.log (Hx x₀)) = Real.log (⨆ x₀ : X, Hx x₀)
    have hHxEq : ∀ x₀ : X, Hx x₀ = V x₀ false + V x₀ true :=
      fun x₀ ↦ ciInf_iSup_div_bernProb (V x₀) (hVPos x₀ false).le (hVPos x₀ true).le
    have hHxPos : ∀ x₀ : X, 0 < Hx x₀ := fun x₀ ↦ by
      rw [hHxEq]; exact add_pos (hVPos x₀ false) (hVPos x₀ true)
    have hHxLe : ∀ x₀ : X, Hx x₀ ≤ (2 : ℝ) ^ (n + 1) * b := fun x₀ ↦ by
      rw [hHxEq]
      linarith [hVLe x₀ false, hVLe x₀ true,
        show (2 : ℝ) ^ (n + 1) * b = (2 : ℝ) ^ n * b + (2 : ℝ) ^ n * b by ring]
    have hHxBdd : BddAbove (Set.range Hx) := ⟨_, Set.forall_mem_range.2 hHxLe⟩
    have hLogHxBdd : BddAbove (Set.range fun x₀ : X ↦ Real.log (Hx x₀)) :=
      ⟨Real.log ((2 : ℝ) ^ (n + 1) * b), Set.forall_mem_range.2 fun x₀ ↦
        Real.log_le_log (hHxPos x₀) (hHxLe x₀)⟩
    obtain ⟨x₁⟩ := ‹Nonempty X›
    have hSupPos : 0 < ⨆ x₀ : X, Hx x₀ := lt_of_lt_of_le (hHxPos x₁) (le_ciSup hHxBdd x₁)
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun x₀ ↦ Real.log_le_log (hHxPos x₀) (le_ciSup hHxBdd x₀)
    · rw [← Real.exp_le_exp, Real.exp_log hSupPos]
      refine ciSup_le fun x₀ ↦ ?_
      calc
        Hx x₀ = Real.exp (Real.log (Hx x₀)) := (Real.exp_log (hHxPos x₀)).symm
        _ ≤ Real.exp (⨆ x' : X, Real.log (Hx x')) :=
          Real.exp_le_exp.mpr (le_ciSup hLogHxBdd x₀)

/-- Bridge theorem for Equation (4) (`\label{eq-regret-fxm}`): when every feature-label branch
`(x^T, y^T)` has positive best-expert likelihood, `seqRegret T H` equals the literal additive
recursive sequential minimax game value of `pointwiseRegret` over predictions in `(0, 1)`. -/
theorem seqRegret_eq_seqGame_pointwiseRegret {T : ℕ} {X : Type*} [Nonempty X]
    {H : Set (X → ℝ)} (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hPos : ∀ (x : Fin T → X) (y : Fin T → Bool), 0 < ⨆ h : H, expertProb h.1 x y) :
    seqRegret T H =
      seqGame (fun (x : Fin T → X) (ŷ : Fin T → Ioo01) (y : Fin T → Bool) ↦
        pointwiseRegret H x (fun t ↦ (ŷ t).1) y) := by
  have : Nonempty H := hH.to_subtype
  have hPoint : ∀ (x : Fin T → X) (ŷ : Fin T → Ioo01) (y : Fin T → Bool),
      pointwiseRegret H x (fun t ↦ (ŷ t).1) y =
        Real.log ((⨆ h : H, expertProb h.1 x y) / seqProb (fun t ↦ (ŷ t).1) y) := by
    intro x ŷ y
    unfold pointwiseRegret
    rw [sum_binaryLogLoss_eq_neg_log_seqProb (fun t ↦ bernProb_pos (ŷ t).2 (y t)),
      Real.log_div (hPos x y).ne' (seqProb_pos (fun t ↦ (ŷ t).2) y).ne']
    ring
  simp_rw [hPoint]
  rw [seqRegret_def, seqGame_log_div_seqProb (b := 1) _ hPos
    (fun x y ↦ ciSup_le fun h ↦ expertProb_le_one (hH_bound h.1 h.2) x y)]

/-- Shtarkov identity for fixed-design minimax regret conditioned on $\mathbf{x}^T$:
$r_T^*(\mathcal{H} \mid \mathbf{x}^T) = \log S_T(\mathcal{H} \mid \mathbf{x}^T)$. -/
theorem fixedDesignRegretGiven_eq_log_shtarkovSum {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) :
    fixedDesignRegretGiven T H x = Real.log (shtarkovSum T H x) := by
  dsimp [fixedDesignRegretGiven, shtarkovSum]
  congr 1
  exact iInf_fixedStrategy_ratio_eq_sum (fun y ↦ ⨆ h : H, expertProb h.1 x y)
    (fun y ↦ iSup_expertProb_nonneg hH_bound x y)

/-- Equation (5) (`\label{eq-shtarkov}`): the fixed-design maximal minimax regret is the supremum
of the log Shtarkov sum $r_T^*(\mathcal{H}) = \sup_{\mathbf{x}^T} \log S_T(\mathcal{H} \mid
\mathbf{x}^T)$. -/
theorem fixedDesignRegret_eq_iSup_log_shtarkovSum {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    fixedDesignRegret T H = ⨆ x : Fin T → X, Real.log (shtarkovSum T H x) := by
  dsimp [fixedDesignRegret]
  congr 1
  ext x
  exact fixedDesignRegretGiven_eq_log_shtarkovSum hH_bound x

/-- Lemma 1 (`\label{th-general}`) specialized to logarithmic loss: for any fixed feature sequence
$\mathbf{x}^T$, $r_T^a(\mathcal{H} \mid \mathbf{x}^T) = r_T^*(\mathcal{H} \mid \mathbf{x}^T)$. -/
theorem seqRegretGiven_eq_fixedDesignRegretGiven {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) :
    seqRegretGiven T H x = fixedDesignRegretGiven T H x := by
  rw [fixedDesignRegretGiven_eq_log_shtarkovSum hH_bound]
  dsimp [seqRegretGiven, shtarkovSum]
  congr 1
  exact seqRatioGiven_eq_sum (fun y ↦ ⨆ h : H, expertProb h.1 x y)
    (fun y ↦ iSup_expertProb_nonneg hH_bound x y)

/-- Lemma 1 (`\label{th-general}`) specialized to logarithmic loss:
$r_T^a(\mathcal{H}) \ge r_T^*(\mathcal{H})$. -/
theorem fixedDesignRegret_le_seqRegret {T : ℕ} {X : Type*} [Nonempty X] {H : Set (X → ℝ)}
    (hH : H.Nonempty) (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    fixedDesignRegret T H ≤ seqRegret T H := by
  have hA : ∀ (x : Fin T → X) (y : Fin T → Bool),
      (⨆ h : H, expertProb h.1 x y) ∈ Set.Icc (0 : ℝ) 1 :=
    fun x y ↦ ⟨iSup_expertProb_nonneg hH_bound x y, iSup_expertProb_le_one hH_bound x y⟩
  refine ciSup_le fun x ↦ ?_
  rw [← seqRegretGiven_eq_fixedDesignRegretGiven hH_bound x]
  dsimp [seqRegretGiven, seqRegret]
  have hGivenPos : 0 < seqRatioGiven (fun y ↦ ⨆ h : H, expertProb h.1 x y) := by
    rw [seqRatioGiven_eq_sum _ (fun y ↦ (hA x y).1)]
    exact lt_of_lt_of_le zero_lt_one (one_le_shtarkovSum hH hH_bound x)
  exact Real.log_le_log hGivenPos (seqRatioGiven_le_seqRatio hA x)

/-- Lower bound on sequential regret $r_T^a(\mathcal{H})$ from the Shtarkov sum at any feature
sequence $\mathbf{x}^T$: $\log S_T(\mathcal{H} \mid \mathbf{x}^T) \le r_T^*(\mathcal{H}) \le
r_T^a(\mathcal{H})$. -/
theorem log_shtarkovSum_le_fixedDesignRegret {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) :
    Real.log (shtarkovSum T H x) ≤ fixedDesignRegret T H := by
  rw [fixedDesignRegret_eq_iSup_log_shtarkovSum hH_bound]
  refine le_ciSup_of_le ⟨T * Real.log 2, Set.forall_mem_range.2 fun x' ↦ ?_⟩ x le_rfl
  by_cases hH : H.Nonempty
  · calc
      Real.log (shtarkovSum T H x') ≤ Real.log ((2 : ℝ) ^ T) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_shtarkovSum hH hH_bound x'))
          (shtarkovSum_le_two_pow hH_bound x')
      _ = T * Real.log 2 := by rw [Real.log_pow]
  · have : IsEmpty H := ⟨fun h ↦ hH ⟨h.1, h.2⟩⟩
    have hEmpty : shtarkovSum T H x' = 0 := by
      simp [shtarkovSum]
    rw [hEmpty, Real.log_zero]
    positivity

/-- Lower bound on sequential regret $r_T^a(\mathcal{H})$ from the Shtarkov sum at any feature
sequence $\mathbf{x}^T$: $\log S_T(\mathcal{H} \mid \mathbf{x}^T) \le r_T^a(\mathcal{H})$. -/
theorem log_shtarkovSum_le_seqRegret {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH : H.Nonempty) (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → X) :
    Real.log (shtarkovSum T H x) ≤ seqRegret T H := by
  by_cases hT : T = 0
  · subst hT
    have : Nonempty H := hH.to_subtype
    have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
    subst hx
    simp [shtarkovSum, seqRegret, seqRatio, expertProb, seqProb, ciSup_const]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have : Nonempty X := ⟨x ⟨0, hTpos⟩⟩
    exact (log_shtarkovSum_le_fixedDesignRegret hH_bound x).trans
      (fixedDesignRegret_le_seqRegret hH hH_bound)

/-- Constructive algorithmic upper bound principle for sequential regret of a sequential function
class $\mathcal{G}$: if an online strategy `φ` with predictions in `(0, 1)` satisfies
$p_g(y^T \mid \mathbf{x}^T) \le e^B P_{\phi}(y^T \mid \mathbf{x}^T)$ for all $\mathbf{x}^T, y^T$
and $g \in \mathcal{G}$, then $r_T^a(\mathcal{G}) \le B$. -/
theorem seqClassRegret_le_of_strategy {T : ℕ} {X : Type*} [Nonempty X]
    {G : Set (SeqFun T X)} (hG : G.Nonempty)
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    (φ : OnlineStrategy T X Bool ℝ)
    (hφ : ∀ t xPref yPrev, φ t xPref yPrev ∈ Set.Ioo (0 : ℝ) 1)
    {B : ℝ}
    (hBound : ∀ (x : Fin T → X) (y : Fin T → Bool), ∀ g ∈ G,
      seqFunProb g x y ≤ Real.exp B * seqProb (evalOnlineStrategy φ x y) y) :
    seqClassRegret T G ≤ B := by
  have : Nonempty G := hG.to_subtype
  dsimp [seqClassRegret]
  have hA : ∀ (x : Fin T → X) (y : Fin T → Bool),
      (⨆ g : G, seqFunProb g.1 x y) ∈ Set.Icc (0 : ℝ) 1 :=
    fun x y ↦ ⟨iSup_seqFunProb_nonneg hG_bound x y, iSup_seqFunProb_le_one hG_bound x y⟩
  have hRatioPos : 0 < seqRatio (fun (x : Fin T → X) (y : Fin T → Bool) ↦
      ⨆ g : G, seqFunProb g.1 x y) := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin T → X))
    refine lt_of_lt_of_le ?_ (seqRatioGiven_le_seqRatio hA x₀)
    rw [seqRatioGiven_eq_sum _ (fun y ↦ (hA x₀ y).1)]
    exact lt_of_lt_of_le zero_lt_one (one_le_seqShtarkovSum hG hG_bound x₀)
  rw [← Real.exp_le_exp, Real.exp_log hRatioPos]
  refine seqRatio_le_of_onlineStrategy _ φ hA hφ fun x y ↦ ?_
  exact ciSup_le fun g ↦ hBound x y g.1 g.2

/-- Constructive algorithmic upper bound principle for sequential regret $r_T^a(\mathcal{H})$:
if an online strategy `φ` with predictions in `(0, 1)` satisfies
$P_h(y^T \mid \mathbf{x}^T) \le e^B P_{\phi}(y^T \mid \mathbf{x}^T)$ for all $\mathbf{x}^T, y^T$
and $h \in \mathcal{H}$, then $r_T^a(\mathcal{H}) \le B$. -/
theorem seqRegret_le_of_strategy {T : ℕ} {X : Type*} [Nonempty X]
    {H : Set (X → ℝ)} (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (φ : OnlineStrategy T X Bool ℝ)
    (hφ : ∀ t xPref yPrev, φ t xPref yPrev ∈ Set.Ioo (0 : ℝ) 1)
    {B : ℝ}
    (hBound : ∀ (x : Fin T → X) (y : Fin T → Bool), ∀ h ∈ H,
      expertProb h x y ≤ Real.exp B * seqProb (evalOnlineStrategy φ x y) y) :
    seqRegret T H ≤ B := by
  rw [← seqClassRegret_image_ofStaticFun]
  refine seqClassRegret_le_of_strategy (hH.image _) ?_ φ hφ ?_
  · rintro _ ⟨h, hh, rfl⟩ t xPref
    exact hH_bound h hh _
  · rintro x y _ ⟨h, hh, rfl⟩
    exact hBound x y h hh

/-- Predicting $\hat{y}_t = 1/2$ at every round guarantees sequential regret
$r_T^a(\mathcal{H}) \le T \log 2$. -/
theorem seqRegret_le_mul_log_two {T : ℕ} {X : Type*} [Nonempty X]
    {H : Set (X → ℝ)} (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    seqRegret T H ≤ T * Real.log 2 := by
  let φHalf : OnlineStrategy T X Bool ℝ := fun _ _ _ ↦ 1 / 2
  refine seqRegret_le_of_strategy hH hH_bound φHalf
    (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩) fun x y h hh ↦ ?_
  have hSeqHalf : seqProb (evalOnlineStrategy φHalf x y) y = (1 / 2 : ℝ) ^ T := by
    rw [seqProb_def]
    have hTerm : ∀ t : Fin T, bernProb (evalOnlineStrategy φHalf x y t) (y t) = 1 / 2 := by
      intro t
      rw [evalOnlineStrategy_apply]
      cases y t <;> norm_num [bernProb, φHalf]
    simp_rw [hTerm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hSeqHalf, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hOne : (2 : ℝ) ^ T * (1 / 2 : ℝ) ^ T = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hOne]
  exact expertProb_le_one (hH_bound h hh) x y

/-- Predicting $\hat{y}_t = 1/2$ at every round guarantees $r_T^a(\mathcal{H}) \le T$ (as used in
the proof of Theorem 2, line 857). -/
theorem seqRegret_le_horizon {T : ℕ} {X : Type*} [Nonempty X]
    {H : Set (X → ℝ)} (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    seqRegret T H ≤ T := by
  refine (seqRegret_le_mul_log_two hH hH_bound).trans ?_
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) T]

end Papers.arxiv_2205_03728
