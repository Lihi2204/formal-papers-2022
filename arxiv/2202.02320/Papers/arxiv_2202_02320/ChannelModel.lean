module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, "A dynamic program to
   achieve capacity of multiple access channel with noiseless feedback", arXiv:2202.02320 (v1),
   https://arxiv.org/abs/2202.02320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Memoryless MAC with Noiseless Feedback, Common-Agent Encoders, and DSAHT

This module formalizes the two-user discrete memoryless Multiple Access Channel with Noiseless
Feedback (MAC-NF), the equivalence between full-history feedback encoders, output-feedback
encoders, and common-agent two-stage partial encoding policies, the induced trajectory distribution
and memoryless law, the decoding error probability, and the Decentralized Sequential Active
Hypothesis Testing (DSAHT) problem **(P1)** together with Maximum-Likelihood / MAP decoder
optimality.

## Main declarations

- `Papers.arxiv_2202_02320.DiscreteMAC`: two-user discrete memoryless multiple access channel
  $Q : \mathcal{X}^1 \times \mathcal{X}^2 \to \mathrm{PMF}\,\mathcal{Y}$.
- `Papers.arxiv_2202_02320.PartialEncoder`, `Papers.arxiv_2202_02320.PartialEncoderPair`,
  `Papers.arxiv_2202_02320.FeedbackEncoder`, `Papers.arxiv_2202_02320.FullFeedbackEncoder`,
  `Papers.arxiv_2202_02320.CommonAgentPolicy`.
- `Papers.arxiv_2202_02320.fullFeedbackToFeedback`,
  `Papers.arxiv_2202_02320.fullFeedbackToFeedback_eq`,
  `Papers.arxiv_2202_02320.feedbackEncoderPairEquivCommonAgentPolicy`: reduction of full-history
  feedback encoders $\tilde{f}^i_t(m^i, x^i_{1:t-1}, y_{1:t-1})$ to $f^i_t(m^i, y_{1:t-1})$ and
  the common-agent two-stage decomposition $x^i_t = e^i_t(m^i) = \phi^i_t[y_{1:t-1}](m^i)$.
- `Papers.arxiv_2202_02320.TransmissionScheme`,
  `Papers.arxiv_2202_02320.outputLikelihood`,
  `Papers.arxiv_2202_02320.outputCondPMF`,
  `Papers.arxiv_2202_02320.schemeJointPMF`,
  `Papers.arxiv_2202_02320.outputLikelihood_snoc`,
  `Papers.arxiv_2202_02320.schemeErrorProb`: transmission schemes $s = (f, g)$, memoryless
  stepwise factorization of output likelihoods, induced joint distribution $\mathbb{P}^s$, and
  error probability $P_e(s) = \mathbb{P}^s((M^1, M^2) \neq (\hat{M}^1, \hat{M}^2))$.
- `Papers.arxiv_2202_02320.mlDecoder`,
  `Papers.arxiv_2202_02320.schemeErrorProb_mlDecoder_le`,
  `Papers.arxiv_2202_02320.schemeErrorProb_mlDecoder_eq`,
  `Papers.arxiv_2202_02320.dsahtMinErrorProb`,
  `Papers.arxiv_2202_02320.isLeast_range_schemeErrorProb`: ML/MAP decoder $g_{\mathrm{ML}}$ and
  attainment of the DSAHT optimal error probability $P_e = \min_s P_e(s)$ (**P1**).

## Source correspondence

In `main.tex`:
- Section II (, lines 215–240):
  - Eq. (1) (line 220): `DiscreteMAC`, `outputLikelihood_snoc`.
  - Eq. (2) (line 227): `FullFeedbackEncoder`, `FeedbackEncoder`, `fullFeedbackToFeedback`,
    `fullFeedbackToFeedback_eq`.
  - Eq. (3)–(4) (lines 231–239): `TransmissionScheme`, `schemeJointPMF`, `schemeErrorProb`,
    `schemeErrorProb_eq_one_sub_correctProb`.
- Section III.A (, lines 264–275):
  - Problem **(P1)** (line 270) and ML decoder $g_{\mathrm{ML}}$ (line 274): `mlDecoder`,
    `schemeErrorProb_mlDecoder_le`, `schemeErrorProb_mlDecoder_eq`, `dsahtMinErrorProb`,
    `isLeast_range_schemeErrorProb`.
- Section III.C (lines 353–359):
  - Common-agent two-stage encoding decomposition $e_t = \phi_t[y_{1:t-1}]$, $x^i_t = e^i_t(m^i)$:
    `PartialEncoder`, `PartialEncoderPair`, `CommonAgentPolicy`,
    `feedbackEncoderPairEquivCommonAgentPolicy`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2202_02320

/-! ### Two-user discrete memoryless multiple access channels and history prefixes -/

section ChannelAndPrefixes

variable {M₁ M₂ X₁ X₂ Y α : Type*}

/-- A two-user discrete memoryless Multiple Access Channel (MAC) with input alphabets `X₁`, `X₂`
and output alphabet `Y`, represented as a transition kernel `(X₁ × X₂) → PMF Y`. -/
abbrev DiscreteMAC (X₁ X₂ Y : Type*) : Type _ := DiscreteChannel (X₁ × X₂) Y

/-- A deterministic partial encoding function $e^i : \mathcal{M}^i \to \mathcal{X}^i$ mapping a
user's private message to a channel input symbol. -/
abbrev PartialEncoder (Mᵢ Xᵢ : Type*) : Type _ := Mᵢ → Xᵢ

/-- A pair of partial encoding functions $e = (e^1, e^2) \in \mathcal{E}^1 \times \mathcal{E}^2$
for the two users. -/
abbrev PartialEncoderPair (M₁ M₂ X₁ X₂ : Type*) : Type _ :=
  PartialEncoder M₁ X₁ × PartialEncoder M₂ X₂

/-- Strict prefix $w_{1:t-1} \in \alpha^t$ of a length-$n$ sequence $w : \mathrm{Fin}\,n \to \alpha$
before time index $t : \mathrm{Fin}\,n$. -/
@[expose]
def historyPrefix {n : ℕ} (t : Fin n) (w : Fin n → α) : Fin t.val → α :=
  fun j ↦ w ⟨j.val, j.isLt.trans t.isLt⟩

/-- Definitional unfolding of `historyPrefix`. -/
lemma historyPrefix_def {n : ℕ} (t : Fin n) (w : Fin n → α) :
    historyPrefix t w = fun j ↦ w ⟨j.val, j.isLt.trans t.isLt⟩ := by rfl

/-- Pointwise evaluation of `historyPrefix t w` at `j : Fin t.val`. -/
@[simp, grind =]
theorem historyPrefix_apply {n : ℕ} (t : Fin n) (w : Fin n → α) (j : Fin t.val) :
    historyPrefix t w j = w ⟨j.val, j.isLt.trans t.isLt⟩ := by rfl

/-- Prefix of a prefix: restricting `historyPrefix t w` to `s : Fin t.val` agrees with
`historyPrefix ⟨s.val, ...⟩ w`. -/
@[simp, grind =]
theorem historyPrefix_historyPrefix {n : ℕ} (t : Fin n) (s : Fin t.val) (w : Fin n → α) :
    historyPrefix s (historyPrefix t w) = historyPrefix ⟨s.val, s.isLt.trans t.isLt⟩ w := by rfl

/-- Restricting `Fin.snoc yPrev yLast` to the prefix before `t.castSucc` depends only on `yPrev`. -/
@[simp, grind =]
theorem historyPrefix_castSucc_snoc {n : ℕ} (t : Fin n) (yPrev : Fin n → α) (yLast : α) :
    historyPrefix t.castSucc (Fin.snoc yPrev yLast) = historyPrefix t yPrev := by
  ext j
  simp only [historyPrefix_apply]
  have hlt : j.val < n := j.isLt.trans t.isLt
  exact @Fin.snoc_castSucc n (fun _ ↦ α) yLast yPrev ⟨j.val, hlt⟩

/-- Restricting `Fin.snoc yPrev yLast` to the prefix before `Fin.last n` recovers `yPrev`. -/
@[simp, grind =]
theorem historyPrefix_last_snoc {n : ℕ} (yPrev : Fin n → α) (yLast : α) :
    historyPrefix (Fin.last n) (Fin.snoc yPrev yLast) = yPrev := by
  ext j
  simp only [historyPrefix_apply]
  exact @Fin.snoc_castSucc n (fun _ ↦ α) yLast yPrev j

/-! ### Feedback encoders and common-agent two-stage decomposition -/

/-- A horizon-$n$ deterministic feedback encoder $f^i = (f^i_t)_{t < n}$ for user $i$, mapping the
private message $m^i \in \mathcal{M}^i$ and past channel outputs $y_{1:t-1} \in \mathcal{Y}^t$ to
the transmitted input symbol $x^i_t \in \mathcal{X}^i$. -/
abbrev FeedbackEncoder (Mᵢ Xᵢ Y : Type*) (n : ℕ) : Type _ :=
  ∀ t : Fin n, Mᵢ → (Fin t.val → Y) → Xᵢ

/-- A horizon-$n$ full-history feedback encoder $\tilde{f}^i = (\tilde{f}^i_t)_{t < n}$ for user
$i$, mapping the private message $m^i$, past transmitted symbols $x^i_{1:t-1}$, and past channel
outputs $y_{1:t-1}$ to the transmitted input symbol $x^i_t$. -/
abbrev FullFeedbackEncoder (Mᵢ Xᵢ Y : Type*) (n : ℕ) : Type _ :=
  ∀ t : Fin n, Mᵢ → (Fin t.val → Xᵢ) → (Fin t.val → Y) → Xᵢ

/-- A horizon-$n$ common-agent deterministic policy $\phi = (\phi_t)_{t < n}$, mapping the common
feedback observation history $y_{1:t-1} \in \mathcal{Y}^t$ at each step $t$ to a pair of partial
encoding functions $e_t = (e^1_t, e^2_t) \in \mathcal{E}^1 \times \mathcal{E}^2$. -/
abbrev CommonAgentPolicy (M₁ M₂ X₁ X₂ Y : Type*) (n : ℕ) : Type _ :=
  ∀ t : Fin n, (Fin t.val → Y) → PartialEncoderPair M₁ M₂ X₁ X₂

/-- Auxiliary strong recursion computing the transmitted symbol $x^i_k$ of a `FullFeedbackEncoder`
$\tilde{f}^i$ at step $k < n$ from $(m^i, y_{1:k-1})$. -/
def fullFeedbackEvalAux {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (fTilde : FullFeedbackEncoder Mᵢ Xᵢ Y n) (m : Mᵢ) :
    ∀ (k : ℕ) (_ : k < n), (Fin k → Y) → Xᵢ
  | k, hk, yPrev =>
      fTilde ⟨k, hk⟩ m
        (fun j : Fin k ↦
          fullFeedbackEvalAux fTilde m j.val (j.isLt.trans hk) (historyPrefix j yPrev))
        yPrev

/-- Reduction of a full-history feedback encoder $\tilde{f}^i_t(m^i, x^i_{1:t-1}, y_{1:t-1})$ to an
output-only feedback encoder $f^i_t(m^i, y_{1:t-1})$ (Equation (2) of Section II). -/
def fullFeedbackToFeedback {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (fTilde : FullFeedbackEncoder Mᵢ Xᵢ Y n) : FeedbackEncoder Mᵢ Xᵢ Y n :=
  fun t m yPrev ↦ fullFeedbackEvalAux fTilde m t.val t.isLt yPrev

/-- Definitional unfolding of `fullFeedbackToFeedback`. -/
lemma fullFeedbackToFeedback_def {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (fTilde : FullFeedbackEncoder Mᵢ Xᵢ Y n) (t : Fin n) (m : Mᵢ) (yPrev : Fin t.val → Y) :
    fullFeedbackToFeedback fTilde t m yPrev =
      fullFeedbackEvalAux fTilde m t.val t.isLt yPrev := by rfl

/-- **Equation (2) reduction identity**: at every time step $t$, the reduced feedback encoder
$f^i_t(m^i, y_{1:t-1}) = \mathrm{fullFeedbackToFeedback}(\tilde{f}^i)_t(m^i, y_{1:t-1})$ equals
$\tilde{f}^i_t(m^i, x^i_{1:t-1}, y_{1:t-1})$ where $x^i_s = f^i_s(m^i, y_{1:s-1})$ for $s < t$. -/
theorem fullFeedbackToFeedback_eq {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (fTilde : FullFeedbackEncoder Mᵢ Xᵢ Y n) (t : Fin n) (m : Mᵢ) (yPrev : Fin t.val → Y) :
    fullFeedbackToFeedback fTilde t m yPrev =
      fTilde t m
        (fun j : Fin t.val ↦
          fullFeedbackToFeedback fTilde ⟨j.val, j.isLt.trans t.isLt⟩ m (historyPrefix j yPrev))
        yPrev := by
  rcases t with ⟨k, hk⟩
  rw [fullFeedbackToFeedback_def, fullFeedbackEvalAux]
  rfl

/-- Embedding an output-feedback encoder $f^i$ as a `FullFeedbackEncoder` that ignores $x^i_{1:t-1}$
and reducing back via `fullFeedbackToFeedback` is the identity. -/
@[simp]
theorem fullFeedbackToFeedback_ignoreInputs {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y n) :
    fullFeedbackToFeedback (fun t m _xPrev yPrev ↦ f t m yPrev) = f := by
  funext t m yPrev
  rw [fullFeedbackToFeedback_eq]

/-- **Common-agent two-stage encoding equivalence** (Section III.C, lines 353–359): a pair of
feedback encoders $(f^1, f^2)$ is canonically equivalent via currying to a common-agent policy
$\phi$ generating partial encoding pairs $e_t = (e^1_t, e^2_t) = \phi_t[y_{1:t-1}]$ evaluated at
private messages $x^i_t = e^i_t(m^i) = \phi^i_t[y_{1:t-1}](m^i)$. -/
def feedbackEncoderPairEquivCommonAgentPolicy (M₁ M₂ X₁ X₂ Y : Type*) (n : ℕ) :
    (FeedbackEncoder M₁ X₁ Y n × FeedbackEncoder M₂ X₂ Y n) ≃
      CommonAgentPolicy M₁ M₂ X₁ X₂ Y n where
  toFun fg t yPrev := (fun m₁ ↦ fg.1 t m₁ yPrev, fun m₂ ↦ fg.2 t m₂ yPrev)
  invFun φ := (fun t m₁ yPrev ↦ (φ t yPrev).1 m₁, fun t m₂ yPrev ↦ (φ t yPrev).2 m₂)
  left_inv _ := rfl
  right_inv _ := rfl

/-- First-user evaluation of `feedbackEncoderPairEquivCommonAgentPolicy`. -/
@[simp, grind =]
theorem feedbackEncoderPairEquivCommonAgentPolicy_apply_fst {n : ℕ}
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (t : Fin n) (yPrev : Fin t.val → Y) (m₁ : M₁) :
    (feedbackEncoderPairEquivCommonAgentPolicy M₁ M₂ X₁ X₂ Y n (f₁, f₂) t yPrev).1 m₁ =
      f₁ t m₁ yPrev := by rfl

/-- Second-user evaluation of `feedbackEncoderPairEquivCommonAgentPolicy`. -/
@[simp, grind =]
theorem feedbackEncoderPairEquivCommonAgentPolicy_apply_snd {n : ℕ}
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (t : Fin n) (yPrev : Fin t.val → Y) (m₂ : M₂) :
    (feedbackEncoderPairEquivCommonAgentPolicy M₁ M₂ X₁ X₂ Y n (f₁, f₂) t yPrev).2 m₂ =
      f₂ t m₂ yPrev := by rfl

/-- Inverse evaluation of `feedbackEncoderPairEquivCommonAgentPolicy`. -/
@[simp, grind =]
theorem feedbackEncoderPairEquivCommonAgentPolicy_symm_apply {n : ℕ}
    (φ : CommonAgentPolicy M₁ M₂ X₁ X₂ Y n) :
    (feedbackEncoderPairEquivCommonAgentPolicy M₁ M₂ X₁ X₂ Y n).symm φ =
      (fun t m₁ yPrev ↦ (φ t yPrev).1 m₁, fun t m₂ yPrev ↦ (φ t yPrev).2 m₂) := by rfl

/-- Transmitted input sequence $x^i_{1:n}$ produced by feedback encoder $f^i$ on message $m^i$
and output trajectory $y_{1:n}$. -/
@[expose]
def transmittedWord {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y n) (m : Mᵢ) (y : Fin n → Y) : Fin n → Xᵢ :=
  fun t ↦ f t m (historyPrefix t y)

/-- Definitional unfolding of `transmittedWord`. -/
lemma transmittedWord_def {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y n) (m : Mᵢ) (y : Fin n → Y) :
    transmittedWord f m y = fun t ↦ f t m (historyPrefix t y) := by rfl

/-- Pointwise evaluation of `transmittedWord f m y` at step `t`. -/
@[simp, grind =]
theorem transmittedWord_apply {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y n) (m : Mᵢ) (y : Fin n → Y) (t : Fin n) :
    transmittedWord f m y t = f t m (historyPrefix t y) := by rfl

end ChannelAndPrefixes

/-! ### Transmission schemes, output likelihoods, rollout laws, and decoding error probability -/

section TransmissionSchemeAndRollout

variable {M₁ M₂ X₁ X₂ Y : Type*}

/-- A fixed-length horizon-$n$ transmission scheme $s = (f^1, f^2, g)$ for the two-user MAC-NF
(Section II, lines 230–239), consisting of feedback encoders $f^1, f^2$ and a block decoder
$g : \mathcal{Y}^n \to \mathcal{M}^1 \times \mathcal{M}^2$. -/
@[ext]
structure TransmissionScheme (M₁ M₂ X₁ X₂ Y : Type*) (n : ℕ) where
  /-- User 1 feedback encoding functions $f^1_{1:n}$. -/
  encoder₁ : FeedbackEncoder M₁ X₁ Y n
  /-- User 2 feedback encoding functions $f^2_{1:n}$. -/
  encoder₂ : FeedbackEncoder M₂ X₂ Y n
  /-- Terminal message estimation function
  $g : \mathcal{Y}^n \to \mathcal{M}^1 \times \mathcal{M}^2$. -/
  decoder : (Fin n → Y) → M₁ × M₂

/-- Restricting a horizon-$(n+1)$ feedback encoder to the first $n$ time steps. -/
@[expose]
def initFeedbackEncoder {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y (n + 1)) : FeedbackEncoder Mᵢ Xᵢ Y n :=
  fun t m yPrev ↦ f t.castSucc m yPrev

/-- Definitional unfolding of `initFeedbackEncoder`. -/
lemma initFeedbackEncoder_def {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y (n + 1)) :
    initFeedbackEncoder f = fun t m yPrev ↦ f t.castSucc m yPrev := by rfl

/-- Evaluating `initFeedbackEncoder f` at `t : Fin n` yields `f t.castSucc`. -/
@[simp, grind =]
theorem initFeedbackEncoder_apply {Mᵢ Xᵢ Y : Type*} {n : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y (n + 1)) (t : Fin n) (m : Mᵢ) (yPrev : Fin t.val → Y) :
    initFeedbackEncoder f t m yPrev = f t.castSucc m yPrev := by rfl

/-- Conditional probability $\mathbb{P}^f(Y_{1:n} = y_{1:n} \mid M = m) =
\prod_{t=1}^n Q(y_t \mid f^1_t(m^1, y_{1:t-1}), f^2_t(m^2, y_{1:t-1}))$ of observing output
trajectory $y : \mathrm{Fin}\,n \to Y$ given message pair $m = (m^1, m^2)$. -/
@[expose]
def outputLikelihood {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) (y : Fin n → Y) : ℝ≥0∞ :=
  ∏ t : Fin n, Q (f₁ t m.1 (historyPrefix t y), f₂ t m.2 (historyPrefix t y)) (y t)

/-- Definitional unfolding of `outputLikelihood`. -/
lemma outputLikelihood_def {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) (y : Fin n → Y) :
    outputLikelihood Q f₁ f₂ m y =
      ∏ t : Fin n, Q (f₁ t m.1 (historyPrefix t y), f₂ t m.2 (historyPrefix t y)) (y t) := by rfl

/-- At horizon $n = 0$, `outputLikelihood` is identically $1$. -/
@[simp, grind =]
theorem outputLikelihood_zero (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y 0) (f₂ : FeedbackEncoder M₂ X₂ Y 0)
    (m : M₁ × M₂) (y : Fin 0 → Y) :
    outputLikelihood Q f₁ f₂ m y = 1 := by
  simp [outputLikelihood_def]

/-- **Memoryless one-step factorization of `outputLikelihood`** (Equation (1) of Section II):
extending an output history $y_{1:n}$ by $y_{n+1}$ multiplies the likelihood by the memoryless
channel transition probability $Q(y_{n+1} \mid x^1_{n+1}, x^2_{n+1})$. -/
theorem outputLikelihood_snoc {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y (n + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (n + 1))
    (m : M₁ × M₂) (yPrev : Fin n → Y) (yLast : Y) :
    outputLikelihood Q f₁ f₂ m (Fin.snoc yPrev yLast) =
      outputLikelihood Q (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) m yPrev *
        Q (f₁ (Fin.last n) m.1 yPrev, f₂ (Fin.last n) m.2 yPrev) yLast := by
  rw [outputLikelihood_def, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [historyPrefix_castSucc_snoc]
  · simp [historyPrefix_last_snoc]

/-- Every output trajectory likelihood `outputLikelihood Q f₁ f₂ m y` is finite (`≠ ∞`). -/
theorem outputLikelihood_ne_top {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) (y : Fin n → Y) :
    outputLikelihood Q f₁ f₂ m y ≠ ∞ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Fin.snoc_init_self y, outputLikelihood_snoc]
    exact ENNReal.mul_ne_top (ih _ _ _) ((Q _).apply_ne_top _)

/-- On a finite output alphabet `Y`, the output likelihoods `outputLikelihood Q f₁ f₂ m y` sum to
$1$ over all $y : \mathrm{Fin}\,n \to Y$. -/
theorem sum_outputLikelihood_eq_one [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) (m : M₁ × M₂) :
    ∑ y : Fin n → Y, outputLikelihood Q f₁ f₂ m y = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, outputLikelihood_zero]
  | succ k ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Y)).sum_comp, Fintype.sum_prod_type_right]
    have hstep : ∀ yPrev : Fin k → Y,
        (∑ yLast : Y,
          outputLikelihood Q f₁ f₂ m (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Y) (yLast, yPrev))) =
          outputLikelihood Q (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) m yPrev := by
      intro yPrev
      change (∑ yLast : Y, outputLikelihood Q f₁ f₂ m (Fin.snoc yPrev yLast)) = _
      simp_rw [outputLikelihood_snoc, ← Finset.mul_sum]
      have hQ : (∑ yLast : Y,
          Q (f₁ (Fin.last k) m.1 yPrev, f₂ (Fin.last k) m.2 yPrev) yLast) = 1 := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _), (Q _).tsum_coe]
      rw [hQ, mul_one]
    simp_rw [hstep]
    exact ih (initFeedbackEncoder f₁) (initFeedbackEncoder f₂)

/-- Conditional output distribution $\mathbb{P}^f(Y_{1:n} = \cdot \mid M = m) \in
\mathrm{PMF}(\mathcal{Y}^n)$ induced by feedback encoders $(f^1, f^2)$ and message pair $m$. -/
def outputCondPMF [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) : PMF (Fin n → Y) :=
  PMF.ofFintype (outputLikelihood Q f₁ f₂ m) (sum_outputLikelihood_eq_one Q f₁ f₂ m)

/-- Definitional unfolding of `outputCondPMF`. -/
lemma outputCondPMF_def [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) :
    outputCondPMF Q f₁ f₂ m =
      PMF.ofFintype (outputLikelihood Q f₁ f₂ m) (sum_outputLikelihood_eq_one Q f₁ f₂ m) := by rfl

/-- Evaluating `outputCondPMF Q f₁ f₂ m` at `y` gives `outputLikelihood Q f₁ f₂ m y`. -/
@[simp, grind =]
theorem outputCondPMF_apply [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) (y : Fin n → Y) :
    outputCondPMF Q f₁ f₂ m y = outputLikelihood Q f₁ f₂ m y := by rfl

/-- Joint probability mass function $\mathbb{P}^f(m, y_{1:n}) = \pi_0(m)\, \mathbb{P}^f(y_{1:n}
\mid m)$ on $(\mathcal{M}^1 \times \mathcal{M}^2) \times \mathcal{Y}^n$ induced by message prior
$\pi_0$ and feedback encoders $(f^1, f^2)$. -/
def schemeJointPMF [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂)) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    PMF ((M₁ × M₂) × (Fin n → Y)) :=
  channelJointPMF π₀ (outputCondPMF Q f₁ f₂)

/-- Definitional unfolding of `schemeJointPMF`. -/
lemma schemeJointPMF_def [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂)) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    schemeJointPMF Q π₀ f₁ f₂ = channelJointPMF π₀ (outputCondPMF Q f₁ f₂) := by rfl

/-- Pointwise evaluation of `schemeJointPMF Q π₀ f₁ f₂` at `(m, y)`. -/
@[simp, grind =]
theorem schemeJointPMF_apply [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂)) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) (y : Fin n → Y) :
    schemeJointPMF Q π₀ f₁ f₂ (m, y) = π₀ m * outputLikelihood Q f₁ f₂ m y := by
  rw [schemeJointPMF_def, channelJointPMF_apply, outputCondPMF_apply]

/-- Marginal output distribution $\mathbb{P}^f(Y_{1:n} = y_{1:n})$ on $\mathcal{Y}^n$. -/
def schemeOutputPMF [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂)) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    PMF (Fin n → Y) :=
  channelOutputPMF π₀ (outputCondPMF Q f₁ f₂)

/-- Definitional unfolding of `schemeOutputPMF`. -/
lemma schemeOutputPMF_def [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂)) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    schemeOutputPMF Q π₀ f₁ f₂ = channelOutputPMF π₀ (outputCondPMF Q f₁ f₂) := by rfl

/-- On finite message alphabets, `schemeOutputPMF` sums `π₀ m * outputLikelihood` over `m`. -/
theorem schemeOutputPMF_apply_fintype [Fintype M₁] [Fintype M₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) (y : Fin n → Y) :
    schemeOutputPMF Q π₀ f₁ f₂ y = ∑ m : M₁ × M₂, π₀ m * outputLikelihood Q f₁ f₂ m y := by
  rw [schemeOutputPMF_def, channelOutputPMF_apply_fintype]
  rfl

/-- Decoding error probability $P_e(s) = \mathbb{P}^s((M^1, M^2) \neq (\hat{M}^1, \hat{M}^2))$ of a
transmission scheme $s = (f^1, f^2, g)$ under message prior $\pi_0$ (Equation (4), Section II). -/
def schemeErrorProb [Fintype M₁] [Fintype M₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n) : ℝ := by
  classical
  exact ∑ y : Fin n → Y, ∑ m : M₁ × M₂,
    if s.decoder y ≠ m then (schemeJointPMF Q π₀ s.encoder₁ s.encoder₂ (m, y)).toReal else 0

/-- Definitional unfolding of `schemeErrorProb`. -/
lemma schemeErrorProb_def [Fintype M₁] [Fintype M₂] [Fintype Y] [DecidableEq M₁] [DecidableEq M₂]
    {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n) :
    schemeErrorProb Q π₀ s =
      ∑ y : Fin n → Y, ∑ m : M₁ × M₂,
        if s.decoder y ≠ m then
          (schemeJointPMF Q π₀ s.encoder₁ s.encoder₂ (m, y)).toReal
        else 0 := by
  rw [schemeErrorProb]
  congr!

/-- The decoding error probability `schemeErrorProb Q π₀ s` is always nonnegative. -/
theorem schemeErrorProb_nonneg [Fintype M₁] [Fintype M₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n) :
    0 ≤ schemeErrorProb Q π₀ s := by
  classical
  rw [schemeErrorProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- **Complement formula for `schemeErrorProb`**:
$P_e(s) = 1 - \sum_{y_{1:n}} \mathbb{P}^s(g(y_{1:n}), y_{1:n})$. -/
theorem schemeErrorProb_eq_one_sub_correctProb [Fintype M₁] [Fintype M₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n) :
    schemeErrorProb Q π₀ s =
      1 - ∑ y : Fin n → Y,
        (schemeJointPMF Q π₀ s.encoder₁ s.encoder₂ (s.decoder y, y)).toReal := by
  classical
  set J := schemeJointPMF Q π₀ s.encoder₁ s.encoder₂
  have htot : (∑ y : Fin n → Y, ∑ m : M₁ × M₂, (J (m, y)).toReal) = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun z : (M₁ × M₂) × (Fin n → Y) ↦ (J z).toReal)]
    exact J.sum_toReal_eq_one
  have hrow : ∀ y : Fin n → Y,
      (∑ m : M₁ × M₂, if s.decoder y ≠ m then (J (m, y)).toReal else 0) +
        (J (s.decoder y, y)).toReal =
      ∑ m : M₁ × M₂, (J (m, y)).toReal := fun y ↦ by
    have hsplit : ∀ m : M₁ × M₂,
        (if s.decoder y ≠ m then (J (m, y)).toReal else 0) +
          (if s.decoder y = m then (J (m, y)).toReal else 0) = (J (m, y)).toReal := fun m ↦ by
      by_cases h : s.decoder y = m <;> simp [h]
    rw [← Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
    simp
  have hsum := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) ↦ hrow y
  rw [Finset.sum_add_distrib, htot] at hsum
  rw [schemeErrorProb_def]
  linarith

/-- The decoding error probability `schemeErrorProb Q π₀ s` is at most $1$. -/
theorem schemeErrorProb_le_one [Fintype M₁] [Fintype M₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n) :
    schemeErrorProb Q π₀ s ≤ 1 := by
  rw [schemeErrorProb_eq_one_sub_correctProb]
  linarith [Finset.sum_nonneg fun (y : Fin n → Y) (_ : y ∈ Finset.univ) ↦
    ENNReal.toReal_nonneg (a := schemeJointPMF Q π₀ s.encoder₁ s.encoder₂ (s.decoder y, y))]

end TransmissionSchemeAndRollout

/-! ### DSAHT Problem (P1) and Maximum-Likelihood / MAP Decoder Optimality -/

section DSAHTAndMLDecoder

variable {M₁ M₂ X₁ X₂ Y : Type*}

/-- Finite-space equivalence for `TransmissionScheme M₁ M₂ X₁ X₂ Y n`. -/
private def transmissionSchemeEquivTuple (M₁ M₂ X₁ X₂ Y : Type*) (n : ℕ) :
    TransmissionScheme M₁ M₂ X₁ X₂ Y n ≃
      (FeedbackEncoder M₁ X₁ Y n × FeedbackEncoder M₂ X₂ Y n × ((Fin n → Y) → M₁ × M₂)) where
  toFun s := (s.encoder₁, s.encoder₂, s.decoder)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFiniteTransmissionScheme [Finite M₁] [Finite M₂] [Finite X₁] [Finite X₂]
    [Finite Y] (n : ℕ) :
    Finite (TransmissionScheme M₁ M₂ X₁ X₂ Y n) :=
  Finite.of_equiv _ (transmissionSchemeEquivTuple M₁ M₂ X₁ X₂ Y n).symm

variable [Fintype M₁] [Fintype M₂] [Fintype Y]

/-- Maximum-Likelihood / Maximum-A-Posteriori decoder $g_{\mathrm{ML}} : \mathcal{Y}^n \to
\mathcal{M}^1 \times \mathcal{M}^2$ (Section III.A, line 274), selecting for each output word
$y_{1:n}$ a message pair $\hat{m} \in \mathcal{M}^1 \times \mathcal{M}^2$ maximizing the joint mass
$\mathbb{P}^f(\hat{m}, y_{1:n}) = \pi_0(\hat{m})\, \mathbb{P}^f(y_{1:n} \mid \hat{m})$. -/
def mlDecoder [Nonempty M₁] [Nonempty M₂] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂)) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (y : Fin n → Y) : M₁ × M₂ :=
  (Finset.univ.exists_max_image
    (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal)
    Finset.univ_nonempty).choose

/-- At every output trajectory $y$, `mlDecoder Q π₀ f₁ f₂ y` maximizes the joint probability
`(schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal` over all $m \in M₁ \times M₂$. -/
theorem le_schemeJointPMF_mlDecoder [Nonempty M₁] [Nonempty M₂] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (y : Fin n → Y) (m : M₁ × M₂) :
    (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal ≤
      (schemeJointPMF Q π₀ f₁ f₂ (mlDecoder Q π₀ f₁ f₂ y, y)).toReal :=
  (Finset.univ.exists_max_image
    (fun m' : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m', y)).toReal)
    Finset.univ_nonempty).choose_spec.2 m (Finset.mem_univ m)

/-- The joint probability at `mlDecoder Q π₀ f₁ f₂ y` equals the finite maximum
`Finset.univ.sup' Finset.univ_nonempty (fun m ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal)`. -/
theorem schemeJointPMF_mlDecoder_eq_sup' [Nonempty M₁] [Nonempty M₂] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (y : Fin n → Y) :
    (schemeJointPMF Q π₀ f₁ f₂ (mlDecoder Q π₀ f₁ f₂ y, y)).toReal =
      Finset.univ.sup' Finset.univ_nonempty
        (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal) := by
  refine le_antisymm
    (Finset.le_sup' (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal)
      (Finset.mem_univ _))
    (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦
      le_schemeJointPMF_mlDecoder Q π₀ f₁ f₂ y m)

/-- Transmission scheme $(f^1, f^2, g_{\mathrm{ML}})$ pairing encoders $(f^1, f^2)$ with the
optimal ML/MAP decoder `mlDecoder Q π₀ f₁ f₂`. -/
def mlTransmissionScheme [Nonempty M₁] [Nonempty M₂] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂)) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    TransmissionScheme M₁ M₂ X₁ X₂ Y n where
  encoder₁ := f₁
  encoder₂ := f₂
  decoder := mlDecoder Q π₀ f₁ f₂

/-- **Optimality of the ML/MAP decoder $g_{\mathrm{ML}}$** (Section III.A, line 274): for any pair
of feedback encoders $(f^1, f^2)$ and any decoder $g$, replacing $g$ by $g_{\mathrm{ML}}$ cannot
increase the terminal error probability $P_e(s)$. -/
theorem schemeErrorProb_mlDecoder_le [Nonempty M₁] [Nonempty M₂] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n) :
    schemeErrorProb Q π₀ (mlTransmissionScheme Q π₀ s.encoder₁ s.encoder₂) ≤
      schemeErrorProb Q π₀ s := by
  rw [schemeErrorProb_eq_one_sub_correctProb, schemeErrorProb_eq_one_sub_correctProb]
  have hsum : (∑ y : Fin n → Y,
      (schemeJointPMF Q π₀ s.encoder₁ s.encoder₂ (s.decoder y, y)).toReal) ≤
    ∑ y : Fin n → Y,
      (schemeJointPMF Q π₀ s.encoder₁ s.encoder₂
        (mlDecoder Q π₀ s.encoder₁ s.encoder₂ y, y)).toReal :=
    Finset.sum_le_sum fun y _ ↦
      le_schemeJointPMF_mlDecoder Q π₀ s.encoder₁ s.encoder₂ y (s.decoder y)
  dsimp [mlTransmissionScheme]
  linarith

/-- Explicit terminal formula for the error probability of `mlTransmissionScheme`:
$P_e(f^1, f^2, g_{\mathrm{ML}}) = 1 - \sum_{y_{1:n}} \max_{m^1, m^2}
\mathbb{P}^f(m^1, m^2, y_{1:n})$. -/
theorem schemeErrorProb_mlDecoder_eq [Nonempty M₁] [Nonempty M₂] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    schemeErrorProb Q π₀ (mlTransmissionScheme Q π₀ f₁ f₂) =
      1 - ∑ y : Fin n → Y,
        Finset.univ.sup' Finset.univ_nonempty
          (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal) := by
  rw [schemeErrorProb_eq_one_sub_correctProb]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ schemeJointPMF_mlDecoder_eq_sup' Q π₀ f₁ f₂ y

/-- **DSAHT Optimal Error Probability (Problem P1)** (Section III.A, Problem (P1), line 270):
$P_e = \inf_s P_e(s)$ over all horizon-$n$ transmission schemes $s = (f, g)$. -/
@[expose]
def dsahtMinErrorProb (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (n : ℕ) : ℝ :=
  sInf (Set.range fun s : TransmissionScheme M₁ M₂ X₁ X₂ Y n ↦ schemeErrorProb Q π₀ s)

/-- Definitional unfolding of `dsahtMinErrorProb`. -/
lemma dsahtMinErrorProb_def (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (n : ℕ) :
    dsahtMinErrorProb Q π₀ n =
      sInf (Set.range fun s : TransmissionScheme M₁ M₂ X₁ X₂ Y n ↦ schemeErrorProb Q π₀ s) := by rfl

private lemma bddBelow_range_schemeErrorProb (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (n : ℕ) :
    BddBelow (Set.range fun s : TransmissionScheme M₁ M₂ X₁ X₂ Y n ↦ schemeErrorProb Q π₀ s) :=
  ⟨0, by rintro _ ⟨s, rfl⟩; exact schemeErrorProb_nonneg Q π₀ s⟩

/-- Every transmission scheme $s$ has error probability at least `dsahtMinErrorProb Q π₀ n`. -/
theorem dsahtMinErrorProb_le (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) {n : ℕ}
    (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n) :
    dsahtMinErrorProb Q π₀ n ≤ schemeErrorProb Q π₀ s :=
  csInf_le (bddBelow_range_schemeErrorProb Q π₀ n) ⟨s, rfl⟩

/-- Nonnegativity of `dsahtMinErrorProb Q π₀ n` on nonempty alphabets. -/
theorem dsahtMinErrorProb_nonneg [Nonempty M₁] [Nonempty M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (n : ℕ) :
    0 ≤ dsahtMinErrorProb Q π₀ n := by
  obtain ⟨m₁⟩ := ‹Nonempty M₁›
  obtain ⟨m₂⟩ := ‹Nonempty M₂›
  obtain ⟨x₁⟩ := ‹Nonempty X₁›
  obtain ⟨x₂⟩ := ‹Nonempty X₂›
  let s₀ : TransmissionScheme M₁ M₂ X₁ X₂ Y n :=
    { encoder₁ := fun _ _ _ ↦ x₁
      encoder₂ := fun _ _ _ ↦ x₂
      decoder := fun _ ↦ (m₁, m₂) }
  exact le_csInf ⟨schemeErrorProb Q π₀ s₀, ⟨s₀, rfl⟩⟩ fun _ ⟨s, hs⟩ ↦
    hs ▸ schemeErrorProb_nonneg Q π₀ s

/-- **Attainment of the DSAHT minimum error probability (P1)**: on finite nonempty alphabets,
`dsahtMinErrorProb Q π₀ n` is the least element of `Set.range (schemeErrorProb Q π₀)`. -/
theorem isLeast_range_schemeErrorProb [Nonempty M₁] [Nonempty M₂]
    [Finite X₁] [Nonempty X₁] [Finite X₂] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (n : ℕ) :
    IsLeast (Set.range fun s : TransmissionScheme M₁ M₂ X₁ X₂ Y n ↦ schemeErrorProb Q π₀ s)
      (dsahtMinErrorProb Q π₀ n) := by
  classical
  let _ : Fintype (TransmissionScheme M₁ M₂ X₁ X₂ Y n) := Fintype.ofFinite _
  obtain ⟨m₁⟩ := ‹Nonempty M₁›
  obtain ⟨m₂⟩ := ‹Nonempty M₂›
  obtain ⟨x₁⟩ := ‹Nonempty X₁›
  obtain ⟨x₂⟩ := ‹Nonempty X₂›
  have _ : Nonempty (TransmissionScheme M₁ M₂ X₁ X₂ Y n) :=
    ⟨⟨fun _ _ _ ↦ x₁, fun _ _ _ ↦ x₂, fun _ ↦ (m₁, m₂)⟩⟩
  let S : Finset ℝ := Finset.univ.image fun s : TransmissionScheme M₁ M₂ X₁ X₂ Y n ↦
    schemeErrorProb Q π₀ s
  have hS_ne : S.Nonempty := Finset.univ_nonempty.image _
  have hcoe : (S : Set ℝ) =
      Set.range fun s : TransmissionScheme M₁ M₂ X₁ X₂ Y n ↦ schemeErrorProb Q π₀ s := by
    simp [S]
  have hleast : IsLeast
      (Set.range fun s : TransmissionScheme M₁ M₂ X₁ X₂ Y n ↦ schemeErrorProb Q π₀ s)
      (S.min' hS_ne) := by
    rw [← hcoe]
    exact ⟨Finset.min'_mem S hS_ne, fun a ha ↦ Finset.min'_le S a ha⟩
  rwa [dsahtMinErrorProb_def, hleast.csInf_eq]

/-- **Reduction of DSAHT (P1) to ML-decoded schemes**: the minimum error probability
`dsahtMinErrorProb Q π₀ n` is attained by a scheme of the form
`mlTransmissionScheme Q π₀ f₁ f₂`. -/
theorem exists_mlTransmissionScheme_eq_dsahtMinErrorProb [Nonempty M₁] [Nonempty M₂]
    [Finite X₁] [Nonempty X₁] [Finite X₂] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (n : ℕ) :
    ∃ (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n),
      schemeErrorProb Q π₀ (mlTransmissionScheme Q π₀ f₁ f₂) = dsahtMinErrorProb Q π₀ n := by
  obtain ⟨⟨s, hs_eq⟩, _⟩ := isLeast_range_schemeErrorProb Q π₀ n
  refine ⟨s.encoder₁, s.encoder₂, le_antisymm ?_ (dsahtMinErrorProb_le Q π₀ _)⟩
  exact (schemeErrorProb_mlDecoder_le Q π₀ s).trans_eq hs_eq

end DSAHTAndMLDecoder

end Papers.arxiv_2202_02320
