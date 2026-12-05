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

public import Papers.arxiv_2205_03728.BayesianPredictor

/-!
# Global Sequential Covering and Smooth Truncated Bayesian Predictor (`arXiv:2205.03728v1`, §3.1)

Formalizes global sequential $\alpha$-covering (Definition 1 `\label{def1}`), the smooth
truncation operator $\tilde{g}(\mathbf{x}^t) = (g(\mathbf{x}^t) + \alpha) / (1 + 2\alpha)$, the
smooth truncated Bayesian predictor (Algorithm 2 `\label{alg:2}`), the likelihood ratio bound for
truncated coverings (Lemma 4 `\label{lem3}`, Appendix B), Theorem 1 (`\label{th1}` /
`\label{eq-general}`), and the tightness example showing the leading constant `2` is optimal
from Section 3 and Appendix B of
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Global sequential covering & smooth truncation (Definition 1 & Algorithm 2)**:
  `Papers.«arxiv-2205.03728».IsGlobalSeqCover`,
  `Papers.«arxiv-2205.03728».ValidSeqCover`,
  `Papers.«arxiv-2205.03728».smoothTruncate`,
  `Papers.«arxiv-2205.03728».smoothTruncate_mem_Ioo`,
  `Papers.«arxiv-2205.03728».smoothTruncate_injective`,
  `Papers.«arxiv-2205.03728».card_image_smoothTruncate`,
  `Papers.«arxiv-2205.03728».smoothTruncBayesStrategy`,
  `Papers.«arxiv-2205.03728».finSmoothTruncBayesStrategy`,
  `Papers.«arxiv-2205.03728».finSmoothTruncBayesStrategy_mem_Ioo`.
- **Likelihood ratio bound & Theorem 1 (`\label{lem3}`, `\label{th1}`)**:
  `Papers.«arxiv-2205.03728».lem3_smoothTrunc_likelihood_ratio`,
  `Papers.«arxiv-2205.03728».lem3_smoothTrunc_likelihood_ratio_div`,
  `Papers.«arxiv-2205.03728».th1_fixed_alpha`,
  `Papers.«arxiv-2205.03728».th1_seqRegret_le_iInf`,
  `Papers.«arxiv-2205.03728».th1_constant_two_sharp`,
  `Papers.«arxiv-2205.03728».th1_universal_constants_ge`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - `\label{def1}` (lines 668–676): `IsGlobalSeqCover`.
  - `\label{alg:2}` (lines 706–723): `smoothTruncate`, `smoothTruncBayesStrategy`,
    `finSmoothTruncBayesStrategy`.
  - `\label{lem3}` / `\label{eq1-lema}` (lines 745–764, Appendix B lines 1173–1210):
    `smoothTruncate_injective`, `card_image_smoothTruncate`,
    `lem3_smoothTrunc_likelihood_ratio`, `lem3_smoothTrunc_likelihood_ratio_div`.
  - `\label{th1}` / `\label{eq-general}` (lines 690–700, proof lines 765–793):
    `th1_fixed_alpha`, `th1_seqRegret_le_iInf`.
  - Optimality of constants (lines 795–809): `th1_constant_two_sharp`,
    `th1_universal_constants_ge`.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. Global Sequential Covering (Definition 1 `\label{def1}`) -/

/-- Definition 1 (`\label{def1}`, lines 668–676): a class $\mathcal{G}$ of sequential functions
$\mathcal{X}^* \to \mathbb{R}$ is a *global sequential $\alpha$-covering* of $\mathcal{H}$ at
scale $T$ if for every $\mathbf{x}^T \in \mathcal{X}^T$ and $h \in \mathcal{H}$, there exists
$g \in \mathcal{G}$ such that $|h(\mathbf{x}_t) - g(\mathbf{x}^t)| \le \alpha$ for all
$t \in \mathrm{Fin}\, T$. -/
def IsGlobalSeqCover {T : ℕ} {X : Type*} (H : Set (X → ℝ)) (G : Set (SeqFun T X))
    (α : ℝ) : Prop :=
  ∀ (x : Fin T → X), ∀ h ∈ H, ∃ g ∈ G, ∀ t : Fin T, |h (x t) - g t (prefixOf x t)| ≤ α

lemma isGlobalSeqCover_def {T : ℕ} {X : Type*} (H : Set (X → ℝ)) (G : Set (SeqFun T X))
    (α : ℝ) :
    IsGlobalSeqCover H G α ↔
      ∀ (x : Fin T → X), ∀ h ∈ H, ∃ g ∈ G, ∀ t : Fin T, |h (x t) - g t (prefixOf x t)| ≤ α := by
  unfold IsGlobalSeqCover
  rfl

lemma isGlobalSeqCover_mono {T : ℕ} {X : Type*} {H : Set (X → ℝ)} {G : Set (SeqFun T X)}
    {α β : ℝ} (hαβ : α ≤ β) (hCov : IsGlobalSeqCover H G α) :
    IsGlobalSeqCover H G β := by
  intro x h hh
  obtain ⟨g, hg, hBound⟩ := hCov x h hh
  exact ⟨g, hg, fun t ↦ (hBound t).trans hαβ⟩

/-- Predicate asserting that a finite set `G : Finset (SeqFun T X)` is a nonempty, `[0, 1]`-valued
global sequential `α`-cover of `H`. -/
def ValidSeqCover {T : ℕ} {X : Type*} (H : Set (X → ℝ)) (α : ℝ)
    (G : Finset (SeqFun T X)) : Prop :=
  G.Nonempty ∧
    (∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1) ∧
    IsGlobalSeqCover H (G : Set (SeqFun T X)) α

lemma validSeqCover_def {T : ℕ} {X : Type*} (H : Set (X → ℝ)) (α : ℝ)
    (G : Finset (SeqFun T X)) :
    ValidSeqCover H α G ↔
      G.Nonempty ∧
        (∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1) ∧
        IsGlobalSeqCover H (G : Set (SeqFun T X)) α := by
  unfold ValidSeqCover
  rfl

/-! ### 2. Smooth Truncation and Smooth Truncated Bayesian Predictor (Algorithm 2) -/

/-- Smooth truncation operator $\tilde{g}(\mathbf{x}^t) = \frac{g(\mathbf{x}^t) + \alpha}
{1 + 2\alpha}$ from Step 4 of Algorithm 2 (`\label{alg:2}`, line 715) and Appendix B
(line 1179). -/
noncomputable def smoothTruncate {T : ℕ} {X : Type*} (α : ℝ) (g : SeqFun T X) : SeqFun T X :=
  fun t xPref ↦ (g t xPref + α) / (1 + 2 * α)

@[simp, grind =]
lemma smoothTruncate_apply {T : ℕ} {X : Type*} (α : ℝ) (g : SeqFun T X)
    (t : Fin T) (xPref : Fin (t.1 + 1) → X) :
    smoothTruncate α g t xPref = (g t xPref + α) / (1 + 2 * α) := by
  dsimp [smoothTruncate]

lemma smoothTruncate_mem_Icc {T : ℕ} {X : Type*} {α : ℝ} (hα : 0 ≤ α)
    {g : SeqFun T X} (hg : ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    (t : Fin T) (xPref : Fin (t.1 + 1) → X) :
    smoothTruncate α g t xPref ∈ Set.Icc (0 : ℝ) 1 := by
  have h01 := hg t xPref
  rw [smoothTruncate_apply]
  refine ⟨div_nonneg (by linarith [h01.1]) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith [h01.2])⟩

lemma smoothTruncate_mem_Ioo {T : ℕ} {X : Type*} {α : ℝ} (hα : 0 < α)
    {g : SeqFun T X} (hg : ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    (t : Fin T) (xPref : Fin (t.1 + 1) → X) :
    smoothTruncate α g t xPref ∈ Set.Ioo (0 : ℝ) 1 := by
  have h01 := hg t xPref
  rw [smoothTruncate_apply]
  refine ⟨div_pos (by linarith [h01.1]) (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith [h01.2])⟩

/-- Smooth truncation is injective on `SeqFun T X` for any `α ≥ 0`. -/
lemma smoothTruncate_injective {T : ℕ} {X : Type*} {α : ℝ} (hα : 0 ≤ α) :
    Function.Injective (smoothTruncate (T := T) (X := X) α) := by
  intro g₁ g₂ hEq
  funext t xPref
  have hVal : smoothTruncate α g₁ t xPref = smoothTruncate α g₂ t xPref :=
    congrFun (congrFun hEq t) xPref
  rw [smoothTruncate_apply, smoothTruncate_apply] at hVal
  have hDen : (1 : ℝ) + 2 * α ≠ 0 := by linarith
  have hNum : g₁ t xPref + α = g₂ t xPref + α := (div_left_inj₀ hDen).mp hVal
  linarith

/-- The smooth-truncated covering $\tilde{\mathcal{G}}$ in Lemma 4 (`\label{lem3}`) has the exact
same cardinality as $\mathcal{G}$: $|\tilde{\mathcal{G}}| = |\mathcal{G}|$. -/
lemma card_image_smoothTruncate {T : ℕ} {X : Type*} (instDec : DecidableEq (SeqFun T X))
    {α : ℝ} (hα : 0 ≤ α) (G : Finset (SeqFun T X)) :
    (@Finset.image _ _ instDec (smoothTruncate α) G).card = G.card :=
  @Finset.card_image_of_injective _ _ (smoothTruncate α) instDec G (smoothTruncate_injective hα)

/-- The smooth truncated Bayesian predictor (Algorithm 2 `\label{alg:2}`, lines 706–723) for a
reference class indexed by `W` with prior measure `μ` and truncation parameter `α`. -/
noncomputable def smoothTruncBayesStrategy {T : ℕ} {X W : Type*} [MeasurableSpace W]
    (g : W → SeqFun T X) (μ : Measure W) (α : ℝ) : OnlineStrategy T X Bool ℝ :=
  bayesStrategy (fun w ↦ smoothTruncate α (g w)) μ

lemma smoothTruncBayesStrategy_def {T : ℕ} {X W : Type*} [MeasurableSpace W]
    (g : W → SeqFun T X) (μ : Measure W) (α : ℝ) :
    smoothTruncBayesStrategy g μ α =
      bayesStrategy (fun w ↦ smoothTruncate α (g w)) μ := by
  dsimp [smoothTruncBayesStrategy]

/-- Finite-index uniform-prior smooth truncated Bayesian predictor (Algorithm 2 `\label{alg:2}`
with uniform counting prior over `W : Finset α'`). -/
noncomputable def finSmoothTruncBayesStrategy {T : ℕ} {X α' : Type*} (W : Finset α')
    (g : α' → SeqFun T X) (α : ℝ) : OnlineStrategy T X Bool ℝ :=
  finBayesStrategy W (fun w ↦ smoothTruncate α (g w))

lemma finSmoothTruncBayesStrategy_def {T : ℕ} {X α' : Type*} (W : Finset α')
    (g : α' → SeqFun T X) (α : ℝ) :
    finSmoothTruncBayesStrategy W g α =
      finBayesStrategy W (fun w ↦ smoothTruncate α (g w)) := by
  dsimp [finSmoothTruncBayesStrategy]

lemma finSmoothTruncBayesStrategy_mem_Ioo {T : ℕ} {X α' : Type*} {W : Finset α'}
    (hW : W.Nonempty) {g : α' → SeqFun T X}
    (hg : ∀ w ∈ W, ∀ t xPref, g w t xPref ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α)
    (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool) :
    finSmoothTruncBayesStrategy W g α t xPref yPrev ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [finSmoothTruncBayesStrategy_def]
  exact finBayesStrategy_mem_Ioo hW
    (fun w hw s xs ↦ smoothTruncate_mem_Ioo hα (hg w hw) s xs) t xPref yPrev

lemma seqProb_evalOnlineStrategy_finSmoothTruncBayesStrategy {T : ℕ} {X α' : Type*}
    {W : Finset α'} (hW : W.Nonempty) {g : α' → SeqFun T X}
    (hg : ∀ w ∈ W, ∀ t xPref, g w t xPref ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) (x : Fin T → X) (y : Fin T → Bool) :
    seqProb (evalOnlineStrategy (finSmoothTruncBayesStrategy W g α) x y) y =
      (∑ w ∈ W, seqFunProb (smoothTruncate α (g w)) x y) / W.card := by
  rw [finSmoothTruncBayesStrategy_def]
  exact seqProb_evalOnlineStrategy_finBayesStrategy hW
    (fun w hw s xs ↦ smoothTruncate_mem_Ioo hα (hg w hw) s xs) x y

/-! ### 3. Likelihood Ratio Bound for Smooth Truncated Coverings (Lemma 4 `\label{lem3}`) -/

private lemma bernProb_le_mul_smoothTruncate {p q α : ℝ} (hα : 0 ≤ α)
    (hClose : |p - q| ≤ α) (y : Bool) :
    bernProb p y ≤ (1 + 2 * α) * bernProb ((q + α) / (1 + 2 * α)) y := by
  have habs := abs_le.mp hClose
  have hden : (1 : ℝ) + 2 * α ≠ 0 := by linarith
  cases y
  · simp only [bernProb_false]
    have hEq : (1 + 2 * α) * (1 - (q + α) / (1 + 2 * α)) = 1 - q + α := by
      field_simp
      ring
    linarith [habs.1]
  · simp only [bernProb_true]
    have hEq : (1 + 2 * α) * ((q + α) / (1 + 2 * α)) = q + α :=
      mul_div_cancel₀ _ hden
    linarith [habs.2]

/-- Lemma 4 (`\label{lem3}` / `\label{eq1-lema}`, lines 745–764 & Appendix B lines 1173–1210):
if $\mathcal{G}$ is a global sequential $\alpha$-covering of $\mathcal{H} \subset
[0, 1]^{\mathcal{X}}$ with $\alpha \ge 0$, then for every $(\mathbf{x}^T, y^T)$ and
$h \in \mathcal{H}$, there exists $g \in \mathcal{G}$ whose smooth truncation
$\tilde{g} = \mathrm{smoothTruncate}\,\alpha\,g$ satisfies
$P_h(y^T \mid \mathbf{x}^T) \le (1 + 2\alpha)^T p_{\tilde{g}}(y^T \mid \mathbf{x}^T)$. -/
theorem lem3_smoothTrunc_likelihood_ratio {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {G : Set (SeqFun T X)} {α : ℝ} (hα : 0 ≤ α)
    (hCov : IsGlobalSeqCover H G α)
    (x : Fin T → X) (y : Fin T → Bool) {h : X → ℝ} (hh : h ∈ H) :
    ∃ g ∈ G,
      expertProb h x y ≤ (1 + 2 * α) ^ T * seqFunProb (smoothTruncate α g) x y := by
  obtain ⟨g, hg, hClose⟩ := hCov x h hh
  refine ⟨g, hg, ?_⟩
  rw [expertProb_def, seqFunProb_def, seqProb_def, seqProb_def]
  have hStep : ∀ t : Fin T,
      bernProb (h (x t)) (y t) ≤
        (1 + 2 * α) * bernProb (smoothTruncate α g t (prefixOf x t)) (y t) :=
    fun t ↦ bernProb_le_mul_smoothTruncate hα (hClose t) (y t)
  have hProd :
      (∏ t : Fin T, bernProb (h (x t)) (y t)) ≤
        ∏ t : Fin T, ((1 + 2 * α) * bernProb (smoothTruncate α g t (prefixOf x t)) (y t)) := by
    induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hStep a) ih
        (Finset.prod_nonneg fun t _ ↦ bernProb_nonneg (hH_bound h hh (x t)) (y t))
        (le_trans (bernProb_nonneg (hH_bound h hh (x a)) (y a)) (hStep a))
  calc
    ∏ t : Fin T, bernProb (h (x t)) (y t) ≤
        ∏ t : Fin T, ((1 + 2 * α) * bernProb (smoothTruncate α g t (prefixOf x t)) (y t)) :=
      hProd
    _ = (1 + 2 * α) ^ T * ∏ t : Fin T, bernProb (smoothTruncate α g t (prefixOf x t)) (y t) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Ratio form of Lemma 4 (`\label{eq1-lema}`, line 753) for $\alpha > 0$:
$$\frac{P_h(y^T \mid \mathbf{x}^T)}{p_{\tilde{g}}(y^T \mid \mathbf{x}^T)} \le (1 + 2\alpha)^T.$$ -/
theorem lem3_smoothTrunc_likelihood_ratio_div {T : ℕ} {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {G : Set (SeqFun T X)}
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α)
    (hCov : IsGlobalSeqCover H G α)
    (x : Fin T → X) (y : Fin T → Bool) {h : X → ℝ} (hh : h ∈ H) :
    ∃ g ∈ G,
      expertProb h x y / seqFunProb (smoothTruncate α g) x y ≤ (1 + 2 * α) ^ T := by
  obtain ⟨g, hg, hMul⟩ :=
    lem3_smoothTrunc_likelihood_ratio hH_bound hα.le hCov x y hh
  refine ⟨g, hg, ?_⟩
  have hPos : 0 < seqFunProb (smoothTruncate α g) x y :=
    seqProb_pos (fun t ↦ smoothTruncate_mem_Ioo hα (hG_bound g hg) t (prefixOf x t)) y
  rw [div_le_iff₀ hPos]
  exact hMul

/-! ### 4. Theorem 1 (`\label{th1}`) and Optimality of Constant `2` -/

/-- Fixed-$\alpha$ constructive upper bound in Theorem 1 (`\label{th1}`, proof lines 765–793):
running the smooth truncated Bayesian predictor (`finSmoothTruncBayesStrategy G id α`) on a
nonempty finite global sequential $\alpha$-covering $\mathcal{G}$ of $\mathcal{H}$ yields
$$r_T^a(\mathcal{H}) \le 2\alpha T + \log |\mathcal{G}|.$$ -/
theorem th1_fixed_alpha {T : ℕ} {X : Type*} [Nonempty X]
    {H : Set (X → ℝ)} (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {G : Finset (SeqFun T X)} (hG : G.Nonempty)
    (hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α)
    (hCov : IsGlobalSeqCover H (G : Set (SeqFun T X)) α) :
    seqRegret T H ≤ 2 * α * T + Real.log G.card := by
  refine seqRegret_le_of_strategy hH hH_bound
    (finSmoothTruncBayesStrategy G id α)
    (fun t xPref yPrev ↦ finSmoothTruncBayesStrategy_mem_Ioo hG hG_bound hα t xPref yPrev)
    fun x y h hh ↦ ?_
  obtain ⟨g, hgMem, hRatio⟩ :=
    lem3_smoothTrunc_likelihood_ratio hH_bound hα.le hCov x y hh
  have hgFin : g ∈ G := Finset.mem_coe.mp hgMem
  rw [seqProb_evalOnlineStrategy_finSmoothTruncBayesStrategy (g := id) hG hG_bound hα x y]
  have hSumGe :
      seqFunProb (smoothTruncate α g) x y ≤
        ∑ w ∈ G, seqFunProb (smoothTruncate α w) x y :=
    Finset.single_le_sum
      (fun w hw ↦ seqFunProb_nonneg (fun t xPref ↦
        smoothTruncate_mem_Icc hα.le (hG_bound w hw) t xPref) x y) hgFin
  have hCardPos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
  have hExpCard :
      Real.exp (2 * α * T + Real.log G.card) = G.card * Real.exp (2 * α * T) := by
    rw [Real.exp_add, Real.exp_log hCardPos, mul_comm]
  rw [hExpCard]
  have hPowLeExp : (1 + 2 * α) ^ T ≤ Real.exp (2 * α * T) := by
    calc
      (1 + 2 * α) ^ T ≤ (Real.exp (2 * α)) ^ T :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * α)]) T
      _ = Real.exp (2 * α * T) := by
        rw [← Real.exp_nat_mul, mul_comm]
  calc
    expertProb h x y ≤ (1 + 2 * α) ^ T * seqFunProb (smoothTruncate α g) x y := hRatio
    _ ≤ Real.exp (2 * α * T) * seqFunProb (smoothTruncate α g) x y :=
      mul_le_mul_of_nonneg_right hPowLeExp
        (seqFunProb_nonneg (fun t xPref ↦
          smoothTruncate_mem_Icc hα.le (hG_bound g hgFin) t xPref) x y)
    _ ≤ Real.exp (2 * α * T) * (∑ w ∈ G, seqFunProb (smoothTruncate α w) x y) :=
      mul_le_mul_of_nonneg_left hSumGe (Real.exp_pos _).le
    _ = (G.card * Real.exp (2 * α * T)) *
          ((∑ w ∈ G, seqFunProb (smoothTruncate α w) x y) / G.card) := by
      field_simp [hCardPos.ne']

/-- Theorem 1 (`\label{th1}` / `\label{eq-general}`, lines 690–700): if for every
$\alpha \in (0, 1)$ there exists a nonempty finite global sequential $\alpha$-covering
$\mathcal{G}_\alpha$ of $\mathcal{H}$, then
$$r_T^a(\mathcal{H}) \le \inf_{0 < \alpha < 1} \left\{ 2\alpha T + \log |\mathcal{G}_\alpha|
\right\}.$$ -/
theorem th1_seqRegret_le_iInf {T : ℕ} {X : Type*} [Nonempty X]
    {H : Set (X → ℝ)} (hH : H.Nonempty)
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hCov : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset (SeqFun T X), ValidSeqCover H α G) :
    seqRegret T H ≤
      ⨅ (α : Set.Ioo (0 : ℝ) 1)
        (G : {G : Finset (SeqFun T X) // ValidSeqCover H α.1 G}),
        (2 * α.1 * T + Real.log G.1.card) := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  refine le_ciInf fun α ↦ ?_
  have : Nonempty {G : Finset (SeqFun T X) // ValidSeqCover H α.1 G} := by
    obtain ⟨G, hG⟩ := hCov α.1 α.2
    exact ⟨⟨G, hG⟩⟩
  refine le_ciInf fun G ↦ ?_
  exact th1_fixed_alpha hH hH_bound G.2.1 G.2.2.1 α.2.1 G.2.2.2

/-- Optimality of the leading constant `2` in Theorem 1 (lines 795–809): for any $T \ge 1$ and
$0 < \alpha < 1/2$, on $\mathcal{X} = \mathrm{Fin}\, T$, the single constant function $g \equiv 1/2$
forms a global sequential $\alpha$-covering of size `1` for
$\mathcal{H} = \{h : \mathrm{Fin}\, T \to [1/2 - \alpha, 1/2 + \alpha]\}$, while
$$r_T^a(\mathcal{H}) \ge r_T^*(\mathcal{H}) \ge T \log(1 + 2\alpha).$$ -/
theorem th1_constant_two_sharp {T : ℕ} (hT : 1 ≤ T) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1 / 2) :
    let g : SeqFun T (Fin T) := fun _ _ ↦ 1 / 2
    let H : Set (Fin T → ℝ) :=
      {h | ∀ t : Fin T, h t ∈ Set.Icc (1 / 2 - α) (1 / 2 + α)}
    IsGlobalSeqCover H ({g} : Set (SeqFun T (Fin T))) α ∧
      ({g} : Finset (SeqFun T (Fin T))).card = 1 ∧
      T * Real.log (1 + 2 * α) ≤ fixedDesignRegret T H ∧
      fixedDesignRegret T H ≤ seqRegret T H := by
  intro g H
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  have hH_bound : ∀ h ∈ H, ∀ t : Fin T, h t ∈ Set.Icc (0 : ℝ) 1 := by
    intro h hh t
    have ht := hh t
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hH_nonempty : H.Nonempty := by
    refine ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  have hCov : IsGlobalSeqCover H ({g} : Set (SeqFun T (Fin T))) α := by
    intro x h hh
    refine ⟨g, Set.mem_singleton g, fun t ↦ ?_⟩
    have ht := hh (x t)
    dsimp [g]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hShtarkov : (1 + 2 * α) ^ T ≤ shtarkovSum T H id := by
    have hBranch : ∀ y : Fin T → Bool,
        (1 / 2 + α) ^ T ≤ ⨆ h : H, expertProb h.1 id y := by
      intro y
      let hy : Fin T → ℝ := fun t ↦ if y t then 1 / 2 + α else 1 / 2 - α
      have hhy : hy ∈ H := by
        intro t
        dsimp [hy]
        split_ifs <;> constructor <;> linarith
      have hProb : expertProb hy id y = (1 / 2 + α) ^ T := by
        rw [expertProb_def, seqProb_def]
        have hTerm : ∀ t : Fin T, bernProb (hy (id t)) (y t) = 1 / 2 + α := by
          intro t
          dsimp [hy]
          split_ifs with hyt
          · rw [hyt, bernProb_true]
          · have hyt' : y t = false := Bool.eq_false_iff.mpr hyt
            rw [hyt', bernProb_false]
            ring
        rw [Finset.prod_congr rfl fun t _ ↦ hTerm t, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      rw [← hProb]
      exact le_ciSup (bddAbove_expertProb hH_bound id y) ⟨hy, hhy⟩
    calc
      (1 + 2 * α) ^ T = (2 * (1 / 2 + α)) ^ T := by ring
      _ = (2 : ℝ) ^ T * (1 / 2 + α) ^ T := mul_pow 2 (1 / 2 + α) T
      _ = ∑ _ : Fin T → Bool, (1 / 2 + α) ^ T := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ y : Fin T → Bool, ⨆ h : H, expertProb h.1 id y :=
        Finset.sum_le_sum fun y _ ↦ hBranch y
  have hLogLe : T * Real.log (1 + 2 * α) ≤ fixedDesignRegret T H := by
    calc
      T * Real.log (1 + 2 * α) = Real.log ((1 + 2 * α) ^ T) := by
        rw [Real.log_pow]
      _ ≤ Real.log (shtarkovSum T H id) :=
        Real.log_le_log (pow_pos (by linarith) T) hShtarkov
      _ ≤ fixedDesignRegret T H :=
        log_shtarkovSum_le_fixedDesignRegret hH_bound id
  exact ⟨hCov, Finset.card_singleton g, hLogLe,
    fixedDesignRegret_le_seqRegret hH_nonempty hH_bound⟩

/-- Simultaneous optimality of both universal constants `(2, 1)` in Theorem 1 (lines 795–809):
any universal constants `(c₁, c₂)` satisfying
$r_T^a(\mathcal{H}) \le c_1 \alpha T + c_2 \log |\mathcal{G}|$ for all $T \ge 1$, nonempty
`[0, 1]`-valued $\mathcal{H}$, $\alpha \in (0, 1)$, and valid finite global sequential
$\alpha$-covers $\mathcal{G}$ must satisfy $c_1 \ge 2$ and $c_2 \ge 1$. -/
theorem th1_universal_constants_ge {c₁ c₂ : ℝ}
    (hUniv : ∀ (T : ℕ) (X : Type) [Nonempty X] (H : Set (X → ℝ))
      (G : Finset (SeqFun T X)) (α : ℝ),
      1 ≤ T → H.Nonempty → (∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) →
      0 < α → α < 1 → ValidSeqCover H α G →
      seqRegret T H ≤ c₁ * α * T + c₂ * Real.log G.card) :
    2 ≤ c₁ ∧ 1 ≤ c₂ := by
  classical
  have hc₁ : 2 ≤ c₁ := by
    have hBound : ∀ α : ℝ, 0 < α → α < 1 / 2 → 2 ≤ c₁ * (1 + 2 * α) := by
      intro α hα_pos hα_lt
      have hSharp := th1_constant_two_sharp (T := 1) le_rfl hα_pos hα_lt
      let g : SeqFun 1 (Fin 1) := fun _ _ ↦ 1 / 2
      let H : Set (Fin 1 → ℝ) :=
        {h | ∀ t : Fin 1, h t ∈ Set.Icc (1 / 2 - α) (1 / 2 + α)}
      let G : Finset (SeqFun 1 (Fin 1)) := {g}
      have hH_ne : H.Nonempty := ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by linarith, by linarith⟩⟩
      have hH_bound : ∀ h ∈ H, ∀ x : Fin 1, h x ∈ Set.Icc (0 : ℝ) 1 := by
        intro h hh x
        have hx := hh x
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hValid : ValidSeqCover H α G := by
        refine ⟨Finset.singleton_nonempty g, ?_, ?_⟩
        · intro g' hg' t xPref
          rcases Finset.mem_singleton.mp hg' with rfl
          dsimp [g]
          constructor <;> norm_num
        · rw [show (G : Set (SeqFun 1 (Fin 1))) = {g} from Finset.coe_singleton g]
          exact hSharp.1
      have hUpper := hUniv 1 (Fin 1) H G α le_rfl hH_ne hH_bound hα_pos (by linarith) hValid
      have hCard : (G.card : ℝ) = 1 := by simp [G]
      rw [hCard, Real.log_one, mul_zero, add_zero, Nat.cast_one, mul_one] at hUpper
      have hLower : Real.log (1 + 2 * α) ≤ seqRegret 1 H := by
        have h1 : (1 : ℕ) * Real.log (1 + 2 * α) ≤ seqRegret 1 H :=
          hSharp.2.2.1.trans hSharp.2.2.2
        simpa using h1
      have hLogLower : 2 * α / (1 + 2 * α) ≤ Real.log (1 + 2 * α) := by
        have hPos : 0 < (1 : ℝ) + 2 * α := by linarith
        have hInv := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
        rw [Real.log_inv] at hInv
        have hEq : 1 - (1 + 2 * α)⁻¹ = 2 * α / (1 + 2 * α) := by
          field_simp [hPos.ne']
          ring
        linarith
      have hFrac : 2 * α / (1 + 2 * α) ≤ c₁ * α := hLogLower.trans (hLower.trans hUpper)
      have hMul : 2 * α ≤ c₁ * α * (1 + 2 * α) := (div_le_iff₀ (by linarith)).mp hFrac
      nlinarith
    by_contra hLt
    push Not at hLt
    by_cases hNonpos : c₁ ≤ 0
    · have := hBound (1 / 4) (by norm_num) (by norm_num)
      linarith
    · push Not at hNonpos
      let α := min (1 / 4 : ℝ) ((2 - c₁) / (4 * c₁))
      have hα_pos : 0 < α := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      have hα_lt : α < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hα_le : α ≤ (2 - c₁) / (4 * c₁) := min_le_right _ _
      have h2 := hBound α hα_pos hα_lt
      have h4c₁ : 0 < 4 * c₁ := by linarith
      have hMul : α * (4 * c₁) ≤ 2 - c₁ := (le_div_iff₀ h4c₁).mp hα_le
      nlinarith
  have hc₂ : 1 ≤ c₂ := by
    let h0 : Fin 1 → ℝ := fun _ ↦ 0
    let h1 : Fin 1 → ℝ := fun _ ↦ 1
    let H : Set (Fin 1 → ℝ) := {h0, h1}
    let g0 : SeqFun 1 (Fin 1) := fun _ _ ↦ 0
    let g1 : SeqFun 1 (Fin 1) := fun _ _ ↦ 1
    have hg_ne : g0 ≠ g1 := by
      intro hEq
      have hVal : g0 0 (fun _ ↦ 0) = g1 0 (fun _ ↦ 0) := congrFun (congrFun hEq 0) (fun _ ↦ 0)
      norm_num [g0, g1] at hVal
    let G : Finset (SeqFun 1 (Fin 1)) := {g0, g1}
    have hCardG : G.card = 2 := Finset.card_pair hg_ne
    have hH_ne : H.Nonempty := ⟨h0, by simp [H]⟩
    have hH_bound : ∀ h ∈ H, ∀ x : Fin 1, h x ∈ Set.Icc (0 : ℝ) 1 := by
      intro h hh x
      rcases hh with rfl | rfl <;> constructor <;> norm_num [h0, h1]
    have hShtarkov : (2 : ℝ) ≤ shtarkovSum 1 H id := by
      have hTerm : ∀ y : Fin 1 → Bool, (1 : ℝ) ≤ ⨆ h : H, expertProb h.1 id y := by
        intro y
        cases hy : y 0
        · have hProb : expertProb h0 id y = 1 := by
            simp [expertProb_def, seqProb_def, h0, hy]
          rw [← hProb]
          exact le_ciSup (bddAbove_expertProb hH_bound id y) ⟨h0, by simp [H]⟩
        · have hProb : expertProb h1 id y = 1 := by
            simp [expertProb_def, seqProb_def, h1, hy]
          rw [← hProb]
          exact le_ciSup (bddAbove_expertProb hH_bound id y) ⟨h1, by simp [H]⟩
      calc
        (2 : ℝ) = ∑ _ : Fin 1 → Bool, (1 : ℝ) := by
          simp
        _ ≤ ∑ y : Fin 1 → Bool, ⨆ h : H, expertProb h.1 id y :=
          Finset.sum_le_sum fun y _ ↦ hTerm y
    have hRegLower : Real.log 2 ≤ seqRegret 1 H :=
      (Real.log_le_log (by norm_num) hShtarkov).trans
        (log_shtarkovSum_le_seqRegret hH_ne hH_bound id)
    have hBound : ∀ α : ℝ, 0 < α → α < 1 → Real.log 2 ≤ c₁ * α + c₂ * Real.log 2 := by
      intro α hα_pos hα_lt
      have hValid : ValidSeqCover H α G := by
        refine ⟨⟨g0, by simp [G]⟩, ?_, ?_⟩
        · intro g hg t xPref
          rcases Finset.mem_insert.mp hg with rfl | hg1
          · simp [g0]
          · rcases Finset.mem_singleton.mp hg1 with rfl
            simp [g1]
        · intro x h hh
          rcases hh with rfl | rfl
          · refine ⟨g0, by simp [G], fun t ↦ ?_⟩
            simp [g0, h0, hα_pos.le]
          · refine ⟨g1, by simp [G], fun t ↦ ?_⟩
            simp [g1, h1, hα_pos.le]
      have hUpper := hUniv 1 (Fin 1) H G α le_rfl hH_ne hH_bound hα_pos hα_lt hValid
      rw [hCardG, Nat.cast_one, mul_one, Nat.cast_ofNat] at hUpper
      exact hRegLower.trans hUpper
    by_contra hLt
    push Not at hLt
    have hLog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hδ : 0 < (1 - c₂) * Real.log 2 := mul_pos (by linarith) hLog2Pos
    have hc₁_pos : 0 < c₁ := by linarith
    let α := min (1 / 2 : ℝ) (((1 - c₂) * Real.log 2) / (2 * c₁))
    have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hδ (by linarith))
    have hα_lt : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hα_le : α ≤ ((1 - c₂) * Real.log 2) / (2 * c₁) := min_le_right _ _
    have hMul : α * (2 * c₁) ≤ (1 - c₂) * Real.log 2 := (le_div_iff₀ (by linarith)).mp hα_le
    have hB := hBound α hα_pos hα_lt
    nlinarith
  exact ⟨hc₁, hc₂⟩

end Papers.arxiv_2205_03728
