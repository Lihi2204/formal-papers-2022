module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v3), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Papers.arxiv_2205_02124.JumpGameClasses

/-!
# Galton–Watson Tree Outcome Probabilities, Disintegration, and $2$-GFSTA Recurrences

Root outcome and vertex-class probabilities under `gwTreeMeasure μ`, root–subtree disintegration
identities, finite-horizon PGF recurrences, and the limit $2$-GFSTA state probabilities and
fixed-point equations for $k$-jump normal and mis\`{e}re games on rooted Galton–Watson trees,
proved under standard Lean axioms.

## Main declarations

- **Outcome & class probabilities**: `nlIn`, `nwIn`, `ndIn`, `nl`, `nw`, `nd`, `mlIn`, `mwIn`,
  `mdIn`, `ml`, `mw`, `md`, `probC`, `probD`, boundaries, monotonicity, partitions, and limits.
- **Root–subtree disintegration & recurrences**: `gwTreeMeasure_real_forall_shift_mem`,
  `nwIn_succ_eq`, `nlIn_add_two_eq`, `probC_zero_one_eq`, `probC_zero_succ_eq`, `probC_succ_eq`,
  `mwIn_succ_eq`, `mlIn_add_two_eq`, `probD_zero_one_eq`, `probD_zero_succ_eq`, `probD_succ_eq`.
- **Limit classes & $2$-GFSTA equations**: `jumpClassCLim`, `probCLim`, `nl_two_eq_pgf_probCLim`,
  `probCLim_two_zero_one_eq`, `probCLim_two_zero_two_eq`, `probCLim_two_one_two_eq`,
  `nw_two_eq_probCLim_add`, `nd_two_eq_one_sub_probCLim`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
  `\S 1.2` (`\eqref{eq_1}`–`\eqref{eq_4}`, L177–189), `\S 1.3` (L205–209),
  `\S 2.1` (L345–418), `\S 3` (L512–562).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 1. Root outcome and vertex-class probabilities -/
section OutcomeProbabilities

/-- Probability $\nl_k^{(n)}$ that P1 loses the normal game from the root in $< n$ rounds. -/
def nlIn (μ : Measure ℕ) (k n : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ normalLoseIn ω k n}
/-- Definitional unfolding of `nlIn`. -/
theorem nlIn_def (μ : Measure ℕ) (k n : ℕ) :
    nlIn μ k n = (gwTreeMeasure μ).real {ω | [] ∈ normalLoseIn ω k n} := rfl
/-- Probability $\nw_k^{(n)}$ that P1 wins the normal game from the root in $< n$ rounds. -/
def nwIn (μ : Measure ℕ) (k n : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ normalWinIn ω k n}
/-- Definitional unfolding of `nwIn`. -/
theorem nwIn_def (μ : Measure ℕ) (k n : ℕ) :
    nwIn μ k n = (gwTreeMeasure μ).real {ω | [] ∈ normalWinIn ω k n} := rfl
/-- Probability $\nd_k^{(n)}$ that the normal game from the root lasts $\ge n$ rounds. -/
def ndIn (μ : Measure ℕ) (k n : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ normalDrawIn ω k n}
/-- Definitional unfolding of `ndIn`. -/
theorem ndIn_def (μ : Measure ℕ) (k n : ℕ) :
    ndIn μ k n = (gwTreeMeasure μ).real {ω | [] ∈ normalDrawIn ω k n} := rfl
/-- Probability $\nl_k$ that P1 loses the $k$-jump normal game from the root. -/
def nl (μ : Measure ℕ) (k : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ normalLose ω k}
/-- Definitional unfolding of `nl`. -/
theorem nl_def (μ : Measure ℕ) (k : ℕ) :
    nl μ k = (gwTreeMeasure μ).real {ω | [] ∈ normalLose ω k} := rfl
/-- Probability $\nw_k$ that P1 wins the $k$-jump normal game from the root. -/
def nw (μ : Measure ℕ) (k : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ normalWin ω k}
/-- Definitional unfolding of `nw`. -/
theorem nw_def (μ : Measure ℕ) (k : ℕ) :
    nw μ k = (gwTreeMeasure μ).real {ω | [] ∈ normalWin ω k} := rfl
/-- Probability $\nd_k$ that the $k$-jump normal game from the root ends in a draw. -/
def nd (μ : Measure ℕ) (k : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ normalDraw ω k}
/-- Definitional unfolding of `nd`. -/
theorem nd_def (μ : Measure ℕ) (k : ℕ) :
    nd μ k = (gwTreeMeasure μ).real {ω | [] ∈ normalDraw ω k} := rfl
/-- Probability $\ml_k^{(n)}$ that P1 loses the mis\`{e}re game from the root in $< n$ rounds. -/
def mlIn (μ : Measure ℕ) (k n : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ misereLoseIn ω k n}
/-- Definitional unfolding of `mlIn`. -/
theorem mlIn_def (μ : Measure ℕ) (k n : ℕ) :
    mlIn μ k n = (gwTreeMeasure μ).real {ω | [] ∈ misereLoseIn ω k n} := rfl
/-- Probability $\mw_k^{(n)}$ that P1 wins the mis\`{e}re game from the root in $< n$ rounds. -/
def mwIn (μ : Measure ℕ) (k n : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ misereWinIn ω k n}
/-- Definitional unfolding of `mwIn`. -/
theorem mwIn_def (μ : Measure ℕ) (k n : ℕ) :
    mwIn μ k n = (gwTreeMeasure μ).real {ω | [] ∈ misereWinIn ω k n} := rfl
/-- Probability $\md_k^{(n)}$ that the mis\`{e}re game from the root lasts $\ge n$ rounds. -/
def mdIn (μ : Measure ℕ) (k n : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ misereDrawIn ω k n}
/-- Definitional unfolding of `mdIn`. -/
theorem mdIn_def (μ : Measure ℕ) (k n : ℕ) :
    mdIn μ k n = (gwTreeMeasure μ).real {ω | [] ∈ misereDrawIn ω k n} := rfl
/-- Probability $\ml_k$ that P1 loses the $k$-jump mis\`{e}re game from the root. -/
def ml (μ : Measure ℕ) (k : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ misereLose ω k}
/-- Definitional unfolding of `ml`. -/
theorem ml_def (μ : Measure ℕ) (k : ℕ) :
    ml μ k = (gwTreeMeasure μ).real {ω | [] ∈ misereLose ω k} := rfl
/-- Probability $\mw_k$ that P1 wins the $k$-jump mis\`{e}re game from the root. -/
def mw (μ : Measure ℕ) (k : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ misereWin ω k}
/-- Definitional unfolding of `mw`. -/
theorem mw_def (μ : Measure ℕ) (k : ℕ) :
    mw μ k = (gwTreeMeasure μ).real {ω | [] ∈ misereWin ω k} := rfl
/-- Probability $\md_k$ that the $k$-jump mis\`{e}re game from the root ends in a draw. -/
def md (μ : Measure ℕ) (k : ℕ) : ℝ := (gwTreeMeasure μ).real {ω | [] ∈ misereDraw ω k}
/-- Definitional unfolding of `md`. -/
theorem md_def (μ : Measure ℕ) (k : ℕ) :
    md μ k = (gwTreeMeasure μ).real {ω | [] ∈ misereDraw ω k} := rfl
/-- Probability $p_{i,j,n}$ that the root belongs to $\mathcal{C}_{i,j,n}$. -/
def probC (μ : Measure ℕ) (k i j n : ℕ) : ℝ :=
  (gwTreeMeasure μ).real {ω | [] ∈ jumpClassC ω k i j n}
/-- Definitional unfolding of `probC`. -/
theorem probC_def (μ : Measure ℕ) (k i j n : ℕ) :
    probC μ k i j n = (gwTreeMeasure μ).real {ω | [] ∈ jumpClassC ω k i j n} := rfl
/-- Probability $q_{i,j,n}$ that the root belongs to $\mathcal{D}_{i,j,n}$. -/
def probD (μ : Measure ℕ) (k i j n : ℕ) : ℝ :=
  (gwTreeMeasure μ).real {ω | [] ∈ jumpClassD ω k i j n}
/-- Definitional unfolding of `probD`. -/
theorem probD_def (μ : Measure ℕ) (k i j n : ℕ) :
    probD μ k i j n = (gwTreeMeasure μ).real {ω | [] ∈ jumpClassD ω k i j n} := rfl

private lemma gwTreeMeasure_real_mem_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (S : Set (List ℕ → ℕ)) : (gwTreeMeasure μ).real S ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ S)).trans_eq probReal_univ⟩
private lemma gwTreeMeasure_real_root_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwTreeMeasure μ).real {ω | ω [] = 0} = μ.real {0} := by
  rw [Measure.real, Measure.real,
    show {ω : List ℕ → ℕ | ω [] = 0} = (fun ω : List ℕ → ℕ ↦ ω []) ⁻¹' {0} by rfl,
    ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 0),
    gwTreeMeasure_map_eval]
private lemma prob_partition_add_eq_one (P : Measure (List ℕ → ℕ)) [IsProbabilityMeasure P]
    {W L D : Set (List ℕ → ℕ)} (hW : MeasurableSet W) (hL : MeasurableSet L)
    (hdisj : Disjoint W L) (hD : D = (W ∪ L)ᶜ) : P.real L + P.real W + P.real D = 1 := by
  rw [hD, probReal_compl_eq_one_sub (hW.union hL),
    measureReal_union hdisj hL (measure_ne_top _ _) (measure_ne_top _ _)]; ring
private lemma tendsto_measureReal_iUnion (P : Measure (List ℕ → ℕ)) [IsProbabilityMeasure P]
    {S : ℕ → Set (List ℕ → ℕ)} {T : Set (List ℕ → ℕ)} (hmono : Monotone S)
    (hT : T = ⋃ n, S n) : Tendsto (fun n ↦ P.real (S n)) atTop (𝓝 (P.real T)) :=
  hT ▸ (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (tendsto_measure_iUnion_atTop hmono)
private lemma tendsto_one_sub_add {a b c : ℕ → ℝ} {la lb lc : ℝ}
    (hc : ∀ n, a n + b n + c n = 1) (hl : la + lb + lc = 1)
    (ha : Tendsto a atTop (𝓝 la)) (hb : Tendsto b atTop (𝓝 lb)) :
    Tendsto c atTop (𝓝 lc) := by
  rw [show c = fun n ↦ 1 - (a n + b n) from funext fun n ↦ by linarith [hc n],
    show lc = 1 - (la + lb) by linarith]
  exact tendsto_const_nhds.sub (ha.add hb)

/-- Boundary value $\nl_k^{(0)} = 0$. -/
@[simp, grind =] theorem nlIn_zero (μ : Measure ℕ) (k : ℕ) :
    nlIn μ k 0 = 0 := by simp [nlIn_def, normalLoseIn_zero]
/-- Boundary value $\nw_k^{(0)} = 0$. -/
@[simp, grind =] theorem nwIn_zero (μ : Measure ℕ) (k : ℕ) :
    nwIn μ k 0 = 0 := by simp [nwIn_def, normalWinIn_zero]
/-- Boundary value $\ml_k^{(0)} = 0$. -/
@[simp, grind =] theorem mlIn_zero (μ : Measure ℕ) (k : ℕ) :
    mlIn μ k 0 = 0 := by simp [mlIn_def, misereLoseIn_zero]
/-- Boundary value $\mw_k^{(0)} = 0$. -/
@[simp, grind =] theorem mwIn_zero (μ : Measure ℕ) (k : ℕ) :
    mwIn μ k 0 = 0 := by simp [mwIn_def, misereWinIn_zero]
/-- Boundary value $\nw_k^{(1)} = 0$. -/
@[simp, grind =] theorem nwIn_one (μ : Measure ℕ) (k : ℕ) :
    nwIn μ k 1 = 0 := by simp [nwIn_def, normalWinIn_one]
/-- Boundary value $\ml_k^{(1)} = 0$. -/
@[simp, grind =] theorem mlIn_one (μ : Measure ℕ) (k : ℕ) :
    mlIn μ k 1 = 0 := by simp [mlIn_def, misereLoseIn_one]

section BasicBoundsAndPartitions

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- Partition sum-to-one identity $\nl_k^{(n)} + \nw_k^{(n)} + \nd_k^{(n)} = 1$. -/
theorem nlIn_add_nwIn_add_ndIn (k n : ℕ) : nlIn μ k n + nwIn μ k n + ndIn μ k n = 1 :=
  prob_partition_add_eq_one (gwTreeMeasure μ) (measurableSet_mem_normalWinIn k n [])
    (measurableSet_mem_normalLoseIn k n []) (Set.disjoint_left.mpr fun _ hw hl ↦
      Set.disjoint_left.mp (normalWinIn_disjoint_normalLoseIn _ k n n) hw hl)
    (by ext; simp [mem_normalDrawIn_iff])
/-- Partition sum-to-one identity $\nl_k + \nw_k + \nd_k = 1$. -/
theorem nl_add_nw_add_nd (k : ℕ) : nl μ k + nw μ k + nd μ k = 1 :=
  prob_partition_add_eq_one (gwTreeMeasure μ) (measurableSet_mem_normalWin k [])
    (measurableSet_mem_normalLose k []) (Set.disjoint_left.mpr fun _ hw hl ↦
      Set.disjoint_left.mp (normalWin_disjoint_normalLose _ k) hw hl)
    (by ext; simp [mem_normalDraw_iff])
/-- Partition sum-to-one identity $\ml_k^{(n)} + \mw_k^{(n)} + \md_k^{(n)} = 1$. -/
theorem mlIn_add_mwIn_add_mdIn (k n : ℕ) : mlIn μ k n + mwIn μ k n + mdIn μ k n = 1 :=
  prob_partition_add_eq_one (gwTreeMeasure μ) (measurableSet_mem_misereWinIn k n [])
    (measurableSet_mem_misereLoseIn k n []) (Set.disjoint_left.mpr fun _ hw hl ↦
      Set.disjoint_left.mp (misereWinIn_disjoint_misereLoseIn _ k n n) hw hl)
    (by ext; simp [mem_misereDrawIn_iff])
/-- Partition sum-to-one identity $\ml_k + \mw_k + \md_k = 1$. -/
theorem ml_add_mw_add_md (k : ℕ) : ml μ k + mw μ k + md μ k = 1 :=
  prob_partition_add_eq_one (gwTreeMeasure μ) (measurableSet_mem_misereWin k [])
    (measurableSet_mem_misereLose k []) (Set.disjoint_left.mpr fun _ hw hl ↦
      Set.disjoint_left.mp (misereWin_disjoint_misereLose _ k) hw hl)
    (by ext; simp [mem_misereDraw_iff])
/-- Boundary value $\nd_k^{(0)} = 1$. -/
@[simp, grind =] theorem ndIn_zero (k : ℕ) : ndIn μ k 0 = 1 := by
  linarith [nlIn_add_nwIn_add_ndIn μ k 0, nlIn_zero μ k, nwIn_zero μ k]
/-- Boundary value $\md_k^{(0)} = 1$. -/
@[simp, grind =] theorem mdIn_zero (k : ℕ) : mdIn μ k 0 = 1 := by
  linarith [mlIn_add_mwIn_add_mdIn μ k 0, mlIn_zero μ k, mwIn_zero μ k]
/-- Boundary value $\nl_k^{(1)} = \mu(\{0\})$ for $k \ge 1$. -/
@[simp, grind =] theorem nlIn_one {k : ℕ} (hk : 1 ≤ k) : nlIn μ k 1 = μ.real {0} := by
  rw [nlIn_def, ← gwTreeMeasure_real_root_eq_zero μ]
  congr 1; ext ω; exact normalLoseIn_one_iff_eq_zero hk ω []
/-- Boundary value $\nd_k^{(1)} = 1 - \mu(\{0\})$ for $k \ge 1$. -/
theorem ndIn_one {k : ℕ} (hk : 1 ≤ k) : ndIn μ k 1 = 1 - μ.real {0} := by
  linarith [nlIn_add_nwIn_add_ndIn μ k 1, nlIn_one μ hk, nwIn_one μ k]
/-- Boundary value $\mw_k^{(1)} = \mu(\{0\})$ for $k \ge 1$. -/
@[simp, grind =] theorem mwIn_one {k : ℕ} (hk : 1 ≤ k) : mwIn μ k 1 = μ.real {0} := by
  rw [mwIn_def, ← gwTreeMeasure_real_root_eq_zero μ]
  congr 1; ext ω; exact misereWinIn_one_iff_eq_zero hk ω []
/-- Boundary value $\md_k^{(1)} = 1 - \mu(\{0\})$ for $k \ge 1$. -/
theorem mdIn_one {k : ℕ} (hk : 1 ≤ k) : mdIn μ k 1 = 1 - μ.real {0} := by
  linarith [mlIn_add_mwIn_add_mdIn μ k 1, mlIn_one μ k, mwIn_one μ hk]
/-- Monotonicity of $n \mapsto \nl_k^{(n)}$. -/
theorem nlIn_mono (k : ℕ) : Monotone (nlIn μ k) := fun _ _ hmn ↦
  measureReal_mono (fun _ h ↦ normalLoseIn_mono hmn h) (measure_ne_top _ _)
/-- Monotonicity of $n \mapsto \nw_k^{(n)}$. -/
theorem nwIn_mono (k : ℕ) : Monotone (nwIn μ k) := fun _ _ hmn ↦
  measureReal_mono (fun _ h ↦ normalWinIn_mono hmn h) (measure_ne_top _ _)
/-- Antitonicity of $n \mapsto \nd_k^{(n)}$. -/
theorem ndIn_antitone (k : ℕ) : Antitone (ndIn μ k) := fun _ _ hmn ↦
  measureReal_mono (fun _ h ↦ normalDrawIn_antitone hmn h) (measure_ne_top _ _)
/-- Monotonicity of $n \mapsto \ml_k^{(n)}$. -/
theorem mlIn_mono (k : ℕ) : Monotone (mlIn μ k) := fun _ _ hmn ↦
  measureReal_mono (fun _ h ↦ misereLoseIn_mono hmn h) (measure_ne_top _ _)
/-- Monotonicity of $n \mapsto \mw_k^{(n)}$. -/
theorem mwIn_mono (k : ℕ) : Monotone (mwIn μ k) := fun _ _ hmn ↦
  measureReal_mono (fun _ h ↦ misereWinIn_mono hmn h) (measure_ne_top _ _)
/-- Antitonicity of $n \mapsto \md_k^{(n)}$. -/
theorem mdIn_antitone (k : ℕ) : Antitone (mdIn μ k) := fun _ _ hmn ↦
  measureReal_mono (fun _ h ↦ misereDrawIn_antitone hmn h) (measure_ne_top _ _)
/-- Domination $\nl_k^{(n)} \le \nl_k$. -/
theorem nlIn_le_nl (k n : ℕ) : nlIn μ k n ≤ nl μ k :=
  measureReal_mono (fun _ h ↦ normalLoseIn_subset_normalLose _ k n h) (measure_ne_top _ _)
/-- Domination $\nw_k^{(n)} \le \nw_k$. -/
theorem nwIn_le_nw (k n : ℕ) : nwIn μ k n ≤ nw μ k :=
  measureReal_mono (fun _ h ↦ normalWinIn_subset_normalWin _ k n h) (measure_ne_top _ _)
/-- Domination $\ml_k^{(n)} \le \ml_k$. -/
theorem mlIn_le_ml (k n : ℕ) : mlIn μ k n ≤ ml μ k :=
  measureReal_mono (fun _ h ↦ misereLoseIn_subset_misereLose _ k n h) (measure_ne_top _ _)
/-- Domination $\mw_k^{(n)} \le \mw_k$. -/
theorem mwIn_le_mw (k n : ℕ) : mwIn μ k n ≤ mw μ k :=
  measureReal_mono (fun _ h ↦ misereWinIn_subset_misereWin _ k n h) (measure_ne_top _ _)
/-- Compactness convergence $\nl_k^{(n)} \to \nl_k$. -/
theorem tendsto_nlIn (k : ℕ) : Tendsto (nlIn μ k) atTop (𝓝 (nl μ k)) :=
  tendsto_measureReal_iUnion (gwTreeMeasure μ) (fun _ _ h _ hw ↦ normalLoseIn_mono h hw)
    (by ext ω; simp [normalLose_eq_iUnion])
/-- Compactness convergence $\nw_k^{(n)} \to \nw_k$. -/
theorem tendsto_nwIn (k : ℕ) : Tendsto (nwIn μ k) atTop (𝓝 (nw μ k)) :=
  tendsto_measureReal_iUnion (gwTreeMeasure μ) (fun _ _ h _ hw ↦ normalWinIn_mono h hw)
    (by ext ω; simp [normalWin_eq_iUnion])
/-- Compactness convergence $\nd_k^{(n)} \to \nd_k$. -/
theorem tendsto_ndIn (k : ℕ) : Tendsto (ndIn μ k) atTop (𝓝 (nd μ k)) :=
  tendsto_one_sub_add (nlIn_add_nwIn_add_ndIn μ k) (nl_add_nw_add_nd μ k)
    (tendsto_nlIn μ k) (tendsto_nwIn μ k)
/-- Compactness convergence $\ml_k^{(n)} \to \ml_k$. -/
theorem tendsto_mlIn (k : ℕ) : Tendsto (mlIn μ k) atTop (𝓝 (ml μ k)) :=
  tendsto_measureReal_iUnion (gwTreeMeasure μ) (fun _ _ h _ hw ↦ misereLoseIn_mono h hw)
    (by ext ω; simp [misereLose_eq_iUnion])
/-- Compactness convergence $\mw_k^{(n)} \to \mw_k$. -/
theorem tendsto_mwIn (k : ℕ) : Tendsto (mwIn μ k) atTop (𝓝 (mw μ k)) :=
  tendsto_measureReal_iUnion (gwTreeMeasure μ) (fun _ _ h _ hw ↦ misereWinIn_mono h hw)
    (by ext ω; simp [misereWin_eq_iUnion])
/-- Compactness convergence $\md_k^{(n)} \to \md_k$. -/
theorem tendsto_mdIn (k : ℕ) : Tendsto (mdIn μ k) atTop (𝓝 (md μ k)) :=
  tendsto_one_sub_add (mlIn_add_mwIn_add_mdIn μ k) (ml_add_mw_add_md μ k)
    (tendsto_mlIn μ k) (tendsto_mwIn μ k)

end BasicBoundsAndPartitions
end OutcomeProbabilities

/-! ### 2. Root–subtree disintegration and finite-horizon recurrences -/
section RootDisintegrationAndRecurrences
private lemma measurableSet_forall_shift_mem {S : Set (List ℕ → ℕ)} (hS : MeasurableSet S) :
    MeasurableSet {ω : List ℕ → ℕ | ∀ m < ω [], ulamHarrisShift [m] ω ∈ S} :=
  (show {ω : List ℕ → ℕ | ∀ m < ω [], ulamHarrisShift [m] ω ∈ S} =
      ⋂ m : ℕ, {ω | ω [] ≤ m} ∪ (ulamHarrisShift [m] ⁻¹' S) by ext ω; simp [imp_iff_not_or]) ▸
    MeasurableSet.iInter fun m ↦ (measurableSet_Iic.preimage (measurable_pi_apply [])).union
      (hS.preimage (measurable_ulamHarrisShift [m]))
/-- Root–subtree disintegration probability formula for universal child events:
$\Prob[\forall m < \omega([]), \theta_{[m]} \omega \in S] = G_\mu(\Prob[S])$. -/
theorem gwTreeMeasure_real_forall_shift_mem (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {S : Set (List ℕ → ℕ)} (hS : MeasurableSet S) :
    (gwTreeMeasure μ).real {ω | ∀ m < ω [], ulamHarrisShift [m] ω ∈ S} =
      TauCeti.Probability.pgf id μ ((gwTreeMeasure μ).real S) := by
  let Φ : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) := fun ω ↦ (ω [], fun m ↦ ulamHarrisShift [m] ω)
  have hΦ : Measurable Φ := (measurable_pi_apply []).prodMk
    (measurable_pi_iff.mpr fun m ↦ measurable_ulamHarrisShift [m])
  let T : Set (ℕ × (ℕ → List ℕ → ℕ)) := {p | ∀ m < p.1, p.2 m ∈ S}
  have hT : MeasurableSet T :=
    (show T = ⋂ m : ℕ, (Prod.fst ⁻¹' Iic m) ∪ ((fun p : ℕ × (ℕ → List ℕ → ℕ) ↦ p.2 m) ⁻¹' S) by
      ext ⟨d, g⟩; simp [T, imp_iff_not_or]) ▸ MeasurableSet.iInter fun m ↦
      (measurableSet_Iic.preimage measurable_fst).union
        (hS.preimage ((measurable_pi_apply m).comp measurable_snd))
  let P : Measure (ℕ → List ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ)
  have hint : Integrable (T.indicator (1 : ℕ × (ℕ → List ℕ → ℕ) → ℝ)) (μ.prod P) :=
    (integrable_const (1 : ℝ)).indicator hT
  rw [show {ω : List ℕ → ℕ | ∀ m < ω [], ulamHarrisShift [m] ω ∈ S} = Φ ⁻¹' T from rfl,
    Measure.real, ← Measure.map_apply hΦ hT, gwTreeMeasure_map_root_shift μ,
    ← Measure.real, ← integral_indicator_one hT, integral_prod _ hint]
  have hslice : ∀ d : ℕ, (∫ g : ℕ → List ℕ → ℕ, T.indicator 1 (d, g) ∂P) =
      ((gwTreeMeasure μ).real S) ^ d := fun d ↦ by
    have hind : (fun g : ℕ → List ℕ → ℕ ↦ T.indicator (1 : ℕ × (ℕ → List ℕ → ℕ) → ℝ) (d, g)) =
        ((Finset.range d : Set ℕ).pi (fun _ ↦ S)).indicator 1 := by
      ext g; by_cases h : ∀ m < d, g m ∈ S
      · rw [Set.indicator_of_mem (by simpa [T] using h),
          Set.indicator_of_mem (by simpa [Set.mem_pi] using h)]; rfl
      · rw [Set.indicator_of_notMem (by simpa [T] using h),
          Set.indicator_of_notMem (by simpa [Set.mem_pi] using h)]
    rw [hind, integral_indicator_one (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hS),
      Measure.real, Measure.infinitePi_pi _ (fun _ _ ↦ hS), ENNReal.toReal_prod,
      Finset.prod_const, Finset.card_range]; rfl
  simp_rw [hslice]; rw [TauCeti.Probability.pgf_def]; rfl
private lemma gwTreeMeasure_real_exists_shift_mem (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {S : Set (List ℕ → ℕ)} (hS : MeasurableSet S) :
    (gwTreeMeasure μ).real {ω | ∃ m < ω [], ulamHarrisShift [m] ω ∈ S} =
      1 - TauCeti.Probability.pgf id μ (1 - (gwTreeMeasure μ).real S) := by
  rw [show {ω : List ℕ → ℕ | ∃ m < ω [], ulamHarrisShift [m] ω ∈ S} =
      {ω : List ℕ → ℕ | ∀ m < ω [], ulamHarrisShift [m] ω ∈ Sᶜ}ᶜ by ext ω; simp,
    probReal_compl_eq_one_sub (measurableSet_forall_shift_mem hS.compl),
    gwTreeMeasure_real_forall_shift_mem μ hS.compl, probReal_compl_eq_one_sub hS]
private lemma gwTreeMeasure_real_root_pos_and_forall_shift_mem (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {S : Set (List ℕ → ℕ)} (hS : MeasurableSet S) :
    (gwTreeMeasure μ).real {ω | 0 < ω [] ∧ ∀ m < ω [], ulamHarrisShift [m] ω ∈ S} =
      TauCeti.Probability.pgf id μ ((gwTreeMeasure μ).real S) - μ.real {0} := by
  let A : Set (List ℕ → ℕ) := {ω | ω [] = 0}
  let B : Set (List ℕ → ℕ) := {ω | 0 < ω [] ∧ ∀ m < ω [], ulamHarrisShift [m] ω ∈ S}
  have hB : MeasurableSet B :=
    ((measurable_pi_apply []) measurableSet_Ioi).inter (measurableSet_forall_shift_mem hS)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω ha hb ↦ by
    simp only [A, B, Set.mem_ofPred_eq] at ha hb; omega
  have hunion : {ω : List ℕ → ℕ | ∀ m < ω [], ulamHarrisShift [m] ω ∈ S} = A ∪ B := by
    ext ω; simp only [A, B, Set.mem_ofPred_eq, Set.mem_union]
    rcases Nat.eq_zero_or_pos (ω []) with h0 | hpos
    · exact ⟨fun _ ↦ Or.inl h0, fun _ m hm ↦ absurd hm (by omega)⟩
    · exact ⟨fun h ↦ Or.inr ⟨hpos, h⟩, fun h ↦ h.elim (fun h0 ↦ by omega) (·.2)⟩
  have heq := measureReal_union (μ := gwTreeMeasure μ) hdisj hB
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [← hunion, gwTreeMeasure_real_forall_shift_mem μ hS, gwTreeMeasure_real_root_eq_zero μ] at heq
  linarith
private lemma gwTreeMeasure_real_forall_shift_mem_and_exists (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {U U' B : Set (List ℕ → ℕ)}
    (hU : MeasurableSet U) (hU' : MeasurableSet U') (hBU : U = B ∪ U') (hdisj : Disjoint B U') :
    (gwTreeMeasure μ).real {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∈ U) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ B)} =
      TauCeti.Probability.pgf id μ ((gwTreeMeasure μ).real U) -
        TauCeti.Probability.pgf id μ ((gwTreeMeasure μ).real U') := by
  let E₁ : Set (List ℕ → ℕ) := {ω | ∀ m < ω [], ulamHarrisShift [m] ω ∈ U}
  let E₂ : Set (List ℕ → ℕ) := {ω | ∀ m < ω [], ulamHarrisShift [m] ω ∈ U'}
  have hsub : E₂ ⊆ E₁ := fun ω hω m hm ↦ hBU ▸ Or.inr (hω m hm)
  have hsdiff : E₁ \ E₂ = {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∈ U) ∧
      (∃ m < ω [], ulamHarrisShift [m] ω ∈ B)} := by
    ext ω; simp only [E₁, E₂, Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, exists_prop]
    exact ⟨fun ⟨h1, m, hm, hm'⟩ ↦ ⟨h1, m, hm, (hBU ▸ h1 m hm).resolve_right hm'⟩,
      fun ⟨h1, m, hm, hm'⟩ ↦ ⟨h1, m, hm, Set.disjoint_left.mp hdisj hm'⟩⟩
  rw [← hsdiff, measureReal_sdiff hsub (measurableSet_forall_shift_mem hU') (measure_ne_top _ _),
    gwTreeMeasure_real_forall_shift_mem μ hU, gwTreeMeasure_real_forall_shift_mem μ hU']
private lemma measurableSet_biUnion_Icc {S : ℕ → Set (List ℕ → ℕ)}
    (hS : ∀ l, MeasurableSet (S l)) (a b : ℕ) : MeasurableSet (⋃ l ∈ Finset.Icc a b, S l) :=
  MeasurableSet.biUnion (Finset.Icc a b).countable_toSet fun l _ ↦ hS l
private lemma biUnion_insert_eq (C : ℕ → Set (List ℕ → ℕ)) (a : ℕ) (s : Finset ℕ) :
    (⋃ l ∈ insert a s, C l) = C a ∪ ⋃ l ∈ s, C l := by
  ext ω; simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_union]
  exact ⟨fun ⟨l, hl, h⟩ ↦ hl.elim (fun e ↦ Or.inl (e ▸ h)) fun hs ↦ Or.inr ⟨l, hs, h⟩,
    fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) fun ⟨l, hs, h⟩ ↦ ⟨l, Or.inr hs, h⟩⟩
private lemma finset_Icc_succ_right (a b : ℕ) (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
private lemma finset_Icc_pred_left (a b : ℕ) (h1 : 1 ≤ a) (hab : a ≤ b) :
    Finset.Icc (a - 1) b = insert (a - 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
private lemma shift_mem_normalLoseIn (ω : List ℕ → ℕ) (k n m : ℕ) :
    [] ∈ normalLoseIn (ulamHarrisShift [m] ω) k n ↔ [m] ∈ normalLoseIn ω k n := by
  simpa only [List.append_nil] using (mem_normalLoseIn_append_iff ω k n [m] []).symm
private lemma shift_mem_jumpClassC (ω : List ℕ → ℕ) (k i j n m : ℕ) :
    [] ∈ jumpClassC (ulamHarrisShift [m] ω) k i j n ↔ [m] ∈ jumpClassC ω k i j n := by
  simpa only [List.append_nil] using (mem_jumpClassC_append_iff ω k i j n [m] []).symm
private lemma shift_mem_misereLoseIn (ω : List ℕ → ℕ) (k n m : ℕ) :
    [] ∈ misereLoseIn (ulamHarrisShift [m] ω) k n ↔ [m] ∈ misereLoseIn ω k n := by
  simpa only [List.append_nil] using (mem_misereLoseIn_append_iff ω k n [m] []).symm
private lemma shift_mem_jumpClassD (ω : List ℕ → ℕ) (k i j n m : ℕ) :
    [] ∈ jumpClassD (ulamHarrisShift [m] ω) k i j n ↔ [m] ∈ jumpClassD ω k i j n := by
  simpa only [List.append_nil] using (mem_jumpClassD_append_iff ω k i j n [m] []).symm
private lemma disjC {k i j l n : ℕ} (hne : j ≠ l) :
    Disjoint {ω | [] ∈ jumpClassC ω k i j n} {ω | [] ∈ jumpClassC ω k i l n} :=
  Set.disjoint_left.mpr fun _ ha hb ↦ Set.disjoint_left.mp (jumpClassC_disjoint hne) ha hb
private lemma disjD {k i j l n : ℕ} (hne : j ≠ l) :
    Disjoint {ω | [] ∈ jumpClassD ω k i j n} {ω | [] ∈ jumpClassD ω k i l n} :=
  Set.disjoint_left.mpr fun _ ha hb ↦ Set.disjoint_left.mp (jumpClassD_disjoint hne) ha hb
private lemma disjCL {k j n : ℕ} (hjk : j ≤ k) :
    Disjoint {ω | [] ∈ normalLoseIn ω k n} {ω | [] ∈ jumpClassC ω k 0 j n} :=
  Set.disjoint_left.mpr fun _ hl hc ↦
    Set.disjoint_left.mp (jumpClassC_disjoint_normalLoseIn hjk) hc hl
private lemma disjDL {k j n : ℕ} (hjk : j ≤ k) :
    Disjoint {ω | [] ∈ misereLoseIn ω k n} {ω | [] ∈ jumpClassD ω k 0 j n} :=
  Set.disjoint_left.mpr fun _ hl hd ↦
    Set.disjoint_left.mp (jumpClassD_disjoint_misereLoseIn hjk) hd hl
private lemma jumpClassD_root_pos {ω : List ℕ → ℕ} {k i j n : ℕ} (hij : i < j) (hjk : j ≤ k)
    {u : List ℕ} (hu : u ∈ jumpClassD ω k i j n) : 0 < ω u := by
  cases i with
  | zero =>
    rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj2
    · obtain ⟨_, _hm, _⟩ := (mem_jumpClassD_zero_one_iff ω k n u).mp hu; omega
    · obtain ⟨_, _, _hm, _⟩ := (mem_jumpClassD_zero_succ_iff ω k j n hj2 u).mp hu; omega
  | succ i' =>
    obtain ⟨_, _, _hm, _⟩ :=
      (mem_jumpClassD_succ_iff ω k (i' + 1) j n (Nat.succ_pos _) hij hjk u).mp hu; omega
private lemma prob_exists_union_Icc_aux (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {L : Set (List ℕ → ℕ)} {C : ℕ → Set (List ℕ → ℕ)} {k : ℕ} (hL : MeasurableSet L)
    (hC : ∀ j, MeasurableSet (C j)) (hdisj : ∀ j, 1 ≤ j → j ≤ k - 1 → Disjoint L (C j))
    (hpair : ∀ a b, a ≠ b → Disjoint (C a) (C b)) :
    (gwTreeMeasure μ).real {ω | ∃ m < ω [], ulamHarrisShift [m] ω ∈
        L ∪ ⋃ j ∈ Finset.Icc 1 (k - 1), C j} =
      1 - TauCeti.Probability.pgf id μ (1 - (gwTreeMeasure μ).real L -
        ∑ j ∈ Finset.Icc 1 (k - 1), (gwTreeMeasure μ).real (C j)) := by
  have hdisj' : Disjoint L (⋃ j ∈ Finset.Icc 1 (k - 1), C j) :=
    Set.disjoint_left.mpr fun _ hl hc ↦ by
      rcases Set.mem_iUnion.mp hc with ⟨j, hj⟩; rcases Set.mem_iUnion.mp hj with ⟨hj', hcj⟩
      exact Set.disjoint_left.mp (hdisj j (Finset.mem_Icc.mp hj').1 (Finset.mem_Icc.mp hj').2)
        hl hcj
  rw [gwTreeMeasure_real_exists_shift_mem μ (hL.union (measurableSet_biUnion_Icc hC 1 (k - 1))),
    measureReal_union hdisj' (measurableSet_biUnion_Icc hC 1 (k - 1)) (measure_ne_top _ _)
      (measure_ne_top _ _), measureReal_biUnion_finset (fun _ _ _ _ hab ↦ hpair _ _ hab)
      (fun j _ ↦ hC j) (fun _ _ ↦ measure_ne_top _ _)]; ring_nf
private lemma prob_zero_succ_aux (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {L : Set (List ℕ → ℕ)} {C : ℕ → Set (List ℕ → ℕ)} {k j : ℕ} (hL : MeasurableSet L)
    (hC : ∀ l, MeasurableSet (C l)) (hdisj_LC : ∀ l, 1 ≤ l → l ≤ k → Disjoint L (C l))
    (hpair : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (C l₁) (C l₂)) (hj : 2 ≤ j) (hjk : j ≤ k) :
    (gwTreeMeasure μ).real {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∉ L ∧
        ∀ l ∈ Set.Icc 1 (j - 2), ulamHarrisShift [m] ω ∉ C l) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ C (j - 1))} =
      TauCeti.Probability.pgf id μ (1 - (gwTreeMeasure μ).real L -
          ∑ l ∈ Finset.Icc 1 (j - 2), (gwTreeMeasure μ).real (C l)) -
        TauCeti.Probability.pgf id μ (1 - (gwTreeMeasure μ).real L -
          ∑ l ∈ Finset.Icc 1 (j - 1), (gwTreeMeasure μ).real (C l)) := by
  let A := L ∪ ⋃ l ∈ Finset.Icc 1 (j - 2), C l; let B := C (j - 1)
  have hdisj_L : ∀ m ≤ k, Disjoint L (⋃ l ∈ Finset.Icc 1 m, C l) := fun m hm ↦
    Set.disjoint_left.mpr fun _ hl hc ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hc; obtain ⟨l, h, hcl⟩ := hc
      exact Set.disjoint_left.mp
        (hdisj_LC l (Finset.mem_Icc.mp h).1 ((Finset.mem_Icc.mp h).2.trans hm)) hl hcl
  have hdisj_AB : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb ↦ by
    rcases ha with hl | hc
    · exact Set.disjoint_left.mp (hdisj_LC (j - 1) (by omega) (by omega)) hl hb
    · simp only [Set.mem_iUnion, exists_prop] at hc; obtain ⟨l, h, hcl⟩ := hc
      exact Set.disjoint_left.mp (hpair _ _ (by have := (Finset.mem_Icc.mp h).2; omega)) hcl hb
  have h_eval : ∀ m ≤ k, (gwTreeMeasure μ).real (L ∪ ⋃ l ∈ Finset.Icc 1 m, C l)ᶜ =
      1 - (gwTreeMeasure μ).real L - ∑ l ∈ Finset.Icc 1 m, (gwTreeMeasure μ).real (C l) :=
    fun m hm ↦ by
      rw [probReal_compl_eq_one_sub (hL.union (measurableSet_biUnion_Icc hC 1 m)),
        measureReal_union (hdisj_L m hm) (measurableSet_biUnion_Icc hC 1 m) (measure_ne_top _ _)
          (measure_ne_top _ _), measureReal_biUnion_finset (fun _ _ _ _ hab ↦ hpair _ _ hab)
          (fun _ _ ↦ hC _) (fun _ _ ↦ measure_ne_top _ _)]; ring
  rw [show {ω : List ℕ → ℕ | (∀ m < ω [], ulamHarrisShift [m] ω ∉ L ∧
        ∀ l ∈ Set.Icc 1 (j - 2), ulamHarrisShift [m] ω ∉ C l) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ C (j - 1))} =
      {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∈ Aᶜ) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ B)} by
    ext ω; simp only [Set.mem_ofPred_eq, A, B, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
      Finset.mem_Icc, Set.mem_Icc, not_or, not_exists],
    gwTreeMeasure_real_forall_shift_mem_and_exists μ
      (hL.union (measurableSet_biUnion_Icc hC 1 (j - 2))).compl
      ((hL.union (measurableSet_biUnion_Icc hC 1 (j - 2))).union (hC (j - 1))).compl
      (by ext ω; simp only [Set.mem_compl_iff, Set.mem_union]
          exact ⟨fun h ↦ by by_cases hb : ω ∈ B <;> tauto,
            fun h ha ↦ h.elim (Set.disjoint_left.mp hdisj_AB ha) (· (Or.inl ha))⟩)
      (disjoint_compl_right.mono_left Set.subset_union_right),
    h_eval (j - 2) (by omega), show A ∪ B = L ∪ ⋃ l ∈ Finset.Icc 1 (j - 1), C l by
      dsimp only [A, B]; rw [show j - 1 = (j - 2) + 1 by omega,
        finset_Icc_succ_right 1 (j - 2) (by omega), biUnion_insert_eq,
        Set.union_assoc, Set.union_comm _ (C (j - 2 + 1))],
    h_eval (j - 1) (by omega)]
private lemma prob_succ_aux (μ : Measure ℕ) [IsProbabilityMeasure μ] (S₀ : Set (List ℕ → ℕ))
    {C : ℕ → Set (List ℕ → ℕ)} {j k : ℕ} (hS₀ : MeasurableSet S₀) (hC : ∀ l, MeasurableSet (C l))
    (hdisj_S₀ : ∀ l, j - 1 ≤ l → l ≤ k → Disjoint S₀ (C l))
    (hpair : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (C l₁) (C l₂)) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (gwTreeMeasure μ).real {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∈ S₀ ∪
          ⋃ l ∈ Finset.Icc (j - 1) k, C l) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ C (j - 1))} =
      TauCeti.Probability.pgf id μ ((gwTreeMeasure μ).real S₀ +
          ∑ l ∈ Finset.Icc (j - 1) k, (gwTreeMeasure μ).real (C l)) -
        TauCeti.Probability.pgf id μ ((gwTreeMeasure μ).real S₀ +
          ∑ l ∈ Finset.Icc j k, (gwTreeMeasure μ).real (C l)) := by
  have hdisj_S : ∀ a, j - 1 ≤ a → Disjoint S₀ (⋃ l ∈ Finset.Icc a k, C l) := fun a ha ↦
    Set.disjoint_left.mpr fun _ h0 hc ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hc; obtain ⟨l, hl, hcl⟩ := hc
      exact Set.disjoint_left.mp
        (hdisj_S₀ l (ha.trans (Finset.mem_Icc.mp hl).1) (Finset.mem_Icc.mp hl).2) h0 hcl
  have hdisj : Disjoint (C (j - 1)) (S₀ ∪ ⋃ l ∈ Finset.Icc j k, C l) :=
    Set.disjoint_left.mpr fun _ hb hu ↦ by
      rcases hu with h0 | hu
      · exact Set.disjoint_left.mp (hdisj_S₀ (j - 1) le_rfl (by omega)) h0 hb
      · simp only [Set.mem_iUnion, exists_prop] at hu; obtain ⟨l, hl, hcl⟩ := hu
        exact Set.disjoint_left.mp (hpair _ _ (by have := (Finset.mem_Icc.mp hl).1; omega)) hb hcl
  have h_eval : ∀ a, j - 1 ≤ a → (gwTreeMeasure μ).real (S₀ ∪ ⋃ l ∈ Finset.Icc a k, C l) =
      (gwTreeMeasure μ).real S₀ + ∑ l ∈ Finset.Icc a k, (gwTreeMeasure μ).real (C l) :=
    fun a ha ↦ by
      rw [measureReal_union (hdisj_S a ha) (measurableSet_biUnion_Icc hC a k)
          (measure_ne_top _ _) (measure_ne_top _ _), measureReal_biUnion_finset
        (fun _ _ _ _ hab ↦ hpair _ _ hab) (fun _ _ ↦ hC _) (fun _ _ ↦ measure_ne_top _ _)]
  rw [gwTreeMeasure_real_forall_shift_mem_and_exists μ
    (hS₀.union (measurableSet_biUnion_Icc hC (j - 1) k))
    (hS₀.union (measurableSet_biUnion_Icc hC j k))
    (by rw [finset_Icc_pred_left j k hj hjk, biUnion_insert_eq, Set.union_left_comm]) hdisj,
    h_eval (j - 1) le_rfl, h_eval j (Nat.sub_le j 1)]
section Recurrences
variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- Two-step finite-horizon normal-loss recurrence: $\nl_k^{(n+2)} = G_\mu(p_{k-1,k,n})$. -/
theorem nlIn_succ_succ_eq_pgf_probC {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    nlIn μ k (n + 2) = TauCeti.Probability.pgf id μ (probC μ k (k - 1) k n) := by
  rw [nlIn_def, probC_def, ← gwTreeMeasure_real_forall_shift_mem μ
    (measurableSet_mem_jumpClassC k (k - 1) k n [])]
  congr 1; ext ω; simp [mem_normalLoseIn_succ_succ_iff_jumpClassC hk, shift_mem_jumpClassC]
/-- One-step finite-horizon normal-win recurrence (\eqref{nw^{(n+1)}_in_terms_of_c_{0,j,n}}). -/
theorem nwIn_succ_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    nwIn μ k (n + 1) = 1 - TauCeti.Probability.pgf id μ
        (1 - nlIn μ k n - ∑ j ∈ Finset.Icc 1 (k - 1), probC μ k 0 j n) := by
  rw [nwIn_def, show {ω : List ℕ → ℕ | [] ∈ normalWinIn ω k (n + 1)} =
      {ω | ∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ normalLoseIn ω' k n} ∪
        ⋃ j ∈ Finset.Icc 1 (k - 1), {ω' | [] ∈ jumpClassC ω' k 0 j n}} by
    ext ω; simp [mem_normalWinIn_child_iff_jumpClassC hk, shift_mem_normalLoseIn,
      shift_mem_jumpClassC]]
  exact prob_exists_union_Icc_aux μ (measurableSet_mem_normalLoseIn k n [])
    (measurableSet_mem_jumpClassC k 0 · n []) (fun _ _ hjk ↦ disjCL (hjk.trans (Nat.sub_le k 1)))
    (fun _ _ hab ↦ disjC hab)
/-- Class-probability recurrence for $p_{0,1,n}$ (\eqref{c_{0,1,n}_recursion}). -/
theorem probC_zero_one_eq (k n : ℕ) :
    probC μ k 0 1 n = 1 - TauCeti.Probability.pgf id μ (1 - nlIn μ k n) := by
  rw [probC_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassC ω k 0 1 n} =
      {ω | ∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ normalLoseIn ω' k n}} by
    ext ω; simp [mem_jumpClassC_zero_one_iff, shift_mem_normalLoseIn],
    gwTreeMeasure_real_exists_shift_mem μ (measurableSet_mem_normalLoseIn k n [])]; rfl
/-- Class-probability recurrence for $p_{0,j,n}$ when $2 \le j \le k$. -/
theorem probC_zero_succ_eq {k j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (n : ℕ) :
    probC μ k 0 j n = TauCeti.Probability.pgf id μ
        (1 - nlIn μ k n - ∑ l ∈ Finset.Icc 1 (j - 2), probC μ k 0 l n) -
      TauCeti.Probability.pgf id μ
        (1 - nlIn μ k n - ∑ l ∈ Finset.Icc 1 (j - 1), probC μ k 0 l n) := by
  rw [probC_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassC ω k 0 j n} =
      {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∉ {ω' | [] ∈ normalLoseIn ω' k n} ∧
          ∀ l ∈ Set.Icc 1 (j - 2), ulamHarrisShift [m] ω ∉ {ω' | [] ∈ jumpClassC ω' k 0 l n}) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ jumpClassC ω' k 0 (j - 1) n})} by
    ext ω; simp [mem_jumpClassC_zero_succ_iff ω k j n hj, shift_mem_normalLoseIn,
      shift_mem_jumpClassC]]
  exact prob_zero_succ_aux μ (measurableSet_mem_normalLoseIn k n [])
    (measurableSet_mem_jumpClassC k 0 · n []) (fun _ _ hlk ↦ disjCL hlk)
    (fun _ _ hne ↦ disjC hne) hj hjk
/-- Class-probability recurrence for $p_{i,j,n}$ when $1 \le i < j \le k$. -/
theorem probC_succ_eq {k i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ k) (n : ℕ) :
    probC μ k i j n =
      TauCeti.Probability.pgf id μ (∑ l ∈ Finset.Icc (j - 1) k, probC μ k (i - 1) l n) -
        TauCeti.Probability.pgf id μ (∑ l ∈ Finset.Icc j k, probC μ k (i - 1) l n) := by
  rw [probC_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassC ω k i j n} =
      {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∈ ∅ ∪ ⋃ l ∈ Finset.Icc (j - 1) k,
          {ω' | [] ∈ jumpClassC ω' k (i - 1) l n}) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ jumpClassC ω' k (i - 1) (j - 1) n})} by
    ext ω; simp [mem_jumpClassC_succ_iff ω k i j n hi hij hjk, shift_mem_jumpClassC]]
  simpa only [measureReal_empty, zero_add, ← probC_def] using prob_succ_aux μ ∅ MeasurableSet.empty
    (measurableSet_mem_jumpClassC k (i - 1) · n []) (fun _ _ _ ↦ empty_disjoint _)
    (fun _ _ hne ↦ disjC hne) (by omega) hjk
/-- Two-step finite-horizon mis\`{e}re-loss recurrence. -/
theorem mlIn_succ_succ_eq_pgf_probD {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    mlIn μ k (n + 2) =
      TauCeti.Probability.pgf id μ (μ.real {0} + probD μ k (k - 1) k n) - μ.real {0} := by
  let S₀ : Set (List ℕ → ℕ) := {ω | ω [] = 0}
  let D : Set (List ℕ → ℕ) := {ω | [] ∈ jumpClassD ω k (k - 1) k n}
  have hS₀ : MeasurableSet S₀ := (measurable_pi_apply []) (measurableSet_singleton 0)
  have hD : MeasurableSet D := measurableSet_mem_jumpClassD k (k - 1) k n []
  have hdisj : Disjoint S₀ D := Set.disjoint_left.mpr fun ω h0 hd ↦ by
    have := jumpClassD_root_pos (by omega : k - 1 < k) le_rfl hd
    simp only [S₀, Set.mem_ofPred_eq] at h0; omega
  rw [mlIn_def, show {ω : List ℕ → ℕ | [] ∈ misereLoseIn ω k (n + 2)} =
      {ω | 0 < ω [] ∧ ∀ m < ω [], ulamHarrisShift [m] ω ∈ S₀ ∪ D} by
    ext ω; simp [mem_misereLoseIn_succ_succ_iff_jumpClassD hk, S₀, D, shift_mem_jumpClassD],
    gwTreeMeasure_real_root_pos_and_forall_shift_mem μ (hS₀.union hD),
    measureReal_union hdisj hD (measure_ne_top _ _) (measure_ne_top _ _),
    gwTreeMeasure_real_root_eq_zero μ]; rfl
/-- One-step finite-horizon mis\`{e}re-win recurrence. -/
theorem mwIn_succ_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    mwIn μ k (n + 1) = μ.real {0} + 1 - TauCeti.Probability.pgf id μ
        (1 - mlIn μ k n - ∑ j ∈ Finset.Icc 1 (k - 1), probD μ k 0 j n) := by
  let S₀ : Set (List ℕ → ℕ) := {ω | ω [] = 0}
  let D : ℕ → Set (List ℕ → ℕ) := fun j ↦ {ω | [] ∈ jumpClassD ω k 0 j n}
  let E : Set (List ℕ → ℕ) := {ω | ∃ m < ω [], ulamHarrisShift [m] ω ∈
    {ω' | [] ∈ misereLoseIn ω' k n} ∪ ⋃ j ∈ Finset.Icc 1 (k - 1), D j}
  have hD : ∀ j, MeasurableSet (D j) := fun j ↦ measurableSet_mem_jumpClassD k 0 j n []
  have hE : MeasurableSet E := (measurableSet_forall_shift_mem
    ((measurableSet_mem_misereLoseIn k n []).union (measurableSet_biUnion_Icc hD 1 (k - 1))).compl
    ).compl.congr (by ext ω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_not, exists_prop])
  have hE_eq := prob_exists_union_Icc_aux μ (measurableSet_mem_misereLoseIn k n []) hD
    (fun _ _ hjk ↦ disjDL (hjk.trans (Nat.sub_le k 1))) (fun _ _ hab ↦ disjD hab)
  have hdisj0 : Disjoint S₀ E := Set.disjoint_left.mpr fun ω h0 he ↦ by
    obtain ⟨m, hm, _⟩ := he; simp only [S₀, Set.mem_ofPred_eq] at h0; omega
  rw [mwIn_def, show {ω : List ℕ → ℕ | [] ∈ misereWinIn ω k (n + 1)} = S₀ ∪ E by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, mem_misereWinIn_child_iff_jumpClassD hk,
      List.nil_append, S₀, E, D, Set.mem_iUnion, Set.mem_Icc, Finset.mem_Icc, exists_prop,
      shift_mem_misereLoseIn, shift_mem_jumpClassD],
    measureReal_union hdisj0 hE (measure_ne_top _ _) (measure_ne_top _ _),
    gwTreeMeasure_real_root_eq_zero μ, show (gwTreeMeasure μ).real E = _ from hE_eq]
  simp only [D, ← mlIn_def, ← probD_def]; ring
/-- Class-probability recurrence for $q_{0,1,n}$. -/
theorem probD_zero_one_eq (k n : ℕ) :
    probD μ k 0 1 n = 1 - TauCeti.Probability.pgf id μ (1 - mlIn μ k n) := by
  rw [probD_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassD ω k 0 1 n} =
      {ω | ∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ misereLoseIn ω' k n}} by
    ext ω; simp [mem_jumpClassD_zero_one_iff, shift_mem_misereLoseIn],
    gwTreeMeasure_real_exists_shift_mem μ (measurableSet_mem_misereLoseIn k n [])]; rfl
/-- Class-probability recurrence for $q_{0,j,n}$ when $2 \le j \le k$. -/
theorem probD_zero_succ_eq {k j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (n : ℕ) :
    probD μ k 0 j n = TauCeti.Probability.pgf id μ
        (1 - mlIn μ k n - ∑ l ∈ Finset.Icc 1 (j - 2), probD μ k 0 l n) -
      TauCeti.Probability.pgf id μ
        (1 - mlIn μ k n - ∑ l ∈ Finset.Icc 1 (j - 1), probD μ k 0 l n) := by
  rw [probD_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassD ω k 0 j n} =
      {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∉ {ω' | [] ∈ misereLoseIn ω' k n} ∧
          ∀ l ∈ Set.Icc 1 (j - 2), ulamHarrisShift [m] ω ∉ {ω' | [] ∈ jumpClassD ω' k 0 l n}) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ jumpClassD ω' k 0 (j - 1) n})} by
    ext ω; simp [mem_jumpClassD_zero_succ_iff ω k j n hj, shift_mem_misereLoseIn,
      shift_mem_jumpClassD]]
  exact prob_zero_succ_aux μ (measurableSet_mem_misereLoseIn k n [])
    (measurableSet_mem_jumpClassD k 0 · n []) (fun _ _ hlk ↦ disjDL hlk)
    (fun _ _ hne ↦ disjD hne) hj hjk
/-- Class-probability recurrence for $q_{i,j,n}$ when $1 \le i < j \le k$. -/
theorem probD_succ_eq {k i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ k) (n : ℕ) :
    probD μ k i j n = TauCeti.Probability.pgf id μ
        (μ.real {0} + ∑ l ∈ Finset.Icc (j - 1) k, probD μ k (i - 1) l n) -
      TauCeti.Probability.pgf id μ
        (μ.real {0} + ∑ l ∈ Finset.Icc j k, probD μ k (i - 1) l n) := by
  let S₀ : Set (List ℕ → ℕ) := {ω | ω [] = 0}
  have hS₀ : MeasurableSet S₀ := (measurable_pi_apply []) (measurableSet_singleton 0)
  rw [probD_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassD ω k i j n} =
      {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∈ S₀ ∪ ⋃ l ∈ Finset.Icc (j - 1) k,
          {ω' | [] ∈ jumpClassD ω' k (i - 1) l n}) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ jumpClassD ω' k (i - 1) (j - 1) n})} by
    ext ω; simp [mem_jumpClassD_succ_iff ω k i j n hi hij hjk, S₀, shift_mem_jumpClassD]]
  have hres := prob_succ_aux μ S₀ hS₀ (measurableSet_mem_jumpClassD k (i - 1) · n [])
    (fun l _ hlk ↦ Set.disjoint_left.mpr fun ω h0 hd ↦ by
      have hpos := jumpClassD_root_pos (by omega : i - 1 < l) hlk hd
      simp only [S₀, Set.mem_ofPred_eq] at h0; omega) (fun _ _ hne ↦ disjD hne) (by omega) hjk
  rwa [gwTreeMeasure_real_root_eq_zero μ] at hres
end Recurrences
end RootDisintegrationAndRecurrences


/-! ### 3. Limit vertex classes and $2$-GFSTA fixed-point equations -/
section LimitClassesAndTwoGFSTA
/-- Limit vertex class $\mathcal{C}_{i,j}$ for the $k$-jump normal game using $\NW_k, \NL_k$. -/
def jumpClassCLim (ω : List ℕ → ℕ) (k i j : ℕ) : Set (List ℕ) :=
  {u | (∀ v ∈ jumpDescendantsFinset ω i u, v ∈ normalWin ω k) ∧
    (∀ v ∈ jumpDescendantsFinset ω (j - 1) u, v ∉ normalLose ω k) ∧
    (∃ v ∈ jumpDescendantsFinset ω j u, v ∈ normalLose ω k)}
/-- Definitional unfolding of `jumpClassCLim`. -/
theorem jumpClassCLim_def (ω : List ℕ → ℕ) (k i j : ℕ) :
    jumpClassCLim ω k i j =
      {u | (∀ v ∈ jumpDescendantsFinset ω i u, v ∈ normalWin ω k) ∧
        (∀ v ∈ jumpDescendantsFinset ω (j - 1) u, v ∉ normalLose ω k) ∧
        (∃ v ∈ jumpDescendantsFinset ω j u, v ∈ normalLose ω k)} := rfl
/-- Probability $p_{i,j}$ that the root belongs to $\mathcal{C}_{i,j}$. -/
def probCLim (μ : Measure ℕ) (k i j : ℕ) : ℝ :=
  (gwTreeMeasure μ).real {ω | [] ∈ jumpClassCLim ω k i j}
/-- Definitional unfolding of `probCLim`. -/
theorem probCLim_def (μ : Measure ℕ) (k i j : ℕ) :
    probCLim μ k i j = (gwTreeMeasure μ).real {ω | [] ∈ jumpClassCLim ω k i j} := rfl
private lemma measurableSet_mem_jumpClassCLim (k i j : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ jumpClassCLim ω k i j} := by
  have hf : ∀ (d : ℕ) (S : (List ℕ → ℕ) → Set (List ℕ)), (∀ v, MeasurableSet {ω | v ∈ S ω}) →
      MeasurableSet {ω : List ℕ → ℕ | ∀ v ∈ jumpDescendantsFinset ω d u, v ∈ S ω} :=
    fun d S hS ↦ (show {ω : List ℕ → ℕ | ∀ v ∈ jumpDescendantsFinset ω d u, v ∈ S ω} =
        ⋂ v, {ω | v ∈ jumpDescendantsFinset ω d u}ᶜ ∪ {ω | v ∈ S ω} by
      ext ω; simp [imp_iff_not_or]) ▸ MeasurableSet.iInter fun v ↦
      (measurableSet_mem_jumpDescendantsFinset d u v).compl.union (hS v)
  rw [show {ω : List ℕ → ℕ | u ∈ jumpClassCLim ω k i j} =
      ({ω | ∀ v ∈ jumpDescendantsFinset ω i u, v ∈ normalWin ω k} ∩
        {ω | ∀ v ∈ jumpDescendantsFinset ω (j - 1) u, v ∉ normalLose ω k}) ∩
        ⋃ v, {ω | v ∈ jumpDescendantsFinset ω j u} ∩ {ω | v ∈ normalLose ω k} by
    ext ω; simp [jumpClassCLim_def, and_assoc]]
  exact ((hf i (normalWin · k) (measurableSet_mem_normalWin k)).inter
    (hf (j - 1) (fun ω ↦ (normalLose ω k)ᶜ) fun v ↦ (measurableSet_mem_normalLose k v).compl)).inter
    (MeasurableSet.iUnion fun v ↦
      (measurableSet_mem_jumpDescendantsFinset j u v).inter (measurableSet_mem_normalLose k v))
private lemma mem_jumpClassCLim_append_iff (ω : List ℕ → ℕ) (k i j : ℕ) (w u : List ℕ) :
    w ++ u ∈ jumpClassCLim ω k i j ↔ u ∈ jumpClassCLim (ulamHarrisShift w ω) k i j := by
  simp only [jumpClassCLim_def, Set.mem_ofPred_eq, jumpDescendantsFinset_append]
  rw [Finset.forall_mem_image, Finset.forall_mem_image]; simp_rw [Finset.mem_image]
  refine and_congr (forall₂_congr fun v _ ↦ mem_normalWin_append_iff ω k w v) (and_congr
    (forall₂_congr fun v _ ↦ not_congr (mem_normalLose_append_iff ω k w v))
    ⟨fun ⟨_, ⟨v, hv, rfl⟩, hl⟩ ↦ ⟨v, hv, (mem_normalLose_append_iff ω k w v).mp hl⟩,
      fun ⟨v, hv, hl⟩ ↦ ⟨w ++ v, ⟨v, hv, rfl⟩, (mem_normalLose_append_iff ω k w v).mpr hl⟩⟩)
private lemma shift_mem_normalLose (ω : List ℕ → ℕ) (k m : ℕ) :
    [] ∈ normalLose (ulamHarrisShift [m] ω) k ↔ [m] ∈ normalLose ω k := by
  simpa only [List.append_nil] using (mem_normalLose_append_iff ω k [m] []).symm
private lemma shift_mem_jumpClassCLim (ω : List ℕ → ℕ) (k i j m : ℕ) :
    [] ∈ jumpClassCLim (ulamHarrisShift [m] ω) k i j ↔ [m] ∈ jumpClassCLim ω k i j := by
  simpa only [List.append_nil] using (mem_jumpClassCLim_append_iff ω k i j [m] []).symm
private lemma jumpClassCLim_disjoint {ω : List ℕ → ℕ} {k i i' j j' : ℕ} (hj : j ≠ j') :
    Disjoint (jumpClassCLim ω k i j) (jumpClassCLim ω k i' j') := by
  rw [Set.disjoint_left]; rintro u ⟨_, hn1, v1, hv1, h1⟩ ⟨_, hn2, v2, hv2, h2⟩
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact hn2 v1 (jumpDescendantsFinset_mono (by omega) u hv1) h1
  · exact hn1 v2 (jumpDescendantsFinset_mono (by omega) u hv2) h2
private lemma mem_jumpDescendants_one (ω : List ℕ → ℕ) (u v : List ℕ) :
    v ∈ jumpDescendantsFinset ω 1 u ↔ ∃ m < ω u, v = u ++ [m] := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, mem_jumpDescendantsFinset_iff_child]
  simp [jumpDescendantsFinset_zero]
private lemma mem_jumpDescendants_two (ω : List ℕ → ℕ) (u v : List ℕ) :
    v ∈ jumpDescendantsFinset ω 2 u ↔ (∃ m < ω u, v = u ++ [m]) ∨
      ∃ m < ω u, ∃ m' < ω (u ++ [m]), v = (u ++ [m]) ++ [m'] := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, mem_jumpDescendantsFinset_iff_child]
  simp only [mem_jumpDescendants_one, and_or_left, exists_or]
private lemma mem_jumpClassCLim_two_zero_one_iff (ω : List ℕ → ℕ) (u : List ℕ) :
    u ∈ jumpClassCLim ω 2 0 1 ↔ ∃ m < ω u, u ++ [m] ∈ normalLose ω 2 := by
  simp [jumpClassCLim_def]
private lemma mem_jumpClassCLim_two_zero_two_iff (ω : List ℕ → ℕ) (u : List ℕ) :
    u ∈ jumpClassCLim ω 2 0 2 ↔
      (∀ m < ω u, u ++ [m] ∉ normalLose ω 2) ∧ ∃ m < ω u, u ++ [m] ∈ jumpClassCLim ω 2 0 1 := by
  rw [jumpClassCLim_def, Set.mem_ofPred_eq]
  simp only [jumpDescendantsFinset_zero, Finset.notMem_empty, false_implies, implies_true, true_and,
    show (2 : ℕ) - 1 = 1 by rfl, mem_jumpDescendants_one, mem_jumpDescendants_two,
    mem_jumpClassCLim_two_zero_one_iff]
  constructor
  · rintro ⟨hno, v, (⟨m, hm, rfl⟩ | ⟨m, hm, m', hm', rfl⟩), hvL⟩
    · exact absurd hvL (hno _ ⟨m, hm, rfl⟩)
    · exact ⟨fun m₀ hm₀ ↦ hno _ ⟨m₀, hm₀, rfl⟩, m, hm, m', hm', hvL⟩
  · rintro ⟨hno, m, hm, m', hm', hmm⟩
    exact ⟨fun _ ⟨m₀, hm₀, e⟩ ↦ e ▸ hno m₀ hm₀, _, Or.inr ⟨m, hm, m', hm', rfl⟩, hmm⟩
private lemma mem_normalWin_two_iff_jumpClassCLim (ω : List ℕ → ℕ) (u : List ℕ) :
    u ∈ normalWin ω 2 ↔ u ∈ jumpClassCLim ω 2 0 1 ∨ u ∈ jumpClassCLim ω 2 0 2 := by
  simp only [normalWin_iff, mem_jumpClassCLim_two_zero_two_iff, mem_jumpClassCLim_two_zero_one_iff,
    mem_jumpDescendants_two]
  constructor
  · rintro ⟨v, (⟨m, hm, rfl⟩ | ⟨m, hm, m', hm', rfl⟩), hvL⟩
    · exact Or.inl ⟨m, hm, hvL⟩
    · by_cases h1 : ∃ m₁ < ω u, u ++ [m₁] ∈ normalLose ω 2
      · exact Or.inl h1
      · push Not at h1; exact Or.inr ⟨h1, m, hm, m', hm', hvL⟩
  · rintro (⟨m, hm, hmL⟩ | ⟨_, m, hm, m', hm', hmmL⟩)
    · exact ⟨u ++ [m], Or.inl ⟨m, hm, rfl⟩, hmL⟩
    · exact ⟨(u ++ [m]) ++ [m'], Or.inr ⟨m, hm, m', hm', rfl⟩, hmmL⟩
private lemma mem_jumpClassCLim_two_one_two_iff (ω : List ℕ → ℕ) (u : List ℕ) :
    u ∈ jumpClassCLim ω 2 1 2 ↔
      (∀ m < ω u, u ++ [m] ∈ jumpClassCLim ω 2 0 1 ∨ u ++ [m] ∈ jumpClassCLim ω 2 0 2) ∧
        ∃ m < ω u, u ++ [m] ∈ jumpClassCLim ω 2 0 1 := by
  rw [jumpClassCLim_def, Set.mem_ofPred_eq, show (2 : ℕ) - 1 = 1 by rfl]
  simp only [mem_jumpDescendants_one, mem_jumpDescendants_two]
  constructor
  · rintro ⟨hW, hno, v, (⟨m, hm, rfl⟩ | ⟨m, hm, m', hm', rfl⟩), hvL⟩
    · exact absurd hvL (hno _ ⟨m, hm, rfl⟩)
    · exact ⟨fun m₁ hm₁ ↦ (mem_normalWin_two_iff_jumpClassCLim ω _).mp (hW _ ⟨m₁, hm₁, rfl⟩),
        m, hm, (mem_jumpClassCLim_two_zero_one_iff ω _).mpr ⟨m', hm', hvL⟩⟩
  · rintro ⟨hch, m, hm, hm'⟩
    obtain ⟨m', hm', hmmL⟩ := (mem_jumpClassCLim_two_zero_one_iff ω _).mp hm'
    exact ⟨fun _ ⟨m₁, hm₁, e⟩ ↦ e ▸ (mem_normalWin_two_iff_jumpClassCLim ω _).mpr (hch m₁ hm₁),
      fun _ ⟨m₁, hm₁, e⟩ ↦ e ▸ Set.disjoint_left.mp (normalWin_disjoint_normalLose ω 2)
        ((mem_normalWin_two_iff_jumpClassCLim ω _).mpr (hch m₁ hm₁)),
      _, Or.inr ⟨m, hm, m', hm', rfl⟩, hmmL⟩
private lemma mem_normalLose_two_iff_jumpClassCLim (ω : List ℕ → ℕ) (u : List ℕ) :
    u ∈ normalLose ω 2 ↔ ∀ m < ω u, u ++ [m] ∈ jumpClassCLim ω 2 1 2 := by
  rw [normalLose_iff]
  refine ⟨fun h m hm ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨w, hw, hwL⟩ := (normalWin_iff ω 2 (u ++ [m])).mp
      (h _ ((mem_jumpDescendants_two ω u _).mpr (Or.inl ⟨m, hm, rfl⟩)))
    refine ⟨fun z hz ↦ h z ((mem_jumpDescendants_two ω u z).mpr (Or.inr ?_)),
      fun z hz ↦ Set.disjoint_left.mp (normalWin_disjoint_normalLose ω 2)
        (h z ((mem_jumpDescendants_two ω u z).mpr (Or.inr ?_))), w, hw, hwL⟩
    · obtain ⟨m', hm', rfl⟩ := (mem_jumpDescendants_one ω _ _).mp hz; exact ⟨m, hm, m', hm', rfl⟩
    · obtain ⟨m', hm', rfl⟩ := (mem_jumpDescendants_one ω _ _).mp hz; exact ⟨m, hm, m', hm', rfl⟩
  · rcases (mem_jumpDescendants_two ω u v).mp hv with ⟨m, hm, rfl⟩ | ⟨m, hm, m', hm', rfl⟩
    · obtain ⟨_, _, w, hw, hwL⟩ := h m hm; exact (normalWin_iff ω 2 (u ++ [m])).mpr ⟨w, hw, hwL⟩
    · exact (h m hm).1 _ ((mem_jumpDescendants_one ω _ _).mpr ⟨m', hm', rfl⟩)
section TwoGFSTA
variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- $2$-GFSTA fixed-point equation \eqref{eq_1}: $\nl_2 = G_\mu(p_{1,2})$. -/
theorem nl_two_eq_pgf_probCLim :
    nl μ 2 = TauCeti.Probability.pgf id μ (probCLim μ 2 1 2) := by
  rw [nl_def, probCLim_def, ← gwTreeMeasure_real_forall_shift_mem μ
    (measurableSet_mem_jumpClassCLim 2 1 2 [])]
  congr 1; ext ω; simp [mem_normalLose_two_iff_jumpClassCLim, shift_mem_jumpClassCLim]
/-- $2$-GFSTA fixed-point equation \eqref{eq_2}: $p_{0,1} = 1 - G_\mu(1 - \nl_2)$. -/
theorem probCLim_two_zero_one_eq :
    probCLim μ 2 0 1 = 1 - TauCeti.Probability.pgf id μ (1 - nl μ 2) := by
  rw [probCLim_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassCLim ω 2 0 1} =
      {ω | ∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ normalLose ω' 2}} by
    ext ω; simp [mem_jumpClassCLim_two_zero_one_iff, shift_mem_normalLose],
    gwTreeMeasure_real_exists_shift_mem μ (measurableSet_mem_normalLose 2 [])]; rfl
/-- $2$-GFSTA fixed-point equation \eqref{eq_4}. -/
theorem probCLim_two_zero_two_eq :
    probCLim μ 2 0 2 = TauCeti.Probability.pgf id μ (1 - nl μ 2) -
        TauCeti.Probability.pgf id μ (1 - nl μ 2 - probCLim μ 2 0 1) := by
  have hp := prob_zero_succ_aux μ (measurableSet_mem_normalLose 2 [])
    (measurableSet_mem_jumpClassCLim 2 0 · [])
    (fun l _ hlk ↦ Set.disjoint_left.mpr fun ω hl ⟨_, _, v, hv, hvL⟩ ↦
      Set.disjoint_left.mp (normalWin_disjoint_normalLose ω 2)
        ((normalWin_iff ω 2 []).mpr ⟨v, jumpDescendantsFinset_mono hlk [] hv, hvL⟩) hl)
    (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ha hb ↦
      Set.disjoint_left.mp (jumpClassCLim_disjoint hne) ha hb) (k := 2) (j := 2) le_rfl le_rfl
  rw [show 2 - 2 = 0 by rfl, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    sub_zero, show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton] at hp
  rw [probCLim_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassCLim ω 2 0 2} =
      {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∉ {ω' | [] ∈ normalLose ω' 2} ∧
          ∀ l ∈ Set.Icc 1 (2 - 2), ulamHarrisShift [m] ω ∉ {ω' | [] ∈ jumpClassCLim ω' 2 0 l}) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ jumpClassCLim ω' 2 0 (2 - 1)})} by
    ext ω; simp [mem_jumpClassCLim_two_zero_two_iff, shift_mem_normalLose, shift_mem_jumpClassCLim],
    hp]; rfl
/-- $2$-GFSTA fixed-point equation \eqref{eq_3}. -/
theorem probCLim_two_one_two_eq :
    probCLim μ 2 1 2 = TauCeti.Probability.pgf id μ (probCLim μ 2 0 1 + probCLim μ 2 0 2) -
        TauCeti.Probability.pgf id μ (probCLim μ 2 0 2) := by
  have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hp := prob_succ_aux μ ∅ MeasurableSet.empty (measurableSet_mem_jumpClassCLim 2 0 · [])
    (fun _ _ _ ↦ empty_disjoint _) (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ha hb ↦
      Set.disjoint_left.mp (jumpClassCLim_disjoint hne) ha hb) (j := 2) (k := 2) (by omega) le_rfl
  rw [measureReal_empty, zero_add, zero_add, show 2 - 1 = 1 by rfl, hIcc12,
    Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), Finset.Icc_self, Finset.sum_singleton] at hp
  rw [probCLim_def, show {ω : List ℕ → ℕ | [] ∈ jumpClassCLim ω 2 1 2} =
      {ω | (∀ m < ω [], ulamHarrisShift [m] ω ∈ ∅ ∪ ⋃ l ∈ ({1, 2} : Finset ℕ),
          {ω' | [] ∈ jumpClassCLim ω' 2 0 l}) ∧
        (∃ m < ω [], ulamHarrisShift [m] ω ∈ {ω' | [] ∈ jumpClassCLim ω' 2 0 1})} by
    ext ω; simp only [Set.mem_ofPred_eq, mem_jumpClassCLim_two_one_two_iff, List.nil_append,
      Set.empty_union, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      shift_mem_jumpClassCLim]
    refine and_congr (forall₂_congr fun m _ ↦ ⟨fun h ↦ h.elim (fun h1 ↦ ⟨1, Or.inl rfl, h1⟩)
        (fun h2 ↦ ⟨2, Or.inr rfl, h2⟩), fun ⟨l, hl, h⟩ ↦ ?_⟩) Iff.rfl
    rcases hl with rfl | rfl <;> [exact Or.inl h; exact Or.inr h], hp]; rfl
/-- Limit normal-win decomposition $\nw_2 = p_{0,1} + p_{0,2}$ in the $2$-GFSTA. -/
theorem nw_two_eq_probCLim_add : nw μ 2 = probCLim μ 2 0 1 + probCLim μ 2 0 2 := by
  have hdisj : Disjoint {ω : List ℕ → ℕ | [] ∈ jumpClassCLim ω 2 0 1}
      {ω : List ℕ → ℕ | [] ∈ jumpClassCLim ω 2 0 2} := Set.disjoint_left.mpr fun _ ha hb ↦
    Set.disjoint_left.mp (jumpClassCLim_disjoint (by omega : 1 ≠ 2)) ha hb
  rw [nw_def, show {ω : List ℕ → ℕ | [] ∈ normalWin ω 2} =
      {ω | [] ∈ jumpClassCLim ω 2 0 1} ∪ {ω | [] ∈ jumpClassCLim ω 2 0 2} by
      ext ω; exact mem_normalWin_two_iff_jumpClassCLim ω [],
    measureReal_union hdisj (measurableSet_mem_jumpClassCLim 2 0 2 [])
      (measure_ne_top _ _) (measure_ne_top _ _)]; rfl
/-- Limit normal-draw expression $\nd_2 = 1 - \nl_2 - p_{0,1} - p_{0,2}$ in the $2$-GFSTA. -/
theorem nd_two_eq_one_sub_probCLim :
    nd μ 2 = 1 - nl μ 2 - probCLim μ 2 0 1 - probCLim μ 2 0 2 := by
  linarith [nl_add_nw_add_nd μ 2, nw_two_eq_probCLim_add μ]
end TwoGFSTA
end LimitClassesAndTwoGFSTA

end Papers.arxiv_2205_02124
