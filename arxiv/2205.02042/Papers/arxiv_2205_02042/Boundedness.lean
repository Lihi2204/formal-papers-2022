module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.Regularity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences

/-!
# Conditional Boundedness and Counterexample for Homotopy Paths

Formalization under standard Lean axioms of the conditional boundedness theorem and the
counterexample to unguarded global boundedness for the interior-point homotopy continuation zero
locus `homotopyZeroSet A q v₀` (`arXiv:2205.02042`, Section 3; see `GlobalBoundedness.lean` for
the repaired global boundedness theorem under `Complementarity.IsR0Tensor`):

1. **Sequence and coordinate boundedness helpers (`isBounded_pi_iff`,
   `exists_subseq_tendsto_atTop_of_pos_not_isBounded`)**: coordinatewise characterization of
   boundedness in `ι → ℝ` and extraction of a strictly monotone subsequence diverging to `+∞`
   from any positive unbounded real sequence.
2. **Conditional boundedness (`bounded_w_of_bounded_x`, `bounded_z₁_of_bounded_x_z2`,
   `bounded_of_bounded_x_z2`)**: along any sequence `(v^k, μ^k)` in `homotopyZeroSet A q v₀`,
   boundedness of `x^k` implies boundedness of `w^k`, and boundedness of both `x^k` and `z₂^k`
   for `v₀ ∈ interiorDomain ι` implies boundedness of `z₁^k` and hence of the full trajectory.
3. **Counterexample to unguarded boundedness (`counterexampleV₀`, `counterexampleV₀_def`,
   `counterexampleCurveFun`, `isRegularValue_homotopyFun_counterexample`,
   `not_isBounded_homotopyZeroSet_counterexample`, `not_isBounded_homotopyCurve_counterexample`,
   `exists_bounded_x_z2_seq_not_isBounded_homotopyCurve_counterexample`)**:
   on `ι = Fin 1`, `m = 2`, `A = 0`, `q = -1`, and `v₀ = (1, 1, 1, 1)`, `0` is a regular value
   of `H_{v₀}` on `interiorDomain (Fin 1) ×ˢ Set.Ioo 0 2`, yet the connected homotopy path
   `homotopyCurve A q v₀` starting at `(v₀, 1)` escapes to infinity (`z₂ 0 ≥ μ / (2 * μ - 1) - 1`
   as `μ → (1 / 2)⁺`). Because the constant sequence `fun _ ↦ (counterexampleV₀, 1)` inside
   `homotopyCurve` trivially has bounded `x` and `z₂`, this also refutes the literal existential
   reading of `\label{bdd}` and confirms that global boundedness fails without coercivity
   (`IsR0Tensor`) and slack-boundedness hypotheses.

## Source correspondence

Anchored to `output.tex`, Section 3, Theorem `\label{bdd}` (lines
271–298) and Theorem `\label{001}` (lines 301–358).
-/

public section

open Filter Matrix Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2205_02042

/-! ### Auxiliary Boundedness, Limit, and Subsequence Lemmas -/

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact tendsto_finset_sum' s fun i hi ↦ (hf i hi).continuousAt.tendsto

/-- A sequence of `ι`-indexed real vectors is bounded if and only if each coordinate sequence is
bounded. -/
theorem isBounded_pi_iff {ι : Type*} [Finite ι] {u : ℕ → ι → ℝ} :
    Bornology.IsBounded (Set.range u) ↔ ∀ i : ι, Bornology.IsBounded (Set.range fun k ↦ u k i) := by
  cases nonempty_fintype ι
  simp only [isBounded_iff_forall_norm_le, Set.forall_mem_range]
  refine ⟨fun ⟨C, hC⟩ i ↦ ⟨C, fun k ↦ (norm_le_pi_norm (u k) i).trans (hC k)⟩, fun h ↦ ?_⟩
  choose C hC using h
  refine ⟨∑ i : ι, max (C i) 0, fun k ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)]
  intro i
  exact (hC i k).trans ((le_max_left (C i) 0).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0) (Finset.mem_univ i)))

private lemma exists_gt_ge_of_pos_not_isBounded {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    (hf_unb : ¬ Bornology.IsBounded (Set.range f)) (N : ℕ) (R : ℝ) :
    ∃ k : ℕ, N < k ∧ R ≤ f k := by
  have hunb_above : ∀ M : ℝ, ∃ k : ℕ, M ≤ f k := by
    intro M
    by_contra h
    push Not at h
    apply hf_unb
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Real.norm_of_nonneg (le_of_lt (hf_pos k))]
    exact (le_of_lt (h k)).trans (le_max_left _ _)
  let B : ℝ := ∑ j ∈ Finset.range (N + 1), f j
  obtain ⟨k, hk⟩ := hunb_above (max R B + 1)
  refine ⟨k, ?_, by linarith [le_max_left R B]⟩
  by_contra hle
  push Not at hle
  have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hk_le_B : f k ≤ B :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hf_pos j)) hk_mem
  have hB_lt : B < max R B + 1 := lt_of_le_of_lt (le_max_right R B) (by linarith)
  linarith

/-- Every positive unbounded sequence of real numbers admits a strictly monotone subsequence
diverging to `+∞`. -/
theorem exists_subseq_tendsto_atTop_of_pos_not_isBounded {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    (hf_unb : ¬ Bornology.IsBounded (Set.range f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop atTop := by
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (exists_gt_ge_of_pos_not_isBounded hf_pos hf_unb 0 1))
    (fun n prev ↦
      Classical.choose (exists_gt_ge_of_pos_not_isBounded hf_pos hf_unb prev ((n + 2 : ℕ) : ℝ)))
  have hstep_gt : ∀ n, step n < step (n + 1) := fun n ↦
    (Classical.choose_spec
      (exists_gt_ge_of_pos_not_isBounded hf_pos hf_unb (step n) ((n + 2 : ℕ) : ℝ))).1
  have hstep_ge : ∀ n, ((n + 1 : ℕ) : ℝ) ≤ f (step n) := by
    intro n
    cases n with
    | zero =>
      simpa [step] using
        (Classical.choose_spec (exists_gt_ge_of_pos_not_isBounded hf_pos hf_unb 0 1)).2
    | succ n =>
      have hspec := (Classical.choose_spec
        (exists_gt_ge_of_pos_not_isBounded hf_pos hf_unb (step n) ((n + 2 : ℕ) : ℝ))).2
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by ring
      rw [hcast]
      exact hspec
  refine ⟨step, strictMono_nat_of_lt_succ hstep_gt, ?_⟩
  refine tendsto_atTop_mono (fun n ↦ hstep_ge n) ?_
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-! ### Part 1: Conditional Boundedness (Theorem `\label{bdd}`) -/

section ConditionalBoundedness

private noncomputable def bTerm (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (v : StateSpace ι) (i : ι) : ℝ :=
  v.2.1 i +
    ((m : ℝ) - 1) *
      ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
        (v.1 - v.2.2.2)) i

private lemma continuous_bTerm (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (i : ι) :
    Continuous (fun v : StateSpace ι ↦ bTerm m A v i) := by
  unfold bTerm
  have hmat_cont : Continuous (fun v : StateSpace ι ↦
      ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
        (v.1 - v.2.2.2)) i) := by
    simp only [mulVec, dotProduct, Matrix.transpose_apply]
    refine continuous_finset_sum' Finset.univ fun j _ ↦ ?_
    have hentry : Continuous (fun x : ι → ℝ ↦
        Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) x j i) :=
      (continuous_apply i).comp
        ((continuous_apply j).comp
          (Complementarity.continuous_tensorMulMat_right (Complementarity.partialSymmetrize A)))
    exact (hentry.comp continuous_fst).mul
      (((continuous_apply j).comp continuous_fst).sub
        ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).add
    (continuous_const.mul hmat_cont)

private lemma homotopyFun₁_eq_bTerm (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (v v₀ : StateSpace ι) (μ : ℝ) (i : ι) :
    homotopyFun₁ m A v v₀ μ i = (1 - μ) * (bTerm m A v i - v.2.2.1 i) + μ * (v.1 i - v₀.1 i) := by
  simp only [homotopyFun₁_apply, bTerm]
  ring

/-- Along any sequence in `homotopyZeroSet A q v₀`, boundedness of `x^k` implies boundedness
of `w^k`. -/
theorem bounded_w_of_bounded_x {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι}
    {s : ℕ → StateSpace ι × ℝ}
    (hs : ∀ k, s k ∈ homotopyZeroSet A q v₀)
    (hx : Bornology.IsBounded (Set.range fun k ↦ (s k).1.1)) :
    Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.1) := by
  have hF_compact : IsCompact ((fun x : ι → ℝ ↦ Complementarity.tensorMulVec A x + q) ''
      closure (Set.range fun k ↦ (s k).1.1)) :=
    hx.isCompact_closure.image
      ((Complementarity.continuous_tensorMulVec_right A).add continuous_const)
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp hF_compact.isBounded
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max C₁ 0 + ‖v₀.2.1‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  obtain ⟨_, ⟨hμ0, hμ1⟩, hzero⟩ := (mem_homotopyZeroSet A q v₀ (s k)).mp (hs k)
  have h4 := ((homotopyFun_eq_zero_iff m A q (s k).1 v₀ (s k).2).mp hzero).2.2.2
  have hw_eq : (s k).1.2.1 =
      (1 - (s k).2) • (Complementarity.tensorMulVec A (s k).1.1 + q) + (s k).2 • v₀.2.1 := by
    ext i
    have hi := congrFun h4 i
    simp only [homotopyFun₄_apply, Pi.zero_apply] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hFk_le : ‖Complementarity.tensorMulVec A (s k).1.1 + q‖ ≤ max C₁ 0 :=
    (hC₁ _ ⟨(s k).1.1, subset_closure ⟨k, rfl⟩, rfl⟩).trans (le_max_left _ _)
  rw [hw_eq]
  calc ‖(1 - (s k).2) • (Complementarity.tensorMulVec A (s k).1.1 + q) + (s k).2 • v₀.2.1‖
      ≤ ‖(1 - (s k).2) • (Complementarity.tensorMulVec A (s k).1.1 + q)‖ +
          ‖(s k).2 • v₀.2.1‖ := norm_add_le _ _
    _ = |1 - (s k).2| * ‖Complementarity.tensorMulVec A (s k).1.1 + q‖ +
          |(s k).2| * ‖v₀.2.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * max C₁ 0 + 1 * ‖v₀.2.1‖ := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (le_of_lt hμ0)]
        gcongr
        linarith
    _ = max C₁ 0 + ‖v₀.2.1‖ := by ring

/-- **Conditional boundedness of `z₁^k`**: for `v₀ ∈ interiorDomain ι`, if a sequence
`(v^k, μ^k)` in `homotopyZeroSet A q v₀` has bounded `x^k` and `z₂^k`, then `z₁^k` is also
bounded. -/
theorem bounded_z₁_of_bounded_x_z2 {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    {s : ℕ → StateSpace ι × ℝ}
    (hs : ∀ k, s k ∈ homotopyZeroSet A q v₀)
    (hx : Bornology.IsBounded (Set.range fun k ↦ (s k).1.1))
    (hz₂ : Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2)) :
    Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.1) := by
  by_contra hunb
  rw [isBounded_pi_iff, not_forall] at hunb
  obtain ⟨i, hi_unb⟩ := hunb
  have hw : Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.1) := bounded_w_of_bounded_x hs hx
  obtain ⟨φ, hφ_mono, hφ_top⟩ := exists_subseq_tendsto_atTop_of_pos_not_isBounded
    (fun k ↦ (mem_interiorDomain.mp ((mem_homotopyZeroSet A q v₀ (s k)).mp (hs k)).1).2.2.1 i)
    hi_unb
  let K : Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ) × ℝ) :=
    closure (Set.range fun k ↦ (s k).1.1) ×ˢ
      closure (Set.range fun k ↦ (s k).1.2.1) ×ˢ
      closure (Set.range fun k ↦ (s k).1.2.2.2) ×ˢ
      Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K :=
    hx.isCompact_closure.prod (hw.isCompact_closure.prod (hz₂.isCompact_closure.prod isCompact_Icc))
  let y : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × ℝ :=
    fun n ↦ ((s (φ n)).1.1, (s (φ n)).1.2.1, (s (φ n)).1.2.2.2, (s (φ n)).2)
  have hy_mem : ∀ n, y n ∈ K := fun n ↦
    ⟨subset_closure ⟨φ n, rfl⟩, subset_closure ⟨φ n, rfl⟩, subset_closure ⟨φ n, rfl⟩,
      Ioc_subset_Icc_self ((mem_homotopyZeroSet A q v₀ (s (φ n))).mp (hs (φ n))).2.1⟩
  obtain ⟨⟨xbar, wbar, z2bar, mubar⟩, hmubar_mem, ψ, hψ_mono, hy_lim⟩ :=
    hK_compact.tendsto_subseq hy_mem
  let idx : ℕ → ℕ := φ ∘ ψ
  have hx_lim : Tendsto (fun n ↦ (s (idx n)).1.1) atTop (𝓝 xbar) :=
    continuous_fst.continuousAt.tendsto.comp hy_lim
  have hw_lim : Tendsto (fun n ↦ (s (idx n)).1.2.1) atTop (𝓝 wbar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hy_lim
  have hz2_lim : Tendsto (fun n ↦ (s (idx n)).1.2.2.2) atTop (𝓝 z2bar) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hy_lim
  have hμ_lim : Tendsto (fun n ↦ (s (idx n)).2) atTop (𝓝 mubar) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hy_lim
  have hz1_top : Tendsto (fun n ↦ (s (idx n)).1.2.2.1 i) atTop atTop :=
    hφ_top.comp hψ_mono.tendsto_atTop
  have hmubar_Icc : mubar ∈ Set.Icc (0 : ℝ) 1 := hmubar_mem.2.2.2
  let vlim : StateSpace ι := (xbar, wbar, 0, z2bar)
  have hv_proj_lim : Tendsto (fun n ↦ ((s (idx n)).1.1, (s (idx n)).1.2.1, (0 : ι → ℝ),
      (s (idx n)).1.2.2.2)) atTop (𝓝 vlim) :=
    hx_lim.prodMk_nhds (hw_lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz2_lim))
  have hB_lim : Tendsto (fun n ↦ bTerm m A (s (idx n)).1 i) atTop (𝓝 (bTerm m A vlim i)) := by
    have heq : (fun n ↦ bTerm m A (s (idx n)).1 i) =
        fun n ↦ bTerm m A ((s (idx n)).1.1, (s (idx n)).1.2.1, (0 : ι → ℝ),
          (s (idx n)).1.2.2.2) i := funext fun _ ↦ rfl
    rw [heq]
    exact (continuous_bTerm m A i).continuousAt.tendsto.comp hv_proj_lim
  have heq1 : ∀ n,
      (1 - (s (idx n)).2) * (bTerm m A (s (idx n)).1 i - (s (idx n)).1.2.2.1 i) +
        (s (idx n)).2 * ((s (idx n)).1.1 i - v₀.1 i) = 0 := by
    intro n
    have h1 := ((homotopyFun_eq_zero_iff m A q (s (idx n)).1 v₀ (s (idx n)).2).mp
      ((mem_homotopyZeroSet A q v₀ (s (idx n))).mp (hs (idx n))).2.2).1
    have hi := congrFun h1 i
    rw [homotopyFun₁_eq_bTerm, Pi.zero_apply] at hi
    exact hi
  by_cases hmubar_lt : mubar < 1
  · have h1mubar_ne : 1 - mubar ≠ 0 := sub_ne_zero.mpr (ne_of_gt hmubar_lt)
    have hev_ne : ∀ᶠ n in atTop, 1 - (s (idx n)).2 ≠ 0 :=
      (tendsto_const_nhds.sub hμ_lim).eventually_ne h1mubar_ne
    have hz1_eq : ∀ᶠ n in atTop,
        (s (idx n)).1.2.2.1 i =
          bTerm m A (s (idx n)).1 i +
            ((s (idx n)).2 / (1 - (s (idx n)).2)) * ((s (idx n)).1.1 i - v₀.1 i) := by
      filter_upwards [hev_ne] with n hn
      have h0 := heq1 n
      field_simp [hn] at h0 ⊢
      linarith
    have hrhs_lim : Tendsto (fun n ↦
        bTerm m A (s (idx n)).1 i +
          ((s (idx n)).2 / (1 - (s (idx n)).2)) * ((s (idx n)).1.1 i - v₀.1 i))
        atTop (𝓝 (bTerm m A vlim i + (mubar / (1 - mubar)) * (xbar i - v₀.1 i))) :=
      hB_lim.add ((hμ_lim.div (tendsto_const_nhds.sub hμ_lim) h1mubar_ne).mul
        (((continuous_apply i).continuousAt.tendsto.comp hx_lim).sub tendsto_const_nhds))
    have hz1_conv : Tendsto (fun n ↦ (s (idx n)).1.2.2.1 i) atTop _ :=
      hrhs_lim.congr' (hz1_eq.mono fun _ h ↦ h.symm)
    exact not_tendsto_atTop_of_tendsto_nhds hz1_conv hz1_top
  · have hmubar_eq : mubar = 1 := le_antisymm hmubar_Icc.2 (not_lt.mp hmubar_lt)
    have hx_coord_zero : Tendsto (fun n ↦ (s (idx n)).1.1 i) atTop (𝓝 0) := by
      have hprod : ∀ n, (s (idx n)).1.2.2.1 i * (s (idx n)).1.1 i =
          (s (idx n)).2 * (v₀.2.2.1 i * v₀.1 i) := fun n ↦ by
        have h2 := ((homotopyFun_eq_zero_iff m A q (s (idx n)).1 v₀ (s (idx n)).2).mp
          ((mem_homotopyZeroSet A q v₀ (s (idx n))).mp (hs (idx n))).2.2).2.1
        have hi := congrFun h2 i
        simp only [homotopyFun₂_apply, Pi.zero_apply] at hi
        linarith
      have hx_eq : ∀ n, (s (idx n)).1.1 i =
          ((s (idx n)).2 * (v₀.2.2.1 i * v₀.1 i)) * ((s (idx n)).1.2.2.1 i)⁻¹ := fun n ↦ by
        have hz1_ne : (s (idx n)).1.2.2.1 i ≠ 0 :=
          ne_of_gt ((mem_interiorDomain.mp
            ((mem_homotopyZeroSet A q v₀ (s (idx n))).mp (hs (idx n))).1).2.2.1 i)
        calc (s (idx n)).1.1 i
            = ((s (idx n)).1.2.2.1 i * (s (idx n)).1.1 i) * ((s (idx n)).1.2.2.1 i)⁻¹ := by
                field_simp [hz1_ne]
          _ = ((s (idx n)).2 * (v₀.2.2.1 i * v₀.1 i)) * ((s (idx n)).1.2.2.1 i)⁻¹ := by
                rw [hprod n]
      have hinv_zero : Tendsto (fun n ↦ ((s (idx n)).1.2.2.1 i)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hz1_top
      have hmul : Tendsto (fun n ↦
          ((s (idx n)).2 * (v₀.2.2.1 i * v₀.1 i)) * ((s (idx n)).1.2.2.1 i)⁻¹)
          atTop (𝓝 ((1 * (v₀.2.2.1 i * v₀.1 i)) * 0)) :=
        ((hmubar_eq ▸ hμ_lim).mul tendsto_const_nhds).mul hinv_zero
      simpa [hx_eq] using hmul
    have hratio_zero : Tendsto (fun n ↦ (1 - (s (idx n)).2) / (s (idx n)).2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ 1 - (s (idx n)).2) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (hmubar_eq ▸ hμ_lim)
      have hdiv : Tendsto (fun n ↦ (1 - (s (idx n)).2) / (s (idx n)).2)
          atTop (𝓝 ((1 - 1) / 1)) :=
        h1.div (hmubar_eq ▸ hμ_lim) one_ne_zero
      simpa using hdiv
    have hle_step : ∀ n, v₀.1 i ≤
        (s (idx n)).1.1 i + ((1 - (s (idx n)).2) / (s (idx n)).2) * bTerm m A (s (idx n)).1 i := by
      intro n
      obtain ⟨hdom_n, ⟨hμ_pos, hμ_le1⟩, _⟩ :=
        (mem_homotopyZeroSet A q v₀ (s (idx n))).mp (hs (idx n))
      have hz1_pos : 0 < (s (idx n)).1.2.2.1 i := (mem_interiorDomain.mp hdom_n).2.2.1 i
      have hnonneg : 0 ≤ ((1 - (s (idx n)).2) / (s (idx n)).2) * (s (idx n)).1.2.2.1 i :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hμ_pos)) (le_of_lt hz1_pos)
      have h0 := heq1 n
      have hdiv : ((1 - (s (idx n)).2) / (s (idx n)).2) *
            (bTerm m A (s (idx n)).1 i - (s (idx n)).1.2.2.1 i) +
          ((s (idx n)).1.1 i - v₀.1 i) = 0 := by
        have hμ_ne : (s (idx n)).2 ≠ 0 := ne_of_gt hμ_pos
        calc ((1 - (s (idx n)).2) / (s (idx n)).2) *
              (bTerm m A (s (idx n)).1 i - (s (idx n)).1.2.2.1 i) +
              ((s (idx n)).1.1 i - v₀.1 i)
            = ((1 - (s (idx n)).2) * (bTerm m A (s (idx n)).1 i - (s (idx n)).1.2.2.1 i) +
                (s (idx n)).2 * ((s (idx n)).1.1 i - v₀.1 i)) / (s (idx n)).2 := by
                  field_simp [hμ_ne]
          _ = 0 := by rw [h0, zero_div]
      linarith
    have hrhs_zero : Tendsto (fun n ↦
        (s (idx n)).1.1 i + ((1 - (s (idx n)).2) / (s (idx n)).2) * bTerm m A (s (idx n)).1 i)
        atTop (𝓝 0) := by
      simpa using hx_coord_zero.add (hratio_zero.mul hB_lim)
    have hv0_le : v₀.1 i ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_zero
      (Eventually.of_forall hle_step)
    linarith [(mem_interiorDomain.mp hv₀).1 i]

/-- Full-state conditional boundedness: if `v₀ ∈ interiorDomain ι` and `x^k`, `z₂^k`
are bounded along `(v^k, μ^k) ∈ homotopyZeroSet A q v₀`, then the entire sequence `(v^k, μ^k)` is
bounded. -/
theorem bounded_of_bounded_x_z2 {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    {s : ℕ → StateSpace ι × ℝ}
    (hs : ∀ k, s k ∈ homotopyZeroSet A q v₀)
    (hx : Bornology.IsBounded (Set.range fun k ↦ (s k).1.1))
    (hz₂ : Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2)) :
    Bornology.IsBounded (Set.range s) := by
  have hw := bounded_w_of_bounded_x hs hx
  have hz₁ := bounded_z₁_of_bounded_x_z2 hv₀ hs hx hz₂
  have hμ : Bornology.IsBounded (Set.range fun k ↦ (s k).2) :=
    (Metric.isBounded_Ioc (0 : ℝ) 1).subset
      (by rintro _ ⟨k, rfl⟩; exact ((mem_homotopyZeroSet A q v₀ (s k)).mp (hs k)).2.1)
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
  obtain ⟨Cw, hCw⟩ := isBounded_iff_forall_norm_le.mp hw
  obtain ⟨Cz1, hCz1⟩ := isBounded_iff_forall_norm_le.mp hz₁
  obtain ⟨Cz2, hCz2⟩ := isBounded_iff_forall_norm_le.mp hz₂
  obtain ⟨Cμ, hCμ⟩ := isBounded_iff_forall_norm_le.mp hμ
  rw [isBounded_iff_forall_norm_le]
  let B : ℝ := max (max Cx (max Cw (max Cz1 Cz2))) Cμ
  refine ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 : ‖(s k).1.1‖ ≤ B := by
    dsimp [B]; exact le_max_of_le_left (le_max_of_le_left (hCx _ ⟨k, rfl⟩))
  have h2 : ‖(s k).1.2.1‖ ≤ B := by
    dsimp [B]; exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_left (hCw _ ⟨k, rfl⟩)))
  have h3 : ‖(s k).1.2.2.1‖ ≤ B := by
    dsimp [B]
    exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_left (hCz1 _ ⟨k, rfl⟩))))
  have h4 : ‖(s k).1.2.2.2‖ ≤ B := by
    dsimp [B]
    exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (hCz2 _ ⟨k, rfl⟩))))
  have h5 : ‖(s k).2‖ ≤ B := by
    dsimp [B]; exact le_max_of_le_right (hCμ _ ⟨k, rfl⟩)
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨⟨h1, h2, h3, h4⟩, h5⟩

end ConditionalBoundedness

/-! ### Part 2: Counterexample to Unguarded Global Boundedness (Theorem `\label{001}`) -/

section Counterexample

/-- Initial interior point `v^{(0)} = (1, 1, 1, 1)` on `Fin 1`. -/
def counterexampleV₀ : StateSpace (Fin 1) :=
  (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)

/-- Definitional expansion of `counterexampleV₀`. -/
theorem counterexampleV₀_def :
    counterexampleV₀ = (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1) := by
  rfl

/-- `counterexampleV₀` lies in `interiorDomain (Fin 1)`. -/
theorem counterexampleV₀_mem_interiorDomain :
    counterexampleV₀ ∈ interiorDomain (Fin 1) :=
  mem_interiorDomain.mpr
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩

/-- Explicit parameterization of the counterexample homotopy branch `(v(μ), μ)` for
`μ ∈ (1 / 2, 1]` starting at `(counterexampleV₀, 1)`. -/
noncomputable def counterexampleCurveFun (μ : ℝ) : StateSpace (Fin 1) × ℝ :=
  let b : ℝ := (1 - μ) * (2 * μ - 1) - μ
  let disc : ℝ := b ^ 2 + 4 * μ ^ 2 * (1 - μ)
  let x₀ : ℝ := (-b + Real.sqrt disc) / (2 * μ)
  let w₀ : ℝ := 2 * μ - 1
  let z1₀ : ℝ := μ / x₀
  let z2₀ : ℝ := μ / (2 * μ - 1) - (1 - μ) * x₀
  ((fun _ ↦ x₀, fun _ ↦ w₀, fun _ ↦ z1₀, fun _ ↦ z2₀), μ)

/-- Definitional expansion of `counterexampleCurveFun`. -/
theorem counterexampleCurveFun_def (μ : ℝ) :
    counterexampleCurveFun μ =
      let b : ℝ := (1 - μ) * (2 * μ - 1) - μ
      let disc : ℝ := b ^ 2 + 4 * μ ^ 2 * (1 - μ)
      let x₀ : ℝ := (-b + Real.sqrt disc) / (2 * μ)
      let w₀ : ℝ := 2 * μ - 1
      let z1₀ : ℝ := μ / x₀
      let z2₀ : ℝ := μ / (2 * μ - 1) - (1 - μ) * x₀
      ((fun _ ↦ x₀, fun _ ↦ w₀, fun _ ↦ z1₀, fun _ ↦ z2₀), μ) := by
  rfl

/-- At `μ = 1`, `counterexampleCurveFun 1` coincides with `(counterexampleV₀, 1)`. -/
theorem counterexampleCurveFun_one :
    counterexampleCurveFun 1 = (counterexampleV₀, (1 : ℝ)) := by
  dsimp [counterexampleCurveFun, counterexampleV₀]
  norm_num [Real.sqrt_one]

private lemma counterexampleCurveFun_props {μ : ℝ} (hμ : μ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    (counterexampleCurveFun μ).1 ∈ interiorDomain (Fin 1) ∧
      counterexampleCurveFun μ ∈
        homotopyZeroSet (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀ ∧
      μ / (2 * μ - 1) - 1 ≤ (counterexampleCurveFun μ).1.2.2.2 0 ∧
      0 < (counterexampleCurveFun μ).1.1 0 := by
  rcases hμ with ⟨hμ_half, hμ_one⟩
  have hμ_pos : 0 < μ := by linarith
  have hw_pos : 0 < 2 * μ - 1 := by linarith
  have h1μ_nonneg : 0 ≤ 1 - μ := by linarith
  let b : ℝ := (1 - μ) * (2 * μ - 1) - μ
  let disc : ℝ := b ^ 2 + 4 * μ ^ 2 * (1 - μ)
  have hdisc_ge_b2 : b ^ 2 ≤ disc := le_add_of_nonneg_right (by positivity)
  have hdisc_nonneg : 0 ≤ disc := (sq_nonneg b).trans hdisc_ge_b2
  let x₀ : ℝ := (-b + Real.sqrt disc) / (2 * μ)
  have hx₀_pos : 0 < x₀ := by
    have hb_le : b ≤ |b| := le_abs_self b
    by_cases hμ_lt : μ < 1
    · have hdisc_gt : b ^ 2 < disc := by
        dsimp [disc]
        have : 0 < 4 * μ ^ 2 * (1 - μ) := by positivity
        linarith
      have hsqrt_strict : |b| < Real.sqrt disc := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg b) hdisc_gt
      have h1 : b < Real.sqrt disc := lt_of_le_of_lt hb_le hsqrt_strict
      have hnum_pos : 0 < -b + Real.sqrt disc := by linarith
      dsimp [x₀]
      exact div_pos hnum_pos (by positivity)
    · have hμ_eq1 : μ = 1 := le_antisymm hμ_one (not_lt.mp hμ_lt)
      have hb_eq : b = -1 := by dsimp [b]; rw [hμ_eq1]; norm_num
      have hdisc_eq : disc = 1 := by dsimp [disc]; rw [hb_eq, hμ_eq1]; norm_num
      have hx₀_eq1 : x₀ = 1 := by
        dsimp [x₀]
        rw [hb_eq, hdisc_eq, Real.sqrt_one, hμ_eq1]
        norm_num
      linarith
  have hx₀_le_two : x₀ ≤ 2 := by
    have hb4μ_pos : 0 < b + 4 * μ := by dsimp [b]; nlinarith
    have hdiff : (b + 4 * μ) ^ 2 - disc = 4 * μ * (2 - μ) * (3 * μ - 1) := by
      dsimp [disc, b]
      ring
    have hsq_diff : disc ≤ (b + 4 * μ) ^ 2 := by
      have : 0 ≤ 4 * μ * (2 - μ) * (3 * μ - 1) := by nlinarith
      linarith
    have hsqrt_le : Real.sqrt disc ≤ b + 4 * μ := by
      rw [← Real.sqrt_sq (le_of_lt hb4μ_pos)]
      exact Real.sqrt_le_sqrt hsq_diff
    dsimp [x₀]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hquad : μ * x₀ ^ 2 + b * x₀ - μ * (1 - μ) = 0 := by
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hsqrt_sq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    dsimp [x₀]
    calc μ * ((-b + Real.sqrt disc) / (2 * μ)) ^ 2 + b * ((-b + Real.sqrt disc) / (2 * μ)) -
          μ * (1 - μ)
        = (Real.sqrt disc ^ 2 - b ^ 2 - 4 * μ ^ 2 * (1 - μ)) / (4 * μ) := by
            field_simp [hμ_ne]; ring
      _ = 0 := by rw [hsqrt_sq]; dsimp [disc]; ring
  let w₀ : ℝ := 2 * μ - 1
  let z1₀ : ℝ := μ / x₀
  let z2₀ : ℝ := μ / (2 * μ - 1) - (1 - μ) * x₀
  have hz1₀_pos : 0 < z1₀ := div_pos hμ_pos hx₀_pos
  have hz2₀_pos : 0 < z2₀ := by
    have hw_ne : 2 * μ - 1 ≠ 0 := ne_of_gt hw_pos
    have h1 : (1 - μ) * x₀ ≤ 2 * (1 - μ) := by nlinarith
    have h2 : 0 < μ / (2 * μ - 1) - 2 * (1 - μ) := by
      have hnum : 0 < μ - 2 * (1 - μ) * (2 * μ - 1) := by nlinarith [sq_nonneg (μ - 5 / 8)]
      have hdiv_eq :
          (μ - 2 * (1 - μ) * (2 * μ - 1)) / (2 * μ - 1) = μ / (2 * μ - 1) - 2 * (1 - μ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hw_ne]
      rw [← hdiv_eq]
      exact div_pos hnum hw_pos
    dsimp [z2₀]
    linarith
  let v : StateSpace (Fin 1) := (fun _ ↦ x₀, fun _ ↦ w₀, fun _ ↦ z1₀, fun _ ↦ z2₀)
  have hv_mem : v ∈ interiorDomain (Fin 1) :=
    mem_interiorDomain.mpr ⟨fun _ ↦ hx₀_pos, fun _ ↦ hw_pos, fun _ ↦ hz1₀_pos, fun _ ↦ hz2₀_pos⟩
  have hA_mat :
      Complementarity.tensorMulMat
        (Complementarity.partialSymmetrize (0 : (Fin 2 → Fin 1) → ℝ)) v.1 = 0 := by
    ext i j
    simp [Complementarity.tensorMulMat_apply]
  have hA_vec : Complementarity.tensorMulVec (0 : (Fin 2 → Fin 1) → ℝ) v.1 = 0 := by
    ext i
    simp [Complementarity.tensorMulVec_apply]
  have hzero :
      homotopyFun 2 (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) v counterexampleV₀ μ = 0 := by
    rw [homotopyFun_eq_zero_iff]
    have hx₀_ne : x₀ ≠ 0 := ne_of_gt hx₀_pos
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [homotopyFun₁_apply, hA_mat, Matrix.transpose_zero, Matrix.zero_mulVec,
        Pi.zero_apply, mul_zero, add_zero, v, counterexampleV₀]
      have hmul : ((1 - μ) * (w₀ - z1₀) + μ * (x₀ - 1)) * x₀ = 0 := by
        dsimp [w₀, z1₀]
        calc ((1 - μ) * (2 * μ - 1 - μ / x₀) + μ * (x₀ - 1)) * x₀
            = μ * x₀ ^ 2 + b * x₀ - μ * (1 - μ) := by
                dsimp [b]; field_simp [hx₀_ne]; ring
          _ = 0 := hquad
      exact (mul_eq_zero.mp hmul).resolve_right hx₀_ne
    · simp only [homotopyFun₂_apply, Pi.zero_apply, v, counterexampleV₀, z1₀]
      field_simp [hx₀_ne]
      ring
    · simp only [homotopyFun₃_apply, Pi.zero_apply, v, counterexampleV₀, w₀, z2₀]
      have hw_ne : 2 * μ - 1 ≠ 0 := ne_of_gt hw_pos
      calc (μ / (2 * μ - 1) - (1 - μ) * x₀) * (2 * μ - 1) - μ * (1 * 1) +
            (1 - μ) * (x₀ * (2 * μ - 1))
          = (μ / (2 * μ - 1)) * (2 * μ - 1) - μ := by ring
        _ = μ - μ := by rw [div_mul_cancel₀ _ hw_ne]
        _ = 0 := sub_self μ
    · simp only [homotopyFun₄_apply, hA_vec, Pi.zero_apply, zero_add, v, counterexampleV₀, w₀]
      ring
  have hz2_ge : μ / (2 * μ - 1) - 1 ≤ v.2.2.2 0 := by
    dsimp [v, z2₀]
    have : (1 - μ) * x₀ ≤ 1 := by nlinarith
    linarith
  exact ⟨hv_mem,
    (mem_homotopyZeroSet (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀ (v, μ)).mpr
      ⟨hv_mem, ⟨hμ_pos, hμ_one⟩, hzero⟩,
    hz2_ge, hx₀_pos⟩

/-- For every `μ ∈ (1 / 2, 1]`, there exists `v ∈ interiorDomain (Fin 1)` such that
`(v, μ) ∈ homotopyZeroSet 0 (fun _ ↦ -1) counterexampleV₀` and `z₂ 0 ≥ μ / (2 * μ - 1) - 1`. -/
theorem exists_mem_homotopyZeroSet_counterexample :
    ∀ μ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      ∃ v ∈ interiorDomain (Fin 1),
        (v, μ) ∈ homotopyZeroSet (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀ ∧
          μ / (2 * μ - 1) - 1 ≤ v.2.2.2 0 := by
  intro μ hμ
  rcases counterexampleCurveFun_props hμ with ⟨hv_mem, hv_zero, hz2_ge, _⟩
  exact ⟨(counterexampleCurveFun μ).1, hv_mem, hv_zero, hz2_ge⟩

/-- `counterexampleCurveFun` is continuous on `Set.Ioc (1 / 2) 1`. -/
theorem continuousOn_counterexampleCurveFun :
    ContinuousOn counterexampleCurveFun (Set.Ioc (1 / 2 : ℝ) 1) := by
  let b : ℝ → ℝ := fun μ ↦ (1 - μ) * (2 * μ - 1) - μ
  let disc : ℝ → ℝ := fun μ ↦ b μ ^ 2 + 4 * μ ^ 2 * (1 - μ)
  let x₀ : ℝ → ℝ := fun μ ↦ (-b μ + Real.sqrt (disc μ)) / (2 * μ)
  let w₀ : ℝ → ℝ := fun μ ↦ 2 * μ - 1
  let z1₀ : ℝ → ℝ := fun μ ↦ μ / x₀ μ
  let z2₀ : ℝ → ℝ := fun μ ↦ μ / (2 * μ - 1) - (1 - μ) * x₀ μ
  have hb_cont : Continuous b :=
    ((continuous_const.sub continuous_id).mul
      ((continuous_const.mul continuous_id).sub continuous_const)).sub continuous_id
  have hdisc_cont : Continuous disc :=
    (hb_cont.pow 2).add
      (((continuous_const.mul (continuous_id.pow 2)).mul (continuous_const.sub continuous_id)))
  have hx₀_cont : ContinuousOn x₀ (Set.Ioc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.div
      (hb_cont.neg.continuousOn.add hdisc_cont.sqrt.continuousOn)
      (continuous_const.mul continuous_id).continuousOn ?_
    intro μ hμ
    linarith [hμ.1]
  have hw₀_cont : ContinuousOn w₀ (Set.Ioc (1 / 2 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
  have hz1₀_cont : ContinuousOn z1₀ (Set.Ioc (1 / 2 : ℝ) 1) := by
    refine continuous_id.continuousOn.div hx₀_cont ?_
    intro μ hμ
    exact ne_of_gt (counterexampleCurveFun_props hμ).2.2.2
  have hz2₀_cont : ContinuousOn z2₀ (Set.Ioc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.sub (continuous_id.continuousOn.div hw₀_cont ?_)
      ((continuous_const.sub continuous_id).continuousOn.mul hx₀_cont)
    intro μ hμ
    linarith [hμ.1]
  have hpi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioc (1 / 2 : ℝ) 1) →
      ContinuousOn (fun μ ↦ fun _ : Fin 1 ↦ f μ) (Set.Ioc (1 / 2 : ℝ) 1) := fun hf ↦
    continuousOn_pi.mpr fun _ ↦ hf
  exact ((hpi hx₀_cont).prodMk ((hpi hw₀_cont).prodMk
    ((hpi hz1₀_cont).prodMk (hpi hz2₀_cont)))).prodMk continuous_id.continuousOn

/-- Every point `counterexampleCurveFun μ` for `μ ∈ (1 / 2, 1]` lies on the connected homotopy
curve `homotopyCurve 0 (fun _ ↦ -1) counterexampleV₀` starting at `(counterexampleV₀, 1)`. -/
theorem counterexampleCurveFun_mem_homotopyCurve :
    ∀ μ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      counterexampleCurveFun μ ∈
        homotopyCurve (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀ := by
  have hsub_zero : counterexampleCurveFun '' Set.Ioc (1 / 2 : ℝ) 1 ⊆
      homotopyZeroSet (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀ := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact (counterexampleCurveFun_props hμ).2.1
  have hconn_Ioc : IsConnected (Set.Ioc (1 / 2 : ℝ) 1) :=
    (convex_Ioc (1 / 2 : ℝ) 1).isConnected ⟨1, by norm_num, le_rfl⟩
  have hconn : IsConnected (counterexampleCurveFun '' Set.Ioc (1 / 2 : ℝ) 1) :=
    hconn_Ioc.image counterexampleCurveFun continuousOn_counterexampleCurveFun
  have hsub_curve : counterexampleCurveFun '' Set.Ioc (1 / 2 : ℝ) 1 ⊆
      homotopyCurve (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀ :=
    hconn.isPreconnected.subset_connectedComponentIn
      ⟨1, ⟨by norm_num, le_rfl⟩, counterexampleCurveFun_one⟩ hsub_zero
  intro μ hμ
  exact hsub_curve ⟨μ, hμ, rfl⟩

/-- **Regularity holds in the global-boundedness counterexample**: `0` is a regular value of
`p ↦ homotopyFun 2 0 (fun _ ↦ -1) p.1.1 counterexampleV₀ p.1.2` on the open ambient domain
`interiorDomain (Fin 1) ×ˢ Set.Ioo (0 : ℝ) 2`. -/
theorem isRegularValue_homotopyFun_counterexample :
    TauCeti.IsRegularValue 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
      (fun p : (⟨interiorDomain (Fin 1) ×ˢ Set.Ioo (0 : ℝ) 2,
          isOpen_interiorDomain.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (StateSpace (Fin 1) × ℝ)) ↦
        homotopyFun 2 (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) p.1.1 counterexampleV₀ p.1.2)
      0 := by
  rw [TauCeti.isRegularValue_iff]
  rintro ⟨⟨v, μ⟩, hv_int, hμ_Ioo⟩ hzero
  change homotopyFun 2 (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) v counterexampleV₀ μ = 0 at hzero
  let H₀ : StateSpace (Fin 1) × ℝ → StateSpace (Fin 1) :=
    fun p ↦ homotopyFun 2 (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) p.1 counterexampleV₀ p.2
  let ι_v : StateSpace (Fin 1) → StateSpace (Fin 1) × ℝ := fun u ↦ (u, μ)
  let x : ℝ := v.1 0
  let w : ℝ := v.2.1 0
  let z₁ : ℝ := v.2.2.1 0
  let z₂ : ℝ := v.2.2.2 0
  rcases mem_interiorDomain.mp hv_int with ⟨hx_all, hw_all, hz₁_all, _⟩
  have hx_pos : 0 < x := hx_all 0
  have hw_pos : 0 < w := hw_all 0
  have hμ_pos : 0 < μ := hμ_Ioo.1
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hA_mat_zero : ∀ u : StateSpace (Fin 1),
      Complementarity.tensorMulMat
        (Complementarity.partialSymmetrize (0 : (Fin 2 → Fin 1) → ℝ)) u.1 = 0 := by
    intro u; ext i j; simp [Complementarity.tensorMulMat_apply]
  have hA_vec_zero : ∀ u : StateSpace (Fin 1),
      Complementarity.tensorMulVec (0 : (Fin 2 → Fin 1) → ℝ) u.1 = 0 := by
    intro u; ext i; simp [Complementarity.tensorMulVec_apply]
  have hcomp_eq : ∀ u : StateSpace (Fin 1),
      H₀ (ι_v u) =
        (fun i ↦ (1 - μ) * (u.2.1 i - u.2.2.1 i) + μ * (u.1 i - 1),
          fun i ↦ u.2.2.1 i * u.1 i - μ,
          fun i ↦ u.2.2.2 i * u.2.1 i - μ + (1 - μ) * (u.1 i * u.2.1 i),
          fun i ↦ u.2.1 i - (1 - μ) * (-1) - μ) := by
    intro u
    rw [show H₀ (ι_v u) = homotopyFun 2 0 (fun _ ↦ -1) u counterexampleV₀ μ from rfl,
      homotopyFun_def]
    refine Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    · simp [homotopyFun₁_apply, hA_mat_zero, counterexampleV₀]
    · simp [homotopyFun₂_apply, counterexampleV₀]
    · simp [homotopyFun₃_apply, counterexampleV₀]
    · simp [homotopyFun₄_apply, hA_vec_zero, counterexampleV₀]
  have hzero_coords :
      ((1 - μ) * (w - z₁) + μ * (x - 1) = 0) ∧
        (z₁ * x - μ = 0) ∧
        (w - (1 - μ) * (-1) - μ = 0) := by
    have h0 := homotopyFun_eq_zero_iff 2 (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) v
      counterexampleV₀ μ |>.mp hzero
    refine ⟨?_, ?_, ?_⟩
    · have hc := congrFun h0.1 0
      simpa [homotopyFun₁_apply, hA_mat_zero, counterexampleV₀, x, w, z₁] using hc
    · have hc := congrFun h0.2.1 0
      simpa [homotopyFun₂_apply, counterexampleV₀, x, z₁] using hc
    · have hc := congrFun h0.2.2.2 0
      simpa [homotopyFun₄_apply, hA_vec_zero, counterexampleV₀, w] using hc
  let den : ℝ := μ * x + (1 - μ) * z₁
  have hden_ne : den ≠ 0 := by
    intro hden0
    rcases hzero_coords with ⟨h1, h2, h4⟩
    have hz1x_eq : z₁ * x = μ := by linarith
    have hw_eq : w = 2 * μ - 1 := by linarith
    have hden_mul : μ * (x ^ 2 + (1 - μ)) = 0 := by
      have hid : μ * (x ^ 2 + (1 - μ)) = den * x - (1 - μ) * (z₁ * x - μ) := by
        dsimp [den]; ring
      rw [hid, hden0, h2]
      ring
    have hx2_eq : 1 - μ = -x ^ 2 := by
      have hfac := (mul_eq_zero.mp hden_mul).resolve_left (ne_of_gt hμ_pos)
      linarith
    have hμ_eq : μ = 1 + x ^ 2 := by linarith
    have hxw_prod : x * ((1 - μ) * (w - z₁) + μ * (x - 1)) =
        -x * (x ^ 4 + (x ^ 2 - x) ^ 2 + (x - 1) ^ 2) := by
      have hsub1 : x * ((1 - μ) * (w - z₁) + μ * (x - 1)) =
          (1 - μ) * w * x - (1 - μ) * (z₁ * x) + μ * x * (x - 1) := by ring
      rw [hsub1, hw_eq, hz1x_eq, hx2_eq, hμ_eq]
      ring
    have hpos_sum : 0 < x ^ 4 + (x ^ 2 - x) ^ 2 + (x - 1) ^ 2 := by
      have hx4 : 0 < x ^ 4 := pow_pos hx_pos 4
      linarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
    have hneg : x * ((1 - μ) * (w - z₁) + μ * (x - 1)) < 0 := by
      rw [hxw_prod]
      nlinarith
    rw [h1, mul_zero] at hneg
    exact lt_irrefl (0 : ℝ) hneg
  let cX (i : Fin 1) : StateSpace (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)))
  let cW (i : Fin 1) : StateSpace (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))
  let cZ₁ (i : Fin 1) : StateSpace (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)))))
  let cZ₂ (i : Fin 1) : StateSpace (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)))))
  let D : StateSpace (Fin 1) →L[ℝ] StateSpace (Fin 1) :=
    (ContinuousLinearMap.pi fun i ↦ μ • cX i + (1 - μ) • (cW i - cZ₁ i)).prod
      ((ContinuousLinearMap.pi fun i ↦ v.2.2.1 i • cX i + v.1 i • cZ₁ i).prod
        ((ContinuousLinearMap.pi fun i ↦
            ((1 - μ) * v.2.1 i) • cX i +
              (v.2.2.2 i + (1 - μ) * v.1 i) • cW i + v.2.1 i • cZ₂ i).prod
          (ContinuousLinearMap.pi fun i ↦ cW i)))
  have hD_fderiv : HasFDerivAt (H₀ ∘ ι_v) D v := by
    have h1 : HasFDerivAt (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).1)
        (ContinuousLinearMap.pi fun i ↦ μ • cX i + (1 - μ) • (cW i - cZ₁ i)) v := by
      change HasFDerivAt (fun u i ↦ (H₀ (ι_v u)).1 i) _ v
      rw [hasFDerivAt_pi]
      intro i
      have heq : (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).1 i) =
          fun u ↦ (1 - μ) * (cW i u - cZ₁ i u) + μ * (cX i u - 1) := by
        ext u; rw [hcomp_eq u]; rfl
      rw [heq]
      convert (((cW i).hasFDerivAt.sub (cZ₁ i).hasFDerivAt).const_mul (1 - μ)).add
        (((cX i).hasFDerivAt.sub_const 1).const_mul μ) using 1
      refine ContinuousLinearMap.ext fun du ↦ ?_
      simp [cX, cW, cZ₁]; ring
    have h2 : HasFDerivAt (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).2.1)
        (ContinuousLinearMap.pi fun i ↦ v.2.2.1 i • cX i + v.1 i • cZ₁ i) v := by
      change HasFDerivAt (fun u i ↦ (H₀ (ι_v u)).2.1 i) _ v
      rw [hasFDerivAt_pi]
      intro i
      have heq : (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).2.1 i) =
          fun u ↦ cZ₁ i u * cX i u - μ := by
        ext u; rw [hcomp_eq u]; rfl
      rw [heq]
      convert ((cZ₁ i).hasFDerivAt.mul (cX i).hasFDerivAt).sub_const μ using 1
      refine ContinuousLinearMap.ext fun du ↦ ?_
      simp [cX, cZ₁]
    have h3 : HasFDerivAt (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).2.2.1)
        (ContinuousLinearMap.pi fun i ↦
          ((1 - μ) * v.2.1 i) • cX i +
            (v.2.2.2 i + (1 - μ) * v.1 i) • cW i + v.2.1 i • cZ₂ i) v := by
      change HasFDerivAt (fun u i ↦ (H₀ (ι_v u)).2.2.1 i) _ v
      rw [hasFDerivAt_pi]
      intro i
      have heq : (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).2.2.1 i) =
          fun u ↦ cZ₂ i u * cW i u - μ + (1 - μ) * (cX i u * cW i u) := by
        ext u; rw [hcomp_eq u]; rfl
      rw [heq]
      convert (((cZ₂ i).hasFDerivAt.mul (cW i).hasFDerivAt).sub_const μ).add
        (((cX i).hasFDerivAt.mul (cW i).hasFDerivAt).const_mul (1 - μ)) using 1
      refine ContinuousLinearMap.ext fun du ↦ ?_
      simp [cX, cW, cZ₂]; ring
    have h4 : HasFDerivAt (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).2.2.2)
        (ContinuousLinearMap.pi fun i ↦ cW i) v := by
      change HasFDerivAt (fun u i ↦ (H₀ (ι_v u)).2.2.2 i) _ v
      rw [hasFDerivAt_pi]
      intro i
      have heq : (fun u : StateSpace (Fin 1) ↦ (H₀ (ι_v u)).2.2.2 i) =
          fun u ↦ cW i u - (1 - μ) * (-1) - μ := by
        ext u; rw [hcomp_eq u]; rfl
      rw [heq]
      exact (((cW i).hasFDerivAt.sub_const ((1 - μ) * (-1))).sub_const μ)
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  have hD_surj : Function.Surjective D := by
    intro y
    let y₁ : ℝ := y.1 0
    let y₂ : ℝ := y.2.1 0
    let y₃ : ℝ := y.2.2.1 0
    let y₄ : ℝ := y.2.2.2 0
    let dw₀ : ℝ := y₄
    let dx₀ : ℝ := (x * (y₁ - (1 - μ) * y₄) + (1 - μ) * y₂) / den
    let dz₁₀ : ℝ := (μ * y₂ - z₁ * (y₁ - (1 - μ) * y₄)) / den
    let dz₂₀ : ℝ := (y₃ - (1 - μ) * w * dx₀ - (z₂ + (1 - μ) * x) * dw₀) / w
    let du : StateSpace (Fin 1) := (fun _ ↦ dx₀, fun _ ↦ dw₀, fun _ ↦ dz₁₀, fun _ ↦ dz₂₀)
    refine ⟨du, ?_⟩
    refine Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))) <;>
      fin_cases i
    · change μ * dx₀ + (1 - μ) * (dw₀ - dz₁₀) = y₁
      dsimp [dx₀, dz₁₀, dw₀]
      field_simp [hden_ne]
      dsimp [den]
      ring
    · change z₁ * dx₀ + x * dz₁₀ = y₂
      dsimp [dx₀, dz₁₀]
      field_simp [hden_ne]
      dsimp [den]
      ring
    · change (1 - μ) * w * dx₀ + (z₂ + (1 - μ) * x) * dw₀ + w * dz₂₀ = y₃
      dsimp [dz₂₀]
      field_simp [hw_ne]
      ring
    · rfl
  have hcomp_reg : TauCeti.IsRegularPoint 𝓘(ℝ, StateSpace (Fin 1)) 𝓘(ℝ, StateSpace (Fin 1))
      (H₀ ∘ ι_v) v := by
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv, hD_fderiv.fderiv]
    exact hD_surj
  have hH_cd : ContDiff ℝ ∞ H₀ :=
    (contDiff_homotopyFun 2 (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1)).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hι_cd : ContDiff ℝ ∞ ι_v := contDiff_id.prodMk contDiff_const
  have hH_reg : TauCeti.IsRegularPoint 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
      H₀ (v, μ) := by
    rw [TauCeti.isRegularPoint_iff] at hcomp_reg ⊢
    rw [mfderiv_comp v (hH_cd.contMDiff.mdifferentiable (by simp) _)
        (hι_cd.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.coe_comp] at hcomp_reg
    exact hcomp_reg.of_comp
  let pt : (⟨interiorDomain (Fin 1) ×ˢ Set.Ioo (0 : ℝ) 2,
      isOpen_interiorDomain.prod isOpen_Ioo⟩ :
    TopologicalSpace.Opens (StateSpace (Fin 1) × ℝ)) :=
    ⟨(v, μ), hv_int, hμ_Ioo⟩
  change TauCeti.IsRegularPoint 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
    (H₀ ∘ Subtype.val) pt
  exact hH_reg.comp (g := Subtype.val) (TauCeti.isRegularPoint_subtype_val pt)

/-- The connected homotopy curve `homotopyCurve 0 (fun _ ↦ -1) counterexampleV₀` is unbounded
despite `0` being a regular value (`isRegularValue_homotopyFun_counterexample`), proving that
global boundedness fails without coercivity (`IsR0Tensor`) and slack-boundedness hypotheses. -/
theorem not_isBounded_homotopyCurve_counterexample :
    ¬ Bornology.IsBounded
      (homotopyCurve (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀) := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  let μ : ℝ := 1 / 2 + 1 / (4 * (|R| + 2))
  have hR_pos : 0 < |R| + 2 := by linarith [abs_nonneg R]
  have h4pos : 0 < 4 * (|R| + 2) := by linarith
  have hμ_mem : μ ∈ Set.Ioc (1 / 2 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [μ]; exact lt_add_of_pos_right _ (div_pos one_pos h4pos)
    · dsimp [μ]
      have : 1 / (4 * (|R| + 2)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h4pos (by norm_num)]
        linarith [abs_nonneg R]
      linarith
  have hv_curve : counterexampleCurveFun μ ∈
      homotopyCurve (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀ :=
    counterexampleCurveFun_mem_homotopyCurve μ hμ_mem
  have hv_z2 : μ / (2 * μ - 1) - 1 ≤ (counterexampleCurveFun μ).1.2.2.2 0 :=
    (counterexampleCurveFun_props hμ_mem).2.2.1
  have hv_norm : ‖counterexampleCurveFun μ‖ ≤ R := hR _ hv_curve
  have hz2_le_R : (counterexampleCurveFun μ).1.2.2.2 0 ≤ R := by
    have hcoord : |(counterexampleCurveFun μ).1.2.2.2 0| ≤ ‖counterexampleCurveFun μ‖ := by
      have h1 : |(counterexampleCurveFun μ).1.2.2.2 0| ≤ ‖(counterexampleCurveFun μ).1.2.2.2‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (counterexampleCurveFun μ).1.2.2.2 0
      have h2 : ‖(counterexampleCurveFun μ).1.2.2.2‖ ≤ ‖(counterexampleCurveFun μ).1‖ := by
        simp [Prod.norm_def]
      have h3 : ‖(counterexampleCurveFun μ).1‖ ≤ ‖counterexampleCurveFun μ‖ := le_max_left _ _
      linarith
    exact (le_abs_self _).trans (hcoord.trans hv_norm)
  have h2μ1 : 2 * μ - 1 = 1 / (2 * (|R| + 2)) := by
    dsimp [μ]
    field_simp
    ring
  have hbig : R < μ / (2 * μ - 1) - 1 := by
    have hdiv : μ / (2 * μ - 1) = μ * (2 * (|R| + 2)) := by
      rw [h2μ1, div_div_eq_mul_div, div_one]
    have hμ_gt : (1 / 2 : ℝ) < μ := hμ_mem.1
    have hmul_gt : |R| + 2 < μ * (2 * (|R| + 2)) := by nlinarith
    have hR_le : R ≤ |R| := le_abs_self R
    linarith
  linarith

/-- The zero locus `homotopyZeroSet 0 (fun _ ↦ -1) counterexampleV₀` is unbounded despite `0`
being a regular value, showing that global boundedness fails without coercivity (`IsR0Tensor`)
and slack-boundedness hypotheses. -/
theorem not_isBounded_homotopyZeroSet_counterexample :
    ¬ Bornology.IsBounded
      (homotopyZeroSet (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀) :=
  fun hb ↦ not_isBounded_homotopyCurve_counterexample
    (hb.subset (homotopyCurve_subset_homotopyZeroSet _ _ _))

/-- Constant-sequence refutation of the existential boundedness premise: the constant sequence
`fun _ ↦ (counterexampleV₀, 1)` lies in `homotopyCurve 0 (fun _ ↦ -1) counterexampleV₀` and has
bounded `x` and `z₂` blocks while `0` is a regular value and `homotopyCurve` is unbounded. -/
theorem exists_bounded_x_z2_seq_not_isBounded_homotopyCurve_counterexample :
    ∃ s : ℕ → StateSpace (Fin 1) × ℝ,
      (∀ k, s k ∈ homotopyCurve (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀) ∧
        Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) ∧
        Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2) ∧
        TauCeti.IsRegularValue 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
          (fun p : (⟨interiorDomain (Fin 1) ×ˢ Set.Ioo (0 : ℝ) 2,
              isOpen_interiorDomain.prod isOpen_Ioo⟩ :
            TopologicalSpace.Opens (StateSpace (Fin 1) × ℝ)) ↦
            homotopyFun 2 (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) p.1.1 counterexampleV₀ p.1.2)
          0 ∧
        ¬ Bornology.IsBounded
          (homotopyCurve (0 : (Fin 2 → Fin 1) → ℝ) (fun _ ↦ -1) counterexampleV₀) := by
  refine ⟨fun _ ↦ (counterexampleV₀, (1 : ℝ)), fun _ ↦ ?_, ?_, ?_,
    isRegularValue_homotopyFun_counterexample, not_isBounded_homotopyCurve_counterexample⟩
  · simpa [counterexampleCurveFun_one] using
      counterexampleCurveFun_mem_homotopyCurve 1 ⟨by norm_num, le_rfl⟩
  · rw [isBounded_iff_forall_norm_le]
    exact ⟨‖counterexampleV₀.1‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  · rw [isBounded_iff_forall_norm_le]
    exact ⟨‖counterexampleV₀.2.2.2‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

end Counterexample

end Papers.arxiv_2205_02042
