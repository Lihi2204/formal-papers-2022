module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_07044.Defs
public import Papers.arxiv_2207_07044.FixedNodeAndMixing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Gillespie's Algorithm, Fact 1, and Lemma 4 (Average Number of Flips)

Formalizes Section 2.2 (`main.tex` L589–711) of Bravyi, Carleo, Gosset, and Liu
(`arXiv:2207.07044`):

1. **Algorithm 1 (Gillespie's algorithm) & Fact 1 (`main.tex` L601–659)**: exact $k$-flip
   Dyson-series transition matrices `gillespieFlipMatrix G k t`, verified equivalent to the
   uniform-on-$(0,1]$ holding time $\Delta \tau = \log(1/u) / |G_{xx}|$ and jump transition
   $G_{yx} / |G_{xx}|$, summing to $e^{t G}$ (`fact_gillespie_output`) and obeying Kolmogorov's
   forward differential equation $P'(t) = P(t) G$.
2. **Lemma 4 (Average number of flips, `flips`, `main.tex` L669–711)**:
   $\sum_{x} \pi(x) \mathbb{E}[m(x, t)] = -t \langle \psi | F_{\mathsf{od}} | \psi \rangle$.
-/

public section

namespace Papers.arxiv_2207_07044

open scoped Matrix.Norms.L2Operator BigOperators Matrix
open Filter Topology

private theorem continuous_sum_finset {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t : ℝ ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun t : ℝ ↦ ∑ i ∈ s, f i t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private theorem tendsto_sum_finset {α β : Type*} {l : Filter β}
    (s : Finset α) {f : α → β → ℝ} {L : α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun b : β ↦ ∑ i ∈ s, f i b) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (tendsto_const_nhds : Tendsto (fun _ : β ↦ (0 : ℝ)) l (𝓝 0))
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun b : β ↦ ∑ i ∈ insert a s, f i b) =
        fun b : β ↦ f a b + ∑ i ∈ s, f i b := by
      ext b; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact hfa.add hfs

private theorem intervalIntegral_sum_finset {α : Type*} (s : Finset α)
    {a b : ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) MeasureTheory.volume a b :=
      hf x (Finset.mem_insert_self x s)
    have hfs : IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) MeasureTheory.volume a b := by
      clear ih hfx
      induction s using Finset.induction_on with
      | empty =>
        simp
      | @insert y s' hy ih' =>
        have hfy : IntervalIntegrable (f y) MeasureTheory.volume a b :=
          hf y (Finset.mem_insert_of_mem (Finset.mem_insert_self y s'))
        have hfs' : IntervalIntegrable (fun u ↦ ∑ i ∈ s', f i u) MeasureTheory.volume a b :=
          ih' (fun h ↦ hx (Finset.mem_insert_of_mem h))
            (fun i hi ↦ hf i (by
              rcases Finset.mem_insert.mp hi with rfl | hi'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi')))
        have heq : (fun u ↦ ∑ i ∈ insert y s', f i u) =
            fun u ↦ f y u + ∑ i ∈ s', f i u := by
          ext u; exact Finset.sum_insert hy
        rw [heq]
        exact hfy.add hfs'
    have heq : (fun u ↦ ∑ i ∈ insert x s, f i u) =
        fun u ↦ f x u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert hx
    rw [heq, intervalIntegral.integral_add hfx hfs, Finset.sum_insert hx,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Exact Gillespie $k$-Flip Transition Law and Uniform-Holding-Time Equivalence -/

section GillespieCore

variable {ι : Type*}

/-- Off-diagonal part $G_{\mathsf{od}}$ of a generator matrix $G$. -/
def genOffDiag [DecidableEq ι] (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦ if x = y then 0 else G x y

/-- Diagonal part $D_G$ of a generator matrix $G$. -/
def genDiag [DecidableEq ι] (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun x ↦ G x x

/-- Exit rate $|G_{xx}| = -G_{xx}$ out of state `x`. -/
def exitRate (G : Matrix ι ι ℝ) (x : ι) : ℝ :=
  -G x x

theorem genOffDiag_apply [DecidableEq ι] (G : Matrix ι ι ℝ) (x y : ι) :
    genOffDiag G x y = if x = y then 0 else G x y := by
  simp [genOffDiag]

theorem genDiag_add_genOffDiag [DecidableEq ι] (G : Matrix ι ι ℝ) :
    genDiag G + genOffDiag G = G := by
  ext x y
  by_cases h : x = y
  · subst h; simp [genDiag, genOffDiag]
  · simp [genDiag, genOffDiag, h]

theorem genOffDiag_nonneg [DecidableEq ι] {G : Matrix ι ι ℝ} (hM : G.IsMetzler) (x y : ι) :
    0 ≤ genOffDiag G x y := by
  rw [genOffDiag_apply]
  by_cases h : x = y
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact hM x y h

theorem sum_col_genOffDiag [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (x : ι) :
    ∑ y : ι, genOffDiag G y x = exitRate G x := by
  have h1 := hcol x
  rw [← Finset.add_sum_erase Finset.univ (fun y ↦ G y x) (Finset.mem_univ x)] at h1
  rw [← Finset.add_sum_erase Finset.univ (fun y ↦ genOffDiag G y x) (Finset.mem_univ x),
    genOffDiag_apply]
  simp only [↓reduceIte, zero_add]
  have hrest : ∑ y ∈ Finset.univ.erase x, genOffDiag G y x =
      ∑ y ∈ Finset.univ.erase x, G y x := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [genOffDiag_apply, ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hy).1 h).elim]
  rw [hrest, exitRate]
  linarith

/-- Total exit-rate upper bound $\Lambda(G) = \sum_x |G_{xx}|$. -/
def totalExitRate [Fintype ι] (G : Matrix ι ι ℝ) : ℝ :=
  ∑ x : ι, exitRate G x

theorem exitRate_nonneg [Fintype ι] {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (x : ι) :
    0 ≤ exitRate G x := by
  classical
  rw [← sum_col_genOffDiag hcol x]
  exact Finset.sum_nonneg fun y _ ↦ genOffDiag_nonneg hM y x

theorem exitRate_le_totalExitRate [Fintype ι] {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (x : ι) :
    exitRate G x ≤ totalExitRate G :=
  Finset.single_le_sum (fun z _ ↦ exitRate_nonneg hM hcol z) (Finset.mem_univ x)

theorem totalExitRate_nonneg [Fintype ι] {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) :
    0 ≤ totalExitRate G :=
  Finset.sum_nonneg fun z _ ↦ exitRate_nonneg hM hcol z

/-- Direct integral identity connecting Algorithm 1 line 5 ($\Delta\tau = \log(1/u) / r$
for $u \sim \mathrm{Unif}(0, 1]$) to the exponential holding-time kernel in `gillespieFlipMatrix`:
$$\int_{e^{-r t}}^{1} h\!\left(t - \frac{\log(1/v)}{r}\right)\, dv =
  \int_0^t h(u) \cdot r e^{-r (t - u)}\, du.$$ -/
theorem uniform_holding_time_integral {r t : ℝ} (hr : 0 < r)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ v in Real.exp (-(r * t))..(1 : ℝ), h (t - Real.log (1 / v) / r) =
      ∫ u in (0 : ℝ)..t, h u * (r * Real.exp (-(r * (t - u)))) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(r * (t - u)))
  let g' : ℝ → ℝ := fun u ↦ r * Real.exp (-(r * (t - u)))
  have hg_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (g' u) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ ↦ -(r * (t - s))) r u := by
      have hlin : (fun s : ℝ ↦ -(r * (t - s))) = fun s ↦ r * s + (-(r * t)) := by
        ext s; ring
      rw [hlin]
      simpa using ((hasDerivAt_id u).const_mul r).add_const (-(r * t))
    simpa [g, g', mul_comm] using h1.exp
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 t) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg)
  have hf_cont : ContinuousOn (fun v ↦ h (t - Real.log (1 / v) / r)) (g '' Set.uIcc 0 t) := by
    intro v hv
    rcases hv with ⟨u, _, rfl⟩
    have hv_pos : 0 < g u := Real.exp_pos _
    have hdiv : ContinuousAt (fun w : ℝ ↦ 1 / w) (g u) :=
      continuousAt_const.div continuousAt_id hv_pos.ne'
    have hlog : ContinuousAt (fun w : ℝ ↦ Real.log (1 / w)) (g u) :=
      (Real.continuousAt_log (div_pos one_pos hv_pos).ne').comp hdiv
    have harg : ContinuousAt (fun w : ℝ ↦ t - Real.log (1 / w) / r) (g u) :=
      continuousAt_const.sub (hlog.div_const r)
    exact (hh.continuousAt.comp harg).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := t)
    hg_deriv hg'_cont hf_cont
  have hg0 : g 0 = Real.exp (-(r * t)) := by simp [g]
  have hgt : g t = 1 := by simp [g]
  rw [hg0, hgt] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hcomp : t - Real.log (1 / g u) / r = u := by
    have h1 : 1 / g u = Real.exp (r * (t - u)) := by
      simp [g, Real.exp_neg]
    rw [h1, Real.log_exp]
    field_simp [hr.ne']
    ring
  simp only [Function.comp_def, hcomp, g']

section DysonSeries

variable [Fintype ι] [DecidableEq ι]

/-- Exact $k$-flip transition probability matrix $P_k(t)$ generated by Algorithm 1 (Gillespie's
algorithm, `main.tex` L601–618): $(P_k(t))_{y, x} = \Pr[\xi(t) = y, m(x, t) = k \mid \xi(0) = x]$.
Defined recursively via the exponential holding time $e^{G_{xx} s}$ and jump rates $G_{zx}$. -/
noncomputable def gillespieFlipMatrix (G : Matrix ι ι ℝ) : ℕ → ℝ → Matrix ι ι ℝ
  | 0, t => Matrix.diagonal fun x ↦ Real.exp (G x x * t)
  | k + 1, t =>
      Matrix.of fun y x ↦
        Real.exp (G x x * t) *
          ∫ u in (0 : ℝ)..t,
            (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) *
              Real.exp (-(G x x * u))

/-- Exact probability of making $k$ flips in $[0, t]$ starting from $x_{in}$. -/
noncomputable def gillespieFlipCountProb (G : Matrix ι ι ℝ) (k : ℕ) (t : ℝ) (x_in : ι) : ℝ :=
  ∑ y : ι, gillespieFlipMatrix G k t y x_in

/-- Expected number of flips $\mathbb{E}[m(x_{in}, t)] = \sum_{k=0}^\infty k \Pr[m(x_{in}, t) = k]$
performed by Gillespie's algorithm on $[0, t]$ starting from $x_{in}$ (`main.tex` L661–675). -/
noncomputable def expectedFlips (G : Matrix ι ι ℝ) (x_in : ι) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * gillespieFlipCountProb G k t x_in

theorem gillespieFlipMatrix_zero_apply (G : Matrix ι ι ℝ) (t : ℝ) (y x : ι) :
    gillespieFlipMatrix G 0 t y x = if y = x then Real.exp (G x x * t) else 0 := by
  simp only [gillespieFlipMatrix, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

theorem gillespieFlipMatrix_succ_apply (G : Matrix ι ι ℝ) (k : ℕ) (t : ℝ) (y x : ι) :
    gillespieFlipMatrix G (k + 1) t y x =
      Real.exp (G x x * t) *
        ∫ u in (0 : ℝ)..t,
          (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) *
            Real.exp (-(G x x * u)) := by
  simp [gillespieFlipMatrix]

theorem gillespieFlipCountProb_eq (G : Matrix ι ι ℝ) (k : ℕ) (t : ℝ) (x_in : ι) :
    gillespieFlipCountProb G k t x_in = ∑ y : ι, gillespieFlipMatrix G k t y x_in := by
  simp [gillespieFlipCountProb]

theorem expectedFlips_eq (G : Matrix ι ι ℝ) (x_in : ι) (t : ℝ) :
    expectedFlips G x_in t = ∑' k : ℕ, (k : ℝ) * gillespieFlipCountProb G k t x_in := by
  simp [expectedFlips]

theorem gillespieFlipMatrix_continuous (G : Matrix ι ι ℝ) (k : ℕ) (y x : ι) :
    Continuous fun t : ℝ ↦ gillespieFlipMatrix G k t y x := by
  induction k generalizing y x with
  | zero =>
    simp_rw [gillespieFlipMatrix_zero_apply]
    by_cases h : y = x
    · simp only [h, ↓reduceIte]
      exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
    · simp only [h, ↓reduceIte]
      exact continuous_const
  | succ k ih =>
    simp_rw [gillespieFlipMatrix_succ_apply]
    have hexp : Continuous fun t : ℝ ↦ Real.exp (G x x * t) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hint : Continuous fun u : ℝ ↦
        (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) *
          Real.exp (-(G x x * u)) := by
      refine (continuous_sum_finset Finset.univ fun z _ ↦ (ih y z).mul continuous_const).mul ?_
      exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
    exact hexp.mul (intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable a b) 0)

/-- Exact entrywise time-derivative of `gillespieFlipMatrix G 0`:
$\frac{d}{dt} P_0(t) = P_0(t) D_G$. -/
theorem hasDerivAt_gillespieFlipMatrix_zero (G : Matrix ι ι ℝ) (t : ℝ) (y x : ι) :
    HasDerivAt (fun s : ℝ ↦ gillespieFlipMatrix G 0 s y x)
      (gillespieFlipMatrix G 0 t y x * G x x) t := by
  simp_rw [gillespieFlipMatrix_zero_apply]
  by_cases h : y = x
  · simp only [h, ↓reduceIte]
    have hlin : HasDerivAt (fun s : ℝ ↦ G x x * s) (G x x) t := by
      simpa using (hasDerivAt_id t).const_mul (G x x)
    simpa [mul_comm] using hlin.exp
  · simp only [h, ↓reduceIte, zero_mul]
    exact hasDerivAt_const t 0

/-- Exact entrywise time-derivative of `gillespieFlipMatrix G (k + 1)`:
$\frac{d}{dt} P_{k+1}(t) = P_{k+1}(t) D_G + P_k(t) G_{\mathsf{od}}$. -/
theorem hasDerivAt_gillespieFlipMatrix_succ (G : Matrix ι ι ℝ) (k : ℕ) (t : ℝ) (y x : ι) :
    HasDerivAt (fun s : ℝ ↦ gillespieFlipMatrix G (k + 1) s y x)
      (gillespieFlipMatrix G (k + 1) t y x * G x x +
        ∑ z : ι, gillespieFlipMatrix G k t y z * genOffDiag G z x) t := by
  simp_rw [gillespieFlipMatrix_succ_apply]
  let f : ℝ → ℝ := fun u ↦
    (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) * Real.exp (-(G x x * u))
  have hf_cont : Continuous f := by
    refine (continuous_sum_finset Finset.univ fun z _ ↦
      (gillespieFlipMatrix_continuous G k y z).mul continuous_const).mul ?_
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hI : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, f u) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (G x x * s)) (Real.exp (G x x * t) * G x x) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ G x x * s) (G x x) t := by
      simpa using (hasDerivAt_id t).const_mul (G x x)
    exact hlin.exp
  have hmul := hE.mul hI
  convert hmul using 1
  simp only [f]
  have hcancel : Real.exp (G x x * t) * Real.exp (-(G x x * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp (G x x * t) * (∫ u in (0 : ℝ)..t, f u) * G x x +
        ∑ z : ι, gillespieFlipMatrix G k t y z * genOffDiag G z x
      = Real.exp (G x x * t) * G x x * (∫ u in (0 : ℝ)..t, f u) +
        (Real.exp (G x x * t) * Real.exp (-(G x x * t))) *
          (∑ z : ι, gillespieFlipMatrix G k t y z * genOffDiag G z x) := by
        rw [hcancel, one_mul]; ring
    _ = Real.exp (G x x * t) * G x x * (∫ u in (0 : ℝ)..t, f u) +
        Real.exp (G x x * t) *
          ((∑ z : ι, gillespieFlipMatrix G k t y z * genOffDiag G z x) *
            Real.exp (-(G x x * t))) := by ring

theorem gillespieFlipMatrix_nonneg {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (y x : ι) :
    0 ≤ gillespieFlipMatrix G k t y x := by
  induction k generalizing t y x with
  | zero =>
    rw [gillespieFlipMatrix_zero_apply]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  | succ k ih =>
    rw [gillespieFlipMatrix_succ_apply]
    refine mul_nonneg (Real.exp_pos _).le ?_
    refine intervalIntegral.integral_nonneg ht fun u hu ↦ ?_
    refine mul_nonneg (Finset.sum_nonneg fun z _ ↦ ?_) (Real.exp_pos _).le
    exact mul_nonneg (ih hu.1 y z) (genOffDiag_nonneg hM z x)

theorem gillespieFlipCountProb_nonneg {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ι) :
    0 ≤ gillespieFlipCountProb G k t x := by
  rw [gillespieFlipCountProb_eq]
  exact Finset.sum_nonneg fun y _ ↦ gillespieFlipMatrix_nonneg hM k ht y x

/-- Dyson series column-sum bound: for every $k \in \mathbb{N}$, $t \ge 0$, and $x \in \iota$,
$\sum_y (P_k(t))_{yx} \le \frac{(\Lambda t)^k}{k!}$. -/
theorem gillespieFlipCountProb_le {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ι) :
    gillespieFlipCountProb G k t x ≤ (totalExitRate G * t) ^ k / (k.factorial : ℝ) := by
  induction k generalizing t x with
  | zero =>
    rw [gillespieFlipCountProb_eq]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [Finset.sum_eq_single x]
    · rw [gillespieFlipMatrix_zero_apply]
      simp only [↓reduceIte]
      refine Real.exp_le_one_iff.mpr ?_
      have hGxx : G x x ≤ 0 := by
        have := exitRate_nonneg hM hcol x
        unfold exitRate at this
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hGxx ht
    · intro y _ hyx
      rw [gillespieFlipMatrix_zero_apply, ite_eq_right_iff.mpr fun h ↦ (hyx h).elim]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  | succ k ih =>
    rw [gillespieFlipCountProb_eq]
    simp_rw [gillespieFlipMatrix_succ_apply]
    rw [← Finset.mul_sum]
    have hcont : ∀ y : ι, Continuous fun u : ℝ ↦
        (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) *
          Real.exp (-(G x x * u)) := fun y ↦
      (continuous_sum_finset Finset.univ fun z _ ↦
        (gillespieFlipMatrix_continuous G k y z).mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    rw [← intervalIntegral_sum_finset Finset.univ fun y _ ↦ (hcont y).intervalIntegrable 0 t]
    rw [← intervalIntegral.integral_const_mul]
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) t,
        Real.exp (G x x * t) *
          ∑ y : ι, (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) *
            Real.exp (-(G x x * u)) ≤
        totalExitRate G * ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) := by
      intro u hu
      have hexp_le : Real.exp (G x x * t) * Real.exp (-(G x x * u)) ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have hGxx : G x x ≤ 0 := by
          have := exitRate_nonneg hM hcol x
          unfold exitRate at this
          linarith
        have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
        have hmul : G x x * t + -(G x x * u) = G x x * (t - u) := by ring
        rw [hmul]
        exact mul_nonpos_of_nonpos_of_nonneg hGxx htu
      have hsum_swap :
          ∑ y : ι, (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) *
            Real.exp (-(G x x * u)) =
          (∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x) *
            Real.exp (-(G x x * u)) := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_mul, gillespieFlipCountProb_eq]
      rw [hsum_swap]
      have hinner_le : ∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x ≤
          totalExitRate G * ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) := by
        calc ∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x
            ≤ ∑ z : ι, ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) * genOffDiag G z x :=
              Finset.sum_le_sum fun z _ ↦
                mul_le_mul_of_nonneg_right (ih hu.1 z) (genOffDiag_nonneg hM z x)
          _ = ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) * ∑ z : ι, genOffDiag G z x := by
              rw [← Finset.mul_sum]
          _ = ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) * exitRate G x := by
              rw [sum_col_genOffDiag hcol x]
          _ ≤ ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) * totalExitRate G := by
              refine mul_le_mul_of_nonneg_left (exitRate_le_totalExitRate hM hcol x) ?_
              exact div_nonneg (pow_nonneg (mul_nonneg (totalExitRate_nonneg hM hcol) hu.1) _)
                (Nat.cast_nonneg _)
          _ = totalExitRate G * ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) := mul_comm _ _
      have hsum_nn : 0 ≤ ∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x :=
        Finset.sum_nonneg fun z _ ↦
          mul_nonneg (gillespieFlipCountProb_nonneg hM k hu.1 z) (genOffDiag_nonneg hM z x)
      calc Real.exp (G x x * t) *
            ((∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x) *
              Real.exp (-(G x x * u)))
          = (Real.exp (G x x * t) * Real.exp (-(G x x * u))) *
              (∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x) := by ring
        _ ≤ 1 * (∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x) :=
            mul_le_mul_of_nonneg_right hexp_le hsum_nn
        _ = ∑ z : ι, gillespieFlipCountProb G k u z * genOffDiag G z x := one_mul _
        _ ≤ totalExitRate G * ((totalExitRate G * u) ^ k / (k.factorial : ℝ)) := hinner_le
    have hlhs_int : IntervalIntegrable (fun u : ℝ ↦
        Real.exp (G x x * t) *
          ∑ y : ι, (∑ z : ι, gillespieFlipMatrix G k u y z * genOffDiag G z x) *
            Real.exp (-(G x x * u))) MeasureTheory.volume 0 t :=
      (continuous_const.mul
        (continuous_sum_finset Finset.univ fun y _ ↦ hcont y)).intervalIntegrable 0 t
    have hrhs_int : IntervalIntegrable (fun u : ℝ ↦
        totalExitRate G * ((totalExitRate G * u) ^ k / (k.factorial : ℝ)))
        MeasureTheory.volume 0 t :=
      (continuous_const.mul
        (((continuous_const.mul continuous_id).pow k).div_const _)).intervalIntegrable 0 t
    have hint_le := intervalIntegral.integral_mono_on ht hlhs_int hrhs_int hpoint
    refine hint_le.trans_eq ?_
    have hrw : (fun u : ℝ ↦ totalExitRate G * ((totalExitRate G * u) ^ k / (k.factorial : ℝ))) =
        fun u : ℝ ↦ (totalExitRate G ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := by
      ext u
      rw [mul_pow, pow_succ']
      ring
    rw [hrw, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_pow]
    field_simp [Nat.factorial_ne_zero k]
    push_cast
    ring

theorem gillespieFlipMatrix_le {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (y x : ι) :
    gillespieFlipMatrix G k t y x ≤ (totalExitRate G * t) ^ k / (k.factorial : ℝ) := by
  have h1 : gillespieFlipMatrix G k t y x ≤ gillespieFlipCountProb G k t x := by
    rw [gillespieFlipCountProb_eq]
    exact Finset.single_le_sum (fun w _ ↦ gillespieFlipMatrix_nonneg hM k ht w x)
      (Finset.mem_univ y)
  exact h1.trans (gillespieFlipCountProb_le hM hcol k ht x)

/-- Partial sum of the first `N` Gillespie flip matrices: $S_N(t) = \sum_{k=0}^{N-1} P_k(t)$. -/
noncomputable def gillespiePartialSum (G : Matrix ι ι ℝ) (N : ℕ) (t : ℝ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range N, gillespieFlipMatrix G k t

theorem gillespiePartialSum_zero (G : Matrix ι ι ℝ) {N : ℕ} (hN : 1 ≤ N) :
    gillespiePartialSum G N 0 = 1 := by
  unfold gillespiePartialSum
  have h1 : ∀ k : ℕ, 1 ≤ k → gillespieFlipMatrix G k 0 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    ext y x
    simp [gillespieFlipMatrix_succ_apply]
  rw [Finset.sum_eq_single 0]
  · ext y x
    rw [gillespieFlipMatrix_zero_apply, Matrix.one_apply]
    by_cases h : y = x <;> simp [h]
  · intro k _ hk0
    exact h1 k (Nat.pos_of_ne_zero hk0)
  · intro h0
    exact (h0 (Finset.mem_range.mpr hN)).elim

/-- Exact telescoping ODE for `gillespiePartialSum`:
$\frac{d}{dt} S_{N+1}(t) = S_{N+1}(t) G - P_N(t) G_{\mathsf{od}}$. -/
theorem hasDerivAt_gillespiePartialSum (G : Matrix ι ι ℝ) (N : ℕ) (t : ℝ) (y x : ι) :
    HasDerivAt (fun s : ℝ ↦ gillespiePartialSum G (N + 1) s y x)
      ((gillespiePartialSum G (N + 1) t * G) y x -
        (gillespieFlipMatrix G N t * genOffDiag G) y x) t := by
  have hfun : (fun s : ℝ ↦ gillespiePartialSum G (N + 1) s y x) =
      fun s ↦ ∑ k ∈ Finset.range (N + 1), gillespieFlipMatrix G k s y x := by
    ext s; simp [gillespiePartialSum, Matrix.sum_apply]
  rw [hfun]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      HasDerivAt (fun s : ℝ ↦ gillespieFlipMatrix G k s y x)
        (gillespieFlipMatrix G k t y x * G x x +
          if k = 0 then 0 else (gillespieFlipMatrix G (k - 1) t * genOffDiag G) y x) t := by
    intro k _
    cases k with
    | zero =>
      simpa using hasDerivAt_gillespieFlipMatrix_zero G t y x
    | succ m =>
      simpa [Matrix.mul_apply] using hasDerivAt_gillespieFlipMatrix_succ G m t y x
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  rw [Finset.sum_add_distrib]
  have hdiag : ∑ k ∈ Finset.range (N + 1), gillespieFlipMatrix G k t y x * G x x =
      (gillespiePartialSum G (N + 1) t * genDiag G) y x := by
    simp only [genDiag, Matrix.mul_diagonal, gillespiePartialSum, Matrix.sum_apply, Finset.sum_mul]
  have hoff : ∑ k ∈ Finset.range (N + 1),
      (if k = 0 then 0 else (gillespieFlipMatrix G (k - 1) t * genOffDiag G) y x) =
      (gillespiePartialSum G (N + 1) t * genOffDiag G) y x -
        (gillespieFlipMatrix G N t * genOffDiag G) y x := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero]
    have hsplit : gillespiePartialSum G (N + 1) t =
        gillespiePartialSum G N t + gillespieFlipMatrix G N t := by
      simp [gillespiePartialSum, Finset.sum_range_succ]
    rw [hsplit, Matrix.add_mul, Matrix.add_apply, add_sub_cancel_right]
    simp [gillespiePartialSum, Matrix.sum_mul, Matrix.sum_apply]
  have hSG : (gillespiePartialSum G (N + 1) t * G) y x =
      (gillespiePartialSum G (N + 1) t * genDiag G) y x +
        (gillespiePartialSum G (N + 1) t * genOffDiag G) y x := by
    have hmat : gillespiePartialSum G (N + 1) t * G =
        gillespiePartialSum G (N + 1) t * (genDiag G + genOffDiag G) :=
      congrArg (gillespiePartialSum G (N + 1) t * ·) (genDiag_add_genOffDiag G).symm
    rw [hmat, Matrix.mul_add, Matrix.add_apply]
  rw [hdiag, hoff, hSG]
  ring

/-- Commutation of a real matrix `G` with its exponential `exp (s • G)`. -/
theorem mul_exp_smul_comm (G : Matrix ι ι ℝ) (s : ℝ) :
    G * NormedSpace.exp (s • G) = NormedSpace.exp (s • G) * G := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcomm : Commute G (s • G) := (Commute.refl G).smul_right s
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (s • G) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (s • G)
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hL : HasSum (fun k : ℕ ↦ G * (((k.factorial : ℝ)⁻¹) • (s • G) ^ k))
      (G * ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (s • G) ^ k) :=
    hsum.hasSum.mul_left G
  have hR : HasSum (fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹) • (s • G) ^ k) * G)
      ((∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (s • G) ^ k) * G) :=
    hsum.hasSum.mul_right G
  have heq : (fun k : ℕ ↦ G * (((k.factorial : ℝ)⁻¹) • (s • G) ^ k)) =
      fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹) • (s • G) ^ k) * G := by
    funext k
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact (hcomm.pow_right k).eq
  rw [heq] at hL
  exact hL.unique hR

/-- **Fact 1 (Output of Gillespie's algorithm, `main.tex` L626–659)**:
For any Metzler zero-column-sum generator $G$ and every $t \ge 0$, the exact Gillespie transition
series $\sum_{k=0}^\infty P_k(t)_{y, x}$ converges to $(e^{t G})_{y, x} = \pi_t(y)$, and
$P(t) = e^{t G}$ obeys Kolmogorov's forward ODE $P'(t) = P(t) G$ with $P(0) = I$. -/
theorem fact_gillespie_output {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) {t : ℝ} (ht : 0 ≤ t) (y x : ι) :
    HasSum (fun k : ℕ ↦ gillespieFlipMatrix G k t y x) (NormedSpace.exp (t • G) y x) ∧
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • G) y x)
        ((NormedSpace.exp (t • G) * G) y x) t := by
  refine ⟨?_, Matrix.hasDerivAt_exp_smul_const_apply G t y x⟩
  have hexp_deriv : ∀ (z b : ι) (u : ℝ),
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • G) z b)
        (-((NormedSpace.exp ((-u) • G) * G) z b)) u := by
    intro z b u
    have hc := (Matrix.hasDerivAt_exp_smul_const_apply G (-u) z b).comp u (hasDerivAt_neg u)
    simpa [Function.comp_def] using hc
  have hexp_cont : ∀ z w : ι, Continuous fun u : ℝ ↦ NormedSpace.exp ((-u) • G) z w := by
    intro z w
    have hdiff : Differentiable ℝ fun u : ℝ ↦ NormedSpace.exp ((-u) • G) z w := fun u ↦
      (hexp_deriv z w u).differentiableAt
    exact hdiff.continuous
  -- Step 1: Integral identity for `S_{N+1}(t) * exp(-t G) - 1 = -∫_0^t P_N(u) G_od exp(-u G) du`.
  have hint_id : ∀ N : ℕ, ∀ a b : ι,
      (gillespiePartialSum G (N + 1) t * NormedSpace.exp ((-t) • G)) a b -
        (1 : Matrix ι ι ℝ) a b =
      -∫ u in (0 : ℝ)..t, (gillespieFlipMatrix G N u * genOffDiag G *
        NormedSpace.exp ((-u) • G)) a b := by
    intro N a b
    let F : ℝ → ℝ := fun u ↦ (gillespiePartialSum G (N + 1) u * NormedSpace.exp ((-u) • G)) a b
    let F' : ℝ → ℝ := fun u ↦
      -((gillespieFlipMatrix G N u * genOffDiag G * NormedSpace.exp ((-u) • G)) a b)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (F' u) u := by
      intro u _
      have hF_fun : F = fun r ↦ ∑ z : ι,
          gillespiePartialSum G (N + 1) r a z * NormedSpace.exp ((-r) • G) z b := by
        ext r; simp [F, Matrix.mul_apply]
      rw [hF_fun]
      have hterm : ∀ z ∈ (Finset.univ : Finset ι),
          HasDerivAt (fun r ↦ gillespiePartialSum G (N + 1) r a z * NormedSpace.exp ((-r) • G) z b)
            (((gillespiePartialSum G (N + 1) u * G) a z -
                (gillespieFlipMatrix G N u * genOffDiag G) a z) * NormedSpace.exp ((-u) • G) z b +
              gillespiePartialSum G (N + 1) u a z *
                (-((NormedSpace.exp ((-u) • G) * G) z b))) u := by
        intro z _
        exact (hasDerivAt_gillespiePartialSum G N u a z).mul (hexp_deriv z b u)
      have hsum := HasDerivAt.fun_sum hterm
      convert hsum using 1
      have hcomm : NormedSpace.exp ((-u) • G) * G = G * NormedSpace.exp ((-u) • G) :=
        (mul_exp_smul_comm G (-u)).symm
      have hcancel : ∑ z : ι, (gillespiePartialSum G (N + 1) u * G) a z *
            NormedSpace.exp ((-u) • G) z b =
          ∑ z : ι, gillespiePartialSum G (N + 1) u a z *
            (NormedSpace.exp ((-u) • G) * G) z b := by
        rw [hcomm]
        change (gillespiePartialSum G (N + 1) u * G * NormedSpace.exp ((-u) • G)) a b =
          (gillespiePartialSum G (N + 1) u * (G * NormedSpace.exp ((-u) • G))) a b
        rw [Matrix.mul_assoc]
      have hsum_split :
          ∑ z : ι,
            (((gillespiePartialSum G (N + 1) u * G) a z -
                (gillespieFlipMatrix G N u * genOffDiag G) a z) * NormedSpace.exp ((-u) • G) z b +
              gillespiePartialSum G (N + 1) u a z *
                (-((NormedSpace.exp ((-u) • G) * G) z b))) =
          (∑ z : ι, (gillespiePartialSum G (N + 1) u * G) a z * NormedSpace.exp ((-u) • G) z b -
            ∑ z : ι, gillespiePartialSum G (N + 1) u a z * (NormedSpace.exp ((-u) • G) * G) z b) -
          ∑ z : ι, (gillespieFlipMatrix G N u * genOffDiag G) a z *
            NormedSpace.exp ((-u) • G) z b := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hsum_split, hcancel, sub_self, zero_sub]
      rfl
    have hF'_cont : Continuous F' := by
      have hprod_cont : Continuous fun u : ℝ ↦
          ∑ z : ι, (∑ w : ι, gillespieFlipMatrix G N u a w * genOffDiag G w z) *
            NormedSpace.exp ((-u) • G) z b :=
        continuous_sum_finset Finset.univ fun z _ ↦
          (continuous_sum_finset Finset.univ fun w _ ↦
            (gillespieFlipMatrix_continuous G N a w).mul continuous_const).mul (hexp_cont z b)
      have hF'_eq : F' = fun u ↦ -(∑ z : ι,
          (∑ w : ι, gillespieFlipMatrix G N u a w * genOffDiag G w z) *
            NormedSpace.exp ((-u) • G) z b) := by
        ext u; simp [F', Matrix.mul_apply]
      rw [hF'_eq]
      exact hprod_cont.neg
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hF'_cont.intervalIntegrable 0 t)
    have hF0 : F 0 = (1 : Matrix ι ι ℝ) a b := by
      simp [F, gillespiePartialSum_zero G (Nat.succ_pos N)]
    rw [hF0] at hFTC
    rw [← hFTC]
    simp [F', intervalIntegral.integral_neg]
  -- Step 2: Uniform bound on the remainder integral → 0 as N → ∞.
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z b : ι), ∀ u ∈ Set.Icc (0 : ℝ) t,
      |NormedSpace.exp ((-u) • G) z b| ≤ B := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) t) := isCompact_Icc
    let fmax : ℝ → ℝ := fun u ↦ ∑ z : ι, ∑ b : ι, |NormedSpace.exp ((-u) • G) z b|
    have hfmax_cont : Continuous fmax :=
      continuous_sum_finset Finset.univ fun z _ ↦
        continuous_sum_finset Finset.univ fun b _ ↦ (hexp_cont z b).abs
    obtain ⟨u₀, _, hu₀⟩ := hcomp.exists_isMaxOn ⟨0, le_rfl, ht⟩ hfmax_cont.continuousOn
    refine ⟨fmax u₀, Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _,
      fun z b u hu ↦ ?_⟩
    have h1 : |NormedSpace.exp ((-u) • G) z b| ≤ ∑ b' : ι, |NormedSpace.exp ((-u) • G) z b'| :=
      Finset.single_le_sum (f := fun b' : ι ↦ |NormedSpace.exp ((-u) • G) z b'|)
        (fun b' _ ↦ abs_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b' : ι, |NormedSpace.exp ((-u) • G) z b'| ≤ fmax u :=
      Finset.single_le_sum (f := fun z' : ι ↦ ∑ b' : ι, |NormedSpace.exp ((-u) • G) z' b'|)
        (fun z' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)
    exact (h1.trans h2).trans (hu₀ hu)
  obtain ⟨B, hB_nn, hB_bound⟩ := hB
  let C : ℝ := t * B * ∑ w : ι, ∑ z : ι, genOffDiag G w z
  have htend_prod : ∀ a b : ι,
      Tendsto (fun N : ℕ ↦ (gillespiePartialSum G (N + 1) t * NormedSpace.exp ((-t) • G)) a b)
        atTop (𝓝 ((1 : Matrix ι ι ℝ) a b)) := by
    intro a b
    have hrem : ∀ N : ℕ,
        |(gillespiePartialSum G (N + 1) t * NormedSpace.exp ((-t) • G)) a b -
          (1 : Matrix ι ι ℝ) a b| ≤
        C * ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) := by
      intro N
      rw [hint_id N a b, abs_neg]
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) t,
          ‖(gillespieFlipMatrix G N u * genOffDiag G * NormedSpace.exp ((-u) • G)) a b‖ ≤
            (B * ∑ w : ι, ∑ z : ι, genOffDiag G w z) *
              ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) := by
        intro u hu
        rw [Real.norm_eq_abs]
        have hexpand :
            (gillespieFlipMatrix G N u * genOffDiag G * NormedSpace.exp ((-u) • G)) a b =
            ∑ z : ι, ∑ w : ι, gillespieFlipMatrix G N u a w * genOffDiag G w z *
              NormedSpace.exp ((-u) • G) z b := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [hexpand]
        calc |∑ z : ι, ∑ w : ι, gillespieFlipMatrix G N u a w * genOffDiag G w z *
                NormedSpace.exp ((-u) • G) z b|
            ≤ ∑ z : ι, ∑ w : ι, |gillespieFlipMatrix G N u a w * genOffDiag G w z *
                NormedSpace.exp ((-u) • G) z b| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun z _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ z : ι, ∑ w : ι,
                ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) * genOffDiag G w z * B := by
              refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
              rw [abs_mul, abs_mul,
                abs_of_nonneg (gillespieFlipMatrix_nonneg hM N hu.1 a w),
                abs_of_nonneg (genOffDiag_nonneg hM w z)]
              have hP_le : gillespieFlipMatrix G N u a w ≤
                  (totalExitRate G * t) ^ N / (N.factorial : ℝ) := by
                refine (gillespieFlipMatrix_le hM hcol N hu.1 a w).trans ?_
                exact div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (mul_nonneg (totalExitRate_nonneg hM hcol) hu.1)
                    (mul_le_mul_of_nonneg_left hu.2 (totalExitRate_nonneg hM hcol)) N)
                  (Nat.cast_nonneg _)
              exact mul_le_mul (mul_le_mul_of_nonneg_right hP_le (genOffDiag_nonneg hM w z))
                (hB_bound z b u hu) (abs_nonneg _)
                (mul_nonneg (div_nonneg
                  (pow_nonneg (mul_nonneg (totalExitRate_nonneg hM hcol) ht) _)
                  (Nat.cast_nonneg _)) (genOffDiag_nonneg hM w z))
          _ = (B * ∑ w : ι, ∑ z : ι, genOffDiag G w z) *
                ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) := by
              rw [Finset.sum_comm]
              have hrew : ∑ w : ι, ∑ z : ι,
                    ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) * genOffDiag G w z * B =
                  (B * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) *
                    ∑ w : ι, ∑ z : ι, genOffDiag G w z := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ ↦ by ring
              rw [hrew]; ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := (B * ∑ w : ι, ∑ z : ι, genOffDiag G w z) *
          ((totalExitRate G * t) ^ N / (N.factorial : ℝ)))
        (fun u hu ↦ hpt u ⟨(min_eq_left ht ▸ hu.1).le, max_eq_right ht ▸ hu.2⟩)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hnorm
      exact hnorm.trans_eq (by dsimp only [C]; ring)
    have hzero : Tendsto (fun N : ℕ ↦ C * ((totalExitRate G * t) ^ N / (N.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa using
        (Real.summable_pow_div_factorial (totalExitRate G * t)).tendsto_atTop_zero.const_mul C
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by simpa [Real.norm_eq_abs] using hrem N) hzero)
  -- Step 3: Multiply on the right by `exp (t • G)` to get `S_{N+1}(t) y x → exp(t • G) y x`.
  have htend_S : Tendsto (fun N : ℕ ↦ gillespiePartialSum G (N + 1) t y x)
      atTop (𝓝 (NormedSpace.exp (t • G) y x)) := by
    have hmul_id : ∀ N : ℕ, gillespiePartialSum G (N + 1) t y x =
        ∑ z : ι, (gillespiePartialSum G (N + 1) t * NormedSpace.exp ((-t) • G)) y z *
          NormedSpace.exp (t • G) z x := by
      intro N
      have hinv : NormedSpace.exp ((-t) • G) * NormedSpace.exp (t • G) = 1 := by
        rw [← Matrix.exp_add_of_commute ((-t) • G) (t • G)
          (((Commute.refl G).smul_left (-t)).smul_right t)]
        simp
      have h1 : gillespiePartialSum G (N + 1) t =
          gillespiePartialSum G (N + 1) t * NormedSpace.exp ((-t) • G) *
            NormedSpace.exp (t • G) := by
        rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
      conv_lhs => rw [h1]
      rfl
    simp_rw [hmul_id]
    have hlim := tendsto_sum_finset Finset.univ fun z _ ↦
      (htend_prod y z).mul_const (NormedSpace.exp (t • G) z x)
    have h1 : ∑ z : ι, (1 : Matrix ι ι ℝ) y z * NormedSpace.exp (t • G) z x =
        NormedSpace.exp (t • G) y x := by
      have hmul := congrFun (congrFun (Matrix.one_mul (NormedSpace.exp (t • G))) y) x
      simpa [Matrix.mul_apply] using hmul
    rwa [h1] at hlim
  -- Step 4: Convert `Tendsto` of partial sums of nonnegative terms to `HasSum`.
  have hsummable : Summable fun k : ℕ ↦ gillespieFlipMatrix G k t y x :=
    Summable.of_nonneg_of_le (fun k ↦ gillespieFlipMatrix_nonneg hM k ht y x)
      (fun k ↦ gillespieFlipMatrix_le hM hcol k ht y x)
      (Real.summable_pow_div_factorial (totalExitRate G * t))
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), gillespieFlipMatrix G k t y x)
      atTop (𝓝 (∑' k : ℕ, gillespieFlipMatrix G k t y x)) :=
    (hsummable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have heq : ∑' k : ℕ, gillespieFlipMatrix G k t y x = NormedSpace.exp (t • G) y x :=
    tendsto_nhds_unique hlim_sum (by simpa [gillespiePartialSum, Matrix.sum_apply] using htend_S)
  exact heq ▸ hsummable.hasSum

/-- Summability of flip-count probabilities and their first moment. -/
theorem summable_mul_gillespieFlipCountProb {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) {t : ℝ} (ht : 0 ≤ t) (x : ι) :
    Summable fun k : ℕ ↦ (k : ℝ) * gillespieFlipCountProb G k t x := by
  have hdom : Summable fun k : ℕ ↦ (k : ℝ) * ((totalExitRate G * t) ^ k / (k.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
          ((totalExitRate G * t) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
        fun k : ℕ ↦ (totalExitRate G * t) * ((totalExitRate G * t) ^ k / (k.factorial : ℝ)) := by
      ext k
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k), Nat.factorial_ne_zero k]
    rw [hshift]
    exact (Real.summable_pow_div_factorial (totalExitRate G * t)).mul_left _
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (gillespieFlipCountProb_nonneg hM k ht x))
    (fun k ↦ mul_le_mul_of_nonneg_left (gillespieFlipCountProb_le hM hcol k ht x)
      (Nat.cast_nonneg k))
    hdom

/-- Total flip-count probability sums to `1` (zero explosion). -/
theorem hasSum_gillespieFlipCountProb {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) {t : ℝ} (ht : 0 ≤ t) (x : ι) :
    HasSum (fun k : ℕ ↦ gillespieFlipCountProb G k t x) 1 := by
  have h1 : HasSum (fun k : ℕ ↦ ∑ y : ι, gillespieFlipMatrix G k t y x)
      (∑ y : ι, NormedSpace.exp (t • G) y x) :=
    hasSum_sum fun y _ ↦ (fact_gillespie_output hM hcol ht y x).1
  rw [sum_col_exp_eq_one hcol t x] at h1
  simpa [gillespieFlipCountProb_eq] using h1

/-! ### 2. Lemma 4 (Average Number of Flips, `flips`) -/

/-- General stationary average flip-count identity: for any Metzler zero-column-sum generator $G$
with stationary distribution $\pi$ ($G \pi = 0$),
$$\sum_{x} \pi(x) \, \mathbb{E}[m(x, t)] = t \sum_{x, y} (G_{\mathsf{od}})_{yx} \pi(x).$$ -/
theorem sum_pi_expectedFlips_eq {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) {π : ι → ℝ} (hstat : G *ᵥ π = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ x : ι, π x * expectedFlips G x t =
      t * ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x := by
  -- Step 1: Differentiate the truncated first-moment sum `M_N(u)`.
  let M_fun : ℕ → ℝ → ℝ := fun N u ↦
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ∑ x : ι, ∑ y : ι, gillespieFlipMatrix G k u y x * π x
  have hderiv : ∀ (N : ℕ) (u : ℝ),
      HasDerivAt (M_fun N)
        (∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
          (N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x) u := by
    intro N u
    have hterm : ∀ k ∈ Finset.range (N + 1),
        HasDerivAt (fun s ↦ (k : ℝ) * ∑ x : ι, ∑ y : ι, gillespieFlipMatrix G k s y x * π x)
          ((k : ℝ) * ∑ x : ι, ∑ y : ι,
            ((gillespieFlipMatrix G k u y x * G x x +
              if k = 0 then 0 else (gillespieFlipMatrix G (k - 1) u * genOffDiag G) y x) *
              π x)) u := by
      intro k _
      refine HasDerivAt.const_mul (k : ℝ) ?_
      refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦ ?_
      refine HasDerivAt.mul_const ?_ (π x)
      cases k with
      | zero => simpa using hasDerivAt_gillespieFlipMatrix_zero G u y x
      | succ m => simpa [Matrix.mul_apply] using hasDerivAt_gillespieFlipMatrix_succ G m u y x
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    -- Split the derivative into `M_N * G * π` (= 0!) + `S_N * G_od * π` - `N * P_N * G_od * π`.
    have hM_G_zero :
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
          ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * G) y x * π x = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      suffices hinner : ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * G) y x * π x = 0 by
        rw [hinner, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      change ((gillespieFlipMatrix G k u * G) *ᵥ π) y = 0
      rw [← Matrix.mulVec_mulVec, hstat, Matrix.mulVec_zero]
      rfl
    have hdiag_part :
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
          ∑ x : ι, ∑ y : ι, gillespieFlipMatrix G k u y x * G x x * π x =
        -(∑ k ∈ Finset.range (N + 1), (k : ℝ) *
          ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * genOffDiag G) y x * π x) := by
      have hsplit :
          ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
            ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * G) y x * π x =
          ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
            ∑ x : ι, ∑ y : ι, gillespieFlipMatrix G k u y x * G x x * π x +
          ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
            ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * genOffDiag G) y x * π x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hG : (gillespieFlipMatrix G k u * G) y x =
            gillespieFlipMatrix G k u y x * G x x +
              (gillespieFlipMatrix G k u * genOffDiag G) y x := by
          have hmat : gillespieFlipMatrix G k u * G =
              gillespieFlipMatrix G k u * (genDiag G + genOffDiag G) :=
            congrArg (gillespieFlipMatrix G k u * ·) (genDiag_add_genOffDiag G).symm
          rw [hmat, Matrix.mul_add, Matrix.add_apply]
          simp [genDiag, Matrix.mul_diagonal]
        rw [hG]; ring
      linarith
    have hoff_part :
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
          ∑ x : ι, ∑ y : ι,
            (if k = 0 then 0 else (gillespieFlipMatrix G (k - 1) u * genOffDiag G) y x) * π x =
        ∑ k ∈ Finset.range N, ((k : ℝ) + 1) *
          ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * genOffDiag G) y x * π x := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hsplit_rhs :
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
          ∑ x : ι, ∑ y : ι,
            ((gillespieFlipMatrix G k u y x * G x x +
              if k = 0 then 0 else (gillespieFlipMatrix G (k - 1) u * genOffDiag G) y x) * π x) =
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
          ∑ x : ι, ∑ y : ι, gillespieFlipMatrix G k u y x * G x x * π x +
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) *
          ∑ x : ι, ∑ y : ι,
            (if k = 0 then 0 else (gillespieFlipMatrix G (k - 1) u * genOffDiag G) y x) * π x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsplit_rhs, hdiag_part, hoff_part, Finset.sum_range_succ (fun k ↦ (k : ℝ) * _)]
    have hcomb :
        ∑ k ∈ Finset.range N, ((k : ℝ) + 1) *
          ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * genOffDiag G) y x * π x =
        ∑ k ∈ Finset.range N, (k : ℝ) *
          ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * genOffDiag G) y x * π x +
        ∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x := by
      rw [Finset.sum_comm]
      have hS_eq :
          ∑ x : ι, ∑ y : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x =
          ∑ k ∈ Finset.range N,
            ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G k u * genOffDiag G) y x * π x := by
        simp only [gillespiePartialSum, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
        calc ∑ x : ι, ∑ y : ι, ∑ z : ι,
                ∑ k ∈ Finset.range N, gillespieFlipMatrix G k u y z * genOffDiag G z x * π x
            = ∑ x : ι, ∑ y : ι, ∑ k ∈ Finset.range N, ∑ z : ι,
                gillespieFlipMatrix G k u y z * genOffDiag G z x * π x := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              exact Finset.sum_comm
          _ = ∑ x : ι, ∑ k ∈ Finset.range N, ∑ y : ι, ∑ z : ι,
                gillespieFlipMatrix G k u y z * genOffDiag G z x * π x := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          _ = ∑ k ∈ Finset.range N, ∑ x : ι, ∑ y : ι, ∑ z : ι,
                gillespieFlipMatrix G k u y z * genOffDiag G z x * π x := Finset.sum_comm
      rw [hS_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb]
    have hswapN :
        ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x =
        ∑ x : ι, ∑ y : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x :=
      Finset.sum_comm
    rw [hswapN]
    ring
  -- Step 2: Integrate from `0` to `t` via FTC (`M_fun N 0 = 0`).
  have hM0 : ∀ N : ℕ, M_fun N 0 = 0 := by
    intro N
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      have hzero : ∀ x y : ι, gillespieFlipMatrix G (m + 1) 0 y x = 0 := fun x y ↦ by
        simp [gillespieFlipMatrix_succ_apply]
      simp [hzero]
  have hcont_integrand : ∀ N : ℕ, Continuous fun u : ℝ ↦
      ∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
        (N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x := by
    intro N
    have h1 : Continuous fun u : ℝ ↦
        ∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x := by
      have heq : (fun u : ℝ ↦
            ∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x) =
          fun u ↦ ∑ y : ι, ∑ x : ι, (∑ z : ι,
            (∑ k ∈ Finset.range N, gillespieFlipMatrix G k u y z) * genOffDiag G z x) * π x := by
        ext u; simp [gillespiePartialSum, Matrix.mul_apply, Matrix.sum_apply]
      rw [heq]
      exact continuous_sum_finset Finset.univ fun y _ ↦
        continuous_sum_finset Finset.univ fun x _ ↦
          (continuous_sum_finset Finset.univ fun z _ ↦
            (continuous_sum_finset (Finset.range N) fun k _ ↦
              gillespieFlipMatrix_continuous G k y z).mul continuous_const).mul continuous_const
    have h2 : Continuous fun u : ℝ ↦
        ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x := by
      have heq : (fun u : ℝ ↦
            ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x) =
          fun u ↦ ∑ y : ι, ∑ x : ι,
            (∑ z : ι, gillespieFlipMatrix G N u y z * genOffDiag G z x) * π x := by
        ext u; simp [Matrix.mul_apply]
      rw [heq]
      exact continuous_sum_finset Finset.univ fun y _ ↦
        continuous_sum_finset Finset.univ fun x _ ↦
          (continuous_sum_finset Finset.univ fun z _ ↦
            (gillespieFlipMatrix_continuous G N y z).mul continuous_const).mul continuous_const
    exact h1.sub (continuous_const.mul h2)
  have hint_eq : ∀ N : ℕ, M_fun N t =
      ∫ u in (0 : ℝ)..t,
        (∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
          (N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x) := by
    intro N
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hderiv N u) ((hcont_integrand N).intervalIntegrable 0 t)
    rw [hM0 N, sub_zero] at hFTC
    exact hFTC.symm
  -- Step 3: Compare the integrand with `∑ x, ∑ y, genOffDiag G y x * π x` uniformly on `[0, t]`.
  let R : ℝ := ∑ x : ι, ∑ z : ι, genOffDiag G z x * |π x|
  have hdiff_bound : ∀ N : ℕ,
      |M_fun N t - t * ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x| ≤
        t * R * (∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) +
          (N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) := by
    intro N
    have ht_eq : t * ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x =
        ∫ _u in (0 : ℝ)..t, ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x := by
      simp
    rw [hint_eq N, ht_eq]
    rw [← intervalIntegral.integral_sub ((hcont_integrand N).intervalIntegrable 0 t)
      intervalIntegrable_const]
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) t,
        ‖(∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
            (N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x) -
          ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x‖ ≤
        R * (∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) +
          (N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) := by
      intro u hu
      rw [Real.norm_eq_abs]
      have hS_rewrite :
          ∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x =
          ∑ x : ι, ∑ z : ι, (∑ k ∈ Finset.range N, gillespieFlipCountProb G k u z) *
            genOffDiag G z x * π x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [gillespiePartialSum, Matrix.sum_apply, Finset.sum_mul, gillespieFlipCountProb_eq]
        rw [Finset.sum_comm]
      have hP_rewrite :
          ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x =
          ∑ x : ι, ∑ z : ι, gillespieFlipCountProb G N u z * genOffDiag G z x * π x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [gillespieFlipCountProb_eq, Finset.sum_mul]
      have htail : ∀ z : ι,
          |1 - ∑ k ∈ Finset.range N, gillespieFlipCountProb G k u z| ≤
            ∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) := by
        intro z
        have hhs := hasSum_gillespieFlipCountProb hM hcol hu.1 z
        have htail_eq : 1 - ∑ k ∈ Finset.range N, gillespieFlipCountProb G k u z =
            ∑' k : ℕ, gillespieFlipCountProb G (k + N) u z := by
          have hsplit := hhs.summable.sum_add_tsum_nat_add N
          rw [hhs.tsum_eq] at hsplit
          linarith
        rw [htail_eq, abs_of_nonneg (tsum_nonneg fun k ↦
          gillespieFlipCountProb_nonneg hM (k + N) hu.1 z)]
        have hsumm_tail : Summable fun k : ℕ ↦
            (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) :=
          (summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial (totalExitRate G * t))
        refine ((summable_nat_add_iff N).mpr hhs.summable).tsum_le_tsum (fun k ↦ ?_) hsumm_tail
        exact (gillespieFlipCountProb_le hM hcol (k + N) hu.1 z).trans
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (totalExitRate_nonneg hM hcol) hu.1)
              (mul_le_mul_of_nonneg_left hu.2 (totalExitRate_nonneg hM hcol)) _)
            (Nat.cast_nonneg _))
      have hterm1 :
          |∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
            ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x| ≤
          R * ∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) := by
        rw [hS_rewrite, ← Finset.sum_sub_distrib]
        calc |∑ x : ι, (∑ z : ι, (∑ k ∈ Finset.range N, gillespieFlipCountProb G k u z) *
                  genOffDiag G z x * π x - ∑ z : ι, genOffDiag G z x * π x)|
            ≤ ∑ x : ι, ∑ z : ι,
                |(∑ k ∈ Finset.range N, gillespieFlipCountProb G k u z - 1) *
                  genOffDiag G z x * π x| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
              rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
              apply le_of_eq; congr 1; ring
          _ ≤ ∑ x : ι, ∑ z : ι,
                (∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ)) *
                  (genOffDiag G z x * |π x|) := by
              refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
              rw [abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg (genOffDiag_nonneg hM z x),
                mul_assoc]
              exact mul_le_mul_of_nonneg_right (htail z)
                (mul_nonneg (genOffDiag_nonneg hM z x) (abs_nonneg _))
          _ = R * ∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) := by
              simp_rw [← Finset.mul_sum]
              rw [mul_comm]
      have hterm2 :
          |(N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x| ≤
          R * ((N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) := by
        rw [hP_rewrite, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        have hinner :
            |∑ x : ι, ∑ z : ι, gillespieFlipCountProb G N u z * genOffDiag G z x * π x| ≤
            R * ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) := by
          calc |∑ x : ι, ∑ z : ι, gillespieFlipCountProb G N u z * genOffDiag G z x * π x|
              ≤ ∑ x : ι, ∑ z : ι, |gillespieFlipCountProb G N u z * genOffDiag G z x * π x| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ x : ι, ∑ z : ι,
                  ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) * (genOffDiag G z x * |π x|) := by
                refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
                rw [abs_mul, abs_mul,
                  abs_of_nonneg (gillespieFlipCountProb_nonneg hM N hu.1 z),
                  abs_of_nonneg (genOffDiag_nonneg hM z x), mul_assoc]
                have hle := (gillespieFlipCountProb_le hM hcol N hu.1 z).trans
                  (div_le_div_of_nonneg_right
                    (pow_le_pow_left₀ (mul_nonneg (totalExitRate_nonneg hM hcol) hu.1)
                      (mul_le_mul_of_nonneg_left hu.2 (totalExitRate_nonneg hM hcol)) N)
                    (Nat.cast_nonneg _))
                exact mul_le_mul_of_nonneg_right hle
                  (mul_nonneg (genOffDiag_nonneg hM z x) (abs_nonneg _))
            _ = R * ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) := by
                simp_rw [← Finset.mul_sum]
                rw [mul_comm]
        calc (N : ℝ) * |∑ x : ι, ∑ z : ι, gillespieFlipCountProb G N u z * genOffDiag G z x * π x|
            ≤ (N : ℝ) * (R * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg N)
          _ = R * ((N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) := by ring
      have htri :
          |(∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
              (N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x) -
            ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x| ≤
          |∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
            ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x| +
          |(N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x| := by
        have hrew :
            (∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
              (N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x) -
            ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x =
            (∑ y : ι, ∑ x : ι, (gillespiePartialSum G N u * genOffDiag G) y x * π x -
              ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x) -
            (N : ℝ) * ∑ y : ι, ∑ x : ι, (gillespieFlipMatrix G N u * genOffDiag G) y x * π x := by
          ring
        rw [hrew]
        exact abs_sub _ _
      calc _ ≤ _ := htri
        _ ≤ R * ∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) +
            R * ((N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) :=
            add_le_add hterm1 hterm2
        _ = _ := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := R * (∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) +
        (N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))))
      (fun u hu ↦ hpt u ⟨(min_eq_left ht ▸ hu.1).le, max_eq_right ht ▸ hu.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hnorm
    exact hnorm.trans_eq (by ring)
  -- Step 4: Take `N → ∞` on both sides.
  have htend_rhs : Tendsto (fun N : ℕ ↦ M_fun N t) atTop
      (𝓝 (t * ∑ x : ι, ∑ y : ι, genOffDiag G y x * π x)) := by
    have htail_zero : Tendsto (fun N : ℕ ↦
        ∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun k ↦ (totalExitRate G * t) ^ k / (k.factorial : ℝ))
    have hNterm_zero : Tendsto (fun N : ℕ ↦
        (N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
      have hshift : Tendsto (fun N : ℕ ↦
          ((N + 1 : ℕ) : ℝ) * ((totalExitRate G * t) ^ (N + 1) / ((N + 1).factorial : ℝ)))
          atTop (𝓝 0) := by
        have heq : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
              ((totalExitRate G * t) ^ (N + 1) / ((N + 1).factorial : ℝ))) =
            fun N : ℕ ↦ (totalExitRate G * t) *
              ((totalExitRate G * t) ^ N / (N.factorial : ℝ)) := by
          ext N
          rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N), Nat.factorial_ne_zero N]
        rw [heq]
        simpa using (Real.summable_pow_div_factorial
          (totalExitRate G * t)).tendsto_atTop_zero.const_mul (totalExitRate G * t)
      exact (tendsto_add_atTop_iff_nat 1).mp hshift
    have hzero : Tendsto (fun N : ℕ ↦
        t * R * (∑' k : ℕ, (totalExitRate G * t) ^ (k + N) / ((k + N).factorial : ℝ) +
          (N : ℝ) * ((totalExitRate G * t) ^ N / (N.factorial : ℝ)))) atTop (𝓝 0) := by
      simpa using (htail_zero.add hNterm_zero).const_mul (t * R)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by simpa [Real.norm_eq_abs] using hdiff_bound N) hzero)
  have htend_lhs : Tendsto (fun N : ℕ ↦ M_fun N t) atTop
      (𝓝 (∑ x : ι, π x * expectedFlips G x t)) := by
    have hrewrite : ∀ N : ℕ, M_fun N t =
        ∑ x : ι, π x * ∑ k ∈ Finset.range (N + 1), (k : ℝ) * gillespieFlipCountProb G k t x := by
      intro N
      dsimp only [M_fun]
      calc ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ∑ x : ι, ∑ y : ι,
              gillespieFlipMatrix G k t y x * π x
          = ∑ k ∈ Finset.range (N + 1), ∑ x : ι,
              (k : ℝ) * ((∑ y : ι, gillespieFlipMatrix G k t y x) * π x) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul]
        _ = ∑ x : ι, ∑ k ∈ Finset.range (N + 1),
              π x * ((k : ℝ) * gillespieFlipCountProb G k t x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [gillespieFlipCountProb_eq]
            ring
        _ = ∑ x : ι, π x * ∑ k ∈ Finset.range (N + 1),
              (k : ℝ) * gillespieFlipCountProb G k t x := by
            refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hrewrite]
    refine tendsto_sum_finset Finset.univ fun x _ ↦ ?_
    exact ((summable_mul_gillespieFlipCountProb hM hcol ht x).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul (π x)
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- **Lemma 4 (Average number of flips, `flips`, `main.tex` L669–711)**:
When the starting state $x_{in}$ is sampled from the ground-state distribution $\pi$, the average
number of flips performed by Gillespie's algorithm in time $t \ge 0$ equals
$-t \langle \psi | F_{\mathsf{od}} | \psi \rangle$. -/
theorem lemma_average_flips [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ x_in : ι, realGroundStateDist ψ.ofLp x_in *
        expectedFlips (fixedNodeGenerator H ψ.ofLp) x_in t =
      -t * inner ℝ ψ ((fixedNodeOffDiag H ψ.ofLp).toEuclideanLin ψ) := by
  obtain ⟨hF, _, _, _, _⟩ := lemma_fixed_node hgs hpos
  have hgen := sum_pi_expectedFlips_eq (isMetzler_fixedNodeGenerator H ψ.ofLp)
    (sum_col_fixedNodeGenerator H ψ.ofLp) (fixedNodeGenerator_mulVec_pi hgs hpos) ht
  rw [hgen]
  have hinner_eq : ∑ x : ι, ∑ y : ι,
      genOffDiag (fixedNodeGenerator H ψ.ofLp) y x * realGroundStateDist ψ.ofLp x =
      -(inner ℝ ψ ((fixedNodeOffDiag H ψ.ofLp).toEuclideanLin ψ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    change ∑ x : ι, ∑ y : ι, genOffDiag (fixedNodeGenerator H ψ.ofLp) y x *
        realGroundStateDist ψ.ofLp x =
      -(∑ y : ι, (∑ x : ι, fixedNodeOffDiag H ψ.ofLp y x * ψ.ofLp x) * ψ.ofLp y)
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [genOffDiag_apply, fixedNodeOffDiag_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      rw [fixedNodeGenerator_apply_eq_formula hgs hpos hF y x,
        ite_eq_right_iff.mpr fun h ↦ (hxy h).elim, zero_sub, realGroundStateDist_apply, sq]
      have hx_ne : ψ.ofLp x ≠ 0 := hpos.apply x
      field_simp [hx_ne]
  rw [hinner_eq]
  ring

/-- Nonpositivity of $\langle \psi | F_{\mathsf{od}} | \psi \rangle$ (`main.tex` L677). -/
theorem fixedNodeOffDiag_quadForm_nonpos {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι} :
    inner ℝ ψ ((fixedNodeOffDiag H ψ.ofLp).toEuclideanLin ψ) ≤ 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ x : ι, (∑ y : ι, fixedNodeOffDiag H ψ.ofLp x y * ψ.ofLp y) * ψ.ofLp x ≤ 0
  refine Finset.sum_nonpos fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_nonpos fun y _ ↦ ?_
  rw [fixedNodeOffDiag_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    by_cases hp : 0 < ψ.ofLp x * H x y * ψ.ofLp y
    · rw [fixedNodeHamiltonian_apply_of_signPos hxy hp]; simp
    · rw [fixedNodeHamiltonian_apply_of_signNonpos hxy (not_lt.mp hp)]
      have hnp : ψ.ofLp x * H x y * ψ.ofLp y ≤ 0 := not_lt.mp hp
      linarith

end DysonSeries

end GillespieCore

end Papers.arxiv_2207_07044
