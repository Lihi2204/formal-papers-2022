module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Treanungkur Mal, "On Some Applications to
   the Newton--Raphson Method", arXiv:2211.07433 (v2), https://arxiv.org/abs/2211.07433.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07433.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Newton-Generated Partitions (`arXiv:2211.07433v2`)

Formalizes Section 2 (`newton.tex`, lines 138–257) of Treanungkur Mal, *On Some Applications to
the Newton--Raphson Method* (`arXiv:2211.07433v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Regularity and monotonicity API for $\mathscr{C}^2_{m, M}([a, b])$** (`C2NewtonClass`):
   continuity of $f$, $f'$, and $f''$ on $[a, b]$, interior differentiability, strict monotonicity
   and positivity of $f'$ on $[a, b]$, positivity of $f$ on $(a, b]$, root uniqueness at $a$, and
   Lagrange Taylor expansion on subintervals $[u, v] \subseteq [a, b]$.
2. **Newton-generated partition** (`lem:partition`): well-posedness of the Newton iterates
   $x_n \in (a, b]$, strict monotone decrease $x_{n+1} < x_n$, positivity of root errors $e_n$ and
   decrements $h_n$, convergence $x_n \to a$, $e_n \to 0$, $h_n \to 0$, and the pairwise disjoint
   half-open partition $[a, b] = \{a\} \cup \bigcup_{n=0}^{\infty} (x_{n+1}, x_n]$.
3. **Quadratic convergence estimates** (`prop: 2,1`): realization of $c = \min_{[a,b]} f' = f'(a)
   > 0$, the exact second-order error identity
   $e_{n+1} = \frac{f''(\xi_n)}{2 f'(x_n)} e_n^2$, and the quadratic bounds
   $e_{n+1} \le \frac{M}{2c} e_n^2$ and $h_{n+1} \le \frac{M}{2c} h_n^2$.

## Main results

- `C2NewtonClass` API: `C2NewtonClass.m_le_M`, `C2NewtonClass.M_pos`,
  `C2NewtonClass.continuousOn`, `C2NewtonClass.continuousOn_derivWithin`,
  `C2NewtonClass.continuousOn_iteratedDerivWithin_two`, `C2NewtonClass.hasDerivAt_of_mem_Ioo`,
  `C2NewtonClass.hasDerivAt_derivWithin_of_mem_Ioo`, `C2NewtonClass.strictMonoOn_derivWithin`,
  `C2NewtonClass.derivWithin_left_le`, `C2NewtonClass.derivWithin_pos`,
  `C2NewtonClass.pos_of_mem_Ioc`, `C2NewtonClass.eq_left_of_eq_zero`,
  `C2NewtonClass.taylor_lagrange_subinterval`.
- Newton-generated partition: `newtonIter_mem_Ioc`, `newtonIter_mem_Icc`, `newtonIter_succ_lt`,
  `newtonIter_strictAnti`, `newtonError_pos`, `newtonDecrement_pos`, `tendsto_newtonIter`,
  `tendsto_newtonError`, `tendsto_newtonDecrement`, `Icc_eq_singleton_union_iUnion_newtonIter`,
  `pairwise_disjoint_newtonIter_Ioc`, `left_notMem_iUnion_newtonIter_Ioc`,
  `existsUnique_newtonIter_Ioc_of_mem_Ioc`.
- Quadratic bounds: `isLeast_minDeriv`, `minDeriv_eq_derivWithin_left`, `minDeriv_pos`,
  `minDeriv_le_of_mem`, `exists_minDeriv_pos`, `newtonError_succ_eq`,
  `newtonError_succ_le_of_isLeast`, `newtonError_succ_le`, `newtonDecrement_succ_le_of_isLeast`,
  `newtonDecrement_succ_le`.

## References

- Treanungkur Mal, *On Some Applications to the Newton--Raphson Method*, `arXiv:2211.07433v2`,
  Section 2 (`newton.tex`, lines 138–257).
-/

public section

namespace Papers.arxiv_2211_07433

open Filter Set
open scoped Function Topology

/-! ### 1. Regularity and Monotonicity API for `C2NewtonClass` -/

namespace C2NewtonClass

section API

variable {f : ℝ → ℝ} {a b m M : ℝ}

/-- The lower second-derivative bound does not exceed the upper bound. -/
theorem m_le_M (hf : C2NewtonClass f a b m M) : m ≤ M :=
  let hmem := hf.second_deriv_mem a (left_mem_Icc.mpr hf.hab.le)
  hmem.1.trans hmem.2

/-- The upper second-derivative bound `M` is strictly positive. -/
theorem M_pos (hf : C2NewtonClass f a b m M) : 0 < M :=
  hf.hm_pos.trans_le hf.m_le_M

/-- A function in `C2NewtonClass` is continuous on `[a, b]`. -/
theorem continuousOn (hf : C2NewtonClass f a b m M) : ContinuousOn f (Icc a b) :=
  hf.contDiff.continuousOn

/-- The within-interval derivative `derivWithin f (Icc a b)` is continuous on `[a, b]`. -/
theorem continuousOn_derivWithin (hf : C2NewtonClass f a b m M) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
  hf.contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc hf.hab) (by norm_num)

/-- The within-interval second derivative `iteratedDerivWithin 2 f (Icc a b)` is continuous on
`[a, b]`. -/
theorem continuousOn_iteratedDerivWithin_two (hf : C2NewtonClass f a b m M) :
    ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc a b) :=
  hf.contDiff.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hf.hab)

/-- At every interior point `x ∈ (a, b)`, `f` has derivative `derivWithin f (Icc a b) x`. -/
theorem hasDerivAt_of_mem_Ioo (hf : C2NewtonClass f a b m M) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt f (derivWithin f (Icc a b) x) x := by
  have hdiff : DifferentiableOn ℝ f (Icc a b) := hf.contDiff.differentiableOn (by norm_num)
  exact (hdiff x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- At every interior point `x ∈ (a, b)`, `derivWithin f (Icc a b)` has derivative
`iteratedDerivWithin 2 f (Icc a b) x`. -/
theorem hasDerivAt_derivWithin_of_mem_Ioo (hf : C2NewtonClass f a b m M) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    HasDerivAt (derivWithin f (Icc a b)) (iteratedDerivWithin 2 f (Icc a b) x) x := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Icc a b)) (Icc a b) :=
    hf.contDiff.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hf.hab)
  rw [iteratedDerivWithin_one] at hdiff
  have hda := (hdiff x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have h2 : derivWithin (derivWithin f (Icc a b)) (Icc a b) x =
      iteratedDerivWithin 2 f (Icc a b) x := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rwa [h2] at hda

/-- Because `0 < m ≤ f''`, the derivative `derivWithin f (Icc a b)` is strictly increasing on
`[a, b]`. -/
theorem strictMonoOn_derivWithin (hf : C2NewtonClass f a b m M) :
    StrictMonoOn (derivWithin f (Icc a b)) (Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hf.continuousOn_derivWithin
    (f' := iteratedDerivWithin 2 f (Icc a b)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hf.hasDerivAt_derivWithin_of_mem_Ioo hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hf.hm_pos.trans_le (hf.second_deriv_mem x (Ioo_subset_Icc_self hx)).1

/-- The derivative on `[a, b]` attains its minimum at the left endpoint `a`. -/
theorem derivWithin_left_le (hf : C2NewtonClass f a b m M) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin f (Icc a b) a ≤ derivWithin f (Icc a b) x :=
  hf.strictMonoOn_derivWithin.monotoneOn (left_mem_Icc.mpr hf.hab.le) hx hx.1

/-- The derivative `derivWithin f (Icc a b) x` is strictly positive for all `x ∈ [a, b]`. -/
theorem derivWithin_pos (hf : C2NewtonClass f a b m M) {x : ℝ} (hx : x ∈ Icc a b) :
    0 < derivWithin f (Icc a b) x :=
  hf.deriv_left_pos.trans_le (hf.derivWithin_left_le hx)

/-- Values of `f` on `(a, b]` are strictly positive. -/
theorem pos_of_mem_Ioc (hf : C2NewtonClass f a b m M) {x : ℝ} (hx : x ∈ Ioc a b) : 0 < f x := by
  rw [← hf.root_left]
  exact hf.strictMono (left_mem_Icc.mpr hf.hab.le) (Ioc_subset_Icc_self hx) hx.1

/-- The left endpoint `a` is the unique root of `f` in `[a, b]`. -/
theorem eq_left_of_eq_zero (hf : C2NewtonClass f a b m M) {x : ℝ} (hx : x ∈ Icc a b)
    (hfx : f x = 0) : x = a := by
  by_contra hne
  have hpos : 0 < f x := hf.pos_of_mem_Ioc ⟨lt_of_le_of_ne hx.1 (Ne.symm hne), hx.2⟩
  linarith

/-- Second-order Lagrange Taylor expansion of `f u` around `v` for `u < v` in `[a, b]`. -/
theorem taylor_lagrange_subinterval (hf : C2NewtonClass f a b m M) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
    ∃ ξ ∈ Ioo u v,
      f u - f v - derivWithin f (Icc a b) v * (u - v) =
        (1 / 2) * iteratedDerivWithin 2 f (Icc a b) ξ * (u - v) ^ 2 := by
  have huv_sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have huIcc : uIcc v u = Icc u v := uIcc_of_ge huv.le
  have huIoo : uIoo v u = Ioo u v := uIoo_of_ge huv.le
  have hcont2 : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) f (uIcc v u) := by
    rw [huIcc]
    exact (hf.contDiff.mono huv_sub).of_le (by norm_num)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) huv.ne' hcont2
  rw [huIoo] at hξ_mem
  have hderiv_v : derivWithin f (Icc u v) v = derivWithin f (Icc a b) v := by
    have hdiff : DifferentiableWithinAt ℝ f (Icc a b) v :=
      hf.contDiff.differentiableOn (by norm_num) v hv
    exact (hdiff.hasDerivWithinAt.mono huv_sub).derivWithin
      (uniqueDiffOn_Icc huv v (right_mem_Icc.mpr huv.le))
  have htaylor :
      taylorWithinEval f 1 (uIcc v u) v u = f v + derivWithin f (Icc a b) v * (u - v) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one,
      iteratedDerivWithin_one, huIcc, hderiv_v]
    ring
  have hξ_ab : ξ ∈ Icc a b := huv_sub (Ioo_subset_Icc_self hξ_mem)
  have hξ_nhds : Icc a b ∈ 𝓝 ξ :=
    Icc_mem_nhds (hu.1.trans_lt hξ_mem.1) (hξ_mem.2.trans_le hv.2)
  have hsecond : iteratedDeriv (1 + 1) f ξ = iteratedDerivWithin 2 f (Icc a b) ξ := by
    have hca : ContDiffAt ℝ 2 f ξ := hf.contDiff.contDiffAt hξ_nhds
    exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hf.hab) hca hξ_ab).symm
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [htaylor, hsecond] at hξ_eq
  norm_num at hξ_eq
  linarith

end API

end C2NewtonClass

/-! ### 2. Newton-Generated Partition -/

section Partition

variable {f : ℝ → ℝ} {a b m M : ℝ}

/-- Every Newton iterate `x_n` stays inside the half-open interval `(a, b]`. -/
theorem newtonIter_mem_Ioc (hf : C2NewtonClass f a b m M) (n : ℕ) :
    newtonIter f a b n ∈ Ioc a b := by
  induction n with
  | zero =>
    rw [newtonIter_zero]
    exact ⟨hf.hab, le_rfl⟩
  | succ n ih =>
    have hx_Icc : newtonIter f a b n ∈ Icc a b := Ioc_subset_Icc_self ih
    have hfx_pos : 0 < f (newtonIter f a b n) := hf.pos_of_mem_Ioc ih
    have hdx_pos : 0 < derivWithin f (Icc a b) (newtonIter f a b n) :=
      hf.derivWithin_pos hx_Icc
    have hstep_pos : 0 < f (newtonIter f a b n) / derivWithin f (Icc a b) (newtonIter f a b n) :=
      div_pos hfx_pos hdx_pos
    have hle_b : newtonIter f a b (n + 1) ≤ b := by
      rw [newtonIter_succ]
      linarith [ih.2]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hf.taylor_lagrange_subinterval
      (left_mem_Icc.mpr hf.hab.le) hx_Icc ih.1
    have hξ_Icc : ξ ∈ Icc a b := ⟨hξ_mem.1.le, hξ_mem.2.le.trans ih.2⟩
    have hf2_pos : 0 < iteratedDerivWithin 2 f (Icc a b) ξ :=
      hf.hm_pos.trans_le (hf.second_deriv_mem ξ hξ_Icc).1
    have hrem_pos :
        0 < (1 / 2) * iteratedDerivWithin 2 f (Icc a b) ξ * (a - newtonIter f a b n) ^ 2 := by
      positivity [sub_ne_zero.mpr ih.1.ne]
    have hmul_gt : f (newtonIter f a b n) <
        derivWithin f (Icc a b) (newtonIter f a b n) * (newtonIter f a b n - a) := by
      rw [hf.root_left] at hξ_eq
      linarith
    have hdiv_lt :
        f (newtonIter f a b n) / derivWithin f (Icc a b) (newtonIter f a b n) <
          newtonIter f a b n - a :=
      (div_lt_iff₀' hdx_pos).mpr hmul_gt
    have ha_lt : a < newtonIter f a b (n + 1) := by
      rw [newtonIter_succ]
      linarith
    exact ⟨ha_lt, hle_b⟩

/-- Every Newton iterate `x_n` lies in the closed interval `[a, b]`. -/
theorem newtonIter_mem_Icc (hf : C2NewtonClass f a b m M) (n : ℕ) :
    newtonIter f a b n ∈ Icc a b :=
  Ioc_subset_Icc_self (newtonIter_mem_Ioc hf n)

/-- Each Newton step strictly decreases the iterate: `x_{n+1} < x_n`. -/
theorem newtonIter_succ_lt (hf : C2NewtonClass f a b m M) (n : ℕ) :
    newtonIter f a b (n + 1) < newtonIter f a b n := by
  have hx : newtonIter f a b n ∈ Ioc a b := newtonIter_mem_Ioc hf n
  have hpos : 0 < f (newtonIter f a b n) / derivWithin f (Icc a b) (newtonIter f a b n) :=
    div_pos (hf.pos_of_mem_Ioc hx) (hf.derivWithin_pos (Ioc_subset_Icc_self hx))
  rw [newtonIter_succ]
  linarith

/-- The sequence of Newton iterates `n ↦ x_n` is strictly antitone. -/
theorem newtonIter_strictAnti (hf : C2NewtonClass f a b m M) :
    StrictAnti (newtonIter f a b) :=
  strictAnti_nat_of_succ_lt (newtonIter_succ_lt hf)

/-- Every Newton root error `e_n = x_n - a` is strictly positive. -/
theorem newtonError_pos (hf : C2NewtonClass f a b m M) (n : ℕ) :
    0 < newtonError f a b n := by
  rw [newtonError_def, sub_pos]
  exact (newtonIter_mem_Ioc hf n).1

/-- Every Newton decrement `h_n = x_n - x_{n+1}` is strictly positive. -/
theorem newtonDecrement_pos (hf : C2NewtonClass f a b m M) (n : ℕ) :
    0 < newtonDecrement f a b n := by
  rw [newtonDecrement_def, sub_pos]
  exact newtonIter_succ_lt hf n

/-- The Newton iterates converge to the left root `a` as `n → ∞`. -/
theorem tendsto_newtonIter (hf : C2NewtonClass f a b m M) :
    Tendsto (newtonIter f a b) atTop (𝓝 a) := by
  have hbdd : BddBelow (range (newtonIter f a b)) :=
    ⟨a, forall_mem_range.mpr fun n ↦ (newtonIter_mem_Ioc hf n).1.le⟩
  set L : ℝ := ⨅ n, newtonIter f a b n
  have hL : Tendsto (newtonIter f a b) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (newtonIter_strictAnti hf).antitone hbdd
  have hL_mem : L ∈ Icc a b := by
    refine ⟨le_ciInf fun n ↦ (newtonIter_mem_Ioc hf n).1.le, ?_⟩
    simpa only [newtonIter_zero] using ciInf_le hbdd 0
  have hL_within : Tendsto (newtonIter f a b) atTop (𝓝[Icc a b] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL
      (Eventually.of_forall fun n ↦ newtonIter_mem_Icc hf n)
  have hf_lim : Tendsto (fun n ↦ f (newtonIter f a b n)) atTop (𝓝 (f L)) :=
    (hf.continuousOn.continuousWithinAt hL_mem).tendsto.comp hL_within
  have hfd_lim :
      Tendsto (fun n ↦ derivWithin f (Icc a b) (newtonIter f a b n)) atTop
        (𝓝 (derivWithin f (Icc a b) L)) :=
    (hf.continuousOn_derivWithin.continuousWithinAt hL_mem).tendsto.comp hL_within
  have hdL_ne : derivWithin f (Icc a b) L ≠ 0 := (hf.derivWithin_pos hL_mem).ne'
  have hstep_lim :
      Tendsto (fun n ↦ newtonIter f a b (n + 1)) atTop
        (𝓝 (L - f L / derivWithin f (Icc a b) L)) := by
    simp_rw [newtonIter_succ]
    exact hL.sub (hf_lim.div hfd_lim hdL_ne)
  have hsucc_lim : Tendsto (fun n ↦ newtonIter f a b (n + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have h_eq : L - f L / derivWithin f (Icc a b) L = L :=
    tendsto_nhds_unique hstep_lim hsucc_lim
  have hfL : f L = 0 := by
    have hdiv : f L / derivWithin f (Icc a b) L = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hdL_ne
  rwa [hf.eq_left_of_eq_zero hL_mem hfL] at hL

/-- The Newton root errors `e_n = x_n - a` converge to `0`. -/
theorem tendsto_newtonError (hf : C2NewtonClass f a b m M) :
    Tendsto (newtonError f a b) atTop (𝓝 0) := by
  have hsub : newtonError f a b = fun n ↦ newtonIter f a b n - a := by
    ext n
    exact newtonError_def f a b n
  rw [hsub]
  simpa only [sub_self] using (tendsto_newtonIter hf).sub_const a

/-- The Newton decrements `h_n = x_n - x_{n+1}` converge to `0`. -/
theorem tendsto_newtonDecrement (hf : C2NewtonClass f a b m M) :
    Tendsto (newtonDecrement f a b) atTop (𝓝 0) := by
  have hsub :
      newtonDecrement f a b = fun n ↦ newtonIter f a b n - newtonIter f a b (n + 1) := by
    ext n
    exact newtonDecrement_def f a b n
  have hsucc : Tendsto (fun n ↦ newtonIter f a b (n + 1)) atTop (𝓝 a) :=
    (tendsto_newtonIter hf).comp (tendsto_add_atTop_nat 1)
  rw [hsub]
  simpa only [sub_self] using (tendsto_newtonIter hf).sub hsucc

/-- The Newton iterates partition `[a, b]` as `{a} ∪ ⋃ n, (x_{n+1}, x_n]`. -/
theorem Icc_eq_singleton_union_iUnion_newtonIter (hf : C2NewtonClass f a b m M) :
    Icc a b = {a} ∪ ⋃ n : ℕ, Ioc (newtonIter f a b (n + 1)) (newtonIter f a b n) := by
  ext x
  constructor
  · intro hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact Or.inl rfl
    · right
      rw [mem_iUnion]
      classical
      have hex : ∃ m : ℕ, newtonIter f a b m < x :=
        ((tendsto_newtonIter hf).eventually (Iio_mem_nhds hax)).exists
      set m : ℕ := Nat.find hex with hm_def
      have hm_lt : newtonIter f a b m < x := hm_def ▸ Nat.find_spec hex
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, newtonIter_zero] at hm_lt
        exact not_lt_of_ge hx.2 hm_lt
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      rw [Nat.succ_eq_add_one] at hn
      refine ⟨n, hn ▸ hm_lt, le_of_not_gt fun hlt ↦ ?_⟩
      exact Nat.find_min hex (by rw [← hm_def, hn]; exact Nat.lt_succ_self n) hlt
  · intro hx
    rcases hx with rfl | hx
    · exact left_mem_Icc.mpr hf.hab.le
    · rw [mem_iUnion] at hx
      obtain ⟨n, hxn⟩ := hx
      exact ⟨(newtonIter_mem_Ioc hf (n + 1)).1.le.trans hxn.1.le,
        hxn.2.trans (newtonIter_mem_Ioc hf n).2⟩

/-- The partition intervals `(x_{n+1}, x_n]` are pairwise disjoint. -/
theorem pairwise_disjoint_newtonIter_Ioc (hf : C2NewtonClass f a b m M) :
    Pairwise (Disjoint on fun n ↦ Ioc (newtonIter f a b (n + 1)) (newtonIter f a b n)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hle : newtonIter f a b j ≤ newtonIter f a b (i + 1) :=
      (newtonIter_strictAnti hf).antitone h
    exact not_lt_of_ge (hxj.2.trans hle) hxi.1
  · refine Set.disjoint_right.mpr fun x hxj hxi ↦ ?_
    have hle : newtonIter f a b i ≤ newtonIter f a b (j + 1) :=
      (newtonIter_strictAnti hf).antitone h
    exact not_lt_of_ge (hxi.2.trans hle) hxj.1

/-- The left endpoint `a` does not belong to any partition cell `(x_{n+1}, x_n]`. -/
theorem left_notMem_iUnion_newtonIter_Ioc (hf : C2NewtonClass f a b m M) :
    a ∉ ⋃ n : ℕ, Ioc (newtonIter f a b (n + 1)) (newtonIter f a b n) := by
  simp only [mem_iUnion, mem_Ioc, not_exists, not_and]
  intro n hlt _
  exact absurd hlt (not_lt_of_ge (newtonIter_mem_Ioc hf (n + 1)).1.le)

/-- Every point `x ∈ (a, b]` lies in a unique Newton partition interval `(x_{n+1}, x_n]`. -/
theorem existsUnique_newtonIter_Ioc_of_mem_Ioc (hf : C2NewtonClass f a b m M) {x : ℝ}
    (hx : x ∈ Ioc a b) :
    ∃! n : ℕ, x ∈ Ioc (newtonIter f a b (n + 1)) (newtonIter f a b n) := by
  have hx_Icc : x ∈ Icc a b := Ioc_subset_Icc_self hx
  rw [Icc_eq_singleton_union_iUnion_newtonIter hf] at hx_Icc
  rcases hx_Icc with hx_eq | hx_union
  · exact absurd hx_eq hx.1.ne'
  · rw [mem_iUnion] at hx_union
    obtain ⟨n, hn⟩ := hx_union
    refine ⟨n, hn, fun k hk ↦ ?_⟩
    by_contra hkne
    exact (pairwise_disjoint_newtonIter_Ioc hf hkne).notMem_of_mem_left hk hn

end Partition

/-! ### 3. Quadratic Error and Decrement Bounds -/

section QuadraticBounds

variable {f : ℝ → ℝ} {a b m M : ℝ}

/-- The infimum `minDeriv f a b` of `derivWithin f (Icc a b)` on `[a, b]` equals the left
endpoint derivative `derivWithin f (Icc a b) a`. -/
theorem minDeriv_eq_derivWithin_left (hf : C2NewtonClass f a b m M) :
    minDeriv f a b = derivWithin f (Icc a b) a := by
  have hleast :
      IsLeast (derivWithin f (Icc a b) '' Icc a b) (derivWithin f (Icc a b) a) := by
    refine ⟨mem_image_of_mem _ (left_mem_Icc.mpr hf.hab.le), ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hf.derivWithin_left_le hx
  rw [minDeriv_def]
  exact hleast.csInf_eq

/-- The minimum derivative `minDeriv f a b` is attained on `derivWithin f (Icc a b) '' Icc a b`. -/
theorem isLeast_minDeriv (hf : C2NewtonClass f a b m M) :
    IsLeast (derivWithin f (Icc a b) '' Icc a b) (minDeriv f a b) := by
  rw [minDeriv_eq_derivWithin_left hf]
  refine ⟨mem_image_of_mem _ (left_mem_Icc.mpr hf.hab.le), ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hf.derivWithin_left_le hx

/-- The minimum derivative `minDeriv f a b` is strictly positive. -/
theorem minDeriv_pos (hf : C2NewtonClass f a b m M) : 0 < minDeriv f a b := by
  rw [minDeriv_eq_derivWithin_left hf]
  exact hf.deriv_left_pos

/-- For every `x ∈ [a, b]`, `minDeriv f a b ≤ derivWithin f (Icc a b) x`. -/
theorem minDeriv_le_of_mem (hf : C2NewtonClass f a b m M) {x : ℝ} (hx : x ∈ Icc a b) :
    minDeriv f a b ≤ derivWithin f (Icc a b) x :=
  (isLeast_minDeriv hf).2 (mem_image_of_mem _ hx)

/-- There exists a strictly positive minimum `c > 0` of `derivWithin f (Icc a b)` on `[a, b]`. -/
theorem exists_minDeriv_pos (hf : C2NewtonClass f a b m M) :
    ∃ c > 0, IsLeast (derivWithin f (Icc a b) '' Icc a b) c :=
  ⟨minDeriv f a b, minDeriv_pos hf, isLeast_minDeriv hf⟩

/-- Exact Lagrange remainder identity for the Newton root error `e_{n+1}`. -/
theorem newtonError_succ_eq (hf : C2NewtonClass f a b m M) (n : ℕ) :
    ∃ ξ ∈ Ioo a (newtonIter f a b n),
      newtonError f a b (n + 1) =
        (iteratedDerivWithin 2 f (Icc a b) ξ /
          (2 * derivWithin f (Icc a b) (newtonIter f a b n))) *
          newtonError f a b n ^ 2 := by
  have hxn_Ioc : newtonIter f a b n ∈ Ioc a b := newtonIter_mem_Ioc hf n
  have hxn_Icc : newtonIter f a b n ∈ Icc a b := Ioc_subset_Icc_self hxn_Ioc
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hf.taylor_lagrange_subinterval
    (left_mem_Icc.mpr hf.hab.le) hxn_Icc hxn_Ioc.1
  have hdx_ne : derivWithin f (Icc a b) (newtonIter f a b n) ≠ 0 :=
    (hf.derivWithin_pos hxn_Icc).ne'
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [newtonError_def, newtonIter_succ, newtonError_def]
  rw [hf.root_left] at hξ_eq
  have hfx :
      f (newtonIter f a b n) =
        derivWithin f (Icc a b) (newtonIter f a b n) * (newtonIter f a b n - a) -
          (1 / 2) * iteratedDerivWithin 2 f (Icc a b) ξ * (newtonIter f a b n - a) ^ 2 := by
    linarith
  rw [hfx]
  field_simp [hdx_ne]
  ring

/-- Quadratic error bound `e_{n+1} ≤ (M / (2 * c)) * e_n ^ 2` for any least derivative `c`. -/
theorem newtonError_succ_le_of_isLeast (hf : C2NewtonClass f a b m M) {c : ℝ}
    (hc : IsLeast (derivWithin f (Icc a b) '' Icc a b) c) (n : ℕ) :
    newtonError f a b (n + 1) ≤ (M / (2 * c)) * newtonError f a b n ^ 2 := by
  obtain ⟨y, hy, rfl⟩ := hc.1
  have hc_pos : 0 < derivWithin f (Icc a b) y := hf.derivWithin_pos hy
  have hxn_Icc : newtonIter f a b n ∈ Icc a b := newtonIter_mem_Icc hf n
  have hc_le : derivWithin f (Icc a b) y ≤ derivWithin f (Icc a b) (newtonIter f a b n) :=
    hc.2 (mem_image_of_mem _ hxn_Icc)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := newtonError_succ_eq hf n
  have hξ_Icc : ξ ∈ Icc a b := ⟨hξ_mem.1.le, hξ_mem.2.le.trans hxn_Icc.2⟩
  have hf2_le : iteratedDerivWithin 2 f (Icc a b) ξ ≤ M :=
    (hf.second_deriv_mem ξ hξ_Icc).2
  have hf2_pos : 0 < iteratedDerivWithin 2 f (Icc a b) ξ :=
    hf.hm_pos.trans_le (hf.second_deriv_mem ξ hξ_Icc).1
  have hM_nonneg : 0 ≤ M := hf.M_pos.le
  rw [hξ_eq]
  gcongr

/-- Quadratic error bound `e_{n+1} ≤ (M / (2 * minDeriv f a b)) * e_n ^ 2`. -/
theorem newtonError_succ_le (hf : C2NewtonClass f a b m M) (n : ℕ) :
    newtonError f a b (n + 1) ≤ (M / (2 * minDeriv f a b)) * newtonError f a b n ^ 2 :=
  newtonError_succ_le_of_isLeast hf (isLeast_minDeriv hf) n

/-- Quadratic decrement bound `h_{n+1} ≤ (M / (2 * c)) * h_n ^ 2` for any least derivative `c`. -/
theorem newtonDecrement_succ_le_of_isLeast (hf : C2NewtonClass f a b m M) {c : ℝ}
    (hc : IsLeast (derivWithin f (Icc a b) '' Icc a b) c) (n : ℕ) :
    newtonDecrement f a b (n + 1) ≤ (M / (2 * c)) * newtonDecrement f a b n ^ 2 := by
  obtain ⟨y, hy, rfl⟩ := hc.1
  have hc_pos : 0 < derivWithin f (Icc a b) y := hf.derivWithin_pos hy
  have hxn_Icc : newtonIter f a b n ∈ Icc a b := newtonIter_mem_Icc hf n
  have hxnp1_Icc : newtonIter f a b (n + 1) ∈ Icc a b := newtonIter_mem_Icc hf (n + 1)
  have hc_le :
      derivWithin f (Icc a b) y ≤ derivWithin f (Icc a b) (newtonIter f a b (n + 1)) :=
    hc.2 (mem_image_of_mem _ hxnp1_Icc)
  obtain ⟨η, hη_mem, hη_eq⟩ := hf.taylor_lagrange_subinterval
    hxnp1_Icc hxn_Icc (newtonIter_succ_lt hf n)
  have hη_Icc : η ∈ Icc a b :=
    ⟨hxnp1_Icc.1.trans hη_mem.1.le, hη_mem.2.le.trans hxn_Icc.2⟩
  have hdx_ne : derivWithin f (Icc a b) (newtonIter f a b n) ≠ 0 :=
    (hf.derivWithin_pos hxn_Icc).ne'
  have hlin :
      f (newtonIter f a b n) +
          derivWithin f (Icc a b) (newtonIter f a b n) *
            (newtonIter f a b (n + 1) - newtonIter f a b n) = 0 := by
    rw [newtonIter_succ]
    field_simp [hdx_ne]
    ring
  have hfxnp1 :
      f (newtonIter f a b (n + 1)) =
        (1 / 2) * iteratedDerivWithin 2 f (Icc a b) η * newtonDecrement f a b n ^ 2 := by
    have hsq :
        (newtonIter f a b (n + 1) - newtonIter f a b n) ^ 2 = newtonDecrement f a b n ^ 2 := by
      rw [newtonDecrement_def]
      ring
    rw [hsq] at hη_eq
    linarith
  have hf2_le : iteratedDerivWithin 2 f (Icc a b) η ≤ M :=
    (hf.second_deriv_mem η hη_Icc).2
  have hM_nonneg : 0 ≤ M := hf.M_pos.le
  rw [newtonDecrement_eq_div, hfxnp1]
  have hle_num :
      (1 / 2) * iteratedDerivWithin 2 f (Icc a b) η * newtonDecrement f a b n ^ 2 ≤
        (1 / 2) * M * newtonDecrement f a b n ^ 2 := by
    gcongr
  have hle_div :
      ((1 / 2) * iteratedDerivWithin 2 f (Icc a b) η * newtonDecrement f a b n ^ 2) /
          derivWithin f (Icc a b) (newtonIter f a b (n + 1)) ≤
        ((1 / 2) * M * newtonDecrement f a b n ^ 2) / derivWithin f (Icc a b) y := by
    refine div_le_div₀ (by positivity) hle_num hc_pos hc_le
  refine hle_div.trans_eq ?_
  ring

/-- Quadratic decrement bound `h_{n+1} ≤ (M / (2 * minDeriv f a b)) * h_n ^ 2`. -/
theorem newtonDecrement_succ_le (hf : C2NewtonClass f a b m M) (n : ℕ) :
    newtonDecrement f a b (n + 1) ≤ (M / (2 * minDeriv f a b)) * newtonDecrement f a b n ^ 2 :=
  newtonDecrement_succ_le_of_isLeast hf (isLeast_minDeriv hf) n

end QuadraticBounds

end Papers.arxiv_2211_07433
