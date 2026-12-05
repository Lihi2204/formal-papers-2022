module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song He,
   "Spectral Radius of Biased Random Walks on Regular Trees", arXiv:2207.06685 (v1),
   https://arxiv.org/abs/2207.06685. Original paper copyright (c) 2022 Song He, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2207_06685.ReturnAsymptotics

/-!
# Counterexamples for Source Statement Discrepancies

Compiling counterexamples on genuine carriers satisfying all standing assumptions of Song He,
*Spectral Radius of Biased Random Walks on Regular Trees* (`arXiv:2207.06685v1`,
`Spectral.tex`):

1. **Sphere cardinality submultiplicativity (`Spectral.tex`, line 181)**: on the locally finite,
   connected, infinite graph `plantedRegularTreeThree` obtained by attaching a root `none` of
   degree `1` to `regularTreeRoot 3` in `regularTreeGraph 3`, $M_1 = 1$ and $M_2 = 3 > M_1^2$.
2. **First-return prefactor in Eq. (1.2) (`Spectral.tex`, lines 204–209 & 295)**:
   on `regularTreeGraph 3` (`d = 3`, $\lambda = 1$), the true prefactor is $\frac{3}{8\sqrt{\pi}}$
   rather than $\frac{1}{\sqrt{\pi}}$ (ratio $\frac{3}{8} \ne 1$).
3. **Transient return prefactor in Eq. (1.3) (`Spectral.tex`, lines 215 & 413–420)**:
   on `regularTreeGraph 3` (`d = 3`, $\lambda = 1$), the true prefactor is $\frac{6}{\sqrt{\pi}}$
   rather than $\frac{1}{32\sqrt{2\pi}}$ (ratio $192\sqrt{2} \ne 1$).
4. **Derivative formula in Remark 1.3 (`Spectral.tex`, lines 239–244)**: at `d = 3` and
   $\lambda = 1$, the true derivative of $\rho_{\mathbb{T}_3}$ is $\frac{\sqrt{2}}{9}$, whereas the
   text's swapped formula evaluates to $3\sqrt{2} \ne \frac{\sqrt{2}}{9}$.

## Main declarations

- `Papers.arxiv_2207_06685.plantedRegularTreeThree`,
  `Papers.arxiv_2207_06685.plantedRegularTreeThree_counterexample_submultiplicative`
- `Papers.arxiv_2207_06685.regularTreeGraph_three_counterexample_firstReturn_prefactor`
- `Papers.arxiv_2207_06685.regularTreeGraph_three_counterexample_transProbPow_prefactor`
- `Papers.arxiv_2207_06685.regularTreeGraph_three_counterexample_remark13_deriv`

## Source correspondence

Corresponds to `README.md#formalization-notes` and `Spectral.tex`
(`arXiv:2207.06685v1`, lines 181, 204–209, 215, 239–244, 295, and 413–420); the
corresponding repaired results are proved in `BiasedWalk`, `RadialCatalan`, `MainTheorems`, and
`ReturnAsymptotics`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06685

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology Asymptotics

/-! ### 1. Counterexample to Universal Sphere-Size Submultiplicativity (`Spectral.tex`, line 181) -/

/-- Locally finite, connected, infinite rooted graph on `Option (RegularTreeVertex 3)` obtained
by attaching a single stem edge from root `none` to `some (regularTreeRoot 3)` in
`regularTreeGraph 3`. -/
def plantedRegularTreeThree : SimpleGraph (Option (RegularTreeVertex 3)) where
  Adj x y := match x, y with
    | none, some w => w = regularTreeRoot 3
    | some v, none => v = regularTreeRoot 3
    | some v, some w => (regularTreeGraph 3).Adj v w
    | none, none => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | none => exact h
    | some v => exact (regularTreeGraph 3).loopless.irrefl v h⟩

/-- Definitional unfolding of `Papers.arxiv_2207_06685.plantedRegularTreeThree`. -/
lemma plantedRegularTreeThree_adj_iff (x y : Option (RegularTreeVertex 3)) :
    plantedRegularTreeThree.Adj x y ↔
      match x, y with
      | none, some w => w = regularTreeRoot 3
      | some v, none => v = regularTreeRoot 3
      | some v, some w => (regularTreeGraph 3).Adj v w
      | none, none => False := Iff.rfl

/-- Local finiteness of `Papers.arxiv_2207_06685.plantedRegularTreeThree`. -/
@[instance_reducible]
noncomputable instance instLocallyFinitePlantedRegularTreeThree :
    plantedRegularTreeThree.LocallyFinite := fun u ↦ by
  classical
  cases u with
  | none =>
    refine Fintype.ofFinset {some (regularTreeRoot 3)} fun y ↦ ?_
    rw [Finset.mem_singleton, mem_neighborSet, plantedRegularTreeThree_adj_iff]
    cases y with
    | none => simp
    | some w => simp only [Option.some.injEq]
  | some v =>
    by_cases hv : v = regularTreeRoot 3
    · subst hv
      let S : Finset (Option (RegularTreeVertex 3)) :=
        insert none (((regularTreeGraph 3).neighborFinset (regularTreeRoot 3)).image some)
      refine Fintype.ofFinset S fun y ↦ ?_
      rw [mem_neighborSet, plantedRegularTreeThree_adj_iff]
      cases y with
      | none =>
        simp only [S, Finset.mem_insert, true_or]
      | some w =>
        simp only [S, Finset.mem_insert, Finset.mem_image, Option.some.injEq, reduceCtorEq,
          false_or]
        exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ((regularTreeGraph 3).mem_neighborFinset _ _).mp ha,
          fun h ↦ ⟨w, ((regularTreeGraph 3).mem_neighborFinset _ _).mpr h, rfl⟩⟩
    · let S : Finset (Option (RegularTreeVertex 3)) :=
        ((regularTreeGraph 3).neighborFinset v).image some
      refine Fintype.ofFinset S fun y ↦ ?_
      rw [mem_neighborSet, plantedRegularTreeThree_adj_iff]
      cases y with
      | none =>
        simp only [S, Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
        exact hv
      | some w =>
        simp only [S, Finset.mem_image, Option.some.injEq]
        exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ((regularTreeGraph 3).mem_neighborFinset _ _).mp ha,
          fun h ↦ ⟨w, ((regularTreeGraph 3).mem_neighborFinset _ _).mpr h, rfl⟩⟩

private lemma plantedRegularTreeThree_connected : plantedRegularTreeThree.Connected := by
  let incl : regularTreeGraph 3 →g plantedRegularTreeThree :=
    ⟨some, fun {u v} h ↦ by rw [plantedRegularTreeThree_adj_iff]; exact h⟩
  have hreach_root : ∀ x : Option (RegularTreeVertex 3),
      plantedRegularTreeThree.Reachable none x := by
    intro x
    cases x with
    | none => exact Reachable.refl none
    | some v =>
      have h1 : plantedRegularTreeThree.Reachable none (some (regularTreeRoot 3)) :=
        Adj.reachable (by rw [plantedRegularTreeThree_adj_iff])
      have h2 : (regularTreeGraph 3).Reachable (regularTreeRoot 3) v :=
        connected_regularTreeGraph 3 (regularTreeRoot 3) v
      exact h1.trans (h2.map incl)
  exact ⟨fun u v ↦ (hreach_root u).symm.trans (hreach_root v)⟩

private lemma plantedRegularTreeThree_infinite : Infinite (Option (RegularTreeVertex 3)) := by
  have _ : Infinite (RegularTreeVertex 3) := infinite_regularTreeVertex (by decide : 2 ≤ 3)
  infer_instance

/-- **Counterexample (`Spectral.tex`, line 181)**: `plantedRegularTreeThree` rooted at `none`
satisfies all standing graph hypotheses (`LocallyFinite`, `Connected`, `Infinite`, and `0 < degree`
at the root), yet $M_1 = 1$ and $M_2 = 3 > 1 \cdot 1 = M_1^2$. -/
theorem plantedRegularTreeThree_counterexample_submultiplicative :
    plantedRegularTreeThree.Connected ∧
      Infinite (Option (RegularTreeVertex 3)) ∧
      0 < plantedRegularTreeThree.degree none ∧
      (plantedRegularTreeThree.metricSphere none 1).ncard = 1 ∧
      (plantedRegularTreeThree.metricSphere none 2).ncard = 3 ∧
      ¬ ((plantedRegularTreeThree.metricSphere none (1 + 1)).ncard ≤
          (plantedRegularTreeThree.metricSphere none 1).ncard *
            (plantedRegularTreeThree.metricSphere none 1).ncard) := by
  classical
  have hconn := plantedRegularTreeThree_connected
  have hinf := plantedRegularTreeThree_infinite
  have hadj0 : plantedRegularTreeThree.Adj none (some (regularTreeRoot 3)) := by
    rw [plantedRegularTreeThree_adj_iff]
  have hdeg_pos : 0 < plantedRegularTreeThree.degree none :=
    Finset.card_pos.mpr ⟨some (regularTreeRoot 3),
      (plantedRegularTreeThree.mem_neighborFinset _ _).mpr hadj0⟩
  have hs1 : plantedRegularTreeThree.metricSphere none 1 = {some (regularTreeRoot 3)} := by
    ext x
    rw [mem_metricSphere_iff, Nat.cast_one, edist_eq_one_iff_adj, Set.mem_singleton_iff,
      plantedRegularTreeThree_adj_iff]
    cases x with
    | none => simp
    | some w => simp only [Option.some.injEq]
  have hcard1 : (plantedRegularTreeThree.metricSphere none 1).ncard = 1 := by
    rw [hs1, Set.ncard_singleton]
  have hs2 : plantedRegularTreeThree.metricSphere none 2 =
      ((regularTreeGraph 3).neighborFinset (regularTreeRoot 3)).image some := by
    ext x
    rw [mem_metricSphere_iff, Nat.cast_ofNat, edist_eq_two_iff, Finset.mem_coe, Finset.mem_image]
    cases x with
    | none => simp
    | some w =>
      constructor
      · rintro ⟨_, hnot, y, hy⟩
        rw [mem_commonNeighbors] at hy
        rcases hy with ⟨hy1, hy2⟩
        cases y with
        | none =>
          exfalso
          exact hnot (by
            have hw : w = regularTreeRoot 3 := by
              simpa [plantedRegularTreeThree_adj_iff] using hy2.symm
            rw [hw]
            exact hadj0)
        | some u =>
          have hu : u = regularTreeRoot 3 := by
            simpa [plantedRegularTreeThree_adj_iff] using hy1
          subst hu
          exact ⟨w, ((regularTreeGraph 3).mem_neighborFinset _ _).mpr
            (by simpa [plantedRegularTreeThree_adj_iff] using hy2.symm), rfl⟩
      · rintro ⟨v, hv, hvw⟩
        have hv' : v = w := Option.some_injective _ hvw
        subst hv'
        have hadj3 : (regularTreeGraph 3).Adj (regularTreeRoot 3) v :=
          ((regularTreeGraph 3).mem_neighborFinset _ _).mp hv
        refine ⟨Option.some_ne_none _ |>.symm, ?_, some (regularTreeRoot 3), ?_⟩
        · intro hna
          have heq : v = regularTreeRoot 3 := by simpa [plantedRegularTreeThree_adj_iff] using hna
          exact (regularTreeGraph 3).ne_of_adj hadj3 heq.symm
        · rw [mem_commonNeighbors]
          exact ⟨hadj0, by simpa [plantedRegularTreeThree_adj_iff] using hadj3.symm⟩
  have hcard2 : (plantedRegularTreeThree.metricSphere none 2).ncard = 3 := by
    rw [hs2, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (Option.some_injective (α := RegularTreeVertex 3)),
      (regularTreeGraph 3).card_neighborFinset_eq_degree, degree_regularTreeGraph 3]
  refine ⟨hconn, hinf, hdeg_pos, hcard1, hcard2, ?_⟩
  rw [show 1 + 1 = 2 by omega, hcard2, hcard1]
  omega


/-! ### 2. Counterexamples to Claimed Asymptotic Constants and Derivative Formula -/

private lemma not_isEquivalent_of_tendsto_mul_ne {f g : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hf1 : f ~[atTop] fun n ↦ c₁ * g n)
    (hg_ev : ∀ᶠ n : ℕ in atTop, g n ≠ 0) :
    ¬ (f ~[atTop] fun n ↦ c₂ * g n) := by
  intro hf2
  have hratio : (fun n : ℕ ↦ c₁ * g n) ~[atTop] fun n : ℕ ↦ c₂ * g n := hf1.symm.trans hf2
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one
    (hg_ev.mono fun n hn ↦ mul_ne_zero hc₂ hn)).mp hratio
  have hconst : Tendsto (fun _ : ℕ ↦ c₁ / c₂) atTop (𝓝 1) := by
    refine htend.congr' ?_
    filter_upwards [hg_ev] with n hn
    dsimp only [Pi.div_apply]
    field_simp [hn, hc₂]
  have heq : c₁ / c₂ = 1 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact hne ((div_eq_one_iff_eq hc₂).mp heq)

/-- **Counterexample to Eq. (1.2) (`Spectral.tex`, lines 204–209 & 295)**: on
`regularTreeGraph 3` (`d = 3`, `lam = 1`), the true asymptotic prefactor is $\frac{3}{8\sqrt{\pi}}$,
so the text's claimed $\frac{1}{\sqrt{\pi}} \left(\frac{2\sqrt{2}}{3}\right)^{2n} n^{-3/2}$
fails (ratio $\frac{3}{8} \ne 1$). -/
theorem regularTreeGraph_three_counterexample_firstReturn_prefactor :
    let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
    let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    ¬ ((fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o 1) o (2 * n)) ~[atTop]
        fun n : ℕ ↦ (1 / √Real.pi) *
          (2 * √((((3 : ℕ) : ℝ) - 1) * 1) / (((3 : ℕ) : ℝ) - 1 + 1)) ^ (2 * n) *
          (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let instM : MeasurableSpace (RegularTreeVertex 3) := ⊤
  let instS : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
  change ¬ ((fun n : ℕ ↦ firstReturnProb (biasedWalkKernel (regularTreeGraph 3)
      (regularTreeRoot 3) 1) (regularTreeRoot 3) (2 * n)) ~[atTop]
    fun n : ℕ ↦ (1 / √Real.pi) *
      (2 * √((((3 : ℕ) : ℝ) - 1) * 1) / (((3 : ℕ) : ℝ) - 1 + 1)) ^ (2 * n) *
      (n : ℝ) ^ (-(3 / 2 : ℝ)))
  intro hc
  have hTree : (regularTreeGraph 3).IsTree := isTree_regularTreeGraph 3
  have hReg : (regularTreeGraph 3).IsRegularOfDegree 3 := isRegularOfDegree_regularTreeGraph 3
  have htrue := isEquivalent_firstReturnProb_biasedWalkKernel_two_mul hTree hReg (by decide : 2 ≤ 3)
    (regularTreeRoot 3) zero_lt_one
  let g : ℕ → ℝ := fun n ↦
    (2 * √((((3 : ℕ) : ℝ) - 1) * 1) / (((3 : ℕ) : ℝ) - 1 + 1)) ^ (2 * n) *
      (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hg_ev : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hbase : 0 < 2 * √((((3 : ℕ) : ℝ) - 1) * 1) / (((3 : ℕ) : ℝ) - 1 + 1) := by positivity
    dsimp only [g]
    exact mul_ne_zero (pow_ne_zero _ hbase.ne') (Real.rpow_pos_of_pos hn_pos _).ne'
  have h1 : (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel (regularTreeGraph 3)
      (regularTreeRoot 3) 1) (regularTreeRoot 3) (2 * n)) ~[atTop]
      fun n ↦ (3 / (8 * √Real.pi)) * g n := by
    refine htrue.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
    dsimp only [g]
    norm_num [mul_assoc]
  have h2 : (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel (regularTreeGraph 3)
      (regularTreeRoot 3) 1) (regularTreeRoot 3) (2 * n)) ~[atTop]
      fun n ↦ (1 / √Real.pi) * g n := by
    refine hc.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
    dsimp only [g]
    ring
  have hne : (3 / (8 * √Real.pi) : ℝ) ≠ 1 / √Real.pi := by
    intro heq
    have hmul : (3 : ℝ) = 8 := by
      have := congrArg (· * (8 * √Real.pi)) heq
      field_simp [hpi] at this
      linarith
    norm_num at hmul
  exact not_isEquivalent_of_tendsto_mul_ne (c₁ := 3 / (8 * √Real.pi)) (c₂ := 1 / √Real.pi)
    (by positivity) (div_ne_zero one_ne_zero hpi) hne h1 hg_ev h2

/-- **Counterexample to Eq. (1.3) (`Spectral.tex`, lines 215 & 413–420)**: on
`regularTreeGraph 3` (`d = 3`, `lam = 1`), the true prefactor is $\frac{6}{\sqrt{\pi}}$, whereas the
text's formula $\frac{(d - 1 - \lambda)^2}{16(\pi\lambda)^{1/2}(d - 1)^{3/2}}$ evaluates to
$\frac{1}{32\sqrt{2\pi}}$ (ratio $192\sqrt{2} \ne 1$). -/
theorem regularTreeGraph_three_counterexample_transProbPow_prefactor :
    let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
    let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    ¬ ((fun n : ℕ ↦ (biasedWalkKernel T o 1).transProbPow (2 * n) o o) ~[atTop]
        fun n : ℕ ↦
          ((((3 : ℕ) : ℝ) - 1 - 1) ^ 2 /
            (16 * √(Real.pi * 1) * (((3 : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ))) *
          (rhoTree 3 1) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let instM : MeasurableSpace (RegularTreeVertex 3) := ⊤
  let instS : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
  change ¬ ((fun n : ℕ ↦ (biasedWalkKernel (regularTreeGraph 3)
      (regularTreeRoot 3) 1).transProbPow (2 * n) (regularTreeRoot 3) (regularTreeRoot 3)) ~[atTop]
    fun n : ℕ ↦
      ((((3 : ℕ) : ℝ) - 1 - 1) ^ 2 /
        (16 * √(Real.pi * 1) * (((3 : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ))) *
      (rhoTree 3 1) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ)))
  intro hc
  have hTree : (regularTreeGraph 3).IsTree := isTree_regularTreeGraph 3
  have hReg : (regularTreeGraph 3).IsRegularOfDegree 3 := isRegularOfDegree_regularTreeGraph 3
  have htrue := isEquivalent_transProbPow_biasedWalkKernel_two_mul_of_lt hTree hReg
    (by decide : 2 ≤ 3) (regularTreeRoot 3) zero_lt_one (by norm_num)
  let g : ℕ → ℝ := fun n ↦ (rhoTree 3 1) ^ (2 * n) * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hg_ev : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hρ_pos : 0 < rhoTree 3 1 := rhoTree_pos (by decide : 2 ≤ 3) zero_lt_one
    dsimp only [g]
    exact mul_ne_zero (pow_ne_zero _ hρ_pos.ne') (Real.rpow_pos_of_pos hn_pos _).ne'
  have h1 : (fun n : ℕ ↦ (biasedWalkKernel (regularTreeGraph 3)
      (regularTreeRoot 3) 1).transProbPow (2 * n) (regularTreeRoot 3) (regularTreeRoot 3)) ~[atTop]
      fun n ↦ (6 / √Real.pi) * g n := by
    refine htrue.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
    dsimp only [g]
    norm_num [mul_assoc]
  have h2_const : (((((3 : ℕ) : ℝ) - 1 - 1) ^ 2 /
      (16 * √(Real.pi * 1) * (((3 : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)))) =
      1 / (32 * √Real.pi * √2) := by
    have hrpow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    norm_num [hrpow]
    ring
  have h2 : (fun n : ℕ ↦ (biasedWalkKernel (regularTreeGraph 3)
      (regularTreeRoot 3) 1).transProbPow (2 * n) (regularTreeRoot 3) (regularTreeRoot 3)) ~[atTop]
      fun n ↦ (1 / (32 * √Real.pi * √2)) * g n := by
    refine hc.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
    dsimp only [g]
    rw [h2_const]
    ring
  have hne : (6 / √Real.pi : ℝ) ≠ 1 / (32 * √Real.pi * √2) := by
    intro heq
    have hmul : (6 : ℝ) * (32 * √2) = 1 := by
      have := congrArg (· * (32 * √Real.pi * √2)) heq
      field_simp [hpi, hsq2] at this
      linarith
    have hsq_lt : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  exact not_isEquivalent_of_tendsto_mul_ne (c₁ := 6 / √Real.pi)
    (c₂ := 1 / (32 * √Real.pi * √2)) (by positivity) (by positivity) hne h1 hg_ev h2

/-- **Counterexample to Remark 1.3 derivative formula (`Spectral.tex`, lines 239–244)**: on
`regularTreeGraph 3` (`d = 3`) at `lam = 1`, the true derivative of
`lam ↦ spectralRadius (biasedWalkKernel T o lam) o` is $\frac{\sqrt{2}}{9}$, whereas the text's
swapped formula $\frac{\sqrt{(d - 1)/\lambda}\,(d - 1 + \lambda)}{(d - 1 - \lambda)^2}$ evaluates
to $3\sqrt{2} \ne \frac{\sqrt{2}}{9}$. -/
theorem regularTreeGraph_three_counterexample_remark13_deriv :
    let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
    let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    deriv (fun lam : ℝ ↦ spectralRadius (biasedWalkKernel T o lam) o) 1 = √2 / 9 ∧
      √((((3 : ℕ) : ℝ) - 1) / 1) * (((3 : ℕ) : ℝ) - 1 + 1) /
        (((3 : ℕ) : ℝ) - 1 - 1) ^ 2 = 3 * √2 ∧
      deriv (fun lam : ℝ ↦ spectralRadius (biasedWalkKernel T o lam) o) 1 ≠
        √((((3 : ℕ) : ℝ) - 1) / 1) * (((3 : ℕ) : ℝ) - 1 + 1) /
          (((3 : ℕ) : ℝ) - 1 - 1) ^ 2 := by
  let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
  let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
  have hd := (hasDerivAt_spectralRadius_biasedWalkKernel (isTree_regularTreeGraph 3)
    (isRegularOfDegree_regularTreeGraph 3) (by decide : 2 ≤ 3) (regularTreeRoot 3)
    (regularTreeRoot 3) zero_lt_one (by norm_num)).1.deriv
  have htrue :
      deriv (fun lam : ℝ ↦
        spectralRadius (biasedWalkKernel (regularTreeGraph 3) (regularTreeRoot 3) lam)
          (regularTreeRoot 3)) 1 = √2 / 9 := by
    rw [hd]
    norm_num
  have hpaper : √((((3 : ℕ) : ℝ) - 1) / 1) * (((3 : ℕ) : ℝ) - 1 + 1) /
      (((3 : ℕ) : ℝ) - 1 - 1) ^ 2 = 3 * √2 := by
    norm_num
    ring
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  have hsq2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
  linarith

end Papers.arxiv_2207_06685

end
