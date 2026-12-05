module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01148.HarmonicAsymptotics
public import Papers.arxiv_2205_01148.RandomHookingModel

/-!
# Total Path Length and Average Depth in Multi-Hooking Networks

This module formalizes Sections 5.1, 5.2, and 5.3 of Bhutani, Kalpathy, and Mahmoud,
*Random multi-hooking networks* (`arXiv:2205.01148v1`), establishing the exact and asymptotic
distance profile of uniform without-replacement multi-hooking networks relative to the initial
seed hook:

* the indexed-latch expected depth sum identity, the expected total path length
  step recurrence in terms of indexed latch depths, the standard linear
  recurrence product expansion, the telescopic order-ratio product reduction, and the exact closed
  form for expected total path length;
* the exact bridge between the depth $D_n$ of a uniformly chosen vertex (`randomNodeMeasure`) and
  the trajectory-wise average depth `avgDepth`, the exact closed form for $\mathbb{E}[D_n]$
  (Corollary 5.1), the general linear-scale Cesàro asymptotic expansion, and
  the sharp asymptotic equivalence when $a > 0$ (Remark 5.1);
* exact and asymptotic specializations of $\mathbb{E}[D_n]$ under constant building sequences
  $k_n = k$, the recursive tree grown from $K_2$ (`k2Seed`, Remark 5.2), and the exponential
  take-all model `takeAllSeq` (Remark 5.3), together with finite-$n$ and asymptotic
  counterexamples on `k2Seed` at $k = 2$ witnessing the spurious factor of $k$ in Section 5.3.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `totalPathLength_stateGraph_step_eq_sum_latchAt`,
  `sum_integral_latchAt_nodeDepth_hookingMeasure`,
  `expected_totalPathLength_succ_eq_sum_latchAt`: conditional step transition, indexed-latch
  expected depth sum, and unconditional step recurrence for expected total path length.
* `expected_totalPathLength_eq_sum_prod`, `expected_totalPathLength_eq_telescopic`,
  `expected_totalPathLength_eq`: standard product solution, telescopic product form, and closed
  form for expected total path length.
* `expected_randomNode_depth_eq_expected_avgDepth`, `expected_randomNode_depth_eq`,
  `isLittleO_expected_randomNode_depth`, `isLittleO_expected_randomNode_depth_of_zero`,
  `isEquivalent_expected_randomNode_depth_of_pos`: exact and asymptotic average depth formulas.
* `expected_randomNode_depth_const`, `isEquivalent_expected_randomNode_depth_const`:
  sharp generalized-harmonic exact formula and logarithmic equivalence for constant sequences.
* `expected_randomNode_depth_k2Seed_const_two_one_ne`,
  `not_isEquivalent_expected_randomNode_depth_k2Seed_const_two`: finite-$n$ and asymptotic
  counterexamples on `k2Seed` for $k = 2$.
* `expected_randomNode_depth_k2Seed_one`, `isEquivalent_expected_randomNode_depth_k2Seed_one`,
  `expected_randomNode_depth_takeAllSeq`, `isEquivalent_expected_randomNode_depth_takeAllSeq`:
  recursive-tree and take-all specializations.

## Source correspondence

* Section 5.1 (`\label{Eq:Ln}`, lines 706--812):
  `totalPathLength_stateGraph_step_eq_sum_latchAt`,
  `sum_integral_latchAt_nodeDepth_hookingMeasure`,
  `expected_totalPathLength_succ_eq_sum_latchAt`,
  `expected_totalPathLength_eq_sum_prod`,
  `expected_totalPathLength_eq_telescopic`,
  `expected_totalPathLength_eq_of_le_hookingOrder`,
  `expected_totalPathLength_eq`.
* Section 5.2 (Corollary 5.1, Remark 5.1, lines 813--843):
  `expected_randomNode_depth_eq_expected_avgDepth`,
  `expected_randomNode_depth_eq_inv_mul_expected_totalPathLength`,
  `expected_randomNode_depth_eq_of_le_hookingOrder`,
  `expected_randomNode_depth_eq`,
  `isLittleO_expected_randomNode_depth`,
  `isLittleO_expected_randomNode_depth_of_zero`,
  `one_le_totalPathLength_of_connected`,
  `isEquivalent_expected_randomNode_depth_of_pos`.
* Section 5.3 (Constant sequences, Remark 5.2, Remark 5.3, lines 844--895):
  `expected_randomNode_depth_const`,
  `isEquivalent_expected_randomNode_depth_const`,
  `expected_randomNode_depth_k2Seed_one_eq_genHarmonic`,
  `genHarmonic_two_add_one_half`,
  `expected_randomNode_depth_k2Seed_one`,
  `isEquivalent_expected_randomNode_depth_k2Seed_one`,
  `expected_randomNode_depth_takeAllSeq`,
  `isEquivalent_expected_randomNode_depth_takeAllSeq`.

## Formalization Notes

* Section 5.3 (lines 864--875): for a constant building sequence $k_n = k$ ($1 \le k \le \tau_0$),
  the network order at step $i$ is $\tau_i = (\tau_0 - 1) k i + \tau_0$ rather than
  $(\tau_0 - 1) i + \tau_0$. Factoring $(\tau_0 - 1) k$ from the denominator cancels the factor of
  $k$ in the numerator, yielding the exact formula
  $\mathbb{E}[D_n] = \frac{T_0}{\tau_0 - 1} H_n\bigl(\frac{\tau_0}{(\tau_0 - 1) k}\bigr) + D_0$
  (`expected_randomNode_depth_const`) and asymptotic equivalence
  $\mathbb{E}[D_n] \sim \frac{T_0}{\tau_0 - 1} \ln n$
  (`isEquivalent_expected_randomNode_depth_const`), without the extra factor of $k$ displayed in
  Section 5.3 for $k \ge 2$ (refuted on `k2Seed` at $k = 2$ by
  `expected_randomNode_depth_k2Seed_const_two_one_ne` and
  `not_isEquivalent_expected_randomNode_depth_k2Seed_const_two`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set Asymptotics
open scoped Topology Graph

namespace Papers.arxiv_2205_01148

universe u v

/-! ### Expected total path length recurrence and closed form -/

private lemma sum_fin_latchAt {α : Type*} (L : Finset α) {m : ℕ} (hm : L.card = m) (f : α → ℝ) :
    (∑ j : Fin m, f (latchAt L (j.cast hm.symm))) = ∑ ℓ ∈ L, f ℓ := by
  subst hm
  simp_rw [latchAt_def]
  rw [← Finset.sum_coe_sort L f]
  exact Fintype.sum_equiv L.equivFin.symm (fun j ↦ f (L.equivFin.symm j).1) (fun x ↦ f x.1)
    (fun _ ↦ rfl)

/-- Solution of a general first-order non-autonomous linear recurrence
`y (n + 1) = g (n + 1) * y n + c (n + 1)` over `1`-based index intervals. -/
private lemma linear_recurrence_eq_sum_prod {y g c : ℕ → ℝ}
    (hrec : ∀ n : ℕ, y (n + 1) = g (n + 1) * y n + c (n + 1)) (n : ℕ) :
    y n =
      (∑ i ∈ Finset.Icc 1 n, c i * ∏ j ∈ Finset.Icc (i + 1) n, g j) +
        y 0 * ∏ j ∈ Finset.Icc 1 n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hrec n, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]
    have hempty : Finset.Icc (n + 1 + 1) (n + 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    have hsplit :
        ∑ i ∈ Finset.Icc 1 n, c i * ∏ j ∈ Finset.Icc (i + 1) (n + 1), g j =
          g (n + 1) * ∑ i ∈ Finset.Icc 1 n, c i * ∏ j ∈ Finset.Icc (i + 1) n, g j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hi).2
      rw [Finset.prod_Icc_succ_top hin]
      ring
    rw [hempty, Finset.prod_empty, mul_one, hsplit]
    ring

/-- One-step order-ratio identity `1 + (τ₀ - 1) * k_m / τ_m = τ_{m + 1} / τ_m` when `1 ≤ τ₀`. -/
private lemma one_add_seed_sub_one_mul_div_hookingOrder {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀)
    (k : ℕ → ℕ) (m : ℕ) :
    1 + ((τ₀ : ℝ) - 1) * (k m : ℝ) / (hookingOrder τ₀ k m : ℝ) =
      (hookingOrder τ₀ k (m + 1) : ℝ) / (hookingOrder τ₀ k m : ℝ) := by
  have hne : (hookingOrder τ₀ k m : ℝ) ≠ 0 := hookingOrder_cast_ne_zero hτ₀ k m
  rw [hookingOrder_cast_succ hτ₀ k m]
  field_simp [hne]

/-- Telescopic product identity `∏_{j = i + 1}^n (τ_j / τ_{j - 1}) = τ_n / τ_i` for `i ≤ n` and
`1 ≤ τ₀`. -/
private lemma prod_Icc_hookingOrder_div_pred {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ)
    {i n : ℕ} (hin : i ≤ n) :
    (∏ j ∈ Finset.Icc (i + 1) n,
        (hookingOrder τ₀ k j : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ)) =
      (hookingOrder τ₀ k n : ℝ) / (hookingOrder τ₀ k i : ℝ) := by
  induction n, hin using Nat.le_induction with
  | base =>
    have hne : (hookingOrder τ₀ k i : ℝ) ≠ 0 := hookingOrder_cast_ne_zero hτ₀ k i
    have hemp : Finset.Icc (i + 1) i = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.prod_empty, div_self hne]
  | succ m him ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ him), ih, Nat.add_sub_cancel]
    have hm_ne : (hookingOrder τ₀ k m : ℝ) ≠ 0 := hookingOrder_cast_ne_zero hτ₀ k m
    have hi_ne : (hookingOrder τ₀ k i : ℝ) ≠ 0 := hookingOrder_cast_ne_zero hτ₀ k i
    field_simp [hm_ne, hi_ne]

private lemma sum_integral_hookingMeasure {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} [Finite V(G₀)] {h : α₀} {k : ℕ → ℕ} {m : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → HookingState G₀ h k m → ℝ) :
    (∑ i ∈ S, ∫ s, f i s ∂(hookingMeasure G₀ h k m)) =
      ∫ s, (∑ i ∈ S, f i s) ∂(hookingMeasure G₀ h k m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    have hsum : (fun s ↦ ∑ i ∈ insert a B, f i s) = fun s ↦ f a s + ∑ i ∈ B, f i s := by
      ext s
      exact Finset.sum_insert ha
    rw [Finset.sum_insert ha, ih, hsum,
      integral_add (integrable_hookingMeasure _) (integrable_hookingMeasure _)]

section TotalPathLength

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ}

/-- Trajectory-conditional total path length update across one hooking step, expressed as a sum
over the `k n` sampled latch depths
`T_{n + 1} = T_n + ∑_{j : Fin (k n)} (T_0 + (τ_0 - 1) * d_j)`. -/
theorem totalPathLength_stateGraph_step_eq_sum_latchAt
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    {n : ℕ} (s : HookingState G₀ h k n) (L : LatchSample s) :
    (totalPathLength (stateGraph (HookingState.step s L))
        (finite_vertexSet_stateGraph hV₀ (HookingState.step s L))
        (embedSeedVert (n + 1) h) : ℝ) =
      (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
          (embedSeedVert n h) : ℝ) +
        ∑ j : Fin (k n),
          ((totalPathLength G₀ hV₀ h : ℝ) +
            ((V(G₀).ncard : ℝ) - 1) *
              (nodeDepth (stateGraph s) (embedSeedVert n h)
                (latchAt L.1 (j.cast L.2.2.symm)) : ℝ)) := by
  let hVs := finite_vertexSet_stateGraph hV₀ s
  have hτ₀ : 1 ≤ V(G₀).ncard := (Set.ncard_pos hV₀).mpr ⟨h, hh⟩
  have htpl := totalPathLength_hookStep hVs hV₀
    (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1
    (embedSeedVert_mem_vertexSet_stateGraph hh s)
  have hfin_eq : (hVs.subset L.2.1).toFinset = L.1 := by ext; simp
  change ((totalPathLength (hookStep (stateGraph s) G₀ h (L.1 : Set _))
    (finite_vertexSet_hookStep hVs hV₀) (Sum.inl (embedSeedVert n h)) : ℕ) : ℝ) = _
  rw [htpl, hfin_eq, Set.ncard_coe_finset, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_fin_latchAt L.1 L.2.2 (fun ℓ ↦ (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ)),
    L.2.2]
  push_cast [Nat.cast_sub hτ₀]
  ring

/-- Indexed-latch expectation identity: the sum over the `k n` sampled latch indices of the
expected depth of the `j`-th latch equals `(k n / τ_n)` times the expected total path length at
step `n`. -/
theorem sum_integral_latchAt_nodeDepth_hookingMeasure
    (hV₀ : V(G₀).Finite) {n : ℕ} (hh : h ∈ V(G₀))
    (hk : k n ≤ hookingOrder V(G₀).ncard k n) :
    ∑ j : Fin (k n),
        ∫ s' : HookingState G₀ h k (n + 1),
          (nodeDepth (stateGraph s'.1) (embedSeedVert n h)
            (latchAt s'.2.1 (j.cast s'.2.2.2.symm)) : ℝ)
          ∂(hookingMeasure G₀ h k (n + 1)) =
      ((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
        ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
            (embedSeedVert n h) : ℝ)
          ∂(hookingMeasure G₀ h k n) := by
  have : Finite V(G₀) := hV₀
  rw [sum_integral_hookingMeasure Finset.univ]
  have hcongr : ∀ s' : HookingState G₀ h k (n + 1),
      (∑ j : Fin (k n),
          (nodeDepth (stateGraph s'.1) (embedSeedVert n h)
            (latchAt s'.2.1 (j.cast s'.2.2.2.symm)) : ℝ)) =
        ∑ ℓ ∈ s'.2.1, (nodeDepth (stateGraph s'.1) (embedSeedVert n h) ℓ : ℝ) :=
    fun s' ↦ sum_fin_latchAt s'.2.1 s'.2.2.2
      (fun ℓ ↦ (nodeDepth (stateGraph s'.1) (embedSeedVert n h) ℓ : ℝ))
  simp_rw [hcongr]
  exact integral_sum_latch_nodeDepth_hookingMeasure hV₀ hh hk

/-- Unconditional one-step recurrence for the expected total path length in terms of the sum of
expected depths of the `k n` sampled latches. -/
theorem expected_totalPathLength_succ_eq_sum_latchAt
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ s', (totalPathLength (stateGraph s') (finite_vertexSet_stateGraph hV₀ s')
          (embedSeedVert (n + 1) h) : ℝ) ∂(hookingMeasure G₀ h k (n + 1)) =
      (∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
            (embedSeedVert n h) : ℝ) ∂(hookingMeasure G₀ h k n)) +
        (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ) +
        ((V(G₀).ncard : ℝ) - 1) *
          ∑ j : Fin (k n),
            ∫ s' : HookingState G₀ h k (n + 1),
              (nodeDepth (stateGraph s'.1) (embedSeedVert n h)
                (latchAt s'.2.1 (j.cast s'.2.2.2.symm)) : ℝ)
              ∂(hookingMeasure G₀ h k (n + 1)) := by
  rw [integral_totalPathLength_hookingMeasure_succ hV₀ hG₀ hh horder n,
    sum_integral_latchAt_nodeDepth_hookingMeasure hV₀ hh (horder n)]
  ring

/-- Standard linear-recurrence product expansion for the expected total path length after `n`
hooking steps under stepwise latch feasibility `∀ m, k m ≤ τ_m`. -/
theorem expected_totalPathLength_eq_sum_prod
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
          (embedSeedVert n h) : ℝ) ∂(hookingMeasure G₀ h k n) =
      (totalPathLength G₀ hV₀ h : ℝ) *
          (∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) *
            ∏ j ∈ Finset.Icc (i + 1) n,
              (1 + ((V(G₀).ncard : ℝ) - 1) * (k (j - 1) : ℝ) /
                (hookingOrder V(G₀).ncard k (j - 1) : ℝ))) +
        (totalPathLength G₀ hV₀ h : ℝ) *
          ∏ j ∈ Finset.Icc 1 n,
            (1 + ((V(G₀).ncard : ℝ) - 1) * (k (j - 1) : ℝ) /
              (hookingOrder V(G₀).ncard k (j - 1) : ℝ)) := by
  let y : ℕ → ℝ := fun m ↦
    ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
      (embedSeedVert m h) : ℝ) ∂(hookingMeasure G₀ h k m)
  let g : ℕ → ℝ := fun j ↦
    1 + ((V(G₀).ncard : ℝ) - 1) * (k (j - 1) : ℝ) /
      (hookingOrder V(G₀).ncard k (j - 1) : ℝ)
  let c : ℕ → ℝ := fun i ↦ (totalPathLength G₀ hV₀ h : ℝ) * (k (i - 1) : ℝ)
  have hrec : ∀ m : ℕ, y (m + 1) = g (m + 1) * y m + c (m + 1) := fun m ↦ by
    simpa [y, g, c] using integral_totalPathLength_hookingMeasure_succ hV₀ hG₀ hh horder m
  have hsol := linear_recurrence_eq_sum_prod hrec n
  dsimp only [y, g, c] at hsol
  rw [hsol, integral_totalPathLength_hookingMeasure_zero hV₀, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Telescopic order-ratio product representation for the expected total path length after `n`
hooking steps under stepwise latch feasibility `∀ m, k m ≤ τ_m`. -/
theorem expected_totalPathLength_eq_telescopic
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
          (embedSeedVert n h) : ℝ) ∂(hookingMeasure G₀ h k n) =
      (totalPathLength G₀ hV₀ h : ℝ) *
          (∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) *
            ∏ j ∈ Finset.Icc (i + 1) n,
              (hookingOrder V(G₀).ncard k j : ℝ) /
                (hookingOrder V(G₀).ncard k (j - 1) : ℝ)) +
        (totalPathLength G₀ hV₀ h : ℝ) *
          ∏ j ∈ Finset.Icc 1 n,
            (hookingOrder V(G₀).ncard k j : ℝ) /
              (hookingOrder V(G₀).ncard k (j - 1) : ℝ) := by
  have hτ₀ : 1 ≤ V(G₀).ncard := (Set.ncard_pos hV₀).mpr ⟨h, hh⟩
  rw [expected_totalPathLength_eq_sum_prod hV₀ hG₀ hh horder n]
  have hfactor : ∀ {j : ℕ}, 1 ≤ j →
      1 + ((V(G₀).ncard : ℝ) - 1) * (k (j - 1) : ℝ) /
          (hookingOrder V(G₀).ncard k (j - 1) : ℝ) =
        (hookingOrder V(G₀).ncard k j : ℝ) / (hookingOrder V(G₀).ncard k (j - 1) : ℝ) := by
    intro j hj
    have hstep := one_add_seed_sub_one_mul_div_hookingOrder hτ₀ k (j - 1)
    rwa [Nat.sub_add_cancel hj] at hstep
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact hfactor (by have := (Finset.mem_Icc.mp hj).1; omega)
  · congr 1
    refine Finset.prod_congr rfl fun j hj ↦ hfactor (Finset.mem_Icc.mp hj).1

/-- Closed-form formula for the expected total path length after `n` hooking steps under the
general latch-feasibility hypothesis `∀ m, k m ≤ τ_m`. -/
theorem expected_totalPathLength_eq_of_le_hookingOrder
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
          (embedSeedVert n h) : ℝ) ∂(hookingMeasure G₀ h k n) =
      (totalPathLength G₀ hV₀ h : ℝ) * (hookingOrder V(G₀).ncard k n : ℝ) *
        ((∑ i ∈ Finset.Icc 1 n,
            (k (i - 1) : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ)) +
          1 / (V(G₀).ncard : ℝ)) := by
  have hτ₀ : 1 ≤ V(G₀).ncard := (Set.ncard_pos hV₀).mpr ⟨h, hh⟩
  rw [expected_totalPathLength_eq_telescopic hV₀ hG₀ hh horder n]
  have hprod0 := prod_Icc_hookingOrder_div_pred hτ₀ k (Nat.zero_le n)
  rw [zero_add, hookingOrder_zero] at hprod0
  have hsum :
      (∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) *
          ∏ j ∈ Finset.Icc (i + 1) n,
            (hookingOrder V(G₀).ncard k j : ℝ) /
              (hookingOrder V(G₀).ncard k (j - 1) : ℝ)) =
        (hookingOrder V(G₀).ncard k n : ℝ) *
          ∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [prod_Icc_hookingOrder_div_pred hτ₀ k (Finset.mem_Icc.mp hi).2]
    ring
  rw [hsum, hprod0]
  ring

/-- Closed-form formula for the expected total path length after `n` hooking steps for any
building sequence `k`. -/
theorem expected_totalPathLength_eq {a b : ℝ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b) (n : ℕ) :
    ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
          (embedSeedVert n h) : ℝ) ∂(hookingMeasure G₀ h k n) =
      (totalPathLength G₀ hV₀ h : ℝ) * (hookingOrder V(G₀).ncard k n : ℝ) *
        ((∑ i ∈ Finset.Icc 1 n,
            (k (i - 1) : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ)) +
          1 / (V(G₀).ncard : ℝ)) :=
  expected_totalPathLength_eq_of_le_hookingOrder hV₀ hG₀ hh hk.le_hookingOrder n

end TotalPathLength

/-! ### Average depth: exact formula and general linear asymptotics -/

section AverageDepth

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ}

/-- The expected depth of a uniformly chosen vertex in the step-`n` network equals `1 / τ_n` times
the expected total path length. -/
theorem expected_randomNode_depth_eq_inv_mul_expected_totalPathLength
    (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀)) (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h k n) =
      ((hookingOrder V(G₀).ncard k n : ℝ))⁻¹ *
        ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
            (embedSeedVert n h) : ℝ)
          ∂(hookingMeasure G₀ h k n) := by
  rw [integral_randomNodeMeasure hV₀ hh n
    (fun s v ↦ (nodeDepth (stateGraph s) (embedSeedVert n h) v : ℝ))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [totalPathLength_def, Nat.cast_sum]

/-- The expected depth of a uniformly chosen vertex in the step-`n` network equals the expected
trajectory-wise average depth `avgDepth`. -/
theorem expected_randomNode_depth_eq_expected_avgDepth
    (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀)) (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h k n) =
      ∫ s, avgDepth (stateGraph s) (finite_vertexSet_stateGraph hV₀ s) (embedSeedVert n h)
        ∂(hookingMeasure G₀ h k n) := by
  rw [expected_randomNode_depth_eq_inv_mul_expected_totalPathLength hV₀ hh n,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [avgDepth_def, ncard_vertexSet_stateGraph hV₀ hh s, div_eq_inv_mul]

/-- Exact closed form for the expected depth of a randomly selected vertex at step `n` under
stepwise latch feasibility `∀ m, k m ≤ τ_m`. -/
theorem expected_randomNode_depth_eq_of_le_hookingOrder
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h k n) =
      (totalPathLength G₀ hV₀ h : ℝ) *
        (∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ)) +
        avgDepth G₀ hV₀ h := by
  have hτ₀ : 1 ≤ V(G₀).ncard := (Set.ncard_pos hV₀).mpr ⟨h, hh⟩
  have hτn_ne : (hookingOrder V(G₀).ncard k n : ℝ) ≠ 0 :=
    hookingOrder_cast_ne_zero hτ₀ k n
  rw [expected_randomNode_depth_eq_inv_mul_expected_totalPathLength hV₀ hh n,
    expected_totalPathLength_eq_of_le_hookingOrder hV₀ hG₀ hh horder n, avgDepth_def]
  field_simp [hτn_ne]

/-- Exact closed form for the expected depth of a randomly selected vertex at step `n` for any
building sequence `k`. -/
theorem expected_randomNode_depth_eq {a b : ℝ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b) (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h k n) =
      (totalPathLength G₀ hV₀ h : ℝ) *
        (∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ)) +
        avgDepth G₀ hV₀ h :=
  expected_randomNode_depth_eq_of_le_hookingOrder hV₀ hG₀ hh hk.le_hookingOrder n

private lemma isLittleO_const_natCast (c : ℝ) :
    (fun _ : ℕ ↦ c) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    (isLittleO_one_left_iff ℝ).mpr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using h1.const_mul_left c

/-- Linear-scale asymptotic expansion for the expected depth of a randomly selected vertex under
the building sequence regularity conditions:
`𝔼[D_n] - (a * T_0 / ((τ_0 - 1) + a * b)) * n = o(n)` as `n → ∞`. -/
theorem isLittleO_expected_randomNode_depth {a b : ℝ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b) :
    (fun n : ℕ ↦
      (∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
          ∂(randomNodeMeasure G₀ h k n)) -
        (a * (totalPathLength G₀ hV₀ h : ℝ) /
          (((V(G₀).ncard : ℝ) - 1) + a * b)) * (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have hmain := hk.isLittleO_sum_Icc_seq_div_hookingOrder.const_mul_left
    (totalPathLength G₀ hV₀ h : ℝ)
  have hconst := isLittleO_const_natCast (avgDepth G₀ hV₀ h)
  refine (hmain.add hconst).congr' (Filter.Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [expected_randomNode_depth_eq hV₀ hG₀ hh hk n]
  ring

/-- Sublinear growth `𝔼[D_n] = o(n)` when the asymptotic ratio parameter vanishes (`a = 0`). -/
theorem isLittleO_expected_randomNode_depth_of_zero {b : ℝ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k 0 b) :
    (fun n : ℕ ↦ ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h k n)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  simpa using isLittleO_expected_randomNode_depth hV₀ hG₀ hh hk

/-- In any finite connected multigraph with at least two vertices, the total path length relative
to any vertex `r ∈ V(G)` is at least `1`. -/
theorem one_le_totalPathLength_of_connected {α β : Type*} {G : Graph α β}
    (hV : V(G).Finite) (hG : G.toSimpleGraph.Connected) {r : α} (hr : r ∈ V(G))
    (hcard : 2 ≤ V(G).ncard) :
    1 ≤ totalPathLength G hV r := by
  have : Finite V(G) := hV
  have hnt : V(G).Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu, hne⟩ := hnt.exists_ne r
  have hpos : 1 ≤ nodeDepth G r u := nodeDepth_pos_of_ne hG hr hu hne.symm
  rw [totalPathLength_def]
  exact hpos.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hV.mem_toFinset.mpr hu))

/-- Sharp linear asymptotic equivalence for the expected depth of a randomly selected vertex when
the asymptotic ratio parameter `a` is strictly positive (`0 < a`). -/
theorem isEquivalent_expected_randomNode_depth_of_pos {a b : ℝ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b) (ha : 0 < a) :
    (fun n : ℕ ↦ ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h k n)) ~[atTop]
      (fun n : ℕ ↦ (a * (totalPathLength G₀ hV₀ h : ℝ) /
        (((V(G₀).ncard : ℝ) - 1) + a * b)) * (n : ℝ)) := by
  have hT₀ : (0 : ℝ) < (totalPathLength G₀ hV₀ h : ℝ) :=
    Nat.cast_pos.mpr (one_le_totalPathLength_of_connected hV₀ hG₀ hh hk.two_le_seed)
  have hcoef_pos :
      0 < a * (totalPathLength G₀ hV₀ h : ℝ) / (((V(G₀).ncard : ℝ) - 1) + a * b) :=
    div_pos (mul_pos ha hT₀) hk.denom_succ_pos
  exact ((isLittleO_expected_randomNode_depth hV₀ hG₀ hh hk).const_mul_right
    hcoef_pos.ne').isEquivalent

end AverageDepth

/-! ### Specific building sequences, recursive trees, take-all model, and counterexamples -/

section SpecificSequences

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀}

private lemma isLittleO_const_log_nat (c : ℝ) :
    (fun _ : ℕ ↦ c) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    (isLittleO_one_left_iff ℝ).mpr
      (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  simpa using h1.const_mul_left c

/-- Exact generalized-harmonic formula for the expected depth of a randomly selected vertex under
a constant building sequence `fun _ ↦ k` (`2 ≤ |V(G₀)|`, `1 ≤ k ≤ |V(G₀)|`):
`𝔼[D_n] = (T_0 / (τ_0 - 1)) * H_n(τ_0 / ((τ_0 - 1) * k)) + D_0`. -/
theorem expected_randomNode_depth_const {k : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hτ₀ : 2 ≤ V(G₀).ncard) (hk : 1 ≤ k) (hkτ₀ : k ≤ V(G₀).ncard) (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h (fun _ ↦ k) n) =
      ((totalPathLength G₀ hV₀ h : ℝ) / ((V(G₀).ncard : ℝ) - 1)) *
        genHarmonic n ((V(G₀).ncard : ℝ) / (((V(G₀).ncard : ℝ) - 1) * (k : ℝ))) +
      avgDepth G₀ hV₀ h := by
  rw [expected_randomNode_depth_eq hV₀ hG₀ hh (isBuildingSequence_const hτ₀ hk hkτ₀) n,
    sum_Icc_const_div_hookingOrder hτ₀ hk n]
  ring

/-- Sharp logarithmic asymptotic equivalence for the expected depth of a randomly selected vertex
under a constant building sequence `fun _ ↦ k` (`2 ≤ |V(G₀)|`, `1 ≤ k ≤ |V(G₀)|`):
`𝔼[D_n] ~ (T_0 / (τ_0 - 1)) * ln n` as `n → ∞`. -/
theorem isEquivalent_expected_randomNode_depth_const {k : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hτ₀ : 2 ≤ V(G₀).ncard) (hk : 1 ≤ k) (hkτ₀ : k ≤ V(G₀).ncard) :
    (fun n : ℕ ↦ ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h (fun _ ↦ k) n)) ~[atTop]
      (fun n : ℕ ↦ ((totalPathLength G₀ hV₀ h : ℝ) / ((V(G₀).ncard : ℝ) - 1)) *
        Real.log (n : ℝ)) := by
  set C : ℝ := (totalPathLength G₀ hV₀ h : ℝ) / ((V(G₀).ncard : ℝ) - 1)
  set x : ℝ := (V(G₀).ncard : ℝ) / (((V(G₀).ncard : ℝ) - 1) * (k : ℝ))
  have hτ1 : (0 : ℝ) < (V(G₀).ncard : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (V(G₀).ncard : ℝ) := by exact_mod_cast hτ₀
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (mul_pos hτ1 hk0).le
  have hT₀ : (0 : ℝ) < (totalPathLength G₀ hV₀ h : ℝ) :=
    Nat.cast_pos.mpr (one_le_totalPathLength_of_connected hV₀ hG₀ hh hτ₀)
  have hC : 0 < C := div_pos hT₀ hτ1
  have hgen : (fun n : ℕ ↦ C * (genHarmonic n x - Real.log (n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ C * Real.log (n : ℝ)) :=
    (((isEquivalent_genHarmonic_log hx).isLittleO).const_mul_left C).const_mul_right hC.ne'
  have hconst : (fun _ : ℕ ↦ avgDepth G₀ hV₀ h) =o[atTop]
      (fun n : ℕ ↦ C * Real.log (n : ℝ)) :=
    (isLittleO_const_log_nat (avgDepth G₀ hV₀ h)).const_mul_right hC.ne'
  refine IsLittleO.isEquivalent
    ((hgen.add hconst).congr' (Filter.Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl)
  dsimp only [Pi.sub_apply]
  rw [expected_randomNode_depth_const hV₀ hG₀ hh hτ₀ hk hkτ₀ n]
  ring

/-- On the 2-vertex complete seed `k2Seed` with hook `0`, constant sequence `k = 2`, and step
`n = 1`, the expected random-node depth equals `1`. -/
theorem expected_randomNode_depth_k2Seed_const_two_one :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert 1 (0 : Fin 2)) p.node : ℝ)
        ∂(randomNodeMeasure k2Seed 0 (fun _ ↦ 2) 1) = 1 := by
  have hV₀ : V(k2Seed).Finite := Set.toFinite V(k2Seed)
  have hτ₀ : 2 ≤ V(k2Seed).ncard := by rw [k2Seed_ncard_vertexSet]
  have hkτ₀ : 2 ≤ V(k2Seed).ncard := by rw [k2Seed_ncard_vertexSet]
  rw [expected_randomNode_depth_const hV₀ k2Seed_connected (by simp) hτ₀ (by omega) hkτ₀ 1,
    k2Seed_totalPathLength_zero, k2Seed_ncard_vertexSet, k2Seed_avgDepth_zero,
    genHarmonic_succ, genHarmonic_zero_left]
  norm_num

/-- Finite-`n` counterexample (`n = 1`) on `k2Seed` with constant sequence `k = 2`: the true
expected random-node depth `1` differs from `((1 * 2) / (2 - 1)) * H_1(2 / (2 - 1)) + 1 / 2`
(`= 7 / 6`). -/
theorem expected_randomNode_depth_k2Seed_const_two_one_ne :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert 1 (0 : Fin 2)) p.node : ℝ)
        ∂(randomNodeMeasure k2Seed 0 (fun _ ↦ 2) 1) ≠
      ((1 : ℝ) * 2 / (2 - 1)) * genHarmonic 1 (2 / (2 - 1)) + 1 / 2 := by
  rw [expected_randomNode_depth_k2Seed_const_two_one, genHarmonic_succ, genHarmonic_zero_left]
  norm_num

/-- Asymptotic counterexample on `k2Seed` with constant sequence `k = 2`: the expected
random-node depth is NOT asymptotically equivalent to `((1 * 2) / (2 - 1)) * ln n` as `n → ∞`. -/
theorem not_isEquivalent_expected_randomNode_depth_k2Seed_const_two :
    ¬ ((fun n : ℕ ↦ ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n (0 : Fin 2)) p.node : ℝ)
          ∂(randomNodeMeasure k2Seed 0 (fun _ ↦ 2) n)) ~[atTop]
        (fun n : ℕ ↦ ((1 : ℝ) * 2 / (2 - 1)) * Real.log (n : ℝ))) := by
  intro hbad
  have hV₀ : V(k2Seed).Finite := Set.toFinite V(k2Seed)
  have hτ₀ : 2 ≤ V(k2Seed).ncard := by rw [k2Seed_ncard_vertexSet]
  have htrue0 := isEquivalent_expected_randomNode_depth_const (G₀ := k2Seed) (h := (0 : Fin 2))
    (k := 2) hV₀ k2Seed_connected (by simp) hτ₀ (by omega) hτ₀
  rw [k2Seed_totalPathLength_zero, k2Seed_ncard_vertexSet] at htrue0
  have htrue :
      (fun n : ℕ ↦ ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n (0 : Fin 2)) p.node : ℝ)
          ∂(randomNodeMeasure k2Seed 0 (fun _ ↦ 2) n)) ~[atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    htrue0.congr_right (Filter.Eventually.of_forall fun n ↦ by norm_num)
  have hlog_eq :
      (fun n : ℕ ↦ Real.log (n : ℝ)) ~[atTop]
        (fun n : ℕ ↦ ((1 : ℝ) * 2 / (2 - 1)) * Real.log (n : ℝ)) :=
    htrue.symm.trans hbad
  have ho := (hlog_eq.isLittleO).def (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ho
  let m : ℕ := max N 3
  have hm := hN m (le_max_left N 3)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N 3
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hsimp1 :
      ‖Real.log (m : ℝ) - ((1 : ℝ) * 2 / (2 - 1)) * Real.log (m : ℝ)‖ = Real.log (m : ℝ) := by
    have hval : Real.log (m : ℝ) - ((1 : ℝ) * 2 / (2 - 1)) * Real.log (m : ℝ) =
        -Real.log (m : ℝ) := by ring
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_pos hlog_pos]
  have hsimp2 :
      ‖((1 : ℝ) * 2 / (2 - 1)) * Real.log (m : ℝ)‖ = 2 * Real.log (m : ℝ) := by
    have hval : ((1 : ℝ) * 2 / (2 - 1)) * Real.log (m : ℝ) = 2 * Real.log (m : ℝ) := by ring
    rw [hval, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [Pi.sub_apply, hsimp1, hsimp2] at hm
  linarith

/-- Recursive-tree specialization (`G₀ = k2Seed`, `k = 1`): the expected depth of a randomly
selected vertex at step `n` equals `genHarmonic n 2 + 1 / 2`. -/
theorem expected_randomNode_depth_k2Seed_one_eq_genHarmonic (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n (0 : Fin 2)) p.node : ℝ)
        ∂(randomNodeMeasure k2Seed 0 (fun _ ↦ 1) n) =
      genHarmonic n 2 + 1 / 2 := by
  have hV₀ : V(k2Seed).Finite := Set.toFinite V(k2Seed)
  have hτ₀ : 2 ≤ V(k2Seed).ncard := by rw [k2Seed_ncard_vertexSet]
  rw [expected_randomNode_depth_const hV₀ k2Seed_connected (by simp) hτ₀ le_rfl (by omega) n,
    k2Seed_totalPathLength_zero, k2Seed_ncard_vertexSet, k2Seed_avgDepth_zero]
  norm_num

/-- Harmonic simplification `genHarmonic n 2 + 1 / 2 = harmonic (n + 2) - 1`. -/
theorem genHarmonic_two_add_one_half (n : ℕ) :
    genHarmonic n 2 + 1 / 2 = (harmonic (n + 2) : ℝ) - 1 := by
  have hnat := genHarmonic_natCast n 2
  norm_num [harmonic_succ] at hnat ⊢
  linarith

/-- Recursive-tree specialization (`G₀ = k2Seed`, `k = 1`): the expected depth of a randomly
selected vertex at step `n` equals `(harmonic (n + 2) : ℝ) - 1`. -/
theorem expected_randomNode_depth_k2Seed_one (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n (0 : Fin 2)) p.node : ℝ)
        ∂(randomNodeMeasure k2Seed 0 (fun _ ↦ 1) n) =
      (harmonic (n + 2) : ℝ) - 1 := by
  rw [expected_randomNode_depth_k2Seed_one_eq_genHarmonic, genHarmonic_two_add_one_half]

/-- Recursive-tree asymptotic equivalence (`G₀ = k2Seed`, `k = 1`): the expected depth of a
randomly selected vertex is asymptotically equivalent to `Real.log (n : ℝ)`. -/
theorem isEquivalent_expected_randomNode_depth_k2Seed_one :
    (fun n : ℕ ↦ ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n (0 : Fin 2)) p.node : ℝ)
        ∂(randomNodeMeasure k2Seed 0 (fun _ ↦ 1) n)) ~[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hV₀ : V(k2Seed).Finite := Set.toFinite V(k2Seed)
  have hτ₀ : 2 ≤ V(k2Seed).ncard := by rw [k2Seed_ncard_vertexSet]
  have heq := isEquivalent_expected_randomNode_depth_const (G₀ := k2Seed) (h := (0 : Fin 2))
    (k := 1) hV₀ k2Seed_connected (by simp) hτ₀ le_rfl (by omega)
  rw [k2Seed_totalPathLength_zero, k2Seed_ncard_vertexSet] at heq
  exact heq.congr_right (Filter.Eventually.of_forall fun n ↦ by norm_num)

/-- Exact expected random-node depth in the take-all model `takeAllSeq V(G₀).ncard`:
`𝔼[D_n] = avgDepth G₀ hV₀ h * (n + 1)` at every step `n`. -/
theorem expected_randomNode_depth_takeAllSeq
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀)) (n : ℕ) :
    ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h (takeAllSeq V(G₀).ncard) n) =
      avgDepth G₀ hV₀ h * ((n : ℝ) + 1) := by
  have hτ₀ : 1 ≤ V(G₀).ncard := (Set.ncard_pos hV₀).mpr ⟨h, hh⟩
  have horder : ∀ m, takeAllSeq V(G₀).ncard m ≤
      hookingOrder V(G₀).ncard (takeAllSeq V(G₀).ncard) m :=
    fun m ↦ (takeAllSeq_eq_hookingOrder V(G₀).ncard m).le
  rw [expected_randomNode_depth_eq_of_le_hookingOrder hV₀ hG₀ hh horder n,
    sum_Icc_takeAllSeq_div_hookingOrder hτ₀ n, avgDepth_def]
  ring

/-- Linear asymptotic equivalence for the expected random-node depth in the take-all model
`takeAllSeq V(G₀).ncard` (`2 ≤ |V(G₀)|`): `𝔼[D_n] ~ avgDepth G₀ hV₀ h * n` as `n → ∞`. -/
theorem isEquivalent_expected_randomNode_depth_takeAllSeq
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hτ₀ : 2 ≤ V(G₀).ncard) :
    (fun n : ℕ ↦ ∫ p, (nodeDepth (stateGraph p.traj) (embedSeedVert n h) p.node : ℝ)
        ∂(randomNodeMeasure G₀ h (takeAllSeq V(G₀).ncard) n)) ~[atTop]
      (fun n : ℕ ↦ avgDepth G₀ hV₀ h * (n : ℝ)) := by
  have hτ2 : (2 : ℝ) ≤ (V(G₀).ncard : ℝ) := by exact_mod_cast hτ₀
  have hτ_pos : (0 : ℝ) < (V(G₀).ncard : ℝ) := by linarith
  have hτ1_pos : (0 : ℝ) < (V(G₀).ncard : ℝ) - 1 := by linarith
  have ha : 0 < ((V(G₀).ncard : ℝ) - 1) / (V(G₀).ncard : ℝ) := div_pos hτ1_pos hτ_pos
  have heq := isEquivalent_expected_randomNode_depth_of_pos hV₀ hG₀ hh
    (isBuildingSequence_takeAllSeq hτ₀) ha
  refine heq.congr_right (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [avgDepth_def]
  have hτ_ne : (V(G₀).ncard : ℝ) ≠ 0 := hτ_pos.ne'
  have hτ1_ne : (V(G₀).ncard : ℝ) - 1 ≠ 0 := hτ1_pos.ne'
  field_simp [hτ_ne, hτ1_ne]
  ring

end SpecificSequences

end Papers.arxiv_2205_01148
