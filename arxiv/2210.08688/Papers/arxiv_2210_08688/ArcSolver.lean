module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v1),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_08688.ArcReduction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Uniform Kronecker Solvability of Arc Equations over Rational Stacks

This module proves uniform solvability of arc equations across the Archimedean sequence layers of a
rational stack:

- **Uniform Kronecker solvability across stack layers (`prop_arcEquation_solve`,
  `prop_arcEquation_solve_scaled`, `prop_arcEquation_solve_linearIndep`)**: given a rational stack
  $S$, an arc length $\varepsilon \in (0, 1/2)$, and a finite coordinate set $D \subseteq \kappa$,
  there exist a cofinite subset $B \subseteq S.A$ and positive lengths $\gamma_n \in (0, 1/2)$ such
  that for every $n \in B$, every family $W$ of open arcs of length $\varepsilon$ indexed by all
  stack sequences $\bigcup_{i, j} \mathcal{B}_{i, j}$, and every $\varepsilon$-arc function $\psi$
  with $\mathrm{supp}(\psi) \subseteq D \setminus \{\nu_i \mid i < k_0\}$, the arc equation
  $(\psi, B, \bigcup_{i, j} \mathcal{B}_{i, j}, K_n, W)$ admits an $n$-solution $\varphi$ of
  length $\gamma_n$ supported in
  $\mathrm{supp}(\psi) \cup \bigcup_{g \in \mathrm{allB}(S)} \mathrm{supp}(g(n))$.

## Main declarations

- `Papers.arxiv_2210_08688.prop_arcEquation_solve`
- `Papers.arxiv_2210_08688.prop_arcEquation_solve_scaled`
- `Papers.arxiv_2210_08688.prop_arcEquation_solve_linearIndep`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 3:
  - Proposition -> `Papers.arxiv_2210_08688.prop_arcEquation_solve`,
    `Papers.arxiv_2210_08688.prop_arcEquation_solve_scaled`,
    `Papers.arxiv_2210_08688.prop_arcEquation_solve_linearIndep`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2210_08688

/-! ### Uniform Kronecker Solvability Across Stack Layers -/

section StackSolver

variable {κ : Type*}

private lemma closure_coe_image_Ioo_solver {a b : ℝ} (hab : a < b) :
    closure (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) =
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b := by
  have heq := IsOpenArcOfLen.closure_eq (a := a) (sub_pos.mpr hab)
  rwa [add_sub_cancel] at heq

private lemma compact_uniform_kronecker_of_linearIndependent {ι₀ : Type*} [Finite ι₀]
    {θ : ι₀ → ℝ} (hθ : LinearIndependent ℚ θ) {i_star : ι₀}
    (hθ_star : θ i_star = 1) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∀ y : {h : ι₀ // h ≠ i_star} → UnitAddCircle,
      ∃ m : ℤ, |m| ≤ (M : ℤ) ∧
        ∀ h : {h : ι₀ // h ≠ i_star},
          dist (((m : ℝ) * θ h.1 : ℝ) : UnitAddCircle) (y h) < η := by
  classical
  cases nonempty_fintype ι₀
  let ι := {h : ι₀ // h ≠ i_star}
  let α : ι → ℝ := fun h ↦ θ h.1
  have hα_ind : ∀ x : ℤ × (ι → ℤ),
      (x.1 : ℝ) + ∑ h : ι, (x.2 h : ℝ) * α h = 0 → x = 0 := by
    intro x hx
    let g : ι₀ → ℚ := fun h ↦
      if hEq : h = i_star then (x.1 : ℚ) else (x.2 ⟨h, hEq⟩ : ℚ)
    have hsum_real : ∑ h : ι₀, ((g h : ℚ) : ℝ) * θ h = 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun h ↦ ((g h : ℚ) : ℝ) * θ h)
        (Finset.mem_univ i_star)]
      have hi_star_term : ((g i_star : ℚ) : ℝ) * θ i_star = (x.1 : ℝ) := by
        simp [g, hθ_star]
      have herase : (∑ h ∈ Finset.univ.erase i_star, ((g h : ℚ) : ℝ) * θ h) =
          ∑ h : ι, (x.2 h : ℝ) * α h := by
        refine Finset.sum_bij (fun h hh ↦ ⟨h, (Finset.mem_erase.mp hh).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ heq ↦ congrArg Subtype.val heq)
          (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
          (fun h hh ↦ by
            have hne := (Finset.mem_erase.mp hh).1
            simp [g, hne, α])
      rw [hi_star_term, herase, hx]
    have hsum_rat : (∑ h : ι₀, g h • θ h) = 0 := by
      simpa [Rat.smul_def] using hsum_real
    have hg0 : ∀ h : ι₀, g h = 0 := by
      have hlin := linearIndependent_iff'.mp hθ Finset.univ g hsum_rat
      exact fun h ↦ hlin h (Finset.mem_univ h)
    ext1
    · have h0 := hg0 i_star
      simp only [g, dite_eq_left rfl, Int.cast_eq_zero] at h0
      exact h0
    · ext h
      have h0 := hg0 h.1
      simp only [g, dite_eq_right h.2, Int.cast_eq_zero] at h0
      exact h0
  have hdense : DenseRange (fun m : ℤ ↦ fun h : ι ↦ (((m : ℝ) * α h : ℝ) : UnitAddCircle)) := by
    let φm : ℤ → UnitAddTorus ι := fun m h ↦ (((m : ℝ) * α h : ℝ) : UnitAddCircle)
    rw [denseRange_iff_closure_range]
    ext y
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hdenseR := TauCeti.denseRange_mul_sub_intCast_iff.mpr hα_ind
    have hcont : Continuous (fun v : ι → ℝ ↦ (fun h : ι ↦ ((v h : ℝ) : UnitAddCircle))) :=
      continuous_pi fun h ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply h)
    have hcont_at : ContinuousAt
        (fun v : ι → ℝ ↦ (fun h : ι ↦ ((v h : ℝ) : UnitAddCircle)))
        (fun h : ι ↦ Quotient.out (y h)) := hcont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨ρ, hρ, hρ_ball⟩ := hcont_at δ hδ
    obtain ⟨w, hw_ball, ⟨⟨k, m⟩, hkm⟩⟩ :=
      hdenseR.inter_open_nonempty (Metric.ball (fun h : ι ↦ Quotient.out (y h)) ρ)
        Metric.isOpen_ball ⟨_, Metric.mem_ball_self hρ⟩
    refine ⟨φm m, ⟨m, rfl⟩, ?_⟩
    have hval : (fun h : ι ↦ ((w h : ℝ) : UnitAddCircle)) = φm m := by
      ext h
      have hw_h : w h = α h * (m : ℝ) - (k h : ℝ) := (congrFun hkm h).symm
      rw [hw_h, sub_eq_add_neg, AddCircle.coe_add, mul_comm (α h) (m : ℝ)]
      have hk_zero : (((-(k h : ℤ) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨-(k h), by simp⟩
      have hneg : ((-((k h : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
        simpa only [Int.cast_neg] using hk_zero
      rw [hneg, add_zero]
    rw [← hval]
    have hdist : dist (fun h : ι ↦ ((w h : ℝ) : UnitAddCircle))
        (fun h : ι ↦ ((Quotient.out (y h) : ℝ) : UnitAddCircle)) < δ :=
      hρ_ball hw_ball
    have hy_eq : (fun h : ι ↦ ((Quotient.out (y h) : ℝ) : UnitAddCircle)) = y := by
      ext h
      exact QuotientAddGroup.out_eq' (y h)
    rw [hy_eq] at hdist
    rwa [dist_comm] at hdist
  -- Cover compact `UnitAddTorus ι` by balls around `φm m`.
  have hcover : (Set.univ : Set (UnitAddTorus ι)) ⊆
      ⋃ m : ℤ, Metric.ball (fun h : ι ↦ (((m : ℝ) * α h : ℝ) : UnitAddCircle)) η := by
    intro y _
    obtain ⟨m, hm⟩ := hdense.exists_dist_lt y hη
    exact Set.mem_iUnion.mpr ⟨m, by simpa [Metric.mem_ball, dist_comm] using hm⟩
  obtain ⟨Sfin, hSfin⟩ := isCompact_univ.elim_finite_subcover
    (fun m : ℤ ↦ Metric.ball (fun h : ι ↦ (((m : ℝ) * α h : ℝ) : UnitAddCircle)) η)
    (fun _ ↦ Metric.isOpen_ball) hcover
  let M_fin : Finset ℕ := Finset.image Int.natAbs Sfin
  let M : ℕ := M_fin.sup id
  refine ⟨M, fun y ↦ ?_⟩
  have hy_mem : y ∈ ⋃ m ∈ Sfin,
      Metric.ball (fun h : ι ↦ (((m : ℝ) * α h : ℝ) : UnitAddCircle)) η :=
    hSfin (Set.mem_univ y)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hy_mem
  rcases hy_mem with ⟨m, hmS, hm_ball⟩
  refine ⟨m, ?_, fun h ↦ ?_⟩
  · have hle : Int.natAbs m ≤ M :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs hmS)
    have hle_z : (Int.natAbs m : ℤ) ≤ (M : ℤ) := by exact_mod_cast hle
    rwa [Int.natCast_natAbs] at hle_z
  · have hpi := dist_le_pi_dist
      (fun h : ι ↦ (((m : ℝ) * α h : ℝ) : UnitAddCircle)) y h
    exact lt_of_le_of_lt hpi (by simpa [dist_comm] using hm_ball)

private lemma coe_add_dist_le_abs {x y : ℝ} {z : UnitAddCircle} :
    dist (((x + y : ℝ) : UnitAddCircle)) z ≤ dist ((x : UnitAddCircle)) z + |y| := by
  have htri : dist ((x : UnitAddCircle) + (y : UnitAddCircle)) z ≤
      dist ((x : UnitAddCircle) + (y : UnitAddCircle)) (x : UnitAddCircle) +
        dist (x : UnitAddCircle) z :=
    dist_triangle _ _ _
  rw [AddCircle.coe_add]
  have hnorm : dist ((x : UnitAddCircle) + (y : UnitAddCircle)) (x : UnitAddCircle) =
      ‖(y : UnitAddCircle)‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  rw [hnorm, UnitAddCircle.norm_eq] at htri
  have h0 : |y - (round y : ℝ)| ≤ |y| := by
    have h := round_le y 0
    rwa [Int.cast_zero, sub_zero] at h
  linarith

private lemma exists_shift_unitAddCircle_exact (x : ℝ) (z : UnitAddCircle) :
    ∃ s₀ : ℝ, |s₀| ≤ 1 / 2 ∧ (((x + s₀ : ℝ) : UnitAddCircle)) = z := by
  let d : ℝ := Quotient.out (z - (x : UnitAddCircle))
  let s₀ : ℝ := d - round d
  have hs₀_abs : |s₀| ≤ 1 / 2 := abs_sub_round d
  have hs₀_coe : (s₀ : UnitAddCircle) = z - (x : UnitAddCircle) := by
    have hd : (d : UnitAddCircle) = z - (x : UnitAddCircle) := QuotientAddGroup.out_eq' _
    have hr : (((round d : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round d, by simp⟩
    change ((d - ((round d : ℤ) : ℝ) : ℝ) : UnitAddCircle) = z - (x : UnitAddCircle)
    rw [AddCircle.coe_sub, hd, hr, sub_zero]
  refine ⟨s₀, hs₀_abs, ?_⟩
  rw [AddCircle.coe_add, hs₀_coe]
  abel

private lemma strictMonoOn_intAbs_tendsto_atTop
    {A : Set ℕ} {f : ℕ → ℤ} (hf : StrictMonoOn (fun n ↦ |f n|) A) :
    Filter.Tendsto (fun n ↦ (|f n| : ℝ)) (Filter.atTop ⊓ Filter.principal A) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro C
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt C
  have hfin : {n ∈ A | |f n| ≤ (K : ℤ)}.Finite := by
    have hinj : Set.InjOn (fun n : {n // n ∈ A ∧ |f n| ≤ (K : ℤ)} ↦ Int.natAbs (f n.1))
        ((fun n : {n // n ∈ A ∧ |f n| ≤ (K : ℤ)} ↦ Int.natAbs (f n.1)) ⁻¹' Set.Iic K) := by
      intro ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ _ hEq
      have h_abs : |f n₁| = |f n₂| := by
        simpa [Int.natCast_natAbs] using congrArg (Nat.cast (R := ℤ)) hEq
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact absurd h_abs (ne_of_lt (hf hn₁.1 hn₂.1 hlt))
      · rfl
      · exact absurd h_abs (ne_of_gt (hf hn₂.1 hn₁.1 hgt))
    have hsub_fin : (Set.univ : Set {n // n ∈ A ∧ |f n| ≤ (K : ℤ)}).Finite := by
      refine ((Set.finite_Iic K).preimage hinj).subset fun ⟨n, hn⟩ _ ↦ ?_
      simp only [Set.mem_preimage, Set.mem_Iic]
      have hle : |f n| ≤ (K : ℤ) := hn.2
      rw [← Int.natCast_natAbs (f n)] at hle
      exact Int.ofNat_le.mp hle
    exact hsub_fin.image Subtype.val |>.subset fun n hn ↦ ⟨⟨n, hn⟩, Set.mem_univ _, rfl⟩
  rw [Filter.eventually_inf_principal]
  rcases Set.eq_empty_or_nonempty {n ∈ A | |f n| ≤ (K : ℤ)} with hEmpty | hNe
  · refine Filter.Eventually.of_forall fun n hnA ↦ ?_
    have hnot : ¬(|f n| ≤ (K : ℤ)) := by
      intro hle
      have hmem : n ∈ ({n ∈ A | |f n| ≤ (K : ℤ)} : Set ℕ) := ⟨hnA, hle⟩
      rw [hEmpty] at hmem
      exact hmem
    have hgt : (K : ℝ) < (|f n| : ℝ) := by exact_mod_cast (lt_of_not_ge hnot)
    linarith
  · obtain ⟨N, hN⟩ := hfin.bddAbove
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn hnA ↦ ?_⟩
    have hnot : ¬(|f n| ≤ (K : ℤ)) := by
      intro hle
      have hleN := hN ⟨hnA, hle⟩
      omega
    have hgt : (K : ℝ) < (|f n| : ℝ) := by exact_mod_cast (lt_of_not_ge hnot)
    linarith

private lemma tendsto_div_zero_inv_abs_tendsto_atTop {A : Set ℕ}
    {f g : ℕ → ℤ}
    (hf_nz : ∀ n ∈ A, f n ≠ 0) (hg_nz : ∀ n ∈ A, g n ≠ 0)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / (g n : ℝ))
      (Filter.atTop ⊓ Filter.principal A) (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (|g n| : ℝ) / (|f n| : ℝ))
      (Filter.atTop ⊓ Filter.principal A) Filter.atTop := by
  have habs_zero : Filter.Tendsto (fun n : ℕ ↦ |(f n : ℝ)| / |(g n : ℝ)|)
      (Filter.atTop ⊓ Filter.principal A) (nhds 0) := by
    have heq : (fun n : ℕ ↦ |(f n : ℝ)| / |(g n : ℝ)|) =
        fun n ↦ |(f n : ℝ) / (g n : ℝ)| := funext fun n ↦ (abs_div _ _).symm
    rw [heq]
    simpa [abs_zero] using hlim.abs
  rw [Filter.tendsto_atTop]
  intro C
  let c := max C 1
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev := (Metric.tendsto_nhds.mp habs_zero) (1 / c) (div_pos zero_lt_one hc0)
  rw [Filter.eventually_inf_principal] at hev ⊢
  filter_upwards [hev] with n hn_ev hnA
  have hfn_pos : 0 < (|f n| : ℝ) := by exact_mod_cast abs_pos.mpr (hf_nz n hnA)
  have hgn_pos : 0 < (|g n| : ℝ) := by exact_mod_cast abs_pos.mpr (hg_nz n hnA)
  have hdist : |(f n : ℝ)| / |(g n : ℝ)| < 1 / c := by
    have h0 := hn_ev hnA
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))] at h0
    exact h0
  have h1 : (|f n| : ℝ) / (|g n| : ℝ) < 1 / c := by
    simpa [Int.cast_abs] using hdist
  have h2 : c < (|g n| : ℝ) / (|f n| : ℝ) := by
    rw [div_lt_div_iff₀ hgn_pos hc0] at h1
    rw [lt_div_iff₀ hfn_pos]
    nlinarith
  exact (le_max_left C 1).trans h2.le

private lemma exists_cofinite_single_pivot_solver (S : RationalStack κ)
    (i : Fin S.k1) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ B_i : Set ℕ, B_i ⊆ S.A ∧ (S.A \ B_i).Finite ∧
      ∀ n ∈ B_i, ∀ target : stackLayerUnion S → UnitAddCircle,
        ∃ t : ℝ, ∀ (j : Fin (S.l i)) (g : ℕ → (κ →₀ ℤ)) (hg : g ∈ S.B i j),
          dist (((g n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle)
            (target ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩) < ε / 4 := by
  classical
  -- Choose Kronecker uniform bounds `M_j` for each layer `j : Fin (S.l i)`.
  have hlayer_bound : ∀ j : Fin (S.l i),
      ∃ (h_star : ℕ → (κ →₀ ℤ)) (_ : h_star ∈ S.B i j) (θ : S.B i j → ℝ) (M_j : ℕ),
        (∀ h : S.B i j, Filter.Tendsto
          (fun n : ℕ ↦ (h.1 n (S.zeta i n) : ℝ) / (h_star n (S.zeta i n) : ℝ))
          (Filter.atTop ⊓ Filter.principal S.A) (nhds (θ h))) ∧
        (∀ y : {h : S.B i j // h.1 ≠ h_star} → UnitAddCircle, ∃ m : ℤ, |m| ≤ (M_j : ℤ) ∧
          ∀ h : {h : S.B i j // h.1 ≠ h_star},
            dist (((m : ℝ) * θ h.1 : ℝ) : UnitAddCircle) (y h) < ε / (16 * ((S.l i : ℝ) + 1))) := by
    intro j
    obtain ⟨h_star, hh_star, θ, hθ_lim, hθ_lin⟩ := S.prop_vi i j
    have hθ_star : θ ⟨h_star, hh_star⟩ = 1 := by
      have h_ev : (fun n : ℕ ↦ (h_star n (S.zeta i n) : ℝ) / (h_star n (S.zeta i n) : ℝ)) =ᶠ[
          Filter.atTop ⊓ Filter.principal S.A] fun _ ↦ (1 : ℝ) := by
        rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
        refine Filter.Eventually.of_forall fun n hnA ↦ ?_
        have hnz : (h_star n (S.zeta i n) : ℝ) ≠ 0 := by
          exact_mod_cast Finsupp.mem_support_iff.mp (S.prop_iii i j h_star hh_star n hnA)
        exact div_self hnz
      have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) (Filter.atTop ⊓ Filter.principal S.A)
          (nhds (θ ⟨h_star, hh_star⟩)) :=
        Filter.Tendsto.congr' h_ev (hθ_lim ⟨h_star, hh_star⟩)
      have hnebot : (Filter.atTop ⊓ Filter.principal S.A).NeBot := by
        rw [Filter.inf_principal_neBot_iff]
        intro U hU
        obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hU
        obtain ⟨n, hnA, hn_ge⟩ := (S.hA.sdiff (Set.finite_lt_nat N)).nonempty
        refine ⟨n, hN n ?_, hnA⟩
        by_contra hlt
        exact hn_ge (Nat.lt_of_not_ge hlt)
      exact (tendsto_const_nhds_iff.mp h1).symm
    have hη_pos : 0 < ε / (16 * ((S.l i : ℝ) + 1)) := by positivity
    obtain ⟨M_j, hM_j⟩ := compact_uniform_kronecker_of_linearIndependent hθ_lin
      (i_star := ⟨h_star, hh_star⟩) hθ_star hη_pos
    refine ⟨h_star, hh_star, θ, M_j, hθ_lim, fun y ↦ ?_⟩
    let y' : {h : S.B i j // h ≠ ⟨h_star, hh_star⟩} → UnitAddCircle :=
      fun h ↦ y ⟨h.1, fun hval ↦ h.2 (Subtype.ext hval)⟩
    obtain ⟨m, hm_abs, hm_dist⟩ := hM_j y'
    refine ⟨m, hm_abs, fun h ↦ ?_⟩
    exact hm_dist ⟨h.1, fun hsub ↦ h.2 (congrArg Subtype.val hsub)⟩
  choose h_star hh_star θ M_j hθ_lim hM_j using hlayer_bound
  -- Define explicit radius recursion `rad k n` for `k ≤ S.l i` (from `S.l i` down to `0`).
  let η : ℝ := ε / (16 * ((S.l i : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  let rad : ℕ → ℕ → ℝ := Nat.rec (fun _ ↦ 1 / 2) fun k prev n ↦
    min (prev n / 2)
      (if hk : k < S.l i then
        let j : Fin (S.l i) := ⟨S.l i - 1 - k, by omega⟩
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨h_star j, hh_star j⟩⟩) fun g : S.B i j ↦
          η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)
      else prev n / 2)
  have hrad_pos : ∀ k n, 0 < rad k n := by
    intro k n
    induction k with
    | zero => norm_num [rad]
    | succ k ih =>
      dsimp only [rad]
      refine lt_min (half_pos ih) ?_
      split_ifs with hk
      · rw [Finset.lt_inf'_iff]
        intro g _
        positivity
      · exact half_pos ih
  -- Show `rad k n * |h_star j n (ζ_i n)| → atTop` whenever `k + j.1 + 1 ≤ S.l i`.
  have hrad_tendsto : ∀ (j : Fin (S.l i)) (k : ℕ), k ≤ S.l i - 1 - j.1 →
      Filter.Tendsto (fun n : ℕ ↦ rad k n * |(h_star j n (S.zeta i n) : ℝ)|)
        (Filter.atTop ⊓ Filter.principal S.A) Filter.atTop := by
    intro j k hk_le
    have hh_nz : ∀ n ∈ S.A, h_star j n (S.zeta i n) ≠ 0 := fun n hnA ↦
      Finsupp.mem_support_iff.mp (S.prop_iii i j (h_star j) (hh_star j) n hnA)
    have hh_top : Filter.Tendsto (fun n : ℕ ↦ |(h_star j n (S.zeta i n) : ℝ)|)
        (Filter.atTop ⊓ Filter.principal S.A) Filter.atTop := by
      have h := strictMonoOn_intAbs_tendsto_atTop (S.prop_ix i j (h_star j) (hh_star j))
      simpa [Int.cast_abs] using h
    induction k with
    | zero =>
      simpa [rad] using Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hh_top
    | succ k ih =>
      have hk_prev : k ≤ S.l i - 1 - j.1 := Nat.le_of_succ_le hk_le
      have ih_prev := ih hk_prev
      have hhalf : Filter.Tendsto (fun n : ℕ ↦ (rad k n / 2) * |(h_star j n (S.zeta i n) : ℝ)|)
          (Filter.atTop ⊓ Filter.principal S.A) Filter.atTop := by
        have heq : (fun n : ℕ ↦ (rad k n / 2) * |(h_star j n (S.zeta i n) : ℝ)|) =
            fun n ↦ (1 / 2 : ℝ) * (rad k n * |(h_star j n (S.zeta i n) : ℝ)|) :=
          funext fun n ↦ by ring
        rw [heq]
        exact Filter.Tendsto.const_mul_atTop (by norm_num) ih_prev
      have hk_lt : k < S.l i := by omega
      let j' : Fin (S.l i) := ⟨S.l i - 1 - k, by omega⟩
      have hj_lt_j' : j.1 < j'.1 := by
        change j.1 < S.l i - 1 - k
        omega
      have hj'_ne : (Finset.univ : Finset (S.B i j')).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨h_star j', hh_star j'⟩⟩
      have hinf_top : Filter.Tendsto (fun n : ℕ ↦
          (Finset.univ.inf' hj'_ne fun g : S.B i j' ↦
            η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|)
          (Filter.atTop ⊓ Filter.principal S.A) Filter.atTop := by
        have hmin_term : ∀ g : S.B i j',
            Filter.Tendsto (fun n : ℕ ↦
              (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|)
              (Filter.atTop ⊓ Filter.principal S.A) Filter.atTop := by
          intro g
          have hg_nz : ∀ n ∈ S.A, g.1 n (S.zeta i n) ≠ 0 := fun n hnA ↦
            Finsupp.mem_support_iff.mp (S.prop_iii i j' g.1 g.2 n hnA)
          have hlim_ratio := (S.prop_vii i j j' hj_lt_j' g.1 g.2 (h_star j) (hh_star j)).2
          have hinv := tendsto_div_zero_inv_abs_tendsto_atTop hg_nz hh_nz hlim_ratio
          have hscaled : Filter.Tendsto (fun n : ℕ ↦
              (η / 2) * ((|h_star j n (S.zeta i n)| : ℝ) / (|g.1 n (S.zeta i n)| : ℝ)))
              (Filter.atTop ⊓ Filter.principal S.A) Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (half_pos hη_pos) hinv
          refine Filter.tendsto_atTop_mono' _ ?_ hscaled
          rw [Filter.EventuallyLE, Filter.eventually_inf_principal]
          refine Filter.Eventually.of_forall fun n hnA ↦ ?_
          have hg1 : (1 : ℝ) ≤ |(g.1 n (S.zeta i n) : ℝ)| := by
            have hg_int : (1 : ℤ) ≤ |g.1 n (S.zeta i n)| := Int.one_le_abs (hg_nz n hnA)
            exact_mod_cast hg_int
          have h_le2 : |(g.1 n (S.zeta i n) : ℝ)| + 1 ≤ 2 * |(g.1 n (S.zeta i n) : ℝ)| := by
            linarith
          have hdiv_le : (1 : ℝ) / (2 * |(g.1 n (S.zeta i n) : ℝ)|) ≤
              1 / (|(g.1 n (S.zeta i n) : ℝ)| + 1) :=
            one_div_le_one_div_of_le (by linarith) h_le2
          have hfinal : (η / 2) * (|(h_star j n (S.zeta i n) : ℝ)| / |(g.1 n (S.zeta i n) : ℝ)|) ≤
              (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)| := by
            calc (η / 2) * (|(h_star j n (S.zeta i n) : ℝ)| / |(g.1 n (S.zeta i n) : ℝ)|)
                = η * (1 / (2 * |(g.1 n (S.zeta i n) : ℝ)|)) *
                    |(h_star j n (S.zeta i n) : ℝ)| := by ring
              _ ≤ η * (1 / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) *
                    |(h_star j n (S.zeta i n) : ℝ)| := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hdiv_le hη_pos.le) (abs_nonneg _)
              _ = (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) *
                    |(h_star j n (S.zeta i n) : ℝ)| := by ring
          simpa [Int.cast_abs] using hfinal
        -- Finite infimum of functions tending to `atTop` tends to `atTop`.
        rw [Filter.tendsto_atTop]
        intro C
        have h_all : ∀ g : S.B i j',
            ∀ᶠ n in Filter.atTop ⊓ Filter.principal S.A,
              C ≤ (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)| :=
          fun g ↦ Filter.tendsto_atTop.mp (hmin_term g) C
        have h_fin := Filter.eventually_all.mpr h_all
        filter_upwards [h_fin] with n hn
        have h_le_inf : C ≤ Finset.univ.inf' hj'_ne (fun g : S.B i j' ↦
            (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|) :=
          (Finset.le_inf'_iff hj'_ne (fun g : S.B i j' ↦
            (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|)).mpr
              fun g _ ↦ hn g
        have h_inf_mul : Finset.univ.inf' hj'_ne (fun g : S.B i j' ↦
              (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|) ≤
            (Finset.univ.inf' hj'_ne fun g : S.B i j' ↦
              η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)| := by
          obtain ⟨g_min, _, hg_min_eq⟩ := Finset.exists_mem_eq_inf' hj'_ne
            (fun g : S.B i j' ↦ η / (|(g.1 n (S.zeta i n) : ℝ)| + 1))
          rw [hg_min_eq]
          exact Finset.inf'_le (fun g : S.B i j' ↦
            (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|)
            (Finset.mem_univ g_min)
        exact h_le_inf.trans h_inf_mul
      have hmin_both : Filter.Tendsto (fun n ↦
          min ((rad k n / 2) * |(h_star j n (S.zeta i n) : ℝ)|)
            ((Finset.univ.inf' hj'_ne fun g : S.B i j' ↦
              η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|))
          (Filter.atTop ⊓ Filter.principal S.A) Filter.atTop := by
        rw [Filter.tendsto_atTop]
        intro C
        filter_upwards [Filter.tendsto_atTop.mp hhalf C,
          Filter.tendsto_atTop.mp hinf_top C] with n h1 h2
        exact le_min h1 h2
      have heq_rad : (fun n : ℕ ↦ rad (k + 1) n * |(h_star j n (S.zeta i n) : ℝ)|) =
          fun n ↦ min ((rad k n / 2) * |(h_star j n (S.zeta i n) : ℝ)|)
            ((Finset.univ.inf' hj'_ne fun g : S.B i j' ↦
              η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) * |(h_star j n (S.zeta i n) : ℝ)|) := by
        ext n
        dsimp only [rad]
        rw [dite_eq_left hk_lt]
        exact min_mul_of_nonneg _ _ (abs_nonneg _)
      rw [heq_rad]
      exact hmin_both
  -- Extract a single threshold `N_i` such that on `S.A ∩ Set.Ici N_i`, both Kronecker conditions
  -- hold for every layer `j : Fin (S.l i)`.
  have hev_all : ∀ j : Fin (S.l i),
      ∀ᶠ n in Filter.atTop ⊓ Filter.principal S.A,
        2 * ((M_j j : ℝ) + 2) < rad (S.l i - 1 - j.1) n * |(h_star j n (S.zeta i n) : ℝ)| ∧
        ∀ h : S.B i j, ((M_j j : ℝ) + 2) *
          |(h.1 n (S.zeta i n) : ℝ) / (h_star j n (S.zeta i n) : ℝ) - θ j h| < η := by
    intro j
    have h1 := (Filter.tendsto_atTop.mp (hrad_tendsto j (S.l i - 1 - j.1) le_rfl))
      (2 * ((M_j j : ℝ) + 2) + 1)
    have h2 : ∀ h : S.B i j, ∀ᶠ n in Filter.atTop ⊓ Filter.principal S.A,
        ((M_j j : ℝ) + 2) *
          |(h.1 n (S.zeta i n) : ℝ) / (h_star j n (S.zeta i n) : ℝ) - θ j h| < η := by
      intro h
      have hM_pos : (0 : ℝ) < (M_j j : ℝ) + 2 := by positivity
      have hev := (Metric.tendsto_nhds.mp (hθ_lim j h)) (η / ((M_j j : ℝ) + 2))
        (div_pos hη_pos hM_pos)
      filter_upwards [hev] with n hn
      rw [Real.dist_eq] at hn
      exact (lt_div_iff₀' hM_pos).mp hn
    have h2_all := Filter.eventually_all.mpr h2
    filter_upwards [h1, h2_all] with n hn1 hn2
    exact ⟨by linarith, hn2⟩
  have hev_fin := Filter.eventually_all.mpr hev_all
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev_fin
  obtain ⟨N_i, hN_i⟩ := hev_fin
  refine ⟨S.A ∩ Set.Ici N_i, Set.inter_subset_left, ?_, ?_⟩
  · refine (Set.finite_lt_nat N_i).subset fun n hn ↦ ?_
    rcases hn with ⟨hnA, hnot⟩
    simp only [Set.mem_inter_iff, Set.mem_Ici, not_and, not_le] at hnot
    exact hnot hnA
  · intro n ⟨hnA, hnN⟩ target
    have hn_good := hN_i n hnN hnA
    -- Backwards induction on `k ≤ S.l i` constructing `t_k : ℝ` satisfying equations for all
    -- layers `j` with `S.l i - k ≤ j.1`.
    have hback : ∀ k : ℕ, k ≤ S.l i → ∃ t : ℝ,
        ∀ j : Fin (S.l i), S.l i - k ≤ j.1 → ∀ g : S.B i j,
          dist (((g.1 n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle)
            (target ⟨g.1, (mem_stackLayerUnion_iff S g.1).mpr ⟨i, j, g.2⟩⟩) <
            ((k : ℝ) + 1) * (2 * η) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨0, fun j hj _ ↦ ?_⟩
        omega
      | succ k ih =>
        obtain ⟨t_prev, ht_prev⟩ := ih (Nat.le_of_succ_le hk)
        have hk_lt : k < S.l i := hk
        let j : Fin (S.l i) := ⟨S.l i - 1 - k, by omega⟩
        have h_rad_gt : 2 * ((M_j j : ℝ) + 2) <
            rad k n * |(h_star j n (S.zeta i n) : ℝ)| := by
          have hk_sub : S.l i - 1 - j.1 = k := by
            change S.l i - 1 - (S.l i - 1 - k) = k
            omega
          have h0 := (hn_good j).1
          rwa [hk_sub] at h0
        have h_diff_lt := (hn_good j).2
        have hh_nz : (h_star j n (S.zeta i n) : ℝ) ≠ 0 := by
          exact_mod_cast Finsupp.mem_support_iff.mp (S.prop_iii i j (h_star j) (hh_star j) n hnA)
        have hh_abs_pos : 0 < |(h_star j n (S.zeta i n) : ℝ)| := abs_pos.mpr hh_nz
        -- Shift `t_prev` by `(s₀ + m) / h_star j n (ζ_i n)`!
        let targ_star : UnitAddCircle :=
          target ⟨h_star j, (mem_stackLayerUnion_iff S _).mpr ⟨i, j, hh_star j⟩⟩
        obtain ⟨s₀, hs₀_abs, hs₀_eq⟩ :=
          exists_shift_unitAddCircle_exact ((h_star j n (S.zeta i n) : ℝ) * t_prev) targ_star
        let t_base : ℝ := t_prev + s₀ / (h_star j n (S.zeta i n) : ℝ)
        let y : {h : S.B i j // h.1 ≠ h_star j} → UnitAddCircle := fun h ↦
          target ⟨h.1.1, (mem_stackLayerUnion_iff S _).mpr ⟨i, j, h.1.2⟩⟩ -
            (((h.1.1 n (S.zeta i n) : ℝ) * t_base : ℝ) : UnitAddCircle)
        obtain ⟨m, hm_abs, hm_dist⟩ := (hM_j j) y
        let t : ℝ := t_prev + (s₀ + (m : ℝ)) / (h_star j n (S.zeta i n) : ℝ)
        have ht_diff : |t - t_prev| ≤ rad k n / 2 := by
          have hnum : |s₀ + (m : ℝ)| ≤ (M_j j : ℝ) + 2 := by
            have hm_real : |(m : ℝ)| ≤ (M_j j : ℝ) := by exact_mod_cast hm_abs
            linarith [abs_add_le s₀ (m : ℝ)]
          have hdiv : |t - t_prev| = |s₀ + (m : ℝ)| / |(h_star j n (S.zeta i n) : ℝ)| := by
            have heq : t - t_prev = (s₀ + (m : ℝ)) / (h_star j n (S.zeta i n) : ℝ) := by
              simp only [t]; ring
            rw [heq, abs_div]
          rw [hdiv, div_le_iff₀ hh_abs_pos]
          linarith
        refine ⟨t, fun j' hj' g ↦ ?_⟩
        by_cases hj'_eq : j' = j
        · -- Handle `j' = j` cleanly by rewriting `g'` into `S.B i j` via `hj'_eq`.
          have hg_in_j : g.1 ∈ S.B i j := hj'_eq ▸ g.2
          let g_j : S.B i j := ⟨g.1, hg_in_j⟩
          by_cases hg_eq : g_j.1 = h_star j
          · have hmul : (g_j.1 n (S.zeta i n) : ℝ) * t =
                ((h_star j n (S.zeta i n) : ℝ) * t_prev + s₀) + (m : ℝ) := by
              rw [hg_eq]
              simp only [t]
              field_simp [hh_nz]
              ring
            have hcoe : (((g.1 n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle) = targ_star := by
              change (((g_j.1 n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle) = targ_star
              rw [hmul, AddCircle.coe_add, hs₀_eq]
              have hm0 : ((m : ℝ) : UnitAddCircle) = 0 := by
                rw [AddCircle.coe_eq_zero_iff]
                exact ⟨m, by simp⟩
              rw [hm0, add_zero]
            have htarg_eq : target ⟨g.1, (mem_stackLayerUnion_iff S g.1).mpr ⟨i, j', g.2⟩⟩ =
                targ_star :=
              congrArg target (Subtype.ext hg_eq)
            rw [hcoe, htarg_eq, dist_self]
            positivity
          · have hmul : (g.1 n (S.zeta i n) : ℝ) * t =
                (g.1 n (S.zeta i n) : ℝ) * t_base + (m : ℝ) * θ j g_j +
                  (m : ℝ) * ((g.1 n (S.zeta i n) : ℝ) / (h_star j n (S.zeta i n) : ℝ) -
                    θ j g_j) := by
              simp only [t, t_base]
              field_simp [hh_nz]
              ring
            have hcoe1 : dist (((g.1 n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle)
                (((g.1 n (S.zeta i n) : ℝ) * t_base + (m : ℝ) * θ j g_j : ℝ) : UnitAddCircle) ≤
                |(m : ℝ) * ((g.1 n (S.zeta i n) : ℝ) / (h_star j n (S.zeta i n) : ℝ) -
                  θ j g_j)| := by
              have hsub : (((g.1 n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle) =
                  (((g.1 n (S.zeta i n) : ℝ) * t_base + (m : ℝ) * θ j g_j +
                    (m : ℝ) * ((g.1 n (S.zeta i n) : ℝ) / (h_star j n (S.zeta i n) : ℝ) -
                      θ j g_j) : ℝ) : UnitAddCircle) := congrArg ((↑) : ℝ → UnitAddCircle) hmul
              have hle_abs := coe_add_dist_le_abs
                (x := (g.1 n (S.zeta i n) : ℝ) * t_base + (m : ℝ) * θ j g_j)
                (y := (m : ℝ) * ((g.1 n (S.zeta i n) : ℝ) /
                  (h_star j n (S.zeta i n) : ℝ) - θ j g_j))
                (z := (((g.1 n (S.zeta i n) : ℝ) * t_base +
                  (m : ℝ) * θ j g_j : ℝ) : UnitAddCircle))
              rw [hsub]
              simpa only [dist_self, zero_add] using hle_abs
            have hcoe2 : dist
                (((g.1 n (S.zeta i n) : ℝ) * t_base + (m : ℝ) * θ j g_j : ℝ) : UnitAddCircle)
                (target ⟨g.1, (mem_stackLayerUnion_iff S g.1).mpr ⟨i, j', g.2⟩⟩) =
                dist (((m : ℝ) * θ j g_j : ℝ) : UnitAddCircle) (y ⟨g_j, hg_eq⟩) := by
              rw [AddCircle.coe_add, dist_eq_norm, dist_eq_norm]
              congr 1
              simp only [y, g_j]
              abel
            have hterm1 : |(m : ℝ) * ((g.1 n (S.zeta i n) : ℝ) /
                (h_star j n (S.zeta i n) : ℝ) - θ j g_j)| < η := by
              rw [abs_mul]
              have hm_real : |(m : ℝ)| ≤ (M_j j : ℝ) + 2 := by
                have hm1 : |(m : ℝ)| ≤ (M_j j : ℝ) := by exact_mod_cast hm_abs
                linarith
              calc |(m : ℝ)| * |(g.1 n (S.zeta i n) : ℝ) / (h_star j n (S.zeta i n) : ℝ) -
                    θ j g_j| ≤ ((M_j j : ℝ) + 2) *
                    |(g.1 n (S.zeta i n) : ℝ) / (h_star j n (S.zeta i n) : ℝ) - θ j g_j| :=
                  mul_le_mul_of_nonneg_right hm_real (abs_nonneg _)
                _ < η := h_diff_lt g_j
            have hterm2 : dist (((m : ℝ) * θ j g_j : ℝ) : UnitAddCircle) (y ⟨g_j, hg_eq⟩) < η :=
              hm_dist ⟨g_j, hg_eq⟩
            have htri := dist_triangle
              (((g.1 n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle)
              (((g.1 n (S.zeta i n) : ℝ) * t_base + (m : ℝ) * θ j g_j : ℝ) : UnitAddCircle)
              (target ⟨g.1, (mem_stackLayerUnion_iff S g.1).mpr ⟨i, j', g.2⟩⟩)
            have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            have hbound : 2 * η ≤ ((k + 1 : ℕ) + 1 : ℝ) * (2 * η) := by
              have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
                linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
              nlinarith
            linarith
        · -- Case `j' ≠ j`, so `S.l i - k ≤ j'.1`: use `ht_prev` and `rad k n` bound!
          have hj'_prev : S.l i - k ≤ j'.1 := by
            have hne_val : j'.1 ≠ S.l i - 1 - k := fun h ↦ hj'_eq (Fin.ext h)
            omega
          have hprev_dist := ht_prev j' hj'_prev g
          have hrad_le_g : ∀ m : ℕ, S.l i - m ≤ j'.1 →
              rad m n ≤ η / (|(g.1 n (S.zeta i n) : ℝ)| + 1) := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ihm =>
              dsimp only [rad]
              by_cases hm_eq : j'.1 = S.l i - 1 - m
              · have hm_lt : m < S.l i := by omega
                rw [dite_eq_left hm_lt]
                refine (min_le_right _ _).trans ?_
                let j_m : Fin (S.l i) := ⟨S.l i - 1 - m, by omega⟩
                have hj'_eq_m : j' = j_m := Fin.ext hm_eq
                have hg_in_m : g.1 ∈ S.B i j_m := hj'_eq_m ▸ g.2
                exact Finset.inf'_le (fun x : S.B i j_m ↦
                  η / (|(x.1 n (S.zeta i n) : ℝ)| + 1)) (Finset.mem_univ ⟨g.1, hg_in_m⟩)
              · have hm_prev : S.l i - m ≤ j'.1 := by omega
                refine (min_le_left _ _).trans ?_
                have hpos_m := hrad_pos m n
                linarith [ihm hm_prev]
          have hrad_k_le := hrad_le_g k hj'_prev
          have hstep_le : |(g.1 n (S.zeta i n) : ℝ) * (t - t_prev)| ≤ η / 2 := by
            rw [abs_mul]
            have hdiff1 : |t - t_prev| ≤ (η / 2) / (|(g.1 n (S.zeta i n) : ℝ)| + 1) := by
              have hdiv : (η / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) / 2 =
                  (η / 2) / (|(g.1 n (S.zeta i n) : ℝ)| + 1) := by ring
              linarith
            have hden_pos : 0 < |(g.1 n (S.zeta i n) : ℝ)| + 1 := by positivity
            calc |(g.1 n (S.zeta i n) : ℝ)| * |t - t_prev|
                ≤ |(g.1 n (S.zeta i n) : ℝ)| *
                    ((η / 2) / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) :=
                  mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)
              _ ≤ (|(g.1 n (S.zeta i n) : ℝ)| + 1) *
                    ((η / 2) / (|(g.1 n (S.zeta i n) : ℝ)| + 1)) :=
                  mul_le_mul_of_nonneg_right (by linarith)
                    (div_nonneg (half_pos hη_pos).le hden_pos.le)
              _ = η / 2 := by
                  field_simp [hden_pos.ne']
          have hcoe_step : dist (((g.1 n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle)
              (target ⟨g.1, (mem_stackLayerUnion_iff S g.1).mpr ⟨i, j', g.2⟩⟩) ≤
              dist (((g.1 n (S.zeta i n) : ℝ) * t_prev : ℝ) : UnitAddCircle)
                (target ⟨g.1, (mem_stackLayerUnion_iff S g.1).mpr ⟨i, j', g.2⟩⟩) +
                |(g.1 n (S.zeta i n) : ℝ) * (t - t_prev)| := by
            have hmul_eq : (g.1 n (S.zeta i n) : ℝ) * t =
                (g.1 n (S.zeta i n) : ℝ) * t_prev +
                  (g.1 n (S.zeta i n) : ℝ) * (t - t_prev) := by ring
            rw [hmul_eq]
            exact coe_add_dist_le_abs
          have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast_k]
          linarith
    obtain ⟨t, ht⟩ := hback (S.l i) le_rfl
    refine ⟨t, fun j g hg ↦ ?_⟩
    have hdist := ht j (by simp) ⟨g, hg⟩
    have hlt_eps : ((S.l i : ℝ) + 1) * (2 * η) < ε / 4 := by
      have hl_pos : (0 : ℝ) < (S.l i : ℝ) + 1 := by positivity
      have heq : ((S.l i : ℝ) + 1) * (2 * η) = ε / 8 := by
        simp only [η]
        field_simp [hl_pos.ne']
        ring
      linarith
    exact lt_trans hdist hlt_eps


/-- Layer-union arc-equation solvability over a rational stack: given a rational stack `S`,
`0 < ε < 1 / 2`, and a finite coordinate set `D : Finset κ`, there exist a cofinite subset
`B ⊆ S.A` and positive lengths `γ : ℕ → ℝ` (`0 < γ n < 1 / 2` on `B`) such that for every
`n ∈ B`, every family `W : stackLayerUnion S → Set UnitAddCircle` of open arcs of length `ε`, and
every `ε`-arc function `ψ` with `ψ.support ⊆ D \ {S.nu i | i < S.k0}`, there exists an
`n`-solution `φ : ArcFun κ` of length `γ n` (`φ.IsDelta (γ n)`) with
`φ.support ⊆ ψ.support ∪ (stackLayerUnion S).biUnion (fun g ↦ (g n).support)` for the arc equation
`arcEquationOnFamily ψ B (stackLayerUnion S) (S.K n) _ W _`. -/
theorem prop_arcEquation_solve (S : RationalStack κ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (D : Finset κ) :
    ∃ (B : Set ℕ) (γ : ℕ → ℝ),
      B ⊆ S.A ∧ (S.A \ B).Finite ∧ (∀ n ∈ B, 0 < γ n ∧ γ n < 1 / 2) ∧
      ∀ n ∈ B, ∀ (W : stackLayerUnion S → Set UnitAddCircle)
        (hW : ∀ g : stackLayerUnion S, IsOpenArcOfLen ε (W g))
        (ψ : ArcFun κ),
        ψ.IsDelta ε →
        (∀ α ∈ ψ.support, α ∈ D ∧ ∀ i : Fin S.k0, S.nu i ≠ α) →
        ∃ φ : ArcFun κ,
          φ.IsDelta (γ n) ∧
          (by classical exact
            φ.support ⊆ ψ.support ∪ (stackLayerUnion S).biUnion fun g ↦ (g n).support) ∧
          (arcEquationOnFamily ψ B (stackLayerUnion S) (S.K n)
            (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n)) W
            (fun g ↦ (hW g).isOpenArc)).IsNSolution n φ := by
  classical
  -- Step 1: For each `i < S.k1`, get cofinite `B_i ⊆ S.A` solving layer `i`.
  have h_pivots : ∀ i : Fin S.k1, ∃ B_i : Set ℕ, B_i ⊆ S.A ∧ (S.A \ B_i).Finite ∧
      ∀ n ∈ B_i, ∀ target : stackLayerUnion S → UnitAddCircle,
        ∃ t : ℝ, ∀ (j : Fin (S.l i)) (g : ℕ → (κ →₀ ℤ)) (hg : g ∈ S.B i j),
          dist (((g n (S.zeta i n) : ℝ) * t : ℝ) : UnitAddCircle)
            (target ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩) < ε / 4 :=
    fun i ↦ exists_cofinite_single_pivot_solver S i hε0
  choose B_piv hB_sub hB_fin hB_solve using h_pivots
  -- Step 2: Exclude finitely many `n ∈ S.A` where `S.zeta i n ∈ D` for `S.k0 ≤ i < S.k1`.
  have hD_fin : ∀ i : Fin S.k1, S.k0 ≤ i.1 → {n ∈ S.A | S.zeta i n ∈ D}.Finite := by
    intro i hi
    have hinj : Set.InjOn (fun n : {n // n ∈ S.A ∧ S.zeta i n ∈ D} ↦ S.zeta i n.1)
        ((fun n : {n // n ∈ S.A ∧ S.zeta i n ∈ D} ↦ S.zeta i n.1) ⁻¹' (D : Set κ)) := by
      intro ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ _ hEq
      exact Subtype.ext (S.prop_ii_zeta i i hi hi n₁ hn₁.1 n₂ hn₂.1 hEq).2
    have hfin_sub : (Set.univ : Set {n // n ∈ S.A ∧ S.zeta i n ∈ D}).Finite := by
      refine (D.finite_toSet.preimage hinj).subset fun ⟨n, hn⟩ _ ↦ ?_
      exact hn.2
    exact hfin_sub.image Subtype.val |>.subset fun n hn ↦ ⟨⟨n, hn⟩, Set.mem_univ _, rfl⟩
  let B_D : Set ℕ :=
    S.A \ ⋃ (i : Fin S.k1) (_ : S.k0 ≤ i.1), {n ∈ S.A | S.zeta i n ∈ D}
  have hBD_sub : B_D ⊆ S.A := Set.sdiff_subset
  have hBD_fin : (S.A \ B_D).Finite := by
    have hfin_uni : (⋃ (i : Fin S.k1) (_ : S.k0 ≤ i.1), {n ∈ S.A | S.zeta i n ∈ D}).Finite :=
      Set.finite_iUnion fun i ↦ Set.finite_iUnion fun hi ↦ hD_fin i hi
    exact hfin_uni.subset fun n ⟨hnA, hnot⟩ ↦ by
      simp only [B_D, Set.mem_sdiff, not_and, not_not] at hnot
      exact hnot hnA
  let B : Set ℕ := B_D ∩ ⋂ i : Fin S.k1, B_piv i
  have hB_sub_A : B ⊆ S.A := Set.inter_subset_left.trans hBD_sub
  have hB_fin_diff : (S.A \ B).Finite := by
    have heq : S.A \ B = (S.A \ B_D) ∪ ⋃ i : Fin S.k1, (S.A \ B_piv i) := by
      ext n
      simp only [B, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
        Set.mem_iUnion, not_and, not_forall]
      tauto
    rw [heq]
    exact hBD_fin.union (Set.finite_iUnion hB_fin)
  -- Define `γ n` explicitly (independent of `W` and `ψ`!).
  let γ : ℕ → ℝ := fun n ↦
    min (1 / 4)
      (min (ε / (4 * (S.K n : ℝ)))
        (ε / (8 * (1 + ∑ g ∈ stackLayerUnion S, ∑ ξ ∈ (g n).support, |(g n ξ : ℝ)|))))
  have hγ_bounds : ∀ n ∈ B, 0 < γ n ∧ γ n < 1 / 2 := by
    intro n _
    have hK_pos : (0 : ℝ) < S.K n := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n)
    have hden_pos : (0 : ℝ) <
        1 + ∑ g ∈ stackLayerUnion S, ∑ ξ ∈ (g n).support, |(g n ξ : ℝ)| := by
      have hs : 0 ≤ ∑ g ∈ stackLayerUnion S, ∑ ξ ∈ (g n).support, |(g n ξ : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    refine ⟨?_, ?_⟩
    · refine lt_min (by norm_num)
        (lt_min (div_pos hε0 (by positivity)) (div_pos hε0 (by positivity)))
    · exact (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨B, γ, hB_sub_A, hB_fin_diff, hγ_bounds, ?_⟩
  intro n hnB W hW ψ hψ_delta hψ_supp
  have hnA : n ∈ S.A := hB_sub_A hnB
  have hnBD : n ∈ B_D := hnB.1
  have hnPiv : ∀ i : Fin S.k1, n ∈ B_piv i := fun i ↦ Set.mem_iInter.mp hnB.2 i
  have hK_pos : 0 < S.K n := lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n)
  have hK_real_pos : (0 : ℝ) < S.K n := by exact_mod_cast hK_pos
  have hγ_pos : 0 < γ n := (hγ_bounds n hnB).1
  have hγ_lt : γ n < 1 / 2 := (hγ_bounds n hnB).2
  -- Extract centers for `W g` and `ψ α`.
  choose cW hcW using fun g : stackLayerUnion S ↦ isOpenArcOfLen_symm_center (hW g)
  have hψ_center : ∀ α ∈ ψ.support, ∃ c : ℝ,
      ψ α = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - ε / 2) (c + ε / 2) :=
    fun α hα ↦ isOpenArcOfLen_symm_center (hψ_delta.2.2 α hα)
  choose cψ hcψ using fun α : ψ.support ↦ hψ_center α.1 α.2
  -- Disjointness: no `S.zeta i n` lies in `ψ.support`.
  have hzeta_notMem_ψ : ∀ i : Fin S.k1, S.zeta i n ∉ ψ.support := by
    intro i hmem
    rcases hψ_supp _ hmem with ⟨hD_mem, hnu_not⟩
    by_cases hi : i.1 < S.k0
    · exact hnu_not ⟨i.1, hi⟩ (S.prop_i ⟨i.1, hi⟩ n hnA).symm
    · have hi_ge : S.k0 ≤ i.1 := Nat.le_of_not_lt hi
      have hbad : n ∈ ⋃ (i' : Fin S.k1) (_ : S.k0 ≤ i'.1), {m ∈ S.A | S.zeta i' m ∈ D} :=
        Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi_ge, hnA, hD_mem⟩⟩
      exact hnBD.2 hbad
  -- Pivot injectivity on `i : Fin S.k1` at `n ∈ S.A`.
  have hzeta_inj : Function.Injective (fun i : Fin S.k1 ↦ S.zeta i n) := by
    intro i₁ i₂ hEq
    by_cases hi₁ : i₁.1 < S.k0 <;> by_cases hi₂ : i₂.1 < S.k0
    · have h1 := S.prop_i ⟨i₁.1, hi₁⟩ n hnA
      have h2 := S.prop_i ⟨i₂.1, hi₂⟩ n hnA
      have hnu : (⟨i₁.1, hi₁⟩ : Fin S.k0) = ⟨i₂.1, hi₂⟩ :=
        S.prop_ii_nu (by simpa [h1, h2] using hEq)
      exact Fin.ext (by simpa using congrArg Fin.val hnu)
    · have h1 := S.prop_i ⟨i₁.1, hi₁⟩ n hnA
      exfalso
      exact S.prop_ii_disj ⟨i₁.1, hi₁⟩ i₂ (Nat.le_of_not_lt hi₂) n hnA
        (by simpa [h1] using hEq)
    · have h2 := S.prop_i ⟨i₂.1, hi₂⟩ n hnA
      exfalso
      exact S.prop_ii_disj ⟨i₂.1, hi₂⟩ i₁ (Nat.le_of_not_lt hi₁) n hnA
        (by simpa [h2] using hEq.symm)
    · exact (S.prop_ii_zeta i₁ i₂ (Nat.le_of_not_lt hi₁) (Nat.le_of_not_lt hi₂) n hnA n hnA
        hEq).1
  -- Define non-pivot base values `x_base α` for `α : κ`.
  let x_base : κ → ℝ := fun α ↦
    if hα : α ∈ ψ.support then cψ ⟨α, hα⟩ / (S.K n : ℝ) else 0
  -- Choose pivot values `t_piv : ∀ m ≤ S.k1, ...` by backwards induction from `S.k1` down to `0`!
  have hpiv_ind : ∀ m : ℕ, m ≤ S.k1 → ∃ t_vec : Fin S.k1 → ℝ,
      let x : κ → ℝ := fun α ↦
        if hi : ∃ i : Fin S.k1, S.zeta i n = α then t_vec hi.choose else x_base α
      ∀ i : Fin S.k1, S.k1 - m ≤ i.1 →
        ∀ (j : Fin (S.l i)) (g : ℕ → (κ →₀ ℤ)) (hg : g ∈ S.B i j),
          dist (((∑ α ∈ (g n).support, (g n α : ℝ) * x α : ℝ) : UnitAddCircle))
            (cW ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩ : UnitAddCircle) < ε / 4 := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ ↦ 0, fun i hi _ _ _ ↦ ?_⟩
      omega
    | succ m ih =>
      obtain ⟨t_prev, ht_prev⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < S.k1 := hm
      let i_cur : Fin S.k1 := ⟨S.k1 - 1 - m, by omega⟩
      let x_prev : κ → ℝ := fun α ↦
        if hi : ∃ i : Fin S.k1, S.zeta i n = α then t_prev hi.choose else x_base α
      let rem : stackLayerUnion S → ℝ := fun g ↦
        ∑ α ∈ (g.1 n).support.erase (S.zeta i_cur n), (g.1 n α : ℝ) * x_prev α
      let target : stackLayerUnion S → UnitAddCircle := fun g ↦
        (cW g : UnitAddCircle) - (rem g : UnitAddCircle)
      obtain ⟨t_cur, ht_cur⟩ := hB_solve i_cur n (hnPiv i_cur) target
      let t_vec : Fin S.k1 → ℝ := fun i ↦ if i = i_cur then t_cur else t_prev i
      refine ⟨t_vec, fun i hi j g hg ↦ ?_⟩
      let x : κ → ℝ := fun α ↦
        if hi' : ∃ i' : Fin S.k1, S.zeta i' n = α then t_vec hi'.choose else x_base α
      have hx_at_i_cur : x (S.zeta i_cur n) = t_cur := by
        have hex : ∃ i' : Fin S.k1, S.zeta i' n = S.zeta i_cur n := ⟨i_cur, rfl⟩
        have hch : hex.choose = i_cur := hzeta_inj hex.choose_spec
        simp only [x, dite_eq_left hex, hch, t_vec, ite_true]
      have hx_ne_i_cur : ∀ α, α ≠ S.zeta i_cur n → x α = x_prev α := by
        intro α hα_ne
        by_cases hex : ∃ i' : Fin S.k1, S.zeta i' n = α
        · have hne' : hex.choose ≠ i_cur := by
            intro heq
            exact hα_ne (by rw [← hex.choose_spec, heq])
          simp only [x, x_prev, dite_eq_left hex, t_vec, ite_eq_right hne']
        · simp only [x, x_prev, dite_eq_right hex]
      by_cases hi_eq : i = i_cur
      · have hg_in_cur : g ∈ S.B i_cur (Fin.cast (by rw [hi_eq]) j) := hi_eq ▸ hg
        let j_cur : Fin (S.l i_cur) := Fin.cast (by rw [hi_eq]) j
        have hmem_supp : S.zeta i_cur n ∈ (g n).support :=
          S.prop_iii i_cur j_cur g hg_in_cur n hnA
        have hsum_split : (∑ α ∈ (g n).support, (g n α : ℝ) * x α) =
            (g n (S.zeta i_cur n) : ℝ) * t_cur +
              rem ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩ := by
          rw [← Finset.add_sum_erase (g n).support (fun α ↦ (g n α : ℝ) * x α) hmem_supp,
            hx_at_i_cur]
          congr 1
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [hx_ne_i_cur α (Finset.mem_erase.mp hα).1]
        have hcoe_split :
            (((∑ α ∈ (g n).support, (g n α : ℝ) * x α : ℝ) : UnitAddCircle)) =
              (((g n (S.zeta i_cur n) : ℝ) * t_cur : ℝ) : UnitAddCircle) +
                (rem ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩ : UnitAddCircle) := by
          rw [hsum_split, AddCircle.coe_add]
        rw [hcoe_split, dist_eq_norm]
        have hsub_eq : (((g n (S.zeta i_cur n) : ℝ) * t_cur : ℝ) : UnitAddCircle) +
            (rem ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩ : UnitAddCircle) -
            (cW ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩ : UnitAddCircle) =
            (((g n (S.zeta i_cur n) : ℝ) * t_cur : ℝ) : UnitAddCircle) -
              target ⟨g, (mem_stackLayerUnion_iff S g).mpr ⟨i, j, hg⟩⟩ := by
          simp only [target]
          abel
        rw [hsub_eq, ← dist_eq_norm]
        exact ht_cur j_cur g hg_in_cur
      · have hi_prev : S.k1 - m ≤ i.1 := by
          have hne_val : i.1 ≠ S.k1 - 1 - m := fun h ↦ hi_eq (Fin.ext h)
          omega
        have hi_cur_lt : i_cur.1 < i.1 := by
          have hne_val : i.1 ≠ S.k1 - 1 - m := fun h ↦ hi_eq (Fin.ext h)
          change S.k1 - 1 - m < i.1
          omega
        have hnot_mem : S.zeta i_cur n ∉ (g n).support := S.prop_iv i_cur i hi_cur_lt j g hg n hnA
        have hsum_eq : (∑ α ∈ (g n).support, (g n α : ℝ) * x α) =
            ∑ α ∈ (g n).support, (g n α : ℝ) * x_prev α := by
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hne : α ≠ S.zeta i_cur n := fun h ↦ hnot_mem (h ▸ hα)
          rw [hx_ne_i_cur α hne]
        rw [hsum_eq]
        exact ht_prev i hi_prev j g hg
  obtain ⟨t_vec, ht_vec⟩ := hpiv_ind S.k1 le_rfl
  let x : κ → ℝ := fun α ↦
    if hi : ∃ i : Fin S.k1, S.zeta i n = α then t_vec hi.choose else x_base α
  -- Construct `φ` supported on `F_n`.
  -- Construct `φ` supported on `F_n`.
  let F_n : Finset κ := ψ.support ∪ (stackLayerUnion S).biUnion fun g ↦ (g n).support
  let φ : ArcFun κ := centeredArcFun F_n x (γ n) hγ_pos
  have hφ_supp : φ.support = F_n := centeredArcFun_support F_n x hγ_pos hγ_lt
  have hφ_delta : φ.IsDelta (γ n) := centeredArcFun_isDelta F_n x hγ_pos hγ_lt
  refine ⟨φ, hφ_delta, hφ_supp.le, hnB, ?_, ?_⟩
  · -- Check `(φ.scale (S.K n) hK_pos).Le ψ`.
    intro α
    by_cases hαψ : α ∈ ψ.support
    · have hαFn : α ∈ F_n := Finset.mem_union_left _ hαψ
      have hx_α : x α = cψ ⟨α, hαψ⟩ / (S.K n : ℝ) := by
        have hnot_piv : ¬∃ i : Fin S.k1, S.zeta i n = α := by
          rintro ⟨i, rfl⟩
          exact hzeta_notMem_ψ i hαψ
        simp only [x, dite_eq_right hnot_piv, x_base, dite_eq_left hαψ]
      have hscale_α : (φ.scale (S.K n) hK_pos) α =
          ((↑) : ℝ → UnitAddCircle) ''
            Set.Ioo (cψ ⟨α, hαψ⟩ - (S.K n : ℝ) * (γ n / 2))
              (cψ ⟨α, hαψ⟩ + (S.K n : ℝ) * (γ n / 2)) := by
        rw [centeredArcFun_scale_apply_of_mem F_n x hγ_pos hK_pos hαFn]
        have hmul_c : (S.K n : ℝ) * x α = cψ ⟨α, hαψ⟩ := by
          rw [hx_α]
          field_simp [hK_real_pos.ne']
        rw [hmul_c]
      have hγK : (S.K n : ℝ) * (γ n / 2) < ε / 2 := by
        have hle : γ n ≤ ε / (4 * (S.K n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
        calc (S.K n : ℝ) * (γ n / 2)
            ≤ (S.K n : ℝ) * ((ε / (4 * (S.K n : ℝ))) / 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (by norm_num))
                hK_real_pos.le
          _ = ε / 8 := by field_simp [hK_real_pos.ne']; ring
          _ < ε / 2 := by linarith
      refine Or.inr ?_
      change closure ((φ.scale (S.K n) hK_pos) α) ⊆ ψ α
      rw [hscale_α, hcψ ⟨α, hαψ⟩, closure_coe_image_Ioo_solver (by nlinarith)]
      exact Set.image_mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · change (φ.scale (S.K n) hK_pos) α = ψ α ∨ closure ((φ.scale (S.K n) hK_pos) α) ⊆ ψ α
      rw [ψ.apply_eq_univ_of_notMem_support hαψ]
      exact Or.inr (Set.subset_univ _)
  · -- Check `∀ g : stackLayerUnion S, φ.eval (g.1 n) ⊆ W g`.
    intro g
    obtain ⟨i, j, hg⟩ := (mem_stackLayerUnion_iff S g.1).mp g.2
    have hsupp_sub : (g.1 n).support ⊆ F_n := by
      intro α hα
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨g.1, g.2, hα⟩))
    have heval_sub : φ.eval (g.1 n) ⊆
        ((↑) : ℝ → UnitAddCircle) ''
          Set.Icc ((∑ α ∈ (g.1 n).support, (g.1 n α : ℝ) * x α) -
              (∑ α ∈ (g.1 n).support, |(g.1 n α : ℝ)|) * (γ n / 2))
            ((∑ α ∈ (g.1 n).support, (g.1 n α : ℝ) * x α) +
              (∑ α ∈ (g.1 n).support, |(g.1 n α : ℝ)|) * (γ n / 2)) :=
      centeredArcFun_eval_subset_Icc F_n x hγ_pos hsupp_sub
    have hrad_g : (∑ α ∈ (g.1 n).support, |(g.1 n α : ℝ)|) * (γ n / 2) < ε / 8 := by
      have hle_sum : (∑ α ∈ (g.1 n).support, |(g.1 n α : ℝ)|) ≤
          1 + ∑ g' ∈ stackLayerUnion S, ∑ α ∈ (g' n).support, |(g' n α : ℝ)| := by
        have h1 : (∑ α ∈ (g.1 n).support, |(g.1 n α : ℝ)|) ≤
            ∑ g' ∈ stackLayerUnion S, ∑ α ∈ (g' n).support, |(g' n α : ℝ)| :=
          Finset.single_le_sum (f := fun g' ↦ ∑ α ∈ (g' n).support, |(g' n α : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) g.2
        linarith
      have hle_γ : γ n ≤
          ε / (8 * (1 + ∑ g' ∈ stackLayerUnion S, ∑ α ∈ (g' n).support, |(g' n α : ℝ)|)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hden_pos : (0 : ℝ) <
          1 + ∑ g' ∈ stackLayerUnion S, ∑ α ∈ (g' n).support, |(g' n α : ℝ)| := by
        have hs : 0 ≤ ∑ g' ∈ stackLayerUnion S, ∑ α ∈ (g' n).support, |(g' n α : ℝ)| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      calc (∑ α ∈ (g.1 n).support, |(g.1 n α : ℝ)|) * (γ n / 2)
          ≤ (1 + ∑ g' ∈ stackLayerUnion S, ∑ α ∈ (g' n).support, |(g' n α : ℝ)|) *
              ((ε / (8 * (1 + ∑ g' ∈ stackLayerUnion S,
                ∑ α ∈ (g' n).support, |(g' n α : ℝ)|))) / 2) :=
            mul_le_mul hle_sum (div_le_div_of_nonneg_right hle_γ (by norm_num))
              (by positivity) hden_pos.le
        _ = ε / 16 := by field_simp [hden_pos.ne']; ring
        _ < ε / 8 := by linarith
    have hcenter_dist := ht_vec i (by simp) j g.1 hg
    have hc_eq : cW ⟨g.1, (mem_stackLayerUnion_iff S g.1).mpr ⟨i, j, hg⟩⟩ = cW g := rfl
    rw [hc_eq] at hcenter_dist
    let S_x : ℝ := ∑ α ∈ (g.1 n).support, (g.1 n α : ℝ) * x α
    have hnorm_diff : |S_x - cW g - (round (S_x - cW g) : ℝ)| < ε / 4 := by
      rw [← UnitAddCircle.norm_eq, AddCircle.coe_sub, ← dist_eq_norm]
      exact hcenter_dist
    let k_r : ℤ := round (S_x - cW g)
    have hdiff_bounds := abs_lt.mp hnorm_diff
    refine heval_sub.trans ?_
    change ((↑) : ℝ → UnitAddCircle) '' Set.Icc _ _ ⊆ W g
    rw [hcW g]
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨t - (k_r : ℝ), ⟨?_, ?_⟩, ?_⟩
    · linarith [hdiff_bounds.1]
    · linarith [hdiff_bounds.2]
    · rw [sub_eq_add_neg, AddCircle.coe_add]
      have hk0 : (((-(k_r : ℤ) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨-k_r, by simp⟩
      have hk0' : ((-((k_r : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
        simpa only [Int.cast_neg] using hk0
      rw [hk0', add_zero]


/-- Scaled-rational-family arc-equation solvability over a rational stack: given a rational stack
`S`, a finite rational sequence family `C_fam` whose scalings `arcSolverIntScale S.K h` on `S.A`
agree with distinct elements of `stackLayerUnion S`, `0 < ε < 1 / 2`, and a finite coordinate set
`D`, there exist a cofinite subset `B ⊆ S.A` and positive lengths `γ : ℕ → ℝ` (`0 < γ n < 1 / 2`
on `B`) solving `(φ.scale (S.K n) _).Le ψ` and `φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h` with
`φ.support ⊆ ψ.support ∪ (stackLayerUnion S).biUnion (fun g ↦ (g n).support)` for all `n ∈ B`,
all length-`ε` arc families `W`, and all `ε`-arc functions `ψ` with
`ψ.support ⊆ D \ {S.nu i | i < S.k0}`. -/
theorem prop_arcEquation_solve_scaled (S : RationalStack κ)
    {C_fam : Finset (ℕ → (κ →₀ ℚ))}
    (hC_in_B : ∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n)
    (hC_inj : ∀ h₁ ∈ C_fam, ∀ h₂ ∈ C_fam,
      (∀ n ∈ S.A, arcSolverIntScale S.K h₁ n = arcSolverIntScale S.K h₂ n) → h₁ = h₂)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (D : Finset κ) :
    ∃ (B : Set ℕ) (γ : ℕ → ℝ),
      B ⊆ S.A ∧ (S.A \ B).Finite ∧ (∀ n ∈ B, 0 < γ n ∧ γ n < 1 / 2) ∧
      ∀ n ∈ B, ∀ (W : C_fam → Set UnitAddCircle), (∀ h : C_fam, IsOpenArcOfLen ε (W h)) →
        ∀ (ψ : ArcFun κ),
        ψ.IsDelta ε →
        (∀ α ∈ ψ.support, α ∈ D ∧ ∀ i : Fin S.k0, S.nu i ≠ α) →
        ∃ φ : ArcFun κ,
          φ.IsDelta (γ n) ∧
          (by classical exact
            φ.support ⊆ ψ.support ∪ (stackLayerUnion S).biUnion fun g ↦ (g n).support) ∧
          (φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le ψ ∧
          ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h := by
  classical
  obtain ⟨B, γ, hB_sub, hB_fin, hγ_bounds, hsolve⟩ := prop_arcEquation_solve S hε0 hε1 D
  choose g_of hg_mem hg_eq using fun h : C_fam ↦ hC_in_B h.1 h.2
  have hg_inj : Function.Injective g_of := by
    intro h₁ h₂ hEq
    apply Subtype.ext
    refine hC_inj h₁.1 h₁.2 h₂.1 h₂.2 fun m hmA ↦ ?_
    rw [hg_eq h₁ m hmA, hg_eq h₂ m hmA, hEq]
  refine ⟨B, γ, hB_sub, hB_fin, hγ_bounds, ?_⟩
  intro n hnB W hW ψ hψ_delta hψ_supp
  let W_allB : stackLayerUnion S → Set UnitAddCircle := fun g ↦
    if hg : ∃ h : C_fam, g_of h = g.1 then W hg.choose
    else ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 ε
  have hW_allB : ∀ g : stackLayerUnion S, IsOpenArcOfLen ε (W_allB g) := by
    intro g
    by_cases hg : ∃ h : C_fam, g_of h = g.1
    · simp only [W_allB, dite_eq_left hg]
      exact hW hg.choose
    · simp only [W_allB, dite_eq_right hg]
      exact ⟨hε0, 0, by rw [zero_add]⟩
  obtain ⟨φ, hφ_delta, hφ_supp, hφ_sol⟩ := hsolve n hnB W_allB hW_allB ψ hψ_delta hψ_supp
  rcases hφ_sol with ⟨_, hφ_le, hφ_eval⟩
  refine ⟨φ, hφ_delta, hφ_supp, hφ_le, fun h ↦ ?_⟩
  have hnA : n ∈ S.A := hB_sub hnB
  rw [hg_eq h n hnA]
  have hsub := hφ_eval ⟨g_of h, hg_mem h⟩
  have hex : ∃ h' : C_fam, g_of h' = g_of h := ⟨h, rfl⟩
  have hch : hex.choose = h := hg_inj hex.choose_spec
  change φ.eval (g_of h n) ⊆ W_allB ⟨g_of h, hg_mem h⟩ at hsub
  rwa [show W_allB ⟨g_of h, hg_mem h⟩ = W h from by
    simp only [W_allB, dite_eq_left hex, hch]] at hsub

/-- Scaled-rational-family arc-equation solvability when `C_fam` is $\mathbb{Q}$-linearly
independent on `S.A` and `S.K • C_fam` agrees on `S.A` with elements of `stackLayerUnion S`. -/
theorem prop_arcEquation_solve_linearIndep (S : RationalStack κ)
    {C_fam : Finset (ℕ → (κ →₀ ℚ))}
    (hC_int : ∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n)
    (hC_in_B : ∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n)
    (hC_LI_on_A : ∀ c : C_fam → ℚ, (∀ n ∈ S.A, ∑ h : C_fam, c h • h.1 n = 0) → c = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (D : Finset κ) :
    ∃ (B : Set ℕ) (γ : ℕ → ℝ),
      B ⊆ S.A ∧ (S.A \ B).Finite ∧ (∀ n ∈ B, 0 < γ n ∧ γ n < 1 / 2) ∧
      ∀ n ∈ B, ∀ (W : C_fam → Set UnitAddCircle), (∀ h : C_fam, IsOpenArcOfLen ε (W h)) →
        ∀ (ψ : ArcFun κ),
        ψ.IsDelta ε →
        (∀ α ∈ ψ.support, α ∈ D ∧ ∀ i : Fin S.k0, S.nu i ≠ α) →
        ∃ φ : ArcFun κ,
          φ.IsDelta (γ n) ∧
          (by classical exact
            φ.support ⊆ ψ.support ∪ (stackLayerUnion S).biUnion fun g ↦ (g n).support) ∧
          (φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le ψ ∧
          ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h := by
  classical
  have hC_inj : ∀ h₁ ∈ C_fam, ∀ h₂ ∈ C_fam,
      (∀ n ∈ S.A, arcSolverIntScale S.K h₁ n = arcSolverIntScale S.K h₂ n) → h₁ = h₂ := by
    intro h₁ hh₁ h₂ hh₂ hEq
    by_contra hne
    let c : C_fam → ℚ := fun h ↦
      if h.1 = h₁ then 1 else if h.1 = h₂ then -1 else 0
    have hc_rel : ∀ n ∈ S.A, ∑ h : C_fam, c h • h.1 n = 0 := by
      intro n hnA
      obtain ⟨g₁, hg₁⟩ := hC_int n hnA h₁ hh₁
      obtain ⟨g₂, hg₂⟩ := hC_int n hnA h₂ hh₂
      have hs1 : arcSolverIntScale S.K h₁ n = g₁ := arcSolverIntScale_eq_of_intToRatFinsupp hg₁
      have hs2 : arcSolverIntScale S.K h₂ n = g₂ := arcSolverIntScale_eq_of_intToRatFinsupp hg₂
      have hg_eq : g₁ = g₂ := by rw [← hs1, ← hs2, hEq n hnA]
      have hKn_ne : (S.K n : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n)).ne'
      have h12 : h₁ n = h₂ n := by
        have hsmul : (S.K n : ℚ) • h₁ n = (S.K n : ℚ) • h₂ n := by
          rw [← hg₁, ← hg₂, hg_eq]
        exact smul_right_injective (κ →₀ ℚ) hKn_ne hsmul
      let s₁ : C_fam := ⟨h₁, hh₁⟩
      let s₂ : C_fam := ⟨h₂, hh₂⟩
      have hs12 : s₁ ≠ s₂ := fun hs ↦ hne (congrArg Subtype.val hs)
      rw [← Finset.add_sum_erase Finset.univ (fun h : C_fam ↦ c h • h.1 n)
          (Finset.mem_univ s₁),
        ← Finset.add_sum_erase (Finset.univ.erase s₁) (fun h : C_fam ↦ c h • h.1 n)
          (Finset.mem_erase.mpr ⟨hs12.symm, Finset.mem_univ s₂⟩)]
      have hrest : ∑ h ∈ (Finset.univ.erase s₁).erase s₂, c h • h.1 n = 0 := by
        refine Finset.sum_eq_zero fun h hh ↦ ?_
        have hne2 : h.1 ≠ h₂ := fun hval ↦ (Finset.mem_erase.mp hh).1 (Subtype.ext hval)
        have hne1 : h.1 ≠ h₁ := fun hval ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1 (Subtype.ext hval)
        simp [c, hne1, hne2]
      rw [hrest, add_zero]
      have hc1 : c s₁ = 1 := ite_eq_left rfl
      have hc2 : c s₂ = -1 := by simp [c, s₂, Ne.symm hne]
      rw [hc1, hc2, one_smul, neg_one_smul]
      change h₁ n + -(h₂ n) = 0
      rw [h12, add_neg_cancel]
    have hc0 := hC_LI_on_A c hc_rel
    have h10 : (1 : ℚ) = 0 := by simpa [c] using congrFun hc0 ⟨h₁, hh₁⟩
    exact one_ne_zero h10
  exact prop_arcEquation_solve_scaled S hC_in_B hC_inj hε0 hε1 D


end StackSolver

end Papers.arxiv_2210_08688
