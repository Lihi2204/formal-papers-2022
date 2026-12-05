module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_01863.PartialBijection
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Tactic

/-!
# Locally Bi-Lipschitz Maps on $F_\sigma$ Subsets

Formalization of the definitions of Lipschitz maps on closed sets, locally (piecewise) Lipschitz
maps on $F_\sigma$ subsets, and the inverse semigroup $\mathrm{PBLBL}(Y)$ of partial bijective
locally bi-Lipschitz maps between $F_\sigma$ subsets of a metric space $Y$ from Section 6 of
V. Manuilov, *Inverse semigroups of metrics on doubles related to certain subsets*
(`arXiv:2212.01863v1`, standard Lean axioms).

## Main declarations

- `Papers.arxiv_2212_01863.IsLipschitzOn`
- `Papers.arxiv_2212_01863.IsLocallyLipschitzOn`
- `Papers.arxiv_2212_01863.IsLocallyBiLipschitz`
- `Papers.arxiv_2212_01863.PartialLocallyBiLipschitz`
- `Papers.arxiv_2212_01863.PartialLocallyBiLipschitz.instInverseSemigroup`
- `Papers.arxiv_2212_01863.PartialLocallyBiLipschitz.subtypeMulHom`

## Source correspondence

- `main.tex`, Section 6 (lines 439–456: definitions of
  Lipschitz maps on closed sets, locally Lipschitz maps on $F_\sigma$ subsets, locally
  bi-Lipschitz partial bijections, and the inverse semigroup $\mathrm{PBLBL}(Y)$).
-/

public section

namespace Papers.arxiv_2212_01863

/-- A map $f : X \to Y$ between metric spaces is *Lipschitz on* $S \subseteq X$ if there exists
$K > 1$ such that $d_Y(f(x_1), f(x_2)) \le K d_X(x_1, x_2)$ for all $x_1, x_2 \in S$. -/
def IsLipschitzOn {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (S : Set X) : Prop :=
  ∃ K : ℝ, 1 < K ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, dist (f x₁) (f x₂) ≤ K * dist x₁ x₂

/-- Definitional characterization of `IsLipschitzOn`. -/
@[simp, grind =]
theorem isLipschitzOn_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    {S : Set X} :
    IsLipschitzOn f S ↔
      ∃ K : ℝ, 1 < K ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, dist (f x₁) (f x₂) ≤ K * dist x₁ x₂ :=
  Iff.rfl

/-- A map $f : X \to Y$ is *locally (piecewise) Lipschitz on* an $F_\sigma$ subset $A \subseteq X$
if $A$ admits a monotone exhaustion $A = \bigcup_{m \in \mathbb{N}} A_m$ by closed sets $A_m$ on
each of which $f$ is Lipschitz. -/
def IsLocallyLipschitzOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (A : Set X) : Prop :=
  ∃ F : ℕ → Set X, Monotone F ∧ (∀ m, IsClosed (F m)) ∧ A = ⋃ m, F m ∧
    ∀ m, IsLipschitzOn f (F m)

/-- Definitional characterization of `IsLocallyLipschitzOn`. -/
@[simp, grind =]
theorem isLocallyLipschitzOn_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    {A : Set X} :
    IsLocallyLipschitzOn f A ↔
      ∃ F : ℕ → Set X, Monotone F ∧ (∀ m, IsClosed (F m)) ∧ A = ⋃ m, F m ∧
        ∀ m, IsLipschitzOn f (F m) :=
  Iff.rfl

/-- A partial bijection $p \in \mathrm{PB}(Y)$ is *locally bi-Lipschitz* if its domain and range are
exhausted by matching monotone sequences of closed sets $(A_m)$ and $(B_m = p(A_m))$ on which both
$p$ and $p^{-1}$ are Lipschitz. -/
def IsLocallyBiLipschitz {Y : Type*} [MetricSpace Y] (p : PartialBijection Y) : Prop :=
  ∃ (A B : ℕ → Set Y),
    Monotone A ∧ (∀ m, IsClosed (A m)) ∧ p.dom = ⋃ m, A m ∧
    Monotone B ∧ (∀ m, IsClosed (B m)) ∧ p.ran = ⋃ m, B m ∧
    ∀ m, ∃ K : ℝ, 1 < K ∧
      (∀ x ∈ A m, ∃ y ∈ B m, y ∈ p.toPEquiv x) ∧
      (∀ y ∈ B m, ∃ x ∈ A m, y ∈ p.toPEquiv x) ∧
      (∀ x₁ ∈ A m, ∀ y₁, y₁ ∈ p.toPEquiv x₁ →
        ∀ x₂ ∈ A m, ∀ y₂, y₂ ∈ p.toPEquiv x₂ →
          K⁻¹ * dist x₁ x₂ ≤ dist y₁ y₂ ∧ dist y₁ y₂ ≤ K * dist x₁ x₂)

/-- Definitional characterization of `IsLocallyBiLipschitz`. -/
@[simp, grind =]
theorem isLocallyBiLipschitz_iff {Y : Type*} [MetricSpace Y] {p : PartialBijection Y} :
    IsLocallyBiLipschitz p ↔
      ∃ (A B : ℕ → Set Y),
        Monotone A ∧ (∀ m, IsClosed (A m)) ∧ p.dom = ⋃ m, A m ∧
        Monotone B ∧ (∀ m, IsClosed (B m)) ∧ p.ran = ⋃ m, B m ∧
        ∀ m, ∃ K : ℝ, 1 < K ∧
          (∀ x ∈ A m, ∃ y ∈ B m, y ∈ p.toPEquiv x) ∧
          (∀ y ∈ B m, ∃ x ∈ A m, y ∈ p.toPEquiv x) ∧
          (∀ x₁ ∈ A m, ∀ y₁, y₁ ∈ p.toPEquiv x₁ →
            ∀ x₂ ∈ A m, ∀ y₂, y₂ ∈ p.toPEquiv x₂ →
              K⁻¹ * dist x₁ x₂ ≤ dist y₁ y₂ ∧ dist y₁ y₂ ≤ K * dist x₁ x₂) :=
  Iff.rfl

theorem isLocallyBiLipschitz_one {Y : Type*} [MetricSpace Y] :
    IsLocallyBiLipschitz (1 : PartialBijection Y) := by
  refine ⟨fun _ ↦ Set.univ, fun _ ↦ Set.univ,
    fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ isClosed_univ,
    by simp [PartialBijection.dom_one, Set.iUnion_const],
    fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ isClosed_univ,
    by simp [PartialBijection.ran_one, Set.iUnion_const],
    fun _ ↦ ⟨2, by norm_num, fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩,
      fun y _ ↦ ⟨y, Set.mem_univ y, by simp⟩, fun x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ ↦ ?_⟩⟩
  simp only [PartialBijection.toPEquiv_one, PEquiv.refl_apply, Option.mem_def,
    Option.some.injEq] at hy₁ hy₂
  subst hy₁; subst hy₂
  have hd : 0 ≤ dist x₁ x₂ := dist_nonneg
  constructor <;> linarith

theorem isLocallyBiLipschitz_zero {Y : Type*} [MetricSpace Y] :
    IsLocallyBiLipschitz (0 : PartialBijection Y) := by
  refine ⟨fun _ ↦ ∅, fun _ ↦ ∅,
    fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ isClosed_empty, by simp [PartialBijection.dom_zero],
    fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ isClosed_empty, by simp [PartialBijection.ran_zero],
    fun _ ↦ ⟨2, by norm_num, by simp, by simp, by simp⟩⟩

theorem isLocallyBiLipschitz_star {Y : Type*} [MetricSpace Y]
    {p : PartialBijection Y} (hp : IsLocallyBiLipschitz p) :
    IsLocallyBiLipschitz (star p) := by
  rcases hp with ⟨A, B, hAmono, hAcl, hAeq, hBmono, hBcl, hBeq, hlip⟩
  refine ⟨B, A, hBmono, hBcl, (PartialBijection.dom_star p).trans hBeq,
    hAmono, hAcl, (PartialBijection.ran_star p).trans hAeq, fun m ↦ ?_⟩
  rcases hlip m with ⟨K, hK, hAB, hBA, hdist⟩
  have hKpos : 0 < K := by linarith
  refine ⟨K, hK,
    fun y hy ↦ let ⟨x, hx, hxy⟩ := hBA y hy; ⟨x, hx, (PEquiv.mem_iff_mem p.toPEquiv).mpr hxy⟩,
    fun x hx ↦ let ⟨y, hy, hxy⟩ := hAB x hx; ⟨y, hy, (PEquiv.mem_iff_mem p.toPEquiv).mpr hxy⟩,
    fun y₁ hy₁ x₁ hx₁ y₂ hy₂ x₂ hx₂ ↦ ?_⟩
  obtain ⟨x₁', hx₁'A, hy₁x₁'⟩ := hBA y₁ hy₁
  obtain ⟨x₂', hx₂'A, hy₂x₂'⟩ := hBA y₂ hy₂
  have hx₁_eq : x₁ = x₁' := Option.some.inj
    ((Option.mem_def.mp hx₁).symm.trans
      (Option.mem_def.mp ((PEquiv.mem_iff_mem p.toPEquiv).mpr hy₁x₁')))
  have hx₂_eq : x₂ = x₂' := Option.some.inj
    ((Option.mem_def.mp hx₂).symm.trans
      (Option.mem_def.mp ((PEquiv.mem_iff_mem p.toPEquiv).mpr hy₂x₂')))
  subst hx₁_eq; subst hx₂_eq
  obtain ⟨hlo, hhi⟩ := hdist x₁ hx₁'A y₁ hy₁x₁' x₂ hx₂'A y₂ hy₂x₂'
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ hKpos]; linarith
  · have h1 := mul_le_mul_of_nonneg_left hlo hKpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul] at h1
    exact h1

theorem isLocallyBiLipschitz_mul {Y : Type*} [MetricSpace Y]
    {p q : PartialBijection Y} (hp : IsLocallyBiLipschitz p) (hq : IsLocallyBiLipschitz q) :
    IsLocallyBiLipschitz (p * q) := by
  rcases hp with ⟨Ap, Bp, hApmono, hApcl, hApeq, hBpmono, hBpcl, hBpeq, hlipp⟩
  rcases hq with ⟨Aq, Bq, hAqmono, hAqcl, hAqeq, hBqmono, hBqcl, hBqeq, hlipq⟩
  let A : ℕ → Set Y := fun m ↦ {x ∈ Aq m | ∃ y ∈ Bq m ∩ Ap m, y ∈ q.toPEquiv x}
  let B : ℕ → Set Y := fun m ↦ {z ∈ Bp m | ∃ y ∈ Bq m ∩ Ap m, z ∈ p.toPEquiv y}
  have hAmono : Monotone A := fun m n hmn x ⟨hxAq, y, ⟨hyBq, hyAp⟩, hyx⟩ ↦
    ⟨hAqmono hmn hxAq, y, ⟨hBqmono hmn hyBq, hApmono hmn hyAp⟩, hyx⟩
  have hBmono : Monotone B := fun m n hmn z ⟨hzBp, y, ⟨hyBq, hyAp⟩, hzy⟩ ↦
    ⟨hBpmono hmn hzBp, y, ⟨hBqmono hmn hyBq, hApmono hmn hyAp⟩, hzy⟩
  have hAcl : ∀ m, IsClosed (A m) := fun m ↦ by
    rw [← isSeqClosed_iff_isClosed]; intro seq x hseq htend
    have hxAq : x ∈ Aq m := (hAqcl m).isSeqClosed (fun k ↦ (hseq k).1) htend
    rcases hlipq m with ⟨Kq, hKq, hABq, _, hdistq⟩
    obtain ⟨y, hyBq, hyx⟩ := hABq x hxAq
    have hseq_y : ∀ k, ∃ yk ∈ Bq m ∩ Ap m, yk ∈ q.toPEquiv (seq k) := fun k ↦ (hseq k).2
    choose yk hyk_mem hyk_rel using hseq_y
    have hyk_tend : Filter.Tendsto yk Filter.atTop (nhds y) := by
      rw [Metric.tendsto_atTop] at htend ⊢; intro ε hε
      have hKq_pos : 0 < Kq := by linarith
      obtain ⟨N, hN⟩ := htend (ε / Kq) (div_pos hε hKq_pos)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle := (hdistq (seq k) (hseq k).1 (yk k) (hyk_rel k) x hxAq y hyx).2
      have hlt := hN k hk
      calc dist (yk k) y ≤ Kq * dist (seq k) x := hle
        _ < Kq * (ε / Kq) := mul_lt_mul_of_pos_left hlt hKq_pos
        _ = ε := mul_div_cancel₀ ε hKq_pos.ne'
    have hyAp : y ∈ Ap m := (hApcl m).isSeqClosed (fun k ↦ (hyk_mem k).2) hyk_tend
    exact ⟨hxAq, y, ⟨hyBq, hyAp⟩, hyx⟩
  have hBcl : ∀ m, IsClosed (B m) := fun m ↦ by
    rw [← isSeqClosed_iff_isClosed]; intro seq z hseq htend
    have hzBp : z ∈ Bp m := (hBpcl m).isSeqClosed (fun k ↦ (hseq k).1) htend
    rcases hlipp m with ⟨Kp, hKp, _, hBAp, hdistp⟩
    obtain ⟨y, hyAp, hzy⟩ := hBAp z hzBp
    have hseq_y : ∀ k, ∃ yk ∈ Bq m ∩ Ap m, seq k ∈ p.toPEquiv yk := fun k ↦ (hseq k).2
    choose yk hyk_mem hyk_rel using hseq_y
    have hyk_tend : Filter.Tendsto yk Filter.atTop (nhds y) := by
      rw [Metric.tendsto_atTop] at htend ⊢; intro ε hε
      have hKp_pos : 0 < Kp := by linarith
      obtain ⟨N, hN⟩ := htend (ε / Kp) (div_pos hε hKp_pos)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlo := (hdistp (yk k) (hyk_mem k).2 (seq k) (hyk_rel k) y hyAp z hzy).1
      rw [inv_mul_le_iff₀ hKp_pos] at hlo
      have hlt := hN k hk
      calc dist (yk k) y ≤ Kp * dist (seq k) z := hlo
        _ < Kp * (ε / Kp) := mul_lt_mul_of_pos_left hlt hKp_pos
        _ = ε := mul_div_cancel₀ ε hKp_pos.ne'
    have hyBq : y ∈ Bq m := (hBqcl m).isSeqClosed (fun k ↦ (hyk_mem k).1) hyk_tend
    exact ⟨hzBp, y, ⟨hyBq, hyAp⟩, hzy⟩
  refine ⟨A, B, hAmono, hAcl, ?_, hBmono, hBcl, ?_, fun m ↦ ?_⟩
  · ext x; simp only [PartialBijection.mem_dom_iff, PartialBijection.toPEquiv_mul,
      PEquiv.mem_trans, Set.mem_iUnion, A, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine ⟨fun ⟨z, y, hyx, hzy⟩ ↦ ?_, fun ⟨m, _, y, _, hyx⟩ ↦ ?_⟩
    · have hx_dom : x ∈ q.dom := PartialBijection.mem_dom_iff.mpr ⟨y, hyx⟩
      have hy_ran : y ∈ q.ran := PartialBijection.mem_ran_iff.mpr ⟨x, hyx⟩
      have hy_dom : y ∈ p.dom := PartialBijection.mem_dom_iff.mpr ⟨z, hzy⟩
      obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp (hAqeq ▸ hx_dom)
      obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp (hBqeq ▸ hy_ran)
      obtain ⟨m₃, hm₃⟩ := Set.mem_iUnion.mp (hApeq ▸ hy_dom)
      let m := max m₁ (max m₂ m₃)
      exact ⟨m, hAqmono (le_max_left _ _) hm₁, y,
        ⟨hBqmono ((le_max_left _ _).trans (le_max_right _ _)) hm₂,
         hApmono ((le_max_right _ _).trans (le_max_right _ _)) hm₃⟩, hyx⟩
    · have hy_dom : y ∈ p.dom := by
        rw [hApeq]; exact Set.mem_iUnion.mpr ⟨m, ‹y ∈ Bq m ∧ y ∈ Ap m›.2⟩
      obtain ⟨z, hzy⟩ := PartialBijection.mem_dom_iff.mp hy_dom
      exact ⟨z, y, hyx, hzy⟩
  · ext z; simp only [PartialBijection.mem_ran_iff, PartialBijection.toPEquiv_mul,
      PEquiv.mem_trans, Set.mem_iUnion, B, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine ⟨fun ⟨x, y, hyx, hzy⟩ ↦ ?_, fun ⟨m, _, y, _, hzy⟩ ↦ ?_⟩
    · have hz_ran : z ∈ p.ran := PartialBijection.mem_ran_iff.mpr ⟨y, hzy⟩
      have hy_ran : y ∈ q.ran := PartialBijection.mem_ran_iff.mpr ⟨x, hyx⟩
      have hy_dom : y ∈ p.dom := PartialBijection.mem_dom_iff.mpr ⟨z, hzy⟩
      obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp (hBpeq ▸ hz_ran)
      obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp (hBqeq ▸ hy_ran)
      obtain ⟨m₃, hm₃⟩ := Set.mem_iUnion.mp (hApeq ▸ hy_dom)
      let m := max m₁ (max m₂ m₃)
      exact ⟨m, hBpmono (le_max_left _ _) hm₁, y,
        ⟨hBqmono ((le_max_left _ _).trans (le_max_right _ _)) hm₂,
         hApmono ((le_max_right _ _).trans (le_max_right _ _)) hm₃⟩, hzy⟩
    · have hy_ran : y ∈ q.ran := by
        rw [hBqeq]; exact Set.mem_iUnion.mpr ⟨m, ‹y ∈ Bq m ∧ y ∈ Ap m›.1⟩
      obtain ⟨x, hyx⟩ := PartialBijection.mem_ran_iff.mp hy_ran
      exact ⟨x, y, hyx, hzy⟩
  · rcases hlipp m with ⟨Kp, hKp, hABp, hBAp, hdistp⟩
    rcases hlipq m with ⟨Kq, hKq, _, hBAq, hdistq⟩
    have hKp_pos : 0 < Kp := by linarith
    have hKq_pos : 0 < Kq := by linarith
    refine ⟨Kp * Kq, by nlinarith, ?_, ?_, ?_⟩
    · rintro x ⟨_, y, ⟨hyBq, hyAp⟩, hyx⟩
      obtain ⟨z, hzBp, hzy⟩ := hABp y hyAp
      exact ⟨z, ⟨hzBp, y, ⟨hyBq, hyAp⟩, hzy⟩,
        (PEquiv.mem_trans q.toPEquiv p.toPEquiv x z).mpr ⟨y, hyx, hzy⟩⟩
    · rintro z ⟨_, y, ⟨hyBq, hyAp⟩, hzy⟩
      obtain ⟨x, hxAq, hyx⟩ := hBAq y hyBq
      exact ⟨x, ⟨hxAq, y, ⟨hyBq, hyAp⟩, hyx⟩,
        (PEquiv.mem_trans q.toPEquiv p.toPEquiv x z).mpr ⟨y, hyx, hzy⟩⟩
    · rintro x₁ ⟨hx₁Aq, y₁, ⟨_, hy₁Ap⟩, hy₁x₁⟩ z₁ hzx₁ x₂ ⟨hx₂Aq, y₂, ⟨_, hy₂Ap⟩, hy₂x₂⟩ z₂ hzx₂
      rcases (PEquiv.mem_trans q.toPEquiv p.toPEquiv x₁ z₁).mp hzx₁ with ⟨y₁', hy₁'x₁, hz₁y₁'⟩
      rcases (PEquiv.mem_trans q.toPEquiv p.toPEquiv x₂ z₂).mp hzx₂ with ⟨y₂', hy₂'x₂, hz₂y₂'⟩
      have hy₁_eq : y₁ = y₁' := Option.some.inj
        ((Option.mem_def.mp hy₁x₁).symm.trans (Option.mem_def.mp hy₁'x₁))
      have hy₂_eq : y₂ = y₂' := Option.some.inj
        ((Option.mem_def.mp hy₂x₂).symm.trans (Option.mem_def.mp hy₂'x₂))
      subst hy₁_eq; subst hy₂_eq
      obtain ⟨hlo_q, hhi_q⟩ := hdistq x₁ hx₁Aq y₁ hy₁x₁ x₂ hx₂Aq y₂ hy₂x₂
      obtain ⟨hlo_p, hhi_p⟩ := hdistp y₁ hy₁Ap z₁ hz₁y₁' y₂ hy₂Ap z₂ hz₂y₂'
      refine ⟨?_, ?_⟩
      · calc (Kp * Kq)⁻¹ * dist x₁ x₂
            = Kp⁻¹ * (Kq⁻¹ * dist x₁ x₂) := by rw [mul_inv, mul_assoc]
          _ ≤ Kp⁻¹ * dist y₁ y₂ := mul_le_mul_of_nonneg_left hlo_q (inv_nonneg.mpr hKp_pos.le)
          _ ≤ dist z₁ z₂ := hlo_p
      · calc dist z₁ z₂ ≤ Kp * dist y₁ y₂ := hhi_p
          _ ≤ Kp * (Kq * dist x₁ x₂) := mul_le_mul_of_nonneg_left hhi_q hKp_pos.le
          _ = Kp * Kq * dist x₁ x₂ := (mul_assoc Kp Kq _).symm

/-- The inverse semigroup $\mathrm{PBLBL}(Y)$ of partial bijective locally bi-Lipschitz maps
between $F_\sigma$ subsets of a metric space $Y$. -/
@[expose] def PartialLocallyBiLipschitz (Y : Type*) [MetricSpace Y] : Type _ :=
  {p : PartialBijection Y // IsLocallyBiLipschitz p}

namespace PartialLocallyBiLipschitz

/-- Extensionality for `PartialLocallyBiLipschitz Y` via underlying `PartialBijection`. -/
@[ext] theorem ext {Y : Type*} [MetricSpace Y] {p q : PartialLocallyBiLipschitz Y}
    (h : p.1 = q.1) : p = q := Subtype.ext h

/-- Graph-membership extensionality for `PartialLocallyBiLipschitz Y`. -/
theorem ext_mem_iff {Y : Type*} [MetricSpace Y] {p q : PartialLocallyBiLipschitz Y}
    (h : ∀ x y : Y, y ∈ p.1.toPEquiv x ↔ y ∈ q.1.toPEquiv x) : p = q :=
  Subtype.ext (PartialBijection.ext_mem_iff h)

/-- Multiplication on `PartialLocallyBiLipschitz Y` inherited from `PartialBijection Y`. -/
instance instMul (Y : Type*) [MetricSpace Y] : Mul (PartialLocallyBiLipschitz Y) where
  mul p q := ⟨p.1 * q.1, isLocallyBiLipschitz_mul p.2 q.2⟩

/-- Definitional underlying `PartialBijection` of `p * q`. -/
@[simp, grind =] theorem coe_mul {Y : Type*} [MetricSpace Y]
    (p q : PartialLocallyBiLipschitz Y) : (p * q).1 = p.1 * q.1 := rfl

/-- Multiplicative identity `1` on `PartialLocallyBiLipschitz Y`. -/
instance instOne (Y : Type*) [MetricSpace Y] : One (PartialLocallyBiLipschitz Y) where
  one := ⟨1, isLocallyBiLipschitz_one⟩

/-- Definitional underlying `PartialBijection` of `1`. -/
@[simp, grind =] theorem coe_one {Y : Type*} [MetricSpace Y] :
    (1 : PartialLocallyBiLipschitz Y).1 = 1 := rfl

/-- Absorbing zero element `0` on `PartialLocallyBiLipschitz Y`. -/
instance instZero (Y : Type*) [MetricSpace Y] : Zero (PartialLocallyBiLipschitz Y) where
  zero := ⟨0, isLocallyBiLipschitz_zero⟩

/-- Definitional underlying `PartialBijection` of `0`. -/
@[simp, grind =] theorem coe_zero {Y : Type*} [MetricSpace Y] :
    (0 : PartialLocallyBiLipschitz Y).1 = 0 := rfl

/-- Partial inversion `star` on `PartialLocallyBiLipschitz Y`. -/
instance instStar (Y : Type*) [MetricSpace Y] : Star (PartialLocallyBiLipschitz Y) where
  star p := ⟨star p.1, isLocallyBiLipschitz_star p.2⟩

/-- Definitional underlying `PartialBijection` of `star p`. -/
@[simp, grind =] theorem coe_star {Y : Type*} [MetricSpace Y]
    (p : PartialLocallyBiLipschitz Y) : (star p).1 = star p.1 := rfl

/-- `InverseSemigroup` structure on `PartialLocallyBiLipschitz Y`. -/
instance instInverseSemigroup (Y : Type*) [MetricSpace Y] :
    InverseSemigroup (PartialLocallyBiLipschitz Y) where
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  star_involutive a := Subtype.ext (star_involutive a.1)
  star_mul a b := Subtype.ext (star_mul a.1 b.1)
  mul_star_mul_self a := Subtype.ext (InverseSemigroup.mul_star_mul_self a.1)
  comm_of_idempotent he hf :=
    Subtype.ext (InverseSemigroup.comm_of_idempotent (congrArg Subtype.val he)
      (congrArg Subtype.val hf))

/-- `1` is a two-sided multiplicative identity on `PartialLocallyBiLipschitz Y`. -/
instance instIsOneIdentity (Y : Type*) [MetricSpace Y] :
    IsOneIdentity (PartialLocallyBiLipschitz Y) where
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)

/-- `0` is a two-sided absorbing element on `PartialLocallyBiLipschitz Y`. -/
instance instIsZeroAbsorbing (Y : Type*) [MetricSpace Y] :
    IsZeroAbsorbing (PartialLocallyBiLipschitz Y) where
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)

/-- Canonical injective semigroup homomorphism
$\mathrm{PBLBL}(Y) \hookrightarrow \mathrm{PB}(Y)$. -/
@[expose] def subtypeMulHom (Y : Type*) [MetricSpace Y] :
    PartialLocallyBiLipschitz Y →ₙ* PartialBijection Y where
  toFun p := p.1
  map_mul' _ _ := rfl

/-- Evaluation of `PartialLocallyBiLipschitz.subtypeMulHom`. -/
@[simp] theorem subtypeMulHom_apply {Y : Type*} [MetricSpace Y]
    (p : PartialLocallyBiLipschitz Y) : subtypeMulHom Y p = p.1 := rfl

/-- Injectivity of $\mathrm{PBLBL}(Y) \hookrightarrow \mathrm{PB}(Y)$. -/
theorem subtypeMulHom_injective (Y : Type*) [MetricSpace Y] :
    Function.Injective (subtypeMulHom Y) :=
  Subtype.val_injective

end PartialLocallyBiLipschitz

end Papers.arxiv_2212_01863
