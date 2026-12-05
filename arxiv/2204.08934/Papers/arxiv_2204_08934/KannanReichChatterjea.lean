module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi,
   "$\varphi-$fixed point theorems in $C^{\ast}-$algebra valued partial metric spaces",
   arXiv:2204.08934, https://arxiv.org/abs/2204.08934. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08934.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Kannan, Reich, and Chatterjea $\varphi$-Fixed Point Theorems (`arXiv:2204.08934v1`, §3)

This module formalizes Theorems 3.15, 3.17, and 3.19 together with Remarks 3.16, 3.18, and 3.20
of Hafida Massit and Mohamed Rossafi, *$\varphi$-fixed point theorems in $C^{\ast}$-algebra valued
partial metric spaces* (`arXiv:2204.08934v1`), under standard Lean axioms.

## Main declarations

- **Kannan-type $(F, \varphi)$-contractions (`main.tex`, lines 520–596)**:
  - `theorem_3_15_subset`, `theorem_3_15_isPhiPicard`, `theorem_3_15`: Theorem 3.15.
  - `remark_3_16_kannan_fixed_point`: Remark 3.16 (Kannan's fixed point theorem on complete
    C⋆-algebra valued metric spaces).
- **Reich-type $(F, \varphi)$-contractions (`main.tex`, lines 597–672)**:
  - `theorem_3_17_subset`, `theorem_3_17_isPhiPicard`, `theorem_3_17`: Theorem 3.17.
  - `remark_3_18_reich_fixed_point`: Remark 3.18 (Reich's fixed point theorem on complete
    C⋆-algebra valued metric spaces).
- **Chatterjea-type $(F, \varphi)$-contractions (`main.tex`, lines 673–751)**:
  - `theorem_3_19_subset`: Part (i) of Theorem 3.19 ($F_T \subseteq Z_\varphi$), valid for all
    $F \in \mathcal{F}$.
  - `erratum_theorem_3_19_not_isPhiPicard`, `refutation_theorem_3_19`: Genuine counterexample on
    $(\mathbb{Z}, \mathbb{C})$ with $F(a, b, c) = (e^{2\,\mathrm{Re}(a)} - 1) + b + c \in
    \mathcal{F}$, $\varphi \equiv 0$, $k = 1 / 3 \in (0, 1 / 2)$, and $T(m) = m + 1$, together
    with the literal refutation of part (ii) of Theorem 3.19 without subadditivity of $F$.
  - `IsSubadditiveSymmetricControl`, `isSubadditiveSymmetricControl_sumControl`,
    `theorem_3_19_isPhiPicard`, `theorem_3_19_repaired`: Sharp repair of Theorem 3.19 for
    monotone, subadditive, $(2, 3)$-symmetric control functions $F \in \mathcal{F}$ (including
    `sumControl`).
  - `remark_3_20_chatterjea_fixed_point`: Remark 3.20 (Chatterjea's fixed point theorem on
    complete C⋆-algebra valued metric spaces).

## Source correspondence

- `main.tex`:
  - Theorem 3.15 (lines 520–594) and Remark 3.16 (lines 595–596).
  - Theorem 3.17 (lines 597–670) and Remark 3.18 (lines 671–672).
  - Theorem 3.19 (lines 673–749) and Remark 3.20 (lines 750–751).

## Source discrepancies

- Theorem 3.19(ii) (`main.tex`, lines 673–749): in the proof (`main.tex`, lines 711–713), the
  estimate $F(d(T^{n+1}x, T^n x), \varphi(T^{n+1}x), \varphi(T^n x)) \le
  k F(d(T^{n-1}x, T^{n+1}x), \varphi(T^{n-1}x), \varphi(T^{n+1}x))$ does not imply a geometric
  decay bound for arbitrary superlinear $F \in \mathcal{F}$, and line 731 miswrites the Chatterjea
  right-hand side at $(T^n x, z)$. On $(\mathbb{Z}, \mathbb{C}, |m - n|)$ with
  $F(a, b, c) = (e^{2\,\mathrm{Re}(a)} - 1) + b + c \in \mathcal{F}$, $\varphi \equiv 0$,
  $k = 1 / 3$, and $T(m) = m + 1$, all hypotheses of Theorem 3.19 hold while $F_T = \emptyset$
  (`erratum_theorem_3_19_not_isPhiPicard`, `refutation_theorem_3_19`). Under coordinatewise
  monotonicity, subadditivity, and symmetry in the second and third arguments
  (`IsSubadditiveSymmetricControl`, satisfied by $F(a, b, c) = a + b + c$), Theorem 3.19(ii)
  holds with geometric rate $k / (1 - k) \in (0, 1)$ (`theorem_3_19_repaired`). See
  `Papers/arxiv_2204_08934/README.md`.
-/

public section

namespace Papers.arxiv_2204_08934

open CStarValuedMetric Filter Set
open scoped Topology ComplexOrder

/-! ### 1. Shared Order, Iteration, and $\varphi$-Picard Assembly Helpers -/

section SharedHelpers

/-- In a star-ordered C⋆-algebra, the closed positive cone $A_+$ preserves sequential order
inequalities under norm convergence: if $u_n \le v_n$ for all $n$, $u_n \to a$, and $v_n \to b$,
then $a \le b$. -/
private lemma le_of_tendsto_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {u v : ℕ → A} {a b : A} (huv : ∀ n, u n ≤ v n) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) :
    a ≤ b :=
  sub_nonneg.mp <|
    le_of_tendsto_of_tendsto tendsto_const_nhds (hv.sub hu)
      (Filter.Eventually.of_forall fun n ↦ sub_nonneg.mpr (huv n))

/-- If $a \le r \cdot (a + b)$ with $r < 1$, then $a \le (r / (1 - r)) \cdot b$. -/
private lemma le_div_one_sub_smul_of_le_smul_add {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} {r : ℝ} (hr1 : r < 1) (hle : a ≤ r • (a + b)) :
    a ≤ (r / (1 - r)) • b := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hsub : (1 - r) • a ≤ r • b := by
    rw [sub_smul, one_smul, sub_le_iff_le_add]
    exact hle.trans_eq (by rw [smul_add, add_comm])
  have hmul := smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr hpos.le)
  rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_smul, inv_mul_eq_div] at hmul

/-- Shifted orbit convergence helper: if $T^n x \to z$ and $\varphi(T^{n+1} x) \to 0$, then
$T^{n+1} x \to z$, $T^{n+2} x \to z$, and $\varphi(T^{n+2} x) \to 0$. -/
private lemma orbit_shifted_converges {X A : Type*} [CStarAlgebra A] {d : X → X → A} {φ : X → A}
    {T : X → X} {x z : X} (hz : ConvergesTo d (fun n ↦ T^[n] x) z)
    (hphi_succ : Tendsto (fun n ↦ φ (T^[n + 1] x)) atTop (𝓝 0)) :
    ConvergesTo d (fun n ↦ T^[n + 1] x) z ∧
      ConvergesTo d (fun n ↦ T^[n + 2] x) z ∧
      Tendsto (fun n ↦ φ (T^[n + 2] x)) atTop (𝓝 0) := by
  have hz_succ : ConvergesTo d (fun n ↦ T^[n + 1] x) z :=
    (convergesTo_add_iff (u := fun n ↦ T^[n] x) 1).mpr hz
  have hz_succ2 : ConvergesTo d (fun n ↦ T^[n + 2] x) z :=
    (convergesTo_add_iff (u := fun n ↦ T^[n + 1] x) 1).mpr hz_succ
  exact ⟨hz_succ, hz_succ2, (tendsto_add_atTop_iff_nat 1).mpr hphi_succ⟩

/-- Deduces $d(u, v) = 0$ from $F(d(u, v), y, z) \le r \cdot F(d(u, v), y, z)$ when $r < 1$ and
$y, z \ge 0$. -/
private lemma eq_of_control_le_smul {X A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : X → X → A} {F : A → A → A → A} {u v : X} {y z : A} {r : ℝ}
    (hd : IsCStarMetric d) (hF : IsControlFunction F) (hy : 0 ≤ y) (hz : 0 ≤ z) (hr : r < 1)
    (hle : F (d u v) y z ≤ r • F (d u v) y z) :
    u = v := by
  have hF0 : F (d u v) y z = 0 :=
    eq_zero_of_nonneg_of_le_smul (hF.nonneg (hd.nonneg u v) hy hz) hr hle
  have hd0 : d u v = 0 :=
    le_antisymm ((hF.le_first (hd.nonneg u v) hy hz).trans_eq hF0) (hd.nonneg u v)
  exact hd.eq_of_eq_zero hd0

/-- Assembles `IsPhiPicard d φ T` on `[Nonempty X]` from per-orbit convergence to a
$\varphi$-fixed point together with uniqueness on $F_T \cap Z_\varphi$. -/
private lemma isPhiPicard_of_orbit_and_unique {X A : Type*} [CStarAlgebra A] [Nonempty X]
    {d : X → X → A} {φ : X → A} {T : X → X}
    (horbit : ∀ x : X, ∃ z : X, ConvergesTo d (fun n ↦ T^[n] x) z ∧ φ z = 0 ∧ T z = z)
    (huniq : ∀ u v : X, u ∈ fixedPointSet T ∩ zeroSet φ →
      v ∈ fixedPointSet T ∩ zeroSet φ → u = v) :
    IsPhiPicard d φ T := by
  obtain ⟨z, _, hphi_z, hTz⟩ := horbit (Classical.arbitrary X)
  have hz_mem : z ∈ fixedPointSet T ∩ zeroSet φ :=
    ⟨mem_fixedPointSet_iff.mpr hTz, mem_zeroSet_iff.mpr hphi_z⟩
  rw [isPhiPicard_iff]
  refine ⟨z, ?_, fun x ↦ ?_⟩
  · ext w
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hw ↦ huniq w z hw hz_mem, fun hw ↦ hw ▸ hz_mem⟩
  · obtain ⟨zx, hzx_conv, hzx_phi, hzx_fix⟩ := horbit x
    have hzx_mem : zx ∈ fixedPointSet T ∩ zeroSet φ :=
      ⟨mem_fixedPointSet_iff.mpr hzx_fix, mem_zeroSet_iff.mpr hzx_phi⟩
    rwa [← huniq zx z hzx_mem hz_mem]

/-- Unpacks `IsPhiPicard d (fun _ ↦ 0) T` into unique fixed point and Picard convergence for
Remarks 3.16, 3.18, and 3.20. -/
private lemma existsUnique_fixed_of_isPhiPicard_zero {X A : Type*} [CStarAlgebra A]
    {d : X → X → A} {T : X → X} (hPic : IsPhiPicard d (fun _ ↦ (0 : A)) T) :
    ∃! z : X, T z = z ∧ ∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z := by
  obtain ⟨z, hz_set, hconv⟩ := isPhiPicard_iff.mp hPic
  have hz_mem : z ∈ fixedPointSet T ∩ zeroSet (fun _ : X ↦ (0 : A)) := by simp [hz_set]
  refine ⟨z, ⟨mem_fixedPointSet_iff.mp hz_mem.1, hconv⟩, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ fixedPointSet T ∩ zeroSet (fun _ : X ↦ (0 : A)) :=
    ⟨mem_fixedPointSet_iff.mpr hy.1, mem_zeroSet_iff.mpr rfl⟩
  rw [hz_set, Set.mem_singleton_iff] at hy_mem
  exact hy_mem

end SharedHelpers

/-! ### 2. Theorem 3.15 and Remark 3.16: Kannan-Type $(F, \varphi)$-Contractions -/

section Kannan

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Theorem 3.15(i)** (`main.tex`, lines 520–547): for a Kannan-type $(F, \varphi)$-contraction
$T$ with $k < 1 / 2$, every fixed point of $T$ is a zero of $\varphi$ ($F_T \subseteq Z_\varphi$).
-/
theorem theorem_3_15_subset {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ} {T : X → X}
    (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F)
    (hk : k < 1 / 2) (hT : IsKannanFPhiContraction d φ F k T) :
    fixedPointSet T ⊆ zeroSet φ := by
  intro u hu
  rw [mem_fixedPointSet_iff] at hu
  rw [mem_zeroSet_iff]
  have hstep := (isKannanFPhiContraction_iff.mp hT) u u
  rw [hu, hd.self u, ← two_smul ℝ, smul_smul] at hstep
  exact phi_eq_zero_of_self_le_smul hφ hF (by linarith) hstep

/-- Orbit geometric bound for Theorem 3.15 (`main.tex`, lines 549–558). -/
private lemma kannan_orbit_control_le {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hk0 : 0 ≤ k) (hk1 : k < 1 / 2) (hT : IsKannanFPhiContraction d φ F k T)
    (x : X) (n : ℕ) :
    F (d (T^[n + 1] x) (T^[n] x)) (φ (T^[n + 1] x)) (φ (T^[n] x)) ≤
      ((k / (1 - k)) ^ n) • F (d (T x) x) (φ (T x)) (φ x) := by
  have hq0 : 0 ≤ k / (1 - k) := div_nonneg hk0 (by linarith)
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep := (isKannanFPhiContraction_iff.mp hT) (T^[m + 1] x) (T^[m] x)
    simp only [← Function.iterate_succ_apply'] at hstep
    have hone := le_div_one_sub_smul_of_le_smul_add (by linarith) hstep
    exact hone.trans
      ((smul_le_smul_of_nonneg_left ih hq0).trans_eq (by rw [smul_smul, ← pow_succ']))

/-- **Theorem 3.15(ii)** (`main.tex`, lines 520–594): on a nonempty complete C⋆-algebra valued
metric space $(X, A, d)$, if $\varphi : X \to A_+$ is sequentially lower semicontinuous,
$F \in \mathcal{F}$, and $T : X \to X$ satisfies the Kannan-type $(F, \varphi)$-contractive
condition (21) with $k \in (0, 1 / 2)$, then $T$ is a $\varphi$-Picard operator. -/
theorem theorem_3_15_isPhiPicard [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {k : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hlsc : IsSeqLowerSemicontinuous d φ) (hF : IsControlFunction F)
    (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hT : IsKannanFPhiContraction d φ F k T) :
    IsPhiPicard d φ T := by
  rcases hk with ⟨hk0, hk1⟩
  let q : ℝ := k / (1 - k)
  have hq0 : 0 ≤ q := div_nonneg hk0.le (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine isPhiPicard_of_orbit_and_unique (fun x ↦ ?_) (fun u v hu hv ↦ ?_)
  · let b : A := F (d (T x) x) (φ (T x)) (φ x)
    have hb : 0 ≤ b := hF.nonneg (hd.nonneg (T x) x) (hφ (T x)) (hφ x)
    have hctrl := kannan_orbit_control_le hk0.le hk1 hT x
    obtain ⟨z, hz, hphi_succ, hphi_z, _⟩ :=
      exists_orbit_limit_and_zero_of_step hd hcomp hφ hlsc hb hq0 hq1
        (fun n ↦ (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans (hctrl n))
        (fun n ↦ (hF.le_second (hd.nonneg _ _) (hφ _) (hφ _)).trans (hctrl n))
    obtain ⟨hz_succ, hz_succ2, hphi_succ2⟩ := orbit_shifted_converges hz hphi_succ
    -- Evaluate (21) at `(z, T^[n + 1] x)` so both sides share `F (d (T z) z) (φ (T z)) 0`.
    have hineq : ∀ n : ℕ,
        F (d (T z) (T^[n + 2] x)) (φ (T z)) (φ (T^[n + 2] x)) ≤
          k • (F (d (T z) z) (φ (T z)) (φ z) +
            F (d (T^[n + 2] x) (T^[n + 1] x)) (φ (T^[n + 2] x)) (φ (T^[n + 1] x))) := fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using
        (isKannanFPhiContraction_iff.mp hT) z (T^[n + 1] x)
    have hd_Tz := hd.tendsto_dist_of_convergesTo (hd.convergesTo_const (T z)) hz_succ2
    have hd_step : Tendsto (fun n ↦ d (T^[n + 2] x) (T^[n + 1] x)) atTop (𝓝 0) := by
      simpa [hd.self z] using hd.tendsto_dist_of_convergesTo hz_succ2 hz_succ
    have hlhs := hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ (T z)) (fun _ ↦ hφ _)
      hd_Tz tendsto_const_nhds hphi_succ2
    have hrhs_vanish : Tendsto
        (fun n ↦ F (d (T^[n + 2] x) (T^[n + 1] x)) (φ (T^[n + 2] x)) (φ (T^[n + 1] x)))
        atTop (𝓝 0) := by
      simpa [hF.zero] using hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _)
        (fun _ ↦ hφ _) hd_step hphi_succ2 hphi_succ
    have hrhs : Tendsto
        (fun n ↦ k • (F (d (T z) z) (φ (T z)) (φ z) +
          F (d (T^[n + 2] x) (T^[n + 1] x)) (φ (T^[n + 2] x)) (φ (T^[n + 1] x))))
        atTop (𝓝 (k • F (d (T z) z) (φ (T z)) 0)) := by
      simpa [hphi_z] using
        ((tendsto_const_nhds (x := F (d (T z) z) (φ (T z)) (φ z))).add hrhs_vanish).const_smul k
    exact ⟨z, hz, hphi_z, eq_of_control_le_smul hd hF (hφ (T z)) le_rfl (by linarith)
      (le_of_tendsto_le hineq hlhs hrhs)⟩
  · have h := (isKannanFPhiContraction_iff.mp hT) u v
    rw [mem_fixedPointSet_iff.mp hu.1, mem_fixedPointSet_iff.mp hv.1, hd.self u, hd.self v,
      mem_zeroSet_iff.mp hu.2, mem_zeroSet_iff.mp hv.2, hF.zero, add_zero, smul_zero] at h
    exact hd.eq_of_eq_zero
      (le_antisymm ((hF.le_first (hd.nonneg u v) le_rfl le_rfl).trans h) (hd.nonneg u v))

/-- **Theorem 3.15** (`main.tex`, lines 520–594): combined statement of parts (i) and (ii) for
Kannan-type $(F, \varphi)$-contractions on nonempty complete C⋆-algebra valued metric spaces. -/
theorem theorem_3_15 [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hlsc : IsSeqLowerSemicontinuous d φ) (hF : IsControlFunction F)
    (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hT : IsKannanFPhiContraction d φ F k T) :
    fixedPointSet T ⊆ zeroSet φ ∧ IsPhiPicard d φ T :=
  ⟨theorem_3_15_subset hd hφ hF hk.2 hT,
    theorem_3_15_isPhiPicard hd hcomp hφ hlsc hF hk hT⟩

/-- **Remark 3.16** (`main.tex`, lines 595–596): taking $\varphi \equiv 0$ and
$F(a, b, c) = a + b + c$ in Theorem 3.15 yields Kannan's fixed point theorem on a nonempty
complete C⋆-algebra valued metric space $(X, A, d)$. -/
theorem remark_3_16_kannan_fixed_point [Nonempty X] {d : X → X → A} {k : ℝ} {T : X → X}
    (hd : IsCStarMetric d) (hcomp : IsComplete d) (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hT : ∀ x y : X, d (T x) (T y) ≤ k • (d (T x) x + d (T y) y)) :
    ∃! z : X, T z = z ∧ ∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z := by
  have hKannan : IsKannanFPhiContraction d (fun _ ↦ (0 : A)) sumControl k T :=
    isKannanFPhiContraction_iff.mpr fun x y ↦ by simpa [sumControl_apply] using hT x y
  exact existsUnique_fixed_of_isPhiPicard_zero
    (theorem_3_15_isPhiPicard hd hcomp (fun _ ↦ le_rfl)
      (isSeqLowerSemicontinuous_const d 0) isControlFunction_sumControl hk hKannan)

end Kannan

/-! ### 3. Theorem 3.17 and Remark 3.18: Reich-Type $(F, \varphi)$-Contractions -/

section Reich

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Theorem 3.17(i)** (`main.tex`, lines 597–626): for a Reich-type $(F, \varphi)$-contraction
$T$ with $\alpha + \beta + \gamma < 1$, every fixed point of $T$ is a zero of $\varphi$
($F_T \subseteq Z_\varphi$). -/
theorem theorem_3_17_subset {d : X → X → A} {φ : X → A} {F : A → A → A → A} {α β γ : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F)
    (hsum : α + β + γ < 1) (hT : IsReichFPhiContraction d φ F α β γ T) :
    fixedPointSet T ⊆ zeroSet φ := by
  intro u hu
  rw [mem_fixedPointSet_iff] at hu
  rw [mem_zeroSet_iff]
  have hstep := (isReichFPhiContraction_iff.mp hT) u u
  rw [hu, hd.self u, ← add_smul, ← add_smul] at hstep
  exact phi_eq_zero_of_self_le_smul hφ hF hsum hstep

/-- Orbit geometric bound for Theorem 3.17 (`main.tex`, lines 628–635): evaluating (26) at
$(T^m x, T^{m+1} x)$ aligns all four occurrences of $F$ to the forward argument order
$b_k = F(d(T^k x, T^{k+1} x), \varphi(T^k x), \varphi(T^{k+1} x))$, yielding
$b_n \le ((\alpha + \beta) / (1 - \gamma))^n b_0$ for all $n \in \mathbb{N}$. -/
private lemma reich_orbit_control_le {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {α β γ : ℝ} {T : X → X} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β + γ < 1)
    (hT : IsReichFPhiContraction d φ F α β γ T) (x : X) (n : ℕ) :
    F (d (T^[n] x) (T^[n + 1] x)) (φ (T^[n] x)) (φ (T^[n + 1] x)) ≤
      (((α + β) / (1 - γ)) ^ n) • F (d x (T x)) (φ x) (φ (T x)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hq0 : 0 ≤ (α + β) / (1 - γ) := div_nonneg (add_nonneg hα hβ) h1γ.le
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep := (isReichFPhiContraction_iff.mp hT) (T^[m] x) (T^[m + 1] x)
    simp only [← Function.iterate_succ_apply'] at hstep
    have hsub : (1 - γ) • F (d (T^[m + 1] x) (T^[m + 2] x)) (φ (T^[m + 1] x)) (φ (T^[m + 2] x)) ≤
        (α + β) • F (d (T^[m] x) (T^[m + 1] x)) (φ (T^[m] x)) (φ (T^[m + 1] x)) := by
      rw [sub_smul, one_smul, sub_le_iff_le_add, add_smul]
      exact hstep
    have hone := smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr h1γ.le)
    rw [smul_smul, inv_mul_cancel₀ h1γ.ne', one_smul, smul_smul, inv_mul_eq_div] at hone
    exact hone.trans
      ((smul_le_smul_of_nonneg_left ih hq0).trans_eq (by rw [smul_smul, ← pow_succ']))

/-- **Theorem 3.17(ii)** (`main.tex`, lines 597–670): on a nonempty complete C⋆-algebra valued
metric space $(X, A, d)$, if $\varphi : X \to A_+$ is sequentially lower semicontinuous,
$F \in \mathcal{F}$, and $T : X \to X$ satisfies the Reich-type $(F, \varphi)$-contractive
condition (26) with $\alpha, \beta, \gamma \ge 0$ and $\alpha + \beta + \gamma < 1$, then $T$ is a
$\varphi$-Picard operator. -/
theorem theorem_3_17_isPhiPicard [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {α β γ : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hlsc : IsSeqLowerSemicontinuous d φ) (hF : IsControlFunction F)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hT : IsReichFPhiContraction d φ F α β γ T) :
    IsPhiPicard d φ T := by
  let q : ℝ := (α + β) / (1 - γ)
  have h1γ : 0 < 1 - γ := by linarith
  have hq0 : 0 ≤ q := div_nonneg (add_nonneg hα hβ) h1γ.le
  have hq1 : q < 1 := (div_lt_one h1γ).mpr (by linarith)
  refine isPhiPicard_of_orbit_and_unique (fun x ↦ ?_) (fun u v hu hv ↦ ?_)
  · let b : A := F (d x (T x)) (φ x) (φ (T x))
    have hb : 0 ≤ b := hF.nonneg (hd.nonneg x (T x)) (hφ x) (hφ (T x))
    have hctrl := reich_orbit_control_le hα hβ hsum hT x
    have hdist_step : ∀ n : ℕ, d (T^[n + 1] x) (T^[n] x) ≤ (q ^ n) • b := fun n ↦ by
      rw [hd.symm (T^[n + 1] x) (T^[n] x)]
      exact (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans (hctrl n)
    have hphi_step : ∀ n : ℕ, φ (T^[n + 1] x) ≤ (q ^ n) • b := fun n ↦ by
      have hpow : q ^ (n + 1) ≤ q ^ n :=
        pow_succ q n ▸ mul_le_of_le_one_right (pow_nonneg hq0 n) hq1.le
      exact ((hF.le_second (hd.nonneg _ _) (hφ _) (hφ _)).trans (hctrl (n + 1))).trans
        (smul_le_smul_of_nonneg_right hpow hb)
    obtain ⟨z, hz, hphi_succ, hphi_z, _⟩ :=
      exists_orbit_limit_and_zero_of_step hd hcomp hφ hlsc hb hq0 hq1 hdist_step hphi_step
    obtain ⟨hz_succ, hz_succ2, hphi_succ2⟩ := orbit_shifted_converges hz hphi_succ
    -- Evaluate (26) at `(T^[n + 1] x, z)` so both sides share `F (d z (T z)) 0 (φ (T z))`.
    have hineq : ∀ n : ℕ,
        F (d (T^[n + 2] x) (T z)) (φ (T^[n + 2] x)) (φ (T z)) ≤
          α • F (d (T^[n + 1] x) z) (φ (T^[n + 1] x)) (φ z) +
            β • F (d (T^[n + 1] x) (T^[n + 2] x)) (φ (T^[n + 1] x)) (φ (T^[n + 2] x)) +
            γ • F (d z (T z)) (φ z) (φ (T z)) := fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using
        (isReichFPhiContraction_iff.mp hT) (T^[n + 1] x) z
    have hd_lhs := hd.tendsto_dist_of_convergesTo hz_succ2 (hd.convergesTo_const (T z))
    have hd_z : Tendsto (fun n ↦ d (T^[n + 1] x) z) atTop (𝓝 0) := convergesTo_iff.mp hz_succ
    have hd_step : Tendsto (fun n ↦ d (T^[n + 1] x) (T^[n + 2] x)) atTop (𝓝 0) := by
      simpa [hd.self z] using hd.tendsto_dist_of_convergesTo hz_succ hz_succ2
    have hlhs := hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _) (fun _ ↦ hφ (T z))
      hd_lhs hphi_succ2 tendsto_const_nhds
    have ht1 : Tendsto (fun n ↦ α • F (d (T^[n + 1] x) z) (φ (T^[n + 1] x)) (φ z))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ F (d (T^[n + 1] x) z) (φ (T^[n + 1] x)) (φ z)) atTop (𝓝 0) := by
        simpa [hphi_z, hF.zero] using hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _)
          (fun _ ↦ hφ z) hd_z hphi_succ tendsto_const_nhds
      simpa using h0.const_smul α
    have ht2 : Tendsto
        (fun n ↦ β • F (d (T^[n + 1] x) (T^[n + 2] x)) (φ (T^[n + 1] x)) (φ (T^[n + 2] x)))
        atTop (𝓝 0) := by
      have h0 : Tendsto
          (fun n ↦ F (d (T^[n + 1] x) (T^[n + 2] x)) (φ (T^[n + 1] x)) (φ (T^[n + 2] x)))
          atTop (𝓝 0) := by
        simpa [hF.zero] using hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _)
          (fun _ ↦ hφ _) hd_step hphi_succ hphi_succ2
      simpa using h0.const_smul β
    have hrhs : Tendsto
        (fun n ↦ α • F (d (T^[n + 1] x) z) (φ (T^[n + 1] x)) (φ z) +
          β • F (d (T^[n + 1] x) (T^[n + 2] x)) (φ (T^[n + 1] x)) (φ (T^[n + 2] x)) +
          γ • F (d z (T z)) (φ z) (φ (T z)))
        atTop (𝓝 (γ • F (d z (T z)) 0 (φ (T z)))) := by
      simpa [hphi_z] using
        (ht1.add ht2).add (tendsto_const_nhds (x := γ • F (d z (T z)) (φ z) (φ (T z))))
    exact ⟨z, hz, hphi_z, (eq_of_control_le_smul hd hF le_rfl (hφ (T z)) (by linarith)
      (le_of_tendsto_le hineq hlhs hrhs)).symm⟩
  · have h := (isReichFPhiContraction_iff.mp hT) u v
    rw [mem_fixedPointSet_iff.mp hu.1, mem_fixedPointSet_iff.mp hv.1, hd.self u, hd.self v,
      mem_zeroSet_iff.mp hu.2, mem_zeroSet_iff.mp hv.2, hF.zero, smul_zero, smul_zero,
      add_zero, add_zero] at h
    exact eq_of_control_le_smul hd hF le_rfl le_rfl (by linarith) h

/-- **Theorem 3.17** (`main.tex`, lines 597–670): combined statement of parts (i) and (ii) for
Reich-type $(F, \varphi)$-contractions on nonempty complete C⋆-algebra valued metric spaces. -/
theorem theorem_3_17 [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {α β γ : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hlsc : IsSeqLowerSemicontinuous d φ) (hF : IsControlFunction F)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hT : IsReichFPhiContraction d φ F α β γ T) :
    fixedPointSet T ⊆ zeroSet φ ∧ IsPhiPicard d φ T :=
  ⟨theorem_3_17_subset hd hφ hF hsum hT,
    theorem_3_17_isPhiPicard hd hcomp hφ hlsc hF hα hβ hγ hsum hT⟩

/-- **Remark 3.18** (`main.tex`, lines 671–672): taking $\varphi \equiv 0$ and
$F(a, b, c) = a + b + c$ in Theorem 3.17 yields Reich's fixed point theorem on a nonempty
complete C⋆-algebra valued metric space $(X, A, d)$. -/
theorem remark_3_18_reich_fixed_point [Nonempty X] {d : X → X → A} {α β γ : ℝ} {T : X → X}
    (hd : IsCStarMetric d) (hcomp : IsComplete d) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : α + β + γ < 1)
    (hT : ∀ x y : X, d (T x) (T y) ≤ α • d x y + β • d x (T x) + γ • d y (T y)) :
    ∃! z : X, T z = z ∧ ∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z := by
  have hReich : IsReichFPhiContraction d (fun _ ↦ (0 : A)) sumControl α β γ T :=
    isReichFPhiContraction_iff.mpr fun x y ↦ by simpa [sumControl_apply] using hT x y
  exact existsUnique_fixed_of_isPhiPicard_zero
    (theorem_3_17_isPhiPicard hd hcomp (fun _ ↦ le_rfl)
      (isSeqLowerSemicontinuous_const d 0) isControlFunction_sumControl hα hβ hγ hsum hReich)

end Reich

/-! ### 4. Theorem 3.19, Erratum Counterexample, Repair, and Remark 3.20 (Chatterjea-Type) -/

section ChatterjeaControlDef

/-- Subadditive, monotone, $(2, 3)$-symmetric control condition on $F : A \times A \times A \to A$
over the positive cone $A_+$:
- symmetry in the second and third arguments: $F(x, y, z) = F(x, z, y)$ on $A_+^3$;
- coordinatewise monotonicity on $A_+^3$;
- coordinatewise subadditivity on $A_+^3$.
Every additive control function such as `sumControl` ($F(a, b, c) = a + b + c$, used in
Remark 3.20 and Corollary 4.6) satisfies this condition, while superlinear functions are excluded.
-/
def IsSubadditiveSymmetricControl {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (F : A → A → A → A) : Prop :=
  (∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → F x y z = F x z y) ∧
    (∀ ⦃x₁ x₂ y₁ y₂ z₁ z₂ : A⦄,
      0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z₁ → z₁ ≤ z₂ →
        F x₁ y₁ z₁ ≤ F x₂ y₂ z₂) ∧
    (∀ ⦃x₁ x₂ y₁ y₂ z₁ z₂ : A⦄,
      0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ → 0 ≤ z₁ → 0 ≤ z₂ →
        F (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) ≤ F x₁ y₁ z₁ + F x₂ y₂ z₂)

lemma isSubadditiveSymmetricControl_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (F : A → A → A → A) :
    IsSubadditiveSymmetricControl F =
      ((∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → F x y z = F x z y) ∧
        (∀ ⦃x₁ x₂ y₁ y₂ z₁ z₂ : A⦄,
          0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z₁ → z₁ ≤ z₂ →
            F x₁ y₁ z₁ ≤ F x₂ y₂ z₂) ∧
        (∀ ⦃x₁ x₂ y₁ y₂ z₁ z₂ : A⦄,
          0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ → 0 ≤ z₁ → 0 ≤ z₂ →
            F (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) ≤ F x₁ y₁ z₁ + F x₂ y₂ z₂)) := by
  rfl

@[simp, grind =]
lemma isSubadditiveSymmetricControl_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {F : A → A → A → A} :
    IsSubadditiveSymmetricControl F ↔
      (∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → F x y z = F x z y) ∧
        (∀ ⦃x₁ x₂ y₁ y₂ z₁ z₂ : A⦄,
          0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z₁ → z₁ ≤ z₂ →
            F x₁ y₁ z₁ ≤ F x₂ y₂ z₂) ∧
        (∀ ⦃x₁ x₂ y₁ y₂ z₁ z₂ : A⦄,
          0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ → 0 ≤ z₁ → 0 ≤ z₂ →
            F (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) ≤ F x₁ y₁ z₁ + F x₂ y₂ z₂) := Iff.rfl

end ChatterjeaControlDef

section ChatterjeaCounterexample

/-- The $\mathbb{C}$-valued metric $d(m, n) = |(m : \mathbb{R}) - (n : \mathbb{R})|$ on
$\mathbb{Z}$ used in the counterexample to Theorem 3.19(ii). -/
private noncomputable def intComplexMetric (m n : ℤ) : ℂ :=
  algebraMap ℝ ℂ (dist m n)

/-- Superlinear control function $F(a, b, c) = (e^{2\,\mathrm{Re}(a)} - 1) + b + c$ on
$\mathbb{C}$, which belongs to $\mathcal{F}$ (`IsControlFunction`) while growing exponentially. -/
private noncomputable def expControl (a b c : ℂ) : ℂ :=
  Complex.ofReal (Real.exp (2 * a.re) - 1) + b + c

private lemma isCStarMetric_intComplexMetric : IsCStarMetric intComplexMetric :=
  isCStarMetric_algebraMap_dist

private lemma isComplete_intComplexMetric : IsComplete intComplexMetric := by
  rw [isComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := isCauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, convergesTo_iff_norm.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hdist := hN n hn N le_rfl
  change ‖Complex.ofReal (dist (u n) (u N))‖ ≤ 1 / 2 at hdist
  rw [Complex.norm_real, Real.norm_of_nonneg dist_nonneg, Int.dist_eq] at hdist
  have hzero : u n = u N := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |(u n : ℝ) - (u N : ℝ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    linarith
  rw [hzero, isCStarMetric_intComplexMetric.self, norm_zero]
  exact hε.le

private lemma isControlFunction_expControl : IsControlFunction expControl := by
  rw [isControlFunction_iff]
  have hexp_nonneg : ∀ t : ℝ, 0 ≤ t → (0 : ℂ) ≤ Complex.ofReal (Real.exp (2 * t) - 1) := by
    intro t ht
    have h1 := Real.add_one_le_exp (2 * t)
    exact_mod_cast (by linarith : 0 ≤ Real.exp (2 * t) - 1)
  refine ⟨fun a b c ha hb hc ↦ ?_, fun a b c ha hb hc ↦ ⟨?_, ?_⟩, by simp [expControl], ?_⟩
  · exact add_nonneg (add_nonneg (hexp_nonneg a.re (Complex.nonneg_iff.mp ha).1) hb) hc
  · obtain ⟨hare, haim⟩ := Complex.nonneg_iff.mp ha
    have ha_eq : a = Complex.ofReal a.re := by apply Complex.ext <;> simp [haim]
    have hle_re : a.re ≤ Real.exp (2 * a.re) - 1 := by
      linarith [Real.add_one_le_exp (2 * a.re)]
    have hle_a : a ≤ Complex.ofReal (Real.exp (2 * a.re) - 1) :=
      ha_eq.symm ▸ Complex.real_le_real.mpr hle_re
    simpa [expControl, add_assoc] using
      hle_a.trans (le_add_of_nonneg_right (add_nonneg hb hc))
  · exact (le_add_of_nonneg_left (hexp_nonneg a.re (Complex.nonneg_iff.mp ha).1)).trans
      (le_add_of_nonneg_right hc)
  · refine Continuous.continuousOn ?_
    unfold expControl
    fun_prop

/-- **Counterexample to Theorem 3.19(ii)** (`main.tex`, lines 673–749): there exist a nonempty
complete C⋆-algebra valued metric space $(\mathbb{Z}, \mathbb{C}, d)$, a sequentially lower
semicontinuous map $\varphi \equiv 0$, a control function
$F(a, b, c) = (e^{2\,\mathrm{Re}(a)} - 1) + b + c \in \mathcal{F}$, a constant
$k = 1 / 3 \in (0, 1 / 2)$, and a translation $T(m) = m + 1$ satisfying the Chatterjea-type
$(F, \varphi)$-contractive inequality (33), yet $F_T = \emptyset$ and $T$ is neither
$\varphi$-Picard nor weakly $\varphi$-Picard. -/
theorem erratum_theorem_3_19_not_isPhiPicard :
    ∃ (d : ℤ → ℤ → ℂ) (φ : ℤ → ℂ) (F : ℂ → ℂ → ℂ → ℂ) (k : ℝ) (T : ℤ → ℤ),
      IsCStarMetric d ∧
        IsComplete d ∧
        (∀ x, 0 ≤ φ x) ∧
        IsSeqLowerSemicontinuous d φ ∧
        IsControlFunction F ∧
        k ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        IsChatterjeaFPhiContraction d φ F k T ∧
        fixedPointSet T = ∅ ∧
        ¬ IsWeaklyPhiPicard d φ T ∧
        ¬ IsPhiPicard d φ T := by
  refine ⟨intComplexMetric, fun _ ↦ 0, expControl, 1 / 3, fun m ↦ m + 1,
    isCStarMetric_intComplexMetric, isComplete_intComplexMetric, fun _ ↦ le_rfl,
    isSeqLowerSemicontinuous_const intComplexMetric 0, isControlFunction_expControl,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [isChatterjeaFPhiContraction_iff]
    intro m n
    rw [isControlFunction_expControl.zero, sub_zero]
    by_cases hmn : m = n
    · subst hmn
      rw [isCStarMetric_intComplexMetric.self (m + 1), isControlFunction_expControl.zero]
      have h1 : 0 ≤ expControl (intComplexMetric m (m + 1)) 0 0 :=
        isControlFunction_expControl.nonneg
          (isCStarMetric_intComplexMetric.nonneg m (m + 1)) le_rfl le_rfl
      exact smul_nonneg (by norm_num) (add_nonneg h1 h1)
    · have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have hmul : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hmul
      let r : ℝ := |(m : ℝ) - (n : ℝ)|
      have hd_shift : intComplexMetric (m + 1) (n + 1) = Complex.ofReal r := by
        simp [intComplexMetric, Int.dist_eq, r]
      have hmax : dist m (n + 1) = r + 1 ∨ dist n (m + 1) = r + 1 := by
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · left
          have hleR : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hlt : m + 1 ≤ n)
          have ha1 : |(m : ℝ) - ((n : ℝ) + 1)| = (n : ℝ) + 1 - (m : ℝ) := by
            rw [abs_of_nonpos (by linarith)]; ring
          have ha2 : r = (n : ℝ) - (m : ℝ) := by
            dsimp [r]; rw [abs_of_nonpos (by linarith)]; ring
          rw [Int.dist_eq]; simp only [Int.cast_add, Int.cast_one]; linarith
        · right
          have hleR : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hgt : n + 1 ≤ m)
          have ha1 : |(n : ℝ) - ((m : ℝ) + 1)| = (m : ℝ) + 1 - (n : ℝ) := by
            rw [abs_of_nonpos (by linarith)]; ring
          have ha2 : r = (m : ℝ) - (n : ℝ) := by dsimp [r]; exact abs_of_nonneg (by linarith)
          rw [Int.dist_eq]; simp only [Int.cast_add, Int.cast_one]; linarith
      have hreal_ineq : Real.exp (2 * r) - 1 ≤ (1 / 3 : ℝ) * (Real.exp (2 * (r + 1)) - 1) := by
        have hexpr_pos : 0 < Real.exp (2 * r) := Real.exp_pos (2 * r)
        have hsplit : Real.exp (2 * (r + 1)) = Real.exp (2 * r) * Real.exp 2 := by
          rw [← Real.exp_add]; ring_nf
        rw [hsplit]; nlinarith
      have hsum_ge : Real.exp (2 * (r + 1)) - 1 ≤
          (Real.exp (2 * dist m (n + 1)) - 1) + (Real.exp (2 * dist n (m + 1)) - 1) := by
        have hnn1 : 0 ≤ Real.exp (2 * dist m (n + 1)) - 1 := by
          linarith [Real.add_one_le_exp (2 * dist m (n + 1)), (dist_nonneg : 0 ≤ dist m (n + 1))]
        have hnn2 : 0 ≤ Real.exp (2 * dist n (m + 1)) - 1 := by
          linarith [Real.add_one_le_exp (2 * dist n (m + 1)), (dist_nonneg : 0 ≤ dist n (m + 1))]
        rcases hmax with h1 | h2 <;> [rw [h1]; rw [h2]] <;> linarith
      rw [hd_shift]
      simp only [expControl, intComplexMetric, RCLike.algebraMap_eq_ofReal, Complex.ofReal_re,
        add_zero, Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        Complex.real_le_real]
      exact hreal_ineq.trans (mul_le_mul_of_nonneg_left hsum_ge (by norm_num))
  · ext m
    simp only [mem_fixedPointSet_iff, Set.mem_empty_iff_false, iff_false]
    omega
  · intro hweak
    obtain ⟨⟨z, hz, _⟩, _⟩ := isWeaklyPhiPicard_iff.mp hweak
    have hz_fix := mem_fixedPointSet_iff.mp hz
    omega
  · intro hpic
    obtain ⟨z, hz_set, _⟩ := isPhiPicard_iff.mp hpic
    have hz : z ∈ fixedPointSet (fun m : ℤ ↦ m + 1) ∩ zeroSet (fun _ : ℤ ↦ (0 : ℂ)) := by
      simp [hz_set]
    have hz_fix := mem_fixedPointSet_iff.mp hz.1
    omega

/-- Literal refutation of **Theorem 3.19(ii)** (`main.tex`, lines 673–689,
`arXiv:2204.08934v1`) under all standing and local hypotheses of the paper: the universally
quantified claim that every Chatterjea-type $(F, \varphi)$-contraction with $k \in (0, 1 / 2)$
and $F \in \mathcal{F}$ is a $\varphi$-Picard operator is false. -/
theorem refutation_theorem_3_19 :
    ¬ (∀ {X A : Type} [Nonempty X] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ} {T : X → X},
        IsCStarMetric d → IsComplete d → (∀ x, 0 ≤ φ x) →
        IsSeqLowerSemicontinuous d φ → IsControlFunction F →
        k ∈ Set.Ioo (0 : ℝ) (1 / 2) → IsChatterjeaFPhiContraction d φ F k T →
        IsPhiPicard d φ T) := by
  intro h
  obtain ⟨d, φ, F, k, T, hd, hcomp, hφ, hlsc, hF, hk, hT, _, _, hnot⟩ :=
    erratum_theorem_3_19_not_isPhiPicard
  exact hnot (h hd hcomp hφ hlsc hF hk hT)

end ChatterjeaCounterexample

section Chatterjea

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Theorem 3.19(i)** (`main.tex`, lines 673–699): for a Chatterjea-type
$(F, \varphi)$-contraction $T$ with $k < 1$, every fixed point of $T$ is a zero of $\varphi$
($F_T \subseteq Z_\varphi$). This part holds unconditionally for all $F \in \mathcal{F}$. -/
theorem theorem_3_19_subset {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F)
    (hk : k < 1) (hT : IsChatterjeaFPhiContraction d φ F k T) :
    fixedPointSet T ⊆ zeroSet φ := by
  intro u hu
  rw [mem_fixedPointSet_iff] at hu
  rw [mem_zeroSet_iff]
  have hstep := (isChatterjeaFPhiContraction_iff.mp hT) u u
  rw [hu, hd.self u, sub_self, zero_add] at hstep
  exact phi_eq_zero_of_self_le_smul hφ hF hk hstep

/-- The canonical additive control function `sumControl` ($F(a, b, c) = a + b + c$) satisfies
`IsSubadditiveSymmetricControl` in every star-ordered unital C⋆-algebra. -/
theorem isSubadditiveSymmetricControl_sumControl :
    IsSubadditiveSymmetricControl (sumControl : A → A → A → A) := by
  rw [isSubadditiveSymmetricControl_iff]
  refine ⟨fun x y z _ _ _ ↦ by simp only [sumControl_apply]; abel,
    fun x₁ x₂ y₁ y₂ z₁ z₂ _ hx _ hy _ hz ↦ by
      simp only [sumControl_apply]; exact add_le_add (add_le_add hx hy) hz,
    fun x₁ x₂ y₁ y₂ z₁ z₂ _ _ _ _ _ _ ↦ by
      simp only [sumControl_apply]; exact le_of_eq (by abel)⟩

/-- Repaired orbit geometric bound for Chatterjea-type $(F, \varphi)$-contractions: under
`IsSubadditiveSymmetricControl F` and $k \in (0, 1 / 2)$, the triangle inequality for $d$ and
subadditivity of $F$ yield $a_{n+1} \le k (a_{n+1} + a_n)$ and hence $a_n \le (k / (1 - k))^n a_0$
for $a_n = F(d(T^{n+1} x, T^n x), \varphi(T^{n+1} x), \varphi(T^n x))$. -/
private lemma chatterjea_orbit_control_le {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x)
    (hsub : IsSubadditiveSymmetricControl F) (hk0 : 0 ≤ k) (hk1 : k < 1 / 2)
    (hT : IsChatterjeaFPhiContraction d φ F k T) (x : X) (n : ℕ) :
    F (d (T^[n + 1] x) (T^[n] x)) (φ (T^[n + 1] x)) (φ (T^[n] x)) ≤
      ((k / (1 - k)) ^ n) • F (d (T x) x) (φ (T x)) (φ x) := by
  obtain ⟨hsym, hmono, hadd⟩ := isSubadditiveSymmetricControl_iff.mp hsub
  have hq0 : 0 ≤ k / (1 - k) := div_nonneg hk0 (by linarith)
  induction n with
  | zero => simp
  | succ m ih =>
    have hraw := (isChatterjeaFPhiContraction_iff.mp hT) (T^[m + 1] x) (T^[m] x)
    simp only [← Function.iterate_succ_apply'] at hraw
    rw [hd.self (T^[m + 1] x), sub_self, zero_add] at hraw
    have htri_d : d (T^[m] x) (T^[m + 2] x) ≤
        d (T^[m + 2] x) (T^[m + 1] x) + d (T^[m + 1] x) (T^[m] x) :=
      (hd.symm _ _).trans_le (hd.triangle _ _ _)
    have hbound :
        F (d (T^[m] x) (T^[m + 2] x)) (φ (T^[m] x)) (φ (T^[m + 2] x)) ≤
          F (d (T^[m + 2] x) (T^[m + 1] x)) (φ (T^[m + 2] x)) (φ (T^[m + 1] x)) +
            F (d (T^[m + 1] x) (T^[m] x)) (φ (T^[m + 1] x)) (φ (T^[m] x)) := by
      calc
        F (d (T^[m] x) (T^[m + 2] x)) (φ (T^[m] x)) (φ (T^[m + 2] x))
          = F (d (T^[m] x) (T^[m + 2] x)) (φ (T^[m + 2] x)) (φ (T^[m] x)) :=
            hsym (hd.nonneg _ _) (hφ _) (hφ _)
        _ ≤ F (d (T^[m + 2] x) (T^[m + 1] x) + d (T^[m + 1] x) (T^[m] x))
              (φ (T^[m + 2] x) + φ (T^[m + 1] x)) (φ (T^[m + 1] x) + φ (T^[m] x)) :=
            hmono (hd.nonneg _ _) htri_d
              (hφ _) (le_add_of_nonneg_right (hφ _))
              (hφ _) (le_add_of_nonneg_left (hφ _))
        _ ≤ F (d (T^[m + 2] x) (T^[m + 1] x)) (φ (T^[m + 2] x)) (φ (T^[m + 1] x)) +
              F (d (T^[m + 1] x) (T^[m] x)) (φ (T^[m + 1] x)) (φ (T^[m] x)) :=
            hadd (hd.nonneg _ _) (hd.nonneg _ _) (hφ _) (hφ _) (hφ _) (hφ _)
    have hone := le_div_one_sub_smul_of_le_smul_add (by linarith)
      (hraw.trans (smul_le_smul_of_nonneg_left hbound hk0))
    exact hone.trans
      ((smul_le_smul_of_nonneg_left ih hq0).trans_eq (by rw [smul_smul, ← pow_succ']))

/-- **Theorem 3.19(ii) (repaired)** (`main.tex`, lines 673–749): on a nonempty complete C⋆-algebra
valued metric space $(X, A, d)$, if $\varphi : X \to A_+$ is sequentially lower semicontinuous,
$F \in \mathcal{F}$ satisfies `IsSubadditiveSymmetricControl F`, and $T : X \to X$ satisfies the
Chatterjea-type $(F, \varphi)$-contractive condition (33) with $k \in (0, 1 / 2)$, then $T$ is a
$\varphi$-Picard operator. -/
theorem theorem_3_19_isPhiPicard [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {k : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hlsc : IsSeqLowerSemicontinuous d φ) (hF : IsControlFunction F)
    (hsub : IsSubadditiveSymmetricControl F) (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hT : IsChatterjeaFPhiContraction d φ F k T) :
    IsPhiPicard d φ T := by
  rcases hk with ⟨hk0, hk1⟩
  obtain ⟨hsym, _, _⟩ := isSubadditiveSymmetricControl_iff.mp hsub
  let q : ℝ := k / (1 - k)
  have hq0 : 0 ≤ q := div_nonneg hk0.le (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine isPhiPicard_of_orbit_and_unique (fun x ↦ ?_) (fun u v hu hv ↦ ?_)
  · let b : A := F (d (T x) x) (φ (T x)) (φ x)
    have hb : 0 ≤ b := hF.nonneg (hd.nonneg (T x) x) (hφ (T x)) (hφ x)
    have hctrl := chatterjea_orbit_control_le hd hφ hsub hk0.le hk1 hT x
    obtain ⟨z, hz, hphi_succ, hphi_z, _⟩ :=
      exists_orbit_limit_and_zero_of_step hd hcomp hφ hlsc hb hq0 hq1
        (fun n ↦ (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans (hctrl n))
        (fun n ↦ (hF.le_second (hd.nonneg _ _) (hφ _) (hφ _)).trans (hctrl n))
    obtain ⟨hz_succ, hz_succ2, hphi_succ2⟩ := orbit_shifted_converges hz hphi_succ
    -- Evaluate (33) at `(z, T^[n + 1] x)` and pass to the limit using `(2, 3)`-symmetry of `F`.
    have hineq : ∀ n : ℕ,
        F (d (T z) (T^[n + 2] x)) (φ (T z)) (φ (T^[n + 2] x)) ≤
          k • (F (d z (T^[n + 2] x)) (φ z) (φ (T^[n + 2] x)) -
            F 0 (φ z) (φ (T^[n + 2] x)) +
            F (d (T^[n + 1] x) (T z)) (φ (T^[n + 1] x)) (φ (T z))) := fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using
        (isChatterjeaFPhiContraction_iff.mp hT) z (T^[n + 1] x)
    have hd_Tz_r := hd.tendsto_dist_of_convergesTo (hd.convergesTo_const (T z)) hz_succ2
    have hd_z_r : Tendsto (fun n ↦ d z (T^[n + 2] x)) atTop (𝓝 0) := by
      simpa [hd.self z] using hd.tendsto_dist_of_convergesTo (hd.convergesTo_const z) hz_succ2
    have hd_Tz_l := hd.tendsto_dist_of_convergesTo hz_succ (hd.convergesTo_const (T z))
    have hlhs := hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ (T z)) (fun _ ↦ hφ _)
      hd_Tz_r tendsto_const_nhds hphi_succ2
    have hr1 : Tendsto (fun n ↦ F (d z (T^[n + 2] x)) (φ z) (φ (T^[n + 2] x))) atTop (𝓝 0) := by
      simpa [hphi_z, hF.zero] using hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ z)
        (fun _ ↦ hφ _) hd_z_r tendsto_const_nhds hphi_succ2
    have hr2 : Tendsto (fun n ↦ F 0 (φ z) (φ (T^[n + 2] x))) atTop (𝓝 0) := by
      simpa [hphi_z, hF.zero] using hF.tendsto_apply (fun _ ↦ le_rfl) (fun _ ↦ hφ z)
        (fun _ ↦ hφ _) tendsto_const_nhds tendsto_const_nhds hphi_succ2
    have hr3 : Tendsto (fun n ↦ F (d (T^[n + 1] x) (T z)) (φ (T^[n + 1] x)) (φ (T z)))
        atTop (𝓝 (F (d (T z) z) (φ (T z)) 0)) := by
      have hraw := hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _) (fun _ ↦ hφ (T z))
        hd_Tz_l hphi_succ tendsto_const_nhds
      have hswap : F (d z (T z)) 0 (φ (T z)) = F (d (T z) z) (φ (T z)) 0 := by
        rw [hd.symm z (T z)]
        exact hsym (hd.nonneg (T z) z) le_rfl (hφ (T z))
      rwa [hswap] at hraw
    have hrhs : Tendsto
        (fun n ↦ k • (F (d z (T^[n + 2] x)) (φ z) (φ (T^[n + 2] x)) -
          F 0 (φ z) (φ (T^[n + 2] x)) +
          F (d (T^[n + 1] x) (T z)) (φ (T^[n + 1] x)) (φ (T z))))
        atTop (𝓝 (k • F (d (T z) z) (φ (T z)) 0)) := by
      simpa using ((hr1.sub hr2).add hr3).const_smul k
    exact ⟨z, hz, hphi_z, eq_of_control_le_smul hd hF (hφ (T z)) le_rfl (by linarith)
      (le_of_tendsto_le hineq hlhs hrhs)⟩
  · have h := (isChatterjeaFPhiContraction_iff.mp hT) u v
    rw [mem_fixedPointSet_iff.mp hu.1, mem_fixedPointSet_iff.mp hv.1,
      mem_zeroSet_iff.mp hu.2, mem_zeroSet_iff.mp hv.2, hF.zero, sub_zero, hd.symm v u,
      ← two_smul ℝ, smul_smul] at h
    exact eq_of_control_le_smul hd hF le_rfl le_rfl (by linarith) h

/-- **Theorem 3.19 (repaired)** (`main.tex`, lines 673–749): combined statement of parts (i) and
(ii) for Chatterjea-type $(F, \varphi)$-contractions under `IsSubadditiveSymmetricControl F`. -/
theorem theorem_3_19_repaired [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {k : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hlsc : IsSeqLowerSemicontinuous d φ) (hF : IsControlFunction F)
    (hsub : IsSubadditiveSymmetricControl F) (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hT : IsChatterjeaFPhiContraction d φ F k T) :
    fixedPointSet T ⊆ zeroSet φ ∧ IsPhiPicard d φ T :=
  ⟨theorem_3_19_subset hd hφ hF (by linarith [hk.2]) hT,
    theorem_3_19_isPhiPicard hd hcomp hφ hlsc hF hsub hk hT⟩

/-- **Remark 3.20** (`main.tex`, lines 750–751): taking $\varphi \equiv 0$ and
$F(a, b, c) = a + b + c$ in the repaired Theorem 3.19 yields Chatterjea's fixed point theorem on
a nonempty complete C⋆-algebra valued metric space $(X, A, d)$. -/
theorem remark_3_20_chatterjea_fixed_point [Nonempty X] {d : X → X → A} {k : ℝ} {T : X → X}
    (hd : IsCStarMetric d) (hcomp : IsComplete d) (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hT : ∀ x y : X, d (T x) (T y) ≤ k • (d x (T y) + d y (T x))) :
    ∃! z : X, T z = z ∧ ∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z := by
  have hChat : IsChatterjeaFPhiContraction d (fun _ ↦ (0 : A)) sumControl k T :=
    isChatterjeaFPhiContraction_iff.mpr fun x y ↦ by simpa [sumControl_apply] using hT x y
  exact existsUnique_fixed_of_isPhiPicard_zero
    (theorem_3_19_isPhiPicard hd hcomp (fun _ ↦ le_rfl)
      (isSeqLowerSemicontinuous_const d 0) isControlFunction_sumControl
      isSubadditiveSymmetricControl_sumControl hk hChat)

end Chatterjea

end Papers.arxiv_2204_08934
