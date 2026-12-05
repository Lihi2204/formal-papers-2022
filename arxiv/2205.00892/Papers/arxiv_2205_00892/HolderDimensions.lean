module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00892.Setup
public import PaperLib.MeasureTheory.Geometric.GraphDimension.Basic
public import PaperLib.MeasureTheory.Geometric.GraphDimension.HolderOscillation
public import PaperLib.MeasureTheory.Geometric.GraphDimension.BoundedVariation

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Section 3: Hölder Spaces and Box Dimensions of Vector-Valued FIFs

Formalizes the Section 3 Hölder regularity and oscillation-based box-counting dimension theorems
from Manuj Verma, Amit Priyadarshi, and Saurabh Verma, *"Vector-valued fractal functions: Fractal
dimension and Fractional calculus"* (`arXiv:2205.00892`, lines 632–740):

- `FIFSetup.aMin`, `FIFSetup.aMax`, `FIFSetup.αMax`, `FIFSetup.holderSeminorm`: the horizontal and
  vertical scaling extrema $a_{\min}, a_{\max}, \alpha_{\max}$ and the $\sigma$-Hölder seminorm
  $[h]_\sigma = \sup_{t_1 \ne t_2 \in J} \|h(t_1) - h(t_2)\| / |t_1 - t_2|^\sigma$ on $J$.
- `theorem_BBVL3` and `theorem_BBVL3_of_max_div_min` (Section 3, Theorem `\ref{BBVL3}`, L639):
  if $0 < \sigma \le 1$, each perturbation $q_k$ is $\sigma$-Hölder on $J$, and
  $|\alpha_k| / a_k^\sigma < 1$ for all $k$ (in particular $\alpha_{\max} / a_{\min}^\sigma < 1$),
  then the vector-valued FIF $h$ is $\sigma$-Hölder on $J$.
- `theorem_3_12` and `theorem_3_12_of_holderOnWith` (Section 3, Theorem L673): under uniform
  $\sigma$-Hölder upper bounds and Falconer's $\delta^\sigma$-oscillation lower bounds on the
  coordinates $q_{k,i}$, together with $|\alpha_k| / a_k^\sigma < 1$ and
  $C_0 a_{\min}^\sigma > \alpha_{\max} a_{\max}^\sigma h_q$, every coordinate graph $G(h_i)$ has
  $1 \le \dim_{\mathrm{H}}(G(h_i)) \le \underline{\dim}_{\mathrm{B}}(G(h_i)) =
  \overline{\dim}_{\mathrm{B}}(G(h_i)) = 2 - \sigma$, and the full vector graph satisfies
  $2 - \sigma \le \underline{\dim}_{\mathrm{B}}(G(h)) \le \overline{\dim}_{\mathrm{B}}(G(h))$.
- `theorem_3_12_literal_oscillation_counterexample`: verifies that the literal $|t_1 - t_2|^\sigma$
  print in L677 (instead of $\delta^\sigma$ as in Falconer Prop. 11.1) is satisfied by $q_k = 0$
  via $t_2 = t_1$, where $\dim_{\mathrm{B}}(G(h_i)) = 1 \ne 2 - \sigma$ for $\sigma \in (0, 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace FIFSetup

variable {N M : ℕ} [NeZero N] (S : FIFSetup N M)

/-- Minimum horizontal contraction factor $a_{\min} = \min_{k \in \mathrm{Fin}\,N} a_k$. -/
noncomputable def aMin : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty S.a

/-- Definitional unfolding of `FIFSetup.aMin`. -/
lemma aMin_def : S.aMin = Finset.univ.inf' Finset.univ_nonempty S.a := rfl

/-- Lower bound $a_{\min} \le a_k$ for every branch $k \in \mathrm{Fin}\,N$. -/
lemma aMin_le (k : Fin N) : S.aMin ≤ S.a k :=
  Finset.inf'_le S.a (Finset.mem_univ k)

/-- Strict positivity $0 < a_{\min}$. -/
lemma aMin_pos : 0 < S.aMin :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ S.a_pos k

/-- Maximum horizontal contraction factor $a_{\max} = \max_{k \in \mathrm{Fin}\,N} a_k$. -/
noncomputable def aMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty S.a

/-- Definitional unfolding of `FIFSetup.aMax`. -/
lemma aMax_def : S.aMax = Finset.univ.sup' Finset.univ_nonempty S.a := rfl

/-- Upper bound $a_k \le a_{\max}$ for every branch $k \in \mathrm{Fin}\,N$. -/
lemma le_aMax (k : Fin N) : S.a k ≤ S.aMax :=
  Finset.le_sup' S.a (Finset.mem_univ k)

/-- Strict positivity $0 < a_{\max}$. -/
lemma aMax_pos : 0 < S.aMax :=
  (S.a_pos ⟨0, NeZero.pos N⟩).trans_le (S.le_aMax _)

/-- For $N \ge 2$, $a_{\max} < 1$. -/
lemma aMax_lt_one (hN : 2 ≤ N) : S.aMax < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ S.a_lt_one hN k

/-- Maximum vertical scaling factor $\alpha_{\max} = \max_{k \in \mathrm{Fin}\,N} |\alpha_k|$. -/
noncomputable def αMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |S.α k|)

/-- Definitional unfolding of `FIFSetup.αMax`. -/
lemma αMax_def : S.αMax = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |S.α k|) := rfl

/-- Upper bound $|\alpha_k| \le \alpha_{\max}$ for every branch $k \in \mathrm{Fin}\,N$. -/
lemma abs_α_le_αMax (k : Fin N) : |S.α k| ≤ S.αMax :=
  Finset.le_sup' (fun j ↦ |S.α j|) (Finset.mem_univ k)

/-- Nonnegativity $0 \le \alpha_{\max}$. -/
lemma αMax_nonneg : 0 ≤ S.αMax :=
  (abs_nonneg (S.α ⟨0, NeZero.pos N⟩)).trans (S.abs_α_le_αMax _)

/-- Strict vertical contractivity $\alpha_{\max} < 1$. -/
lemma αMax_lt_one : S.αMax < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ S.hα_contr.abs_lt_one k

/-- Every point of $J = [x_0, x_N]$ belongs to some subinterval $J_k = [x_k, x_{k+1}]$. -/
lemma exists_mem_subInterval {t : ℝ} (ht : t ∈ S.domain) : ∃ k : Fin N, t ∈ S.subInterval k := by
  have ht_u : t ∈ ⋃ k : Fin N, Icc (S.x k.castSucc) (S.x k.succ) := by
    rw [iUnion_Icc_eq_Icc S.hx_strict.monotone]; exact ht
  exact mem_iUnion.mp ht_u

/-- Set of difference quotients $\|h(t_1) - h(t_2)\| / |t_1 - t_2|^\sigma$ on $J$. -/
def holderQuotientSet (σ : ℝ≥0) : Set ℝ :=
  {q : ℝ | ∃ t₁ ∈ S.domain, ∃ t₂ ∈ S.domain, t₁ ≠ t₂ ∧
    q = dist (S.h t₁) (S.h t₂) / dist t₁ t₂ ^ (σ : ℝ)}

/-- The $\sigma$-Hölder seminorm $[h]_\sigma = \sup_{t_1 \ne t_2 \in J}
\|h(t_1) - h(t_2)\| / |t_1 - t_2|^\sigma$ on $J = [x_0, x_N]$ (L633). -/
noncomputable def holderSeminorm (σ : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (sSup (S.holderQuotientSet σ))

/-- Definitional unfolding of `FIFSetup.holderSeminorm`. -/
lemma holderSeminorm_def (σ : ℝ≥0) :
    S.holderSeminorm σ = Real.toNNReal (sSup (S.holderQuotientSet σ)) := rfl

/-- `S.holderSeminorm σ` is bounded above by any $\sigma$-Hölder constant of `S.h` on `S.domain`. -/
lemma holderSeminorm_le_of_holderOnWith {C σ : ℝ≥0} (hh : HolderOnWith C σ S.h S.domain) :
    S.holderSeminorm σ ≤ C := by
  have hne : (S.holderQuotientSet σ).Nonempty :=
    ⟨_, S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le,
      S.x (Fin.last N), right_mem_Icc.mpr S.x_zero_lt_last.le, S.x_zero_lt_last.ne, rfl⟩
  have hub : ∀ q ∈ S.holderQuotientSet σ, q ≤ (C : ℝ) := by
    rintro _ ⟨t₁, ht₁, t₂, ht₂, hne12, rfl⟩
    have hd_pos : 0 < dist t₁ t₂ ^ (σ : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hne12) _
    exact (div_le_iff₀ hd_pos).mpr (hh.dist_le ht₁ ht₂)
  exact Real.toNNReal_le_iff_le_coe.mpr (csSup_le hne hub)

/-- Whenever `S.h` admits some $\sigma$-Hölder constant on `S.domain`, `S.h` is $\sigma$-Hölder
with optimal constant `S.holderSeminorm σ`. -/
lemma holderOnWith_holderSeminorm_of_exists {σ : ℝ≥0}
    (hex : ∃ C : ℝ≥0, HolderOnWith C σ S.h S.domain) :
    HolderOnWith (S.holderSeminorm σ) σ S.h S.domain := by
  rcases hex with ⟨C, hC⟩
  have hbdd : BddAbove (S.holderQuotientSet σ) := ⟨C, by
    rintro _ ⟨t₁, ht₁, t₂, ht₂, hne12, rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne12) _)).mpr (hC.dist_le ht₁ ht₂)⟩
  have h0_le : 0 ≤ sSup (S.holderQuotientSet σ) := by
    have hmem : dist (S.h (S.x 0)) (S.h (S.x (Fin.last N))) /
        dist (S.x 0) (S.x (Fin.last N)) ^ (σ : ℝ) ∈ S.holderQuotientSet σ :=
      ⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le,
        S.x (Fin.last N), right_mem_Icc.mpr S.x_zero_lt_last.le, S.x_zero_lt_last.ne, rfl⟩
    exact (div_nonneg dist_nonneg (by positivity)).trans (le_csSup hbdd hmem)
  intro t₁ ht₁ t₂ ht₂
  by_cases h12 : t₁ = t₂
  · subst h12; simp
  · have hd_pos : 0 < dist t₁ t₂ ^ (σ : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr h12) _
    have hmem : dist (S.h t₁) (S.h t₂) / dist t₁ t₂ ^ (σ : ℝ) ∈ S.holderQuotientSet σ :=
      ⟨t₁, ht₁, t₂, ht₂, h12, rfl⟩
    have hdist : dist (S.h t₁) (S.h t₂) ≤ (S.holderSeminorm σ : ℝ) * dist t₁ t₂ ^ (σ : ℝ) := by
      rw [holderSeminorm_def, Real.coe_toNNReal _ h0_le]
      exact (div_le_iff₀ hd_pos).mp (le_csSup hbdd hmem)
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (S.h t₁) (S.h t₂))
        ≤ ENNReal.ofReal ((S.holderSeminorm σ : ℝ) * dist t₁ t₂ ^ (σ : ℝ)) :=
          ENNReal.ofReal_le_ofReal hdist
      _ = (S.holderSeminorm σ : ℝ≥0∞) * ENNReal.ofReal (dist t₁ t₂) ^ (σ : ℝ) := by
          rw [ENNReal.ofReal_mul (S.holderSeminorm σ).coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg σ.coe_nonneg]

end FIFSetup

/-! ### Section 3, Theorem `\ref{BBVL3}`: Hölder Regularity of Vector-Valued FIFs -/

private lemma rpow_add_rpow_le_two {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ σ + v ^ σ ≤ (2 : ℝ) ^ (1 - σ) * (u + v) ^ σ := by
  have hconc := Real.concaveOn_rpow hσ0 hσ1
  have hmid := hconc.2 (mem_Ici.mpr hu) (mem_Ici.mpr hv) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hmul : ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ^ σ =
      ((1 / 2 : ℝ) ^ σ) * (u + v) ^ σ := by
    rw [show (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (1 / 2 : ℝ) * (u + v) by ring,
      Real.mul_rpow (by positivity) (add_nonneg hu hv)]
  rw [hmul] at hmid
  have hhalf : (1 / 2 : ℝ) ^ σ = ((2 : ℝ) ^ σ)⁻¹ := by
    rw [one_div, Real.inv_rpow zero_le_two]
  rw [hhalf] at hmid
  have h2 : u ^ σ + v ^ σ ≤ 2 * ((2 : ℝ) ^ σ)⁻¹ * (u + v) ^ σ := by linarith
  refine h2.trans_eq ?_
  rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_eq_mul_inv]

private lemma domain_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    S.domain = Icc (S.x 0) (S.x (Fin.last N)) := rfl

private lemma a_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) :
    S.a k = fifScaleCoeff S.x k := rfl

private lemma P_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t : ℝ) :
    S.P k t = fifSubMap S.x k t := rfl

private lemma PInv_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t : ℝ) :
    S.PInv k t = fifSubInvMap S.x k t := rfl

private lemma sub_PInv {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t₁ t₂ : ℝ) :
    S.PInv k t₁ - S.PInv k t₂ = (t₁ - t₂) / S.a k := by
  simp only [PInv_eq, fifSubInvMap_apply, a_eq]
  ring

private lemma dist_PInv {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t₁ t₂ : ℝ) :
    dist (S.PInv k t₁) (S.PInv k t₂) = dist t₁ t₂ / S.a k := by
  rw [Real.dist_eq, Real.dist_eq, sub_PInv S k t₁ t₂, abs_div, abs_of_pos (S.a_pos k)]

private lemma dist_h_subInterval_le {N M : ℕ} [NeZero N] (S : FIFSetup N M) {C_q σ : ℝ≥0}
    (hq : ∀ k : Fin N, HolderOnWith C_q σ (S.q k) S.domain) (k : Fin N) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ S.subInterval k) (ht₂ : t₂ ∈ S.subInterval k) {K : ℝ}
    (hK : dist (S.h (S.PInv k t₁)) (S.h (S.PInv k t₂)) ≤
      K * dist (S.PInv k t₁) (S.PInv k t₂) ^ (σ : ℝ)) :
    dist (S.h t₁) (S.h t₂) ≤
      ((|S.α k| / S.a k ^ (σ : ℝ)) * K + (C_q : ℝ) / S.a k ^ (σ : ℝ)) *
        dist t₁ t₂ ^ (σ : ℝ) := by
  have hs₁ : S.PInv k t₁ ∈ S.domain := S.PInv_mem_domain k ht₁
  have hs₂_dom : S.PInv k t₂ ∈ S.domain := S.PInv_mem_domain k ht₂
  have hself₁ := S.h_selfRef k ht₁
  have hself₂ := S.h_selfRef k ht₂
  have hdiff : S.h t₁ - S.h t₂ =
      S.α k • (S.h (S.PInv k t₁) - S.h (S.PInv k t₂)) +
        (S.q k (S.PInv k t₁) - S.q k (S.PInv k t₂)) := by
    rw [hself₁, hself₂, smul_sub]; abel
  have hq_le : dist (S.q k (S.PInv k t₁)) (S.q k (S.PInv k t₂)) ≤
      (C_q : ℝ) * dist (S.PInv k t₁) (S.PInv k t₂) ^ (σ : ℝ) :=
    (hq k).dist_le hs₁ hs₂_dom
  have hd_inv : dist (S.PInv k t₁) (S.PInv k t₂) ^ (σ : ℝ) =
      dist t₁ t₂ ^ (σ : ℝ) / S.a k ^ (σ : ℝ) := by
    rw [dist_PInv S k t₁ t₂, Real.div_rpow dist_nonneg (S.a_pos k).le]
  rw [dist_eq_norm, hdiff]
  calc ‖S.α k • (S.h (S.PInv k t₁) - S.h (S.PInv k t₂)) +
          (S.q k (S.PInv k t₁) - S.q k (S.PInv k t₂))‖
      ≤ ‖S.α k • (S.h (S.PInv k t₁) - S.h (S.PInv k t₂))‖ +
          ‖S.q k (S.PInv k t₁) - S.q k (S.PInv k t₂)‖ := norm_add_le _ _
    _ = |S.α k| * dist (S.h (S.PInv k t₁)) (S.h (S.PInv k t₂)) +
          dist (S.q k (S.PInv k t₁)) (S.q k (S.PInv k t₂)) := by
        rw [norm_smul, Real.norm_eq_abs, dist_eq_norm, dist_eq_norm]
    _ ≤ |S.α k| * (K * dist (S.PInv k t₁) (S.PInv k t₂) ^ (σ : ℝ)) +
          (C_q : ℝ) * dist (S.PInv k t₁) (S.PInv k t₂) ^ (σ : ℝ) := by
        gcongr
    _ = ((|S.α k| / S.a k ^ (σ : ℝ)) * K + (C_q : ℝ) / S.a k ^ (σ : ℝ)) *
          dist t₁ t₂ ^ (σ : ℝ) := by
        rw [hd_inv]; ring

/-- **Section 3, Theorem `\ref{BBVL3}`** (L639): if $0 < \sigma \le 1$, every vertical perturbation
$q_k$ is $\sigma$-Hölder on $J = [x_0, x_N]$, and $|\alpha_k| / a_k^\sigma < 1$ for every
$k \in \mathrm{Fin}\,N$, then the vector-valued FIF $h$ is $\sigma$-Hölder continuous on $J$. -/
theorem theorem_BBVL3 {N M : ℕ} [NeZero N] (S : FIFSetup N M) {C_q σ : ℝ≥0}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hq : ∀ k : Fin N, HolderOnWith C_q σ (S.q k) S.domain)
    (hcontr : ∀ k : Fin N, |S.α k| / (S.a k) ^ (σ : ℝ) < 1) :
    ∃ C_h : ℝ≥0, HolderOnWith C_h σ S.h S.domain := by
  by_cases hN1 : N = 1
  · subst hN1
    have hP0 : ∀ t : ℝ, S.P 0 t = t := fun t ↦ by
      have hlast : Fin.last 1 = (0 : Fin 1).succ := rfl
      have hcast : (0 : Fin 1).castSucc = 0 := rfl
      have ha1 : S.a 0 = 1 := by
        rw [a_eq, fifScaleCoeff_apply, ← hlast, hcast,
          div_self (sub_pos.mpr S.x_zero_lt_last).ne']
      rw [P_eq, fifSubMap_apply, fifShiftCoeff_apply, hcast]
      change S.a 0 * t + (S.x 0 - S.a 0 * S.x 0) = t
      rw [ha1]; ring
    have h1α : 0 < 1 - S.α 0 := by linarith [(abs_lt.mp (S.hα_contr.abs_lt_one 0)).2]
    have hh_eq : ∀ t ∈ S.domain, S.h t = (1 - S.α 0)⁻¹ • S.q 0 t := fun t ht ↦ by
      have hfun := S.h_functional 0 ht
      rw [hP0 t] at hfun
      have hsub : (1 - S.α 0) • S.h t = S.q 0 t := by
        rw [sub_smul, one_smul]; nth_rw 1 [hfun]; abel
      rw [← hsub, inv_smul_smul₀ h1α.ne']
    let C_h : ℝ≥0 := Real.toNNReal ((1 - S.α 0)⁻¹) * C_q
    refine ⟨C_h, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hd : dist (S.h t₁) (S.h t₂) ≤ (C_h : ℝ) * dist t₁ t₂ ^ (σ : ℝ) := by
      rw [dist_eq_norm, hh_eq t₁ ht₁, hh_eq t₂ ht₂, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h1α), ← dist_eq_norm]
      have hq_d := (hq 0).dist_le ht₁ ht₂
      have hcoe : (C_h : ℝ) = (1 - S.α 0)⁻¹ * (C_q : ℝ) := by
        dsimp only [C_h]
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr h1α.le)]
      rw [hcoe, mul_assoc]
      exact mul_le_mul_of_nonneg_left hq_d (inv_nonneg.mpr h1α.le)
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (S.h t₁) (S.h t₂))
        ≤ ENNReal.ofReal ((C_h : ℝ) * dist t₁ t₂ ^ (σ : ℝ)) := ENNReal.ofReal_le_ofReal hd
      _ = (C_h : ℝ≥0∞) * ENNReal.ofReal (dist t₁ t₂) ^ (σ : ℝ) := by
          rw [ENNReal.ofReal_mul C_h.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg σ.coe_nonneg]
  · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
    let r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ |S.α k| / S.a k ^ (σ : ℝ)
    have hr_lt : r < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ hcontr k
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ (C_q : ℝ) / S.a k ^ (σ : ℝ)
    have hr_le : ∀ k : Fin N, |S.α k| / S.a k ^ (σ : ℝ) ≤ r := fun k ↦
      Finset.le_sup' (fun j ↦ |S.α j| / S.a j ^ (σ : ℝ)) (Finset.mem_univ k)
    have hB_le : ∀ k : Fin N, (C_q : ℝ) / S.a k ^ (σ : ℝ) ≤ B := fun k ↦
      Finset.le_sup' (fun j ↦ (C_q : ℝ) / S.a j ^ (σ : ℝ)) (Finset.mem_univ k)
    let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : Fin N ↦
      S.x k.succ - S.x k.castSucc
    have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
      sub_pos.mpr (S.hx_strict k.castSucc_lt_succ)
    have hδmin_le : ∀ k : Fin N, δmin ≤ S.x k.succ - S.x k.castSucc := fun k ↦
      Finset.inf'_le _ (Finset.mem_univ k)
    have himg_comp : IsCompact (S.h '' S.domain) :=
      isCompact_Icc.image_of_continuousOn S.continuousOn_h
    obtain ⟨Dh, hDh⟩ := Metric.isBounded_iff.mp himg_comp.isBounded
    have hDh_nn : 0 ≤ Dh := by
      have := hDh (mem_image_of_mem S.h (left_mem_Icc.mpr S.x_zero_lt_last.le))
        (mem_image_of_mem S.h (left_mem_Icc.mpr S.x_zero_lt_last.le))
      simpa using this
    let C_far : ℝ := Dh / δmin ^ (σ : ℝ)
    have hC_far_nn : 0 ≤ C_far := div_nonneg hDh_nn (Real.rpow_pos_of_pos hδmin_pos _).le
    have hfar_bound : ∀ {u v : ℝ}, u ∈ S.domain → v ∈ S.domain → δmin ≤ dist u v →
        dist (S.h u) (S.h v) ≤ C_far * dist u v ^ (σ : ℝ) := fun {u v} hu hv hduv ↦ by
      have h1 : dist (S.h u) (S.h v) ≤ Dh :=
        hDh (mem_image_of_mem S.h hu) (mem_image_of_mem S.h hv)
      have h2 : δmin ^ (σ : ℝ) ≤ dist u v ^ (σ : ℝ) :=
        Real.rpow_le_rpow hδmin_pos.le hduv σ.coe_nonneg
      calc dist (S.h u) (S.h v) ≤ Dh := h1
        _ = C_far * δmin ^ (σ : ℝ) := by
            dsimp [C_far]; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδmin_pos _).ne']
        _ ≤ C_far * dist u v ^ (σ : ℝ) := mul_le_mul_of_nonneg_left h2 hC_far_nn
    let C_end : ℝ := max C_far (B / (1 - r))
    have hC_end_nn : 0 ≤ C_end := le_max_of_le_left hC_far_nn
    have hC_end_step : r * C_end + B ≤ C_end := by
      have hBC : B ≤ C_end * (1 - r) :=
        (div_le_iff₀ h1r).mp (le_max_right C_far (B / (1 - r)))
      linarith
    have hend_zero_ind : ∀ (m : ℕ) {t : ℝ}, t ∈ S.domain →
        S.a 0 ^ (m + 1) * (S.x (Fin.last N) - S.x 0) < t - S.x 0 →
        dist (S.h t) (S.h (S.x 0)) ≤ C_end * dist t (S.x 0) ^ (σ : ℝ) := by
      intro m; induction m with
      | zero =>
        intro t ht hgt
        rw [pow_one] at hgt
        have ha0_eq : S.a 0 * (S.x (Fin.last N) - S.x 0) = S.x (0 : Fin N).succ - S.x 0 := by
          rw [a_eq, fifScaleCoeff_apply]
          have hcast : (0 : Fin N).castSucc = 0 := rfl
          rw [hcast, div_mul_cancel₀ _ (sub_pos.mpr S.x_zero_lt_last).ne']
        have hd_ge : δmin ≤ dist t (S.x 0) := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact (hδmin_le 0).trans (by simpa [ha0_eq] using hgt.le)
        exact (hfar_bound ht (left_mem_Icc.mpr S.x_zero_lt_last.le) hd_ge).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      | succ m ih =>
        intro t ht hgt
        by_cases ht_sub : t ≤ S.x (0 : Fin N).succ
        · have ht_J0 : t ∈ S.subInterval 0 := ⟨ht.1, ht_sub⟩
          have hx0_J0 : S.x 0 ∈ S.subInterval 0 :=
            ⟨le_rfl, (S.hx_strict (0 : Fin N).castSucc_lt_succ).le⟩
          have hPInv0 : S.PInv 0 (S.x 0) = S.x 0 := fifSubInvMap_castSucc S.x 0
          let s : ℝ := S.PInv 0 t
          have hs_dom : s ∈ S.domain := S.PInv_mem_domain 0 ht_J0
          have hs_gt : S.a 0 ^ (m + 1) * (S.x (Fin.last N) - S.x 0) < s - S.x 0 := by
            have hds : s - S.x 0 = (t - S.x 0) / S.a 0 := by
              conv_lhs => rhs; rw [← hPInv0]
              exact sub_PInv S 0 t (S.x 0)
            rw [hds, lt_div_iff₀ (S.a_pos 0)]
            simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hgt
          have hih := ih hs_dom hs_gt
          have hstep := dist_h_subInterval_le S hq 0 ht_J0 hx0_J0 (K := C_end)
            (by simpa [s, hPInv0] using hih)
          refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          calc (|S.α 0| / S.a 0 ^ (σ : ℝ)) * C_end + (C_q : ℝ) / S.a 0 ^ (σ : ℝ)
              ≤ r * C_end + B := add_le_add
                (mul_le_mul_of_nonneg_right (hr_le 0) hC_end_nn) (hB_le 0)
            _ ≤ C_end := hC_end_step
        · push Not at ht_sub
          have hd_ge : δmin ≤ dist t (S.x 0) := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            exact (hδmin_le 0).trans (by simpa using ht_sub.le)
          exact (hfar_bound ht (left_mem_Icc.mpr S.x_zero_lt_last.le) hd_ge).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hend_zero : ∀ t ∈ S.domain,
        dist (S.h t) (S.h (S.x 0)) ≤ C_end * dist t (S.x 0) ^ (σ : ℝ) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with heq | hlt
      · rw [← heq, dist_self, dist_self]; positivity
      · have hpos_q : 0 < (t - S.x 0) / (S.x (Fin.last N) - S.x 0) :=
          div_pos (sub_pos.mpr hlt) (sub_pos.mpr S.x_zero_lt_last)
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos_q (S.a_lt_one hN2 0)
        refine hend_zero_ind m ht ?_
        have hm' : S.a 0 ^ (m + 1) < (t - S.x 0) / (S.x (Fin.last N) - S.x 0) :=
          (pow_lt_pow_right_of_lt_one₀ (S.a_pos 0) (S.a_lt_one hN2 0) (Nat.lt_succ_self m)).trans hm
        exact (lt_div_iff₀ (sub_pos.mpr S.x_zero_lt_last)).mp hm'
    let kL : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hkL_succ : kL.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    have hend_last_ind : ∀ (m : ℕ) {t : ℝ}, t ∈ S.domain →
        S.a kL ^ (m + 1) * (S.x (Fin.last N) - S.x 0) < S.x (Fin.last N) - t →
        dist (S.h t) (S.h (S.x (Fin.last N))) ≤
          C_end * dist t (S.x (Fin.last N)) ^ (σ : ℝ) := by
      intro m; induction m with
      | zero =>
        intro t ht hgt
        rw [pow_one] at hgt
        have haL_eq : S.a kL * (S.x (Fin.last N) - S.x 0) =
            S.x (Fin.last N) - S.x kL.castSucc := by
          rw [a_eq, fifScaleCoeff_apply, hkL_succ,
            div_mul_cancel₀ _ (sub_pos.mpr S.x_zero_lt_last).ne']
        have hd_ge : δmin ≤ dist t (S.x (Fin.last N)) := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          exact (hδmin_le kL).trans (by rw [hkL_succ]; linarith [haL_eq, hgt])
        exact (hfar_bound ht (right_mem_Icc.mpr S.x_zero_lt_last.le) hd_ge).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      | succ m ih =>
        intro t ht hgt
        by_cases ht_sub : S.x kL.castSucc ≤ t
        · have ht_JL : t ∈ S.subInterval kL := ⟨ht_sub, hkL_succ.symm ▸ ht.2⟩
          have hxN_JL : S.x (Fin.last N) ∈ S.subInterval kL :=
            ⟨(S.hx_strict kL.castSucc_lt_succ).le.trans_eq (congrArg S.x hkL_succ),
              (congrArg S.x hkL_succ).symm.le⟩
          have hPInvL : S.PInv kL (S.x (Fin.last N)) = S.x (Fin.last N) := by
            conv_lhs => rw [← hkL_succ]
            exact fifSubInvMap_succ S.hx_strict kL
          let s : ℝ := S.PInv kL t
          have hs_dom : s ∈ S.domain := S.PInv_mem_domain kL ht_JL
          have hs_gt : S.a kL ^ (m + 1) * (S.x (Fin.last N) - S.x 0) <
              S.x (Fin.last N) - s := by
            have hds : S.x (Fin.last N) - s = (S.x (Fin.last N) - t) / S.a kL := by
              conv_lhs => lhs; rw [← hPInvL]
              exact sub_PInv S kL (S.x (Fin.last N)) t
            rw [hds, lt_div_iff₀ (S.a_pos kL)]
            simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hgt
          have hih := ih hs_dom hs_gt
          have hstep := dist_h_subInterval_le S hq kL ht_JL hxN_JL (K := C_end)
            (by simpa [s, hPInvL] using hih)
          refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          calc (|S.α kL| / S.a kL ^ (σ : ℝ)) * C_end + (C_q : ℝ) / S.a kL ^ (σ : ℝ)
              ≤ r * C_end + B := add_le_add
                (mul_le_mul_of_nonneg_right (hr_le kL) hC_end_nn) (hB_le kL)
            _ ≤ C_end := hC_end_step
        · push Not at ht_sub
          have hd_ge : δmin ≤ dist t (S.x (Fin.last N)) := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            have hstep_len := hδmin_le kL
            rw [hkL_succ] at hstep_len
            linarith
          exact (hfar_bound ht (right_mem_Icc.mpr S.x_zero_lt_last.le) hd_ge).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hend_last : ∀ t ∈ S.domain,
        dist (S.h t) (S.h (S.x (Fin.last N))) ≤
          C_end * dist t (S.x (Fin.last N)) ^ (σ : ℝ) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with heq | hlt
      · rw [heq, dist_self, dist_self]; positivity
      · have hpos_q : 0 < (S.x (Fin.last N) - t) / (S.x (Fin.last N) - S.x 0) :=
          div_pos (sub_pos.mpr hlt) (sub_pos.mpr S.x_zero_lt_last)
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos_q (S.a_lt_one hN2 kL)
        refine hend_last_ind m ht ?_
        have hm' : S.a kL ^ (m + 1) < (S.x (Fin.last N) - t) / (S.x (Fin.last N) - S.x 0) :=
          (pow_lt_pow_right_of_lt_one₀ (S.a_pos kL) (S.a_lt_one hN2 kL) (Nat.lt_succ_self m)).trans
            hm
        exact (lt_div_iff₀ (sub_pos.mpr S.x_zero_lt_last)).mp hm'
    let C_cross : ℝ := (2 : ℝ) ^ (1 - (σ : ℝ)) * C_end
    let C_all : ℝ := max C_far (max C_cross (B / (1 - r)))
    have hC_all_nn : 0 ≤ C_all := le_max_of_le_left hC_far_nn
    have hC_all_step : r * C_all + B ≤ C_all := by
      have hBC : B ≤ C_all * (1 - r) :=
        (div_le_iff₀ h1r).mp ((le_max_right C_cross (B / (1 - r))).trans (le_max_right C_far _))
      linarith
    have hall_ind : ∀ (m : ℕ) {u v : ℝ}, u ∈ S.domain → v ∈ S.domain → u < v →
        S.aMax ^ m * δmin < v - u →
        dist (S.h u) (S.h v) ≤ C_all * dist u v ^ (σ : ℝ) := by
      intro m; induction m with
      | zero =>
        intro u v hu hv huv hgt
        rw [pow_zero, one_mul] at hgt
        have hd_ge : δmin ≤ dist u v := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr huv)]; exact hgt.le
        exact (hfar_bound hu hv hd_ge).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      | succ m ih =>
        intro u v hu hv huv hgt
        by_cases hfar : δmin ≤ v - u
        · have hd_ge : δmin ≤ dist u v := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr huv)]; exact hfar
          exact (hfar_bound hu hv hd_ge).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · push Not at hfar
          obtain ⟨k, hk_u⟩ := S.exists_mem_subInterval hu
          by_cases hv_le : v ≤ S.x k.succ
          · have hk_v : v ∈ S.subInterval k := ⟨hk_u.1.trans huv.le, hv_le⟩
            let u' : ℝ := S.PInv k u
            let v' : ℝ := S.PInv k v
            have hu'_dom : u' ∈ S.domain := S.PInv_mem_domain k hk_u
            have hv'_dom : v' ∈ S.domain := S.PInv_mem_domain k hk_v
            have huv'_diff : v' - u' = (v - u) / S.a k := sub_PInv S k v u
            have huv'_lt : u' < v' := sub_pos.mp
              (huv'_diff ▸ div_pos (sub_pos.mpr huv) (S.a_pos k))
            have huv'_gt : S.aMax ^ m * δmin < v' - u' := by
              rw [huv'_diff, lt_div_iff₀ (S.a_pos k)]
              calc S.aMax ^ m * δmin * S.a k
                  ≤ S.aMax ^ m * δmin * S.aMax :=
                    mul_le_mul_of_nonneg_left (S.le_aMax k)
                      (mul_nonneg (pow_nonneg S.aMax_pos.le m) hδmin_pos.le)
                _ = S.aMax ^ (m + 1) * δmin := by rw [pow_succ]; ring
                _ < v - u := hgt
            have hih := ih hu'_dom hv'_dom huv'_lt huv'_gt
            have hstep := dist_h_subInterval_le S hq k hk_u hk_v (K := C_all) hih
            refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            calc (|S.α k| / S.a k ^ (σ : ℝ)) * C_all + (C_q : ℝ) / S.a k ^ (σ : ℝ)
                ≤ r * C_all + B := add_le_add
                  (mul_le_mul_of_nonneg_right (hr_le k) hC_all_nn) (hB_le k)
              _ ≤ C_all := hC_all_step
          · push Not at hv_le
            have hk_lt_N : k.1 + 1 < N := by
              by_contra hge
              have hk_last : k.succ = Fin.last N := by
                ext; simp only [Fin.val_succ, Fin.val_last]; have := k.2; omega
              linarith [hv.2, hk_last ▸ hv_le]
            let k' : Fin N := ⟨k.1 + 1, hk_lt_N⟩
            have hnode_eq : S.x k'.castSucc = S.x k.succ := rfl
            have hv_k' : v ∈ S.subInterval k' := by
              refine ⟨hnode_eq ▸ hv_le.le, ?_⟩
              have hlen := hδmin_le k'
              rw [hnode_eq] at hlen
              linarith [hk_u.2, hfar]
            have hnode_Jk : S.x k.succ ∈ S.subInterval k :=
              ⟨(S.hx_strict k.castSucc_lt_succ).le, le_rfl⟩
            have hnode_Jk' : S.x k.succ ∈ S.subInterval k' :=
              ⟨hnode_eq ▸ le_rfl, hnode_eq ▸ (S.hx_strict k'.castSucc_lt_succ).le⟩
            have hPInv_succ : S.PInv k (S.x k.succ) = S.x (Fin.last N) :=
              fifSubInvMap_succ S.hx_strict k
            have hPInv_cast : S.PInv k' (S.x k.succ) = S.x 0 := by
              rw [← hnode_eq]; exact fifSubInvMap_castSucc S.x k'
            have hd_left : dist (S.h u) (S.h (S.x k.succ)) ≤
                C_end * dist u (S.x k.succ) ^ (σ : ℝ) := by
              have hstep := dist_h_subInterval_le S hq k hk_u hnode_Jk (K := C_end)
                (by simpa [hPInv_succ] using hend_last (S.PInv k u) (S.PInv_mem_domain k hk_u))
              refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
              calc (|S.α k| / S.a k ^ (σ : ℝ)) * C_end + (C_q : ℝ) / S.a k ^ (σ : ℝ)
                  ≤ r * C_end + B := add_le_add
                    (mul_le_mul_of_nonneg_right (hr_le k) hC_end_nn) (hB_le k)
                _ ≤ C_end := hC_end_step
            have hd_right : dist (S.h (S.x k.succ)) (S.h v) ≤
                C_end * dist (S.x k.succ) v ^ (σ : ℝ) := by
              have hstep := dist_h_subInterval_le S hq k' hnode_Jk' hv_k' (K := C_end)
                (by simpa [hPInv_cast, dist_comm] using
                  hend_zero (S.PInv k' v) (S.PInv_mem_domain k' hv_k'))
              refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
              calc (|S.α k'| / S.a k' ^ (σ : ℝ)) * C_end + (C_q : ℝ) / S.a k' ^ (σ : ℝ)
                  ≤ r * C_end + B := add_le_add
                    (mul_le_mul_of_nonneg_right (hr_le k') hC_end_nn) (hB_le k')
                _ ≤ C_end := hC_end_step
            have hd_u : dist u (S.x k.succ) = S.x k.succ - u := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk_u.2)]
            have hd_v : dist (S.x k.succ) v = v - S.x k.succ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv_le.le)]
            have hd_uv : dist u v = (S.x k.succ - u) + (v - S.x k.succ) := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr huv)]; ring
            have hconc := rpow_add_rpow_le_two σ.coe_nonneg (NNReal.coe_le_coe.mpr hσ1)
              (sub_nonneg.mpr hk_u.2) (sub_nonneg.mpr hv_le.le)
            calc dist (S.h u) (S.h v)
                ≤ dist (S.h u) (S.h (S.x k.succ)) + dist (S.h (S.x k.succ)) (S.h v) :=
                  dist_triangle _ _ _
              _ ≤ C_end * (S.x k.succ - u) ^ (σ : ℝ) + C_end * (v - S.x k.succ) ^ (σ : ℝ) := by
                  rw [← hd_u, ← hd_v]; exact add_le_add hd_left hd_right
              _ = C_end * ((S.x k.succ - u) ^ (σ : ℝ) + (v - S.x k.succ) ^ (σ : ℝ)) := by ring
              _ ≤ C_end * ((2 : ℝ) ^ (1 - (σ : ℝ)) * dist u v ^ (σ : ℝ)) := by
                  rw [hd_uv]; exact mul_le_mul_of_nonneg_left hconc hC_end_nn
              _ = C_cross * dist u v ^ (σ : ℝ) := by dsimp [C_cross]; ring
              _ ≤ C_all * dist u v ^ (σ : ℝ) := mul_le_mul_of_nonneg_right
                  ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    let C_h : ℝ≥0 := Real.toNNReal C_all
    refine ⟨C_h, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hd_all : dist (S.h t₁) (S.h t₂) ≤ (C_h : ℝ) * dist t₁ t₂ ^ (σ : ℝ) := by
      rw [Real.coe_toNNReal _ hC_all_nn]
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
          (div_pos (sub_pos.mpr hlt) hδmin_pos) (S.aMax_lt_one hN2)
        exact hall_ind m ht₁ ht₂ hlt ((lt_div_iff₀ hδmin_pos).mp hm)
      · simp [Real.zero_rpow (NNReal.coe_pos.mpr hσ0).ne']
      · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
          (div_pos (sub_pos.mpr hgt) hδmin_pos) (S.aMax_lt_one hN2)
        simpa [dist_comm] using hall_ind m ht₂ ht₁ hgt ((lt_div_iff₀ hδmin_pos).mp hm)
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (S.h t₁) (S.h t₂))
        ≤ ENNReal.ofReal ((C_h : ℝ) * dist t₁ t₂ ^ (σ : ℝ)) := ENNReal.ofReal_le_ofReal hd_all
      _ = (C_h : ℝ≥0∞) * ENNReal.ofReal (dist t₁ t₂) ^ (σ : ℝ) := by
          rw [ENNReal.ofReal_mul C_h.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg σ.coe_nonneg]

/-- Corollary of `theorem_BBVL3` in the paper's uniform $\alpha_{\max} / a_{\min}^\sigma < 1$
form (L640). -/
theorem theorem_BBVL3_of_max_div_min {N M : ℕ} [NeZero N] (S : FIFSetup N M) {C_q σ : ℝ≥0}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hq : ∀ k : Fin N, HolderOnWith C_q σ (S.q k) S.domain)
    (hcontr : S.αMax / S.aMin ^ (σ : ℝ) < 1) :
    ∃ C_h : ℝ≥0, HolderOnWith C_h σ S.h S.domain := by
  refine theorem_BBVL3 S hσ0 hσ1 hq fun k ↦ ?_
  have ha_le : S.aMin ^ (σ : ℝ) ≤ S.a k ^ (σ : ℝ) :=
    Real.rpow_le_rpow S.aMin_pos.le (S.aMin_le k) σ.coe_nonneg
  have h1 : |S.α k| / S.a k ^ (σ : ℝ) ≤ S.αMax / S.a k ^ (σ : ℝ) :=
    div_le_div_of_nonneg_right (S.abs_α_le_αMax k) (Real.rpow_pos_of_pos (S.a_pos k) _).le
  have h2 : S.αMax / S.a k ^ (σ : ℝ) ≤ S.αMax / S.aMin ^ (σ : ℝ) :=
    div_le_div_of_nonneg_left S.αMax_nonneg (Real.rpow_pos_of_pos S.aMin_pos _) ha_le
  exact (h1.trans h2).trans_lt hcontr

/-! ### Section 3, Theorem L673: Exact Coordinate Box Dimension and Vector Graph Lower Bound -/

/-- Coordinate-level oscillation and box dimension theorem for any $\sigma$-Hölder constant `h_q`
of `S.h` on `S.domain`. -/
theorem theorem_3_12_coord_of_holderOnWith {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {σ h_q : ℝ≥0} {C_0 δ₀ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hδ₀ : 0 < δ₀)
    (hh_q : HolderOnWith h_q σ S.h S.domain)
    (hosc : ∀ k : Fin N, ∀ i : Fin M, ∀ t₁ ∈ S.domain, ∀ δ ∈ Ioc 0 δ₀,
      ∃ t₂ ∈ S.domain, |t₁ - t₂| ≤ δ ∧ C_0 * δ ^ (σ : ℝ) ≤ |S.q k t₁ i - S.q k t₂ i|)
    (hgap : S.αMax * S.aMax ^ (σ : ℝ) * (h_q : ℝ) < C_0 * S.aMin ^ (σ : ℝ)) (i : Fin M) :
    ENNReal.ofReal 1 ≤ dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) ∧
      dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) ≤ ENNReal.ofReal (2 - (σ : ℝ)) ∧
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
        ENNReal.ofReal (2 - (σ : ℝ)) ∧
      Metric.upperBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
        ENNReal.ofReal (2 - (σ : ℝ)) := by
  have hi_holder : HolderOnWith h_q σ (fun t ↦ S.h t i) S.domain := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hcoord : dist (S.h t₁ i) (S.h t₂ i) ≤ dist (S.h t₁) (S.h t₂) := by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (S.h t₁ - S.h t₂) i
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal hcoord).trans
      (edist_dist (S.h t₁) (S.h t₂) ▸ hh_q t₁ ht₁ t₂ ht₂)
  have hi_cont : ContinuousOn (fun t ↦ S.h t i) S.domain :=
    hi_holder.continuousOn hσ0
  have hub : Metric.upperBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) ≤
      ENNReal.ofReal (2 - (σ : ℝ)) :=
    upperBoxDim_graphOn_Icc_le_of_holderOnWith hσ0 hσ1 hi_holder
  let R₀ : ℝ := C_0 * (S.aMax ^ (σ : ℝ))⁻¹ - S.αMax * (S.aMin ^ (σ : ℝ))⁻¹ * (h_q : ℝ)
  have hR₀_pos : 0 < R₀ := by
    have haMin_p : 0 < S.aMin ^ (σ : ℝ) := Real.rpow_pos_of_pos S.aMin_pos _
    have haMax_p : 0 < S.aMax ^ (σ : ℝ) := Real.rpow_pos_of_pos S.aMax_pos _
    have hmul_pos : 0 < S.aMin ^ (σ : ℝ) * S.aMax ^ (σ : ℝ) := mul_pos haMin_p haMax_p
    have hprod : R₀ * (S.aMin ^ (σ : ℝ) * S.aMax ^ (σ : ℝ)) =
        C_0 * S.aMin ^ (σ : ℝ) - S.αMax * S.aMax ^ (σ : ℝ) * (h_q : ℝ) := by
      dsimp [R₀]
      field_simp [haMin_p.ne', haMax_p.ne']
    nlinarith [sub_pos.mpr hgap, hprod, hmul_pos]
  have hC₀_pos : 0 < C_0 := by
    have haMin_p : 0 < S.aMin ^ (σ : ℝ) := Real.rpow_pos_of_pos S.aMin_pos _
    have hnn : 0 ≤ S.αMax * S.aMax ^ (σ : ℝ) * (h_q : ℝ) :=
      mul_nonneg (mul_nonneg S.αMax_nonneg (Real.rpow_pos_of_pos S.aMax_pos _).le) h_q.coe_nonneg
    exact pos_of_mul_pos_left (hnn.trans_lt hgap) haMin_p.le
  let δ₁ : ℝ := δ₀ * S.aMin
  have hδ₁_pos : 0 < δ₁ := mul_pos hδ₀ S.aMin_pos
  have hosc_h : ∀ t₁ ∈ S.domain, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∃ t₂ ∈ S.domain, |t₁ - t₂| ≤ δ ∧ R₀ * δ ^ (σ : ℝ) ≤ |S.h t₁ i - S.h t₂ i| := by
    intro t₁ ht₁ δ hδ_pos hδ_le
    obtain ⟨k, hk₁⟩ := S.exists_mem_subInterval ht₁
    let s₁ : ℝ := S.PInv k t₁
    have hs₁ : s₁ ∈ S.domain := S.PInv_mem_domain k hk₁
    have hP_s₁ : S.P k s₁ = t₁ := S.P_PInv k t₁
    let δ' : ℝ := δ / S.a k
    have hδ'_pos : 0 < δ' := div_pos hδ_pos (S.a_pos k)
    have hδ'_le : δ' ≤ δ₀ := by
      dsimp [δ']
      rw [div_le_iff₀ (S.a_pos k)]
      exact hδ_le.trans (mul_le_mul_of_nonneg_left (S.aMin_le k) hδ₀.le)
    obtain ⟨s₂, hs₂, hs₁₂, hq_lb⟩ := hosc k i s₁ hs₁ δ' ⟨hδ'_pos, hδ'_le⟩
    let t₂ : ℝ := S.P k s₂
    have ht₂ : t₂ ∈ S.domain := S.P_mem_domain k hs₂
    have ht₁₂ : |t₁ - t₂| ≤ δ := by
      have hd : dist (S.P k s₁) (S.P k s₂) = S.a k * dist s₁ s₂ :=
        dist_fifSubMap S.hx_strict k s₁ s₂
      rw [hP_s₁, Real.dist_eq, Real.dist_eq] at hd
      calc |t₁ - t₂| = S.a k * |s₁ - s₂| := hd
        _ ≤ S.a k * (δ / S.a k) := mul_le_mul_of_nonneg_left hs₁₂ (S.a_pos k).le
        _ = δ := mul_div_cancel₀ δ (S.a_pos k).ne'
    refine ⟨t₂, ht₂, ht₁₂, ?_⟩
    have hf₁ := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) (S.h_functional k hs₁)
    have hf₂ := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) (S.h_functional k hs₂)
    simp only [hP_s₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hf₁ hf₂
    have hrev : |S.q k s₁ i - S.q k s₂ i| - |S.α k| * |S.h s₁ i - S.h s₂ i| ≤
        |S.h t₁ i - S.h t₂ i| := by
      have heq : S.q k s₁ i - S.q k s₂ i =
          (S.h t₁ i - S.h t₂ i) - S.α k * (S.h s₁ i - S.h s₂ i) := by
        dsimp [t₂] at hf₂ ⊢; linarith
      have htri2 : |S.q k s₁ i - S.q k s₂ i| ≤
          |S.h t₁ i - S.h t₂ i| + |S.α k| * |S.h s₁ i - S.h s₂ i| := by
        calc |S.q k s₁ i - S.q k s₂ i|
            = |(S.h t₁ i - S.h t₂ i) + (-(S.α k * (S.h s₁ i - S.h s₂ i)))| := by
              rw [heq, sub_eq_add_neg]
          _ ≤ |S.h t₁ i - S.h t₂ i| + |-(S.α k * (S.h s₁ i - S.h s₂ i))| := abs_add_le _ _
          _ = |S.h t₁ i - S.h t₂ i| + |S.α k| * |S.h s₁ i - S.h s₂ i| := by
              rw [abs_neg, abs_mul]
      linarith
    have hδ'_pow : δ' ^ (σ : ℝ) = δ ^ (σ : ℝ) * (S.a k ^ (σ : ℝ))⁻¹ := by
      dsimp [δ']; rw [Real.div_rpow hδ_pos.le (S.a_pos k).le, div_eq_mul_inv]
    have hq_term : C_0 * (S.aMax ^ (σ : ℝ))⁻¹ * δ ^ (σ : ℝ) ≤ |S.q k s₁ i - S.q k s₂ i| := by
      have hak_le : S.a k ^ (σ : ℝ) ≤ S.aMax ^ (σ : ℝ) :=
        Real.rpow_le_rpow (S.a_pos k).le (S.le_aMax k) σ.coe_nonneg
      have hinv_ge : (S.aMax ^ (σ : ℝ))⁻¹ ≤ (S.a k ^ (σ : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (S.a_pos k) _) hak_le
      calc C_0 * (S.aMax ^ (σ : ℝ))⁻¹ * δ ^ (σ : ℝ)
          ≤ C_0 * (S.a k ^ (σ : ℝ))⁻¹ * δ ^ (σ : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_ge hC₀_pos.le) (by positivity)
        _ = C_0 * δ' ^ (σ : ℝ) := by rw [hδ'_pow]; ring
        _ ≤ |S.q k s₁ i - S.q k s₂ i| := hq_lb
    have hh_term : |S.α k| * |S.h s₁ i - S.h s₂ i| ≤
        S.αMax * (S.aMin ^ (σ : ℝ))⁻¹ * (h_q : ℝ) * δ ^ (σ : ℝ) := by
      have hs_d : |S.h s₁ i - S.h s₂ i| ≤ (h_q : ℝ) * δ' ^ (σ : ℝ) := by
        simpa [Real.dist_eq] using
          hi_holder.dist_le_of_le hs₁ hs₂ (by simpa [Real.dist_eq] using hs₁₂)
      have hak_ge : S.aMin ^ (σ : ℝ) ≤ S.a k ^ (σ : ℝ) :=
        Real.rpow_le_rpow S.aMin_pos.le (S.aMin_le k) σ.coe_nonneg
      have hinv_le : (S.a k ^ (σ : ℝ))⁻¹ ≤ (S.aMin ^ (σ : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos S.aMin_pos _) hak_ge
      calc |S.α k| * |S.h s₁ i - S.h s₂ i|
          ≤ S.αMax * ((h_q : ℝ) * δ' ^ (σ : ℝ)) :=
            mul_le_mul (S.abs_α_le_αMax k) hs_d (abs_nonneg _) S.αMax_nonneg
        _ = S.αMax * (S.a k ^ (σ : ℝ))⁻¹ * (h_q : ℝ) * δ ^ (σ : ℝ) := by rw [hδ'_pow]; ring
        _ ≤ S.αMax * (S.aMin ^ (σ : ℝ))⁻¹ * (h_q : ℝ) * δ ^ (σ : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_le S.αMax_nonneg) h_q.coe_nonneg) (by positivity)
    calc R₀ * δ ^ (σ : ℝ)
        = C_0 * (S.aMax ^ (σ : ℝ))⁻¹ * δ ^ (σ : ℝ) -
            S.αMax * (S.aMin ^ (σ : ℝ))⁻¹ * (h_q : ℝ) * δ ^ (σ : ℝ) := by dsimp [R₀]; ring
      _ ≤ |S.q k s₁ i - S.q k s₂ i| - |S.α k| * |S.h s₁ i - S.h s₂ i| := sub_le_sub hq_term hh_term
      _ ≤ |S.h t₁ i - S.h t₂ i| := hrev
  have hlb : ENNReal.ofReal (2 - (σ : ℝ)) ≤
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) :=
    lowerBoxDim_graphOn_Icc_ge_of_oscillation hi_cont S.x_zero_lt_last
      (NNReal.coe_le_coe.mpr hσ1) hR₀_pos hδ₁_pos hosc_h
  have hlow_eq : Metric.lowerBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
      ENNReal.ofReal (2 - (σ : ℝ)) :=
    le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hub) hlb
  have hup_eq : Metric.upperBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
      ENNReal.ofReal (2 - (σ : ℝ)) :=
    le_antisymm hub (hlb.trans (Metric.lowerBoxDim_le_upperBoxDim _))
  have hdimH_ge : ENNReal.ofReal 1 ≤ dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) := by
    rw [domain_eq, ENNReal.ofReal_one]
    exact one_le_dimH_graphOn_Icc (f := fun t ↦ S.h t i) S.x_zero_lt_last
  have hdimH_le : dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) ≤
      ENNReal.ofReal (2 - (σ : ℝ)) :=
    (Metric.dimH_le_lowerBoxDim _).trans_eq hlow_eq
  exact ⟨hdimH_ge, hdimH_le, hlow_eq, hup_eq⟩

/-- **Section 3, Theorem L673** (general `h_q` form): given any $\sigma$-Hölder constant `h_q` of
`S.h` on `S.domain` (`M ≥ 1`), under Falconer's $\delta^\sigma$-oscillation lower bound and
$C_0 a_{\min}^\sigma > \alpha_{\max} a_{\max}^\sigma h_q$, every coordinate graph $G(h_i)$ has
exact box dimension $2 - \sigma$ (with $1 \le \dim_{\mathrm{H}}(G(h_i)) \le 2 - \sigma$) and the
vector graph $G(h)$ satisfies $2 - \sigma \le \underline{\dim}_{\mathrm{B}}(G(h)) \le
\overline{\dim}_{\mathrm{B}}(G(h))$. -/
theorem theorem_3_12_of_holderOnWith {N M : ℕ} [NeZero N] [NeZero M] (S : FIFSetup N M)
    {σ h_q : ℝ≥0} {C_0 δ₀ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hδ₀ : 0 < δ₀)
    (hh_q : HolderOnWith h_q σ S.h S.domain)
    (hosc : ∀ k : Fin N, ∀ i : Fin M, ∀ t₁ ∈ S.domain, ∀ δ ∈ Ioc 0 δ₀,
      ∃ t₂ ∈ S.domain, |t₁ - t₂| ≤ δ ∧ C_0 * δ ^ (σ : ℝ) ≤ |S.q k t₁ i - S.q k t₂ i|)
    (hgap : S.αMax * S.aMax ^ (σ : ℝ) * (h_q : ℝ) < C_0 * S.aMin ^ (σ : ℝ)) :
    (∀ i : Fin M,
      ENNReal.ofReal 1 ≤ dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) ∧
      dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) ≤ ENNReal.ofReal (2 - (σ : ℝ)) ∧
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
        ENNReal.ofReal (2 - (σ : ℝ)) ∧
      Metric.upperBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
        ENNReal.ofReal (2 - (σ : ℝ))) ∧
    ENNReal.ofReal (2 - (σ : ℝ)) ≤ Metric.lowerBoxDim S.graph ∧
    ENNReal.ofReal (2 - (σ : ℝ)) ≤ Metric.upperBoxDim S.graph := by
  have hcoord := fun i : Fin M ↦
    theorem_3_12_coord_of_holderOnWith S hσ0 hσ1 hδ₀ hh_q hosc hgap i
  let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  have hlow_vec : ENNReal.ofReal (2 - (σ : ℝ)) ≤ Metric.lowerBoxDim S.graph := by
    rw [← (hcoord i₀).2.2.1]
    exact lowerBoxDim_graphOn_coord_le S.h S.domain i₀
  exact ⟨hcoord, hlow_vec, hlow_vec.trans (Metric.lowerBoxDim_le_upperBoxDim S.graph)⟩

/-- **Section 3, Theorem L673**: full statement deriving $h \in \mathcal{HC}^\sigma(J)$ from
`theorem_BBVL3` (`hq` and `hcontr`) with `h_q = S.holderSeminorm σ` ($[h]_\sigma$), establishing
(a) $1 \le \dim_{\mathrm{H}}(G(h_i)) \le \underline{\dim}_{\mathrm{B}}(G(h_i)) =
\overline{\dim}_{\mathrm{B}}(G(h_i)) = 2 - \sigma$ for all $i \in \mathrm{Fin}\,M$, and
(b) $2 - \sigma \le \underline{\dim}_{\mathrm{B}}(G(h)) \le \overline{\dim}_{\mathrm{B}}(G(h))$. -/
theorem theorem_3_12 {N M : ℕ} [NeZero N] [NeZero M] (S : FIFSetup N M)
    {C_q σ : ℝ≥0} {C_0 δ₀ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hδ₀ : 0 < δ₀)
    (hq : ∀ k : Fin N, HolderOnWith C_q σ (S.q k) S.domain)
    (hosc : ∀ k : Fin N, ∀ i : Fin M, ∀ t₁ ∈ S.domain, ∀ δ ∈ Ioc 0 δ₀,
      ∃ t₂ ∈ S.domain, |t₁ - t₂| ≤ δ ∧ C_0 * δ ^ (σ : ℝ) ≤ |S.q k t₁ i - S.q k t₂ i|)
    (hcontr : ∀ k : Fin N, |S.α k| / (S.a k) ^ (σ : ℝ) < 1)
    (hgap : S.αMax * S.aMax ^ (σ : ℝ) * (S.holderSeminorm σ : ℝ) < C_0 * S.aMin ^ (σ : ℝ)) :
    (∀ i : Fin M,
      ENNReal.ofReal 1 ≤ dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) ∧
      dimH (Set.graphOn (fun t ↦ S.h t i) S.domain) ≤ ENNReal.ofReal (2 - (σ : ℝ)) ∧
      Metric.lowerBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
        ENNReal.ofReal (2 - (σ : ℝ)) ∧
      Metric.upperBoxDim (Set.graphOn (fun t ↦ S.h t i) S.domain) =
        ENNReal.ofReal (2 - (σ : ℝ))) ∧
    ENNReal.ofReal (2 - (σ : ℝ)) ≤ Metric.lowerBoxDim S.graph ∧
    ENNReal.ofReal (2 - (σ : ℝ)) ≤ Metric.upperBoxDim S.graph := by
  have hh_sem : HolderOnWith (S.holderSeminorm σ) σ S.h S.domain :=
    S.holderOnWith_holderSeminorm_of_exists (theorem_BBVL3 S hσ0 hσ1 hq hcontr)
  exact theorem_3_12_of_holderOnWith S hσ0 hσ1 hδ₀ hh_sem hosc hgap

/-! ### Erratum Counterexample for L677 (`|t₁ - t₂|^σ` vs `δ^σ`) -/

/-- **Counterexample to the literal L677 oscillation typo**: if `C_0 * δ ^ σ` in `theorem_3_12` is
replaced by the literal print `C_0 * |t₁ - t₂| ^ σ` from `main.tex` L677, then the identically zero
FIF on `[0, 1]` ($N = 2$, $M = 1$, $\sigma = 1 / 2$) satisfies every hypothesis by taking
$t_2 = t_1$, yet $\overline{\dim}_{\mathrm{B}}(G(h_0)) = 1 \ne 3 / 2 = 2 - \sigma$. -/
theorem theorem_3_12_literal_oscillation_counterexample :
    ∃ (S : FIFSetup 2 1) (C_q σ : ℝ≥0) (C_0 δ₀ : ℝ),
      0 < σ ∧ σ < 1 ∧ 0 < C_q ∧ 0 < C_0 ∧ 0 < δ₀ ∧
      (∀ k : Fin 2, HolderOnWith C_q σ (S.q k) S.domain) ∧
      (∀ k : Fin 2, ∀ i : Fin 1, ∀ t₁ ∈ S.domain, ∀ δ ∈ Ioc 0 δ₀,
        ∃ t₂ ∈ S.domain, |t₁ - t₂| ≤ δ ∧
          C_0 * |t₁ - t₂| ^ (σ : ℝ) ≤ |S.q k t₁ i - S.q k t₂ i|) ∧
      S.αMax / S.aMin ^ (σ : ℝ) < 1 ∧
      S.αMax * S.aMax ^ (σ : ℝ) * (S.holderSeminorm σ : ℝ) < C_0 * S.aMin ^ (σ : ℝ) ∧
      Metric.upperBoxDim (Set.graphOn (fun t ↦ S.h t 0) S.domain) ≠
        ENNReal.ofReal (2 - (σ : ℝ)) := by
  let S : FIFSetup 2 1 :=
    { x := fun i ↦ (i : ℝ) / 2
      y := fun _ ↦ 0
      α := fun _ ↦ 0
      q := fun _ _ ↦ 0
      hx_strict := fun i j hij ↦ by
        have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
        linarith
      hα_contr := isRBVerticallyContractive_iff.mpr fun _ ↦ by norm_num
      hq_cont := fun _ ↦ continuousOn_const
      hq_join := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩ }
  let σ₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hσ0 : 0 < σ₀ := Subtype.mk_lt_mk.mpr (by norm_num)
  have hσ1 : σ₀ < 1 := Subtype.mk_lt_mk.mpr (by norm_num)
  refine ⟨S, 1, σ₀, 1, 1, hσ0, hσ1, zero_lt_one, zero_lt_one, zero_lt_one,
    fun _ _ _ _ _ ↦ by simp [S], ?_, ?_, ?_, ?_⟩
  · intro k i t₁ ht₁ δ hδ
    refine ⟨t₁, ht₁, by simp [hδ.1.le], ?_⟩
    have hpow : (0 : ℝ) ^ (σ₀ : ℝ) = 0 := Real.zero_rpow (NNReal.coe_pos.mpr hσ0).ne'
    simp only [sub_self, abs_zero, hpow, mul_zero, S, PiLp.zero_apply, le_rfl]
  · have hα0 : S.αMax = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp [S]) S.αMax_nonneg
    rw [hα0, zero_div]; exact zero_lt_one
  · have hα0 : S.αMax = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp [S]) S.αMax_nonneg
    rw [hα0, zero_mul, zero_mul, one_mul]
    exact Real.rpow_pos_of_pos S.aMin_pos _
  · have hh0 : EqOn (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) S.h S.domain :=
      (S.eqOn_h_iff continuousOn_const).mpr fun _ _ _ ↦ by simp [S]
    have hcoord0 : Set.graphOn (fun t ↦ S.h t 0) S.domain = Set.graphOn (fun _ ↦ (0 : ℝ))
        (Icc (S.x 0) (S.x (Fin.last 2))) := by
      ext ⟨t, z⟩
      simp only [Set.mem_graphOn, domain_eq]
      exact and_congr_right fun ht ↦ by rw [← hh0 ht]; rfl
    have hdim1 : Metric.upperBoxDim (Set.graphOn (fun t ↦ S.h t 0) S.domain) = 1 := by
      rw [hcoord0]
      exact upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last
        (by simp [BoundedVariationOn, eVariationOn])
    rw [hdim1]
    have hcoe : (σ₀ : ℝ) = 1 / 2 := rfl
    rw [hcoe, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, ← ENNReal.ofReal_one]
    intro heq
    have := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).mp heq
    norm_num at this

end Papers.arxiv_2205_00892
