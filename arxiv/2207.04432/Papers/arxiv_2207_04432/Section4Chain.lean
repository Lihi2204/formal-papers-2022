/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Zhou, Yilan Tan, Limeng Xia, "Simple
   weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$", arXiv:2207.04432,
   https://arxiv.org/abs/2207.04432, DOI: https://doi.org/10.1142/s0219498824502347. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2207_04432.Preliminary
public import Papers.arxiv_2207_04432.Section4Annihilation

import Mathlib.Tactic.Ring

/-!
# Chain Lemmas and Common Cartan Eigenvectors (Section 4)

This module formalizes the Section 4 chain lemmas (`Proof of Main Theorem`) of Zhou, Tan, and
Xia (`arXiv:2207.04432`):

- **Lemma 4.1** (`main.tex:373–375`, `lemma4_1_exists_u`): Existence of $u \in V_{\mu-2}$ with
  $X_0^+ \cdot u = w$.
- **Corollary 4.2** (`main.tex:389–391`, `corollary4_2_coeffs`): Scalar proportionality
  $X_k^+ \cdot u = a_k w$ and $X_0^+ H_m \cdot u = b_m w$.
- **TikZ Chain Diagrams 1 & 2** (`diagram1_chain_relations`, `diagram2_chain_relations`):
  Non-vanishing and chain actions
  $u \in V_{\mu-2} \xrightarrow{X_0^+} w \in V_\mu \xrightarrow{X_0^+} w_1 \in V_{\mu+2}$
  and $v \in V_{\mu+2} \xrightarrow{X_0^-} w \in V_\mu \xrightarrow{X_0^-} w_{-1} \in V_{\mu-2}$.
- **Lemma 4.3** (`main.tex:445–447`, `lemma4_3_xPlus_w`): $X_n^+ \cdot w = c_n w_1$ for all
  $n \in \mathbb{N}$.
- **Proposition 4.4** (`main.tex:471–473`, `proposition4_4_h_w1`): $w_1$ is a common eigenvector for
  all $H_n$ ($n \in \mathbb{N}$).
- **Proposition 4.5** (`proposition4_5_minus_and_h_wm1`): Dual statements
  $X_n^- \cdot w = f_n w_{-1}$ and $H_k \cdot w_{-1} = g_k w_{-1}$.
- **Lemma 4.6 & Proposition 4.7** (`main.tex:582–591`, `lemma4_6_w2`,
  `proposition4_7_common_eigenvector`): Every $w_n$ ($n \in \mathbb{Z}$) is a common eigenvector
  for all $H_k$ ($k \in \mathbb{N}$).
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section Section4Chain

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

private lemma y_smul_c_smul (y : YangianSl2) (c : ℂ) (v : V) :
    y • (c • v) = c • (y • v) := by
  rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

omit [Module YangianSl2 V] [IsScalarTower ℂ YangianSl2 V] in
private lemma two_nsmul_eq_zero_iff (x : V) : (2 : ℕ) • x = 0 ↔ x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℂ 2 x, Nat.cast_ofNat, smul_eq_zero]
  exact or_iff_right two_ne_zero

private lemma h_eig_of_weightSpace_span {μ : ℂ} {w : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (m : ℕ) :
    ∃ c : ℂ, sl2H m • w = c • w := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  have hm : sl2H m • w ∈ Submodule.span ℂ {w} := hws ▸ lemma2_9_h_mem hw_mem m
  rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- **Lemma 4.1**: If $V$ is a simple weight
$\mathrm{Y}(\mathfrak{sl}_{2})$-module that is neither highest weight nor lowest weight and
$V_\mu = \mathrm{span}\{w\}$ ($w \neq 0$), there exists $u \in V_{\mu-2}$ such that
$X_0^+ \cdot u = w$. -/
theorem lemma4_1_exists_u (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) (h_not_lw : ¬ IsLowestWeightModule V)
    {μ : ℂ} {w : V} (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0) :
    ∃ u ∈ sl2WeightSpace V (μ - 2), sl2E 0 • u = w := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  have hxm_ne : sl2F 0 • w ≠ 0 := fun h0 ↦
    exists_xMinus_annihilated_impossible hsimp h_not_lw hw_mem hw_ne
      (h_eig_of_weightSpace_span hws) h0
  have hxm_mem : sl2F 0 • w ∈ sl2WeightSpace V (μ - 2) := lemma2_9_xMinus_mem hw_mem 0
  have hex_u1 : ∃ u₁ ∈ sl2WeightSpace V (μ - 2), sl2E 0 • u₁ ≠ 0 := by
    by_contra! hall
    exact exists_xPlus_annihilated_weightSpace_impossible hsimp h_not_hw hxm_mem hxm_ne hall
  rcases hex_u1 with ⟨u₁, hu₁_mem, hu₁_ne⟩
  have hxp_u1 : sl2E 0 • u₁ ∈ Submodule.span ℂ {w} := by
    rw [← hws]
    have hm := lemma2_9_xPlus_mem hu₁_mem 0
    have heq : μ - 2 + 2 = μ := sub_add_cancel μ 2
    rwa [heq] at hm
  rw [Submodule.mem_span_singleton] at hxp_u1
  rcases hxp_u1 with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hu₁_ne
    rw [← hc, hc0, zero_smul]
  refine ⟨c⁻¹ • u₁, (sl2WeightSpace V (μ - 2)).smul_mem c⁻¹ hu₁_mem, ?_⟩
  rw [y_smul_c_smul, ← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- **Corollary 4.2** (`main.tex:389–391`): Under the hypotheses of Lemma 4.1, for all
$k, m \in \mathbb{N}$ (matching the $\mathbb{N}$-indexed Yangian generators of `main.tex:134`,
where `main.tex:390` prints $\mathbb{Z}$), $X_k^+ \cdot u = a_k w$ and
$X_0^+ H_m \cdot u = b_m w$ for scalars $a_k, b_m \in \mathbb{C}$. -/
theorem corollary4_2_coeffs {μ : ℂ} {w u : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w})
    (hu : u ∈ sl2WeightSpace V (μ - 2)) (k : ℕ) :
    (∃ a : ℂ, sl2E k • u = a • w) ∧ (∃ b : ℂ, sl2E 0 • (sl2H k • u) = b • w) := by
  have heq : μ - 2 + 2 = μ := sub_add_cancel μ 2
  refine ⟨?_, ?_⟩
  · have hm : sl2E k • u ∈ Submodule.span ℂ {w} := by
      rw [← hws]
      have h1 := lemma2_9_xPlus_mem hu k
      rwa [heq] at h1
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  · have hm : sl2E 0 • (sl2H k • u) ∈ Submodule.span ℂ {w} := by
      rw [← hws]
      have h1 := lemma2_9_xPlus_mem (lemma2_9_h_mem hu k) 0
      rwa [heq] at h1
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨b, hb⟩
    exact ⟨b, hb.symm⟩

/-- **TikZ Chain Diagram 1** (`main.tex`, lines 413–440):
$u \in V_{\mu-2} \xrightarrow{X_0^+} w \in V_\mu \xrightarrow{X_0^+} w_1 \in V_{\mu+2}$
with $w_1 = X_0^+ \cdot w = (X_0^+)^2 \cdot u \neq 0$. -/
theorem diagram1_chain_relations (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) {μ : ℂ} {w u : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0)
    (hu_mem : u ∈ sl2WeightSpace V (μ - 2)) (hu_w : sl2E 0 • u = w) :
    let w₁ := sl2E 0 • w
    u ∈ sl2WeightSpace V (μ - 2) ∧ w ∈ sl2WeightSpace V μ ∧
      w₁ ∈ sl2WeightSpace V (μ + 2) ∧ sl2E 0 • u = w ∧ sl2E 0 • w = w₁ ∧
      (sl2E 0 ^ 2) • u = w₁ ∧ w₁ ≠ 0 := by
  intro w₁
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  refine ⟨hu_mem, hw_mem, lemma2_9_xPlus_mem hw_mem 0, hu_w, rfl, ?_, ?_⟩
  · rw [sq, mul_smul, hu_w]
  · intro hw₁0
    exact exists_xPlus_annihilated_impossible hsimp h_not_hw hw_mem hw_ne
      (h_eig_of_weightSpace_span hws) hw₁0

private theorem step_xPlus_seq {u w : V} (hu_w : sl2E 0 • u = w)
    (ha : ∀ k : ℕ, ∃ a : ℂ, sl2E k • u = a • w) :
    ∀ n : ℕ, ∃ c : ℂ, sl2E n • w = c • (sl2E 0 • w) := by
  choose a ha_eq using ha
  have h1 : ∃ c₁ : ℂ, sl2E 1 • w = c₁ • (sl2E 0 • w) := by
    refine ⟨1 + a 1, ?_⟩
    have hs := congr_arg (fun z : YangianSl2 ↦ z • u) (sl2E_succ_comm_sl2E 0 0)
    simp only [sub_smul, add_smul, mul_smul] at hs
    have hbr : sl2E 1 • (sl2E 0 • u) - sl2E 0 • (sl2E 1 • u) =
        sl2E 0 • (sl2E 0 • u) := by
      have h2 : (2 : ℕ) • (sl2E 1 • (sl2E 0 • u) - sl2E 0 • (sl2E 1 • u) -
          sl2E 0 • (sl2E 0 • u)) = 0 := by
        rw [nsmul_sub, sub_eq_zero]
        calc (2 : ℕ) • (sl2E 1 • (sl2E 0 • u) - sl2E 0 • (sl2E 1 • u))
            = sl2E 1 • (sl2E 0 • u) - sl2E 0 • (sl2E 1 • u) -
                (sl2E 0 • (sl2E 1 • u) - sl2E 1 • (sl2E 0 • u)) := by abel
          _ = sl2E 0 • (sl2E 0 • u) + sl2E 0 • (sl2E 0 • u) := hs
          _ = (2 : ℕ) • (sl2E 0 • (sl2E 0 • u)) := by abel
      exact sub_eq_zero.mp ((two_nsmul_eq_zero_iff _).mp h2)
    calc sl2E 1 • w
        = sl2E 1 • (sl2E 0 • u) := by rw [hu_w]
      _ = (sl2E 1 • (sl2E 0 • u) - sl2E 0 • (sl2E 1 • u)) +
            sl2E 0 • (sl2E 1 • u) := by abel
      _ = sl2E 0 • (sl2E 0 • u) + sl2E 0 • (a 1 • w) := by rw [hbr, ha_eq 1]
      _ = sl2E 0 • w + a 1 • (sl2E 0 • w) := by rw [hu_w, y_smul_c_smul]
      _ = (1 + a 1) • (sl2E 0 • w) := by rw [add_smul, one_smul]
  rcases h1 with ⟨c₁, hc₁⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨1, by rw [one_smul]⟩
    | succ k =>
      cases k with
      | zero => exact ⟨c₁, hc₁⟩
      | succ m =>
        obtain ⟨c_m1, hc_m1⟩ := ih (m + 1) (by omega)
        refine ⟨a 1 * c_m1 - a (m + 1) * c₁ + c_m1 + a (m + 1) + a (m + 2), ?_⟩
        have hs := congr_arg (fun z : YangianSl2 ↦ z • u) (sl2E_succ_comm_sl2E (m + 1) 0)
        simp only [sub_smul, add_smul, mul_smul] at hs
        calc sl2E (m + 2) • w
            = sl2E (m + 2) • (sl2E 0 • u) := by rw [hu_w]
          _ = (sl2E (m + 2) • (sl2E 0 • u) - sl2E 0 • (sl2E (m + 2) • u)) +
                sl2E 0 • (sl2E (m + 2) • u) := by abel
          _ = sl2E (m + 1) • (sl2E 1 • u) - sl2E 1 • (sl2E (m + 1) • u) +
                sl2E (m + 1) • (sl2E 0 • u) + sl2E 0 • (sl2E (m + 1) • u) +
                sl2E 0 • (sl2E (m + 2) • u) := by
              rw [sub_eq_iff_eq_add.mp hs]; abel
          _ = sl2E (m + 1) • (a 1 • w) - sl2E 1 • (a (m + 1) • w) +
                sl2E (m + 1) • w + sl2E 0 • (a (m + 1) • w) +
                sl2E 0 • (a (m + 2) • w) := by
              rw [ha_eq 1, ha_eq (m + 1), hu_w, ha_eq (m + 2)]
          _ = a 1 • (sl2E (m + 1) • w) - a (m + 1) • (sl2E 1 • w) +
                sl2E (m + 1) • w + a (m + 1) • (sl2E 0 • w) +
                a (m + 2) • (sl2E 0 • w) := by
              simp only [y_smul_c_smul]
          _ = a 1 • (c_m1 • (sl2E 0 • w)) - a (m + 1) • (c₁ • (sl2E 0 • w)) +
                c_m1 • (sl2E 0 • w) + a (m + 1) • (sl2E 0 • w) +
                a (m + 2) • (sl2E 0 • w) := by rw [hc_m1, hc₁]
          _ = (a 1 * c_m1 - a (m + 1) * c₁ + c_m1 + a (m + 1) + a (m + 2)) •
                (sl2E 0 • w) := by
              simp only [smul_smul, ← add_smul, ← sub_smul]

/-- **Lemma 4.3**: $X_n^+ \cdot w = c_n w_1$ for all $n \in \mathbb{N}$. -/
theorem lemma4_3_xPlus_w {μ : ℂ} {w u : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w})
    (hu : u ∈ sl2WeightSpace V (μ - 2)) (hu_w : sl2E 0 • u = w) (n : ℕ) :
    ∃ c : ℂ, sl2E n • w = c • (sl2E 0 • w) :=
  step_xPlus_seq hu_w (fun k ↦ (corollary4_2_coeffs hws hu k).1) n

private theorem step_h_eig_seq {u w : V} {ν₁ : ℂ}
    (hw₁_mem : sl2E 0 • w ∈ sl2WeightSpace V ν₁) (hu_w : sl2E 0 • u = w)
    (hc : ∀ n : ℕ, ∃ c : ℂ, sl2E n • w = c • (sl2E 0 • w))
    (hr : ∀ k : ℕ, ∃ r : ℂ, sl2H k • w = r • w)
    (ha : ∀ k : ℕ, ∃ a : ℂ, sl2E k • u = a • w)
    (hb : ∀ k : ℕ, ∃ b : ℂ, sl2E 0 • (sl2H k • u) = b • w)
    (he : ∀ k : ℕ, ∃ e : ℂ, sl2E 1 • (sl2H k • u) = e • w) :
    ∀ n : ℕ, ∃ d : ℂ, sl2H n • (sl2E 0 • w) = d • (sl2E 0 • w) := by
  choose c hc_eq using hc
  choose r hr_eq using hr
  choose a ha_eq using ha
  choose b hb_eq using hb
  choose e he_eq using he
  intro n
  induction n with
  | zero =>
    exact ⟨ν₁, (mem_sl2WeightSpace_iff (V := V)).mp hw₁_mem⟩
  | succ k ih =>
    rcases ih with ⟨d_k, hd_k⟩
    refine ⟨c 1 * d_k - r k * c 1 + d_k + r k + a 1 * r k - e k + r k + b k + b (k + 1), ?_⟩
    have hs1 := congr_arg (fun z : YangianSl2 ↦ z • w) (sl2H_succ_comm_sl2E k 0)
    have hs2 := congr_arg (fun z : YangianSl2 ↦ z • u) (sl2H_succ_comm_sl2E k 0)
    simp only [sub_smul, add_smul, mul_smul] at hs1 hs2
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hs1 hs2
    have hstep1 : sl2H (k + 1) • (sl2E 0 • w) =
        sl2E 0 • (sl2H (k + 1) • w) + sl2H k • (sl2E 1 • w) - sl2E 1 • (sl2H k • w) +
          sl2H k • (sl2E 0 • w) + sl2E 0 • (sl2H k • w) := by
      rw [hs1]; abel
    have hstep2 := congr_arg (sl2E 0 • ·) hs2
    simp only [smul_add, smul_sub] at hstep2
    have h_mid : sl2E 0 • (sl2H (k + 1) • w) =
        sl2E 0 • (sl2H k • (a 1 • w)) - sl2E 0 • (e k • w) +
          sl2E 0 • (sl2H k • w) + sl2E 0 • (b k • w) + sl2E 0 • (b (k + 1) • w) := by
      rw [hu_w, ha_eq 1, he_eq k, hb_eq k, hb_eq (k + 1)] at hstep2
      rw [hstep2]; abel
    rw [hstep1, h_mid]
    simp only [y_smul_c_smul, hc_eq 1, hr_eq k, hd_k, smul_smul, ← add_smul, ← sub_smul]
    congr 1; ring

/-- **Proposition 4.4**: $w_1 = X_0^+ \cdot w$ is a common eigenvector for all
$H_n$ ($n \in \mathbb{N}$). -/
theorem proposition4_4_h_w1 {μ : ℂ} {w u : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w})
    (hu : u ∈ sl2WeightSpace V (μ - 2)) (hu_w : sl2E 0 • u = w) (n : ℕ) :
    ∃ d : ℂ, sl2H n • (sl2E 0 • w) = d • (sl2E 0 • w) := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  have hr : ∀ k : ℕ, ∃ r : ℂ, sl2H k • w = r • w := by
    intro k
    have hm : sl2H k • w ∈ Submodule.span ℂ {w} := hws ▸ lemma2_9_h_mem hw_mem k
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨r, hr⟩
    exact ⟨r, hr.symm⟩
  have he : ∀ k : ℕ, ∃ e : ℂ, sl2E 1 • (sl2H k • u) = e • w := by
    intro k
    have hm : sl2E 1 • (sl2H k • u) ∈ Submodule.span ℂ {w} := by
      rw [← hws]
      have h1 := lemma2_9_xPlus_mem (lemma2_9_h_mem hu k) 1
      have heq : μ - 2 + 2 = μ := sub_add_cancel μ 2
      rwa [heq] at h1
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨e, he⟩
    exact ⟨e, he.symm⟩
  exact step_h_eig_seq (lemma2_9_xPlus_mem hw_mem 0) hu_w
    (lemma4_3_xPlus_w hws hu hu_w) (h_eig_of_weightSpace_span hws)
    (fun k ↦ (corollary4_2_coeffs hws hu k).1)
    (fun k ↦ (corollary4_2_coeffs hws hu k).2) he n

/-- Dual existence of $v \in V_{\mu+2}$ with $X_0^- \cdot v = w$ (Section 4, p. 11). -/
theorem dual_exists_v (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) (h_not_lw : ¬ IsLowestWeightModule V)
    {μ : ℂ} {w : V} (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0) :
    ∃ v ∈ sl2WeightSpace V (μ + 2), sl2F 0 • v = w := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  have hxp_ne : sl2E 0 • w ≠ 0 := fun h0 ↦
    exists_xPlus_annihilated_impossible hsimp h_not_hw hw_mem hw_ne
      (h_eig_of_weightSpace_span hws) h0
  have hxp_mem : sl2E 0 • w ∈ sl2WeightSpace V (μ + 2) := lemma2_9_xPlus_mem hw_mem 0
  have hex_v1 : ∃ v₁ ∈ sl2WeightSpace V (μ + 2), sl2F 0 • v₁ ≠ 0 := by
    by_contra! hall
    exact exists_xMinus_annihilated_weightSpace_impossible hsimp h_not_lw hxp_mem hxp_ne hall
  rcases hex_v1 with ⟨v₁, hv₁_mem, hv₁_ne⟩
  have hxm_v1 : sl2F 0 • v₁ ∈ Submodule.span ℂ {w} := by
    rw [← hws]
    have hm := lemma2_9_xMinus_mem hv₁_mem 0
    have heq : μ + 2 - 2 = μ := add_sub_cancel_right μ 2
    rwa [heq] at hm
  rw [Submodule.mem_span_singleton] at hxm_v1
  rcases hxm_v1 with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hv₁_ne
    rw [← hc, hc0, zero_smul]
  refine ⟨c⁻¹ • v₁, (sl2WeightSpace V (μ + 2)).smul_mem c⁻¹ hv₁_mem, ?_⟩
  rw [y_smul_c_smul, ← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- **TikZ Chain Diagram 2** (`main.tex`, lines 542–568):
$w_{-1} \in V_{\mu-2} \xleftarrow{X_0^-} w \in V_\mu \xleftarrow{X_0^-} v \in V_{\mu+2}$
with $w_{-1} = X_0^- \cdot w = (X_0^-)^2 \cdot v \neq 0$. -/
theorem diagram2_chain_relations (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_lw : ¬ IsLowestWeightModule V) {μ : ℂ} {w v : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0)
    (hv_mem : v ∈ sl2WeightSpace V (μ + 2)) (hv_w : sl2F 0 • v = w) :
    let w_m1 := sl2F 0 • w
    w_m1 ∈ sl2WeightSpace V (μ - 2) ∧ w ∈ sl2WeightSpace V μ ∧
      v ∈ sl2WeightSpace V (μ + 2) ∧ sl2F 0 • v = w ∧ sl2F 0 • w = w_m1 ∧
      (sl2F 0 ^ 2) • v = w_m1 ∧ w_m1 ≠ 0 := by
  intro w_m1
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  refine ⟨lemma2_9_xMinus_mem hw_mem 0, hw_mem, hv_mem, hv_w, rfl, ?_, ?_⟩
  · rw [sq, mul_smul, hv_w]
  · intro hw_m1_0
    exact exists_xMinus_annihilated_impossible hsimp h_not_lw hw_mem hw_ne
      (h_eig_of_weightSpace_span hws) hw_m1_0

private theorem step_xMinus_seq {v w : V} (hv_w : sl2F 0 • v = w)
    (hf : ∀ k : ℕ, ∃ f : ℂ, sl2F k • v = f • w) :
    ∀ n : ℕ, ∃ c : ℂ, sl2F n • w = c • (sl2F 0 • w) := by
  choose f hf_eq using hf
  have h1 : ∃ c₁ : ℂ, sl2F 1 • w = c₁ • (sl2F 0 • w) := by
    refine ⟨f 1 - 1, ?_⟩
    have hs := congr_arg (fun z : YangianSl2 ↦ z • v) (sl2F_succ_comm_sl2F 0 0)
    simp only [sub_smul, add_smul, neg_smul, mul_smul] at hs
    have hbr : sl2F 1 • (sl2F 0 • v) - sl2F 0 • (sl2F 1 • v) =
        -(sl2F 0 • (sl2F 0 • v)) := by
      have h2 : (2 : ℕ) • (sl2F 1 • (sl2F 0 • v) - sl2F 0 • (sl2F 1 • v) -
          -(sl2F 0 • (sl2F 0 • v))) = 0 := by
        rw [nsmul_sub, sub_eq_zero]
        calc (2 : ℕ) • (sl2F 1 • (sl2F 0 • v) - sl2F 0 • (sl2F 1 • v))
            = sl2F 1 • (sl2F 0 • v) - sl2F 0 • (sl2F 1 • v) -
                (sl2F 0 • (sl2F 1 • v) - sl2F 1 • (sl2F 0 • v)) := by abel
          _ = -(sl2F 0 • (sl2F 0 • v) + sl2F 0 • (sl2F 0 • v)) := hs
          _ = (2 : ℕ) • (-(sl2F 0 • (sl2F 0 • v))) := by abel
      exact sub_eq_zero.mp ((two_nsmul_eq_zero_iff _).mp h2)
    calc sl2F 1 • w
        = sl2F 1 • (sl2F 0 • v) := by rw [hv_w]
      _ = (sl2F 1 • (sl2F 0 • v) - sl2F 0 • (sl2F 1 • v)) +
            sl2F 0 • (sl2F 1 • v) := by abel
      _ = -(sl2F 0 • (sl2F 0 • v)) + sl2F 0 • (f 1 • w) := by rw [hbr, hf_eq 1]
      _ = -(sl2F 0 • w) + f 1 • (sl2F 0 • w) := by rw [hv_w, y_smul_c_smul]
      _ = (f 1 - 1) • (sl2F 0 • w) := by rw [sub_smul, one_smul]; abel
  rcases h1 with ⟨c₁, hc₁⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨1, by rw [one_smul]⟩
    | succ k =>
      cases k with
      | zero => exact ⟨c₁, hc₁⟩
      | succ m =>
        obtain ⟨c_m1, hc_m1⟩ := ih (m + 1) (by omega)
        refine ⟨f 1 * c_m1 - f (m + 1) * c₁ - c_m1 - f (m + 1) + f (m + 2), ?_⟩
        have hs := congr_arg (fun z : YangianSl2 ↦ z • v) (sl2F_succ_comm_sl2F (m + 1) 0)
        simp only [sub_smul, add_smul, neg_smul, mul_smul] at hs
        calc sl2F (m + 2) • w
            = sl2F (m + 2) • (sl2F 0 • v) := by rw [hv_w]
          _ = (sl2F (m + 2) • (sl2F 0 • v) - sl2F 0 • (sl2F (m + 2) • v)) +
                sl2F 0 • (sl2F (m + 2) • v) := by abel
          _ = sl2F (m + 1) • (sl2F 1 • v) - sl2F 1 • (sl2F (m + 1) • v) -
                sl2F (m + 1) • (sl2F 0 • v) - sl2F 0 • (sl2F (m + 1) • v) +
                sl2F 0 • (sl2F (m + 2) • v) := by
              rw [sub_eq_iff_eq_add.mp hs]; abel
          _ = sl2F (m + 1) • (f 1 • w) - sl2F 1 • (f (m + 1) • w) -
                sl2F (m + 1) • w - sl2F 0 • (f (m + 1) • w) +
                sl2F 0 • (f (m + 2) • w) := by
              rw [hf_eq 1, hf_eq (m + 1), hv_w, hf_eq (m + 2)]
          _ = f 1 • (sl2F (m + 1) • w) - f (m + 1) • (sl2F 1 • w) -
                sl2F (m + 1) • w - f (m + 1) • (sl2F 0 • w) +
                f (m + 2) • (sl2F 0 • w) := by
              simp only [y_smul_c_smul]
          _ = f 1 • (c_m1 • (sl2F 0 • w)) - f (m + 1) • (c₁ • (sl2F 0 • w)) -
                c_m1 • (sl2F 0 • w) - f (m + 1) • (sl2F 0 • w) +
                f (m + 2) • (sl2F 0 • w) := by rw [hc_m1, hc₁]
          _ = (f 1 * c_m1 - f (m + 1) * c₁ - c_m1 - f (m + 1) + f (m + 2)) •
                (sl2F 0 • w) := by
              simp only [smul_smul, ← add_smul, ← sub_smul]

private theorem step_h_eig_seq_minus {v w : V} {ν_m1 : ℂ}
    (hwm1_mem : sl2F 0 • w ∈ sl2WeightSpace V ν_m1) (hv_w : sl2F 0 • v = w)
    (hc : ∀ n : ℕ, ∃ c : ℂ, sl2F n • w = c • (sl2F 0 • w))
    (hr : ∀ k : ℕ, ∃ r : ℂ, sl2H k • w = r • w)
    (hf : ∀ k : ℕ, ∃ f : ℂ, sl2F k • v = f • w)
    (hg : ∀ k : ℕ, ∃ g : ℂ, sl2F 0 • (sl2H k • v) = g • w)
    (he : ∀ k : ℕ, ∃ e : ℂ, sl2F 1 • (sl2H k • v) = e • w) :
    ∀ n : ℕ, ∃ d : ℂ, sl2H n • (sl2F 0 • w) = d • (sl2F 0 • w) := by
  choose c hc_eq using hc
  choose r hr_eq using hr
  choose f hf_eq using hf
  choose g hg_eq using hg
  choose e he_eq using he
  intro n
  induction n with
  | zero =>
    exact ⟨ν_m1, (mem_sl2WeightSpace_iff (V := V)).mp hwm1_mem⟩
  | succ k ih =>
    rcases ih with ⟨d_k, hd_k⟩
    refine ⟨c 1 * d_k - r k * c 1 - d_k - r k + f 1 * r k - e k - r k - g k + g (k + 1), ?_⟩
    have hs1 := congr_arg (fun z : YangianSl2 ↦ z • w) (sl2H_succ_comm_sl2F k 0)
    have hs2 := congr_arg (fun z : YangianSl2 ↦ z • v) (sl2H_succ_comm_sl2F k 0)
    simp only [sub_smul, add_smul, neg_smul, mul_smul] at hs1 hs2
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hs1 hs2
    have hstep1 : sl2H (k + 1) • (sl2F 0 • w) =
        sl2F 0 • (sl2H (k + 1) • w) + sl2H k • (sl2F 1 • w) - sl2F 1 • (sl2H k • w) -
          sl2H k • (sl2F 0 • w) - sl2F 0 • (sl2H k • w) := by
      rw [hs1]; abel
    have hstep2 := congr_arg (sl2F 0 • ·) hs2
    simp only [smul_add, smul_sub, smul_neg] at hstep2
    have h_mid : sl2F 0 • (sl2H (k + 1) • w) =
        sl2F 0 • (sl2H k • (f 1 • w)) - sl2F 0 • (e k • w) -
          sl2F 0 • (sl2H k • w) - sl2F 0 • (g k • w) + sl2F 0 • (g (k + 1) • w) := by
      rw [hv_w, hf_eq 1, he_eq k, hg_eq k, hg_eq (k + 1)] at hstep2
      rw [hstep2]; abel
    rw [hstep1, h_mid]
    simp only [y_smul_c_smul, hc_eq 1, hr_eq k, hd_k, smul_smul, ← add_smul, ← sub_smul]
    congr 1; ring

/-- **Proposition 4.5** (`main.tex`, lines 572–577):
(1) $X_n^- \cdot w = f_n w_{-1}$ for all $n \in \mathbb{N}$;
(2) $w_{-1} = X_0^- \cdot w$ is a common eigenvector for all $H_k$ ($k \in \mathbb{N}$). -/
theorem proposition4_5_minus_and_h_wm1 {μ : ℂ} {w v : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w})
    (hv : v ∈ sl2WeightSpace V (μ + 2)) (hv_w : sl2F 0 • v = w) :
    (∀ n : ℕ, ∃ f : ℂ, sl2F n • w = f • (sl2F 0 • w)) ∧
    (∀ k : ℕ, ∃ g : ℂ, sl2H k • (sl2F 0 • w) = g • (sl2F 0 • w)) := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  have heq : μ + 2 - 2 = μ := add_sub_cancel_right μ 2
  have hf : ∀ k : ℕ, ∃ f : ℂ, sl2F k • v = f • w := by
    intro k
    have hm : sl2F k • v ∈ Submodule.span ℂ {w} := by
      rw [← hws]; have h1 := lemma2_9_xMinus_mem hv k; rwa [heq] at h1
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨f, hf⟩
    exact ⟨f, hf.symm⟩
  have hg : ∀ k : ℕ, ∃ g : ℂ, sl2F 0 • (sl2H k • v) = g • w := by
    intro k
    have hm : sl2F 0 • (sl2H k • v) ∈ Submodule.span ℂ {w} := by
      rw [← hws]; have h1 := lemma2_9_xMinus_mem (lemma2_9_h_mem hv k) 0; rwa [heq] at h1
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨g, hg⟩
    exact ⟨g, hg.symm⟩
  have he : ∀ k : ℕ, ∃ e : ℂ, sl2F 1 • (sl2H k • v) = e • w := by
    intro k
    have hm : sl2F 1 • (sl2H k • v) ∈ Submodule.span ℂ {w} := by
      rw [← hws]; have h1 := lemma2_9_xMinus_mem (lemma2_9_h_mem hv k) 1; rwa [heq] at h1
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨e, he⟩
    exact ⟨e, he.symm⟩
  have h1 := step_xMinus_seq hv_w hf
  exact ⟨h1, step_h_eig_seq_minus (lemma2_9_xMinus_mem hw_mem 0) hv_w h1
    (h_eig_of_weightSpace_span hws) hf hg he⟩

/-- The chain of weight vectors $w_n$ ($n \in \mathbb{Z}$) defined by
$w_n = (X_0^+)^n \cdot w$ for $n \ge 0$ and $w_{-n} = (X_0^-)^n \cdot w$ for $n > 0$
(Section 4, line 579). -/
def chainVec (w : V) : ℤ → V
  | Int.ofNat n => (sl2E 0 ^ n) • w
  | Int.negSucc n => (sl2F 0 ^ (n + 1)) • w

omit [Module ℂ V] [IsScalarTower ℂ YangianSl2 V] in
@[simp]
theorem chainVec_zero (w : V) : chainVec w 0 = w := by
  change (sl2E 0 ^ 0) • w = w
  rw [pow_zero, one_smul]

omit [Module ℂ V] [IsScalarTower ℂ YangianSl2 V] in
@[simp]
theorem chainVec_one (w : V) : chainVec w 1 = sl2E 0 • w := by
  change (sl2E 0 ^ 1) • w = sl2E 0 • w
  rw [pow_one]

omit [Module ℂ V] [IsScalarTower ℂ YangianSl2 V] in
@[simp]
theorem chainVec_neg_one (w : V) : chainVec w (-1) = sl2F 0 • w := by
  change (sl2F 0 ^ 1) • w = sl2F 0 • w
  rw [pow_one]

omit [Module ℂ V] [IsScalarTower ℂ YangianSl2 V] in
theorem chainVec_ofNat_succ (w : V) (n : ℕ) :
    chainVec w ((n + 1 : ℕ) : ℤ) = sl2E 0 • chainVec w (n : ℤ) := by
  change (sl2E 0 ^ (n + 1)) • w = sl2E 0 • ((sl2E 0 ^ n) • w)
  rw [pow_succ', mul_smul]

omit [Module ℂ V] [IsScalarTower ℂ YangianSl2 V] in
theorem chainVec_negSucc_succ (w : V) (n : ℕ) :
    chainVec w (Int.negSucc (n + 1)) = sl2F 0 • chainVec w (Int.negSucc n) := by
  change (sl2F 0 ^ (n + 2)) • w = sl2F 0 • ((sl2F 0 ^ (n + 1)) • w)
  rw [pow_succ', mul_smul]

theorem chainVec_mem_weightSpace {μ : ℂ} {w : V} (hw : w ∈ sl2WeightSpace V μ) (n : ℤ) :
    chainVec w n ∈ sl2WeightSpace V (μ + 2 * (n : ℂ)) := by
  cases n with
  | ofNat n =>
    change (sl2E 0 ^ n) • w ∈ sl2WeightSpace V (μ + 2 * (n : ℂ))
    induction n with
    | zero => simpa using hw
    | succ n ihn =>
      rw [pow_succ', mul_smul]
      have hm := lemma2_9_xPlus_mem ihn 0
      have heq : μ + 2 * (n : ℂ) + 2 = μ + 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rwa [heq] at hm
  | negSucc n =>
    change (sl2F 0 ^ (n + 1)) • w ∈ sl2WeightSpace V (μ + 2 * (Int.negSucc n : ℂ))
    have hpow : ∀ m : ℕ, (sl2F 0 ^ m) • w ∈ sl2WeightSpace V (μ - 2 * (m : ℂ)) := by
      intro m
      induction m with
      | zero => simpa using hw
      | succ m ihm =>
        rw [pow_succ', mul_smul]
        have hm := lemma2_9_xMinus_mem ihm 0
        have heq : μ - 2 * (m : ℂ) - 2 = μ - 2 * ((m + 1 : ℕ) : ℂ) := by push_cast; ring
        rwa [heq] at hm
    have hm := hpow (n + 1)
    have heq : μ - 2 * ((n + 1 : ℕ) : ℂ) = μ + 2 * (Int.negSucc n : ℂ) := by
      simp [Int.negSucc_eq]; ring
    rwa [heq] at hm

private lemma comm_h_xPlus_chain {u w : V}
    (hr_w : ∀ m : ℕ, ∃ r : ℂ, sl2H m • w = r • w)
    (ha : ∀ m : ℕ, ∃ a : ℂ, sl2E m • u = a • w) :
    ∀ (k j : ℕ), ∃ c : ℂ, sl2E j • (sl2H k • u) = c • w := by
  choose r hr_eq using hr_w
  choose a ha_eq using ha
  intro k
  induction k with
  | zero =>
    intro j
    refine ⟨a j * (r 0 - 2), ?_⟩
    have hc := congr_arg (fun z : YangianSl2 ↦ z • u) (sl2H_zero_comm_sl2E j)
    simp only [sub_smul, mul_smul, smul_assoc] at hc
    have heq : sl2E j • (sl2H 0 • u) =
        sl2H 0 • (sl2E j • u) - (2 : ℂ) • (sl2E j • u) := by
      rw [sub_eq_iff_eq_add] at hc
      rw [hc, add_sub_cancel_left]
    rw [heq, ha_eq j, y_smul_c_smul, hr_eq 0]
    simp only [smul_smul, ← sub_smul]
    congr 1; ring
  | succ k ihk =>
    intro j
    obtain ⟨c1, hc1⟩ := ihk (j + 1)
    obtain ⟨c2, hc2⟩ := ihk j
    refine ⟨a j * r (k + 1) - a (j + 1) * r k + c1 - a j * r k - c2, ?_⟩
    have hc := congr_arg (fun z : YangianSl2 ↦ z • u) (sl2H_succ_comm_sl2E k j)
    simp only [sub_smul, add_smul, mul_smul] at hc
    rw [sub_eq_iff_eq_add] at hc
    have heq : sl2E j • (sl2H (k + 1) • u) =
        sl2H (k + 1) • (sl2E j • u) - sl2H k • (sl2E (j + 1) • u) +
          sl2E (j + 1) • (sl2H k • u) - sl2H k • (sl2E j • u) - sl2E j • (sl2H k • u) := by
      conv_lhs =>
        rw [← sub_sub_self (sl2H (k + 1) • (sl2E j • u)) (sl2E j • (sl2H (k + 1) • u)), hc]
      abel
    rw [heq, ha_eq j, ha_eq (j + 1), y_smul_c_smul, y_smul_c_smul, y_smul_c_smul,
      hr_eq (k + 1), hr_eq k, hc1, hc2]
    simp only [smul_smul, ← sub_smul, ← add_smul]

private lemma comm_h_xMinus_chain {v w : V}
    (hr_w : ∀ m : ℕ, ∃ r : ℂ, sl2H m • w = r • w)
    (hf : ∀ m : ℕ, ∃ f : ℂ, sl2F m • v = f • w) :
    ∀ (k j : ℕ), ∃ c : ℂ, sl2F j • (sl2H k • v) = c • w := by
  choose r hr_eq using hr_w
  choose f hf_eq using hf
  intro k
  induction k with
  | zero =>
    intro j
    refine ⟨f j * (r 0 + 2), ?_⟩
    have hc := congr_arg (fun z : YangianSl2 ↦ z • v) (sl2H_zero_comm_sl2F j)
    simp only [sub_smul, neg_smul, mul_smul, smul_assoc] at hc
    have heq : sl2F j • (sl2H 0 • v) =
        sl2H 0 • (sl2F j • v) + (2 : ℂ) • (sl2F j • v) := by
      rw [sub_eq_iff_eq_add] at hc
      rw [hc]; abel
    rw [heq, hf_eq j, y_smul_c_smul, hr_eq 0]
    simp only [smul_smul, ← add_smul]
    congr 1; ring
  | succ k ihk =>
    intro j
    obtain ⟨c1, hc1⟩ := ihk (j + 1)
    obtain ⟨c2, hc2⟩ := ihk j
    refine ⟨f j * r (k + 1) - f (j + 1) * r k + c1 + f j * r k + c2, ?_⟩
    have hc := congr_arg (fun z : YangianSl2 ↦ z • v) (sl2H_succ_comm_sl2F k j)
    simp only [sub_smul, add_smul, neg_smul, mul_smul] at hc
    rw [sub_eq_iff_eq_add] at hc
    have heq : sl2F j • (sl2H (k + 1) • v) =
        sl2H (k + 1) • (sl2F j • v) - sl2H k • (sl2F (j + 1) • v) +
          sl2F (j + 1) • (sl2H k • v) + sl2H k • (sl2F j • v) + sl2F j • (sl2H k • v) := by
      conv_lhs =>
        rw [← sub_sub_self (sl2H (k + 1) • (sl2F j • v)) (sl2F j • (sl2H (k + 1) • v)), hc]
      abel
    rw [heq, hf_eq j, hf_eq (j + 1), y_smul_c_smul, y_smul_c_smul, y_smul_c_smul,
      hr_eq (k + 1), hr_eq k, hc1, hc2]
    simp only [smul_smul, ← sub_smul, ← add_smul]

private theorem chain_nat_prop {μ : ℂ} {w u : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hu : u ∈ sl2WeightSpace V (μ - 2))
    (hu_w : sl2E 0 • u = w) (n : ℕ) :
    (∀ k : ℕ, ∃ c : ℂ, sl2E k • chainVec w (n : ℤ) = c • chainVec w ((n + 1 : ℕ) : ℤ)) ∧
    (∀ k : ℕ, ∃ d : ℂ, sl2H k • chainVec w (n : ℤ) = d • chainVec w (n : ℤ)) := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [Nat.cast_zero, chainVec_zero, zero_add, Nat.cast_one, chainVec_one]
        exact lemma4_3_xPlus_w hws hu hu_w k
      · rw [Nat.cast_zero, chainVec_zero]
        have hm : sl2H k • w ∈ Submodule.span ℂ {w} := hws ▸ lemma2_9_h_mem hw_mem k
        rw [Submodule.mem_span_singleton] at hm
        rcases hm with ⟨d, hd⟩
        exact ⟨d, hd.symm⟩
    | succ k =>
      cases k with
      | zero =>
        have hstep0 : sl2E 0 • chainVec w (0 : ℤ) = chainVec w ((0 + 1 : ℕ) : ℤ) :=
          (chainVec_ofNat_succ w 0).symm
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hx := step_xPlus_seq hstep0 (ih 0 (by omega)).1 j
          rwa [← chainVec_ofNat_succ] at hx
        · rw [chainVec_ofNat_succ, Nat.cast_zero, chainVec_zero]
          exact proposition4_4_h_w1 hws hu hu_w j
      | succ m =>
        have hstep_m : sl2E 0 • chainVec w (m : ℤ) = chainVec w ((m + 1 : ℕ) : ℤ) :=
          (chainVec_ofNat_succ w m).symm
        have hstep_m1 : sl2E 0 • chainVec w ((m + 1 : ℕ) : ℤ) =
            chainVec w ((m + 2 : ℕ) : ℤ) :=
          (chainVec_ofNat_succ w (m + 1)).symm
        have ihm := ih m (by omega)
        have ihm1 := ih (m + 1) (by omega)
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hx := step_xPlus_seq hstep_m1 ihm1.1 j
          rwa [← chainVec_ofNat_succ] at hx
        · rw [chainVec_ofNat_succ]
          exact step_h_eig_seq
            (hstep_m1.symm ▸ chainVec_mem_weightSpace hw_mem ((m + 2 : ℕ) : ℤ))
            hstep_m (step_xPlus_seq hstep_m ihm.1) ihm1.2 ihm.1
            (fun l ↦ comm_h_xPlus_chain ihm1.2 ihm.1 l 0)
            (fun l ↦ comm_h_xPlus_chain ihm1.2 ihm.1 l 1) j

private theorem chain_negSucc_prop {μ : ℂ} {w v : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hv : v ∈ sl2WeightSpace V (μ + 2))
    (hv_w : sl2F 0 • v = w) (m : ℕ) :
    (∀ k : ℕ, ∃ f : ℂ, sl2F k • chainVec w (Int.negSucc m) =
        f • chainVec w (Int.negSucc (m + 1))) ∧
    (∀ k : ℕ, ∃ g : ℂ,
      sl2H k • chainVec w (Int.negSucc m) = g • chainVec w (Int.negSucc m)) := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have hp := proposition4_5_minus_and_h_wm1 hws hv hv_w
      have hneg1 : chainVec w (Int.negSucc 0) = sl2F 0 • w := by
        rw [show Int.negSucc 0 = (-1 : ℤ) from rfl, chainVec_neg_one]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [hneg1, chainVec_negSucc_succ, hneg1]
        exact step_xMinus_seq rfl hp.1 k
      · rw [hneg1]
        exact hp.2 k
    | succ k =>
      cases k with
      | zero =>
        have hstep0 : sl2F 0 • chainVec w (Int.negSucc 0) = chainVec w (Int.negSucc 1) :=
          (chainVec_negSucc_succ w 0).symm
        have hneg1 : chainVec w (Int.negSucc 0) = sl2F 0 • w := by
          rw [show Int.negSucc 0 = (-1 : ℤ) from rfl, chainVec_neg_one]
        have hp := proposition4_5_minus_and_h_wm1 hws hv hv_w
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hx := step_xMinus_seq hstep0 (ih 0 (by omega)).1 j
          rwa [← chainVec_negSucc_succ] at hx
        · rw [chainVec_negSucc_succ, hneg1]
          have hw2_mem : sl2F 0 • (sl2F 0 • w) ∈
              sl2WeightSpace V (μ + 2 * (Int.negSucc 1 : ℂ)) := by
            have hm := chainVec_mem_weightSpace hw_mem (Int.negSucc 1)
            rwa [← hstep0, hneg1] at hm
          exact step_h_eig_seq_minus hw2_mem rfl (step_xMinus_seq rfl hp.1) hp.2 hp.1
            (fun l ↦ comm_h_xMinus_chain hp.2 hp.1 l 0)
            (fun l ↦ comm_h_xMinus_chain hp.2 hp.1 l 1) j
      | succ r =>
        have hstep_r : sl2F 0 • chainVec w (Int.negSucc r) =
            chainVec w (Int.negSucc (r + 1)) :=
          (chainVec_negSucc_succ w r).symm
        have hstep_r1 : sl2F 0 • chainVec w (Int.negSucc (r + 1)) =
            chainVec w (Int.negSucc (r + 2)) :=
          (chainVec_negSucc_succ w (r + 1)).symm
        have ihr := ih r (by omega)
        have ihr1 := ih (r + 1) (by omega)
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hx := step_xMinus_seq hstep_r1 ihr1.1 j
          rwa [← chainVec_negSucc_succ] at hx
        · rw [chainVec_negSucc_succ]
          exact step_h_eig_seq_minus
            (hstep_r1.symm ▸ chainVec_mem_weightSpace hw_mem (Int.negSucc (r + 2)))
            hstep_r (step_xMinus_seq hstep_r ihr.1) ihr1.2 ihr.1
            (fun l ↦ comm_h_xMinus_chain ihr1.2 ihr.1 l 0)
            (fun l ↦ comm_h_xMinus_chain ihr1.2 ihr.1 l 1) j

/-- **Lemma 4.6** (`main.tex`, lines 582–587):
(1) $X_n^+ \cdot w_1 = e_n w_2$ for all $n \in \mathbb{N}$;
(2) $w_2$ is a common eigenvector for all $H_k$ ($k \in \mathbb{N}$). -/
theorem lemma4_6_w2 {μ : ℂ} {w u : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w})
    (hu : u ∈ sl2WeightSpace V (μ - 2)) (hu_w : sl2E 0 • u = w) :
    (∀ n : ℕ, ∃ e : ℂ, sl2E n • chainVec w 1 = e • chainVec w 2) ∧
    (∀ k : ℕ, ∃ d : ℂ, sl2H k • chainVec w 2 = d • chainVec w 2) :=
  ⟨(chain_nat_prop hws hu hu_w 1).1, (chain_nat_prop hws hu hu_w 2).2⟩

/-- **Proposition 4.7** (`main.tex:589–591`):
Every $w_n$ ($n \in \mathbb{Z}$) is a common eigenvector for all $H_k$ ($k \in \mathbb{N}$). -/
theorem proposition4_7_common_eigenvector {μ : ℂ} {w u v : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w})
    (hu : u ∈ sl2WeightSpace V (μ - 2)) (hu_w : sl2E 0 • u = w)
    (hv : v ∈ sl2WeightSpace V (μ + 2)) (hv_w : sl2F 0 • v = w)
    (n : ℤ) (k : ℕ) :
    ∃ d : ℂ, sl2H k • chainVec w n = d • chainVec w n := by
  cases n with
  | ofNat n => exact (chain_nat_prop hws hu hu_w n).2 k
  | negSucc m => exact (chain_negSucc_prop hws hv hv_w m).2 k

theorem chainVec_ne_zero (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) (h_not_lw : ¬ IsLowestWeightModule V)
    {μ : ℂ} {w : V} (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0)
    (n : ℤ) : chainVec w n ≠ 0 := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  obtain ⟨u, hu_mem, hu_w⟩ := lemma4_1_exists_u hsimp h_not_hw h_not_lw hws hw_ne
  obtain ⟨v, hv_mem, hv_w⟩ := dual_exists_v hsimp h_not_hw h_not_lw hws hw_ne
  have heig : ∀ m : ℤ, ∀ k : ℕ, ∃ d : ℂ, sl2H k • chainVec w m = d • chainVec w m :=
    fun m k ↦ proposition4_7_common_eigenvector hws hu_mem hu_w hv_mem hv_w m k
  cases n with
  | ofNat n =>
    induction n with
    | zero => simpa using hw_ne
    | succ n ihn =>
      change chainVec w ((n + 1 : ℕ) : ℤ) ≠ 0
      rw [chainVec_ofNat_succ]
      intro h0
      exact exists_xPlus_annihilated_impossible hsimp h_not_hw
        (chainVec_mem_weightSpace hw_mem (n : ℤ)) ihn (heig (n : ℤ)) h0
  | negSucc n =>
    induction n with
    | zero =>
      rw [show Int.negSucc 0 = (-1 : ℤ) from rfl, chainVec_neg_one]
      intro h0
      exact exists_xMinus_annihilated_impossible hsimp h_not_lw hw_mem hw_ne
        (fun k ↦ by simpa [chainVec_zero] using heig 0 k) h0
    | succ n ihn =>
      rw [chainVec_negSucc_succ]
      intro h0
      exact exists_xMinus_annihilated_impossible hsimp h_not_lw
        (chainVec_mem_weightSpace hw_mem (Int.negSucc n)) ihn (heig (Int.negSucc n)) h0

end Section4Chain

end Papers.arxiv_2207_04432
