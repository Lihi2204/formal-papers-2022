module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua
   Geng, Syed A. Jafar, "The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$
   User Interference Networks Is $\Theta(\sqrt{K})$", arXiv:2205.02216 (v1),
   https://arxiv.org/abs/2205.02216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02216.KeyLemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Extremal GDoF Gain for Small Interference Networks ($K = 2, 3, 4, 5, 6$)

This module establishes the exact extremal sum-GDoF gain $\mu_K$ of optimal power control over
binary power control for interference networks with $K = 2, 3, 4, 5, 6$ users:
$$\mu_2 = 1, \qquad \mu_3 = \frac{3}{2}, \qquad \mu_4 = 2, \qquad \mu_5 = \frac{9}{4}, \qquad
\mu_6 = \frac{41}{16}.$$
For each $K$, the converse bound on strictly active topologies $\mathcal{A}_K^+$ is obtained by
combining ordered-subset binary power-control lower bounds $B_{[\beta_1, \dots, \beta_L]}$ on a
canonical ordered optimal power allocation, and lifted to $\mathcal{A}_K$ via the recursive bound
$\mu_K \le \max\{\mu_{K-1}, \mu_K^+\}$. For $K = 3, 4, 5, 6$, matching achievability is proved by
constructing the explicit extremal topologies $\boldsymbol{\alpha}_3, \boldsymbol{\alpha}_4,
\boldsymbol{\alpha}_5, \boldsymbol{\alpha}_6$ and computing their exact optimal and binary
power-control sum GDoF values.

## Main declarations

* `Papers.arxiv_2205_02216.bpcSumGdof_ge_pair_bound`,
  `Papers.arxiv_2205_02216.bpcSumGdof_ge_triple_bound`,
  `Papers.arxiv_2205_02216.bpcSumGdof_ge_quad_bound`,
  `Papers.arxiv_2205_02216.bpcSumGdof_ge_quint_bound`: specializations of
  $B_{[\beta_1, \dots, \beta_L]}$ to subsets of size $L = 2, 3, 4, 5$.
* `Papers.arxiv_2205_02216.extremalGdofGain_two`,
  `Papers.arxiv_2205_02216.opcSumGdof_eq_bpcSumGdof_two`: $\mu_2 = 1$ and equality of optimal
  and binary sum GDoF across all $2$-user topologies.
* `Papers.arxiv_2205_02216.extremalTopology3`,
  `Papers.arxiv_2205_02216.opcSumGdof_extremalTopology3`,
  `Papers.arxiv_2205_02216.bpcSumGdof_extremalTopology3`,
  `Papers.arxiv_2205_02216.extremalGdofGain_three`: $3$-user extremal topology achieving
  $D_{\Sigma, o} = 3$, $D_{\Sigma, b} = 2$, and $\mu_3 = 3 / 2$.
* `Papers.arxiv_2205_02216.extremalTopology4`,
  `Papers.arxiv_2205_02216.opcSumGdof_extremalTopology4`,
  `Papers.arxiv_2205_02216.bpcSumGdof_extremalTopology4`,
  `Papers.arxiv_2205_02216.extremalGdofGain_four`: $4$-user extremal topology achieving
  $D_{\Sigma, o} = 4$, $D_{\Sigma, b} = 2$, and $\mu_4 = 2$.
* `Papers.arxiv_2205_02216.extremalTopology5`,
  `Papers.arxiv_2205_02216.opcSumGdof_extremalTopology5`,
  `Papers.arxiv_2205_02216.bpcSumGdof_extremalTopology5`,
  `Papers.arxiv_2205_02216.extremalGdofGain_five`: $5$-user extremal topology achieving
  $D_{\Sigma, o} = 9$, $D_{\Sigma, b} = 4$, and $\mu_5 = 9 / 4$.
* `Papers.arxiv_2205_02216.extremalTopology6`,
  `Papers.arxiv_2205_02216.opcSumGdof_extremalTopology6`,
  `Papers.arxiv_2205_02216.bpcSumGdof_extremalTopology6`,
  `Papers.arxiv_2205_02216.extremalGdofGain_six`: $6$-user extremal topology achieving
  $D_{\Sigma, o} = 41$, $D_{\Sigma, b} = 16$, and $\mu_6 = 41 / 16$.
* `Papers.arxiv_2205_02216.extremalGdofGain_small_networks`,
  `Papers.arxiv_2205_02216.extremalGdofGain_relative_increases`: bundled exact values for
  $K = 2, \dots, 6$ and non-monotonicity of successive relative increases.

## Source correspondence

* `arXiv:2205.02216v1`, Section `sec:results`: `thm:2-6usr`, Observations 1–3 (`obs:noguess`),
  Figure `fig:extremalnet`.
* `arXiv:2205.02216v1`, Section `sec:proof2-6usr`: Subsections V-A (`eq:c2_1`), V-B
  (`eq:c3_1`–`eq:c3_3`), V-C (`eq:c4_1`–`eq:c4_2`), `section: K5` (`eq:assumedelta_K=5`,
  `eq:c5_1`–`eq:c5_6`, using the weighted combination $2 B_{[5]} + B_{[1,2]} + B_{[1,4]} +
  B_{[2,4]} + 2 B_{[1,2,3]} + 2 B_{[3,4,5]}$), and V-E (`eq:c6_1`, `eq:assumedelta_K=6`,
  `eq:c6_2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02216

/-! ### 1. Ordered-Subset BPC Bound Specializations and Broadcast Topology Helpers -/

private lemma strictMono_vec3 {K : ℕ} {i₀ i₁ i₂ : Fin K} (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    StrictMono ![i₀, i₁, i₂] :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exacts [h01, h12]
private lemma strictMono_vec4 {K : ℕ} {i₀ i₁ i₂ i₃ : Fin K} (h01 : i₀ < i₁) (h12 : i₁ < i₂)
    (h23 : i₂ < i₃) : StrictMono ![i₀, i₁, i₂, i₃] :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exacts [h01, h12, h23]
private lemma strictMono_vec5 {K : ℕ} {i₀ i₁ i₂ i₃ i₄ : Fin K} (h01 : i₀ < i₁)
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) : StrictMono ![i₀, i₁, i₂, i₃, i₄] :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exacts [h01, h12, h23, h34]
private lemma bpcSumGdof_ge_pair_bound_of_ge {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    {i₀ i₁ : Fin K} (hne : i₀ ≠ i₁) (hle : r i₁ ≤ r i₀) :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ ≤ bpcSumGdof α := by
  have hinj : Function.Injective ![i₀, i₁] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    exacts [rfl, absurd hab hne, absurd hab hne.symm, rfl]
  have hanti : Antitone (r ∘ ![i₀, i₁]) :=
    Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; exact hle
  have h := bpcSumGdof_ge_subset_bound_succ_succ (M := 0) hα hr hopc hinj hanti
  rw [Fin.sum_univ_one] at h
  change (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ + r i₁ - r i₀) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ + r i₀ - r i₁) ≤ bpcSumGdof α at h
  linarith

/-- Two-user subset bound $B_{[i_0, i_1]}$ on an active topology: for any two distinct users
`i₀ ≠ i₁`, the sum of their optimal user GDoFs is at most `bpcSumGdof α`. -/
theorem bpcSumGdof_ge_pair_bound {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    {i₀ i₁ : Fin K} (hne : i₀ ≠ i₁) :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ ≤ bpcSumGdof α := by
  rcases le_total (r i₁) (r i₀) with hle | hle
  · exact bpcSumGdof_ge_pair_bound_of_ge hα hr hopc hne hle
  · linarith [bpcSumGdof_ge_pair_bound_of_ge hα hr hopc hne.symm hle]
/-- Three-user ordered-subset bound $B_{[i_0, i_1, i_2]}$ on an active topology under an antitone
optimal power allocation `r`. -/
theorem bpcSumGdof_ge_triple_bound {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    (hanti : Antitone r) {i₀ i₁ i₂ : Fin K} (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₂ - r i₀ + r i₂ ≤ bpcSumGdof α := by
  have hsm := strictMono_vec3 h01 h12
  have h := bpcSumGdof_ge_subset_bound_succ_succ (M := 1) hα hr hopc
    hsm.injective (hanti.comp_monotone hsm.monotone)
  rw [Fin.sum_univ_two] at h
  change (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ + r i₂ - r i₀ +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ + r i₂ - r i₁)) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₂ + r i₁ - r i₂) ≤ bpcSumGdof α at h
  linarith
/-- Four-user ordered-subset bound $B_{[i_0, i_1, i_2, i_3]}$ on an active topology under an
antitone optimal power allocation `r`. -/
theorem bpcSumGdof_ge_quad_bound {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    (hanti : Antitone r) {i₀ i₁ i₂ i₃ : Fin K} (h01 : i₀ < i₁) (h12 : i₁ < i₂)
    (h23 : i₂ < i₃) :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₂ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₃ - r i₀ - r i₁ + 2 * r i₃ ≤ bpcSumGdof α := by
  have hsm := strictMono_vec4 h01 h12 h23
  have h := bpcSumGdof_ge_subset_bound_succ_succ (M := 2) hα hr hopc
    hsm.injective (hanti.comp_monotone hsm.monotone)
  rw [Fin.sum_univ_three] at h
  change (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ + r i₃ - r i₀ +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ + r i₃ - r i₁) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₂ + r i₃ - r i₂)) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₃ + r i₂ - r i₃) ≤ bpcSumGdof α at h
  linarith
/-- Five-user ordered-subset bound $B_{[i_0, i_1, i_2, i_3, i_4]}$ on an active topology under an
antitone optimal power allocation `r`. -/
theorem bpcSumGdof_ge_quint_bound {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    (hanti : Antitone r) {i₀ i₁ i₂ i₃ i₄ : Fin K} (h01 : i₀ < i₁) (h12 : i₁ < i₂)
    (h23 : i₂ < i₃) (h34 : i₃ < i₄) :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₂ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₃ +
      userGdof α (fun k ↦ (r k : WithBot ℝ)) i₄ -
      r i₀ - r i₁ - r i₂ + 3 * r i₄ ≤ bpcSumGdof α := by
  have hsm := strictMono_vec5 h01 h12 h23 h34
  have h := bpcSumGdof_ge_subset_bound_succ_succ (M := 3) hα hr hopc
    hsm.injective (hanti.comp_monotone hsm.monotone)
  rw [Fin.sum_univ_four] at h
  change (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₀ + r i₄ - r i₀ +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₁ + r i₄ - r i₁) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₂ + r i₄ - r i₂) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₃ + r i₄ - r i₃)) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) i₄ + r i₃ - r i₄) ≤ bpcSumGdof α at h
  linarith

private lemma extremalActiveGdofGain_le_of_mul_le {K : ℕ} (hK : 0 < K) {p q : ℝ} (hq : 0 < q)
    (h : ∀ {α : Matrix (Fin K) (Fin K) ℝ}, α ∈ ActiveTopologySet K →
      q * opcSumGdof α ≤ p * bpcSumGdof α) :
    extremalActiveGdofGain K ≤ p / q := by
  rw [extremalActiveGdofGain_le_iff]; intro α hα
  rw [div_le_div_iff₀ (bpcSumGdof_pos_of_mem_activeTopologySet hK hα) hq]; linarith [h hα]
private lemma extremalGdofGain_succ_le_of_le {K : ℕ} (hK : 0 < K) {c : ℝ}
    (hpred : extremalGdofGain K ≤ c) (hact : extremalActiveGdofGain (K + 1) ≤ c) :
    extremalGdofGain (K + 1) ≤ c :=
  (extremalGdofGain_succ_le_max hK).trans (max_le hpred hact)
private lemma opcSumGdof_and_extremalGdofGain_eq {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    {A B G : ℝ} (hα : α ∈ TopologySet K) (hB : 0 < B) (hG : A / B = G)
    (hub : extremalGdofGain K ≤ G) (hopc_ge : A ≤ opcSumGdof α) (hbpc : bpcSumGdof α = B) :
    opcSumGdof α = A ∧ extremalGdofGain K = G := by
  have hgain_le : opcSumGdof α / B ≤ A / B :=
    calc opcSumGdof α / B = opcSumGdof α / bpcSumGdof α := by rw [hbpc]
      _ ≤ extremalGdofGain K := gdofGain_le_extremalGdofGain hα
      _ ≤ G := hub
      _ = A / B := hG.symm
  have hopc : opcSumGdof α = A :=
    le_antisymm ((div_le_div_iff_of_pos_right hB).mp hgain_le) hopc_ge
  have hgain_ge : G ≤ extremalGdofGain K := by
    rw [← hG, ← hopc, ← hbpc]; exact gdofGain_le_extremalGdofGain hα
  exact ⟨hopc, le_antisymm hub hgain_ge⟩
private lemma extremalActiveGdofGain_eq_of_gt_pred {K : ℕ} (hK : 0 < K) {c : ℝ}
    (hact_le : extremalActiveGdofGain (K + 1) ≤ c) (hg_eq : extremalGdofGain (K + 1) = c)
    (hpred_lt : extremalGdofGain K < c) : extremalActiveGdofGain (K + 1) = c := by
  apply le_antisymm hact_le
  have h := extremalGdofGain_succ_le_max hK; rw [hg_eq] at h
  rcases max_choice (extremalGdofGain K) (extremalActiveGdofGain (K + 1)) with hmax | hmax <;>
    rw [hmax] at h <;> linarith
private lemma broadcastTopology_props {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} {d c : Fin K → ℝ}
    {r : Fin K → WithBot ℝ} (hdiag : ∀ i : Fin K, α i i = d i)
    (hoff : ∀ i j : Fin K, i ≠ j → α i j = c j) (hc0 : ∀ j : Fin K, 0 ≤ c j)
    (hcd : ∀ i : Fin K, c i ≤ d i) (hr : ∀ j : Fin K, r j = ((-c j : ℝ) : WithBot ℝ)) :
    IsTopology α ∧ r ∈ PowerAllocSet K ∧ (∀ i : Fin K, userGdof α r i = d i - c i) ∧
      sumGdof α r = ∑ i : Fin K, (d i - c i) := by
  have htop : IsTopology α := isTopology_iff.mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [hdiag]; linarith [hc0 i, hcd i]
    · rw [hoff i j hij]; exact hc0 j
  have hrp : r ∈ PowerAllocSet K := mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun j ↦ by
    rw [hr j]; exact WithBot.coe_le_coe.mpr (by linarith [hc0 j]))
  have hmax : ∀ i : Fin K, maxInterference α r i = 0 := fun i ↦
    le_antisymm (maxInterference_le_iff.mpr ⟨le_rfl, fun k hki ↦ by
      rw [hoff i k hki.symm, hr k, interfererLevel_coe]
      linarith [max_eq_left (by linarith : c k + -c k ≤ 0)]⟩) (maxInterference_nonneg α r i)
  have huser : ∀ i : Fin K, userGdof α r i = d i - c i := fun i ↦ by
    rw [userGdof_coe α (hr i), hdiag i, hmax i, sub_zero, show d i + -c i = d i - c i by ring]
    exact max_eq_right (by linarith [hcd i])
  refine ⟨htop, hrp, huser, ?_⟩
  rw [sumGdof_def]; exact Finset.sum_congr rfl fun i _ ↦ huser i
private lemma bpcSumGdof_broadcastTopology_eq {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    {d c : Fin K → ℝ} {B : ℝ} (hα : IsTopology α) (hdiag : ∀ i : Fin K, α i i = d i)
    (hoff : ∀ i j : Fin K, i ≠ j → α i j = c j) (hwit : ∃ m : Fin K, d m = B)
    (hsing : ∀ m : Fin K, d m ≤ B)
    (hpair : ∀ m₁ m₂ : Fin K, m₂ < m₁ →
      (∑ i : Fin K, if i ≤ m₂ then max 0 (d i - c m₁) else 0) + max 0 (d m₁ - c m₂) ≤ B) :
    bpcSumGdof α = B := by
  obtain ⟨mw, hmw⟩ := hwit
  have hB0 : 0 ≤ B := by rw [← hmw, ← hdiag mw]; exact hα.nonneg mw mw
  refine le_antisymm ((bpcSumGdof_le_iff α).mpr fun S ↦ ?_)
    (by rw [← hmw, ← hdiag mw]; exact diag_le_bpcSumGdof hα mw)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [sumGdof_binaryPowerAlloc_of_isTopology hα ∅, Finset.sum_empty]; exact hB0
  · let m₁ := S.max' hS
    have hm₁ : m₁ ∈ S := Finset.max'_mem S hS
    rcases (S.erase m₁).eq_empty_or_nonempty with hSe0 | hSe
    · have hS_eq : S = {m₁} := by rw [← Finset.insert_erase hm₁, hSe0]; rfl
      rw [hS_eq, sumGdof_binaryPowerAlloc_singleton hα m₁, hdiag m₁]; exact hsing m₁
    · let m₂ := (S.erase m₁).max' hSe
      have hm₂_mem : m₂ ∈ S.erase m₁ := Finset.max'_mem (S.erase m₁) hSe
      obtain ⟨hm₂_ne, hm₂S⟩ := Finset.mem_erase.mp hm₂_mem
      have hm₂_lt : m₂ < m₁ := lt_of_le_of_ne (Finset.le_max' S m₂ hm₂S) hm₂_ne
      let g : Fin K → ℝ := fun i ↦ max 0 (α i i - (S.erase i).fold max 0 (fun k ↦ α i k))
      have hgm₁ : g m₁ ≤ max 0 (d m₁ - c m₂) := by
        have hcm₂ : c m₂ ≤ (S.erase m₁).fold max 0 (fun k ↦ α m₁ k) := by
          rw [← hoff m₁ m₂ hm₂_ne.symm, Finset.le_fold_max]; exact Or.inr ⟨m₂, hm₂_mem, le_rfl⟩
        dsimp [g]; rw [hdiag m₁]; exact max_le_max le_rfl (by linarith)
      have hg_other : ∀ i ∈ S.erase m₁, g i ≤ (if i ≤ m₂ then max 0 (d i - c m₁) else 0) := by
        intro i hi
        obtain ⟨hi_ne, _⟩ := Finset.mem_erase.mp hi
        have him₂ : i ≤ m₂ := Finset.le_max' (S.erase m₁) i hi
        have hcm₁ : c m₁ ≤ (S.erase i).fold max 0 (fun k ↦ α i k) := by
          rw [← hoff i m₁ hi_ne, Finset.le_fold_max]
          exact Or.inr ⟨m₁, Finset.mem_erase.mpr ⟨hi_ne.symm, hm₁⟩, le_rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd him₂ h)]
        dsimp [g]; rw [hdiag i]; exact max_le_max le_rfl (by linarith)
      have hsum_other : ∑ i ∈ S.erase m₁, g i ≤
          ∑ i : Fin K, (if i ≤ m₂ then max 0 (d i - c m₁) else 0) :=
        (Finset.sum_le_sum hg_other).trans (Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
          split_ifs; exacts [le_max_left 0 _, le_rfl])
      rw [sumGdof_binaryPowerAlloc_of_isTopology hα S]
      change ∑ i ∈ S, g i ≤ B
      rw [← Finset.sum_erase_add S g hm₁]
      exact (add_le_add hsum_other hgm₁).trans (hpair m₁ m₂ hm₂_lt)

/-! ### 2. Case $K = 2$: $\mu_2 = 1$ -/

/-- On any strictly active $2$-user topology $\boldsymbol{\alpha} \in \mathcal{A}_2^+$, optimal
power-control sum GDoF does not exceed binary power-control sum GDoF. -/
theorem opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_two
    {α : Matrix (Fin 2) (Fin 2) ℝ} (hα : α ∈ ActiveTopologySet 2) :
    opcSumGdof α ≤ bpcSumGdof α := by
  obtain ⟨σ, r, hα', hopc_σ, hbpc_σ, _, hr_le, _, hopc', _⟩ :=
    exists_ordered_opcOptimal_of_mem_activeTopologySet (by omega) hα
  have hr_mem : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet 2 :=
    mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ WithBot.coe_le_coe.mpr (hr_le k))
  have h01 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (0 : Fin 2) ≠ 1)
  rw [sumGdof_def, Fin.sum_univ_two] at hopc'; linarith
/-- For $2$-user networks restricted to $\mathcal{A}_2^+$, the extremal sum-GDoF gain is `1`. -/
@[simp]
theorem extremalActiveGdofGain_two : extremalActiveGdofGain 2 = 1 := by
  apply le_antisymm _ (one_le_extremalActiveGdofGain (by omega))
  simpa using extremalActiveGdofGain_le_of_mul_le (K := 2) (by omega) zero_lt_one
    (fun hα ↦ by simpa using opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_two hα)
/-- For $2$-user interference networks, the extremal sum-GDoF gain of optimal over binary power
control equals `1` ($\mu_2 = 1$). -/
@[simp]
theorem extremalGdofGain_two : extremalGdofGain 2 = 1 :=
  le_antisymm (extremalGdofGain_succ_le_of_le zero_lt_one (by simp)
    (by simp [extremalActiveGdofGain_two])) (one_le_extremalGdofGain (by omega))
/-- On every $2$-user network topology, binary power control achieves the full optimal
power-control sum GDoF. -/
theorem opcSumGdof_eq_bpcSumGdof_two {α : Matrix (Fin 2) (Fin 2) ℝ} (hα : IsTopology α) :
    opcSumGdof α = bpcSumGdof α := by
  apply le_antisymm _ (bpcSumGdof_le_opcSumGdof α)
  rcases eq_or_lt_of_le (bpcSumGdof_nonneg α) with hb0 | hbpos
  · have hle := opcSumGdof_le_card_mul_bpcSumGdof hα
    have hnonneg := opcSumGdof_nonneg α
    rw [← hb0] at hle ⊢; norm_num at hle; linarith
  · have hgain := gdofGain_le_extremalGdofGain (mem_topologySet_iff.mpr hα)
    rwa [extremalGdofGain_two, div_le_one hbpos] at hgain

/-! ### 3. Case $K = 3$: $\mu_3 = 3 / 2$ and Extremal Topology $\boldsymbol{\alpha}_3$ -/

/-- Converse sum-GDoF inequality $2 D_{\Sigma, o}(\boldsymbol{\alpha}) \le 3 D_{\Sigma, b}
(\boldsymbol{\alpha})$ on strictly active $3$-user topologies $\mathcal{A}_3^+$. -/
theorem two_mul_opcSumGdof_le_three_mul_bpcSumGdof_three
    {α : Matrix (Fin 3) (Fin 3) ℝ} (hα : α ∈ ActiveTopologySet 3) :
    2 * opcSumGdof α ≤ 3 * bpcSumGdof α := by
  obtain ⟨σ, r, hα', hopc_σ, hbpc_σ, _, hr_le, _, hopc', _⟩ :=
    exists_ordered_opcOptimal_of_mem_activeTopologySet (by omega) hα
  have hr_mem : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet 3 :=
    mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ WithBot.coe_le_coe.mpr (hr_le k))
  have h01 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (0 : Fin 3) ≠ 1)
  have h12 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (1 : Fin 3) ≠ 2)
  have h02 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (0 : Fin 3) ≠ 2)
  rw [sumGdof_def, Fin.sum_univ_three] at hopc'; linarith
/-- Converse upper bound $\mu_3^+ \le 3 / 2$ on `ActiveTopologySet 3`. -/
theorem extremalActiveGdofGain_three_le : extremalActiveGdofGain 3 ≤ 3 / 2 :=
  extremalActiveGdofGain_le_of_mul_le (by omega) (by norm_num)
    two_mul_opcSumGdof_le_three_mul_bpcSumGdof_three
/-- Converse upper bound $\mu_3 \le 3 / 2$ on `TopologySet 3`. -/
theorem extremalGdofGain_three_le : extremalGdofGain 3 ≤ 3 / 2 :=
  extremalGdofGain_succ_le_of_le (K := 2) (by omega)
    (by rw [extremalGdofGain_two]; norm_num) extremalActiveGdofGain_three_le
/-- The $3$-user extremal network topology $\boldsymbol{\alpha}_3$ with direct links $(1, 1, 2)$
and cross-links of strength $1$ from transmitter $3$ to receivers $1$ and $2$. -/
def extremalTopology3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 2]]
theorem extremalTopology3_def :
    extremalTopology3 = Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 2]] := by rfl
/-- Power-allocation vector $\boldsymbol{r}_3 = (0, 0, -1)$ achieving optimal sum GDoF $3$ on
`extremalTopology3`. -/
noncomputable def extremalPowerAlloc3 : Fin 3 → WithBot ℝ := ![0, 0, ((-1 : ℝ) : WithBot ℝ)]
theorem extremalPowerAlloc3_def : extremalPowerAlloc3 = ![0, 0, ((-1 : ℝ) : WithBot ℝ)] := by rfl
private lemma extremalTopology3_broadcast_spec :
    let d : Fin 3 → ℝ := ![1, 1, 2]
    let c : Fin 3 → ℝ := ![0, 0, 1]
    (∀ i : Fin 3, extremalTopology3 i i = d i) ∧
      (∀ i j : Fin 3, i ≠ j → extremalTopology3 i j = c j) ∧
      (∀ j : Fin 3, 0 ≤ c j) ∧ (∀ i : Fin 3, c i ≤ d i) ∧
      (∀ j : Fin 3, extremalPowerAlloc3 j = ((-c j : ℝ) : WithBot ℝ)) :=
  ⟨fun i ↦ by fin_cases i <;> simp [extremalTopology3_def],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [extremalTopology3_def],
    fun j ↦ by fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [extremalPowerAlloc3_def]⟩
/-- `extremalTopology3` is a valid $3$-user network topology. -/
theorem isTopology_extremalTopology3 : IsTopology extremalTopology3 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology3_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).1
/-- `extremalTopology3` belongs to `TopologySet 3`. -/
theorem extremalTopology3_mem_topologySet : extremalTopology3 ∈ TopologySet 3 :=
  mem_topologySet_iff.mpr isTopology_extremalTopology3
/-- `extremalPowerAlloc3` belongs to `PowerAllocSet 3`. -/
theorem extremalPowerAlloc3_mem_powerAllocSet : extremalPowerAlloc3 ∈ PowerAllocSet 3 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology3_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).2.1
/-- Under `extremalPowerAlloc3`, every user in `extremalTopology3` achieves GDoF `1`. -/
theorem userGdof_extremalTopology3_extremalPowerAlloc3 (i : Fin 3) :
    userGdof extremalTopology3 extremalPowerAlloc3 i = 1 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology3_broadcast_spec
  rw [(broadcastTopology_props hd ho hc0 hcd hr).2.2.1 i]; fin_cases i <;> norm_num
/-- `extremalPowerAlloc3` achieves sum GDoF `3` on `extremalTopology3`. -/
theorem sumGdof_extremalTopology3_extremalPowerAlloc3 :
    sumGdof extremalTopology3 extremalPowerAlloc3 = 3 := by
  rw [sumGdof_def, Fin.sum_univ_three]
  simp only [userGdof_extremalTopology3_extremalPowerAlloc3]; norm_num
/-- Binary power-control sum GDoF of `extremalTopology3` equals `2`. -/
@[simp]
theorem bpcSumGdof_extremalTopology3 : bpcSumGdof extremalTopology3 = 2 := by
  obtain ⟨hd, ho, _, _, _⟩ := extremalTopology3_broadcast_spec
  refine bpcSumGdof_broadcastTopology_eq isTopology_extremalTopology3 hd ho ⟨2, rfl⟩
    (fun m ↦ by fin_cases m <;> norm_num) (fun m₁ m₂ ↦ ?_)
  rw [Fin.sum_univ_three]
  fin_cases m₁ <;> fin_cases m₂ <;>
    norm_num [Fin.lt_def, Fin.le_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
/-- Optimal power-control sum GDoF of `extremalTopology3` equals `3`. -/
@[simp]
theorem opcSumGdof_extremalTopology3 : opcSumGdof extremalTopology3 = 3 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology3_mem_topologySet (by norm_num) rfl
    extremalGdofGain_three_le
    (sumGdof_extremalTopology3_extremalPowerAlloc3 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc3_mem_powerAllocSet)
    bpcSumGdof_extremalTopology3).1
/-- For $3$-user interference networks, the extremal sum-GDoF gain of optimal over binary power
control equals `3 / 2` ($\mu_3 = 3 / 2$). -/
@[simp]
theorem extremalGdofGain_three : extremalGdofGain 3 = 3 / 2 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology3_mem_topologySet (by norm_num) rfl
    extremalGdofGain_three_le
    (sumGdof_extremalTopology3_extremalPowerAlloc3 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc3_mem_powerAllocSet)
    bpcSumGdof_extremalTopology3).2
/-- For $3$-user networks restricted to $\mathcal{A}_3^+$, the extremal sum-GDoF gain is `3 / 2`. -/
@[simp]
theorem extremalActiveGdofGain_three : extremalActiveGdofGain 3 = 3 / 2 :=
  extremalActiveGdofGain_eq_of_gt_pred (K := 2) (by omega) extremalActiveGdofGain_three_le
    extremalGdofGain_three (by rw [extremalGdofGain_two]; norm_num)
/-- `extremalTopology3` attains the extremal $3$-user sum-GDoF gain $\mu_3 = 3 / 2$. -/
theorem gdofGain_extremalTopology3 :
    opcSumGdof extremalTopology3 / bpcSumGdof extremalTopology3 = extremalGdofGain 3 := by simp

/-! ### 4. Case $K = 4$: $\mu_4 = 2$ and Extremal Topology $\boldsymbol{\alpha}_4$ -/

/-- Converse sum-GDoF inequality $D_{\Sigma, o}(\boldsymbol{\alpha}) \le 2 D_{\Sigma, b}
(\boldsymbol{\alpha})$ on strictly active $4$-user topologies $\mathcal{A}_4^+$. -/
theorem opcSumGdof_le_two_mul_bpcSumGdof_four
    {α : Matrix (Fin 4) (Fin 4) ℝ} (hα : α ∈ ActiveTopologySet 4) :
    opcSumGdof α ≤ 2 * bpcSumGdof α := by
  obtain ⟨σ, r, hα', hopc_σ, hbpc_σ, _, hr_le, _, hopc', _⟩ :=
    exists_ordered_opcOptimal_of_mem_activeTopologySet (by omega) hα
  have hr_mem : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet 4 :=
    mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ WithBot.coe_le_coe.mpr (hr_le k))
  have h01 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (0 : Fin 4) ≠ 1)
  have h23 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (2 : Fin 4) ≠ 3)
  rw [sumGdof_def, Fin.sum_univ_four] at hopc'; linarith
/-- Converse upper bound $\mu_4^+ \le 2$ on `ActiveTopologySet 4`. -/
theorem extremalActiveGdofGain_four_le : extremalActiveGdofGain 4 ≤ 2 := by
  simpa using extremalActiveGdofGain_le_of_mul_le (K := 4) (by omega) zero_lt_one
    (fun hα ↦ by simpa using opcSumGdof_le_two_mul_bpcSumGdof_four hα)
/-- Converse upper bound $\mu_4 \le 2$ on `TopologySet 4`. -/
theorem extremalGdofGain_four_le : extremalGdofGain 4 ≤ 2 :=
  extremalGdofGain_succ_le_of_le (K := 3) (by omega)
    (by rw [extremalGdofGain_three]; norm_num) extremalActiveGdofGain_four_le
/-- The $4$-user extremal network topology $\boldsymbol{\alpha}_4$ with direct links $(1, 1, 2, 2)$
and cross-links of strength $1$ emitted by transmitters $3$ and $4$. -/
def extremalTopology4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 1], ![0, 0, 2, 1], ![0, 0, 1, 2]]
theorem extremalTopology4_def :
    extremalTopology4 =
      Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 1], ![0, 0, 2, 1], ![0, 0, 1, 2]] := by rfl
/-- Power-allocation vector $\boldsymbol{r}_4 = (0, 0, -1, -1)$ achieving optimal sum GDoF $4$ on
`extremalTopology4`. -/
noncomputable def extremalPowerAlloc4 : Fin 4 → WithBot ℝ :=
  ![0, 0, ((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ)]
theorem extremalPowerAlloc4_def :
    extremalPowerAlloc4 = ![0, 0, ((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ)] := by rfl
private lemma extremalTopology4_broadcast_spec :
    let d : Fin 4 → ℝ := ![1, 1, 2, 2]
    let c : Fin 4 → ℝ := ![0, 0, 1, 1]
    (∀ i : Fin 4, extremalTopology4 i i = d i) ∧
      (∀ i j : Fin 4, i ≠ j → extremalTopology4 i j = c j) ∧
      (∀ j : Fin 4, 0 ≤ c j) ∧ (∀ i : Fin 4, c i ≤ d i) ∧
      (∀ j : Fin 4, extremalPowerAlloc4 j = ((-c j : ℝ) : WithBot ℝ)) :=
  ⟨fun i ↦ by fin_cases i <;> simp [extremalTopology4_def],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [extremalTopology4_def],
    fun j ↦ by fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [extremalPowerAlloc4_def]⟩
/-- `extremalTopology4` is a valid $4$-user network topology. -/
theorem isTopology_extremalTopology4 : IsTopology extremalTopology4 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology4_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).1
/-- `extremalTopology4` belongs to `TopologySet 4`. -/
theorem extremalTopology4_mem_topologySet : extremalTopology4 ∈ TopologySet 4 :=
  mem_topologySet_iff.mpr isTopology_extremalTopology4
/-- `extremalPowerAlloc4` belongs to `PowerAllocSet 4`. -/
theorem extremalPowerAlloc4_mem_powerAllocSet : extremalPowerAlloc4 ∈ PowerAllocSet 4 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology4_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).2.1
/-- Under `extremalPowerAlloc4`, every user in `extremalTopology4` achieves GDoF `1`. -/
theorem userGdof_extremalTopology4_extremalPowerAlloc4 (i : Fin 4) :
    userGdof extremalTopology4 extremalPowerAlloc4 i = 1 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology4_broadcast_spec
  rw [(broadcastTopology_props hd ho hc0 hcd hr).2.2.1 i]; fin_cases i <;> norm_num
/-- `extremalPowerAlloc4` achieves sum GDoF `4` on `extremalTopology4`. -/
theorem sumGdof_extremalTopology4_extremalPowerAlloc4 :
    sumGdof extremalTopology4 extremalPowerAlloc4 = 4 := by
  rw [sumGdof_def, Fin.sum_univ_four]
  simp only [userGdof_extremalTopology4_extremalPowerAlloc4]; norm_num
/-- Binary power-control sum GDoF of `extremalTopology4` equals `2`. -/
@[simp]
theorem bpcSumGdof_extremalTopology4 : bpcSumGdof extremalTopology4 = 2 := by
  obtain ⟨hd, ho, _, _, _⟩ := extremalTopology4_broadcast_spec
  refine bpcSumGdof_broadcastTopology_eq isTopology_extremalTopology4 hd ho ⟨2, rfl⟩
    (fun m ↦ by fin_cases m <;> norm_num) (fun m₁ m₂ ↦ ?_)
  rw [Fin.sum_univ_four]
  fin_cases m₁ <;> fin_cases m₂ <;>
    norm_num [Fin.lt_def, Fin.le_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
/-- Optimal power-control sum GDoF of `extremalTopology4` equals `4`. -/
@[simp]
theorem opcSumGdof_extremalTopology4 : opcSumGdof extremalTopology4 = 4 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology4_mem_topologySet (by norm_num)
    (by norm_num) extremalGdofGain_four_le
    (sumGdof_extremalTopology4_extremalPowerAlloc4 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc4_mem_powerAllocSet)
    bpcSumGdof_extremalTopology4).1
/-- For $4$-user interference networks, the extremal sum-GDoF gain of optimal over binary power
control equals `2` ($\mu_4 = 2$). -/
@[simp]
theorem extremalGdofGain_four : extremalGdofGain 4 = 2 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology4_mem_topologySet (by norm_num)
    (by norm_num) extremalGdofGain_four_le
    (sumGdof_extremalTopology4_extremalPowerAlloc4 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc4_mem_powerAllocSet)
    bpcSumGdof_extremalTopology4).2
/-- For $4$-user networks restricted to $\mathcal{A}_4^+$, the extremal sum-GDoF gain is `2`. -/
@[simp]
theorem extremalActiveGdofGain_four : extremalActiveGdofGain 4 = 2 :=
  extremalActiveGdofGain_eq_of_gt_pred (K := 3) (by omega) extremalActiveGdofGain_four_le
    extremalGdofGain_four (by rw [extremalGdofGain_three]; norm_num)
/-- `extremalTopology4` attains the extremal $4$-user sum-GDoF gain $\mu_4 = 2$. -/
theorem gdofGain_extremalTopology4 :
    opcSumGdof extremalTopology4 / bpcSumGdof extremalTopology4 = extremalGdofGain 4 := by
  simp only [opcSumGdof_extremalTopology4, bpcSumGdof_extremalTopology4, extremalGdofGain_four]
  norm_num

/-! ### 5. Case $K = 5$: $\mu_5 = 9 / 4$ and Extremal Topology $\boldsymbol{\alpha}_5$ -/

/-- Converse sum-GDoF inequality $4 D_{\Sigma, o}(\boldsymbol{\alpha}) \le 9 D_{\Sigma, b}
(\boldsymbol{\alpha})$ on strictly active $5$-user topologies $\mathcal{A}_5^+$. -/
theorem four_mul_opcSumGdof_le_nine_mul_bpcSumGdof_five
    {α : Matrix (Fin 5) (Fin 5) ℝ} (hα : α ∈ ActiveTopologySet 5) :
    4 * opcSumGdof α ≤ 9 * bpcSumGdof α := by
  obtain ⟨σ, r, hα', hopc_σ, hbpc_σ, hr0, hr_le, hanti, hopc', _⟩ :=
    exists_ordered_opcOptimal_of_mem_activeTopologySet (by omega) hα
  have hr_mem : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet 5 :=
    mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ WithBot.coe_le_coe.mpr (hr_le k))
  have hb4 := bpcSumGdof_ge_single_bound hα' hr_mem hopc' 4
  have hb01 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (0 : Fin 5) ≠ 1)
  have hb03 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (0 : Fin 5) ≠ 3)
  have hb13 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (1 : Fin 5) ≠ 3)
  have hb012 := bpcSumGdof_ge_triple_bound hα' hr_mem hopc' hanti
    (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 2)
  have hb234 := bpcSumGdof_ge_triple_bound hα' hr_mem hopc' hanti
    (by decide : (2 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4)
  have hr0' : r 0 = 0 := hr0
  rw [sumGdof_def, Fin.sum_univ_five] at hopc'; linarith
/-- Converse upper bound $\mu_5^+ \le 9 / 4$ on `ActiveTopologySet 5`. -/
theorem extremalActiveGdofGain_five_le : extremalActiveGdofGain 5 ≤ 9 / 4 :=
  extremalActiveGdofGain_le_of_mul_le (by omega) (by norm_num)
    four_mul_opcSumGdof_le_nine_mul_bpcSumGdof_five
/-- Converse upper bound $\mu_5 \le 9 / 4$ on `TopologySet 5`. -/
theorem extremalGdofGain_five_le : extremalGdofGain 5 ≤ 9 / 4 :=
  extremalGdofGain_succ_le_of_le (K := 4) (by omega)
    (by rw [extremalGdofGain_four]; norm_num) extremalActiveGdofGain_five_le
/-- The $5$-user extremal network topology $\boldsymbol{\alpha}_5$ with direct links
$(2, 2, 2, 4, 4)$, cross-links of strength $1$ from transmitter $3$, and cross-links of strength
$2$ from transmitters $4$ and $5$. -/
def extremalTopology5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![2, 0, 1, 2, 2], ![0, 2, 1, 2, 2], ![0, 0, 2, 2, 2],
    ![0, 0, 1, 4, 2], ![0, 0, 1, 2, 4]]
theorem extremalTopology5_def :
    extremalTopology5 = Matrix.of ![![2, 0, 1, 2, 2], ![0, 2, 1, 2, 2], ![0, 0, 2, 2, 2],
      ![0, 0, 1, 4, 2], ![0, 0, 1, 2, 4]] := by rfl
/-- Power-allocation vector $\boldsymbol{r}_5 = (0, 0, -1, -2, -2)$ achieving the GDoF tuple
$(2, 2, 1, 2, 2)$ and optimal sum GDoF $9$ on `extremalTopology5`. -/
noncomputable def extremalPowerAlloc5 : Fin 5 → WithBot ℝ :=
  ![0, 0, ((-1 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)]
theorem extremalPowerAlloc5_def :
    extremalPowerAlloc5 =
      ![0, 0, ((-1 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)] := by rfl
private lemma extremalTopology5_broadcast_spec :
    let d : Fin 5 → ℝ := ![2, 2, 2, 4, 4]
    let c : Fin 5 → ℝ := ![0, 0, 1, 2, 2]
    (∀ i : Fin 5, extremalTopology5 i i = d i) ∧
      (∀ i j : Fin 5, i ≠ j → extremalTopology5 i j = c j) ∧
      (∀ j : Fin 5, 0 ≤ c j) ∧ (∀ i : Fin 5, c i ≤ d i) ∧
      (∀ j : Fin 5, extremalPowerAlloc5 j = ((-c j : ℝ) : WithBot ℝ)) :=
  ⟨fun i ↦ by fin_cases i <;> simp [extremalTopology5_def],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [extremalTopology5_def],
    fun j ↦ by fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [extremalPowerAlloc5_def]⟩
/-- `extremalTopology5` is a valid $5$-user network topology. -/
theorem isTopology_extremalTopology5 : IsTopology extremalTopology5 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology5_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).1
/-- `extremalTopology5` belongs to `TopologySet 5`. -/
theorem extremalTopology5_mem_topologySet : extremalTopology5 ∈ TopologySet 5 :=
  mem_topologySet_iff.mpr isTopology_extremalTopology5
/-- `extremalPowerAlloc5` belongs to `PowerAllocSet 5`. -/
theorem extremalPowerAlloc5_mem_powerAllocSet : extremalPowerAlloc5 ∈ PowerAllocSet 5 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology5_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).2.1
/-- Under `extremalPowerAlloc5`, the per-user GDoF tuple on `extremalTopology5` is
`![2, 2, 1, 2, 2]`. -/
theorem userGdof_extremalTopology5_extremalPowerAlloc5 :
    (fun i ↦ userGdof extremalTopology5 extremalPowerAlloc5 i) = ![2, 2, 1, 2, 2] := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology5_broadcast_spec
  have huser := (broadcastTopology_props hd ho hc0 hcd hr).2.2.1
  ext i; rw [huser i]; fin_cases i <;> norm_num
/-- `extremalPowerAlloc5` achieves sum GDoF `9` on `extremalTopology5`. -/
theorem sumGdof_extremalTopology5_extremalPowerAlloc5 :
    sumGdof extremalTopology5 extremalPowerAlloc5 = 9 := by
  rw [sumGdof_def, congrArg (fun f : Fin 5 → ℝ ↦ ∑ i : Fin 5, f i)
    userGdof_extremalTopology5_extremalPowerAlloc5, Fin.sum_univ_five]; norm_num
/-- Binary power-control sum GDoF of `extremalTopology5` equals `4`. -/
@[simp]
theorem bpcSumGdof_extremalTopology5 : bpcSumGdof extremalTopology5 = 4 := by
  obtain ⟨hd, ho, _, _, _⟩ := extremalTopology5_broadcast_spec
  refine bpcSumGdof_broadcastTopology_eq isTopology_extremalTopology5 hd ho ⟨3, rfl⟩
    (fun m ↦ by fin_cases m <;> norm_num) (fun m₁ m₂ ↦ ?_)
  rw [Fin.sum_univ_five]
  fin_cases m₁ <;> fin_cases m₂ <;>
    norm_num [Fin.lt_def, Fin.le_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
/-- Optimal power-control sum GDoF of `extremalTopology5` equals `9`. -/
@[simp]
theorem opcSumGdof_extremalTopology5 : opcSumGdof extremalTopology5 = 9 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology5_mem_topologySet (by norm_num) rfl
    extremalGdofGain_five_le
    (sumGdof_extremalTopology5_extremalPowerAlloc5 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc5_mem_powerAllocSet)
    bpcSumGdof_extremalTopology5).1
/-- For $5$-user interference networks, the extremal sum-GDoF gain of optimal over binary power
control equals `9 / 4` ($\mu_5 = 9 / 4$). -/
@[simp]
theorem extremalGdofGain_five : extremalGdofGain 5 = 9 / 4 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology5_mem_topologySet (by norm_num) rfl
    extremalGdofGain_five_le
    (sumGdof_extremalTopology5_extremalPowerAlloc5 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc5_mem_powerAllocSet)
    bpcSumGdof_extremalTopology5).2
/-- For $5$-user networks restricted to $\mathcal{A}_5^+$, the extremal sum-GDoF gain is `9 / 4`. -/
@[simp]
theorem extremalActiveGdofGain_five : extremalActiveGdofGain 5 = 9 / 4 :=
  extremalActiveGdofGain_eq_of_gt_pred (K := 4) (by omega) extremalActiveGdofGain_five_le
    extremalGdofGain_five (by rw [extremalGdofGain_four]; norm_num)
/-- `extremalTopology5` attains the extremal $5$-user sum-GDoF gain $\mu_5 = 9 / 4$. -/
theorem gdofGain_extremalTopology5 :
    opcSumGdof extremalTopology5 / bpcSumGdof extremalTopology5 = extremalGdofGain 5 := by simp

/-! ### 6. Case $K = 6$: $\mu_6 = 41 / 16$ and Extremal Topology $\boldsymbol{\alpha}_6$ -/

/-- Converse sum-GDoF inequality $16 D_{\Sigma, o}(\boldsymbol{\alpha}) \le 41 D_{\Sigma, b}
(\boldsymbol{\alpha})$ on strictly active $6$-user topologies $\mathcal{A}_6^+$. -/
theorem sixteen_mul_opcSumGdof_le_fortyOne_mul_bpcSumGdof_six
    {α : Matrix (Fin 6) (Fin 6) ℝ} (hα : α ∈ ActiveTopologySet 6) :
    16 * opcSumGdof α ≤ 41 * bpcSumGdof α := by
  obtain ⟨σ, r, hα', hopc_σ, hbpc_σ, hr0, hr_le, hanti, hopc', _⟩ :=
    exists_ordered_opcOptimal_of_mem_activeTopologySet (by omega) hα
  have hr_mem : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet 6 :=
    mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ WithBot.coe_le_coe.mpr (hr_le k))
  have hb4 := bpcSumGdof_ge_single_bound hα' hr_mem hopc' 4
  have hb5 := bpcSumGdof_ge_single_bound hα' hr_mem hopc' 5
  have hb01 := bpcSumGdof_ge_pair_bound hα' hr_mem hopc' (by decide : (0 : Fin 6) ≠ 1)
  have hb013 := bpcSumGdof_ge_triple_bound hα' hr_mem hopc' hanti
    (by decide : (0 : Fin 6) < 1) (by decide : (1 : Fin 6) < 3)
  have hb012 := bpcSumGdof_ge_triple_bound hα' hr_mem hopc' hanti
    (by decide : (0 : Fin 6) < 1) (by decide : (1 : Fin 6) < 2)
  have hb234 := bpcSumGdof_ge_triple_bound hα' hr_mem hopc' hanti
    (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)
  have hb345 := bpcSumGdof_ge_triple_bound hα' hr_mem hopc' hanti
    (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5)
  have hb2345 := bpcSumGdof_ge_quad_bound hα' hr_mem hopc' hanti
    (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5)
  have hb01234 := bpcSumGdof_ge_quint_bound hα' hr_mem hopc' hanti
    (by decide : (0 : Fin 6) < 1) (by decide : (1 : Fin 6) < 2)
    (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)
  have hr0' : r 0 = 0 := hr0
  have hr1_le : r 1 ≤ 0 := hr_le 1
  rw [sumGdof_def, Fin.sum_univ_six] at hopc'; linarith
/-- Converse upper bound $\mu_6^+ \le 41 / 16$ on `ActiveTopologySet 6`. -/
theorem extremalActiveGdofGain_six_le : extremalActiveGdofGain 6 ≤ 41 / 16 :=
  extremalActiveGdofGain_le_of_mul_le (by omega) (by norm_num)
    sixteen_mul_opcSumGdof_le_fortyOne_mul_bpcSumGdof_six
/-- Converse upper bound $\mu_6 \le 41 / 16$ on `TopologySet 6`. -/
theorem extremalGdofGain_six_le : extremalGdofGain 6 ≤ 41 / 16 :=
  extremalGdofGain_succ_le_of_le (K := 5) (by omega)
    (by rw [extremalGdofGain_five]; norm_num) extremalActiveGdofGain_six_le
/-- The $6$-user extremal network topology $\boldsymbol{\alpha}_6$ with direct links
$(8, 8, 10, 12, 16, 16)$ and cross-links of strengths $(0, 0, 5, 6, 8, 10)$ emitted by
transmitters $1, \dots, 6$. -/
def extremalTopology6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![8, 0, 5, 6, 8, 10], ![0, 8, 5, 6, 8, 10], ![0, 0, 10, 6, 8, 10],
    ![0, 0, 5, 12, 8, 10], ![0, 0, 5, 6, 16, 10], ![0, 0, 5, 6, 8, 16]]
theorem extremalTopology6_def :
    extremalTopology6 =
      Matrix.of ![![8, 0, 5, 6, 8, 10], ![0, 8, 5, 6, 8, 10], ![0, 0, 10, 6, 8, 10],
        ![0, 0, 5, 12, 8, 10], ![0, 0, 5, 6, 16, 10], ![0, 0, 5, 6, 8, 16]] := by rfl
/-- Power-allocation vector $\boldsymbol{r}_6 = (0, 0, -5, -6, -8, -10)$ achieving the GDoF tuple
$(8, 8, 5, 6, 8, 6)$ and optimal sum GDoF $41$ on `extremalTopology6`. -/
noncomputable def extremalPowerAlloc6 : Fin 6 → WithBot ℝ :=
  ![0, 0, ((-5 : ℝ) : WithBot ℝ), ((-6 : ℝ) : WithBot ℝ),
    ((-8 : ℝ) : WithBot ℝ), ((-10 : ℝ) : WithBot ℝ)]
theorem extremalPowerAlloc6_def :
    extremalPowerAlloc6 = ![0, 0, ((-5 : ℝ) : WithBot ℝ), ((-6 : ℝ) : WithBot ℝ),
      ((-8 : ℝ) : WithBot ℝ), ((-10 : ℝ) : WithBot ℝ)] := by rfl
private lemma extremalTopology6_broadcast_spec :
    let d : Fin 6 → ℝ := ![8, 8, 10, 12, 16, 16]
    let c : Fin 6 → ℝ := ![0, 0, 5, 6, 8, 10]
    (∀ i : Fin 6, extremalTopology6 i i = d i) ∧
      (∀ i j : Fin 6, i ≠ j → extremalTopology6 i j = c j) ∧
      (∀ j : Fin 6, 0 ≤ c j) ∧ (∀ i : Fin 6, c i ≤ d i) ∧
      (∀ j : Fin 6, extremalPowerAlloc6 j = ((-c j : ℝ) : WithBot ℝ)) :=
  ⟨fun i ↦ by fin_cases i <;> simp [extremalTopology6_def],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [extremalTopology6_def],
    fun j ↦ by fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [extremalPowerAlloc6_def]⟩
/-- `extremalTopology6` is a valid $6$-user network topology. -/
theorem isTopology_extremalTopology6 : IsTopology extremalTopology6 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology6_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).1
/-- `extremalTopology6` belongs to `TopologySet 6`. -/
theorem extremalTopology6_mem_topologySet : extremalTopology6 ∈ TopologySet 6 :=
  mem_topologySet_iff.mpr isTopology_extremalTopology6
/-- `extremalPowerAlloc6` belongs to `PowerAllocSet 6`. -/
theorem extremalPowerAlloc6_mem_powerAllocSet : extremalPowerAlloc6 ∈ PowerAllocSet 6 := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology6_broadcast_spec
  exact (broadcastTopology_props hd ho hc0 hcd hr).2.1
/-- Under `extremalPowerAlloc6`, the per-user GDoF tuple on `extremalTopology6` is
`![8, 8, 5, 6, 8, 6]`. -/
theorem userGdof_extremalTopology6_extremalPowerAlloc6 :
    (fun i ↦ userGdof extremalTopology6 extremalPowerAlloc6 i) = ![8, 8, 5, 6, 8, 6] := by
  obtain ⟨hd, ho, hc0, hcd, hr⟩ := extremalTopology6_broadcast_spec
  have huser := (broadcastTopology_props hd ho hc0 hcd hr).2.2.1
  ext i; rw [huser i]; fin_cases i <;> norm_num
/-- `extremalPowerAlloc6` achieves sum GDoF `41` on `extremalTopology6`. -/
theorem sumGdof_extremalTopology6_extremalPowerAlloc6 :
    sumGdof extremalTopology6 extremalPowerAlloc6 = 41 := by
  rw [sumGdof_def, congrArg (fun f : Fin 6 → ℝ ↦ ∑ i : Fin 6, f i)
    userGdof_extremalTopology6_extremalPowerAlloc6, Fin.sum_univ_six]; norm_num
/-- Binary power-control sum GDoF of `extremalTopology6` equals `16`. -/
@[simp]
theorem bpcSumGdof_extremalTopology6 : bpcSumGdof extremalTopology6 = 16 := by
  obtain ⟨hd, ho, _, _, _⟩ := extremalTopology6_broadcast_spec
  refine bpcSumGdof_broadcastTopology_eq isTopology_extremalTopology6 hd ho ⟨4, rfl⟩
    (fun m ↦ by fin_cases m <;> norm_num) (fun m₁ m₂ ↦ ?_)
  rw [Fin.sum_univ_six]
  fin_cases m₁ <;> fin_cases m₂ <;>
    norm_num [Fin.lt_def, Fin.le_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
/-- Optimal power-control sum GDoF of `extremalTopology6` equals `41`. -/
@[simp]
theorem opcSumGdof_extremalTopology6 : opcSumGdof extremalTopology6 = 41 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology6_mem_topologySet (by norm_num) rfl
    extremalGdofGain_six_le
    (sumGdof_extremalTopology6_extremalPowerAlloc6 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc6_mem_powerAllocSet)
    bpcSumGdof_extremalTopology6).1
/-- For $6$-user interference networks, the extremal sum-GDoF gain of optimal over binary power
control equals `41 / 16` ($\mu_6 = 41 / 16$). -/
@[simp]
theorem extremalGdofGain_six : extremalGdofGain 6 = 41 / 16 :=
  (opcSumGdof_and_extremalGdofGain_eq extremalTopology6_mem_topologySet (by norm_num) rfl
    extremalGdofGain_six_le
    (sumGdof_extremalTopology6_extremalPowerAlloc6 ▸
      sumGdof_le_opcSumGdof _ extremalPowerAlloc6_mem_powerAllocSet)
    bpcSumGdof_extremalTopology6).2
/-- For $6$-user networks restricted to $\mathcal{A}_6^+$, the extremal sum-GDoF gain is
`41 / 16`. -/
@[simp]
theorem extremalActiveGdofGain_six : extremalActiveGdofGain 6 = 41 / 16 :=
  extremalActiveGdofGain_eq_of_gt_pred (K := 5) (by omega) extremalActiveGdofGain_six_le
    extremalGdofGain_six (by rw [extremalGdofGain_five]; norm_num)
/-- `extremalTopology6` attains the extremal $6$-user sum-GDoF gain $\mu_6 = 41 / 16$. -/
theorem gdofGain_extremalTopology6 :
    opcSumGdof extremalTopology6 / bpcSumGdof extremalTopology6 = extremalGdofGain 6 := by simp

/-! ### 7. Summary of Small-Network Extremal Gains and Successive Relative Increases -/

/-- Exact extremal sum-GDoF gains $\mu_K$ of optimal over binary power control for
$K = 2, 3, 4, 5, 6$ users: $(1, 3/2, 2, 9/4, 41/16)$. -/
theorem extremalGdofGain_small_networks :
    extremalGdofGain 2 = 1 ∧ extremalGdofGain 3 = 3 / 2 ∧ extremalGdofGain 4 = 2 ∧
      extremalGdofGain 5 = 9 / 4 ∧ extremalGdofGain 6 = 41 / 16 :=
  ⟨extremalGdofGain_two, extremalGdofGain_three, extremalGdofGain_four,
    extremalGdofGain_five, extremalGdofGain_six⟩
/-- As $K$ steps through $2, 3, 4, 5, 6$, $\mu_K$ increases strictly while its successive relative
increases $(1/2, 1/3, 1/8, 5/36)$ are non-monotonic ($1/8 < 5/36$). -/
theorem extremalGdofGain_relative_increases :
    (extremalGdofGain 3 - extremalGdofGain 2) / extremalGdofGain 2 = 1 / 2 ∧
      (extremalGdofGain 4 - extremalGdofGain 3) / extremalGdofGain 3 = 1 / 3 ∧
      (extremalGdofGain 5 - extremalGdofGain 4) / extremalGdofGain 4 = 1 / 8 ∧
      (extremalGdofGain 6 - extremalGdofGain 5) / extremalGdofGain 5 = 5 / 36 ∧
      (extremalGdofGain 5 - extremalGdofGain 4) / extremalGdofGain 4 <
        (extremalGdofGain 6 - extremalGdofGain 5) / extremalGdofGain 5 := by
  simp only [extremalGdofGain_two, extremalGdofGain_three, extremalGdofGain_four,
    extremalGdofGain_five, extremalGdofGain_six]
  norm_num

end Papers.arxiv_2205_02216

end
