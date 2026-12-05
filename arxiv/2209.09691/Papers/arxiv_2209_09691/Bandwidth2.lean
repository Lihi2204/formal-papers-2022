module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo
   Bai, Hanxu Hou, "Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower
   Repair Bandwidth", arXiv:2209.09691 (v1), https://arxiv.org/abs/2209.09691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09691.ParityRepair2
public import Papers.arxiv_2209_09691.Bandwidth1

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Repair Bandwidth Ratios, Optimal Parameters, and Counterexamples

This module formalizes Section V.C ( and Lemma 7, lines 735–776) of Shi, Jiang,
Huang, Bai, and Hou (`arXiv:2209.09691v1`) for `\mathcal{C}_2(n, k, s \cdot r, L)`, together with
complete node-by-node and average bandwidth evaluations for Example 1 (`\mathcal{C}_1(11, 6, 4, 2)`)
and Example 5 (`\mathcal{C}_2(12, 8, 16, 2)`).

## Main declarations

* `Papers.arxiv_2209_09691.totalData2Bandwidth`,
  `Papers.arxiv_2209_09691.totalParity2Bandwidth`,
  `Papers.arxiv_2209_09691.totalRepair2Bandwidth`:
  total data, parity, and overall single-node repair bandwidths of `\mathcal{C}_2`.
* `Papers.arxiv_2209_09691.avgData2BandwidthRatio`,
  `Papers.arxiv_2209_09691.avgParity2BandwidthRatio`,
  `Papers.arxiv_2209_09691.avgRepair2BandwidthRatio`:
  average data (`\gamma^{sys}`), parity (`\gamma_{parity}`), and overall repair bandwidth ratios.
* `Papers.arxiv_2209_09691.totalParity2Bandwidth_eq`,
  `Papers.arxiv_2209_09691.lemma5_parity_bandwidth`:
  exact double-counting identity for parity repair bandwidth and closed form
  `\gamma_{parity} = 2/r + 1/k - 1/(kr) - (L+1)/(2sr)` when `L \mid k`.
* `Papers.arxiv_2209_09691.totalData2Bandwidth_eq`,
  `Papers.arxiv_2209_09691.gammaBaseSys2`,
  `Papers.arxiv_2209_09691.lemma6_bounds_repaired`:
  exact double-counting identity for data repair bandwidth and sharp bounds for
  `\gamma^{sys}` when `L \mid k`.
* `Papers.arxiv_2209_09691.gammaMinSys2Paper`,
  `Papers.arxiv_2209_09691.gammaMaxSys2Paper`,
  `Papers.arxiv_2209_09691.lemma6_paper_counterexample_upper`,
  `Papers.arxiv_2209_09691.lemma6_paper_counterexample_lower`:
  explicit counterexamples at `(12, 8, 4, 2)` and `(57, 49, 8, 7)` refuting the paper's stated
  `O(k^{-1})` term in Lemma 6.
* `Papers.arxiv_2209_09691.lemma6_tendsto`,
  `Papers.arxiv_2209_09691.lemma6_hasDerivAt`,
  `Papers.arxiv_2209_09691.lemma6_global_min`:
  asymptotic limit `\gamma_\infty^{sys}(L)` as `k \to \infty` and unique global optimum
  `L^* = \sqrt{(6s^2 - 6s + 1)/(3r - 1)}`.
* `Papers.arxiv_2209_09691.example2_avgBandwidths`,
  `Papers.arxiv_2209_09691.example1_nodeRepairBandwidths`,
  `Papers.arxiv_2209_09691.example1_rs_hasLinearRepair`:
  exact Example 5 average bandwidth ratios (`21/32`, `1/2`, `29/48`), complete Example 1
  per-node bandwidths (`20, 20, 19, 19, 20, 20` and `18, 24, 22, 21, 23`), and prime-field
  Reed–Solomon non-vacuity realization for Example 1 (`p \ge 11`).

## Source correspondence

* `piggyback-v9.tex`:
  * Section V.C (, lines 735–776): data and parity average repair ratios,
    asymptotic optimization, and `\gamma_{parity}` (Lemma 7).
  * Section III.A–B (, , lines 363–442): Example 1 node
    repair bandwidths.

## Formalization Notes

* Section V.C (`piggyback-v9.tex`, Lemma 6 , lines 740–746): the stated bounds
  include a false `O(k^{-1})` term `\frac{(r - 1)(L - 3)}{2ksr}` (and a typo
  `\gamma_{min}^{all}` in `\gamma_{max}^{sys}`), whereas the true symmetric-closure excess
  `E` lies in `[0, k r (r - 1) / 2]` so the exact `O(k^{-1})` discrepancy lies in
  `[0, (r - 1) / (2 s k)]`; refuted at `(12, 8, 4, 2)` (upper bound violated) and
  `(57, 49, 8, 7)` (lower bound violated).
* Section V.C (`piggyback-v9.tex`, Lemma 7, line 767): the proof of `\gamma_{parity}` writes an
  erroneous factor of `2` before `\sum_{i=1}^L |\Phi_i| r (s - i)` in prose (while the
  displayed quotient in line 770 omits the factor `2` and is exact).
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Total and average repair bandwidth ratios for `C₂` -/

section Bandwidth2Defs

/-- Total single-node data repair bandwidth `\sum_{t=0}^{k-1} b(t)` across all `k` data nodes
of `\mathcal{C}_2(n, k, s \cdot r, L)`. -/
noncomputable def totalData2Bandwidth (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) : ℕ :=
  ∑ t : Fin k, data2RepairBandwidth n k s L hs2 hsr hL1
    ⟨t.1, by have := t.2; omega⟩ t.2

/-- Defining equation for `totalData2Bandwidth`. -/
theorem totalData2Bandwidth_def (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) :
    totalData2Bandwidth n k s L hs2 hsr hL1 =
      ∑ t : Fin k, data2RepairBandwidth n k s L hs2 hsr hL1
        ⟨t.1, by have := t.2; omega⟩ t.2 := rfl

/-- Total single-node parity repair bandwidth `\sum_{t=k}^{n-1} b(t)` across all `r = n - k`
parity nodes of `\mathcal{C}_2(n, k, s \cdot r, L)`. -/
def totalParity2Bandwidth (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) : ℕ :=
  ∑ x : Fin (n - k), parity2RepairBandwidth n k s L hs2 hsr
    ⟨k + x.1, by have := x.2; omega⟩ (Nat.le_add_right k x.1)

/-- Defining equation for `totalParity2Bandwidth`. -/
theorem totalParity2Bandwidth_def (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) :
    totalParity2Bandwidth n k s L hs2 hsr =
      ∑ x : Fin (n - k), parity2RepairBandwidth n k s L hs2 hsr
        ⟨k + x.1, by have := x.2; omega⟩ (Nat.le_add_right k x.1) := rfl

/-- Total single-node repair bandwidth `\sum_{t=0}^{n-1} b(t)` across all `n` nodes of
`\mathcal{C}_2(n, k, s \cdot r, L)`. -/
noncomputable def totalRepair2Bandwidth (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) : ℕ :=
  ∑ t : Fin n, node2RepairBandwidth n k s L hs2 hsr hL1 t

/-- Defining equation for `totalRepair2Bandwidth`. -/
theorem totalRepair2Bandwidth_def (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) :
    totalRepair2Bandwidth n k s L hs2 hsr hL1 =
      ∑ t : Fin n, node2RepairBandwidth n k s L hs2 hsr hL1 t := rfl

/-- Decomposition `totalRepair2Bandwidth = totalData2Bandwidth + totalParity2Bandwidth`. -/
theorem totalRepair2Bandwidth_eq_add (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) :
    totalRepair2Bandwidth n k s L hs2 hsr hL1 =
      totalData2Bandwidth n k s L hs2 hsr hL1 + totalParity2Bandwidth n k s L hs2 hsr := by
  rw [totalRepair2Bandwidth_def,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin n ↦ t.1 < k)]
  congr 1
  · rw [totalData2Bandwidth_def]
    symm
    refine Finset.sum_bij (fun (t : Fin k) _ ↦ (⟨t.1, by have := t.2; omega⟩ : Fin n))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun t _ ↦ ?_)
    rw [node2RepairBandwidth_def]
    exact (dite_eq_left_iff.mpr fun hnot ↦ absurd t.2 hnot).symm
  · rw [totalParity2Bandwidth_def]
    symm
    refine Finset.sum_bij (fun (x : Fin (n - k)) _ ↦ (⟨k + x.1, by have := x.2; omega⟩ : Fin n))
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun b hb ↦ ⟨⟨b.1 - k, by have := (Finset.mem_filter.mp hb).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp; have := (Finset.mem_filter.mp hb).2; omega)⟩)
      (fun x _ ↦ ?_)
    rw [node2RepairBandwidth_def]
    have hnot : ¬ (k + x.1 < k) := by omega
    exact (dite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot).symm

/-- Average data-node repair bandwidth ratio `\gamma^{sys} = \frac{\sum_{t<k} b(t)}{k^2 s r}`
of `\mathcal{C}_2(n, k, s \cdot r, L)`. -/
noncomputable def avgData2BandwidthRatio (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) : ℝ :=
  (totalData2Bandwidth n k s L hs2 hsr hL1 : ℝ) /
    ((k : ℝ) ^ 2 * (s : ℝ) * ((n - k : ℕ) : ℝ))

/-- Average parity-node repair bandwidth ratio
`\gamma_{parity} = \frac{\sum_{t \ge k} b(t)}{s k r^2}` of `\mathcal{C}_2(n, k, s \cdot r, L)`. -/
noncomputable def avgParity2BandwidthRatio (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) : ℝ :=
  (totalParity2Bandwidth n k s L hs2 hsr : ℝ) /
    ((s : ℝ) * (k : ℝ) * ((n - k : ℕ) : ℝ) ^ 2)

/-- Average overall repair bandwidth ratio `\gamma^{all} = \frac{\sum_{t=0}^{n-1} b(t)}{n s r k}`
across all `n` nodes of `\mathcal{C}_2(n, k, s \cdot r, L)`. -/
noncomputable def avgRepair2BandwidthRatio (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) : ℝ :=
  (totalRepair2Bandwidth n k s L hs2 hsr hL1 : ℝ) /
    ((n : ℝ) * ((s : ℝ) * ((n - k : ℕ) : ℝ)) * (k : ℝ))

/-- Asymptotic data-node repair bandwidth ratio `\gamma_\infty^{sys}(L)` as `k \to \infty`, equal
to `asymptoticRepairRatio s r L`. -/
noncomputable def gammaBaseSys2 (s r L : ℕ) : ℝ :=
  asymptoticRepairRatio s r L

/-- Candidate lower bound `\gamma_{min}^{sys}` for `avgData2BandwidthRatio` including the
`O(k^{-1})` term `(r - 1)(L - 3)/(2ksr)` (refuted in `lemma6_paper_counterexample_lower`). -/
noncomputable def gammaMinSys2Paper (n k s L : ℕ) : ℝ :=
  let r : ℝ := ((n - k : ℕ) : ℝ)
  asymptoticRepairRatio s (n - k) L +
    (r - 1) * ((L : ℝ) - 3) / (2 * (k : ℝ) * (s : ℝ) * r)

/-- Candidate upper bound `\gamma_{max}^{sys} = \gamma_{min}^{sys} + L(r - 1)/(4 s k^2)` for
`avgData2BandwidthRatio` (refuted in `lemma6_paper_counterexample_upper`). -/
noncomputable def gammaMaxSys2Paper (n k s L : ℕ) : ℝ :=
  let r : ℝ := ((n - k : ℕ) : ℝ)
  gammaMinSys2Paper n k s L + (L : ℝ) * (r - 1) / (4 * (s : ℝ) * (k : ℝ) ^ 2)

end Bandwidth2Defs

/-! ### Double-counting and closed form for parity repair bandwidth (Lemma 7) -/

section ParityBandwidth2

private lemma sum_fin_succ_real2 (L : ℕ) :
    (∑ u : Fin L, ((u.1 : ℝ) + 1)) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_sub_sq_real2 (s : ℕ) :
    ∀ L : ℕ, L ≤ s →
      (∑ u : Fin L, (((s - (u.1 + 1) : ℕ) : ℝ) ^ 2)) =
        (L : ℝ) * ((s : ℝ) ^ 2 - (s : ℝ) * ((L : ℝ) + 1) +
          ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6) := by
  intro L hLs
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hLs)]
    have hsub : ((s - (L + 1) : ℕ) : ℝ) = (s : ℝ) - ((L : ℝ) + 1) := by
      rw [Nat.cast_sub hLs, Nat.cast_add, Nat.cast_one]
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_offDiagIdx_eq {r : ℕ} (g : Fin (r * (r - 1)) → ℕ) :
    (∑ x : Fin r, ∑ i : Fin r, if hix : i ≠ x then g (offDiagIdx r i x hix) else 0) =
      ∑ j : Fin (r * (r - 1)), g j := by
  let f : Fin r × Fin r → ℕ := fun p ↦ if h : p.2 ≠ p.1 then g (offDiagIdx r p.2 p.1 h) else 0
  have hf_prod : (∑ x : Fin r, ∑ i : Fin r,
      if hix : i ≠ x then g (offDiagIdx r i x hix) else 0) = ∑ p : Fin r × Fin r, f p :=
    (Fintype.sum_prod_type f).symm
  have hf_filt : ∑ p : Fin r × Fin r, f p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.2 ≠ p.1), f p := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun p : Fin r × Fin r ↦ p.2 ≠ p.1)]
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.2 ≠ p.1), f p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ dite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_filter.mp hp).2
    rw [h0, add_zero]
  rw [hf_prod, hf_filt]
  symm
  refine Finset.sum_bij (fun (j : Fin (r * (r - 1))) _ ↦ ((offDiagInv r j).2, (offDiagInv r j).1))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, offDiagInv_ne r j⟩)
    (fun j₁ _ j₂ _ h ↦ ?_)
    (fun p hp ↦ ?_)
    (fun j _ ↦ ?_)
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    rw [← offDiagIdx_offDiagInv r j₁, ← offDiagIdx_offDiagInv r j₂]
    have hcongr : ∀ (a₁ a₂ b₁ b₂ : Fin r) (ha : a₁ ≠ b₁) (hb : a₂ ≠ b₂),
        a₁ = a₂ → b₁ = b₂ → offDiagIdx r a₁ b₁ ha = offDiagIdx r a₂ b₂ hb := by
      rintro a₁ a₂ b₁ b₂ ha hb rfl rfl
      rfl
    exact hcongr _ _ _ _ _ _ h2 h1
  · have hne : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2
    refine ⟨offDiagIdx r p.2 p.1 hne, Finset.mem_univ _, ?_⟩
    rw [offDiagInv_offDiagIdx]
  · dsimp only [f]
    rw [dite_eq_left (offDiagInv_ne r j), offDiagIdx_offDiagInv]

/-- Exact double-counting identity for the total parity-node repair bandwidth of
`\mathcal{C}_2(n, k, s \cdot r, L)`. -/
theorem totalParity2Bandwidth_eq (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) :
    totalParity2Bandwidth n k s L hs2 hsr =
      (n - k) * s * (k + (n - k) - 1) + ∑ u : Fin L, psSize2 k s (n - k) L u := by
  let r := n - k
  have hr2 : 2 ≤ r := hs2.trans hsr
  rw [totalParity2Bandwidth_def]
  have hterm : ∀ x : Fin r,
      parity2RepairBandwidth n k s L hs2 hsr ⟨k + x.1, by have := x.2; omega⟩
          (Nat.le_add_right k x.1) =
        s * (k + r - 1) +
          ∑ u : Fin L, ∑ i : Fin r,
            if hix : i ≠ x then piggyback2Count k s r L u (offDiagIdx r i x hix) else 0 := by
    intro x
    rw [parity2RepairBandwidth_def]
    have hx_eq : (⟨k + x.1 - k, by omega⟩ : Fin r) = x := Fin.ext (Nat.add_sub_cancel_left k x.1)
    change s * k + s * (r - 1) +
      ∑ u : Fin L, ∑ i : Fin r,
        (if hix : i ≠ ⟨k + x.1 - k, by omega⟩ then
          piggyback2Count k s r L u (offDiagIdx r i ⟨k + x.1 - k, by omega⟩ hix)
        else 0) = _
    have hs_eq : s * k + s * (r - 1) = s * (k + r - 1) := by
      zify [(by omega : 1 ≤ r), (by omega : 1 ≤ k + r)]
      ring
    rw [hs_eq]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : ∀ (a : Fin r) (ha : i ≠ a) (hb : i ≠ x), a = x →
        offDiagIdx r i a ha = offDiagIdx r i x hb := by
      rintro a ha hb rfl
      rfl
    split_ifs with h1 h2 h2
    · exact congrArg (piggyback2Count k s r L u) (hcongr _ h1 h2 hx_eq)
    · exact absurd (hx_eq ▸ h1) h2
    · exact absurd (hx_eq.symm ▸ h2) h1
    · rfl
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  congr 1
  · ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sum_offDiagIdx_eq (piggyback2Count k s r L u)]
    exact sum_piggyback2Count k s hr2 L u

/-- When `L \mid k`, the average parity-node repair bandwidth ratio of
`\mathcal{C}_2(n, k, s \cdot r, L)` equals
`\frac{2}{r} + \frac{1}{k} - \frac{1}{kr} - \frac{L+1}{2sr}`. -/
theorem lemma5_parity_bandwidth {n k s L : ℕ}
    (hk1 : 1 ≤ k) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hdiv : L ∣ k) :
    avgParity2BandwidthRatio n k s L hs2 hsr =
      2 / ((n - k : ℕ) : ℝ) + 1 / (k : ℝ) - 1 / ((k : ℝ) * ((n - k : ℕ) : ℝ)) -
        ((L : ℝ) + 1) / (2 * (s : ℝ) * ((n - k : ℕ) : ℝ)) := by
  let r : ℕ := n - k
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hQ : L * (k / L) = k := Nat.mul_div_cancel' hdiv
  have hnat : totalParity2Bandwidth n k s L hs2 hsr =
      r * s * (k + r - 1) + ∑ u : Fin L, (k / L) * ((s - (u.1 + 1)) * r) := by
    rw [totalParity2Bandwidth_eq n k s L hs2 hsr]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [psSize2_def, phiSize_eq_of_dvd hdiv u]
  have hreal : (totalParity2Bandwidth n k s L hs2 hsr : ℝ) =
      (r : ℝ) * (s : ℝ) * ((k : ℝ) + (r : ℝ) - 1) +
        (k : ℝ) * (r : ℝ) * ((s : ℝ) - ((L : ℝ) + 1) / 2) := by
    have hcast : ((totalParity2Bandwidth n k s L hs2 hsr : ℕ) : ℝ) =
        ((r * s * (k + r - 1) + ∑ u : Fin L, (k / L) * ((s - (u.1 + 1)) * r) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 1 ≤ k + r), Nat.cast_add, Nat.cast_one] at hcast
    have hsub : ∀ u : Fin L, ((s - (u.1 + 1) : ℕ) : ℝ) = (s : ℝ) - ((u.1 : ℝ) + 1) := by
      intro u
      have hu : u.1 + 1 ≤ s := Nat.le_trans u.2 hLs
      rw [Nat.cast_sub hu, Nat.cast_add, Nat.cast_one]
    simp_rw [hsub] at hcast
    have hLQ : (L : ℝ) * ((k / L : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hQ
    have hsum : (∑ u : Fin L, ((k / L : ℕ) : ℝ) * (((s : ℝ) - ((u.1 : ℝ) + 1)) * (r : ℝ))) =
        (k : ℝ) * (r : ℝ) * ((s : ℝ) - ((L : ℝ) + 1) / 2) := by
      have hfactor : ∀ u : Fin L,
          ((k / L : ℕ) : ℝ) * (((s : ℝ) - ((u.1 : ℝ) + 1)) * (r : ℝ)) =
            ((k / L : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) -
              ((k / L : ℕ) : ℝ) * (r : ℝ) * ((u.1 : ℝ) + 1) := fun u ↦ by ring
      simp_rw [hfactor, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_fin_succ_real2]
      calc
        (L : ℝ) * (((k / L : ℕ) : ℝ) * (r : ℝ) * (s : ℝ)) -
            ((k / L : ℕ) : ℝ) * (r : ℝ) * ((L : ℝ) * ((L : ℝ) + 1) / 2)
            = ((L : ℝ) * ((k / L : ℕ) : ℝ)) * (r : ℝ) * (s : ℝ) -
                ((L : ℝ) * ((k / L : ℕ) : ℝ)) * (r : ℝ) * (((L : ℝ) + 1) / 2) := by ring
        _ = (k : ℝ) * (r : ℝ) * ((s : ℝ) - ((L : ℝ) + 1) / 2) := by
                rw [hLQ]
                ring
    rw [hcast, hsum]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  dsimp [avgParity2BandwidthRatio]
  change (totalParity2Bandwidth n k s L hs2 hsr : ℝ) / ((s : ℝ) * (k : ℝ) * (r : ℝ) ^ 2) =
    2 / (r : ℝ) + 1 / (k : ℝ) - 1 / ((k : ℝ) * (r : ℝ)) -
      ((L : ℝ) + 1) / (2 * (s : ℝ) * (r : ℝ))
  rw [hreal]
  field_simp [hs_pos.ne', hk_pos.ne', hr_pos.ne']
  ring

end ParityBandwidth2

/-! ### Double-counting, bounds, counterexamples, and optimization for data repair (Lemma 6) -/

section DataBandwidth2

private lemma totalData2Bandwidth_eq_aux (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) :
    totalData2Bandwidth n k s L hs2 hsr hL1 =
      ∑ u : Fin L, ∑ q : Fin (phiSize k L u),
        data2RepairBandwidthAux k s (n - k) L hs2 hsr u q := by
  let e : (u : Fin L) × Fin (phiSize k L u) → Fin k :=
    fun p ↦ ⟨phiOffset k L p.1.1 + p.2.1, by
      have h1 : phiOffset k L p.1.1 + p.2.1 < phiOffset k L (p.1.1 + 1) := by
        rw [phiOffset_succ]
        exact Nat.add_lt_add_left p.2.2 _
      exact h1.trans_le (phiOffset_le_self k hL1 p.1.2)⟩
  have he_bij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ heq
      have h1 : e ⟨u₁, q₁⟩ ∈ phiSet k L u₁ := by
        rw [mem_phiSet_iff, phiOffset_succ]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q₁.2 _⟩
      have h2 : e ⟨u₁, q₁⟩ ∈ phiSet k L u₂ := by
        rw [heq, mem_phiSet_iff, phiOffset_succ]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q₂.2 _⟩
      have hu : u₁ = u₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (phiSet_disjoint k L hne) h1 h2
      subst hu
      have hv := congrArg Fin.val heq
      dsimp [e] at hv
      exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext (by omega))⟩
    · intro t
      let u := phiPartOf hL1 t
      have ht_mem : t ∈ phiSet k L u := mem_phiSet_phiPartOf hL1 t
      refine ⟨⟨u, localIndexOf ht_mem⟩, ?_⟩
      ext
      exact offset_add_localIndexOf ht_mem
  rw [totalData2Bandwidth_def, ← Fintype.sum_bijective e he_bij
    (fun p ↦ data2RepairBandwidthAux k s (n - k) L hs2 hsr p.1 p.2)
    (fun t ↦ data2RepairBandwidth n k s L hs2 hsr hL1 ⟨t.1, by have := t.2; omega⟩ t.2)]
  · exact Fintype.sum_sigma _
  · rintro ⟨u, q⟩
    have hm : e ⟨u, q⟩ ∈ phiSet k L u := by
      rw [mem_phiSet_iff, phiOffset_succ]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q.2 _⟩
    have haux := (data2RepairBandwidth_eq_aux hs2 hsr hL1 ⟨(e ⟨u, q⟩).1, by
      have := (e ⟨u, q⟩).2; omega⟩ (e ⟨u, q⟩).2 hm).symm
    have hq_eq : localIndexOf hm = q := by
      ext
      rw [localIndexOf_val]
      change (phiOffset k L u.1 + q.1) - phiOffset k L u.1 = q.1
      exact Nat.add_sub_cancel_left _ _
    rw [hq_eq] at haux
    exact haux

private lemma one_le_piggyback2Count_data2PiggybackIdxAux {k s r L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ r) (u : Fin L) (q : Fin (phiSize k L u))
    (p : Fin (s - (u.1 + 1)) × Fin r) :
    1 ≤ piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2) := by
  let blk := (s - (u.1 + 1)) * r
  let pos := q.1 * blk + (p.1.1 * r + p.2.1)
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hM : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have hx_lt : p.1.1 * r + p.2.1 < blk := by
    calc
      p.1.1 * r + p.2.1 < p.1.1 * r + r := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * r := by ring
      _ ≤ (s - (u.1 + 1)) * r := Nat.mul_le_mul_right r p.1.2
  have hpos_lt : pos < psSize2 k s r L u := by
    rw [psSize2_def]
    calc
      pos = q.1 * blk + (p.1.1 * r + p.2.1) := rfl
      _ < q.1 * blk + blk := Nat.add_lt_add_left hx_lt _
      _ = (q.1 + 1) * blk := by ring
      _ ≤ phiSize k L u * blk := Nat.mul_le_mul_right blk q.2
  have hlt : (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2).1 < psSize2 k s r L u := by
    change pos % (r * (r - 1)) < psSize2 k s r L u
    exact (Nat.mod_le pos (r * (r - 1))).trans_lt hpos_lt
  rw [piggyback2Count_def, ite_eq_left hlt]
  exact Nat.le_add_left 1 _

private lemma sum_data2PiggybackIdxAux_count (k s r L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) :
    (∑ q : Fin (phiSize k L u), ∑ p : Fin (s - (u.1 + 1)) × Fin r,
      piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2)) =
      ∑ j : Fin (r * (r - 1)), (piggyback2Count k s r L u j) ^ 2 := by
  let blk := (s - (u.1 + 1)) * r
  let M := r * (r - 1)
  let P := psSize2 k s r L u
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hr_pos : 0 < r := by omega
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  by_cases hblk0 : blk = 0
  · have hsub0 : s - (u.1 + 1) = 0 := by
      rcases Nat.mul_eq_zero.mp hblk0 with h | h
      · exact h
      · omega
    have hP0 : P = 0 := by
      dsimp [P]
      rw [psSize2_def]
      change phiSize k L u * blk = 0
      rw [hblk0, mul_zero]
    have hlhs : (∑ q : Fin (phiSize k L u), ∑ p : Fin (s - (u.1 + 1)) × Fin r,
        piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      exact Fin.elim0 (Fin.cast hsub0 p.1)
    have hrhs : (∑ j : Fin M, (piggyback2Count k s r L u j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ (j.1 < psSize2 k s r L u) := by
        change ¬ (j.1 < P)
        rw [hP0]
        omega
      rw [piggyback2Count_def, ite_eq_right hnot]
      ring
    rw [hlhs, hrhs]
  · have hblk_pos : 0 < blk := Nat.pos_of_ne_zero hblk0
    have hP_eq : P = phiSize k L u * blk := psSize2_def k s r L u
    let e1 : Fin (phiSize k L u) × (Fin (s - (u.1 + 1)) × Fin r) → Fin P :=
      fun qp ↦ ⟨qp.1.1 * blk + (qp.2.1.1 * r + qp.2.2.1), by
        have hx : qp.2.1.1 * r + qp.2.2.1 < blk := by
          calc
            qp.2.1.1 * r + qp.2.2.1 < qp.2.1.1 * r + r := Nat.add_lt_add_left qp.2.2.2 _
            _ = (qp.2.1.1 + 1) * r := by ring
            _ ≤ blk := Nat.mul_le_mul_right r qp.2.1.2
        rw [hP_eq]
        calc
          qp.1.1 * blk + (qp.2.1.1 * r + qp.2.2.1) < qp.1.1 * blk + blk :=
            Nat.add_lt_add_left hx _
          _ = (qp.1.1 + 1) * blk := by ring
          _ ≤ phiSize k L u * blk := Nat.mul_le_mul_right blk qp.1.2⟩
    have he1_bij : Function.Bijective e1 := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hv := congrArg Fin.val hab
        dsimp [e1] at hv
        have ha_x : a.2.1.1 * r + a.2.2.1 < blk := by
          calc
            a.2.1.1 * r + a.2.2.1 < a.2.1.1 * r + r := Nat.add_lt_add_left a.2.2.2 _
            _ = (a.2.1.1 + 1) * r := by ring
            _ ≤ blk := Nat.mul_le_mul_right r a.2.1.2
        have hb_x : b.2.1.1 * r + b.2.2.1 < blk := by
          calc
            b.2.1.1 * r + b.2.2.1 < b.2.1.1 * r + r := Nat.add_lt_add_left b.2.2.2 _
            _ = (b.2.1.1 + 1) * r := by ring
            _ ≤ blk := Nat.mul_le_mul_right r b.2.1.2
        have hq : a.1.1 = b.1.1 := by
          have ha_div : (a.1.1 * blk + (a.2.1.1 * r + a.2.2.1)) / blk = a.1.1 := by
            rw [mul_comm, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt ha_x, add_zero]
          have hb_div : (b.1.1 * blk + (b.2.1.1 * r + b.2.2.1)) / blk = b.1.1 := by
            rw [mul_comm, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hb_x, add_zero]
          rw [← ha_div, ← hb_div, hv]
        have hx : a.2.1.1 * r + a.2.2.1 = b.2.1.1 * r + b.2.2.1 := by
          have ha_mod : (a.1.1 * blk + (a.2.1.1 * r + a.2.2.1)) % blk =
              a.2.1.1 * r + a.2.2.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_x]
          have hb_mod : (b.1.1 * blk + (b.2.1.1 * r + b.2.2.1)) % blk =
              b.2.1.1 * r + b.2.2.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_x]
          rw [← ha_mod, ← hb_mod, hv]
        have hl : a.2.1.1 = b.2.1.1 := by
          have ha_d : (a.2.1.1 * r + a.2.2.1) / r = a.2.1.1 := by
            rw [mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt a.2.2.2, add_zero]
          have hb_d : (b.2.1.1 * r + b.2.2.1) / r = b.2.1.1 := by
            rw [mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt b.2.2.2, add_zero]
          rw [← ha_d, ← hb_d, hx]
        have hi : a.2.2.1 = b.2.2.1 := by
          have ha_m : (a.2.1.1 * r + a.2.2.1) % r = a.2.2.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.2.2]
          have hb_m : (b.2.1.1 * r + b.2.2.1) % r = b.2.2.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2.2.2]
          rw [← ha_m, ← hb_m, hx]
        exact Prod.ext (Fin.ext hq) (Prod.ext (Fin.ext hl) (Fin.ext hi))
      · intro pos
        have hposP : pos.1 < phiSize k L u * blk := hP_eq ▸ pos.2
        have hq : pos.1 / blk < phiSize k L u := (Nat.div_lt_iff_lt_mul hblk_pos).mpr hposP
        have hrem : pos.1 % blk < blk := Nat.mod_lt pos.1 hblk_pos
        have hl : (pos.1 % blk) / r < s - (u.1 + 1) :=
          (Nat.div_lt_iff_lt_mul hr_pos).mpr hrem
        have hi : (pos.1 % blk) % r < r := Nat.mod_lt _ hr_pos
        refine ⟨(⟨pos.1 / blk, hq⟩, (⟨(pos.1 % blk) / r, hl⟩, ⟨(pos.1 % blk) % r, hi⟩)), ?_⟩
        ext
        dsimp [e1]
        rw [mul_comm ((pos.1 % blk) / r) r, Nat.div_add_mod (pos.1 % blk) r,
          mul_comm (pos.1 / blk) blk, Nat.div_add_mod pos.1 blk]
    have hstep1 :
        (∑ q : Fin (phiSize k L u), ∑ p : Fin (s - (u.1 + 1)) × Fin r,
          piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2)) =
        ∑ pos : Fin P, piggyback2Count k s r L u ⟨pos.1 % M, Nat.mod_lt pos.1 hM_pos⟩ := by
      rw [← Fintype.sum_prod_type (f := fun qp : Fin (phiSize k L u) ×
        (Fin (s - (u.1 + 1)) × Fin r) ↦ piggyback2Count k s r L u
          (data2PiggybackIdxAux k s r L hs2 hsr u qp.1 qp.2.1 qp.2.2))]
      refine Fintype.sum_bijective e1 he1_bij
        (fun qp ↦ piggyback2Count k s r L u
          (data2PiggybackIdxAux k s r L hs2 hsr u qp.1 qp.2.1 qp.2.2))
        (fun pos ↦ piggyback2Count k s r L u ⟨pos.1 % M, Nat.mod_lt pos.1 hM_pos⟩) ?_
      intro qp
      rfl
    let e2 : (j : Fin M) × Fin (piggyback2Count k s r L u j) → Fin P :=
      fun p ↦ ⟨p.2.1 * M + p.1.1, by
        have hcnt : 0 < piggyback2Count k s r L u p.1 := Nat.zero_lt_of_lt p.2.2
        have hjP : p.1.1 < P := by
          by_contra hn
          change ¬ (p.1.1 < psSize2 k s r L u) at hn
          rw [piggyback2Count_def, ite_eq_right hn] at hcnt
          exact Nat.lt_irrefl 0 hcnt
        have hp2 : p.2.1 ≤ (P - (p.1.1 + 1)) / M := by
          have h2 : p.2.1 < (P - (p.1.1 + 1)) / M + 1 := by
            calc
              p.2.1 < piggyback2Count k s r L u p.1 := p.2.2
              _ = (P - (p.1.1 + 1)) / M + 1 := by rw [piggyback2Count_def, ite_eq_left hjP]
          omega
        have hmul : p.2.1 * M ≤ P - (p.1.1 + 1) :=
          (Nat.mul_le_mul_right M hp2).trans (Nat.div_mul_le_self _ M)
        omega⟩
    have he2_bij : Function.Bijective e2 := by
      refine ⟨?_, ?_⟩
      · rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
        have hv := congrArg Fin.val h
        dsimp [e2] at hv
        have hj : j₁.1 = j₂.1 := by
          have h1 : (t₁.1 * M + j₁.1) % M = j₁.1 := by
            rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2]
          have h2 : (t₂.1 * M + j₂.1) % M = j₂.1 := by
            rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
          rw [← h1, ← h2, hv]
        have hj_fin : j₁ = j₂ := Fin.ext hj
        subst hj_fin
        have ht : t₁.1 = t₂.1 := by
          have h1 : (t₁.1 * M + j₁.1) / M = t₁.1 := by
            rw [mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt j₁.2, add_zero]
          have h2 : (t₂.1 * M + j₁.1) / M = t₂.1 := by
            rw [mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt j₁.2, add_zero]
          rw [← h1, ← h2, hv]
        exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext ht)⟩
      · intro pos
        let j : Fin M := ⟨pos.1 % M, Nat.mod_lt pos.1 hM_pos⟩
        have hj_lt : j.1 < P := (Nat.mod_le pos.1 M).trans_lt pos.2
        have hdiv_add : (pos.1 / M) * M + j.1 = pos.1 := by
          rw [mul_comm]
          exact Nat.div_add_mod pos.1 M
        have h1 : (pos.1 / M) * M ≤ P - (j.1 + 1) := by
          have hpos2 : (pos.1 / M) * M + j.1 < P := hdiv_add.symm ▸ pos.2
          omega
        have h2 : pos.1 / M ≤ (P - (j.1 + 1)) / M := (Nat.le_div_iff_mul_le hM_pos).mpr h1
        have ht : pos.1 / M < piggyback2Count k s r L u j := by
          rw [piggyback2Count_def, ite_eq_left hj_lt]
          exact Nat.lt_succ_of_le h2
        refine ⟨⟨j, ⟨pos.1 / M, ht⟩⟩, Fin.ext hdiv_add⟩
    rw [hstep1, ← Fintype.sum_bijective e2 he2_bij
      (fun p ↦ piggyback2Count k s r L u p.1)
      (fun pos ↦ piggyback2Count k s r L u ⟨pos.1 % M, Nat.mod_lt pos.1 hM_pos⟩)]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∑ _ : Fin (piggyback2Count k s r L u j), piggyback2Count k s r L u j =
        piggyback2Count k s r L u j ^ 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
    · rintro ⟨j, t⟩
      congr 1
      ext
      dsimp [e2]
      rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- Exact double-counting identity for total data-node repair bandwidth `\sum_{t<k} b(t)` of
`\mathcal{C}_2(n, k, s \cdot r, L)`. -/
theorem totalData2Bandwidth_eq (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) :
    totalData2Bandwidth n k s L hs2 hsr hL1 =
      (∑ u : Fin L, (phiSize k L u * (k * (u.1 + 1) * (n - k)) +
        ∑ j : Fin ((n - k) * (n - k - 1)), (piggyback2Count k s (n - k) L u j) ^ 2)) +
      ∑ u : Fin L, ∑ q : Fin (phiSize k L u),
        (data2ClosureSetAux k s (n - k) L hs2 hsr u q \
          data2SlotSetAux k s (n - k) L hs2 hsr u q).card := by
  let r := n - k
  rw [totalData2Bandwidth_eq_aux]
  have hterm : ∀ u : Fin L, ∀ q : Fin (phiSize k L u),
      data2RepairBandwidthAux k s r L hs2 hsr u q =
        k * (u.1 + 1) * r +
          (data2ClosureSetAux k s r L hs2 hsr u q \
            data2SlotSetAux k s r L hs2 hsr u q).card +
          ∑ p : Fin (s - (u.1 + 1)) × Fin r,
            piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2) := by
    intro u q
    rw [data2RepairBandwidthAux_def]
    have hsub : data2SlotSetAux k s r L hs2 hsr u q ⊆ data2ClosureSetAux k s r L hs2 hsr u q :=
      Finset.subset_union_left
    have hcard_split : (data2ClosureSetAux k s r L hs2 hsr u q).card =
        (data2ClosureSetAux k s r L hs2 hsr u q \
          data2SlotSetAux k s r L hs2 hsr u q).card +
          (data2SlotSetAux k s r L hs2 hsr u q).card := by
      have hunion := Finset.sdiff_union_of_subset hsub
      have hdisj : Disjoint (data2ClosureSetAux k s r L hs2 hsr u q \
          data2SlotSetAux k s r L hs2 hsr u q) (data2SlotSetAux k s r L hs2 hsr u q) :=
        disjoint_sdiff_self_left
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcardJ : (data2SlotSetAux k s r L hs2 hsr u q).card =
        ∑ _ : Fin (s - (u.1 + 1)) × Fin r, (1 : ℕ) := by
      rw [card_data2SlotSetAux hs2 hsr u q, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_one]
    have hsum1 : (∑ _ : Fin (s - (u.1 + 1)) × Fin r, (1 : ℕ)) +
        (∑ p : Fin (s - (u.1 + 1)) × Fin r,
          (piggyback2Count k s r L u
            (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2) - 1)) =
        ∑ p : Fin (s - (u.1 + 1)) × Fin r,
          piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 := one_le_piggyback2Count_data2PiggybackIdxAux hs2 hsr u q p
      rw [add_comm 1]
      exact Nat.sub_add_cancel h1
    rw [hcard_split, ← add_assoc (k * (u.1 + 1) * r), hcardJ, add_assoc, hsum1]
  have hcongr :
      (∑ u : Fin L, ∑ q : Fin (phiSize k L u),
        data2RepairBandwidthAux k s r L hs2 hsr u q) =
      ∑ u : Fin L, ∑ q : Fin (phiSize k L u),
        (k * (u.1 + 1) * r +
          (data2ClosureSetAux k s r L hs2 hsr u q \
            data2SlotSetAux k s r L hs2 hsr u q).card +
          ∑ p : Fin (s - (u.1 + 1)) × Fin r,
            piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2)) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun q _ ↦ hterm u q
  rw [hcongr]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  simp_rw [sum_data2PiggybackIdxAux_count k s r L hs2 hsr]
  ring

/-- Cardinality of the symmetric-closure excess `\widetilde{J}(u, q) \setminus J(u, q)` is
bounded above by `\min((s - (u + 1))r, r(r - 1) - (s - (u + 1))r)`. -/
theorem data2ClosureDiff_le_min {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    (data2ClosureSetAux k s r L hs2 hsr u q \
        data2SlotSetAux k s r L hs2 hsr u q).card ≤
      min ((s - (u.1 + 1)) * r) (r * (r - 1) - (s - (u.1 + 1)) * r) := by
  let J := data2SlotSetAux k s r L hs2 hsr u q
  have h1 : (data2ClosureSetAux k s r L hs2 hsr u q \ J).card ≤ (s - (u.1 + 1)) * r := by
    have hsub : data2ClosureSetAux k s r L hs2 hsr u q \ J ⊆ J.image (offDiagSwap r) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases hx with ⟨hxC, hxJ⟩
      rw [data2ClosureSetAux_def] at hxC
      exact (Finset.mem_union.mp hxC).resolve_left hxJ
    calc
      (data2ClosureSetAux k s r L hs2 hsr u q \ J).card ≤ (J.image (offDiagSwap r)).card :=
        Finset.card_le_card hsub
      _ ≤ J.card := Finset.card_image_le
      _ = (s - (u.1 + 1)) * r := card_data2SlotSetAux hs2 hsr u q
  have h2 : (data2ClosureSetAux k s r L hs2 hsr u q \ J).card ≤
      r * (r - 1) - (s - (u.1 + 1)) * r := by
    have hsub : data2ClosureSetAux k s r L hs2 hsr u q \ J ⊆ Finset.univ \ J := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx.2⟩
    have huniv : (Finset.univ \ J).card + J.card = r * (r - 1) := by
      have hdisj : Disjoint (Finset.univ \ J) J := disjoint_sdiff_self_left
      rw [← Finset.card_union_of_disjoint hdisj,
        Finset.sdiff_union_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hJ : J.card = (s - (u.1 + 1)) * r := card_data2SlotSetAux hs2 hsr u q
    have hcard_le := Finset.card_le_card hsub
    omega
  exact le_min h1 h2

/-- Universal half-slot upper bound `(C̃ \ J).card ≤ r * (r - 1) / 2`. -/
theorem data2ClosureDiff_le_half {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    (data2ClosureSetAux k s r L hs2 hsr u q \
        data2SlotSetAux k s r L hs2 hsr u q).card ≤
      r * (r - 1) / 2 := by
  have hm := data2ClosureDiff_le_min hs2 hsr u q
  have h1 : (data2ClosureSetAux k s r L hs2 hsr u q \
      data2SlotSetAux k s r L hs2 hsr u q).card ≤ (s - (u.1 + 1)) * r :=
    le_trans hm (min_le_left _ _)
  have h2 : (data2ClosureSetAux k s r L hs2 hsr u q \
      data2SlotSetAux k s r L hs2 hsr u q).card ≤ r * (r - 1) - (s - (u.1 + 1)) * r :=
    le_trans hm (min_le_right _ _)
  have hle : (s - (u.1 + 1)) * r ≤ r * (r - 1) := by
    have hsub : s - (u.1 + 1) ≤ r - 1 := by omega
    calc
      (s - (u.1 + 1)) * r ≤ (r - 1) * r := Nat.mul_le_mul_right r hsub
      _ = r * (r - 1) := mul_comm _ _
  omega

private lemma card_fin_lt2 (M r : ℕ) (hr : r ≤ M) :
    (Finset.univ.filter (fun j : Fin M ↦ j.1 < r)).card = r := by
  have heq : Finset.univ.filter (fun j : Fin M ↦ j.1 < r) =
      (Finset.univ : Finset (Fin r)).map
        ⟨fun i ↦ ⟨i.1, i.2.trans_le hr⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hlt
      exact ⟨⟨j.1, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_not_lt2 (M r : ℕ) (hr : r ≤ M) :
    (Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < r)).card = M - r := by
  have hpart : (Finset.univ.filter (fun j : Fin M ↦ j.1 < r)).card +
      (Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < r)).card = M := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin M, (if j.1 < r then (1 : ℕ) else 0) + (if ¬ j.1 < r then 1 else 0) = 1 :=
      fun j ↦ by split_ifs <;> omega
    simp_rw [h1]
    simp
  rw [card_fin_lt2 M r hr] at hpart
  omega

private lemma sum_ite_div_sq_eq (P M : ℕ) (hM : 0 < M) :
    M * ∑ j : Fin M, (if j.1 < P % M then P / M + 1 else P / M) ^ 2 =
      P ^ 2 + (P % M) * (M - P % M) := by
  let q := P / M
  let rem := P % M
  change M * ∑ j : Fin M, (if j.1 < rem then q + 1 else q) ^ 2 = P ^ 2 + rem * (M - rem)
  have hrem_lt : rem < M := Nat.mod_lt P hM
  have hdm : M * q + rem = P := Nat.div_add_mod P M
  have hterm : ∀ j : Fin M,
      (if j.1 < rem then q + 1 else q) ^ 2 = if j.1 < rem then (q + 1) ^ 2 else q ^ 2 := by
    intro j
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_fin_lt2 M rem hrem_lt.le,
    card_fin_not_lt2 M rem hrem_lt.le, smul_eq_mul, smul_eq_mul, ← hdm]
  have hrem_le : rem ≤ M := hrem_lt.le
  zify [hrem_le]
  ring

/-- Exact algebraic decomposition of `avgData2BandwidthRatio` when `L \mid k` into the asymptotic
ratio `gammaBaseSys2`, the piggyback-count remainder variance term `R`, and the symmetric-closure
excess `E`. -/
theorem lemma6_exact_decomp {n k s L : ℕ}
    (hk1 : 1 ≤ k) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (hdiv : L ∣ k) :
    let r : ℕ := n - k
    let M : ℕ := r * (r - 1)
    let rem : Fin L → ℕ := fun u ↦ psSize2 k s r L u % M
    let R : ℝ := ∑ u : Fin L, (rem u : ℝ) * ((M : ℝ) - (rem u : ℝ))
    let E : ℝ := ∑ u : Fin L, ∑ q : Fin (phiSize k L u),
      ((data2ClosureSetAux k s r L hs2 hsr u q \
        data2SlotSetAux k s r L hs2 hsr u q).card : ℝ)
    avgData2BandwidthRatio n k s L hs2 hsr hL1 =
      gammaBaseSys2 s r L +
        R / ((M : ℝ) * (k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) +
        E / ((k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) := by
  intro r M rem R E
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hLM : L * (k / L) = k := Nat.mul_div_cancel' hdiv
  let Q := k / L
  have hsq_u : ∀ u : Fin L,
      M * (∑ j : Fin M, (piggyback2Count k s r L u j) ^ 2) =
        (psSize2 k s r L u) ^ 2 + rem u * (M - rem u) := by
    intro u
    have hcnt : ∀ j : Fin M,
        piggyback2Count k s r L u j =
          if j.1 < psSize2 k s r L u % M then psSize2 k s r L u / M + 1
          else psSize2 k s r L u / M :=
      fun j ↦ piggyback2Count_eq_mod k s r L u j
    simp_rw [hcnt]
    exact sum_ite_div_sq_eq (psSize2 k s r L u) M hM_pos
  let Enat := ∑ u : Fin L, ∑ q : Fin (phiSize k L u),
    (data2ClosureSetAux k s r L hs2 hsr u q \
      data2SlotSetAux k s r L hs2 hsr u q).card
  have hnat_tot : M * totalData2Bandwidth n k s L hs2 hsr hL1 =
      (∑ u : Fin L, (M * (Q * (k * (u.1 + 1) * r)) +
        (Q * ((s - (u.1 + 1)) * r)) ^ 2 + rem u * (M - rem u))) + M * Enat := by
    rw [totalData2Bandwidth_eq n k s L hs2 hsr hL1, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_add, hsq_u u, psSize2_def, phiSize_eq_of_dvd hdiv u]
    ring
  have hM_cast : (M : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    dsimp [M]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hM_Rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hLQ : (L : ℝ) * (Q : ℝ) = (k : ℝ) := by exact_mod_cast hLM
  have hrem_cast : ∀ u : Fin L, ((M - rem u : ℕ) : ℝ) = (M : ℝ) - (rem u : ℝ) := fun u ↦
    Nat.cast_sub (Nat.mod_lt _ hM_pos).le
  have hsub_cast : ∀ u : Fin L, ((s - (u.1 + 1) : ℕ) : ℝ) = (s : ℝ) - ((u.1 : ℝ) + 1) := by
    intro u
    have hu : u.1 + 1 ≤ s := Nat.le_trans u.2 hLs.le
    rw [Nat.cast_sub hu, Nat.cast_add, Nat.cast_one]
  have hreal_tot : (M : ℝ) * (totalData2Bandwidth n k s L hs2 hsr hL1 : ℝ) =
      (M : ℝ) * (k : ℝ) ^ 2 * (r : ℝ) * ((L : ℝ) + 1) / 2 +
        (k : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((s : ℝ) ^ 2 - (s : ℝ) * ((L : ℝ) + 1) +
          ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6) / (L : ℝ) +
        R + (M : ℝ) * E := by
    have hcast : ((M * totalData2Bandwidth n k s L hs2 hsr hL1 : ℕ) : ℝ) =
        (((∑ u : Fin L, (M * (Q * (k * (u.1 + 1) * r)) +
          (Q * ((s - (u.1 + 1)) * r)) ^ 2 + rem u * (M - rem u))) + M * Enat : ℕ) : ℝ) :=
      congrArg Nat.cast hnat_tot
    push_cast at hcast
    simp_rw [hrem_cast] at hcast
    have hsum1 : (∑ u : Fin L,
        ((M : ℝ) * ((Q : ℝ) * ((k : ℝ) * ((u.1 : ℝ) + 1) * (r : ℝ))) +
          ((Q : ℝ) * (((s - (u.1 + 1) : ℕ) : ℝ) * (r : ℝ))) ^ 2 +
          (rem u : ℝ) * ((M : ℝ) - (rem u : ℝ)))) =
        (M : ℝ) * (k : ℝ) * (r : ℝ) * (Q : ℝ) * (∑ u : Fin L, ((u.1 : ℝ) + 1)) +
        (Q : ℝ) ^ 2 * (r : ℝ) ^ 2 * (∑ u : Fin L, (((s - (u.1 + 1) : ℕ) : ℝ) ^ 2)) + R := by
      dsimp [R]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring
    rw [hsum1, sum_fin_succ_real2 L, sum_fin_sub_sq_real2 s L hLs.le] at hcast
    rw [hcast]
    have hE_eq : (Enat : ℝ) = E := by
      dsimp [Enat, E]
      push_cast
      rfl
    rw [hE_eq]
    have hQ_eq : (Q : ℝ) = (k : ℝ) / (L : ℝ) := by
      rw [← hLQ]
      field_simp [hL_pos.ne']
    rw [hQ_eq]
    field_simp [hL_pos.ne']
  dsimp [avgData2BandwidthRatio, gammaBaseSys2]
  rw [asymptoticRepairRatio_def]
  change (totalData2Bandwidth n k s L hs2 hsr hL1 : ℝ) / ((k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) = _
  have hdiv_M : (totalData2Bandwidth n k s L hs2 hsr hL1 : ℝ) =
      ((M : ℝ) * (totalData2Bandwidth n k s L hs2 hsr hL1 : ℝ)) / (M : ℝ) := by
    field_simp [hM_Rpos.ne']
  rw [hdiv_M, hreal_tot, hM_cast]
  field_simp [hM_Rpos.ne', hL_pos.ne', hk_pos.ne', hs_pos.ne', hr_pos.ne', hr_sub.ne']

/-- Sharp bounds when `L \mid k`: `avgData2BandwidthRatio` satisfies
`\gamma_\infty^{sys}(L) \le \gamma^{sys}` and
`\gamma^{sys} \le \gamma_\infty^{sys}(L) + \frac{L(r-1)}{4sk^2} + \frac{r-1}{2sk}`. -/
theorem lemma6_bounds_repaired {n k s L : ℕ}
    (hk1 : 1 ≤ k) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (hdiv : L ∣ k) :
    let r : ℕ := n - k
    gammaBaseSys2 s r L ≤ avgData2BandwidthRatio n k s L hs2 hsr hL1 ∧
      avgData2BandwidthRatio n k s L hs2 hsr hL1 ≤
        gammaBaseSys2 s r L +
          (L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ) * (k : ℝ) ^ 2) +
          ((r : ℝ) - 1) / (2 * (s : ℝ) * (k : ℝ)) := by
  intro r
  let M : ℕ := r * (r - 1)
  let rem : Fin L → ℕ := fun u ↦ psSize2 k s r L u % M
  let R : ℝ := ∑ u : Fin L, (rem u : ℝ) * ((M : ℝ) - (rem u : ℝ))
  let E : ℝ := ∑ u : Fin L, ∑ q : Fin (phiSize k L u),
    ((data2ClosureSetAux k s r L hs2 hsr u q \
      data2SlotSetAux k s r L hs2 hsr u q).card : ℝ)
  have hexact := lemma6_exact_decomp hk1 hs2 hsr hL1 hLs hdiv
  dsimp only at hexact
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hM_Rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_cast : (M : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    dsimp [M]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hR_nn : 0 ≤ R := by
    refine Finset.sum_nonneg fun u _ ↦ ?_
    have hle : (rem u : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mod_lt _ hM_pos).le
    have h1 : (0 : ℝ) ≤ (rem u : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (M : ℝ) - (rem u : ℝ) := by linarith
    exact mul_nonneg h1 h2
  have hE_nn : 0 ≤ E :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hdenR_pos : (0 : ℝ) < (M : ℝ) * (k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ) := by positivity
  have hdenE_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : 0 ≤ R / ((M : ℝ) * (k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) :=
      div_nonneg hR_nn hdenR_pos.le
    have h2 : 0 ≤ E / ((k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) :=
      div_nonneg hE_nn hdenE_pos.le
    linarith
  · have hR_le : R ≤ (L : ℝ) * ((M : ℝ) ^ 2 / 4) := by
      have hterm : ∀ u : Fin L, (rem u : ℝ) * ((M : ℝ) - (rem u : ℝ)) ≤ (M : ℝ) ^ 2 / 4 := by
        intro u
        nlinarith [sq_nonneg ((M : ℝ) - 2 * (rem u : ℝ))]
      calc
        R ≤ ∑ _ : Fin L, ((M : ℝ) ^ 2 / 4) := Finset.sum_le_sum fun u _ ↦ hterm u
        _ = (L : ℝ) * ((M : ℝ) ^ 2 / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hR_div : R / ((M : ℝ) * (k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) ≤
        (L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ) * (k : ℝ) ^ 2) := by
      calc
        R / ((M : ℝ) * (k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ))
            ≤ ((L : ℝ) * ((M : ℝ) ^ 2 / 4)) / ((M : ℝ) * (k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) :=
              div_le_div_of_nonneg_right hR_le hdenR_pos.le
        _ = (L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ) * (k : ℝ) ^ 2) := by
              rw [hM_cast]
              field_simp [hr_pos.ne', hr_sub.ne', hk_pos.ne', hs_pos.ne']
    have hE_le : E ≤ (k : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
      have hterm : ∀ (u : Fin L) (q : Fin (phiSize k L u)),
          ((data2ClosureSetAux k s r L hs2 hsr u q \
            data2SlotSetAux k s r L hs2 hsr u q).card : ℝ) ≤
            (r : ℝ) * ((r : ℝ) - 1) / 2 := by
        intro u q
        have hnat := data2ClosureDiff_le_half hs2 hsr u q
        have hcast : ((data2ClosureSetAux k s r L hs2 hsr u q \
            data2SlotSetAux k s r L hs2 hsr u q).card : ℝ) ≤
            ((r * (r - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hhalf : ((r * (r - 1) / 2 : ℕ) : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 1) / 2 := by
          have hdiv2 : ((r * (r - 1) / 2 : ℕ) : ℝ) * 2 ≤ (r * (r - 1) : ℕ) := by
            exact_mod_cast Nat.div_mul_le_self (r * (r - 1)) 2
          push_cast at hdiv2
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hdiv2
          linarith
        exact hcast.trans hhalf
      have hQ : L * (k / L) = k := Nat.mul_div_cancel' hdiv
      have hLQ : (L : ℝ) * ((k / L : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hQ
      calc
        E ≤ ∑ u : Fin L, ∑ _ : Fin (phiSize k L u), ((r : ℝ) * ((r : ℝ) - 1) / 2) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun q _ ↦ hterm u q
        _ = ∑ _ : Fin L, ((k / L : ℕ) : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, phiSize_eq_of_dvd hdiv u,
              nsmul_eq_mul]
        _ = (L : ℝ) * ((k / L : ℕ) : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        _ = (k : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by rw [hLQ]
    have hE_div : E / ((k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) ≤
        ((r : ℝ) - 1) / (2 * (s : ℝ) * (k : ℝ)) := by
      calc
        E / ((k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ))
            ≤ ((k : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) / 2)) / ((k : ℝ) ^ 2 * (s : ℝ) * (r : ℝ)) :=
              div_le_div_of_nonneg_right hE_le hdenE_pos.le
        _ = ((r : ℝ) - 1) / (2 * (s : ℝ) * (k : ℝ)) := by
              field_simp [hk_pos.ne', hs_pos.ne', hr_pos.ne']
    linarith

private lemma totalData2Bandwidth_example2 :
    totalData2Bandwidth 12 8 4 2 (by decide) (by decide) (by decide) = 672 := by
  rw [totalData2Bandwidth_def, Fin.sum_univ_eight]
  have hex := example2_dataRepairBandwidths
  have h0 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(0 : Fin 8).1, by decide⟩ (0 : Fin 8).2 = 80 := hex.1
  have h1 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(1 : Fin 8).1, by decide⟩ (1 : Fin 8).2 = 80 := hex.2.1
  have h2 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(2 : Fin 8).1, by decide⟩ (2 : Fin 8).2 = 80 := hex.2.2.1
  have h3 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(3 : Fin 8).1, by decide⟩ (3 : Fin 8).2 = 80 := hex.2.2.2.1
  have h4 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(4 : Fin 8).1, by decide⟩ (4 : Fin 8).2 = 90 := hex.2.2.2.2.1
  have h5 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(5 : Fin 8).1, by decide⟩ (5 : Fin 8).2 = 86 := hex.2.2.2.2.2.1
  have h6 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(6 : Fin 8).1, by decide⟩ (6 : Fin 8).2 = 86 := hex.2.2.2.2.2.2.1
  have h7 : data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨(7 : Fin 8).1, by decide⟩ (7 : Fin 8).2 = 90 := hex.2.2.2.2.2.2.2
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Explicit counterexample at `(n, k, s, L) = (12, 8, 4, 2)` refuting the upper bound
`\gamma^{sys} \le \gamma_{max}^{sys}`:
`avgData2BandwidthRatio = 21/32 = 1008/1536 > 983/1536 = gammaMaxSys2Paper`. -/
theorem lemma6_paper_counterexample_upper :
    gammaMaxSys2Paper 12 8 4 2 <
      avgData2BandwidthRatio 12 8 4 2 (by decide) (by decide) (by decide) := by
  have htot := totalData2Bandwidth_example2
  have havg : avgData2BandwidthRatio 12 8 4 2 (by decide) (by decide) (by decide) = 21 / 32 := by
    dsimp [avgData2BandwidthRatio]; rw [htot]; norm_num
  have hpaper : gammaMaxSys2Paper 12 8 4 2 = 983 / 1536 := by
    dsimp [gammaMaxSys2Paper, gammaMinSys2Paper]; rw [asymptoticRepairRatio_def]; norm_num
  rw [havg, hpaper]
  norm_num

/-- Explicit counterexample at `(n, k, s, L) = (57, 49, 8, 7)` (`r = 8`, `L \mid k`) refuting
`\gamma_{min}^{sys} \le \gamma^{sys}`: `M = 56 \mid psSize2` (`R = 0`) and `E \le 672 < 686`,
yielding `avgData2BandwidthRatio < gammaMinSys2Paper`. -/
theorem lemma6_paper_counterexample_lower :
    avgData2BandwidthRatio 57 49 8 7 (by decide) (by decide) (by decide) <
      gammaMinSys2Paper 57 49 8 7 := by
  have hexact := lemma6_exact_decomp (n := 57) (k := 49) (s := 8) (L := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only at hexact
  have hrem0 : ∀ u : Fin 7, psSize2 49 8 (57 - 49) 7 u % ((57 - 49) * ((57 - 49) - 1)) = 0 := by
    decide
  have hR0 : (∑ u : Fin 7,
      ((psSize2 49 8 (57 - 49) 7 u % ((57 - 49) * ((57 - 49) - 1)) : ℕ) : ℝ) *
        ((((57 - 49) * ((57 - 49) - 1) : ℕ) : ℝ) -
          ((psSize2 49 8 (57 - 49) 7 u % ((57 - 49) * ((57 - 49) - 1)) : ℕ) : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [hrem0 u]
    norm_num
  have hE_nat : (∑ u : Fin 7, ∑ q : Fin (phiSize 49 7 u),
      (data2ClosureSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q \
        data2SlotSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q).card) ≤ 672 := by
    have hinner : ∀ u : Fin 7,
        (∑ q : Fin (phiSize 49 7 u),
          (data2ClosureSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q \
            data2SlotSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q).card) ≤
          7 * min ((8 - (u.1 + 1)) * 8) (8 * (8 - 1) - (8 - (u.1 + 1)) * 8) := by
      intro u
      calc
        ∑ q : Fin (phiSize 49 7 u),
            (data2ClosureSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q \
              data2SlotSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q).card
            ≤ ∑ _ : Fin (phiSize 49 7 u),
                min ((8 - (u.1 + 1)) * 8) (8 * (8 - 1) - (8 - (u.1 + 1)) * 8) :=
              Finset.sum_le_sum fun q _ ↦ data2ClosureDiff_le_min (by decide) (by decide) u q
        _ = 7 * min ((8 - (u.1 + 1)) * 8) (8 * (8 - 1) - (8 - (u.1 + 1)) * 8) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                phiSize_eq_of_dvd (by decide : 7 ∣ 49) u, smul_eq_mul]
    calc
      ∑ u : Fin 7, ∑ q : Fin (phiSize 49 7 u),
          (data2ClosureSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q \
            data2SlotSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q).card
          ≤ ∑ u : Fin 7, 7 * min ((8 - (u.1 + 1)) * 8) (8 * (8 - 1) - (8 - (u.1 + 1)) * 8) :=
            Finset.sum_le_sum fun u _ ↦ hinner u
      _ = 672 := by decide
  have hE_real : (∑ u : Fin 7, ∑ q : Fin (phiSize 49 7 u),
      ((data2ClosureSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q \
        data2SlotSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q).card : ℝ)) ≤ 672 := by
    have hcast : (((∑ u : Fin 7, ∑ q : Fin (phiSize 49 7 u),
        (data2ClosureSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q \
          data2SlotSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q).card : ℕ) : ℝ)) ≤
        (672 : ℝ) := by exact_mod_cast hE_nat
    push_cast at hcast
    exact hcast
  rw [hexact, hR0, zero_div, add_zero]
  dsimp [gammaMinSys2Paper, gammaBaseSys2]
  have hdiv_le : (∑ u : Fin 7, ∑ q : Fin (phiSize 49 7 u),
      ((data2ClosureSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q \
        data2SlotSetAux 49 8 (57 - 49) 7 (by decide) (by decide) u q).card : ℝ)) /
      ((49 : ℝ) ^ 2 * (8 : ℝ) * ((57 - 49 : ℕ) : ℝ)) ≤
      672 / ((49 : ℝ) ^ 2 * (8 : ℝ) * ((57 - 49 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hE_real (by positivity)
  have hlt : (672 : ℝ) / ((49 : ℝ) ^ 2 * (8 : ℝ) * ((57 - 49 : ℕ) : ℝ)) <
      (((57 - 49 : ℕ) : ℝ) - 1) * ((7 : ℝ) - 3) /
        (2 * (49 : ℝ) * (8 : ℝ) * ((57 - 49 : ℕ) : ℝ)) := by
    norm_num
  linarith

/-- Asymptotic convergence: as `k \to \infty` along any sequence with `L \mid k`,
`\gamma^{sys} \to \gamma_\infty^{sys}(L)`. -/
theorem lemma6_tendsto {s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r) (hL1 : 1 ≤ L) (hLs : L < s)
    {k : ℕ → ℕ} (hk_lim : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hdiv : ∀ i, L ∣ k i) :
    Filter.Tendsto
      (fun i ↦ avgData2BandwidthRatio (k i + r) (k i) s L
        hs2 (by rw [Nat.add_sub_cancel_left]; exact hsr) hL1)
      Filter.atTop (nhds (gammaBaseSys2 s r L)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hterm1 : Filter.Tendsto
      (fun i ↦ ((L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ))) * ((k i : ℝ) ^ 2)⁻¹)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun x : ℕ ↦ (x : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have h0 : Filter.Tendsto
        (fun i ↦ ((L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ))) * ((k i : ℝ) ^ 2)⁻¹)
        Filter.atTop (nhds (((L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ))) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (hpow.comp hk_lim))
    rwa [mul_zero] at h0
  have hterm2 : Filter.Tendsto
      (fun i ↦ (((r : ℝ) - 1) / (2 * (s : ℝ))) * ((k i : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun i ↦ (((r : ℝ) - 1) / (2 * (s : ℝ))) * ((k i : ℝ))⁻¹)
        Filter.atTop (nhds ((((r : ℝ) - 1) / (2 * (s : ℝ))) * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_lim))
    rwa [mul_zero] at h0
  have hupper : Filter.Tendsto
      (fun i ↦ gammaBaseSys2 s r L +
        (L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ) * (k i : ℝ) ^ 2) +
        ((r : ℝ) - 1) / (2 * (s : ℝ) * (k i : ℝ)))
      Filter.atTop (nhds (gammaBaseSys2 s r L)) := by
    have hsum := (tendsto_const_nhds (x := gammaBaseSys2 s r L)).add (hterm1.add hterm2)
    rw [add_zero, add_zero] at hsum
    refine hsum.congr fun i ↦ ?_
    ring
  have hev : ∀ᶠ i in Filter.atTop, 1 ≤ k i :=
    hk_lim.eventually (Filter.eventually_ge_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hev] with i hi
    calc
      gammaBaseSys2 s r L = gammaBaseSys2 s ((k i + r) - k i) L := by
        rw [Nat.add_sub_cancel_left]
      _ ≤ avgData2BandwidthRatio (k i + r) (k i) s L hs2
          (by rw [Nat.add_sub_cancel_left]; exact hsr) hL1 :=
        (lemma6_bounds_repaired hi hs2 (by rw [Nat.add_sub_cancel_left]; exact hsr) hL1 hLs
          (hdiv i)).1
  · filter_upwards [hev] with i hi
    calc
      avgData2BandwidthRatio (k i + r) (k i) s L hs2
          (by rw [Nat.add_sub_cancel_left]; exact hsr) hL1
          ≤ gammaBaseSys2 s ((k i + r) - k i) L +
              (L : ℝ) * (((k i + r - k i : ℕ) : ℝ) - 1) / (4 * (s : ℝ) * (k i : ℝ) ^ 2) +
              (((k i + r - k i : ℕ) : ℝ) - 1) / (2 * (s : ℝ) * (k i : ℝ)) :=
            (lemma6_bounds_repaired hi hs2 (by rw [Nat.add_sub_cancel_left]; exact hsr) hL1 hLs
              (hdiv i)).2
      _ = gammaBaseSys2 s r L +
            (L : ℝ) * ((r : ℝ) - 1) / (4 * (s : ℝ) * (k i : ℝ) ^ 2) +
            ((r : ℝ) - 1) / (2 * (s : ℝ) * (k i : ℝ)) := by
            rw [Nat.add_sub_cancel_left]

/-- Concrete arithmetic-progression specialization along `k = (q + 1) * L` (`n = (q + 1) * L + r`),
where `L \mid k` holds automatically. -/
theorem lemma6_tendsto_mul {s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r) (hL1 : 1 ≤ L) (hLs : L < s) :
    Filter.Tendsto
      (fun q : ℕ ↦ avgData2BandwidthRatio ((q + 1) * L + r) ((q + 1) * L) s L
        hs2 (by rw [Nat.add_sub_cancel_left]; exact hsr) hL1)
      Filter.atTop (nhds (gammaBaseSys2 s r L)) := by
  let k : ℕ → ℕ := fun q ↦ (q + 1) * L
  have hk_lim : Filter.Tendsto k Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with q hq
    dsimp [k]
    have hmul : (q + 1) * 1 ≤ (q + 1) * L := Nat.mul_le_mul_left _ hL1
    omega
  have hdiv : ∀ q, L ∣ k q := fun q ↦ ⟨q + 1, by dsimp [k]; ring⟩
  exact lemma6_tendsto hs2 hsr hL1 hLs hk_lim hdiv

/-- Exact derivative of `\gamma_\infty^{sys}(L) = asymptoticRepairRatio s r L` at any `L > 0`
for `2 ≤ s`, `2 ≤ r`. -/
theorem lemma6_hasDerivAt {s r : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (asymptoticRepairRatio s r)
      (((3 * (r : ℝ) - 1) * L ^ 2 - (6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1)) /
        (6 * (s : ℝ) * ((r : ℝ) - 1) * L ^ 2)) L := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hL_ne : L ≠ 0 := ne_of_gt hL
  let A : ℝ := 3 * (r : ℝ) - 1
  let B : ℝ := 6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1
  let C : ℝ := 3 * (r : ℝ) - 6 * (s : ℝ)
  let D : ℝ := 6 * (s : ℝ) * ((r : ℝ) - 1)
  have hD_ne : D ≠ 0 := by positivity
  have hd_id : HasDerivAt (fun x : ℝ ↦ x) 1 L := hasDerivAt_id L
  have hd_inv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(L ^ 2)⁻¹) L := hasDerivAt_inv hL_ne
  have hd_num : HasDerivAt (fun x : ℝ ↦ A * x + C + B * x⁻¹)
      (A * 1 + 0 + B * (-(L ^ 2)⁻¹)) L :=
    ((hd_id.const_mul A).add (hasDerivAt_const L C)).add (hd_inv.const_mul B)
  have hd_div : HasDerivAt (fun x : ℝ ↦ (A * x + C + B * x⁻¹) / D)
      ((A * 1 + 0 + B * (-(L ^ 2)⁻¹)) / D) L :=
    hd_num.div_const D
  have hcongr : (fun x : ℝ ↦ (A * x + C + B * x⁻¹) / D) =ᶠ[nhds L]
      asymptoticRepairRatio s r := by
    filter_upwards [eventually_ne_nhds hL_ne] with x hx
    exact (asymptoticRepairRatio_eq_laurent hx hr_sub.ne').symm
  refine (hd_div.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  dsimp [A, B, D]
  field_simp [hL_ne, hs_pos.ne', hr_sub.ne']
  ring

/-- Derivative sign trichotomy around `optimalGroupParam s r` for `2 ≤ s`, `2 ≤ r`. -/
theorem lemma6_deriv_sign {s r : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r) {L : ℝ} (hL : 0 < L) :
    let d := ((3 * (r : ℝ) - 1) * L ^ 2 - (6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1)) /
      (6 * (s : ℝ) * ((r : ℝ) - 1) * L ^ 2)
    (optimalGroupParam s r < L → 0 < d) ∧
    (L < optimalGroupParam s r → d < 0) ∧
    (L = optimalGroupParam s r → d = 0) := by
  dsimp only
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hA_pos : (0 : ℝ) < 3 * (r : ℝ) - 1 := by linarith
  have hB_pos : (0 : ℝ) < 6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1 := by
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have hden_pos : (0 : ℝ) < 6 * (s : ℝ) * ((r : ℝ) - 1) * L ^ 2 := by positivity
  have hsq : optimalGroupParam s r ^ 2 =
      (6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1) / (3 * (r : ℝ) - 1) := by
    rw [optimalGroupParam_def]
    exact Real.sq_sqrt (by positivity)
  have hB_eq : 6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1 =
      (3 * (r : ℝ) - 1) * optimalGroupParam s r ^ 2 := by
    rw [hsq]
    field_simp [hA_pos.ne']
  have hopt_nn : 0 ≤ optimalGroupParam s r := Real.sqrt_nonneg _
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have hsq_lt : optimalGroupParam s r ^ 2 < L ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg hopt_nn, abs_of_pos hL]
      exact hgt)
    have hnum_pos : (0 : ℝ) < (3 * (r : ℝ) - 1) * L ^ 2 - (6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1) := by
      rw [hB_eq]
      nlinarith
    exact div_pos hnum_pos hden_pos
  · have hsq_lt : L ^ 2 < optimalGroupParam s r ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hL, abs_of_nonneg hopt_nn]
      exact hlt)
    have hnum_neg : (3 * (r : ℝ) - 1) * L ^ 2 - (6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1) < 0 := by
      rw [hB_eq]
      nlinarith
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  · rw [heq, hB_eq, sub_self, zero_div]

/-- Unique global minimum of `asymptoticRepairRatio s r` on `(0, \infty)` at
`optimalGroupParam s r = \sqrt{(6s^2 - 6s + 1)/(3r - 1)}` for `2 ≤ s`, `2 ≤ r`. -/
theorem lemma6_global_min {s r : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r) {L : ℝ} (hL : 0 < L) :
    asymptoticRepairRatio s r L - asymptoticRepairRatio s r (optimalGroupParam s r) =
      ((3 * (r : ℝ) - 1) * (L - optimalGroupParam s r) ^ 2) /
        (6 * (s : ℝ) * ((r : ℝ) - 1) * L) ∧
    asymptoticRepairRatio s r (optimalGroupParam s r) ≤ asymptoticRepairRatio s r L ∧
    (asymptoticRepairRatio s r L = asymptoticRepairRatio s r (optimalGroupParam s r) ↔
      L = optimalGroupParam s r) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hA_pos : (0 : ℝ) < 3 * (r : ℝ) - 1 := by linarith
  have hB_pos : (0 : ℝ) < 6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1 := by
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have hopt_pos : 0 < optimalGroupParam s r := Real.sqrt_pos.mpr (by positivity)
  have hsq : optimalGroupParam s r ^ 2 =
      (6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1) / (3 * (r : ℝ) - 1) := by
    rw [optimalGroupParam_def]
    exact Real.sq_sqrt (by positivity)
  have hB_eq : 6 * (s : ℝ) ^ 2 - 6 * (s : ℝ) + 1 =
      (3 * (r : ℝ) - 1) * optimalGroupParam s r ^ 2 := by
    rw [hsq]
    field_simp [hA_pos.ne']
  have hexcess : asymptoticRepairRatio s r L - asymptoticRepairRatio s r (optimalGroupParam s r) =
      ((3 * (r : ℝ) - 1) * (L - optimalGroupParam s r) ^ 2) /
        (6 * (s : ℝ) * ((r : ℝ) - 1) * L) := by
    rw [asymptoticRepairRatio_eq_laurent hL.ne' hr_sub.ne',
      asymptoticRepairRatio_eq_laurent hopt_pos.ne' hr_sub.ne', hB_eq]
    field_simp [hL.ne', hopt_pos.ne', hs_pos.ne', hr_sub.ne']
    ring
  have hden_pos : (0 : ℝ) < 6 * (s : ℝ) * ((r : ℝ) - 1) * L := by positivity
  refine ⟨hexcess, ?_, ?_⟩
  · have hnn : 0 ≤ ((3 * (r : ℝ) - 1) * (L - optimalGroupParam s r) ^ 2) /
        (6 * (s : ℝ) * ((r : ℝ) - 1) * L) := by positivity
    linarith
  · constructor
    · intro heq
      have hzero : ((3 * (r : ℝ) - 1) * (L - optimalGroupParam s r) ^ 2) /
          (6 * (s : ℝ) * ((r : ℝ) - 1) * L) = 0 := by linarith
      rw [div_eq_zero_iff] at hzero
      rcases hzero with hnum | hden
      · rw [mul_eq_zero] at hnum
        rcases hnum with hA | hsq0
        · linarith
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · linarith
    · intro heq
      rw [heq]

end DataBandwidth2

/-! ### Complete benchmark evaluations and non-vacuity realizations for Examples 1 & 5 -/

section ExampleBenchmarks

/-- Exact total and average repair bandwidths for `\mathcal{C}_2(12, 8, 16, 2)`:
data total `672`, parity total `256`, overall total `928`, and ratios `21/32`, `1/2`, `29/48`. -/
theorem example2_avgBandwidths :
    totalData2Bandwidth 12 8 4 2 (by decide) (by decide) (by decide) = 672 ∧
    totalParity2Bandwidth 12 8 4 2 (by decide) (by decide) = 256 ∧
    totalRepair2Bandwidth 12 8 4 2 (by decide) (by decide) (by decide) = 928 ∧
    avgData2BandwidthRatio 12 8 4 2 (by decide) (by decide) (by decide) = 21 / 32 ∧
    avgParity2BandwidthRatio 12 8 4 2 (by decide) (by decide) = 1 / 2 ∧
    avgRepair2BandwidthRatio 12 8 4 2 (by decide) (by decide) (by decide) = 29 / 48 := by
  have hdata := totalData2Bandwidth_example2
  have hpar : totalParity2Bandwidth 12 8 4 2 (by decide) (by decide) = 256 := by
    rw [totalParity2Bandwidth_def, Fin.sum_univ_four]
    have hex := example2_parityRepairBandwidths
    have h0 : parity2RepairBandwidth 12 8 4 2 (by decide) (by decide)
        ⟨8 + (0 : Fin 4).1, by decide⟩ (by decide) = 64 := hex.1
    have h1 : parity2RepairBandwidth 12 8 4 2 (by decide) (by decide)
        ⟨8 + (1 : Fin 4).1, by decide⟩ (by decide) = 64 := hex.2.1
    have h2 : parity2RepairBandwidth 12 8 4 2 (by decide) (by decide)
        ⟨8 + (2 : Fin 4).1, by decide⟩ (by decide) = 64 := hex.2.2.1
    have h3 : parity2RepairBandwidth 12 8 4 2 (by decide) (by decide)
        ⟨8 + (3 : Fin 4).1, by decide⟩ (by decide) = 64 := hex.2.2.2
    rw [h0, h1, h2, h3]
  have htot : totalRepair2Bandwidth 12 8 4 2 (by decide) (by decide) (by decide) = 928 := by
    rw [totalRepair2Bandwidth_eq_add, hdata, hpar]
  refine ⟨hdata, hpar, htot, ?_, ?_, ?_⟩
  · dsimp [avgData2BandwidthRatio]; rw [hdata]; norm_num
  · dsimp [avgParity2BandwidthRatio]; rw [hpar]; norm_num
  · dsimp [avgRepair2BandwidthRatio]; rw [htot]; norm_num

private lemma dataRepairBandwidth_example1_aux (t : Fin 11) (ht : t.1 < 6) :
    dataRepairBandwidth 11 6 4 2 (by decide) (by decide) t =
      6 * 1 +
        ∑ y : Fin (4 - 1),
          piggyback1TermCount 11 6 4 2
            ⟨(t.1 * (4 - 1) + y.1) % (11 - 6 - 1), Nat.mod_lt _ (by decide)⟩
            ⟨0, by decide⟩ := by
  have hmem : t ∈ phiSet 11 2 ⟨0, by decide⟩ := by
    have hoff0 : phiOffset 11 2 (⟨0, by decide⟩ : Fin 2).1 = 0 := by decide
    have hoff1 : phiOffset 11 2 ((⟨0, by decide⟩ : Fin 2).1 + 1) = 6 := by decide
    rw [mem_phiSet_iff, hoff0, hoff1]
    omega
  have hβ : phiPartOf (by decide : 1 ≤ 2) t = ⟨0, by decide⟩ := phiPartOf_eq_of_mem _ hmem
  rw [dataRepairBandwidth_def]
  change 6 * ((phiPartOf (by decide : 1 ≤ 2) t).1 + 1) +
    ∑ y : Fin (4 - ((phiPartOf (by decide : 1 ≤ 2) t).1 + 1)),
      piggyback1TermCount 11 6 4 2
        (dataPiggybackIdx 11 6 4 2 (by decide) (by decide) t y)
        (phiPartOf (by decide : 1 ≤ 2) t) = _
  congr 1
  · rw [hβ]
  · refine Finset.sum_bij (fun y _ ↦ ⟨y.1, Nat.lt_of_lt_of_eq y.2 (by rw [hβ])⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, by
          have hy : y.1 < 4 - ((⟨0, by decide⟩ : Fin 2).1 + 1) := y.2
          rw [← hβ] at hy
          exact hy⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun y _ ↦ ?_)
    have hidx : dataPiggybackIdx 11 6 4 2 (by decide) (by decide) t y =
        ⟨(t.1 * (4 - 1) + y.1) % (11 - 6 - 1), Nat.mod_lt _ (by decide)⟩ := by
      ext
      rw [dataPiggybackIdx_def]
      dsimp only
      have hlt : (phiPartOf (by decide : 1 ≤ 2) t).1 < 2 - 1 := by
        rw [hβ]
        decide
      rw [ite_eq_left hlt]
      dsimp only
      have h1 : t.1 - phiOffset 11 2 (phiPartOf (by decide : 1 ≤ 2) t).1 = t.1 := by
        rw [hβ, phiOffset_zero]
        rfl
      have h2 : 4 - ((phiPartOf (by decide : 1 ≤ 2) t).1 + 1) = 4 - 1 := by
        rw [hβ]
      rw [localIndexOf_val, h1]
      exact congrArg (fun x ↦ (t.1 * x + y.1) % (11 - 6 - 1)) h2
    rw [hidx]
    exact congrArg (piggyback1TermCount 11 6 4 2 _) hβ

/-- Exact single-node repair bandwidths for all 11 nodes of `\mathcal{C}_1(11, 6, 4, 2)`:
data nodes `0..5` have bandwidths `20, 20, 19, 19, 20, 20` and parity nodes `6..10` have exact
algorithm bandwidths `18, 24, 22, 21, 23` (summing to `226`). -/
theorem example1_nodeRepairBandwidths :
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨0, by decide⟩ = 20 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨1, by decide⟩ = 20 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨2, by decide⟩ = 19 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨3, by decide⟩ = 19 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨4, by decide⟩ = 20 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨5, by decide⟩ = 20 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨6, by decide⟩ = 18 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨7, by decide⟩ = 24 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨8, by decide⟩ = 22 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨9, by decide⟩ = 21 ∧
    nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) ⟨10, by decide⟩ = 23 := by
  have hd_eq (t : Fin 11) (ht : t.1 < 6) :
      nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) t =
        6 * 1 + ∑ y : Fin (4 - 1), piggyback1TermCount 11 6 4 2
          ⟨(t.1 * (4 - 1) + y.1) % (11 - 6 - 1), Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩ := by
    rw [nodeRepairBandwidth_def, ite_eq_left ht, dataRepairBandwidth_example1_aux t ht]
  have hp (t : Fin 11) (ht : ¬ t.1 < 6) :
      nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) t =
        parityRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) t := by
    rw [nodeRepairBandwidth_def, ite_eq_right ht]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_eq ⟨0, by decide⟩ (by decide)]; decide
  · rw [hd_eq ⟨1, by decide⟩ (by decide)]; decide
  · rw [hd_eq ⟨2, by decide⟩ (by decide)]; decide
  · rw [hd_eq ⟨3, by decide⟩ (by decide)]; decide
  · rw [hd_eq ⟨4, by decide⟩ (by decide)]; decide
  · rw [hd_eq ⟨5, by decide⟩ (by decide)]; decide
  · rw [hp ⟨6, by decide⟩ (by decide)]; decide
  · rw [hp ⟨7, by decide⟩ (by decide)]; decide
  · rw [hp ⟨8, by decide⟩ (by decide)]; decide
  · rw [hp ⟨9, by decide⟩ (by decide)]; decide
  · rw [hp ⟨10, by decide⟩ (by decide)]; decide

/-- Joint non-vacuity realization of `\mathcal{C}_1(11, 6, 4, 2)` over `ZMod p` for every prime
`p ≥ 11` using `rsBaseCode p 11 6`: establishes `(11, 6)` MDS array code property, dimension `24`,
and linear exact repairability for all 11 nodes with exact bandwidths
`20, 20, 19, 19, 20, 20, 18, 24, 22, 21, 23`. -/
theorem example1_rs_hasLinearRepair {p : ℕ} [Fact (Nat.Prime p)] (hnp : 11 ≤ p) :
    let hMDS : TauCeti.IsMDS (rsBaseCode p 11 6) :=
      isMDS_rsBaseCode (by decide) (by decide) hnp
    let hdim : Module.finrank (ZMod p) (rsBaseCode p 11 6) = 6 :=
      finrank_rsBaseCode (by decide) hnp
    let C := code1 4 2 hMDS hdim
    TauCeti.IsMDSArrayCode C 6 ∧
      Module.finrank (ZMod p) C = 24 ∧
      ∀ t : Fin 11,
        ∃ β : ({t}ᶜ : Set (Fin 11)) → ℕ,
          TauCeti.HasLinearRepair C t {t}ᶜ β ∧
          ∑ i : ({t}ᶜ : Set (Fin 11)), β i =
            nodeRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) t := by
  intro hMDS hdim C
  refine ⟨isMDSArrayCode_code1 4 2 hMDS hdim, finrank_code1 4 2 hMDS hdim, fun t ↦ ?_⟩
  exact code1_hasLinearRepair hMDS hdim (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) t

end ExampleBenchmarks

end Papers.arxiv_2209_09691
