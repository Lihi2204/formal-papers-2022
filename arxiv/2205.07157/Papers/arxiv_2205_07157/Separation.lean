module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Separating the Online and
   Offline DP-Chromatic Numbers", arXiv:2205.07157, https://arxiv.org/abs/2205.07157, DOI:
   https://doi.org/10.37236/11548. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_07157.OfflineUpperBound
public import Papers.arxiv_2205_07157.OnlineLowerBound

/-!
# Arbitrary Separation of Online and Offline DP-Chromatic Numbers

Combines the offline DP-chromatic upper bound (`Papers.arxiv_2205_07157.OfflineUpperBound`) and
the online paintability lower bound (`Papers.arxiv_2205_07157.OnlineLowerBound`) to establish the
main separation theorems of Peter Bradshaw, *Separating the Online and Offline DP-Chromatic
Numbers*, under standard Lean axioms:

* `dpChromaticNumber_add_le_paintNumber` and `paintNumber_sub_dpChromaticNumber_ge`:
  $\chi_{\mathrm{P}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ for all $t \ge 1$.
* `dpChromaticNumber_add_le_dpPaintNumber` and `dpPaintNumber_sub_dpChromaticNumber_ge`:
  $\chi_{\mathrm{DPP}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ for all $t \ge 1$.
* `int_paintNumber_sub_dpChromaticNumber_ge` and `int_dpPaintNumber_sub_dpChromaticNumber_ge`:
  integer-valued separation inequalities avoiding truncated natural-number subtraction.
* `mainGraph_coloring_hierarchy`: full coloring hierarchy on $G_t$.
* `exists_graph_separating_paint_and_dpChromatic`: for every $t \in \mathbb{N}$, existence of a
  finite graph separating both $\chi_{\mathrm{P}}$ and $\chi_{\mathrm{DPP}}$ from
  $\chi_{\mathrm{DP}}$ by at least $t$.
* `nonvacuity_witness_one` and `cycleGraph_four_opposite_gap`: non-vacuity verification at $t = 1$
  and explicit small-graph comparison $\chi_{\mathrm{P}}(C_4) = 2 < 3 = \chi_{\mathrm{DP}}(C_4)$.

## Main declarations

* `dpChromaticNumber_add_le_paintNumber`, `dpChromaticNumber_add_le_dpPaintNumber`
* `paintNumber_sub_dpChromaticNumber_ge`, `dpPaintNumber_sub_dpChromaticNumber_ge`
* `int_paintNumber_sub_dpChromaticNumber_ge`, `int_dpPaintNumber_sub_dpChromaticNumber_ge`
* `mainGraph_coloring_hierarchy`, `exists_graph_separating_paint_and_dpChromatic`
* `nonvacuity_witness_one`, `cycleGraph_four_opposite_gap`

## Source correspondence

Formalized from `arXiv:2205.07157` (`DP_DPP_9-19.tex`):
* `DP_DPP_9-19.tex:51,96-97,103-104` — `dpChromaticNumber_add_le_paintNumber`,
  `dpChromaticNumber_add_le_dpPaintNumber`, `paintNumber_sub_dpChromaticNumber_ge`,
  `dpPaintNumber_sub_dpChromaticNumber_ge`, `int_paintNumber_sub_dpChromaticNumber_ge`,
  `int_dpPaintNumber_sub_dpChromaticNumber_ge`, `mainGraph_coloring_hierarchy`,
  `exists_graph_separating_paint_and_dpChromatic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07157

open SimpleGraph

/-! ### 1. Main Separation Theorems for $G_t$ -/

section Separation

/-- For `1 ≤ t`, $\chi_{\mathrm{DP}}(G_t) + t \le \chi_{\mathrm{P}}(G_t)$. -/
theorem dpChromaticNumber_add_le_paintNumber {t : ℕ} (ht : 1 ≤ t) :
    (mainGraph t).dpChromaticNumber + t ≤ (mainGraph t).paintNumber := by
  have hup := dpChromaticNumber_mainGraph_le ht
  have hlo := kVal_lt_paintNumber_mainGraph ht
  have hlt := two_mul_lt_kVal t
  omega

/-- For `1 ≤ t`, $\chi_{\mathrm{DP}}(G_t) + t \le \chi_{\mathrm{DPP}}(G_t)$. -/
theorem dpChromaticNumber_add_le_dpPaintNumber {t : ℕ} (ht : 1 ≤ t) :
    (mainGraph t).dpChromaticNumber + t ≤ (mainGraph t).dpPaintNumber :=
  (dpChromaticNumber_add_le_paintNumber ht).trans (mainGraph t).paintNumber_le_dpPaintNumber

/-- For `1 ≤ t`, $\chi_{\mathrm{P}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ in `ℕ`. -/
theorem paintNumber_sub_dpChromaticNumber_ge {t : ℕ} (ht : 1 ≤ t) :
    t ≤ (mainGraph t).paintNumber - (mainGraph t).dpChromaticNumber := by
  have h := dpChromaticNumber_add_le_paintNumber ht
  omega

/-- For `1 ≤ t`, $\chi_{\mathrm{DPP}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ in `ℕ`. -/
theorem dpPaintNumber_sub_dpChromaticNumber_ge {t : ℕ} (ht : 1 ≤ t) :
    t ≤ (mainGraph t).dpPaintNumber - (mainGraph t).dpChromaticNumber := by
  have h := dpChromaticNumber_add_le_dpPaintNumber ht
  omega

/-- For `1 ≤ t`, $\chi_{\mathrm{P}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ in `ℤ`. -/
theorem int_paintNumber_sub_dpChromaticNumber_ge {t : ℕ} (ht : 1 ≤ t) :
    (t : ℤ) ≤ ((mainGraph t).paintNumber : ℤ) - ((mainGraph t).dpChromaticNumber : ℤ) := by
  have h := dpChromaticNumber_add_le_paintNumber ht
  omega

/-- For `1 ≤ t`, $\chi_{\mathrm{DPP}}(G_t) - \chi_{\mathrm{DP}}(G_t) \ge t$ in `ℤ`. -/
theorem int_dpPaintNumber_sub_dpChromaticNumber_ge {t : ℕ} (ht : 1 ≤ t) :
    (t : ℤ) ≤ ((mainGraph t).dpPaintNumber : ℤ) - ((mainGraph t).dpChromaticNumber : ℤ) := by
  have h := dpChromaticNumber_add_le_dpPaintNumber ht
  omega

/-- Full coloring parameter chain on `mainGraph t` for `1 ≤ t`:
$\mathrm{ch}(G_t) \le \chi_{\mathrm{DP}}(G_t)$,
$\chi_{\mathrm{DP}}(G_t) + t \le \chi_{\mathrm{P}}(G_t) \le \chi_{\mathrm{DPP}}(G_t)$. -/
theorem mainGraph_coloring_hierarchy {t : ℕ} (ht : 1 ≤ t) :
    (mainGraph t).listChromaticNumber ≤ (mainGraph t).dpChromaticNumber ∧
      (mainGraph t).dpChromaticNumber + t ≤ (mainGraph t).paintNumber ∧
      (mainGraph t).paintNumber ≤ (mainGraph t).dpPaintNumber :=
  ⟨(mainGraph t).listChromaticNumber_le_dpChromaticNumber,
    dpChromaticNumber_add_le_paintNumber ht,
    (mainGraph t).paintNumber_le_dpPaintNumber⟩

/-- Affirmative answer to the question of Kim, Kostochka, Li, and Zhu: for every `t : ℕ`, there
exists a finite simple graph `G` satisfying both `G.dpChromaticNumber + t ≤ G.paintNumber` and
`G.dpChromaticNumber + t ≤ G.dpPaintNumber`. -/
theorem exists_graph_separating_paint_and_dpChromatic (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.dpChromaticNumber + t ≤ G.paintNumber ∧
      G.dpChromaticNumber + t ≤ G.dpPaintNumber := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨MainVertex 1, inferInstance, mainGraph 1, ?_, ?_⟩
    · have h := dpChromaticNumber_add_le_paintNumber (t := 1) le_rfl
      omega
    · have h := dpChromaticNumber_add_le_dpPaintNumber (t := 1) le_rfl
      omega
  · exact ⟨MainVertex t, inferInstance, mainGraph t,
      dpChromaticNumber_add_le_paintNumber ht,
      dpChromaticNumber_add_le_dpPaintNumber ht⟩

end Separation

/-! ### 2. Joint Non-Vacuity at $t = 1$ and $C_4$ Opposite-Sign Witness -/

section Witnesses

/-- Concrete non-vacuity witness at `t = 1`: `MainVertex 1` is nonempty, `mainGraph 1` has at
least one edge, `(mainGraph 1).dpChromaticNumber ≤ 256 < (mainGraph 1).paintNumber`, and both
separations hold with gap at least `1`. -/
theorem nonvacuity_witness_one :
    Nonempty (MainVertex 1) ∧
      (∃ u v : MainVertex 1, (mainGraph 1).Adj u v) ∧
      (mainGraph 1).dpChromaticNumber ≤ 256 ∧
      256 < (mainGraph 1).paintNumber ∧
      (mainGraph 1).dpChromaticNumber + 1 ≤ (mainGraph 1).paintNumber ∧
      (mainGraph 1).dpChromaticNumber + 1 ≤ (mainGraph 1).dpPaintNumber := by
  have hk1 : kVal 1 = 256 := by
    rw [kVal_def]
    decide
  have h2m : kVal 1 - 2 * 1 = 254 := by
    rw [hk1]
  let y₀ : Fin (kVal 1 - 2 * 1) := ⟨0, by rw [h2m]; decide⟩
  let τ₀ : CopyTuple 1 := fun _ ↦ ⟨0, by rw [hk1]; decide⟩
  let u₀ : GadgetU 1 (kVal 1) := (⟨0, by rw [hk1]; decide⟩, 0)
  have hadj : (mainGraph 1).Adj (.inl (τ₀, .inl u₀)) (.inr y₀) :=
    (mainGraph_adj_inl_inl_inr 1 τ₀ u₀ y₀).mpr trivial
  have hup := dpChromaticNumber_mainGraph_le (t := 1) le_rfl
  have hlo := kVal_lt_paintNumber_mainGraph (t := 1) le_rfl
  rw [hk1] at hup hlo
  exact ⟨⟨.inr y₀⟩, ⟨_, _, hadj⟩, hup, hlo,
    dpChromaticNumber_add_le_paintNumber le_rfl,
    dpChromaticNumber_add_le_dpPaintNumber le_rfl⟩

/-- Small-graph witness of the opposite inequality sign: on `cycleGraph 4` ($C_4$),
$\chi_{\mathrm{P}}(C_4) = 2 < 3 = \chi_{\mathrm{DP}}(C_4)$. -/
theorem cycleGraph_four_opposite_gap :
    (cycleGraph 4).paintNumber < (cycleGraph 4).dpChromaticNumber := by
  rw [paintNumber_cycleGraph_four, dpChromaticNumber_cycleGraph_four]
  decide

end Witnesses

end Papers.arxiv_2205_07157
