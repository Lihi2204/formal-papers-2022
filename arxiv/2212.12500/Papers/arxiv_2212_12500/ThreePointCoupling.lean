module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v1,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/


public import Papers.arxiv_2212_12500.Defs
public import Papers.arxiv_2212_12500.SupportReduction

import PaperLib.Analysis.Convex.Majorization
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Quantile-Coupling Lower Bound (`arxiv-2212.12500`)

Formalizes the rearrangement / Karamata quantile-coupling lower bound on `[0, 1/2]`
(`quantile_coupling_lower_bound`), reducing any finite distribution supported on `[0, 1/2] ∪ {1}`
to a pair of measures `(m₀, r₀)` of masses `1 - 2a` and `a` (`UCconj.tex:333-360`, `Claim`),
under standard Lean axioms.

## Main declarations

* `quantile_coupling_lower_bound`: constructs feasible measures `(m₀, r₀, a)` on `[0, 1/2]` whose
  variational objective lower-bounds `discreteSawinGap α w p r`.

## Source correspondence

* `UCconj.tex:333-360` (`Claim`): `quantile_coupling_lower_bound`.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory

section QuantileCouplingBound

private lemma abel1d_sum {k : ℕ} (a b : Fin (k + 1) → ℝ) :
    (∑ i : Fin (k + 1),
      (a i - (if _h : 0 < (i : ℕ) then a ⟨i - 1, by omega⟩ else 0)) * b i) =
      (∑ i : Fin k, a i.castSucc * (b i.castSucc - b i.succ)) +
        a (Fin.last k) * b (Fin.last k) := by
  have hsub : (∑ i : Fin (k + 1),
      (if _h : 0 < (i : ℕ) then a ⟨i - 1, by omega⟩ else 0) * b i) =
      ∑ x : Fin k, a x.castSucc * b x.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ by
      have hpos : 0 < (x.succ : ℕ) := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte]; rfl
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [Fin.sum_univ_castSucc (fun i ↦ a i * b i), hsub, Finset.sum_sub_distrib]
  ring

private lemma abel2d_sum {k : ℕ} (D G : Fin (k + 1) → Fin (k + 1) → ℝ) :
    let mass : Fin (k + 1) → Fin (k + 1) → ℝ := fun i j ↦
      D i j - (if _h : 0 < (i : ℕ) then D ⟨i - 1, by omega⟩ j else 0) -
        (if _h : 0 < (j : ℕ) then D i ⟨j - 1, by omega⟩ else 0) +
        (if _h : 0 < (i : ℕ) ∧ 0 < (j : ℕ) then
          D ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ else 0)
    (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), mass i j * G i j) =
      (∑ i : Fin k, ∑ j : Fin k, D i.castSucc j.castSucc *
        (G i.castSucc j.castSucc + G i.succ j.succ -
          G i.succ j.castSucc - G i.castSucc j.succ)) +
      (∑ i : Fin k, D i.castSucc (Fin.last k) *
        (G i.castSucc (Fin.last k) - G i.succ (Fin.last k))) +
      (∑ j : Fin k, D (Fin.last k) j.castSucc *
        (G (Fin.last k) j.castSucc - G (Fin.last k) j.succ)) +
      D (Fin.last k) (Fin.last k) * G (Fin.last k) (Fin.last k) := by
  intro mass
  have hinner : ∀ i : Fin (k + 1),
      (∑ j : Fin (k + 1), mass i j * G i j) =
        (∑ j : Fin k, (D i j.castSucc -
            (if _h : 0 < (i : ℕ) then D ⟨i - 1, by omega⟩ j.castSucc else 0)) *
          (G i j.castSucc - G i j.succ)) +
        (D i (Fin.last k) -
            (if _h : 0 < (i : ℕ) then D ⟨i - 1, by omega⟩ (Fin.last k) else 0)) *
          G i (Fin.last k) := fun i ↦ by
    let a : Fin (k + 1) → ℝ := fun j ↦
      D i j - (if _h : 0 < (i : ℕ) then D ⟨i - 1, by omega⟩ j else 0)
    have hm : ∀ j : Fin (k + 1),
        mass i j = a j - (if _h : 0 < (j : ℕ) then a ⟨j - 1, by omega⟩ else 0) := fun j ↦ by
      dsimp only [mass, a]
      by_cases hi : 0 < (i : ℕ) <;> by_cases hj : 0 < (j : ℕ) <;> simp [hi, hj]; ring
    simp_rw [hm]; exact abel1d_sum a (G i)
  simp_rw [hinner, Finset.sum_add_distrib]
  have hcol : ∀ j : Fin k,
      (∑ i : Fin (k + 1),
        (D i j.castSucc - (if _h : 0 < (i : ℕ) then D ⟨i - 1, by omega⟩ j.castSucc else 0)) *
          (G i j.castSucc - G i j.succ)) =
      (∑ i : Fin k, D i.castSucc j.castSucc *
        (G i.castSucc j.castSucc + G i.succ j.succ -
          G i.succ j.castSucc - G i.castSucc j.succ)) +
        D (Fin.last k) j.castSucc *
          (G (Fin.last k) j.castSucc - G (Fin.last k) j.succ) := fun j ↦ by
    rw [abel1d_sum (fun i ↦ D i j.castSucc) (fun i ↦ G i j.castSucc - G i j.succ)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_comm]
  simp_rw [hcol, Finset.sum_add_distrib]
  rw [Finset.sum_comm, abel1d_sum (fun i ↦ D i (Fin.last k)) (fun i ↦ G i (Fin.last k))]
  ring

private lemma min_diff_cutoff_le {a₀ a₁ b₀ b₁ c : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    min (min a₁ c) (min b₁ c) - min (min a₀ c) (min b₁ c) -
      min (min a₁ c) (min b₀ c) + min (min a₀ c) (min b₀ c) ≤
    min a₁ b₁ - min a₀ b₁ - min a₁ b₀ + min a₀ b₀ := by
  have hid : ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ ≤ u₁ → v₀ ≤ v₁ →
      min u₁ v₁ - min u₀ v₁ - min u₁ v₀ + min u₀ v₀ = max 0 (min u₁ v₁ - max u₀ v₀) := by
    intro u₀ u₁ v₀ v₁ hu hv
    rcases le_total u₀ v₀ with h0 | h0 <;> rcases le_total u₁ v₁ with h1 | h1 <;>
      rcases le_total u₁ v₀ with h2 | h2 <;> rcases le_total u₀ v₁ with h3 | h3 <;>
      simp only [min_def, max_def, h0, h1, h2, h3, ↓reduceIte] <;> split_ifs <;> linarith
  rw [hid a₀ a₁ b₀ b₁ ha hb, hid (min a₀ c) (min a₁ c) (min b₀ c) (min b₁ c)
    (min_le_min_right c ha) (min_le_min_right c hb),
    show min (min a₁ c) (min b₁ c) = min (min a₁ b₁) c by
      simp only [min_assoc]; rw [min_left_comm c b₁ c, min_self],
    ← min_max_distrib_right a₀ b₀ c]
  rcases le_total (min a₁ b₁) c with h1 | h1 <;> rcases le_total (max a₀ b₀) c with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, max_eq_left (sub_nonpos.2 h1)]; exact le_max_left 0 _
  · rw [min_eq_right h1, min_eq_left h2]; exact max_le_max_left 0 (by linarith)
  · rw [min_eq_right h1, min_eq_right h2, sub_self, max_self]; exact le_max_left 0 _

theorem quantile_coupling_lower_bound {n : ℕ} {α c : ℝ}
    (hα₀ : 0 ≤ α) (hc₁ : c ≤ 39 / 100) (w p r : Fin n → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1})
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1})
    (hmarg : ∀ x : ℝ, (Finset.univ.filter fun i ↦ p i = x).sum w =
      (Finset.univ.filter fun i ↦ r i = x).sum w)
    (hexp : ∑ i, w i * p i ≤ c) :
    ∃ (m₀ r₀ : FiniteMeasure (Set.Icc (0 : ℝ) (1 / 2))) (a : ℝ),
      0 ≤ a ∧ a ≤ c ∧ (m₀.mass : ℝ) = 1 - 2 * a ∧ (r₀.mass : ℝ) = a ∧
      (∫ x : Set.Icc (0 : ℝ) (1 / 2), (x : ℝ) ∂m₀) +
        (∫ x : Set.Icc (0 : ℝ) (1 / 2), (x : ℝ) ∂r₀) + a ≤ c ∧
      (1 - α) * (∫ x : Set.Icc (0 : ℝ) (1 / 2), ∫ y : Set.Icc (0 : ℝ) (1 / 2),
          binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(m₀ + r₀) ∂(m₀ + r₀)) +
        α * (∫ x : Set.Icc (0 : ℝ) (1 / 2), minHalfBinEntropy (2 * (x : ℝ)) ∂m₀) -
        (∫ x : Set.Icc (0 : ℝ) (1 / 2), binEntropy₂ (x : ℝ) ∂(m₀ + r₀)) ≤
        discreteSawinGap α w p r := by
  classical
  set a : ℝ := (Finset.univ.filter fun i ↦ p i = 1).sum w
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hw₀ i
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).elim (·.1) (fun h ↦ h ▸ by norm_num)
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ (hr i).elim (·.1) (fun h ↦ h ▸ by norm_num)
  have hp_le1 : ∀ i, p i ≤ 1 := fun i ↦ (hp i).elim (·.2.trans (by norm_num)) (·.le)
  have hr_le1 : ∀ i, r i ≤ 1 := fun i ↦ (hr i).elim (·.2.trans (by norm_num)) (·.le)
  have ha_le_c : a ≤ c := by
    rw [show a = ∑ i, if p i = 1 then w i else 0 from Finset.sum_filter _ _]
    exact (Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h <;> [rw [h, mul_one]; exact mul_nonneg (hw₀ i) (hp_nn i)]).trans hexp
  have ha_half : 2 * a ≤ 1 := by linarith
  let vals : Finset ℝ :=
    insert (0 : ℝ) (((Finset.univ.image p) ∪ (Finset.univ.image r)).filter (· ≤ 1 / 2))
  have hk_eq : vals.card = (vals.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.2 ⟨0, Finset.mem_insert_self 0 _⟩)).symm
  set k : ℕ := vals.card - 1
  let xsEmb : Fin (k + 1) ↪o ℝ := vals.orderEmbOfFin hk_eq
  let xs : Fin (k + 1) → ℝ := xsEmb
  have hxs_mono : Monotone xs := xsEmb.monotone
  have hxs_inj : Function.Injective xs := xsEmb.injective
  have hxs_mem : ∀ i : Fin (k + 1), xs i ∈ Set.Icc (0 : ℝ) (1 / 2) := fun i ↦ by
    rcases Finset.mem_insert.1 (vals.orderEmbOfFin_mem hk_eq i) with h0 | hmem
    · rw [show xs i = 0 from h0]; exact ⟨le_rfl, by norm_num⟩
    · rw [Finset.mem_filter] at hmem
      rcases Finset.mem_union.1 hmem.1 with h1 | h1 <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h1
      · dsimp only [xs, xsEmb]; exact (hp j).elim (fun h ↦ by rw [← hj]; exact h) fun h ↦ by
          rw [Set.mem_singleton_iff] at h; linarith [hmem.2]
      · dsimp only [xs, xsEmb]; exact (hr j).elim (fun h ↦ by rw [← hj]; exact h) fun h ↦ by
          rw [Set.mem_singleton_iff] at h; linarith [hmem.2]
  have hp_vals : ∀ j, p j ≤ 1 / 2 → p j ∈ vals := fun j hj ↦
    Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ j)), hj⟩)
  have hr_vals : ∀ j, r j ≤ 1 / 2 → r j ∈ vals := fun j hj ↦
    Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ j)), hj⟩)
  have hxs_range : ∀ x ∈ vals, ∃ i : Fin (k + 1), xs i = x := fun x hx ↦ by
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 hx)
    refine ⟨⟨idx, by rw [← hk_eq, ← Finset.length_sort (· ≤ ·)]; exact hlt⟩, ?_⟩
    simpa [xs, xsEmb, Finset.orderEmbOfFin_apply] using heq
  let μw : Fin (k + 1) → ℝ := fun i ↦ (Finset.univ.filter fun j ↦ p j = xs i).sum w
  have hμw_nn : ∀ i, 0 ≤ μw i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hw₀ j
  have hμw_sum_fn : ∀ f : ℝ → ℝ, (∑ i : Fin (k + 1), μw i * f (xs i)) =
      ∑ j : Fin n, if p j ≤ 1 / 2 then w j * f (p j) else 0 := fun f ↦ by
    have h1 : (∑ i : Fin (k + 1), μw i * f (xs i)) = ∑ j : Fin n,
        ∑ i : Fin (k + 1), if p j = xs i then w j * f (p j) else 0 := by
      have hfib : (∑ i : Fin (k + 1), μw i * f (xs i)) = ∑ i : Fin (k + 1),
          ∑ j ∈ Finset.univ.filter (fun j ↦ p j = xs i), w j * f (p j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
      rw [hfib]; simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hp j with hj | hj
    · obtain ⟨i₀, hi₀⟩ := hxs_range (p j) (hp_vals j hj.2)
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hj.2 h), Finset.sum_eq_single i₀
        (fun i _ hne ↦ ite_eq_right_iff.2 fun h ↦ absurd (hxs_inj (h.symm.trans hi₀.symm)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hi₀]
    · rw [hj, ite_eq_right_iff.2 (fun h ↦ by linarith)]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ by linarith [(hxs_mem i).2]
  have hμw_tot : ∑ i : Fin (k + 1), μw i = 1 - a := by
    have h := hμw_sum_fn (fun _ ↦ 1); simp only [mul_one] at h; rw [h]
    have hsp : (∑ j : Fin n, w j) = (∑ j : Fin n, if p j ≤ 1 / 2 then w j else 0) +
        (∑ j : Fin n, if p j = 1 then w j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ (hp j).elim
        (fun ⟨_, hj⟩ ↦ by split_ifs <;> linarith)
        (fun hj ↦ by rw [Set.mem_singleton_iff] at hj; split_ifs <;> linarith)
    rw [show a = ∑ j : Fin n, if p j = 1 then w j else 0 from Finset.sum_filter _ _]
    linarith
  let π : Fin (k + 1) → Fin (k + 1) → ℝ := fun i l ↦
    (Finset.univ.filter fun j ↦ p j = xs i ∧ r j = xs l).sum w
  have hπ_nn : ∀ i l, 0 ≤ π i l := fun i l ↦ Finset.sum_nonneg fun j _ ↦ hw₀ j
  have hπ_row : ∀ i, ∑ l : Fin (k + 1), π i l ≤ μw i := fun i ↦ by
    dsimp only [π, μw]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hpi : p j = xs i <;> [simp only [hpi, true_and]; simp [hpi]]
    by_cases hrj : r j ≤ 1 / 2
    · obtain ⟨l₀, hl₀⟩ := hxs_range (r j) (hr_vals j hrj)
      rw [Finset.sum_eq_single l₀
        (fun l _ hne ↦ ite_eq_right_iff.2 fun h ↦ absurd (hxs_inj (h.symm.trans hl₀.symm)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hl₀]
    · rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.2 fun h ↦ by linarith [(hxs_mem l).2]]
      exact hw₀ j
  have hπ_col : ∀ l, ∑ i : Fin (k + 1), π i l ≤ μw l := fun l ↦ by
    rw [show μw l = (Finset.univ.filter fun j ↦ r j = xs l).sum w from hmarg (xs l)]
    dsimp only [π]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hrj : r j = xs l <;> [simp only [hrj, and_true]; simp [hrj]]
    by_cases hpj : p j ≤ 1 / 2
    · obtain ⟨i₀, hi₀⟩ := hxs_range (p j) (hp_vals j hpj)
      rw [Finset.sum_eq_single i₀
        (fun i _ hne ↦ ite_eq_right_iff.2 fun h ↦ absurd (hxs_inj (h.symm.trans hi₀.symm)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hi₀]
    · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ by linarith [(hxs_mem i).2]]
      exact hw₀ j
  have hπ_sum_fn : ∀ f : ℝ → ℝ → ℝ,
      (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), π i l * f (xs i) (xs l)) =
        ∑ j : Fin n, if p j ≤ 1 / 2 ∧ r j ≤ 1 / 2 then w j * f (p j) (r j) else 0 := fun f ↦ by
    have h1 : (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), π i l * f (xs i) (xs l)) =
        ∑ j : Fin n, ∑ i : Fin (k + 1), ∑ l : Fin (k + 1),
          if p j = xs i ∧ r j = xs l then w j * f (p j) (r j) else 0 := by
      have ha : (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), π i l * f (xs i) (xs l)) =
          ∑ i : Fin (k + 1), ∑ l : Fin (k + 1), ∑ j : Fin n,
            if p j = xs i ∧ r j = xs l then w j * f (p j) (r j) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [Finset.sum_mul, Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp [h]
      rw [ha, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    rw [h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hpr : p j ≤ 1 / 2 ∧ r j ≤ 1 / 2
    · obtain ⟨i₀, hi₀⟩ := hxs_range (p j) (hp_vals j hpr.1)
      obtain ⟨l₀, hl₀⟩ := hxs_range (r j) (hr_vals j hpr.2)
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hpr h), Finset.sum_eq_single i₀
        (fun i _ hne ↦ Finset.sum_eq_zero fun l _ ↦
          ite_eq_right_iff.2 fun h ↦ absurd (hxs_inj (h.1.symm.trans hi₀.symm)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single l₀
        (fun l _ hne ↦ ite_eq_right_iff.2 fun h ↦ absurd (hxs_inj (h.2.symm.trans hl₀.symm)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hi₀, hl₀]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hpr)]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦
        ite_eq_right_iff.2 fun h ↦ absurd ⟨h.1 ▸ (hxs_mem i).2, h.2 ▸ (hxs_mem l).2⟩ hpr
  have hπ_tot : 1 - 2 * a ≤ ∑ i : Fin (k + 1), ∑ l : Fin (k + 1), π i l := by
    have hs := hπ_sum_fn (fun _ _ ↦ 1); simp only [mul_one] at hs; rw [hs]
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ show
        w j - (if p j = 1 then w j else 0) - (if r j = 1 then w j else 0) ≤
          if p j ≤ 1 / 2 ∧ r j ≤ 1 / 2 then w j else 0 by
      rcases hp j with ⟨_, hpj⟩ | hpj <;> rcases hr j with ⟨_, hrj⟩ | hrj
      · have h1 : p j ≤ 1 / 2 ∧ r j ≤ 1 / 2 := ⟨hpj, hrj⟩
        have h2 : p j ≠ 1 := by linarith
        have h3 : r j ≠ 1 := by linarith
        split_ifs <;> linarith [hw₀ j]
      · rw [Set.mem_singleton_iff] at hrj
        have h1 : ¬(p j ≤ 1 / 2 ∧ r j ≤ 1 / 2) := fun h ↦ by linarith [h.2]
        have h2 : p j ≠ 1 := by linarith
        split_ifs <;> linarith [hw₀ j]
      · rw [Set.mem_singleton_iff] at hpj
        have h1 : ¬(p j ≤ 1 / 2 ∧ r j ≤ 1 / 2) := fun h ↦ by linarith [h.1]
        have h3 : r j ≠ 1 := by linarith
        split_ifs; linarith [hw₀ j]
      · rw [Set.mem_singleton_iff] at hpj hrj
        have h1 : ¬(p j ≤ 1 / 2 ∧ r j ≤ 1 / 2) := fun h ↦ by linarith [h.1]
        split_ifs; linarith [hw₀ j]
    simp only [Finset.sum_sub_distrib] at hle
    rw [show (∑ j : Fin n, if p j = 1 then w j else 0) = a from (Finset.sum_filter _ _).symm,
      show (∑ j : Fin n, if r j = 1 then w j else 0) = a from by
        rw [← Finset.sum_filter, ← hmarg 1]] at hle
    linarith
  let Pcum : Fin (k + 1) → ℝ := fun i ↦ ∑ t ∈ Finset.Iic i, ∑ l : Fin (k + 1), π t l
  let Qcum : Fin (k + 1) → ℝ := fun j ↦ ∑ s ∈ Finset.Iic j, ∑ i : Fin (k + 1), π i s
  let Mcum : Fin (k + 1) → ℝ := fun i ↦ min (∑ t ∈ Finset.Iic i, μw t) (1 - 2 * a)
  let m_w : Fin (k + 1) → ℝ := fun i ↦
    Mcum i - if _h : 0 < (i : ℕ) then Mcum ⟨i - 1, by omega⟩ else 0
  let r_w : Fin (k + 1) → ℝ := fun i ↦ μw i - m_w i
  have hm_w_nn : ∀ i, 0 ≤ m_w i := fun i ↦ by
    dsimp only [m_w]; split_ifs with hi
    · exact sub_nonneg.2 (min_le_min_right _ (Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht ↦ Finset.mem_Iic.2 ((Finset.mem_Iic.1 ht).trans (Nat.sub_le _ _)))
        (fun t _ _ ↦ hμw_nn t)))
    · rw [sub_zero]; exact le_min (Finset.sum_nonneg fun t _ ↦ hμw_nn t) (by linarith)
  have hr_w_nn : ∀ i, 0 ≤ r_w i := fun i ↦ by
    dsimp only [r_w, m_w]; split_ifs with hi
    · have hIic : Finset.Iic i = insert i (Finset.Iic ⟨i - 1, by omega⟩) := by
        ext t; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def]; omega
      have hnot : i ∉ Finset.Iic (⟨i - 1, by omega⟩ : Fin (k + 1)) := by
        simp only [Finset.mem_Iic, Fin.le_def]; omega
      have hs : (∑ t ∈ Finset.Iic i, μw t) =
          μw i + ∑ t ∈ Finset.Iic (⟨i - 1, by omega⟩ : Fin (k + 1)), μw t := by
        rw [hIic, Finset.sum_insert hnot]
      dsimp only [Mcum]; rw [hs]; simp only [min_def]; split_ifs <;> linarith [hμw_nn i]
    · dsimp only [Mcum]
      rw [show Finset.Iic i = {i} by
        ext t; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega,
        Finset.sum_singleton, sub_zero]
      exact sub_nonneg.2 (min_le_left _ _)
  have hlast_univ : Finset.Iic (Fin.last k) = Finset.univ := by ext t; simp [Fin.le_last]
  have hm_w_sum : ∑ i : Fin (k + 1), m_w i = 1 - 2 * a := by
    have htele := abel1d_sum Mcum (fun _ ↦ (1 : ℝ))
    simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_add, mul_one] at htele
    change ∑ i : Fin (k + 1), m_w i = Mcum (Fin.last k) at htele
    rw [htele]; dsimp only [Mcum]; rw [hlast_univ, hμw_tot]; exact min_eq_right (by linarith)
  have hr_w_sum : ∑ i : Fin (k + 1), r_w i = a := by
    have hsum : ∑ i : Fin (k + 1), r_w i = (∑ i, μw i) - ∑ i, m_w i := by
      simp_rw [r_w, Finset.sum_sub_distrib]
    rw [hsum, hμw_tot, hm_w_sum]; ring
  let Dorig : Fin (k + 1) → Fin (k + 1) → ℝ := fun i l ↦
    ∑ a' ∈ Finset.Iic i, ∑ b' ∈ Finset.Iic l, π a' b'
  let Dcom : Fin (k + 1) → Fin (k + 1) → ℝ := fun i l ↦ min (Pcum i) (Qcum l)
  let Pcut : Fin (k + 1) → ℝ := fun i ↦ min (Pcum i) (1 - 2 * a)
  let Qcut : Fin (k + 1) → ℝ := fun l ↦ min (Qcum l) (1 - 2 * a)
  let Ecut : Fin (k + 1) → Fin (k + 1) → ℝ := fun i l ↦ min (Pcut i) (Qcut l)
  let Fdiag : Fin (k + 1) → Fin (k + 1) → ℝ := fun i l ↦ min (Mcum i) (Mcum l)
  let Gmat : Fin (k + 1) → Fin (k + 1) → ℝ := fun i l ↦ minHalfBinEntropy (xs i + xs l)
  have hG_nn : ∀ i l, 0 ≤ Gmat i l := fun i l ↦
    minHalfBinEntropy_nonneg (add_nonneg (hxs_mem i).1 (hxs_mem l).1)
  have hG_mono1 : ∀ i : Fin k, ∀ l : Fin (k + 1), Gmat i.castSucc l ≤ Gmat i.succ l := fun i l ↦
    minHalfBinEntropy_monoOn (add_nonneg (hxs_mem _).1 (hxs_mem _).1)
      (add_nonneg (hxs_mem _).1 (hxs_mem _).1)
      (add_le_add_left (hxs_mono (Fin.castSucc_le_succ i)) _)
  have hG_mono2 : ∀ i : Fin (k + 1), ∀ l : Fin k, Gmat i l.castSucc ≤ Gmat i l.succ := fun i l ↦
    minHalfBinEntropy_monoOn (add_nonneg (hxs_mem _).1 (hxs_mem _).1)
      (add_nonneg (hxs_mem _).1 (hxs_mem _).1)
      (add_le_add_right (hxs_mono (Fin.castSucc_le_succ l)) _)
  have hG_submod : ∀ i l : Fin k, Gmat i.castSucc l.castSucc + Gmat i.succ l.succ ≤
      Gmat i.succ l.castSucc + Gmat i.castSucc l.succ := fun i l ↦ by
    dsimp only [Gmat]
    linarith [minHalfBinEntropy_submodular_swap (hxs_mem i.castSucc).1
      (hxs_mono (Fin.castSucc_le_succ i)) (hxs_mem i.succ).2
      (hxs_mem l.castSucc).1 (hxs_mono (Fin.castSucc_le_succ l)) (hxs_mem l.succ).2]
  have hPcum_last : Pcum (Fin.last k) = ∑ i : Fin (k + 1), ∑ l : Fin (k + 1), π i l := by
    dsimp only [Pcum]; rw [hlast_univ]
  have hQcum_last : Qcum (Fin.last k) = ∑ i : Fin (k + 1), ∑ l : Fin (k + 1), π i l := by
    dsimp only [Qcum]; rw [hlast_univ]; exact Finset.sum_comm
  have hPcum_mono : Monotone Pcum := fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (fun t ht ↦ Finset.mem_Iic.2 ((Finset.mem_Iic.1 ht).trans hij))
    (fun t _ _ ↦ Finset.sum_nonneg fun l _ ↦ hπ_nn t l)
  have hQcum_mono : Monotone Qcum := fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs ↦ Finset.mem_Iic.2 ((Finset.mem_Iic.1 hs).trans hij))
    (fun s _ _ ↦ Finset.sum_nonneg fun i' _ ↦ hπ_nn i' s)
  have hPcum_nn : ∀ i, 0 ≤ Pcum i := fun i ↦
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun l _ ↦ hπ_nn t l
  have hQcum_nn : ∀ l, 0 ≤ Qcum l := fun l ↦
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦ hπ_nn i s
  let massTable : (Fin (k + 1) → Fin (k + 1) → ℝ) → Fin (k + 1) → Fin (k + 1) → ℝ :=
    fun D i j ↦
      D i j - (if _h : 0 < (i : ℕ) then D ⟨i - 1, by omega⟩ j else 0) -
        (if _h : 0 < (j : ℕ) then D i ⟨j - 1, by omega⟩ else 0) +
        (if _h : 0 < (i : ℕ) ∧ 0 < (j : ℕ) then D ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ else 0)
  have hmass_orig : ∀ i l, massTable Dorig i l = π i l := fun i l ↦ by
    have hs1 : ∀ (i₀ : Fin (k + 1)) (g : Fin (k + 1) → ℝ), (∑ t ∈ Finset.Iic i₀, g t) -
        (if _h : 0 < (i₀ : ℕ) then
          ∑ t ∈ Finset.Iic (⟨i₀ - 1, by omega⟩ : Fin (k + 1)), g t else 0) = g i₀ := fun i₀ g ↦ by
      by_cases hi : 0 < (i₀ : ℕ)
      · have hIic : Finset.Iic i₀ = insert i₀ (Finset.Iic ⟨i₀ - 1, by omega⟩) := by
          ext t; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def]; omega
        have hnot : i₀ ∉ Finset.Iic (⟨i₀ - 1, by omega⟩ : Fin (k + 1)) := by
          simp only [Finset.mem_Iic, Fin.le_def]; omega
        simp only [hi, ↓reduceDIte]; rw [hIic, Finset.sum_insert hnot]; ring
      · have hi0 : i₀ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst hi0; simp [show Finset.Iic (0 : Fin (k + 1)) = {0} from by ext t; simp]
    dsimp only [massTable, Dorig]
    by_cases hl : 0 < (l : ℕ) <;> by_cases hi : 0 < (i : ℕ)
    · have hA := hs1 i (fun a' ↦ ∑ b' ∈ Finset.Iic l, π a' b')
      have hB := hs1 i (fun a' ↦ ∑ b' ∈ Finset.Iic (⟨l - 1, by omega⟩ : Fin (k + 1)), π a' b')
      have hl_eq := hs1 l (fun b' ↦ π i b')
      simp only [hi, hl, and_self, ↓reduceDIte] at hA hB hl_eq ⊢; linarith
    · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega); subst hi0
      simpa [hl, show Finset.Iic (0 : Fin (k + 1)) = {0} from by ext t; simp] using
        hs1 l (fun b' ↦ π 0 b')
    · have hl0 : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega); subst hl0
      simpa [hi, show Finset.Iic (0 : Fin (k + 1)) = {0} from by ext t; simp] using
        hs1 i (fun a' ↦ ∑ b' ∈ Finset.Iic (0 : Fin (k + 1)), π a' b')
    · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have hl0 : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hi0; subst hl0; simp [show Finset.Iic (0 : Fin (k + 1)) = {0} from by ext t; simp]
  have hstep1 : (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), massTable Dcom i l * Gmat i l) ≤
      (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), π i l * Gmat i l) := by
    rw [show (∑ i, ∑ l, π i l * Gmat i l) = ∑ i, ∑ l, massTable Dorig i l * Gmat i l from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hmass_orig]]
    change (∑ i, ∑ j, massTable Dcom i j * Gmat i j) ≤ ∑ i, ∑ j, massTable Dorig i j * Gmat i j
    rw [abel2d_sum Dcom Gmat, abel2d_sum Dorig Gmat]
    have hD1 : ∀ l, Dcom (Fin.last k) l = Qcum l := fun l ↦ min_eq_right <| by
      rw [hPcum_last, ← hQcum_last]; exact hQcum_mono (Fin.le_last l)
    have hD2 : ∀ i, Dcom i (Fin.last k) = Pcum i := fun i ↦ min_eq_left <| by
      rw [hQcum_last, ← hPcum_last]; exact hPcum_mono (Fin.le_last i)
    have hO1 : ∀ l, Dorig (Fin.last k) l = Qcum l := fun l ↦ by
      dsimp only [Dorig, Qcum]; rw [hlast_univ, Finset.sum_comm]
    have hO2 : ∀ i, Dorig i (Fin.last k) = Pcum i := fun i ↦ by
      dsimp only [Dorig, Pcum]; simp_rw [hlast_univ]
    simp_rw [hD1, hD2, hO1, hO2]
    have hle : (∑ i : Fin k, ∑ j : Fin k, Dcom i.castSucc j.castSucc *
        (Gmat i.castSucc j.castSucc + Gmat i.succ j.succ -
          Gmat i.succ j.castSucc - Gmat i.castSucc j.succ)) ≤
        ∑ i : Fin k, ∑ j : Fin k, Dorig i.castSucc j.castSucc *
          (Gmat i.castSucc j.castSucc + Gmat i.succ j.succ -
            Gmat i.succ j.castSucc - Gmat i.castSucc j.succ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonpos_right (le_min
          (Finset.sum_le_sum fun a' _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ hπ_nn _ _))
          (by dsimp only [Dorig, Qcum]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun b' _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ hπ_nn _ _)))
          (by linarith [hG_submod i j])
    linarith
  have hstep2 : (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), massTable Ecut i l * Gmat i l) ≤
      (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), massTable Dcom i l * Gmat i l) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_right ?_ (hG_nn i l)
    dsimp only [massTable, Ecut, Pcut, Qcut, Dcom]
    have hc0 : min (0 : ℝ) (1 - 2 * a) = 0 := min_eq_left (by linarith)
    by_cases hi : 0 < (i : ℕ) <;> by_cases hj : 0 < (l : ℕ)
    · simp only [hi, hj, and_self, ↓reduceDIte]
      exact min_diff_cutoff_le (hPcum_mono (Nat.sub_le _ _)) (hQcum_mono (Nat.sub_le _ _))
    · have hl0 : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega); subst hl0
      have h := min_diff_cutoff_le (a₀ := Pcum ⟨i - 1, by omega⟩) (a₁ := Pcum i)
        (b₀ := 0) (b₁ := Qcum 0) (c := 1 - 2 * a) (hPcum_mono (Nat.sub_le _ _)) (hQcum_nn 0)
      simp only [hi, Fin.val_zero, lt_self_iff_false, and_false, ↓reduceDIte, sub_zero, add_zero]
      rw [hc0, min_eq_right (le_min (hPcum_nn i) (by linarith)),
        min_eq_right (le_min (hPcum_nn _) (by linarith)), min_eq_right (hPcum_nn i),
        min_eq_right (hPcum_nn _)] at h
      linarith
    · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega); subst hi0
      have h := min_diff_cutoff_le (a₀ := 0) (a₁ := Pcum 0)
        (b₀ := Qcum ⟨l - 1, by omega⟩) (b₁ := Qcum l) (c := 1 - 2 * a)
        (hPcum_nn 0) (hQcum_mono (Nat.sub_le _ _))
      simp only [hj, Fin.val_zero, lt_self_iff_false, false_and, ↓reduceDIte, sub_zero, add_zero]
      rw [hc0, min_eq_left (le_min (hQcum_nn l) (by linarith)),
        min_eq_left (le_min (hQcum_nn _) (by linarith)), min_eq_left (hQcum_nn l),
        min_eq_left (hQcum_nn _)] at h
      linarith
    · simp only [hi, hj, and_self, ↓reduceDIte, sub_zero, add_zero]
      exact min_le_min (min_le_left _ _) (min_le_left _ _)
  have hdiag_mass : ∀ i l : Fin (k + 1), massTable Fdiag i l = if i = l then m_w i else 0 := by
    intro i l; dsimp only [massTable, Fdiag]
    have hMc : Monotone Mcum := fun x y hxy ↦ min_le_min_right _
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht ↦ Finset.mem_Iic.2 ((Finset.mem_Iic.1 ht).trans hxy)) (fun t _ _ ↦ hμw_nn t))
    by_cases hij : i = l
    · subst hij; rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
      by_cases hi : 0 < (i : ℕ)
      · have hi1 : (⟨i - 1, by omega⟩ : Fin (k + 1)) ≤ i := Nat.sub_le _ _
        simp only [hi, and_self, ↓reduceDIte, min_self, min_eq_left (hMc hi1),
          min_eq_right (hMc hi1), m_w]; ring
      · dsimp only [m_w]; simp only [hi, and_self, ↓reduceDIte, min_self]; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij)]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hl_pos : 0 < (l : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hlt
        have hi_le_l1 : i ≤ (⟨l - 1, by omega⟩ : Fin (k + 1)) := by
          change (i : ℕ) ≤ (l : ℕ) - 1; have : (i : ℕ) < (l : ℕ) := hlt; omega
        by_cases hi : 0 < (i : ℕ)
        · have hi1 : (⟨i - 1, by omega⟩ : Fin (k + 1)) ≤ i := Nat.sub_le _ _
          have hi_l : (⟨i - 1, by omega⟩ : Fin (k + 1)) ≤ l := hi1.trans hlt.le
          have hi_l1 : (⟨i - 1, by omega⟩ : Fin (k + 1)) ≤ ⟨l - 1, by omega⟩ := hi1.trans hi_le_l1
          simp only [hi, hl_pos, and_self, ↓reduceDIte, min_eq_left (hMc hlt.le),
            min_eq_left (hMc hi_le_l1), min_eq_left (hMc hi_l), min_eq_left (hMc hi_l1)]; ring
        · simp [hi, hl_pos, min_eq_left (hMc hlt.le), min_eq_left (hMc hi_le_l1)]
      · have hi_pos : 0 < (i : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hgt
        have hl_le_i1 : l ≤ (⟨i - 1, by omega⟩ : Fin (k + 1)) := by
          change (l : ℕ) ≤ (i : ℕ) - 1; have : (l : ℕ) < (i : ℕ) := hgt; omega
        by_cases hl : 0 < (l : ℕ)
        · have hl1 : (⟨l - 1, by omega⟩ : Fin (k + 1)) ≤ l := Nat.sub_le _ _
          have hl1_i : (⟨l - 1, by omega⟩ : Fin (k + 1)) ≤ i := hl1.trans hgt.le
          have hl1_i1 : (⟨l - 1, by omega⟩ : Fin (k + 1)) ≤ ⟨i - 1, by omega⟩ :=
            hl1.trans hl_le_i1
          simp only [hi_pos, hl, and_self, ↓reduceDIte, min_eq_right (hMc hgt.le),
            min_eq_right (hMc hl_le_i1), min_eq_right (hMc hl1_i), min_eq_right (hMc hl1_i1)]; ring
        · simp [hi_pos, hl, min_eq_right (hMc hgt.le), min_eq_right (hMc hl_le_i1)]
  have hstep3 : (∑ i : Fin (k + 1), m_w i * minHalfBinEntropy (2 * xs i)) ≤
      (∑ i : Fin (k + 1), ∑ l : Fin (k + 1), massTable Ecut i l * Gmat i l) := by
    have hF_sum : (∑ i : Fin (k + 1), m_w i * minHalfBinEntropy (2 * xs i)) =
        ∑ i : Fin (k + 1), ∑ l : Fin (k + 1), massTable Fdiag i l * Gmat i l :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp_rw [hdiag_mass]
        rw [Finset.sum_eq_single i (fun l _ hne ↦ by simp [Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [Gmat, two_mul]
    rw [hF_sum, abel2d_sum Fdiag Gmat, abel2d_sum Ecut Gmat]
    have hPcut_le : ∀ i, Pcut i ≤ Mcum i := fun i ↦
      min_le_min_right _ (Finset.sum_le_sum fun t _ ↦ hπ_row t)
    have hQcut_le : ∀ l, Qcut l ≤ Mcum l := fun l ↦
      min_le_min_right _ (Finset.sum_le_sum fun s _ ↦ hπ_col s)
    have hPl : Pcut (Fin.last k) = 1 - 2 * a := by
      dsimp only [Pcut]; rw [hPcum_last]; exact min_eq_right hπ_tot
    have hQl : Qcut (Fin.last k) = 1 - 2 * a := by
      dsimp only [Qcut]; rw [hQcum_last]; exact min_eq_right hπ_tot
    have hMl : Mcum (Fin.last k) = 1 - 2 * a := by
      dsimp only [Mcum]; rw [hlast_univ, hμw_tot]; exact min_eq_right (by linarith)
    simp_rw [show ∀ l, Ecut (Fin.last k) l = Qcut l from
        fun l ↦ min_eq_right (hPl.symm ▸ min_le_right _ _),
      show ∀ i, Ecut i (Fin.last k) = Pcut i from
        fun i ↦ min_eq_left (hQl.symm ▸ min_le_right _ _),
      show ∀ l, Fdiag (Fin.last k) l = Mcum l from
        fun l ↦ min_eq_right (hMl.symm ▸ min_le_right _ _),
      show ∀ i, Fdiag i (Fin.last k) = Mcum i from
        fun i ↦ min_eq_left (hMl.symm ▸ min_le_right _ _), hQl, hMl]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦
      Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) ↦
        have hc : Gmat i.castSucc j.castSucc + Gmat i.succ j.succ -
            Gmat i.succ j.castSucc - Gmat i.castSucc j.succ ≤ 0 := by
          linarith [hG_submod i j]
        mul_le_mul_of_nonpos_right (min_le_min (hPcut_le i.castSucc) (hQcut_le j.castSucc)) hc
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦
      mul_le_mul_of_nonpos_right (hPcut_le i.castSucc) (sub_nonpos.2 (hG_mono1 i (Fin.last k)))
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) ↦
      mul_le_mul_of_nonpos_right (hQcut_le j.castSucc) (sub_nonpos.2 (hG_mono2 (Fin.last k) j))
    linarith
  have hdep_bound : (∑ i : Fin (k + 1), m_w i * minHalfBinEntropy (2 * xs i)) ≤
      ∑ j : Fin n, w j * binEntropy₂ (sawinDepArg (p j) (r j)) := by
    refine (hstep3.trans (hstep2.trans hstep1)).trans ?_
    rw [hπ_sum_fn (fun x y ↦ minHalfBinEntropy (x + y))]
    exact Finset.sum_le_sum fun j _ ↦ by
      split_ifs with hpr
      · rw [sawinDepArg_eq_min_of_le_half (hp_nn j) hpr.1 (hr_nn j) hpr.2, minHalfBinEntropy_def]
      · exact mul_nonneg (hw₀ j) (binEntropy₂_nonneg
          (sawinDepArg_mem_Icc ⟨hp_nn j, hp_le1 j⟩ ⟨hr_nn j, hr_le1 j⟩).1
          (sawinDepArg_mem_Icc ⟨hp_nn j, hp_le1 j⟩ ⟨hr_nn j, hr_le1 j⟩).2)
  let pts : Fin (k + 1) → Set.Icc (0 : ℝ) (1 / 2) := fun i ↦ ⟨xs i, hxs_mem i⟩
  let m₀ : FiniteMeasure (Set.Icc (0 : ℝ) (1 / 2)) :=
    ⟨∑ i : Fin (k + 1), ((m_w i).toNNReal • Measure.dirac (pts i) :
      Measure (Set.Icc (0 : ℝ) (1 / 2))), inferInstance⟩
  let r₀ : FiniteMeasure (Set.Icc (0 : ℝ) (1 / 2)) :=
    ⟨∑ i : Fin (k + 1), ((r_w i).toNNReal • Measure.dirac (pts i) :
      Measure (Set.Icc (0 : ℝ) (1 / 2))), inferInstance⟩
  have hint_sum_int : ∀ (wt : Fin (k + 1) → ℝ) (f : Set.Icc (0 : ℝ) (1 / 2) → ℝ),
      Integrable f (∑ i : Fin (k + 1),
        ((wt i).toNNReal • Measure.dirac (pts i) : Measure (Set.Icc (0 : ℝ) (1 / 2)))) :=
    fun wt f ↦ integrable_finsetSum_measure.2 fun i _ ↦
      (integrable_dirac (eNorm_lt_top)).smul_measure_nnreal
  have hint_dirac_sum : ∀ (wt : Fin (k + 1) → ℝ) (_hwt : ∀ i, 0 ≤ wt i)
      (f : Set.Icc (0 : ℝ) (1 / 2) → ℝ),
      ∫ x, f x ∂(∑ i : Fin (k + 1),
          ((wt i).toNNReal • Measure.dirac (pts i) : Measure (Set.Icc (0 : ℝ) (1 / 2)))) =
        ∑ i : Fin (k + 1), wt i * f (pts i) := fun wt hwt f ↦ by
    rw [integral_finsetSum_measure
      (fun i _ ↦ (integrable_dirac (eNorm_lt_top)).smul_measure_nnreal)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (hwt i)]
  have hm₀_mass : (m₀.mass : ℝ) = 1 - 2 * a := by
    have h1 := hint_dirac_sum m_w hm_w_nn (fun _ ↦ 1)
    simp only [mul_one, integral_const, Measure.real, smul_eq_mul] at h1
    rw [show (∑ i : Fin (k + 1), ((m_w i).toNNReal • Measure.dirac (pts i) :
        Measure (Set.Icc (0 : ℝ) (1 / 2)))) = (m₀ : Measure _) from rfl,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at h1
    exact h1.trans hm_w_sum
  have hr₀_mass : (r₀.mass : ℝ) = a := by
    have h1 := hint_dirac_sum r_w hr_w_nn (fun _ ↦ 1)
    simp only [mul_one, integral_const, Measure.real, smul_eq_mul] at h1
    rw [show (∑ i : Fin (k + 1), ((r_w i).toNNReal • Measure.dirac (pts i) :
        Measure (Set.Icc (0 : ℝ) (1 / 2)))) = (r₀ : Measure _) from rfl,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at h1
    exact h1.trans hr_w_sum
  have hint_m₀ : ∀ f : Set.Icc (0 : ℝ) (1 / 2) → ℝ, ∫ x, f x ∂m₀ = ∑ i, m_w i * f (pts i) :=
    fun f ↦ hint_dirac_sum m_w hm_w_nn f
  have hint_r₀ : ∀ f : Set.Icc (0 : ℝ) (1 / 2) → ℝ, ∫ x, f x ∂r₀ = ∑ i, r_w i * f (pts i) :=
    fun f ↦ hint_dirac_sum r_w hr_w_nn f
  have hint_sum : ∀ f : ℝ → ℝ, ∫ x : Set.Icc (0 : ℝ) (1 / 2), f (x : ℝ) ∂(m₀ + r₀) =
      ∑ j : Fin n, if p j ≤ 1 / 2 then w j * f (p j) else 0 := fun f ↦ by
    have hm_int : Integrable (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦ f (x : ℝ)) (m₀ : Measure _) :=
      hint_sum_int m_w _
    have hr_int : Integrable (fun x : Set.Icc (0 : ℝ) (1 / 2) ↦ f (x : ℝ)) (r₀ : Measure _) :=
      hint_sum_int r_w _
    rw [FiniteMeasure.toMeasure_add, integral_add_measure hm_int hr_int,
      hint_m₀ _, hint_r₀ _, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ ↦ by dsimp only [r_w]; ring).trans (hμw_sum_fn f)
  have hexp_bound : (∫ x : Set.Icc (0 : ℝ) (1 / 2), (x : ℝ) ∂m₀) +
      (∫ x : Set.Icc (0 : ℝ) (1 / 2), (x : ℝ) ∂r₀) + a ≤ c := by
    rw [hint_m₀ _, hint_r₀ _, ← Finset.sum_add_distrib,
      show (∑ i : Fin (k + 1), (m_w i * xs i + r_w i * xs i)) = ∑ i, μw i * xs i from
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [r_w]; ring]
    have hid := hμw_sum_fn id; simp only [id_eq] at hid
    have ha_eq : a = ∑ j : Fin n, if p j = 1 then w j * p j else 0 := by
      dsimp only [a]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp [h]
    rw [hid, ha_eq, ← Finset.sum_add_distrib]
    have htot : (∑ j : Fin n,
        ((if p j ≤ 1 / 2 then w j * p j else 0) + (if p j = 1 then w j * p j else 0))) =
        ∑ j : Fin n, w j * p j := Finset.sum_congr rfl fun j _ ↦ (hp j).elim
      (fun ⟨_, hj⟩ ↦ by split_ifs <;> linarith)
      (fun hj ↦ by rw [Set.mem_singleton_iff] at hj; split_ifs <;> linarith)
    rwa [htot]
  have hindep_eq : (∫ x : Set.Icc (0 : ℝ) (1 / 2), ∫ y : Set.Icc (0 : ℝ) (1 / 2),
      binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(m₀ + r₀) ∂(m₀ + r₀)) =
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j)) := by
    have hinner : ∀ x : Set.Icc (0 : ℝ) (1 / 2),
        (∫ y : Set.Icc (0 : ℝ) (1 / 2),
          binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(m₀ + r₀)) =
          ∑ j : Fin n, w j * binEntropy₂ (sawinIndepArg (x : ℝ) (p j)) := fun x ↦ by
      rw [hint_sum (fun y ↦ binEntropy₂ (sawinIndepArg (x : ℝ) y))]
      exact Finset.sum_congr rfl fun j _ ↦ (hp j).elim
        (fun ⟨_, hj⟩ ↦ by simp only [hj, ↓reduceIte])
        (fun hj ↦ by
          rw [Set.mem_singleton_iff] at hj
          simp only [hj, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte,
            sawinIndepArg_one_right, binEntropy₂_one, mul_zero])
    simp_rw [hinner]
    rw [hint_sum (fun x ↦ ∑ j : Fin n, w j * binEntropy₂ (sawinIndepArg x (p j)))]
    rw [show (∑ i : Fin n, if p i ≤ 1 / 2 then
          w i * ∑ j : Fin n, w j * binEntropy₂ (sawinIndepArg (p i) (p j)) else 0) =
        ∑ i : Fin n, w i * ∑ j : Fin n, w j * binEntropy₂ (sawinIndepArg (p i) (p j)) from
      Finset.sum_congr rfl fun i _ ↦ (hp i).elim (fun ⟨_, hi⟩ ↦ by simp only [hi, ↓reduceIte])
        (fun hi ↦ by
          rw [Set.mem_singleton_iff] at hi
          simp only [hi, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte,
            sawinIndepArg_one_left, binEntropy₂_one, mul_zero, Finset.sum_const_zero])]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hent_eq : (∫ x : Set.Icc (0 : ℝ) (1 / 2), binEntropy₂ (x : ℝ) ∂(m₀ + r₀)) =
      ∑ i : Fin n, w i * binEntropy₂ (p i) := by
    rw [hint_sum binEntropy₂]
    exact Finset.sum_congr rfl fun i _ ↦ (hp i).elim (fun ⟨_, hi⟩ ↦ by simp only [hi, ↓reduceIte])
      (fun hi ↦ by
        rw [Set.mem_singleton_iff] at hi
        simp only [hi, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte,
          binEntropy₂_one, mul_zero])
  refine ⟨m₀, r₀, a, ha_nn, ha_le_c, hm₀_mass, hr₀_mass, hexp_bound, ?_⟩
  rw [hindep_eq, hent_eq, discreteSawinGap_def,
    hint_m₀ (fun x ↦ minHalfBinEntropy (2 * (x : ℝ)))]
  linarith [mul_le_mul_of_nonneg_left hdep_bound hα₀]

end QuantileCouplingBound

end Papers.arxiv_2212_12500
