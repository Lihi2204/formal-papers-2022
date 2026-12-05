module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Root-Counting and Connected-Component Bounds for Open Positivity Sets

This internal module isolates the one-dimensional Rolle root-counting bound and ordered open
interval decomposition used in Lemma `\ref{CeW}` `(i)` of Godoy and Rocha (`arXiv:2204.11347`):
when a $C^r$ function $g$ on $(u, v)$ has nonvanishing $r$-th derivative everywhere on $(u, v)$
($r \le n$ with $n \ge 1$), the positivity set $\{s \in (u, v) : g(s) > 0\}$ is a disjoint union
of at most $n$ open intervals.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open Set Filter
open scoped Topology

/-- Rolle root-counting bound: if $g \in C^r(u, v)$ satisfies $g^{(r)} \neq 0$ everywhere on
$(u, v)$, then $g$ cannot have $r + 1$ strictly increasing roots in $(u, v)$. -/
theorem no_roots_of_iteratedDeriv_ne_zero :
    ∀ (r : ℕ) {g : ℝ → ℝ} {u v : ℝ},
      ContDiffOn ℝ r g (Ioo u v) →
      (∀ s ∈ Ioo u v, iteratedDeriv r g s ≠ 0) →
      ¬ ∃ x : Fin (r + 1) → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo u v) ∧ (∀ i, g (x i) = 0)
  | 0, g, u, v, _, hne, ⟨x, _, hx_mem, hx_root⟩ =>
      hne (x 0) (hx_mem 0) (by simpa using hx_root 0)
  | r + 1, g, u, v, hg_cd, hne, ⟨x, hx_mono, hx_mem, hx_root⟩ => by
      have hg'_cd : ContDiffOn ℝ r (deriv g) (Ioo u v) := by
        have h1 : ContDiffOn ℝ ((r : ℕ∞) + 1) g (Ioo u v) := by
          simpa [Nat.cast_add, Nat.cast_one] using hg_cd
        exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
      have hne' : ∀ s ∈ Ioo u v, iteratedDeriv r (deriv g) s ≠ 0 := by
        intro s hs
        rw [← iteratedDeriv_succ']
        exact hne s hs
      have hrolle : ∀ i : Fin (r + 1),
          ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv g y = 0 := by
        intro i
        have hab : x i.castSucc < x i.succ := hx_mono (Fin.castSucc_lt_succ (i := i))
        have hsub : Icc (x i.castSucc) (x i.succ) ⊆ Ioo u v :=
          Icc_subset_Ioo (hx_mem i.castSucc).1 (hx_mem i.succ).2
        have hcont : ContinuousOn g (Icc (x i.castSucc) (x i.succ)) :=
          (hg_cd.continuousOn).mono hsub
        exact exists_deriv_eq_zero hab hcont ((hx_root i.castSucc).trans (hx_root i.succ).symm)
      choose y hy_mem hy_root using hrolle
      refine no_roots_of_iteratedDeriv_ne_zero r hg'_cd hne' ⟨y, ?_, ?_, hy_root⟩
      · intro i j hij
        have hle : x i.succ ≤ x j.castSucc :=
          hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
        exact lt_of_lt_of_le (hy_mem i).2 (le_trans hle (hy_mem j).1.le)
      · intro i
        exact ⟨lt_trans (hx_mem i.castSucc).1 (hy_mem i).1,
          lt_trans (hy_mem i).2 (hx_mem i.succ).2⟩

private theorem open_pos_set_eq_iUnion_Ioo_le :
    ∀ (n : ℕ) {g : ℝ → ℝ} {u v : ℝ},
      u < v →
      ContinuousOn g (Ioo u v) →
      (¬ ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo u v) ∧ (∀ i, g (x i) = 0)) →
      ∃ (k : ℕ) (a b : Fin k → ℝ),
        k ≤ n + 1 ∧
        (∀ i, u ≤ a i ∧ a i < b i ∧ b i ≤ v) ∧
        (∀ i j : Fin k, i < j → b i ≤ a j) ∧
        (∀ i, a i ≠ u → g (a i) = 0) ∧
        (∀ i, b i ≠ v → g (b i) = 0) ∧
        {s ∈ Ioo u v | 0 < g s} = ⋃ i : Fin k, Ioo (a i) (b i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro g u v huv hg_cont hno_roots
      by_cases hex_root : ∃ r ∈ Ioo u v, g r = 0
      · rcases hex_root with ⟨r, hr, hgr⟩
        cases hn : n with
        | zero =>
            exfalso
            subst hn
            exact hno_roots ⟨fun _ ↦ r, fun i j hij ↦ absurd (Fin.ext (by omega)) hij.ne,
              fun _ ↦ hr, fun _ ↦ hgr⟩
        | succ m =>
            classical
            let P : ℕ → Prop := fun k ↦
              ∃ x : Fin k → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo u r) ∧ (∀ i, g (x i) = 0)
            have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
            have hno_left : ¬ P (m + 1) := by
              rintro ⟨x, hx_mono, hx_mem, hx_root⟩
              let x' : Fin (n + 1) → ℝ :=
                fun i ↦ if hi : i.1 < m + 1 then x ⟨i.1, hi⟩ else r
              refine hno_roots ⟨x', ?_, ?_, ?_⟩
              · intro i j hij
                have hij_val : i.1 < j.1 := hij
                have hi_lt : i.1 < m + 2 := by have := i.isLt; omega
                have hj_lt : j.1 < m + 2 := by have := j.isLt; omega
                by_cases hi : i.1 < m + 1 <;> by_cases hj : j.1 < m + 1
                · simp only [x', hi, hj, ↓reduceDIte]
                  exact hx_mono (Fin.mk_lt_mk.mpr hij_val)
                · simp only [x', hi, hj, ↓reduceDIte]
                  exact (hx_mem ⟨i.1, hi⟩).2
                · omega
                · omega
              · intro i
                by_cases hi : i.1 < m + 1
                · simp only [x', hi, ↓reduceDIte]
                  exact ⟨(hx_mem ⟨i.1, hi⟩).1, lt_trans (hx_mem ⟨i.1, hi⟩).2 hr.2⟩
                · simp only [x', hi, ↓reduceDIte]
                  exact hr
              · intro i
                by_cases hi : i.1 < m + 1
                · simp only [x', hi, ↓reduceDIte]
                  exact hx_root ⟨i.1, hi⟩
                · simp only [x', hi, ↓reduceDIte]
                  exact hgr
            have hex_q : ∃ k, ¬ P k := ⟨m + 1, hno_left⟩
            let q : ℕ := Nat.find hex_q
            have hq_spec : ¬ P q := Nat.find_spec hex_q
            have hq_le : q ≤ m + 1 := Nat.find_min' hex_q hno_left
            have hq_ne : q ≠ 0 := fun h0 ↦ hq_spec (h0 ▸ hP0)
            let r₁ : ℕ := q - 1
            have hr₁_add : r₁ + 1 = q := Nat.sub_add_cancel (Nat.pos_of_ne_zero hq_ne)
            have hr₁_le : r₁ ≤ m := by omega
            have hP_r₁ : P r₁ := by
              by_contra hnot
              have hlt : q ≤ r₁ := Nat.find_min' hex_q hnot
              omega
            obtain ⟨x₁, hx₁_mono, hx₁_mem, hx₁_root⟩ := hP_r₁
            have hno_left_r₁ : ¬ P (r₁ + 1) := by rwa [hr₁_add]
            let r₂ : ℕ := m - r₁
            have hr₂_le : r₂ ≤ m := Nat.sub_le m r₁
            have hno_right_r₂ : ¬ ∃ x₂ : Fin (r₂ + 1) → ℝ,
                StrictMono x₂ ∧ (∀ i, x₂ i ∈ Ioo r v) ∧ (∀ i, g (x₂ i) = 0) := by
              rintro ⟨x₂, hx₂_mono, hx₂_mem, hx₂_root⟩
              let x : Fin (n + 1) → ℝ := fun i ↦
                if h₁ : i.1 < r₁ then x₁ ⟨i.1, h₁⟩
                else if h₂ : i.1 = r₁ then r
                else x₂ ⟨i.1 - (r₁ + 1), by have := i.isLt; omega⟩
              refine hno_roots ⟨x, ?_, ?_, ?_⟩
              · intro i j hij
                have hij_val : i.1 < j.1 := hij
                by_cases hi1 : i.1 < r₁ <;> by_cases hj1 : j.1 < r₁
                · simp only [x, hi1, hj1, ↓reduceDIte]
                  exact hx₁_mono (Fin.mk_lt_mk.mpr hij_val)
                · by_cases hj2 : j.1 = r₁
                  · simp only [x, hi1, hj2, lt_irrefl, ↓reduceDIte]
                    exact (hx₁_mem ⟨i.1, hi1⟩).2
                  · simp only [x, hi1, hj1, hj2, ↓reduceDIte]
                    exact lt_trans (hx₁_mem ⟨i.1, hi1⟩).2 (hx₂_mem _).1
                · omega
                · by_cases hi2 : i.1 = r₁ <;> by_cases hj2 : j.1 = r₁
                  · omega
                  · simp only [x, hi2, hj1, hj2, lt_irrefl, ↓reduceDIte]
                    exact (hx₂_mem _).1
                  · omega
                  · simp only [x, hi1, hi2, hj1, hj2, ↓reduceDIte]
                    exact hx₂_mono (Fin.mk_lt_mk.mpr (by omega))
              · intro i
                by_cases hi1 : i.1 < r₁
                · simp only [x, hi1, ↓reduceDIte]
                  exact ⟨(hx₁_mem ⟨i.1, hi1⟩).1, lt_trans (hx₁_mem ⟨i.1, hi1⟩).2 hr.2⟩
                · by_cases hi2 : i.1 = r₁
                  · simp only [x, hi2, lt_irrefl, ↓reduceDIte]
                    exact hr
                  · simp only [x, hi1, hi2, ↓reduceDIte]
                    exact ⟨lt_trans hr.1 (hx₂_mem _).1, (hx₂_mem _).2⟩
              · intro i
                by_cases hi1 : i.1 < r₁
                · simp only [x, hi1, ↓reduceDIte]
                  exact hx₁_root ⟨i.1, hi1⟩
                · by_cases hi2 : i.1 = r₁
                  · simp only [x, hi2, lt_irrefl, ↓reduceDIte]
                    exact hgr
                  · simp only [x, hi1, hi2, ↓reduceDIte]
                    exact hx₂_root _
            have hr₁_lt : r₁ < n := by omega
            have hr₂_lt : r₂ < n := by omega
            obtain ⟨k₁, a₁, b₁, hk₁, hab₁, hord₁, hroot_a₁, hroot_b₁, hunion₁⟩ :=
              ih r₁ hr₁_lt hr.1 (hg_cont.mono (Ioo_subset_Ioo le_rfl hr.2.le)) hno_left_r₁
            obtain ⟨k₂, a₂, b₂, hk₂, hab₂, hord₂, hroot_a₂, hroot_b₂, hunion₂⟩ :=
              ih r₂ hr₂_lt hr.2 (hg_cont.mono (Ioo_subset_Ioo hr.1.le le_rfl)) hno_right_r₂
            let a : Fin (k₁ + k₂) → ℝ := Sum.elim a₁ a₂ ∘ finSumFinEquiv.symm
            let b : Fin (k₁ + k₂) → ℝ := Sum.elim b₁ b₂ ∘ finSumFinEquiv.symm
            refine ⟨k₁ + k₂, a, b, by omega, ?_, ?_, ?_, ?_, ?_⟩
            · intro i
              rcases hq : finSumFinEquiv.symm i with i₁ | i₂
              · obtain ⟨h1, h2, h3⟩ := hab₁ i₁
                simp only [a, b, Function.comp_apply, hq, Sum.elim_inl]
                exact ⟨h1, h2, le_trans h3 hr.2.le⟩
              · obtain ⟨h1, h2, h3⟩ := hab₂ i₂
                simp only [a, b, Function.comp_apply, hq, Sum.elim_inr]
                exact ⟨le_trans hr.1.le h1, h2, h3⟩
            · intro i j hij
              rcases hqi : finSumFinEquiv.symm i with i₁ | i₂ <;>
                rcases hqj : finSumFinEquiv.symm j with j₁ | j₂
              · have hi_eq : i = finSumFinEquiv (Sum.inl i₁) := by
                  rw [← hqi, finSumFinEquiv.apply_symm_apply]
                have hj_eq : j = finSumFinEquiv (Sum.inl j₁) := by
                  rw [← hqj, finSumFinEquiv.apply_symm_apply]
                have hij' : i₁ < j₁ := by
                  rw [hi_eq, hj_eq, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
                    Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hij
                  exact Fin.mk_lt_mk.mpr hij
                simp only [a, b, Function.comp_apply, hqi, hqj, Sum.elim_inl]
                exact hord₁ i₁ j₁ hij'
              · simp only [a, b, Function.comp_apply, hqi, hqj, Sum.elim_inl, Sum.elim_inr]
                exact le_trans (hab₁ i₁).2.2 (hab₂ j₂).1
              · have hi_eq : i = finSumFinEquiv (Sum.inr i₂) := by
                  rw [← hqi, finSumFinEquiv.apply_symm_apply]
                have hj_eq : j = finSumFinEquiv (Sum.inl j₁) := by
                  rw [← hqj, finSumFinEquiv.apply_symm_apply]
                rw [hi_eq, hj_eq, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
                  Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
                have := j₁.isLt
                omega
              · have hi_eq : i = finSumFinEquiv (Sum.inr i₂) := by
                  rw [← hqi, finSumFinEquiv.apply_symm_apply]
                have hj_eq : j = finSumFinEquiv (Sum.inr j₂) := by
                  rw [← hqj, finSumFinEquiv.apply_symm_apply]
                have hij' : i₂ < j₂ := by
                  rw [hi_eq, hj_eq, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
                    Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hij
                  exact Fin.mk_lt_mk.mpr (by omega)
                simp only [a, b, Function.comp_apply, hqi, hqj, Sum.elim_inr]
                exact hord₂ i₂ j₂ hij'
            · intro i hai
              rcases hqi : finSumFinEquiv.symm i with i₁ | i₂
              · simp only [a, Function.comp_apply, hqi, Sum.elim_inl] at hai ⊢
                exact hroot_a₁ i₁ hai
              · simp only [a, Function.comp_apply, hqi, Sum.elim_inr]
                by_cases hqr : a₂ i₂ = r
                · rw [hqr]; exact hgr
                · exact hroot_a₂ i₂ hqr
            · intro i hbi
              rcases hqi : finSumFinEquiv.symm i with i₁ | i₂
              · simp only [b, Function.comp_apply, hqi, Sum.elim_inl]
                by_cases hqr : b₁ i₁ = r
                · rw [hqr]; exact hgr
                · exact hroot_b₁ i₁ hqr
              · simp only [b, Function.comp_apply, hqi, Sum.elim_inr] at hbi ⊢
                exact hroot_b₂ i₂ hbi
            · ext s
              simp only [mem_ofPred_eq, mem_iUnion]
              constructor
              · rintro ⟨hs_oo, hgs⟩
                rcases lt_trichotomy s r with hsr | rfl | hrs
                · have hs_left : s ∈ {t ∈ Ioo u r | 0 < g t} := ⟨⟨hs_oo.1, hsr⟩, hgs⟩
                  rw [hunion₁, mem_iUnion] at hs_left
                  rcases hs_left with ⟨i₁, hsi₁⟩
                  refine ⟨finSumFinEquiv (Sum.inl i₁), ?_⟩
                  simpa [a, b] using hsi₁
                · linarith [hgr]
                · have hs_right : s ∈ {t ∈ Ioo r v | 0 < g t} := ⟨⟨hrs, hs_oo.2⟩, hgs⟩
                  rw [hunion₂, mem_iUnion] at hs_right
                  rcases hs_right with ⟨i₂, hsi₂⟩
                  refine ⟨finSumFinEquiv (Sum.inr i₂), ?_⟩
                  simpa [a, b] using hsi₂
              · rintro ⟨i, hsi⟩
                rcases hq : finSumFinEquiv.symm i with i₁ | i₂
                · simp only [a, b, Function.comp_apply, hq, Sum.elim_inl] at hsi
                  have hs_left : s ∈ ⋃ j : Fin k₁, Ioo (a₁ j) (b₁ j) :=
                    mem_iUnion.mpr ⟨i₁, hsi⟩
                  rw [← hunion₁] at hs_left
                  exact ⟨⟨hs_left.1.1, lt_trans hs_left.1.2 hr.2⟩, hs_left.2⟩
                · simp only [a, b, Function.comp_apply, hq, Sum.elim_inr] at hsi
                  have hs_right : s ∈ ⋃ j : Fin k₂, Ioo (a₂ j) (b₂ j) :=
                    mem_iUnion.mpr ⟨i₂, hsi⟩
                  rw [← hunion₂] at hs_right
                  exact ⟨⟨lt_trans hr.1 hs_right.1.1, hs_right.1.2⟩, hs_right.2⟩
      · push Not at hex_root
        let mid : ℝ := (u + v) / 2
        have hmid : mid ∈ Ioo u v := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
        rcases lt_trichotomy (g mid) 0 with hneg | hzero | hpos
        · refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0,
            fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
          ext s
          simp only [mem_ofPred_eq, mem_iUnion, IsEmpty.exists_iff, iff_false, not_and, not_lt]
          intro hs
          by_contra hgt
          push Not at hgt
          rcases lt_trichotomy s mid with hsm | rfl | hms
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hsm.le
              (hg_cont.mono (Icc_subset_Ioo hs.1 hmid.2)) ⟨hneg.le, hgt.le⟩
            exact hex_root z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
          · linarith
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hms.le
              (hg_cont.mono (Icc_subset_Ioo hmid.1 hs.2)) ⟨hneg.le, hgt.le⟩
            exact hex_root z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0
        · exact False.elim (hex_root mid hmid hzero)
        · refine ⟨1, fun _ ↦ u, fun _ ↦ v, Nat.le_add_left 1 n,
            fun _ ↦ ⟨le_rfl, huv, le_rfl⟩,
            fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne,
            fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h, ?_⟩
          ext s
          simp only [mem_ofPred_eq, mem_iUnion, exists_const, and_iff_left_iff_imp]
          intro hs
          by_contra hle
          push Not at hle
          rcases lt_trichotomy s mid with hsm | rfl | hms
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hsm.le
              (hg_cont.mono (Icc_subset_Ioo hs.1 hmid.2)) ⟨hle, hpos.le⟩
            exact hex_root z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz0
          · linarith
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hms.le
              (hg_cont.mono (Icc_subset_Ioo hmid.1 hs.2)) ⟨hle, hpos.le⟩
            exact hex_root z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hz0

/-- Sharp connected-component decomposition: if $n \ge 1$, $r \le n$, $g \in C^r(u, v)$, and
$g^{(r)} \neq 0$ everywhere on $(u, v)$, then $\{s \in (u, v) : g(s) > 0\}$ is a disjoint union
of $k \le n$ open intervals in $(u, v)$. -/
theorem open_pos_set_eq_iUnion_Ioo_of_iteratedDeriv_ne_zero
    {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) {g : ℝ → ℝ} {u v : ℝ}
    (huv : u < v) (hg_cd : ContDiffOn ℝ r g (Ioo u v))
    (hne : ∀ s ∈ Ioo u v, iteratedDeriv r g s ≠ 0) :
    ∃ (k : ℕ) (a b : Fin k → ℝ),
      k ≤ n ∧
      (∀ i, u ≤ a i ∧ a i < b i ∧ b i ≤ v) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ Ioo (a i) (b i)) ∧
      {s ∈ Ioo u v | 0 < g s} = ⋃ i : Fin k, Ioo (a i) (b i) := by
  have hno := no_roots_of_iteratedDeriv_ne_zero r hg_cd hne
  obtain ⟨k, a, b, hk_le, hab, hord, hroot_a, hroot_b, hunion⟩ :=
    open_pos_set_eq_iUnion_Ioo_le r huv hg_cd.continuousOn hno
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Ioo (a i) (b i)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Function.onFun, Set.disjoint_left]
      intro s hsi hsj
      linarith [hsi.2, hord i j hlt, hsj.1]
    · rw [Function.onFun, Set.disjoint_left]
      intro s hsi hsj
      linarith [hsj.2, hord j i hgt, hsi.1]
  cases r with
  | zero => exact ⟨k, a, b, le_trans hk_le hn, hab, hdisj, hunion⟩
  | succ r' =>
      have hk_le_r : k ≤ r' + 1 := by
        by_contra hgt
        push Not at hgt
        have hg_cd1 : ContDiffOn ℝ 1 g (Ioo u v) :=
          hg_cd.of_le (by exact_mod_cast Nat.succ_pos r')
        have hg'_cd : ContDiffOn ℝ r' (deriv g) (Ioo u v) := by
          have h1 : ContDiffOn ℝ ((r' : ℕ∞) + 1) g (Ioo u v) := by
            simpa [Nat.cast_add, Nat.cast_one] using hg_cd
          exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
        have hne' : ∀ s ∈ Ioo u v, iteratedDeriv r' (deriv g) s ≠ 0 := by
          intro s hs
          rw [← iteratedDeriv_succ']
          exact hne s hs
        have hgap : ∀ idx : Fin (r' + 1),
            let i₀ : Fin k := ⟨idx.1, by omega⟩
            let i₁ : Fin k := ⟨idx.1 + 1, by omega⟩
            ∃ c ∈ Icc (b i₀) (a i₁), c ∈ Ioo u v ∧ deriv g c = 0 := by
          intro idx i₀ i₁
          have hi_lt : i₀ < i₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self idx.1)
          have hba : b i₀ ≤ a i₁ := hord i₀ i₁ hi_lt
          have hb_mem : b i₀ ∈ Ioo u v :=
            ⟨lt_of_le_of_lt (hab i₀).1 (hab i₀).2.1,
             lt_of_le_of_lt hba (lt_of_lt_of_le (hab i₁).2.1 (hab i₁).2.2)⟩
          have ha_mem : a i₁ ∈ Ioo u v :=
            ⟨lt_of_lt_of_le hb_mem.1 hba, lt_of_lt_of_le (hab i₁).2.1 (hab i₁).2.2⟩
          have hgb : g (b i₀) = 0 := hroot_b i₀ hb_mem.2.ne
          have hga : g (a i₁) = 0 := hroot_a i₁ ha_mem.1.ne'
          rcases eq_or_lt_of_le hba with heq | hlt
          · refine ⟨b i₀, ⟨le_rfl, heq.le⟩, hb_mem, ?_⟩
            have hd : HasDerivAt g (deriv g (b i₀)) (b i₀) :=
              ((hg_cd1.contDiffAt (isOpen_Ioo.mem_nhds hb_mem)).differentiableAt
                one_ne_zero).hasDerivAt
            have hslope := hasDerivAt_iff_tendsto_slope.mp hd
            have hle0 : deriv g (b i₀) ≤ 0 := by
              have ht_lt : Tendsto (slope g (b i₀)) (𝓝[<] (b i₀)) (𝓝 (deriv g (b i₀))) :=
                hslope.mono_left (nhdsLT_le_nhdsNE _)
              refine le_of_tendsto ht_lt ?_
              filter_upwards [Ioo_mem_nhdsLT (hab i₀).2.1] with s hs
              have hs_pos : s ∈ {t ∈ Ioo u v | 0 < g t} := by
                rw [hunion]
                exact mem_iUnion.mpr ⟨i₀, hs⟩
              rw [slope_def_field, hgb, sub_zero]
              exact (div_neg_of_pos_of_neg hs_pos.2 (sub_neg.mpr hs.2)).le
            have hge0 : 0 ≤ deriv g (b i₀) := by
              have ht_gt : Tendsto (slope g (b i₀)) (𝓝[>] (b i₀)) (𝓝 (deriv g (b i₀))) :=
                hslope.mono_left (nhdsGT_le_nhdsNE _)
              refine ge_of_tendsto ht_gt ?_
              filter_upwards [Ioo_mem_nhdsGT (lt_of_eq_of_lt heq (hab i₁).2.1)] with s hs
              have hs_pos : s ∈ {t ∈ Ioo u v | 0 < g t} := by
                rw [hunion]
                exact mem_iUnion.mpr ⟨i₁, ⟨lt_of_eq_of_lt heq.symm hs.1, hs.2⟩⟩
              rw [slope_def_field, hgb, sub_zero]
              exact div_nonneg hs_pos.2.le (sub_pos.mpr hs.1).le
            linarith
          · have hsub : Icc (b i₀) (a i₁) ⊆ Ioo u v := Icc_subset_Ioo hb_mem.1 ha_mem.2
            obtain ⟨c, hc_mem, hc_d⟩ := exists_deriv_eq_zero hlt
              (hg_cd.continuousOn.mono hsub) (hgb.trans hga.symm)
            exact ⟨c, Ioo_subset_Icc_self hc_mem, hsub (Ioo_subset_Icc_self hc_mem), hc_d⟩
        choose c hc_icc hc_oo hc_deriv using hgap
        refine no_roots_of_iteratedDeriv_ne_zero r' hg'_cd hne' ⟨c, ?_, hc_oo, hc_deriv⟩
        intro idx jdx hij
        have hc1 := (hc_icc idx).2
        have hc2 := (hc_icc jdx).1
        have ha_lt_b : a ⟨idx.1 + 1, by omega⟩ < b ⟨idx.1 + 1, by omega⟩ :=
          (hab ⟨idx.1 + 1, by omega⟩).2.1
        have hb_le : b ⟨idx.1 + 1, by omega⟩ ≤ b ⟨jdx.1, by omega⟩ := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt
          · have hfin : (⟨idx.1 + 1, by omega⟩ : Fin k) = ⟨jdx.1, by omega⟩ := Fin.ext heq
            rw [hfin]
          · exact le_trans (hord ⟨idx.1 + 1, by omega⟩ ⟨jdx.1, by omega⟩ hlt)
              (hab ⟨jdx.1, by omega⟩).2.1.le
        exact lt_of_le_of_lt hc1 (lt_of_lt_of_le ha_lt_b (le_trans hb_le hc2))
      exact ⟨k, a, b, le_trans hk_le_r hrn, hab, hdisj, hunion⟩

end Papers.arxiv_2204_11347

end
