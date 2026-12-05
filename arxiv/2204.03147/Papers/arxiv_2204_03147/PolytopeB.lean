module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03147.Defs

/-!
# Section 2.5: The Diagonal-Flanking Polytope $\mathscr{B}$ and Visual Spectrum Errata

This module formalizes Section 2.5 (`SubsectionMatrixB`) of *Visibility phenomena in hypercubes*
(`arXiv:2204.03147`), together with the two source discrepancies in that section:

1. **Visibility from the origin**: every vertex $\mathfrak{b}_h \in \mathscr{B}$ ($d \ge 2$) is
   visible from the origin (`isVisible_zero_pointB`).
2. **Pairwise visibility and Erratum #1**: the source claims pairwise visibility of $\mathscr{B}$
   for $d = 3$ or $d \ge 5$; at $d = 3$, $\mathfrak{b}_0 = (0, 1, 0, 3)$ and
   $\mathfrak{b}_1 = (0, 1, 2, 1)$ have midpoint $(0, 1, 1, 2)$ and $\gcd = 2 \ne 1$
   (`not_isVisible_pointB_three_zero_one`), whereas pairwise visibility holds for all $d \ge 4$,
   including $d = 4$ (`isVisible_pointB`).
3. **Normalized distances**: sharp $O(1/d)$ distance asymptotics from the origin
   (`exists_const_polytopeNormDist_zero_pointB`) and between interior points $1 \le j, k \le d - 1$
   (`exists_const_polytopeNormDist_pointB_interior`), uniform $O(1/\sqrt{d})$ asymptotics across
   all $0 \le j, k \le d$ (`exists_const_polytopeNormDist_pointB`) together with the boundary
   obstruction at $(d - 1, d)$ (`not_forall_const_polytopeNormDist_pointB_div`), and convergence of
   the normalized distance set to $[0, 1]$ (`isLimitSet_dist_polytopeB`).
4. **Visual spectrum and Erratum #2**: contrary to the source claim that the angle between
   $\mathfrak{b}_1$ and $\mathfrak{b}_{d-1}$ tends to $\pi/2$ and that the limit set of
   $\sigma(\mathscr{B})$ is $[0, 1]$, we show `raySin` between $\mathfrak{b}_1$ and
   $\mathfrak{b}_{d-1}$ tends to $0$ (`tendsto_raySin_pointB_one_pred`), uniformly
   $\sin \angle(\mathfrak{b}_j, \mathfrak{b}_k) = O(1/\sqrt{d})$ for $1 \le j, k \le d$
   (`exists_bound_raySin_pointB_pos`), while $\sin \angle(\mathfrak{b}_0, \mathfrak{b}_k) \ge
   1 - O(1/d)$ for $1 \le k \le d$ (`exists_bound_raySin_pointB_zero`), leaving $(1/4, 3/4)$
   disjoint from $\sigma(\mathscr{B})$ for large $d$ (`not_mem_visualSpectrumSelf_polytopeB_mid`)
   and giving the true limit set $\{0, 1\}$ (`isLimitSet_visualSpectrumSelf_polytopeB`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_03147

open scoped RealInnerProductSpace

/-! ### Coordinate helpers for `pointB` -/

private theorem pred_eq_of_pos {d h : ℕ} (hh : 1 ≤ h) (hhd : h ≤ d) :
    (h + d) % (d + 1) = h - 1 := by
  rw [show h + d = (h - 1) + (d + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem succ_eq_of_lt {d h : ℕ} (hhd : h < d) :
    (h + 1) % (d + 1) = h + 1 :=
  Nat.mod_eq_of_lt (by omega)

private theorem pred_zero (d : ℕ) : (0 + d) % (d + 1) = d := by
  rw [zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self d)]

private theorem succ_zero {d : ℕ} (hd : 1 ≤ d) : (0 + 1) % (d + 1) = 1 :=
  Nat.mod_eq_of_lt (by omega)

private theorem succ_last (d : ℕ) : (d + 1) % (d + 1) = 0 :=
  Nat.mod_self (d + 1)

private theorem pointB_apply_of_ne {d : ℕ} {h j : Fin (d + 1)}
    (h1 : j.val ≠ (h.val + d) % (d + 1)) (h2 : j.val ≠ (h.val + 1) % (d + 1)) :
    pointB d h j = (h.val : ℤ) := by
  rw [pointB_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1),
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2)]

private theorem pointB_apply_zero {d : ℕ} (hd : 2 ≤ d) (j : Fin (d + 1)) :
    pointB d 0 j = if j.val = d then (d : ℤ) else if j.val = 1 then 1 else 0 := by
  rw [pointB_def]
  simp only [Fin.val_zero, pred_zero, succ_zero (by omega : 1 ≤ d), Nat.cast_zero, Nat.cast_one]

private theorem pointB_apply_interior {d : ℕ} {h : Fin (d + 1)}
    (hh0 : 1 ≤ h.val) (hhd : h.val ≤ d - 1) (j : Fin (d + 1)) :
    pointB d h j =
      if j.val = h.val - 1 then ((h.val - 1 : ℕ) : ℤ)
      else if j.val = h.val + 1 then ((h.val + 1 : ℕ) : ℤ)
      else (h.val : ℤ) := by
  have hlt : h.val < d := by omega
  rw [pointB_def, pred_eq_of_pos hh0 (Nat.le_of_lt hlt), succ_eq_of_lt hlt]

private theorem pointB_apply_last {d : ℕ} (hd : 2 ≤ d) {h : Fin (d + 1)}
    (hh : h.val = d) (j : Fin (d + 1)) :
    pointB d h j =
      if j.val = d - 1 then ((d - 1 : ℕ) : ℤ)
      else if j.val = 0 then 0
      else (d : ℤ) := by
  rw [pointB_def, hh, pred_eq_of_pos (by omega) le_rfl, succ_last]
  simp

/-! ### Visibility from the origin, Erratum #1, and pairwise visibility -/

/-- Every vertex $\mathfrak{b}_h \in \mathscr{B}$ in dimension $d \ge 2$ is visible from the
origin $\mathbf{0}$. -/
theorem isVisible_zero_pointB {d : ℕ} (hd : 2 ≤ d) (h : Fin (d + 1)) :
    IsVisible 0 (pointB d h) := by
  rw [isVisible_zero_iff]
  set g : ℕ := (Finset.univ : Finset (Fin (d + 1))).gcd (fun i ↦ Int.natAbs (pointB d h i))
  by_cases h0 : h.val = 0
  · have hh : h = 0 := Fin.ext h0
    subst hh
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    have hi₁ : pointB d 0 i₁ = 1 := by
      rw [pointB_apply_zero hd]
      have hne : (1 : ℕ) ≠ d := by omega
      simp [i₁, hne]
    have hdvd : g ∣ Int.natAbs (pointB d 0 i₁) := Finset.gcd_dvd (Finset.mem_univ i₁)
    rw [hi₁] at hdvd
    exact Nat.dvd_one.mp hdvd
  · by_cases hlast : h.val = d
    · let i₀ : Fin (d + 1) := ⟨d - 1, by omega⟩
      let i₁ : Fin (d + 1) := ⟨d, by omega⟩
      have hi₀ : pointB d h i₀ = ((d - 1 : ℕ) : ℤ) := by
        rw [pointB_apply_last hd hlast]
        simp [i₀]
      have hi₁ : pointB d h i₁ = (d : ℤ) := by
        rw [pointB_apply_last hd hlast]
        have hne1 : d ≠ d - 1 := by omega
        have hne0 : d ≠ 0 := by omega
        simp [i₁, hne1, hne0]
      have hdvd0 : (g : ℤ) ∣ pointB d h i₀ :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i₀))
      have hdvd1 : (g : ℤ) ∣ pointB d h i₁ :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i₁))
      rw [hi₀] at hdvd0
      rw [hi₁] at hdvd1
      have hdvd_one : (g : ℤ) ∣ 1 := by
        have hsub := dvd_sub hdvd1 hdvd0
        have heq : (d : ℤ) - ((d - 1 : ℕ) : ℤ) = 1 := by omega
        rwa [heq] at hsub
      exact Nat.dvd_one.mp (Int.natCast_dvd.mp hdvd_one)
    · have hh0 : 1 ≤ h.val := Nat.pos_of_ne_zero h0
      have hhd : h.val ≤ d - 1 := by omega
      let i₀ : Fin (d + 1) := h
      let i₁ : Fin (d + 1) := ⟨h.val + 1, by omega⟩
      have hi₀ : pointB d h i₀ = (h.val : ℤ) := by
        rw [pointB_apply_interior hh0 hhd]
        have hne1 : h.val ≠ h.val - 1 := by omega
        simp [i₀, hne1]
      have hi₁ : pointB d h i₁ = ((h.val + 1 : ℕ) : ℤ) := by
        rw [pointB_apply_interior hh0 hhd]
        have hne1 : h.val + 1 ≠ h.val - 1 := by omega
        simp [i₁, hne1]
      have hdvd0 : (g : ℤ) ∣ pointB d h i₀ :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i₀))
      have hdvd1 : (g : ℤ) ∣ pointB d h i₁ :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i₁))
      rw [hi₀] at hdvd0
      rw [hi₁] at hdvd1
      have hdvd_one : (g : ℤ) ∣ 1 := by
        have hsub := dvd_sub hdvd1 hdvd0
        have heq : ((h.val + 1 : ℕ) : ℤ) - (h.val : ℤ) = 1 := by omega
        rwa [heq] at hsub
      exact Nat.dvd_one.mp (Int.natCast_dvd.mp hdvd_one)

/-- Erratum #1 counterexample: at $d = 3$, $\mathfrak{b}_0 = (0, 1, 0, 3)$ and
$\mathfrak{b}_1 = (0, 1, 2, 1)$ are not visible from each other because their difference
$(0, 0, -2, 2)$ has $\gcd = 2 \ne 1$ (their midpoint $(0, 1, 1, 2)$ lies on the lattice segment
between them). -/
theorem not_isVisible_pointB_three_zero_one :
    ¬ IsVisible (pointB 3 0) (pointB 3 1) := by
  decide

private theorem exists_bulk_index {d : ℕ} (hd : 4 ≤ d) (j k : Fin (d + 1)) :
    ∃ i₀ : Fin (d + 1),
      i₀.val ≠ (j.val + d) % (d + 1) ∧ i₀.val ≠ (j.val + 1) % (d + 1) ∧
      i₀.val ≠ (k.val + d) % (d + 1) ∧ i₀.val ≠ (k.val + 1) % (d + 1) := by
  let a₁ : Fin (d + 1) := ⟨(j.val + d) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  let a₂ : Fin (d + 1) := ⟨(j.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  let a₃ : Fin (d + 1) := ⟨(k.val + d) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  let a₄ : Fin (d + 1) := ⟨(k.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  let bad : Finset (Fin (d + 1)) := {a₁, a₂, a₃, a₄}
  have hbad : bad.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  have hlt : bad.card < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨i₀, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply hi₀
  · have h : i₀ = a₁ := Fin.ext heq; simp [bad, h]
  · have h : i₀ = a₂ := Fin.ext heq; simp [bad, h]
  · have h : i₀ = a₃ := Fin.ext heq; simp [bad, h]
  · have h : i₀ = a₄ := Fin.ext heq; simp [bad, h]

/-- For every dimension $d \ge 3$, the indexing map $h \mapsto \mathfrak{b}_h$ is injective, so
$\mathscr{B}$ has $d + 1$ distinct vertices. -/
theorem pointB_injective {d : ℕ} (hd : 3 ≤ d) : Function.Injective (pointB d) := by
  by_cases hd3 : d = 3
  · subst hd3
    decide
  · have hd4 : 4 ≤ d := by omega
    intro j k hjk
    obtain ⟨i₀, h1, h2, h3, h4⟩ := exists_bulk_index hd4 j k
    have hi₀ := congr_fun hjk i₀
    rw [pointB_apply_of_ne h1 h2, pointB_apply_of_ne h3 h4] at hi₀
    exact Fin.ext (Int.ofNat.inj hi₀)

private theorem exists_perturbed_diff_one {d : ℕ} (hd5 : 5 ≤ d) {j k : Fin (d + 1)}
    (hlt : j.val < k.val) :
    ∃ i₁ : Fin (d + 1),
      pointB d j i₁ - pointB d k i₁ = (j.val : ℤ) - (k.val : ℤ) + 1 ∨
      pointB d j i₁ - pointB d k i₁ = (j.val : ℤ) - (k.val : ℤ) - 1 := by
  by_cases hk : k.val < d
  · have hk1 : 1 ≤ k.val := by omega
    have hkd : k.val ≤ d - 1 := by omega
    by_cases hjk_edge : j.val = 0 ∧ k.val = d - 1
    · obtain ⟨hj0, hkd1⟩ := hjk_edge
      have hjfin : j = 0 := Fin.ext hj0
      refine ⟨⟨d - 2, by omega⟩, Or.inl ?_⟩
      have hb0 : pointB d j ⟨d - 2, by omega⟩ = 0 := by
        rw [hjfin, pointB_apply_zero (by omega)]
        have hne1 : d - 2 ≠ d := by omega
        have hne2 : d - 2 ≠ 1 := by omega
        simp [hne1, hne2]
      have hbk : pointB d k ⟨d - 2, by omega⟩ = ((k.val - 1 : ℕ) : ℤ) := by
        rw [pointB_apply_interior hk1 hkd]
        have heq : d - 2 = k.val - 1 := by omega
        simp [heq]
      rw [hb0, hbk]
      omega
    · refine ⟨⟨k.val + 1, by omega⟩, Or.inr ?_⟩
      have hbj : pointB d j ⟨k.val + 1, by omega⟩ = (j.val : ℤ) := by
        refine pointB_apply_of_ne ?_ ?_ <;> dsimp only
        · by_cases hj0 : j.val = 0
          · rw [hj0, pred_zero]; omega
          · rw [pred_eq_of_pos (Nat.pos_of_ne_zero hj0) (by omega)]; omega
        · rw [succ_eq_of_lt (by omega)]; omega
      have hbk : pointB d k ⟨k.val + 1, by omega⟩ = ((k.val + 1 : ℕ) : ℤ) := by
        rw [pointB_apply_interior hk1 hkd]
        have hne : k.val + 1 ≠ k.val - 1 := by omega
        simp [hne]
      rw [hbj, hbk]
      omega
  · have hkd : k.val = d := by omega
    by_cases hj_edge : j.val = d - 2
    · refine ⟨⟨d - 3, by omega⟩, Or.inr ?_⟩
      have hj1 : 1 ≤ j.val := by omega
      have hjd : j.val ≤ d - 1 := by omega
      have hbj : pointB d j ⟨d - 3, by omega⟩ = ((j.val - 1 : ℕ) : ℤ) := by
        rw [pointB_apply_interior hj1 hjd]
        have heq : d - 3 = j.val - 1 := by omega
        simp [heq]
      have hbk : pointB d k ⟨d - 3, by omega⟩ = (d : ℤ) := by
        rw [pointB_apply_last (by omega) hkd]
        have hne1 : d - 3 ≠ d - 1 := by omega
        have hne2 : d - 3 ≠ 0 := by omega
        simp [hne1, hne2]
      rw [hbj, hbk, hkd]
      omega
    · refine ⟨⟨d - 1, by omega⟩, Or.inl ?_⟩
      have hbj : pointB d j ⟨d - 1, by omega⟩ = (j.val : ℤ) := by
        refine pointB_apply_of_ne ?_ ?_ <;> dsimp only
        · by_cases hj0 : j.val = 0
          · rw [hj0, pred_zero]; omega
          · rw [pred_eq_of_pos (Nat.pos_of_ne_zero hj0) (by omega)]; omega
        · rw [succ_eq_of_lt (by omega)]; omega
      have hbk : pointB d k ⟨d - 1, by omega⟩ = ((d - 1 : ℕ) : ℤ) := by
        rw [pointB_apply_last (by omega) hkd]
        simp
      rw [hbj, hbk, hkd]
      omega

/-- Repaired pairwise visibility theorem for $\mathscr{B}$: in every dimension $d \ge 4$
(including $d = 4$, which is omitted in the paper), all distinct vertices $\mathfrak{b}_j$ and
$\mathfrak{b}_k$ are mutually visible. -/
theorem isVisible_pointB {d : ℕ} (hd : 4 ≤ d) {j k : Fin (d + 1)} (hjk : j ≠ k) :
    IsVisible (pointB d j) (pointB d k) := by
  by_cases hd4 : d = 4
  · subst hd4
    have h4 : ∀ a b : Fin 5, a ≠ b → IsVisible (pointB 4 a) (pointB 4 b) := by decide
    exact h4 j k hjk
  · have hd5 : 5 ≤ d := by omega
    wlog hlt : j.val < k.val generalizing j k
    · have hkj : k.val < j.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hjk).symm
      exact isVisible_symm (this hjk.symm hkj)
    rw [isVisible_iff_forall_dvd]
    refine ⟨(pointB_injective (by omega)).ne hjk, fun b hb hdiv ↦ ?_⟩
    obtain ⟨i₀, h1, h2, h3, h4⟩ := exists_bulk_index hd j k
    have hi₀ : (b : ℤ) ∣ (j.val : ℤ) - (k.val : ℤ) := by
      have hdvd := hdiv i₀
      rwa [pointB_apply_of_ne h1 h2, pointB_apply_of_ne h3 h4] at hdvd
    obtain ⟨i₁, hi₁⟩ := exists_perturbed_diff_one hd5 hlt
    have hi₁_dvd := hdiv i₁
    have hdvd_one : (b : ℤ) ∣ 1 := by
      rcases hi₁ with hplus | hminus
      · rw [hplus] at hi₁_dvd
        have hsub := dvd_sub hi₁_dvd hi₀
        have heq : ((j.val : ℤ) - (k.val : ℤ) + 1) - ((j.val : ℤ) - (k.val : ℤ)) = 1 := by ring
        rwa [heq] at hsub
      · rw [hminus] at hi₁_dvd
        have hsub := dvd_sub hi₀ hi₁_dvd
        have heq : ((j.val : ℤ) - (k.val : ℤ)) - ((j.val : ℤ) - (k.val : ℤ) - 1) = 1 := by ring
        rwa [heq] at hsub
    have hle : b ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd.mp hdvd_one)
    omega

/-! ### Diagonal decomposition, norms, and inner products of `pointB` -/

private noncomputable def diagVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  toEuclidean (fun _ ↦ 1)

private noncomputable def remVec (d : ℕ) (h : Fin (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  toEuclidean (pointB d h) - (h.val : ℝ) • diagVec d

private theorem diagVec_apply (d : ℕ) (i : Fin (d + 1)) : diagVec d i = 1 := by
  simp [diagVec]

private theorem norm_diagVec (d : ℕ) : ‖diagVec d‖ = Real.sqrt ((d : ℝ) + 1) := by
  have hsq : ‖diagVec d‖ ^ 2 = (d : ℝ) + 1 := by
    rw [diagVec, norm_sq_toEuclidean]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private theorem toEuclidean_pointB_eq (d : ℕ) (h : Fin (d + 1)) :
    toEuclidean (pointB d h) = (h.val : ℝ) • diagVec d + remVec d h := by
  simp [remVec]

private theorem sum_fin_two_support {d : ℕ} (f : Fin (d + 1) → ℝ) {a b : Fin (d + 1)}
    (hab : a ≠ b) (hf : ∀ i : Fin (d + 1), i ≠ a → i ≠ b → f i = 0) :
    ∑ i : Fin (d + 1), f i = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a) f hb]
  have hzero : ∑ i ∈ (Finset.univ.erase a).erase b, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    exact hf i hi.2.1 hi.1
  rw [hzero, add_zero]

private theorem norm_sq_remVec_interior {d : ℕ} (hd : 2 ≤ d) {h : Fin (d + 1)}
    (hh0 : 1 ≤ h.val) (hhd : h.val ≤ d - 1) :
    ‖remVec d h‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  let a : Fin (d + 1) := ⟨h.val - 1, by omega⟩
  let b : Fin (d + 1) := ⟨h.val + 1, by omega⟩
  have hab : a ≠ b := fun heq ↦ by have := congr_arg Fin.val heq; dsimp only [a, b] at this; omega
  have hzero : ∀ i : Fin (d + 1), i ≠ a → i ≠ b → ‖remVec d h i‖ ^ 2 = 0 := by
    intro i hia hib
    have h1 : i.val ≠ h.val - 1 := fun hv ↦ hia (Fin.ext hv)
    have h2 : i.val ≠ h.val + 1 := fun hv ↦ hib (Fin.ext hv)
    simp [remVec, pointB_apply_interior hh0 hhd, diagVec_apply, h1, h2]
  rw [sum_fin_two_support _ hab hzero]
  have ha : remVec d h a = -1 := by
    simp only [remVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuclidean_apply,
      diagVec_apply, mul_one, pointB_apply_interior hh0 hhd]
    simp [a, Nat.cast_sub hh0]
  have hb : remVec d h b = 1 := by
    simp only [remVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuclidean_apply,
      diagVec_apply, mul_one, pointB_apply_interior hh0 hhd]
    have hne : b.val ≠ h.val - 1 := by dsimp only [b]; omega
    simp [b, hne]
  rw [ha, hb]
  norm_num

private theorem norm_remVec_interior {d : ℕ} (hd : 2 ≤ d) {h : Fin (d + 1)}
    (hh0 : 1 ≤ h.val) (hhd : h.val ≤ d - 1) :
    ‖remVec d h‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_remVec_interior hd hh0 hhd]

private theorem norm_sq_remVec_zero {d : ℕ} (hd : 2 ≤ d) :
    ‖remVec d 0‖ ^ 2 = (d : ℝ) ^ 2 + 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  let a : Fin (d + 1) := ⟨d, by omega⟩
  let b : Fin (d + 1) := ⟨1, by omega⟩
  have hab : a ≠ b := fun heq ↦ by have := congr_arg Fin.val heq; dsimp only [a, b] at this; omega
  have hzero : ∀ i : Fin (d + 1), i ≠ a → i ≠ b → ‖remVec d 0 i‖ ^ 2 = 0 := by
    intro i hia hib
    have h1 : i.val ≠ d := fun hv ↦ hia (Fin.ext hv)
    have h2 : i.val ≠ 1 := fun hv ↦ hib (Fin.ext hv)
    simp [remVec, pointB_apply_zero hd, h1, h2]
  rw [sum_fin_two_support _ hab hzero]
  have ha : remVec d 0 a = (d : ℝ) := by
    simp [remVec, pointB_apply_zero hd, a]
  have hb : remVec d 0 b = 1 := by
    have hne : (1 : ℕ) ≠ d := by omega
    simp [remVec, pointB_apply_zero hd, b, hne]
  rw [ha, hb]
  simp

private theorem norm_sq_remVec_last {d : ℕ} (hd : 2 ≤ d) {h : Fin (d + 1)} (hh : h.val = d) :
    ‖remVec d h‖ ^ 2 = (d : ℝ) ^ 2 + 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  let a : Fin (d + 1) := ⟨d - 1, by omega⟩
  let b : Fin (d + 1) := ⟨0, by omega⟩
  have hab : a ≠ b := fun heq ↦ by have := congr_arg Fin.val heq; dsimp only [a, b] at this; omega
  have hzero : ∀ i : Fin (d + 1), i ≠ a → i ≠ b → ‖remVec d h i‖ ^ 2 = 0 := by
    intro i hia hib
    have h1 : i.val ≠ d - 1 := fun hv ↦ hia (Fin.ext hv)
    have h2 : i.val ≠ 0 := fun hv ↦ hib (Fin.ext hv)
    simp [remVec, pointB_apply_last hd hh, diagVec_apply, hh, h1, h2]
  rw [sum_fin_two_support _ hab hzero]
  have ha : remVec d h a = -1 := by
    simp only [remVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuclidean_apply,
      diagVec_apply, mul_one, pointB_apply_last hd hh, hh]
    simp [a, Nat.cast_sub (by omega : 1 ≤ d)]
  have hb : remVec d h b = -(d : ℝ) := by
    have hne : (0 : ℕ) ≠ d - 1 := by omega
    simp [remVec, pointB_apply_last hd hh, diagVec_apply, hh, b, hne]
  rw [ha, hb]
  simp [add_comm]

private theorem norm_remVec_le {d : ℕ} (hd : 2 ≤ d) (h : Fin (d + 1)) :
    ‖remVec d h‖ ≤ (d : ℝ) + 1 := by
  have hsq : ‖remVec d h‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    by_cases h0 : h.val = 0
    · have hh : h = 0 := Fin.ext h0
      rw [hh, norm_sq_remVec_zero hd]
      nlinarith
    · by_cases hl : h.val = d
      · rw [norm_sq_remVec_last hd hl]
        nlinarith
      · rw [norm_sq_remVec_interior hd (Nat.pos_of_ne_zero h0) (by omega)]
        nlinarith
  nlinarith [norm_nonneg (remVec d h), (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]

private theorem norm_sq_pointB_interior {d : ℕ} (hd : 2 ≤ d) {h : Fin (d + 1)}
    (hh0 : 1 ≤ h.val) (hhd : h.val ≤ d - 1) :
    ‖toEuclidean (pointB d h)‖ ^ 2 = ((d : ℝ) + 1) * (h.val : ℝ) ^ 2 + 2 := by
  rw [norm_sq_toEuclidean]
  let a : Fin (d + 1) := ⟨h.val - 1, by omega⟩
  let b : Fin (d + 1) := ⟨h.val + 1, by omega⟩
  have hab : a ≠ b := fun heq ↦ by have := congr_arg Fin.val heq; dsimp only [a, b] at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hb]
  have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, ((pointB d h i : ℝ) ^ 2) =
      ∑ _i ∈ (Finset.univ.erase a).erase b, (h.val : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    have hval1 : i.val ≠ h.val - 1 := fun hv ↦ hi.2.1 (Fin.ext hv)
    have hval2 : i.val ≠ h.val + 1 := fun hv ↦ hi.1 (Fin.ext hv)
    rw [pointB_apply_interior hh0 hhd, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hval1),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hval2)]
    norm_cast
  have hcard : ((Finset.univ.erase a).erase b).card = d - 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hrest, Finset.sum_const, nsmul_eq_mul, hcard]
  have ha : (pointB d h a : ℝ) = (h.val : ℝ) - 1 := by
    rw [pointB_apply_interior hh0 hhd]
    simp [a, Nat.cast_sub hh0]
  have hbval : (pointB d h b : ℝ) = (h.val : ℝ) + 1 := by
    rw [pointB_apply_interior hh0 hhd]
    have hne : b.val ≠ h.val - 1 := by dsimp only [b]; omega
    simp [b, hne]
  have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [ha, hbval, hdsub]
  ring

private theorem norm_sq_pointB_last {d : ℕ} (hd : 2 ≤ d) {h : Fin (d + 1)} (hh : h.val = d) :
    ‖toEuclidean (pointB d h)‖ ^ 2 = (d : ℝ) ^ 3 - 2 * (d : ℝ) + 1 := by
  rw [norm_sq_toEuclidean]
  let a : Fin (d + 1) := ⟨d - 1, by omega⟩
  let b : Fin (d + 1) := ⟨0, by omega⟩
  have hab : a ≠ b := fun heq ↦ by have := congr_arg Fin.val heq; dsimp only [a, b] at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hb]
  have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, ((pointB d h i : ℝ) ^ 2) =
      ∑ _i ∈ (Finset.univ.erase a).erase b, (d : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    have hval1 : i.val ≠ d - 1 := fun hv ↦ hi.2.1 (Fin.ext hv)
    have hval2 : i.val ≠ 0 := fun hv ↦ hi.1 (Fin.ext hv)
    rw [pointB_apply_last hd hh, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hval1),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hval2)]
    norm_cast
  have hcard : ((Finset.univ.erase a).erase b).card = d - 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hrest, Finset.sum_const, nsmul_eq_mul, hcard]
  have ha : (pointB d h a : ℝ) = (d : ℝ) - 1 := by
    rw [pointB_apply_last hd hh]
    simp [a, Nat.cast_sub (by omega : 1 ≤ d)]
  have hbval : (pointB d h b : ℝ) = 0 := by
    rw [pointB_apply_last hd hh]
    have hne : b.val ≠ d - 1 := by dsimp only [b]; omega
    simp [b, hne]
  have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [ha, hbval, hdsub]
  ring

/-! ### Normalized distances in $\mathscr{B}$ -/

private theorem sqrt_succ_sub_sqrt_le {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt ((d : ℝ) + 1) - Real.sqrt d ≤ 1 / (2 * Real.sqrt d) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hmul : (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d) *
      (Real.sqrt ((d : ℝ) + 1) + Real.sqrt d) = 1 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))]
  have hsum : 2 * Real.sqrt d ≤ Real.sqrt ((d : ℝ) + 1) + Real.sqrt d := by
    linarith [Real.sqrt_le_sqrt (by linarith : (d : ℝ) ≤ (d : ℝ) + 1)]
  have hdiv : Real.sqrt ((d : ℝ) + 1) - Real.sqrt d =
      1 / (Real.sqrt ((d : ℝ) + 1) + Real.sqrt d) := by
    rw [eq_div_iff (by linarith)]
    exact hmul
  rw [hdiv]
  exact one_div_le_one_div_of_le (by positivity) hsum

private theorem abs_mul_sqrt_succ_sub_sqrt_le {a : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (ha0 : 0 ≤ a) (had : a ≤ (d : ℝ)) :
    |(a * Real.sqrt ((d : ℝ) + 1) - a * Real.sqrt d)| ≤ Real.sqrt d / 2 := by
  have hfac : a * Real.sqrt ((d : ℝ) + 1) - a * Real.sqrt d =
      a * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d) := by ring
  have hsub_nonneg : 0 ≤ Real.sqrt ((d : ℝ) + 1) - Real.sqrt d :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  rw [hfac, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hsub_nonneg]
  calc a * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d)
      ≤ (d : ℝ) * (1 / (2 * Real.sqrt d)) :=
        mul_le_mul had (sqrt_succ_sub_sqrt_le hd) hsub_nonneg (by positivity)
    _ = Real.sqrt d / 2 := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        field_simp
        linarith

private theorem div_sqrt_lt_of_ceil_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) {d : ℕ}
    (hd : Nat.ceil ((C / ε) ^ 2) + 1 ≤ d) : C / Real.sqrt d < ε := by
  have hceil := Nat.le_ceil ((C / ε) ^ 2)
  have hNd : (Nat.ceil ((C / ε) ^ 2) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_gt : (C / ε) ^ 2 < (d : ℝ) := by linarith
  have hsqrt_gt : C / ε < Real.sqrt d := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) hd_gt
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith [sq_nonneg (C / ε)])
  rw [div_lt_iff₀ hs_pos]
  have hmul := mul_lt_mul_of_pos_right hsqrt_gt hε
  rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at hmul

private theorem div_nat_lt_of_ceil_le {C ε : ℝ} (hε : 0 < ε) {d : ℕ}
    (hd : Nat.ceil (C / ε) + 1 ≤ d) : C / (d : ℝ) < ε := by
  have hceil := Nat.le_ceil (C / ε)
  have hNd : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hgt : C / ε < (d : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ hd_pos]
  have hmul := mul_lt_mul_of_pos_right hgt hε
  rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at hmul

/-- Normalized distances between interior vertices $\mathfrak{b}_j$ and $\mathfrak{b}_k$
($1 \le j, k \le d - 1$) satisfy $\mathfrak{d}_d(\mathfrak{b}_j, \mathfrak{b}_k) =
\frac{|k - j|}{d} + O(1/d)$. -/
theorem exists_const_polytopeNormDist_pointB_interior :
    ∃ C > 0, ∀ {d : ℕ}, 2 ≤ d → ∀ {j k : Fin (d + 1)},
      1 ≤ j.val → j.val ≤ d - 1 → 1 ≤ k.val → k.val ≤ d - 1 →
      |polytopeNormDist d (pointB d j) (pointB d k) -
        |(k.val : ℝ) - (j.val : ℝ)| / d| ≤ C / d := by
  refine ⟨3, by norm_num, fun {d} hd {j k} hj1 hjd hk1 hkd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hden_pos : 0 < (d : ℝ) * Real.sqrt d := mul_pos hd_pos hs_pos
  have heuc : eucDist (pointB d j) (pointB d k) =
      ‖((k.val : ℝ) - (j.val : ℝ)) • diagVec d + (remVec d k - remVec d j)‖ := by
    rw [eucDist_comm, eucDist_def, dist_eq_norm, toEuclidean_pointB_eq, toEuclidean_pointB_eq]
    congr 1
    rw [sub_smul]
    abel
  have htri : |(eucDist (pointB d j) (pointB d k) -
      |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt ((d : ℝ) + 1))| ≤ 2 * Real.sqrt 2 := by
    have h1 := abs_norm_sub_norm_le
      (((k.val : ℝ) - (j.val : ℝ)) • diagVec d + (remVec d k - remVec d j))
      (((k.val : ℝ) - (j.val : ℝ)) • diagVec d)
    have hsub_eq : (((k.val : ℝ) - (j.val : ℝ)) • diagVec d + (remVec d k - remVec d j)) -
        ((k.val : ℝ) - (j.val : ℝ)) • diagVec d = remVec d k - remVec d j := by abel
    rw [← heuc, norm_smul, Real.norm_eq_abs, norm_diagVec, hsub_eq] at h1
    have hrem : ‖remVec d k - remVec d j‖ ≤ 2 * Real.sqrt 2 := by
      calc ‖remVec d k - remVec d j‖ ≤ ‖remVec d k‖ + ‖remVec d j‖ := norm_sub_le _ _
        _ = Real.sqrt 2 + Real.sqrt 2 := by
          rw [norm_remVec_interior hd hk1 hkd, norm_remVec_interior hd hj1 hjd]
        _ = 2 * Real.sqrt 2 := by ring
    exact h1.trans hrem
  have hdiff_le : |(k.val : ℝ) - (j.val : ℝ)| ≤ (d : ℝ) := by
    have hjle : (j.val : ℝ) ≤ d := by exact_mod_cast (by omega : j.val ≤ d)
    have hkle : (k.val : ℝ) ≤ d := by exact_mod_cast (by omega : k.val ≤ d)
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val),
      (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]
  have hsqrt := abs_mul_sqrt_succ_sub_sqrt_le (by omega : 1 ≤ d) (abs_nonneg _) hdiff_le
  have hcomb : |(eucDist (pointB d j) (pointB d k) -
      |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d)| ≤ 2 * Real.sqrt 2 + Real.sqrt d / 2 := by
    calc |(eucDist (pointB d j) (pointB d k) - |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d)|
        = |(eucDist (pointB d j) (pointB d k) -
            |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt ((d : ℝ) + 1)) +
            (|(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt ((d : ℝ) + 1) -
            |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * Real.sqrt 2 + Real.sqrt d / 2 := add_le_add htri hsqrt
  have hnorm_eq : polytopeNormDist d (pointB d j) (pointB d k) -
      |(k.val : ℝ) - (j.val : ℝ)| / d =
      (eucDist (pointB d j) (pointB d k) - |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d) /
        ((d : ℝ) * Real.sqrt d) := by
    rw [polytopeNormDist_def]
    field_simp
  rw [hnorm_eq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hd_pos]
  have hs2_le : Real.sqrt 2 ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hd)
  nlinarith [hs_pos]

/-- Uniform normalized distance estimate for all vertices $\mathfrak{b}_j, \mathfrak{b}_k \in
\mathscr{B}$ ($0 \le j, k \le d$): $\mathfrak{d}_d(\mathfrak{b}_j, \mathfrak{b}_k) =
\frac{|k - j|}{d} + O(1/\sqrt{d})$. -/
theorem exists_const_polytopeNormDist_pointB :
    ∃ C > 0, ∀ {d : ℕ}, 2 ≤ d → ∀ (j k : Fin (d + 1)),
      |polytopeNormDist d (pointB d j) (pointB d k) -
        |(k.val : ℝ) - (j.val : ℝ)| / d| ≤ C / Real.sqrt d := by
  refine ⟨4, by norm_num, fun {d} hd j k ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hden_pos : 0 < (d : ℝ) * Real.sqrt d := mul_pos hd_pos hs_pos
  have heuc : eucDist (pointB d j) (pointB d k) =
      ‖((k.val : ℝ) - (j.val : ℝ)) • diagVec d + (remVec d k - remVec d j)‖ := by
    rw [eucDist_comm, eucDist_def, dist_eq_norm, toEuclidean_pointB_eq, toEuclidean_pointB_eq]
    congr 1
    rw [sub_smul]
    abel
  have htri : |(eucDist (pointB d j) (pointB d k) -
      |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt ((d : ℝ) + 1))| ≤ 3 * (d : ℝ) := by
    have h1 := abs_norm_sub_norm_le
      (((k.val : ℝ) - (j.val : ℝ)) • diagVec d + (remVec d k - remVec d j))
      (((k.val : ℝ) - (j.val : ℝ)) • diagVec d)
    have hsub_eq : (((k.val : ℝ) - (j.val : ℝ)) • diagVec d + (remVec d k - remVec d j)) -
        ((k.val : ℝ) - (j.val : ℝ)) • diagVec d = remVec d k - remVec d j := by abel
    rw [← heuc, norm_smul, Real.norm_eq_abs, norm_diagVec, hsub_eq] at h1
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hrem : ‖remVec d k - remVec d j‖ ≤ 3 * (d : ℝ) := by
      calc ‖remVec d k - remVec d j‖ ≤ ‖remVec d k‖ + ‖remVec d j‖ := norm_sub_le _ _
        _ ≤ ((d : ℝ) + 1) + ((d : ℝ) + 1) :=
          add_le_add (norm_remVec_le hd k) (norm_remVec_le hd j)
        _ ≤ 3 * (d : ℝ) := by linarith
    exact h1.trans hrem
  have hdiff_le : |(k.val : ℝ) - (j.val : ℝ)| ≤ (d : ℝ) := by
    have hjle : (j.val : ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have hkle : (k.val : ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ k.isLt)
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val),
      (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]
  have hsqrt := abs_mul_sqrt_succ_sub_sqrt_le (by omega : 1 ≤ d) (abs_nonneg _) hdiff_le
  have hcomb : |(eucDist (pointB d j) (pointB d k) -
      |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d)| ≤ 3 * (d : ℝ) + Real.sqrt d / 2 := by
    calc |(eucDist (pointB d j) (pointB d k) - |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d)|
        = |(eucDist (pointB d j) (pointB d k) -
            |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt ((d : ℝ) + 1)) +
            (|(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt ((d : ℝ) + 1) -
            |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 * (d : ℝ) + Real.sqrt d / 2 := add_le_add htri hsqrt
  have hnorm_eq : polytopeNormDist d (pointB d j) (pointB d k) -
      |(k.val : ℝ) - (j.val : ℝ)| / d =
      (eucDist (pointB d j) (pointB d k) - |(k.val : ℝ) - (j.val : ℝ)| * Real.sqrt d) /
        ((d : ℝ) * Real.sqrt d) := by
    rw [polytopeNormDist_def]
    field_simp
  rw [hnorm_eq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hs_pos]
  have hs_le : Real.sqrt d ≤ (d : ℝ) := by
    have hsq : Real.sqrt d ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))]
      have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    nlinarith [hs_pos]
  nlinarith [hs_pos]

/-- Boundary obstruction at $k = d$: $\mathfrak{d}_d(\mathfrak{b}_{d-1}, \mathfrak{b}_d)$
is of order $1/\sqrt{d}$ rather than $1/d + O(1/d)$, so no uniform $O(1/d)$ bound holds across all
pairs $1 \le j, k \le d$. -/
theorem not_forall_const_polytopeNormDist_pointB_div :
    ¬ ∃ C > 0, ∀ {d : ℕ}, 2 ≤ d → ∀ {j k : Fin (d + 1)}, 1 ≤ j.val → 1 ≤ k.val →
      |polytopeNormDist d (pointB d j) (pointB d k) -
        |(k.val : ℝ) - (j.val : ℝ)| / d| ≤ C / d := by
  rintro ⟨C, hC, hbound⟩
  let m : ℕ := Nat.ceil C + 4
  have hm_ge : 4 ≤ m := by omega
  have hm_gt : C + 3 ≤ (m : ℝ) := by
    have := Nat.le_ceil C
    have hm_eq : (m : ℝ) = (Nat.ceil C : ℝ) + 4 := by norm_cast
    linarith
  let d : ℕ := m ^ 2
  have hd_ge : 16 ≤ d := by
    have : 4 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm_ge 2
    simpa [d] using this
  let j : Fin (d + 1) := ⟨d - 1, by omega⟩
  let k : Fin (d + 1) := ⟨d, by omega⟩
  have hspec := hbound (by omega : 2 ≤ d) (j := j) (k := k) (by simp [j]; omega)
    (by simp [k]; omega)
  have hbj0 : pointB d j ⟨0, by omega⟩ = ((d - 1 : ℕ) : ℤ) := by
    rw [pointB_apply_interior (by simp [j]; omega) (by simp [j])]
    have hne1 : (0 : ℕ) ≠ j.val - 1 := by simp [j]; omega
    simp [hne1, j]
  have hbk0 : pointB d k ⟨0, by omega⟩ = 0 := by
    rw [pointB_apply_last (by omega) rfl]
    have hne : (0 : ℕ) ≠ d - 1 := by omega
    simp [hne]
  have heuc_sq : ((d : ℝ) - 1) ^ 2 ≤ eucDist (pointB d j) (pointB d k) ^ 2 := by
    rw [eucDist_sq]
    have hterm : ((pointB d k ⟨0, by omega⟩ : ℝ) - (pointB d j ⟨0, by omega⟩ : ℝ)) ^ 2 ≤
        ∑ i : Fin (d + 1), ((pointB d k i : ℝ) - (pointB d j i : ℝ)) ^ 2 :=
      Finset.single_le_sum
        (fun i _ ↦ sq_nonneg ((pointB d k i : ℝ) - (pointB d j i : ℝ)))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin (d + 1)))
    have hcast : (((d - 1 : ℕ) : ℤ) : ℝ) = (d : ℝ) - 1 := by
      simp [Nat.cast_sub (by omega : 1 ≤ d)]
    rw [hbj0, hbk0, hcast, Int.cast_zero] at hterm
    nlinarith
  have heuc_ge : (d : ℝ) - 1 ≤ eucDist (pointB d j) (pointB d k) := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    nlinarith [eucDist_nonneg (pointB d j) (pointB d k)]
  have hsqrt_d : Real.sqrt (d : ℝ) = (m : ℝ) := by
    have hdm : (d : ℝ) = (m : ℝ) ^ 2 := by norm_cast
    rw [hdm, Real.sqrt_sq (Nat.cast_nonneg m)]
  have hkj : |(k.val : ℝ) - (j.val : ℝ)| = 1 := by
    have h1 : (k.val : ℝ) - (j.val : ℝ) = 1 := by
      simp only [k, j, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    rw [h1, abs_one]
  have hdist_ge : ((d : ℝ) - 1) / ((m : ℝ) ^ 3) ≤
      polytopeNormDist d (pointB d j) (pointB d k) := by
    rw [polytopeNormDist_def, hsqrt_d]
    have hdm : (d : ℝ) = (m : ℝ) ^ 2 := by norm_cast
    rw [show (d : ℝ) * (m : ℝ) = (m : ℝ) ^ 3 by rw [hdm]; ring]
    exact div_le_div_of_nonneg_right heuc_ge (by positivity)
  have habs_ge : polytopeNormDist d (pointB d j) (pointB d k) - 1 / (d : ℝ) ≤ C / (d : ℝ) :=
    (le_abs_self _).trans (by simpa [hkj] using hspec)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hdm : (d : ℝ) = (m : ℝ) ^ 2 := by norm_cast
  have hclear : ((m : ℝ) ^ 2 - 1) / (m : ℝ) ^ 3 - 1 / (m : ℝ) ^ 2 ≤ C / (m : ℝ) ^ 2 := by
    rw [← hdm]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hclear (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)
  have halg1 : (((m : ℝ) ^ 2 - 1) / (m : ℝ) ^ 3 - 1 / (m : ℝ) ^ 2) * (m : ℝ) ^ 3 =
      (m : ℝ) ^ 2 - (m : ℝ) - 1 := by field_simp; ring
  have halg2 : C / (m : ℝ) ^ 2 * (m : ℝ) ^ 3 = C * (m : ℝ) := by field_simp
  rw [halg1, halg2] at hmul
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm_ge
  nlinarith

/-- Normalized distances from the origin to $\mathfrak{b}_h \in \mathscr{B}$ ($1 \le h \le d$)
satisfy $\mathfrak{d}_d(\mathbf{0}, \mathfrak{b}_h) = \frac{h}{d} + O(1/d)$. -/
theorem exists_const_polytopeNormDist_zero_pointB :
    ∃ C > 0, ∀ {d : ℕ}, 2 ≤ d → ∀ {h : Fin (d + 1)}, 1 ≤ h.val →
      |polytopeNormDist d 0 (pointB d h) - (h.val : ℝ) / d| ≤ C / d := by
  refine ⟨2, by norm_num, fun {d} hd {h} hh1 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hden_pos : 0 < (d : ℝ) * Real.sqrt d := mul_pos hd_pos hs_pos
  by_cases hlast : h.val = d
  · have hnorm_sq : ‖toEuclidean (pointB d h)‖ ^ 2 = (d : ℝ) ^ 3 - 2 * (d : ℝ) + 1 :=
      norm_sq_pointB_last hd hlast
    have hp_nonneg : 0 ≤ polytopeNormDist d 0 (pointB d h) :=
      polytopeNormDist_nonneg d 0 (pointB d h)
    have hp_sq : polytopeNormDist d 0 (pointB d h) ^ 2 =
        1 - (2 * (d : ℝ) - 1) / (d : ℝ) ^ 3 := by
      rw [polytopeNormDist_def, eucDist_zero_left, div_pow, hnorm_sq, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
      field_simp
      ring
    have hp_sq_le : polytopeNormDist d 0 (pointB d h) ^ 2 ≤ 1 := by
      rw [hp_sq]
      have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hdiv : 0 ≤ (2 * (d : ℝ) - 1) / (d : ℝ) ^ 3 := div_nonneg (by linarith) (by positivity)
      linarith
    have hp_le : polytopeNormDist d 0 (pointB d h) ≤ 1 := by nlinarith
    have hdiff : 1 - polytopeNormDist d 0 (pointB d h) ≤ (2 * (d : ℝ) - 1) / (d : ℝ) ^ 3 := by
      nlinarith
    have hdiff_le : 1 - polytopeNormDist d 0 (pointB d h) ≤ 2 / (d : ℝ) := by
      calc 1 - polytopeNormDist d 0 (pointB d h)
          ≤ (2 * (d : ℝ) - 1) / (d : ℝ) ^ 3 := hdiff
        _ ≤ 2 * (d : ℝ) / (d : ℝ) ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 / (d : ℝ) ^ 2 := by field_simp
        _ ≤ 2 / (d : ℝ) := by
          refine div_le_div_of_nonneg_left (by norm_num) hd_pos ?_
          have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith
    have hhdiv : (h.val : ℝ) / (d : ℝ) = 1 := by rw [hlast]; exact div_self hd_pos.ne'
    rw [hhdiv, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hdiff_le
  · have hhd : h.val ≤ d - 1 := by omega
    have heuc : eucDist 0 (pointB d h) =
        ‖(h.val : ℝ) • diagVec d + remVec d h‖ := by
      rw [eucDist_zero_left, toEuclidean_pointB_eq]
    have htri : |(eucDist 0 (pointB d h) - (h.val : ℝ) * Real.sqrt ((d : ℝ) + 1))| ≤
        Real.sqrt 2 := by
      have h1 := abs_norm_sub_norm_le ((h.val : ℝ) • diagVec d + remVec d h)
        ((h.val : ℝ) • diagVec d)
      have hsub : ((h.val : ℝ) • diagVec d + remVec d h) - (h.val : ℝ) • diagVec d =
          remVec d h := by abel
      have habs : |(h.val : ℝ)| = (h.val : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [← heuc, norm_smul, Real.norm_eq_abs, habs, norm_diagVec, hsub,
        norm_remVec_interior hd hh1 hhd] at h1
      exact h1
    have hhle : (h.val : ℝ) ≤ d := by exact_mod_cast (by omega : h.val ≤ d)
    have hsqrt := abs_mul_sqrt_succ_sub_sqrt_le (by omega : 1 ≤ d) (Nat.cast_nonneg h.val) hhle
    have hcomb : |(eucDist 0 (pointB d h) - (h.val : ℝ) * Real.sqrt d)| ≤
        Real.sqrt 2 + Real.sqrt d / 2 := by
      calc |(eucDist 0 (pointB d h) - (h.val : ℝ) * Real.sqrt d)|
          = |(eucDist 0 (pointB d h) - (h.val : ℝ) * Real.sqrt ((d : ℝ) + 1)) +
              ((h.val : ℝ) * Real.sqrt ((d : ℝ) + 1) - (h.val : ℝ) * Real.sqrt d)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ Real.sqrt 2 + Real.sqrt d / 2 := add_le_add htri hsqrt
    have hnorm_eq : polytopeNormDist d 0 (pointB d h) - (h.val : ℝ) / d =
        (eucDist 0 (pointB d h) - (h.val : ℝ) * Real.sqrt d) / ((d : ℝ) * Real.sqrt d) := by
      rw [polytopeNormDist_def]
      field_simp
    rw [hnorm_eq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hd_pos]
    have hs2_le : Real.sqrt 2 ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hd)
    nlinarith [hs_pos]

/-- As $d \to \infty$, the set of normalized mutual distances between distinct vertices of
$\mathscr{B}$ converges in the Hausdorff/limit-set sense to $[0, 1]$. -/
theorem isLimitSet_dist_polytopeB :
    IsLimitSet Filter.atTop
      (fun d ↦ {r | ∃ j k : Fin (d + 1), j ≠ k ∧ r = polytopeNormDist d (pointB d j) (pointB d k)})
      (Set.Icc 0 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_polytopeNormDist_pointB
  rw [isLimitSet_def]
  constructor
  · intro ε hε
    let N : ℕ := Nat.ceil ((C / ε) ^ 2) + 3
    rw [Filter.eventually_atTop]
    refine ⟨N, fun d hd x ⟨j, k, _, hx⟩ ↦ ?_⟩
    have hC_eps : C / Real.sqrt d < ε :=
      div_sqrt_lt_of_ceil_le hC.le hε (by omega)
    refine ⟨|(k.val : ℝ) - (j.val : ℝ)| / d, ⟨by positivity, ?_⟩, ?_⟩
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      rw [div_le_one hd_pos, abs_le]
      have hjle : (j.val : ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
      have hkle : (k.val : ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ k.isLt)
      constructor <;> linarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val),
        (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]
    · rw [hx]
      exact (hbound (by omega : 2 ≤ d) j k).trans_lt hC_eps
  · intro y hy ε hε
    let N : ℕ := Nat.ceil ((2 * C / ε) ^ 2) + Nat.ceil (2 / ε) + 3
    rw [Filter.eventually_atTop]
    refine ⟨N, fun d hd ↦ ?_⟩
    have hd2 : 2 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hC_eps : C / Real.sqrt d < ε / 2 := by
      have h2C : (2 * C) / Real.sqrt d < ε :=
        div_sqrt_lt_of_ceil_le (by positivity) hε (by omega)
      rw [show (2 * C) / Real.sqrt d = 2 * (C / Real.sqrt d) by ring] at h2C
      linarith
    have hinv_eps : 1 / (d : ℝ) < ε / 2 := by
      have h2 : 2 / (d : ℝ) < ε := div_nat_lt_of_ceil_le hε (by omega)
      rw [show (2 : ℝ) / (d : ℝ) = 2 * (1 / (d : ℝ)) by ring] at h2
      linarith
    let m : ℕ := Nat.floor (y * d)
    have hm_le : m ≤ d := by
      refine Nat.floor_le_of_le ?_
      have hy1 : y ≤ 1 := hy.2
      nlinarith
    let kNat : ℕ := if m = 0 then 1 else m
    have hkNat_pos : 1 ≤ kNat := by dsimp only [kNat]; split_ifs <;> omega
    have hkNat_le : kNat ≤ d := by dsimp only [kNat]; split_ifs <;> omega
    let k : Fin (d + 1) := ⟨kNat, Nat.lt_succ_of_le hkNat_le⟩
    have hne : (0 : Fin (d + 1)) ≠ k := by
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp only [Fin.val_zero, k] at hv
      omega
    have hdiff_y : |(kNat : ℝ) / d - y| ≤ 1 / (d : ℝ) := by
      by_cases hm0 : m = 0
      · have hyd : y * d < 1 := by
          by_contra! hge
          have : 1 ≤ m := Nat.le_floor (by exact_mod_cast hge)
          omega
        have hk1 : (kNat : ℝ) = 1 := by simp [kNat, hm0]
        rw [hk1, abs_of_nonneg]
        · have hy0 : 0 ≤ y := hy.1
          linarith
        · rw [sub_nonneg]
          exact (lt_div_iff₀ hd_pos).mpr hyd |>.le
      · have hm_eq : kNat = m := by simp [kNat, hm0]
        have hm1 : (m : ℝ) ≤ y * d := Nat.floor_le (mul_nonneg hy.1 hd_pos.le)
        have hm2 : y * d < (m : ℝ) + 1 := Nat.lt_floor_add_one (y * d)
        have hdiff : |(m : ℝ) - y * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have heq : (m : ℝ) / d - y = ((m : ℝ) - y * d) / d := by field_simp
        rw [hm_eq, heq, abs_div, abs_of_pos hd_pos]
        exact div_le_div_of_nonneg_right hdiff hd_pos.le
    have hclose : |polytopeNormDist d (pointB d 0) (pointB d k) - y| < ε := by
      have h0k := hbound hd2 0 k
      have hkabs : |(k.val : ℝ) - ((0 : Fin (d + 1)).val : ℝ)| / d = (kNat : ℝ) / d := by
        simp [k]
      rw [hkabs] at h0k
      calc |polytopeNormDist d (pointB d 0) (pointB d k) - y|
          = |(polytopeNormDist d (pointB d 0) (pointB d k) - (kNat : ℝ) / d) +
              ((kNat : ℝ) / d - y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ C / Real.sqrt d + 1 / (d : ℝ) := add_le_add h0k hdiff_y
        _ < ε / 2 + ε / 2 := add_lt_add hC_eps hinv_eps
        _ = ε := add_halves ε
    exact ⟨polytopeNormDist d (pointB d 0) (pointB d k), ⟨0, k, hne, rfl⟩, hclose⟩

/-! ### Visual spectrum estimates, Erratum #2, and true limit set `{0, 1}` -/

private theorem sin_angle_le_norm_sub_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (c : ℝ) :
    Real.sin (InnerProductGeometry.angle u v) ≤ ‖v - c • u‖ / ‖v‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsin_sq : Real.sin (InnerProductGeometry.angle u v) ^ 2 =
      1 - (⟪u, v⟫ / (‖u‖ * ‖v‖)) ^ 2 := by
    rw [← InnerProductGeometry.cos_angle]
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)]
  have hsub : ‖v - c • u‖ ^ 2 = ‖v‖ ^ 2 - 2 * c * ⟪u, v⟫ + c ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm v u, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hmul : ‖u‖ ^ 2 * ‖v‖ ^ 2 * Real.sin (InnerProductGeometry.angle u v) ^ 2 ≤
      ‖u‖ ^ 2 * ‖v‖ ^ 2 * (‖v - c • u‖ / ‖v‖) ^ 2 := by
    have hL : ‖u‖ ^ 2 * ‖v‖ ^ 2 * Real.sin (InnerProductGeometry.angle u v) ^ 2 =
        ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
      rw [hsin_sq]
      field_simp
    have hR : ‖u‖ ^ 2 * ‖v‖ ^ 2 * (‖v - c • u‖ / ‖v‖) ^ 2 =
        ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 + (c * ‖u‖ ^ 2 - ⟪u, v⟫) ^ 2 := by
      rw [div_pow, mul_assoc (‖u‖ ^ 2), mul_div_cancel₀ _ (by positivity : ‖v‖ ^ 2 ≠ 0), hsub]
      ring
    rw [hL, hR]
    linarith [sq_nonneg (c * ‖u‖ ^ 2 - ⟪u, v⟫)]
  have hsq : Real.sin (InnerProductGeometry.angle u v) ^ 2 ≤ (‖v - c • u‖ / ‖v‖) ^ 2 :=
    le_of_mul_le_mul_left hmul (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (InnerProductGeometry.sin_angle_nonneg u v),
    Real.sqrt_sq (by positivity)] at hsqrt

private theorem norm_pointB_ge {d : ℕ} (hd : 4 ≤ d) {k : Fin (d + 1)} (hk1 : 1 ≤ k.val) :
    (k.val : ℝ) * Real.sqrt d / 2 ≤ ‖toEuclidean (pointB d k)‖ := by
  by_cases hlast : k.val = d
  · have hsq : ((d : ℝ) * Real.sqrt d / 2) ^ 2 ≤ ‖toEuclidean (pointB d k)‖ ^ 2 := by
      rw [norm_sq_pointB_last (by omega) hlast, div_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
      have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    rw [hlast]
    nlinarith [norm_nonneg (toEuclidean (pointB d k)),
      (by positivity : 0 ≤ (d : ℝ) * Real.sqrt d / 2)]
  · have hkd : k.val ≤ d - 1 := by omega
    have hsq : ((k.val : ℝ) * Real.sqrt d / 2) ^ 2 ≤ ‖toEuclidean (pointB d k)‖ ^ 2 := by
      rw [norm_sq_pointB_interior (by omega) hk1 hkd, div_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
      nlinarith [sq_nonneg (k.val : ℝ), (by positivity : (0 : ℝ) ≤ d)]
    nlinarith [norm_nonneg (toEuclidean (pointB d k)),
      (by positivity : 0 ≤ (k.val : ℝ) * Real.sqrt d / 2)]

/-- For all $d \ge 4$ and all vertices $\mathfrak{b}_j, \mathfrak{b}_k$ with $1 \le j, k \le d$,
the sine of the angle between the rays through $\mathfrak{b}_j$ and $\mathfrak{b}_k$ is bounded
uniformly by $O(1/\sqrt{d})$. -/
theorem exists_bound_raySin_pointB_pos :
    ∃ C > 0, ∀ {d : ℕ}, 4 ≤ d → ∀ {j k : Fin (d + 1)},
      1 ≤ j.val → 1 ≤ k.val → raySin (pointB d j) (pointB d k) ≤ C / Real.sqrt d := by
  refine ⟨8, by norm_num, fun {d} hd {j k} hj1 hk1 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  by_cases hjk_eq : j = k
  · subst hjk_eq
    have hne : toEuclidean (pointB d j) ≠ 0 :=
      mt toEuclidean_eq_zero_iff.mp (ne_of_isVisible (isVisible_zero_pointB (by omega) j)).symm
    rw [raySin_def, InnerProductGeometry.angle_self hne, Real.sin_zero]
    positivity
  · wlog hj_le : j.val ≤ d - 1 generalizing j k
    · have hj_last : j.val = d := by omega
      by_cases hkd : k.val ≤ d - 1
      · rw [raySin_comm]
        exact this hk1 hj1 (Ne.symm hjk_eq) hkd
      · have hk_last : k.val = d := by omega
        exact absurd (Fin.ext (hj_last.trans hk_last.symm)) hjk_eq
    have hj_pos : (0 : ℝ) < j.val := Nat.cast_pos.mpr hj1
    have hjd : j.val ≤ d - 1 := hj_le
    let u := toEuclidean (pointB d j)
    let v := toEuclidean (pointB d k)
    have hu : u ≠ 0 :=
      mt toEuclidean_eq_zero_iff.mp (ne_of_isVisible (isVisible_zero_pointB (by omega) j)).symm
    have hv : v ≠ 0 :=
      mt toEuclidean_eq_zero_iff.mp (ne_of_isVisible (isVisible_zero_pointB (by omega) k)).symm
    let c : ℝ := (k.val : ℝ) / (j.val : ℝ)
    have hsin : raySin (pointB d j) (pointB d k) ≤ ‖v - c • u‖ / ‖v‖ := by
      rw [raySin_def]
      exact sin_angle_le_norm_sub_div hu hv c
    have hv_sub : v - c • u = remVec d k - c • remVec d j := by
      dsimp only [u, v]
      rw [toEuclidean_pointB_eq, toEuclidean_pointB_eq, smul_add, smul_smul]
      have hcj : c * (j.val : ℝ) = (k.val : ℝ) := div_mul_cancel₀ _ hj_pos.ne'
      rw [hcj]
      abel
    have hc_le : c ≤ (k.val : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hj1)
    have hremj : ‖remVec d j‖ = Real.sqrt 2 := norm_remVec_interior (by omega) hj1 hjd
    have hremk_le : ‖remVec d k‖ ≤ 2 * (k.val : ℝ) := by
      by_cases hklast : k.val = d
      · calc ‖remVec d k‖ ≤ (d : ℝ) + 1 := norm_remVec_le (by omega) k
          _ ≤ 2 * (d : ℝ) := by
              have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
              linarith
          _ = 2 * (k.val : ℝ) := by rw [hklast]
      · have hkd : k.val ≤ d - 1 := by omega
        rw [norm_remVec_interior (by omega) hk1 hkd]
        have hs2 : Real.sqrt 2 ≤ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        have hkR : (1 : ℝ) ≤ k.val := by exact_mod_cast hk1
        linarith
    have hnum_le : ‖v - c • u‖ ≤ 4 * (k.val : ℝ) := by
      rw [hv_sub]
      have h1 : ‖remVec d k - c • remVec d j‖ ≤ ‖remVec d k‖ + c * ‖remVec d j‖ := by
        calc ‖remVec d k - c • remVec d j‖ ≤ ‖remVec d k‖ + ‖c • remVec d j‖ :=
              norm_sub_le _ _
          _ = ‖remVec d k‖ + c * ‖remVec d j‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hs2 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      calc ‖remVec d k - c • remVec d j‖ ≤ ‖remVec d k‖ + c * ‖remVec d j‖ := h1
        _ ≤ 2 * (k.val : ℝ) + (k.val : ℝ) * 2 := by
          rw [hremj]
          exact add_le_add hremk_le (mul_le_mul hc_le hs2 (Real.sqrt_nonneg 2) (Nat.cast_nonneg _))
        _ = 4 * (k.val : ℝ) := by ring
    have hden_ge : (k.val : ℝ) * Real.sqrt d / 2 ≤ ‖v‖ := norm_pointB_ge hd hk1
    have hk_pos : (0 : ℝ) < k.val := Nat.cast_pos.mpr hk1
    calc raySin (pointB d j) (pointB d k)
        ≤ ‖v - c • u‖ / ‖v‖ := hsin
      _ ≤ (4 * (k.val : ℝ)) / ((k.val : ℝ) * Real.sqrt d / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 8 / Real.sqrt d := by field_simp; ring

/-- Erratum #2 counterexample: contrary to the source claim that the angle between
$\mathfrak{b}_1$ and $\mathfrak{b}_{d-1}$ tends to $\pi/2$, its sine tends to $0$ as
$d \to \infty$. -/
theorem tendsto_raySin_pointB_one_pred :
    Filter.Tendsto
      (fun d ↦ raySin (pointB d (1 : Fin (d + 1)))
        (pointB d ⟨d - 1, Nat.lt_succ_of_le (Nat.sub_le d 1)⟩))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_raySin_pointB_pos
  have hsqrt_atTop : Filter.Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Filter.Tendsto (fun d : ℕ ↦ C / Real.sqrt (d : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Filter.Eventually.of_forall fun d ↦ raySin_nonneg _ _
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun d hd ↦ ?_⟩
    have h1 : (1 : Fin (d + 1)).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)]
    exact hbound hd (by omega) (by simp; omega)

private theorem one_sub_cos_sq_le_sin_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    1 - Real.cos (InnerProductGeometry.angle u v) ^ 2 ≤
      Real.sin (InnerProductGeometry.angle u v) := by
  have h1 : 1 - Real.cos (InnerProductGeometry.angle u v) ^ 2 =
      Real.sin (InnerProductGeometry.angle u v) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)]
  have h0 : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    InnerProductGeometry.sin_angle_nonneg u v
  have hle : Real.sin (InnerProductGeometry.angle u v) ≤ 1 := Real.sin_le_one _
  nlinarith

/-- For all $d \ge 4$ and all vertices $\mathfrak{b}_k$ ($1 \le k \le d$), the ray through
$\mathfrak{b}_0$ is asymptotically orthogonal to the ray through $\mathfrak{b}_k$:
$\sin \angle(\mathfrak{b}_0, \mathfrak{b}_k) \ge 1 - O(1/d)$. -/
theorem exists_bound_raySin_pointB_zero :
    ∃ C > 0, ∀ {d : ℕ}, 4 ≤ d → ∀ {k : Fin (d + 1)},
      1 ≤ k.val → 1 - C / d ≤ raySin (pointB d 0) (pointB d k) := by
  refine ⟨64, by norm_num, fun {d} hd {k} hk1 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k.val := Nat.cast_pos.mpr hk1
  let u := toEuclidean (pointB d 0)
  let v := toEuclidean (pointB d k)
  have hu_sq : (d : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by
    dsimp only [u]
    have hrem : remVec d 0 = toEuclidean (pointB d 0) := by simp [remVec]
    rw [← hrem, norm_sq_remVec_zero (by omega)]
    linarith
  have hv_sq : (d : ℝ) / 4 * (k.val : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    have hge := norm_pointB_ge hd hk1
    have hsq : ((k.val : ℝ) * Real.sqrt d / 2) ^ 2 ≤ ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg v, (by positivity : 0 ≤ (k.val : ℝ) * Real.sqrt d / 2)]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)] at hsq
    linarith
  have hinner_eq : ⟪u, v⟫ = (pointB d k ⟨1, by omega⟩ : ℝ) +
      (d : ℝ) * (pointB d k ⟨d, by omega⟩ : ℝ) := by
    dsimp only [u, v]
    rw [inner_toEuclidean]
    let a : Fin (d + 1) := ⟨d, by omega⟩
    let b : Fin (d + 1) := ⟨1, by omega⟩
    have hab : a ≠ b := fun heq ↦ by have := congr_arg Fin.val heq; dsimp only [a, b] at this; omega
    have hsum : ∑ i : Fin (d + 1), (pointB d 0 i : ℝ) * (pointB d k i : ℝ) =
        (pointB d 0 a : ℝ) * (pointB d k a : ℝ) +
        (pointB d 0 b : ℝ) * (pointB d k b : ℝ) := by
      refine sum_fin_two_support _ hab fun i hia hib ↦ ?_
      have h1 : i.val ≠ d := fun hv ↦ hia (Fin.ext hv)
      have h2 : i.val ≠ 1 := fun hv ↦ hib (Fin.ext hv)
      rw [pointB_apply_zero (by omega), ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2)]
      simp
    rw [hsum]
    have ha0 : (pointB d 0 a : ℝ) = (d : ℝ) := by
      rw [pointB_apply_zero (by omega)]; simp [a]
    have hb0 : (pointB d 0 b : ℝ) = 1 := by
      rw [pointB_apply_zero (by omega)]
      have hne : (1 : ℕ) ≠ d := by omega
      simp [b, hne]
    rw [ha0, hb0]
    ring
  have hcoord_bound : ∀ i : Fin (d + 1),
      0 ≤ (pointB d k i : ℝ) ∧ (pointB d k i : ℝ) ≤ 2 * (k.val : ℝ) := by
    intro i
    have hmem := (mem_hypercubeLattice.mp (pointB_mem_hypercubeLattice d k)) i
    refine ⟨by exact_mod_cast hmem.1, ?_⟩
    by_cases hlast : k.val = d
    · have hle : (pointB d k i : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmem.2
      rw [hlast]
      linarith
    · have hkd : k.val ≤ d - 1 := by omega
      rw [pointB_apply_interior hk1 hkd]
      have hkR : (1 : ℝ) ≤ k.val := by exact_mod_cast hk1
      split_ifs
      · have hle : ((k.val - 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.sub_le k.val 1
        norm_cast at *
        linarith
      · push_cast; linarith
      · norm_cast; linarith
  have hinner_nonneg : 0 ≤ ⟪u, v⟫ := by
    rw [hinner_eq]
    have h1 := (hcoord_bound ⟨1, by omega⟩).1
    have h2 := (hcoord_bound ⟨d, by omega⟩).1
    nlinarith
  have hinner_le : ⟪u, v⟫ ≤ 4 * (d : ℝ) * (k.val : ℝ) := by
    rw [hinner_eq]
    have h1 := (hcoord_bound ⟨1, by omega⟩).2
    have h2 := (hcoord_bound ⟨d, by omega⟩).2
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hcos_sq : Real.cos (InnerProductGeometry.angle u v) ^ 2 ≤ 64 / (d : ℝ) := by
    rw [InnerProductGeometry.cos_angle, div_pow, mul_pow]
    have hnum : ⟪u, v⟫ ^ 2 ≤ (4 * (d : ℝ) * (k.val : ℝ)) ^ 2 := by nlinarith
    have hden : (d : ℝ) ^ 2 * ((d : ℝ) / 4 * (k.val : ℝ) ^ 2) ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul hu_sq hv_sq (by positivity) (by positivity)
    calc ⟪u, v⟫ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)
        ≤ (4 * (d : ℝ) * (k.val : ℝ)) ^ 2 / ((d : ℝ) ^ 2 * ((d : ℝ) / 4 * (k.val : ℝ) ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 64 / (d : ℝ) := by field_simp; ring
  have hsin := one_sub_cos_sq_le_sin_angle u v
  rw [raySin_def]
  linarith

/-- For all sufficiently large dimensions $d$, no element of the visual spectrum
$\sigma(\mathscr{B})$ lies in the open interval $(1/4, 3/4)$. -/
theorem not_mem_visualSpectrumSelf_polytopeB_mid :
    ∃ d₀, ∀ d ≥ d₀, ∀ s ∈ visualSpectrumSelf (polytopeB d : Set (Fin (d + 1) → ℤ)),
      s ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨C₁, hC₁, hpos⟩ := exists_bound_raySin_pointB_pos
  obtain ⟨C₀, hC₀, hzero⟩ := exists_bound_raySin_pointB_zero
  let d₀ : ℕ := max 4 (max (Nat.ceil ((4 * C₁) ^ 2) + 1) (Nat.ceil (4 * C₀) + 1))
  refine ⟨d₀, fun d hd s hs ↦ ?_⟩
  rw [visualSpectrumSelf_def, visualSpectrum_def] at hs
  rcases hs with ⟨m₁, hm₁, m₂, hm₂, hne, rfl⟩
  rw [Finset.mem_coe, polytopeB_def, Finset.mem_image] at hm₁ hm₂
  rcases hm₁ with ⟨j, -, rfl⟩
  rcases hm₂ with ⟨k, -, rfl⟩
  have hjk : j ≠ k := fun h ↦ hne (congrArg (pointB d) h)
  have hd4 : 4 ≤ d := le_trans (le_max_left _ _) hd
  have hC₁_le : C₁ / Real.sqrt d < 1 / 4 := by
    have h4 : (4 * C₁) / Real.sqrt d < 1 :=
      div_sqrt_lt_of_ceil_le (by positivity : 0 ≤ 4 * C₁) one_pos
        (by simpa using le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd)
    rw [show (4 * C₁) / Real.sqrt d = 4 * (C₁ / Real.sqrt d) by ring] at h4
    linarith
  have hC₀_le : C₀ / (d : ℝ) < 1 / 4 := by
    have h4 : (4 * C₀) / (d : ℝ) < 1 :=
      div_nat_lt_of_ceil_le one_pos
        (by simpa using le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd)
    rw [show (4 * C₀) / (d : ℝ) = 4 * (C₀ / (d : ℝ)) by ring] at h4
    linarith
  rintro ⟨hlow, hhigh⟩
  by_cases hj0 : j.val = 0
  · have hk1 : 1 ≤ k.val := by
      by_contra hk0
      exact hjk (Fin.ext (by omega))
    have hjfin : j = 0 := Fin.ext hj0
    have hge := hzero hd4 hk1
    rw [← hjfin] at hge
    linarith
  · by_cases hk0 : k.val = 0
    · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
      have hkfin : k = 0 := Fin.ext hk0
      have hge := hzero hd4 hj1
      rw [← hkfin, raySin_comm] at hge
      linarith
    · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
      have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
      have hle := hpos hd4 hj1 hk1
      linarith

/-- Repaired limit set of the visual spectrum $\sigma(\mathscr{B})$: as $d \to \infty$,
$\sigma(\mathscr{B})$ converges to $\{0, 1\}$, not $[0, 1]$. -/
theorem isLimitSet_visualSpectrumSelf_polytopeB :
    IsLimitSet Filter.atTop
      (fun d ↦ visualSpectrumSelf (polytopeB d : Set (Fin (d + 1) → ℤ)))
      ({0, 1} : Set ℝ) := by
  obtain ⟨C₁, hC₁, hpos⟩ := exists_bound_raySin_pointB_pos
  obtain ⟨C₀, hC₀, hzero⟩ := exists_bound_raySin_pointB_zero
  rw [isLimitSet_def]
  constructor
  · intro ε hε
    let N : ℕ := max 4 (max (Nat.ceil ((C₁ / ε) ^ 2) + 1) (Nat.ceil (C₀ / ε) + 1))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun d hd s hs ↦ ?_⟩
    have hd4 : 4 ≤ d := le_trans (le_max_left _ _) hd
    have hC₁_eps : C₁ / Real.sqrt d < ε := div_sqrt_lt_of_ceil_le hC₁.le hε (by omega)
    have hC₀_eps : C₀ / (d : ℝ) < ε := div_nat_lt_of_ceil_le hε (by omega)
    rw [visualSpectrumSelf_def, visualSpectrum_def] at hs
    rcases hs with ⟨m₁, hm₁, m₂, hm₂, hne, rfl⟩
    rw [Finset.mem_coe, polytopeB_def, Finset.mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨j, -, rfl⟩
    rcases hm₂ with ⟨k, -, rfl⟩
    have hjk : j ≠ k := fun h ↦ hne (congrArg (pointB d) h)
    by_cases hj0 : j.val = 0
    · have hk1 : 1 ≤ k.val := by
        by_contra hk0
        exact hjk (Fin.ext (by omega))
      have hjfin : j = 0 := Fin.ext hj0
      have hge := hzero hd4 hk1
      rw [← hjfin] at hge
      refine ⟨1, by simp, ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (raySin_le_one _ _))]
      linarith
    · by_cases hk0 : k.val = 0
      · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        have hkfin : k = 0 := Fin.ext hk0
        have hge := hzero hd4 hj1
        rw [← hkfin, raySin_comm] at hge
        refine ⟨1, by simp, ?_⟩
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (raySin_le_one _ _))]
        linarith
      · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
        have hle := hpos hd4 hj1 hk1
        refine ⟨0, by simp, ?_⟩
        rw [sub_zero, abs_of_nonneg (raySin_nonneg _ _)]
        linarith
  · intro y hy ε hε
    let N : ℕ := max 4 (max (Nat.ceil ((C₁ / ε) ^ 2) + 1) (Nat.ceil (C₀ / ε) + 1))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun d hd ↦ ?_⟩
    have hd4 : 4 ≤ d := le_trans (le_max_left _ _) hd
    have hC₁_eps : C₁ / Real.sqrt d < ε := div_sqrt_lt_of_ceil_le hC₁.le hε (by omega)
    have hC₀_eps : C₀ / (d : ℝ) < ε := div_nat_lt_of_ceil_le hε (by omega)
    rcases hy with rfl | rfl
    · let j : Fin (d + 1) := ⟨1, by omega⟩
      let k : Fin (d + 1) := ⟨2, by omega⟩
      have hjk : j ≠ k := fun h ↦ by have := congr_arg Fin.val h; dsimp only [j, k] at this; omega
      have hm1 : pointB d j ∈ (polytopeB d : Set (Fin (d + 1) → ℤ)) := by
        rw [Finset.mem_coe, polytopeB_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hm2 : pointB d k ∈ (polytopeB d : Set (Fin (d + 1) → ℤ)) := by
        rw [Finset.mem_coe, polytopeB_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      have hne : pointB d j ≠ pointB d k := (pointB_injective (by omega)).ne hjk
      have hmem : raySin (pointB d j) (pointB d k) ∈
          visualSpectrumSelf (polytopeB d : Set (Fin (d + 1) → ℤ)) :=
        ⟨pointB d j, hm1, pointB d k, hm2, hne, rfl⟩
      refine ⟨raySin (pointB d j) (pointB d k), hmem, ?_⟩
      rw [sub_zero, abs_of_nonneg (raySin_nonneg _ _)]
      exact (hpos hd4 (by simp [j]) (by simp [k])).trans_lt hC₁_eps
    · let k : Fin (d + 1) := ⟨1, by omega⟩
      have hjk : (0 : Fin (d + 1)) ≠ k :=
        fun h ↦ by have := congr_arg Fin.val h; dsimp only [Fin.val_zero, k] at this; omega
      have hm1 : pointB d 0 ∈ (polytopeB d : Set (Fin (d + 1) → ℤ)) := by
        rw [Finset.mem_coe, polytopeB_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      have hm2 : pointB d k ∈ (polytopeB d : Set (Fin (d + 1) → ℤ)) := by
        rw [Finset.mem_coe, polytopeB_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      have hne : pointB d 0 ≠ pointB d k := (pointB_injective (by omega)).ne hjk
      have hmem : raySin (pointB d 0) (pointB d k) ∈
          visualSpectrumSelf (polytopeB d : Set (Fin (d + 1) → ℤ)) :=
        ⟨pointB d 0, hm1, pointB d k, hm2, hne, rfl⟩
      refine ⟨raySin (pointB d 0) (pointB d k), hmem, ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (raySin_le_one _ _))]
      have hge := hzero hd4 (k := k) (by dsimp only [k]; omega)
      linarith

end Papers.arxiv_2204_03147

end
