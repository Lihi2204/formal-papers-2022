module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon F. Royle, Cheryl E. Praeger, S. P.
   Glasby, Saul D. Freedman, Alice Devillers, "Tournaments and Even Graphs are Equinumerous",
   arXiv:2204.01947, https://arxiv.org/abs/2204.01947, DOI:
   https://doi.org/10.1007/s10801-022-01197-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01947.ArcOrbits
public import Papers.arxiv_2204_01947.OddGraph

/-!
# Cycle Inversion Parity and Concrete Four-Vertex Witnesses

This module formalizes the cycle inversion parity characterization and the
four-vertex cycle inversion examples from Royle, Praeger, Glasby, Freedman, and Devillers,
*Tournaments and Even Graphs are Equinumerous*
(`tournaments-arxiv.tex`, Sections 1 & 4), inside
`Papers.arxiv_2204_01947`:

1. **Cycle inversion count (`orbitInversionCount`)**: the number of inversions of `g : Equiv.Perm V`
   lying in an `edgePerm g`-orbit `C'` on `EdgePair V`, guarded by `[Finite V] [LinearOrder V]`
   (`Papers.arxiv_2204_01947.orbitInversionCount`,
   `Papers.arxiv_2204_01947.orbitInversionCount_def`,
   `Papers.arxiv_2204_01947.orbitInversionCount_eq_card_filter`).
2. **Cycle inversion parity**: via a telescoping `ℤˣ`-valued order-sign
   product along the cycle of an arc `a₀` lifting `C'`, `C'` contains an odd number of inversions
   of `g` if and only if `C'` is the undirected image under `arcOrbitToEdgeOrbit g` of a
   self-paired `arcPerm g`-orbit
   (`Papers.arxiv_2204_01947.odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit`).
3. **Concrete `Fin 4` cycle inversion witnesses**: for `finRotate 4` (`(0 1 2 3)`), the 4-cycle
   `{0, 1}, {1, 2}, {2, 3}, {3, 0}` contains `2` inversions (`s(2, 3)` and `s(0, 3)`), while the
   2-cycle `{0, 2}, {1, 3}` contains `1` inversion (`s(1, 3)`)
   (`Papers.arxiv_2204_01947.isInversion_finRotate_four_adj`,
   `Papers.arxiv_2204_01947.orbitInversionCount_finRotate_four_adj`,
   `Papers.arxiv_2204_01947.orbitInversionCount_finRotate_four_diag`).

## Main declarations

- `Papers.arxiv_2204_01947.orbitInversionCount`,
  `Papers.arxiv_2204_01947.orbitInversionCount_def`,
  `Papers.arxiv_2204_01947.orbitInversionCount_eq_card_filter`
- `Papers.arxiv_2204_01947.odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit`
- `Papers.arxiv_2204_01947.isInversion_finRotate_four_adj`,
  `Papers.arxiv_2204_01947.orbitInversionCount_finRotate_four_adj`,
  `Papers.arxiv_2204_01947.orbitInversionCount_finRotate_four_diag`

## Source correspondence

- `tournaments-arxiv.tex` (`arXiv:2204.01947`), Sections 1 & 4:
  - Lemma : `Papers.arxiv_2204_01947.orbitInversionCount`,
    `Papers.arxiv_2204_01947.odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit`.
  - Section 4 `(1, 2, 3, 4)` inversion example:
    `Papers.arxiv_2204_01947.isInversion_finRotate_four_adj`,
    `Papers.arxiv_2204_01947.orbitInversionCount_finRotate_four_adj`,
    `Papers.arxiv_2204_01947.orbitInversionCount_finRotate_four_diag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01947

open Finset
open scoped Papers.arxiv_2204_01947

section CycleInversions

variable {V : Type*}

private def arcOrderSign [LinearOrder V] (a : ArcPair V) : ℤˣ :=
  if a.1.1 < a.1.2 then 1 else -1

private lemma arcOrderSign_rev [LinearOrder V] (a : ArcPair V) :
    arcOrderSign a.rev = -arcOrderSign a := by
  simp only [arcOrderSign, ArcPair.rev_fst, ArcPair.rev_snd]
  rcases lt_or_gt_of_ne a.2 with h | h
  · have hn : ¬ a.1.2 < a.1.1 := lt_asymm h
    simp [h, hn]
  · have hn : ¬ a.1.1 < a.1.2 := lt_asymm h
    simp [h, hn]

private lemma arcOrderSign_mul_arcPerm [LinearOrder V] (g : Equiv.Perm V)
    (a : ArcPair V) [Decidable (IsInversion g a.toEdgePair.1)] :
    arcOrderSign a * arcOrderSign (arcPerm g a) =
      if IsInversion g a.toEdgePair.1 then (-1 : ℤˣ) else 1 := by
  simp only [arcOrderSign, arcPerm_apply, ArcPair.toEdgePair_val, isInversion_mk]
  have hne : g a.1.1 ≠ g a.1.2 := g.injective.ne a.2
  rcases lt_or_gt_of_ne a.2 with h1 | h1 <;> rcases lt_or_gt_of_ne hne with h2 | h2
  · have hn1 : ¬ a.1.2 < a.1.1 := lt_asymm h1
    have hn2 : ¬ g a.1.2 < g a.1.1 := lt_asymm h2
    simp [h1, h2, hn1, hn2]
  · have hn1 : ¬ a.1.2 < a.1.1 := lt_asymm h1
    have hn2 : ¬ g a.1.1 < g a.1.2 := lt_asymm h2
    simp [h1, h2, hn1, hn2]
  · have hn1 : ¬ a.1.1 < a.1.2 := lt_asymm h1
    have hn2 : ¬ g a.1.2 < g a.1.1 := lt_asymm h2
    simp [h1, h2, hn1, hn2]
  · have hn1 : ¬ a.1.1 < a.1.2 := lt_asymm h1
    have hn2 : ¬ g a.1.1 < g a.1.2 := lt_asymm h2
    simp [h1, h2, hn1, hn2]

private lemma toEdgePair_pow_arcPerm (g : Equiv.Perm V) (a : ArcPair V) (i : ℕ) :
    ((arcPerm g ^ i) a).toEdgePair = (edgePerm g ^ i) a.toEdgePair := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, toEdgePair_arcPerm, ih]

private lemma toEdgePair_zpow_arcPerm (g : Equiv.Perm V) (a : ArcPair V) (m : ℤ) :
    ((arcPerm g ^ m) a).toEdgePair = (edgePerm g ^ m) a.toEdgePair := by
  rw [← edgePermHom_apply, ← map_zpow, edgePermHom_apply, ← toEdgePair_arcPerm,
    arcPerm_zpow_apply]

private lemma units_sq_eq_one (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma prod_range_units_mul_succ (s : ℕ → ℤˣ) (k : ℕ) :
    ∏ i ∈ Finset.range k, (s i * s (i + 1)) = s 0 * s k := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact (units_sq_eq_one (s 0)).symm
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, mul_assoc, ← mul_assoc (s k), units_sq_eq_one, one_mul]

private noncomputable def finMinimalPeriodEquivOrbit {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x₀ : α) :
    Fin (Function.minimalPeriod σ x₀) ≃
      {x : α // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = Quotient.mk _ x₀} := by
  classical
  set k := Function.minimalPeriod σ x₀ with hk
  have hk_pos : (0 : ℤ) < (k : ℤ) := by
    exact_mod_cast Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x₀)
  refine Equiv.ofBijective
    (fun i : Fin k ↦ ⟨(σ ^ i.1) x₀, Quotient.sound ⟨-(i.1 : ℤ), by simp⟩⟩) ⟨?_, ?_⟩
  · intro i j h
    have hEq : (σ ^ (i.1 : ℤ)) x₀ = (σ ^ (j.1 : ℤ)) x₀ := by
      simpa only [zpow_natCast] using congrArg Subtype.val h
    have hdvd : (k : ℤ) ∣ (i.1 : ℤ) - (j.1 : ℤ) :=
      (Equiv.Perm.zpow_eq_zpow_iff_minimalPeriod_dvd σ x₀ i.1 j.1).mp hEq
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    have hi : (i.1 : ℤ) < (k : ℤ) := by exact_mod_cast i.2
    have hj : (j.1 : ℤ) < (k : ℤ) := by exact_mod_cast j.2
    rw [Int.emod_eq_of_lt (by omega) hi, Int.emod_eq_of_lt (by omega) hj] at hmod
    exact Fin.ext (by omega)
  · rintro ⟨x, hx⟩
    have hsc : σ.SameCycle x₀ x := (Quotient.eq.mp hx).symm
    obtain ⟨m, hm⟩ := hsc
    have hr_nonneg : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (ne_of_gt hk_pos)
    have hr_lt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m hk_pos
    lift (m % (k : ℤ)) to ℕ using hr_nonneg with r hr
    have hr_fin : r < k := by omega
    refine ⟨⟨r, hr_fin⟩, Subtype.ext ?_⟩
    have hdiv := Int.emod_add_mul_ediv m (k : ℤ)
    have heq : (σ ^ (r : ℤ)) x₀ = (σ ^ m) x₀ := by
      apply (Equiv.Perm.zpow_eq_zpow_iff_minimalPeriod_dvd σ x₀ r m).mpr
      rw [← hk]
      refine ⟨-(m / (k : ℤ)), ?_⟩
      rw [Int.mul_neg]
      omega
    simpa only [zpow_natCast] using heq.trans hm

/-- Number of inversions of `g : Equiv.Perm V` lying in an `edgePerm g`-orbit `C'` on
`EdgePair V`, guarded by `[Finite V]`. -/
noncomputable def orbitInversionCount [Finite V] [LinearOrder V] (g : Equiv.Perm V)
    (C' : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) : ℕ :=
  @Fintype.card
    {e : EdgePair V //
      Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) e = C' ∧ IsInversion g e.1}
    (Fintype.ofFinite _)

/-- Definitional `Nat.card` characterization of `orbitInversionCount`. -/
lemma orbitInversionCount_def [Finite V] [LinearOrder V] (g : Equiv.Perm V)
    (C' : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :
    orbitInversionCount g C' =
      Nat.card {e : EdgePair V //
        Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) e = C' ∧ IsInversion g e.1} := by
  let _ : Fintype {e : EdgePair V //
      Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) e = C' ∧ IsInversion g e.1} :=
    Fintype.ofFinite _
  exact (Nat.card_eq_fintype_card (α := {e : EdgePair V //
    Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) e = C' ∧
      IsInversion g e.1})).symm

/-- On a finite linearly ordered vertex type, `orbitInversionCount g C'` equals the cardinality of
the filtered `Finset` of edge pairs in `C'` that are inversions of `g`. -/
theorem orbitInversionCount_eq_card_filter [Fintype V] [LinearOrder V] (g : Equiv.Perm V)
    (C' : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)))
    [DecidablePred fun e : EdgePair V ↦
      Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) e = C' ∧ IsInversion g e.1] :
    orbitInversionCount g C' =
      #{e : EdgePair V |
        Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) e = C' ∧ IsInversion g e.1} := by
  rw [orbitInversionCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Cycle inversion parity**: an `edgePerm g`-orbit `C'` contains an odd number of inversions
of `g` if and only if `C'` is the undirected image under `arcOrbitToEdgeOrbit g` of a
self-paired `arcPerm g`-orbit. -/
theorem odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit [Finite V] [LinearOrder V]
    (g : Equiv.Perm V) (C' : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :
    Odd (orbitInversionCount g C') ↔
      ∃ C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g)),
        IsSelfPairedArcOrbit g C ∧ arcOrbitToEdgeOrbit g C = C' := by
  classical
  induction C' using Quotient.inductionOn with
  | _ e₀ =>
    obtain ⟨a₀, ha₀⟩ := ArcPair.toEdgePair_surjective e₀
    subst ha₀
    set k := Function.minimalPeriod (edgePerm g) a₀.toEdgePair
    have hbij :
        {e : EdgePair V //
          Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) e =
            Quotient.mk _ a₀.toEdgePair ∧ IsInversion g e.1} ≃
          {i : Fin k // IsInversion g ((edgePerm g ^ i.1) a₀.toEdgePair).1} :=
      { toFun := fun p ↦
          let i := (finMinimalPeriodEquivOrbit (edgePerm g) a₀.toEdgePair).symm ⟨p.1, p.2.1⟩
          ⟨i, by
            have hi : ((edgePerm g ^ i.1) a₀.toEdgePair) = p.1 :=
              congrArg Subtype.val
                ((finMinimalPeriodEquivOrbit (edgePerm g) a₀.toEdgePair).apply_symm_apply
                  ⟨p.1, p.2.1⟩)
            rw [hi]
            exact p.2.2⟩
        invFun := fun i ↦
          let x := finMinimalPeriodEquivOrbit (edgePerm g) a₀.toEdgePair i.1
          ⟨x.1, x.2, i.2⟩
        left_inv := fun p ↦ by
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val
            ((finMinimalPeriodEquivOrbit (edgePerm g) a₀.toEdgePair).apply_symm_apply ⟨p.1, p.2.1⟩)
        right_inv := fun i ↦ by
          dsimp only
          exact Subtype.ext
            ((finMinimalPeriodEquivOrbit (edgePerm g) a₀.toEdgePair).symm_apply_apply i.1) }
    have hcard :
        orbitInversionCount g (Quotient.mk _ a₀.toEdgePair) =
          #{i : Fin k | IsInversion g ((edgePerm g ^ i.1) a₀.toEdgePair).1} := by
      rw [orbitInversionCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have hpow_neg :
        (-1 : ℤˣ) ^ orbitInversionCount g (Quotient.mk _ a₀.toEdgePair) =
          arcOrderSign a₀ * arcOrderSign ((arcPerm g ^ k) a₀) := by
      rw [hcard]
      calc
        (-1 : ℤˣ) ^ #{i : Fin k | IsInversion g ((edgePerm g ^ i.1) a₀.toEdgePair).1}
            = ∏ i : Fin k, if IsInversion g ((edgePerm g ^ i.1) a₀.toEdgePair).1
                then (-1 : ℤˣ) else 1 := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        _ = ∏ i : Fin k,
              (arcOrderSign ((arcPerm g ^ i.1) a₀) *
                arcOrderSign ((arcPerm g ^ (i.1 + 1)) a₀)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← toEdgePair_pow_arcPerm g a₀ i.1,
                ← arcOrderSign_mul_arcPerm g ((arcPerm g ^ i.1) a₀),
                ← Equiv.Perm.mul_apply, ← pow_succ']
        _ = ∏ i ∈ Finset.range k,
              (arcOrderSign ((arcPerm g ^ i) a₀) *
                arcOrderSign ((arcPerm g ^ (i + 1)) a₀)) :=
              Fin.prod_univ_eq_prod_range
                (fun i ↦ arcOrderSign ((arcPerm g ^ i) a₀) *
                  arcOrderSign ((arcPerm g ^ (i + 1)) a₀)) k
        _ = arcOrderSign a₀ * arcOrderSign ((arcPerm g ^ k) a₀) := by
              simpa only [pow_zero, Equiv.Perm.one_apply] using
                prod_range_units_mul_succ (fun i ↦ arcOrderSign ((arcPerm g ^ i) a₀)) k
    have hsplit : (arcPerm g ^ k) a₀ = a₀ ∨ (arcPerm g ^ k) a₀ = a₀.rev := by
      rw [← ArcPair.toEdgePair_eq_iff, toEdgePair_pow_arcPerm]
      exact Equiv.Perm.pow_minimalPeriod (edgePerm g) a₀.toEdgePair
    have hself_iff :
        IsSelfPairedArcOrbit g (Quotient.mk _ a₀) ↔
          (arcPerm g ^ k) a₀ = a₀.rev := by
      constructor
      · intro hself
        obtain ⟨m, hm⟩ := (isSelfPairedArcOrbit_mk_iff g a₀).mp hself
        have hm_edge : (edgePerm g ^ m) a₀.toEdgePair = a₀.toEdgePair := by
          rw [← toEdgePair_zpow_arcPerm, hm, ArcPair.toEdgePair_rev]
        have hdvd : (k : ℤ) ∣ m :=
          (Equiv.Perm.minimalPeriod_dvd_iff_zpow_eq (edgePerm g) a₀.toEdgePair m).mpr hm_edge
        rcases hdvd with ⟨q, rfl⟩
        rcases hsplit with hfix | hrev
        · have hfix_z : Function.IsFixedPt (⇑(arcPerm g ^ (k : ℤ))) a₀ := by
            simpa only [Function.IsFixedPt, zpow_natCast] using hfix
          have hq : (arcPerm g ^ ((k : ℤ) * q)) a₀ = a₀ := by
            rw [zpow_mul]
            exact hfix_z.perm_zpow q
          exact absurd (hm.symm.trans hq) (ArcPair.rev_ne_self a₀)
        · exact hrev
      · intro hrev
        exact (isSelfPairedArcOrbit_mk_iff g a₀).mpr ⟨(k : ℤ), by simpa using hrev⟩
    have hex_iff :
        (∃ C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g)),
          IsSelfPairedArcOrbit g C ∧
            arcOrbitToEdgeOrbit g C = Quotient.mk _ a₀.toEdgePair) ↔
          IsSelfPairedArcOrbit g (Quotient.mk _ a₀) := by
      constructor
      · rintro ⟨C, hC, hproj⟩
        obtain ⟨b, rfl⟩ := Quotient.exists_rep C
        rw [arcOrbitToEdgeOrbit_mk, Quotient.eq] at hproj
        have hsc_b : (arcPerm g).SameCycle b b.rev :=
          (isSelfPairedArcOrbit_mk_iff g b).mp hC
        have hsc_edge := (sameCycle_edgePerm_toEdgePair_iff g b a₀).mp hproj
        rw [isSelfPairedArcOrbit_mk_iff]
        rcases hsc_edge with hba | hbarev
        · exact hba.symm.trans (hsc_b.trans ((sameCycle_arcPerm_rev_iff g).mpr hba))
        · have hrev_ba : (arcPerm g).SameCycle b.rev a₀ :=
            (sameCycle_arcPerm_rev_iff g).mp (by simpa only [ArcPair.rev_rev]
              using hbarev)
          exact hrev_ba.symm.trans (hsc_b.symm.trans hbarev)
      · intro hself
        exact ⟨Quotient.mk _ a₀, hself, arcOrbitToEdgeOrbit_mk g a₀⟩
    rw [← units_neg_one_pow_eq_neg_one_iff, hpow_neg, hex_iff, hself_iff]
    rcases hsplit with hfix | hrev
    · rw [hfix, units_sq_eq_one]
      have hne : (1 : ℤˣ) ≠ -1 := by decide
      have hne_rev : a₀ ≠ a₀.rev := ArcPair.ne_rev_self a₀
      simp [hne, hne_rev]
    · rw [hrev, arcOrderSign_rev, mul_neg, units_sq_eq_one]
      simp

/-- Concrete `Fin 4` witness: under `finRotate 4` (representing `(0 1 2 3)`), the edges `s(2, 3)`
and `s(0, 3)` (corresponding to `{3, 4}` and `{1, 4}` in 1-based indexing) are inversions. -/
theorem isInversion_finRotate_four_adj :
    IsInversion (finRotate 4) s((2 : Fin 4), 3) ∧
      IsInversion (finRotate 4) s((0 : Fin 4), 3) := by
  simp only [isInversion_mk]
  decide

private def finFourDiagIndicator (e : EdgePair (Fin 4)) : Bool :=
  decide (e.1 = s(0, 2) ∨ e.1 = s(1, 3))

private lemma finFourDiagIndicator_edgePerm_finRotate (e : EdgePair (Fin 4)) :
    finFourDiagIndicator (edgePerm (finRotate 4) e) = finFourDiagIndicator e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl huv | simp [finFourDiagIndicator]

private lemma finRotate_four_sameCycle_adj_iff (e : EdgePair (Fin 4)) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm (finRotate 4))) e =
      Quotient.mk _ ⟨s((0 : Fin 4), 1), by decide⟩ ↔
      finFourDiagIndicator e = false := by
  let σ := edgePerm (finRotate 4)
  let e01 : EdgePair (Fin 4) := ⟨s(0, 1), by decide⟩
  let e12 : EdgePair (Fin 4) := ⟨s(1, 2), by decide⟩
  let e23 : EdgePair (Fin 4) := ⟨s(2, 3), by decide⟩
  let e30 : EdgePair (Fin 4) := ⟨s(3, 0), by decide⟩
  have h12 : σ e01 = e12 :=
    Subtype.ext (by simp only [σ, e01, e12, edgePerm_apply, Sym2.map_mk]; decide)
  have h23 : σ e12 = e23 :=
    Subtype.ext (by simp only [σ, e12, e23, edgePerm_apply, Sym2.map_mk]; decide)
  have h30 : σ e23 = e30 :=
    Subtype.ext (by simp only [σ, e23, e30, edgePerm_apply, Sym2.map_mk]; decide)
  have hcases : ∀ u v : Fin 4, u ≠ v →
      decide (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3)) = false →
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) := by
    decide
  constructor
  · intro hq
    have hsc : σ.SameCycle e e01 := Quotient.eq.mp hq
    have heq := hsc.apply_eq_of_apply_eq finFourDiagIndicator_edgePerm_finRotate
    simpa [finFourDiagIndicator, e01] using heq
  · intro hfalse
    dsimp [finFourDiagIndicator] at hfalse
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      have hmem := hcases u v huv hfalse
      apply Eq.symm
      apply Quotient.sound
      rcases hmem with h | h | h | h
      · have heq : e01 = ⟨s(u, v), he⟩ := Subtype.ext h.symm
        exact ⟨(0 : ℤ), by rw [zpow_zero, Equiv.Perm.one_apply]; exact heq⟩
      · have heq : e12 = ⟨s(u, v), he⟩ := Subtype.ext h.symm
        rw [← heq, ← h12]
        exact ⟨(1 : ℤ), by rw [zpow_one]⟩
      · have heq : e23 = ⟨s(u, v), he⟩ := Subtype.ext h.symm
        rw [← heq, ← h23, ← h12]
        exact ⟨(2 : ℤ), by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
      · have heq : e30 = ⟨s(u, v), he⟩ := Subtype.ext h.symm
        rw [← heq, ← h30, ← h23, ← h12]
        exact ⟨(3 : ℤ), by
          rw [show (3 : ℤ) = 1 + (1 + 1) from rfl, zpow_add, zpow_add, zpow_one,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]⟩

private lemma finRotate_four_sameCycle_diag_iff (e : EdgePair (Fin 4)) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm (finRotate 4))) e =
      Quotient.mk _ ⟨s((0 : Fin 4), 2), by decide⟩ ↔
      finFourDiagIndicator e = true := by
  let σ := edgePerm (finRotate 4)
  let e02 : EdgePair (Fin 4) := ⟨s(0, 2), by decide⟩
  let e13 : EdgePair (Fin 4) := ⟨s(1, 3), by decide⟩
  have h13 : σ e02 = e13 :=
    Subtype.ext (by simp only [σ, e02, e13, edgePerm_apply, Sym2.map_mk]; decide)
  have hcases : ∀ u v : Fin 4, u ≠ v →
      decide (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3)) = true →
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) := by
    decide
  constructor
  · intro hq
    have hsc : σ.SameCycle e e02 := Quotient.eq.mp hq
    have heq := hsc.apply_eq_of_apply_eq finFourDiagIndicator_edgePerm_finRotate
    simpa [finFourDiagIndicator, e02] using heq
  · intro htrue
    dsimp [finFourDiagIndicator] at htrue
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      have hmem := hcases u v huv htrue
      apply Eq.symm
      apply Quotient.sound
      rcases hmem with h | h
      · have heq : e02 = ⟨s(u, v), he⟩ := Subtype.ext h.symm
        exact ⟨(0 : ℤ), by rw [zpow_zero, Equiv.Perm.one_apply]; exact heq⟩
      · have heq : e13 = ⟨s(u, v), he⟩ := Subtype.ext h.symm
        rw [← heq, ← h13]
        exact ⟨(1 : ℤ), by rw [zpow_one]⟩

/-- Concrete `Fin 4` cycle inversion count: the 4-cycle orbit of `s(0, 1)` under `finRotate 4`
contains exactly `2` inversions (`s(2, 3)` and `s(0, 3)`). -/
theorem orbitInversionCount_finRotate_four_adj :
    orbitInversionCount (finRotate 4) (Quotient.mk _ ⟨s((0 : Fin 4), 1), by decide⟩) = 2 := by
  let e23 : EdgePair (Fin 4) := ⟨s(2, 3), by decide⟩
  let e03 : EdgePair (Fin 4) := ⟨s(0, 3), by decide⟩
  have hdec : ∀ u v : Fin 4, u ≠ v →
      (decide (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3)) = false ∧
        ((u < v ∧ finRotate 4 v < finRotate 4 u) ∨
          (v < u ∧ finRotate 4 u < finRotate 4 v)) ↔
        s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 3)) := by
    decide
  have hmem : ∀ e : EdgePair (Fin 4),
      (finFourDiagIndicator e = false ∧ IsInversion (finRotate 4) e.1) ↔
        e = e23 ∨ e = e03 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      simp only [finFourDiagIndicator, isInversion_mk, Subtype.ext_iff, e23, e03]
      exact hdec u v huv
  have hbij :
      {e : EdgePair (Fin 4) //
        Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm (finRotate 4))) e =
          Quotient.mk _ ⟨s((0 : Fin 4), 1), by decide⟩ ∧ IsInversion (finRotate 4) e.1} ≃
        Bool :=
    { toFun := fun ⟨e, _⟩ ↦ decide (e = e23)
      invFun := fun b ↦ if b
        then ⟨e23, (finRotate_four_sameCycle_adj_iff e23).mpr (by decide),
          isInversion_finRotate_four_adj.1⟩
        else ⟨e03, (finRotate_four_sameCycle_adj_iff e03).mpr (by decide),
          isInversion_finRotate_four_adj.2⟩
      left_inv := fun ⟨e, hq, hinv⟩ ↦ by
        have hcase := (hmem e).mp ⟨(finRotate_four_sameCycle_adj_iff e).mp hq, hinv⟩
        rcases hcase with rfl | rfl
        · simp
        · have hne : e03 ≠ e23 := by decide
          simp [hne]
      right_inv := by
        rintro (_ | _)
        · simp [show e03 ≠ e23 by decide]
        · simp }
  rw [orbitInversionCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Concrete `Fin 4` cycle inversion count: the 2-cycle orbit of `s(0, 2)` under `finRotate 4`
contains exactly `1` inversion (`s(1, 3)`). -/
theorem orbitInversionCount_finRotate_four_diag :
    orbitInversionCount (finRotate 4) (Quotient.mk _ ⟨s((0 : Fin 4), 2), by decide⟩) = 1 := by
  let e13 : EdgePair (Fin 4) := ⟨s(1, 3), by decide⟩
  have hdec : ∀ u v : Fin 4, u ≠ v →
      (decide (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3)) = true ∧
        ((u < v ∧ finRotate 4 v < finRotate 4 u) ∨
          (v < u ∧ finRotate 4 u < finRotate 4 v)) ↔
        s(u, v) = s(1, 3)) := by
    decide
  have hmem : ∀ e : EdgePair (Fin 4),
      (finFourDiagIndicator e = true ∧ IsInversion (finRotate 4) e.1) ↔ e = e13 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      simp only [finFourDiagIndicator, isInversion_mk, Subtype.ext_iff, e13]
      exact hdec u v huv
  let S := {e : EdgePair (Fin 4) //
    Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm (finRotate 4))) e =
      Quotient.mk _ ⟨s((0 : Fin 4), 2), by decide⟩ ∧ IsInversion (finRotate 4) e.1}
  let _ : Unique S :=
    { default := ⟨e13, (finRotate_four_sameCycle_diag_iff e13).mpr (by decide),
        by rw [isInversion_mk]; decide⟩
      uniq := fun ⟨e, hq, hinv⟩ ↦ Subtype.ext
        ((hmem e).mp ⟨(finRotate_four_sameCycle_diag_iff e).mp hq, hinv⟩) }
  rw [orbitInversionCount_def, Nat.card_unique]

end CycleInversions

end Papers.arxiv_2204_01947
