module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.MinMax
public import PaperLib.Dynamics.TopologicalEntropy.LapEntropy
public import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
public import Mathlib.Dynamics.TopologicalEntropy.Subset

import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# Boundary-Anchored Extension and Errata Counterexample 1

Formalizes the Appendix background identities (`SIMPLIFIEDALGOarXiv2022.tex:1182, 1191`),
constructive boundary-anchored extension `extMap` (`SIMPLIFIEDALGOarXiv2022.tex:1198-1208`),
and counterexample refuting the Appendix nonwandering decomposition claim
(`SIMPLIFIEDALGOarXiv2022.tex:1210-1212`) for Amigó and Giménez, *"A simplified algorithm for
the topological entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- Appendix background entropy identities `(fact1)`
  (`coverEntropy_univ_eq_nonwanderingSet_subtype`) and `(fact2)`
  (`coverEntropy_iUnion_of_invariant`).
- Constructive boundary-anchored extension `extMap` on `[a - 1, b + 1]`
  (`extMap_eqOn`, `extMap_isMultimodal`, `extMap_isBoundaryAnchored`,
  `itinerary_extMap_eq`, `kneadingSeq_extMap_eq`).
- Erratum counterexample `ce1Map`, `ce1Ext`, and standard-axioms refutation
  `refute_appendix_nonwandering_decomp` of the Appendix claim
  $\Omega(F) = \Omega(f) \cup C$ with $C$ consisting solely of fixed points.

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:1182`: `coverEntropy_univ_eq_nonwanderingSet_subtype`.
- `SIMPLIFIEDALGOarXiv2022.tex:1191`: `coverEntropy_iUnion_of_invariant` (generalized from closed
  subsets to arbitrary finite invariant covers).
- `SIMPLIFIEDALGOarXiv2022.tex:1198-1208`: `extMap`, `extMap_eqOn`, `extMap_isMultimodal`,
  `extMap_isBoundaryAnchored`, `itinerary_extMap_eq`, `kneadingSeq_extMap_eq`.
- `SIMPLIFIEDALGOarXiv2022.tex:1210-1212` (verified erratum): `ce1Map`, `ce1Ext`,
  `zero_notMem_nonwanderingSet_ce1Map`, `zero_mem_nonwanderingSet_ce1Ext`,
  `refute_appendix_nonwandering_decomp`.

## Formalization Notes

- `SIMPLIFIEDALGOarXiv2022.tex:1177`: parenthetical definition of $\Omega(g)$ prints
  $f^n(U) \cap U \neq \emptyset$ instead of $g^n(U) \cap U \neq \emptyset$ (noted in
  `README.md#formalization-notes`).
- `SIMPLIFIEDALGOarXiv2022.tex:1199-1200`: Choosing `b' = b` when `f b = a` (`l` odd) breaks
  boundary-anchoring on `[a', b']` whenever `a' < a`; `extMap` avoids this by unconditionally
  using `[a - 1, b + 1]`.
- `SIMPLIFIEDALGOarXiv2022.tex:1210-1212`: The Appendix claim $\Omega(F) = \Omega(f) \cup C$ with
  $C$ containing only fixed points is false in general (`refute_appendix_nonwandering_decomp`).
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Appendix Background Identities -/

section AppendixBackground

/-- Appendix identity `(fact1)` (`SIMPLIFIEDALGOarXiv2022.tex:1182`): for a continuous self-map
$f$ of $[a, b]$, the Bowen–Dinaburg topological entropy on $[a, b]$ equals the topological entropy
of the restricted map on its nonwandering set. -/
theorem coverEntropy_univ_eq_nonwanderingSet_subtype {f : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    Dynamics.coverEntropy f (Icc a b) =
      Dynamics.coverEntropy (hmaps.restrict f (Icc a b) (Icc a b))
        (Dynamics.nonwanderingSet (hmaps.restrict f (Icc a b) (Icc a b))) := by
  rw [← Dynamics.coverEntropy_restrict hmaps]
  exact Dynamics.coverEntropy_univ_eq_nonwanderingSet (hf_cont.mapsToRestrict hmaps)

/-- Appendix identity `(fact2)` (`SIMPLIFIEDALGOarXiv2022.tex:1191`, generalized to arbitrary
finite invariant covers without needing `IsClosed`): if $X$ is covered by finitely many
$T$-invariant subsets $Y_i$, then the topological entropy of $T$ on $X$ equals the supremum of the
topological entropies of the restrictions $T|_{Y_i}$. -/
theorem coverEntropy_iUnion_of_invariant {X : Type*} [UniformSpace X] {ι : Type*}
    [Finite ι] {T : X → X} {Y : ι → Set X}
    (hinv : ∀ i : ι, MapsTo T (Y i) (Y i)) (hcov : (⋃ i : ι, Y i) = Set.univ) :
    Dynamics.coverEntropy T Set.univ =
      ⨆ i : ι, Dynamics.coverEntropy ((hinv i).restrict T (Y i) (Y i)) Set.univ := by
  rw [← hcov, Dynamics.coverEntropy_iUnion_of_finite]
  exact iSup_congr fun i ↦ (Dynamics.coverEntropy_restrict (hinv i)).symm

end AppendixBackground

/-! ### Private Gluing Helpers -/

section GluingHelpers

private lemma strictMonoOn_Icc_union {g : ℝ → ℝ} {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (hg1 : StrictMonoOn g (Icc u v)) (hg2 : StrictMonoOn g (Icc v w)) :
    StrictMonoOn g (Icc u w) := by
  intro x hx y hy hxy
  rcases le_total x v with hxv | hvx <;> rcases le_total y v with hyv | hvy
  · exact hg1 ⟨hx.1, hxv⟩ ⟨hy.1, hyv⟩ hxy
  · rcases eq_or_lt_of_le hxv with rfl | hxv_lt
    · exact hg2 ⟨le_rfl, hvw⟩ ⟨hvy, hy.2⟩ hxy
    · exact (hg1 ⟨hx.1, hxv_lt.le⟩ ⟨huv, le_rfl⟩ hxv_lt).trans_le
        (hg2.monotoneOn ⟨le_rfl, hvw⟩ ⟨hvy, hy.2⟩ hvy)
  · linarith
  · exact hg2 ⟨hvx, hx.2⟩ ⟨hvy, hy.2⟩ hxy

private lemma strictAntiOn_Icc_union {g : ℝ → ℝ} {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (hg1 : StrictAntiOn g (Icc u v)) (hg2 : StrictAntiOn g (Icc v w)) :
    StrictAntiOn g (Icc u w) := by
  intro x hx y hy hxy
  rcases le_total x v with hxv | hvx <;> rcases le_total y v with hyv | hvy
  · exact hg1 ⟨hx.1, hxv⟩ ⟨hy.1, hyv⟩ hxy
  · rcases eq_or_lt_of_le hxv with rfl | hxv_lt
    · exact hg2 ⟨le_rfl, hvw⟩ ⟨hvy, hy.2⟩ hxy
    · exact (hg2.antitoneOn ⟨le_rfl, hvw⟩ ⟨hvy, hy.2⟩ hvy).trans_lt
        (hg1 ⟨hx.1, hxv_lt.le⟩ ⟨huv, le_rfl⟩ hxv_lt)
  · linarith
  · exact hg2 ⟨hvx, hx.2⟩ ⟨hvy, hy.2⟩ hxy

private lemma continuousOn_Icc_union {g : ℝ → ℝ} {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (hg1 : ContinuousOn g (Icc u v)) (hg2 : ContinuousOn g (Icc v w)) :
    ContinuousOn g (Icc u w) := by
  rw [← Icc_union_Icc_eq_Icc huv hvw]
  exact hg1.union_of_isClosed hg2 isClosed_Icc isClosed_Icc

end GluingHelpers

/-! ### Constructive Boundary-Anchored Extension -/

section ExtMap

/-- Constructive boundary-anchored extension $F$ of $f : [a, b] \to [a, b]$ to $[a - 1, b + 1]$,
matching shape `posShape` and critical-point count `l`. -/
noncomputable def extMap (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (posShape : Bool) (x : ℝ) : ℝ :=
  let L_val : ℝ := if posShape then a - 1 else b + 1
  let R_val : ℝ :=
    if posShape then (if Odd l then a - 1 else b + 1)
    else (if Odd l then b + 1 else a - 1)
  if x ≤ a then (a - x) * L_val + (x - (a - 1)) * f a
  else if b ≤ x then ((b + 1) - x) * f b + (x - b) * R_val
  else f x

/-- Definitional expansion of `extMap`. -/
theorem extMap_def (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (posShape : Bool) :
    extMap f a b l posShape = fun x ↦
      let L_val : ℝ := if posShape then a - 1 else b + 1
      let R_val : ℝ :=
        if posShape then (if Odd l then a - 1 else b + 1)
        else (if Odd l then b + 1 else a - 1)
      if x ≤ a then (a - x) * L_val + (x - (a - 1)) * f a
      else if b ≤ x then ((b + 1) - x) * f b + (x - b) * R_val
      else f x := by
  unfold extMap; rfl

/-- Applied expansion of `extMap`. -/
@[simp]
theorem extMap_apply (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (posShape : Bool) (x : ℝ) :
    extMap f a b l posShape x =
      let L_val : ℝ := if posShape then a - 1 else b + 1
      let R_val : ℝ :=
        if posShape then (if Odd l then a - 1 else b + 1)
        else (if Odd l then b + 1 else a - 1)
      if x ≤ a then (a - x) * L_val + (x - (a - 1)) * f a
      else if b ≤ x then ((b + 1) - x) * f b + (x - b) * R_val
      else f x := by
  unfold extMap; rfl

/-- Left affine wing formula for `extMap` when `x ≤ a`. -/
theorem extMap_of_le_left (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (posShape : Bool) {x : ℝ}
    (hx : x ≤ a) :
    extMap f a b l posShape x =
      (a - x) * (if posShape then a - 1 else b + 1) + (x - (a - 1)) * f a := by
  simp [extMap_apply, hx]

/-- Right affine wing formula for `extMap` when `b ≤ x`. -/
theorem extMap_of_right_le (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (l : ℕ) (posShape : Bool) {x : ℝ}
    (hx : b ≤ x) :
    extMap f a b l posShape x =
      ((b + 1) - x) * f b +
        (x - b) * (if posShape then (if Odd l then a - 1 else b + 1)
          else (if Odd l then b + 1 else a - 1)) := by
  have hnot : ¬ x ≤ a := by linarith
  simp [extMap_apply, hnot, hx]

/-- `extMap f a b l posShape` agrees with `f` on `[a, b]`. -/
theorem extMap_eqOn (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (posShape : Bool) :
    Set.EqOn (extMap f a b l posShape) f (Icc a b) := by
  intro x hx
  rw [extMap_apply]
  dsimp only
  by_cases h1 : x ≤ a
  · simp only [h1, ↓reduceIte]
    have hxa : x = a := le_antisymm h1 hx.1
    subst hxa; ring
  · by_cases h2 : b ≤ x
    · simp only [h1, h2, ↓reduceIte]
      have hxb : x = b := le_antisymm hx.2 h2
      subst hxb; ring
    · simp only [h1, h2, ↓reduceIte]

/-- Boundary value of `extMap` at `a - 1`. -/
theorem extMap_left_sub_one (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (posShape : Bool) :
    extMap f a b l posShape (a - 1) = if posShape then a - 1 else b + 1 := by
  rw [extMap_of_le_left f a b l posShape (by linarith)]
  ring

/-- Boundary value of `extMap` at `b + 1`. -/
theorem extMap_right_add_one (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (l : ℕ) (posShape : Bool) :
    extMap f a b l posShape (b + 1) =
      if posShape then (if Odd l then a - 1 else b + 1)
      else (if Odd l then b + 1 else a - 1) := by
  rw [extMap_of_right_le f hab l posShape (by linarith)]
  ring

/-- `extMap` preserves $l$-modality and shape on the enlarged domain `[a - 1, b + 1]`. -/
theorem extMap_isMultimodal {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) :
    IsMultimodal (extMap f a b l posShape) (a - 1) (b + 1) l c posShape := by
  let L_val : ℝ := if posShape then a - 1 else b + 1
  let R_val : ℝ :=
    if posShape then (if Odd l then a - 1 else b + 1)
    else (if Odd l then b + 1 else a - 1)
  have hfa : f a ∈ Icc a b := hf.hf_maps ⟨le_rfl, hf.hab.le⟩
  have hfb : f b ∈ Icc a b := hf.hf_maps ⟨hf.hab.le, le_rfl⟩
  have hL_mem : L_val ∈ Icc (a - 1) (b + 1) := by
    dsimp only [L_val]; split_ifs <;> constructor <;> linarith [hf.hab]
  have hR_mem : R_val ∈ Icc (a - 1) (b + 1) := by
    dsimp only [R_val]; split_ifs <;> constructor <;> linarith [hf.hab]
  have hcont_left : ContinuousOn (extMap f a b l posShape) (Icc (a - 1) a) := by
    refine ContinuousOn.congr (f := fun x ↦ (a - x) * L_val + (x - (a - 1)) * f a) ?_ ?_
    · fun_prop
    · intro x hx; exact extMap_of_le_left f a b l posShape hx.2
  have hcont_mid : ContinuousOn (extMap f a b l posShape) (Icc a b) :=
    hf.hf_cont.congr fun _ hx ↦ extMap_eqOn f a b l posShape hx
  have hcont_right : ContinuousOn (extMap f a b l posShape) (Icc b (b + 1)) := by
    refine ContinuousOn.congr (f := fun x ↦ ((b + 1) - x) * f b + (x - b) * R_val) ?_ ?_
    · fun_prop
    · intro x hx; exact extMap_of_right_le f hf.hab l posShape hx.1
  have hcont : ContinuousOn (extMap f a b l posShape) (Icc (a - 1) (b + 1)) :=
    continuousOn_Icc_union (by linarith) (by linarith [hf.hab]) hcont_left
      (continuousOn_Icc_union hf.hab.le (by linarith) hcont_mid hcont_right)
  have hmaps :
      MapsTo (extMap f a b l posShape) (Icc (a - 1) (b + 1)) (Icc (a - 1) (b + 1)) := by
    intro x hx
    rcases le_or_gt x a with hxa | hax
    · rw [extMap_of_le_left f a b l posShape hxa]
      change (a - x) * L_val + (x - (a - 1)) * f a ∈ Icc (a - 1) (b + 1)
      have h1 : 0 ≤ a - x := by linarith
      have h2 : 0 ≤ x - (a - 1) := by linarith [hx.1]
      constructor <;> nlinarith [hL_mem.1, hL_mem.2, hfa.1, hfa.2]
    · rcases le_or_gt b x with hbx | hxb
      · rw [extMap_of_right_le f hf.hab l posShape hbx]
        change ((b + 1) - x) * f b + (x - b) * R_val ∈ Icc (a - 1) (b + 1)
        have h1 : 0 ≤ (b + 1) - x := by linarith [hx.2]
        have h2 : 0 ≤ x - b := by linarith
        constructor <;> nlinarith [hfb.1, hfb.2, hR_mem.1, hR_mem.2]
      · have hxab : x ∈ Icc a b := ⟨hax.le, hxb.le⟩
        rw [extMap_eqOn f a b l posShape hxab]
        have hfx := hf.hf_maps hxab
        exact ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
  have hlaps : ∀ j : Fin (l + 1),
      if posShape == decide (Even j.1)
      then StrictMonoOn (extMap f a b l posShape)
        (Icc (bp (a - 1) (b + 1) c j.castSucc) (bp (a - 1) (b + 1) c j.succ))
      else StrictAntiOn (extMap f a b l posShape)
        (Icc (bp (a - 1) (b + 1) c j.castSucc) (bp (a - 1) (b + 1) c j.succ)) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hc0 := hf.hc_mem ⟨0, hf.hl_pos⟩
      have hbp0 : bp (a - 1) (b + 1) c (0 : Fin (l + 1)).castSucc = a - 1 := bp_zero _ _ c
      have hbp1 : bp (a - 1) (b + 1) c (0 : Fin (l + 1)).succ = c ⟨0, hf.hl_pos⟩ :=
        bp_succ_eq_c (a - 1) (b + 1) c hf.hl_pos
      have hbp0' : bp a b c (0 : Fin (l + 1)).castSucc = a := bp_zero a b c
      have hbp1' : bp a b c (0 : Fin (l + 1)).succ = c ⟨0, hf.hl_pos⟩ :=
        bp_succ_eq_c a b c hf.hl_pos
      have hsub_mid : Icc a (c ⟨0, hf.hl_pos⟩) ⊆ Icc a b :=
        fun _ hx ↦ ⟨hx.1, hx.2.trans hc0.2.le⟩
      have hj_mid := hf.hf_laps 0
      cases hps : posShape
      · have hcond : (false == decide (Even (0 : Fin (l + 1)).1)) = false := by
          rw [Fin.val_zero]; decide
        rw [hps] at hj_mid
        rw [hcond] at hj_mid ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hj_mid ⊢
        rw [hbp0, hbp1]
        rw [hbp0', hbp1'] at hj_mid
        refine strictAntiOn_Icc_union (by linarith) hc0.1.le ?_
          (hj_mid.congr (fun _ hx ↦ (extMap_eqOn f a b l false (hsub_mid hx)).symm))
        intro x hx y hy hxy
        rw [extMap_of_le_left f a b l false hx.2, extMap_of_le_left f a b l false hy.2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hslope : f a < b + 1 := by linarith [hfa.2]
        nlinarith
      · simp only [hps, Fin.val_zero, Even.zero, decide_true, beq_self_eq_true, ↓reduceIte]
          at hj_mid ⊢
        rw [hbp0, hbp1]
        rw [hbp0', hbp1'] at hj_mid
        refine strictMonoOn_Icc_union (by linarith) hc0.1.le ?_
          (hj_mid.congr (fun _ hx ↦ (extMap_eqOn f a b l true (hsub_mid hx)).symm))
        intro x hx y hy hxy
        rw [extMap_of_le_left f a b l true hx.2, extMap_of_le_left f a b l true hy.2]
        simp only [↓reduceIte]
        have hslope : a - 1 < f a := by linarith [hfa.1]
        nlinarith
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      by_cases hjl : j.1 = l
      · have hj_eq : j = Fin.last l := Fin.ext hjl
        subst hj_eq
        have hcl := hf.hc_mem ⟨l - 1, by omega⟩
        have hbp_lo : bp (a - 1) (b + 1) c (Fin.last l).castSucc = c ⟨l - 1, by omega⟩ :=
          bp_castSucc_eq_c (a - 1) (b + 1) c hf.hl_pos
        have hbp_hi : bp (a - 1) (b + 1) c (Fin.last l).succ = b + 1 := by
          have : (Fin.last l).succ = Fin.last (l + 1) := rfl
          rw [this, bp_last]
        have hbp_lo' : bp a b c (Fin.last l).castSucc = c ⟨l - 1, by omega⟩ :=
          bp_castSucc_eq_c a b c hf.hl_pos
        have hbp_hi' : bp a b c (Fin.last l).succ = b := by
          have : (Fin.last l).succ = Fin.last (l + 1) := rfl
          rw [this, bp_last]
        have hsub_mid : Icc (c ⟨l - 1, by omega⟩) b ⊆ Icc a b :=
          fun _ hx ↦ ⟨hcl.1.le.trans hx.1, hx.2⟩
        have hj_mid := hf.hf_laps (Fin.last l)
        rw [hbp_lo, hbp_hi]
        rw [hbp_lo', hbp_hi'] at hj_mid
        cases hcond : (posShape == decide (Even (Fin.last l).1))
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hj_mid ⊢
          have hR_eq : R_val = a - 1 := by
            dsimp only [R_val]
            cases hps : posShape
            · rw [hps] at hcond
              have hev : Even l := by
                by_contra hne
                simp [hne] at hcond
              simp [Nat.not_odd_iff_even.mpr hev]
            · rw [hps] at hcond
              have hodd : Odd l :=
                Nat.not_even_iff_odd.mp fun hev ↦ by simp [hev] at hcond
              simp [hodd]
          refine strictAntiOn_Icc_union hcl.2.le (by linarith)
            (hj_mid.congr (fun _ hx ↦ (extMap_eqOn f a b l posShape (hsub_mid hx)).symm)) ?_
          intro x hx y hy hxy
          rw [extMap_of_right_le f hf.hab l posShape hx.1,
            extMap_of_right_le f hf.hab l posShape hy.1]
          change ((b + 1) - y) * f b + (y - b) * R_val < ((b + 1) - x) * f b + (x - b) * R_val
          rw [hR_eq]
          have hslope : a - 1 < f b := by linarith [hfb.1]
          nlinarith
        · simp only [hcond, ↓reduceIte] at hj_mid ⊢
          have hR_eq : R_val = b + 1 := by
            dsimp only [R_val]
            cases hps : posShape
            · rw [hps] at hcond
              have hodd : Odd l :=
                Nat.not_even_iff_odd.mp fun hev ↦ by simp [hev] at hcond
              simp [hodd]
            · rw [hps] at hcond
              have hev : Even l := by
                by_contra hne
                simp [hne] at hcond
              simp [Nat.not_odd_iff_even.mpr hev]
          refine strictMonoOn_Icc_union hcl.2.le (by linarith)
            (hj_mid.congr (fun _ hx ↦ (extMap_eqOn f a b l posShape (hsub_mid hx)).symm)) ?_
          intro x hx y hy hxy
          rw [extMap_of_right_le f hf.hab l posShape hx.1,
            extMap_of_right_le f hf.hab l posShape hy.1]
          change ((b + 1) - x) * f b + (x - b) * R_val < ((b + 1) - y) * f b + (y - b) * R_val
          rw [hR_eq]
          have hslope : f b < b + 1 := by linarith [hfb.2]
          nlinarith
      · have hj_lt : j.1 < l := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjl
        have hbp_lo : bp (a - 1) (b + 1) c j.castSucc = bp a b c j.castSucc := by
          rw [bp_castSucc_eq_c (a - 1) (b + 1) c hj_pos, bp_castSucc_eq_c a b c hj_pos]
        have hbp_hi : bp (a - 1) (b + 1) c j.succ = bp a b c j.succ := by
          rw [bp_succ_eq_c (a - 1) (b + 1) c hj_lt, bp_succ_eq_c a b c hj_lt]
        rw [hbp_lo, hbp_hi]
        have hsub : Icc (bp a b c j.castSucc) (bp a b c j.succ) ⊆ Icc a b := hf.lap_Icc_subset j
        have hj_mid := hf.hf_laps j
        split_ifs at hj_mid ⊢
        · exact hj_mid.congr (fun _ hx ↦ (extMap_eqOn f a b l posShape (hsub hx)).symm)
        · exact hj_mid.congr (fun _ hx ↦ (extMap_eqOn f a b l posShape (hsub hx)).symm)
  exact ⟨hf.hl_pos, by linarith [hf.hab], hf.hc_strict,
    fun k ↦ ⟨by linarith [(hf.hc_mem k).1], by linarith [(hf.hc_mem k).2]⟩,
    hcont, hmaps, hlaps⟩

/-- `extMap` is boundary-anchored on `[a - 1, b + 1]`. -/
theorem extMap_isBoundaryAnchored {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) :
    IsBoundaryAnchored (extMap f a b l posShape) (a - 1) (b + 1) := by
  rw [isBoundaryAnchored_def, extMap_left_sub_one, extMap_right_add_one f hf.hab]
  constructor
  · cases posShape <;> simp
  · cases posShape <;> by_cases hodd : Odd l <;> simp [hodd]

private lemma lapInterval_subset_lapInterval_extMap (a b : ℝ) {l : ℕ} (hl : 0 < l)
    (c : Fin l → ℝ) (j : Fin (l + 1)) :
    lapInterval a b c j ⊆ lapInterval (a - 1) (b + 1) c j := by
  rw [lapInterval_def, lapInterval_def]
  by_cases h0 : j.1 = 0
  · simp only [h0, ↓reduceIte]
    have hj : j.1 < l := by omega
    rw [bp_succ_eq_c a b c hj, bp_succ_eq_c (a - 1) (b + 1) c hj]
    exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  · by_cases hl' : j.1 = l
    · simp only [hl', Nat.ne_of_gt hl, ↓reduceIte]
      have hj : 0 < j.1 := Nat.pos_of_ne_zero h0
      rw [bp_castSucc_eq_c a b c hj, bp_castSucc_eq_c (a - 1) (b + 1) c hj]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    · simp only [h0, hl', ↓reduceIte]
      have hj0 : 0 < j.1 := Nat.pos_of_ne_zero h0
      have hjl : j.1 < l := by omega
      rw [bp_castSucc_eq_c a b c hj0, bp_castSucc_eq_c (a - 1) (b + 1) c hj0,
        bp_succ_eq_c a b c hjl, bp_succ_eq_c (a - 1) (b + 1) c hjl]

private lemma extMap_iterate_eq_self {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {posShape : Bool}
    (hmaps : MapsTo f (Icc a b) (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) (n : ℕ) :
    (extMap f a b l posShape)^[n] x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact extMap_eqOn f a b l posShape (hmaps.iterate n hx)

/-- Extending `f` via `extMap` preserves the itinerary of every point `x ∈ [a, b]`. -/
theorem itinerary_extMap_eq {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) {x : ℝ} (hx : x ∈ Icc a b) (n : ℕ) :
    itinerary (extMap f a b l posShape) (a - 1) (b + 1) c x n = itinerary f a b c x n := by
  have hF := extMap_isMultimodal hf
  have hmem : f^[n] x ∈ Icc a b := hf.hf_maps.iterate n hx
  have hmemF : x ∈ Icc (a - 1) (b + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heq : (extMap f a b l posShape)^[n] x = f^[n] x :=
    extMap_iterate_eq_self hf.hf_maps hx n
  rcases hf.mem_lapInterval_or_eq_c hmem with ⟨k, hk, -⟩ | ⟨j, hj, -⟩
  · have h1 : itinerary (extMap f a b l posShape) (a - 1) (b + 1) c x n = .crit k :=
      (itinerary_eq_crit_iff hF n k).mpr (heq.trans hk)
    have h2 : itinerary f a b c x n = .crit k :=
      (itinerary_eq_crit_iff hf n k).mpr hk
    exact h1.trans h2.symm
  · have hjF : (extMap f a b l posShape)^[n] x ∈ lapInterval (a - 1) (b + 1) c j := by
      rw [heq]
      exact lapInterval_subset_lapInterval_extMap a b hf.hl_pos c j hj
    have h1 : itinerary (extMap f a b l posShape) (a - 1) (b + 1) c x n = .interval j :=
      (itinerary_eq_interval_iff hF hmemF n j).mpr hjF
    have h2 : itinerary f a b c x n = .interval j :=
      (itinerary_eq_interval_iff hf hx n j).mpr hj
    exact h1.trans h2.symm

/-- Extending `f` via `extMap` preserves the kneading sequences `kneadingSeq` verbatim,
even when `f` is not boundary-anchored. -/
theorem kneadingSeq_extMap_eq {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) :
    kneadingSeq (extMap f a b l posShape) (a - 1) (b + 1) c = kneadingSeq f a b c := by
  funext i n
  rw [kneadingSeq_def, kneadingSeq_def]
  exact itinerary_extMap_eq hf (Ioo_subset_Icc_self (hf.hc_mem i)) n

end ExtMap

/-! ### Errata Counterexample 1 (`SIMPLIFIEDALGOarXiv2022.tex:1210-1212`) -/

section Counterexample1

/-- Counterexample 1 base unimodal map on `[0, 1]`, piecewise linear through
`(0, 1/4) → (1/10, 1) → (1/4, 1/2) → (1/2, 1/4) → (1, 0)`. -/
noncomputable def ce1Map (x : ℝ) : ℝ :=
  if x ≤ 1 / 10 then 1 / 4 + (15 / 2) * x
  else if x ≤ 1 / 4 then 4 / 3 - (10 / 3) * x
  else if x ≤ 1 / 2 then 3 / 4 - x
  else (1 - x) / 2

/-- Definitional expansion of `ce1Map`. -/
theorem ce1Map_def :
    ce1Map = fun x : ℝ ↦
      if x ≤ 1 / 10 then 1 / 4 + (15 / 2) * x
      else if x ≤ 1 / 4 then 4 / 3 - (10 / 3) * x
      else if x ≤ 1 / 2 then 3 / 4 - x
      else (1 - x) / 2 := by
  unfold ce1Map; rfl

/-- Applied expansion of `ce1Map`. -/
@[simp]
theorem ce1Map_apply (x : ℝ) :
    ce1Map x =
      if x ≤ 1 / 10 then 1 / 4 + (15 / 2) * x
      else if x ≤ 1 / 4 then 4 / 3 - (10 / 3) * x
      else if x ≤ 1 / 2 then 3 / 4 - x
      else (1 - x) / 2 := by
  unfold ce1Map; rfl

private lemma ce1Map_of_le_one_tenth {x : ℝ} (hx : x ≤ 1 / 10) :
    ce1Map x = 1 / 4 + (15 / 2) * x := by
  rw [ce1Map_apply]
  simp only [hx, ↓reduceIte]

private lemma ce1Map_of_one_tenth_le_of_le_quarter {x : ℝ} (hx1 : 1 / 10 ≤ x)
    (hx2 : x ≤ 1 / 4) : ce1Map x = 4 / 3 - (10 / 3) * x := by
  simp only [ce1Map_apply]
  split_ifs
  · have hxe : x = 1 / 10 := by linarith
    subst hxe; norm_num
  · rfl

private lemma ce1Map_of_quarter_le_of_le_half {x : ℝ} (hx1 : 1 / 4 ≤ x)
    (hx2 : x ≤ 1 / 2) : ce1Map x = 3 / 4 - x := by
  simp only [ce1Map_apply]
  split_ifs
  · linarith
  · have hxe : x = 1 / 4 := by linarith
    subst hxe; norm_num
  · rfl

private lemma ce1Map_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    ce1Map x = (1 - x) / 2 := by
  simp only [ce1Map_apply]
  split_ifs
  · linarith
  · linarith
  · have hxe : x = 1 / 2 := by linarith
    subst hxe; norm_num
  · rfl

/-- Boundary-anchored extension `ce1Ext = extMap ce1Map 0 1 1 true` on `[-1, 2]`. -/
noncomputable def ce1Ext (x : ℝ) : ℝ := extMap ce1Map 0 1 1 true x

/-- Definitional expansion of `ce1Ext`. -/
theorem ce1Ext_def : ce1Ext = fun x ↦ extMap ce1Map 0 1 1 true x := by
  unfold ce1Ext; rfl

/-- Applied expansion of `ce1Ext`. -/
@[simp]
theorem ce1Ext_apply (x : ℝ) : ce1Ext x = extMap ce1Map 0 1 1 true x := by
  unfold ce1Ext; rfl

/-- `ce1Map` is a positive-shape 1-modal map on `[0, 1]` with critical point `1 / 10`. -/
theorem ce1Map_isMultimodal :
    IsMultimodal ce1Map 0 1 1 (fun _ : Fin 1 ↦ 1 / 10) true := by
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 10
  have hcont : ContinuousOn ce1Map (Icc 0 1) := by
    have h1 : ContinuousOn ce1Map (Icc 0 (1 / 10)) :=
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ 1 / 4 + (15 / 2) * x)
        (Icc 0 (1 / 10))).congr fun _ hx ↦ ce1Map_of_le_one_tenth hx.2
    have h2 : ContinuousOn ce1Map (Icc (1 / 10) (1 / 4)) :=
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ 4 / 3 - (10 / 3) * x)
        (Icc (1 / 10) (1 / 4))).congr
        fun _ hx ↦ ce1Map_of_one_tenth_le_of_le_quarter hx.1 hx.2
    have h3 : ContinuousOn ce1Map (Icc (1 / 4) (1 / 2)) :=
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ 3 / 4 - x) (Icc (1 / 4) (1 / 2))).congr
        fun _ hx ↦ ce1Map_of_quarter_le_of_le_half hx.1 hx.2
    have h4 : ContinuousOn ce1Map (Icc (1 / 2) 1) :=
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ (1 - x) / 2) (Icc (1 / 2) 1)).congr
        fun _ hx ↦ ce1Map_of_half_le hx.1
    exact continuousOn_Icc_union (by norm_num) (by norm_num) h1
      (continuousOn_Icc_union (by norm_num) (by norm_num) h2
        (continuousOn_Icc_union (by norm_num) (by norm_num) h3 h4))
  have hmaps : MapsTo ce1Map (Icc 0 1) (Icc 0 1) := by
    intro x hx
    simp only [ce1Map_apply]
    split_ifs
    · constructor <;> linarith [hx.1]
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith [hx.2]
  have hlaps : ∀ j : Fin 2,
      if true == decide (Even j.1)
      then StrictMonoOn ce1Map (Icc (bp 0 1 c j.castSucc) (bp 0 1 c j.succ))
      else StrictAntiOn ce1Map (Icc (bp 0 1 c j.castSucc) (bp 0 1 c j.succ)) := by
    intro j
    fin_cases j
    · change StrictMonoOn ce1Map (Icc (bp 0 1 c 0) (bp 0 1 c (0 : Fin 1).castSucc.succ))
      rw [bp_zero 0 1 c, bp_castSucc_succ 0 1 c 0]
      dsimp only [c]
      intro x hx y hy hxy
      rw [ce1Map_of_le_one_tenth hx.2, ce1Map_of_le_one_tenth hy.2]
      linarith
    · change StrictAntiOn ce1Map
        (Icc (bp 0 1 c (0 : Fin 1).succ.castSucc) (bp 0 1 c (Fin.last 2)))
      rw [bp_succ_castSucc 0 1 c 0, bp_last 0 1 c]
      dsimp only [c]
      refine strictAntiOn_Icc_union (v := 1 / 4) (by norm_num) (by norm_num) ?_
        (strictAntiOn_Icc_union (v := 1 / 2) (by norm_num) (by norm_num) ?_ ?_)
      · intro x hx y hy hxy
        rw [ce1Map_of_one_tenth_le_of_le_quarter hx.1 hx.2,
          ce1Map_of_one_tenth_le_of_le_quarter hy.1 hy.2]
        linarith
      · intro x hx y hy hxy
        rw [ce1Map_of_quarter_le_of_le_half hx.1 hx.2,
          ce1Map_of_quarter_le_of_le_half hy.1 hy.2]
        linarith
      · intro x hx y hy hxy
        rw [ce1Map_of_half_le hx.1, ce1Map_of_half_le hy.1]
        linarith
  exact ⟨Nat.one_pos, zero_lt_one, fun i j h ↦ by omega,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, hcont, hmaps, hlaps⟩

/-- `ce1Ext` is a positive-shape 1-modal map on `[-1, 2]` with critical point `1 / 10`. -/
theorem ce1Ext_isMultimodal :
    IsMultimodal ce1Ext (-1) 2 1 (fun _ : Fin 1 ↦ 1 / 10) true := by
  rw [ce1Ext_def, show (-1 : ℝ) = 0 - 1 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num]
  exact extMap_isMultimodal ce1Map_isMultimodal

/-- `ce1Ext` is boundary-anchored on `[-1, 2]`. -/
theorem ce1Ext_isBoundaryAnchored : IsBoundaryAnchored ce1Ext (-1) 2 := by
  rw [ce1Ext_def, show (-1 : ℝ) = 0 - 1 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num]
  exact extMap_isBoundaryAnchored ce1Map_isMultimodal

/-- `ce1Ext` agrees with `ce1Map` on `[0, 1]`. -/
theorem ce1Ext_eqOn : Set.EqOn ce1Ext ce1Map (Icc 0 1) := by
  intro x hx
  rw [ce1Ext_apply]
  exact extMap_eqOn ce1Map 0 1 1 true hx

/-- `ce1Ext 0 = 1 / 4`. -/
theorem ce1Ext_zero : ce1Ext 0 = 1 / 4 := by
  have h : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [ce1Ext_eqOn h, ce1Map_of_le_one_tenth (by norm_num)]
  norm_num

/-- `ce1Ext 0 ≠ 0`. -/
theorem ce1Ext_zero_ne_zero : ce1Ext 0 ≠ 0 := by
  rw [ce1Ext_zero]; norm_num

private lemma coe_restrict_iterate {g : ℝ → ℝ} {S : Set ℝ} (hS : MapsTo g S S)
    (n : ℕ) (x : S) : (((hS.restrict g S S)^[n] x : S) : ℝ) = g^[n] (x : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact congrArg g ih

/-- `0 ∉ Ω(ce1Map|_{[0,1]})`: `[0, 1/30)` enters the invariant interval `[1/4, 1/2]`. -/
theorem zero_notMem_nonwanderingSet_ce1Map :
    (⟨(0 : ℝ), by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∉
      Dynamics.nonwanderingSet
        (ce1Map_isMultimodal.hf_maps.restrict ce1Map (Icc 0 1) (Icc 0 1)) := by
  let fSub := ce1Map_isMultimodal.hf_maps.restrict ce1Map (Icc 0 1) (Icc 0 1)
  have hinv : MapsTo ce1Map (Icc (1 / 4) (1 / 2)) (Icc (1 / 4) (1 / 2)) := by
    intro x hx
    rw [ce1Map_of_quarter_le_of_le_half hx.1 hx.2]
    constructor <;> linarith [hx.1, hx.2]
  have hstep : ∀ x ∈ Ico (0 : ℝ) (1 / 30), ce1Map x ∈ Icc (1 / 4) (1 / 2) := by
    intro x hx
    rw [ce1Map_of_le_one_tenth (by linarith [hx.2])]
    constructor <;> linarith [hx.1, hx.2]
  have hiter : ∀ (n : ℕ), 1 ≤ n → ∀ x ∈ Ico (0 : ℝ) (1 / 30),
      ce1Map^[n] x ∈ Icc (1 / 4) (1 / 2) := by
    intro n hn x hx
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    exact hinv.iterate m (hstep x hx)
  intro hmem
  rw [Dynamics.mem_nonwanderingSet_iff, Dynamics.isNonwanderingPt_iff] at hmem
  let U : Set (Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Iio (1 / 30)
  have hU_mem : U ∈ 𝓝 (⟨(0 : ℝ), by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) :=
    (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (by norm_num : (0 : ℝ) < 1 / 30)
  obtain ⟨n, hn, x, hxU, hfxU⟩ := hmem U hU_mem
  have hx_ico : (x : ℝ) ∈ Ico (0 : ℝ) (1 / 30) := ⟨x.2.1, hxU⟩
  have hfn_mem : ce1Map^[n] (x : ℝ) ∈ Icc (1 / 4) (1 / 2) := hiter n hn (x : ℝ) hx_ico
  have hfn_lt : ce1Map^[n] (x : ℝ) < 1 / 30 := by
    rw [← coe_restrict_iterate ce1Map_isMultimodal.hf_maps n x]
    exact hfxU
  linarith [hfn_mem.1]

/-- `0 ∈ Ω(ce1Ext|_{[-1,2]})`: points `y_k = -(4/5)*(3/20)*(3/5)^k` satisfy
`FSub^[2*k + 3] y_k = 0`. -/
theorem zero_mem_nonwanderingSet_ce1Ext :
    (⟨(0 : ℝ), by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 2) ∈
      Dynamics.nonwanderingSet
        (ce1Ext_isMultimodal.hf_maps.restrict ce1Ext (Icc (-1) 2) (Icc (-1) 2)) := by
  let FSub := ce1Ext_isMultimodal.hf_maps.restrict ce1Ext (Icc (-1) 2) (Icc (-1) 2)
  have hleft : ∀ x : ℝ, x ≤ 0 → ce1Ext x = 1 / 4 + (5 / 4) * x := by
    intro x hx
    rw [ce1Ext_apply, extMap_of_le_left ce1Map 0 1 1 true hx]
    have h0 : ce1Map 0 = 1 / 4 := by rw [ce1Map_of_le_one_tenth (by norm_num)]; norm_num
    rw [h0]; simp only [↓reduceIte]; ring
  let z : ℕ → ℝ := fun m ↦ 1 / 4 - (1 / 4) * (3 / 5 : ℝ) ^ m
  have hz0 : z 0 = 0 := by simp [z]
  have hz_step : ∀ m : ℕ, ce1Ext^[2] (z (m + 1)) = z m := by
    intro m
    have hpow_pos : 0 < (3 / 5 : ℝ) ^ (m + 1) := by positivity
    have hpow_le : (3 / 5 : ℝ) ^ (m + 1) ≤ 3 / 5 := by
      have h1 : (3 / 5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc (3 / 5 : ℝ) ^ (m + 1) = (3 / 5) ^ m * (3 / 5) := pow_succ _ m
        _ ≤ 1 * (3 / 5) := by nlinarith
        _ = 3 / 5 := one_mul _
    have hz_mem : z (m + 1) ∈ Icc (1 / 10 : ℝ) (1 / 4) := by
      dsimp only [z]; constructor <;> linarith
    have hz_ab : z (m + 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
    have h1 : ce1Ext (z (m + 1)) = 1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ m := by
      rw [ce1Ext_eqOn hz_ab, ce1Map_of_one_tenth_le_of_le_quarter hz_mem.1 hz_mem.2]
      dsimp only [z]
      rw [pow_succ]; ring
    have hpowm_pos : 0 < (3 / 5 : ℝ) ^ m := by positivity
    have hpowm_le : (3 / 5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1_mem : 1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ m ∈ Icc (1 / 2 : ℝ) 1 := by
      constructor <;> linarith
    have h1_ab : 1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ m ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h1_mem.1], h1_mem.2⟩
    calc ce1Ext^[2] (z (m + 1)) = ce1Ext (ce1Ext (z (m + 1))) := rfl
      _ = ce1Ext (1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ m) := by rw [h1]
      _ = (1 - (1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ m)) / 2 := by
        rw [ce1Ext_eqOn h1_ab, ce1Map_of_half_le h1_mem.1]
      _ = z m := by dsimp only [z]; ring
  have hz_zero : ∀ m : ℕ, ce1Ext^[2 * m] (z m) = 0 := by
    intro m
    induction m with
    | zero => simpa using hz0
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Function.iterate_add_apply, hz_step, ih]
  let y : ℕ → ℝ := fun k ↦ -(4 / 5 : ℝ) * (3 / 20) * (3 / 5) ^ k
  have hy_mem : ∀ k : ℕ, y k ∈ Icc (-1 : ℝ) 2 := by
    intro k
    have hpow_pos : 0 < (3 / 5 : ℝ) ^ k := by positivity
    have hpow_le : (3 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [y]; constructor <;> linarith
  have hy_hit : ∀ k : ℕ, ce1Ext^[2 * k + 3] (y k) = 0 := by
    intro k
    have hpow_pos : 0 < (3 / 5 : ℝ) ^ k := by positivity
    have hpow_le : (3 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hy_le0 : y k ≤ 0 := by dsimp only [y]; nlinarith
    have h1 : ce1Ext (y k) = 1 / 4 - (3 / 20) * (3 / 5 : ℝ) ^ k := by
      rw [hleft (y k) hy_le0]; dsimp only [y]; ring
    have h1_mem : 1 / 4 - (3 / 20) * (3 / 5 : ℝ) ^ k ∈ Icc (1 / 10 : ℝ) (1 / 4) := by
      constructor <;> linarith
    have h1_ab : 1 / 4 - (3 / 20) * (3 / 5 : ℝ) ^ k ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h1_mem.1], by linarith [h1_mem.2]⟩
    have h2 : ce1Ext (1 / 4 - (3 / 20) * (3 / 5 : ℝ) ^ k) =
        1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ k := by
      rw [ce1Ext_eqOn h1_ab, ce1Map_of_one_tenth_le_of_le_quarter h1_mem.1 h1_mem.2]; ring
    have h2_mem : 1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ k ∈ Icc (1 / 2 : ℝ) 1 := by
      constructor <;> linarith
    have h2_ab : 1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ k ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h2_mem.1], h2_mem.2⟩
    have h3 : ce1Ext^[3] (y k) = z k := by
      calc ce1Ext^[3] (y k) = ce1Ext (ce1Ext (ce1Ext (y k))) := rfl
        _ = ce1Ext (1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ k) := by rw [h1, h2]
        _ = (1 - (1 / 2 + (1 / 2) * (3 / 5 : ℝ) ^ k)) / 2 := by
          rw [ce1Ext_eqOn h2_ab, ce1Map_of_half_le h2_mem.1]
        _ = z k := by dsimp only [z]; ring
    rw [Function.iterate_add_apply, h3, hz_zero]
  have htend_real : Tendsto y atTop (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun k : ℕ ↦ (3 / 5 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [y] using (tendsto_const_nhds (x := (-(4 / 5 : ℝ) * (3 / 20)))).mul hpow
  let ySub : ℕ → Icc (-1 : ℝ) 2 := fun k ↦ ⟨y k, hy_mem k⟩
  have htend_sub : Tendsto ySub atTop (𝓝 ⟨(0 : ℝ), by norm_num, by norm_num⟩) :=
    tendsto_subtype_rng.mpr htend_real
  rw [Dynamics.mem_nonwanderingSet_iff, Dynamics.isNonwanderingPt_iff]
  intro U hU
  obtain ⟨k, hk⟩ := (htend_sub.eventually hU).exists
  refine ⟨2 * k + 3, by omega, ySub k, hk, ?_⟩
  change FSub^[2 * k + 3] (ySub k) ∈ U
  have hF_hit : FSub^[2 * k + 3] (ySub k) = ⟨(0 : ℝ), by norm_num, by norm_num⟩ := by
    ext
    rw [coe_restrict_iterate ce1Ext_isMultimodal.hf_maps]
    exact hy_hit k
  rw [hF_hit]
  exact mem_of_mem_nhds hU

/-- **Errata Counterexample 1** (`SIMPLIFIEDALGOarXiv2022.tex:1210-1212`, standard Lean
axioms only): there does not exist any set `C` consisting of fixed points of `ce1Ext|_{[-1,2]}`
such that `Ω(ce1Ext|_{[-1,2]}) = ι '' Ω(ce1Map|_{[0,1]}) ∪ C`. -/
theorem refute_appendix_nonwandering_decomp :
    let fSub : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
      ce1Map_isMultimodal.hf_maps.restrict ce1Map (Icc 0 1) (Icc 0 1)
    let FSub : Icc (-1 : ℝ) 2 → Icc (-1 : ℝ) 2 :=
      ce1Ext_isMultimodal.hf_maps.restrict ce1Ext (Icc (-1) 2) (Icc (-1) 2)
    let ι : Icc (0 : ℝ) 1 → Icc (-1 : ℝ) 2 :=
      Set.inclusion (Icc_subset_Icc (by norm_num) (by norm_num))
    ¬ ∃ C : Set (Icc (-1 : ℝ) 2),
        (∀ x ∈ C, FSub x = x) ∧
          Dynamics.nonwanderingSet FSub = (ι '' Dynamics.nonwanderingSet fSub) ∪ C := by
  intro fSub FSub ι ⟨C, hC_fix, hdecomp⟩
  have h0_mem : (⟨(0 : ℝ), by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 2) ∈
      Dynamics.nonwanderingSet FSub := zero_mem_nonwanderingSet_ce1Ext
  rw [hdecomp] at h0_mem
  rcases h0_mem with ⟨x, hx_nw, hx_eq⟩ | h0_C
  · have hval : (x : ℝ) = 0 := congrArg Subtype.val hx_eq
    have hx0 : x = ⟨(0 : ℝ), by norm_num, by norm_num⟩ := Subtype.ext hval
    subst hx0
    exact zero_notMem_nonwanderingSet_ce1Map hx_nw
  · have hfix := congrArg Subtype.val (hC_fix _ h0_C)
    change ce1Ext 0 = 0 at hfix
    exact ce1Ext_zero_ne_zero hfix

end Counterexample1

end Papers.arxiv_2204_05722
