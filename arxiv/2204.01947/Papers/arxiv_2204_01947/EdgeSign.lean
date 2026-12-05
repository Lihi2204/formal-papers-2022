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

public import Papers.arxiv_2204_01947.OddGraph

/-!
# The Edge-Sign Homomorphism, Half-Odd-Automorphism Dichotomy, and Odd/Even Classes

This module formalizes the multiplicative edge-sign homomorphism `\mathrm{sgn}_X`, the rational
edge-sign ratio on `Fin n`, the half-odd-automorphism dichotomy, the
partition of unlabelled graphs into odd and even isomorphism classes, and the concrete Figure 1
`Fin 4` witnesses from Royle, Praeger, Glasby, Freedman, and Devillers, *Tournaments and Even
Graphs are Equinumerous* (`tournaments-arxiv.tex`, Sections 1 & 4),
inside `Papers.arxiv_2204_01947`:

1. **Multiplicative edge-sign homomorphism (`autSignHom`) and rational ratio (`finAutSignRatio`)**:
   the group homomorphism `Papers.arxiv_2204_01947.autSignHom : (X ≃g X) →* ℤˣ` sending odd
   automorphisms to `-1` and even automorphisms to `1`, together with its rational product
   realization `Papers.arxiv_2204_01947.finAutSignRatio` on `Fin n`.
2. **Half-odd-automorphism dichotomy**: `X` is an odd graph if and only if
   exactly half of its automorphisms are odd
   (`Papers.arxiv_2204_01947.two_mul_ncard_isOddAut_iff_isOddGraph`,
   `Papers.arxiv_2204_01947.two_mul_card_isOddAut_iff_isOddGraph`,
   `Papers.arxiv_2204_01947.card_isOddAut_eq_half_iff_isOddGraph`, and the stabilizer bridge
   `Papers.arxiv_2204_01947.two_mul_card_stabilizer_oddAut_eq`).
3. **Odd and even isomorphism classes**: scoped `Equiv.Perm V`-actions on odd and even graphs,
   `Papers.arxiv_2204_01947.OddIsoClass`, `Papers.arxiv_2204_01947.EvenIsoClass`, the
   equivalence `Papers.arxiv_2204_01947.graphIsoClassEquivOddSumEven`, and the splitting
   `|GraphIsoClass V| = |OddIsoClass V| + |EvenIsoClass V|`
   (`Papers.arxiv_2204_01947.card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass`).
4. **Concrete Figure 1 `Fin 4` witnesses**: `K_4 = ⊤` is odd
   (`Papers.arxiv_2204_01947.isOddGraph_top_fin_four`), `⊥` is even
   (`Papers.arxiv_2204_01947.isEvenGraph_bot`,
   `Papers.arxiv_2204_01947.isEvenGraph_bot_fin_four`), and `SimpleGraph.cycleGraph 4` is even
   (`Papers.arxiv_2204_01947.isEvenGraph_cycleGraph_four`).

## Main declarations

- `Papers.arxiv_2204_01947.autSignHom`,
  `Papers.arxiv_2204_01947.autSignHom_apply_of_isOrientationOf`,
  `Papers.arxiv_2204_01947.autSignHom_eq_neg_one_iff`,
  `Papers.arxiv_2204_01947.autSignHom_eq_one_iff`
- `Papers.arxiv_2204_01947.finAutSignRatio`,
  `Papers.arxiv_2204_01947.coe_autSignHom_eq_finAutSignRatio`,
  `Papers.arxiv_2204_01947.finAutSignRatio_mem`,
  `Papers.arxiv_2204_01947.finAutSignRatio_one`,
  `Papers.arxiv_2204_01947.finAutSignRatio_mul`,
  `Papers.arxiv_2204_01947.finAutSignRatio_eq_neg_one_iff`
- `Papers.arxiv_2204_01947.two_mul_ncard_isOddAut_iff_isOddGraph`,
  `Papers.arxiv_2204_01947.two_mul_card_isOddAut_iff_isOddGraph`,
  `Papers.arxiv_2204_01947.card_isOddAut_eq_half_iff_isOddGraph`,
  `Papers.arxiv_2204_01947.two_mul_card_stabilizer_oddAut_eq`
- `Papers.arxiv_2204_01947.instMulActionPermOddGraph`,
  `Papers.arxiv_2204_01947.instMulActionPermEvenGraph`,
  `Papers.arxiv_2204_01947.OddIsoClass`, `Papers.arxiv_2204_01947.EvenIsoClass`,
  `Papers.arxiv_2204_01947.graphIsoClassEquivOddSumEven`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass`
- `Papers.arxiv_2204_01947.isOddGraph_top_fin_four`,
  `Papers.arxiv_2204_01947.isEvenGraph_bot`,
  `Papers.arxiv_2204_01947.isEvenGraph_bot_fin_four`,
  `Papers.arxiv_2204_01947.isEvenGraph_cycleGraph_four`

## Source correspondence

- `tournaments-arxiv.tex` (`arXiv:2204.01947`), Sections 1 & 4:
  - Section 1 (Figure 1): `Papers.arxiv_2204_01947.isOddGraph_top_fin_four`,
    `Papers.arxiv_2204_01947.isEvenGraph_bot_fin_four`,
    `Papers.arxiv_2204_01947.isEvenGraph_cycleGraph_four`.
  - Section 4: `Papers.arxiv_2204_01947.autSignHom`,
    `Papers.arxiv_2204_01947.finAutSignRatio`.
  - Corollary :
    `Papers.arxiv_2204_01947.two_mul_ncard_isOddAut_iff_isOddGraph`,
    `Papers.arxiv_2204_01947.two_mul_card_isOddAut_iff_isOddGraph`,
    `Papers.arxiv_2204_01947.card_isOddAut_eq_half_iff_isOddGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01947

open Finset
open scoped Papers.arxiv_2204_01947

/-! ### 1. Edge-Sign Homomorphism and Rational Edge-Sign Product -/

section EdgeSignHomomorphism

variable {V : Type*}

private lemma revSign_mul_aux {X : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf X)
    {g₁ g₂ : Equiv.Perm V} (hg₁ : g₁ • X = X) (hg₂ : g₂ • X = X) {u v : V}
    (huv : D.Adj u v) :
    revSign D (g₁ * g₂) s(u, v) =
      revSign D g₂ s(u, v) * revSign D g₁ s(g₂ u, g₂ v) := by
  classical
  have hnvu : ¬ D.Adj v u := hD.isOriented.not_adj_symm huv
  have hX2 : X.Adj (g₂ u) (g₂ v) := by
    rw [← hg₂, graph_perm_smul_adj_apply]
    exact hD.adj_of_adj huv
  have hX12 : X.Adj (g₁ (g₂ u)) (g₁ (g₂ v)) := by
    rw [← hg₁, graph_perm_smul_adj_apply]
    exact hX2
  rcases hD.adj_or_adj_of_adj hX2 with h2uv | h2vu <;>
    rcases hD.adj_or_adj_of_adj hX12 with h12uv | h12vu
  · have := hD.isOriented.not_adj_symm h2uv
    have := hD.isOriented.not_adj_symm h12uv
    simp [revSign_apply, reversesEdge_mk, Equiv.Perm.mul_apply, *]
  · have := hD.isOriented.not_adj_symm h2uv
    have := hD.isOriented.not_adj_symm h12vu
    simp [revSign_apply, reversesEdge_mk, Equiv.Perm.mul_apply, *]
  · have := hD.isOriented.not_adj_symm h2vu
    have := hD.isOriented.not_adj_symm h12uv
    simp [revSign_apply, reversesEdge_mk, Equiv.Perm.mul_apply, *]
  · have := hD.isOriented.not_adj_symm h2vu
    have := hD.isOriented.not_adj_symm h12vu
    simp [revSign_apply, reversesEdge_mk, Equiv.Perm.mul_apply, *]

private lemma revSign_mul {X : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf X)
    {g₁ g₂ : Equiv.Perm V} (hg₁ : g₁ • X = X) (hg₂ : g₂ • X = X) (e : X.edgeSet) :
    revSign D (g₁ * g₂) e.1 = revSign D g₂ e.1 * revSign D g₁ (e.1.map ⇑g₂) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hX : X.Adj u v := (X.mem_edgeSet).mp he
    rcases hD.adj_or_adj_of_adj hX with huv | hvu
    · simpa [Sym2.map_mk] using revSign_mul_aux hD hg₁ hg₂ huv
    · change revSign D (g₁ * g₂) s(u, v) =
        revSign D g₂ s(u, v) * revSign D g₁ (s(u, v).map ⇑g₂)
      rw [Sym2.eq_swap (a := u) (b := v), Sym2.map_mk]
      exact revSign_mul_aux hD hg₁ hg₂ hvu

private lemma ite_isOddAut_eq_neg_one_pow [Finite V] {X : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf X) (χ : X ≃g X) [Decidable (IsOddAut X χ)] :
    (if IsOddAut X χ then (-1 : ℤˣ) else 1) =
      (-1 : ℤˣ) ^ reversedEdgeCount X D χ.toEquiv := by
  split_ifs with h
  · rw [isOddAut_iff_of_isOrientationOf hD χ] at h
    exact ((units_neg_one_pow_eq_neg_one_iff _).mpr h).symm
  · rw [isOddAut_iff_of_isOrientationOf hD χ, Nat.not_odd_iff_even] at h
    rcases h with ⟨m, hm⟩
    rw [hm, ← two_mul, pow_mul]
    simp [show ((-1 : ℤˣ) ^ 2) = 1 by decide]

/-- The multiplicative edge-sign homomorphism `Aut(X) →* ℤˣ`, sending `φ` to `-1` if `φ` is an
odd automorphism of `X` and `1` otherwise. -/
noncomputable def autSignHom [Finite V] (X : SimpleGraph V) : (X ≃g X) →* ℤˣ where
  toFun φ := by classical exact if IsOddAut X φ then -1 else 1
  map_one' := by
    classical
    have hnot : ¬ IsOddAut X (1 : X ≃g X) := by
      obtain ⟨D, hD⟩ := X.exists_isOrientationOf
      rw [isOddAut_iff_of_isOrientationOf hD]
      have hzero : reversedEdgeCount X D (1 : Equiv.Perm V) = 0 := by
        rw [reversedEdgeCount_def, Nat.card_eq_zero]
        refine Or.inl ⟨fun ⟨⟨e, _⟩, hrev⟩ ↦ ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [reversesEdge_mk] at hrev
          rcases hrev with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hD.isOriented.not_adj_symm h1 h2
          · exact hD.isOriented.not_adj_symm h1 h2
      change ¬ Odd (reversedEdgeCount X D (1 : Equiv.Perm V))
      rw [hzero]
      exact Nat.not_odd_zero
    change (if IsOddAut X (1 : X ≃g X) then (-1 : ℤˣ) else 1) = 1
    split_ifs
    rfl
  map_mul' φ ψ := by
    classical
    obtain ⟨D, hD⟩ := X.exists_isOrientationOf
    let _ : Fintype X.edgeSet := Fintype.ofFinite _
    change (if IsOddAut X (φ * ψ) then (-1 : ℤˣ) else 1) =
      (if IsOddAut X φ then (-1 : ℤˣ) else 1) * (if IsOddAut X ψ then (-1 : ℤˣ) else 1)
    rw [ite_isOddAut_eq_neg_one_pow hD (φ * ψ), ite_isOddAut_eq_neg_one_pow hD φ,
      ite_isOddAut_eq_neg_one_pow hD ψ]
    rw [← prod_revSign_eq_neg_one_pow X D (φ * ψ).toEquiv,
      ← prod_revSign_eq_neg_one_pow X D φ.toEquiv,
      ← prod_revSign_eq_neg_one_pow X D ψ.toEquiv]
    have hprod :
        ∏ e : X.edgeSet, revSign D (φ * ψ).toEquiv e.1 =
          (∏ e : X.edgeSet, revSign D ψ.toEquiv e.1) *
            ∏ e : X.edgeSet, revSign D φ.toEquiv (e.1.map ⇑ψ.toEquiv) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      change revSign D (φ.toEquiv * ψ.toEquiv) e.1 = _
      exact revSign_mul hD (perm_smul_eq_self_of_iso φ) (perm_smul_eq_self_of_iso ψ) e
    have heq :
        (∏ e : X.edgeSet, revSign D φ.toEquiv (e.1.map ⇑ψ.toEquiv)) =
          ∏ e : X.edgeSet, revSign D φ.toEquiv e.1 :=
      Fintype.prod_equiv (graphEdgeSetEquiv X ψ.toEquiv (perm_smul_eq_self_of_iso ψ))
        (fun e ↦ revSign D φ.toEquiv (e.1.map ⇑ψ.toEquiv))
        (fun e ↦ revSign D φ.toEquiv e.1) fun _ ↦ by simp
    rw [hprod, heq, mul_comm]

/-- For any orientation `D` of `X`, `autSignHom X φ` equals `(-1 : ℤˣ) ^ reversedEdgeCount X D φ`.
-/
theorem autSignHom_apply_of_isOrientationOf [Finite V] {X : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf X) (φ : X ≃g X) :
    autSignHom X φ = (-1 : ℤˣ) ^ reversedEdgeCount X D φ.toEquiv := by
  classical
  change (if IsOddAut X φ then (-1 : ℤˣ) else 1) = _
  exact ite_isOddAut_eq_neg_one_pow hD φ

/-- An automorphism `φ : X ≃g X` satisfies `autSignHom X φ = -1` if and only if `φ` is odd. -/
@[scoped simp]
theorem autSignHom_eq_neg_one_iff [Finite V] {X : SimpleGraph V} (φ : X ≃g X) :
    autSignHom X φ = -1 ↔ IsOddAut X φ := by
  classical
  change (if IsOddAut X φ then (-1 : ℤˣ) else 1) = -1 ↔ IsOddAut X φ
  split_ifs with h <;> simp [h]

/-- An automorphism `φ : X ≃g X` satisfies `autSignHom X φ = 1` if and only if `φ` is not odd. -/
theorem autSignHom_eq_one_iff [Finite V] {X : SimpleGraph V} (φ : X ≃g X) :
    autSignHom X φ = 1 ↔ ¬ IsOddAut X φ := by
  classical
  change (if IsOddAut X φ then (-1 : ℤˣ) else 1) = 1 ↔ ¬ IsOddAut X φ
  split_ifs with h <;> simp [h]

/-- The rational edge-sign ratio product `\mathrm{sgn}_X(\varphi)` for an automorphism `φ` of a
simple graph `X` on `Fin n`. -/
noncomputable def finAutSignRatio {n : ℕ} (X : SimpleGraph (Fin n)) (φ : X ≃g X) : ℚ := by
  classical
  exact ∏ e : X.edgeSet,
    Sym2.lift
      ⟨fun u v ↦ ((φ u : ℚ) - (φ v : ℚ)) / ((u : ℚ) - (v : ℚ)),
        fun _ _ ↦ (neg_div_neg_eq _ _).symm.trans
          (congrArg₂ (· / ·) (neg_sub _ _) (neg_sub _ _))⟩
      e.1

/-- Definitional product formula for `finAutSignRatio`. -/
lemma finAutSignRatio_def {n : ℕ} (X : SimpleGraph (Fin n)) (φ : X ≃g X) [Fintype X.edgeSet] :
    finAutSignRatio X φ =
      ∏ e : X.edgeSet,
        Sym2.lift
          ⟨fun u v ↦ ((φ u : ℚ) - (φ v : ℚ)) / ((u : ℚ) - (v : ℚ)),
            fun _ _ ↦ (neg_div_neg_eq _ _).symm.trans
              (congrArg₂ (· / ·) (neg_sub _ _) (neg_sub _ _))⟩
          e.1 := by
  classical
  dsimp only [finAutSignRatio]
  convert rfl

private def finAbsDiff {n : ℕ} : Sym2 (Fin n) → ℚ :=
  Sym2.lift ⟨fun u v ↦ |(u : ℚ) - (v : ℚ)|, fun _ _ ↦ abs_sub_comm _ _⟩

private lemma finAbsDiff_ne_zero {n : ℕ} {X : SimpleGraph (Fin n)} (e : X.edgeSet) :
    finAbsDiff e.1 ≠ 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := X.ne_of_adj ((X.mem_edgeSet).mp he)
    have hq : (u : ℚ) ≠ (v : ℚ) := by
      intro h
      exact hne (Fin.ext (Nat.cast_injective h))
    simpa [finAbsDiff, sub_eq_zero] using hq

private lemma ratio_eq_invSign_mul_absDiff {n : ℕ} {X : SimpleGraph (Fin n)} (φ : X ≃g X)
    {u v : Fin n} (hne : u ≠ v) [Decidable (IsInversion φ.toEquiv s(u, v))] :
    ((φ u : ℚ) - (φ v : ℚ)) / ((u : ℚ) - (v : ℚ)) =
      (((if IsInversion φ.toEquiv s(u, v) then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℚ) *
        (finAbsDiff s(φ u, φ v) / finAbsDiff s(u, v)) := by
  have hneφ : φ u ≠ φ v := φ.injective.ne hne
  have hquv : (u : ℚ) ≠ (v : ℚ) := fun h ↦ hne (Fin.ext (Nat.cast_injective h))
  rcases lt_or_gt_of_ne hne with huv | hvu <;>
    rcases lt_or_gt_of_ne hneφ with hφuv | hφvu
  · have hinv : ¬ IsInversion φ.toEquiv s(u, v) := by
      rw [isInversion_mk]
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact lt_asymm ‹_› h
    have h1 : (u : ℚ) - (v : ℚ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr huv)
    have h2 : (φ u : ℚ) - (φ v : ℚ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr hφuv)
    split_ifs
    simp only [finAbsDiff, Sym2.lift_mk, Units.val_one, Int.cast_one, one_mul,
      abs_of_neg h1, abs_of_neg h2, neg_div_neg_eq]
  · have hinv : IsInversion φ.toEquiv s(u, v) := by
      rw [isInversion_mk]
      exact .inl ⟨huv, hφvu⟩
    have h1 : (u : ℚ) - (v : ℚ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr huv)
    have h2 : 0 < (φ u : ℚ) - (φ v : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hφvu)
    split_ifs
    simp only [finAbsDiff, Sym2.lift_mk, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, abs_of_neg h1, abs_of_pos h2]
    field_simp [sub_ne_zero.mpr hquv]
  · have hinv : IsInversion φ.toEquiv s(u, v) := by
      rw [isInversion_mk]
      exact .inr ⟨hvu, hφuv⟩
    have h1 : 0 < (u : ℚ) - (v : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hvu)
    have h2 : (φ u : ℚ) - (φ v : ℚ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr hφuv)
    split_ifs
    simp only [finAbsDiff, Sym2.lift_mk, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, abs_of_pos h1, abs_of_neg h2]
    field_simp [sub_ne_zero.mpr hquv]
  · have hinv : ¬ IsInversion φ.toEquiv s(u, v) := by
      rw [isInversion_mk]
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact lt_asymm ‹_› h
    have h1 : 0 < (u : ℚ) - (v : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hvu)
    have h2 : 0 < (φ u : ℚ) - (φ v : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hφvu)
    split_ifs
    simp only [finAbsDiff, Sym2.lift_mk, Units.val_one, Int.cast_one, one_mul,
      abs_of_pos h1, abs_of_pos h2]

/-- The rational edge-sign product `finAutSignRatio X φ` agrees with the coercion of
`autSignHom X φ` from `ℤˣ` to `ℚ`. -/
theorem coe_autSignHom_eq_finAutSignRatio {n : ℕ} (X : SimpleGraph (Fin n)) (φ : X ≃g X) :
    ((autSignHom X φ : ℤ) : ℚ) = finAutSignRatio X φ := by
  classical
  let _ : Fintype X.edgeSet := Fintype.ofFinite _
  rw [finAutSignRatio_def]
  have hterm :
      (∏ e : X.edgeSet,
        Sym2.lift
          ⟨fun u v ↦ ((φ u : ℚ) - (φ v : ℚ)) / ((u : ℚ) - (v : ℚ)),
            fun _ _ ↦ (neg_div_neg_eq _ _).symm.trans
              (congrArg₂ (· / ·) (neg_sub _ _) (neg_sub _ _))⟩ e.1) =
        ∏ e : X.edgeSet,
          (((if IsInversion φ.toEquiv e.1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℚ) *
            (finAbsDiff (e.1.map ⇑φ.toEquiv) / finAbsDiff e.1) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := X.ne_of_adj ((X.mem_edgeSet).mp he)
      simpa [Sym2.map_mk] using ratio_eq_invSign_mul_absDiff φ hne
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have habs :
      (∏ e : X.edgeSet, finAbsDiff (e.1.map ⇑φ.toEquiv)) = ∏ e : X.edgeSet, finAbsDiff e.1 :=
    Fintype.prod_equiv (graphEdgeSetEquiv X φ.toEquiv (perm_smul_eq_self_of_iso φ))
      (fun e ↦ finAbsDiff (e.1.map ⇑φ.toEquiv)) (fun e ↦ finAbsDiff e.1) fun _ ↦ by simp
  have hne0 : (∏ e : X.edgeSet, finAbsDiff e.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ ↦ finAbsDiff_ne_zero e
  rw [habs, div_self hne0, mul_one]
  have hsign :
      (∏ e : X.edgeSet,
        (((if IsInversion φ.toEquiv e.1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℚ)) =
        (((∏ e : X.edgeSet,
          if IsInversion φ.toEquiv e.1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [hsign]
  have hprod :
      (∏ e : X.edgeSet, if IsInversion φ.toEquiv e.1 then (-1 : ℤˣ) else 1) =
        autSignHom X φ := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : #{e : X.edgeSet | IsInversion φ.toEquiv e.1} = inversionEdgeCount X φ.toEquiv := by
      rw [inversionEdgeCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, inversionEdgeCount_eq_reversedEdgeCount_ofLinearOrder (l := inferInstance),
      ← reversedEdgeCount_ofLinearOrder_inf inferInstance (perm_smul_eq_self_of_iso φ),
      ← autSignHom_apply_of_isOrientationOf (isOrientationOf_ofLinearOrder_inf inferInstance X) φ]
  rw [hprod]

/-- The rational edge-sign product `finAutSignRatio X φ` always takes values in `{1, -1}`. -/
theorem finAutSignRatio_mem {n : ℕ} (X : SimpleGraph (Fin n)) (φ : X ≃g X) :
    finAutSignRatio X φ = 1 ∨ finAutSignRatio X φ = -1 := by
  rw [← coe_autSignHom_eq_finAutSignRatio]
  rcases Int.units_eq_one_or (autSignHom X φ) with h | h <;> simp [h]

/-- The identity automorphism has rational edge-sign product `1`. -/
@[scoped simp]
theorem finAutSignRatio_one {n : ℕ} (X : SimpleGraph (Fin n)) :
    finAutSignRatio X 1 = 1 := by
  rw [← coe_autSignHom_eq_finAutSignRatio, map_one, Units.val_one, Int.cast_one]

/-- Multiplicativity of the rational edge-sign product `finAutSignRatio`. -/
theorem finAutSignRatio_mul {n : ℕ} (X : SimpleGraph (Fin n)) (φ ψ : X ≃g X) :
    finAutSignRatio X (φ * ψ) = finAutSignRatio X φ * finAutSignRatio X ψ := by
  rw [← coe_autSignHom_eq_finAutSignRatio, ← coe_autSignHom_eq_finAutSignRatio,
    ← coe_autSignHom_eq_finAutSignRatio, map_mul, Units.val_mul, Int.cast_mul]

/-- An automorphism `φ : X ≃g X` on `Fin n` is odd if and only if `finAutSignRatio X φ = -1`. -/
theorem finAutSignRatio_eq_neg_one_iff {n : ℕ} (X : SimpleGraph (Fin n)) (φ : X ≃g X) :
    finAutSignRatio X φ = -1 ↔ IsOddAut X φ := by
  rw [← coe_autSignHom_eq_finAutSignRatio, ← autSignHom_eq_neg_one_iff]
  constructor
  · intro h
    have hZ : ((autSignHom X φ : ℤ)) = -1 := Int.cast_injective (by simpa using h)
    exact Units.ext (by simpa using hZ)
  · intro h
    simp [h]

end EdgeSignHomomorphism

/-! ### 2. Half-Odd-Automorphism Dichotomy -/

section HalfOdd

variable {V : Type*}

private lemma isOddAut_mul_left_iff [Finite V] {X : SimpleGraph V} {φ₀ : X ≃g X}
    (hφ₀ : IsOddAut X φ₀) (φ : X ≃g X) :
    IsOddAut X (φ₀ * φ) ↔ ¬ IsOddAut X φ := by
  rw [← autSignHom_eq_neg_one_iff, map_mul, (autSignHom_eq_neg_one_iff φ₀).mpr hφ₀,
    ← autSignHom_eq_one_iff]
  rcases Int.units_eq_one_or (autSignHom X φ) with h | h <;> simp [h]

/-- **Half-odd-automorphism dichotomy (`Nat.card` form)**: `X` is an odd graph if and only if
twice the number of odd automorphisms equals `Nat.card (X ≃g X)`. -/
theorem two_mul_ncard_isOddAut_iff_isOddGraph [Finite V] (X : SimpleGraph V) :
    2 * Nat.card {φ : X ≃g X // IsOddAut X φ} = Nat.card (X ≃g X) ↔ IsOddGraph X := by
  classical
  have _ : Finite (X ≃g X) :=
    Finite.of_injective (fun φ : X ≃g X ↦ (φ : V → V)) DFunLike.coe_injective
  rw [isOddGraph_iff]
  constructor
  · intro h
    have hpos : 0 < Nat.card (X ≃g X) := @Nat.card_pos _ ⟨RelIso.refl X.Adj⟩ _
    have hne : Nat.card {φ : X ≃g X // IsOddAut X φ} ≠ 0 := by omega
    obtain ⟨φ, hφ⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne) |>.1
    exact ⟨φ, hφ⟩
  · rintro ⟨φ₀, hφ₀⟩
    have hbij : {φ : X ≃g X // IsOddAut X φ} ≃ {φ : X ≃g X // ¬ IsOddAut X φ} :=
      { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ₀⁻¹ * φ, by
          intro hnot
          have h1 : IsOddAut X (φ₀ * (φ₀⁻¹ * φ)) := by simpa [mul_assoc] using hφ
          exact (isOddAut_mul_left_iff hφ₀ (φ₀⁻¹ * φ)).mp h1 hnot⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ₀ * φ, (isOddAut_mul_left_iff hφ₀ φ).mpr hφ⟩
        left_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (by simp) }
    have hcomp :
        Nat.card (X ≃g X) =
          Nat.card {φ : X ≃g X // IsOddAut X φ} + Nat.card {φ : X ≃g X // ¬ IsOddAut X φ} := by
      rw [← Nat.card_sum]
      exact (Nat.card_congr (Equiv.sumCompl (IsOddAut X))).symm
    rw [hcomp, Nat.card_congr hbij, two_mul]

/-- **Half-odd-automorphism dichotomy (`Fintype.card` form)**: `X` is an odd graph if and only if
twice the number of odd automorphisms equals `Fintype.card (X ≃g X)`. -/
theorem two_mul_card_isOddAut_iff_isOddGraph [Finite V] (X : SimpleGraph V)
    [Fintype (X ≃g X)] [Fintype {φ : X ≃g X // IsOddAut X φ}] :
    2 * Fintype.card {φ : X ≃g X // IsOddAut X φ} = Fintype.card (X ≃g X) ↔ IsOddGraph X := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact two_mul_ncard_isOddAut_iff_isOddGraph X

/-- **Half-odd-automorphism dichotomy (rational form)**: `X` is an odd graph if and only if the
number of odd automorphisms of `X` is half `|Aut(X)|` in `ℚ`. -/
theorem card_isOddAut_eq_half_iff_isOddGraph [Finite V] (X : SimpleGraph V)
    [Fintype (X ≃g X)] [Fintype {φ : X ≃g X // IsOddAut X φ}] :
    (Fintype.card {φ : X ≃g X // IsOddAut X φ} : ℚ) = (Fintype.card (X ≃g X) : ℚ) / 2 ↔
      IsOddGraph X := by
  rw [← two_mul_card_isOddAut_iff_isOddGraph X]
  constructor
  · intro h
    have hq : (2 * Fintype.card {φ : X ≃g X // IsOddAut X φ} : ℚ) =
        (Fintype.card (X ≃g X) : ℚ) := by
      linarith
    exact_mod_cast hq
  · intro h
    have hq : ((2 * Fintype.card {φ : X ≃g X // IsOddAut X φ} : ℕ) : ℚ) =
        (Fintype.card (X ≃g X) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith

/-- Stabilizer bridge for counting odd automorphisms: when `X` is an odd graph, exactly half of
the elements `g` in the `Equiv.Perm V`-stabilizer of `X` satisfy
`IsOddAut X (stabilizerEquivGraphIso X g)`. -/
theorem two_mul_card_stabilizer_oddAut_eq [Finite V] (X : SimpleGraph V)
    [Fintype (MulAction.stabilizer (Equiv.Perm V) X)]
    [Fintype {g : MulAction.stabilizer (Equiv.Perm V) X //
      IsOddAut X (stabilizerEquivGraphIso X g)}]
    (hX : IsOddGraph X) :
    2 * Fintype.card {g : MulAction.stabilizer (Equiv.Perm V) X //
        IsOddAut X (stabilizerEquivGraphIso X g)} =
      Fintype.card (MulAction.stabilizer (Equiv.Perm V) X) := by
  classical
  have _ : Finite (X ≃g X) :=
    Finite.of_injective (fun φ : X ≃g X ↦ (φ : V → V)) DFunLike.coe_injective
  let _ : Fintype (X ≃g X) := Fintype.ofFinite _
  let _ : Fintype {φ : X ≃g X // IsOddAut X φ} := Fintype.ofFinite _
  have heq₁ :
      Fintype.card {g : MulAction.stabilizer (Equiv.Perm V) X //
          IsOddAut X (stabilizerEquivGraphIso X g)} =
        Fintype.card {φ : X ≃g X // IsOddAut X φ} := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun g ↦ ⟨stabilizerEquivGraphIso X g.1, g.2⟩
        invFun := fun φ ↦ ⟨(stabilizerEquivGraphIso X).symm φ.1, by simpa using φ.2⟩
        left_inv := fun g ↦ Subtype.ext (by simp)
        right_inv := fun φ ↦ Subtype.ext (by simp) }
  have heq₂ :
      Fintype.card (MulAction.stabilizer (Equiv.Perm V) X) = Fintype.card (X ≃g X) :=
    Fintype.card_congr (stabilizerEquivGraphIso X).toEquiv
  rw [heq₁, heq₂]
  exact (two_mul_card_isOddAut_iff_isOddGraph X).mpr hX

end HalfOdd

/-! ### 3. Odd and Even Graph Isomorphism Classes -/

section OddAndEvenIsoClasses

variable {V : Type*}

/-- Left permutation action of `Equiv.Perm V` on odd simple graphs on `V`. -/
scoped instance instMulActionPermOddGraph [Finite V] :
    MulAction (Equiv.Perm V) {X : SimpleGraph V // IsOddGraph X} where
  smul g X := ⟨g • X.1, (perm_smul_isOddGraph_iff g X.1).mpr X.2⟩
  one_smul X := Subtype.ext (one_smul (Equiv.Perm V) X.1)
  mul_smul g₁ g₂ X := Subtype.ext (mul_smul g₁ g₂ X.1)

/-- Definitional unfolding of the permutation action on odd graphs. -/
lemma perm_smul_oddGraph_def [Finite V] (g : Equiv.Perm V)
    (X : {X : SimpleGraph V // IsOddGraph X}) :
    g • X = ⟨g • X.1, (perm_smul_isOddGraph_iff g X.1).mpr X.2⟩ := by
  rfl

/-- Coercing `g • X` on odd graphs to `SimpleGraph V` commutes with the action. -/
@[scoped simp]
theorem coe_perm_smul_oddGraph [Finite V] (g : Equiv.Perm V)
    (X : {X : SimpleGraph V // IsOddGraph X}) :
    ((g • X : {X : SimpleGraph V // IsOddGraph X}) : SimpleGraph V) = g • (X : SimpleGraph V) := by
  rfl

/-- Left permutation action of `Equiv.Perm V` on even simple graphs on `V`. -/
scoped instance instMulActionPermEvenGraph [Finite V] :
    MulAction (Equiv.Perm V) {X : SimpleGraph V // IsEvenGraph X} where
  smul g X := ⟨g • X.1, (perm_smul_isEvenGraph_iff g X.1).mpr X.2⟩
  one_smul X := Subtype.ext (one_smul (Equiv.Perm V) X.1)
  mul_smul g₁ g₂ X := Subtype.ext (mul_smul g₁ g₂ X.1)

/-- Definitional unfolding of the permutation action on even graphs. -/
lemma perm_smul_evenGraph_def [Finite V] (g : Equiv.Perm V)
    (X : {X : SimpleGraph V // IsEvenGraph X}) :
    g • X = ⟨g • X.1, (perm_smul_isEvenGraph_iff g X.1).mpr X.2⟩ := by
  rfl

/-- Coercing `g • X` on even graphs to `SimpleGraph V` commutes with the action. -/
@[scoped simp]
theorem coe_perm_smul_evenGraph [Finite V] (g : Equiv.Perm V)
    (X : {X : SimpleGraph V // IsEvenGraph X}) :
    ((g • X : {X : SimpleGraph V // IsEvenGraph X}) : SimpleGraph V) =
      g • (X : SimpleGraph V) := by
  rfl

/-- Isomorphism classes of odd simple graphs on `V`. -/
abbrev OddIsoClass (V : Type*) [Finite V] : Type _ :=
  MulAction.orbitRel.Quotient (Equiv.Perm V) {X : SimpleGraph V // IsOddGraph X}

/-- Noncomputable finiteness of `OddIsoClass V` over a finite vertex type. -/
noncomputable scoped instance instFintypeOddIsoClass [Fintype V] : Fintype (OddIsoClass V) :=
  Fintype.ofFinite _

/-- Isomorphism classes of even simple graphs on `V`. -/
abbrev EvenIsoClass (V : Type*) [Finite V] : Type _ :=
  MulAction.orbitRel.Quotient (Equiv.Perm V) {X : SimpleGraph V // IsEvenGraph X}

/-- Noncomputable finiteness of `EvenIsoClass V` over a finite vertex type. -/
noncomputable scoped instance instFintypeEvenIsoClass [Fintype V] : Fintype (EvenIsoClass V) :=
  Fintype.ofFinite _

/-- Two odd graphs on `V` are isomorphic if and only if they lie in the same `Equiv.Perm V` orbit.
-/
theorem nonempty_iso_iff_oddOrbitRel [Finite V] {X Y : {G : SimpleGraph V // IsOddGraph G}} :
    Nonempty (X.1 ≃g Y.1) ↔
      MulAction.orbitRel (Equiv.Perm V) {G : SimpleGraph V // IsOddGraph G} X Y := by
  rw [nonempty_graphIso_iff_orbitRel]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Subtype.val hg⟩

/-- Two odd graphs represent the same `OddIsoClass V` element if and only if they are isomorphic. -/
theorem oddIsoClass_mk_eq_iff [Finite V] {X Y : {G : SimpleGraph V // IsOddGraph G}} :
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm V) {G : SimpleGraph V // IsOddGraph G}) X :
        OddIsoClass V) = Quotient.mk _ Y ↔ Nonempty (X.1 ≃g Y.1) :=
  Quotient.eq.trans nonempty_iso_iff_oddOrbitRel.symm

/-- Two even graphs on `V` are isomorphic if and only if they lie in the same `Equiv.Perm V`
orbit. -/
theorem nonempty_iso_iff_evenOrbitRel [Finite V] {X Y : {G : SimpleGraph V // IsEvenGraph G}} :
    Nonempty (X.1 ≃g Y.1) ↔
      MulAction.orbitRel (Equiv.Perm V) {G : SimpleGraph V // IsEvenGraph G} X Y := by
  rw [nonempty_graphIso_iff_orbitRel]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Subtype.val hg⟩

/-- Two even graphs represent the same `EvenIsoClass V` element if and only if they are isomorphic.
-/
theorem evenIsoClass_mk_eq_iff [Finite V] {X Y : {G : SimpleGraph V // IsEvenGraph G}} :
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm V) {G : SimpleGraph V // IsEvenGraph G}) X :
        EvenIsoClass V) = Quotient.mk _ Y ↔ Nonempty (X.1 ≃g Y.1) :=
  Quotient.eq.trans nonempty_iso_iff_evenOrbitRel.symm

/-- Partition of graph isomorphism classes into odd and even isomorphism classes:
`GraphIsoClass V ≃ OddIsoClass V ⊕ EvenIsoClass V`. -/
noncomputable def graphIsoClassEquivOddSumEven [Finite V] :
    GraphIsoClass V ≃ OddIsoClass V ⊕ EvenIsoClass V := by
  classical
  refine
    { toFun := Quotient.lift
        (fun X ↦ if h : IsOddGraph X
          then Sum.inl (Quotient.mk _ ⟨X, h⟩)
          else Sum.inr (Quotient.mk _ ⟨X, isEvenGraph_iff.mpr h⟩))
        (fun X Y ⟨g, hg⟩ ↦ ?_)
      invFun := Sum.elim
        (Quotient.lift (fun X ↦ Quotient.mk _ X.1)
          fun X Y ⟨g, hg⟩ ↦ Quotient.sound ⟨g, congrArg Subtype.val hg⟩)
        (Quotient.lift (fun X ↦ Quotient.mk _ X.1)
          fun X Y ⟨g, hg⟩ ↦ Quotient.sound ⟨g, congrArg Subtype.val hg⟩)
      left_inv := ?_
      right_inv := ?_ }
  · change g • Y = X at hg
    have hiff : IsOddGraph X ↔ IsOddGraph Y := hg ▸ perm_smul_isOddGraph_iff g Y
    by_cases hX : IsOddGraph X
    · have hY : IsOddGraph Y := hiff.mp hX
      simp only [hX, hY, ↓reduceDIte]
      congr 1
      exact Quotient.sound ⟨g, Subtype.ext hg⟩
    · have hY : ¬ IsOddGraph Y := mt hiff.mpr hX
      simp only [hX, hY, ↓reduceDIte]
      congr 1
      exact Quotient.sound ⟨g, Subtype.ext hg⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ X =>
      by_cases hX : IsOddGraph X
      · simp [hX]
      · simp [hX]
  · rintro (q | q)
    · induction q using Quotient.inductionOn with
      | _ X => simp [X.2]
    · induction q using Quotient.inductionOn with
      | _ X =>
        have hnot : ¬ IsOddGraph X.1 := isEvenGraph_iff.mp X.2
        simp [hnot]

/-- Evaluating `graphIsoClassEquivOddSumEven` on an odd graph returns the left summand. -/
@[scoped simp]
theorem graphIsoClassEquivOddSumEven_mk_of_isOddGraph [Finite V] {X : SimpleGraph V}
    (hX : IsOddGraph X) :
    graphIsoClassEquivOddSumEven (Quotient.mk _ X) = Sum.inl (Quotient.mk _ ⟨X, hX⟩) := by
  classical
  change (if h : IsOddGraph X
    then Sum.inl (Quotient.mk _ (⟨X, h⟩ : {G : SimpleGraph V // IsOddGraph G}))
    else Sum.inr (Quotient.mk _ (⟨X, isEvenGraph_iff.mpr h⟩ :
      {G : SimpleGraph V // IsEvenGraph G}))) =
      Sum.inl (Quotient.mk _ ⟨X, hX⟩)
  simp [hX]

/-- Evaluating `graphIsoClassEquivOddSumEven` on an even graph returns the right summand. -/
@[scoped simp]
theorem graphIsoClassEquivOddSumEven_mk_of_isEvenGraph [Finite V] {X : SimpleGraph V}
    (hX : IsEvenGraph X) :
    graphIsoClassEquivOddSumEven (Quotient.mk _ X) = Sum.inr (Quotient.mk _ ⟨X, hX⟩) := by
  classical
  change (if h : IsOddGraph X
    then Sum.inl (Quotient.mk _ (⟨X, h⟩ : {G : SimpleGraph V // IsOddGraph G}))
    else Sum.inr (Quotient.mk _ (⟨X, isEvenGraph_iff.mpr h⟩ :
      {G : SimpleGraph V // IsEvenGraph G}))) =
      Sum.inr (Quotient.mk _ ⟨X, hX⟩)
  have hnot : ¬ IsOddGraph X := isEvenGraph_iff.mp hX
  simp [hnot]

/-- Evaluating `graphIsoClassEquivOddSumEven.symm` on an odd graph class forgets the oddness
witness. -/
@[scoped simp]
theorem graphIsoClassEquivOddSumEven_symm_inl [Finite V]
    (X : {G : SimpleGraph V // IsOddGraph G}) :
    (graphIsoClassEquivOddSumEven (V := V)).symm (Sum.inl (Quotient.mk _ X)) =
      Quotient.mk _ X.1 := by
  rfl

/-- Evaluating `graphIsoClassEquivOddSumEven.symm` on an even graph class forgets the evenness
witness. -/
@[scoped simp]
theorem graphIsoClassEquivOddSumEven_symm_inr [Finite V]
    (X : {G : SimpleGraph V // IsEvenGraph G}) :
    (graphIsoClassEquivOddSumEven (V := V)).symm (Sum.inr (Quotient.mk _ X)) =
      Quotient.mk _ X.1 := by
  rfl

/-- Counting identity: `|GraphIsoClass V| = |OddIsoClass V| + |EvenIsoClass V|`. -/
theorem card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass [Fintype V] :
    Fintype.card (GraphIsoClass V) =
      Fintype.card (OddIsoClass V) + Fintype.card (EvenIsoClass V) := by
  rw [Fintype.card_congr (graphIsoClassEquivOddSumEven (V := V)), Fintype.card_sum]

end OddAndEvenIsoClasses

/-! ### 4. Concrete Figure 1 `Fin 4` Witnesses -/

section Witnesses

/-- Concrete `Fin 4` witness: the complete graph `K_4 = ⊤` on `Fin 4` is an odd graph (the
transposition `Equiv.swap 0 1` reverses only the edge `{0, 1}`). -/
theorem isOddGraph_top_fin_four : IsOddGraph (⊤ : SimpleGraph (Fin 4)) := by
  rw [isOddGraph_iff]
  let φ : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)) :=
    ⟨Equiv.swap 0 1, by simp⟩
  refine ⟨φ, (isOddAut_iff_odd_inversionEdgeCount φ).mpr ?_⟩
  let e01 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
  have h01 : IsInversion φ.toEquiv e01.1 := by
    rw [isInversion_mk]
    exact .inl ⟨by decide, by simp [φ]⟩
  have huniq : ∀ u v : Fin 4,
      (u < v ∧ Equiv.swap (0 : Fin 4) 1 v < Equiv.swap (0 : Fin 4) 1 u) ∨
        (v < u ∧ Equiv.swap (0 : Fin 4) 1 u < Equiv.swap (0 : Fin 4) 1 v) →
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    decide
  let S := {e : (⊤ : SimpleGraph (Fin 4)).edgeSet // IsInversion φ.toEquiv e.1}
  let _ : Unique S :=
    { default := ⟨e01, h01⟩
      uniq := fun ⟨⟨e, he⟩, hinv⟩ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          rw [isInversion_mk] at hinv
          rcases huniq u v hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Subtype.ext (Subtype.ext Sym2.eq_swap) }
  rw [inversionEdgeCount_def, Nat.card_unique]
  exact odd_one

/-- The empty graph `⊥` on any finite vertex type is an even graph. -/
theorem isEvenGraph_bot {V : Type*} [Finite V] : IsEvenGraph (⊥ : SimpleGraph V) := by
  rw [isEvenGraph_iff, isOddGraph_iff]
  intro ⟨φ, hφ⟩
  obtain ⟨D, hD⟩ := (⊥ : SimpleGraph V).exists_isOrientationOf
  have hodd := (isOddAut_iff_of_isOrientationOf hD φ).mp hφ
  have hzero : reversedEdgeCount (⊥ : SimpleGraph V) D φ.toEquiv = 0 := by
    rw [reversedEdgeCount_def, Nat.card_eq_zero]
    exact Or.inl ⟨fun ⟨⟨e, he⟩, _⟩ ↦ by simp at he⟩
  rw [hzero] at hodd
  exact Nat.not_odd_zero hodd

/-- Concrete `Fin 4` witness: the empty graph `⊥` on `Fin 4` is an even graph. -/
theorem isEvenGraph_bot_fin_four : IsEvenGraph (⊥ : SimpleGraph (Fin 4)) :=
  isEvenGraph_bot

private lemma cycleGraph_four_quad_prod (a b c d : Fin 4)
    (hab : (SimpleGraph.cycleGraph 4).Adj a b) (hbc : (SimpleGraph.cycleGraph 4).Adj b c)
    (hcd : (SimpleGraph.cycleGraph 4).Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ((a : ℚ) - (b : ℚ)) * ((b : ℚ) - (c : ℚ)) *
      ((c : ℚ) - (d : ℚ)) * ((d : ℚ) - (a : ℚ)) = -3 := by
  have hadj : ∀ x y : Fin 4, (SimpleGraph.cycleGraph 4).Adj x y → y = x + 1 ∨ y = x + 3 := by
    decide
  rcases hadj a b hab with rfl | rfl <;>
    rcases hadj _ c hbc with rfl | rfl <;>
    rcases hadj _ d hcd with rfl | rfl
  · fin_cases a <;> norm_num
  · exfalso; apply hbd; revert a; decide
  · exfalso; apply hac; revert a; decide
  · exfalso; apply hac; revert a; decide
  · exfalso; apply hac; revert a; decide
  · exfalso; apply hac; revert a; decide
  · exfalso; apply hbd; revert a; decide
  · fin_cases a <;> norm_num

/-- Concrete `Fin 4` witness: the 4-cycle `SimpleGraph.cycleGraph 4` is an even graph (every
automorphism has rational edge-sign product `1`). -/
theorem isEvenGraph_cycleGraph_four : IsEvenGraph (SimpleGraph.cycleGraph 4) := by
  rw [isEvenGraph_iff, isOddGraph_iff]
  intro ⟨φ, hφ⟩
  have hneg : finAutSignRatio (SimpleGraph.cycleGraph 4) φ = -1 :=
    (finAutSignRatio_eq_neg_one_iff (SimpleGraph.cycleGraph 4) φ).mpr hφ
  let e01 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s(1, 2), by decide⟩
  let e23 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s(2, 3), by decide⟩
  let e30 : (SimpleGraph.cycleGraph 4).edgeSet := ⟨s(3, 0), by decide⟩
  have hmem : ∀ u v : Fin 4, (SimpleGraph.cycleGraph 4).Adj u v →
      s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s((1 : Fin 4), 2) ∨
        s(u, v) = s((2 : Fin 4), 3) ∨ s(u, v) = s((3 : Fin 4), 0) := by
    intro u v huv
    have hdec : ∀ x y : Fin 4, (SimpleGraph.cycleGraph 4).Adj x y →
        (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
        (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) := by
      decide
    rcases hdec u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inl Sym2.eq_swap
    · exact .inr (.inl rfl)
    · exact .inr (.inl Sym2.eq_swap)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inl Sym2.eq_swap))
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inr (.inr Sym2.eq_swap))
  have huniv :
      (Finset.univ : Finset (SimpleGraph.cycleGraph 4).edgeSet) = {e01, e12, e23, e30} := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      exact hmem u v ((SimpleGraph.cycleGraph 4).mem_edgeSet.mp he)
  have hne01 : e01 ∉ ({e12, e23, e30} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    decide
  have hne12 : e12 ∉ ({e23, e30} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    decide
  have hne23 : e23 ∉ ({e30} : Finset _) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff]
    decide
  have hprod :
      finAutSignRatio (SimpleGraph.cycleGraph 4) φ =
        (((φ 0 : ℚ) - (φ 1 : ℚ)) / ((0 : ℚ) - (1 : ℚ))) *
        (((φ 1 : ℚ) - (φ 2 : ℚ)) / ((1 : ℚ) - (2 : ℚ))) *
        (((φ 2 : ℚ) - (φ 3 : ℚ)) / ((2 : ℚ) - (3 : ℚ))) *
        (((φ 3 : ℚ) - (φ 0 : ℚ)) / ((3 : ℚ) - (0 : ℚ))) := by
    rw [finAutSignRatio_def (SimpleGraph.cycleGraph 4) φ, huniv, Finset.prod_insert hne01,
      Finset.prod_insert hne12, Finset.prod_insert hne23, Finset.prod_singleton]
    simp only [e01, e12, e23, e30, Sym2.lift_mk]
    norm_num
    ring
  have hnum := cycleGraph_four_quad_prod (φ 0) (φ 1) (φ 2) (φ 3)
    (φ.map_rel_iff.mpr (by decide)) (φ.map_rel_iff.mpr (by decide))
    (φ.map_rel_iff.mpr (by decide)) (φ.injective.ne (by decide)) (φ.injective.ne (by decide))
  have hden :
      ((0 : ℚ) - (1 : ℚ)) * ((1 : ℚ) - (2 : ℚ)) *
        ((2 : ℚ) - (3 : ℚ)) * ((3 : ℚ) - (0 : ℚ)) = -3 := by
    norm_num
  have hone : finAutSignRatio (SimpleGraph.cycleGraph 4) φ = 1 := by
    rw [hprod]
    calc
      (((φ 0 : ℚ) - (φ 1 : ℚ)) / ((0 : ℚ) - (1 : ℚ))) *
          (((φ 1 : ℚ) - (φ 2 : ℚ)) / ((1 : ℚ) - (2 : ℚ))) *
          (((φ 2 : ℚ) - (φ 3 : ℚ)) / ((2 : ℚ) - (3 : ℚ))) *
          (((φ 3 : ℚ) - (φ 0 : ℚ)) / ((3 : ℚ) - (0 : ℚ)))
          = (((φ 0 : ℚ) - (φ 1 : ℚ)) * ((φ 1 : ℚ) - (φ 2 : ℚ)) *
              ((φ 2 : ℚ) - (φ 3 : ℚ)) * ((φ 3 : ℚ) - (φ 0 : ℚ))) /
            (((0 : ℚ) - (1 : ℚ)) * ((1 : ℚ) - (2 : ℚ)) *
              ((2 : ℚ) - (3 : ℚ)) * ((3 : ℚ) - (0 : ℚ))) := by ring
      _ = (-3 : ℚ) / (-3 : ℚ) := by rw [hnum, hden]
      _ = 1 := by norm_num
  rw [hone] at hneg
  norm_num at hneg

end Witnesses

end Papers.arxiv_2204_01947
