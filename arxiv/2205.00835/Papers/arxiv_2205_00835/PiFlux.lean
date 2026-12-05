module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00835.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\pi$-Flux Phase Gauge Variable Change and Hamiltonian Transformation

This module formalizes the $\pi$-flux gauge variable change $A \mapsto \tilde{A}$ and the resulting
plaquette flux shift and Hamiltonian identities from Section 3 of Tohru Koma, *$\pi$ Flux Phase and
Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`).
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00835.directedBondEquiv`,
  `Papers.arxiv_2205_00835.sum_nearestNeighborBonds`,
  `Papers.arxiv_2205_00835.two_nsmul_sum_nearestNeighborBonds_one`: bijection between directed
  coordinate steps $(x, i) \in \Lambda \times \{1, \dots, d\}$ and unordered nearest-neighbor bonds
  for $L \ge 2$, together with the $2$-to-$1$ bond multiplicity identity at $L = 1$.
* `Papers.arxiv_2205_00835.piFluxGauge`,
  `Papers.arxiv_2205_00835.exp_I_mul_piFluxGauge_apply_add_unitVec`,
  `Papers.arxiv_2205_00835.exp_two_I_mul_piFluxGauge_of_isNearestNeighbor`: classical $\pi$-flux
  gauge variable change $A_{x,x+e_i} = \frac{\pi}{2} + \pi\theta_i(x) + \tilde{A}_{x,x+e_i}$ for
  $L \ge 2$ and its single-fermion and Cooper-pair phase identities.
* `Papers.arxiv_2205_00835.thetaPhase_sub_add_unitVec_eq_zero_of_lt`,
  `Papers.arxiv_2205_00835.dvd_thetaPhase_sub_add_unitVec_sub_one_of_gt`,
  `Papers.arxiv_2205_00835.plaquetteFlux_piFluxGauge_mod_two_pi`,
  `Papers.arxiv_2205_00835.cos_plaquetteFlux_piFluxGauge`: discrete curl of $\theta_i(x)$ modulo
  $2$ (including across the anti-periodic boundary $x^{(j)} = L$) and plaquette flux shift
  $F_\wp \equiv \tilde{F}_\wp + \pi \pmod{2\pi}$, yielding $\cos F_\wp = -\cos \tilde{F}_\wp$.
* `Papers.arxiv_2205_00835.intHamiltonian_piFluxGauge`,
  `Papers.arxiv_2205_00835.hopHamiltonian_piFluxGauge`,
  `Papers.arxiv_2205_00835.fullHamiltonian_piFluxGauge`: exact operator identities transforming
  $H_{\mathrm{int}}^{(\Lambda)}(A)$, $H_{\mathrm{hop}}^{(\Lambda)}(A)$, and $H^{(\Lambda)}(A)$ into
  $\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$, $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$,
  and $\bar{H}^{(\Lambda)}(\tilde{A})$ for $L \ge 2$.
* `Papers.arxiv_2205_00835.exists_L_eq_one_barHopHamiltonian_ne_hopHamiltonian`: degenerate
  $L = 1, d = 3$ boundary witness showing that every gauge field satisfying the $\pi$-flux phase
  relation at $\tilde{A} = 0$ yields $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(0) =
  2 H_{\mathrm{hop}}^{(\Lambda)}(A) \ne H_{\mathrm{hop}}^{(\Lambda)}(A)$.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 3.

## Formalization Notes

When $L = 1$, the periodic lattice has side length $2L = 2$, so $x + e_i = x - e_i$ and each
unordered nearest-neighbor bond $\{x, x + e_i\}$ is traversed twice in $\sum_{x,i}$; hence the
hopping Hamiltonian rewrite requires $L \ge 2$ (`hL : 2 ≤ L`), as witnessed by
`exists_L_eq_one_barHopHamiltonian_ne_hopHamiltonian`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix
open Complex

/-! ### Nearest-neighbor bond bijection ($L \ge 2$) and $L = 1$ multiplicity -/

private theorem one_ne_zero_zmod {L : ℕ} [NeZero L] : (1 : ZMod (2 * L)) ≠ 0 := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have _ : NeZero (2 * L) := ⟨by omega⟩
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
  omega

private theorem add_unitVec_inj {L d : ℕ} [NeZero L] {x : Site L d} {i j : Fin d}
    (h : x + unitVec L d i = x + unitVec L d j) : i = j := by
  have hu : unitVec L d i = unitVec L d j := add_left_cancel h
  have hi := congrFun hu i
  simp only [unitVec_apply, ↓reduceIte] at hi
  by_contra hne
  rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne] at hi
  exact one_ne_zero_zmod hi

private theorem unitVec_add_unitVec_ne_zero {L d : ℕ} (hL : 2 ≤ L) (i j : Fin d) :
    unitVec L d i + unitVec L d j ≠ 0 := by
  have _ : NeZero (2 * L) := ⟨by omega⟩
  intro h
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply, unitVec_apply, ↓reduceIte] at hi
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at hi
    have h2 : ((2 : ℕ) : ZMod (2 * L)) = 0 := by
      simpa [one_add_one_eq_two] using hi
    have hval := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
    omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hij, add_zero] at hi
    have _ : NeZero L := ⟨by omega⟩
    exact one_ne_zero_zmod hi

private theorem not_eq_add_unitVec_of_eq_add_unitVec {L d : ℕ} (hL : 2 ≤ L) {x y : Site L d}
    {i : Fin d} (hy : y = x + unitVec L d i) :
    ¬ ∃ j : Fin d, x = y + unitVec L d j := by
  rintro ⟨j, hx⟩
  have hsum : x + (unitVec L d i + unitVec L d j) = x + 0 := by
    rw [← add_assoc, ← hy, ← hx, add_zero]
  exact unitVec_add_unitVec_ne_zero hL i j (add_left_cancel hsum)

/-- Bijection between directed lattice steps $(x, i) \in \Lambda \times \{1, \dots, d\}$ and
unordered nearest-neighbor bonds $\{x, y\} \subset \Lambda$ when $L \ge 2$. -/
noncomputable def directedBondEquiv {L d : ℕ} [NeZero L] (hL : 2 ≤ L) :
    Site L d × Fin d ≃ { b // b ∈ nearestNeighborBonds L d } :=
  Equiv.ofBijective
    (fun p ↦ ⟨s(p.1, p.1 + unitVec L d p.2), by
      rw [mem_nearestNeighborBonds_iff, isNearestNeighborBond_mk, isNearestNeighbor_iff]
      exact ⟨p.2, Or.inl rfl⟩⟩)
    ⟨by
      rintro ⟨x, i⟩ ⟨y, j⟩ h
      have hs : (s(x, x + unitVec L d i) : Sym2 (Site L d)) = s(y, y + unitVec L d j) :=
        Subtype.ext_iff.mp h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, hij⟩ | ⟨hxy, hyx⟩
      · exact Prod.ext rfl (add_unitVec_inj hij)
      · exact False.elim
          (not_eq_add_unitVec_of_eq_add_unitVec hL hyx.symm ⟨j, hxy⟩),
     by
      rintro ⟨b, hb⟩
      have hex : ∃ a : Site L d × Fin d, s(a.1, a.1 + unitVec L d a.2) = b := by
        rw [mem_nearestNeighborBonds_iff] at hb
        refine Sym2.ind (fun x y hxy ↦ ?_) b hb
        rw [isNearestNeighborBond_mk, isNearestNeighbor_iff] at hxy
        rcases hxy with ⟨i, rfl | rfl⟩
        · exact ⟨(x, i), rfl⟩
        · exact ⟨(y, i), Sym2.eq_swap⟩
      rcases hex with ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩⟩

@[simp]
theorem directedBondEquiv_coe {L d : ℕ} [NeZero L] (hL : 2 ≤ L) (p : Site L d × Fin d) :
    (directedBondEquiv hL p : Sym2 (Site L d)) = s(p.1, p.1 + unitVec L d p.2) := by
  rfl

/-- Reindexing of a sum over unordered nearest-neighbor bonds to a sum over sites and positive
coordinate directions when $L \ge 2$. -/
theorem sum_nearestNeighborBonds {L d : ℕ} [NeZero L] (hL : 2 ≤ L) {M : Type*}
    [AddCommMonoid M] (f : Sym2 (Site L d) → M) :
    ∑ b ∈ nearestNeighborBonds L d, f b =
      ∑ x : Site L d, ∑ i : Fin d, f s(x, x + unitVec L d i) := by
  have _ : NeZero (2 * L) := ⟨by omega⟩
  rw [← Finset.sum_coe_sort (nearestNeighborBonds L d),
    ← (directedBondEquiv hL).sum_comp (fun b ↦ f b.1)]
  simp only [directedBondEquiv_coe]
  exact Fintype.sum_prod_type (fun p ↦ f s(p.1, p.1 + unitVec L d p.2))

private theorem site_one_add_unitVec_add_unitVec {d : ℕ} (x : Site 1 d) (i : Fin d) :
    x + unitVec 1 d i + unitVec 1 d i = x := by
  ext j
  simp only [Pi.add_apply, unitVec_apply]
  split_ifs with h
  · have h2 : (1 : ZMod (2 * 1)) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  · simp

/-- At $L = 1$, every unordered nearest-neighbor bond $\{x, x + e_i\}$ is hit by exactly the two
directed pairs $(x, i)$ and $(x + e_i, i)$, so summing over $(x, i)$ double-counts the bond sum. -/
theorem two_nsmul_sum_nearestNeighborBonds_one (d : ℕ) {M : Type*} [AddCommMonoid M]
    (f : Sym2 (Site 1 d) → M) :
    2 • ∑ b ∈ nearestNeighborBonds 1 d, f b =
      ∑ x : Site 1 d, ∑ i : Fin d, f s(x, x + unitVec 1 d i) := by
  let φ : Site 1 d × Fin d → Sym2 (Site 1 d) := fun p ↦ s(p.1, p.1 + unitVec 1 d p.2)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Site 1 d × Fin d)),
      φ p ∈ nearestNeighborBonds 1 d := by
    intro p _
    rw [mem_nearestNeighborBonds_iff, isNearestNeighborBond_mk, isNearestNeighbor_iff]
    exact ⟨p.2, Or.inl rfl⟩
  rw [← Fintype.sum_prod_type (fun p : Site 1 d × Fin d ↦ f (φ p)),
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hconst : ∑ p ∈ Finset.univ.filter (fun p ↦ φ p = b), f (φ p) =
      (Finset.univ.filter (fun p ↦ φ p = b)).card • f b := by
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const]
  rw [hconst]
  have hcard_b : (Finset.univ.filter (fun p ↦ φ p = b)).card = 2 := by
    rw [mem_nearestNeighborBonds_iff] at hb
    refine Sym2.ind (fun x y hxy ↦ ?_) b hb
    rw [isNearestNeighborBond_mk, isNearestNeighbor_iff] at hxy
    have hpair : ∀ (u : Site 1 d) (i : Fin d),
        Finset.univ.filter (fun p : Site 1 d × Fin d ↦ φ p = s(u, u + unitVec 1 d i)) =
          {(u, i), (u + unitVec 1 d i, i)} := by
      intro u i
      ext ⟨z, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, φ, Sym2.eq_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
        · exact Or.inl ⟨rfl, add_unitVec_inj (L := 1) hj⟩
        · refine Or.inr ⟨rfl, add_unitVec_inj (L := 1) (x := u + unitVec 1 d i) ?_⟩
          rw [hj, site_one_add_unitVec_add_unitVec]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, site_one_add_unitVec_add_unitVec u j⟩
    have hcard : ∀ (u : Site 1 d) (i : Fin d),
        ({(u, i), (u + unitVec 1 d i, i)} : Finset (Site 1 d × Fin d)).card = 2 := by
      intro u i
      refine Finset.card_pair ?_
      intro heq
      have hu : u = u + unitVec 1 d i := congrArg Prod.fst heq
      have hnn : IsNearestNeighbor u (u + unitVec 1 d i) :=
        (isNearestNeighbor_iff _ _).mpr ⟨i, Or.inl rfl⟩
      exact hnn.ne hu
    rcases hxy with ⟨i, rfl | rfl⟩
    · rw [hpair x i, hcard x i]
    · rw [Sym2.eq_swap, hpair y i, hcard y i]
  rw [hcard_b]

/-! ### $\pi$-flux gauge variable change ($L \ge 2$) -/

private noncomputable def piFluxToFun {L d : ℕ} (tildeA : GaugeField L d)
    (x y : Site L d) : ℝ := by
  classical
  exact
    if hpos : ∃ i : Fin d, y = x + unitVec L d i then
      Real.pi / 2 + Real.pi * (thetaPhase L d hpos.choose x : ℝ) + tildeA x y
    else if hneg : ∃ i : Fin d, x = y + unitVec L d i then
      -(Real.pi / 2) - Real.pi * (thetaPhase L d hneg.choose y : ℝ) + tildeA x y
    else
      0

private theorem piFluxToFun_add_unitVec {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x : Site L d) (i : Fin d) :
    piFluxToFun tildeA x (x + unitVec L d i) =
      Real.pi / 2 + Real.pi * (thetaPhase L d i x : ℝ) + tildeA x (x + unitVec L d i) := by
  have _ : NeZero L := ⟨by omega⟩
  unfold piFluxToFun
  split_ifs with hpos hneg
  · have hi : hpos.choose = i := (add_unitVec_inj hpos.choose_spec).symm
    rw [hi]
  · exact False.elim (hpos ⟨i, rfl⟩)
  · exact False.elim (hpos ⟨i, rfl⟩)

private theorem piFluxToFun_add_unitVec_left {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x : Site L d) (i : Fin d) :
    piFluxToFun tildeA (x + unitVec L d i) x =
      -(Real.pi / 2) - Real.pi * (thetaPhase L d i x : ℝ) + tildeA (x + unitVec L d i) x := by
  have _ : NeZero L := ⟨by omega⟩
  unfold piFluxToFun
  split_ifs with hpos hneg
  · exact False.elim (not_eq_add_unitVec_of_eq_add_unitVec hL rfl hpos)
  · have hi : hneg.choose = i := (add_unitVec_inj hneg.choose_spec).symm
    rw [hi]
  · exact False.elim (hneg ⟨i, rfl⟩)

private theorem piFluxToFun_of_not_isNearestNeighbor {L d : ℕ} (tildeA : GaugeField L d)
    {x y : Site L d} (h : ¬ IsNearestNeighbor x y) :
    piFluxToFun tildeA x y = 0 := by
  unfold piFluxToFun
  split_ifs with hpos hneg
  · rcases hpos with ⟨i, hi⟩
    exact False.elim (h ((isNearestNeighbor_iff _ _).mpr ⟨i, Or.inl hi⟩))
  · rcases hneg with ⟨i, hi⟩
    exact False.elim (h ((isNearestNeighbor_iff _ _).mpr ⟨i, Or.inr hi⟩))
  · rfl

private theorem piFluxToFun_swap {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x y : Site L d) :
    piFluxToFun tildeA y x = -piFluxToFun tildeA x y := by
  by_cases hnn : IsNearestNeighbor x y
  · rcases (isNearestNeighbor_iff _ _).mp hnn with ⟨i, rfl | rfl⟩
    · rw [piFluxToFun_add_unitVec hL, piFluxToFun_add_unitVec_left hL,
        tildeA.map_swap x (x + unitVec L d i)]
      ring
    · rw [piFluxToFun_add_unitVec hL, piFluxToFun_add_unitVec_left hL,
        tildeA.map_swap (y + unitVec L d i) y]
      ring
  · have hnn' : ¬ IsNearestNeighbor y x := fun h ↦ hnn h.symm
    rw [piFluxToFun_of_not_isNearestNeighbor tildeA hnn,
      piFluxToFun_of_not_isNearestNeighbor tildeA hnn', neg_zero]

/-- Classical gauge field $A$ obtained from fluctuation gauge field $\tilde{A}$ by shifting every
nearest-neighbor bond phase by the $\pi$-flux background $\frac{\pi}{2} + \pi\theta_i(x)$ when
$L \ge 2$. -/
noncomputable def piFluxGauge {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d) :
    GaugeField L d where
  toFun := piFluxToFun tildeA
  map_swap' := piFluxToFun_swap hL tildeA

@[simp]
theorem piFluxGauge_apply_add_unitVec {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x : Site L d) (i : Fin d) :
    piFluxGauge hL tildeA x (x + unitVec L d i) =
      Real.pi / 2 + Real.pi * (thetaPhase L d i x : ℝ) + tildeA x (x + unitVec L d i) :=
  piFluxToFun_add_unitVec hL tildeA x i

@[simp]
theorem piFluxGauge_apply_add_unitVec_left {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x : Site L d) (i : Fin d) :
    piFluxGauge hL tildeA (x + unitVec L d i) x =
      -(Real.pi / 2) - Real.pi * (thetaPhase L d i x : ℝ) + tildeA (x + unitVec L d i) x :=
  piFluxToFun_add_unitVec_left hL tildeA x i

/-- Evaluation of the $\pi$-flux gauge field on the reversed top edge $(x + e_i + e_j, x + e_j)$ of
an elementary plaquette. -/
theorem piFluxGauge_apply_plaquette_top {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x : Site L d) (i j : Fin d) :
    piFluxGauge hL tildeA (x + unitVec L d i + unitVec L d j) (x + unitVec L d j) =
      -(Real.pi / 2) - Real.pi * (thetaPhase L d i (x + unitVec L d j) : ℝ) +
        tildeA (x + unitVec L d i + unitVec L d j) (x + unitVec L d j) := by
  have hcomm : x + unitVec L d i + unitVec L d j = x + unitVec L d j + unitVec L d i :=
    add_right_comm x (unitVec L d i) (unitVec L d j)
  rw [hcomm, piFluxGauge_apply_add_unitVec_left]

/-- Off nearest-neighbor pairs, `piFluxGauge` vanishes. -/
theorem piFluxGauge_apply_of_not_isNearestNeighbor {L d : ℕ} (hL : 2 ≤ L)
    (tildeA : GaugeField L d) {x y : Site L d} (h : ¬ IsNearestNeighbor x y) :
    piFluxGauge hL tildeA x y = 0 :=
  piFluxToFun_of_not_isNearestNeighbor tildeA h

/-- Exponential $\mathrm{U}(1)$ link-variable form
$e^{i A_{x, x+e_i}} = i (-1)^{\theta_i(x)} e^{i \tilde{A}_{x, x+e_i}}$ of the $\pi$-flux gauge
transformation for $L \ge 2$. -/
theorem exp_I_mul_piFluxGauge_apply_add_unitVec {L d : ℕ} (hL : 2 ≤ L)
    (tildeA : GaugeField L d) (x : Site L d) (i : Fin d) :
    Complex.exp (I * (piFluxGauge hL tildeA x (x + unitVec L d i) : ℂ)) =
      I * (-1 : ℂ) ^ thetaPhase L d i x *
        Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) := by
  rw [piFluxGauge_apply_add_unitVec]
  push_cast
  have hsplit :
      I * (Real.pi / 2 + Real.pi * (thetaPhase L d i x : ℂ) +
          (tildeA x (x + unitVec L d i) : ℂ)) =
        (Real.pi / 2 : ℂ) * I + (thetaPhase L d i x : ℂ) * ((Real.pi : ℂ) * I) +
          I * (tildeA x (x + unitVec L d i) : ℂ) := by
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Conjugate exponential $\mathrm{U}(1)$ link-variable identity
$e^{-i A_{x, x+e_i}} = -i (-1)^{\theta_i(x)} e^{-i \tilde{A}_{x, x+e_i}}$ for $L \ge 2$. -/
theorem exp_neg_I_mul_piFluxGauge_apply_add_unitVec {L d : ℕ} (hL : 2 ≤ L)
    (tildeA : GaugeField L d) (x : Site L d) (i : Fin d) :
    Complex.exp (-I * (piFluxGauge hL tildeA x (x + unitVec L d i) : ℂ)) =
      -I * (-1 : ℂ) ^ thetaPhase L d i x *
        Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) := by
  have hneg : -I * (piFluxGauge hL tildeA x (x + unitVec L d i) : ℂ) =
      -(I * (piFluxGauge hL tildeA x (x + unitVec L d i) : ℂ)) := by ring
  have hneg' : -I * (tildeA x (x + unitVec L d i) : ℂ) =
      -(I * (tildeA x (x + unitVec L d i) : ℂ)) := by ring
  have hθ : ((-1 : ℂ) ^ thetaPhase L d i x)⁻¹ = (-1 : ℂ) ^ thetaPhase L d i x := by
    rw [← inv_zpow, inv_neg, inv_one]
  rw [hneg, hneg', Complex.exp_neg, Complex.exp_neg, exp_I_mul_piFluxGauge_apply_add_unitVec,
    mul_inv, mul_inv, inv_I, hθ]

/-- Squared Cooper-pair phase identity $e^{2i A_{x,y}} = -e^{2i \tilde{A}_{x,y}}$ on every
nearest-neighbor bond when $L \ge 2$. -/
theorem exp_two_I_mul_piFluxGauge_of_isNearestNeighbor {L d : ℕ} (hL : 2 ≤ L)
    (tildeA : GaugeField L d) {x y : Site L d} (h : IsNearestNeighbor x y) :
    Complex.exp (2 * I * (piFluxGauge hL tildeA x y : ℂ)) =
      -Complex.exp (2 * I * (tildeA x y : ℂ)) := by
  have hsq : ∀ z : Site L d, ∀ i : Fin d,
      Complex.exp (2 * I * (piFluxGauge hL tildeA z (z + unitVec L d i) : ℂ)) =
        -Complex.exp (2 * I * (tildeA z (z + unitVec L d i) : ℂ)) := by
    intro z i
    have h2 : 2 * I * (piFluxGauge hL tildeA z (z + unitVec L d i) : ℂ) =
        I * (piFluxGauge hL tildeA z (z + unitVec L d i) : ℂ) +
          I * (piFluxGauge hL tildeA z (z + unitVec L d i) : ℂ) := by ring
    have h2' : 2 * I * (tildeA z (z + unitVec L d i) : ℂ) =
        I * (tildeA z (z + unitVec L d i) : ℂ) +
          I * (tildeA z (z + unitVec L d i) : ℂ) := by ring
    have hθ : (-1 : ℂ) ^ thetaPhase L d i z * (-1 : ℂ) ^ thetaPhase L d i z = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    rw [h2, h2', Complex.exp_add, Complex.exp_add, exp_I_mul_piFluxGauge_apply_add_unitVec]
    calc
      (I * (-1 : ℂ) ^ thetaPhase L d i z *
            Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ))) *
          (I * (-1 : ℂ) ^ thetaPhase L d i z *
            Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ))) =
          (I * I) * ((-1 : ℂ) ^ thetaPhase L d i z * (-1 : ℂ) ^ thetaPhase L d i z) *
            (Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ)) *
              Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ))) := by ring
      _ = -Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ)) *
            Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ)) := by
          rw [I_mul_I, hθ]; ring
      _ = -(Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ)) *
            Complex.exp (I * (tildeA z (z + unitVec L d i) : ℂ))) := by ring
  rcases (isNearestNeighbor_iff _ _).mp h with ⟨i, rfl | rfl⟩
  · exact hsq x i
  · rw [(piFluxGauge hL tildeA).map_swap y (y + unitVec L d i),
      tildeA.map_swap y (y + unitVec L d i)]
    push_cast
    have hn1 : 2 * I * -(piFluxGauge hL tildeA y (y + unitVec L d i) : ℂ) =
        -(2 * I * (piFluxGauge hL tildeA y (y + unitVec L d i) : ℂ)) := by ring
    have hn2 : 2 * I * -(tildeA y (y + unitVec L d i) : ℂ) =
        -(2 * I * (tildeA y (y + unitVec L d i) : ℂ)) := by ring
    rw [hn1, hn2, Complex.exp_neg, Complex.exp_neg, hsq y i, inv_neg]

/-- Conjugate squared Cooper-pair phase identity $e^{-2i A_{x,y}} = -e^{-2i \tilde{A}_{x,y}}$ on
every nearest-neighbor bond when $L \ge 2$. -/
theorem exp_neg_two_I_mul_piFluxGauge_of_isNearestNeighbor {L d : ℕ} (hL : 2 ≤ L)
    (tildeA : GaugeField L d) {x y : Site L d} (h : IsNearestNeighbor x y) :
    Complex.exp (-2 * I * (piFluxGauge hL tildeA x y : ℂ)) =
      -Complex.exp (-2 * I * (tildeA x y : ℂ)) := by
  have hn1 : -2 * I * (piFluxGauge hL tildeA x y : ℂ) =
      -(2 * I * (piFluxGauge hL tildeA x y : ℂ)) := by ring
  have hn2 : -2 * I * (tildeA x y : ℂ) = -(2 * I * (tildeA x y : ℂ)) := by ring
  rw [hn1, hn2, Complex.exp_neg, Complex.exp_neg,
    exp_two_I_mul_piFluxGauge_of_isNearestNeighbor hL tildeA h, inv_neg]

/-! ### Discrete curl of $\theta_i(x)$ and plaquette flux shift -/

/-- Sum of the two opposite $e_i$-directed edges of an elementary $(i, j)$-plaquette under the
$\pi$-flux gauge transformation. -/
theorem piFluxGauge_opposite_edges_first {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x : Site L d) (i j : Fin d) :
    piFluxGauge hL tildeA x (x + unitVec L d i) +
        piFluxGauge hL tildeA (x + unitVec L d i + unitVec L d j) (x + unitVec L d j) =
      tildeA x (x + unitVec L d i) +
        tildeA (x + unitVec L d i + unitVec L d j) (x + unitVec L d j) +
        Real.pi * ((thetaPhase L d i x - thetaPhase L d i (x + unitVec L d j) : ℤ) : ℝ) := by
  rw [piFluxGauge_apply_add_unitVec, piFluxGauge_apply_plaquette_top]
  push_cast
  ring

/-- Sum of the two opposite $e_j$-directed edges of an elementary $(i, j)$-plaquette under the
$\pi$-flux gauge transformation. -/
theorem piFluxGauge_opposite_edges_second {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (x : Site L d) (i j : Fin d) :
    piFluxGauge hL tildeA (x + unitVec L d i) (x + unitVec L d i + unitVec L d j) +
        piFluxGauge hL tildeA (x + unitVec L d j) x =
      tildeA (x + unitVec L d i) (x + unitVec L d i + unitVec L d j) +
        tildeA (x + unitVec L d j) x +
        Real.pi * ((thetaPhase L d j (x + unitVec L d i) - thetaPhase L d j x : ℤ) : ℝ) := by
  rw [piFluxGauge_apply_add_unitVec, piFluxGauge_apply_add_unitVec_left]
  push_cast
  ring

/-- For $i < j$, shifting $x$ by $e_j$ leaves all coordinates $\le i$ unchanged, so
$\theta_i(x) - \theta_i(x + e_j) = 0$. -/
theorem thetaPhase_sub_add_unitVec_eq_zero_of_lt {L d : ℕ} (x : Site L d)
    {i j : Fin d} (hij : i < j) :
    thetaPhase L d i x - thetaPhase L d i (x + unitVec L d j) = 0 := by
  rw [thetaPhase_def, thetaPhase_def]
  have hsum : ∑ k ∈ Finset.univ.filter (· < i), zmodCoord L ((x + unitVec L d j) k) =
      ∑ k ∈ Finset.univ.filter (· < i), zmodCoord L (x k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := ne_of_lt (lt_trans (Finset.mem_filter.mp hk).2 hij)
    simp [unitVec_apply, hkj]
  have hij_ne : i ≠ j := ne_of_lt hij
  have hi : (x + unitVec L d j) i = x i := by simp [unitVec_apply, hij_ne]
  rw [hsum, hi, sub_self]

/-- For $j < i$, shifting $x$ by $e_j$ increments the $j$-th summand of $\theta_i(x)$ modulo $2L$,
so $\theta_i(x) - \theta_i(x + e_j) \equiv 1 \pmod{2}$ (including at the boundary $x^{(j)} = L$). -/
theorem dvd_thetaPhase_sub_add_unitVec_sub_one_of_gt {L d : ℕ} [NeZero L] (x : Site L d)
    {i j : Fin d} (hji : j < i) :
    (2 : ℤ) ∣ (thetaPhase L d i x - thetaPhase L d i (x + unitVec L d j)) - 1 := by
  have hL : 1 ≤ (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : zmodCoord L (1 : ZMod (2 * L)) = 1 := by
    simpa using zmodCoord_intCast_of_mem_Icc L (m := 1) ⟨by linarith, hL⟩
  have hj_mem : j ∈ Finset.univ.filter (· < i) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
  have hij_ne : i ≠ j := ne_of_gt hji
  have hi : (x + unitVec L d j) i = x i := by simp [unitVec_apply, hij_ne]
  have herase :
      ∑ k ∈ (Finset.univ.filter (· < i)).erase j, zmodCoord L ((x + unitVec L d j) k) =
        ∑ k ∈ (Finset.univ.filter (· < i)).erase j, zmodCoord L (x k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp [unitVec_apply, hkj]
  have hdiff :
      thetaPhase L d i x - thetaPhase L d i (x + unitVec L d j) =
        zmodCoord L (x j) - zmodCoord L (x j + 1) := by
    rw [thetaPhase_def, thetaPhase_def, hi,
      ← Finset.add_sum_erase _ _ hj_mem,
      ← Finset.add_sum_erase (Finset.univ.filter (· < i))
        (fun k ↦ zmodCoord L ((x + unitVec L d j) k)) hj_mem,
      herase]
    have hj : (x + unitVec L d j) j = x j + 1 := by simp [unitVec_apply]
    rw [hj]
    ring
  rw [hdiff]
  obtain ⟨k, hk⟩ := dvd_zmodCoord_add_sub L (x j) 1
  rw [h1] at hk
  exact ⟨-k - 1, by linarith⟩

/-- For any distinct axes $i \ne j$, the discrete curl of $\theta$ around the square at $x$ is odd:
$(\theta_i(x) - \theta_i(x + e_j)) + (\theta_j(x + e_i) - \theta_j(x)) \equiv 1 \pmod{2}$. -/
theorem dvd_thetaPhase_curl_sub_one_of_ne {L d : ℕ} [NeZero L] (x : Site L d)
    {i j : Fin d} (hne : i ≠ j) :
    (2 : ℤ) ∣
      (thetaPhase L d i x - thetaPhase L d i (x + unitVec L d j)) +
        (thetaPhase L d j (x + unitVec L d i) - thetaPhase L d j x) - 1 := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [thetaPhase_sub_add_unitVec_eq_zero_of_lt x hij, zero_add]
    obtain ⟨k, hk⟩ := dvd_thetaPhase_sub_add_unitVec_sub_one_of_gt x hij
    exact ⟨-k - 1, by linarith⟩
  · have h0 := thetaPhase_sub_add_unitVec_eq_zero_of_lt x hji
    have h0' : thetaPhase L d j (x + unitVec L d i) - thetaPhase L d j x = 0 := by linarith
    rw [h0', add_zero]
    exact dvd_thetaPhase_sub_add_unitVec_sub_one_of_gt x hji

/-- On every elementary plaquette $\wp$, the discrete curl of $\theta$ is congruent to $1$ modulo
$2$. -/
theorem dvd_thetaPhase_plaquette_curl_sub_one {L d : ℕ} [NeZero L] (p : Plaquette L d) :
    (2 : ℤ) ∣
      (thetaPhase L d p.dir1 p.base - thetaPhase L d p.dir1 (p.base + unitVec L d p.dir2)) +
        (thetaPhase L d p.dir2 (p.base + unitVec L d p.dir1) - thetaPhase L d p.dir2 p.base) -
          1 :=
  dvd_thetaPhase_curl_sub_one_of_ne p.base (ne_of_lt p.lt_dir)

/-- Under the $\pi$-flux gauge variable change ($L \ge 2$), every plaquette field strength shifts by
$\pi$ modulo $2\pi$: $F_\wp = \tilde{F}_\wp + \pi + 2\pi k$ for some $k \in \mathbb{Z}$. -/
theorem plaquetteFlux_piFluxGauge_mod_two_pi {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (p : Plaquette L d) :
    ∃ k : ℤ,
      plaquetteFlux (piFluxGauge hL tildeA) p =
        plaquetteFlux tildeA p + Real.pi + 2 * Real.pi * (k : ℝ) := by
  have _ : NeZero L := ⟨by omega⟩
  obtain ⟨k, hk⟩ := dvd_thetaPhase_plaquette_curl_sub_one p
  refine ⟨k, ?_⟩
  have hcurl :
      ((thetaPhase L d p.dir1 p.base -
            thetaPhase L d p.dir1 (p.base + unitVec L d p.dir2)) +
          (thetaPhase L d p.dir2 (p.base + unitVec L d p.dir1) -
            thetaPhase L d p.dir2 p.base) : ℤ) = 1 + 2 * k := by
    linarith
  have hcurlR :
      (((thetaPhase L d p.dir1 p.base -
            thetaPhase L d p.dir1 (p.base + unitVec L d p.dir2) : ℤ) : ℝ) +
          ((thetaPhase L d p.dir2 (p.base + unitVec L d p.dir1) -
            thetaPhase L d p.dir2 p.base : ℤ) : ℝ)) = 1 + 2 * (k : ℝ) := by
    exact_mod_cast hcurl
  have h1 := piFluxGauge_opposite_edges_first hL tildeA p.base p.dir1 p.dir2
  have h2 := piFluxGauge_opposite_edges_second hL tildeA p.base p.dir1 p.dir2
  rw [plaquetteFlux_def, plaquetteFlux_def]
  calc
    piFluxGauge hL tildeA p.base (p.base + unitVec L d p.dir1) +
        piFluxGauge hL tildeA (p.base + unitVec L d p.dir1)
          (p.base + unitVec L d p.dir1 + unitVec L d p.dir2) +
        piFluxGauge hL tildeA (p.base + unitVec L d p.dir1 + unitVec L d p.dir2)
          (p.base + unitVec L d p.dir2) +
        piFluxGauge hL tildeA (p.base + unitVec L d p.dir2) p.base =
      (piFluxGauge hL tildeA p.base (p.base + unitVec L d p.dir1) +
          piFluxGauge hL tildeA (p.base + unitVec L d p.dir1 + unitVec L d p.dir2)
            (p.base + unitVec L d p.dir2)) +
        (piFluxGauge hL tildeA (p.base + unitVec L d p.dir1)
            (p.base + unitVec L d p.dir1 + unitVec L d p.dir2) +
          piFluxGauge hL tildeA (p.base + unitVec L d p.dir2) p.base) := by ring
    _ = tildeA p.base (p.base + unitVec L d p.dir1) +
          tildeA (p.base + unitVec L d p.dir1)
            (p.base + unitVec L d p.dir1 + unitVec L d p.dir2) +
          tildeA (p.base + unitVec L d p.dir1 + unitVec L d p.dir2)
            (p.base + unitVec L d p.dir2) +
          tildeA (p.base + unitVec L d p.dir2) p.base +
          Real.pi *
            (((thetaPhase L d p.dir1 p.base -
                  thetaPhase L d p.dir1 (p.base + unitVec L d p.dir2) : ℤ) : ℝ) +
              ((thetaPhase L d p.dir2 (p.base + unitVec L d p.dir1) -
                  thetaPhase L d p.dir2 p.base : ℤ) : ℝ)) := by
        rw [h1, h2]; ring
    _ = tildeA p.base (p.base + unitVec L d p.dir1) +
          tildeA (p.base + unitVec L d p.dir1)
            (p.base + unitVec L d p.dir1 + unitVec L d p.dir2) +
          tildeA (p.base + unitVec L d p.dir1 + unitVec L d p.dir2)
            (p.base + unitVec L d p.dir2) +
          tildeA (p.base + unitVec L d p.dir2) p.base +
          Real.pi + 2 * Real.pi * (k : ℝ) := by
        rw [hcurlR]; ring

/-- Cosine sign flip $\cos F_\wp = -\cos \tilde{F}_\wp$ on every elementary plaquette for
$L \ge 2$. -/
theorem cos_plaquetteFlux_piFluxGauge {L d : ℕ} (hL : 2 ≤ L) (tildeA : GaugeField L d)
    (p : Plaquette L d) :
    Real.cos (plaquetteFlux (piFluxGauge hL tildeA) p) =
      -Real.cos (plaquetteFlux tildeA p) := by
  obtain ⟨k, hk⟩ := plaquetteFlux_piFluxGauge_mod_two_pi hL tildeA p
  have harg :
      plaquetteFlux tildeA p + Real.pi + 2 * Real.pi * (k : ℝ) =
        (plaquetteFlux tildeA p + Real.pi) + (k : ℝ) * (2 * Real.pi) := by ring
  rw [hk, harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]

@[simp]
theorem cos_plaquetteFlux_piFluxGauge_zero {L d : ℕ} (hL : 2 ≤ L) (p : Plaquette L d) :
    Real.cos (plaquetteFlux (piFluxGauge hL 0) p) = -1 := by
  rw [cos_plaquetteFlux_piFluxGauge, plaquetteFlux_zero, Real.cos_zero]

/-! ### Hamiltonian transformation identities ($L \ge 2$) and $L = 1$ discrepancy -/

/-- Under the $\pi$-flux gauge variable change ($L \ge 2$), the BCS pairing interaction Hamiltonian
transforms as $H_{\mathrm{int}}^{(\Lambda)}(A) = \bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$. -/
theorem intHamiltonian_piFluxGauge {L d : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ)
    (tildeA : GaugeField L d) :
    intHamiltonian L d g (piFluxGauge hL tildeA) = barIntHamiltonian L d g tildeA := by
  rw [intHamiltonian_def, barIntHamiltonian_def]
  have hsum :
      ∑ b ∈ nearestNeighborBonds L d, intBondOp (piFluxGauge hL tildeA) b =
        -∑ b ∈ nearestNeighborBonds L d, intBondOp tildeA b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [mem_nearestNeighborBonds_iff] at hb
    refine Sym2.ind (fun x y hxy ↦ ?_) b hb
    rw [isNearestNeighborBond_mk] at hxy
    rw [intBondOp_mk, intBondOp_mk,
      exp_two_I_mul_piFluxGauge_of_isNearestNeighbor hL tildeA hxy,
      exp_neg_two_I_mul_piFluxGauge_of_isNearestNeighbor hL tildeA hxy,
      neg_smul, neg_smul, ← neg_add]
  rw [hsum, smul_neg, neg_smul, neg_neg]

private theorem hopBondOp_eq_of_exp_phase {L d : ℕ} [NeZero L] (A tildeA : GaugeField L d)
    (σ : Spin) (x : Site L d) (i : Fin d)
    (hphase :
      Complex.exp (I * (A x (x + unitVec L d i) : ℂ)) =
        I * (-1 : ℂ) ^ thetaPhase L d i x *
          Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ))) :
    hopBondOp A σ s(x, x + unitVec L d i) =
      I •
        (((-1 : ℂ) ^ thetaPhase L d i x) •
          (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
              (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) -
            Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
              (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ))) := by
  have hθ : ((-1 : ℂ) ^ thetaPhase L d i x)⁻¹ = (-1 : ℂ) ^ thetaPhase L d i x := by
    rw [← inv_zpow, inv_neg, inv_one]
  have hphase_neg :
      Complex.exp (-I * (A x (x + unitVec L d i) : ℂ)) =
        -I * (-1 : ℂ) ^ thetaPhase L d i x *
          Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) := by
    have hn1 : -I * (A x (x + unitVec L d i) : ℂ) =
        -(I * (A x (x + unitVec L d i) : ℂ)) := by ring
    have hn2 : -I * (tildeA x (x + unitVec L d i) : ℂ) =
        -(I * (tildeA x (x + unitVec L d i) : ℂ)) := by ring
    rw [hn1, hn2, Complex.exp_neg, Complex.exp_neg, hphase, mul_inv, mul_inv, inv_I, hθ]
  rw [hopBondOp_mk, hphase, hphase_neg, smul_sub, smul_smul, smul_sub, smul_smul, smul_smul,
    smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2 <;> ring

/-- Spin-resolved hopping Hamiltonian transformation for a single spin species $\sigma$ when
$L \ge 2$. -/
theorem hopHamiltonian_spin_piFluxGauge {L d : ℕ} [NeZero L] (hL : 2 ≤ L) (κ : ℝ) (σ : Spin)
    (tildeA : GaugeField L d) :
    (κ : ℂ) • ∑ b ∈ nearestNeighborBonds L d, hopBondOp (piFluxGauge hL tildeA) σ b =
      barHopSpinHamiltonian L d κ σ tildeA := by
  rw [sum_nearestNeighborBonds hL, Finset.sum_comm, Finset.smul_sum, barHopSpinHamiltonian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [barHopSpinStep_def]
  have hstep :
      ∑ x : Site L d, hopBondOp (piFluxGauge hL tildeA) σ s(x, x + unitVec L d i) =
        I • ∑ x : Site L d,
          ((-1 : ℂ) ^ thetaPhase L d i x) •
            (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
                (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) -
              Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
                (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦
      hopBondOp_eq_of_exp_phase (piFluxGauge hL tildeA) tildeA σ x i
        (exp_I_mul_piFluxGauge_apply_add_unitVec hL tildeA x i)
  rw [hstep, smul_smul, mul_comm]

/-- Under the $\pi$-flux gauge variable change ($L \ge 2$), the hopping Hamiltonian transforms as
$H_{\mathrm{hop}}^{(\Lambda)}(A) = \bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$. -/
theorem hopHamiltonian_piFluxGauge {L d : ℕ} [NeZero L] (hL : 2 ≤ L) (κ : ℝ)
    (tildeA : GaugeField L d) :
    hopHamiltonian L d κ (piFluxGauge hL tildeA) = barHopHamiltonian L d κ tildeA := by
  rw [hopHamiltonian_def, Finset.smul_sum, barHopHamiltonian_def]
  exact Finset.sum_congr rfl fun σ _ ↦ hopHamiltonian_spin_piFluxGauge hL κ σ tildeA

/-- Under the $\pi$-flux gauge variable change ($L \ge 2$), the full Hamiltonian transforms as
$H^{(\Lambda)}(A) = \bar{H}^{(\Lambda)}(\tilde{A})$. -/
theorem fullHamiltonian_piFluxGauge {L d : ℕ} [NeZero L] (hL : 2 ≤ L) (κ g K : ℝ)
    (tildeA : GaugeField L d) :
    fullHamiltonian L d κ g K (piFluxGauge hL tildeA) = barFullHamiltonian L d κ g K tildeA := by
  rw [fullHamiltonian_def, barFullHamiltonian_def, hopHamiltonian_piFluxGauge hL,
    intHamiltonian_piFluxGauge hL]
  have hcos :
      (∑ p : Plaquette L d, Real.cos (plaquetteFlux (piFluxGauge hL tildeA) p)) =
        -∑ p : Plaquette L d, Real.cos (plaquetteFlux tildeA p) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ cos_plaquetteFlux_piFluxGauge hL tildeA p
  rw [hcos, mul_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]

/-- At the degenerate lattice size $L = 1$, any gauge fields $A, \tilde{A}$ satisfying the directed
link relation $e^{i A_{x, x+e_i}} = i (-1)^{\theta_i(x)} e^{i \tilde{A}_{x, x+e_i}}$ satisfy
$\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) = 2 H_{\mathrm{hop}}^{(\Lambda)}(A)$ due to double
counting of unordered bonds. -/
theorem barHopHamiltonian_one_eq_two_smul_hopHamiltonian (d : ℕ) (κ : ℝ)
    (A tildeA : GaugeField 1 d)
    (hA : ∀ (x : Site 1 d) (i : Fin d),
      Complex.exp (I * (A x (x + unitVec 1 d i) : ℂ)) =
        I * (-1 : ℂ) ^ thetaPhase 1 d i x *
          Complex.exp (I * (tildeA x (x + unitVec 1 d i) : ℂ))) :
    barHopHamiltonian 1 d κ tildeA = (2 : ℂ) • hopHamiltonian 1 d κ A := by
  rw [hopHamiltonian_def, smul_comm (2 : ℂ) (κ : ℂ), Finset.smul_sum, Finset.smul_sum,
    barHopHamiltonian_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have htwo :
      (2 : ℂ) • ∑ b ∈ nearestNeighborBonds 1 d, hopBondOp A σ b =
        ∑ x : Site 1 d, ∑ i : Fin d, hopBondOp A σ s(x, x + unitVec 1 d i) := by
    have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [h2, Nat.cast_smul_eq_nsmul]
    exact two_nsmul_sum_nearestNeighborBonds_one d (fun b ↦ hopBondOp A σ b)
  rw [htwo, Finset.sum_comm, Finset.smul_sum, barHopSpinHamiltonian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [barHopSpinStep_def]
  have hstep :
      ∑ x : Site 1 d, hopBondOp A σ s(x, x + unitVec 1 d i) =
        I • ∑ x : Site 1 d,
          ((-1 : ℂ) ^ thetaPhase 1 d i x) •
            (Complex.exp (I * (tildeA x (x + unitVec 1 d i) : ℂ)) •
                (createOp 1 d x σ * annihilateOp 1 d (x + unitVec 1 d i) σ) -
              Complex.exp (-I * (tildeA x (x + unitVec 1 d i) : ℂ)) •
                (createOp 1 d (x + unitVec 1 d i) σ * annihilateOp 1 d x σ)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hopBondOp_eq_of_exp_phase A tildeA σ x i (hA x i)
  rw [hstep, smul_smul, mul_comm]

private noncomputable def hopProbeLinear (u v : Site 1 3) :
    FockOp 1 3 →ₗ[ℂ] FockOp 1 3 where
  toFun M :=
    let C := M * createOp 1 3 v .up - createOp 1 3 v .up * M
    annihilateOp 1 3 u .up * C + C * annihilateOp 1 3 u .up
  map_add' M N := by
    dsimp only
    simp only [Matrix.add_mul, Matrix.mul_add, sub_eq_add_neg, neg_add]
    abel
  map_smul' c M := by
    dsimp only
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add]

private theorem hopProbeLinear_createOp_mul_annihilateOp
    (u v x y : Site 1 3) (σ : Spin) :
    hopProbeLinear u v (createOp 1 3 x σ * annihilateOp 1 3 y σ) =
      if x = u ∧ y = v ∧ σ = .up then (1 : FockOp 1 3) else 0 := by
  have hswap :
      createOp 1 3 v .up * (createOp 1 3 x σ * annihilateOp 1 3 y σ) =
        -(createOp 1 3 x σ * (createOp 1 3 v .up * annihilateOp 1 3 y σ)) := by
    rw [← Matrix.mul_assoc, createOp_comm_neg 1 3 v x .up σ, Matrix.neg_mul, Matrix.mul_assoc]
  have hcomm :
      (createOp 1 3 x σ * annihilateOp 1 3 y σ) * createOp 1 3 v .up -
          createOp 1 3 v .up * (createOp 1 3 x σ * annihilateOp 1 3 y σ) =
        if y = v ∧ σ = .up then createOp 1 3 x .up else 0 := by
    rw [Matrix.mul_assoc, hswap, sub_neg_eq_add, ← Matrix.mul_add,
      annihilateOp_mul_createOp_add_swap]
    split_ifs with h
    · rcases h with ⟨_, rfl⟩
      exact Matrix.mul_one _
    · exact Matrix.mul_zero _
  dsimp only [hopProbeLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hcomm]
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨rfl, rfl⟩
    rcases h2 with ⟨rfl, _, _⟩
    have hcar := annihilateOp_mul_createOp_add_swap 1 3 x x .up .up
    simpa using hcar
  · rcases h1 with ⟨rfl, rfl⟩
    have hux : ¬ (u = x ∧ Spin.up = Spin.up) := fun ⟨h, _⟩ ↦ h2 ⟨h.symm, rfl, rfl⟩
    rw [annihilateOp_mul_createOp_add_swap, ite_eq_right_iff.mpr fun h ↦ absurd h hux]
  · rcases h2 with ⟨_, rfl, rfl⟩
    exact False.elim (h1 ⟨rfl, rfl⟩)
  · simp

/-- At $L = 1, d = 3, \kappa = 1$, the $\pi$-flux hopping Hamiltonian $\bar{H}_{\mathrm{hop}}(0)$
is nonzero. -/
theorem barHopHamiltonian_one_three_ne_zero :
    barHopHamiltonian 1 3 1 0 ≠ 0 := by
  intro hzero
  let e0 : Site 1 3 := unitVec 1 3 0
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [e0, unitVec_apply] at h0
  have hprobe := congrArg (hopProbeLinear e0 0) hzero
  rw [map_zero, barHopHamiltonian_def, sum_spin, map_add] at hprobe
  have hdown : hopProbeLinear e0 0 (barHopSpinHamiltonian 1 3 1 .down 0) = 0 := by
    rw [barHopSpinHamiltonian_def, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [barHopSpinStep_def, map_smul, map_sum]
    rw [Finset.sum_eq_zero fun x _ ↦ ?_, smul_zero]
    simp [map_smul, map_sub, hopProbeLinear_createOp_mul_annihilateOp]
  rw [hdown, add_zero, barHopSpinHamiltonian_def, map_sum] at hprobe
  have hi_other : ∀ i : Fin 3, i ≠ 0 →
      hopProbeLinear e0 0 (barHopSpinStep 1 3 1 .up i 0) = 0 := by
    intro i hi
    rw [barHopSpinStep_def, map_smul, map_sum]
    rw [Finset.sum_eq_zero fun x _ ↦ ?_, smul_zero]
    simp only [GaugeField.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      map_smul, map_sub, hopProbeLinear_createOp_mul_annihilateOp, and_true]
    have h1 : ¬ (x = e0 ∧ x + unitVec 1 3 i = 0) := by
      rintro ⟨rfl, hxi⟩
      have h0 := congrFun hxi 0
      simp [e0, unitVec_apply, hi.symm] at h0
    have h2 : ¬ (x + unitVec 1 3 i = e0 ∧ x = 0) := by
      rintro ⟨hxi, rfl⟩
      rw [zero_add] at hxi
      exact hi (add_unitVec_inj (x := (0 : Site 1 3)) (by simpa [e0] using hxi))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_zero, smul_zero]
  rw [Fintype.sum_eq_single (0 : Fin 3) hi_other, barHopSpinStep_def, map_smul, map_sum] at hprobe
  have hemp0 : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by decide
  have hθ0 : thetaPhase 1 3 0 (0 : Site 1 3) = 0 := by
    rw [thetaPhase_def, hemp0, Finset.sum_empty, zero_add]
    have hz : zmodCoord 1 ((0 : Site 1 3) 0) = 0 := by
      rw [Pi.zero_apply, zmodCoord_def]; decide
    rw [hz]; norm_num
  have hθe0 : thetaPhase 1 3 0 e0 = 1 := by
    rw [thetaPhase_def, hemp0, Finset.sum_empty, zero_add]
    have hz : zmodCoord 1 (e0 0) = 1 := by
      simp only [e0, unitVec_apply, ↓reduceIte, zmodCoord_def]; decide
    rw [hz]; norm_num
  have hx_sum :
      ∑ x : Site 1 3,
          hopProbeLinear e0 0
            (((-1 : ℂ) ^ thetaPhase 1 3 0 x) •
              (Complex.exp (I * ((0 : GaugeField 1 3) x (x + e0) : ℂ)) •
                  (createOp 1 3 x .up * annihilateOp 1 3 (x + e0) .up) -
                Complex.exp (-I * ((0 : GaugeField 1 3) x (x + e0) : ℂ)) •
                  (createOp 1 3 (x + e0) .up * annihilateOp 1 3 x .up))) =
        (-2 : ℂ) • (1 : FockOp 1 3) := by
    have hsub : ({0, e0} : Finset (Site 1 3)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair he0_ne.symm]
      have h0e0 : (0 : Site 1 3) + e0 = e0 := zero_add e0
      have he0e0 : e0 + e0 = 0 := by simpa [e0] using site_one_add_unitVec_add_unitVec 0 0
      rw [hθ0, hθe0, zpow_zero, zpow_one, one_smul, neg_one_smul, map_neg, h0e0, he0e0]
      simp only [GaugeField.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
        map_sub, hopProbeLinear_createOp_mul_annihilateOp, he0_ne, he0_ne.symm, false_and,
        and_self, ↓reduceIte, zero_sub, sub_zero]
      rw [neg_smul, two_smul, neg_add]
    · intro x _ hxnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      rcases hxnot with ⟨hx0, hxe0⟩
      simp only [GaugeField.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
        map_smul, map_sub, hopProbeLinear_createOp_mul_annihilateOp, hxe0, hx0, false_and,
        and_false, ↓reduceIte, sub_zero, smul_zero]
  change (I * ((1 : ℝ) : ℂ)) • ∑ x : Site 1 3,
      hopProbeLinear e0 0
        (((-1 : ℂ) ^ thetaPhase 1 3 0 x) •
          (Complex.exp (I * ((0 : GaugeField 1 3) x (x + e0) : ℂ)) •
              (createOp 1 3 x .up * annihilateOp 1 3 (x + e0) .up) -
            Complex.exp (-I * ((0 : GaugeField 1 3) x (x + e0) : ℂ)) •
              (createOp 1 3 (x + e0) .up * annihilateOp 1 3 x .up))) = 0
    at hprobe
  rw [hx_sum, Complex.ofReal_one, mul_one, smul_smul] at hprobe
  have hentry := congrFun (congrFun hprobe ∅) ∅
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul,
    mul_one] at hentry
  exact mul_ne_zero I_ne_zero (by norm_num) hentry

private theorem zmod_two_eq_zero_or_one (z : ZMod (2 * 1)) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have hor : z.val = 0 ∨ z.val = 1 := by omega
  rcases hor with h0 | h1
  · exact Or.inl (ZMod.val_injective _ (h0.trans (by decide)))
  · exact Or.inr (ZMod.val_injective _ (h1.trans (by decide)))

private noncomputable def witnessStepPhase (x : Site 1 3) (i : Fin 3) : ℝ :=
  let s : ℤ := ∑ k ∈ Finset.univ.filter (· < i), zmodCoord 1 (x k)
  if x i = 0 then Real.pi / 2 + Real.pi * (s : ℝ) else -(Real.pi / 2 + Real.pi * (s : ℝ))

private noncomputable def witnessOneThreeToFun (x y : Site 1 3) : ℝ := by
  classical
  exact if h : ∃ i : Fin 3, y = x + unitVec 1 3 i then witnessStepPhase x h.choose else 0

private theorem witnessOneThreeToFun_add_unitVec (x : Site 1 3) (i : Fin 3) :
    witnessOneThreeToFun x (x + unitVec 1 3 i) = witnessStepPhase x i := by
  unfold witnessOneThreeToFun
  split_ifs with hex
  · have hi : hex.choose = i := (add_unitVec_inj hex.choose_spec).symm
    rw [hi]
  · exact False.elim (hex ⟨i, rfl⟩)

private noncomputable def witnessGaugeOneThree : GaugeField 1 3 where
  toFun := witnessOneThreeToFun
  map_swap' x y := by
    by_cases hxy : ∃ i : Fin 3, y = x + unitVec 1 3 i
    · rcases hxy with ⟨i, rfl⟩
      have hlhs :
          witnessOneThreeToFun (x + unitVec 1 3 i) x =
            witnessStepPhase (x + unitVec 1 3 i) i := by
        have hstep2 := witnessOneThreeToFun_add_unitVec (x + unitVec 1 3 i) i
        rwa [site_one_add_unitVec_add_unitVec] at hstep2
      rw [hlhs, witnessOneThreeToFun_add_unitVec x i]
      unfold witnessStepPhase
      have hsum_eq :
          ∑ k ∈ Finset.univ.filter (· < i), zmodCoord 1 ((x + unitVec 1 3 i) k) =
            ∑ k ∈ Finset.univ.filter (· < i), zmodCoord 1 (x k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := ne_of_lt (Finset.mem_filter.mp hk).2
        simp [unitVec_apply, hki]
      rw [hsum_eq]
      have hstep : (x + unitVec 1 3 i) i = x i + 1 := by simp [unitVec_apply]
      rw [hstep]
      rcases zmod_two_eq_zero_or_one (x i) with h0 | h1
      · have h01 : ((0 : ZMod (2 * 1)) + 1) ≠ 0 := by decide
        rw [h0]
        simp only [↓reduceIte, h01]
      · have h11 : ((1 : ZMod (2 * 1)) + 1) = 0 := by decide
        have h10 : (1 : ZMod (2 * 1)) ≠ 0 := by decide
        rw [h1, h11]
        simp only [↓reduceIte, h10, neg_neg]
    · have hyx : ¬ ∃ j : Fin 3, x = y + unitVec 1 3 j := by
        rintro ⟨j, rfl⟩
        exact hxy ⟨j, (site_one_add_unitVec_add_unitVec y j).symm⟩
      have hlhs : witnessOneThreeToFun y x = 0 := by
        unfold witnessOneThreeToFun
        split_ifs
        rfl
      have hrhs : witnessOneThreeToFun x y = 0 := by
        unfold witnessOneThreeToFun
        split_ifs
        rfl
      rw [hlhs, hrhs, neg_zero]

private theorem exp_I_mul_witnessGaugeOneThree (x : Site 1 3) (i : Fin 3) :
    Complex.exp (I * (witnessGaugeOneThree x (x + unitVec 1 3 i) : ℂ)) =
      I * (-1 : ℂ) ^ thetaPhase 1 3 i x := by
  change Complex.exp (I * (witnessOneThreeToFun x (x + unitVec 1 3 i) : ℂ)) =
    I * (-1 : ℂ) ^ thetaPhase 1 3 i x
  rw [witnessOneThreeToFun_add_unitVec, witnessStepPhase, thetaPhase_def]
  set s : ℤ := ∑ k ∈ Finset.univ.filter (· < i), zmodCoord 1 (x k)
  rcases zmod_two_eq_zero_or_one (x i) with h0 | h1
  · have hz0 : zmodCoord 1 (x i) = 0 := by rw [h0, zmodCoord_def]; decide
    rw [hz0]
    simp only [h0, ↓reduceIte]
    norm_num
    have hsplit : I * (Real.pi / 2 + Real.pi * (s : ℂ)) =
        (Real.pi / 2 : ℂ) * I + (s : ℂ) * ((Real.pi : ℂ) * I) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  · have hz1 : zmodCoord 1 (x i) = 1 := by rw [h1, zmodCoord_def]; decide
    have hne0 : x i ≠ 0 := by rw [h1]; decide
    rw [hz1]
    simp only [hne0, Nat.cast_one, ↓reduceIte]
    have hsplit : I * ((-(Real.pi / 2 + Real.pi * (s : ℝ)) : ℝ) : ℂ) =
        -((Real.pi / 2 : ℂ) * I) + ((-s : ℤ) : ℂ) * ((Real.pi : ℂ) * I) := by
      push_cast; ring
    have hneg_pow : (-1 : ℂ) ^ (-s) = (-1 : ℂ) ^ s := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [hsplit, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, hneg_pow,
      zpow_add₀ (by norm_num), zpow_one]
    ring

/-- At $L = 1, d = 3, \kappa = 1$, there exists a classical gauge field $A$ satisfying the
$\pi$-flux phase relation $e^{i A_{x, x+e_i}} = i (-1)^{\theta_i(x)}$ at $\tilde{A} = 0$, yet every
such gauge field satisfies $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(0) =
2 H_{\mathrm{hop}}^{(\Lambda)}(A) \ne H_{\mathrm{hop}}^{(\Lambda)}(A)$; in particular, no gauge
field satisfying the phase relation makes $H_{\mathrm{hop}}^{(\Lambda)}(A)$ equal to
$\bar{H}_{\mathrm{hop}}^{(\Lambda)}(0)$. -/
theorem exists_L_eq_one_barHopHamiltonian_ne_hopHamiltonian :
    (∃ A : GaugeField 1 3,
      (∀ (x : Site 1 3) (i : Fin 3),
        Complex.exp (I * (A x (x + unitVec 1 3 i) : ℂ)) =
          I * (-1 : ℂ) ^ thetaPhase 1 3 i x) ∧
      barHopHamiltonian 1 3 1 0 = (2 : ℂ) • hopHamiltonian 1 3 1 A ∧
      hopHamiltonian 1 3 1 A ≠ barHopHamiltonian 1 3 1 0) ∧
    ¬ ∃ A : GaugeField 1 3,
      (∀ (x : Site 1 3) (i : Fin 3),
        Complex.exp (I * (A x (x + unitVec 1 3 i) : ℂ)) =
          I * (-1 : ℂ) ^ thetaPhase 1 3 i x) ∧
      hopHamiltonian 1 3 1 A = barHopHamiltonian 1 3 1 0 := by
  have huniv : ∀ A : GaugeField 1 3,
      (∀ (x : Site 1 3) (i : Fin 3),
        Complex.exp (I * (A x (x + unitVec 1 3 i) : ℂ)) =
          I * (-1 : ℂ) ^ thetaPhase 1 3 i x) →
      barHopHamiltonian 1 3 1 0 = (2 : ℂ) • hopHamiltonian 1 3 1 A ∧
        hopHamiltonian 1 3 1 A ≠ barHopHamiltonian 1 3 1 0 := by
    intro A hA
    have h2 : barHopHamiltonian 1 3 1 0 = (2 : ℂ) • hopHamiltonian 1 3 1 A := by
      refine barHopHamiltonian_one_eq_two_smul_hopHamiltonian 3 1 A 0 fun x i ↦ ?_
      simp [hA x i]
    refine ⟨h2, fun heq ↦ barHopHamiltonian_one_three_ne_zero ?_⟩
    have hsub : ((2 : ℂ) - 1) • hopHamiltonian 1 3 1 A = 0 := by
      rw [sub_smul, one_smul, ← h2, heq, sub_self]
    norm_num at hsub
    rw [← heq, hsub]
  refine ⟨⟨witnessGaugeOneThree, exp_I_mul_witnessGaugeOneThree,
    (huniv witnessGaugeOneThree exp_I_mul_witnessGaugeOneThree).1,
    (huniv witnessGaugeOneThree exp_I_mul_witnessGaugeOneThree).2⟩, ?_⟩
  rintro ⟨A, hA, heq⟩
  exact (huniv A hA).2 heq

end Papers.arxiv_2205_00835
