module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2201_00980.GrassmannianCounterexampleSpace
public import Papers.arxiv_2201_00980.GrassmannianCounterexampleLocal
public import Papers.arxiv_2201_00980.GrassmannianCounterexampleBnb

/-!
# Refutation of Theorem 3.8 (Existence of Discrete Grassmannian Frames in General Banach Spaces)

Assembles the smooth strictly convex 2-dimensional real Banach space `CEPlane`
(`GrassmannianCounterexampleSpace`), the explicit admissible witness and local constant-vector
descent (`GrassmannianCounterexampleLocal`), and the global kernel-verified branch-and-bound
certificate (`GrassmannianCounterexampleBnb`) to disprove Theorem 3.8 (`WELCH.tex:L755-794`) of
`arXiv:2201.00980` at `(d, n) = (2, 3)` over `ℝ`, strictly under standard Lean axioms.

## Main Results
- `exists_unitDiagNonnegASF_cePlane_three`: standing-hypothesis non-vacuity witness showing that
  the admissible set of length-3 unit-norm diagonalizable nonnegative ASFs on `CEPlane` is nonempty
  (with `Module.finrank ℝ CEPlane = 2` and `CompleteSpace CEPlane`).
- `not_exists_discreteGrassmannianFrame_banach_dim_two_three`: refutation showing `CEPlane` admits
  no discrete Grassmannian frame of length `n = 3`.
- `not_forall_exists_discreteGrassmannianFrame_banach`: universal refutation of Theorem 3.8 over
  all finite-dimensional real Banach spaces and frame lengths `n ≥ d` with `1 < n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_00980

/-- Standing-hypothesis non-vacuity witness for the Theorem 3.8 counterexample: `CEPlane` is a
2-dimensional complete real Banach space whose admissible locus `IsUnitDiagNonnegASF` of length
`n = 3` is nonempty, witnessed by `ceUWit` with frame correlation strictly below `ceMCap`. -/
theorem exists_unitDiagNonnegASF_cePlane_three :
    Module.finrank ℝ CEPlane = 2 ∧
      ∃ (f : Fin 3 → StrongDual ℝ CEPlane) (τ : Fin 3 → CEPlane),
        IsUnitDiagNonnegASF f τ ∧
          discreteFrameCorrelation (by decide : 1 < 3) f τ < ceMCap := by
  refine ⟨finrank_cePlane, ?_⟩
  let φ : Fin 3 → ℝ := fun i ↦ ceHalfPhi (![false, true, true] i) (ceUWit i)
  obtain ⟨hpos, hlt, hcorr⟩ := ceUWit_admissible_and_lt_mCap
  refine ⟨fun j ↦ ceDual (φ j), fun j ↦ ceVec (φ j),
    isUnitDiagNonnegASF_ceDual_ceVec hpos hlt, ?_⟩
  rw [discreteFrameCorrelation_ceDual_ceVec]
  exact hcorr

/-- **Case-2 Refutation of Theorem 3.8 (`WELCH.tex:L755-794`)**: the smooth strictly convex
2-dimensional real Banach space `CEPlane` (`Module.finrank ℝ CEPlane = 2`, `CompleteSpace CEPlane`)
admits no discrete Grassmannian frame of length `n = 3`, even though its admissible locus
`IsUnitDiagNonnegASF` is nonempty (`exists_unitDiagNonnegASF_cePlane_three`).

Mathematically, the infimum of `discreteFrameCorrelation` over admissible triples on `CEPlane` is
approached on the defective-Jordan boundary `det S = 9/4` with `S ≠ (3/2) • I`, which fails
diagonalizability (`IsDiagNonnegSpec`). Every admissible triple outside `ceInUBnb` has correlation
strictly above `ceMCap` (while the witness `ceUWit` achieves strictly less than `ceMCap`), and
every admissible triple inside `ceInUBnb` has `S₀₀ > 3/2` (hence `0 < det S < 9/4` strictly) and
admits a strict constant-vector descent direction preserving admissibility. -/
theorem not_exists_discreteGrassmannianFrame_banach_dim_two_three :
    ¬ ∃ (f : Fin 3 → StrongDual ℝ CEPlane) (τ : Fin 3 → CEPlane),
      IsDiscreteGrassmannianFrame (by decide : 1 < 3) f τ := by
  rintro ⟨f, τ, hG⟩
  rw [isDiscreteGrassmannianFrame_iff_forall_le] at hG
  obtain ⟨hadm, hmin⟩ := hG
  obtain ⟨_, gWit, ωWit, hWitAdm, hWitLt⟩ := exists_unitDiagNonnegASF_cePlane_three
  have hM_lt_cap : discreteFrameCorrelation (by decide : 1 < 3) f τ < ceMCap :=
    lt_of_le_of_lt (hmin gWit ωWit hWitAdm) hWitLt
  obtain ⟨h, u, hh, hu, hmono, hdet_pos, hdet_case, hcorr⟩ :=
    exists_half_u_of_isUnitDiagNonnegASF hadm
  let φ : Fin 3 → ℝ := fun i ↦ ceHalfPhi (h i) (u i)
  have hdet_le : ceDetS φ ≤ 9 / 4 := by
    rcases hdet_case with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  by_cases hbnb : ceInUBnb h u
  · have hloc : ceInULoc h u := by
      rw [ceInUBnb_iff] at hbnb
      rw [ceInULoc_iff]
      refine ⟨hbnb.1, fun i ↦ lt_of_le_of_lt (hbnb.2 i) (by norm_num)⟩
    have hS00_gt : (3 / 2 : ℝ) < ∑ j : Fin 3, (ceU (φ j)).1 * (cePsi (φ j)).1 :=
      ceS00_gt_three_halves_of_ceInULoc hloc
    have hdet_lt : ceDetS φ < 9 / 4 := by
      rcases hdet_case with hlt | ⟨_, hS00_eq⟩
      · exact hlt
      · linarith
    obtain ⟨φ', hpos', hlt', hbetter⟩ :=
      exists_strictly_better_of_ceInUBnb hbnb hdet_pos hdet_lt
    have hadm' : IsUnitDiagNonnegASF (fun j ↦ ceDual (φ' j)) (fun j ↦ ceVec (φ' j)) :=
      isUnitDiagNonnegASF_ceDual_ceVec hpos' hlt'
    have hle' := hmin (fun j ↦ ceDual (φ' j)) (fun j ↦ ceVec (φ' j)) hadm'
    rw [hcorr, discreteFrameCorrelation_ceDual_ceVec] at hle'
    exact not_lt_of_ge hle' hbetter
  · have hgt : ceMCap < discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) :=
      bnb_refutes_outside_ceInUBnb hh hu hmono hbnb hdet_pos hdet_le
    rw [← hcorr] at hgt
    exact not_lt_of_gt hgt hM_lt_cap

/-- Universal refutation of Theorem 3.8 (`WELCH.tex:L755-794`): it is false that every
positive-dimensional finite-dimensional real Banach space `X` with nonempty admissible locus
`IsUnitDiagNonnegASF` admits a discrete Grassmannian frame of length `n ≥ Module.finrank ℝ X`
(`1 < n`). -/
theorem not_forall_exists_discreteGrassmannianFrame_banach :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [CompleteSpace X] (n : ℕ) (hn : 1 < n),
      0 < Module.finrank ℝ X → Module.finrank ℝ X ≤ n →
      (∃ (g : Fin n → StrongDual ℝ X) (ω : Fin n → X), IsUnitDiagNonnegASF g ω) →
        ∃ (f : Fin n → StrongDual ℝ X) (τ : Fin n → X),
          IsDiscreteGrassmannianFrame hn f τ := by
  intro hall
  obtain ⟨hdim, gWit, ωWit, hWitAdm, _⟩ := exists_unitDiagNonnegASF_cePlane_three
  have hpos : 0 < Module.finrank ℝ CEPlane := by omega
  have hle : Module.finrank ℝ CEPlane ≤ 3 := by omega
  exact not_exists_discreteGrassmannianFrame_banach_dim_two_three
    (hall CEPlane 3 (by decide : 1 < 3) hpos hle ⟨gWit, ωWit, hWitAdm⟩)

end Papers.arxiv_2201_00980
