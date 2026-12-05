module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v1), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2206_00339.Integration

/-!
# End-to-End CBM Proliferation Jacobian and Time-Step Bridges

End-to-end center-based model bridges for Section 3.1.3 (`main.tex:827–879`):
1. `(N + 1)`-cell CBM proliferation Jacobian decomposition `A = A₀ + A_p` (`eq:Aprolifeig`).
2. Weyl eigenvalue perturbation for the full CBM proliferation Jacobian (`eq:Aprolifeigest`).
3. Full `N`-cell proliferation force-Jacobian action `A_p *ᵥ F` and max-norm (`eq:AFprolif`).
4. Full `N`-cell extremal eigenvalues of `A_p` in 2D and 3D (`eq:Aprolifeig2`).
5. Isolated proliferating pair force/Jacobian identity, end-to-end time-step restriction bridge
   (`eq:Aprolifrestr`), and a concrete 3D (`2 + 1 = 3`)-cell cubic CBM proliferation witness.

## Main declarations

- `cbmNonProlifBlocks`, `isSymm_cbmJacobian_nonProlifBlocks`, `cbmJacobian_proliferation_decomp`,
  `cbmJacobian_proliferation_weyl`, `prolifMatrix_mulVec_force_eq`,
  `norm_prolifMatrix_mulVec_force`, `prolifMatrix_extremal_eigenvalues_3D`,
  `prolifMatrix_extremal_eigenvalues_2D`, `cbm_isolated_prolif_pair_force_and_jacobian`,
  `cbm_proliferation_timestep_bridge`, `witness_cbm_proliferation_3D_cubic`.

## Source correspondence

- `arXiv:2206.00339v1`: Section 3.1.3 (–,
  `main.tex:827–879`).

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2206_00339

/-! ### 1. Proliferation Jacobian Decomposition and Weyl Perturbation -/

section ProliferationDecomp

/-- Pairwise Jacobian blocks with the proliferating pair `(i₁, i₂)` zeroed out (`A₀`). -/
noncomputable def cbmNonProlifBlocks {d N N₀ : ℕ} (g gp : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d))
    (i₁ i₂ : Fin N) (i : Fin N) (j : Fin (N + N₀)) : Matrix (Fin d) (Fin d) ℝ :=
  if (i = i₁ ∧ j = Fin.castAdd N₀ i₂) ∨ (i = i₂ ∧ j = Fin.castAdd N₀ i₁) then 0
  else cbmAllBlocks g gp x₀ x i j

theorem cbmNonProlifBlocks_def {d N N₀ : ℕ} (g gp : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d))
    (i₁ i₂ : Fin N) (i : Fin N) (j : Fin (N + N₀)) :
    cbmNonProlifBlocks g gp x₀ x i₁ i₂ i j =
      if (i = i₁ ∧ j = Fin.castAdd N₀ i₂) ∨ (i = i₂ ∧ j = Fin.castAdd N₀ i₁) then 0
      else cbmAllBlocks g gp x₀ x i j := by rfl

@[simp, grind =] theorem cbmNonProlifBlocks_apply {d N N₀ : ℕ} (g gp : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d))
    (i₁ i₂ : Fin N) (i : Fin N) (j : Fin (N + N₀)) :
    cbmNonProlifBlocks g gp x₀ x i₁ i₂ i j =
      if (i = i₁ ∧ j = Fin.castAdd N₀ i₂) ∨ (i = i₂ ∧ j = Fin.castAdd N₀ i₁) then 0
      else cbmAllBlocks g gp x₀ x i j := by rfl

/-- Symmetry of the non-proliferating background CBM Jacobian `A₀`. -/
theorem isSymm_cbmJacobian_nonProlifBlocks {d N N₀ : ℕ} (g gp : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d))
    (i₁ i₂ : Fin N) :
    (cbmJacobian (cbmNonProlifBlocks g gp x₀ x i₁ i₂)).IsSymm := by
  refine isSymm_cbmJacobian (fun i j ↦ ?_) (fun i j hij ↦ ?_)
  · rw [cbmNonProlifBlocks_def]; split_ifs
    · exact Matrix.isSymm_zero
    · exact isSymm_subJacobian _ _ _
  · rw [cbmNonProlifBlocks_def, cbmNonProlifBlocks_def]
    have hiff : ((i = i₁ ∧ Fin.castAdd N₀ j = Fin.castAdd N₀ i₂) ∨
          (i = i₂ ∧ Fin.castAdd N₀ j = Fin.castAdd N₀ i₁)) ↔
        ((j = i₁ ∧ Fin.castAdd N₀ i = Fin.castAdd N₀ i₂) ∨
          (j = i₂ ∧ Fin.castAdd N₀ i = Fin.castAdd N₀ i₁)) := by
      simp only [Fin.castAdd_inj]; tauto
    by_cases h : (i = i₁ ∧ Fin.castAdd N₀ j = Fin.castAdd N₀ i₂) ∨
        (i = i₂ ∧ Fin.castAdd N₀ j = Fin.castAdd N₀ i₁)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h')),
        cbmAllBlocks_def, cbmAllBlocks_def, cbmAllCoord_castAdd, cbmAllCoord_castAdd,
        cbmPairSubJacobian_swap]

private lemma sum_cbmAllBlocks_sub_nonProlif {d N N₀ : ℕ} (g gp : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d))
    {i₁ i₂ : Fin N} (a b : Fin N) (hab : a ≠ b) (k l : Fin d)
    (hcond : ∀ j : Fin (N + N₀), j ≠ Fin.castAdd N₀ b →
      cbmNonProlifBlocks g gp x₀ x i₁ i₂ a j = cbmAllBlocks g gp x₀ x a j)
    (hzero : cbmNonProlifBlocks g gp x₀ x i₁ i₂ a (Fin.castAdd N₀ b) = 0) :
    (∑ j : Fin (N + N₀), if j.1 = a.1 then (0 : ℝ) else cbmAllBlocks g gp x₀ x a j k l) =
      (∑ j : Fin (N + N₀), if j.1 = a.1 then (0 : ℝ) else
        cbmNonProlifBlocks g gp x₀ x i₁ i₂ a j k l) +
        cbmAllBlocks g gp x₀ x a (Fin.castAdd N₀ b) k l := by
  let j₀ := Fin.castAdd N₀ b
  have hj₀_ne : j₀.1 ≠ a.1 := by simp [j₀, Fin.ext_iff.not.mp hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase (s := Finset.univ)
      (fun j ↦ if j.1 = a.1 then (0 : ℝ) else cbmNonProlifBlocks g gp x₀ x i₁ i₂ a j k l)
      (Finset.mem_univ j₀),
    ite_eq_right hj₀_ne, ite_eq_right hj₀_ne, hzero]
  have hrest : ∑ j ∈ Finset.univ.erase j₀,
      (if j.1 = a.1 then (0 : ℝ) else cbmAllBlocks g gp x₀ x a j k l) =
      ∑ j ∈ Finset.univ.erase j₀,
      (if j.1 = a.1 then (0 : ℝ) else cbmNonProlifBlocks g gp x₀ x i₁ i₂ a j k l) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hcond j (Finset.mem_erase.mp hj).1]
  rw [hrest]; simp [j₀]; ring

/-- **Proliferation Jacobian decomposition** (`eq:Aprolifeig`): for `i₁ ≠ i₂`, the full CBM
Jacobian decomposes as `A = A₀ + A_p` where `A₀ = cbmJacobian (cbmNonProlifBlocks ...)` and
`A_p = prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀)`. -/
theorem cbmJacobian_proliferation_decomp {d N N₀ : ℕ} (g gp : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d))
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) :
    let n : Fin d → ℝ := fun l ↦ relDir (cellCoord x i₁) (cellCoord x i₂) l
    let r₀ := relDist (cellCoord x i₁) (cellCoord x i₂)
    cbmJacobian (cbmAllBlocks g gp x₀ x) =
      cbmJacobian (cbmNonProlifBlocks g gp x₀ x i₁ i₂) +
        prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀) := by
  intro n r₀
  let A12 := subJacobian n (gp r₀) (g r₀ / r₀)
  have h12 : cbmAllBlocks g gp x₀ x i₁ (Fin.castAdd N₀ i₂) = A12 := by
    simp [cbmAllBlocks_def, cbmPairSubJacobian_def, A12, n, r₀]
  have h21 : cbmAllBlocks g gp x₀ x i₂ (Fin.castAdd N₀ i₁) = A12 := by
    rw [cbmAllBlocks_def, cbmAllCoord_castAdd, cbmPairSubJacobian_swap, cbmPairSubJacobian_def]
  ext ⟨a, k⟩ ⟨b, l⟩
  simp only [Matrix.add_apply, cbmJacobian_apply, prolifMatrix_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    by_cases ha1 : a = i₁
    · subst ha1; rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
      have hsum := sum_cbmAllBlocks_sub_nonProlif g gp x₀ x (i₁ := a) (i₂ := i₂) a i₂ hne k l
        (fun j hj ↦ by simp [hne, hj]) (by simp)
      rw [hsum, h12]; ring
    · by_cases ha2 : a = i₂
      · subst ha2; rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
        have hsum := sum_cbmAllBlocks_sub_nonProlif g gp x₀ x (i₁ := i₁) (i₂ := a) a i₁ hne.symm k l
          (fun j hj ↦ by simp [hne.symm, hj]) (by simp)
        rw [hsum, h21]; ring
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), add_zero]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hB : cbmNonProlifBlocks g gp x₀ x i₁ i₂ a j = cbmAllBlocks g gp x₀ x a j := by
          simp [ha1, ha2]
        rw [hB]
  · have hdiag_ne : ¬((a = i₁ ∧ b = i₁) ∨ (a = i₂ ∧ b = i₂)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl
    rw [ite_eq_right hab, ite_eq_right hab, ite_eq_right hdiag_ne]
    by_cases hp : (a = i₁ ∧ b = i₂) ∨ (a = i₂ ∧ b = i₁)
    · rw [ite_eq_left hp]
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h0 : cbmNonProlifBlocks g gp x₀ x a b a (Fin.castAdd N₀ b) k l = 0 := by simp
        rw [h0, zero_add]; exact congrFun (congrFun h12 k) l
      · have h0 : cbmNonProlifBlocks g gp x₀ x b a a (Fin.castAdd N₀ b) k l = 0 := by simp
        rw [h0, zero_add]; exact congrFun (congrFun h21 k) l
    · rw [ite_eq_right hp, add_zero]
      have hB : cbmNonProlifBlocks g gp x₀ x i₁ i₂ a (Fin.castAdd N₀ b) =
          cbmAllBlocks g gp x₀ x a (Fin.castAdd N₀ b) := by
        simp only [cbmNonProlifBlocks_def, Fin.castAdd_inj]; rw [ite_eq_right hp]
      rw [hB]

/-- **Weyl eigenvalue perturbation for the full CBM proliferation Jacobian** (`eq:Aprolifeigest`):
for `A₀ := cbmJacobian (cbmNonProlifBlocks ...)` and `A_p := prolifMatrix ...`, every ordered
eigenvalue `eigenvalues₀ A k` satisfies
`eigenvalues₀ A_p k + minEigenvalue A₀ ≤ eigenvalues₀ A k` and
`eigenvalues₀ A k ≤ eigenvalues₀ A_p k + maxEigenvalue A₀`. -/
theorem cbmJacobian_proliferation_weyl {d N N₀ : ℕ} [NeZero d] [NeZero N]
    {g gp : ℝ → ℝ} (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (k : Fin (Fintype.card (Fin N × Fin d))) :
    let A := cbmJacobian (cbmAllBlocks g gp x₀ x)
    let A₀ := cbmJacobian (cbmNonProlifBlocks g gp x₀ x i₁ i₂)
    let n : Fin d → ℝ := fun l ↦ relDir (cellCoord x i₁) (cellCoord x i₂) l
    let r₀ := relDist (cellCoord x i₁) (cellCoord x i₂)
    let Aₚ := prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀)
    have hA : A.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_cbmJacobian_of_systemForce g gp x₀ x)
    have hA₀ : A₀.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_cbmJacobian_nonProlifBlocks g gp x₀ x i₁ i₂)
    have hAp : Aₚ.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀))
    hAp.eigenvalues₀ k + hA₀.isSymm.minEigenvalue ≤ hA.eigenvalues₀ k ∧
      hA.eigenvalues₀ k ≤ hAp.eigenvalues₀ k + hA₀.isSymm.maxEigenvalue := by
  intro A A₀ n r₀ Aₚ hA hA₀ hAp
  have : Nonempty (Fin N × Fin d) := ⟨(⟨0, NeZero.pos N⟩, ⟨0, NeZero.pos d⟩)⟩
  have hdecomp : A = A₀ + Aₚ := cbmJacobian_proliferation_decomp g gp x₀ x hne
  have hweyl := weyl_eigenvalue_perturbation hA₀ hAp k
  have heig : hA.eigenvalues₀ k = (hA₀.add hAp).eigenvalues₀ k := by congr 1
  rwa [← heig] at hweyl

end ProliferationDecomp

/-! ### 2. Full `N`-Cell Proliferation Action and Extremal Eigenvalues -/

section ProliferationSpectrumFull

private lemma sum_pair_erase_two {N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (f : Fin N → ℝ)
    (hrest : ∀ j, j ≠ i₁ → j ≠ i₂ → f j = 0) :
    ∑ j : Fin N, f j = f i₁ + f i₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase (Finset.univ.erase i₁) f
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
  have h0 : ∑ j ∈ (Finset.univ.erase i₁).erase i₂, f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      hrest j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  rw [h0, add_zero]

/-- Matrix-vector product `(A_p *ᵥ F)` on an `N`-cell system where `F` has `gr • n` on `i₁`,
`-(gr • n)` on `i₂`, and arbitrary values on spectator cells `j ∉ {i₁, i₂}` (`eq:AFprolif`). -/
theorem prolifMatrix_mulVec_force_eq {d N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    {n : Fin d → ℝ} (hn : dotProduct n n = 1) (gp g_div_r gr : ℝ) (F : Fin N × Fin d → ℝ)
    (hF₁ : ∀ l, F (i₁, l) = gr * n l) (hF₂ : ∀ l, F (i₂, l) = -(gr * n l)) :
    ∀ p : Fin N × Fin d,
      (prolifMatrix i₁ i₂ n gp g_div_r *ᵥ F) p =
        if p.1 = i₁ then (-2 * gp * gr) * n p.2
        else if p.1 = i₂ then (2 * gp * gr) * n p.2
        else 0 := by
  intro ⟨a, k⟩
  let u := prolifBlock n gp g_div_r *ᵥ pairVec (gr • n) (-(gr • n))
  have hu : u = pairVec ((-2 * gp * gr) • n) ((2 * gp * gr) • n) :=
    prolifBlock_mulVec_force hn gp g_div_r gr
  have hmul : (prolifMatrix i₁ i₂ n gp g_div_r *ᵥ F) (a, k) =
      (∑ l : Fin d, prolifMatrix i₁ i₂ n gp g_div_r (a, k) (i₁, l) * F (i₁, l)) +
      (∑ l : Fin d, prolifMatrix i₁ i₂ n gp g_div_r (a, k) (i₂, l) * F (i₂, l)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    exact sum_pair_erase_two hne _ fun j hj₁ hj₂ ↦
      Finset.sum_eq_zero fun l _ ↦ by simp [prolifMatrix_apply, hj₁, hj₂]
  rw [hmul]
  by_cases ha1 : a = i₁
  · subst ha1; rw [ite_eq_left rfl]
    have hcalc : (∑ l : Fin d, prolifMatrix a i₂ n gp g_div_r (a, k) (a, l) * F (a, l)) +
        (∑ l : Fin d, prolifMatrix a i₂ n gp g_div_r (a, k) (i₂, l) * F (i₂, l)) = u (0, k) := by
      simp only [u, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        prolifMatrix_apply, prolifBlock_apply, pairVec_zero, pairVec_one, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul, hne, hne.symm, ↓reduceIte, zero_ne_one, hF₁, hF₂, and_self,
        false_and, or_false, and_false]
    rw [hcalc, hu, pairVec_zero]; simp
  · by_cases ha2 : a = i₂
    · subst ha2; rw [ite_eq_right ha1, ite_eq_left rfl]
      have hcalc : (∑ l : Fin d, prolifMatrix i₁ a n gp g_div_r (a, k) (i₁, l) * F (i₁, l)) +
          (∑ l : Fin d, prolifMatrix i₁ a n gp g_div_r (a, k) (a, l) * F (a, l)) = u (1, k) := by
        simp only [u, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          prolifMatrix_apply, prolifBlock_apply, pairVec_zero, pairVec_one, Pi.smul_apply,
          Pi.neg_apply, smul_eq_mul, hne, hne.symm, ↓reduceIte, one_ne_zero, hF₁, hF₂, and_self,
          false_and, or_false, false_or, and_false]
      rw [hcalc, hu, pairVec_one]; simp
    · rw [ite_eq_right ha1, ite_eq_right ha2]; simp [prolifMatrix_apply, ha1, ha2]

/-- Max-norm `‖prolifMatrix i₁ i₂ n gp g_div_r *ᵥ F‖ = 2 * gp * |gr| * ‖n‖` (`eq:AFprolif`). -/
theorem norm_prolifMatrix_mulVec_force {d N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    {n : Fin d → ℝ} (hn : dotProduct n n = 1) {gp : ℝ} (hgp : 0 ≤ gp) (g_div_r gr : ℝ)
    (F : Fin N × Fin d → ℝ) (hF₁ : ∀ l, F (i₁, l) = gr * n l)
    (hF₂ : ∀ l, F (i₂, l) = -(gr * n l)) :
    ‖prolifMatrix i₁ i₂ n gp g_div_r *ᵥ F‖ = 2 * gp * |gr| * ‖n‖ := by
  have heq := prolifMatrix_mulVec_force_eq hne hn gp g_div_r gr F hF₁ hF₂
  let u := prolifBlock n gp g_div_r *ᵥ pairVec (gr • n) (-(gr • n))
  have hu : u = pairVec ((-2 * gp * gr) • n) ((2 * gp * gr) • n) :=
    prolifBlock_mulVec_force hn gp g_div_r gr
  have hnorm_eq : ‖prolifMatrix i₁ i₂ n gp g_div_r *ᵥ F‖ = ‖u‖ := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun ⟨a, k⟩ ↦ ?_
      rw [heq (a, k)]
      by_cases ha1 : a = i₁
      · rw [ite_eq_left ha1]
        have hle : ‖u (0, k)‖ ≤ ‖u‖ := norm_le_pi_norm u (0, k)
        rwa [show u (0, k) = (-2 * gp * gr) * n k by rw [hu, pairVec_zero]; rfl] at hle
      · by_cases ha2 : a = i₂
        · rw [ite_eq_right ha1, ite_eq_left ha2]
          have hle : ‖u (1, k)‖ ≤ ‖u‖ := norm_le_pi_norm u (1, k)
          rwa [show u (1, k) = (2 * gp * gr) * n k by rw [hu, pairVec_one]; rfl] at hle
        · rw [ite_eq_right ha1, ite_eq_right ha2, norm_zero]; exact norm_nonneg u
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨a, k⟩ ↦ ?_
      fin_cases a
      · have hle := norm_le_pi_norm (prolifMatrix i₁ i₂ n gp g_div_r *ᵥ F) (i₁, k)
        rw [heq (i₁, k), ite_eq_left rfl] at hle
        simpa [hu, pairVec_zero] using hle
      · have hle := norm_le_pi_norm (prolifMatrix i₁ i₂ n gp g_div_r *ᵥ F) (i₂, k)
        rw [heq (i₂, k), ite_eq_right hne.symm, ite_eq_left rfl] at hle
        simpa [hu, pairVec_one] using hle
  rw [hnorm_eq]; exact prolifBlock_force_supNorm hn hgp g_div_r gr

private lemma dotProduct_prolifMatrix_mulVec {d N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (n : Fin d → ℝ) (gp g_div_r : ℝ) (v : Fin N × Fin d → ℝ) :
    dotProduct v (prolifMatrix i₁ i₂ n gp g_div_r *ᵥ v) =
      dotProduct (pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l)))
        (prolifBlock n gp g_div_r *ᵥ pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l))) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  rw [sum_pair_erase_two hne _ fun i hi₁ hi₂ ↦ Finset.sum_eq_zero fun k _ ↦ by
    simp [prolifMatrix_apply, hi₁, hi₂], Fin.sum_univ_two]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · simp only [pairVec_zero]; congr 1
    rw [sum_pair_erase_two hne _ fun j hj₁ hj₂ ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [prolifMatrix_apply, hj₁, hj₂], Fin.sum_univ_two]
    simp [prolifMatrix_apply, prolifBlock_apply, hne, hne.symm]
  · simp only [pairVec_one]; congr 1
    rw [sum_pair_erase_two hne _ fun j hj₁ hj₂ ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [prolifMatrix_apply, hj₁, hj₂], Fin.sum_univ_two]
    simp [prolifMatrix_apply, prolifBlock_apply, hne, hne.symm]

private lemma dotProduct_pairVec_le {d N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (v : Fin N × Fin d → ℝ) :
    dotProduct (pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l)))
        (pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l))) ≤ dotProduct v v := by
  rw [dotProduct_pairVec]; simp only [dotProduct, Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase (Finset.univ.erase i₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
  have hnn : 0 ≤ ∑ x ∈ (Finset.univ.erase i₁).erase i₂, ∑ y : Fin d, v (x, y) * v (x, y) :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_self_nonneg (v (x, y))
  linarith

private def embedPairVec {d N : ℕ} (i₁ i₂ : Fin N) (w : Fin 2 × Fin d → ℝ) :
    Fin N × Fin d → ℝ :=
  fun p ↦ if p.1 = i₁ then w (0, p.2) else if p.1 = i₂ then w (1, p.2) else 0

private lemma dotProduct_embedPairVec {d N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (w : Fin 2 × Fin d → ℝ) :
    dotProduct (embedPairVec i₁ i₂ w) (embedPairVec i₁ i₂ w) = dotProduct w w := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [sum_pair_erase_two hne _ fun j hj₁ hj₂ ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [embedPairVec, hj₁, hj₂], Fin.sum_univ_two]
  simp [embedPairVec, hne.symm]

private lemma prolifMatrix_extremal_of_block {d N : ℕ} [NeZero d] {i₁ i₂ : Fin N}
    (hne : i₁ ≠ i₂) (n : Fin d → ℝ) {gp g_div_r : ℝ} (hgp : 0 < gp) (hgr : g_div_r ≤ 0)
    (hblock : (isSymm_prolifBlock n gp g_div_r).minEigenvalue = -2 * gp ∧
      (isSymm_prolifBlock n gp g_div_r).maxEigenvalue = -2 * g_div_r) :
    have : Nonempty (Fin N × Fin d) := ⟨(i₁, ⟨0, NeZero.pos d⟩)⟩
    (isSymm_prolifMatrix i₁ i₂ n gp g_div_r).minEigenvalue = -2 * gp ∧
      (isSymm_prolifMatrix i₁ i₂ n gp g_div_r).maxEigenvalue = -2 * g_div_r := by
  have : Nonempty (Fin N × Fin d) := ⟨(i₁, ⟨0, NeZero.pos d⟩)⟩
  have : Nonempty (Fin 2 × Fin d) := ⟨(0, ⟨0, NeZero.pos d⟩)⟩
  have hM := isSymm_prolifMatrix i₁ i₂ n gp g_div_r
  have hB := isSymm_prolifBlock n gp g_div_r
  constructor
  · refine le_antisymm ?_ ?_
    · obtain ⟨w, hw1, heig⟩ := hB.exists_unit_eigenvector_minEigenvalue
      let v := embedPairVec i₁ i₂ w
      have hv1 : dotProduct v v = 1 := by rw [dotProduct_embedPairVec hne w, hw1]
      have hpair : pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l)) = w := by
        ext ⟨a, l⟩; fin_cases a
        · simp [v, embedPairVec, pairVec_zero]
        · simp [v, embedPairVec, pairVec_one, hne.symm]
      have hle := hM.minEigenvalue_mul_dotProduct_le v
      rw [hv1, mul_one, dotProduct_prolifMatrix_mulVec hne, hpair, heig, dotProduct_smul,
        smul_eq_mul, hw1, mul_one, hblock.1] at hle
      exact hle
    · refine hM.le_minEigenvalue_of_forall_dotProduct_le fun v ↦ ?_
      let w := pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l))
      have h1 : (-2 * gp) * dotProduct v v ≤ (-2 * gp) * dotProduct w w :=
        mul_le_mul_of_nonpos_left (dotProduct_pairVec_le hne v) (by linarith)
      have h2 : (-2 * gp) * dotProduct w w ≤ dotProduct w (prolifBlock n gp g_div_r *ᵥ w) := by
        rw [← hblock.1]; exact hB.minEigenvalue_mul_dotProduct_le w
      rw [dotProduct_prolifMatrix_mulVec hne]; exact h1.trans h2
  · refine le_antisymm ?_ ?_
    · refine hM.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
      let w := pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l))
      have h1 : dotProduct w (prolifBlock n gp g_div_r *ᵥ w) ≤ (-2 * g_div_r) * dotProduct w w := by
        rw [← hblock.2]; exact hB.dotProduct_mulVec_le_maxEigenvalue_mul w
      have h2 : (-2 * g_div_r) * dotProduct w w ≤ (-2 * g_div_r) * dotProduct v v :=
        mul_le_mul_of_nonneg_left (dotProduct_pairVec_le hne v) (by linarith)
      rw [dotProduct_prolifMatrix_mulVec hne]; exact h1.trans h2
    · obtain ⟨w, hw1, heig⟩ := hB.exists_unit_eigenvector_maxEigenvalue
      let v := embedPairVec i₁ i₂ w
      have hv1 : dotProduct v v = 1 := by rw [dotProduct_embedPairVec hne w, hw1]
      have hpair : pairVec (fun l ↦ v (i₁, l)) (fun l ↦ v (i₂, l)) = w := by
        ext ⟨a, l⟩; fin_cases a
        · simp [v, embedPairVec, pairVec_zero]
        · simp [v, embedPairVec, pairVec_one, hne.symm]
      have hle := hM.dotProduct_mulVec_le_maxEigenvalue_mul v
      rw [hv1, mul_one, dotProduct_prolifMatrix_mulVec hne, hpair, heig, dotProduct_smul,
        smul_eq_mul, hw1, mul_one, hblock.2] at hle
      exact hle

/-- **Full `N`-cell 3D proliferation matrix extremal eigenvalues** (`eq:Aprolifeig2`):
for `i₁ ≠ i₂`, unit direction `n : Fin 3 → ℝ`, `gp > 0`, and `g_div_r ≤ 0`,
`minEigenvalue (prolifMatrix i₁ i₂ n gp g_div_r) = -2 * gp` and
`maxEigenvalue (prolifMatrix i₁ i₂ n gp g_div_r) = -2 * g_div_r`. -/
theorem prolifMatrix_extremal_eigenvalues_3D {N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) {gp g_div_r : ℝ} (hgp : 0 < gp)
    (hgr : g_div_r ≤ 0) :
    have : Nonempty (Fin N × Fin 3) := ⟨(i₁, 0)⟩
    (isSymm_prolifMatrix i₁ i₂ n gp g_div_r).minEigenvalue = -2 * gp ∧
      (isSymm_prolifMatrix i₁ i₂ n gp g_div_r).maxEigenvalue = -2 * g_div_r :=
  prolifMatrix_extremal_of_block hne n hgp hgr (prolifBlock_extremal_eigenvalues_3D hn hgp hgr)

/-- **Full `N`-cell 2D proliferation matrix extremal eigenvalues** (`eq:Aprolifeig2`):
for `i₁ ≠ i₂`, unit direction `n : Fin 2 → ℝ`, `gp > 0`, and `g_div_r ≤ 0`,
`minEigenvalue (prolifMatrix i₁ i₂ n gp g_div_r) = -2 * gp` and
`maxEigenvalue (prolifMatrix i₁ i₂ n gp g_div_r) = -2 * g_div_r`. -/
theorem prolifMatrix_extremal_eigenvalues_2D {N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    {n : Fin 2 → ℝ} (hn : dotProduct n n = 1) {gp g_div_r : ℝ} (hgp : 0 < gp)
    (hgr : g_div_r ≤ 0) :
    have : Nonempty (Fin N × Fin 2) := ⟨(i₁, 0)⟩
    (isSymm_prolifMatrix i₁ i₂ n gp g_div_r).minEigenvalue = -2 * gp ∧
      (isSymm_prolifMatrix i₁ i₂ n gp g_div_r).maxEigenvalue = -2 * g_div_r :=
  prolifMatrix_extremal_of_block hne n hgp hgr (prolifBlock_extremal_eigenvalues_2D hn hgp hgr)

end ProliferationSpectrumFull

/-! ### 3. End-to-End CBM Proliferation Time-Step Bridge and 3D Cubic Witness -/

section ProliferationCBMBridge

/-- **Isolated proliferating pair force and Jacobian identity** (`eq:Aprolif`, `eq:Aprolifeig`):
when all cell pairs other than `(i₁, i₂)` lie beyond the interaction cutoff `rA` (where `g` and
`gp` vanish), `systemForce` on `i₁` and `i₂` equals `± g(r₀) • relDir` and vanishes elsewhere, and
the full CBM Jacobian equals `prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀)`. -/
theorem cbm_isolated_prolif_pair_force_and_jacobian {d N N₀ : ℕ} {g gp : ℝ → ℝ} {rA : ℝ}
    (hg_zero : ∀ r, rA ≤ r → g r = 0) (hgp_zero : ∀ r, rA ≤ r → gp r = 0)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d))
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (hfar_free : ∀ i j : Fin N, i ≠ j → ¬((i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁)) →
      rA ≤ relDist (cellCoord x i) (cellCoord x j))
    (hfar_fixed : ∀ (i : Fin N) (m : Fin N₀), rA ≤ relDist (cellCoord x i) (x₀ m)) :
    let n : Fin d → ℝ := fun l ↦ relDir (cellCoord x i₁) (cellCoord x i₂) l
    let r₀ := relDist (cellCoord x i₁) (cellCoord x i₂)
    (∀ l : Fin d, systemForce g x₀ x (i₁, l) = g r₀ * n l) ∧
    (∀ l : Fin d, systemForce g x₀ x (i₂, l) = -(g r₀ * n l)) ∧
    (∀ i : Fin N, i ≠ i₁ → i ≠ i₂ → ∀ l : Fin d, systemForce g x₀ x (i, l) = 0) ∧
    cbmJacobian (cbmAllBlocks g gp x₀ x) = prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀) := by
  intro n r₀
  have hF_eval : ∀ i : Fin N, cellCoord (systemForce g x₀ x) i =
      ∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord x i) (cellCoord x j) := fun i ↦ by
    rw [cellCoord_systemForce]
    have hfix0 : ∑ m : Fin N₀, pairForce g (cellCoord x i) (x₀ m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [pairForce_def, hg_zero _ (hfar_fixed i m), zero_smul]
    rw [hfix0, add_zero]
  have hF1 : ∀ l : Fin d, systemForce g x₀ x (i₁, l) = g r₀ * n l := fun l ↦ by
    have h1 := hF_eval i₁
    rw [Finset.sum_eq_single i₂ (fun j hj hj2 ↦ by
      have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
      rw [pairForce_def, hg_zero _ (hfar_free i₁ j hj1.symm (by tauto)), zero_smul])
      (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩) hnot)] at h1
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w l) h1
    rw [cellCoord_apply] at hcoord
    rw [hcoord, pairForce_def, PiLp.smul_apply, smul_eq_mul]
  have hF2 : ∀ l : Fin d, systemForce g x₀ x (i₂, l) = -(g r₀ * n l) := fun l ↦ by
    have h2 := hF_eval i₂
    rw [Finset.sum_eq_single i₁ (fun j hj hj1 ↦ by
      have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
      rw [pairForce_def, hg_zero _ (hfar_free i₂ j hj2.symm (by tauto)), zero_smul])
      (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩) hnot)] at h2
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w l) h2
    rw [cellCoord_apply, pairForce_swap] at hcoord
    rw [hcoord, PiLp.neg_apply, pairForce_def, PiLp.smul_apply, smul_eq_mul]
  have hFrest : ∀ i : Fin N, i ≠ i₁ → i ≠ i₂ → ∀ l : Fin d, systemForce g x₀ x (i, l) = 0 := by
    intro i hi1 hi2 l
    have hi := hF_eval i
    have hsum0 : ∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord x i) (cellCoord x j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [pairForce_def, hg_zero _ (hfar_free i j hji (by tauto)), zero_smul]
    rw [hsum0] at hi
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w l) hi
    rw [cellCoord_apply] at hcoord
    exact hcoord
  have hA0 : cbmJacobian (cbmNonProlifBlocks g gp x₀ x i₁ i₂) = 0 := by
    have hblk_zero : ∀ (a : Fin N) (j : Fin (N + N₀)), j.1 ≠ a.1 →
        cbmNonProlifBlocks g gp x₀ x i₁ i₂ a j = 0 := fun a j hja ↦ by
      rw [cbmNonProlifBlocks_def]
      split_ifs with hp
      · rfl
      · rw [cbmAllBlocks_def, cbmPairSubJacobian_def]
        have hdist : rA ≤ relDist (cellCoord x a) (cbmAllCoord x x₀ j) := by
          by_cases hj : j.1 < N
          · let j' : Fin N := ⟨j.1, hj⟩
            have hj_eq : j = Fin.castAdd N₀ j' := Fin.ext rfl
            rw [hj_eq, cbmAllCoord_castAdd]
            have haj : a ≠ j' := fun h ↦ hja (by simp [j', h])
            have hnotp : ¬((a = i₁ ∧ j' = i₂) ∨ (a = i₂ ∧ j' = i₁)) := by
              intro h; apply hp; rw [hj_eq]; simpa [Fin.castAdd_inj] using h
            exact hfar_free a j' haj hnotp
          · let m : Fin N₀ := ⟨j.1 - N, by have := j.isLt; omega⟩
            have hj_eq : j = Fin.natAdd N m := Fin.ext (by simp [m]; omega)
            rw [hj_eq, cbmAllCoord_natAdd]
            exact hfar_fixed a m
        rw [hg_zero _ hdist, hgp_zero _ hdist, zero_div]
        ext k l; simp [subJacobian_apply]
    ext ⟨a, k⟩ ⟨b, l⟩
    rw [cbmJacobian_apply, Matrix.zero_apply]
    by_cases hab : a = b
    · rw [ite_eq_left hab, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hja : j.1 = a.1
      · rw [ite_eq_left hja]
      · rw [ite_eq_right hja, hblk_zero a j hja]; rfl
    · rw [ite_eq_right hab, hblk_zero a (Fin.castAdd N₀ b) (by
        simpa [Fin.val_castAdd] using Fin.ext_iff.not.mp (Ne.symm hab))]
      rfl
  have hJ : cbmJacobian (cbmAllBlocks g gp x₀ x) = prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀) := by
    rw [cbmJacobian_proliferation_decomp g gp x₀ x hne, hA0, zero_add]
  exact ⟨hF1, hF2, hFrest, hJ⟩

/-- **End-to-end 3D CBM proliferation time-step restriction bridge** (`eq:Aprolifrestr`):
for a 3D `N`-cell CBM configuration with an isolated proliferating pair `(i₁, i₂)` at separation
`r₀ > 0` in the repulsive regime (`0 < gp r₀`, `g r₀ < 0`), the full `N`-cell forward Euler
stability and accuracy conditions are equivalent to
`Δt ≤ min (1 / gp r₀) (Real.sqrt (ε / (gp r₀ * |g r₀| * ‖n‖)))`. -/
theorem cbm_proliferation_timestep_bridge {N N₀ : ℕ} {g gp : ℝ → ℝ} {rA ε Δt : ℝ}
    (hg_zero : ∀ r, rA ≤ r → g r = 0) (hgp_zero : ∀ r, rA ≤ r → gp r = 0)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin N × Fin 3))
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (hdist_ne : cellCoord x i₁ ≠ cellCoord x i₂)
    (hfar_free : ∀ i j : Fin N, i ≠ j → ¬((i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁)) →
      rA ≤ relDist (cellCoord x i) (cellCoord x j))
    (hfar_fixed : ∀ (i : Fin N) (m : Fin N₀), rA ≤ relDist (cellCoord x i) (x₀ m))
    (hgp_pos : 0 < gp (relDist (cellCoord x i₁) (cellCoord x i₂)))
    (hgr_neg : g (relDist (cellCoord x i₁) (cellCoord x i₂)) < 0)
    (hε : 0 ≤ ε) (hΔt : 0 ≤ Δt) :
    have : Nonempty (Fin N × Fin 3) := ⟨(i₁, 0)⟩
    let A := cbmJacobian (cbmAllBlocks g gp x₀ x)
    let F : Fin N × Fin 3 → ℝ := fun p ↦ systemForce g x₀ x p
    let n : Fin 3 → ℝ := fun l ↦ relDir (cellCoord x i₁) (cellCoord x i₂) l
    let r₀ := relDist (cellCoord x i₁) (cellCoord x i₂)
    (-2 ≤ Δt * (isSymm_cbmJacobian_of_systemForce g gp x₀ x).minEigenvalue ∧
        (1 / 2 : ℝ) * Δt ^ 2 * ‖A *ᵥ F‖ ≤ ε) ↔
      Δt ≤ min (1 / gp r₀) (Real.sqrt (ε / (gp r₀ * |g r₀| * ‖n‖))) := by
  intro _ A F n r₀
  obtain ⟨hF1, hF2, _, hJ⟩ :=
    cbm_isolated_prolif_pair_force_and_jacobian hg_zero hgp_zero x₀ x hne hfar_free hfar_fixed
  have hn : dotProduct n n = 1 := by
    have hnorm := norm_relDir_of_ne hdist_ne
    have hsq : ‖relDir (cellCoord x i₁) (cellCoord x i₂)‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  have hr0_pos : 0 < r₀ := relDist_pos_of_ne hdist_ne
  have hgr_div : g r₀ / r₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hgr_neg.le hr0_pos.le
  have hmin : (isSymm_cbmJacobian_of_systemForce g gp x₀ x).minEigenvalue = -2 * gp r₀ := by
    have h1 := (prolifMatrix_extremal_eigenvalues_3D hne hn hgp_pos hgr_div).1
    have hsym_eq : (isSymm_cbmJacobian_of_systemForce g gp x₀ x).minEigenvalue =
        (isSymm_prolifMatrix i₁ i₂ n (gp r₀) (g r₀ / r₀)).minEigenvalue := by
      congr 1
    exact hsym_eq.trans h1
  have hAF : ‖A *ᵥ F‖ = 2 * gp r₀ * |g r₀| * ‖n‖ := by
    change ‖cbmJacobian (cbmAllBlocks g gp x₀ x) *ᵥ F‖ = _
    rw [hJ]
    exact norm_prolifMatrix_mulVec_force hne hn hgp_pos.le (g r₀ / r₀) (g r₀) F hF1 hF2
  have hblock_norm := prolifBlock_force_supNorm hn hgp_pos.le (g r₀ / r₀) (g r₀)
  have hiff := prolif_timestep_bound_iff hn hgp_pos hgr_neg.ne hε hΔt (g r₀ / r₀)
  rw [hmin, hAF, ← hblock_norm]
  exact hiff

/-- **Concrete 3D (`2 + 1 = 3`)-cell cubic CBM proliferation witness**
(`μ = 5.7, s = 1, r_A = 1.5, r₀ = 0.3, ε = 0.005`): two proliferating daughters separated by
`r₀ = 0.3` along unit direction `n = (3/5, 4/5, 0)` plus a spectator cell at `(10, 0, 0)` satisfy
all hypotheses of `cbm_proliferation_timestep_bridge` with accuracy-dominated step size. -/
theorem witness_cbm_proliferation_3D_cubic :
    let μ : ℝ := 57 / 10
    let s : ℝ := 1
    let rA : ℝ := 3 / 2
    let r₀ : ℝ := 3 / 10
    let ε : ℝ := 1 / 200
    let g : ℝ → ℝ := cubicForce μ s rA
    let gp : ℝ → ℝ := fun r ↦ if r < rA then μ * (r - rA) * (3 * r - rA - 2 * s) else 0
    let x₀ : Fin 0 → EuclideanSpace ℝ (Fin 3) := Fin.elim0
    let x : EuclideanSpace ℝ (Fin 3 × Fin 3) := WithLp.toLp 2 fun p ↦
      match p.1.1, p.2.1 with
      | 0, 0 => -9 / 100
      | 0, 1 => -3 / 25
      | 1, 0 => 9 / 100
      | 1, 1 => 3 / 25
      | 2, 0 => 10
      | _, _ => 0
    let A := cbmJacobian (cbmAllBlocks g gp x₀ x)
    let F : Fin 3 × Fin 3 → ℝ := fun p ↦ systemForce g x₀ x p
    let n : Fin 3 → ℝ := fun l ↦ relDir (cellCoord x 0) (cellCoord x 1) l
    IsCBMForce g s rA ∧
    relDist (cellCoord x 0) (cellCoord x 1) = r₀ ∧
    n = ![3 / 5, 4 / 5, 0] ∧
    HasFDerivAt (systemForce g x₀)
      (Matrix.toEuclideanCLM (n := Fin 3 × Fin 3) (𝕜 := ℝ) A) x ∧
    (isSymm_cbmJacobian_of_systemForce g gp x₀ x).minEigenvalue = -2 * gp r₀ ∧
    (isSymm_cbmJacobian_of_systemForce g gp x₀ x).maxEigenvalue = -2 * (g r₀ / r₀) ∧
    ‖A *ᵥ F‖ = 2 * gp r₀ * |g r₀| * ‖n‖ ∧
    min (1 / gp r₀) (Real.sqrt (ε / (gp r₀ * |g r₀| * ‖n‖))) =
      Real.sqrt (ε / (gp r₀ * |g r₀| * ‖n‖)) := by
  intro μ s rA r₀ ε g gp x₀ x A F n
  have hg : IsCBMForce g s rA :=
    cubicForce_isCBMForce (by norm_num [μ]) (by norm_num [s]) (by norm_num [s, rA])
  have hg_zero : ∀ r, rA ≤ r → g r = 0 := fun r hr ↦ cubicForce_of_ge hr
  have hgp_zero : ∀ r, rA ≤ r → gp r = 0 := fun r hr ↦ by simp [gp, not_lt.mpr hr]
  have hderiv : ∀ r, 0 < r → HasDerivAt g (gp r) r := fun r hr ↦ by
    by_cases hlt : r < rA
    · simp only [gp, hlt, ↓reduceIte]; exact hasDerivAt_cubicForce_of_mem_Ioo ⟨hr, hlt⟩
    · simp only [gp, hlt, ↓reduceIte]
      exact hasDerivAt_cubicForce_of_ge (by norm_num [rA]) (not_lt.mp hlt)
  have hr01_sq : relDist (cellCoord x 0) (cellCoord x 1) ^ 2 = r₀ ^ 2 := by
    rw [relDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [x, cellCoord_apply, r₀]; norm_num
  have hr01 : relDist (cellCoord x 0) (cellCoord x 1) = r₀ := by
    nlinarith [relDist_nonneg (cellCoord x 0) (cellCoord x 1), (by norm_num [r₀] : (0 : ℝ) < r₀)]
  have hdist01_ne : cellCoord x 0 ≠ cellCoord x 1 := fun h ↦ by
    have h0 : relDist (cellCoord x 0) (cellCoord x 1) = 0 := by
      rw [h, relDist_def, sub_self, norm_zero]
    linarith [(by norm_num [r₀] : (0 : ℝ) < r₀)]
  have hn_eq : n = ![3 / 5, 4 / 5, 0] := by
    ext l; fin_cases l <;>
      simp [n, relDir_def, relPos_def, hr01, x, cellCoord_apply, r₀] <;> norm_num
  have hn_dot : dotProduct n n = 1 := by
    rw [hn_eq]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hr02_ge : rA ≤ relDist (cellCoord x 0) (cellCoord x 2) := by
    have hsq : rA ^ 2 ≤ relDist (cellCoord x 0) (cellCoord x 2) ^ 2 := by
      rw [relDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [x, cellCoord_apply, rA]; norm_num
    nlinarith [relDist_nonneg (cellCoord x 0) (cellCoord x 2), (by norm_num [rA] : (0 : ℝ) < rA)]
  have hr12_ge : rA ≤ relDist (cellCoord x 1) (cellCoord x 2) := by
    have hsq : rA ^ 2 ≤ relDist (cellCoord x 1) (cellCoord x 2) ^ 2 := by
      rw [relDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [x, cellCoord_apply, rA]; norm_num
    nlinarith [relDist_nonneg (cellCoord x 1) (cellCoord x 2), (by norm_num [rA] : (0 : ℝ) < rA)]
  have hfar_free : ∀ i j : Fin 3, i ≠ j → ¬((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      rA ≤ relDist (cellCoord x i) (cellCoord x j) := fun i j hij hnot ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
    · exact hr02_ge
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hnot
    · exact absurd rfl hij
    · exact hr12_ge
    · rw [relDist_comm]; exact hr02_ge
    · rw [relDist_comm]; exact hr12_ge
    · exact absurd rfl hij
  have hfree : ∀ i j : Fin 3, i ≠ j → cellCoord x i ≠ cellCoord x j := fun i j hij ↦ by
    by_cases hp : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdist01_ne
      · exact hdist01_ne.symm
    · have hge := hfar_free i j hij hp
      intro heq; rw [heq, relDist_def, sub_self, norm_zero] at hge
      linarith [(by norm_num [rA] : (0 : ℝ) < rA)]
  have hfderiv : HasFDerivAt (systemForce g x₀)
      (Matrix.toEuclideanCLM (n := Fin 3 × Fin 3) (𝕜 := ℝ) A) x :=
    hasFDerivAt_systemForce x₀ hfree (fun _ m ↦ Fin.elim0 m)
      (fun i j hij ↦ hderiv _ (relDist_pos_of_ne (hfree i j hij))) (fun _ m ↦ Fin.elim0 m)
  obtain ⟨hF1, hF2, _, hJ⟩ := cbm_isolated_prolif_pair_force_and_jacobian hg_zero hgp_zero x₀ x
    (by decide : (0 : Fin 3) ≠ 1) hfar_free (fun _ m ↦ Fin.elim0 m)
  rw [hr01] at hF1 hF2 hJ
  have hgp_val : gp r₀ = 2223 / 125 := by simp [gp, r₀, rA, s, μ]; norm_num
  have hg_val : g r₀ = -14364 / 2500 := by
    dsimp [g]; rw [cubicForce_of_mem_Icc (by norm_num [r₀]) (by norm_num [r₀, rA])]
    norm_num [r₀, rA, s, μ]
  have hgp_pos : 0 < gp r₀ := by rw [hgp_val]; norm_num
  have hgr_neg : g r₀ < 0 := by rw [hg_val]; norm_num
  have hgr_div : g r₀ / r₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hgr_neg.le (by norm_num [r₀])
  have hext := prolifMatrix_extremal_eigenvalues_3D (by decide : (0 : Fin 3) ≠ 1) hn_dot hgp_pos
    hgr_div
  have hmin_eq : (isSymm_cbmJacobian_of_systemForce g gp x₀ x).minEigenvalue = -2 * gp r₀ := by
    have h1 : (isSymm_cbmJacobian_of_systemForce g gp x₀ x).minEigenvalue =
        (isSymm_prolifMatrix (0 : Fin 3) 1 n (gp r₀) (g r₀ / r₀)).minEigenvalue := by congr 1
    exact h1.trans hext.1
  have hmax_eq :
      (isSymm_cbmJacobian_of_systemForce g gp x₀ x).maxEigenvalue = -2 * (g r₀ / r₀) := by
    have h1 : (isSymm_cbmJacobian_of_systemForce g gp x₀ x).maxEigenvalue =
        (isSymm_prolifMatrix (0 : Fin 3) 1 n (gp r₀) (g r₀ / r₀)).maxEigenvalue := by congr 1
    exact h1.trans hext.2
  have hAF : ‖A *ᵥ F‖ = 2 * gp r₀ * |g r₀| * ‖n‖ := by
    change ‖cbmJacobian (cbmAllBlocks g gp x₀ x) *ᵥ F‖ = _
    rw [hJ]
    exact norm_prolifMatrix_mulVec_force (by decide : (0 : Fin 3) ≠ 1) hn_dot hgp_pos.le
      (g r₀ / r₀) (g r₀) F hF1 hF2
  have hn_norm : ‖n‖ = 4 / 5 := by
    rw [hn_eq]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_
      fin_cases l <;> norm_num
    · simpa using norm_le_pi_norm (![(3 / 5 : ℝ), 4 / 5, 0]) 1
  have hdom : ε * gp r₀ / (|g r₀| * ‖n‖) < 1 := by
    rw [hgp_val, hg_val, hn_norm]; norm_num [ε]
  exact ⟨hg, hr01, hn_eq, hfderiv, hmin_eq, hmax_eq, hAF,
    prolif_timestep_accuracy_dominated hn_dot hgp_pos hgr_neg.ne hdom⟩

end ProliferationCBMBridge

end Papers.arxiv_2206_00339
