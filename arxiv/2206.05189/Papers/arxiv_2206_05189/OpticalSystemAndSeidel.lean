module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Barion, M. J. H. Anthonissen, J. H. M.
   ten Thije Boonkkamp, W. L. IJzerman, "Alternative computation of the Seidel aberration
   coefficients using the Lie algebraic method", arXiv:2206.05189 (v1),
   https://arxiv.org/abs/2206.05189, DOI: https://doi.org/10.1364/JOSAA.465900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05189.FundamentalElement

/-!
# Optical Systems, Seidel Sums, and Surface-Contribution Additivity

Formalizes Sections 6, 7, and 8 (`\label{sec::OptSys}`, and
`\label{sec::Examples}`) of Barion et al., `arXiv:2206.05189v1`:
- `OpticalSystem k`: concatenation of $k$ fundamental optical interfaces satisfying the
  per-surface Gaussian imaging conditions (`\ref{eq::gaussImagingCond}`) and inter-surface
  distances $s_{\mathrm{o}, j+1} = d_j - s_{\mathrm{i}, j}$ (`\ref{eq::gaussQuant}`).
- Suffix Gaussian propagation matrices $\mathcal{M}_{\mathrm{G}_{j+1 \to k}}$
  (`\ref{eq::gaussianPartNotation}`), inverse-Gaussian pullback generators
  $\sigma_j^\ast = (\mathcal{M}_{\mathrm{G}_{j+1 \to k}})^{-1}\sigma_j$
  (`\ref{eq::sigmaStar}`--`\ref{eq::sigmaStarCalc}`), and the total system quartic generator
  $\tau = \sum_{j=1}^{k-1} \sigma_j^\ast + \sigma_k$ (`\ref{eq::tau}`).
- Substitution of exit-pupil and Gaussian image coordinates
  $\mathbf{p}_{\mathrm{G}} = (n / R_{\mathrm{S}})(\mathbf{q}_{\mathrm{G}} - \mathbf{q}')$
  (`\ref{eq::momentumToPupil}`) into $\Delta\mathbf{q}^{(3)} = [\tau, \mathbf{q}_{\mathrm{G}}]$
  (`\ref{eq::thirdOrderSeidel}`--`\ref{eq::lieTransverseAberr}`).
- Comparison with the classical Seidel wavefront aberration $W$ (`\ref{eq::generalSeidelAberr}`)
  via $\Delta\mathbf{q} = -(R_{\mathrm{S}} / n)\nabla_{(x, y)} W$ (`\ref{eq::transverseAberr}`--
  `\ref{eq::seidelTransverseAberr}`), establishing the linear correspondence
  (`\ref{eq::LieToSeidel}`) between $(S_{\mathrm{I}}, \ldots, S_{\mathrm{V}})$ and
  $(A_\tau, \ldots, E_\tau)$, as well as surface-by-surface Seidel sum additivity
  (`\ref{eq::tauCoeffs}`).
- Concrete physical domain instantiations for refractive, reflective ($n' = -n$), and
  catadioptric systems (Section 8).

## Main declarations

- `Papers.arxiv_2206_05189.OpticalSystem`: $k$-surface rotationally symmetric optical system.
- `Papers.arxiv_2206_05189.OpticalSystem.totalGenerator`: total quartic aberration generator
  $\tau = \sum_{j=1}^k \sigma_j^\ast$ (Eq. `\ref{eq::tau}`).
- `Papers.arxiv_2206_05189.lieTransverseAberrQ` and `seidelWavefrontTransverseAberrQ`:
  comparison of Lie-derived and classical Seidel transverse ray aberrations
  (Eqs. `\ref{eq::lieTransverseAberr}` and `\ref{eq::seidelTransverseAberr}`).
- `Papers.arxiv_2206_05189.seidelFromLieCoeffs` and `lie_eq_seidel_transverseAberr`: exact
  equivalence with the five Seidel aberration sums $S_{\mathrm{I}}, \ldots, S_{\mathrm{V}}$
  (Eq. `\ref{eq::LieToSeidel}`).
- `Papers.arxiv_2206_05189.seidelFromLieCoeffs_sum`: additivity of individual surface
  contributions to each Seidel sum (Eq. `\ref{eq::tauCoeffs}`).

## Source correspondence

- `MAIN.tex`, Sections 6--8, Eqs. (`\ref{eq::surfaceEqSystem}`)--
  (`\ref{eq::tauCoeffs}`).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2206_05189

open MvPolynomial

/-- Linear coordinate pullback algebra endomorphism on `OpticsPoly` induced by a $4 \times 4$
matrix $M$, mapping $w_a \mapsto \sum_b M_{ab} w_b$ (Eqs. `\ref{eq::sigmaStarMod1}` and
`\ref{eq::sigmaStarCalc}`). -/
noncomputable def linearPullbackAlgHom (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    OpticsPoly →ₐ[ℝ] OpticsPoly :=
  aeval (fun a ↦ ∑ b : Fin 2 ⊕ Fin 2, C (M a b) * X b)

theorem linearPullbackAlgHom_X (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (a : Fin 2 ⊕ Fin 2) :
    linearPullbackAlgHom M (X a) = ∑ b : Fin 2 ⊕ Fin 2, C (M a b) * X b :=
  aeval_X _ a

theorem isHomogeneous_linearPullbackAlgHom (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    {f : OpticsPoly} {d : ℕ} (hf : f.IsHomogeneous d) :
    (linearPullbackAlgHom M f).IsHomogeneous d := by
  unfold linearPullbackAlgHom
  have h := IsHomogeneous.aeval (R := ℝ) hf
    (fun a ↦ ∑ b : Fin 2 ⊕ Fin 2, C (M a b) * X b)
    (fun a ↦ IsHomogeneous.sum Finset.univ _ _ fun b _ ↦ by
      simpa using (isHomogeneous_C (Fin 2 ⊕ Fin 2) (M a b)).mul (isHomogeneous_X (R := ℝ) b))
  simpa using h

/-- A rotationally symmetric optical system composed of $k$ fundamental interfaces
(Section 6, Eqs. `\ref{eq::surfaceEqSystem}`--`\ref{eq::gaussQuant}`). -/
@[ext]
structure OpticalSystem (k : ℕ) where
  /-- Non-empty system ($k \ge 1$). -/
  hk : 1 ≤ k
  /-- Refractive indices $n_1, \ldots, n_{k+1}$ across the $k$ interfaces. -/
  n : Fin (k + 1) → ℝ
  /-- Object distances $s_{\mathrm{o}, j}$ at each interface $j$. -/
  so : Fin k → ℝ
  /-- Image distances $s_{\mathrm{i}, j}$ at each interface $j$. -/
  si : Fin k → ℝ
  /-- Paraxial surface curvature parameters $\beta_j = (2 R_j)^{-1}$. -/
  β : Fin k → ℝ
  /-- Fourth-order surface asphericity parameters $\delta_j$. -/
  δ : Fin k → ℝ
  /-- Axial distances $d_j$ between consecutive interfaces $j$ and $j + 1$. -/
  d : Fin k → ℝ
  /-- All refractive indices are nonzero. -/
  n_ne_zero : ∀ j : Fin (k + 1), n j ≠ 0
  /-- All object distances are nonzero. -/
  so_ne_zero : ∀ j : Fin k, so j ≠ 0
  /-- All image distances are nonzero. -/
  si_ne_zero : ∀ j : Fin k, si j ≠ 0
  /-- Per-surface Gaussian imaging conditions (Eq. `\ref{eq::gaussImagingCond}`). -/
  imaging_cond : ∀ j : Fin k,
    n j.castSucc / so j + n j.succ / si j = 2 * β j * (n j.succ - n j.castSucc)
  /-- Inter-surface object-distance recurrence $s_{\mathrm{o}, j+1} = d_j - s_{\mathrm{i}, j}$
  (Eq. `\ref{eq::gaussQuant}`). -/
  inter_surface_spacing : ∀ (j : ℕ) (hj : j + 1 < k),
    so ⟨j + 1, hj⟩ = d ⟨j, Nat.lt_of_succ_lt hj⟩ - si ⟨j, Nat.lt_of_succ_lt hj⟩

namespace OpticalSystem

variable {k : ℕ} (S : OpticalSystem k)

/-- The $j$-th fundamental optical element of the system (Eq. `\ref{eq::completeSystem}`). -/
def element (j : Fin k) : FundamentalRefractor where
  n := S.n j.castSucc
  n' := S.n j.succ
  so := S.so j
  si := S.si j
  β := S.β j
  δ := S.δ j
  n_ne_zero := S.n_ne_zero j.castSucc
  n'_ne_zero := S.n_ne_zero j.succ
  so_ne_zero := S.so_ne_zero j
  si_ne_zero := S.si_ne_zero j
  imaging_cond := S.imaging_cond j

/-- Intrinsic fourth-order generator $\sigma_j$ of the $j$-th interface
(Eq. `\ref{eq::completeSystem}`). -/
noncomputable def surfaceGen (j : Fin k) : OpticsPoly :=
  (S.element j).t4Poly

/-- Suffix Gaussian propagation matrix $\mathcal{M}_{\mathrm{G}_{j+1 \to k}}$ from interface
$j + 1$ through the exit of the system (Eq. `\ref{eq::gaussianPartNotation}`). -/
noncomputable def gaussianSuffixMatrix : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ
  | 0 => 1
  | m + 1 =>
    if h : k - (m + 1) < k then
      gaussianSuffixMatrix m * (S.element ⟨k - (m + 1), h⟩).gaussianMatrix
    else
      1

theorem gaussianSuffixMatrix_mem_symplecticGroup (m : ℕ) :
    S.gaussianSuffixMatrix m ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    unfold gaussianSuffixMatrix
    split_ifs with h
    · exact Submonoid.mul_mem _ ih (S.element ⟨k - (m + 1), h⟩).gaussianMatrix_mem_symplecticGroup
    · exact Submonoid.one_mem _

/-- Transformed fourth-order generator $\sigma_j^\ast =
(\mathcal{M}_{\mathrm{G}_{j+1 \to k}})^{-1}\sigma_j$ propagated to the Gaussian image space
of the complete optical system (Eqs. `\ref{eq::sigmaStar}`--`\ref{eq::sigmaStarCalc}`). -/
noncomputable def transformedSurfaceGen (j : Fin k) : OpticsPoly :=
  let M_inv := (S.gaussianSuffixMatrix (k - 1 - j.1))⁻¹
  linearPullbackAlgHom M_inv (S.surfaceGen j)

/-- At the final surface $j = k - 1$, the suffix Gaussian transformation is the identity, so
$\sigma_{k-1}^\ast = \sigma_{k-1}$ (Eq. `\ref{eq::completeSystemMod2}`). -/
theorem transformedSurfaceGen_last (hk : 1 ≤ k) :
    S.transformedSurfaceGen ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ =
      S.surfaceGen ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  have hsub : k - 1 - (k - 1) = 0 := Nat.sub_self _
  unfold transformedSurfaceGen
  rw [hsub]
  simp only [gaussianSuffixMatrix, inv_one, linearPullbackAlgHom]
  have hid : (fun a : Fin 2 ⊕ Fin 2 ↦
      ∑ b : Fin 2 ⊕ Fin 2, C ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) a b) * X b) = X := by
    ext a
    simp [Matrix.one_apply]
  rw [hid, aeval_X_left, AlgHom.coe_id, id_eq]

/-- Total fourth-order aberration generator $\tau = \sum_{j=1}^{k-1}\sigma_j^\ast + \sigma_k$
for the complete optical system (Eq. `\ref{eq::tau}`). -/
noncomputable def totalGenerator : OpticsPoly :=
  ∑ j : Fin k, S.transformedSurfaceGen j

theorem isHomogeneous_surfaceGen (j : Fin k) :
    (S.surfaceGen j).IsHomogeneous 4 := by
  unfold surfaceGen
  rw [(S.element j).t4Poly_eq_rotQuarticPoly]
  exact isHomogeneous_rotQuarticPoly _ _ _ _ _ _

theorem isHomogeneous_transformedSurfaceGen (j : Fin k) :
    (S.transformedSurfaceGen j).IsHomogeneous 4 :=
  isHomogeneous_linearPullbackAlgHom _ (S.isHomogeneous_surfaceGen j)

theorem isHomogeneous_totalGenerator :
    S.totalGenerator.IsHomogeneous 4 :=
  IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ S.isHomogeneous_transformedSurfaceGen j

private lemma jet3Eq_zero_canonicalPoissonBracket_four
    {f u : OpticsPoly} (hf : f.IsHomogeneous 4) (hu : Jet3Eq u 0) :
    Jet3Eq (canonicalPoissonBracket (Fin 2) ℝ f u) 0 := by
  rw [jet3Eq_iff] at hu ⊢
  intro d hd
  have hu_sum : u = ∑ m ∈ Finset.range (u.totalDegree + 1), homogeneousComponent m u :=
    (sum_homogeneousComponent u).symm
  conv_lhs => rw [hu_sum]
  rw [map_sum, map_sum]
  rw [map_zero]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : m ≤ 3
  · have hm0 : homogeneousComponent m u = 0 := by simpa using hu m hm
    rw [hm0, map_zero, map_zero]
  · have hhom : (canonicalPoissonBracket (Fin 2) ℝ f (homogeneousComponent m u)).IsHomogeneous
        (4 + m - 2) :=
      IsHomogeneous.canonicalPoissonBracket (Fin 2) ℝ hf
        (homogeneousComponent_isHomogeneous m u) (by omega) (by omega)
    ext c
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hc
    · exact hhom.coeff_eq_zero (by omega)
    · rfl

private lemma jet3Eq_zero_lieExpTrunc_four {N : ℕ}
    {f u : OpticsPoly} (hf : f.IsHomogeneous 4) (hu : Jet3Eq u 0) :
    Jet3Eq (lieExpTrunc (Fin 2) ℝ N f u) 0 := by
  have had : ∀ r : ℕ, Jet3Eq (poissonAdIterate (Fin 2) ℝ f r u) 0 := by
    intro r
    induction r with
    | zero => simpa using hu
    | succ r ihr =>
      rw [poissonAdIterate_succ]
      exact jet3Eq_zero_canonicalPoissonBracket_four hf ihr
  rw [jet3Eq_iff]
  intro d hd
  rw [lieExpTrunc_apply, map_sum, map_zero]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hr := had r
  rw [jet3Eq_iff] at hr
  have hrd := hr d hd
  rw [map_zero] at hrd
  rw [← IsScalarTower.algebraMap_smul ℝ, map_smul, hrd, smul_zero]

private lemma list_sum_isHomogeneous_four :
    ∀ {l : List OpticsPoly}, (∀ g ∈ l, g.IsHomogeneous 4) → l.sum.IsHomogeneous 4
  | [], _ => by simpa using isHomogeneous_zero (Fin 2 ⊕ Fin 2) ℝ 4
  | a :: l, hl => by
    rw [List.sum_cons]
    exact (hl a (List.mem_cons_self ..)).add
      (list_sum_isHomogeneous_four fun g hg ↦ hl g (List.mem_cons_of_mem _ hg))

private lemma list_foldr_lieExpTrunc_jet3 {N : ℕ} (hN : 1 ≤ N) (w : Fin 2 ⊕ Fin 2) :
    ∀ {l : List OpticsPoly}, (∀ g ∈ l, g.IsHomogeneous 4) →
      Jet3Eq
        (l.foldr (fun g acc ↦ lieExpTrunc (Fin 2) ℝ N g acc) (X w))
        (lieExpTrunc (Fin 2) ℝ N l.sum (X w))
  | [], _ => by
    have had0 : poissonAdIterate (Fin 2) ℝ 0 2 (X (R := ℝ) w) = 0 := by
      simp [poissonAdIterate_succ]
    simp only [List.foldr_nil, List.sum_nil,
      lieExpTrunc_eq_add_of_ad_sq_eq_zero (Fin 2) ℝ hN had0, map_zero, LinearMap.zero_apply,
      add_zero]
    exact jet3Eq_refl _
  | a :: l, hl => by
    simp only [List.foldr_cons, List.sum_cons]
    have hha : a.IsHomogeneous 4 := hl a (List.mem_cons_self ..)
    have hhs : l.sum.IsHomogeneous 4 :=
      list_sum_isHomogeneous_four fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)
    have hX : (X (R := ℝ) w).IsHomogeneous 1 := isHomogeneous_X (R := ℝ) w
    have ih := list_foldr_lieExpTrunc_jet3 hN w fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)
    have hdiff0 : Jet3Eq
        (l.foldr (fun g acc ↦ lieExpTrunc (Fin 2) ℝ N g acc) (X w) -
          lieExpTrunc (Fin 2) ℝ N l.sum (X w)) 0 := by
      rw [jet3Eq_iff] at ih ⊢
      intro d hd
      rw [map_sub, ih d hd, map_zero, sub_self]
    have hstep : Jet3Eq
        (lieExpTrunc (Fin 2) ℝ N a (l.foldr (fun g acc ↦ lieExpTrunc (Fin 2) ℝ N g acc) (X w)))
        (lieExpTrunc (Fin 2) ℝ N a (lieExpTrunc (Fin 2) ℝ N l.sum (X w))) := by
      rw [jet3Eq_iff]
      intro d hd
      have h0 := jet3Eq_zero_lieExpTrunc_four (N := N) hha hdiff0
      rw [jet3Eq_iff] at h0
      have h0d := h0 d hd
      rw [map_sub (lieExpTrunc (Fin 2) ℝ N a), map_sub (homogeneousComponent d), map_zero,
        sub_eq_zero] at h0d
      exact h0d
    have hcomp : Jet3Eq
        (lieExpTrunc (Fin 2) ℝ N a (lieExpTrunc (Fin 2) ℝ N l.sum (X w)))
        (lieExpTrunc (Fin 2) ℝ N (a + l.sum) (X w)) := by
      rw [jet3Eq_iff]
      intro d hd
      exact homogeneousComponent_lieExpTrunc_four_comp (Fin 2) ℝ hN hd hha hhs hX
    exact jet3Eq_trans hstep hcomp

/-- Third-order additivity of the system aberration generator (Eqs. `\ref{eq::completeSystemMod2}`
and `\ref{eq::completeSystemFinal}`): composing the individual transformed Lie transformations
$\exp_N([\sigma_j^\ast, \cdot])$ on a phase-space coordinate agrees up to third order (`Jet3Eq`)
with $\exp_N([\tau, \cdot])$. -/
theorem system_truncated_bch_jet3 {N : ℕ} (hN : 1 ≤ N) (w : Fin 2 ⊕ Fin 2) :
    Jet3Eq
      ((List.ofFn S.transformedSurfaceGen).foldr
        (fun g acc ↦ lieExpTrunc (Fin 2) ℝ N g acc) (X w))
      (lieExpTrunc (Fin 2) ℝ N S.totalGenerator (X w)) := by
  have hmem : ∀ g ∈ List.ofFn S.transformedSurfaceGen, g.IsHomogeneous 4 := by
    intro g hg
    rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
    exact S.isHomogeneous_transformedSurfaceGen j
  have h := list_foldr_lieExpTrunc_jet3 hN w hmem
  rwa [List.sum_ofFn] at h

end OpticalSystem

section LieToSeidel

/-- Tuple of the five classical Seidel aberration sums $(S_{\mathrm{I}}, S_{\mathrm{II}},
S_{\mathrm{III}}, S_{\mathrm{IV}}, S_{\mathrm{V}})$ (Eq. `\ref{eq::generalSeidelAberr}`). -/
@[ext]
structure SeidelSums where
  /-- Spherical aberration sum $S_{\mathrm{I}}$. -/
  sI : ℝ
  /-- Coma sum $S_{\mathrm{II}}$. -/
  sII : ℝ
  /-- Astigmatism sum $S_{\mathrm{III}}$. -/
  sIII : ℝ
  /-- Petzval field curvature sum $S_{\mathrm{IV}}$. -/
  sIV : ℝ
  /-- Distortion sum $S_{\mathrm{V}}$. -/
  sV : ℝ

instance : Add SeidelSums where
  add u v := ⟨u.sI + v.sI, u.sII + v.sII, u.sIII + v.sIII, u.sIV + v.sIV, u.sV + v.sV⟩

theorem SeidelSums.add_def (u v : SeidelSums) :
    u + v = ⟨u.sI + v.sI, u.sII + v.sII, u.sIII + v.sIII, u.sIV + v.sIV, u.sV + v.sV⟩ :=
  rfl

/-- Explicit inversion of Eq. (`\ref{eq::LieToSeidel}`) expressing the five Seidel aberration
sums $(S_{\mathrm{I}}, \ldots, S_{\mathrm{V}})$ in terms of the fourth-order generator
coefficients $(A, B, C, D, E)$, image-space index $n$, exit-pupil distance $R_{\mathrm{S}}$,
exit-pupil radius $\rho_{\max}$, and maximum image height $\eta_{\max}$. -/
noncomputable def seidelFromLieCoeffs (n rs ρMax ηMax A B C_ D E : ℝ) : SeidelSums where
  sI := -8 * n ^ 4 * ρMax ^ 4 / rs ^ 4 * A
  sII := n * ρMax ^ 3 * ηMax / rs * (8 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B)
  sIII := -n * ρMax ^ 2 * ηMax ^ 2 / rs *
    (8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_)
  sIV := n * ρMax ^ 2 * ηMax ^ 2 / rs * (2 * n / rs * C_ - 4 * n / rs * D)
  sV := 2 * n * ρMax * ηMax ^ 3 / rs *
    (4 * n ^ 3 / rs ^ 3 * A + 3 * n ^ 2 / rs ^ 2 * B +
      2 * n / rs * C_ + 2 * n / rs * D + E)

/-- Linearity of `seidelFromLieCoeffs` in the fourth-order generator coefficients
$(A, B, C, D, E)$, establishing surface-by-surface additivity of the Seidel sums
(Eq. `\ref{eq::tauCoeffs}`). -/
theorem seidelFromLieCoeffs_add (n rs ρMax ηMax A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : ℝ) :
    seidelFromLieCoeffs n rs ρMax ηMax
      (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) (E₁ + E₂) =
      ⟨(seidelFromLieCoeffs n rs ρMax ηMax A₁ B₁ C₁ D₁ E₁).sI +
        (seidelFromLieCoeffs n rs ρMax ηMax A₂ B₂ C₂ D₂ E₂).sI,
       (seidelFromLieCoeffs n rs ρMax ηMax A₁ B₁ C₁ D₁ E₁).sII +
        (seidelFromLieCoeffs n rs ρMax ηMax A₂ B₂ C₂ D₂ E₂).sII,
       (seidelFromLieCoeffs n rs ρMax ηMax A₁ B₁ C₁ D₁ E₁).sIII +
        (seidelFromLieCoeffs n rs ρMax ηMax A₂ B₂ C₂ D₂ E₂).sIII,
       (seidelFromLieCoeffs n rs ρMax ηMax A₁ B₁ C₁ D₁ E₁).sIV +
        (seidelFromLieCoeffs n rs ρMax ηMax A₂ B₂ C₂ D₂ E₂).sIV,
       (seidelFromLieCoeffs n rs ρMax ηMax A₁ B₁ C₁ D₁ E₁).sV +
        (seidelFromLieCoeffs n rs ρMax ηMax A₂ B₂ C₂ D₂ E₂).sV⟩ := by
  ext <;> dsimp [seidelFromLieCoeffs] <;> ring

/-- Lie-derived third-order transverse ray aberration $\Delta\mathbf{q}^{(3)}$ obtained by
substituting $\mathbf{p}_{\mathrm{G}} = (n / R_{\mathrm{S}})(\mathbf{q}_{\mathrm{G}} -
\mathbf{q}')$ (Eq. `\ref{eq::momentumToPupil}`) into $[\tau, \mathbf{q}_{\mathrm{G}}]$
(Eqs. `\ref{eq::thirdOrderSeidel}` and `\ref{eq::lieTransverseAberr}`). -/
noncomputable def lieTransverseAberrQ (n rs A B C_ D E : ℝ) (i : Fin 2) : OpticsPoly :=
  let qG := qCoord i
  let qp := pCoord i
  let qGSq := qNormSq
  let qpSq := pNormSq
  let qpqG := pqInner
  C (4 * n ^ 3 / rs ^ 3 * A) * (qpSq * qp) +
    C (-8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B) * (qpqG * qp) +
    C (4 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * D) * (qGSq * qp) +
    C (-4 * n ^ 3 / rs ^ 3 * A - n ^ 2 / rs ^ 2 * B) * (qpSq * qG) +
    C (8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_) * (qpqG * qG) +
    C (-4 * n ^ 3 / rs ^ 3 * A - 3 * n ^ 2 / rs ^ 2 * B -
      2 * n / rs * C_ - 2 * n / rs * D - E) * (qGSq * qG)

/-- Classical Seidel transverse ray aberration $\Delta\mathbf{q}^{(3)} =
-(R_{\mathrm{S}} / n)\nabla_{(x, y)} W$ expressed in exit-pupil coordinates
$\mathbf{q}' = (x, y)^{\mathsf{T}}$ and Gaussian image coordinates
$\mathbf{q}_{\mathrm{G}} = (0, \eta)^{\mathsf{T}}$
(Eqs. `\ref{eq::seidelTransTraditional}` and `\ref{eq::seidelTransverseAberr}`). -/
noncomputable def seidelWavefrontTransverseAberrQ (n rs ρMax ηMax : ℝ) (S : SeidelSums)
    (i : Fin 2) : OpticsPoly :=
  let qG := qCoord i
  let qp := pCoord i
  let qGSq := qNormSq
  let qpSq := pNormSq
  let qpqG := pqInner
  C (-rs / n) *
    (C ((1 / 2) * S.sI / ρMax ^ 4) * (qpSq * qp) +
      C ((1 / 2) * S.sII / (ρMax ^ 3 * ηMax)) * (qpSq * qG + C 2 * (qpqG * qp)) +
      C (S.sIII / (ρMax ^ 2 * ηMax ^ 2)) * (qpqG * qG) +
      C ((1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2)) * (qGSq * qp) +
      C ((1 / 2) * S.sV / (ρMax * ηMax ^ 3)) * (qGSq * qG))

/-- Derivation of Eq. (`\ref{eq::lieTransverseAberr}`) from Eq. (`\ref{eq::thirdOrderSeidel}`):
substituting $\mathbf{p}_{\mathrm{G}} = (n / R_{\mathrm{S}})(\mathbf{q}_{\mathrm{G}} -
\mathbf{q}')$ into $[\tau, q_{\mathrm{G}, i}]$ yields `lieTransverseAberrQ`. -/
theorem bracket_tau_pupil_subst_eq_lieTransverseAberrQ
    (n rs A B C_ D E F : ℝ) (i : Fin 2) :
    let pupilSubst : OpticsPoly →ₐ[ℝ] OpticsPoly := aeval (fun w ↦ match w with
      | Sum.inl j => qCoord j
      | Sum.inr j => C (n / rs) * (qCoord j - pCoord j))
    pupilSubst (opticsBracket (rotQuarticPoly A B C_ D E F) (qCoord i)) =
      lieTransverseAberrQ n rs A B C_ D E i := by
  intro pupilSubst
  have hC : ∀ r : ℝ, pupilSubst (C r) = C r := fun r ↦ aeval_C _ r
  have hq : ∀ j : Fin 2, pupilSubst (qCoord j) = qCoord j := by
    intro j
    unfold pupilSubst
    rw [qCoord_def, aeval_X]
    dsimp only
    rw [← qCoord_def]
  have hp : ∀ j : Fin 2, pupilSubst (pCoord j) = C (n / rs) * (qCoord j - pCoord j) := by
    intro j
    unfold pupilSubst
    rw [pCoord_def, aeval_X]
    dsimp only
    rw [← pCoord_def]
  have hqSq : pupilSubst qNormSq = qNormSq := by
    simp only [qNormSq_def, map_add, map_pow, hq]
  have hpSq : pupilSubst pNormSq =
      C ((n / rs) ^ 2) * (qNormSq - C 2 * pqInner + pNormSq) := by
    simp only [pNormSq_def, map_add, map_pow, hp, qNormSq_def, pqInner_def, map_ofNat]
    ring
  have hpq : pupilSubst pqInner = C (n / rs) * (qNormSq - pqInner) := by
    simp only [pqInner_def, map_add, map_mul, hp, hq, qNormSq_def]
    ring
  have hc1 : (C (4 * n ^ 3 / rs ^ 3 * A) : OpticsPoly) =
      C ((4 * A) * ((n / rs) ^ 2) * (n / rs)) := by congr 1; ring
  have hc2 : (C (-8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B) : OpticsPoly) =
      C ((4 * A) * ((n / rs) ^ 2) * (n / rs) * (-2) - B * 2 * (n / rs) * (n / rs)) := by
    congr 1; ring
  have hc3 : (C (4 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * D) : OpticsPoly) =
      C ((4 * A) * ((n / rs) ^ 2) * (n / rs) + B * 2 * (n / rs) * (n / rs) +
        (2 * D) * (n / rs)) := by congr 1; ring
  have hc4 : (C (-4 * n ^ 3 / rs ^ 3 * A - n ^ 2 / rs ^ 2 * B) : OpticsPoly) =
      C (-(4 * A) * ((n / rs) ^ 2) * (n / rs) - B * ((n / rs) ^ 2)) := by congr 1; ring
  have hc5 : (C (8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_) : OpticsPoly) =
      C (-(4 * A) * ((n / rs) ^ 2) * (n / rs) * (-2) -
        B * (2 * (n / rs) * (n / rs) * (-1) - 2 * ((n / rs) ^ 2)) + (2 * C_) * (n / rs)) := by
    congr 1; ring
  have hc6 : (C (-4 * n ^ 3 / rs ^ 3 * A - 3 * n ^ 2 / rs ^ 2 * B -
      2 * n / rs * C_ - 2 * n / rs * D - E) : OpticsPoly) =
      C (-(4 * A) * ((n / rs) ^ 2) * (n / rs) -
        B * (2 * (n / rs) * (n / rs) + ((n / rs) ^ 2)) -
        (2 * C_) * (n / rs) - (2 * D) * (n / rs) - E) := by congr 1; ring
  rw [opticsBracket_rotQuarticPoly_qCoord]
  simp only [map_sub, map_add, map_mul, map_neg, hC, hq, hp, hqSq, hpSq, hpq]
  simp only [lieTransverseAberrQ]
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  simp only [map_add, map_sub, map_mul, map_neg, map_one]
  ring

/-- Main correspondence theorem of Section 7 (Eq. `\ref{eq::LieToSeidel}`): for nonzero
$n, R_{\mathrm{S}}, \rho_{\max}, \eta_{\max}$, the Seidel sums defined by `seidelFromLieCoeffs`
satisfy the five linear matching equations (`\ref{eq::LieToSeidel}`) and make the Lie transverse
ray aberration `lieTransverseAberrQ` identically equal to the classical wavefront-gradient
aberration `seidelWavefrontTransverseAberrQ`. -/
theorem lie_eq_seidel_transverseAberr {n rs ρMax ηMax : ℝ}
    (hn : n ≠ 0) (hrs : rs ≠ 0) (hρ : ρMax ≠ 0) (hη : ηMax ≠ 0)
    (A B C_ D E : ℝ) (i : Fin 2) :
    let S := seidelFromLieCoeffs n rs ρMax ηMax A B C_ D E
    (-rs / n * (1 / 2) * S.sI / ρMax ^ 4 = 4 * n ^ 3 / rs ^ 3 * A ∧
     -rs / n * S.sII / (ρMax ^ 3 * ηMax) = -8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B ∧
     -rs / n * S.sIII / (ρMax ^ 2 * ηMax ^ 2) =
       8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_ ∧
     -rs / n * (1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2) =
       4 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * D ∧
     -rs / n * (1 / 2) * S.sV / (ρMax * ηMax ^ 3) =
       -4 * n ^ 3 / rs ^ 3 * A - 3 * n ^ 2 / rs ^ 2 * B -
         2 * n / rs * C_ - 2 * n / rs * D - E) ∧
    lieTransverseAberrQ n rs A B C_ D E i =
      seidelWavefrontTransverseAberrQ n rs ρMax ηMax S i := by
  intro S
  have heq1 : -rs / n * (1 / 2) * S.sI / ρMax ^ 4 = 4 * n ^ 3 / rs ^ 3 * A := by
    dsimp [S, seidelFromLieCoeffs]; field_simp [hn, hrs, hρ]; ring
  have heq2 : -rs / n * S.sII / (ρMax ^ 3 * ηMax) =
      -8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B := by
    dsimp [S, seidelFromLieCoeffs]; field_simp [hn, hrs, hρ, hη]; ring
  have heq3 : -rs / n * S.sIII / (ρMax ^ 2 * ηMax ^ 2) =
      8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_ := by
    dsimp [S, seidelFromLieCoeffs]; field_simp [hn, hrs, hρ, hη]
  have heq4 : -rs / n * (1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2) =
      4 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * D := by
    dsimp [S, seidelFromLieCoeffs]; field_simp [hn, hrs, hρ, hη]; ring
  have heq5 : -rs / n * (1 / 2) * S.sV / (ρMax * ηMax ^ 3) =
      -4 * n ^ 3 / rs ^ 3 * A - 3 * n ^ 2 / rs ^ 2 * B -
        2 * n / rs * C_ - 2 * n / rs * D - E := by
    dsimp [S, seidelFromLieCoeffs]; field_simp [hn, hrs, hρ, hη]; ring
  refine ⟨⟨heq1, heq2, heq3, heq4, heq5⟩, ?_⟩
  dsimp [lieTransverseAberrQ, seidelWavefrontTransverseAberrQ]
  have hc1 : (-rs / n) * ((1 / 2) * S.sI / ρMax ^ 4) = 4 * n ^ 3 / rs ^ 3 * A := by
    calc
      (-rs / n) * ((1 / 2) * S.sI / ρMax ^ 4)
          = -rs / n * (1 / 2) * S.sI / ρMax ^ 4 := by ring
      _ = 4 * n ^ 3 / rs ^ 3 * A := heq1
  have hc2 : (-rs / n) * ((1 / 2) * S.sII / (ρMax ^ 3 * ηMax)) =
      -4 * n ^ 3 / rs ^ 3 * A - n ^ 2 / rs ^ 2 * B := by
    calc
      (-rs / n) * ((1 / 2) * S.sII / (ρMax ^ 3 * ηMax))
          = (1 / 2) * (-rs / n * S.sII / (ρMax ^ 3 * ηMax)) := by ring
      _ = (1 / 2) * (-8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B) := by rw [heq2]
      _ = -4 * n ^ 3 / rs ^ 3 * A - n ^ 2 / rs ^ 2 * B := by ring
  have hc3 : (-rs / n) * (S.sII / (ρMax ^ 3 * ηMax)) =
      -8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B := by
    calc
      (-rs / n) * (S.sII / (ρMax ^ 3 * ηMax))
          = -rs / n * S.sII / (ρMax ^ 3 * ηMax) := by ring
      _ = -8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B := heq2
  have hc4 : (-rs / n) * (S.sIII / (ρMax ^ 2 * ηMax ^ 2)) =
      8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_ := by
    calc
      (-rs / n) * (S.sIII / (ρMax ^ 2 * ηMax ^ 2))
          = -rs / n * S.sIII / (ρMax ^ 2 * ηMax ^ 2) := by ring
      _ = 8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_ := heq3
  have hc5 : (-rs / n) * ((1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2)) =
      4 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * D := by
    calc
      (-rs / n) * ((1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2))
          = -rs / n * (1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2) := by ring
      _ = 4 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * D := heq4
  have hc6 : (-rs / n) * ((1 / 2) * S.sV / (ρMax * ηMax ^ 3)) =
      -4 * n ^ 3 / rs ^ 3 * A - 3 * n ^ 2 / rs ^ 2 * B -
        2 * n / rs * C_ - 2 * n / rs * D - E := by
    calc
      (-rs / n) * ((1 / 2) * S.sV / (ρMax * ηMax ^ 3))
          = -rs / n * (1 / 2) * S.sV / (ρMax * ηMax ^ 3) := by ring
      _ = -4 * n ^ 3 / rs ^ 3 * A - 3 * n ^ 2 / rs ^ 2 * B -
            2 * n / rs * C_ - 2 * n / rs * D - E := heq5
  have htwo : (C (S.sII / (ρMax ^ 3 * ηMax)) : OpticsPoly) =
      C ((1 / 2) * S.sII / (ρMax ^ 3 * ηMax)) * 2 := by
    rw [← map_ofNat (C : ℝ →+* OpticsPoly), ← map_mul]
    congr 1; ring
  calc
    C (4 * n ^ 3 / rs ^ 3 * A) * (pNormSq * pCoord i) +
        C (-8 * n ^ 3 / rs ^ 3 * A - 2 * n ^ 2 / rs ^ 2 * B) * (pqInner * pCoord i) +
        C (4 * n ^ 3 / rs ^ 3 * A + 2 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * D) *
          (qNormSq * pCoord i) +
        C (-4 * n ^ 3 / rs ^ 3 * A - n ^ 2 / rs ^ 2 * B) * (pNormSq * qCoord i) +
        C (8 * n ^ 3 / rs ^ 3 * A + 4 * n ^ 2 / rs ^ 2 * B + 2 * n / rs * C_) *
          (pqInner * qCoord i) +
        C (-4 * n ^ 3 / rs ^ 3 * A - 3 * n ^ 2 / rs ^ 2 * B -
          2 * n / rs * C_ - 2 * n / rs * D - E) * (qNormSq * qCoord i)
        = C ((-rs / n) * ((1 / 2) * S.sI / ρMax ^ 4)) * (pNormSq * pCoord i) +
          C ((-rs / n) * (S.sII / (ρMax ^ 3 * ηMax))) * (pqInner * pCoord i) +
          C ((-rs / n) * ((1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2))) *
            (qNormSq * pCoord i) +
          C ((-rs / n) * ((1 / 2) * S.sII / (ρMax ^ 3 * ηMax))) * (pNormSq * qCoord i) +
          C ((-rs / n) * (S.sIII / (ρMax ^ 2 * ηMax ^ 2))) * (pqInner * qCoord i) +
          C ((-rs / n) * ((1 / 2) * S.sV / (ρMax * ηMax ^ 3))) * (qNormSq * qCoord i) := by
          rw [hc1, hc2, hc3, hc4, hc5, hc6]
    _ = C (-rs / n) *
          (C ((1 / 2) * S.sI / ρMax ^ 4) * (pNormSq * pCoord i) +
            C ((1 / 2) * S.sII / (ρMax ^ 3 * ηMax)) *
              (pNormSq * qCoord i + C 2 * (pqInner * pCoord i)) +
            C (S.sIII / (ρMax ^ 2 * ηMax ^ 2)) * (pqInner * qCoord i) +
            C ((1 / 2) * (S.sIII + S.sIV) / (ρMax ^ 2 * ηMax ^ 2)) * (qNormSq * pCoord i) +
            C ((1 / 2) * S.sV / (ρMax * ηMax ^ 3)) * (qNormSq * qCoord i)) := by
          simp only [map_mul, map_ofNat, htwo]; ring

end LieToSeidel

section Examples

/-- Concrete non-degenerate refractive singlet interface ($n = 1$, $n' = 3/2$, $\beta = 1/5$,
$s_{\mathrm{o}} = 20$, $s_{\mathrm{i}} = 10$, $\delta = 1/7$) demonstrating joint
satisfiability of `FundamentalRefractor` on an intended optical domain object. -/
noncomputable def sampleRefractiveElement : FundamentalRefractor where
  n := 1
  n' := 3 / 2
  so := 20
  si := 10
  β := 1 / 5
  δ := 1 / 7
  n_ne_zero := by norm_num
  n'_ne_zero := by norm_num
  so_ne_zero := by norm_num
  si_ne_zero := by norm_num
  imaging_cond := by norm_num

/-- Concrete non-degenerate reflective mirror element ($n = 1$, $n' = -1$, $\beta = -1/4$,
$s_{\mathrm{o}} = 2$, $s_{\mathrm{i}} = -2$, $\delta = 0$) illustrating the reflection rule
$n' = -n$ of Section 2 (`\ref{eq::reflRoots}`) and Section 8. -/
noncomputable def sampleReflectiveElement : FundamentalRefractor where
  n := 1
  n' := -1
  so := 2
  si := -2
  β := -1 / 4
  δ := 0
  n_ne_zero := by norm_num
  n'_ne_zero := by norm_num
  so_ne_zero := by norm_num
  si_ne_zero := by norm_num
  imaging_cond := by norm_num

/-- Concrete two-surface catadioptric optical system ($k = 2$: refractive first surface
followed by reflective second surface) jointly satisfying all `OpticalSystem 2` axioms. -/
noncomputable def sampleCatadioptricSystem : OpticalSystem 2 where
  hk := by norm_num
  n := ![1, 3 / 2, -3 / 2]
  so := ![20, 5]
  si := ![10, -5]
  β := ![1 / 5, -1 / 10]
  δ := ![1 / 7, 0]
  d := ![15, 0]
  n_ne_zero := by intro j; fin_cases j <;> norm_num
  so_ne_zero := by intro j; fin_cases j <;> norm_num
  si_ne_zero := by intro j; fin_cases j <;> norm_num
  imaging_cond := by intro j; fin_cases j <;> norm_num
  inter_surface_spacing := by
    intro j hj
    rcases j with _ | j
    · norm_num
    · omega

theorem sampleRefractiveElement_magnification :
    sampleRefractiveElement.magnification = -1 / 3 := by
  unfold sampleRefractiveElement
  rw [FundamentalRefractor.magnification_def]
  norm_num

theorem sampleCatadioptricSystem_totalGenerator_isHomogeneous :
    sampleCatadioptricSystem.totalGenerator.IsHomogeneous 4 :=
  sampleCatadioptricSystem.isHomogeneous_totalGenerator

end Examples

end Papers.arxiv_2206_05189
