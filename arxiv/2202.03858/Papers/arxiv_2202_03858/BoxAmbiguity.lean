module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03858.PolyhedralDuality

/-!
# Box and Relative-Box Distributional Ambiguity Sets

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
box ambiguity set $\mathcal{P} = \{p \in S_m : |p - \bar{p}| \le \rho\}$, its polyhedral matrix
representation, specialized dual reformulation, and the relative-box specialization $\rho =
\gamma \bar{p}$ from Section 2.6 (Example 2.1) and Section 5 of Chung-Han Hsieh, *On Solving
Robust Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `boxAmbiguitySet`, `boxConstraintMatrix`, `boxConstraintRHS`,
  `boxAmbiguitySet_eq_polyhedralAmbiguitySet`, `self_mem_boxAmbiguitySet`.
- `boxPortfolioDualObj`, `boxPortfolioDualFeasible`, `worstCaseLogGrowth_boxAmbiguitySet_eq_sSup`,
  `isMaxOn_boxAmbiguitySet_iff_exists_dual_isMaxOn`, `concaveOn_boxPortfolioDualObj`.
- `relativeBoxAmbiguitySet`, `boxConstraintRHS_relative`, `self_mem_relativeBoxAmbiguitySet`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 2.6 (, `lines 612–638`) and Section 5
    (`lines 1489–1520`): `boxAmbiguitySet`, `boxConstraintMatrix`, `boxConstraintRHS`,
    `boxAmbiguitySet_eq_polyhedralAmbiguitySet`, `isMaxOn_boxAmbiguitySet_iff_exists_dual_isMaxOn`,
    `concaveOn_boxPortfolioDualObj`, `relativeBoxAmbiguitySet`, `boxConstraintRHS_relative`.
-/

open Set
open scoped Matrix Topology

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### 3. Box and Relative-Box Ambiguity Sets -/

/-- Box ambiguity set `{ p ∈ Optimization.probSimplex m | ∀ j, |p j - pBar j| ≤ rho j }`. -/
def boxAmbiguitySet {m : ℕ} (pBar rho : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {p ∈ Optimization.probSimplex m | ∀ j, |p j - pBar j| ≤ rho j}

theorem boxAmbiguitySet_def {m : ℕ} (pBar rho : Fin m → ℝ) : boxAmbiguitySet pBar rho =
    {p ∈ Optimization.probSimplex m | ∀ j, |p j - pBar j| ≤ rho j} := rfl

@[simp, grind =] theorem mem_boxAmbiguitySet_iff {m : ℕ} {pBar rho p : Fin m → ℝ} :
    p ∈ boxAmbiguitySet pBar rho ↔
      p ∈ Optimization.probSimplex m ∧ ∀ j, |p j - pBar j| ≤ rho j := Iff.rfl

/-- Stacked `(2m) × m` inequality matrix `[I_m ; -I_m]` for box ambiguity sets. -/
def boxConstraintMatrix (m : ℕ) : Matrix (Fin (m + m)) (Fin m) ℝ := Matrix.of fun r j ↦
  Fin.addCases (fun i : Fin m ↦ if i = j then (1 : ℝ) else 0)
    (fun i : Fin m ↦ if i = j then (-1 : ℝ) else 0) r

theorem boxConstraintMatrix_def (m : ℕ) : boxConstraintMatrix m = Matrix.of fun r j ↦
    Fin.addCases (fun i : Fin m ↦ if i = j then (1 : ℝ) else 0)
      (fun i : Fin m ↦ if i = j then (-1 : ℝ) else 0) r := rfl

@[simp, grind =] theorem boxConstraintMatrix_castAdd (m : ℕ) (i j : Fin m) :
    boxConstraintMatrix m (Fin.castAdd m i) j = if i = j then 1 else 0 := by
  rw [boxConstraintMatrix_def, Matrix.of_apply, Fin.addCases_left]

theorem boxConstraintMatrix_natAdd (m : ℕ) (i j : Fin m) :
    boxConstraintMatrix m (Fin.natAdd m i) j = if i = j then -1 else 0 := by
  rw [boxConstraintMatrix_def, Matrix.of_apply, Fin.addCases_right]

@[simp, grind =] theorem boxConstraintMatrix_addNat (m : ℕ) (i j : Fin m) :
    boxConstraintMatrix m (i.addNat m) j = if i = j then -1 else 0 := by
  rw [← Fin.natAdd_eq_addNat, boxConstraintMatrix_natAdd]

/-- Action of `boxConstraintMatrix m` on `p : Fin m → ℝ`: `Fin.append p (-p)`. -/
@[simp, grind =] theorem boxConstraintMatrix_mulVec {m : ℕ} (p : Fin m → ℝ) :
    boxConstraintMatrix m *ᵥ p = Fin.append p (-p) := by
  ext r; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
  · simp [Matrix.mulVec, dotProduct]
  · rw [Fin.append_right]; simp [Matrix.mulVec, dotProduct]

/-- Action of `(boxConstraintMatrix m)ᵀ` on dual multipliers `lam : Fin (m + m) → ℝ`. -/
theorem transpose_boxConstraintMatrix_mulVec_apply {m : ℕ} (lam : Fin (m + m) → ℝ) (j : Fin m) :
    ((boxConstraintMatrix m)ᵀ *ᵥ lam) j = lam (Fin.castAdd m j) - lam (Fin.natAdd m j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Fin.sum_univ_add]
  simp [sub_eq_add_neg]

/-- Stacked right-hand side vector `Fin.append (rho + pBar) (rho - pBar)`. -/
def boxConstraintRHS {m : ℕ} (pBar rho : Fin m → ℝ) : Fin (m + m) → ℝ :=
  Fin.append (rho + pBar) (rho - pBar)

theorem boxConstraintRHS_def {m : ℕ} (pBar rho : Fin m → ℝ) :
    boxConstraintRHS pBar rho = Fin.append (rho + pBar) (rho - pBar) := rfl

@[simp, grind =] theorem boxConstraintRHS_castAdd {m : ℕ} (pBar rho : Fin m → ℝ) (i : Fin m) :
    boxConstraintRHS pBar rho (Fin.castAdd m i) = rho i + pBar i := by
  rw [boxConstraintRHS_def, Fin.append_left]; rfl

theorem boxConstraintRHS_natAdd {m : ℕ} (pBar rho : Fin m → ℝ) (i : Fin m) :
    boxConstraintRHS pBar rho (Fin.natAdd m i) = rho i - pBar i := by
  rw [boxConstraintRHS_def, Fin.append_right]; rfl

@[simp, grind =] theorem boxConstraintRHS_addNat {m : ℕ} (pBar rho : Fin m → ℝ) (i : Fin m) :
    boxConstraintRHS pBar rho (i.addNat m) = rho i - pBar i := by
  rw [← Fin.natAdd_eq_addNat, boxConstraintRHS_natAdd]

/-- Polyhedral representation of `boxAmbiguitySet pBar rho` with `m₀ = 0`. -/
theorem boxAmbiguitySet_eq_polyhedralAmbiguitySet {m : ℕ} (pBar rho : Fin m → ℝ) :
    boxAmbiguitySet pBar rho =
      polyhedralAmbiguitySet (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ) (![] : Fin 0 → ℝ)
        (boxConstraintMatrix m) (boxConstraintRHS pBar rho) := by
  ext p; rw [mem_boxAmbiguitySet_iff, mem_polyhedralAmbiguitySet_iff, boxConstraintMatrix_mulVec]
  refine and_congr_right fun _ ↦ ?_
  have hA₀ : (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ) *ᵥ p = ![] := Subsingleton.elim _ _
  rw [and_iff_right hA₀, Pi.le_def]
  constructor
  · intro habs r; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) r
    · simp only [Fin.append_left, boxConstraintRHS_castAdd]
      linarith [(abs_sub_le_iff.mp (habs j)).1]
    · simp only [Fin.append_right, Pi.neg_apply, boxConstraintRHS_natAdd]
      linarith [(abs_sub_le_iff.mp (habs j)).2]
  · intro hle j; have h1 := hle (Fin.castAdd m j); have h2 := hle (Fin.natAdd m j)
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply,
      boxConstraintRHS_castAdd, boxConstraintRHS_natAdd] at h1 h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Any nominal distribution `pBar ∈ Optimization.probSimplex m` belongs to
`boxAmbiguitySet pBar rho` when `∀ j, 0 ≤ rho j`. -/
theorem self_mem_boxAmbiguitySet {m : ℕ} {pBar rho : Fin m → ℝ}
    (hpBar : pBar ∈ Optimization.probSimplex m) (hrho : ∀ j, 0 ≤ rho j) :
    pBar ∈ boxAmbiguitySet pBar rho := ⟨hpBar, fun j ↦ by simpa using hrho j⟩

/-- Dual objective specialized to `boxAmbiguitySet pBar rho`. -/
noncomputable def boxPortfolioDualObj {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (pBar rho : Fin m → ℝ) (z : (Fin n → ℝ) × (Fin (m + m) → ℝ)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j ↦ scenarioLogReturn x z.1 j + ((boxConstraintMatrix m)ᵀ *ᵥ z.2) j) -
    dotProduct z.2 (boxConstraintRHS pBar rho)

theorem boxPortfolioDualObj_def {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (pBar rho : Fin m → ℝ) :
    boxPortfolioDualObj hm x pBar rho = fun z ↦ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j ↦ scenarioLogReturn x z.1 j + ((boxConstraintMatrix m)ᵀ *ᵥ z.2) j) -
        dotProduct z.2 (boxConstraintRHS pBar rho) := rfl

@[simp, grind =] theorem boxPortfolioDualObj_apply {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (pBar rho : Fin m → ℝ) (z : (Fin n → ℝ) × (Fin (m + m) → ℝ)) :
    boxPortfolioDualObj hm x pBar rho z = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j ↦ scenarioLogReturn x z.1 j + ((boxConstraintMatrix m)ᵀ *ᵥ z.2) j) -
        dotProduct z.2 (boxConstraintRHS pBar rho) := rfl

private lemma boxPortfolioDualObj_eq_robustPortfolioDualObj {m n : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → ℝ) (pBar rho : Fin m → ℝ) (K : Fin n → ℝ) (v : Fin 0 → ℝ)
    (lam : Fin (m + m) → ℝ) :
    boxPortfolioDualObj hm x pBar rho (K, lam) = robustPortfolioDualObj hm x
      (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ) (![] : Fin 0 → ℝ)
      (boxConstraintMatrix m) (boxConstraintRHS pBar rho) (K, v, lam) := by
  rw [boxPortfolioDualObj_apply, robustPortfolioDualObj_apply, worstCaseDualObj_apply]
  have hv0 : dotProduct v (![] : Fin 0 → ℝ) = 0 := by simp [dotProduct]
  have hA₀v : ∀ j : Fin m, ((Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ)ᵀ *ᵥ v) j = 0 :=
    fun _ ↦ by simp [Matrix.mulVec, dotProduct]
  simp only [hv0, hA₀v, add_zero, sub_zero]

/-- Feasible set `{ (K, lam) | K ∈ Kset ∧ ∀ r, 0 ≤ lam r }` for the box-specialized dual. -/
def boxPortfolioDualFeasible {n m : ℕ} (Kset : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) × (Fin (m + m) → ℝ)) := {z | z.1 ∈ Kset ∧ ∀ r, 0 ≤ z.2 r}

theorem boxPortfolioDualFeasible_def {n m : ℕ} (Kset : Set (Fin n → ℝ)) :
    boxPortfolioDualFeasible (m := m) Kset = {z | z.1 ∈ Kset ∧ ∀ r, 0 ≤ z.2 r} := rfl

@[simp, grind =] theorem mem_boxPortfolioDualFeasible_iff {n m : ℕ} {Kset : Set (Fin n → ℝ)}
    {z : (Fin n → ℝ) × (Fin (m + m) → ℝ)} :
    z ∈ boxPortfolioDualFeasible (m := m) Kset ↔ z.1 ∈ Kset ∧ ∀ r, 0 ≤ z.2 r := Iff.rfl

/-- Pointwise inner duality identity for `worstCaseLogGrowth` over a nonempty
`boxAmbiguitySet pBar rho`. -/
theorem worstCaseLogGrowth_boxAmbiguitySet_eq_sSup {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    {pBar rho : Fin m → ℝ} (hPne : (boxAmbiguitySet pBar rho).Nonempty) (K : Fin n → ℝ) :
    worstCaseLogGrowth x (boxAmbiguitySet pBar rho) K =
      sSup ((fun lam : Fin (m + m) → ℝ ↦ boxPortfolioDualObj hm x pBar rho (K, lam)) ''
        {lam | ∀ r, 0 ≤ lam r}) := by
  rw [boxAmbiguitySet_eq_polyhedralAmbiguitySet] at hPne ⊢
  rw [worstCaseLogGrowth_eq_sSup_dual hm x hPne K]; congr 1; ext val; constructor
  · rintro ⟨⟨v, lam⟩, hlam, rfl⟩
    exact ⟨lam, hlam, boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho K v lam⟩
  · rintro ⟨lam, hlam, rfl⟩; exact ⟨(![], lam), hlam,
      (boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho K ![] lam).symm⟩

/-- Exact maximizer equivalence for `boxAmbiguitySet pBar rho`. -/
theorem isMaxOn_boxAmbiguitySet_iff_exists_dual_isMaxOn {m n : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → ℝ) {pBar rho : Fin m → ℝ} (hPne : (boxAmbiguitySet pBar rho).Nonempty)
    {Kset : Set (Fin n → ℝ)} {Kstar : Fin n → ℝ} (hKstar : Kstar ∈ Kset) :
    IsMaxOn (worstCaseLogGrowth x (boxAmbiguitySet pBar rho)) Kset Kstar ↔
      ∃ lamStar : Fin (m + m) → ℝ, (Kstar, lamStar) ∈ boxPortfolioDualFeasible Kset ∧
        IsMaxOn (boxPortfolioDualObj hm x pBar rho)
          (boxPortfolioDualFeasible Kset) (Kstar, lamStar) ∧
        boxPortfolioDualObj hm x pBar rho (Kstar, lamStar) =
          worstCaseLogGrowth x (boxAmbiguitySet pBar rho) Kstar := by
  have hPne' : (polyhedralAmbiguitySet (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ) (![] : Fin 0 → ℝ)
      (boxConstraintMatrix m) (boxConstraintRHS pBar rho)).Nonempty := by
    rwa [← boxAmbiguitySet_eq_polyhedralAmbiguitySet]
  rw [boxAmbiguitySet_eq_polyhedralAmbiguitySet,
    isMaxOn_worstCaseLogGrowth_iff_exists_dual_isMaxOn hm x hPne' hKstar]
  constructor
  · rintro ⟨vStar, lamStar, ⟨hK, hlam⟩, hmax, hEq⟩; refine ⟨lamStar, ⟨hK, hlam⟩, fun z hz ↦ ?_, ?_⟩
    · have hz' := mem_boxPortfolioDualFeasible_iff.mp hz
      have h : robustPortfolioDualObj hm x (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ)
            (![] : Fin 0 → ℝ) (boxConstraintMatrix m) (boxConstraintRHS pBar rho) (z.1, ![], z.2) ≤
          robustPortfolioDualObj hm x (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ)
            (![] : Fin 0 → ℝ) (boxConstraintMatrix m) (boxConstraintRHS pBar rho)
            (Kstar, vStar, lamStar) := hmax ⟨hz'.1, hz'.2⟩
      change boxPortfolioDualObj hm x pBar rho z ≤
        boxPortfolioDualObj hm x pBar rho (Kstar, lamStar)
      have hzEq := boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho z.1 ![] z.2
      have hKeq := boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho Kstar vStar lamStar
      have hz0 : boxPortfolioDualObj hm x pBar rho z =
          boxPortfolioDualObj hm x pBar rho (z.1, z.2) := rfl; linarith
    · rwa [boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho Kstar vStar lamStar]
  · rintro ⟨lamStar, ⟨hK, hlam⟩, hmax, hEq⟩; refine ⟨![], lamStar, ⟨hK, hlam⟩, fun z hz ↦ ?_, ?_⟩
    · have hz' := mem_robustPortfolioDualFeasible_iff.mp hz
      have h : boxPortfolioDualObj hm x pBar rho (z.1, z.2.2) ≤
          boxPortfolioDualObj hm x pBar rho (Kstar, lamStar) := hmax ⟨hz'.1, hz'.2⟩
      change robustPortfolioDualObj hm x (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ)
            (![] : Fin 0 → ℝ) (boxConstraintMatrix m) (boxConstraintRHS pBar rho) z ≤
          robustPortfolioDualObj hm x (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ)
            (![] : Fin 0 → ℝ) (boxConstraintMatrix m) (boxConstraintRHS pBar rho)
            (Kstar, ![], lamStar)
      have hzEq := boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho z.1 z.2.1 z.2.2
      have hKeq := boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho Kstar ![] lamStar
      linarith
    · rwa [← boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho Kstar ![] lamStar]

/-- Concavity of `boxPortfolioDualObj` on `boxPortfolioDualFeasible Kset`. -/
theorem concaveOn_boxPortfolioDualObj {m n : ℕ} (hm : 0 < m)
    {x : Fin m → Fin n → ℝ} (pBar rho : Fin m → ℝ) {Kset : Set (Fin n → ℝ)}
    (hKconv : Convex ℝ Kset) (hsolv : IsStrictlySolventOn x Kset) :
    ConcaveOn ℝ (boxPortfolioDualFeasible Kset) (boxPortfolioDualObj hm x pBar rho) := by
  have hconc := concaveOn_robustPortfolioDualObj hm
    (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ) (![] : Fin 0 → ℝ)
    (boxConstraintMatrix m) (boxConstraintRHS pBar rho) hKconv hsolv
  refine ⟨fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ⟨hKconv hz₁.1 hz₂.1 ha hb hab,
    fun r ↦ add_nonneg (mul_nonneg ha (hz₁.2 r)) (mul_nonneg hb (hz₂.2 r))⟩,
    fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hm₁ : (z₁.1, (![] : Fin 0 → ℝ), z₁.2) ∈ robustPortfolioDualFeasible Kset := ⟨hz₁.1, hz₁.2⟩
  have hm₂ : (z₂.1, (![] : Fin 0 → ℝ), z₂.2) ∈ robustPortfolioDualFeasible Kset := ⟨hz₂.1, hz₂.2⟩
  have h := hconc.2 hm₁ hm₂ ha hb hab; simp only [smul_eq_mul] at h ⊢
  have h1 := boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho z₁.1 ![] z₁.2
  have h2 := boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho z₂.1 ![] z₂.2
  have h3 : boxPortfolioDualObj hm x pBar rho (a • z₁.1 + b • z₂.1, a • z₁.2 + b • z₂.2) =
      robustPortfolioDualObj hm x (Matrix.of ![]) ![] (boxConstraintMatrix m)
        (boxConstraintRHS pBar rho) (a • (z₁.1, (![] : Fin 0 → ℝ), z₁.2) +
          b • (z₂.1, (![] : Fin 0 → ℝ), z₂.2)) :=
    boxPortfolioDualObj_eq_robustPortfolioDualObj hm x pBar rho
      (a • z₁.1 + b • z₂.1) (a • (![] : Fin 0 → ℝ) + b • ![]) (a • z₁.2 + b • z₂.2)
  rw [← h1, ← h2, ← h3] at h; exact h

/-- Relative box ambiguity set `boxAmbiguitySet pBar (γ • pBar)`. -/
def relativeBoxAmbiguitySet {m : ℕ} (pBar : Fin m → ℝ) (γ : ℝ) : Set (Fin m → ℝ) :=
  boxAmbiguitySet pBar (γ • pBar)

theorem relativeBoxAmbiguitySet_def {m : ℕ} (pBar : Fin m → ℝ) (γ : ℝ) :
    relativeBoxAmbiguitySet pBar γ = boxAmbiguitySet pBar (γ • pBar) := rfl

@[simp, grind =] theorem mem_relativeBoxAmbiguitySet_iff {m : ℕ} {pBar : Fin m → ℝ} {γ : ℝ}
    {p : Fin m → ℝ} : p ∈ relativeBoxAmbiguitySet pBar γ ↔
      p ∈ Optimization.probSimplex m ∧ ∀ j, |p j - pBar j| ≤ γ * pBar j := by
  rw [relativeBoxAmbiguitySet_def, mem_boxAmbiguitySet_iff]; simp only [Pi.smul_apply, smul_eq_mul]

/-- Right-hand side identity `Fin.append ((γ + 1) • pBar) ((γ - 1) • pBar)` for relative-box
ambiguity sets. -/
theorem boxConstraintRHS_relative {m : ℕ} (pBar : Fin m → ℝ) (γ : ℝ) :
    boxConstraintRHS pBar (γ • pBar) = Fin.append ((γ + 1) • pBar) ((γ - 1) • pBar) := by
  rw [boxConstraintRHS_def]
  congr 1 <;> ext j <;> simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Nominal distribution `pBar ∈ Optimization.probSimplex m` lies in
`relativeBoxAmbiguitySet pBar γ` whenever `0 ≤ γ`. -/
theorem self_mem_relativeBoxAmbiguitySet {m : ℕ} {pBar : Fin m → ℝ} {γ : ℝ}
    (hpBar : pBar ∈ Optimization.probSimplex m) (hγ : 0 ≤ γ) :
    pBar ∈ relativeBoxAmbiguitySet pBar γ := by
  obtain ⟨hp_nn, _⟩ := Optimization.mem_probSimplex_iff.mp hpBar
  exact self_mem_boxAmbiguitySet hpBar fun j ↦ mul_nonneg hγ (hp_nn j)

end Papers.arxiv_2202_03858
