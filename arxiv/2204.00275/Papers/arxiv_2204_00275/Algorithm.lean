module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kay Barshad, Aviv Gibali, and Simeon Reich, "Unrestricted Douglas-Rachford algorithms for solving
convex feasibility problems in Hilbert space", arXiv:2204.00275 (staged source arXiv051122.tex),
https://arxiv.org/abs/2204.00275. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Defs
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.DouglasRachford
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Opial
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.UnrestrictedProduct

/-!
# Unrestricted Douglas–Rachford Algorithm and Auxiliary Lemmata

This module defines the algorithmic objects from Section 2 of Barshad–Gibali–Reich
(`arXiv:2204.00275`, `arXiv051122.tex`) and proves the Section 4
auxiliary lemmata.

## Main declarations

- `UnrestrictedDouglasRachford.shiftedFamily`, `UnrestrictedDouglasRachford.shiftedFamily_def`,
  `UnrestrictedDouglasRachford.shiftedFamily_apply`: the shifted $r$-set family
  $C_{m,r}(n)(j) := C_{f((r-1)n + j)}$.
- `UnrestrictedDouglasRachford.unrestrictedDRStep`,
  `UnrestrictedDouglasRachford.unrestrictedDRStep_def`,
  `UnrestrictedDouglasRachford.unrestrictedDRStep_apply`,
  `UnrestrictedDouglasRachford.unrestrictedDRStep_congr_shiftedFamily`,
  `UnrestrictedDouglasRachford.lipschitzWith_one_unrestrictedDRStep`: the unrestricted $r$-set DR
  step operator $S_n := \mathcal{T}_{\{C_{m,r}(n)(j)\}}$.
- `UnrestrictedDouglasRachford.unrestrictedDRSeq`,
  `UnrestrictedDouglasRachford.unrestrictedDRSeq_def`,
  `UnrestrictedDouglasRachford.unrestrictedDRSeq_zero`,
  `UnrestrictedDouglasRachford.unrestrictedDRSeq_succ`,
  `UnrestrictedDouglasRachford.unrestrictedDRSeq_succ_eq_unrestrictedProd`: the unrestricted DR
  sequence $x_{n} := S_{n-1}(x_{n-1})$.
- `UnrestrictedDouglasRachford.compositeUnrestrictedDR`,
  `UnrestrictedDouglasRachford.compositeUnrestrictedDR_def`,
  `UnrestrictedDouglasRachford.compositeUnrestrictedDR_zero`,
  `UnrestrictedDouglasRachford.compositeUnrestrictedDR_succ`,
  `UnrestrictedDouglasRachford.lipschitzWith_one_compositeUnrestrictedDR`: the composite
  unrestricted DR operator $Q := S_{j_f} \cdots S_0$.
- `UnrestrictedDouglasRachford.altUnrestrictedDRSeq`,
  `UnrestrictedDouglasRachford.altUnrestrictedDRSeq_def`,
  `UnrestrictedDouglasRachford.altUnrestrictedDRSeq_zero`,
  `UnrestrictedDouglasRachford.altUnrestrictedDRSeq_succ`: the alternative unrestricted DR sequence
  $y_n := Q(y_{n-1})$.
- `UnrestrictedDouglasRachford.rSetDR_averaged_and_stronglyNonexpansive`,
  `UnrestrictedDouglasRachford.unrestrictedDRStep_averaged_and_stronglyNonexpansive`,
  `UnrestrictedDouglasRachford.compositeUnrestrictedDR_averaged_and_stronglyNonexpansive`:
  averagedness and strong nonexpansiveness of $\mathcal{T}_{\{C_i\}}$, $S_n$, and $Q$.
- `UnrestrictedDouglasRachford.iInter_subset_iInter_fixedPoints_unrestrictedDRStep`,
  `UnrestrictedDouglasRachford.iInter_eq_iInter_fixedPoints_unrestrictedDRStep`,
  `UnrestrictedDouglasRachford.iInter_eq_iInter_fixedPoints_of_surjective`,
  `UnrestrictedDouglasRachford.fixedPoints_compositeUnrestrictedDR_eq_iInter`: fixed-point
  identifications for $\{S_n\}_{n \ge 0}$, $\{S_n\}_{n=0}^{j_f}$, and $Q$.
- `UnrestrictedDouglasRachford.extractBlock_of_isQuasiPeriodic`,
  `UnrestrictedDouglasRachford.finComp_tendsto_toWeakSpace_of_isStronglyNonexpansive`,
  `UnrestrictedDouglasRachford.weakCluster_mem_fixedPoints_of_isQuasiPeriodic`: Dye–Reich auxiliary
  lemmata.

## Source correspondence

Anchored to `arXiv051122.tex`:
- Section 2: equations `\eqref{eq:-5}` (`shiftedFamily`), `\eqref{eq:-3}`
  (`unrestrictedDRStep`), `\eqref{eq:}` (`unrestrictedDRSeq`), `\eqref{eq:-4}`
  (`compositeUnrestrictedDR`), `\eqref{eq:-1}` (`altUnrestrictedDRSeq`).
- Section 4:
  - : `rSetDR_averaged_and_stronglyNonexpansive`,
    `unrestrictedDRStep_averaged_and_stronglyNonexpansive`,
    `compositeUnrestrictedDR_averaged_and_stronglyNonexpansive`.
  - : `iInter_subset_iInter_fixedPoints_unrestrictedDRStep`,
    `iInter_eq_iInter_fixedPoints_unrestrictedDRStep`,
    `fixedPoints_compositeUnrestrictedDR_eq_iInter`.
  - : `extractBlock_of_isQuasiPeriodic`.
  - : `finComp_tendsto_toWeakSpace_of_isStronglyNonexpansive`.
  - : `weakCluster_mem_fixedPoints_of_isQuasiPeriodic`.

## Formalization Notes

None in the definitions and auxiliary lemmata of this module.
-/

@[expose] public section

open Filter Topology Bornology PaperLib.StronglyNonexpansive

namespace UnrestrictedDouglasRachford

section AlgorithmDefs

/-- The shifted $r$-tuple of sets $C_{m,r}(n)(j) := C_{f((r-1)n + j)}$ for $j \in \mathrm{Fin}\, r$
(corresponding to 1-based $C_{f((r-1)n + j - 1)}$). -/
def shiftedFamily {E : Type*} {m : ℕ} (C : Fin m → Set E) (f : ℕ → Fin m) (r n : ℕ) :
    Fin r → Set E :=
  fun j ↦ C (f ((r - 1) * n + j.1))

/-- Definitional equality for `shiftedFamily`. -/
theorem shiftedFamily_def {E : Type*} {m : ℕ} (C : Fin m → Set E) (f : ℕ → Fin m) (r n : ℕ) :
    shiftedFamily C f r n = fun j ↦ C (f ((r - 1) * n + j.1)) :=
  rfl

/-- Pointwise evaluation of `shiftedFamily`. -/
@[simp, grind =]
theorem shiftedFamily_apply {E : Type*} {m : ℕ} (C : Fin m → Set E) (f : ℕ → Fin m) (r n : ℕ)
    (j : Fin r) :
    shiftedFamily C f r n j = C (f ((r - 1) * n + j.1)) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The $n$-th unrestricted $r$-set Douglas–Rachford operator
$S_n := \mathcal{T}_{\{C_{m,r}(n)(j)\}_{j=0}^{r-1}}$. -/
noncomputable def unrestrictedDRStep {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r n : ℕ) : E → E :=
  rSetDouglasRachford r (shiftedFamily C f r n)
    (fun _ ↦ hne _) (fun _ ↦ hcl _) (fun _ ↦ hconv _)

/-- Definitional equality for `unrestrictedDRStep`. -/
theorem unrestrictedDRStep_def {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r n : ℕ) :
    unrestrictedDRStep C hne hcl hconv f r n =
      rSetDouglasRachford r (shiftedFamily C f r n)
        (fun _ ↦ hne _) (fun _ ↦ hcl _) (fun _ ↦ hconv _) :=
  rfl

/-- Pointwise evaluation of `unrestrictedDRStep`. -/
theorem unrestrictedDRStep_apply {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r n : ℕ) (x : E) :
    unrestrictedDRStep C hne hcl hconv f r n x =
      rSetDouglasRachford r (shiftedFamily C f r n)
        (fun _ ↦ hne _) (fun _ ↦ hcl _) (fun _ ↦ hconv _) x :=
  rfl

/-- Equal shifted families produce equal `unrestrictedDRStep` operators. -/
theorem unrestrictedDRStep_congr_shiftedFamily {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ) {n₁ n₂ : ℕ}
    (h : shiftedFamily C f r n₁ = shiftedFamily C f r n₂) :
    unrestrictedDRStep C hne hcl hconv f r n₁ =
      unrestrictedDRStep C hne hcl hconv f r n₂ := by
  have aux : ∀ (D₁ D₂ : Fin r → Set E)
      (hne₁ : ∀ j, (D₁ j).Nonempty) (hne₂ : ∀ j, (D₂ j).Nonempty)
      (hcl₁ : ∀ j, IsClosed (D₁ j)) (hcl₂ : ∀ j, IsClosed (D₂ j))
      (hconv₁ : ∀ j, Convex ℝ (D₁ j)) (hconv₂ : ∀ j, Convex ℝ (D₂ j)),
      D₁ = D₂ →
        rSetDouglasRachford r D₁ hne₁ hcl₁ hconv₁ =
          rSetDouglasRachford r D₂ hne₂ hcl₂ hconv₂ := by
    rintro D₁ _ hne₁ hne₂ hcl₁ hcl₂ hconv₁ hconv₂ rfl
    rfl
  exact aux _ _ _ _ _ _ _ _ h

/-- Every unrestricted $r$-set DR step operator $S_n$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_unrestrictedDRStep {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r n : ℕ) :
    LipschitzWith 1 (unrestrictedDRStep C hne hcl hconv f r n) :=
  (isAveraged_one_half_rSetDouglasRachford r (shiftedFamily C f r n) _ _ _).lipschitzWith_one

/-- The unrestricted DR iterate sequence $(x_n)_{n \ge 0}$ initialized at $x_0$ and updated by
$x_{n+1} = S_n(x_n)$. -/
noncomputable def unrestrictedDRSeq {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ) (x₀ : E) : ℕ → E :=
  stepSeq x₀ (unrestrictedDRStep C hne hcl hconv f r)

/-- Definitional equality for `unrestrictedDRSeq`. -/
theorem unrestrictedDRSeq_def {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ) (x₀ : E) :
    unrestrictedDRSeq C hne hcl hconv f r x₀ =
      stepSeq x₀ (unrestrictedDRStep C hne hcl hconv f r) :=
  rfl

/-- Initial term of `unrestrictedDRSeq`. -/
@[simp, grind =]
theorem unrestrictedDRSeq_zero {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ) (x₀ : E) :
    unrestrictedDRSeq C hne hcl hconv f r x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `unrestrictedDRSeq`. -/
@[simp, grind =]
theorem unrestrictedDRSeq_succ {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ) (x₀ : E) (n : ℕ) :
    unrestrictedDRSeq C hne hcl hconv f r x₀ (n + 1) =
      unrestrictedDRStep C hne hcl hconv f r n (unrestrictedDRSeq C hne hcl hconv f r x₀ n) :=
  rfl

/-- Identification of $x_{n+1}$ with the unrestricted product of a family $\{T_\alpha\}$
realizing $S_n = T_{h(n)}$. -/
theorem unrestrictedDRSeq_succ_eq_unrestrictedProd {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ) (x₀ : E) {ι : Type*} (T : ι → E → E) (h : ℕ → ι)
    (hS : ∀ n : ℕ, unrestrictedDRStep C hne hcl hconv f r n = T (h n)) (n : ℕ) :
    unrestrictedDRSeq C hne hcl hconv f r x₀ (n + 1) = unrestrictedProd T h n x₀ := by
  induction n with
  | zero =>
    rw [unrestrictedDRSeq_succ, unrestrictedDRSeq_zero, unrestrictedProd_zero, hS 0]
  | succ n ih =>
    rw [unrestrictedDRSeq_succ, unrestrictedProd_succ, Function.comp_apply, ih, hS (n + 1)]

/-- The composite unrestricted DR operator $Q := S_{j_f} \circ \dots \circ S_0$. -/
noncomputable def compositeUnrestrictedDR {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) : E → E :=
  finComp (j_f + 1) (fun n : Fin (j_f + 1) ↦ unrestrictedDRStep C hne hcl hconv f r n.1)

/-- Definitional equality for `compositeUnrestrictedDR`. -/
theorem compositeUnrestrictedDR_def {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) :
    compositeUnrestrictedDR C hne hcl hconv f r j_f =
      finComp (j_f + 1) (fun n : Fin (j_f + 1) ↦ unrestrictedDRStep C hne hcl hconv f r n.1) :=
  rfl

/-- Base case $j_f = 0$ of `compositeUnrestrictedDR`: $Q = S_0$. -/
@[simp]
theorem compositeUnrestrictedDR_zero {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r : ℕ) (x : E) :
    compositeUnrestrictedDR C hne hcl hconv f r 0 x =
      unrestrictedDRStep C hne hcl hconv f r 0 x :=
  rfl

/-- Recursive decomposition of `compositeUnrestrictedDR` at $j_f + 1$. -/
@[simp]
theorem compositeUnrestrictedDR_succ {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) :
    compositeUnrestrictedDR C hne hcl hconv f r (j_f + 1) =
      unrestrictedDRStep C hne hcl hconv f r (j_f + 1) ∘
        compositeUnrestrictedDR C hne hcl hconv f r j_f :=
  rfl

/-- The composite unrestricted DR operator $Q$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_compositeUnrestrictedDR {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) :
    LipschitzWith 1 (compositeUnrestrictedDR C hne hcl hconv f r j_f) :=
  lipschitzWith_one_finComp (j_f + 1) _ fun i ↦
    lipschitzWith_one_unrestrictedDRStep C hne hcl hconv f r i.1

/-- The alternative unrestricted DR sequence $y_n := Q^n(y_0)$. -/
noncomputable def altUnrestrictedDRSeq {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) (y₀ : E) (n : ℕ) : E :=
  (compositeUnrestrictedDR C hne hcl hconv f r j_f)^[n] y₀

/-- Definitional equality for `altUnrestrictedDRSeq`. -/
theorem altUnrestrictedDRSeq_def {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) (y₀ : E) (n : ℕ) :
    altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ n =
      (compositeUnrestrictedDR C hne hcl hconv f r j_f)^[n] y₀ :=
  rfl

/-- Initial term of `altUnrestrictedDRSeq`. -/
@[simp, grind =]
theorem altUnrestrictedDRSeq_zero {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) (y₀ : E) :
    altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ 0 = y₀ :=
  rfl

/-- Recursive step of `altUnrestrictedDRSeq`. -/
@[simp, grind =]
theorem altUnrestrictedDRSeq_succ {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) (y₀ : E) (n : ℕ) :
    altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ (n + 1) =
      compositeUnrestrictedDR C hne hcl hconv f r j_f
        (altUnrestrictedDRSeq C hne hcl hconv f r j_f y₀ n) := by
  rw [altUnrestrictedDRSeq_def, altUnrestrictedDRSeq_def, Function.iterate_succ_apply']

end AlgorithmDefs

section AuxiliaryResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Averagedness and strong nonexpansiveness of the $r$-set DR operator**: the $r$-set DR
operator $\mathcal{T}_{\{C_i\}_{i=0}^{r-1}}$ is $(1/2)$-averaged and strongly nonexpansive. -/
theorem rSetDR_averaged_and_stronglyNonexpansive (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    IsAveraged (1 / 2 : ℝ) (rSetDouglasRachford r C hne hcl hconv) ∧
      IsStronglyNonexpansive (rSetDouglasRachford r C hne hcl hconv) :=
  ⟨isAveraged_one_half_rSetDouglasRachford r C hne hcl hconv,
    isStronglyNonexpansive_rSetDouglasRachford r C hne hcl hconv⟩

/-- **Averagedness and strong nonexpansiveness of unrestricted DR steps**: each unrestricted DR
step operator $S_n$ is $(1/2)$-averaged and strongly nonexpansive. -/
theorem unrestrictedDRStep_averaged_and_stronglyNonexpansive {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r n : ℕ) :
    IsAveraged (1 / 2 : ℝ) (unrestrictedDRStep C hne hcl hconv f r n) ∧
      IsStronglyNonexpansive (unrestrictedDRStep C hne hcl hconv f r n) :=
  rSetDR_averaged_and_stronglyNonexpansive r (shiftedFamily C f r n) _ _ _

/-- **Averagedness and strong nonexpansiveness of the composite DR operator**: the composite
unrestricted DR operator $Q$ is averaged for some $\alpha \in (0, 1)$ and strongly
nonexpansive. -/
theorem compositeUnrestrictedDR_averaged_and_stronglyNonexpansive {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) :
    (∃ a ∈ Set.Ioo (0 : ℝ) 1, IsAveraged a (compositeUnrestrictedDR C hne hcl hconv f r j_f)) ∧
      IsStronglyNonexpansive (compositeUnrestrictedDR C hne hcl hconv f r j_f) := by
  obtain ⟨a, ha, havg⟩ := isAveraged_finComp (Nat.succ_pos j_f) (fun _ ↦ 1 / 2)
    (fun n : Fin (j_f + 1) ↦ unrestrictedDRStep C hne hcl hconv f r n.1)
    fun n ↦ (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f r n.1).1
  rw [← compositeUnrestrictedDR_def] at havg
  exact ⟨⟨a, ha, havg⟩, havg.isStronglyNonexpansive⟩

/-- **Common fixed-point inclusions for unrestricted DR steps**: the intersection $\bigcap_i C_i$
is contained in $\bigcap_{n=0}^{\infty} \mathrm{Fix}(S_n)$, which in turn is contained in
$\bigcap_{n=0}^{j_f} \mathrm{Fix}(S_n)$. -/
theorem iInter_subset_iInter_fixedPoints_unrestrictedDRStep {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (f : ℕ → Fin m) (r j_f : ℕ) :
    (⋂ i : Fin m, C i) ⊆
        (⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) ∧
      (⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) ⊆
        (⋂ n ∈ Set.Icc 0 j_f, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · intro z hz
    rw [Set.mem_iInter] at hz ⊢
    intro n
    rw [unrestrictedDRStep_def]
    refine iInter_subset_fixedPoints_rSetDouglasRachford r (shiftedFamily C f r n) _ _ _ ?_
    rw [Set.mem_iInter]
    intro j
    exact hz (f ((r - 1) * n + j.1))
  · rw [Set.mem_iInter] at hz ⊢
    intro n
    rw [Set.mem_iInter]
    intro _
    exact hz n

private lemma mem_set_of_mem_fixedPoints_unrestrictedDRStep {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {f : ℕ → Fin m} {r : ℕ} (hr : 1 < r)
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) {z : E} (j : ℕ)
    (hzN : z ∈ Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r (j / (r - 1)))) :
    z ∈ C (f j) := by
  have hr1 : 0 < r - 1 := by omega
  let N : ℕ := j / (r - 1)
  let k : ℕ := j % (r - 1)
  have hk_lt : k < r := (Nat.mod_lt j hr1).trans (by omega)
  have hj_eq : (r - 1) * N + k = j := Nat.div_add_mod j (r - 1)
  have hintN : (interior (⋂ q : Fin r, shiftedFamily C f r N q)).Nonempty := by
    refine hint.mono (interior_mono fun y hy ↦ Set.mem_iInter.mpr fun _ ↦ ?_)
    exact Set.mem_iInter.mp hy _
  have hfixN := fixedPoints_rSetDouglasRachford_eq_iInter r (shiftedFamily C f r N)
    (fun _ ↦ hne _) (fun _ ↦ hcl _) (fun _ ↦ hconv _) hintN
  rw [unrestrictedDRStep_def, hfixN, Set.mem_iInter] at hzN
  have hmem := hzN ⟨k, hk_lt⟩
  rwa [shiftedFamily_apply, hj_eq] at hmem

/-- Common fixed points of all step operators $\{S_n\}_{n \ge 0}$ coincide with $\bigcap_i C_i$
whenever $r > 1$, $f$ is surjective, and $\mathrm{int}(\bigcap_i C_i) \ne \emptyset$. -/
theorem iInter_eq_iInter_fixedPoints_of_surjective {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {f : ℕ → Fin m} (hf : Function.Surjective f) {r : ℕ} (hr : 1 < r)
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) :
    (⋂ i : Fin m, C i) =
      (⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) := by
  refine subset_antisymm
    (iInter_subset_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv f r 0).1 ?_
  intro z hz
  rw [Set.mem_iInter] at hz ⊢
  intro p
  obtain ⟨j, rfl⟩ := hf p
  exact mem_set_of_mem_fixedPoints_unrestrictedDRStep C hne hcl hconv hr hint j (hz (j / (r - 1)))

/-- **Common fixed-point identification under nonempty interior**: when $r > 1$,
$f(\{1, \dots, j_f\}) = \mathrm{Fin}\, m$, and $\mathrm{int}(\bigcap_i C_i) \ne \emptyset$, all
three sets $\bigcap_i C_i$, $\bigcap_{n=0}^{\infty} \mathrm{Fix}(S_n)$, and
$\bigcap_{n=0}^{j_f} \mathrm{Fix}(S_n)$ coincide. -/
theorem iInter_eq_iInter_fixedPoints_unrestrictedDRStep {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {f : ℕ → Fin m} {r j_f : ℕ} (hr : 1 < r) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) :
    (⋂ i : Fin m, C i) =
        (⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) ∧
      (⋂ n : ℕ, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) =
        (⋂ n ∈ Set.Icc 0 j_f, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) := by
  have hf : Function.Surjective f := fun p ↦ by
    have hp : p ∈ f '' Set.Icc 1 j_f := hj_f ▸ Set.mem_univ p
    obtain ⟨j, -, hjp⟩ := hp
    exact ⟨j, hjp⟩
  have heq1 := iInter_eq_iInter_fixedPoints_of_surjective C hne hcl hconv hf hr hint
  have hsub2 := (iInter_subset_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv f r j_f).2
  have hsub3 :
      (⋂ n ∈ Set.Icc 0 j_f, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) ⊆
        (⋂ i : Fin m, C i) := by
    intro z hz
    rw [Set.mem_iInter] at hz ⊢
    intro p
    have hp : p ∈ f '' Set.Icc 1 j_f := hj_f ▸ Set.mem_univ p
    obtain ⟨j, hj_mem, rfl⟩ := hp
    have hN_le : j / (r - 1) ≤ j_f := (Nat.div_le_self j (r - 1)).trans hj_mem.2
    have hzN : z ∈ Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r (j / (r - 1))) :=
      Set.mem_iInter.mp (hz (j / (r - 1))) ⟨Nat.zero_le _, hN_le⟩
    exact mem_set_of_mem_fixedPoints_unrestrictedDRStep C hne hcl hconv hr hint j hzN
  refine ⟨heq1, subset_antisymm hsub2 ?_⟩
  rw [← heq1]
  exact hsub3

/-- Under $\mathrm{int}(\bigcap_i C_i) \ne \emptyset$, $r > 1$, and
$f(\{1, \dots, j_f\}) = \mathrm{Fin}\, m$, the fixed points of $Q = S_{j_f} \cdots S_0$ coincide
with $\bigcap_i C_i$. -/
theorem fixedPoints_compositeUnrestrictedDR_eq_iInter {m : ℕ} (C : Fin m → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {f : ℕ → Fin m} {r j_f : ℕ} (hr : 1 < r) (hj_f : f '' Set.Icc 1 j_f = Set.univ)
    (hint : (interior (⋂ i : Fin m, C i)).Nonempty) :
    Function.fixedPoints (compositeUnrestrictedDR C hne hcl hconv f r j_f) = ⋂ i : Fin m, C i := by
  have heq := iInter_eq_iInter_fixedPoints_unrestrictedDRStep C hne hcl hconv hr hj_f hint
  have hne_inter : (⋂ i : Fin m, C i).Nonempty := hint.mono interior_subset
  have hne_steps :
      (⋂ n : Fin (j_f + 1),
        Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n.1)).Nonempty := by
    obtain ⟨z, hz⟩ := hne_inter
    refine ⟨z, Set.mem_iInter.mpr fun n ↦ ?_⟩
    have hz_all := Set.mem_iInter.mp (heq.1.subset hz) n.1
    exact hz_all
  have hfixQ := fixedPoints_finComp (Nat.succ_pos j_f) (fun _ ↦ 1 / 2)
    (fun n : Fin (j_f + 1) ↦ unrestrictedDRStep C hne hcl hconv f r n.1)
    (fun n ↦ (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f r n.1).1)
    hne_steps
  rw [← compositeUnrestrictedDR_def] at hfixQ
  rw [hfixQ]
  have hprefix :
      (⋂ n : Fin (j_f + 1), Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n.1)) =
        (⋂ n ∈ Set.Icc 0 j_f, Function.fixedPoints (unrestrictedDRStep C hne hcl hconv f r n)) := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Icc]
    refine ⟨fun h n hn ↦ h ⟨n, Nat.lt_succ_of_le hn.2⟩, fun h n ↦ h n.1 ⟨Nat.zero_le _, by omega⟩⟩
  rw [hprefix, ← heq.2, ← heq.1]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- **Block extraction for $M$-quasi-periodic schedules**: given an $M$-quasi-periodic surjection
$h : \mathbb{N} \to \mathrm{Fin}\, m$ and a strictly increasing sequence $(n_k)$ with
$n_k \ge n_{k-1} + M$ ($k \ge 1$), extracts a repeated surjection block $l : \mathrm{Fin}\, M \to
\mathrm{Fin}\, m$ factoring $P_{n_{n'_{k+1}}}$ through $P_{n_{n'_k}}$. -/
theorem extractBlock_of_isQuasiPeriodic {m M : ℕ} {h : ℕ → Fin m}
    (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    {n : ℕ → ℕ} (hn_mono : StrictMono n) (hn_gap : ∀ k : ℕ, 1 ≤ k → n (k - 1) + M ≤ n k) :
    ∃ (n' : ℕ → ℕ) (l : Fin M → Fin m),
      StrictMono n' ∧
      Set.range l = Set.univ ∧
      (∀ k : ℕ, ∀ i : Fin M, h (n (n' k) + i.1 + 1) = l i) ∧
      ∀ (T : Fin m → E → E) (k : ℕ),
        unrestrictedProd T h (n (n' (k + 1))) =
          rangeOpProd (fun j ↦ T (h j.toNat)) ((n (n' k) : ℤ) + M + 1) (n (n' (k + 1))) ∘
            finComp M (fun i ↦ T (l i)) ∘
              unrestrictedProd T h (n (n' k)) :=
  exists_strictMono_finSeq_of_isQuasiPeriodic hqp honto hn_mono hn_gap

omit [CompleteSpace E] in
/-- **Finite-product weak-cluster invariance**: if $(v_n)$ is bounded in a real inner product
space, $(T_i)_{i=0}^{m-1}$ are strongly nonexpansive fixing $0$, $v_n \rightharpoonup v$, and
successive prefix norm drops vanish, then $(T_{m-1} \cdots T_0)(v_n) \rightharpoonup v$ and
$v \in \bigcap_i \mathrm{Fix}(T_i)$. -/
theorem finComp_tendsto_toWeakSpace_of_isStronglyNonexpansive
    (m : ℕ) (T : Fin m → E → E)
    (hT : ∀ i : Fin m, IsStronglyNonexpansive (T i))
    (hT0 : ∀ i : Fin m, T i 0 = 0)
    {v : ℕ → E} {v_star : E}
    (hbdd : IsBounded (Set.range v))
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E v_star)))
    (hdiff : ∀ (i : ℕ) (hi : i < m), Tendsto (fun n ↦
      ‖finComp i (fun j : Fin i ↦ T ⟨j.1, lt_trans j.2 hi⟩) (v n)‖ -
        ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T ⟨j.1, lt_of_lt_of_le j.2 hi⟩) (v n)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (finComp m T (v n))) atTop
      (𝓝 (toWeakSpace ℝ E v_star)) ∧
      v_star ∈ ⋂ i : Fin m, Function.fixedPoints (T i) :=
  tendsto_toWeakSpace_finComp_of_isStronglyNonexpansive m T hT hT0 hbdd hv hdiff

/-- **Weak cluster points of $M$-quasi-periodic unrestricted products**: every weak cluster point
of an $M$-quasi-periodic unrestricted product of strongly nonexpansive operators fixing $0$ on a
real Hilbert space is a common fixed point. -/
theorem weakCluster_mem_fixedPoints_of_isQuasiPeriodic {m M : ℕ}
    (T : Fin m → E → E) (hT : ∀ i : Fin m, IsStronglyNonexpansive (T i))
    (hT0 : ∀ i : Fin m, T i 0 = 0)
    {h : ℕ → Fin m} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (x v : E)
    (hclust : MapClusterPt (toWeakSpace ℝ E v) atTop
      (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x))) :
    v ∈ ⋂ i : Fin m, Function.fixedPoints (T i) :=
  mem_iInter_fixedPoints_of_mapClusterPt_unrestrictedProd T hT hT0 hqp honto x v hclust

end AuxiliaryResults

end UnrestrictedDouglasRachford
