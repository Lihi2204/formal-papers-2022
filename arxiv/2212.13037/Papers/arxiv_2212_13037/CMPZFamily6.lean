module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.CMPZFamily6Equiv

/-!
# Section 4 ($m = 3$): Automorphism Group of $\mathscr{F}_6$ (Repaired `th:Aut_6`)

Formalization of the repaired automorphism group characterization (`th:Aut_6`, `main.tex`
lines 936--1021) for the $m = 3$ family $f_\theta(x) = x^q + \theta x^{q^4}$ ($\theta \neq 0$)
over $\mathbb{F}_{q^6}$, together with re-exported `th:LP_n_6` (`CMPZFamily6Equiv.lean`), from
Section 4 of Wei Tang and Yue Zhou, *Equivalence and automorphism groups of two families of
maximum scattered linear sets* (`arXiv:2212.13037`).

## Main declarations

* `Papers.arxiv_2212_13037.cmpz6DiagAutSet`,
  `Papers.arxiv_2212_13037.cmpz6AntiDiagAutSet`,
  `Papers.arxiv_2212_13037.cmpz6NormOneOffDiagAutSet`, and relative `AlgEquiv` versions
  `cmpz6RelDiagAutSet`, `cmpz6RelAntiDiagAutSet`, `cmpz6RelNormOneOffDiagAutSet`.
* `Papers.arxiv_2212_13037.cmpz6_autGroup_eq_union_of_norm_ne_one` and
  `Papers.arxiv_2212_13037.cmpz6_autGroup_eq_union_of_norm_eq_one` (repaired `th:Aut_6`):
  when $\theta \neq 0$ and $N_{q^6/q^3}(\theta) \neq 1$,
  $\mathrm{Aut}(L_f) = \mathcal{D} \cup \mathcal{C}$; when $N_{q^6/q^3}(\theta) = 1$,
  $\mathrm{Aut}(L_f) = \mathcal{D} \cup \mathcal{C}'$ with $\mathcal{C}'$ nonempty and disjoint
  from $\mathcal{D}$ (`cmpz6NormOneOffDiagAutSet_nonempty`,
  `disjoint_cmpz6DiagAutSet_cmpz6NormOneOffDiagAutSet`,
  `cmpz6_autGroup_ne_diag_of_norm_eq_one`), together with relative `galLinearSetAutGroup`
  characterizations.

## Formalization Notes

* `th:Aut_6` (`main.tex` lines 936--1017): claims $\mathrm{Aut}(L_f) = \mathcal{D}$ whenever
  $\theta \neq 0$ and $N_{q^6/q^3}(\theta) = 1$. In reality, the family $\mathcal{C}'$ of
  upper-triangular automorphisms $M = \begin{pmatrix} a & 1 \\ 0 & d \end{pmatrix}$ with
  $a^{q^4 - q} = -(\theta^\tau)^{1 + q^4}$ and
  $d^{q^2 + q + 1} = a^{q^2 + q + 1} (\theta / \theta^\tau)^{q^2}$ is always nonempty and
  disjoint from $\mathcal{D}$, so $\mathrm{Aut}(L_f) = \mathcal{D} \cup \mathcal{C}'$.

## Source correspondence

* `main.tex` lines 936--1021: Theorem `th:Aut_6` and Remark `re:F6_equiv`.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

/-! ### 1. Automorphism Subsets $\mathcal{D}, \mathcal{C}, \mathcal{C}'$ & Relative Versions -/

section AutSetDefs6

section NormOneSetDef

variable (F) {E : Type*} [Field E]

/-- Off-diagonal upper-triangular stabilizer subset $\mathcal{C}'$ in
$\mathrm{P\Gamma L}(2, q^6)$ for $N_{q^6/q^3}(\theta) = 1$ (repaired `th:Aut_6`). -/
@[expose]
def cmpz6NormOneOffDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (a d : E) (ha0 : a ≠ 0) (hd0 : d ≠ 0) (τ : RingAut E),
    a ^ (Nat.card F ^ 4 - Nat.card F) = -(τ θ ^ (1 + Nat.card F ^ 4)) ∧
    d ^ (Nat.card F ^ 2 + Nat.card F + 1) =
      a ^ (Nat.card F ^ 2 + Nat.card F + 1) * (θ / τ θ) ^ (Nat.card F ^ 2) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of a 1 0 d (by simp [ha0, hd0]), τ⟩}

/-- Membership characterization for `cmpz6NormOneOffDiagAutSet`. -/
@[simp]
theorem mem_cmpz6NormOneOffDiagAutSet_iff (θ : E)
    (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6NormOneOffDiagAutSet F θ ↔
      ∃ (a d : E) (ha0 : a ≠ 0) (hd0 : d ≠ 0) (τ : RingAut E),
        a ^ (Nat.card F ^ 4 - Nat.card F) = -(τ θ ^ (1 + Nat.card F ^ 4)) ∧
        d ^ (Nat.card F ^ 2 + Nat.card F + 1) =
          a ^ (Nat.card F ^ 2 + Nat.card F + 1) * (θ / τ θ) ^ (Nat.card F ^ 2) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of a 1 0 d (by simp [ha0, hd0]), τ⟩ := Iff.rfl

end NormOneSetDef

section AlgSetDefs

variable (F) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- Relative norm-one off-diagonal stabilizer subset $\mathcal{C}'_{\mathrm{rel}}$ inside
$\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(E / F)$. -/
@[expose]
def cmpz6RelNormOneOffDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (a d : E) (ha0 : a ≠ 0) (hd0 : d ≠ 0) (τ : E ≃ₐ[F] E),
    a ^ (Nat.card F ^ 4 - Nat.card F) = -(τ θ ^ (1 + Nat.card F ^ 4)) ∧
    d ^ (Nat.card F ^ 2 + Nat.card F + 1) =
      a ^ (Nat.card F ^ 2 + Nat.card F + 1) * (θ / τ θ) ^ (Nat.card F ^ 2) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of a 1 0 d (by simp [ha0, hd0]), τ.toRingEquiv⟩}

/-- Membership characterization for `cmpz6RelNormOneOffDiagAutSet`. -/
@[simp]
theorem mem_cmpz6RelNormOneOffDiagAutSet_iff (θ : E)
    (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6RelNormOneOffDiagAutSet F θ ↔
      ∃ (a d : E) (ha0 : a ≠ 0) (hd0 : d ≠ 0) (τ : E ≃ₐ[F] E),
        a ^ (Nat.card F ^ 4 - Nat.card F) = -(τ θ ^ (1 + Nat.card F ^ 4)) ∧
        d ^ (Nat.card F ^ 2 + Nat.card F + 1) =
          a ^ (Nat.card F ^ 2 + Nat.card F + 1) * (θ / τ θ) ^ (Nat.card F ^ 2) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E
          ⟨gl2Of a 1 0 d (by simp [ha0, hd0]), τ.toRingEquiv⟩ := Iff.rfl

variable {F}

/-- Decomposition of `cmpz6RelNormOneOffDiagAutSet` as `cmpz6NormOneOffDiagAutSet` intersected with
relative `PGL(2, E) ⋊ Gal(E / F)` elements. -/
theorem mem_cmpz6RelNormOneOffDiagAutSet_iff_and (θ : E)
    (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6RelNormOneOffDiagAutSet F θ ↔ g ∈ cmpz6NormOneOffDiagAutSet F θ ∧
      ∃ M : GL (Fin 2) E, ∃ τ : E ≃ₐ[F] E,
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ.toRingEquiv⟩ := by
  constructor
  · rintro ⟨a, d, ha0, hd0, τ, ha, hd, rfl⟩
    exact ⟨⟨a, d, ha0, hd0, τ.toRingEquiv, ha, hd, rfl⟩, ⟨_, τ, rfl⟩⟩
  · rintro ⟨⟨a, d, ha0, hd0, _, ha, hd, rfl⟩, ⟨_, τ₀, hM⟩⟩
    obtain ⟨rfl, _⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hM
    exact ⟨a, d, ha0, hd0, τ₀, ha, hd, rfl⟩

end AlgSetDefs

section FiniteBaseSetDefs

variable (F) {E : Type*} [Field F] [Field E] [Algebra F E] [Finite F]

/-- Diagonal stabilizer subset $\mathcal{D}$ in $\mathrm{P\Gamma L}(2, q^6)$ for `th:Aut_6`. -/
@[expose]
def cmpz6DiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (d : E) (hd0 : d ≠ 0) (τ : RingAut E),
    Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
    d ^ (Nat.card F ^ 2 + Nat.card F + 1) = (θ / τ θ) ^ (Nat.card F ^ 2) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd0), τ⟩}

/-- Membership characterization for `cmpz6DiagAutSet`. -/
@[simp]
theorem mem_cmpz6DiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6DiagAutSet F θ ↔
      ∃ (d : E) (hd0 : d ≠ 0) (τ : RingAut E),
        Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
          restrictFrobeniusPowRingAut (F := F) 3 τ
            (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
        d ^ (Nat.card F ^ 2 + Nat.card F + 1) = (θ / τ θ) ^ (Nat.card F ^ 2) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd0), τ⟩ := Iff.rfl

/-- Anti-diagonal stabilizer subset $\mathcal{C}$ in $\mathrm{P\Gamma L}(2, q^6)$ for
$N_{q^6/q^3}(\theta) \neq 1$ (`th:Aut_6`). -/
@[expose]
def cmpz6AntiDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (c : E) (hc0 : c ≠ 0) (τ : RingAut E),
    1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0 ∧
    Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
    (c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))) ^ (Nat.card F ^ 2 + Nat.card F + 1) =
      θ ^ (Nat.card F ^ 2) / (-(τ θ ^ (Nat.card F ^ 5))) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ⟩}

/-- Membership characterization for `cmpz6AntiDiagAutSet`. -/
@[simp]
theorem mem_cmpz6AntiDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6AntiDiagAutSet F θ ↔
      ∃ (c : E) (hc0 : c ≠ 0) (τ : RingAut E),
        1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0 ∧
        Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
          restrictFrobeniusPowRingAut (F := F) 3 τ
            (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
        (c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))) ^
            (Nat.card F ^ 2 + Nat.card F + 1) =
          θ ^ (Nat.card F ^ 2) / (-(τ θ ^ (Nat.card F ^ 5))) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ⟩ := Iff.rfl

/-- Relative diagonal stabilizer subset $\mathcal{D}_{\mathrm{rel}}$ inside
$\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(E / F)$. -/
@[expose]
def cmpz6RelDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (d : E) (hd0 : d ≠ 0) (τ : E ≃ₐ[F] E),
    Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 τ.toRingEquiv
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
    d ^ (Nat.card F ^ 2 + Nat.card F + 1) = (θ / τ θ) ^ (Nat.card F ^ 2) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd0), τ.toRingEquiv⟩}

/-- Membership characterization for `cmpz6RelDiagAutSet`. -/
@[simp]
theorem mem_cmpz6RelDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6RelDiagAutSet F θ ↔
      ∃ (d : E) (hd0 : d ≠ 0) (τ : E ≃ₐ[F] E),
        Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
          restrictFrobeniusPowRingAut (F := F) 3 τ.toRingEquiv
            (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
        d ^ (Nat.card F ^ 2 + Nat.card F + 1) = (θ / τ θ) ^ (Nat.card F ^ 2) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E
          ⟨gl2Of 1 0 0 d (by simpa using hd0), τ.toRingEquiv⟩ := Iff.rfl

/-- Relative anti-diagonal stabilizer subset $\mathcal{C}_{\mathrm{rel}}$ inside
$\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(E / F)$. -/
@[expose]
def cmpz6RelAntiDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (c : E) (hc0 : c ≠ 0) (τ : E ≃ₐ[F] E),
    1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0 ∧
    Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 τ.toRingEquiv
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
    (c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))) ^ (Nat.card F ^ 2 + Nat.card F + 1) =
      θ ^ (Nat.card F ^ 2) / (-(τ θ ^ (Nat.card F ^ 5))) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ.toRingEquiv⟩}

/-- Membership characterization for `cmpz6RelAntiDiagAutSet`. -/
@[simp]
theorem mem_cmpz6RelAntiDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6RelAntiDiagAutSet F θ ↔
      ∃ (c : E) (hc0 : c ≠ 0) (τ : E ≃ₐ[F] E),
        1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0 ∧
        Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
          restrictFrobeniusPowRingAut (F := F) 3 τ.toRingEquiv
            (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ∧
        (c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))) ^
            (Nat.card F ^ 2 + Nat.card F + 1) =
          θ ^ (Nat.card F ^ 2) / (-(τ θ ^ (Nat.card F ^ 5))) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E
          ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ.toRingEquiv⟩ := Iff.rfl

variable {F}

/-- Decomposition of `cmpz6RelDiagAutSet` as `cmpz6DiagAutSet` intersected with relative
`PGL(2, E) ⋊ Gal(E / F)` elements. -/
theorem mem_cmpz6RelDiagAutSet_iff_and (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6RelDiagAutSet F θ ↔ g ∈ cmpz6DiagAutSet F θ ∧
      ∃ M : GL (Fin 2) E, ∃ τ : E ≃ₐ[F] E,
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ.toRingEquiv⟩ := by
  constructor
  · rintro ⟨d, hd0, τ, hN, hd, rfl⟩
    exact ⟨⟨d, hd0, τ.toRingEquiv, hN, hd, rfl⟩, ⟨_, τ, rfl⟩⟩
  · rintro ⟨⟨d, hd0, _, hN, hd, rfl⟩, ⟨_, τ₀, hM⟩⟩
    obtain ⟨rfl, _⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hM
    exact ⟨d, hd0, τ₀, hN, hd, rfl⟩

/-- Decomposition of `cmpz6RelAntiDiagAutSet` as `cmpz6AntiDiagAutSet` intersected with relative
`PGL(2, E) ⋊ Gal(E / F)` elements. -/
theorem mem_cmpz6RelAntiDiagAutSet_iff_and (θ : E)
    (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz6RelAntiDiagAutSet F θ ↔ g ∈ cmpz6AntiDiagAutSet F θ ∧
      ∃ M : GL (Fin 2) E, ∃ τ : E ≃ₐ[F] E,
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ.toRingEquiv⟩ := by
  constructor
  · rintro ⟨c, hc0, τ, hden, hN, hc, rfl⟩
    exact ⟨⟨c, hc0, τ.toRingEquiv, hden, hN, hc, rfl⟩, ⟨_, τ, rfl⟩⟩
  · rintro ⟨⟨c, hc0, _, hden, hN, hc, rfl⟩, ⟨_, τ₀, hM⟩⟩
    obtain ⟨rfl, _⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hM
    exact ⟨c, hc0, τ₀, hden, hN, hc, rfl⟩

/-- `cmpz6DiagAutSet F θ` and `cmpz6AntiDiagAutSet F θ` are disjoint. -/
theorem disjoint_cmpz6DiagAutSet_cmpz6AntiDiagAutSet (θ : E) :
    Disjoint (cmpz6DiagAutSet F θ) (cmpz6AntiDiagAutSet F θ) := by
  rw [Set.disjoint_left]
  rintro g ⟨d, _, _, _, _, rfl⟩ ⟨c, _, _, _, _, _, hEq⟩
  obtain ⟨_, u, hu⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hEq
  have h01 := congrArg (fun M : GL (Fin 2) E ↦ M.val 0 1) hu
  simp only [gl2Of_val_zero_one, smul_gl2_val, mul_one] at h01
  exact u.ne_zero h01.symm

/-- `cmpz6DiagAutSet F θ` and `cmpz6NormOneOffDiagAutSet F θ` are disjoint. -/
theorem disjoint_cmpz6DiagAutSet_cmpz6NormOneOffDiagAutSet (θ : E) :
    Disjoint (cmpz6DiagAutSet F θ) (cmpz6NormOneOffDiagAutSet F θ) := by
  rw [Set.disjoint_left]
  rintro g ⟨d₁, _, _, _, _, rfl⟩ ⟨a, d₂, _, _, _, _, _, hEq⟩
  obtain ⟨_, u, hu⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hEq
  have h01 := congrArg (fun M : GL (Fin 2) E ↦ M.val 0 1) hu
  simp only [gl2Of_val_zero_one, smul_gl2_val, mul_one] at h01
  exact u.ne_zero h01.symm

end FiniteBaseSetDefs

section FiniteExtSetProps

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]

/-- When $N_{q^6/q^3}(\theta) = 1$, the anti-diagonal set `cmpz6AntiDiagAutSet F θ` is empty. -/
theorem cmpz6AntiDiagAutSet_eq_empty_of_norm_eq_one (hn : Module.finrank F E = 6)
    {θ : E} (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1) :
    cmpz6AntiDiagAutSet F θ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro g ⟨c, hc0, τ, hden, _, _, rfl⟩
  have hτθ_pow : (τ θ) ^ (Nat.card F ^ 3 + 1) = 1 := by
    rw [← (norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn (τ θ)),
      ringAut_algebraNorm3 hn τ θ, hN, map_one]
  have h1 : (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) = 1 := by
    rw [show Nat.card F ^ 2 + Nat.card F ^ 5 = (Nat.card F ^ 3 + 1) * Nat.card F ^ 2 by ring,
      pow_mul, hτθ_pow, one_pow]
  exact hden (sub_eq_zero.mpr h1.symm)

/-- When $\theta \neq 0$ and $N_{q^6/q^3}(\theta) = 1$, the relative norm-one off-diagonal family
`cmpz6RelNormOneOffDiagAutSet F θ` is nonempty (with $\tau = \mathrm{id}$). -/
theorem cmpz6RelNormOneOffDiagAutSet_nonempty (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1) :
    (cmpz6RelNormOneOffDiagAutSet F θ).Nonempty := by
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
  have hq4 : q ≤ q ^ 4 := Nat.le_self_pow (by omega) q
  have hθ_pow : θ ^ (q ^ 3 + 1) = 1 :=
    (norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn θ).mp hN
  have hrhs_pow : (-(θ ^ (1 + q ^ 4))) ^ (q ^ 3 + 1) = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_natCard_pow_add_one (F := F) 3, one_mul,
      ← pow_mul, mul_comm (1 + q ^ 4), pow_mul, hθ_pow, one_pow]
  obtain ⟨u, hu⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one (F := F) (E := E)
    (by omega : 0 < 3) hn (-(θ ^ (1 + q ^ 4)))).mp hrhs_pow
  let a : E := (u : E) ^ (q ^ 5)
  have ha_pow : a ^ (q ^ 4 - q) = -((1 : E ≃ₐ[F] E) θ ^ (1 + q ^ 4)) := by
    have hexp : q ^ 4 - q = q * (q ^ 3 - 1) := by zify [hq1, hq3, hq4]; ring
    dsimp [a]
    rw [hexp, pow_mul ((u : E) ^ (q ^ 5)) q (q ^ 3 - 1), ← pow_mul (u : E) (q ^ 5) q,
      ← pow_succ, show 5 + 1 = 6 by norm_num, ← hn, pow_natCard_pow_finrank, hu]
  have hd_pow : a ^ (q ^ 2 + q + 1) =
      a ^ (q ^ 2 + q + 1) * (θ / (1 : E ≃ₐ[F] E) θ) ^ (q ^ 2) := by simp [div_self hθ]
  exact ⟨_, a, a, pow_ne_zero _ u.ne_zero, pow_ne_zero _ u.ne_zero, 1, ha_pow, hd_pow, rfl⟩

/-- When $\theta \neq 0$ and $N_{q^6/q^3}(\theta) = 1$, `cmpz6NormOneOffDiagAutSet F θ` is
nonempty. -/
theorem cmpz6NormOneOffDiagAutSet_nonempty (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1) :
    (cmpz6NormOneOffDiagAutSet F θ).Nonempty := by
  obtain ⟨g, hg⟩ := cmpz6RelNormOneOffDiagAutSet_nonempty hn hθ hN
  exact ⟨g, ((mem_cmpz6RelNormOneOffDiagAutSet_iff_and θ g).mp hg).1⟩

end FiniteExtSetProps

end AutSetDefs6

/-! ### 2. Stabilizer Characterization and Repaired `th:Aut_6` -/

section AutGroup6

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma qFrob_pow_add' {t : ℕ} (x y : E) :
    (x + y) ^ (Nat.card F ^ t) = x ^ (Nat.card F ^ t) + y ^ (Nat.card F ^ t) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_add,
    Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]

private lemma neg_pow_q5_q4_q2 (hn : Module.finrank F E = 6) (x : E) :
    ((-(x ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4)) ^ (Nat.card F ^ 2) =
      -(x ^ (Nat.card F ^ 5)) := by
  rw [← pow_mul, ← pow_add, show 4 + 2 = 6 by norm_num, ← hn, pow_natCard_pow_finrank]

private lemma conjRingAut_one_cmpzMap6 (hn : Module.finrank F E = 6) (ψ : E) :
    conjRingAut F (1 : RingAut E) (cmpzMap F 1 3 (by omega) ψ) =
      cmpzMap F 1 3 (by omega) ψ := by ext; rfl

/-- For every $\theta \neq 0$, an element with upper-right entry $b = 0$ stabilizes
$L_{f_\theta}$ iff it belongs to $\mathcal{D}$ (`cmpz6DiagAutSet`). -/
theorem cmpz6_b_zero_aut_iff [Finite F] (hn : Module.finrank F E = 6) {θ : E} (hθ : θ ≠ 0)
    {M : GL (Fin 2) E} (ha : M.val 0 0 = 1) (hb : M.val 0 1 = 0) (τ : RingAut E) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈
        linearSetAutGroup E (cmpzMap F 1 3 (by omega) θ) ↔
      Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmpz6DiagAutSet F θ := by
  constructor
  · intro hact
    rw [mem_linearSetAutGroup_iff] at hact
    obtain ⟨hc0, hd0, hk2, _, hN⟩ := cmpz6_diag_necessity hn ha hb τ hact
    set d := M.val 1 1
    have hd : d ^ (Nat.card F ^ 2 + Nat.card F + 1) = (θ / τ θ) ^ (Nat.card F ^ 2) := by
      rw [div_pow]; exact eq_div_of_mul_eq (pow_ne_zero _ ((map_ne_zero τ).mpr hθ)) hk2
    have hM : M = gl2Of 1 0 0 d (by simpa using hd0) := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc0, d]
    exact ⟨d, hd0, τ, hN, hd, hM ▸ rfl⟩
  · rintro ⟨d, hd0, τ', hN, hd, hEq⟩
    rw [mem_linearSetAutGroup_iff, hEq]; exact cmpz6_diag_sufficiency hn hθ hd0 τ' hN hd

private lemma cmpz6_case2_antiDiag_necessity [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ ≠ 1)
    {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) θ)) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmpz6AntiDiagAutSet F θ := by
  have ha0d0 := cmpz_pgl_offdiag_zero_of_norm_ne_one (by omega : 3 ≤ 3) hn le_rfl (by omega)
    (by decide) le_rfl (by omega) (by decide) M τ hN hb hact
  have hden : 1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0 := fun h0 ↦ by
    have h1 : (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) = 1 := (sub_eq_zero.mp h0).symm
    have heq_frob : (Projectivization.qFrob F E ^ 2)
        ((τ θ) ^ (Nat.card F ^ 3 + 1)) = (Projectivization.qFrob F E ^ 2) 1 := by
      rw [map_one, AlgEquiv.coe_pow, Projectivization.qFrob_iterate_apply, ← pow_mul, add_mul,
        one_mul, mul_comm (Nat.card F ^ 3), ← pow_add, show 3 + 2 = 5 by norm_num,
        add_comm (Nat.card F ^ 5), h1]
    have hnorm1 : Algebra.norm (IntermediateField.frobeniusPow F E 3) (τ θ) = 1 :=
      (norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn (τ θ)).mpr
        ((Projectivization.qFrob F E ^ 2).injective heq_frob)
    rw [ringAut_algebraNorm3 hn τ θ] at hnorm1
    exact hN ((restrictFrobeniusPowRingAut (F := F) 3 τ).injective
      (hnorm1.trans (map_one _).symm))
  set c := M.val 1 0
  have hc0 : c ≠ 0 := fun hc ↦ by
    have hdet := gl2_det_ne_zero M
    simp [ha0d0.1, ha0d0.2, hb, show M.val 1 0 = 0 from hc] at hdet
  have hM : M = gl2Of 0 1 c 0 (by simpa using hc0) := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha0d0.1, hb, ha0d0.2, c]
  have hanti := (cmpz6_case2_antiDiag_pglAct_eq hn hc0 τ hden).symm.trans (hM ▸ hact)
  set chat := c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))
  have hchat0 : chat ≠ 0 := div_ne_zero hc0 hden
  let θ₁ := (-(τ θ ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4)
  have hdiag_act : pglAct (Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 1 0 0 chat (by simpa using hchat0), 1⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ₁) =
      qLinearSet E (cmpzMap F 1 3 (by omega) θ) := by
    rw [← hanti, pglAct_qLinearSet_eq_iff]
    refine ⟨fun y hy0 ↦ by simpa using hy0, ?_⟩
    ext z; dsimp only [θ₁]
    simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
      gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add, conjRingAut_one_cmpzMap6 hn,
      mem_slopeSet_iff, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  obtain ⟨_, _, hk2, _, hN_res⟩ := cmpz6_diag_necessity hn
    (gl2Of_val_zero_zero _ _ _ _ _) (gl2Of_val_zero_one _ _ _ _ _) 1 hdiag_act
  have hc_eq : chat ^ (Nat.card F ^ 2 + Nat.card F + 1) =
      θ ^ (Nat.card F ^ 2) / (-(τ θ ^ (Nat.card F ^ 5))) := by
    have hθ₁_pow : θ₁ ^ (Nat.card F ^ 2) = -(τ θ ^ (Nat.card F ^ 5)) :=
      neg_pow_q5_q4_q2 hn (τ θ)
    have hden' : -(τ θ ^ (Nat.card F ^ 5)) ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero _ ((map_ne_zero τ).mpr hθ))
    have h1id : (1 : RingAut E) θ₁ = θ₁ := rfl
    simp only [gl2Of_val_one_one, h1id, hθ₁_pow] at hk2; exact eq_div_of_mul_eq hden' hk2
  have hN_eq : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) := by
    rw [restrict3_norm_eq_iff hn] at hN_res ⊢
    simpa [θ₁, neg_pow_q5_q4_norm hn (τ θ)] using hN_res
  exact ⟨c, hc0, τ, hden, hN_eq, hc_eq, hM ▸ rfl⟩

private lemma cmpz6_case2_antiDiag_sufficiency [Finite F] (hn : Module.finrank F E = 6)
    {θ c : E} (hθ : θ ≠ 0) (hc0 : c ≠ 0) (τ : RingAut E)
    (hden : 1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0)
    (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ))
    (hc_eq : (c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))) ^
        (Nat.card F ^ 2 + Nat.card F + 1) =
      θ ^ (Nat.card F ^ 2) / (-(τ θ ^ (Nat.card F ^ 5)))) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) θ) := by
  set chat := c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))
  have hchat0 : chat ≠ 0 := div_ne_zero hc0 hden
  let θ₁ := (-(τ θ ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4)
  have hθ₁_ne0 : θ₁ ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ ((map_ne_zero τ).mpr hθ)))
  have hN₁ : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 1
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ₁) := by
    rw [restrict3_norm_eq_iff hn] at hN ⊢; simpa [θ₁, neg_pow_q5_q4_norm hn (τ θ)] using hN
  have hchat_eq : chat ^ (Nat.card F ^ 2 + Nat.card F + 1) =
      (θ / (1 : RingAut E) θ₁) ^ (Nat.card F ^ 2) := by
    change chat ^ (Nat.card F ^ 2 + Nat.card F + 1) = (θ / θ₁) ^ (Nat.card F ^ 2)
    dsimp only [θ₁]; rw [div_pow θ, neg_pow_q5_q4_q2 hn (τ θ)]; exact hc_eq
  have hdiag := cmpz6_diag_sufficiency hn hθ₁_ne0 hchat0 (1 : RingAut E) hN₁ hchat_eq
  refine Eq.trans (cmpz6_case2_antiDiag_pglAct_eq hn hc0 τ hden) (Eq.trans ?_ hdiag)
  rw [eq_comm, pglAct_qLinearSet_eq_iff]
  refine ⟨fun y hy0 ↦ by simpa using hy0, ?_⟩
  ext z; dsimp only [chat, θ₁]
  simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
    gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add, conjRingAut_one_cmpzMap6 hn,
    mem_slopeSet_iff, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]

private lemma cmpz6_case2_normOne_necessity [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1)
    {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) θ)) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmpz6NormOneOffDiagAutSet F θ := by
  set q := Nat.card F
  set a := M.val 0 0; set c := M.val 1 0; set d := M.val 1 1
  have hτθ0 : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hτθ_pow : (τ θ) ^ (q ^ 3 + 1) = 1 := by
    rw [← (norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn (τ θ)),
      ringAut_algebraNorm3 hn τ θ, hN, map_one]
  have ha0 : a ≠ 0 := fun ha ↦ by
    obtain ⟨y, hy0, hyz⟩ := exists_ne_zero_cmpzMap_eq_zero_of_norm_eq_one hn hτθ0 hτθ_pow
    have hdenom := ((pglAct_qLinearSet_eq_iff M τ _ _).mp hact).1 y hy0
    rw [conjRingAut_cmpzMap6 hn θ τ, show M.val 0 0 = 0 from ha, hb, zero_mul, one_mul,
      zero_add, hyz] at hdenom
    exact hdenom rfl
  obtain ⟨r, hr0, hr3, hprod, hrec, hL_clean⟩ :=
    cmpz_pgl_inv_coeffs (by omega : 3 ≤ 3) hn le_rfl (by omega) (by decide) (by omega)
      M τ hb hact
  rw [show (⟨0, by omega⟩ : Fin (2 * 3)) = 0 from rfl] at hr0
  rw [show (⟨3, by omega⟩ : Fin (2 * 3)) = 3 from rfl] at hr3
  rw [show (⟨1, by omega⟩ : Fin (2 * 3)) = 1 from rfl,
    show (⟨3, by omega⟩ : Fin (2 * 3)) = 3 from rfl] at hrec
  have hrec' : ∀ (i k l : Fin (2 * 3)), i - 1 = k → i - 1 + 3 = l → i.1 ≠ 0 →
      a * r i + r k ^ q + τ θ * r l ^ (q ^ 4) = 0 := fun i k l hk hl hi0 ↦ by
    have h := hrec i; rw [hl, hk, pow_one] at h; simpa [a, hi0] using h
  have h0q : (0 : E) ^ q = 0 := zero_pow Finite.card_pos.ne'
  have h0q4 : (0 : E) ^ (q ^ 4) = 0 := zero_pow (pow_ne_zero _ Finite.card_pos.ne')
  have hr1_eq : a * r 1 + r 0 ^ q = 0 := by
    simpa [hr3, h0q4] using hrec' 1 0 3 (by decide) (by decide) (by decide)
  have hr4_eq : a * r 4 + τ θ * r 0 ^ (q ^ 4) = 0 := by
    simpa [hr3, h0q] using hrec' 4 3 0 (by decide) (by decide) (by decide)
  have hr2_eq : a * r 2 + r 1 ^ q + τ θ * r 4 ^ (q ^ 4) = 0 :=
    hrec' 2 1 4 (by decide) (by decide) (by decide)
  have hr5_eq : a * r 5 + r 4 ^ q + τ θ * r 1 ^ (q ^ 4) = 0 :=
    hrec' 5 4 1 (by decide) (by decide) (by decide)
  have hr0_eq : a * r 0 + r 5 ^ q + τ θ * r 2 ^ (q ^ 4) = c - a * d := by
    have h := hrec 0
    rw [show (0 : Fin (2 * 3)) - 1 + 3 = 2 by decide,
      show (0 : Fin (2 * 3)) - 1 = 5 by decide, pow_one] at h
    simpa [a, c, d] using h
  have hd0 : d ≠ 0 := fun hd ↦ by
    have h0' : r 0 = 0 := by rw [hr0, show M.val 1 1 = 0 from hd, neg_zero]
    have z0 : ∀ x : E, a * x = 0 → x = 0 := fun x hx ↦ (mul_eq_zero.mp hx).resolve_left ha0
    have h1' : r 1 = 0 := z0 _ (by simpa [h0', h0q] using hr1_eq)
    have h4' : r 4 = 0 := z0 _ (by simpa [h0', h0q4] using hr4_eq)
    have h2' : r 2 = 0 := z0 _ (by simpa [h1', h4', h0q, h0q4] using hr2_eq)
    have h5' : r 5 = 0 := z0 _ (by simpa [h4', h1', h0q, h0q4] using hr5_eq)
    rw [h0', h5', h2', mul_zero, h0q, h0q4, mul_zero, add_zero, add_zero] at hr0_eq
    have hdet := gl2_det_ne_zero M; change a * d - M.val 0 1 * c ≠ 0 at hdet
    rw [hb, one_mul, show a * d - c = -(c - a * d) by ring, ← hr0_eq, neg_zero] at hdet
    exact hdet rfl
  have hr0_ne : r 0 ≠ 0 := by rw [hr0]; exact neg_ne_zero.mpr hd0
  have hr1_ne : r 1 ≠ 0 := fun h1 ↦ by
    rw [h1, mul_zero, zero_add] at hr1_eq; exact pow_ne_zero q hr0_ne hr1_eq
  have hr4_ne : r 4 ≠ 0 := fun h4 ↦ by
    rw [h4, mul_zero, zero_add] at hr4_eq; exact mul_ne_zero hτθ0 (pow_ne_zero _ hr0_ne) hr4_eq
  have hr5 : r 5 = 0 := by
    have h := hprod 1 (by decide)
    rw [show -(1 : Fin (2 * 3)) = 5 by decide,
      show ((1 : Fin (2 * 3)) : ℕ) = 1 by rfl, pow_one] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left hr1_ne)
  have hr2 : r 2 = 0 := by
    have h := hprod 4 (by decide); rw [show -(4 : Fin (2 * 3)) = 2 by decide] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left hr4_ne)
  have hc0 : c = 0 := by
    rw [hr5, hr2, hr0, h0q, h0q4, mul_zero, add_zero, add_zero] at hr0_eq
    linear_combination -hr0_eq
  have har1 : a * r 1 = d ^ q := by
    have hq_neg : (-d) ^ q = -(d ^ q) := by
      rw [← Projectivization.qFrob_apply F E (-d), map_neg, Projectivization.qFrob_apply]
    have h := eq_neg_of_add_eq_zero_left hr1_eq
    change a * r 1 = -(r 0 ^ q) at h; change r 0 = -d at hr0; rwa [hr0, hq_neg, neg_neg] at h
  have har4 : a * r 4 = τ θ * d ^ (q ^ 4) := by
    have hq4_neg : (-d) ^ (q ^ 4) = -(d ^ (q ^ 4)) := by
      rw [← Projectivization.qFrob_pow_apply F E 4 (-d), map_neg, Projectivization.qFrob_pow_apply]
    have h := eq_neg_of_add_eq_zero_left hr4_eq
    change r 0 = -d at hr0; rwa [hr0, hq4_neg, mul_neg, neg_neg] at h
  have har1_q : a ^ q * r 1 ^ q = d ^ (q ^ 2) := by rw [← mul_pow, har1, ← pow_mul, ← sq]
  have har4_q4 : a ^ (q ^ 4) * r 4 ^ (q ^ 4) = (τ θ) ^ (q ^ 4) * d ^ (q ^ 2) := by
    rw [← mul_pow, har4, mul_pow, ← pow_mul, ← pow_add, show 4 + 4 = 8 by norm_num,
      pow_natCard_pow_mod (F := F) 8 d, hn, show 8 % 6 = 2 by norm_num]
  have ha_eq : a ^ (q ^ 4 - q) = -(τ θ ^ (1 + q ^ 4)) := by
    rw [hr2, mul_zero, zero_add] at hr2_eq
    have hmul0 := congrArg (a ^ q * a ^ (q ^ 4) * ·) hr2_eq; rw [mul_zero] at hmul0
    have hsum_d : (a ^ (q ^ 4) + (τ θ) ^ (1 + q ^ 4) * a ^ q) * d ^ (q ^ 2) = 0 := by
      calc (a ^ (q ^ 4) + (τ θ) ^ (1 + q ^ 4) * a ^ q) * d ^ (q ^ 2)
          = a ^ (q ^ 4) * (a ^ q * r 1 ^ q) + τ θ * a ^ q * (a ^ (q ^ 4) * r 4 ^ (q ^ 4)) := by
            rw [har1_q, har4_q4, pow_add, pow_one]; ring
        _ = a ^ q * a ^ (q ^ 4) * (r 1 ^ q + τ θ * r 4 ^ (q ^ 4)) := by ring
        _ = 0 := hmul0
    have hsum_a : a ^ (q ^ 4) + (τ θ) ^ (1 + q ^ 4) * a ^ q = 0 :=
      (mul_eq_zero.mp hsum_d).resolve_right (pow_ne_zero _ hd0)
    have hq4 : q ≤ q ^ 4 := Nat.le_self_pow (by omega) q
    rw [show a ^ (q ^ 4) = a ^ q * a ^ (q ^ 4 - q) by
      rw [← pow_add, Nat.add_sub_cancel' hq4]] at hsum_a
    have hfac : a ^ q * (a ^ (q ^ 4 - q) + (τ θ) ^ (1 + q ^ 4)) = 0 := by
      linear_combination hsum_a
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero q ha0))
  have hd_eq : d ^ (q ^ 2 + q + 1) = a ^ (q ^ 2 + q + 1) * (θ / τ θ) ^ (q ^ 2) := by
    have hk2 := coeff_triple_eq_of_qLinearSet_eq hL_clean (le_refl 2)
      (by omega : 2 < Module.finrank F E)
    simp only [qCoeffs_qPolyEval, qCoeffs_cmpzMap, hn] at hk2
    norm_num [show Fin.cast hn ⟨1, by omega⟩ = 1 from rfl,
      show Fin.cast hn ⟨2, by omega⟩ = 2 from rfl,
      show Fin.cast hn ⟨6 - 2, by omega⟩ = 4 from rfl,
      show Fin.cast hn ⟨6 - 1, by omega⟩ = 5 from rfl,
      show Fin.cast hn ⟨6 - 2 + 1, by omega⟩ = 5 from rfl, hr2, hr5] at hk2
    have hmul_a : (a * r 1) * (a * r 1) ^ q * (a * r 4) ^ (q ^ 2) =
        a ^ (q ^ 2 + q + 1) * θ ^ (q ^ 2) := by
      calc (a * r 1) * (a * r 1) ^ q * (a * r 4) ^ (q ^ 2)
          = a ^ (q ^ 2 + q + 1) * (r 1 * r 1 ^ q * r 4 ^ (q ^ 2)) := by
            rw [mul_pow, mul_pow, pow_add, pow_add, pow_one]; ring
        _ = a ^ (q ^ 2 + q + 1) * θ ^ (q ^ 2) := by rw [hk2]
    rw [har1, har4, mul_pow, ← pow_mul d q q, ← pow_mul d (q ^ 4) (q ^ 2), ← pow_add q 4 2,
      show 4 + 2 = 6 by norm_num, ← hn, pow_natCard_pow_finrank] at hmul_a
    have hmul_d : d ^ (q ^ 2 + q + 1) * (τ θ) ^ (q ^ 2) = a ^ (q ^ 2 + q + 1) * θ ^ (q ^ 2) := by
      calc d ^ (q ^ 2 + q + 1) * (τ θ) ^ (q ^ 2)
          = d ^ q * d ^ (q * q) * ((τ θ) ^ (q ^ 2) * d) := by
            rw [← sq, pow_add, pow_add, pow_one]; ring
        _ = a ^ (q ^ 2 + q + 1) * θ ^ (q ^ 2) := hmul_a
    rw [div_pow, mul_div_assoc']; exact eq_div_of_mul_eq (pow_ne_zero _ hτθ0) hmul_d
  have hc0' : M.val 1 0 = 0 := hc0
  have hM : M = gl2Of a 1 0 d (by simp [ha0, hd0]) := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [a, hb, hc0', d]
  exact ⟨a, d, ha0, hd0, τ, ha_eq, hd_eq, hM ▸ rfl⟩

private lemma cmpz6_case2_normOne_sufficiency [Finite F] (hn : Module.finrank F E = 6)
    {θ a d : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1)
    (ha0 : a ≠ 0) (hd0 : d ≠ 0) (τ : RingAut E)
    (ha_eq : a ^ (Nat.card F ^ 4 - Nat.card F) = -(τ θ ^ (1 + Nat.card F ^ 4)))
    (hd_eq : d ^ (Nat.card F ^ 2 + Nat.card F + 1) =
      a ^ (Nat.card F ^ 2 + Nat.card F + 1) * (θ / τ θ) ^ (Nat.card F ^ 2)) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of a 1 0 d (by simp [ha0, hd0]), τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) θ) := by
  set q := Nat.card F; set θ' := τ θ
  let fbar := cmpzMap F 1 3 (by omega) θ'
  have hq4 : q ≤ q ^ 4 := Nat.le_self_pow (by omega) q
  have hθ'_pow : θ' ^ (q ^ 3 + 1) = 1 := by
    rw [← (norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn θ'),
      ringAut_algebraNorm3 hn τ θ, hN, map_one]
  have hfbar_nil : ∀ x : E, fbar (a⁻¹ * fbar x) = 0 := fun x ↦ by
    apply mul_left_cancel₀ (pow_ne_zero (q ^ 4) ha0)
    rw [mul_zero, show fbar (a⁻¹ * fbar x) =
        (a⁻¹) ^ q * fbar x ^ q + θ' * (a⁻¹) ^ (q ^ 4) * fbar x ^ (q ^ 4) by
      rw [cmpzMap_apply (by omega) (by omega), pow_one, mul_pow, mul_pow]; ring]
    have hc1 : a ^ (q ^ 4) * (a⁻¹) ^ q = -(θ' ^ (1 + q ^ 4)) := by
      rw [show a ^ (q ^ 4) = a ^ (q ^ 4 - q) * a ^ q by rw [← pow_add, Nat.sub_add_cancel hq4],
        mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, mul_one, ha_eq]
    have hc2 : a ^ (q ^ 4) * (θ' * (a⁻¹) ^ (q ^ 4)) = θ' := by
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, mul_one]
    have hfq : fbar x ^ q = x ^ (q ^ 2) + θ' ^ q * x ^ (q ^ 5) := by
      have ha1 := qFrob_pow_add' (F := F) (t := 1) (x ^ q) (θ' * x ^ (q ^ 4))
      rw [pow_one] at ha1
      rw [cmpzMap_apply (by omega) (by omega), pow_one, ha1, mul_pow, ← pow_mul, ← pow_mul]
      change x ^ (q * q) + θ' ^ q * x ^ (q ^ 4 * q) = _
      rw [← sq, ← pow_succ]
    have hfq4 : fbar x ^ (q ^ 4) = x ^ (q ^ 5) + θ' ^ (q ^ 4) * x ^ (q ^ 2) := by
      rw [cmpzMap_apply (by omega) (by omega), pow_one, qFrob_pow_add', mul_pow,
        ← pow_mul x, ← pow_mul x, ← pow_succ' (Nat.card F) 4, ← pow_add (Nat.card F) (1 + 3) 4,
        show 1 + 3 + 4 = 8 by norm_num, pow_natCard_pow_mod (F := F) 8 x, hn,
        show 8 % 6 = 2 by norm_num]
    have hθ_rel : θ' ^ (1 + q ^ 4) * θ' ^ q = θ' := by
      rw [pow_add, pow_one, mul_assoc, ← pow_add, show q ^ 4 = q ^ 3 * q by rw [pow_succ],
        add_comm (q ^ 3 * q), ← one_add_mul, pow_mul, add_comm 1 (q ^ 3),
        hθ'_pow, one_pow, mul_one]
    rw [mul_add, ← mul_assoc, hc1, ← mul_assoc, hc2, hfq, hfq4, pow_add, pow_one]
    linear_combination -x ^ (q ^ 5) * hθ_rel
  let w : E →ₗ[F] E := LinearMap.id + a⁻¹ • fbar
  have hfbar_w : ∀ x : E, fbar (w x) = fbar x := fun x ↦ by
    change fbar (x + a⁻¹ * fbar x) = fbar x; rw [map_add, hfbar_nil x, add_zero]
  have hwy : ∀ y : E, a * y + fbar y = a * w y := fun y ↦ by
    change a * y + fbar y = a * (y + a⁻¹ * fbar y)
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hw_inj : Function.Injective w := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hx' : x = -(a⁻¹ * fbar x) := eq_neg_of_add_eq_zero_left hx
    have hfx : fbar x = 0 := by conv_lhs => rw [hx']; rw [map_neg, hfbar_nil x, neg_zero]
    rw [hx', hfx, mul_zero, neg_zero]
  have hw_bij : Function.Bijective w := (Finite.injective_iff_bijective).mp hw_inj
  have hN_self : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) := by rw [hN, map_one]
  have hdiv : (d / a) ^ (q ^ 2 + q + 1) = (θ / τ θ) ^ (q ^ 2) := by
    rw [div_pow, hd_eq, mul_div_cancel_left₀ _ (pow_ne_zero _ ha0)]
  have hdiag := cmpz6_diag_sufficiency hn hθ (div_ne_zero hd0 ha0) τ hN_self hdiv
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap6 hn θ τ] at hdiag ⊢
  refine ⟨fun y hy0 ↦ ?_, ?_⟩
  · simp only [gl2Of_val_zero_zero, gl2Of_val_zero_one, one_mul]
    change a * y + fbar y ≠ 0; rw [hwy y]
    exact mul_ne_zero ha0 (fun hz ↦ hy0 (hw_inj (hz.trans (map_zero w).symm)))
  · rw [← hdiag.2]; ext z
    simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
      gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      refine ⟨w y, fun hz ↦ hy0 (hw_inj (hz.trans (map_zero w).symm)), ?_⟩
      change (d / a) * fbar (w y) / w y = d * fbar y / (a * y + fbar y)
      rw [hfbar_w y, hwy y]; field_simp [ha0]
    · rintro ⟨u, hu0, rfl⟩
      obtain ⟨y, rfl⟩ := hw_bij.2 u
      refine ⟨y, fun h0 ↦ hu0 (by rw [h0, map_zero]), ?_⟩
      change d * fbar y / (a * y + fbar y) = (d / a) * fbar (w y) / w y
      rw [hfbar_w y, hwy y]; field_simp [ha0]

/-- Repaired `th:Aut_6` (`main.tex` lines 936--1017) when $N_{q^6/q^3}(\theta) \neq 1$:
`linearSetAutGroup E (cmpzMap F 1 3 _ θ) = cmpz6DiagAutSet F θ ∪ cmpz6AntiDiagAutSet F θ`. -/
theorem cmpz6_autGroup_eq_union_of_norm_ne_one [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ ≠ 1) :
    (linearSetAutGroup E (cmpzMap F 1 3 (by omega) θ) :
        Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
      cmpz6DiagAutSet F θ ∪ cmpz6AntiDiagAutSet F θ := by
  ext g; simp only [SetLike.mem_coe, Set.mem_union]
  constructor
  · intro hg
    obtain ⟨M, τ, rfl, ⟨ha, hb⟩ | hb⟩ := exists_normalized_pgl_rep g
    · exact Or.inl ((cmpz6_b_zero_aut_iff hn hθ ha hb τ).mp hg)
    · rw [mem_linearSetAutGroup_iff] at hg
      exact Or.inr (cmpz6_case2_antiDiag_necessity hn hθ hN hb τ hg)
  · rintro (⟨d, hd0, τ, hNτ, hd, rfl⟩ | ⟨c, hc0, τ, hden, hNτ, hc, rfl⟩)
    · rw [mem_linearSetAutGroup_iff]; exact cmpz6_diag_sufficiency hn hθ hd0 τ hNτ hd
    · rw [mem_linearSetAutGroup_iff]
      exact cmpz6_case2_antiDiag_sufficiency hn hθ hc0 τ hden hNτ hc

/-- Repaired `th:Aut_6` (`main.tex` lines 936--1017) when $N_{q^6/q^3}(\theta) = 1$:
`linearSetAutGroup E (cmpzMap F 1 3 _ θ) = cmpz6DiagAutSet F θ ∪ cmpz6NormOneOffDiagAutSet F θ`.
-/
theorem cmpz6_autGroup_eq_union_of_norm_eq_one [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1) :
    (linearSetAutGroup E (cmpzMap F 1 3 (by omega) θ) :
        Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
      cmpz6DiagAutSet F θ ∪ cmpz6NormOneOffDiagAutSet F θ := by
  ext g; simp only [SetLike.mem_coe, Set.mem_union]
  constructor
  · intro hg
    obtain ⟨M, τ, rfl, ⟨ha, hb⟩ | hb⟩ := exists_normalized_pgl_rep g
    · exact Or.inl ((cmpz6_b_zero_aut_iff hn hθ ha hb τ).mp hg)
    · rw [mem_linearSetAutGroup_iff] at hg
      exact Or.inr (cmpz6_case2_normOne_necessity hn hθ hN hb τ hg)
  · rintro (⟨d, hd0, τ, hNτ, hd, rfl⟩ | ⟨a, d, ha0, hd0, τ, ha, hd, rfl⟩)
    · rw [mem_linearSetAutGroup_iff]; exact cmpz6_diag_sufficiency hn hθ hd0 τ hNτ hd
    · rw [mem_linearSetAutGroup_iff]
      exact cmpz6_case2_normOne_sufficiency hn hθ hN ha0 hd0 τ ha hd

/-- Counterexample refutation of the source's claim $\mathrm{Aut}(L_f) = \mathcal{D}$ at
$N_{q^6/q^3}(\theta) = 1$: `(linearSetAutGroup E (cmpzMap F 1 3 _ θ) : Set _) ≠ cmpz6DiagAutSet F θ`
for every $\theta \neq 0$ with $N_{q^6/q^3}(\theta) = 1$. -/
theorem cmpz6_autGroup_ne_diag_of_norm_eq_one [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1) :
    (linearSetAutGroup E (cmpzMap F 1 3 (by omega) θ) :
        Set (Matrix.ProjectiveGammaLinearGroup 2 E)) ≠ cmpz6DiagAutSet F θ := by
  intro heq
  obtain ⟨g, hg⟩ := cmpz6NormOneOffDiagAutSet_nonempty hn hθ hN
  have hmem : g ∈ cmpz6DiagAutSet F θ := by
    rw [← heq, cmpz6_autGroup_eq_union_of_norm_eq_one hn hθ hN]; exact Or.inr hg
  exact (Set.disjoint_left.mp (disjoint_cmpz6DiagAutSet_cmpz6NormOneOffDiagAutSet θ)) hmem hg

/-- Relative `th:Aut_6` in $\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(E / F)$ when
$N_{q^6/q^3}(\theta) \neq 1$. -/
theorem cmpz6_galAutGroup_eq_union_of_norm_ne_one [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ ≠ 1) :
    galLinearSetAutGroup F E (cmpzMap F 1 3 (by omega) θ) =
      cmpz6RelDiagAutSet F θ ∪ cmpz6RelAntiDiagAutSet F θ := by
  ext g
  rw [mem_galLinearSetAutGroup_iff, ← mem_linearSetAutGroup_iff, Set.mem_union,
    mem_cmpz6RelDiagAutSet_iff_and, mem_cmpz6RelAntiDiagAutSet_iff_and,
    ← SetLike.mem_coe (p := linearSetAutGroup E (cmpzMap F 1 3 (by omega) θ)),
    cmpz6_autGroup_eq_union_of_norm_ne_one hn hθ hN, Set.mem_union]
  exact or_and_right

/-- Repaired relative `th:Aut_6` in $\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(E / F)$ when
$N_{q^6/q^3}(\theta) = 1$. -/
theorem cmpz6_galAutGroup_eq_union_of_norm_eq_one [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1) :
    galLinearSetAutGroup F E (cmpzMap F 1 3 (by omega) θ) =
      cmpz6RelDiagAutSet F θ ∪ cmpz6RelNormOneOffDiagAutSet F θ := by
  ext g
  rw [mem_galLinearSetAutGroup_iff, ← mem_linearSetAutGroup_iff, Set.mem_union,
    mem_cmpz6RelDiagAutSet_iff_and, mem_cmpz6RelNormOneOffDiagAutSet_iff_and,
    ← SetLike.mem_coe (p := linearSetAutGroup E (cmpzMap F 1 3 (by omega) θ)),
    cmpz6_autGroup_eq_union_of_norm_eq_one hn hθ hN, Set.mem_union]
  exact or_and_right

/-- Relative counterexample refutation at $N_{q^6/q^3}(\theta) = 1$:
`galLinearSetAutGroup F E (cmpzMap F 1 3 _ θ) ≠ cmpz6RelDiagAutSet F θ`. -/
theorem cmpz6_galAutGroup_ne_diag_of_norm_eq_one [Finite F] (hn : Module.finrank F E = 6)
    {θ : E} (hθ : θ ≠ 0) (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1) :
    galLinearSetAutGroup F E (cmpzMap F 1 3 (by omega) θ) ≠ cmpz6RelDiagAutSet F θ := by
  intro heq
  obtain ⟨g, hg⟩ := cmpz6RelNormOneOffDiagAutSet_nonempty hn hθ hN
  have hmem : g ∈ cmpz6RelDiagAutSet F θ := by
    rw [← heq, cmpz6_galAutGroup_eq_union_of_norm_eq_one hn hθ hN]; exact Or.inr hg
  exact (Set.disjoint_left.mp (disjoint_cmpz6DiagAutSet_cmpz6NormOneOffDiagAutSet θ))
    ((mem_cmpz6RelDiagAutSet_iff_and θ g).mp hmem).1
    ((mem_cmpz6RelNormOneOffDiagAutSet_iff_and θ g).mp hg).1

end AutGroup6

end Papers.arxiv_2212_13037
