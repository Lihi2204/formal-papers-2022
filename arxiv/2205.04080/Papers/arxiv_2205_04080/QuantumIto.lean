module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.SymmetricFock.Weyl
public import Papers.arxiv_2205_04080.Defs

/-!
# Multi-Mode Bosonic Fock CCRs, Quantum Itô Calculus, and Hudson–Parthasarathy QSDEs

This module formalizes the bosonic Fock-space canonical commutation relations, Quantum Itô Table,
Hudson–Parthasarathy unitary cocycle, Evans–Hudson Heisenberg QSDE, output field/gauge QSDEs, and
Lindblad master/Heisenberg trace duality in Section 2 of Guofeng Zhang and Zhiyuan Dong, *"Linear
quantum systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.04080».ModeFock`, `Papers.«arxiv-2205.04080».modeNumberState`,
  `Papers.«arxiv-2205.04080».modeAnnihilOp`, `Papers.«arxiv-2205.04080».modeCreateOp`,
  `Papers.«arxiv-2205.04080».modePosOp`, `Papers.«arxiv-2205.04080».modeMomOp`:
  multi-mode bosonic Fock space $\Gamma_s(\mathbb{C}^\iota)$, Fock number states $|k\rangle_j$,
  annihilation/creation and quadrature operators, and exact CCR identities.
- `Papers.«arxiv-2205.04080».QuantumItoElem`, `Papers.«arxiv-2205.04080».hpGenerator`,
  `Papers.«arxiv-2205.04080».hpGenerator_unitarity_condition`,
  `Papers.«arxiv-2205.04080».itoHeisenbergDiff_eq`,
  `Papers.«arxiv-2205.04080».itoOutputAnnihil_eq`,
  `Papers.«arxiv-2205.04080».itoOutputGauge_eq`:
  noncommutative quantum Itô differential algebra realizing Table 1 (`table:Ito`), Hudson–
  Parthasarathy unitarity, Evans–Hudson Heisenberg QSDE (`eq:X`), and output field/gauge QSDEs
  (`eq_B_out and Lambda_out`).
- `Papers.«arxiv-2205.04080».lindbladHeisenberg`, `Papers.«arxiv-2205.04080».lindbladMaster`,
  `Papers.«arxiv-2205.04080».trace_mul_lindbladHeisenberg`:
  Heisenberg and Schrödinger Lindblad superoperators and trace duality.

## Source correspondence

- Section 2, Eqs. `eq:CCR_a`, `eq:CCR_a_2`, `eq:CCR_x`, `eq:CCR_x_2` (lines 617–634, 1004–1040):
  `modeAnnihilOp_vacuum`, `modeAnnihilOp_numberState_succ`, `modeCreateOp_numberState`,
  `modeAnnihilOp_createOp_comm`, `modePosOp_modeMomOp_comm`, `unscaledPosOp_unscaledMomOp_comm`.
- Section 2, Table `table:Ito`, Eqs. `U`, `eq:X`, `eq:L_LH`, `eq_B_out and Lambda_out`, and
  Remark `rem:signal+noise` (lines 682–779): `QuantumItoElem`, `itoDB_mul_itoDBStar`,
  `itoDB_mul_itoDLambda`, `itoDLambda_mul_itoDBStar`, `itoDLambda_mul_itoDLambda`,
  `hpGenerator_unitarity_condition`, `itoHeisenbergDiff_eq`, `itoOutputAnnihil_eq`,
  `itoOutputGauge_eq`, `modulatedDB_mul_star`, `inner_coherentState_annihilOp_ne_zero`,
  `lindbladHeisenberg`, `lindbladMaster`, `trace_mul_lindbladHeisenberg`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04080

open Matrix SymmetricFock
open scoped InnerProductSpace Matrix ComplexOrder

variable {ι κ m : Type*}

/-! ### Section 2: Multi-Mode Bosonic Fock Space and Canonical Commutation Relations -/

/-- Multi-mode bosonic Fock space $\Gamma_s(\mathbb{C}^\iota)$ of a family of quantum harmonic
oscillators indexed by `ι`. -/
abbrev ModeFock (ι : Type*) [Fintype ι] : Type _ := SymFock (EuclideanSpace ℂ ι)

section ModeCCR
variable [Fintype ι] [DecidableEq ι]

/-- Canonical $j$-th mode basis vector $e_j \in \mathbb{C}^\iota$. -/
noncomputable def modeBasis (j : ι) : EuclideanSpace ℂ ι := EuclideanSpace.single j (1 : ℂ)

omit [Fintype ι] in
theorem modeBasis_def (j : ι) : modeBasis j = EuclideanSpace.single j (1 : ℂ) := rfl

@[simp, grind =] theorem inner_modeBasis (j k : ι) :
    ⟪modeBasis j, modeBasis k⟫_ℂ = if j = k then 1 else 0 := by
  rw [modeBasis, modeBasis, EuclideanSpace.inner_single_left]
  by_cases h : j = k <;> simp [h]

@[simp, grind =] theorem norm_modeBasis (j : ι) : ‖modeBasis j‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ι)).1 j

/-- Single-mode $k$-photon Fock number state $|k\rangle_j \in \Gamma_s(\mathbb{C}^\iota)$. -/
noncomputable def modeNumberState (j : ι) (k : ℕ) : ModeFock ι :=
  sectorIncl k (symPow k (modeBasis j))

theorem modeNumberState_def (j : ι) (k : ℕ) :
    modeNumberState j k = sectorIncl k (symPow k (modeBasis j)) := rfl

/-- The $0$-photon state in any mode coincides with the Fock vacuum $|0\rangle$. -/
@[simp, grind =] theorem modeNumberState_zero (j : ι) :
    modeNumberState j 0 = (vacuum : ModeFock ι) := by
  rw [modeNumberState, vacuum_def, symPow_zero_eq_const (modeBasis j) 0]

/-- Annihilation operator $\mathbf{a}_j$ of the $j$-th harmonic oscillator on
$\mathcal{D}(N^{1/2})$. -/
noncomputable def modeAnnihilOp (j : ι) : ModeFock ι →ₗ.[ℂ] ModeFock ι :=
  annihilOp (modeBasis j)

/-- Creation operator $\mathbf{a}_j^\ast$ of the $j$-th harmonic oscillator on
$\mathcal{D}(N^{1/2})$. -/
noncomputable def modeCreateOp (j : ι) : ModeFock ι →ₗ.[ℂ] ModeFock ι :=
  createOp (modeBasis j)

/-- Position quadrature operator
$\mathbf{q}_j = \frac{1}{\sqrt{2}}(\mathbf{a}_j + \mathbf{a}_j^\ast)$ on $\mathcal{D}(N^{1/2})$. -/
noncomputable def modePosOp (j : ι) : ModeFock ι →ₗ.[ℂ] ModeFock ι where
  domain := (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain
  toFun := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fieldOp (modeBasis j)).toFun

/-- Momentum quadrature operator
$\mathbf{p}_j = \frac{1}{\sqrt{2}}(-\imath \mathbf{a}_j + \imath \mathbf{a}_j^\ast)$ on
$\mathcal{D}(N^{1/2})$. -/
noncomputable def modeMomOp (j : ι) : ModeFock ι →ₗ.[ℂ] ModeFock ι where
  domain := (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain
  toFun := (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (antiFieldOp (modeBasis j)).toFun

/-- Unscaled position quadrature $\mathbf{q}_j' = \mathbf{a}_j + \mathbf{a}_j^\ast$
(`eq:CCR_x_2`). -/
noncomputable def unscaledPosOp (j : ι) : ModeFock ι →ₗ.[ℂ] ModeFock ι :=
  fieldOp (modeBasis j)

/-- Unscaled momentum quadrature $\mathbf{p}_j' = -\imath \mathbf{a}_j + \imath \mathbf{a}_j^\ast$
(`eq:CCR_x_2`). -/
noncomputable def unscaledMomOp (j : ι) : ModeFock ι →ₗ.[ℂ] ModeFock ι where
  domain := (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain
  toFun := Complex.I • (antiFieldOp (modeBasis j)).toFun

/-- Vacuum annihilation $\mathbf{a}_j |0\rangle = 0$. -/
@[simp, grind =] theorem modeAnnihilOp_vacuum (j : ι) :
    modeAnnihilOp j ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ = 0 :=
  annihilOp_vacuum (modeBasis j)

theorem modeNumberState_mem_numberOp_domain (j : ι) (k : ℕ) :
    modeNumberState j k ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain :=
  sectorIncl_mem_fockWeightDomain _ k _

theorem modeNumberState_mem_numberOpSqrt_domain (j : ι) (k : ℕ) :
    modeNumberState j k ∈ (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (modeNumberState_mem_numberOp_domain j k)

/-- Number-state annihilation $\mathbf{a}_j |k + 1\rangle_j = \sqrt{k + 1}\,|k\rangle_j$. -/
theorem modeAnnihilOp_numberState_succ (j : ι) (k : ℕ) :
    modeAnnihilOp j ⟨modeNumberState j (k + 1),
      modeNumberState_mem_numberOpSqrt_domain j (k + 1)⟩ =
      ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • modeNumberState j k := by
  refine lp.ext (funext fun n ↦ ?_)
  have hlhs : (modeAnnihilOp j ⟨modeNumberState j (k + 1),
      modeNumberState_mem_numberOpSqrt_domain j (k + 1)⟩ : SymFock (EuclideanSpace ℂ ι)) n =
      annihilSector n (modeBasis j) (modeNumberState j (k + 1) (n + 1)) := rfl
  have hrhs : ((((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • modeNumberState j k :
      SymFock (EuclideanSpace ℂ ι)) n) =
      ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • (modeNumberState j k n) := rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  rw [modeNumberState, modeNumberState]
  by_cases hn : n = k
  · subst hn
    rw [sectorIncl_apply_same, sectorIncl_apply_same, annihilSector_symPow, inner_modeBasis]
    simp
  · have hn1 : n + 1 ≠ k + 1 := fun h ↦ hn (Nat.succ.inj h)
    rw [sectorIncl_apply_of_ne hn1, sectorIncl_apply_of_ne hn, map_zero, smul_zero]

/-- Number-state creation $\mathbf{a}_j^\ast |k\rangle_j = \sqrt{k + 1}\,|k + 1\rangle_j$. -/
theorem modeCreateOp_numberState (j : ι) (k : ℕ) :
    modeCreateOp j ⟨modeNumberState j k, modeNumberState_mem_numberOpSqrt_domain j k⟩ =
      ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • modeNumberState j (k + 1) := by
  refine lp.ext (funext fun n ↦ ?_)
  have hrhs : ((((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • modeNumberState j (k + 1) :
      SymFock (EuclideanSpace ℂ ι)) n) =
      ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • (modeNumberState j (k + 1) n) := rfl
  refine Eq.trans ?_ hrhs.symm
  cases n with
  | zero =>
    have hlhs : (modeCreateOp j ⟨modeNumberState j k,
        modeNumberState_mem_numberOpSqrt_domain j k⟩ : SymFock (EuclideanSpace ℂ ι)) 0 = 0 := rfl
    rw [hlhs, modeNumberState, sectorIncl_apply_of_ne (Nat.zero_ne_add_one k), smul_zero]
  | succ m =>
    have hlhs : (modeCreateOp j ⟨modeNumberState j k,
        modeNumberState_mem_numberOpSqrt_domain j k⟩ : SymFock (EuclideanSpace ℂ ι)) (m + 1) =
        createSector m (modeBasis j) (modeNumberState j k m) := rfl
    rw [hlhs, modeNumberState, modeNumberState]
    by_cases hm : m = k
    · subst hm
      rw [sectorIncl_apply_same, sectorIncl_apply_same, createSector_symPow_self]
    · have hm1 : m + 1 ≠ k + 1 := fun h ↦ hm (Nat.succ.inj h)
      rw [sectorIncl_apply_of_ne hm, sectorIncl_apply_of_ne hm1, map_zero, smul_zero]

/-- Multi-mode bosonic CCR $[\mathbf{a}_j, \mathbf{a}_k^\ast]\Psi = \delta_{jk}\Psi$ on
$\mathcal{D}(N)$ (`eq:CCR_a`, `eq:CCR_a_2`). -/
theorem modeAnnihilOp_createOp_comm (j k : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    modeAnnihilOp j ⟨modeCreateOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩ -
      modeCreateOp k ⟨modeAnnihilOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩ =
      (if j = k then (1 : ℂ) else 0) • Ψ := by
  simpa [modeAnnihilOp, modeCreateOp] using
    annihilOp_createOp_sub_createOp_annihilOp (modeBasis j) (modeBasis k) hΨ

/-- Annihilation commutativity $[\mathbf{a}_j, \mathbf{a}_k]\Psi = 0$ on $\mathcal{D}(N)$. -/
theorem modeAnnihilOp_comm (j k : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    modeAnnihilOp j ⟨modeAnnihilOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩ -
      modeAnnihilOp k ⟨modeAnnihilOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩ = 0 :=
  sub_eq_zero.mpr (annihilOp_comm_on_numberOp_domain (modeBasis j) (modeBasis k) hΨ)

/-- Creation commutativity $[\mathbf{a}_j^\ast, \mathbf{a}_k^\ast]\Psi = 0$ on $\mathcal{D}(N)$. -/
theorem modeCreateOp_comm (j k : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    modeCreateOp j ⟨modeCreateOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩ -
      modeCreateOp k ⟨modeCreateOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩ = 0 :=
  sub_eq_zero.mpr (createOp_comm_on_numberOp_domain (modeBasis j) (modeBasis k) hΨ)

theorem modePosOp_mem_domain (j : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    modePosOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain :=
  Submodule.smul_mem _ _ (fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ)

theorem modeMomOp_mem_domain (j : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    modeMomOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain :=
  Submodule.smul_mem _ _ (antiFieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ)

theorem unscaledMomOp_mem_domain (j : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    unscaledMomOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain :=
  Submodule.smul_mem _ _ (antiFieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ)

/-- Normalized quadrature CCR $[\mathbf{q}_j, \mathbf{p}_k]\Psi = \imath \delta_{jk}\Psi$ on
$\mathcal{D}(N)$ (`eq:CCR_x`). -/
theorem modePosOp_modeMomOp_comm (j k : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    modePosOp j ⟨modeMomOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        modeMomOp_mem_domain k hΨ⟩ -
      modeMomOp k ⟨modePosOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        modePosOp_mem_domain j hΨ⟩ =
      (if j = k then Complex.I else 0) • Ψ := by
  let c₁ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let c₂ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
  have h1 : modePosOp j ⟨modeMomOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      modeMomOp_mem_domain k hΨ⟩ =
      (c₁ * c₂) • fieldOp (modeBasis j)
        ⟨antiFieldOp (modeBasis k) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          antiFieldOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩ := by
    change c₁ • (fieldOp (modeBasis j)).toFun
      (c₂ • ⟨antiFieldOp (modeBasis k) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        antiFieldOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩) = _
    rw [map_smul, smul_smul]; rfl
  have h2 : modeMomOp k ⟨modePosOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      modePosOp_mem_domain j hΨ⟩ =
      (c₁ * c₂) • antiFieldOp (modeBasis k)
        ⟨fieldOp (modeBasis j) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩ := by
    change c₂ • (antiFieldOp (modeBasis k)).toFun
      (c₁ • ⟨fieldOp (modeBasis j) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩) = _
    rw [map_smul, smul_smul, mul_comm]; rfl
  have hc : c₁ * c₂ = (1 / 2 : ℂ) * Complex.I := by
    dsimp [c₁, c₂]
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      simpa using congrArg ((↑) : ℝ → ℂ) hr
    rw [← mul_assoc, hsq]
  calc modePosOp j ⟨modeMomOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        modeMomOp_mem_domain k hΨ⟩ -
      modeMomOp k ⟨modePosOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        modePosOp_mem_domain j hΨ⟩
    _ = (c₁ * c₂) • (fieldOp (modeBasis j)
          ⟨antiFieldOp (modeBasis k) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
            antiFieldOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩ -
        antiFieldOp (modeBasis k)
          ⟨fieldOp (modeBasis j) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
            fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩) := by
      rw [h1, h2, ← smul_sub]
    _ = (if j = k then Complex.I else 0) • Ψ := by
      rw [fieldOp_antiFieldOp_sub_antiFieldOp_fieldOp _ _ hΨ, hc, smul_smul, inner_modeBasis]
      congr 1
      by_cases hjk : j = k
      · simp [hjk]; ring
      · simp [hjk]

/-- Unscaled quadrature CCR $[\mathbf{q}_j', \mathbf{p}_k']\Psi = 2\imath \delta_{jk}\Psi$ on
$\mathcal{D}(N)$ (`eq:CCR_x_2`). -/
theorem unscaledPosOp_unscaledMomOp_comm (j k : ι) {Ψ : ModeFock ι}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain) :
    unscaledPosOp j ⟨unscaledMomOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        unscaledMomOp_mem_domain k hΨ⟩ -
      unscaledMomOp k ⟨unscaledPosOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩ =
      (if j = k then (2 : ℂ) * Complex.I else 0) • Ψ := by
  have h1 : unscaledPosOp j ⟨unscaledMomOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      unscaledMomOp_mem_domain k hΨ⟩ =
      Complex.I • fieldOp (modeBasis j)
        ⟨antiFieldOp (modeBasis k) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          antiFieldOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩ := by
    change (fieldOp (modeBasis j)).toFun
      (Complex.I • ⟨antiFieldOp (modeBasis k) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        antiFieldOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩) = _
    rw [map_smul]; rfl
  have h2 : unscaledMomOp k ⟨unscaledPosOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩ =
      Complex.I • antiFieldOp (modeBasis k)
        ⟨fieldOp (modeBasis j) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩ := rfl
  calc unscaledPosOp j ⟨unscaledMomOp k ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        unscaledMomOp_mem_domain k hΨ⟩ -
      unscaledMomOp k ⟨unscaledPosOp j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩
    _ = Complex.I • (fieldOp (modeBasis j)
          ⟨antiFieldOp (modeBasis k) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
            antiFieldOp_mem_numberOpSqrt_domain (modeBasis k) hΨ⟩ -
        antiFieldOp (modeBasis k)
          ⟨fieldOp (modeBasis j) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
            fieldOp_mem_numberOpSqrt_domain (modeBasis j) hΨ⟩) := by
      rw [h1, h2, ← smul_sub]
    _ = (if j = k then (2 : ℂ) * Complex.I else 0) • Ψ := by
      rw [fieldOp_antiFieldOp_sub_antiFieldOp_fieldOp _ _ hΨ, smul_smul, inner_modeBasis]
      congr 1; by_cases hjk : j = k <;> simp [hjk, mul_comm]

end ModeCCR

/-! ### Section 2: Quantum Itô Differential Algebra (Table 1) and Hudson–Parthasarathy QSDEs -/

/-- Noncommutative quantum Itô differential
$dX = X_{dt}\,dt + \sum_k X_{B,k}\,d\mathbf{B}_{\mathrm{in},k}
  + \sum_k X_{B^\ast,k}\,d\mathbf{B}_{\mathrm{in},k}^\ast
  + \sum_{j,k} X_{\Lambda,jk}\,d\mathbf{\Lambda}_{\mathrm{in},jk}$
with adapted coefficients in an operator $\ast$-algebra `A` commuting with future Itô increments. -/
@[ext]
structure QuantumItoElem (A : Type*) (κ : Type*) where
  /-- Drift coefficient multiplying $dt$. -/
  dtCoeff : A
  /-- Annihilation coefficient multiplying $d\mathbf{B}_{\mathrm{in},k}(t)$. -/
  dBCoeff : κ → A
  /-- Creation coefficient multiplying $d\mathbf{B}_{\mathrm{in},k}^\ast(t)$. -/
  dBStarCoeff : κ → A
  /-- Gauge coefficient multiplying $d\mathbf{\Lambda}_{\mathrm{in},jk}(t)$. -/
  dLambdaCoeff : Matrix κ κ A

section QuantumItoAdd
variable {A : Type*} [Ring A]

/-- Zero quantum Itô differential. -/
instance instZeroQuantumItoElem : Zero (QuantumItoElem A κ) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Addition of quantum Itô differentials. -/
instance instAddQuantumItoElem : Add (QuantumItoElem A κ) where
  add X Y := ⟨X.dtCoeff + Y.dtCoeff, X.dBCoeff + Y.dBCoeff,
    X.dBStarCoeff + Y.dBStarCoeff, X.dLambdaCoeff + Y.dLambdaCoeff⟩

/-- Negation of quantum Itô differentials. -/
instance instNegQuantumItoElem : Neg (QuantumItoElem A κ) where
  neg X := ⟨-X.dtCoeff, -X.dBCoeff, -X.dBStarCoeff, -X.dLambdaCoeff⟩

/-- Subtraction of quantum Itô differentials. -/
instance instSubQuantumItoElem : Sub (QuantumItoElem A κ) where
  sub X Y := ⟨X.dtCoeff - Y.dtCoeff, X.dBCoeff - Y.dBCoeff,
    X.dBStarCoeff - Y.dBStarCoeff, X.dLambdaCoeff - Y.dLambdaCoeff⟩

@[simp, grind =] theorem zero_dtCoeff : (0 : QuantumItoElem A κ).dtCoeff = 0 := rfl
@[simp, grind =] theorem zero_dBCoeff : (0 : QuantumItoElem A κ).dBCoeff = 0 := rfl
@[simp, grind =] theorem zero_dBStarCoeff : (0 : QuantumItoElem A κ).dBStarCoeff = 0 := rfl
@[simp, grind =] theorem zero_dLambdaCoeff : (0 : QuantumItoElem A κ).dLambdaCoeff = 0 := rfl

@[simp, grind =] theorem add_dtCoeff (X Y : QuantumItoElem A κ) :
    (X + Y).dtCoeff = X.dtCoeff + Y.dtCoeff := rfl
@[simp, grind =] theorem add_dBCoeff (X Y : QuantumItoElem A κ) :
    (X + Y).dBCoeff = X.dBCoeff + Y.dBCoeff := rfl
@[simp, grind =] theorem add_dBStarCoeff (X Y : QuantumItoElem A κ) :
    (X + Y).dBStarCoeff = X.dBStarCoeff + Y.dBStarCoeff := rfl
@[simp, grind =] theorem add_dLambdaCoeff (X Y : QuantumItoElem A κ) :
    (X + Y).dLambdaCoeff = X.dLambdaCoeff + Y.dLambdaCoeff := rfl

@[simp, grind =] theorem neg_dtCoeff (X : QuantumItoElem A κ) :
    (-X).dtCoeff = -X.dtCoeff := rfl
@[simp, grind =] theorem neg_dBCoeff (X : QuantumItoElem A κ) :
    (-X).dBCoeff = -X.dBCoeff := rfl
@[simp, grind =] theorem neg_dBStarCoeff (X : QuantumItoElem A κ) :
    (-X).dBStarCoeff = -X.dBStarCoeff := rfl
@[simp, grind =] theorem neg_dLambdaCoeff (X : QuantumItoElem A κ) :
    (-X).dLambdaCoeff = -X.dLambdaCoeff := rfl

@[simp, grind =] theorem sub_dtCoeff (X Y : QuantumItoElem A κ) :
    (X - Y).dtCoeff = X.dtCoeff - Y.dtCoeff := rfl
@[simp, grind =] theorem sub_dBCoeff (X Y : QuantumItoElem A κ) :
    (X - Y).dBCoeff = X.dBCoeff - Y.dBCoeff := rfl
@[simp, grind =] theorem sub_dBStarCoeff (X Y : QuantumItoElem A κ) :
    (X - Y).dBStarCoeff = X.dBStarCoeff - Y.dBStarCoeff := rfl
@[simp, grind =] theorem sub_dLambdaCoeff (X Y : QuantumItoElem A κ) :
    (X - Y).dLambdaCoeff = X.dLambdaCoeff - Y.dLambdaCoeff := rfl

/-- Additive group structure on `QuantumItoElem A κ`. -/
instance instAddCommGroupQuantumItoElem : AddCommGroup (QuantumItoElem A κ) where
  add_assoc X Y Z := by ext <;> simp [add_assoc]
  zero_add X := by ext <;> simp
  add_zero X := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext <;> simp
  sub_eq_add_neg X Y := by ext <;> simp [sub_eq_add_neg]
  add_comm X Y := by ext <;> simp [add_comm]

@[simp, grind =] theorem sum_dtCoeff {α : Type*} (s : Finset α) (F : α → QuantumItoElem A κ) :
    (∑ x ∈ s, F x).dtCoeff = ∑ x ∈ s, (F x).dtCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem sum_dBCoeff {α : Type*} (s : Finset α) (F : α → QuantumItoElem A κ)
    (m : κ) : (∑ x ∈ s, F x).dBCoeff m = ∑ x ∈ s, (F x).dBCoeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem sum_dBStarCoeff {α : Type*} (s : Finset α) (F : α → QuantumItoElem A κ)
    (m : κ) : (∑ x ∈ s, F x).dBStarCoeff m = ∑ x ∈ s, (F x).dBStarCoeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem sum_dLambdaCoeff {α : Type*} (s : Finset α) (F : α → QuantumItoElem A κ)
    (j k : κ) : (∑ x ∈ s, F x).dLambdaCoeff j k = ∑ x ∈ s, (F x).dLambdaCoeff j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Left action of an adapted system operator $a \in A$ on a quantum Itô increment. -/
def itoLeftMul (a : A) (dY : QuantumItoElem A κ) : QuantumItoElem A κ :=
  ⟨a * dY.dtCoeff, fun k ↦ a * dY.dBCoeff k, fun k ↦ a * dY.dBStarCoeff k,
    Matrix.of fun j k ↦ a * dY.dLambdaCoeff j k⟩

theorem itoLeftMul_def (a : A) (dY : QuantumItoElem A κ) :
    itoLeftMul a dY = ⟨a * dY.dtCoeff, fun k ↦ a * dY.dBCoeff k,
      fun k ↦ a * dY.dBStarCoeff k, Matrix.of fun j k ↦ a * dY.dLambdaCoeff j k⟩ := rfl

/-- Right action of an adapted system operator $a \in A$ on a quantum Itô increment. -/
def itoRightMul (dX : QuantumItoElem A κ) (a : A) : QuantumItoElem A κ :=
  ⟨dX.dtCoeff * a, fun k ↦ dX.dBCoeff k * a, fun k ↦ dX.dBStarCoeff k * a,
    Matrix.of fun j k ↦ dX.dLambdaCoeff j k * a⟩

/-- Canonical time increment $dt$. -/
def itoDt : QuantumItoElem A κ := ⟨1, 0, 0, 0⟩

theorem itoDt_def : (itoDt : QuantumItoElem A κ) = ⟨1, 0, 0, 0⟩ := rfl

end QuantumItoAdd

section QuantumItoSMul
variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Complex scalar multiplication on quantum Itô differentials. -/
instance instSMulComplexQuantumItoElem : SMul ℂ (QuantumItoElem A κ) where
  smul c X := ⟨c • X.dtCoeff, c • X.dBCoeff, c • X.dBStarCoeff, c • X.dLambdaCoeff⟩

@[simp, grind =] theorem smul_dtCoeff (c : ℂ) (X : QuantumItoElem A κ) :
    (c • X).dtCoeff = c • X.dtCoeff := rfl
@[simp, grind =] theorem smul_dBCoeff (c : ℂ) (X : QuantumItoElem A κ) :
    (c • X).dBCoeff = c • X.dBCoeff := rfl
@[simp, grind =] theorem smul_dBStarCoeff (c : ℂ) (X : QuantumItoElem A κ) :
    (c • X).dBStarCoeff = c • X.dBStarCoeff := rfl
@[simp, grind =] theorem smul_dLambdaCoeff (c : ℂ) (X : QuantumItoElem A κ) :
    (c • X).dLambdaCoeff = c • X.dLambdaCoeff := rfl

/-- Complex module structure on `QuantumItoElem A κ`. -/
instance instModuleComplexQuantumItoElem : Module ℂ (QuantumItoElem A κ) where
  one_smul X := by ext <;> simp
  mul_smul a b X := by ext <;> simp [mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a X Y := by ext <;> simp
  add_smul a b X := by ext <;> simp [add_smul]
  zero_smul X := by ext <;> simp

end QuantumItoSMul

section QuantumItoStar
variable {A : Type*} [Ring A] [StarRing A]

/-- Quantum Itô $\ast$-involution taking $(d\mathbf{B}_k)^\ast = d\mathbf{B}_k^\ast$ and
$(d\mathbf{\Lambda}_{jk})^\ast = d\mathbf{\Lambda}_{kj}$. -/
instance instStarQuantumItoElem : Star (QuantumItoElem A κ) where
  star X := ⟨star X.dtCoeff, fun k ↦ star (X.dBStarCoeff k),
    fun k ↦ star (X.dBCoeff k), Matrix.of fun j k ↦ star (X.dLambdaCoeff k j)⟩

@[simp, grind =] theorem star_dtCoeff (X : QuantumItoElem A κ) :
    (star X).dtCoeff = star X.dtCoeff := rfl
@[simp, grind =] theorem star_dBCoeff (X : QuantumItoElem A κ) (k : κ) :
    (star X).dBCoeff k = star (X.dBStarCoeff k) := rfl
@[simp, grind =] theorem star_dBStarCoeff (X : QuantumItoElem A κ) (k : κ) :
    (star X).dBStarCoeff k = star (X.dBCoeff k) := rfl
@[simp, grind =] theorem star_dLambdaCoeff (X : QuantumItoElem A κ) (j k : κ) :
    (star X).dLambdaCoeff j k = star (X.dLambdaCoeff k j) := rfl

end QuantumItoStar

section QuantumItoMul
variable {A : Type*} [Ring A] [Fintype κ]

/-- Quantum Itô multiplication encoding Table 1 (`table:Ito`):
$d\mathbf{B}_j\,d\mathbf{B}_m^\ast = \delta_{jm}dt$,
$d\mathbf{B}_j\,d\mathbf{\Lambda}_{lm} = \delta_{jl}d\mathbf{B}_m$,
$d\mathbf{\Lambda}_{jk}\,d\mathbf{B}_m^\ast = \delta_{km}d\mathbf{B}_j^\ast$,
$d\mathbf{\Lambda}_{jk}\,d\mathbf{\Lambda}_{lm} = \delta_{kl}d\mathbf{\Lambda}_{jm}$, and zero
otherwise. -/
instance instMulQuantumItoElem : Mul (QuantumItoElem A κ) where
  mul X Y :=
    { dtCoeff := ∑ j : κ, X.dBCoeff j * Y.dBStarCoeff j
      dBCoeff := fun m ↦ ∑ j : κ, X.dBCoeff j * Y.dLambdaCoeff j m
      dBStarCoeff := fun j ↦ ∑ k : κ, X.dLambdaCoeff j k * Y.dBStarCoeff k
      dLambdaCoeff := X.dLambdaCoeff * Y.dLambdaCoeff }

@[simp, grind =] theorem mul_dtCoeff (X Y : QuantumItoElem A κ) :
    (X * Y).dtCoeff = ∑ j : κ, X.dBCoeff j * Y.dBStarCoeff j := rfl
@[simp, grind =] theorem mul_dBCoeff (X Y : QuantumItoElem A κ) (m : κ) :
    (X * Y).dBCoeff m = ∑ j : κ, X.dBCoeff j * Y.dLambdaCoeff j m := rfl
@[simp, grind =] theorem mul_dBStarCoeff (X Y : QuantumItoElem A κ) (j : κ) :
    (X * Y).dBStarCoeff j = ∑ k : κ, X.dLambdaCoeff j k * Y.dBStarCoeff k := rfl
@[simp, grind =] theorem mul_dLambdaCoeff (X Y : QuantumItoElem A κ) :
    (X * Y).dLambdaCoeff = X.dLambdaCoeff * Y.dLambdaCoeff := rfl

@[simp, grind =] theorem zero_mul_ito (X : QuantumItoElem A κ) : 0 * X = 0 := by
  ext <;> simp

@[simp, grind =] theorem mul_zero_ito (X : QuantumItoElem A κ) : X * 0 = 0 := by
  ext <;> simp

end QuantumItoMul

section QuantumItoChannels
variable {A : Type*} [Ring A] [DecidableEq κ]

/-- Canonical channel annihilation increment $d\mathbf{B}_{\mathrm{in},j}(t)$. -/
def itoChannelDB (j : κ) : QuantumItoElem A κ :=
  ⟨0, fun k ↦ if k = j then 1 else 0, 0, 0⟩

theorem itoChannelDB_def (j : κ) :
    (itoChannelDB j : QuantumItoElem A κ) =
      ⟨0, fun k ↦ if k = j then 1 else 0, 0, 0⟩ := rfl

/-- Canonical channel creation increment $d\mathbf{B}_{\mathrm{in},j}^\ast(t)$. -/
def itoChannelDBStar (j : κ) : QuantumItoElem A κ :=
  ⟨0, 0, fun k ↦ if k = j then 1 else 0, 0⟩

theorem itoChannelDBStar_def (j : κ) :
    (itoChannelDBStar j : QuantumItoElem A κ) =
      ⟨0, 0, fun k ↦ if k = j then 1 else 0, 0⟩ := rfl

/-- Canonical channel gauge increment $d\mathbf{\Lambda}_{\mathrm{in},jk}(t)$. -/
def itoChannelDLambda (j k : κ) : QuantumItoElem A κ :=
  ⟨0, 0, 0, Matrix.of fun r s ↦ if r = j ∧ s = k then 1 else 0⟩

end QuantumItoChannels

section QuantumItoTable
variable {A : Type*} [Ring A] [Fintype κ] [DecidableEq κ]

/-- Quantum Itô Table (`table:Ito`) rule
$d\mathbf{B}_{\mathrm{in},j}\,d\mathbf{B}_{\mathrm{in},m}^\ast = \delta_{jm}\,dt$. -/
@[simp, grind =] theorem itoDB_mul_itoDBStar (j m : κ) :
    (itoChannelDB j : QuantumItoElem A κ) * itoChannelDBStar m =
      if j = m then itoDt else 0 := by
  by_cases h : j = m
  · subst h; ext <;> simp [itoChannelDB, itoChannelDBStar, itoDt, Matrix.mul_apply]
  · have hmj : m ≠ j := fun h' ↦ h h'.symm
    ext
    · simp [itoChannelDB, itoChannelDBStar, h, hmj]
    · simp [itoChannelDB, itoChannelDBStar, h]
    · simp [itoChannelDB, itoChannelDBStar, h]
    · simp [itoChannelDB, itoChannelDBStar, Matrix.mul_apply, h]

/-- Quantum Itô Table (`table:Ito`) rule
$d\mathbf{B}_{\mathrm{in},j}\,d\mathbf{\Lambda}_{\mathrm{in},lm} =
\delta_{jl}\,d\mathbf{B}_{\mathrm{in},m}$. -/
@[simp, grind =] theorem itoDB_mul_itoDLambda (j l m : κ) :
    (itoChannelDB j : QuantumItoElem A κ) * itoChannelDLambda l m =
      if j = l then itoChannelDB m else 0 := by
  by_cases h : j = l
  · subst h
    ext
    · simp [itoChannelDB, itoChannelDLambda]
    · next x =>
      simp only [mul_dBCoeff, itoChannelDB, itoChannelDLambda, Matrix.of_apply, ↓reduceIte]
      by_cases hxm : x = m <;> simp [hxm]
    · simp [itoChannelDB, itoChannelDLambda]
    · simp [itoChannelDB, itoChannelDLambda, Matrix.mul_apply]
  · ext
    · simp [itoChannelDB, itoChannelDLambda, h]
    · next x =>
      simp only [mul_dBCoeff, itoChannelDB, itoChannelDLambda, Matrix.of_apply, h, ↓reduceIte,
        zero_dBCoeff, Pi.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrj : r = j
      · subst hrj; simp [h]
      · simp [hrj]
    · simp [itoChannelDB, itoChannelDLambda, h]
    · simp [itoChannelDB, itoChannelDLambda, Matrix.mul_apply, h]

/-- Quantum Itô Table (`table:Ito`) rule
$d\mathbf{\Lambda}_{\mathrm{in},jk}\,d\mathbf{B}_{\mathrm{in},m}^\ast =
\delta_{km}\,d\mathbf{B}_{\mathrm{in},j}^\ast$. -/
@[simp, grind =] theorem itoDLambda_mul_itoDBStar (j k m : κ) :
    (itoChannelDLambda j k : QuantumItoElem A κ) * itoChannelDBStar m =
      if k = m then itoChannelDBStar j else 0 := by
  by_cases h : k = m
  · subst h
    ext
    · simp [itoChannelDLambda, itoChannelDBStar]
    · simp [itoChannelDLambda, itoChannelDBStar]
    · next x =>
      simp only [mul_dBStarCoeff, itoChannelDLambda, itoChannelDBStar, Matrix.of_apply, ↓reduceIte]
      by_cases hxj : x = j <;> simp [hxj]
    · simp [itoChannelDLambda, itoChannelDBStar, Matrix.mul_apply]
  · ext
    · simp [itoChannelDLambda, itoChannelDBStar, h]
    · simp [itoChannelDLambda, itoChannelDBStar, h]
    · next x =>
      simp only [mul_dBStarCoeff, itoChannelDLambda, itoChannelDBStar, Matrix.of_apply, h,
        ↓reduceIte, zero_dBStarCoeff, Pi.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrk : r = k
      · subst hrk; simp [h]
      · simp [hrk]
    · simp [itoChannelDLambda, itoChannelDBStar, Matrix.mul_apply, h]

/-- Quantum Itô Table (`table:Ito`) rule
$d\mathbf{\Lambda}_{\mathrm{in},jk}\,d\mathbf{\Lambda}_{\mathrm{in},lm} =
\delta_{kl}\,d\mathbf{\Lambda}_{\mathrm{in},jm}$. -/
@[simp, grind =] theorem itoDLambda_mul_itoDLambda (j k l m : κ) :
    (itoChannelDLambda j k : QuantumItoElem A κ) * itoChannelDLambda l m =
      if k = l then itoChannelDLambda j m else 0 := by
  ext r s <;> by_cases hkl : k = l
  · simp [itoChannelDLambda, hkl]
  · simp [itoChannelDLambda, hkl]
  · simp [itoChannelDLambda, hkl]
  · simp [itoChannelDLambda, hkl]
  · simp [itoChannelDLambda, hkl]
  · simp [itoChannelDLambda, hkl]
  · subst hkl
    by_cases hrj : r = j <;> by_cases hsm : s = m <;>
      simp [itoChannelDLambda, Matrix.mul_apply, hrj, hsm]
  · simp only [mul_dLambdaCoeff, itoChannelDLambda, hkl, ↓reduceIte, zero_dLambdaCoeff,
      Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxk : x = k
    · subst hxk; simp [hkl]
    · simp [hxk]

/-- Vanishing of the remaining 12 cells of the Quantum Itô Table (`table:Ito`). -/
theorem itoTable_zero_products (j k l m : κ) :
    (itoChannelDB j : QuantumItoElem A κ) * itoChannelDB l = 0 ∧
    (itoChannelDB j : QuantumItoElem A κ) * itoDt = 0 ∧
    (itoChannelDBStar j : QuantumItoElem A κ) * itoChannelDB l = 0 ∧
    (itoChannelDBStar j : QuantumItoElem A κ) * itoChannelDBStar m = 0 ∧
    (itoChannelDBStar j : QuantumItoElem A κ) * itoChannelDLambda l m = 0 ∧
    (itoChannelDBStar j : QuantumItoElem A κ) * itoDt = 0 ∧
    (itoChannelDLambda j k : QuantumItoElem A κ) * itoChannelDB l = 0 ∧
    (itoChannelDLambda j k : QuantumItoElem A κ) * itoDt = 0 ∧
    (itoDt : QuantumItoElem A κ) * itoChannelDB l = 0 ∧
    (itoDt : QuantumItoElem A κ) * itoChannelDBStar m = 0 ∧
    (itoDt : QuantumItoElem A κ) * itoChannelDLambda l m = 0 ∧
    (itoDt : QuantumItoElem A κ) * itoDt = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext <;> simp [itoChannelDB, itoChannelDBStar, itoChannelDLambda, itoDt, Matrix.mul_apply]

end QuantumItoTable

section QuantumItoQSDE
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Fintype κ] [DecidableEq κ]

/-- Hudson–Parthasarathy left generator increment
$dG = -(\frac{1}{2}L^\dagger L + \imath H)dt + d\mathbf{B}_{\mathrm{in}}^\dagger L
  - L^\dagger S\,d\mathbf{B}_{\mathrm{in}}
  + \mathrm{Tr}((S - I)d\mathbf{\Lambda}_{\mathrm{in}}^\top)$
of the unitary evolution $d\mathbf{U}(t) = dG\,\mathbf{U}(t)$ (`U`, lines 707–712). -/
noncomputable def hpGenerator (S : Matrix κ κ ℂ) (L : κ → A) (H : A) : QuantumItoElem A κ where
  dtCoeff := -((1 / 2 : ℂ) • ∑ k : κ, star (L k) * L k + Complex.I • H)
  dBCoeff := fun k ↦ -∑ j : κ, S j k • star (L j)
  dBStarCoeff := L
  dLambdaCoeff := Matrix.of fun j k ↦ (S j k - if j = k then 1 else 0) • (1 : A)

private lemma scalar_unitarity_sum (S : Matrix κ κ ℂ) (hS : Sᴴ * S = 1) (j m : κ) :
    star (S m j - if m = j then (1 : ℂ) else 0) + (S j m - if j = m then 1 else 0) +
      ∑ k : κ, star (S k j - if k = j then 1 else 0) * (S k m - if k = m then 1 else 0) = 0 := by
  have hSS : ∑ k : κ, star (S k j) * S k m = if j = m then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hS j) m
  simp only [star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k : κ, star (S k j) * (if k = m then (1 : ℂ) else 0) = star (S m j) := by simp
  have h2 : ∑ k : κ, star (if k = j then (1 : ℂ) else 0) * S k m = S j m := by
    have : ∀ k : κ, star (if k = j then (1 : ℂ) else 0) * S k m =
        if k = j then S k m else 0 := fun k ↦ by by_cases h : k = j <;> simp [h]
    simp_rw [this]; simp
  have h3 : ∑ k : κ, star (if k = j then (1 : ℂ) else 0) * (if k = m then (1 : ℂ) else 0) =
      if j = m then (1 : ℂ) else 0 := by
    by_cases hjm : j = m
    · subst hjm; simp
    · simp only [hjm, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k _
      by_cases hkj : k = j <;> simp [hkj, hjm]
  have hmj : star (if m = j then (1 : ℂ) else 0) = if j = m then (1 : ℂ) else 0 := by
    by_cases hjm : j = m <;> simp [hjm, eq_comm]
  rw [hSS, h1, h2, h3, hmj]; ring

/-- Isometric Itô condition $(dG)^\ast + dG + (dG)^\ast(dG) = 0$ ensuring unitarity of the
Hudson–Parthasarathy cocycle $\mathbf{U}(t)$ (`U`). -/
theorem hpGenerator_unitarity_condition (S : Matrix κ κ ℂ) (L : κ → A) (H : A)
    (hH : star H = H) (hS : Sᴴ * S = 1) :
    star (hpGenerator S L H) + hpGenerator S L H +
      star (hpGenerator S L H) * hpGenerator S L H = 0 := by
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  ext
  · simp only [add_dtCoeff, mul_dtCoeff, star_dtCoeff, star_dBCoeff, zero_dtCoeff, hpGenerator,
      star_neg, star_add, star_smul, star_sum, star_mul, star_star, hH, hhalf, hI, neg_smul]
    module
  · next m =>
    simp only [add_dBCoeff, Pi.add_apply, mul_dBCoeff, star_dBCoeff, zero_dBCoeff, Pi.zero_apply,
      hpGenerator, Matrix.of_apply, sub_smul]
    have hsum : (∑ j : κ, star (L j) *
        (S j m • (1 : A) - (if j = m then (1 : ℂ) else 0) • (1 : A))) =
        ∑ j : κ, (S j m • star (L j) - if j = m then star (L j) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : j = m <;> simp [mul_sub, Algebra.mul_smul_comm, h]
    have hm : ∑ j : κ, (if j = m then star (L j) else 0) = star (L m) := by simp
    rw [hsum, Finset.sum_sub_distrib, hm]; abel
  · next j =>
    simp only [add_dBStarCoeff, Pi.add_apply, mul_dBStarCoeff, star_dBStarCoeff, star_dLambdaCoeff,
      zero_dBStarCoeff, Pi.zero_apply, hpGenerator, Matrix.of_apply, star_neg, star_sum, star_smul,
      star_star, star_one, star_sub, sub_smul]
    have hsum : (∑ k : κ, (star (S k j) • (1 : A) -
        star (if k = j then (1 : ℂ) else 0) • (1 : A)) * L k) =
        ∑ k : κ, (star (S k j) • L k - if k = j then L k else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : k = j <;> simp [sub_mul, Algebra.smul_mul_assoc, h]
    have hj : ∑ k : κ, (if k = j then L k else 0) = L j := by simp
    rw [hsum, Finset.sum_sub_distrib, hj]; abel
  · next j m =>
    simp only [add_dLambdaCoeff, Matrix.add_apply, mul_dLambdaCoeff, Matrix.mul_apply,
      star_dLambdaCoeff, zero_dLambdaCoeff, Matrix.zero_apply, hpGenerator, Matrix.of_apply,
      star_smul, star_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul,
      ← Finset.sum_smul]
    rw [← add_smul, ← add_smul]
    have hcomm : (∑ i : κ, (S i m - if i = m then (1 : ℂ) else 0) *
        star (S i j - if i = j then (1 : ℂ) else 0)) =
        ∑ k : κ, star (S k j - if k = j then (1 : ℂ) else 0) *
          (S k m - if k = m then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hsc := scalar_unitarity_sum S hS j m
    change (star (S m j - if m = j then (1 : ℂ) else 0) + (S j m - if j = m then 1 else 0) +
      ∑ i : κ, (S i m - if i = m then (1 : ℂ) else 0) *
        star (S i j - if i = j then (1 : ℂ) else 0)) • (1 : A) = 0
    rw [hcomm, hsc, zero_smul]

/-- Evans–Hudson Heisenberg differential
$d\mathbf{X} = (dG)^\ast X + X\,dG + (dG)^\ast X\,dG$ of a system operator $X \in A$ (`eq:X`). -/
noncomputable def itoHeisenbergDiff (S : Matrix κ κ ℂ) (L : κ → A) (H X : A) :
    QuantumItoElem A κ :=
  itoRightMul (star (hpGenerator S L H)) X + itoLeftMul X (hpGenerator S L H) +
    itoRightMul (star (hpGenerator S L H)) X * hpGenerator S L H

/-- Exact derivation of the Heisenberg QSDE (`eq:X`, `eq:L_LH`, lines 720–732) from the
Hudson–Parthasarathy generator (`U`) and Quantum Itô Table (`table:Ito`). -/
theorem itoHeisenbergDiff_eq (S : Matrix κ κ ℂ) (L : κ → A) (H X : A)
    (hH : star H = H) (hS : Sᴴ * S = 1) :
    itoHeisenbergDiff S L H X =
      { dtCoeff := -Complex.I • (X * H - H * X) +
          (1 / 2 : ℂ) • ∑ k : κ, (star (L k) * (X * L k - L k * X) +
            (star (L k) * X - X * star (L k)) * L k)
        dBCoeff := fun m ↦ ∑ j : κ, S j m • (star (L j) * X - X * star (L j))
        dBStarCoeff := fun j ↦ ∑ k : κ, star (S k j) • (X * L k - L k * X)
        dLambdaCoeff := 0 } := by
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  ext
  · simp only [itoHeisenbergDiff, add_dtCoeff, mul_dtCoeff, itoRightMul, itoLeftMul, star_dtCoeff,
      star_dBCoeff, hpGenerator, star_neg, star_add, star_smul, star_sum, star_mul, star_star, hH,
      hhalf, hI, neg_smul, neg_mul, mul_neg, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Finset.sum_mul, Finset.mul_sum, smul_sub, sub_mul, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, mul_assoc]
    module
  · next m =>
    simp only [itoHeisenbergDiff, add_dBCoeff, Pi.add_apply, mul_dBCoeff, itoRightMul, itoLeftMul,
      star_dBCoeff, hpGenerator, Matrix.of_apply, mul_neg, Finset.mul_sum, Algebra.mul_smul_comm,
      sub_smul]
    have hsum : (∑ j : κ, star (L j) * X *
        (S j m • (1 : A) - (if j = m then (1 : ℂ) else 0) • (1 : A))) =
        ∑ j : κ, (S j m • (star (L j) * X) - if j = m then star (L j) * X else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : j = m <;> simp [mul_sub, Algebra.mul_smul_comm, h]
    have hrhs : (∑ j : κ, S j m • (star (L j) * X - X * star (L j))) =
        (∑ j : κ, S j m • (star (L j) * X)) - ∑ j : κ, S j m • (X * star (L j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ smul_sub _ _ _
    have hm : ∑ j : κ, (if j = m then star (L j) * X else 0) = star (L m) * X := by simp
    rw [hsum, Finset.sum_sub_distrib, hm, hrhs]; abel
  · next j =>
    simp only [itoHeisenbergDiff, add_dBStarCoeff, Pi.add_apply, mul_dBStarCoeff, itoRightMul,
      itoLeftMul, star_dBStarCoeff, star_dLambdaCoeff, hpGenerator, Matrix.of_apply, star_neg,
      star_sum, star_smul, star_star, star_one, neg_mul, Finset.sum_mul, Algebra.smul_mul_assoc,
      star_sub, sub_smul, mul_assoc]
    have hsum : (∑ k : κ, (star (S k j) • (1 : A) -
        star (if k = j then (1 : ℂ) else 0) • (1 : A)) * (X * L k)) =
        ∑ k : κ, (star (S k j) • (X * L k) - if k = j then X * L k else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : k = j <;> simp [sub_mul, Algebra.smul_mul_assoc, h]
    have hrhs : (∑ k : κ, star (S k j) • (X * L k - L k * X)) =
        (∑ k : κ, star (S k j) • (X * L k)) - ∑ k : κ, star (S k j) • (L k * X) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ smul_sub _ _ _
    have hj : ∑ k : κ, (if k = j then X * L k else 0) = X * L j := by simp
    rw [hsum, Finset.sum_sub_distrib, hj, hrhs]; abel
  · next j m =>
    simp only [itoHeisenbergDiff, add_dLambdaCoeff, Matrix.add_apply, mul_dLambdaCoeff,
      Matrix.mul_apply, itoRightMul, itoLeftMul, star_dLambdaCoeff, hpGenerator, Matrix.of_apply,
      Matrix.zero_apply, star_smul, star_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, smul_smul, ← Finset.sum_smul]
    rw [← add_smul, ← add_smul]
    have hcomm : (∑ i : κ, (S i m - if i = m then (1 : ℂ) else 0) *
        star (S i j - if i = j then (1 : ℂ) else 0)) =
        ∑ k : κ, star (S k j - if k = j then (1 : ℂ) else 0) *
          (S k m - if k = m then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hsc := scalar_unitarity_sum S hS j m
    change (star (S m j - if m = j then (1 : ℂ) else 0) + (S j m - if j = m then 1 else 0) +
      ∑ i : κ, (S i m - if i = m then (1 : ℂ) else 0) *
        star (S i j - if i = j then (1 : ℂ) else 0)) • X = 0
    rw [hcomm, hsc, zero_smul]

/-- Quantum Itô derivation of the output annihilation increment (`eq_B_out and Lambda_out`, line
746): $d\mathbf{B}_{\mathrm{out},k} = L_k\,dt + \sum_m S_{km}\,d\mathbf{B}_{\mathrm{in},m}$. -/
theorem itoOutputAnnihil_eq (S : Matrix κ κ ℂ) (L : κ → A) (H : A) (k : κ) :
    (itoChannelDB k : QuantumItoElem A κ) + itoChannelDB k * hpGenerator S L H +
      star (hpGenerator S L H) * itoChannelDB k +
      star (hpGenerator S L H) * itoChannelDB k * hpGenerator S L H =
      itoLeftMul (L k) itoDt + ∑ m : κ, S k m • itoChannelDB m := by
  have hzero : star (hpGenerator S L H) * (itoChannelDB k : QuantumItoElem A κ) = 0 := by
    ext <;> simp [hpGenerator, itoChannelDB, Matrix.mul_apply]
  rw [hzero, add_zero, zero_mul_ito, add_zero]
  ext
  · simp [itoChannelDB, hpGenerator, itoLeftMul, itoDt]
  · next m =>
    simp only [add_dBCoeff, Pi.add_apply, mul_dBCoeff, sum_dBCoeff, smul_dBCoeff, Pi.smul_apply,
      itoChannelDB, hpGenerator, itoLeftMul, itoDt, Matrix.of_apply, Pi.zero_apply, mul_zero,
      zero_add]
    have hsum : (∑ j : κ, (if j = k then (1 : A) else 0) *
        ((S j m - if j = m then 1 else 0) • (1 : A))) =
        S k m • (1 : A) - if m = k then 1 else 0 := by
      simp [sub_smul, eq_comm]
    have hrhs : ∑ x : κ, S k x • (if m = x then (1 : A) else 0) = S k m • (1 : A) := by simp
    rw [hsum, hrhs]; abel
  · simp [itoChannelDB, hpGenerator, itoLeftMul, itoDt]
  · simp [itoChannelDB, hpGenerator, itoLeftMul, itoDt]

/-- Quantum Itô derivation of the output gauge increment (`eq_B_out and Lambda_out`, lines
748–750). -/
theorem itoOutputGauge_eq (S : Matrix κ κ ℂ) (L : κ → A) (H : A) (j k : κ) :
    (itoChannelDLambda j k : QuantumItoElem A κ) + itoChannelDLambda j k * hpGenerator S L H +
      star (hpGenerator S L H) * itoChannelDLambda j k +
      star (hpGenerator S L H) * itoChannelDLambda j k * hpGenerator S L H =
      { dtCoeff := star (L j) * L k
        dBCoeff := fun m ↦ S k m • star (L j)
        dBStarCoeff := fun l ↦ star (S j l) • L k
        dLambdaCoeff := Matrix.of fun l m ↦ (star (S j l) * S k m) • (1 : A) } := by
  ext
  · simp only [add_dtCoeff, mul_dtCoeff, star_dBCoeff, mul_dBCoeff, itoChannelDLambda, hpGenerator,
      Matrix.of_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hinner : ∀ x : κ, (∑ j₁ : κ, star (L j₁) * if j₁ = j ∧ x = k then (1 : A) else 0) =
        if x = k then star (L j) else 0 := fun x ↦ by
      by_cases hxk : x = k
      · subst hxk; simp
      · simp [hxk]
    simp_rw [hinner]
    simp
  · next m =>
    have hL2 : (star (hpGenerator S L H) * (itoChannelDLambda j k : QuantumItoElem A κ)).dBCoeff m =
        if k = m then star (L j) else 0 := by
      simp only [mul_dBCoeff, star_dBCoeff, hpGenerator, itoChannelDLambda, Matrix.of_apply]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : m ≠ k := fun h ↦ hkm h.symm
        simp [hne, hkm]
    have hL3 : (star (hpGenerator S L H) * (itoChannelDLambda j k : QuantumItoElem A κ) *
        hpGenerator S L H).dBCoeff m =
        (S k m - if k = m then 1 else 0) • star (L j) := by
      simp only [mul_dBCoeff, star_dBCoeff, hpGenerator, itoChannelDLambda, Matrix.of_apply]
      have hinner : ∀ x : κ, (∑ i : κ, star (L i) * if i = j ∧ x = k then (1 : A) else 0) =
          if x = k then star (L j) else 0 := fun x ↦ by
        by_cases hxk : x = k
        · subst hxk; simp
        · simp [hxk]
      simp_rw [hinner]
      simp [Algebra.mul_smul_comm]
    simp only [add_dBCoeff, Pi.add_apply]
    have h0 : (itoChannelDLambda j k : QuantumItoElem A κ).dBCoeff m = 0 := rfl
    have hL1 : (itoChannelDLambda j k * hpGenerator S L H).dBCoeff m = 0 := by
      simp [itoChannelDLambda]
    rw [h0, hL1, hL2, hL3, sub_smul]
    by_cases hkm : k = m <;> simp [hkm]
  · next l =>
    have hL1 : ((itoChannelDLambda j k : QuantumItoElem A κ) * hpGenerator S L H).dBStarCoeff l =
        if j = l then L k else 0 := by
      simp only [mul_dBStarCoeff, itoChannelDLambda, hpGenerator, Matrix.of_apply]
      by_cases hjl : j = l
      · subst hjl; simp
      · have hlj : l ≠ j := fun h ↦ hjl h.symm
        simp [hlj, hjl]
    have hL3 : (star (hpGenerator S L H) * (itoChannelDLambda j k : QuantumItoElem A κ) *
        hpGenerator S L H).dBStarCoeff l =
        star (S j l - if j = l then 1 else 0) • L k := by
      simp only [mul_dBStarCoeff, mul_dLambdaCoeff, Matrix.mul_apply, star_dLambdaCoeff,
        hpGenerator, itoChannelDLambda, Matrix.of_apply]
      have hinner : ∀ x : κ,
          (∑ x₁ : κ, star ((S x₁ l - if x₁ = l then (1 : ℂ) else 0) • (1 : A)) *
            if x₁ = j ∧ x = k then (1 : A) else 0) =
            if x = k then star (S j l - if j = l then (1 : ℂ) else 0) • (1 : A) else 0 :=
        fun x ↦ by
          by_cases hxk : x = k
          · subst hxk; simp
          · simp [hxk]
      simp_rw [hinner]
      simp
    simp only [add_dBStarCoeff, Pi.add_apply]
    have h0 : (itoChannelDLambda j k : QuantumItoElem A κ).dBStarCoeff l = 0 := rfl
    have hL2 : (star (hpGenerator S L H) *
        (itoChannelDLambda j k : QuantumItoElem A κ)).dBStarCoeff l = 0 := by
      simp [itoChannelDLambda]
    rw [h0, hL1, hL2, hL3, star_sub, sub_smul]
    by_cases hjl : j = l <;> simp [hjl]
  · next l m =>
    have hL1 : ((itoChannelDLambda j k : QuantumItoElem A κ) *
        hpGenerator S L H).dLambdaCoeff l m =
        if l = j then (S k m - if k = m then 1 else 0) • (1 : A) else 0 := by
      simp only [mul_dLambdaCoeff, Matrix.mul_apply, itoChannelDLambda, hpGenerator,
        Matrix.of_apply]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj]
    have hL2 : (star (hpGenerator S L H) *
        (itoChannelDLambda j k : QuantumItoElem A κ)).dLambdaCoeff l m =
        if m = k then star (S j l - if j = l then 1 else 0) • (1 : A) else 0 := by
      simp only [mul_dLambdaCoeff, Matrix.mul_apply, star_dLambdaCoeff, hpGenerator,
        itoChannelDLambda, Matrix.of_apply]
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk]
    have hL3 : (star (hpGenerator S L H) * (itoChannelDLambda j k : QuantumItoElem A κ) *
        hpGenerator S L H).dLambdaCoeff l m =
        (star (S j l - if j = l then 1 else 0) * (S k m - if k = m then 1 else 0)) • (1 : A) := by
      simp only [mul_dLambdaCoeff, Matrix.mul_apply, star_dLambdaCoeff, hpGenerator,
        itoChannelDLambda, Matrix.of_apply]
      have hinner : ∀ x : κ,
          (∑ x₁ : κ, star ((S x₁ l - if x₁ = l then (1 : ℂ) else 0) • (1 : A)) *
            if x₁ = j ∧ x = k then (1 : A) else 0) =
            if x = k then star (S j l - if j = l then (1 : ℂ) else 0) • (1 : A) else 0 :=
        fun x ↦ by
          by_cases hxk : x = k
          · subst hxk; simp
          · simp [hxk]
      simp_rw [hinner]
      simp [Algebra.mul_smul_comm, smul_smul, mul_comm]
    simp only [add_dLambdaCoeff, Matrix.add_apply, Matrix.of_apply]
    have h0 : (itoChannelDLambda j k : QuantumItoElem A κ).dLambdaCoeff l m =
        if l = j ∧ m = k then 1 else 0 := rfl
    rw [h0, hL1, hL2, hL3]
    by_cases hlj : l = j <;> by_cases hmk : m = k
    · subst hlj; subst hmk
      simp only [and_self, ↓reduceIte]
      have h1 : (1 : A) = (1 : ℂ) • (1 : A) := (one_smul ℂ (1 : A)).symm
      nth_rw 1 [h1]
      rw [← add_smul, ← add_smul, ← add_smul]
      congr 1; simp only [star_sub, star_one]; ring
    · subst hlj
      have hkm : k ≠ m := fun h ↦ hmk h.symm
      simp only [hmk, and_false, ↓reduceIte, hkm, zero_add, add_zero]
      rw [← add_smul]; congr 1; simp only [star_sub, star_one]; ring
    · subst hmk
      have hjl : j ≠ l := fun h ↦ hlj h.symm
      simp only [hlj, false_and, ↓reduceIte, hjl, sub_zero, add_zero, zero_add]
      rw [← add_smul]; congr 1; ring
    · have hjl : j ≠ l := fun h ↦ hlj h.symm
      have hkm : k ≠ m := fun h ↦ hmk h.symm
      simp [hlj, hmk, hjl, hkm]

/-- Remark `rem:signal+noise` (lines 754–766): adding an adapted signal drift $w_j\,dt$ to a
unitarily scattered canonical field $d\mathbf{B}_j = w_j\,dt + \sum_l S_{jl}\,
d\tilde{\mathbf{B}}_{\mathrm{in},l}$ preserves the canonical quantum Itô table
$d\mathbf{B}_j\,(d\mathbf{B}_m)^\ast = \delta_{jm}\,dt$. -/
theorem modulatedDB_mul_star (w : κ → A) (S : Matrix κ κ ℂ) (hS : S * Sᴴ = 1) (j m : κ) :
    (itoLeftMul (w j) itoDt + ∑ l : κ, S j l • (itoChannelDB l : QuantumItoElem A κ)) *
      star (itoLeftMul (w m) itoDt + ∑ l : κ, S m l • (itoChannelDB l : QuantumItoElem A κ)) =
      if j = m then itoDt else 0 := by
  have hSS : ∑ l : κ, S j l * star (S m l) = if j = m then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hS j) m
  ext
  · simp only [mul_dtCoeff, add_dBCoeff, Pi.add_apply, star_dBStarCoeff, sum_dBCoeff, smul_dBCoeff,
      Pi.smul_apply, itoLeftMul, itoDt, itoChannelDB, Pi.zero_apply, mul_zero, zero_add]
    have h1 : ∀ r : κ, ∑ x : κ, S j x • (if r = x then (1 : A) else 0) = S j r • (1 : A) :=
      fun r ↦ by simp
    have h2 : ∀ r : κ, star (∑ x : κ, S m x • (if r = x then (1 : A) else 0)) =
        star (S m r) • (1 : A) := fun r ↦ by simp
    simp_rw [h1, h2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
      ← Finset.sum_smul, hSS]
    by_cases hjm : j = m <;> simp [hjm]
  · by_cases hjm : j = m <;> simp [itoLeftMul, itoDt, itoChannelDB, hjm]
  · by_cases hjm : j = m <;> simp [itoLeftMul, itoDt, itoChannelDB, hjm]
  · by_cases hjm : j = m <;> simp [itoLeftMul, itoDt, itoChannelDB, Matrix.mul_apply, hjm]

end QuantumItoQSDE

/-- Every Fock coherent state $|\alpha\rangle$ belongs to $\mathcal{D}(N^{1/2})$. -/
theorem coherentState_mem_numberOpSqrt_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (α : H) :
    coherentState α ∈ (numberOpSqrt (H := H)).domain := by
  rw [coherentState_def]
  exact Submodule.smul_mem _ _ (expVec_mem_numberOpSqrt_domain α)

/-- Remark `rem:signal+noise` (lines 768–771): a normalized Fock coherent state $|\alpha\rangle$
with $\alpha \neq 0$ has nonzero annihilation expectation
$\langle \alpha | a(\alpha) | \alpha \rangle = \|\alpha\|^2 \neq 0$, unlike the vacuum state. -/
theorem inner_coherentState_annihilOp_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : H} (hα : α ≠ 0) :
    ⟪coherentState α, annihilOp α ⟨coherentState α, coherentState_mem_numberOpSqrt_domain α⟩⟫_ℂ ≠
      0 := by
  let dom := (annihilOp α).domain
  have hcoh : coherentState α ∈ dom := coherentState_mem_numberOpSqrt_domain α
  have hexp : expVec α ∈ dom := expVec_mem_numberOpSqrt_domain α
  have hsub : (⟨coherentState α, hcoh⟩ : dom) =
      Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) • (⟨expVec α, hexp⟩ : dom) :=
    Subtype.ext (coherentState_def α)
  have hann : annihilOp α ⟨coherentState α, coherentState_mem_numberOpSqrt_domain α⟩ =
      ⟪α, α⟫_ℂ • coherentState α := by
    change (annihilOp α).toFun (⟨coherentState α, hcoh⟩ : dom) = _
    rw [hsub, map_smul]
    exact (congrArg _ (annihilOp_expVec α α)).trans
      (by rw [smul_comm, ← coherentState_def])
  rw [hann, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    norm_coherentState]
  simp [hα]

/-! ### Section 2: Lindblad Heisenberg Generator and Dual Schrödinger Master Superoperator -/

/-- Heisenberg Lindblad generator
$\mathcal{L}_{L,H}(X) = -\imath[X, H] + \frac{1}{2}L^\dagger[X, L] + \frac{1}{2}[L^\dagger, X]L$
(`eq:L_LH`). -/
noncomputable def lindbladHeisenberg [Fintype m] (L H X : Matrix m m ℂ) : Matrix m m ℂ :=
  -Complex.I • (X * H - H * X) + (1 / 2 : ℂ) • (Lᴴ * (X * L - L * X) + (Lᴴ * X - X * Lᴴ) * L)

theorem lindbladHeisenberg_def [Fintype m] (L H X : Matrix m m ℂ) :
    lindbladHeisenberg L H X =
      -Complex.I • (X * H - H * X) +
        (1 / 2 : ℂ) • (Lᴴ * (X * L - L * X) + (Lᴴ * X - X * Lᴴ) * L) := rfl

/-- Schrödinger master generator
$\mathcal{L}^\star_{L,H}(\rho) = -\imath[H, \rho] + L\rho L^\dagger
  - \frac{1}{2}(L^\dagger L\rho + \rho L^\dagger L)$. -/
noncomputable def lindbladMaster [Fintype m] (L H ρ : Matrix m m ℂ) : Matrix m m ℂ :=
  -Complex.I • (H * ρ - ρ * H) + L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))

theorem lindbladMaster_def [Fintype m] (L H ρ : Matrix m m ℂ) :
    lindbladMaster L H ρ =
      -Complex.I • (H * ρ - ρ * H) + L * ρ * Lᴴ -
        (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) := rfl

@[simp, grind =] theorem lindbladHeisenberg_one [Fintype m] [DecidableEq m] (L H : Matrix m m ℂ) :
    lindbladHeisenberg L H 1 = 0 := by simp [lindbladHeisenberg]

/-- Trace duality $\mathrm{Tr}(\rho \mathcal{L}_{L,H}(X)) =
\mathrm{Tr}(\mathcal{L}^\star_{L,H}(\rho) X)$. -/
theorem trace_mul_lindbladHeisenberg [Fintype m] (L H ρ X : Matrix m m ℂ) :
    (ρ * lindbladHeisenberg L H X).trace = (lindbladMaster L H ρ * X).trace := by
  rw [lindbladHeisenberg_def, lindbladMaster_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_sub, trace_smul]
  have h1 : (ρ * (X * H)).trace = (H * ρ * X).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (ρ * X) H, ← Matrix.mul_assoc]
  have h2 : (ρ * (H * X)).trace = (ρ * H * X).trace := by rw [Matrix.mul_assoc]
  have h3 : (ρ * (Lᴴ * (X * L))).trace = (L * ρ * Lᴴ * X).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm (ρ * Lᴴ * X) L]; simp [Matrix.mul_assoc]
  have h4 : (ρ * (Lᴴ * (L * X))).trace = (ρ * (Lᴴ * L) * X).trace := by simp only [Matrix.mul_assoc]
  have h5 : (ρ * ((Lᴴ * X) * L)).trace = (L * ρ * Lᴴ * X).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (ρ * (Lᴴ * X)) L]; simp only [Matrix.mul_assoc]
  have h6 : (ρ * ((X * Lᴴ) * L)).trace = (Lᴴ * L * ρ * X).trace := by
    rw [Matrix.mul_assoc X Lᴴ L, ← Matrix.mul_assoc ρ X (Lᴴ * L), trace_mul_comm (ρ * X) (Lᴴ * L)]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]; ring

/-- Trace preservation $\mathrm{Tr}(\mathcal{L}^\star_{L,H}(\rho)) = 0$. -/
@[simp, grind =] theorem trace_lindbladMaster [Fintype m] (L H ρ : Matrix m m ℂ) :
    (lindbladMaster L H ρ).trace = 0 := by
  classical simpa using (trace_mul_lindbladHeisenberg L H ρ 1).symm

end Papers.arxiv_2205_04080
