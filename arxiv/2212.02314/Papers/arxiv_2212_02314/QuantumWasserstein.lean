module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02314.Separability

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# Quantum Wasserstein Distance of Order 1

Formalization of the repaired quantum Wasserstein distance of order 1 (De Palma, Marvian,
Trevisan, and Lloyd 2021) for Section 3 of Yinan Hu and Quanyan Zhu, *Finitely Repeated Adversarial
Quantum Hypothesis Testing* (`arXiv:2212.02314v1`), proved under standard Lean axioms.

## Main declarations

- `partialTraceCompl`: partial trace over site `i`, leaving the complementary `n - 1` sites.
- `IsWassersteinDecomp`, `quantumWassersteinOne`: quantum Wasserstein distance of order 1 on
  $n$-qudit operators, with unconditional decomposition existence `exists_isWassersteinDecomp`,
  exact density-pair characterization `quantumWassersteinOne_eq_sInf_densityPairs`, metric axioms
  (`quantumWassersteinOne_nonneg`, `quantumWassersteinOne_eq_zero_iff`,
  `quantumWassersteinOne_symm`, `quantumWassersteinOne_triangle`), and trace-norm lower bound
  `half_schattenNorm_one_le_quantumWassersteinOne`.

## Source correspondence

- Section 3, Definition 2 (`MAIN_IFAC_draft.tex`, lines 420–432): `partialTraceCompl`,
  `IsWassersteinDecomp`, `quantumWassersteinOne`, and `quantumWassersteinOne_eq_sInf_densityPairs`.

## Formalization Notes

- Definition 2 (`MAIN_IFAC_draft.tex`, lines 427–430) omits the weight factors `c_i` in front of
  `σ_1^{(i)} - σ_0^{(i)}`, which makes the literal minimum identically `0` on all states (proved in
  `Errata.lean`); `quantumWassersteinOne` and `quantumWassersteinOne_eq_sInf_densityPairs` restore
  the canonical `c_i • (τ_1^{(i)} - τ_0^{(i)})` coupling of De Palma et al. (2021).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder Kronecker

namespace Papers.arxiv_2212_02314

/-! ### Partial Trace Over Site `i` and Quantum Wasserstein Distance $W_1$ -/

section QuantumWasserstein

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- Partial trace over subsystem `i`, leaving the complementary `n - 1` sites indexed by
`{j : Fin n // j ≠ i}` via `Matrix.partialTraceRight` composed with `Matrix.sitePerm i`. -/
def partialTraceCompl [Fintype m] {n : ℕ} (i : Fin n) (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    Matrix ({j : Fin n // j ≠ i} → m) ({j : Fin n // j ≠ i} → m) 𝕜 :=
  Matrix.partialTraceRight (Matrix.sitePerm i X)

/-- Definitional unfolding of `partialTraceCompl`. -/
theorem partialTraceCompl_def [Fintype m] {n : ℕ} (i : Fin n)
    (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    partialTraceCompl i X = Matrix.partialTraceRight (Matrix.sitePerm i X) := by rfl

/-- Entrywise formula for `partialTraceCompl i X`. -/
theorem partialTraceCompl_apply [Fintype m] {n : ℕ} (i : Fin n)
    (X : Matrix (Fin n → m) (Fin n → m) 𝕜)
    (p q : {j : Fin n // j ≠ i} → m) :
    partialTraceCompl i X p q =
      ∑ a : m, X ((Matrix.piSplitRight i (fun _ : Fin n ↦ m)).symm (p, a))
        ((Matrix.piSplitRight i (fun _ : Fin n ↦ m)).symm (q, a)) := by
  rw [partialTraceCompl_def, Matrix.partialTraceRight_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Matrix.sitePerm_apply i X (p, a) (q, a)

@[simp]
theorem partialTraceCompl_add [Fintype m] {n : ℕ} (i : Fin n)
    (X Y : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    partialTraceCompl i (X + Y) = partialTraceCompl i X + partialTraceCompl i Y := by
  simp [partialTraceCompl]

@[simp]
theorem partialTraceCompl_smul [Fintype m] {n : ℕ} (i : Fin n) (r : ℝ)
    (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    partialTraceCompl i (r • X) = r • partialTraceCompl i X := by
  simp [partialTraceCompl]

@[simp]
theorem partialTraceCompl_neg [Fintype m] {n : ℕ} (i : Fin n)
    (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    partialTraceCompl i (-X) = -partialTraceCompl i X := by
  rw [← neg_one_smul ℝ X, partialTraceCompl_smul, neg_one_smul]

@[simp]
theorem partialTraceCompl_sub [Fintype m] {n : ℕ} (i : Fin n)
    (X Y : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    partialTraceCompl i (X - Y) = partialTraceCompl i X - partialTraceCompl i Y := by
  rw [sub_eq_add_neg, partialTraceCompl_add, partialTraceCompl_neg, sub_eq_add_neg]

@[simp]
theorem partialTraceCompl_zero [Fintype m] {n : ℕ} (i : Fin n) :
    partialTraceCompl i (0 : Matrix (Fin n → m) (Fin n → m) 𝕜) = 0 := by
  simp [partialTraceCompl]

/-- `partialTraceCompl i` preserves Hermiticity. -/
theorem IsHermitian.partialTraceCompl [Fintype m] {n : ℕ} (i : Fin n)
    {X : Matrix (Fin n → m) (Fin n → m) 𝕜} (hX : X.IsHermitian) :
    (partialTraceCompl i X).IsHermitian := by
  rw [Matrix.IsHermitian, partialTraceCompl_def, ← Matrix.partialTraceRight_conjTranspose,
    ← Matrix.sitePerm_conjTranspose, hX.eq]

private lemma trace_sitePerm_fin [Fintype m] {n : ℕ} (i : Fin n)
    (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    (Matrix.sitePerm i X).trace = X.trace := by
  classical
  rw [Matrix.sitePerm_def, Matrix.trace, Matrix.trace]
  exact Equiv.sum_comp (Matrix.piSplitRight i (fun _ : Fin n ↦ m)).symm (fun σ ↦ X σ σ)

/-- Trace preservation: `(partialTraceCompl i X).trace = X.trace`. -/
@[simp]
theorem trace_partialTraceCompl [Fintype m] {n : ℕ} (i : Fin n)
    (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    (partialTraceCompl i X).trace = X.trace := by
  rw [partialTraceCompl_def, Matrix.trace_partialTraceRight, trace_sitePerm_fin]

/-- `partialTraceCompl i` on `Matrix.piKronecker` replaces site `i` by its scalar trace. -/
theorem partialTraceCompl_piKronecker [Fintype m] {n : ℕ} (i : Fin n)
    (M : Fin n → Matrix m m 𝕜) :
    partialTraceCompl i (Matrix.piKronecker M) =
      (M i).trace • Matrix.piKronecker (fun j : {j : Fin n // j ≠ i} ↦ M j.1) := by
  rw [partialTraceCompl_def, Matrix.sitePerm_piKronecker, Matrix.partialTraceRight_kronecker]

/-- At `n = 1`, `partialTraceCompl 0 X = 0 ↔ X.trace = 0`. -/
theorem partialTraceCompl_zero_eq_zero_iff_trace_zero [Fintype m]
    (X : Matrix (Fin 1 → m) (Fin 1 → m) 𝕜) :
    partialTraceCompl (0 : Fin 1) X = 0 ↔ X.trace = 0 := by
  constructor
  · intro h
    have htr := congrArg Matrix.trace h
    rwa [trace_partialTraceCompl, Matrix.trace_zero] at htr
  · intro h
    ext p q
    have hpq : p = q := by
      funext j
      exact False.elim (j.2 (Fin.eq_zero j.1))
    subst hpq
    have hsub : ∀ p' : {j : Fin 1 // j ≠ 0} → m, p' = p := fun p' ↦ by
      funext j
      exact False.elim (j.2 (Fin.eq_zero j.1))
    have htr : (partialTraceCompl (0 : Fin 1) X).trace = 0 := by
      rw [trace_partialTraceCompl, h]
    change ∑ r : {j : Fin 1 // j ≠ 0} → m, partialTraceCompl (0 : Fin 1) X r r = 0 at htr
    have hsingle : partialTraceCompl (0 : Fin 1) X p p =
        ∑ r : {j : Fin 1 // j ≠ 0} → m, partialTraceCompl (0 : Fin 1) X r r := by
      symm
      exact Fintype.sum_eq_single p fun r hr ↦ False.elim (hr (hsub r))
    rw [hsingle, htr]
    simp

/-- Weighted local-channel decomposition of an $n$-qudit operator `Δ`: nonnegative weights
`c : Fin n → ℝ` and Hermitian terms `D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜` satisfying
`partialTraceCompl i (D i) = 0`, `schattenNorm 1 (D i) ≤ 2 * c i`, and `Δ = ∑ i, D i`. -/
def IsWassersteinDecomp [Fintype m] [DecidableEq m] {n : ℕ} (c : Fin n → ℝ)
    (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜)
    (Δ : Matrix (Fin n → m) (Fin n → m) 𝕜) : Prop :=
  (∀ i, 0 ≤ c i) ∧
  (∀ i, (D i).IsHermitian) ∧
  (∀ i, partialTraceCompl i (D i) = 0) ∧
  (∀ i, Matrix.schattenNorm 1 (D i) ≤ 2 * c i) ∧
  Δ = ∑ i : Fin n, D i

/-- Definitional unfolding of `IsWassersteinDecomp`. -/
theorem isWassersteinDecomp_def [Fintype m] [DecidableEq m] {n : ℕ} (c : Fin n → ℝ)
    (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜)
    (Δ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    IsWassersteinDecomp c D Δ =
      ((∀ i, 0 ≤ c i) ∧ (∀ i, (D i).IsHermitian) ∧ (∀ i, partialTraceCompl i (D i) = 0) ∧
        (∀ i, Matrix.schattenNorm 1 (D i) ≤ 2 * c i) ∧ Δ = ∑ i : Fin n, D i) := by rfl

private def finComplLastEquiv (k : ℕ) : {j : Fin (k + 1) // j ≠ Fin.last k} ≃ Fin k where
  toFun j := ⟨j.1.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.1.isLt) fun h ↦
    j.2 (Fin.ext h)⟩
  invFun r := ⟨Fin.castSucc r, Fin.castSucc_ne_last r⟩
  left_inv j := by ext; rfl
  right_inv r := by ext; rfl

/-- Every Hermitian traceless $n$-qudit operator `Δ` on a nonempty local alphabet `m` admits a
valid `IsWassersteinDecomp` decomposition. -/
theorem exists_isWassersteinDecomp [Fintype m] [DecidableEq m] [Nonempty m] {n : ℕ}
    {Δ : Matrix (Fin n → m) (Fin n → m) 𝕜} (hΔ_herm : Δ.IsHermitian) (hΔ_tr : Δ.trace = 0) :
    ∃ c D, IsWassersteinDecomp c D Δ := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  induction n with
  | zero =>
      have hΔ0 : Δ = 0 := by
        let e₀ : Fin 0 → m := fun j ↦ Fin.elim0 j
        have hsub : ∀ σ : Fin 0 → m, σ = e₀ := fun σ ↦ funext fun j ↦ Fin.elim0 j
        have he₀ : Δ e₀ e₀ = 0 := by
          have hsum : Δ.trace = Δ e₀ e₀ :=
            Fintype.sum_eq_single e₀ fun σ hσ ↦ False.elim (hσ (hsub σ))
          rw [← hsum, hΔ_tr]
        ext σ τ
        rw [hsub σ, hsub τ, he₀]
        rfl
      refine ⟨0, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, by simp [hΔ0]⟩
  | succ k ih =>
      let ω : Matrix m m 𝕜 := Matrix.single i₀ i₀ (1 : 𝕜)
      have hω_herm : ω.IsHermitian := by
        ext a b
        by_cases ha : i₀ = a <;> by_cases hb : i₀ = b <;> simp [ω, Matrix.single_apply, ha, hb]
      have hω_tr : ω.trace = 1 := by simp [ω]
      let M : Matrix ({j : Fin (k + 1) // j ≠ Fin.last k} → m)
          ({j : Fin (k + 1) // j ≠ Fin.last k} → m) 𝕜 :=
        partialTraceCompl (Fin.last k) Δ
      have hM_herm : M.IsHermitian := IsHermitian.partialTraceCompl (Fin.last k) hΔ_herm
      have hM_tr : M.trace = 0 := by rw [trace_partialTraceCompl, hΔ_tr]
      let eSub := finComplLastEquiv k
      let eFun : (Fin k → m) ≃ ({j : Fin (k + 1) // j ≠ Fin.last k} → m) :=
        Equiv.arrowCongr eSub.symm (Equiv.refl m)
      let Y : Matrix (Fin k → m) (Fin k → m) 𝕜 := M.submatrix eFun eFun
      have hY_herm : Y.IsHermitian := hM_herm.submatrix eFun
      have hY_tr : Y.trace = 0 := by
        change ∑ x : Fin k → m, M (eFun x) (eFun x) = 0
        rw [Equiv.sum_comp eFun (fun p ↦ M p p)]
        exact hM_tr
      obtain ⟨c', D', _, hD'_herm, hD'_tr, _, hY_sum⟩ := ih hY_herm hY_tr
      let liftK : Matrix (Fin k → m) (Fin k → m) 𝕜 →
          Matrix (Fin (k + 1) → m) (Fin (k + 1) → m) 𝕜 := fun Z ↦
        ((Z.submatrix eFun.symm eFun.symm) ⊗ₖ ω).submatrix
          (Matrix.piSplitRight (Fin.last k) (fun _ : Fin (k + 1) ↦ m))
          (Matrix.piSplitRight (Fin.last k) (fun _ : Fin (k + 1) ↦ m))
      let L : Matrix (Fin (k + 1) → m) (Fin (k + 1) → m) 𝕜 :=
        (M ⊗ₖ ω).submatrix
          (Matrix.piSplitRight (Fin.last k) (fun _ : Fin (k + 1) ↦ m))
          (Matrix.piSplitRight (Fin.last k) (fun _ : Fin (k + 1) ↦ m))
      have hL_herm : L.IsHermitian :=
        (hM_herm.kronecker hω_herm).submatrix _
      have hL_pt : partialTraceCompl (Fin.last k) L = M := by
        have hsite : Matrix.sitePerm (Fin.last k) L = M ⊗ₖ ω := by
          ext ⟨p, a⟩ ⟨q, b⟩
          simp [Matrix.sitePerm_apply, L]
        rw [partialTraceCompl_def, hsite, Matrix.partialTraceRight_kronecker, hω_tr, one_smul]
      have hsum_lift : ∑ r : Fin k, liftK (D' r) = L := by
        have hY_M : (∑ r : Fin k, D' r).submatrix eFun.symm eFun.symm = M := by
          rw [← hY_sum]
          ext p q
          simp [Y]
        ext σ τ
        simp only [Matrix.sum_apply, liftK, L, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          ← Finset.sum_mul]
        congr 1
        rw [← hY_M]
        simp [Matrix.submatrix_apply, Matrix.sum_apply]
      let D : Fin (k + 1) → Matrix (Fin (k + 1) → m) (Fin (k + 1) → m) 𝕜 :=
        Fin.snoc (fun r : Fin k ↦ liftK (D' r)) (Δ - L)
      let c : Fin (k + 1) → ℝ := fun i ↦ (1 / 2 : ℝ) * Matrix.schattenNorm 1 (D i)
      refine ⟨c, D, fun i ↦ mul_nonneg (by norm_num) (Matrix.schattenNorm_nonneg 1 _),
        fun i ↦ ?_, fun i ↦ ?_, fun i ↦ by dsimp only [c]; linarith, ?_⟩
      · refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · dsimp only [D]
          rw [Fin.snoc_last]
          exact hΔ_herm.sub hL_herm
        · dsimp only [D, liftK]
          rw [Fin.snoc_castSucc]
          exact (((hD'_herm r).submatrix eFun.symm).kronecker hω_herm).submatrix _
      · refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simp [D, hL_pt, M]
        · simp only [D, Fin.snoc_castSucc]
          ext P Q
          rw [partialTraceCompl_apply, Matrix.zero_apply]
          let p' : {s : Fin k // s ≠ r} → m := fun s ↦
            P ⟨Fin.castSucc s.1, fun h ↦ s.2 (Fin.castSucc_injective k h)⟩
          let q' : {s : Fin k // s ≠ r} → m := fun s ↦
            Q ⟨Fin.castSucc s.1, fun h ↦ s.2 (Fin.castSucc_injective k h)⟩
          let aLast : m := P ⟨Fin.last k, (Fin.castSucc_ne_last r).symm⟩
          let bLast : m := Q ⟨Fin.last k, (Fin.castSucc_ne_last r).symm⟩
          have hterm (a : m) :
              liftK (D' r)
                  ((Matrix.piSplitRight (Fin.castSucc r) (fun _ ↦ m)).symm (P, a))
                  ((Matrix.piSplitRight (Fin.castSucc r) (fun _ ↦ m)).symm (Q, a)) =
                D' r ((Matrix.piSplitRight r (fun _ ↦ m)).symm (p', a))
                    ((Matrix.piSplitRight r (fun _ ↦ m)).symm (q', a)) *
                  ω aLast bLast := by
            let σa := (Matrix.piSplitRight (Fin.castSucc r) (fun _ ↦ m)).symm (P, a)
            let τa := (Matrix.piSplitRight (Fin.castSucc r) (fun _ ↦ m)).symm (Q, a)
            have hσ_last : σa (Fin.last k) = aLast :=
              Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin (k + 1) ↦ m)
                (Fin.castSucc_ne_last r).symm P a
            have hτ_last : τa (Fin.last k) = bLast :=
              Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin (k + 1) ↦ m)
                (Fin.castSucc_ne_last r).symm Q a
            have hσ_sub : eFun.symm (Matrix.piSplitRight (Fin.last k) (fun _ ↦ m) σa).1 =
                (Matrix.piSplitRight r (fun _ ↦ m)).symm (p', a) := by
              funext s
              have hlhs : eFun.symm (Matrix.piSplitRight (Fin.last k) (fun _ ↦ m) σa).1 s =
                  σa (Fin.castSucc s) := by
                dsimp only [eFun, eSub, finComplLastEquiv]
                simp [Matrix.piSplitRight_apply_fst]
              rw [hlhs]
              dsimp only [σa]
              by_cases hs : s = r
              · subst hs
                rw [Matrix.piSplitRight_symm_apply_self, Matrix.piSplitRight_symm_apply_self]
              · have hcs : Fin.castSucc s ≠ Fin.castSucc r :=
                  fun h ↦ hs (Fin.castSucc_injective k h)
                rw [Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin (k + 1) ↦ m) hcs P a,
                  Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin k ↦ m) hs p' a]
            have hτ_sub : eFun.symm (Matrix.piSplitRight (Fin.last k) (fun _ ↦ m) τa).1 =
                (Matrix.piSplitRight r (fun _ ↦ m)).symm (q', a) := by
              funext s
              have hlhs : eFun.symm (Matrix.piSplitRight (Fin.last k) (fun _ ↦ m) τa).1 s =
                  τa (Fin.castSucc s) := by
                dsimp only [eFun, eSub, finComplLastEquiv]
                simp [Matrix.piSplitRight_apply_fst]
              rw [hlhs]
              dsimp only [τa]
              by_cases hs : s = r
              · subst hs
                rw [Matrix.piSplitRight_symm_apply_self, Matrix.piSplitRight_symm_apply_self]
              · have hcs : Fin.castSucc s ≠ Fin.castSucc r :=
                  fun h ↦ hs (Fin.castSucc_injective k h)
                rw [Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin (k + 1) ↦ m) hcs Q a,
                  Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin k ↦ m) hs q' a]
            dsimp only [liftK]
            simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
            rw [hσ_sub, hτ_sub,
              Matrix.piSplitRight_apply_snd (α := fun _ ↦ m) (Fin.last k) σa,
              Matrix.piSplitRight_apply_snd (α := fun _ ↦ m) (Fin.last k) τa,
              hσ_last, hτ_last]
          simp_rw [hterm, ← Finset.sum_mul]
          have hpt0 : ∑ a : m, D' r ((Matrix.piSplitRight r (fun _ ↦ m)).symm (p', a))
              ((Matrix.piSplitRight r (fun _ ↦ m)).symm (q', a)) = 0 := by
            rw [← partialTraceCompl_apply, hD'_tr r, Matrix.zero_apply]
          rw [hpt0, zero_mul]
      · rw [Fin.sum_univ_castSucc]
        simp only [D, Fin.snoc_castSucc, Fin.snoc_last, hsum_lift]
        abel

/-- The quantum Wasserstein distance of order 1 between two $n$-qudit matrices `σ₁, σ₀`
(De Palma, Marvian, Trevisan, and Lloyd 2021). -/
def quantumWassersteinOne [Fintype m] [DecidableEq m] {n : ℕ}
    (σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) : ℝ :=
  sInf {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
    IsWassersteinDecomp c D (σ₁ - σ₀) ∧ r = ∑ i : Fin n, c i}

/-- Definitional unfolding of `quantumWassersteinOne`. -/
theorem quantumWassersteinOne_def [Fintype m] [DecidableEq m] {n : ℕ}
    (σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    quantumWassersteinOne σ₁ σ₀ =
      sInf {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
        IsWassersteinDecomp c D (σ₁ - σ₀) ∧ r = ∑ i : Fin n, c i} := by rfl

private lemma isWassersteinDecomp_bddBelow [Fintype m] [DecidableEq m] {n : ℕ}
    (Δ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    BddBelow {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
      IsWassersteinDecomp c D Δ ∧ r = ∑ i : Fin n, c i} :=
  ⟨0, by rintro r ⟨c, D, hcD, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ hcD.1 i⟩

/-- Nonnegativity of `quantumWassersteinOne`. -/
theorem quantumWassersteinOne_nonneg [Fintype m] [DecidableEq m] {n : ℕ}
    (σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    0 ≤ quantumWassersteinOne σ₁ σ₀ := by
  rw [quantumWassersteinOne_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hcD, hsum⟩ ↦
    hsum ▸ Finset.sum_nonneg fun i _ ↦ hcD.1 i

/-- Reflexivity: `quantumWassersteinOne σ σ = 0`. -/
@[simp]
theorem quantumWassersteinOne_self [Fintype m] [DecidableEq m] {n : ℕ}
    (σ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    quantumWassersteinOne σ σ = 0 := by
  refine le_antisymm ?_ (quantumWassersteinOne_nonneg σ σ)
  refine csInf_le (isWassersteinDecomp_bddBelow (σ - σ)) ?_
  refine ⟨0, 0, ⟨fun _ ↦ le_rfl, fun _ ↦ Matrix.isHermitian_zero, fun i ↦ by simp,
    fun _ ↦ by simp [Matrix.schattenNorm_zero zero_lt_one], by simp⟩, by simp⟩

/-- Symmetry: `quantumWassersteinOne σ₁ σ₀ = quantumWassersteinOne σ₀ σ₁`. -/
theorem quantumWassersteinOne_symm [Fintype m] [DecidableEq m] {n : ℕ}
    (σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    quantumWassersteinOne σ₁ σ₀ = quantumWassersteinOne σ₀ σ₁ := by
  have hneg (A : Matrix (Fin n → m) (Fin n → m) 𝕜) :
      Matrix.schattenNorm 1 (-A) = Matrix.schattenNorm 1 A := by
    rw [← neg_one_smul 𝕜 A, Matrix.schattenNorm_smul zero_lt_one]
    simp
  have hset :
      {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
        IsWassersteinDecomp c D (σ₁ - σ₀) ∧ r = ∑ i : Fin n, c i} =
      {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
        IsWassersteinDecomp c D (σ₀ - σ₁) ∧ r = ∑ i : Fin n, c i} := by
    ext r
    constructor <;>
    · rintro ⟨c, D, ⟨hc, hDh, htr, hnorm, hsum⟩, hr⟩
      refine ⟨c, fun i ↦ -D i, ⟨hc, fun i ↦ (hDh i).neg, fun i ↦ by simp [htr i],
        fun i ↦ by simpa only [hneg] using hnorm i, ?_⟩, hr⟩
      simp [Finset.sum_neg_distrib, ← hsum]
  rw [quantumWassersteinOne_def, hset, quantumWassersteinOne_def]

/-- Upper bound: any valid `IsWassersteinDecomp c D (σ₁ - σ₀)` gives
`quantumWassersteinOne σ₁ σ₀ ≤ ∑ i, c i`. -/
theorem quantumWassersteinOne_le_of_decomp [Fintype m] [DecidableEq m] {n : ℕ}
    {σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    {c : Fin n → ℝ} {D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hcD : IsWassersteinDecomp c D (σ₁ - σ₀)) :
    quantumWassersteinOne σ₁ σ₀ ≤ ∑ i : Fin n, c i := by
  rw [quantumWassersteinOne_def]
  exact csInf_le (isWassersteinDecomp_bddBelow (σ₁ - σ₀)) ⟨c, D, hcD, rfl⟩

private lemma schattenNorm_one_finset_sum {ι : Type*} (s : Finset ι)
    {p : Type*} [Fintype p] [DecidableEq p] (f : ι → Matrix p p 𝕜) :
    Matrix.schattenNorm 1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.schattenNorm 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.schattenNorm_zero zero_lt_one]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.schattenNorm_add_le le_rfl (f a) (∑ i ∈ s, f i)).trans
        (add_le_add le_rfl ih)

/-- Trace-distance lower bound `(1 / 2) * schattenNorm 1 (σ₁ - σ₀) ≤ quantumWassersteinOne σ₁ σ₀`
for equal-trace Hermitian matrices `σ₁, σ₀` on a nonempty local alphabet `m`. -/
theorem half_schattenNorm_one_le_quantumWassersteinOne [Fintype m] [DecidableEq m] [Nonempty m]
    {n : ℕ} {σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hσ₁ : σ₁.IsHermitian) (hσ₀ : σ₀.IsHermitian) (htr : σ₁.trace = σ₀.trace) :
    (1 / 2 : ℝ) * Matrix.schattenNorm 1 (σ₁ - σ₀) ≤ quantumWassersteinOne σ₁ σ₀ := by
  obtain ⟨c₀, D₀, h₀⟩ := exists_isWassersteinDecomp (hσ₁.sub hσ₀)
    (by rw [Matrix.trace_sub, htr, sub_self])
  refine le_csInf ⟨∑ i, c₀ i, c₀, D₀, h₀, rfl⟩ ?_
  rintro r ⟨c, D, ⟨_, _, _, hnorm, hsum⟩, rfl⟩
  have hnorm_sum : Matrix.schattenNorm 1 (σ₁ - σ₀) ≤ ∑ i : Fin n, Matrix.schattenNorm 1 (D i) := by
    rw [hsum]
    exact schattenNorm_one_finset_sum Finset.univ D
  calc (1 / 2 : ℝ) * Matrix.schattenNorm 1 (σ₁ - σ₀)
      ≤ (1 / 2 : ℝ) * ∑ i : Fin n, Matrix.schattenNorm 1 (D i) :=
        mul_le_mul_of_nonneg_left hnorm_sum (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin n, (2 * c i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hnorm i) (by norm_num)
    _ = ∑ i : Fin n, c i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Strict metric positivity on density matrices: `quantumWassersteinOne σ₁ σ₀ = 0 ↔ σ₁ = σ₀`. -/
theorem quantumWassersteinOne_eq_zero_iff [Fintype m] [DecidableEq m] {n : ℕ}
    {σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) :
    quantumWassersteinOne σ₁ σ₀ = 0 ↔ σ₁ = σ₀ := by
  constructor
  · intro h0
    rcases isEmpty_or_nonempty m with hempty | hne
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · let e₀ : Fin 0 → m := fun j ↦ Fin.elim0 j
        have hsub : ∀ σ : Fin 0 → m, σ = e₀ := fun σ ↦ funext fun j ↦ Fin.elim0 j
        have h1 : σ₁ e₀ e₀ = 1 := by
          have hsum : σ₁.trace = σ₁ e₀ e₀ :=
            Fintype.sum_eq_single e₀ fun σ hσ ↦ False.elim (hσ (hsub σ))
          rw [← hsum, hσ₁.trace]
        have h2 : σ₀ e₀ e₀ = 1 := by
          have hsum : σ₀.trace = σ₀ e₀ e₀ :=
            Fintype.sum_eq_single e₀ fun σ hσ ↦ False.elim (hσ (hsub σ))
          rw [← hsum, hσ₀.trace]
        ext σ τ
        rw [hsub σ, hsub τ, h1, h2]
      · obtain ⟨f⟩ := hσ₁.nonempty
        exact False.elim (hempty.false (f ⟨0, hn⟩))
    · have hle := half_schattenNorm_one_le_quantumWassersteinOne hσ₁.isHermitian hσ₀.isHermitian
        (by rw [hσ₁.trace, hσ₀.trace])
      rw [h0] at hle
      have hnonneg : 0 ≤ Matrix.schattenNorm 1 (σ₁ - σ₀) := Matrix.schattenNorm_nonneg 1 _
      have hnorm0 : Matrix.schattenNorm 1 (σ₁ - σ₀) = 0 := by linarith
      exact sub_eq_zero.mp ((Matrix.schattenNorm_eq_zero_iff zero_lt_one).mp hnorm0)
  · rintro rfl
    exact quantumWassersteinOne_self σ₁

/-- Triangle inequality for `quantumWassersteinOne` on equal-trace Hermitian matrices. -/
theorem quantumWassersteinOne_triangle [Fintype m] [DecidableEq m] [Nonempty m] {n : ℕ}
    {σ₂ σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hσ₂ : σ₂.IsHermitian) (hσ₁ : σ₁.IsHermitian) (hσ₀ : σ₀.IsHermitian)
    (htr₂₁ : σ₂.trace = σ₁.trace) (htr₁₀ : σ₁.trace = σ₀.trace) :
    quantumWassersteinOne σ₂ σ₀ ≤
      quantumWassersteinOne σ₂ σ₁ + quantumWassersteinOne σ₁ σ₀ := by
  let S₂₁ := {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
    IsWassersteinDecomp c D (σ₂ - σ₁) ∧ r = ∑ i : Fin n, c i}
  let S₁₀ := {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
    IsWassersteinDecomp c D (σ₁ - σ₀) ∧ r = ∑ i : Fin n, c i}
  obtain ⟨c₂₁, D₂₁, h₀⟩ := exists_isWassersteinDecomp (hσ₂.sub hσ₁)
    (by rw [Matrix.trace_sub, htr₂₁, sub_self])
  obtain ⟨c₁₀, D₁₀, h₁⟩ := exists_isWassersteinDecomp (hσ₁.sub hσ₀)
    (by rw [Matrix.trace_sub, htr₁₀, sub_self])
  have hne₂₁ : S₂₁.Nonempty := ⟨∑ i, c₂₁ i, c₂₁, D₂₁, h₀, rfl⟩
  have hne₁₀ : S₁₀.Nonempty := ⟨∑ i, c₁₀ i, c₁₀, D₁₀, h₁, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₂₁, hr₂₁, hlt₂₁⟩ := Real.lt_sInf_add_pos hne₂₁ (half_pos hε)
  obtain ⟨r₁₀, hr₁₀, hlt₁₀⟩ := Real.lt_sInf_add_pos hne₁₀ (half_pos hε)
  rcases hr₂₁ with ⟨cA, DA, ⟨hcA, hDA_h, hDA_tr, hDA_n, hDA_s⟩, rfl⟩
  rcases hr₁₀ with ⟨cB, DB, ⟨hcB, hDB_h, hDB_tr, hDB_n, hDB_s⟩, rfl⟩
  have hcD : IsWassersteinDecomp (fun i ↦ cA i + cB i) (fun i ↦ DA i + DB i) (σ₂ - σ₀) := by
    refine ⟨fun i ↦ add_nonneg (hcA i) (hcB i), fun i ↦ (hDA_h i).add (hDB_h i),
      fun i ↦ by simp [hDA_tr i, hDB_tr i], fun i ↦ ?_, ?_⟩
    · calc Matrix.schattenNorm 1 (DA i + DB i)
          ≤ Matrix.schattenNorm 1 (DA i) + Matrix.schattenNorm 1 (DB i) :=
            Matrix.schattenNorm_add_le le_rfl (DA i) (DB i)
        _ ≤ 2 * cA i + 2 * cB i := add_le_add (hDA_n i) (hDB_n i)
        _ = 2 * (cA i + cB i) := by ring
    · rw [Finset.sum_add_distrib, ← hDA_s, ← hDB_s]
      abel
  have hle := quantumWassersteinOne_le_of_decomp hcD
  rw [Finset.sum_add_distrib] at hle
  have h21_eq : quantumWassersteinOne σ₂ σ₁ = sInf S₂₁ := rfl
  have h10_eq : quantumWassersteinOne σ₁ σ₀ = sInf S₁₀ := rfl
  linarith

/-- Equivalence with the density-pair formulation of De Palma, Marvian, Trevisan, and Lloyd (2021):
for equal-trace Hermitian matrices `σ₁, σ₀` on a nonempty local alphabet `m`,
`quantumWassersteinOne σ₁ σ₀` equals the infimum of `∑ i, c i` over nonnegative weights `c i` and
neighboring density-matrix pairs `(τ₁ i, τ₀ i)` satisfying
`partialTraceCompl i (τ₁ i) = partialTraceCompl i (τ₀ i)` and
`σ₁ - σ₀ = ∑ i, c i • (τ₁ i - τ₀ i)`. -/
theorem quantumWassersteinOne_eq_sInf_densityPairs [Fintype m] [DecidableEq m] [Nonempty m]
    {n : ℕ} {σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hσ₁ : σ₁.IsHermitian) (hσ₀ : σ₀.IsHermitian) (htr : σ₁.trace = σ₀.trace) :
    quantumWassersteinOne σ₁ σ₀ =
      sInf {r : ℝ | ∃ (c : Fin n → ℝ)
        (τ₁ τ₀ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
        (∀ i, 0 ≤ c i) ∧
        (∀ i, (τ₁ i).IsDensityMatrix ∧ (τ₀ i).IsDensityMatrix) ∧
        (∀ i, partialTraceCompl i (τ₁ i) = partialTraceCompl i (τ₀ i)) ∧
        σ₁ - σ₀ = ∑ i : Fin n, c i • (τ₁ i - τ₀ i) ∧
        r = ∑ i : Fin n, c i} := by
  let S_pair := {r : ℝ | ∃ (c : Fin n → ℝ)
    (τ₁ τ₀ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
    (∀ i, 0 ≤ c i) ∧
    (∀ i, (τ₁ i).IsDensityMatrix ∧ (τ₀ i).IsDensityMatrix) ∧
    (∀ i, partialTraceCompl i (τ₁ i) = partialTraceCompl i (τ₀ i)) ∧
    σ₁ - σ₀ = ∑ i : Fin n, c i • (τ₁ i - τ₀ i) ∧
    r = ∑ i : Fin n, c i}
  have hbdd_pair : BddBelow S_pair :=
    ⟨0, by rintro r ⟨c, _, _, hc, _, _, _, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ hc i⟩
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let ω : Matrix m m 𝕜 := Matrix.single i₀ i₀ (1 : 𝕜)
  have hω_dens : ω.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, by simp [ω]⟩
    have h1 : ωᴴ * ω = ω := by
      ext a b
      simp only [ω, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · subst ha hb; simp
      · subst ha; simp [Ne.symm hb]
      · subst hb; simp [Ne.symm ha]
      · simp [Ne.symm ha]
    rw [← h1]
    exact Matrix.posSemidef_conjTranspose_mul_self ω
  let ρRef : Matrix (Fin n → m) (Fin n → m) 𝕜 := tensorState n ω
  have hρRef_dens : ρRef.IsDensityMatrix := IsDensityMatrix.tensorState n hω_dens
  have hto_pair : ∀ {c : Fin n → ℝ} {D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜},
      IsWassersteinDecomp c D (σ₁ - σ₀) →
      ∃ (c' : Fin n → ℝ) (τ₁ τ₀ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
        (∀ i, 0 ≤ c' i) ∧ (∀ i, c' i ≤ c i) ∧
        (∀ i, (τ₁ i).IsDensityMatrix ∧ (τ₀ i).IsDensityMatrix) ∧
        (∀ i, partialTraceCompl i (τ₁ i) = partialTraceCompl i (τ₀ i)) ∧
        σ₁ - σ₀ = ∑ i : Fin n, c' i • (τ₁ i - τ₀ i) := by
    rintro c D ⟨_, hDh, hDtr, hDn, hDsum⟩
    let c' : Fin n → ℝ := fun i ↦ (1 / 2 : ℝ) * Matrix.schattenNorm 1 (D i)
    let Dpos : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜 :=
      fun i ↦ cfc (fun t : ℝ ↦ max t 0) (D i)
    let Dneg : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜 :=
      fun i ↦ cfc (fun t : ℝ ↦ max (-t) 0) (D i)
    let τ₁ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜 :=
      fun i ↦ if c' i = 0 then ρRef else (c' i)⁻¹ • Dpos i
    let τ₀ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜 :=
      fun i ↦ if c' i = 0 then ρRef else (c' i)⁻¹ • Dneg i
    have hD_jordan (i : Fin n) :
        (Dpos i).PosSemidef ∧ (Dneg i).PosSemidef ∧
        Dpos i - Dneg i = D i ∧
        RCLike.re (Dpos i).trace = c' i ∧ RCLike.re (Dneg i).trace = c' i := by
      have hfin := (D i).finite_real_spectrum
      have hpos_psd : (Dpos i).PosSemidef :=
        Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right t 0
      have hneg_psd : (Dneg i).PosSemidef :=
        Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right (-t) 0
      have hsub_eq : Dpos i - Dneg i = D i := by
        dsimp only [Dpos, Dneg]
        rw [← cfc_sub _ _ (D i) (hfin.continuousOn _) (hfin.continuousOn _)]
        conv_rhs => rw [← cfc_id' ℝ (D i) (hDh i).isSelfAdjoint]
        refine cfc_congr fun t _ ↦ ?_
        by_cases ht : 0 ≤ t
        · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
        · have hle : t ≤ 0 := le_of_not_ge ht
          simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
      have hadd_abs : Dpos i + Dneg i = CFC.abs (D i) := by
        have hcfc_abs : CFC.abs (D i) = cfc (abs : ℝ → ℝ) (D i) := by
          have hsq_psd : ((D i)ᴴ * D i).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
          have hXX : (D i)ᴴ * D i = cfc (fun t : ℝ ↦ t ^ 2) (D i) := by
            rw [(hDh i).eq, ← sq, cfc_pow_id (D i) 2 (hDh i).isSelfAdjoint]
          rw [CFC.abs, Matrix.star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hsq_psd.nonneg,
            cfcₙ_eq_cfc, hXX, ← cfc_comp Real.sqrt (fun t : ℝ ↦ t ^ 2) (D i)]
          exact cfc_congr fun t _ ↦ Real.sqrt_sq_eq_abs t
        dsimp only [Dpos, Dneg]
        rw [← cfc_add (hf := hfin.continuousOn _) (hg := hfin.continuousOn _), hcfc_abs]
        refine cfc_congr fun t _ ↦ ?_
        by_cases ht : 0 ≤ t
        · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht]
        · have hle : t ≤ 0 := le_of_not_ge ht
          simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), abs_of_nonpos hle]
      have htr_diff : RCLike.re (Dpos i).trace - RCLike.re (Dneg i).trace = 0 := by
        have h0 : (D i).trace = 0 := by
          rw [← trace_partialTraceCompl i (D i), hDtr i, Matrix.trace_zero]
        rw [← map_sub, ← Matrix.trace_sub, hsub_eq, h0, map_zero]
      have htr_sum : RCLike.re (Dpos i).trace + RCLike.re (Dneg i).trace =
          Matrix.schattenNorm 1 (D i) := by
        rw [← map_add, ← Matrix.trace_add, hadd_abs,
          Matrix.schattenNorm_eq_re_trace_rpow 1 (D i),
          CFC.rpow_one _ (Matrix.posSemidef_abs _).nonneg]
        simp
      refine ⟨hpos_psd, hneg_psd, hsub_eq, ?_, ?_⟩ <;>
        (dsimp only [c']; linarith)
    refine ⟨c', τ₁, τ₀,
      fun i ↦ mul_nonneg (by norm_num) (Matrix.schattenNorm_nonneg 1 _),
      fun i ↦ by dsimp only [c']; linarith [hDn i],
      fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · obtain ⟨hp_psd, hn_psd, _, hp_tr, hn_tr⟩ := hD_jordan i
      dsimp only [τ₁, τ₀]
      split_ifs with hc0
      · exact ⟨hρRef_dens, hρRef_dens⟩
      · have hc_pos : 0 < c' i := lt_of_le_of_ne
          (mul_nonneg (by norm_num) (Matrix.schattenNorm_nonneg 1 _)) (Ne.symm hc0)
        have hp_coe : (Dpos i).trace = (c' i : 𝕜) := by
          apply RCLike.ext
          · simp [hp_tr]
          · simpa using (RCLike.le_iff_re_im.mp hp_psd.trace_nonneg).2.symm
        have hn_coe : (Dneg i).trace = (c' i : 𝕜) := by
          apply RCLike.ext
          · simp [hn_tr]
          · simpa using (RCLike.le_iff_re_im.mp hn_psd.trace_nonneg).2.symm
        refine ⟨Matrix.isDensityMatrix_iff.mpr ⟨hp_psd.smul (inv_nonneg.mpr hc_pos.le), ?_⟩,
          Matrix.isDensityMatrix_iff.mpr ⟨hn_psd.smul (inv_nonneg.mpr hc_pos.le), ?_⟩⟩
        · rw [Matrix.trace_smul, hp_coe, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
            inv_mul_cancel₀ hc0, RCLike.ofReal_one]
        · rw [Matrix.trace_smul, hn_coe, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
            inv_mul_cancel₀ hc0, RCLike.ofReal_one]
    · obtain ⟨_, _, hsub_eq, _, _⟩ := hD_jordan i
      dsimp only [τ₁, τ₀]
      split_ifs with hc0
      · rfl
      · rw [partialTraceCompl_smul, partialTraceCompl_smul, ← sub_eq_zero, ← smul_sub,
          ← partialTraceCompl_sub, hsub_eq, hDtr i, smul_zero]
    · rw [hDsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨_, _, hsub_eq, _, _⟩ := hD_jordan i
      dsimp only [τ₁, τ₀]
      split_ifs with hc0
      · have hnorm0 : Matrix.schattenNorm 1 (D i) = 0 := by dsimp only [c'] at hc0; linarith
        rw [(Matrix.schattenNorm_eq_zero_iff zero_lt_one).mp hnorm0, hc0, zero_smul]
      · rw [← smul_sub, smul_inv_smul₀ hc0, hsub_eq]
  obtain ⟨c₀, D₀, h₀⟩ := exists_isWassersteinDecomp (hσ₁.sub hσ₀)
    (by rw [Matrix.trace_sub, htr, sub_self])
  obtain ⟨c₀', τ₁₀, τ₀₀, hc₀'0, _, hτ₀_d, hτ₀_pt, hτ₀_s⟩ := hto_pair h₀
  have hne_pair : S_pair.Nonempty := ⟨∑ i, c₀' i, c₀', τ₁₀, τ₀₀, hc₀'0, hτ₀_d, hτ₀_pt, hτ₀_s, rfl⟩
  have hne_decomp : {r : ℝ | ∃ (c : Fin n → ℝ) (D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
      IsWassersteinDecomp c D (σ₁ - σ₀) ∧ r = ∑ i : Fin n, c i}.Nonempty :=
    ⟨∑ i, c₀ i, c₀, D₀, h₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_pair ?_
    rintro r ⟨c, τ₁, τ₀, hc, hτd, hτpt, hsum, rfl⟩
    let D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜 := fun i ↦ c i • (τ₁ i - τ₀ i)
    have hcD : IsWassersteinDecomp c D (σ₁ - σ₀) := by
      refine ⟨hc, fun i ↦ ((hτd i).1.isHermitian.sub (hτd i).2.isHermitian).smul
        (IsSelfAdjoint.all (c i)), fun i ↦ ?_, fun i ↦ ?_, hsum⟩
      · simp [D, hτpt i]
      · dsimp only [D]
        have hsmul : c i • (τ₁ i - τ₀ i) = (c i : 𝕜) • (τ₁ i - τ₀ i) := by
          ext σ τ; simp [RCLike.real_smul_eq_coe_mul]
        rw [hsmul, Matrix.schattenNorm_smul zero_lt_one]
        have hcn : ‖(c i : 𝕜)‖ = c i := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (hc i)]
        rw [hcn]
        have htri : Matrix.schattenNorm 1 (τ₁ i - τ₀ i) ≤ 2 := by
          calc Matrix.schattenNorm 1 (τ₁ i - τ₀ i)
              = Matrix.schattenNorm 1 (τ₁ i + (-1 : 𝕜) • τ₀ i) := by
                rw [sub_eq_add_neg, neg_one_smul]
            _ ≤ Matrix.schattenNorm 1 (τ₁ i) + Matrix.schattenNorm 1 ((-1 : 𝕜) • τ₀ i) :=
                Matrix.schattenNorm_add_le le_rfl _ _
            _ = 1 + 1 := by
                rw [Matrix.schattenNorm_smul zero_lt_one, norm_neg, norm_one, one_mul,
                  schattenNorm_one_of_posSemidef (hτd i).1.posSemidef, (hτd i).1.re_trace,
                  schattenNorm_one_of_posSemidef (hτd i).2.posSemidef, (hτd i).2.re_trace]
            _ = 2 := by norm_num
        nlinarith [hc i]
    exact quantumWassersteinOne_le_of_decomp hcD
  · refine le_csInf hne_decomp ?_
    rintro r ⟨c, D, hcD, rfl⟩
    obtain ⟨c', τ₁, τ₀, hc'0, hc'le, hτd, hτpt, hsum⟩ := hto_pair hcD
    have hmem : (∑ i, c' i) ∈ S_pair := ⟨c', τ₁, τ₀, hc'0, hτd, hτpt, hsum, rfl⟩
    exact (csInf_le hbdd_pair hmem).trans (Finset.sum_le_sum fun i _ ↦ hc'le i)

end QuantumWasserstein

end Papers.arxiv_2212_02314
