module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import «Papers».arxiv_2211_12098.OneDimModel

/-!
# One-Dimensional OSM Block-Matrix Recurrences and Two-Fracture Reflection Factor

Trace-vector recurrences `e^n = M_N⁻¹ N_N e^{n-1}` (Dirichlet and Neumann regimes), step
well-posedness, and the two-fracture reflection factor `\rho_{1D}` from Section 2 of Stefano
Berrone and Tommaso Vanzan, *Weak scalability of domain decomposition methods for discrete
fracture networks* (`arXiv:2211.12098`, `Vanzan_mini06.tex`,
lines 166–264).

## Source notes
- `Vanzan_mini06.tex`, line 231 writes `\widetilde{d}_j := p - 1/(L - \gamma_j)` for `j = 1, 2`;
  for `j = 2` (coupling from `F_1` at `\gamma_2`), Neumann b.c. at `\tau = L` yields
  `\widetilde{d}_2 = p - 1/\gamma_2`.
- Lines 166 and 218 write `\mathbf{v}^{n-1}` for `\mathbf{e}^{n-1}`; line 258 writes `\tau_1` for
  `\tau_2`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open scoped Matrix

private lemma jump_γ₂ {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ ν dL dR : ℝ} {v : ℝ → ℝ} {j : Fin N}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D bc N L γ₁ γ₂ ν (fun _ ↦ 0) v j) (hjN : j.val + 1 < N)
    (hd : HasOneSidedDerivAt v γ₂ dL dR) :
    match bc with
    | .dirichlet => if j.val = 0 then derivJump dL dR = L / (γ₂ * (L - γ₂)) * v γ₂
        else derivJump dL dR = -(1 / (γ₂ - γ₁)) * v γ₁ +
          (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁)) * v γ₂
    | .neumann => if j.val = 0 then derivJump dL dR = 1 / γ₂ * v γ₂
        else derivJump dL dR = -(1 / (γ₂ - γ₁)) * v γ₁ + 1 / (γ₂ - γ₁) * v γ₂ := by
  have h1 := hgeom.γ₂_pos; have h2 := hgeom.γ₂_lt_L
  cases bc <;> split_ifs with hj0
  · exact derivJump_hatFirstDirichlet h1 h2 (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatFirstDirichlet_of_solvesFracture1D hgeom hν hsol hj0).symm hd)
  · exact derivJump_hatMidDirichlet_right hgeom (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatMidDirichlet_of_solvesFracture1D hgeom hν hsol (Nat.pos_of_ne_zero hj0) hjN).symm hd)
  · exact derivJump_hatFirstNeumann h1 (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatFirstNeumann_of_solvesFracture1D hgeom hν hsol hj0).symm hd)
  · exact derivJump_hatMidNeumann_right hgeom (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatMidNeumann_of_solvesFracture1D hgeom hν hsol (Nat.pos_of_ne_zero hj0) hjN).symm hd)

private lemma jump_γ₁ {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ ν dL dR : ℝ} {v : ℝ → ℝ} {j : Fin N}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D bc N L γ₁ γ₂ ν (fun _ ↦ 0) v j) (hj0 : 0 < j.val)
    (hd : HasOneSidedDerivAt v γ₁ dL dR) :
    match bc with
    | .dirichlet => if j.val + 1 = N then derivJump dL dR = L / (γ₁ * (L - γ₁)) * v γ₁
        else derivJump dL dR = γ₂ / (γ₁ * (γ₂ - γ₁)) * v γ₁ - 1 / (γ₂ - γ₁) * v γ₂
    | .neumann => if j.val + 1 = N then derivJump dL dR = 1 / (L - γ₁) * v γ₁
        else derivJump dL dR = 1 / (γ₂ - γ₁) * v γ₁ - 1 / (γ₂ - γ₁) * v γ₂ := by
  have h1 := hgeom.γ₁_pos; have h2 : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
  cases bc <;> split_ifs with hjN
  · exact derivJump_hatLastDirichlet h1 h2 (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatLastDirichlet_of_solvesFracture1D hgeom hν hsol hjN).symm hd)
  · exact derivJump_hatMidDirichlet_left hgeom (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatMidDirichlet_of_solvesFracture1D hgeom hν hsol hj0
        (Nat.lt_of_le_of_ne j.isLt hjN)).symm hd)
  · exact derivJump_hatLastNeumann h1 h2 (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatLastNeumann_of_solvesFracture1D hgeom hν hsol hjN).symm hd)
  · exact derivJump_hatMidNeumann_left hgeom (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_hatMidNeumann_of_solvesFracture1D hgeom hν hsol hj0
        (Nat.lt_of_le_of_ne j.isLt hjN)).symm hd)

/-! ### 1. Trace Vector and Staircase Block Matrices -/

/-- Interleaved trace-value vector of length `2 * (N - 1)`: index `2 * m` holds `u m γ₂` and
index `2 * m + 1` holds `u (m + 1) γ₁`. -/
def traceVec (N : ℕ) (γ₁ γ₂ : ℝ) (u : Fin N → ℝ → ℝ) : Fin (2 * (N - 1)) → ℝ := fun i ↦
  if i.val % 2 = 0 then u ⟨i.val / 2, by omega⟩ γ₂ else u ⟨i.val / 2 + 1, by omega⟩ γ₁

theorem traceVec_def (N : ℕ) (γ₁ γ₂ : ℝ) (u : Fin N → ℝ → ℝ) : traceVec N γ₁ γ₂ u = fun i ↦
    if i.val % 2 = 0 then u ⟨i.val / 2, by omega⟩ γ₂
    else u ⟨i.val / 2 + 1, by omega⟩ γ₁ := by unfold traceVec; rfl

@[simp] theorem traceVec_two_mul (N : ℕ) (γ₁ γ₂ : ℝ) (u : Fin N → ℝ → ℝ) (m : Fin (N - 1)) :
    traceVec N γ₁ γ₂ u ⟨2 * m.val, by omega⟩ = u ⟨m.val, by omega⟩ γ₂ := by
  rw [traceVec_def]
  simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * m.val / 2 = m.val by omega]

@[simp] theorem traceVec_two_mul_add_one (N : ℕ) (γ₁ γ₂ : ℝ) (u : Fin N → ℝ → ℝ) (m : Fin (N - 1)) :
    traceVec N γ₁ γ₂ u ⟨2 * m.val + 1, by omega⟩ = u ⟨m.val + 1, by omega⟩ γ₁ := by
  rw [traceVec_def]; simp only [show (2 * m.val + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
    show (2 * m.val + 1) / 2 = m.val by omega]

/-- Symmetric block-diagonal matrix of size `2 * (N - 1)` with `1 × 1` boundary blocks `dFirst`,
`dLast` and `N - 2` copies of the `2 × 2` symmetric block `[[dMid1, offMid], [offMid, dMid2]]`. -/
def staircaseBlockDiag (N : ℕ) (dFirst dMid1 offMid dMid2 dLast : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ := Matrix.of fun i j ↦
  if i.val = 0 then (if j.val = 0 then dFirst else 0)
  else if i.val + 1 = 2 * (N - 1) then (if j.val + 1 = 2 * (N - 1) then dLast else 0)
  else if i.val % 2 = 1 then
    (if j.val = i.val then dMid1 else if j.val = i.val + 1 then offMid else 0)
  else (if j.val + 1 = i.val then offMid else if j.val = i.val then dMid2 else 0)

theorem staircaseBlockDiag_def (N : ℕ) (dFirst dMid1 offMid dMid2 dLast : ℝ) :
    staircaseBlockDiag N dFirst dMid1 offMid dMid2 dLast = Matrix.of fun i j ↦
      if i.val = 0 then (if j.val = 0 then dFirst else 0)
      else if i.val + 1 = 2 * (N - 1) then (if j.val + 1 = 2 * (N - 1) then dLast else 0)
      else if i.val % 2 = 1 then
        (if j.val = i.val then dMid1 else if j.val = i.val + 1 then offMid else 0)
      else (if j.val + 1 = i.val then offMid else if j.val = i.val then dMid2 else 0) := by
  unfold staircaseBlockDiag; rfl

/-- Nearest-neighbor trace coupling matrix of size `2 * (N - 1)` with parameters `(a, b, c, d₁,
d₂)`. -/
def staircaseBlockOff (N : ℕ) (a b c d₁ d₂ : ℝ) :
    Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ := Matrix.of fun i j ↦
  if i.val % 2 = 0 then
    if i.val + 2 = 2 * (N - 1) then (if j.val = i.val + 1 then d₁ else 0)
    else (if j.val = i.val + 1 then a else if j.val = i.val + 2 then b else 0)
  else
    if i.val = 1 then (if j.val = 0 then d₂ else 0)
    else (if j.val + 2 = i.val then b else if j.val + 1 = i.val then c else 0)

theorem staircaseBlockOff_def (N : ℕ) (a b c d₁ d₂ : ℝ) :
    staircaseBlockOff N a b c d₁ d₂ = Matrix.of fun i j ↦
      if i.val % 2 = 0 then
        if i.val + 2 = 2 * (N - 1) then (if j.val = i.val + 1 then d₁ else 0)
        else (if j.val = i.val + 1 then a else if j.val = i.val + 2 then b else 0)
      else
        if i.val = 1 then (if j.val = 0 then d₂ else 0)
        else (if j.val + 2 = i.val then b else if j.val + 1 = i.val then c else 0) := by
  unfold staircaseBlockOff; rfl

private lemma sum_ite_val_eq {n : ℕ} (k : Fin n) (c : ℝ) (v : Fin n → ℝ) :
    ∑ j : Fin n, (if j.val = k.val then c else 0) * v j = c * v k := by
  simp only [← Fin.ext_iff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_two_val_eq {n : ℕ} {k₀ k₁ : Fin n} (hne : k₀ ≠ k₁) (c₀ c₁ : ℝ)
    (v : Fin n → ℝ) :
    ∑ j : Fin n, (if j.val = k₀.val then c₀ else if j.val = k₁.val then c₁ else 0) * v j =
      c₀ * v k₀ + c₁ * v k₁ := by
  have h : ∀ j : Fin n, (if j.val = k₀.val then c₀ else if j.val = k₁.val then c₁ else 0) * v j =
      (if j = k₀ then c₀ * v j else 0) + (if j = k₁ then c₁ * v j else 0) := fun j ↦ by
    simp only [← Fin.ext_iff]; split_ifs with h0 h1 <;> simp_all
  simp [h, Finset.sum_add_distrib]

private lemma traceVec_ev {N : ℕ} (γ₁ γ₂ : ℝ) (u : Fin N → ℝ → ℝ) (k : ℕ) (hk : k < 2 * (N - 1))
    (he : k % 2 = 0) (j : Fin N) (hj : k / 2 = j.val) : traceVec N γ₁ γ₂ u ⟨k, hk⟩ = u j γ₂ := by
  rw [traceVec_def]; simp only [he, ↓reduceIte]; congr 1; exact Fin.ext hj

private lemma traceVec_od {N : ℕ} (γ₁ γ₂ : ℝ) (u : Fin N → ℝ → ℝ) (k : ℕ) (hk : k < 2 * (N - 1))
    (ho : k % 2 ≠ 0) (j : Fin N) (hj : k / 2 + 1 = j.val) :
    traceVec N γ₁ γ₂ u ⟨k, hk⟩ = u j γ₁ := by
  rw [traceVec_def]; simp only [ho, ↓reduceIte]; congr 1; exact Fin.ext hj

/-- Entry `(0, j)` evaluation of `staircaseBlockDiag *ᵥ f`. -/
theorem staircaseBlockDiag_mulVec_zero {N : ℕ} (d₁ a b d d₄ : ℝ) (f : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi : i.val = 0) :
    (staircaseBlockDiag N d₁ a b d d₄ *ᵥ f) i = d₁ * f ⟨0, by have := i.isLt; omega⟩ := by
  rw [Matrix.mulVec, staircaseBlockDiag_def]; simp only [Matrix.of_apply, dotProduct, hi,
    ↓reduceIte]; exact sum_ite_val_eq ⟨0, by have := i.isLt; omega⟩ d₁ f

/-- Last-row evaluation of `staircaseBlockDiag *ᵥ f`. -/
theorem staircaseBlockDiag_mulVec_last {N : ℕ} (d₁ a b d d₄ : ℝ) (f : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi0 : i.val ≠ 0) (hiL : i.val + 1 = 2 * (N - 1)) :
    (staircaseBlockDiag N d₁ a b d d₄ *ᵥ f) i =
      d₄ * f ⟨2 * (N - 1) - 1, by have := i.isLt; omega⟩ := by
  have hilt := i.isLt; rw [Matrix.mulVec, staircaseBlockDiag_def]
  simp only [Matrix.of_apply, dotProduct, hi0, hiL, ↓reduceIte]
  simp_rw [show ∀ k : Fin (2 * (N - 1)), (if k.val + 1 = 2 * (N - 1) then d₄ else 0) * f k =
    (if k.val = 2 * (N - 1) - 1 then d₄ else 0) * f k from fun k ↦ by
      simp [show k.val + 1 = 2 * (N - 1) ↔ k.val = 2 * (N - 1) - 1 by omega]]
  exact sum_ite_val_eq ⟨2 * (N - 1) - 1, by omega⟩ d₄ f

/-- Interior odd-row evaluation of `staircaseBlockDiag *ᵥ f`. -/
theorem staircaseBlockDiag_mulVec_odd {N : ℕ} (d₁ a b d d₄ : ℝ) (f : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi0 : i.val ≠ 0) (hiL : i.val + 1 ≠ 2 * (N - 1))
    (hi1 : i.val % 2 = 1) :
    (staircaseBlockDiag N d₁ a b d d₄ *ᵥ f) i =
      a * f i + b * f ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  have hilt := i.isLt; rw [Matrix.mulVec, staircaseBlockDiag_def]
  simp only [Matrix.of_apply, dotProduct, hi0, hiL, hi1, ↓reduceIte]
  let k₁ : Fin (2 * (N - 1)) := ⟨i.val + 1, by omega⟩
  simpa [k₁] using sum_ite_two_val_eq (by simp [Fin.ext_iff, k₁] : i ≠ k₁) a b f

/-- Interior even-row evaluation of `staircaseBlockDiag *ᵥ f`. -/
theorem staircaseBlockDiag_mulVec_even {N : ℕ} (d₁ a b d d₄ : ℝ) (f : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi0 : i.val ≠ 0) (hiL : i.val + 1 ≠ 2 * (N - 1))
    (hi1 : i.val % 2 ≠ 1) :
    (staircaseBlockDiag N d₁ a b d d₄ *ᵥ f) i =
      b * f ⟨i.val - 1, by have := i.isLt; omega⟩ + d * f i := by
  have hilt := i.isLt; rw [Matrix.mulVec, staircaseBlockDiag_def]
  simp only [Matrix.of_apply, dotProduct, hi0, hiL, hi1, ↓reduceIte]
  let k₀ : Fin (2 * (N - 1)) := ⟨i.val - 1, by omega⟩
  simp_rw [show ∀ k : Fin (2 * (N - 1)),
    (if k.val + 1 = i.val then b else if k.val = i.val then d else 0) * f k =
      (if k.val = k₀.val then b else if k.val = i.val then d else 0) * f k from fun k ↦ by
        simp [show k.val + 1 = i.val ↔ k.val = k₀.val by simp [k₀]; omega]]
  exact sum_ite_two_val_eq (by simp [Fin.ext_iff, k₀]; omega : k₀ ≠ i) b d f

/-- Block-diagonal product criterion `staircaseBlockDiag * staircaseBlockDiag = 1`. -/
theorem staircaseBlockDiag_mul_eq_one {N : ℕ} {d₁ a b d d₄ d₁' a' b' d' d₄' : ℝ}
    (h1 : d₁ * d₁' = 1) (h4 : d₄ * d₄' = 1) (h00 : a * a' + b * b' = 1) (h01 : a * b' + b * d' = 0)
    (h10 : b * a' + d * b' = 0) (h11 : b * b' + d * d' = 1) :
    staircaseBlockDiag N d₁ a b d d₄ * staircaseBlockDiag N d₁' a' b' d' d₄' = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  change (staircaseBlockDiag N d₁ a b d d₄ *ᵥ
    fun k ↦ staircaseBlockDiag N d₁' a' b' d' d₄' k j) i = _
  have hilt := i.isLt; by_cases hi0 : i.val = 0
  · rw [staircaseBlockDiag_mulVec_zero _ _ _ _ _ _ hi0]
    simp only [staircaseBlockDiag_def, Matrix.of_apply, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · simp only [hj0, Fin.ext (hi0.trans hj0.symm), ↓reduceIte, h1]
    · simp only [hj0, show i ≠ j from fun h ↦ hj0 (by rw [← h, hi0]), ↓reduceIte, mul_zero]
  · by_cases hiL : i.val + 1 = 2 * (N - 1)
    · rw [staircaseBlockDiag_mulVec_last _ _ _ _ _ _ hi0 hiL]
      simp only [staircaseBlockDiag_def, Matrix.of_apply, show (2 * (N - 1) - 1) ≠ 0 by omega,
        ↓reduceIte, show 2 * (N - 1) - 1 + 1 = 2 * (N - 1) by omega]
      by_cases hjL : j.val + 1 = 2 * (N - 1)
      · simp only [hjL, Fin.ext (by omega : i.val = j.val), ↓reduceIte, h4]
      · simp only [hjL, show i ≠ j from fun h ↦ hjL (by rw [← h]; exact hiL), ↓reduceIte, mul_zero]
    · by_cases hi1 : i.val % 2 = 1
      · rw [staircaseBlockDiag_mulVec_odd _ _ _ _ _ _ hi0 hiL hi1]
        simp only [staircaseBlockDiag_def, Matrix.of_apply, hi0, ↓reduceIte, hiL, hi1,
          show i.val + 1 ≠ 0 by omega, show i.val + 1 + 1 ≠ 2 * (N - 1) by omega,
          show (i.val + 1) % 2 ≠ 1 by omega]
        by_cases hj0 : j.val = i.val
        · have hij : i = j := Fin.ext hj0.symm; split_ifs <;> first | exact h00 | (exfalso; omega)
        · have hij : i ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
          by_cases hj1 : j.val = i.val + 1
          · split_ifs <;> first | exact h01 | (exfalso; omega)
          · split_ifs <;> first | (exfalso; omega) | ring
      · rw [staircaseBlockDiag_mulVec_even _ _ _ _ _ _ hi0 hiL hi1]
        simp only [staircaseBlockDiag_def, Matrix.of_apply, show i.val - 1 ≠ 0 by omega, ↓reduceIte,
          show i.val - 1 + 1 ≠ 2 * (N - 1) by omega, show (i.val - 1) % 2 = 1 by omega, hi0, hiL,
          hi1]
        by_cases hj0 : j.val + 1 = i.val
        · have hij : i ≠ j := fun h ↦ by omega
          split_ifs <;> first | exact h10 | (exfalso; omega)
        · by_cases hj1 : j.val = i.val
          · have hij : i = j := Fin.ext hj1.symm; split_ifs <;> first | exact h11 | (exfalso; omega)
          · have hij : i ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
            split_ifs <;> first | (exfalso; omega) | ring

/-- Last even-row evaluation of `staircaseBlockOff *ᵥ v`. -/
theorem staircaseBlockOff_mulVec_even_last {N : ℕ} (a b c d₁ d₂ : ℝ) (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi : i.val % 2 = 0) (hiL : i.val + 2 = 2 * (N - 1)) :
    (staircaseBlockOff N a b c d₁ d₂ *ᵥ v) i = d₁ * v ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  have hilt := i.isLt; rw [Matrix.mulVec, staircaseBlockOff_def]
  simp only [Matrix.of_apply, dotProduct, hi, hiL, ↓reduceIte]
  exact sum_ite_val_eq ⟨i.val + 1, by omega⟩ d₁ v

/-- Non-final even-row evaluation of `staircaseBlockOff *ᵥ v`. -/
theorem staircaseBlockOff_mulVec_even_mid {N : ℕ} (a b c d₁ d₂ : ℝ) (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi : i.val % 2 = 0) (hiL : i.val + 2 ≠ 2 * (N - 1)) :
    (staircaseBlockOff N a b c d₁ d₂ *ᵥ v) i = a * v ⟨i.val + 1, by have := i.isLt; omega⟩ +
      b * v ⟨i.val + 2, by have := i.isLt; omega⟩ := by
  have hilt := i.isLt; rw [Matrix.mulVec, staircaseBlockOff_def]
  simp only [Matrix.of_apply, dotProduct, hi, hiL, ↓reduceIte]
  let k₀ : Fin (2 * (N - 1)) := ⟨i.val + 1, by omega⟩
  let k₁ : Fin (2 * (N - 1)) := ⟨i.val + 2, by omega⟩
  exact sum_ite_two_val_eq (by simp [Fin.ext_iff, k₀, k₁] : k₀ ≠ k₁) a b v

/-- Row `1` evaluation of `staircaseBlockOff *ᵥ v`. -/
theorem staircaseBlockOff_mulVec_odd_one {N : ℕ} (a b c d₁ d₂ : ℝ) (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi : i.val % 2 ≠ 0) (hi1 : i.val = 1) :
    (staircaseBlockOff N a b c d₁ d₂ *ᵥ v) i = d₂ * v ⟨0, by have := i.isLt; omega⟩ := by
  have hilt := i.isLt; rw [Matrix.mulVec, staircaseBlockOff_def]
  simp only [Matrix.of_apply, dotProduct, hi, ↓reduceIte]; simp only [hi1, ↓reduceIte]
  exact sum_ite_val_eq ⟨0, by omega⟩ d₂ v

/-- Interior odd-row (`i ≥ 3`) evaluation of `staircaseBlockOff *ᵥ v`. -/
theorem staircaseBlockOff_mulVec_odd_mid {N : ℕ} (a b c d₁ d₂ : ℝ) (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi : i.val % 2 ≠ 0) (hi1 : i.val ≠ 1) :
    (staircaseBlockOff N a b c d₁ d₂ *ᵥ v) i = b * v ⟨i.val - 2, by have := i.isLt; omega⟩ +
      c * v ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  have hilt := i.isLt; rw [Matrix.mulVec, staircaseBlockOff_def]
  simp only [Matrix.of_apply, dotProduct, hi, ↓reduceIte]; simp only [hi1, ↓reduceIte]
  let k₀ : Fin (2 * (N - 1)) := ⟨i.val - 2, by omega⟩
  let k₁ : Fin (2 * (N - 1)) := ⟨i.val - 1, by omega⟩
  simp_rw [show ∀ j : Fin (2 * (N - 1)),
    (if j.val + 2 = i.val then b else if j.val + 1 = i.val then c else 0) * v j =
      (if j.val = k₀.val then b else if j.val = k₁.val then c else 0) * v j from fun j ↦ by
        simp [show j.val + 2 = i.val ↔ j.val = k₀.val by simp [k₀]; omega,
          show j.val + 1 = i.val ↔ j.val = k₁.val by simp [k₁]; omega]]
  exact sum_ite_two_val_eq (by simp [Fin.ext_iff, k₀, k₁]; omega : k₀ ≠ k₁) b c v

/-! ### 2. Dirichlet and Neumann Iteration Matrices, Recurrences, and Well-Posedness -/

/-- Block-diagonal left-hand matrix `M_N` for the 1D Dirichlet OSM recurrence. -/
def dirichletM (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  staircaseBlockDiag N (p + L / (γ₂ * (L - γ₂))) (p + γ₂ / (γ₁ * (γ₂ - γ₁))) (-(1 / (γ₂ - γ₁)))
    (p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))) (p + L / (γ₁ * (L - γ₁)))

theorem dirichletM_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : dirichletM N L γ₁ γ₂ p = staircaseBlockDiag N
    (p + L / (γ₂ * (L - γ₂))) (p + γ₂ / (γ₁ * (γ₂ - γ₁))) (-(1 / (γ₂ - γ₁)))
    (p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))) (p + L / (γ₁ * (L - γ₁))) := by unfold dirichletM; rfl

/-- Explicit block-diagonal inverse of `dirichletM`. -/
def dirichletMInv (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let α := p + γ₂ / (γ₁ * (γ₂ - γ₁)); let β := 1 / (γ₂ - γ₁)
  let δ := p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁)); let detF₂ := α * δ - β ^ 2
  staircaseBlockDiag N (p + L / (γ₂ * (L - γ₂)))⁻¹ (δ / detF₂) (β / detF₂) (α / detF₂)
    (p + L / (γ₁ * (L - γ₁)))⁻¹

theorem dirichletMInv_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : dirichletMInv N L γ₁ γ₂ p =
    let α := p + γ₂ / (γ₁ * (γ₂ - γ₁)); let β := 1 / (γ₂ - γ₁)
    let δ := p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁)); let detF₂ := α * δ - β ^ 2
    staircaseBlockDiag N (p + L / (γ₂ * (L - γ₂)))⁻¹ (δ / detF₂) (β / detF₂) (α / detF₂)
      (p + L / (γ₁ * (L - γ₁)))⁻¹ := by unfold dirichletMInv; rfl

/-- Right-hand trace coupling matrix `N_N` for the 1D Dirichlet OSM recurrence. -/
def dirichletN (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  staircaseBlockOff N (p - γ₂ / (γ₁ * (γ₂ - γ₁))) (1 / (γ₂ - γ₁))
    (p - (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))) (p - L / (γ₁ * (L - γ₁))) (p - L / (γ₂ * (L - γ₂)))

theorem dirichletN_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : dirichletN N L γ₁ γ₂ p = staircaseBlockOff N
    (p - γ₂ / (γ₁ * (γ₂ - γ₁))) (1 / (γ₂ - γ₁)) (p - (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁)))
    (p - L / (γ₁ * (L - γ₁))) (p - L / (γ₂ * (L - γ₂))) := by unfold dirichletN; rfl

/-- Dirichlet 1D OSM iteration matrix `T_N^D = M_N⁻¹ * N_N`. -/
def dirichletIter (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  (dirichletM N L γ₁ γ₂ p)⁻¹ * dirichletN N L γ₁ γ₂ p

theorem dirichletIter_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : dirichletIter N L γ₁ γ₂ p =
    (dirichletM N L γ₁ γ₂ p)⁻¹ * dirichletN N L γ₁ γ₂ p := by unfold dirichletIter; rfl

/-- Block-diagonal left-hand matrix `\widetilde{M}_N` for the 1D Neumann OSM recurrence. -/
def neumannM (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  staircaseBlockDiag N (p + 1 / γ₂) (p + 1 / (γ₂ - γ₁)) (-(1 / (γ₂ - γ₁))) (p + 1 / (γ₂ - γ₁))
    (p + 1 / (L - γ₁))

theorem neumannM_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : neumannM N L γ₁ γ₂ p = staircaseBlockDiag N
    (p + 1 / γ₂) (p + 1 / (γ₂ - γ₁)) (-(1 / (γ₂ - γ₁))) (p + 1 / (γ₂ - γ₁))
    (p + 1 / (L - γ₁)) := by unfold neumannM; rfl

/-- Explicit block-diagonal inverse of `neumannM`. -/
def neumannMInv (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  let α := p + 1 / (γ₂ - γ₁); let β := 1 / (γ₂ - γ₁); let detF₂ := α * α - β ^ 2
  staircaseBlockDiag N (p + 1 / γ₂)⁻¹ (α / detF₂) (β / detF₂) (α / detF₂) (p + 1 / (L - γ₁))⁻¹

theorem neumannMInv_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : neumannMInv N L γ₁ γ₂ p =
    let α := p + 1 / (γ₂ - γ₁); let β := 1 / (γ₂ - γ₁); let detF₂ := α * α - β ^ 2
    staircaseBlockDiag N (p + 1 / γ₂)⁻¹ (α / detF₂) (β / detF₂) (α / detF₂)
      (p + 1 / (L - γ₁))⁻¹ := by unfold neumannMInv; rfl

/-- Right-hand trace coupling matrix `\widetilde{N}_N` for the 1D Neumann OSM recurrence
(with corrected `\widetilde{d}_2 = p - 1 / γ₂` and `\widetilde{d}_1 = p - 1 / (L - γ₁)`). -/
def neumannN (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  staircaseBlockOff N (p - 1 / (γ₂ - γ₁)) (1 / (γ₂ - γ₁)) (p - 1 / (γ₂ - γ₁)) (p - 1 / (L - γ₁))
    (p - 1 / γ₂)

theorem neumannN_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : neumannN N L γ₁ γ₂ p = staircaseBlockOff N
    (p - 1 / (γ₂ - γ₁)) (1 / (γ₂ - γ₁)) (p - 1 / (γ₂ - γ₁)) (p - 1 / (L - γ₁))
    (p - 1 / γ₂) := by unfold neumannN; rfl

/-- Neumann 1D OSM iteration matrix `T_N^N = \widetilde{M}_N⁻¹ * \widetilde{N}_N`. -/
def neumannIter (N : ℕ) (L γ₁ γ₂ p : ℝ) : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℝ :=
  (neumannM N L γ₁ γ₂ p)⁻¹ * neumannN N L γ₁ γ₂ p

theorem neumannIter_def (N : ℕ) (L γ₁ γ₂ p : ℝ) : neumannIter N L γ₁ γ₂ p =
    (neumannM N L γ₁ γ₂ p)⁻¹ * neumannN N L γ₁ γ₂ p := by unfold neumannIter; rfl

private lemma symmBlock_mul_inv {N : ℕ} {d₁ α β δ d₄ : ℝ} (h1 : d₁ ≠ 0) (h4 : d₄ ≠ 0)
    (hdet : α * δ - β ^ 2 ≠ 0) :
    staircaseBlockDiag N d₁ α (-β) δ d₄ * staircaseBlockDiag N d₁⁻¹ (δ / (α * δ - β ^ 2))
      (β / (α * δ - β ^ 2)) (α / (α * δ - β ^ 2)) d₄⁻¹ = 1 :=
  staircaseBlockDiag_mul_eq_one (mul_inv_cancel₀ h1) (mul_inv_cancel₀ h4)
    (by field_simp; ring) (by ring) (by ring) (by field_simp; ring)

private lemma dirichletM_mul_inv {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hp : 0 < p) : dirichletM N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p = 1 := by
  rw [dirichletM_def, dirichletMInv_def]
  have hγ₁ := hgeom.γ₁_pos; have hγ₂ := hgeom.γ₂_pos; have hL := hgeom.L_pos
  have h21 := hgeom.γ₂_sub_γ₁_pos; have hL1 := hgeom.L_sub_γ₁_pos; have hL2 := hgeom.L_sub_γ₂_pos
  refine symmBlock_mul_inv (by positivity) (by positivity) ?_
  rw [show (p + γ₂ / (γ₁ * (γ₂ - γ₁))) * (p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))) -
    (1 / (γ₂ - γ₁)) ^ 2 = (p + 1 / γ₁) * (p + 1 / (L - γ₂)) +
    1 / (γ₂ - γ₁) * (2 * p + 1 / γ₁ + 1 / (L - γ₂)) by field_simp; ring]; positivity

/-- `dirichletM N L γ₁ γ₂ p` is invertible (a unit) for valid staircase geometry and `0 < p`. -/
theorem isUnit_dirichletM {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    IsUnit (dirichletM N L γ₁ γ₂ p) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (dirichletM_mul_inv hgeom hp))

/-- Explicit formula `(dirichletM N L γ₁ γ₂ p)⁻¹ = dirichletMInv N L γ₁ γ₂ p`. -/
theorem dirichletM_inv_eq {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    (dirichletM N L γ₁ γ₂ p)⁻¹ = dirichletMInv N L γ₁ γ₂ p :=
  Matrix.inv_eq_right_inv (dirichletM_mul_inv hgeom hp)

private lemma neumannM_mul_inv {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hp : 0 < p) : neumannM N L γ₁ γ₂ p * neumannMInv N L γ₁ γ₂ p = 1 := by
  rw [neumannM_def, neumannMInv_def]
  have hγ₂ := hgeom.γ₂_pos; have h21 := hgeom.γ₂_sub_γ₁_pos; have hL1 := hgeom.L_sub_γ₁_pos
  refine symmBlock_mul_inv (by positivity) (by positivity) ?_
  rw [show (p + 1 / (γ₂ - γ₁)) * (p + 1 / (γ₂ - γ₁)) - (1 / (γ₂ - γ₁)) ^ 2 =
    p * (p + 2 / (γ₂ - γ₁)) by field_simp; ring]; positivity

/-- `neumannM N L γ₁ γ₂ p` is invertible (a unit) for valid staircase geometry and `0 < p`. -/
theorem isUnit_neumannM {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    IsUnit (neumannM N L γ₁ γ₂ p) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (neumannM_mul_inv hgeom hp))

/-- Explicit formula `(neumannM N L γ₁ γ₂ p)⁻¹ = neumannMInv N L γ₁ γ₂ p`. -/
theorem neumannM_inv_eq {N : ℕ} {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    (neumannM N L γ₁ γ₂ p)⁻¹ = neumannMInv N L γ₁ γ₂ p :=
  Matrix.inv_eq_right_inv (neumannM_mul_inv hgeom hp)

private def HasJumpFormula (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄ : ℝ) :
    Prop :=
  j₁₂ = j₂₁ ∧
  (∀ (v : ℝ → ℝ) (j : Fin N) (dL dR : ℝ), SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) v j →
    j.val + 1 < N → HasOneSidedDerivAt v γ₂ dL dR →
    if j.val = 0 then derivJump dL dR = j₁ * v γ₂
    else derivJump dL dR = j₂₁ * v γ₁ + j₂₂ * v γ₂) ∧
  (∀ (v : ℝ → ℝ) (j : Fin N) (dL dR : ℝ), SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) v j →
    0 < j.val → HasOneSidedDerivAt v γ₁ dL dR →
    if j.val + 1 = N then derivJump dL dR = j₄ * v γ₁
    else derivJump dL dR = j₁₁ * v γ₁ + j₁₂ * v γ₂)

private lemma hasJumpFormula_dirichlet {N : ℕ} {L γ₁ γ₂ : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    HasJumpFormula .dirichlet N L γ₁ γ₂ (L / (γ₂ * (L - γ₂))) (-(1 / (γ₂ - γ₁)))
      ((L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))) (γ₂ / (γ₁ * (γ₂ - γ₁))) (-(1 / (γ₂ - γ₁)))
      (L / (γ₁ * (L - γ₁))) := by
  refine ⟨rfl, fun _ _ _ _ hs hj hd ↦ ?_, fun _ _ _ _ hs hj hd ↦ ?_⟩
  · have h := jump_γ₂ (bc := .dirichlet) hgeom one_ne_zero hs hj hd; simpa [sub_eq_add_neg] using h
  · have h := jump_γ₁ (bc := .dirichlet) hgeom one_ne_zero hs hj hd; simpa [sub_eq_add_neg] using h

private lemma hasJumpFormula_neumann {N : ℕ} {L γ₁ γ₂ : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    HasJumpFormula .neumann N L γ₁ γ₂ (1 / γ₂) (-(1 / (γ₂ - γ₁))) (1 / (γ₂ - γ₁))
      (1 / (γ₂ - γ₁)) (-(1 / (γ₂ - γ₁))) (1 / (L - γ₁)) := by
  refine ⟨rfl, fun _ _ _ _ hs hj hd ↦ ?_, fun _ _ _ _ hs hj hd ↦ ?_⟩
  · have h := jump_γ₂ (bc := .neumann) hgeom one_ne_zero hs hj hd; simpa [sub_eq_add_neg] using h
  · have h := jump_γ₁ (bc := .neumann) hgeom one_ne_zero hs hj hd; simpa [sub_eq_add_neg] using h

private lemma block_mulVec_traceVec_rows {bc : BoundaryKind} {N : ℕ}
    {L γ₁ γ₂ p j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄ : ℝ} {u : Fin N → ℝ → ℝ}
    (hjump : HasJumpFormula bc N L γ₁ γ₂ j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄)
    (hu : ∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) (u j) j) (m : Fin (N - 1)) :
    (∀ {dL dR : ℝ}, HasOneSidedDerivAt (u ⟨m.val, by omega⟩) γ₂ dL dR →
      (staircaseBlockDiag N (p + j₁) (p + j₁₁) j₁₂ (p + j₂₂) (p + j₄) *ᵥ traceVec N γ₁ γ₂ u)
          ⟨2 * m.val, by omega⟩ = derivJump dL dR + p * u ⟨m.val, by omega⟩ γ₂ ∧
      (staircaseBlockOff N (p - j₁₁) (-j₁₂) (p - j₂₂) (p - j₄) (p - j₁) *ᵥ traceVec N γ₁ γ₂ u)
          ⟨2 * m.val + 1, by omega⟩ = -derivJump dL dR + p * u ⟨m.val, by omega⟩ γ₂) ∧
    (∀ {dL dR : ℝ}, HasOneSidedDerivAt (u ⟨m.val + 1, by omega⟩) γ₁ dL dR →
      (staircaseBlockDiag N (p + j₁) (p + j₁₁) j₁₂ (p + j₂₂) (p + j₄) *ᵥ traceVec N γ₁ γ₂ u)
          ⟨2 * m.val + 1, by omega⟩ = derivJump dL dR + p * u ⟨m.val + 1, by omega⟩ γ₁ ∧
      (staircaseBlockOff N (p - j₁₁) (-j₁₂) (p - j₂₂) (p - j₄) (p - j₁) *ᵥ traceVec N γ₁ γ₂ u)
          ⟨2 * m.val, by omega⟩ = -derivJump dL dR + p * u ⟨m.val + 1, by omega⟩ γ₁) := by
  have hm := m.isLt; constructor
  · intro dL dR hd; let jm : Fin N := ⟨m.val, by omega⟩
    have hj := hjump.2.1 (u jm) jm dL dR (hu jm) (by dsimp [jm]; omega) hd
    by_cases hm0 : m.val = 0
    · simp only [jm, hm0, ↓reduceIte] at hj ⊢
      have h0 : (⟨2 * 0, by omega⟩ : Fin (2 * (N - 1))) = ⟨0, by omega⟩ := rfl
      refine ⟨?_, ?_⟩
      · rw [h0, staircaseBlockDiag_mulVec_zero _ _ _ _ _ _ rfl,
          traceVec_ev γ₁ γ₂ u 0 (by omega) (by decide) ⟨0, by omega⟩ rfl, hj]; ring
      · rw [staircaseBlockOff_mulVec_odd_one _ _ _ _ _ _ (by dsimp; omega) rfl,
          traceVec_ev γ₁ γ₂ u 0 (by omega) (by decide) ⟨0, by omega⟩ rfl, hj]; ring
    · simp only [jm, hm0, ↓reduceIte] at hj; refine ⟨?_, ?_⟩
      · rw [staircaseBlockDiag_mulVec_even _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega),
          traceVec_od γ₁ γ₂ u (2 * m.val - 1) (by omega) (by omega) jm (by dsimp [jm]; omega),
          traceVec_ev γ₁ γ₂ u (2 * m.val) (by omega) (by omega) jm (by dsimp [jm]; omega),
          hj, hjump.1]; ring
      · rw [staircaseBlockOff_mulVec_odd_mid _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega),
          traceVec_od γ₁ γ₂ u (2 * m.val + 1 - 2) (by omega) (by omega) jm (by dsimp [jm]; omega),
          traceVec_ev γ₁ γ₂ u (2 * m.val + 1 - 1) (by omega) (by omega) jm (by dsimp [jm]; omega),
          hj, hjump.1]; ring
  · intro dL dR hd; let jm : Fin N := ⟨m.val + 1, by omega⟩
    have hj := hjump.2.2 (u jm) jm dL dR (hu jm) (by simp [jm]) hd
    by_cases hmN : m.val + 1 + 1 = N
    · simp only [jm, hmN, ↓reduceIte] at hj; refine ⟨?_, ?_⟩
      · rw [staircaseBlockDiag_mulVec_last _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega),
          traceVec_od γ₁ γ₂ u (2 * (N - 1) - 1) (by omega) (by omega) jm (by dsimp [jm]; omega),
          hj]; ring
      · rw [staircaseBlockOff_mulVec_even_last _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega),
          traceVec_od γ₁ γ₂ u (2 * m.val + 1) (by omega) (by omega) jm (by dsimp [jm]; omega),
          hj]; ring
    · simp only [jm, hmN, ↓reduceIte] at hj; refine ⟨?_, ?_⟩
      · rw [staircaseBlockDiag_mulVec_odd _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega),
          traceVec_ev γ₁ γ₂ u (2 * m.val + 2) (by omega) (by omega) jm (by dsimp [jm]; omega),
          traceVec_od γ₁ γ₂ u (2 * m.val + 1) (by omega) (by omega) jm (by dsimp [jm]; omega),
          hj]; ring
      · rw [staircaseBlockOff_mulVec_even_mid _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega),
          traceVec_od γ₁ γ₂ u (2 * m.val + 1) (by omega) (by omega) jm (by dsimp [jm]; omega),
          traceVec_ev γ₁ γ₂ u (2 * m.val + 2) (by omega) (by omega) jm (by dsimp [jm]; omega),
          hj]; ring

private lemma staircase_osm_mulVec_traceVec {bc : BoundaryKind} {N : ℕ}
    {L γ₁ γ₂ p j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄ : ℝ} {ePrev eNext : Fin N → ℝ → ℝ}
    (hjump : HasJumpFormula bc N L γ₁ γ₂ j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄)
    (hePrev : ∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j)
    (heNext : Is1DOSMStep bc N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) ePrev eNext
      (fun _ ↦ p) (fun _ ↦ p)) :
    staircaseBlockDiag N (p + j₁) (p + j₁₁) j₁₂ (p + j₂₂) (p + j₄) *ᵥ traceVec N γ₁ γ₂ eNext =
      staircaseBlockOff N (p - j₁₁) (-j₁₂) (p - j₂₂) (p - j₄) (p - j₁) *ᵥ
        traceVec N γ₁ γ₂ ePrev := by
  rw [is1DOSMStep_def] at heNext; rcases heNext with ⟨_, _, hsolNext, hRobinL, hRobinR⟩
  ext i; have hilt := i.isLt; let m : Fin (N - 1) := ⟨i.val / 2, by omega⟩
  by_cases hi_ev : i.val % 2 = 0
  · have hi_eq : i = ⟨2 * m.val, by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rcases hRobinL m with ⟨dLm, dRm, dLsP, dRsP, hdm, hdsP, hrob⟩
    rw [hi_eq, ((block_mulVec_traceVec_rows hjump hsolNext m).1 hdm).1,
      ((block_mulVec_traceVec_rows hjump hePrev m).2 hdsP).2]; simpa [one_mul, m] using hrob
  · have hi_eq : i = ⟨2 * m.val + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rcases hRobinR m with ⟨dLs, dRs, dLmP, dRmP, hds, hdmP, hrob⟩
    rw [hi_eq, ((block_mulVec_traceVec_rows hjump hsolNext m).2 hds).1,
      ((block_mulVec_traceVec_rows hjump hePrev m).1 hdmP).2]; simpa [one_mul, m] using hrob

/-- PDE-to-matrix recurrence for the 1D Dirichlet OSM step: `M_N e^n = N_N e^{n-1}`. -/
theorem dirichletM_mulVec_traceVec_eq {N : ℕ} {L γ₁ γ₂ p : ℝ} {ePrev eNext : Fin N → ℝ → ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hePrev : ∀ j : Fin N, SolvesFracture1D .dirichlet N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j)
    (heNext : Is1DOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) ePrev eNext
      (fun _ ↦ p) (fun _ ↦ p)) :
    dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ eNext =
      dirichletN N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev := by
  rw [dirichletM_def, dirichletN_def]
  simpa [neg_neg] using staircase_osm_mulVec_traceVec (hasJumpFormula_dirichlet hgeom) hePrev heNext

/-- Explicit iteration recurrence `e^n = T_N^D e^{n-1}` for the 1D Dirichlet OSM error system. -/
theorem traceVec_eq_dirichletIter_mulVec {N : ℕ} {L γ₁ γ₂ p : ℝ} {ePrev eNext : Fin N → ℝ → ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p)
    (hePrev : ∀ j : Fin N, SolvesFracture1D .dirichlet N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j)
    (heNext : Is1DOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) ePrev eNext
      (fun _ ↦ p) (fun _ ↦ p)) :
    traceVec N γ₁ γ₂ eNext = dirichletIter N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dirichletM (N := N) hgeom hp)
  rw [dirichletIter_def, ← Matrix.mulVec_mulVec,
    ← dirichletM_mulVec_traceVec_eq hgeom hePrev heNext,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- PDE-to-matrix recurrence for the 1D Neumann OSM step: `\widetilde{M}_N e^n = \widetilde{N}_N
e^{n-1}`. -/
theorem neumannM_mulVec_traceVec_eq {N : ℕ} {L γ₁ γ₂ p : ℝ} {ePrev eNext : Fin N → ℝ → ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hePrev : ∀ j : Fin N, SolvesFracture1D .neumann N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j)
    (heNext : Is1DOSMStep .neumann N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) ePrev eNext
      (fun _ ↦ p) (fun _ ↦ p)) :
    neumannM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ eNext =
      neumannN N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev := by
  rw [neumannM_def, neumannN_def]
  simpa [neg_neg] using staircase_osm_mulVec_traceVec (hasJumpFormula_neumann hgeom) hePrev heNext

/-- Explicit iteration recurrence `e^n = T_N^N e^{n-1}` for the 1D Neumann OSM error system. -/
theorem traceVec_eq_neumannIter_mulVec {N : ℕ} {L γ₁ γ₂ p : ℝ} {ePrev eNext : Fin N → ℝ → ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p)
    (hePrev : ∀ j : Fin N, SolvesFracture1D .neumann N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j)
    (heNext : Is1DOSMStep .neumann N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) ePrev eNext
      (fun _ ↦ p) (fun _ ↦ p)) :
    traceVec N γ₁ γ₂ eNext = neumannIter N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_neumannM (N := N) hgeom hp)
  rw [neumannIter_def, ← Matrix.mulVec_mulVec, ← neumannM_mulVec_traceVec_eq hgeom hePrev heNext,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

private lemma exists_fracture1D_of_traceVec (bc : BoundaryKind) {N : ℕ} {L γ₁ γ₂ : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (v : Fin (2 * (N - 1)) → ℝ) :
    ∃ u : Fin N → ℝ → ℝ, (∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) (u j) j) ∧
      traceVec N γ₁ γ₂ u = v := by
  let hF := match bc with | .dirichlet => hatFirstDirichlet L γ₂ | .neumann => hatFirstNeumann γ₂
  let hM := match bc with | .dirichlet => hatMidDirichlet L γ₁ γ₂ | .neumann => hatMidNeumann γ₁ γ₂
  let hL := match bc with | .dirichlet => hatLastDirichlet L γ₁ | .neumann => hatLastNeumann L γ₁
  let u : Fin N → ℝ → ℝ := fun j ↦
    if hj0 : j.val = 0 then hF (v ⟨0, by omega⟩)
    else if hjN : j.val + 1 = N then hL (v ⟨2 * j.val - 1, by omega⟩)
    else hM (v ⟨2 * j.val - 1, by omega⟩) (v ⟨2 * j.val, by omega⟩)
  refine ⟨u, fun j ↦ ?_, funext fun i ↦ ?_⟩
  · dsimp only [u]; split_ifs with hj0 hjN
    · cases bc <;> [exact solvesFracture1D_hatFirstDirichlet hN hgeom hj0;
        exact solvesFracture1D_hatFirstNeumann hN hgeom hj0]
    · cases bc <;> [exact solvesFracture1D_hatLastDirichlet hN hgeom hjN;
        exact solvesFracture1D_hatLastNeumann hN hgeom hjN]
    · have hj0' := Nat.pos_of_ne_zero hj0; have hjN' := Nat.lt_of_le_of_ne j.isLt hjN
      cases bc <;> [exact solvesFracture1D_hatMidDirichlet hN hgeom hj0' hjN';
        exact solvesFracture1D_hatMidNeumann hN hgeom hj0' hjN']
  · have hilt := i.isLt; by_cases hi : i.val % 2 = 0
    · rw [traceVec_def]; simp only [hi, ↓reduceIte, u, dite_eq_right (by omega : i.val / 2 + 1 ≠ N)]
      split_ifs with hj0
      · rw [show hF (v ⟨0, by omega⟩) γ₂ = v ⟨0, by omega⟩ by
          cases bc <;> simp [hF, hatFirstDirichlet_def, hatFirstNeumann_def, hgeom.γ₂_pos.ne']]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [show hM (v ⟨2 * (i.val / 2) - 1, by omega⟩) (v ⟨2 * (i.val / 2), by omega⟩) γ₂ =
          v ⟨2 * (i.val / 2), by omega⟩ by cases bc <;> simp [hM, hatMidDirichlet_def,
            hatMidNeumann_def, hgeom.γ₁_lt_γ₂.not_ge, hgeom.γ₂_sub_γ₁_pos.ne']]
        congr 1; exact Fin.ext (by dsimp; omega)
    · rw [traceVec_def]; simp only [hi, ↓reduceIte, u, dite_eq_right (by omega : i.val / 2 + 1 ≠ 0)]
      split_ifs with hjN
      · rw [show hL (v ⟨2 * (i.val / 2 + 1) - 1, by omega⟩) γ₁ =
          v ⟨2 * (i.val / 2 + 1) - 1, by omega⟩ by
          cases bc <;> simp [hL, hatLastDirichlet_def, hatLastNeumann_def, hgeom.γ₁_pos.ne']]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [show hM (v ⟨2 * (i.val / 2 + 1) - 1, by omega⟩) (v ⟨2 * (i.val / 2 + 1), by omega⟩)
          γ₁ = v ⟨2 * (i.val / 2 + 1) - 1, by omega⟩ by
          cases bc <;> simp [hM, hatMidDirichlet_def, hatMidNeumann_def, hgeom.γ₁_pos.ne']]
        congr 1; exact Fin.ext (by dsimp; omega)

private lemma exists_is1DOSMStep_aux {bc : BoundaryKind} {N : ℕ}
    {L γ₁ γ₂ p j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄ : ℝ} {ePrev : Fin N → ℝ → ℝ}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hjump : HasJumpFormula bc N L γ₁ γ₂ j₁ j₂₁ j₂₂ j₁₁ j₁₂ j₄)
    (hePrev : ∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j)
    (vNext : Fin (2 * (N - 1)) → ℝ)
    (hMN : staircaseBlockDiag N (p + j₁) (p + j₁₁) j₁₂ (p + j₂₂) (p + j₄) *ᵥ vNext =
      staircaseBlockOff N (p - j₁₁) (-j₁₂) (p - j₂₂) (p - j₄) (p - j₁) *ᵥ
        traceVec N γ₁ γ₂ ePrev) :
    ∃ eNext : Fin N → ℝ → ℝ, Is1DOSMStep bc N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0)
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p) := by
  have hdγ₂ : ∀ (v : ℝ → ℝ) (j : Fin N), SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) v j →
      j.val + 1 < N → ∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR := fun _ _ hs hj ↦ by
    rw [solvesFracture1D_def] at hs; obtain ⟨_, hb⟩ := hs
    split_ifs at hb with h0 hN' <;> first | exact hb.2.2.1 | exact hb.2.2.2.2.1 | omega
  have hdγ₁ : ∀ (v : ℝ → ℝ) (j : Fin N), SolvesFracture1D bc N L γ₁ γ₂ 1 (fun _ ↦ 0) v j →
      0 < j.val → ∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR := fun _ _ hs hj ↦ by
    rw [solvesFracture1D_def] at hs; obtain ⟨_, hb⟩ := hs
    split_ifs at hb with h0 hN' <;> first | exact hb.2.2.1 | exact hb.2.2.2.1 | omega
  obtain ⟨eNext, heNextSol, htrace⟩ := exists_fracture1D_of_traceVec bc hN hgeom vNext
  rw [← htrace] at hMN; refine ⟨eNext, ?_⟩; rw [is1DOSMStep_def]
  refine ⟨hgeom, hN, heNextSol, fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨dLm, dRm, hdm⟩ := hdγ₂ _ ⟨m.val, by omega⟩ (heNextSol _) (by dsimp; omega)
    obtain ⟨dLsP, dRsP, hdsP⟩ := hdγ₁ _ ⟨m.val + 1, by omega⟩ (hePrev _) (by dsimp; omega)
    have hrow := congrFun hMN ⟨2 * m.val, by omega⟩
    rw [((block_mulVec_traceVec_rows hjump heNextSol m).1 hdm).1,
      ((block_mulVec_traceVec_rows hjump hePrev m).2 hdsP).2] at hrow
    exact ⟨dLm, dRm, dLsP, dRsP, hdm, hdsP, by simpa [one_mul] using hrow⟩
  · obtain ⟨dLs, dRs, hds⟩ := hdγ₁ _ ⟨m.val + 1, by omega⟩ (heNextSol _) (by dsimp; omega)
    obtain ⟨dLmP, dRmP, hdmP⟩ := hdγ₂ _ ⟨m.val, by omega⟩ (hePrev _) (by dsimp; omega)
    have hrow := congrFun hMN ⟨2 * m.val + 1, by omega⟩
    rw [((block_mulVec_traceVec_rows hjump heNextSol m).2 hds).1,
      ((block_mulVec_traceVec_rows hjump hePrev m).1 hdmP).2] at hrow
    exact ⟨dLs, dRs, dLmP, dRmP, hds, hdmP, by simpa [one_mul] using hrow⟩

/-- Well-posedness of one 1D Dirichlet OSM step for any `N ≥ 2` and `p > 0`. -/
theorem exists_is1DOSMStep_dirichlet {N : ℕ} {L γ₁ γ₂ p : ℝ} {ePrev : Fin N → ℝ → ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p)
    (hePrev : ∀ j : Fin N, SolvesFracture1D .dirichlet N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j) :
    ∃ eNext : Fin N → ℝ → ℝ, Is1DOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0)
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p) := by
  let vNext := dirichletIter N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dirichletM (N := N) hgeom hp)
  have hMN : dirichletM N L γ₁ γ₂ p *ᵥ vNext =
      dirichletN N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev := by
    simp only [vNext, dirichletIter_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  rw [dirichletM_def, dirichletN_def] at hMN
  exact exists_is1DOSMStep_aux hN hgeom (hasJumpFormula_dirichlet hgeom) hePrev vNext
    (by simpa [neg_neg] using hMN)

/-- Well-posedness of one 1D Neumann OSM step for any `N ≥ 2` and `p > 0`. -/
theorem exists_is1DOSMStep_neumann {N : ℕ} {L γ₁ γ₂ p : ℝ} {ePrev : Fin N → ℝ → ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p)
    (hePrev : ∀ j : Fin N, SolvesFracture1D .neumann N L γ₁ γ₂ 1 (fun _ ↦ 0) (ePrev j) j) :
    ∃ eNext : Fin N → ℝ → ℝ, Is1DOSMStep .neumann N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0)
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p) := by
  let vNext := neumannIter N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_neumannM (N := N) hgeom hp)
  have hMN : neumannM N L γ₁ γ₂ p *ᵥ vNext = neumannN N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ ePrev := by
    simp only [vNext, neumannIter_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  rw [neumannM_def, neumannN_def] at hMN
  exact exists_is1DOSMStep_aux hN hgeom (hasJumpFormula_neumann hgeom) hePrev vNext
    (by simpa [neg_neg] using hMN)

/-! ### 3. Two-Fracture 1D Reflection Factor and Optimal Robin Parameters -/

/-- Two-step scalar reflection factor `\rho_{1D}(s_1^-, s_1^+, \nu_1, \nu_2)` for two coupled
Dirichlet fractures. -/
def twoFractureRho1D (L γ₁ γ₂ ν₁ ν₂ sMinus sPlus : ℝ) : ℝ :=
  ((ν₂ * L / (γ₁ * (L - γ₁)) - sMinus) * (ν₁ * L / (γ₂ * (L - γ₂)) - sPlus)) /
    ((ν₁ * L / (γ₂ * (L - γ₂)) + sMinus) * (ν₂ * L / (γ₁ * (L - γ₁)) + sPlus))

theorem twoFractureRho1D_def (L γ₁ γ₂ ν₁ ν₂ sMinus sPlus : ℝ) :
    twoFractureRho1D L γ₁ γ₂ ν₁ ν₂ sMinus sPlus =
      ((ν₂ * L / (γ₁ * (L - γ₁)) - sMinus) * (ν₁ * L / (γ₂ * (L - γ₂)) - sPlus)) /
        ((ν₁ * L / (γ₂ * (L - γ₂)) + sMinus) * (ν₂ * L / (γ₁ * (L - γ₁)) + sPlus)) := by
  unfold twoFractureRho1D; rfl

/-- Optimal Robin parameters make `twoFractureRho1D` vanish (nilpotent two-step convergence). -/
theorem twoFractureRho1D_opt_eq_zero {L γ₁ γ₂ ν₁ ν₂ sMinus sPlus : ℝ}
    (hopt : sMinus = ν₂ * L / (γ₁ * (L - γ₁)) ∨ sPlus = ν₁ * L / (γ₂ * (L - γ₂))) :
    twoFractureRho1D L γ₁ γ₂ ν₁ ν₂ sMinus sPlus = 0 := by
  rw [twoFractureRho1D_def]; rcases hopt with rfl | rfl <;> simp

/-- Optimal left Robin transmission parameter `s_1^{-,opt} = \nu_2 L / (\gamma_1 (L - \gamma_1))`
for the two-fracture 1D Dirichlet OSM iteration. -/
def optRobinParam1DMinus (L γ₁ ν₂ : ℝ) : ℝ := ν₂ * L / (γ₁ * (L - γ₁))

theorem optRobinParam1DMinus_def (L γ₁ ν₂ : ℝ) :
    optRobinParam1DMinus L γ₁ ν₂ = ν₂ * L / (γ₁ * (L - γ₁)) := by unfold optRobinParam1DMinus; rfl

/-- Optimal right Robin transmission parameter `s_1^{+,opt} = \nu_1 L / (\gamma_2 (L - \gamma_2))`
for the two-fracture 1D Dirichlet OSM iteration. -/
def optRobinParam1DPlus (L γ₂ ν₁ : ℝ) : ℝ := ν₁ * L / (γ₂ * (L - γ₂))

theorem optRobinParam1DPlus_def (L γ₂ ν₁ : ℝ) :
    optRobinParam1DPlus L γ₂ ν₁ = ν₁ * L / (γ₂ * (L - γ₂)) := by unfold optRobinParam1DPlus; rfl

/-- Two-step scalar error recurrence for two Dirichlet fractures with general diffusion
coefficients `ν 0, ν 1` and Robin parameters `sMinus 0, sPlus 0`. -/
theorem twoFracture_osm_recurrence {L γ₁ γ₂ : ℝ} {ν : Fin 2 → ℝ} {e0 e1 e2 : Fin 2 → ℝ → ℝ}
    {sMinus sPlus : Fin 1 → ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hν0 : 0 < ν 0) (hν1 : 0 < ν 1) (hsM : 0 < sMinus 0) (hsP : 0 < sPlus 0)
    (he0 : ∀ j : Fin 2, SolvesFracture1D .dirichlet 2 L γ₁ γ₂ (ν j) (fun _ ↦ 0) (e0 j) j)
    (hstep1 : Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν (fun _ _ ↦ 0) e0 e1 sMinus sPlus)
    (hstep2 : Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν (fun _ _ ↦ 0) e1 e2 sMinus sPlus) :
    e2 0 γ₂ = twoFractureRho1D L γ₁ γ₂ (ν 0) (ν 1) (sMinus 0) (sPlus 0) * e0 0 γ₂ ∧
      e2 1 γ₁ = twoFractureRho1D L γ₁ γ₂ (ν 0) (ν 1) (sMinus 0) (sPlus 0) * e0 1 γ₁ := by
  rw [is1DOSMStep_def] at hstep1 hstep2
  rcases hstep1 with ⟨_, _, hsol1, h1L, h1R⟩; rcases hstep2 with ⟨_, _, hsol2, h2L, h2R⟩
  rcases h1L 0 with ⟨_, _, _, _, hd10, hd01, hr10⟩; rcases h1R 0 with ⟨_, _, _, _, hd11, hd00, hr11⟩
  rcases h2L 0 with ⟨_, _, _, _, hd20, hd11', hr20⟩; rcases h2R 0 with ⟨_, _, _, _, hd21, hd10',
    hr21⟩
  have h0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
  have j00 := jump_γ₂ (bc := .dirichlet) hgeom hν0.ne' (he0 0) (by decide) hd00
  have j01 := jump_γ₁ (bc := .dirichlet) hgeom hν1.ne' (he0 1) (by decide) hd01
  have j10 := jump_γ₂ (bc := .dirichlet) hgeom hν0.ne' (hsol1 0) (by decide) hd10
  have j10' := jump_γ₂ (bc := .dirichlet) hgeom hν0.ne' (hsol1 0) (by decide) hd10'
  have j11 := jump_γ₁ (bc := .dirichlet) hgeom hν1.ne' (hsol1 1) (by decide) hd11
  have j11' := jump_γ₁ (bc := .dirichlet) hgeom hν1.ne' (hsol1 1) (by decide) hd11'
  have j20 := jump_γ₂ (bc := .dirichlet) hgeom hν0.ne' (hsol2 0) (by decide) hd20
  have j21 := jump_γ₁ (bc := .dirichlet) hgeom hν1.ne' (hsol2 1) (by decide) hd21
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte] at j00 j01 j10 j10' j11 j11' j20 j21
  simp only [h0, h1, j10, j10', j01, j11, j11', j00, j20, j21] at hr10 hr11 hr20 hr21
  have hγ₁ := hgeom.γ₁_pos; have hγ₂ := hgeom.γ₂_pos; have hL := hgeom.L_pos
  have hL1 := hgeom.L_sub_γ₁_pos; have hL2 := hgeom.L_sub_γ₂_pos
  set c0 := ν 0 * L / (γ₂ * (L - γ₂)); set c1 := ν 1 * L / (γ₁ * (L - γ₁))
  have hd : (c0 + sMinus 0) * (c1 + sPlus 0) ≠ 0 := by positivity
  rw [twoFractureRho1D_def]; constructor
  · have hmul : (c0 + sMinus 0) * (c1 + sPlus 0) * e2 0 γ₂ =
        (c1 - sMinus 0) * (c0 - sPlus 0) * e0 0 γ₂ := by
      linear_combination (c1 + sPlus 0) * hr20 + (sMinus 0 - c1) * hr11
    rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hd]; linarith
  · have hmul : (c0 + sMinus 0) * (c1 + sPlus 0) * e2 1 γ₁ =
        (c1 - sMinus 0) * (c0 - sPlus 0) * e0 1 γ₁ := by
      linear_combination (c0 + sMinus 0) * hr21 + (sPlus 0 - c0) * hr10
    rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hd]; linarith

/-- Nilpotent two-step convergence of the two-fracture 1D Dirichlet OSM iteration when optimal
Robin parameters `optRobinParam1DMinus` and `optRobinParam1DPlus` are chosen. -/
theorem twoFracture_osm_nilpotent {L γ₁ γ₂ : ℝ} {ν : Fin 2 → ℝ} {e0 e1 e2 : Fin 2 → ℝ → ℝ}
    {sMinus sPlus : Fin 1 → ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν0 : 0 < ν 0) (hν1 : 0 < ν 1)
    (hsM : sMinus 0 = optRobinParam1DMinus L γ₁ (ν 1))
    (hsP : sPlus 0 = optRobinParam1DPlus L γ₂ (ν 0))
    (he0 : ∀ j : Fin 2, SolvesFracture1D .dirichlet 2 L γ₁ γ₂ (ν j) (fun _ ↦ 0) (e0 j) j)
    (hstep1 : Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν (fun _ _ ↦ 0) e0 e1 sMinus sPlus)
    (hstep2 : Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν (fun _ _ ↦ 0) e1 e2 sMinus sPlus) :
    e2 0 γ₂ = 0 ∧ e2 1 γ₁ = 0 := by
  have hγ₁ := hgeom.γ₁_pos; have hγ₂ := hgeom.γ₂_pos; have hL := hgeom.L_pos
  have hL1 := hgeom.L_sub_γ₁_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hrec := twoFracture_osm_recurrence hgeom hν0 hν1
    (by rw [hsM, optRobinParam1DMinus_def]; positivity)
    (by rw [hsP, optRobinParam1DPlus_def]; positivity) he0 hstep1 hstep2
  simpa [twoFractureRho1D_opt_eq_zero (Or.inl (hsM.trans (optRobinParam1DMinus_def L γ₁ (ν 1))))]
    using hrec

/-- Unconditional non-vacuity witness for `twoFracture_osm_recurrence` with `e0 0 γ₂ ≠ 0`. -/
theorem exists_nontrivial_twoFracture_osm_recurrence :
    ∃ (L γ₁ γ₂ : ℝ) (ν : Fin 2 → ℝ) (e0 e1 e2 : Fin 2 → ℝ → ℝ) (sMinus sPlus : Fin 1 → ℝ),
      IsStaircaseGeom L γ₁ γ₂ ∧ 0 < ν 0 ∧ 0 < ν 1 ∧ 0 < sMinus 0 ∧ 0 < sPlus 0 ∧
      (∀ j : Fin 2, SolvesFracture1D .dirichlet 2 L γ₁ γ₂ (ν j) (fun _ ↦ 0) (e0 j) j) ∧
      Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν (fun _ _ ↦ 0) e0 e1 sMinus sPlus ∧
      Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν (fun _ _ ↦ 0) e1 e2 sMinus sPlus ∧ e0 0 γ₂ ≠ 0 := by
  have hgeom : IsStaircaseGeom 1 (1 / 3) (2 / 3) :=
    (isStaircaseGeom_iff 1 (1 / 3) (2 / 3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  let e0 : Fin 2 → ℝ → ℝ := fun j ↦
    if j.val = 0 then hatFirstDirichlet 1 (2 / 3) 1 else hatLastDirichlet 1 (1 / 3) 1
  have he0 : ∀ j : Fin 2,
      SolvesFracture1D .dirichlet 2 1 (1 / 3) (2 / 3) 1 (fun _ ↦ 0) (e0 j) j := fun j ↦ by
    rcases j with ⟨_ | _ | k, hk⟩
    · simpa [e0] using solvesFracture1D_hatFirstDirichlet (by norm_num) hgeom rfl
    · simpa [e0] using solvesFracture1D_hatLastDirichlet (by norm_num) hgeom rfl
    · omega
  obtain ⟨e1, hstep1⟩ := exists_is1DOSMStep_dirichlet (by norm_num) hgeom zero_lt_one he0
  obtain ⟨e2, hstep2⟩ := exists_is1DOSMStep_dirichlet (by norm_num) hgeom zero_lt_one
    ((is1DOSMStep_def _ _ _ _ _ _ _ _ _ _ _).mp hstep1).2.2.1
  exact ⟨1, 1 / 3, 2 / 3, fun _ ↦ 1, e0, e1, e2, fun _ ↦ 1, fun _ ↦ 1, hgeom, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, he0, hstep1, hstep2, by simp [e0, hatFirstDirichlet_def]⟩

end

end Papers.arxiv_2211_12098
