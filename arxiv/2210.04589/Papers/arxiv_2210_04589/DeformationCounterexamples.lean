module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.LinearDeformations
public import Papers.arxiv_2210_04589.OrderNDeformations
public import Papers.arxiv_2210_04589.LeibnizAlgebraBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Non-Vacuity Witnesses for Relative Rota–Baxter Deformations

Concrete, non-degenerate finite-dimensional witnesses and counterexamples accompanying
`Papers.arxiv_2210_04589.LinearDeformations`, `Papers.arxiv_2210_04589.FormalDeformations`,
`Papers.arxiv_2210_04589.OrderNDeformations`, and
`Papers.arxiv_2210_04589.LeibnizAlgebraBridge`:

- **Filiform Lie counterexample to unquotiented `H¹_T = Z¹_T` in Theorems 5.4 and 5.10**
  (`filiform4LTS`, `filiform4RB`, `exists_equivalent_linearDeformation_ne_infinitesimal`,
  `exists_equivalent_formalDeformation_ne_infinitesimal`):
  an explicit 4-dimensional filiform Lie algebra `L₄` over `ℚ` viewed as a Leibniz triple system
  with a Rota–Baxter operator `T` whose inner `1`-cocycle `δ(e₀, e₁)` generates both a linear
  deformation and a formal deformation equivalent to the constant deformation, yet `0 ≠ δ(e₀, e₁)`
  in `Z¹_T(V, L)`.
- **Nontrivial `RelRBEquiv` and `RelRBHom` witness for Definition 5.2**
  (`filiform4ScaleMap`, `filiform4ScaleEquiv`, `exists_nontrivial_relRBEquiv`,
  `exists_nontrivial_relRBHom`):
  the diagonal scaling automorphism `(x₀, x₁, x₂, x₃) ↦ (x₀, 2 x₁, x₂, 2 x₃)` on `filiform4LTS`
  witnesses a non-identity automorphism of `(Rep.adjoint filiform4LTS, filiform4RB)`.
- **Non-Lie right Leibniz witness for joint Section 4–6 hypotheses**
  (`rightLeibnizWitnessRB`, `rightLeibnizWitnessDeform`, `rightLeibnizWitness_joint_check`,
  `exists_inducedRLBimodule_d1_diag_ne_zero`):
  verifies that on the canonical 2-dimensional non-Lie nilpotent right Leibniz algebra
  `RightLeibnizWitness ℚ` over `ℚ`, the adjoint bimodule, relative Rota–Baxter operators, induced
  non-Lie right Leibniz algebra `(V, [·, ·]_T)`, induced Leibniz triple systems, linear and formal
  deformations, and non-alternating Section 6 cochains (`d¹ f u u ≠ 0`) are jointly inhabited.

## Main declarations

- `Papers.arxiv_2210_04589.mkFiliform4Triple`, `Papers.arxiv_2210_04589.filiform4LTS`,
  `Papers.arxiv_2210_04589.filiform4RB`, `Papers.arxiv_2210_04589.e0Q`,
  `Papers.arxiv_2210_04589.e1Q`,
  `Papers.arxiv_2210_04589.exists_equivalent_linearDeformation_ne_infinitesimal`,
  `Papers.arxiv_2210_04589.exists_equivalent_formalDeformation_ne_infinitesimal`.
- `Papers.arxiv_2210_04589.filiform4ScaleMap`,
  `Papers.arxiv_2210_04589.filiform4ScaleEquiv`,
  `Papers.arxiv_2210_04589.exists_nontrivial_relRBEquiv`,
  `Papers.arxiv_2210_04589.exists_nontrivial_relRBHom`.
- `Papers.arxiv_2210_04589.rightLeibnizWitnessRB`,
  `Papers.arxiv_2210_04589.rightLeibnizWitnessDeform`,
  `Papers.arxiv_2210_04589.rightLeibnizWitness_joint_check`,
  `Papers.arxiv_2210_04589.exists_inducedRLBimodule_d1_diag_ne_zero`.

## Source correspondence

- `main.tex`, Section 5, Definition 5.2 (`RelRBHom` and
  `RelRBEquiv` anti-vacuity): `filiform4ScaleMap`, `filiform4ScaleEquiv`,
  `exists_nontrivial_relRBEquiv`, `exists_nontrivial_relRBHom`.
- Section 5, Theorems 5.4 and 5.10 (counterexamples for unquotiented `H¹_T = Z¹_T`):
  `exists_equivalent_linearDeformation_ne_infinitesimal`,
  `exists_equivalent_formalDeformation_ne_infinitesimal`.
- Sections 2–6 (joint intended-domain witness and non-alternating cochain check):
  `rightLeibnizWitnessRB`, `rightLeibnizWitnessDeform`, `rightLeibnizWitness_joint_check`,
  `exists_inducedRLBimodule_d1_diag_ne_zero`.

## Formalization Notes

- Section 5, Theorems 5.4 and 5.10 (`arXiv:2210.04589v1`): `filiform4LTS` and `filiform4RB` give
  an explicit counterexample to equality of infinitesimals inside the unquotiented cocycle space
  `H¹_T(V, L) = Z¹_T(V, L)` for equivalent linear and formal deformations.
-/

public section

namespace Papers.arxiv_2210_04589

open LeibnizTriple hiding Algebra
open LeibnizTriple.Algebra Finset RightLeibnizAlgebra RightLeibnizAlgebra.Bimodule

/-! ### Explicit counterexample to unquotiented `H¹_T = Z¹_T` in Theorems 5.4 and 5.10 -/

section UnquotientedH1Counterexample

/-- Raw bracket `{a, b, c} = (0, 0, 0, (a₀ b₁ - a₁ b₀) c₀)` of the 4-dimensional filiform Lie
algebra `L₄` over `ℚ` viewed as a Leibniz triple system. -/
def mkFiliform4Triple (a b c : Fin 4 → ℚ) : Fin 4 → ℚ := fun i ↦
  if i = 3 then (a 0 * b 1 - a 1 * b 0) * c 0 else 0

/-- Definitional unfolding of `mkFiliform4Triple`. -/
theorem mkFiliform4Triple_def :
    mkFiliform4Triple =
      fun a b c i ↦ if i = 3 then (a 0 * b 1 - a 1 * b 0) * c 0 else 0 := by
  rfl

@[simp]
theorem mkFiliform4Triple_apply (a b c : Fin 4 → ℚ) (i : Fin 4) :
    mkFiliform4Triple a b c i = if i = 3 then (a 0 * b 1 - a 1 * b 0) * c 0 else 0 := by
  rfl

/-- The 4-dimensional filiform Lie algebra `L₄` over `ℚ` (`Fin 4 → ℚ`) with nonzero brackets
`[e₀, e₁] = e₂`, `[e₂, e₀] = e₃` (and skew-symmetric partners), regarded as a Leibniz triple
system via `{a, b, c} = [[a, b], c]`. Explicitly:
`{a, b, c} = (0, 0, 0, (a₀ b₁ - a₁ b₀) c₀)`. -/
def filiform4LTS : LeibnizTriple.Algebra ℚ (Fin 4 → ℚ) where
  triple :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦ mkFiliform4Triple a b c
              map_add' := fun _ _ ↦ funext fun i ↦ by
                by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]; ring
              map_smul' := fun _ _ ↦ funext fun i ↦ by
                by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]; ring }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ by
            by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]; ring
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ by
            by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ by
        by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ by
        by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]; ring }
  triple_right _ _ _ _ _ := funext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]
  triple_mid _ _ _ _ _ := funext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 3 <;> simp [mkFiliform4Triple_apply, h]

/-- Definitional unfolding of `filiform4LTS.triple`. -/
theorem filiform4LTS_triple_def :
    (fun a b c ↦ filiform4LTS.triple a b c) = mkFiliform4Triple := by
  rfl

@[simp]
theorem filiform4LTS_triple (a b c : Fin 4 → ℚ) (i : Fin 4) :
    filiform4LTS.triple a b c i = if i = 3 then (a 0 * b 1 - a 1 * b 0) * c 0 else 0 := by
  rfl

/-- The Rota–Baxter operator `T(u) = (0, u₃, 0, 0)` on `filiform4LTS` (with respect to the adjoint
representation). -/
def filiform4RB : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun u i := if i = 1 then u 3 else 0
  map_add' _ _ := by funext i; by_cases h : i = 1 <;> simp [h]
  map_smul' _ _ := by funext i; by_cases h : i = 1 <;> simp [h]

/-- Definitional unfolding of `filiform4RB`. -/
theorem filiform4RB_def :
    (⇑filiform4RB : (Fin 4 → ℚ) → Fin 4 → ℚ) = fun u i ↦ if i = 1 then u 3 else 0 := by
  rfl

@[simp]
theorem filiform4RB_apply (u : Fin 4 → ℚ) (i : Fin 4) :
    filiform4RB u i = if i = 1 then u 3 else 0 := by
  rfl

private theorem filiform4RB_isRelRB :
    IsRelRotaBaxter (Rep.adjoint filiform4LTS) filiform4RB := by
  rw [isRelRotaBaxter_iff]
  intro u v w
  funext i
  fin_cases i <;> simp [Rep.adjoint_l, Rep.adjoint_m, Rep.adjoint_r]

/-- Basis vector `e₀ = (1, 0, 0, 0)` in `Fin 4 → ℚ`. -/
def e0Q : Fin 4 → ℚ := fun i ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `e0Q`. -/
theorem e0Q_def : e0Q = fun i : Fin 4 ↦ if i = 0 then (1 : ℚ) else 0 := by
  rfl

@[simp]
theorem e0Q_apply (i : Fin 4) : e0Q i = if i = 0 then 1 else 0 := by
  rfl

/-- Basis vector `e₁ = (0, 1, 0, 0)` in `Fin 4 → ℚ`. -/
def e1Q : Fin 4 → ℚ := fun i ↦ if i = 1 then 1 else 0

/-- Definitional unfolding of `e1Q`. -/
theorem e1Q_def : e1Q = fun i : Fin 4 ↦ if i = 1 then (1 : ℚ) else 0 := by
  rfl

@[simp]
theorem e1Q_apply (i : Fin 4) : e1Q i = if i = 1 then 1 else 0 := by
  rfl

private theorem filiform4_innerDeriv_apply (v : Fin 4 → ℚ) :
    (filiform4LTS.rightMul e0Q e1Q - filiform4LTS.rightMul e1Q e0Q) v =
      fun i ↦ if i = 3 then -(v 0) else 0 := by
  funext i; fin_cases i <;> simp [LeibnizTriple.Algebra.rightMul_apply]

private theorem filiform4_adjoint_r_sub_eq :
    (Rep.adjoint filiform4LTS).r e0Q e1Q - (Rep.adjoint filiform4LTS).r e1Q e0Q =
      filiform4LTS.rightMul e0Q e1Q - filiform4LTS.rightMul e1Q e0Q := by
  ext v i
  simp [Rep.adjoint_r, LeibnizTriple.Algebra.rightMul_apply]

private theorem filiform4_T2_coord (v : Fin 4 → ℚ) (i : Fin 4) :
    innerCocycle (Rep.adjoint filiform4LTS) filiform4RB e0Q e1Q v i =
      if i = 1 then -(v 0) else 0 := by
  fin_cases i <;> simp [Rep.adjoint_r]

private theorem sum_antidiagonal_succ_of_two_add {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (hf : ∀ k j, f (k + 2) j = 0) (m : ℕ) :
    (∑ p ∈ antidiagonal (m + 1), f p.1 p.2) = f 0 (m + 1) + f 1 m := by
  rw [← Finset.sum_subset (s₁ := {(0, m + 1), (1, m)})]
  · rw [Finset.sum_pair (by intro h; simp at h)]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [HasAntidiagonal.mem_antidiagonal]; omega
  · rintro ⟨a, b⟩ hab hnot
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    match a with
    | 0 => exfalso; exact hnot.1 (Prod.ext rfl (by omega))
    | 1 => exfalso; exact hnot.2 (Prod.ext rfl (by omega))
    | k + 2 => exact hf k b

/-- Counterexample to the literal unquotiented `H¹_T = Z¹_T` wording of Theorem 5.4:
on the 4-dimensional filiform Leibniz triple system `filiform4LTS` with adjoint representation and
Rota–Baxter operator `T = filiform4RB`, the constant linear deformation `T + t • 0` and
`T + t • δ(e₀, e₁)` are equivalent linear deformations, yet their infinitesimals `0` and
`δ(e₀, e₁)` are distinct elements of `H¹_T(V, L) = Z¹_T(V, L)`. -/
theorem exists_equivalent_linearDeformation_ne_infinitesimal :
    let ρ := Rep.adjoint filiform4LTS
    let T := filiform4RB
    let T₂ := innerCocycle ρ T e0Q e1Q
    IsRelRotaBaxter ρ T ∧
      IsLinearDeformation ρ T 0 ∧
      IsLinearDeformation ρ T T₂ ∧
      LinearDeformationEquiv ρ T 0 T₂ ∧
      (0 : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) ≠ T₂ := by
  dsimp only
  have hT := filiform4RB_isRelRB
  set ρ := Rep.adjoint filiform4LTS
  set T := filiform4RB
  set T₂ := innerCocycle ρ T e0Q e1Q
  have hT2 : ∀ (v : Fin 4 → ℚ) (i : Fin 4), T₂ v i = if i = 1 then -(v 0) else 0 :=
    filiform4_T2_coord
  have hdef0 : IsLinearDeformation ρ T 0 := isLinearDeformation_zero hT
  have hdef2 : IsLinearDeformation ρ T T₂ := by
    rw [isLinearDeformation_iff]
    intro t
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    fin_cases i <;> simp [ρ, Rep.adjoint_l, Rep.adjoint_m, Rep.adjoint_r, T, hT2]
  have heq : LinearDeformationEquiv ρ T 0 T₂ := by
    rw [linearDeformationEquiv_iff_eqs]
    refine ⟨e0Q, e1Q, fun t ↦ ?_⟩
    dsimp only
    let φL : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
      LinearMap.id + t • (filiform4LTS.rightMul e0Q e1Q - filiform4LTS.rightMul e1Q e0Q)
    have hphi : ∀ (a : Fin 4 → ℚ) (i : Fin 4),
        φL a i = a i + if i = 3 then -(t * a 0) else 0 := fun a i ↦ by
      change a i + t * (filiform4LTS.rightMul e0Q e1Q - filiform4LTS.rightMul e1Q e0Q) a i = _
      rw [filiform4_innerDeriv_apply a]
      fin_cases i <;> simp [mul_neg]
    have hphi_triple : ∀ a b c : Fin 4 → ℚ,
        φL (filiform4LTS.triple a b c) = filiform4LTS.triple (φL a) (φL b) (φL c) := by
      intro a b c
      funext i
      fin_cases i <;> simp [hphi]
    have hφV : LinearMap.id + t • (ρ.r e0Q e1Q - ρ.r e1Q e0Q) = φL := by
      simp only [ρ, filiform4_adjoint_r_sub_eq, φL]
    refine ⟨hphi_triple, ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      funext i
      simp only [LinearMap.comp_apply, hφV]
      fin_cases i <;> simp [T, hT2, hphi]
    · intro a b v
      simpa only [ρ, hφV, Rep.adjoint_l] using hphi_triple a b v
    · intro a b v
      simpa only [ρ, hφV, Rep.adjoint_m] using hphi_triple a v b
    · intro a b v
      simpa only [ρ, hφV, Rep.adjoint_r] using hphi_triple v a b
  have hne : (0 : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) ≠ T₂ := by
    intro h
    have hval := congrFun (DFunLike.congr_fun h e0Q) 1
    change (0 : ℚ) = T₂ e0Q 1 at hval
    rw [hT2 e0Q 1] at hval
    simp at hval
  exact ⟨hT, hdef0, hdef2, heq, hne⟩

/-- Counterexample to the literal unquotiented `H¹_T = Z¹_T` wording of Theorem 5.10:
the constant formal deformation `Tseq = (T, 0, 0, ...)` and the formal deformation
`Tseq' = (T, δ(e₀, e₁), 0, ...)` on `filiform4LTS` are equivalent formal deformations, yet their
infinitesimals `0` and `δ(e₀, e₁)` are distinct elements of `H¹_T(V, L) = Z¹_T(V, L)`. -/
theorem exists_equivalent_formalDeformation_ne_infinitesimal :
    let ρ := Rep.adjoint filiform4LTS
    let T := filiform4RB
    let Tseq : ℕ → ((Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) := fun i ↦ if i = 0 then T else 0
    let Tseq' : ℕ → ((Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) := fun i ↦
      match i with
      | 0 => T
      | 1 => innerCocycle ρ T e0Q e1Q
      | _ + 2 => 0
    IsRelRotaBaxter ρ T ∧
      IsFormalDeformation ρ T Tseq ∧
      IsFormalDeformation ρ T Tseq' ∧
      FormalDeformationEquiv ρ T Tseq' Tseq ∧
      Tseq 1 ≠ Tseq' 1 := by
  dsimp only
  have hT := filiform4RB_isRelRB
  set ρ := Rep.adjoint filiform4LTS
  set T := filiform4RB
  set T₂ := innerCocycle ρ T e0Q e1Q
  let Tseq : ℕ → ((Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) := fun i ↦ if i = 0 then T else 0
  let Tseq' : ℕ → ((Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) := fun i ↦
    match i with
    | 0 => T
    | 1 => T₂
    | _ + 2 => 0
  have hT2 : ∀ (v : Fin 4 → ℚ) (i : Fin 4), T₂ v i = if i = 1 then -(v 0) else 0 :=
    filiform4_T2_coord
  have hdef : IsFormalDeformation ρ T Tseq := by
    rw [isFormalDeformation_iff_coeff]
    refine ⟨rfl, fun s ↦ ?_⟩
    rw [formalRBCoeffEq_iff]
    intro u v w
    have hzero : ∀ i j k : ℕ,
        filiform4LTS.triple (Tseq i u) (Tseq j v) (Tseq k w) = 0 ∧
        Tseq i (ρ.l (Tseq j u) (Tseq k v) w + ρ.m (Tseq k u) (Tseq j w) v +
          ρ.r (Tseq j v) (Tseq k w) u) = 0 := by
      intro i j k
      have h0 : ∀ m (a : Fin 4 → ℚ), (Tseq m a) 0 = 0 := fun m a ↦ by
        by_cases hm : m = 0 <;> simp [Tseq, hm, T]
      constructor
      · funext idx; fin_cases idx <;> simp [h0 i u, h0 j v, h0 k w]
      · have harg : (ρ.l (Tseq j u) (Tseq k v) w + ρ.m (Tseq k u) (Tseq j w) v +
            ρ.r (Tseq j v) (Tseq k w) u) 3 = 0 := by
          simp [ρ, Rep.adjoint_l, Rep.adjoint_m, Rep.adjoint_r, h0]
        by_cases hi : i = 0
        · funext idx; fin_cases idx <;> simp [Tseq, hi, T, harg]
        · simp [Tseq, hi]
    simp only [fun (x : ℕ × ℕ) (y : ℕ × ℕ) ↦ (hzero y.1 y.2 x.2).1,
      fun (x : ℕ × ℕ) (y : ℕ × ℕ) ↦ (hzero y.1 y.2 x.2).2]
  have hdef' : IsFormalDeformation ρ T Tseq' := by
    rw [isFormalDeformation_iff_coeff]
    refine ⟨rfl, fun s ↦ ?_⟩
    rw [formalRBCoeffEq_iff]
    intro u v w
    have hzero : ∀ i j k : ℕ,
        filiform4LTS.triple (Tseq' i u) (Tseq' j v) (Tseq' k w) = 0 ∧
        Tseq' i (ρ.l (Tseq' j u) (Tseq' k v) w + ρ.m (Tseq' k u) (Tseq' j w) v +
          ρ.r (Tseq' j v) (Tseq' k w) u) = 0 := by
      intro i j k
      have him1 : ∀ m (a : Fin 4 → ℚ), (Tseq' m a) 0 = 0 ∧ (Tseq' m a) 3 = 0 := fun m a ↦ by
        match m with
        | 0 => simp [Tseq', T]
        | 1 => simp [Tseq', hT2]
        | _ + 2 => simp [Tseq']
      constructor
      · funext idx; fin_cases idx <;> simp [(him1 i u).1, (him1 j v).1, (him1 k w).1]
      · have harg : (ρ.l (Tseq' j u) (Tseq' k v) w + ρ.m (Tseq' k u) (Tseq' j w) v +
            ρ.r (Tseq' j v) (Tseq' k w) u) 0 = 0 ∧
            (ρ.l (Tseq' j u) (Tseq' k v) w + ρ.m (Tseq' k u) (Tseq' j w) v +
              ρ.r (Tseq' j v) (Tseq' k w) u) 3 = 0 := by
          constructor
          · simp [ρ, Rep.adjoint_l, Rep.adjoint_m, Rep.adjoint_r]
          · simp [ρ, Rep.adjoint_l, Rep.adjoint_m, Rep.adjoint_r, fun m a ↦ (him1 m a).1]
        match i with
        | 0 => funext idx; fin_cases idx <;> simp [Tseq', T, harg.2]
        | 1 => funext idx; simp [Tseq', hT2, harg.1]
        | _ + 2 => simp [Tseq']
    simp only [fun (x : ℕ × ℕ) (y : ℕ × ℕ) ↦ (hzero y.1 y.2 x.2).1,
      fun (x : ℕ × ℕ) (y : ℕ × ℕ) ↦ (hzero y.1 y.2 x.2).2]
  let φ : ℕ → ((Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) := fun i ↦
    match i with
    | 0 => LinearMap.id
    | 1 => filiform4LTS.rightMul e0Q e1Q - filiform4LTS.rightMul e1Q e0Q
    | _ + 2 => 0
  have hφ_coeff : ∀ (x : FormalSeriesModule ℚ (Fin 4 → ℚ)) (n : ℕ),
      (extendFormal φ x).coeff n = fun idx ↦
        x.coeff n idx + if idx = 3 then (if n = 0 then 0 else -(x.coeff (n - 1) 0)) else 0 := by
    intro x n
    rw [coeff_extendFormal]
    cases n with
    | zero => funext idx; fin_cases idx <;> simp [φ]
    | succ m =>
      rw [sum_antidiagonal_succ_of_two_add (fun i j ↦ φ i (x.coeff j))
        (fun k j ↦ by simp [φ])]
      funext idx
      fin_cases idx <;> simp [φ]
  have hkill3 : ∀ (f : FormalSeriesModule ℚ (Fin 4 → ℚ)) (k : ℕ),
      (extendFormal φ f).coeff k 0 = f.coeff k 0 ∧
      (extendFormal φ f).coeff k 1 = f.coeff k 1 := fun f k ↦ by
    rw [hφ_coeff]; exact ⟨by simp, by simp⟩
  have hzero_ext : ∀ S : FormalSeriesModule ℚ (Fin 4 → ℚ),
      (∀ k, S.coeff k 0 = 0) → extendFormal φ S = S := fun S hS0 ↦ by
    ext n idx
    rw [hφ_coeff]
    cases n with
    | zero => simp
    | succ m => simp [hS0 m]
  have htri_congr : ∀ a b c a' b' c' : Fin 4 → ℚ,
      a 0 = a' 0 → a 1 = a' 1 → b 0 = b' 0 → b 1 = b' 1 → c 0 = c' 0 →
      filiform4LTS.triple a b c = filiform4LTS.triple a' b' c' := by
    intro a b c a' b' c' ha0 ha1 hb0 hb1 hc0
    funext i
    simp [filiform4LTS_triple, ha0, ha1, hb0, hb1, hc0]
  have hφ_triple : ∀ x y z : FormalSeriesModule ℚ (Fin 4 → ℚ),
      (formalLTS filiform4LTS).triple (extendFormal φ x) (extendFormal φ y) (extendFormal φ z) =
        extendFormal φ ((formalLTS filiform4LTS).triple x y z) := by
    intro x y z
    have hL :
        (formalLTS filiform4LTS).triple (extendFormal φ x) (extendFormal φ y)
          (extendFormal φ z) = (formalLTS filiform4LTS).triple x y z := by
      apply FormalSeriesModule.ext; intro n
      rw [formalLTS_triple_coeff, formalLTS_triple_coeff]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        htri_congr _ _ _ _ _ _ (hkill3 x q.1).1 (hkill3 x q.1).2
          (hkill3 y q.2).1 (hkill3 y q.2).2 (hkill3 z p.2).1
    have hR : extendFormal φ ((formalLTS filiform4LTS).triple x y z) =
        (formalLTS filiform4LTS).triple x y z :=
      hzero_ext _ fun k ↦ by rw [formalLTS_triple_coeff]; simp [Finset.sum_apply]
    exact hL.trans hR.symm
  have heq : FormalDeformationEquiv ρ T Tseq' Tseq := by
    rw [formalDeformationEquiv_iff]
    refine ⟨rfl, rfl, e0Q, e1Q, φ, φ, rfl, rfl, rfl, filiform4_adjoint_r_sub_eq.symm,
      hφ_triple, ?_, ?_, ?_, ?_⟩
    · intro x y u
      have hL : (formalRep ρ).l (extendFormal φ x) (extendFormal φ y) (extendFormal φ u) =
          (formalRep ρ).l x y u := by
        apply FormalSeriesModule.ext; intro n
        simp only [formalRep_l_coeff, ρ, Rep.adjoint_l]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          htri_congr _ _ _ _ _ _ (hkill3 x q.1).1 (hkill3 x q.1).2
            (hkill3 y q.2).1 (hkill3 y q.2).2 (hkill3 u p.2).1
      exact (hzero_ext _ fun k ↦ by
        simp [formalRep_l_coeff, ρ, Rep.adjoint_l, Finset.sum_apply]).trans hL.symm
    · intro x y u
      have hL : (formalRep ρ).m (extendFormal φ x) (extendFormal φ y) (extendFormal φ u) =
          (formalRep ρ).m x y u := by
        apply FormalSeriesModule.ext; intro n
        simp only [formalRep_m_coeff, ρ, Rep.adjoint_m]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          htri_congr _ _ _ _ _ _ (hkill3 x q.1).1 (hkill3 x q.1).2
            (hkill3 u p.2).1 (hkill3 u p.2).2 (hkill3 y q.2).1
      exact (hzero_ext _ fun k ↦ by
        simp [formalRep_m_coeff, ρ, Rep.adjoint_m, Finset.sum_apply]).trans hL.symm
    · intro x y u
      have hL : (formalRep ρ).r (extendFormal φ x) (extendFormal φ y) (extendFormal φ u) =
          (formalRep ρ).r x y u := by
        apply FormalSeriesModule.ext; intro n
        simp only [formalRep_r_coeff, ρ, Rep.adjoint_r]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          htri_congr _ _ _ _ _ _ (hkill3 u p.2).1 (hkill3 u p.2).2
            (hkill3 x q.1).1 (hkill3 x q.1).2 (hkill3 y q.2).1
      exact (hzero_ext _ fun k ↦ by
        simp [formalRep_r_coeff, ρ, Rep.adjoint_r, Finset.sum_apply]).trans hL.symm
    · ext v n idx
      simp only [LinearMap.comp_apply, coeff_extendFormal]
      have hL : (∑ x ∈ antidiagonal n, Tseq x.1 ((extendFormal φ v).coeff x.2)) =
          T ((extendFormal φ v).coeff n) := by
        refine Finset.sum_eq_single_of_mem (0, n)
          (HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))
          (fun ⟨a, b⟩ hab hne ↦ ?_) |>.trans (by simp [Tseq])
        rw [HasAntidiagonal.mem_antidiagonal] at hab
        have ha : a ≠ 0 := by intro h0; subst h0; exact hne (Prod.ext rfl (by omega))
        simp [Tseq, ha]
      change (∑ x ∈ antidiagonal n, Tseq x.1 ((extendFormal φ v).coeff x.2)) idx =
        (∑ x ∈ antidiagonal n, φ x.1 ((extendFormal Tseq' v).coeff x.2)) idx
      rw [hL, hφ_coeff]
      cases n with
      | zero =>
        have hanti0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
        fin_cases idx <;> simp [T, Tseq', φ, hanti0]
      | succ m =>
        have hR :
            (∑ x ∈ antidiagonal (m + 1), φ x.1 ((extendFormal Tseq' v).coeff x.2)) =
              φ 0 ((extendFormal Tseq' v).coeff (m + 1)) +
                φ 1 ((extendFormal Tseq' v).coeff m) :=
          sum_antidiagonal_succ_of_two_add (fun a b ↦ φ a ((extendFormal Tseq' v).coeff b))
            (fun k b ↦ by simp [φ]) m
        have hT' : ∀ k : ℕ, (extendFormal Tseq' v).coeff k =
            T (v.coeff k) + if k = 0 then 0 else T₂ (v.coeff (k - 1)) := fun k ↦ by
          rw [coeff_extendFormal]
          cases k with
          | zero => simp [Tseq']
          | succ j =>
            rw [sum_antidiagonal_succ_of_two_add (fun a b ↦ Tseq' a (v.coeff b))
              (fun r b ↦ by simp [Tseq']) j]
            simp [Tseq']
        have hD_coord : ∀ (w : Fin 4 → ℚ) (i : Fin 4),
            φ 1 w i = if i = 3 then -(w 0) else 0 := fun w i ↦ by
          fin_cases i <;> simp [φ]
        have hφ0 : ∀ w : Fin 4 → ℚ, φ 0 w = w := fun _ ↦ rfl
        rw [hR, hT' (m + 1), hT' m]
        simp only [hφ0, map_add, Pi.add_apply]
        fin_cases idx <;> simp [T, hT2, hD_coord]
        split_ifs <;> simp [hT2]
  have hne : Tseq 1 ≠ Tseq' 1 := by
    intro h
    have hval := congrFun (DFunLike.congr_fun h e0Q) 1
    change (0 : ℚ) = T₂ e0Q 1 at hval
    rw [hT2 e0Q 1] at hval
    simp at hval
  exact ⟨hT, hdef, hdef', heq, hne⟩

end UnquotientedH1Counterexample

/-! ### Nontrivial `RelRBEquiv` and `RelRBHom` witness (Definition 5.2 anti-vacuity) -/

section RelRBMorphismWitness

/-- Diagonal scaling linear endomorphism `(x₀, x₁, x₂, x₃) ↦ (x₀, 2 x₁, x₂, 2 x₃)` on
`Fin 4 → ℚ`. -/
def filiform4ScaleMap : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x i := if i = 1 ∨ i = 3 then 2 * x i else x i
  map_add' _ _ := by funext i; by_cases h : i = 1 ∨ i = 3 <;> simp [h, mul_add]
  map_smul' _ _ := by funext i; by_cases h : i = 1 ∨ i = 3 <;> simp [h]; ring

/-- Definitional unfolding of `filiform4ScaleMap`. -/
theorem filiform4ScaleMap_def :
    (⇑filiform4ScaleMap : (Fin 4 → ℚ) → Fin 4 → ℚ) =
      fun x i ↦ if i = 1 ∨ i = 3 then 2 * x i else x i := by
  rfl

@[simp]
theorem filiform4ScaleMap_apply (x : Fin 4 → ℚ) (i : Fin 4) :
    filiform4ScaleMap x i = if i = 1 ∨ i = 3 then 2 * x i else x i := by
  rfl

/-- Diagonal scaling linear automorphism `(x₀, x₁, x₂, x₃) ≃ (x₀, 2 x₁, x₂, 2 x₃)` on
`Fin 4 → ℚ`. -/
def filiform4ScaleEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toLinearMap := filiform4ScaleMap
  invFun x i := if i = 1 ∨ i = 3 then (2 : ℚ)⁻¹ * x i else x i
  left_inv _ := by funext i; by_cases h : i = 1 ∨ i = 3 <;> simp [h]
  right_inv _ := by funext i; by_cases h : i = 1 ∨ i = 3 <;> simp [h]

/-- Definitional unfolding of `filiform4ScaleEquiv.toLinearMap`. -/
theorem filiform4ScaleEquiv_def :
    filiform4ScaleEquiv.toLinearMap = filiform4ScaleMap := by
  rfl

@[simp]
theorem filiform4ScaleEquiv_apply (x : Fin 4 → ℚ) (i : Fin 4) :
    filiform4ScaleEquiv x i = if i = 1 ∨ i = 3 then 2 * x i else x i := by
  rfl

@[simp]
theorem filiform4ScaleEquiv_symm_apply (x : Fin 4 → ℚ) (i : Fin 4) :
    filiform4ScaleEquiv.symm x i = if i = 1 ∨ i = 3 then (2 : ℚ)⁻¹ * x i else x i := by
  rfl

private theorem filiform4ScaleEquiv_map_triple (a b c : Fin 4 → ℚ) :
    filiform4ScaleEquiv (filiform4LTS.triple a b c) =
      filiform4LTS.triple (filiform4ScaleEquiv a) (filiform4ScaleEquiv b)
        (filiform4ScaleEquiv c) := by
  funext i
  fin_cases i <;> simp
  ring

private def filiform4ScaleRelRBEquiv :
    RelRBEquiv (Rep.adjoint filiform4LTS) filiform4RB filiform4RB where
  phiL :=
    { toLinearEquiv := filiform4ScaleEquiv
      map_triple' := filiform4ScaleEquiv_map_triple }
  phiV := filiform4ScaleEquiv
  comm := by
    ext u i
    fin_cases i <;> simp
  map_l x y v := by
    simpa only [Rep.adjoint_l, LeibnizTriple.Equiv.mk_apply] using
      filiform4ScaleEquiv_map_triple x y v
  map_m x y v := by
    simpa only [Rep.adjoint_m, LeibnizTriple.Equiv.mk_apply] using
      filiform4ScaleEquiv_map_triple x v y
  map_r x y v := by
    simpa only [Rep.adjoint_r, LeibnizTriple.Equiv.mk_apply] using
      filiform4ScaleEquiv_map_triple v x y

/-- Anti-vacuity witness for Definition 5.2 (`RelRBEquiv`): the diagonal scaling map
`(x₀, x₁, x₂, x₃) ↦ (x₀, 2 x₁, x₂, 2 x₃)` defines a non-identity automorphism of
`(Rep.adjoint filiform4LTS, filiform4RB)`. -/
theorem exists_nontrivial_relRBEquiv :
    ∃ e : RelRBEquiv (Rep.adjoint filiform4LTS) filiform4RB filiform4RB,
      e ≠ RelRBEquiv.refl (Rep.adjoint filiform4LTS) filiform4RB := by
  refine ⟨filiform4ScaleRelRBEquiv, fun h ↦ ?_⟩
  have hv := congrArg (fun e ↦ e.phiV e1Q 1) h
  simp [filiform4ScaleRelRBEquiv] at hv

/-- Anti-vacuity witness for Definition 5.2 (`RelRBHom`): forgetting invertibility of
`filiform4ScaleRelRBEquiv` yields a non-identity endomorphism of
`(Rep.adjoint filiform4LTS, filiform4RB)`. -/
theorem exists_nontrivial_relRBHom :
    ∃ f : RelRBHom (Rep.adjoint filiform4LTS) filiform4RB filiform4RB,
      f ≠ RelRBHom.id (Rep.adjoint filiform4LTS) filiform4RB := by
  refine ⟨filiform4ScaleRelRBEquiv.toRelRBHom, fun h ↦ ?_⟩
  have hv := congrArg (fun f ↦ f.phiV e1Q 1) h
  simp [filiform4ScaleRelRBEquiv] at hv

end RelRBMorphismWitness

/-! ### Non-Lie right Leibniz witness for joint Section 4–6 hypotheses -/

section NonLieWitness

/-- A bijective relative Rota–Baxter operator `(a, b) ↦ (2 * a, b)` on the canonical
2-dimensional non-Lie nilpotent right Leibniz algebra `RightLeibnizWitness ℚ` with respect to the
adjoint bimodule, inducing a non-abelian non-Lie right Leibniz bracket `[u, v]_T`. -/
def rightLeibnizWitnessRB :
    RightLeibnizWitness ℚ →ₗ[ℚ] RightLeibnizWitness ℚ where
  toFun p := ⟨2 * p.fst, p.snd⟩
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp [mul_left_comm]

/-- Definitional unfolding of `rightLeibnizWitnessRB`. -/
theorem rightLeibnizWitnessRB_def :
    (⇑rightLeibnizWitnessRB : RightLeibnizWitness ℚ → RightLeibnizWitness ℚ) =
      fun p ↦ ⟨2 * p.fst, p.snd⟩ := by
  rfl

@[simp]
theorem rightLeibnizWitnessRB_apply (p : RightLeibnizWitness ℚ) :
    rightLeibnizWitnessRB p = ⟨2 * p.fst, p.snd⟩ := by
  rfl

/-- A nonzero linear operator `(a, b) ↦ (0, a)` generating a nontrivial linear and formal
deformation of `rightLeibnizWitnessRB`. -/
def rightLeibnizWitnessDeform :
    RightLeibnizWitness ℚ →ₗ[ℚ] RightLeibnizWitness ℚ where
  toFun p := ⟨0, p.fst⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional unfolding of `rightLeibnizWitnessDeform`. -/
theorem rightLeibnizWitnessDeform_def :
    (⇑rightLeibnizWitnessDeform : RightLeibnizWitness ℚ → RightLeibnizWitness ℚ) =
      fun p ↦ ⟨0, p.fst⟩ := by
  rfl

@[simp]
theorem rightLeibnizWitnessDeform_apply (p : RightLeibnizWitness ℚ) :
    rightLeibnizWitnessDeform p = ⟨0, p.fst⟩ := by
  rfl

private theorem rightLeibnizWitnessRB_isRelRB :
    IsRelRotaBaxterRLA (Bimodule.adjoint ℚ (RightLeibnizWitness ℚ)) rightLeibnizWitnessRB := by
  rw [isRelRotaBaxterRLA_iff]
  intro u v
  ext
  · simp
  · simp only [RightLeibnizWitness.bracket_snd, rightLeibnizWitnessRB_apply,
      Bimodule.adjoint_rhoL, Bimodule.adjoint_rhoR, RightLeibnizWitness.add_snd]
    ring

/-- Joint intended-domain non-vacuity check on `RightLeibnizWitness ℚ`:
`T = rightLeibnizWitnessRB` is a nonzero relative Rota–Baxter operator on the non-Lie right
Leibniz algebra `RightLeibnizWitness ℚ` (hence also on the induced Leibniz triple system), yields
a non-Lie induced right Leibniz algebra `(V, [·, ·]_T)` with nontrivial induced bimodule
`(L; ρˡ_T, ρʳ_T)`, and admits a nonzero infinitesimal generating both a linear and a formal
deformation. -/
theorem rightLeibnizWitness_joint_check :
    let ρ := Bimodule.adjoint ℚ (RightLeibnizWitness ℚ)
    let T := rightLeibnizWitnessRB
    let T₁ := rightLeibnizWitnessDeform
    (∃ x : RightLeibnizWitness ℚ, ⁅x, x⁆ ≠ 0) ∧
      T ≠ 0 ∧
      T₁ ≠ 0 ∧
      IsRelRotaBaxterRLA ρ T ∧
      (∃ u : RightLeibnizWitness ℚ,
        ρ.rhoL (T u) u + ρ.rhoR (T u) u ≠ 0) ∧
      IsRelRotaBaxter (toLTSRep ρ) T ∧
      IsLinearDeformation (toLTSRep ρ) T T₁ ∧
      IsFormalDeformation (toLTSRep ρ) T
        (fun i ↦ if i = 0 then T else if i = 1 then T₁ else 0) := by
  dsimp only
  set ρ := Bimodule.adjoint ℚ (RightLeibnizWitness ℚ)
  set T := rightLeibnizWitnessRB
  set T₁ := rightLeibnizWitnessDeform
  have hRB : IsRelRotaBaxterRLA ρ T := rightLeibnizWitnessRB_isRelRB
  have hLTS : IsRelRotaBaxter (toLTSRep ρ) T := isRelRotaBaxter_toLTSRep ρ hRB
  have hTne : T ≠ 0 := by
    intro h
    have hv := congrArg RightLeibnizWitness.fst (DFunLike.congr_fun h ⟨1, 0⟩)
    simp [T] at hv
  have hT1ne : T₁ ≠ 0 := by
    intro h
    have hv := congrArg RightLeibnizWitness.snd (DFunLike.congr_fun h ⟨1, 0⟩)
    simp [T₁] at hv
  have hIndNonLie : ∃ u : RightLeibnizWitness ℚ, ρ.rhoL (T u) u + ρ.rhoR (T u) u ≠ 0 := by
    refine ⟨⟨1, 0⟩, fun h ↦ ?_⟩
    have hv := congrArg RightLeibnizWitness.snd h
    simp only [ρ, Bimodule.adjoint_rhoL, Bimodule.adjoint_rhoR, RightLeibnizWitness.add_snd,
      RightLeibnizWitness.bracket_snd, rightLeibnizWitnessRB_apply, T,
      RightLeibnizWitness.zero_snd] at hv
    norm_num at hv
  refine ⟨RightLeibnizWitness.exists_lie_self_ne_zero, hTne, hT1ne, hRB, hIndNonLie, hLTS, ?_, ?_⟩
  · rw [isLinearDeformation_iff]
    intro t
    rw [isRelRotaBaxter_iff]
    intro u v w
    ext
    · simp [ρ, T, T₁]
    · simp only [ofRightLeibniz_triple, RightLeibnizWitness.bracket_snd,
        RightLeibnizWitness.bracket_fst, LinearMap.add_apply, LinearMap.smul_apply,
        RightLeibnizWitness.add_snd, RightLeibnizWitness.add_fst,
        RightLeibnizWitness.smul_snd, RightLeibnizWitness.smul_fst,
        rightLeibnizWitnessRB_apply, rightLeibnizWitnessDeform_apply,
        toLTSRep_l, toLTSRep_m, toLTSRep_r,
        Bimodule.adjoint_rhoL, Bimodule.adjoint_rhoR, ρ, T, T₁, zero_mul, add_zero, zero_add]
      ring
  · rw [isFormalDeformation_iff_coeff]
    refine ⟨rfl, fun s ↦ ?_⟩
    rw [formalRBCoeffEq_iff]
    intro u v w
    have hzero : ∀ i j k : ℕ,
        (ofRightLeibniz ℚ (RightLeibnizWitness ℚ)).triple
          ((if i = 0 then T else if i = 1 then T₁ else 0) u)
          ((if j = 0 then T else if j = 1 then T₁ else 0) v)
          ((if k = 0 then T else if k = 1 then T₁ else 0) w) = 0 ∧
        (if i = 0 then T else if i = 1 then T₁ else 0)
          ((toLTSRep ρ).l ((if j = 0 then T else if j = 1 then T₁ else 0) u)
            ((if k = 0 then T else if k = 1 then T₁ else 0) v) w +
          (toLTSRep ρ).m ((if k = 0 then T else if k = 1 then T₁ else 0) u)
            ((if j = 0 then T else if j = 1 then T₁ else 0) w) v +
          (toLTSRep ρ).r ((if j = 0 then T else if j = 1 then T₁ else 0) v)
            ((if k = 0 then T else if k = 1 then T₁ else 0) w) u) = 0 := by
      intro i j k
      have harg : ((toLTSRep ρ).l ((if j = 0 then T else if j = 1 then T₁ else 0) u)
            ((if k = 0 then T else if k = 1 then T₁ else 0) v) w +
          (toLTSRep ρ).m ((if k = 0 then T else if k = 1 then T₁ else 0) u)
            ((if j = 0 then T else if j = 1 then T₁ else 0) w) v +
          (toLTSRep ρ).r ((if j = 0 then T else if j = 1 then T₁ else 0) v)
            ((if k = 0 then T else if k = 1 then T₁ else 0) w) u) = 0 := by
        ext <;> simp [ρ, Bimodule.adjoint_rhoL, Bimodule.adjoint_rhoR]
      constructor
      · ext <;> simp
      · rw [harg, map_zero]
    simp only [fun (x : ℕ × ℕ) (y : ℕ × ℕ) ↦ (hzero y.1 y.2 x.2).1,
      fun (x : ℕ × ℕ) (y : ℕ × ℕ) ↦ (hzero y.1 y.2 x.2).2]

/-- Non-alternating check for Section 6 cochains `C^n_T(V, L)`: on the induced right Leibniz
algebra `(InducedLeibniz ρ hRB, [·, ·]_T)` and its induced bimodule `inducedRLBimodule ρ hRB`,
the `1`-cochain `f(u) = ⟨u.val.fst, 0⟩` satisfies `d¹ f ⟨⟨1, 0⟩⟩ ⟨⟨1, 0⟩⟩ ≠ 0`. -/
theorem exists_inducedRLBimodule_d1_diag_ne_zero :
    let ρ := Bimodule.adjoint ℚ (RightLeibnizWitness ℚ)
    ∃ (hRB : IsRelRotaBaxterRLA ρ rightLeibnizWitnessRB)
      (f : InducedLeibniz ρ hRB →ₗ[ℚ] RightLeibnizWitness ℚ),
      (inducedRLBimodule ρ hRB).d1 f ⟨⟨1, 0⟩⟩ ⟨⟨1, 0⟩⟩ ≠ 0 := by
  dsimp only
  set ρ := Bimodule.adjoint ℚ (RightLeibnizWitness ℚ)
  refine ⟨rightLeibnizWitnessRB_isRelRB, ?_⟩
  let f : InducedLeibniz ρ rightLeibnizWitnessRB_isRelRB →ₗ[ℚ] RightLeibnizWitness ℚ :=
    { toFun := fun u ↦ ⟨u.val.fst, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  refine ⟨f, fun h ↦ ?_⟩
  have hsnd := congrArg RightLeibnizWitness.snd h
  simp only [d1_apply, inducedRLBimodule_rhoL, inducedRLBimodule_rhoR,
    InducedLeibniz.bracket_val, ρ, Bimodule.adjoint_rhoL, Bimodule.adjoint_rhoR,
    RightLeibnizWitness.add_snd, RightLeibnizWitness.sub_snd,
    RightLeibnizWitness.bracket_snd, RightLeibnizWitness.zero_snd,
    rightLeibnizWitnessRB_apply, LinearMap.coe_mk, AddHom.coe_mk, f] at hsnd
  norm_num at hsnd

end NonLieWitness

attribute [nolint defsWithUnderscore]
  e0Q e1Q filiform4LTS filiform4RB filiform4ScaleEquiv filiform4ScaleMap
  mkFiliform4Triple rightLeibnizWitnessDeform rightLeibnizWitnessRB

end Papers.arxiv_2210_04589
