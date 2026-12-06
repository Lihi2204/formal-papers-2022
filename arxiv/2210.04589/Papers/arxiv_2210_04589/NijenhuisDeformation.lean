module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.Operators
import Mathlib.Tactic.Abel

/-!
# Nijenhuis Deformations and Induced Representations on Leibniz Triple Systems

Formalization of the Nijenhuis deformation construction, Lemma 4.1, and Theorem 4.2 of
*Deformations of relative Rota-Baxter operators on
Leibniz Triple Systems* (`arXiv:2210.04589v1`):

- Full deformed bracket `{x, y, z}_N` for an arbitrary Nijenhuis operator `N`
  (`deformedTripleOfNijenhuis`), `map_deformedTripleOfNijenhuis`, `deformedLTSOfNijenhuis`, and
  `deformedLTSOfNijenhuisHom`.
- Square-zero specialization (`deformedTripleOfSqZero`,
  `deformedTripleOfSqZero_eq_of_comp_eq_zero`, `deformedLTSOfSqZero`).
- Induced Leibniz triple system `inducedLTS` and homomorphism `inducedHom` (Lemma 4.1), and
  induced representation `inducedRep` `(r_T, m_T, l_T)` of `(V, {·, ·, ·}_T)` on `L`
  (Theorem 4.2).

## Main declarations

- `Papers.arxiv_2210_04589.deformedTripleOfNijenhuis`,
  `Papers.arxiv_2210_04589.map_deformedTripleOfNijenhuis`,
  `Papers.arxiv_2210_04589.deformedLTSOfNijenhuis`,
  `Papers.arxiv_2210_04589.deformedLTSOfNijenhuisHom`.
- `Papers.arxiv_2210_04589.deformedTripleOfSqZero`,
  `Papers.arxiv_2210_04589.deformedTripleOfSqZero_eq_of_comp_eq_zero`,
  `Papers.arxiv_2210_04589.deformedLTSOfSqZero`.
- `Papers.arxiv_2210_04589.inducedTriple`, `Papers.arxiv_2210_04589.inducedL`,
  `Papers.arxiv_2210_04589.inducedM`, `Papers.arxiv_2210_04589.inducedR`,
  `Papers.arxiv_2210_04589.inducedLTS`, `Papers.arxiv_2210_04589.inducedHom`,
  `Papers.arxiv_2210_04589.inducedRep`.

## Source correspondence

- `main.tex`, Section 4, Eq. (4.2) (lines 494–500):
  `deformedTripleOfNijenhuis`, `map_deformedTripleOfNijenhuis`, `deformedLTSOfNijenhuis`,
  `deformedLTSOfNijenhuisHom`.
- Section 4, Lemma 4.1 (lines 434–482): `inducedTriple`, `inducedLTS`,
  `inducedHom`.
- Section 4, Theorem 4.2 (lines 484–519): `deformedTripleOfSqZero`, `deformedLTSOfSqZero`,
  `inducedL`, `inducedM`, `inducedR`, `deformedTriple_liftSemidirect_fst`,
  `deformedTriple_liftSemidirect_snd`, `inducedRep`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple LeibnizTriple.Algebra

/-! ### Full Nijenhuis deformation of a Leibniz triple system -/

section NijenhuisDeformation

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The deformed trilinear bracket `{x, y, z}_N` induced by a linear operator `N : L →ₗ[R] L`:
`{x, y, z}_N = {N x, N y, z} + {N x, y, N z} + {x, N y, N z} - N ({N x, y, z} + {x, N y, z} +
{x, y, N z}) + N² {x, y, z}`. -/
def deformedTripleOfNijenhuis (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L) :
    L →ₗ[R] L →ₗ[R] L →ₗ[R] L where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            𝒯.triple (N x) (N y) z + 𝒯.triple (N x) y (N z) + 𝒯.triple x (N y) (N z) -
              N (𝒯.triple (N x) y z + 𝒯.triple x (N y) z + 𝒯.triple x y (N z)) +
              N (N (𝒯.triple x y z))
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub]

/-- Definitional unfolding of `deformedTripleOfNijenhuis`. -/
theorem deformedTripleOfNijenhuis_def (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L) :
    (fun x y z ↦ deformedTripleOfNijenhuis 𝒯 N x y z) = fun x y z ↦
      𝒯.triple (N x) (N y) z + 𝒯.triple (N x) y (N z) + 𝒯.triple x (N y) (N z) -
        N (𝒯.triple (N x) y z + 𝒯.triple x (N y) z + 𝒯.triple x y (N z)) +
        N (N (𝒯.triple x y z)) := by rfl

@[simp]
theorem deformedTripleOfNijenhuis_apply (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L)
    (x y z : L) :
    deformedTripleOfNijenhuis 𝒯 N x y z =
      𝒯.triple (N x) (N y) z + 𝒯.triple (N x) y (N z) + 𝒯.triple x (N y) (N z) -
        N (𝒯.triple (N x) y z + 𝒯.triple x (N y) z + 𝒯.triple x y (N z)) +
        N (N (𝒯.triple x y z)) := by rfl

/-- Applying a Nijenhuis operator `N` to `{x, y, z}_N` yields `{N x, N y, N z}`. -/
theorem map_deformedTripleOfNijenhuis (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) (x y z : L) :
    N (deformedTripleOfNijenhuis 𝒯 N x y z) = 𝒯.triple (N x) (N y) (N z) := by
  simp only [deformedTripleOfNijenhuis_apply, map_add, map_sub]
  rw [(isNijenhuis_iff 𝒯 N).mp hN x y z]
  abel

private def nijFR (𝒯 : LeibnizTriple.Algebra R L) (a b c d e : L) : L :=
  𝒯.triple a b (𝒯.triple c d e)

private def nijFM (𝒯 : LeibnizTriple.Algebra R L) (a b c d e : L) : L :=
  𝒯.triple a (𝒯.triple b c d) e

private def nijFL (𝒯 : LeibnizTriple.Algebra R L) (a b c d e : L) : L :=
  𝒯.triple (𝒯.triple a b c) d e

private def nijSum4 (N : L →ₗ[R] L) (F : L → L → L → L → L → L) (a b c d e : L) : L :=
  F a (N b) (N c) (N d) (N e) + F (N a) b (N c) (N d) (N e) +
    F (N a) (N b) c (N d) (N e) + F (N a) (N b) (N c) d (N e) + F (N a) (N b) (N c) (N d) e

private def nijSum3 (N : L →ₗ[R] L) (F : L → L → L → L → L → L) (a b c d e : L) : L :=
  F (N a) (N b) (N c) d e + F (N a) (N b) c (N d) e + F (N a) (N b) c d (N e) +
    F (N a) b (N c) (N d) e + F (N a) b (N c) d (N e) + F (N a) b c (N d) (N e) +
    F a (N b) (N c) (N d) e + F a (N b) (N c) d (N e) + F a (N b) c (N d) (N e) +
    F a b (N c) (N d) (N e)

private def nijSum2 (N : L →ₗ[R] L) (F : L → L → L → L → L → L) (a b c d e : L) : L :=
  F (N a) (N b) c d e + F (N a) b (N c) d e + F (N a) b c (N d) e +
    F (N a) b c d (N e) + F a (N b) (N c) d e + F a (N b) c (N d) e +
    F a (N b) c d (N e) + F a b (N c) (N d) e + F a b (N c) d (N e) + F a b c (N d) (N e)

private def nijSum1 (N : L →ₗ[R] L) (F : L → L → L → L → L → L) (a b c d e : L) : L :=
  F (N a) b c d e + F a (N b) c d e + F a b (N c) d e + F a b c (N d) e + F a b c d (N e)

private def nijAltSum (N : L →ₗ[R] L) (F : L → L → L → L → L → L) (a b c d e : L) : L :=
  nijSum4 N F a b c d e - N (nijSum3 N F a b c d e) + N (N (nijSum2 N F a b c d e)) -
    N (N (N (nijSum1 N F a b c d e))) + N (N (N (N (F a b c d e))))

private theorem nij_nest_core (N : L →ₗ[R] L) (L_op M_op : L → L) (U₀ U₁ U₂ U₃ : L)
    (hsub : ∀ x y : L, L_op (x - y) = L_op x - L_op y)
    (hN : ∀ z : L, L_op (N z) = N (L_op z)) :
    L_op (U₂ - N (U₁ - N U₀)) + M_op U₃ =
      M_op U₃ + L_op U₂ - N (L_op U₁) + N (N (L_op U₀)) := by
  rw [hsub, hN, hsub, hN, map_sub]
  abel

private theorem deformedTriple_nest_right (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) (a b c d e : L) :
    deformedTripleOfNijenhuis 𝒯 N a b (deformedTripleOfNijenhuis 𝒯 N c d e) =
      nijAltSum N (nijFR 𝒯) a b c d e := by
  let U₀ := 𝒯.triple c d e
  let U₁ := 𝒯.triple (N c) d e + 𝒯.triple c (N d) e + 𝒯.triple c d (N e)
  let U₂ := 𝒯.triple (N c) (N d) e + 𝒯.triple (N c) d (N e) + 𝒯.triple c (N d) (N e)
  let L_op : L → L := fun z ↦ 𝒯.triple (N a) (N b) z -
    N (𝒯.triple (N a) b z + 𝒯.triple a (N b) z) + N (N (𝒯.triple a b z))
  let M_op : L → L := fun y ↦ 𝒯.triple (N a) b y + 𝒯.triple a (N b) y - N (𝒯.triple a b y)
  have hP : deformedTripleOfNijenhuis 𝒯 N a b (deformedTripleOfNijenhuis 𝒯 N c d e) =
      L_op (U₂ - N (U₁ - N U₀)) + M_op (𝒯.triple (N c) (N d) (N e)) := by
    rw [← map_deformedTripleOfNijenhuis 𝒯 hN c d e]
    simp only [deformedTripleOfNijenhuis_apply, L_op, M_op, U₂, U₁, U₀, map_add, map_sub]
    abel
  rw [hP, nij_nest_core N L_op M_op U₀ U₁ U₂ _
    (fun x y ↦ by simp only [L_op, map_sub, map_add]; abel)
    (fun z ↦ by
      have h := (isNijenhuis_iff 𝒯 N).mp hN a b z
      simp only [L_op, map_add, map_sub]; rw [h]; abel)]
  simp only [L_op, M_op, U₂, U₁, U₀, nijAltSum, nijSum4, nijSum3, nijSum2, nijSum1, nijFR,
    map_add, map_sub]
  abel

private theorem deformedTriple_nest_mid (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) (a b c d e : L) :
    deformedTripleOfNijenhuis 𝒯 N a (deformedTripleOfNijenhuis 𝒯 N b c d) e =
      nijAltSum N (nijFM 𝒯) a b c d e := by
  let U₀ := 𝒯.triple b c d
  let U₁ := 𝒯.triple (N b) c d + 𝒯.triple b (N c) d + 𝒯.triple b c (N d)
  let U₂ := 𝒯.triple (N b) (N c) d + 𝒯.triple (N b) c (N d) + 𝒯.triple b (N c) (N d)
  let L_op : L → L := fun z ↦ 𝒯.triple (N a) z (N e) -
    N (𝒯.triple (N a) z e + 𝒯.triple a z (N e)) + N (N (𝒯.triple a z e))
  let M_op : L → L := fun y ↦ 𝒯.triple (N a) y e + 𝒯.triple a y (N e) - N (𝒯.triple a y e)
  have hP : deformedTripleOfNijenhuis 𝒯 N a (deformedTripleOfNijenhuis 𝒯 N b c d) e =
      L_op (U₂ - N (U₁ - N U₀)) + M_op (𝒯.triple (N b) (N c) (N d)) := by
    rw [deformedTripleOfNijenhuis_apply 𝒯 N a _ e, map_deformedTripleOfNijenhuis 𝒯 hN b c d,
      deformedTripleOfNijenhuis_apply 𝒯 N b c d]
    simp only [L_op, M_op, U₂, U₁, U₀, map_add, map_sub]
    abel
  rw [hP, nij_nest_core N L_op M_op U₀ U₁ U₂ _
    (fun x y ↦ by simp only [L_op, map_sub, map_add, LinearMap.sub_apply]; abel)
    (fun z ↦ by
      have h := (isNijenhuis_iff 𝒯 N).mp hN a z e
      simp only [L_op, map_add, map_sub]; rw [h]; abel)]
  simp only [L_op, M_op, U₂, U₁, U₀, nijAltSum, nijSum4, nijSum3, nijSum2, nijSum1, nijFM,
    map_add, map_sub, LinearMap.add_apply]
  abel

private theorem deformedTriple_nest_left (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) (a b c d e : L) :
    deformedTripleOfNijenhuis 𝒯 N (deformedTripleOfNijenhuis 𝒯 N a b c) d e =
      nijAltSum N (nijFL 𝒯) a b c d e := by
  let U₀ := 𝒯.triple a b c
  let U₁ := 𝒯.triple (N a) b c + 𝒯.triple a (N b) c + 𝒯.triple a b (N c)
  let U₂ := 𝒯.triple (N a) (N b) c + 𝒯.triple (N a) b (N c) + 𝒯.triple a (N b) (N c)
  let L_op : L → L := fun z ↦ 𝒯.triple z (N d) (N e) -
    N (𝒯.triple z (N d) e + 𝒯.triple z d (N e)) + N (N (𝒯.triple z d e))
  let M_op : L → L := fun y ↦ 𝒯.triple y (N d) e + 𝒯.triple y d (N e) - N (𝒯.triple y d e)
  have hP : deformedTripleOfNijenhuis 𝒯 N (deformedTripleOfNijenhuis 𝒯 N a b c) d e =
      L_op (U₂ - N (U₁ - N U₀)) + M_op (𝒯.triple (N a) (N b) (N c)) := by
    rw [deformedTripleOfNijenhuis_apply 𝒯 N _ d e, map_deformedTripleOfNijenhuis 𝒯 hN a b c,
      deformedTripleOfNijenhuis_apply 𝒯 N a b c]
    simp only [L_op, M_op, U₂, U₁, U₀, map_add, map_sub]
    abel
  rw [hP, nij_nest_core N L_op M_op U₀ U₁ U₂ _
    (fun x y ↦ by simp only [L_op, map_sub, map_add, LinearMap.sub_apply]; abel)
    (fun z ↦ by
      have h := (isNijenhuis_iff 𝒯 N).mp hN z d e
      simp only [L_op, map_add, map_sub]; rw [h]; abel)]
  simp only [L_op, M_op, U₂, U₁, U₀, nijAltSum, nijSum4, nijSum3, nijSum2, nijSum1, nijFL,
    map_add, map_sub, LinearMap.add_apply]
  abel

private theorem nijAltSum_right (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L)
    (a b c d e : L) :
    nijAltSum N (nijFR 𝒯) a b c d e = nijAltSum N (nijFL 𝒯) a b c d e -
      nijAltSum N (nijFL 𝒯) a b d c e - nijAltSum N (nijFL 𝒯) a b e c d +
      nijAltSum N (nijFL 𝒯) a b e d c := by
  simp only [nijAltSum, nijSum4, nijSum3, nijSum2, nijSum1, nijFR, nijFL]
  rw [𝒯.triple_right a (N b) (N c) (N d) (N e), 𝒯.triple_right (N a) b (N c) (N d) (N e),
    𝒯.triple_right (N a) (N b) c (N d) (N e), 𝒯.triple_right (N a) (N b) (N c) d (N e),
    𝒯.triple_right (N a) (N b) (N c) (N d) e,
    𝒯.triple_right (N a) (N b) (N c) d e, 𝒯.triple_right (N a) (N b) c (N d) e,
    𝒯.triple_right (N a) (N b) c d (N e), 𝒯.triple_right (N a) b (N c) (N d) e,
    𝒯.triple_right (N a) b (N c) d (N e), 𝒯.triple_right (N a) b c (N d) (N e),
    𝒯.triple_right a (N b) (N c) (N d) e, 𝒯.triple_right a (N b) (N c) d (N e),
    𝒯.triple_right a (N b) c (N d) (N e), 𝒯.triple_right a b (N c) (N d) (N e),
    𝒯.triple_right (N a) (N b) c d e, 𝒯.triple_right (N a) b (N c) d e,
    𝒯.triple_right (N a) b c (N d) e, 𝒯.triple_right (N a) b c d (N e),
    𝒯.triple_right a (N b) (N c) d e, 𝒯.triple_right a (N b) c (N d) e,
    𝒯.triple_right a (N b) c d (N e), 𝒯.triple_right a b (N c) (N d) e,
    𝒯.triple_right a b (N c) d (N e), 𝒯.triple_right a b c (N d) (N e),
    𝒯.triple_right (N a) b c d e, 𝒯.triple_right a (N b) c d e,
    𝒯.triple_right a b (N c) d e, 𝒯.triple_right a b c (N d) e,
    𝒯.triple_right a b c d (N e), 𝒯.triple_right a b c d e]
  simp only [map_add, map_sub]
  abel

private theorem nijAltSum_mid (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L)
    (a b c d e : L) :
    nijAltSum N (nijFM 𝒯) a b c d e = nijAltSum N (nijFL 𝒯) a b c d e -
      nijAltSum N (nijFL 𝒯) a c b d e - nijAltSum N (nijFL 𝒯) a d b c e +
      nijAltSum N (nijFL 𝒯) a d c b e := by
  simp only [nijAltSum, nijSum4, nijSum3, nijSum2, nijSum1, nijFM, nijFL]
  rw [𝒯.triple_mid a (N b) (N c) (N d) (N e), 𝒯.triple_mid (N a) b (N c) (N d) (N e),
    𝒯.triple_mid (N a) (N b) c (N d) (N e), 𝒯.triple_mid (N a) (N b) (N c) d (N e),
    𝒯.triple_mid (N a) (N b) (N c) (N d) e,
    𝒯.triple_mid (N a) (N b) (N c) d e, 𝒯.triple_mid (N a) (N b) c (N d) e,
    𝒯.triple_mid (N a) (N b) c d (N e), 𝒯.triple_mid (N a) b (N c) (N d) e,
    𝒯.triple_mid (N a) b (N c) d (N e), 𝒯.triple_mid (N a) b c (N d) (N e),
    𝒯.triple_mid a (N b) (N c) (N d) e, 𝒯.triple_mid a (N b) (N c) d (N e),
    𝒯.triple_mid a (N b) c (N d) (N e), 𝒯.triple_mid a b (N c) (N d) (N e),
    𝒯.triple_mid (N a) (N b) c d e, 𝒯.triple_mid (N a) b (N c) d e,
    𝒯.triple_mid (N a) b c (N d) e, 𝒯.triple_mid (N a) b c d (N e),
    𝒯.triple_mid a (N b) (N c) d e, 𝒯.triple_mid a (N b) c (N d) e,
    𝒯.triple_mid a (N b) c d (N e), 𝒯.triple_mid a b (N c) (N d) e,
    𝒯.triple_mid a b (N c) d (N e), 𝒯.triple_mid a b c (N d) (N e),
    𝒯.triple_mid (N a) b c d e, 𝒯.triple_mid a (N b) c d e,
    𝒯.triple_mid a b (N c) d e, 𝒯.triple_mid a b c (N d) e,
    𝒯.triple_mid a b c d (N e), 𝒯.triple_mid a b c d e]
  simp only [map_add, map_sub]
  abel

/-- Deformed Leibniz triple system on `L` induced by an arbitrary Nijenhuis operator `N`. -/
def deformedLTSOfNijenhuis (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) : LeibnizTriple.Algebra R L where
  triple := deformedTripleOfNijenhuis 𝒯 N
  triple_right a b c d e := by
    rw [deformedTriple_nest_right 𝒯 hN a b c d e,
      deformedTriple_nest_left 𝒯 hN a b c d e, deformedTriple_nest_left 𝒯 hN a b d c e,
      deformedTriple_nest_left 𝒯 hN a b e c d, deformedTriple_nest_left 𝒯 hN a b e d c,
      nijAltSum_right]
  triple_mid a b c d e := by
    rw [deformedTriple_nest_mid 𝒯 hN a b c d e,
      deformedTriple_nest_left 𝒯 hN a b c d e, deformedTriple_nest_left 𝒯 hN a c b d e,
      deformedTriple_nest_left 𝒯 hN a d b c e, deformedTriple_nest_left 𝒯 hN a d c b e,
      nijAltSum_mid]

@[simp]
theorem deformedLTSOfNijenhuis_triple (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) (x y z : L) :
    (deformedLTSOfNijenhuis 𝒯 hN).triple x y z = deformedTripleOfNijenhuis 𝒯 N x y z := by rfl

/-- A Nijenhuis operator `N` is a homomorphism from `(L, {·, ·, ·}_N)` to `(L, {·, ·, ·})`. -/
def deformedLTSOfNijenhuisHom (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) : LeibnizTriple.Hom (deformedLTSOfNijenhuis 𝒯 hN) 𝒯 where
  toLinearMap := N
  map_triple' x y z := map_deformedTripleOfNijenhuis 𝒯 hN x y z

@[simp]
theorem deformedLTSOfNijenhuisHom_apply (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hN : IsNijenhuis 𝒯 N) (x : L) :
    deformedLTSOfNijenhuisHom 𝒯 hN x = N x := by rfl

end NijenhuisDeformation

/-! ### Square-zero specialization -/

section SqZeroDeformation

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- Deformed trilinear bracket `{x, y, z}_N` for a square-zero operator `N : L →ₗ[R] L`
(where the `N²` term vanishes):
`{x, y, z}_N = {N x, N y, z} + {N x, y, N z} + {x, N y, N z} - N ({N x, y, z} + {x, N y, z} +
{x, y, N z})`. -/
def deformedTripleOfSqZero (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L) :
    L →ₗ[R] L →ₗ[R] L →ₗ[R] L where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            𝒯.triple (N x) (N y) z + 𝒯.triple (N x) y (N z) + 𝒯.triple x (N y) (N z) -
              N (𝒯.triple (N x) y z + 𝒯.triple x (N y) z + 𝒯.triple x y (N z))
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub]

/-- Definitional unfolding of `deformedTripleOfSqZero`. -/
theorem deformedTripleOfSqZero_def (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L) :
    (fun x y z ↦ deformedTripleOfSqZero 𝒯 N x y z) = fun x y z ↦
      𝒯.triple (N x) (N y) z + 𝒯.triple (N x) y (N z) + 𝒯.triple x (N y) (N z) -
        N (𝒯.triple (N x) y z + 𝒯.triple x (N y) z + 𝒯.triple x y (N z)) := by rfl

@[simp]
theorem deformedTripleOfSqZero_apply (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L)
    (x y z : L) :
    deformedTripleOfSqZero 𝒯 N x y z =
      𝒯.triple (N x) (N y) z + 𝒯.triple (N x) y (N z) + 𝒯.triple x (N y) (N z) -
        N (𝒯.triple (N x) y z + 𝒯.triple x (N y) z + 𝒯.triple x y (N z)) := by rfl

/-- When `N ∘ N = 0`, the square-zero deformed bracket coincides with the full Nijenhuis deformed
bracket. -/
theorem deformedTripleOfSqZero_eq_of_comp_eq_zero (𝒯 : LeibnizTriple.Algebra R L)
    {N : L →ₗ[R] L} (hsq : N.comp N = 0) :
    deformedTripleOfSqZero 𝒯 N = deformedTripleOfNijenhuis 𝒯 N := by
  have hNN : ∀ a : L, N (N a) = 0 := fun a ↦ DFunLike.congr_fun hsq a
  ext x y z
  simp only [deformedTripleOfSqZero_apply, deformedTripleOfNijenhuis_apply, hNN, add_zero]

/-- Deformed Leibniz triple system on `L` induced by a square-zero Rota–Baxter operator `N`. -/
def deformedLTSOfSqZero (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hsq : N.comp N = 0) (hRB : IsRotaBaxter 𝒯 N) : LeibnizTriple.Algebra R L where
  triple := deformedTripleOfSqZero 𝒯 N
  triple_right a b c d e := by
    have hN : IsNijenhuis 𝒯 N := (isNijenhuis_iff_isRotaBaxter_of_comp_eq_zero 𝒯 hsq).mpr hRB
    rw [deformedTripleOfSqZero_eq_of_comp_eq_zero 𝒯 hsq]
    simpa only [deformedLTSOfNijenhuis_triple] using
      (deformedLTSOfNijenhuis 𝒯 hN).triple_right a b c d e
  triple_mid a b c d e := by
    have hN : IsNijenhuis 𝒯 N := (isNijenhuis_iff_isRotaBaxter_of_comp_eq_zero 𝒯 hsq).mpr hRB
    rw [deformedTripleOfSqZero_eq_of_comp_eq_zero 𝒯 hsq]
    simpa only [deformedLTSOfNijenhuis_triple] using
      (deformedLTSOfNijenhuis 𝒯 hN).triple_mid a b c d e

@[simp]
theorem deformedLTSOfSqZero_triple (𝒯 : LeibnizTriple.Algebra R L) {N : L →ₗ[R] L}
    (hsq : N.comp N = 0) (hRB : IsRotaBaxter 𝒯 N) (x y z : L) :
    (deformedLTSOfSqZero 𝒯 hsq hRB).triple x y z = deformedTripleOfSqZero 𝒯 N x y z := by rfl

end SqZeroDeformation

/-! ### Induced Leibniz triple system and representation -/

section InducedStructure

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- The trilinear bracket `{u, v, w}_S = l(S u, S v) w + m(S u, S w) v + r(S v, S w) u` on `V`
defined for any linear map `S : V →ₗ[R] L`. -/
def inducedTriple {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ρ.l (S u) (S v) w + ρ.m (S u) (S w) v + ρ.r (S v) (S w) u
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add]

/-- Definitional unfolding of `inducedTriple`. -/
theorem inducedTriple_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    (fun u v w ↦ inducedTriple ρ S u v w) = fun u v w ↦
      ρ.l (S u) (S v) w + ρ.m (S u) (S w) v + ρ.r (S v) (S w) u := by rfl

@[simp]
theorem inducedTriple_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L)
    (u v w : V) :
    inducedTriple ρ S u v w = ρ.l (S u) (S v) w + ρ.m (S u) (S w) v + ρ.r (S v) (S w) u := by rfl

/-- Left induced map `l_S(u, v) x = {S u, S v, x} - S (r(S v, x) u + m(S u, x) v)`. -/
def inducedL {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    V →ₗ[R] V →ₗ[R] (L →ₗ[R] L) where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun x ↦ 𝒯.triple (S u) (S v) x - S (ρ.r (S v) x u + ρ.m (S u) x v)
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub]

/-- Definitional unfolding of `inducedL`. -/
theorem inducedL_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    (fun u v x ↦ inducedL ρ S u v x) = fun u v x ↦
      𝒯.triple (S u) (S v) x - S (ρ.r (S v) x u + ρ.m (S u) x v) := by rfl

@[simp]
theorem inducedL_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L)
    (u v : V) (x : L) :
    inducedL ρ S u v x = 𝒯.triple (S u) (S v) x - S (ρ.r (S v) x u + ρ.m (S u) x v) := by rfl

/-- Middle induced map `m_S(u, v) x = {S u, x, S v} - S (l(S u, x) v + r(x, S v) u)`. -/
def inducedM {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    V →ₗ[R] V →ₗ[R] (L →ₗ[R] L) where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun x ↦ 𝒯.triple (S u) x (S v) - S (ρ.l (S u) x v + ρ.r x (S v) u)
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub]

/-- Definitional unfolding of `inducedM`. -/
theorem inducedM_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    (fun u v x ↦ inducedM ρ S u v x) = fun u v x ↦
      𝒯.triple (S u) x (S v) - S (ρ.l (S u) x v + ρ.r x (S v) u) := by rfl

@[simp]
theorem inducedM_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L)
    (u v : V) (x : L) :
    inducedM ρ S u v x = 𝒯.triple (S u) x (S v) - S (ρ.l (S u) x v + ρ.r x (S v) u) := by rfl

/-- Right induced map `r_S(u, v) x = {x, S u, S v} - S (l(x, S u) v + m(x, S v) u)`. -/
def inducedR {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    V →ₗ[R] V →ₗ[R] (L →ₗ[R] L) where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun x ↦ 𝒯.triple x (S u) (S v) - S (ρ.l x (S u) v + ρ.m x (S v) u)
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub]

/-- Definitional unfolding of `inducedR`. -/
theorem inducedR_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    (fun u v x ↦ inducedR ρ S u v x) = fun u v x ↦
      𝒯.triple x (S u) (S v) - S (ρ.l x (S u) v + ρ.m x (S v) u) := by rfl

@[simp]
theorem inducedR_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L)
    (u v : V) (x : L) :
    inducedR ρ S u v x = 𝒯.triple x (S u) (S v) - S (ρ.l x (S u) v + ρ.m x (S v) u) := by rfl

/-- First coordinate of the deformed semidirect bracket under `liftSemidirect S`. -/
theorem deformedTriple_liftSemidirect_fst {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (S : V →ₗ[R] L) (p q s : L × V) :
    (deformedTripleOfSqZero ρ.semidirect (liftSemidirect S) p q s).1 =
      inducedL ρ S p.2 q.2 s.1 + inducedM ρ S p.2 s.2 q.1 + inducedR ρ S q.2 s.2 p.1 := by
  simp only [deformedTripleOfSqZero_apply, liftSemidirect_apply, Prod.fst_sub, Prod.fst_add,
    Rep.semidirect_triple_fst, Rep.semidirect_triple_snd, map_zero, zero_add, add_zero,
    inducedL_apply, inducedM_apply, inducedR_apply, map_add]
  abel

/-- Second coordinate of the deformed semidirect bracket under `liftSemidirect S`. -/
theorem deformedTriple_liftSemidirect_snd {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (S : V →ₗ[R] L) (p q s : L × V) :
    (deformedTripleOfSqZero ρ.semidirect (liftSemidirect S) p q s).2 =
      inducedTriple ρ S p.2 q.2 s.2 := by
  simp only [deformedTripleOfSqZero_apply, liftSemidirect_apply, Prod.snd_sub, Prod.snd_add,
    Rep.semidirect_triple_snd, map_zero, zero_add, add_zero, sub_zero, inducedTriple_apply]

private def semidirectDeformedLTS {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : LeibnizTriple.Algebra R (L × V) :=
  deformedLTSOfSqZero ρ.semidirect (liftSemidirect_comp_self T)
    ((isRotaBaxter_liftSemidirect_iff ρ T).mpr hT)

private theorem semidirectDeformedLTS_triple {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (p q s : L × V) :
    (semidirectDeformedLTS ρ hT).triple p q s =
      deformedTripleOfSqZero ρ.semidirect (liftSemidirect T) p q s := by rfl

/-- For any relative Rota–Baxter operator `T` on `𝒯` with respect to `ρ`, the bracket
`{u, v, w}_T = l(T u, T v) w + m(T u, T w) v + r(T v, T w) u` endows `V` with a Leibniz triple
system structure. -/
def inducedLTS {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : LeibnizTriple.Algebra R V :=
  have hsub : ∀ p q s : L × V,
      ((semidirectDeformedLTS ρ hT).triple p q s).2 = inducedTriple ρ T p.2 q.2 s.2 :=
    fun p q s ↦ by
      rw [semidirectDeformedLTS_triple]
      exact deformedTriple_liftSemidirect_snd ρ T p q s
  { triple := inducedTriple ρ T
    triple_right := fun a b c d e ↦ by
      have h := congrArg Prod.snd
        ((semidirectDeformedLTS ρ hT).triple_right (0, a) (0, b) (0, c) (0, d) (0, e))
      simpa only [Prod.snd_add, Prod.snd_sub, hsub] using h
    triple_mid := fun a b c d e ↦ by
      have h := congrArg Prod.snd
        ((semidirectDeformedLTS ρ hT).triple_mid (0, a) (0, b) (0, c) (0, d) (0, e))
      simpa only [Prod.snd_add, Prod.snd_sub, hsub] using h }

@[simp]
theorem inducedLTS_triple {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (u v w : V) :
    (inducedLTS ρ hT).triple u v w =
      ρ.l (T u) (T v) w + ρ.m (T u) (T w) v + ρ.r (T v) (T w) u := by rfl

/-- `T` is a homomorphism of Leibniz triple systems from `(V, {·, ·, ·}_T)` to
`(L, {·, ·, ·})`. -/
def inducedHom {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : LeibnizTriple.Hom (inducedLTS ρ hT) 𝒯 where
  toLinearMap := T
  map_triple' u v w := ((isRelRotaBaxter_iff ρ T).mp hT u v w).symm

@[simp]
theorem inducedHom_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (u : V) :
    inducedHom ρ hT u = T u := by rfl

private theorem inducedRep_swap {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (p q s : V × L) :
    semidirectTriple (inducedLTS ρ hT) (inducedL ρ T) (inducedM ρ T) (inducedR ρ T) p q s =
      Prod.swap ((semidirectDeformedLTS ρ hT).triple
        (Prod.swap p) (Prod.swap q) (Prod.swap s)) := by
  apply Prod.ext
  · rw [semidirectTriple_fst, inducedLTS_triple, ← inducedTriple_apply, Prod.fst_swap,
      semidirectDeformedLTS_triple, deformedTriple_liftSemidirect_snd]
    simp only [Prod.snd_swap]
  · rw [semidirectTriple_snd, Prod.snd_swap, semidirectDeformedLTS_triple,
      deformedTriple_liftSemidirect_fst]
    simp only [Prod.snd_swap, Prod.fst_swap]

private theorem inducedRep_right {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (a b c d e : V × L) :
    let S := semidirectTriple (inducedLTS ρ hT) (inducedL ρ T) (inducedM ρ T) (inducedR ρ T)
    S a b (S c d e) =
      S (S a b c) d e - S (S a b d) c e - S (S a b e) c d + S (S a b e) d c := by
  dsimp only
  simp only [inducedRep_swap ρ hT, Prod.swap_swap]
  have h := congrArg Prod.swap ((semidirectDeformedLTS ρ hT).triple_right
    (Prod.swap a) (Prod.swap b) (Prod.swap c) (Prod.swap d) (Prod.swap e))
  simpa only [Prod.swap_add, Prod.swap_sub] using h

private theorem inducedRep_mid {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (a b c d e : V × L) :
    let S := semidirectTriple (inducedLTS ρ hT) (inducedL ρ T) (inducedM ρ T) (inducedR ρ T)
    S a (S b c d) e =
      S (S a b c) d e - S (S a c b) d e - S (S a d b) c e + S (S a d c) b e := by
  dsimp only
  simp only [inducedRep_swap ρ hT, Prod.swap_swap]
  have h := congrArg Prod.swap ((semidirectDeformedLTS ρ hT).triple_mid
    (Prod.swap a) (Prod.swap b) (Prod.swap c) (Prod.swap d) (Prod.swap e))
  simpa only [Prod.swap_add, Prod.swap_sub] using h

/-- The induced representation `(l_T, m_T, r_T)` of `(V, {·, ·, ·}_T)` on `L`. -/
def inducedRep {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : (inducedLTS ρ hT).Rep L :=
  Rep.ofSemidirect (𝒯 := inducedLTS ρ hT) (inducedL ρ T) (inducedM ρ T) (inducedR ρ T)
    (inducedRep_right ρ hT) (inducedRep_mid ρ hT)

@[simp]
theorem inducedRep_l {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (u v : V) (x : L) :
    (inducedRep ρ hT).l u v x =
      𝒯.triple (T u) (T v) x - T (ρ.r (T v) x u + ρ.m (T u) x v) := by
  change (Rep.ofSemidirect (𝒯 := inducedLTS ρ hT) (inducedL ρ T) (inducedM ρ T) (inducedR ρ T)
    (inducedRep_right ρ hT) (inducedRep_mid ρ hT)).l u v x = _
  rw [Rep.ofSemidirect_l, inducedL_apply]

@[simp]
theorem inducedRep_m {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (u v : V) (x : L) :
    (inducedRep ρ hT).m u v x =
      𝒯.triple (T u) x (T v) - T (ρ.l (T u) x v + ρ.r x (T v) u) := by
  change (Rep.ofSemidirect (𝒯 := inducedLTS ρ hT) (inducedL ρ T) (inducedM ρ T) (inducedR ρ T)
    (inducedRep_right ρ hT) (inducedRep_mid ρ hT)).m u v x = _
  rw [Rep.ofSemidirect_m, inducedM_apply]

@[simp]
theorem inducedRep_r {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (u v : V) (x : L) :
    (inducedRep ρ hT).r u v x =
      𝒯.triple x (T u) (T v) - T (ρ.l x (T u) v + ρ.m x (T v) u) := by
  change (Rep.ofSemidirect (𝒯 := inducedLTS ρ hT) (inducedL ρ T) (inducedM ρ T) (inducedR ρ T)
    (inducedRep_right ρ hT) (inducedRep_mid ρ hT)).r u v x = _
  rw [Rep.ofSemidirect_r, inducedR_apply]

end InducedStructure

attribute [nolint defsWithUnderscore]
  deformedLTSOfNijenhuis deformedLTSOfNijenhuisHom deformedLTSOfSqZero
  deformedTripleOfNijenhuis deformedTripleOfSqZero inducedHom inducedL
  inducedLTS inducedM inducedR inducedRep inducedTriple

end Papers.arxiv_2210_04589
