module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.OrthogonalCharTwo.PermModel
public import Papers.arxiv_2203_10801.Symplectic

import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Maximal Symmetric Subgroup Bounds for $O_{2k}^+(2)$, $O_{2k+2}^-(2)$, and $O_{2m+1}(2)$

This module completes Section 4 of `arXiv:2203.10801` for orthogonal groups over $\mathbb{F}_2 =
\mathrm{ZMod}\ 2$:

1. **Odd-dimensional symplectic equivalence (`transpositionMulEquiv_orthOddF2_symplecticF2`,
   `symEmbedBound_orthOddF2`, `main.tex:93, 189`)**: in odd dimension `2 * m + 1`, the polar radical
   `ker (stdOddZMod2 m).polarBilin` is spanned by `e_0` (`Q(e_0) = 1`, whose orthogonal transvection
   is `1`), while the non-radical anisotropic vectors yield a `TranspositionMulEquiv`
   `(O_{2m+1}(2), orthOddTransvectionSetF2 m) ≃ (Sp_{2m}(2), symplecticTransvectionSet _)`, proving
   $\varphi(O_{2m+1}(2)) = 2m + 2$ for `m ≥ 2` and `3` for `m = 1`.
2. **Upper-bound and chain-rigidity theorems**:
   `no_orthF2Chain_finrank_add_two` (from Lemma 3), `no_orthF2Chain_four_dvd_add_one` (for `4 ∣ n`),
   and `equivalent_permEvenForm_of_orthF2Chain_finrank`.
3. **Propositions 6, 7, and 8** (`main.tex:190–239`):
   - `symEmbedBound_orthPlusF2` ($\varphi(O_{2k}^+(2))$ for `k ≥ 3`),
   - `symEmbedBound_orthMinusF2` ($\varphi(O_{2k+2}^-(2))$ for `k ≥ 1`),
   - `symEmbedBound_orthPlusF2_two` ($\varphi(O_2^+(2)) = 2$),
   - `symEmbedBound_orthPlusF2_four` ($\varphi(O_4^+(2)) = 3$),
   - `symEmbedBound_orthMinusF2_two` ($\varphi(O_2^-(2)) = 3$).

## Main declarations

- `Papers.arxiv_2203_10801.orthOddTransvectionSetF2`
- `Papers.arxiv_2203_10801.orthTransvectionF2_stdOddZMod2_rad_eq_one`
- `Papers.arxiv_2203_10801.transpositionMulEquiv_orthOddF2_symplecticF2`
- `Papers.arxiv_2203_10801.isThreeTranspositionGroup_orthOddF2`
- `Papers.arxiv_2203_10801.symEmbedBound_orthOddF2`
- `Papers.arxiv_2203_10801.symEmbedBound_orthOddF2_three`
- `Papers.arxiv_2203_10801.no_orthF2Chain_finrank_add_two`
- `Papers.arxiv_2203_10801.no_orthF2Chain_four_dvd_add_one`
- `Papers.arxiv_2203_10801.equivalent_permEvenForm_of_orthF2Chain_finrank`
- `Papers.arxiv_2203_10801.symEmbedBound_orthPlusF2`
- `Papers.arxiv_2203_10801.symEmbedBound_orthMinusF2`
- `Papers.arxiv_2203_10801.symEmbedBound_orthPlusF2_two`
- `Papers.arxiv_2203_10801.symEmbedBound_orthPlusF2_four`
- `Papers.arxiv_2203_10801.symEmbedBound_orthMinusF2_two`

## Source correspondence

- `main.tex`:
  - Odd-dimensional orthogonal isomorphism $O_{2m+1}(2) \simeq Sp_{2m}(2)$ (lines 93, 189):
    `transpositionMulEquiv_orthOddF2_symplecticF2`, `symEmbedBound_orthOddF2`,
    `symEmbedBound_orthOddF2_three`.
  - Proposition 6 (`O_{2k}^+(2)`, `k ≥ 3`, lines 190–220): `symEmbedBound_orthPlusF2`.
  - Proposition 7 (`O_{2k+2}^-(2)`, `k ≥ 1`, lines 221–223): `symEmbedBound_orthMinusF2`.
  - Proposition 8 (`O_2^+(2), O_4^+(2), O_2^-(2)`, lines 236–238):
    `symEmbedBound_orthPlusF2_two`, `symEmbedBound_orthPlusF2_four`,
    `symEmbedBound_orthMinusF2_two`.

## Formalization Notes

- `main.tex:88–89` defines orthogonal transvections via non-singular vectors (`Q(v) = 1`), and
  `main.tex:93, 189` identifies $O_{2m+1}(2) \simeq Sp_{2m}(2)$. In odd dimension `2 * m + 1` over
  $\mathbb{F}_2$, the 1-dimensional polar radical $\ker B = \mathbb{F}_2 e_0$ consists of `0` and
  one non-singular vector $e_0$ (`Q(e_0) = 1`), whose orthogonal transvection $t_{e_0}(x) = x +
  B(e_0, x) e_0 = x$ is the identity (`orthTransvectionF2_stdOddZMod2_rad_eq_one`). Restricting to
  non-radical non-singular vectors (`v ∉ ker B`, equivalently `t_v ≠ 1`,
  `orthOddTransvectionSetF2`) yields the exact 3-transposition isomorphism
  `(O_{2m+1}(2), orthOddTransvectionSetF2 m) ≃ (Sp_{2m}(2), symplecticTransvectionSet _)`.
-/

@[expose] public section

open QuadraticMap TauCeti.QuadraticMap

namespace Papers.arxiv_2203_10801

section OddDimensionSymplecticEquiv

private lemma fact_prime_two_bounds : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_bounds

private lemma add_self_vec_zmod2' {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← two_smul (ZMod 2) v, h2, zero_smul]

private lemma zmod2_sq_eq_self (a : ZMod 2) : a ^ 2 = a := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

/-- Coordinate `0` (polar radical component) of a vector in `Fin (2 * m + 1) → ZMod 2`. -/
def headOdd (m : ℕ) (x : Fin (2 * m + 1) → ZMod 2) : ZMod 2 :=
  x ⟨0, by omega⟩

/-- The `2 * m` trailing coordinates of a vector in `Fin (2 * m + 1) → ZMod 2`. -/
def tailOdd (m : ℕ) (x : Fin (2 * m + 1) → ZMod 2) : Fin (2 * m) → ZMod 2 :=
  fun j ↦ x ⟨j.1 + 1, by omega⟩

/-- Reassemble a vector in `Fin (2 * m + 1) → ZMod 2` from its head scalar and trailing vector. -/
def mkOdd (m : ℕ) (a : ZMod 2) (w : Fin (2 * m) → ZMod 2) : Fin (2 * m + 1) → ZMod 2 :=
  fun i ↦ if hi : i.1 = 0 then a else w ⟨i.1 - 1, by omega⟩

@[simp] private lemma headOdd_mkOdd (m : ℕ) (a : ZMod 2) (w : Fin (2 * m) → ZMod 2) :
    headOdd m (mkOdd m a w) = a := by
  simp [headOdd, mkOdd]

@[simp] private lemma tailOdd_mkOdd (m : ℕ) (a : ZMod 2) (w : Fin (2 * m) → ZMod 2) :
    tailOdd m (mkOdd m a w) = w := by
  ext j; simp [tailOdd, mkOdd]

private lemma mkOdd_head_tail (m : ℕ) (x : Fin (2 * m + 1) → ZMod 2) :
    mkOdd m (headOdd m x) (tailOdd m x) = x := by
  ext i; dsimp [mkOdd, headOdd, tailOdd]
  split_ifs with hi
  · exact congrArg x (Fin.ext hi.symm)
  · exact congrArg x (Fin.ext (by dsimp; omega))

private lemma tailOdd_add (m : ℕ) (x y : Fin (2 * m + 1) → ZMod 2) :
    tailOdd m (x + y) = tailOdd m x + tailOdd m y := rfl

private lemma tailOdd_smul (m : ℕ) (c : ZMod 2) (x : Fin (2 * m + 1) → ZMod 2) :
    tailOdd m (c • x) = c • tailOdd m x := rfl

private lemma mkOdd_zero_add (m : ℕ) (u v : Fin (2 * m) → ZMod 2) :
    mkOdd m 0 (u + v) = mkOdd m 0 u + mkOdd m 0 v := by
  ext i; dsimp [mkOdd]; split_ifs <;> simp

private lemma mkOdd_zero_smul (m : ℕ) (c : ZMod 2) (u : Fin (2 * m) → ZMod 2) :
    mkOdd m 0 (c • u) = c • mkOdd m 0 u := by
  ext i; dsimp [mkOdd]; split_ifs <;> simp

private lemma mkOdd_decomp (m : ℕ) (x : Fin (2 * m + 1) → ZMod 2) :
    x = headOdd m x • mkOdd m 1 0 + mkOdd m 0 (tailOdd m x) := by
  ext i; dsimp [mkOdd, headOdd, tailOdd]; split_ifs with hi
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    simp [hi0]
  · simp [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = i from Fin.ext (by dsimp; omega)]

private lemma stdOddZMod2_eq_head_add_stdPlus (m : ℕ) (x : Fin (2 * m + 1) → ZMod 2) :
    QuadraticForm.stdOddZMod2 m x = headOdd m x + QuadraticForm.stdPlusZMod2 m (tailOdd m x) := by
  rw [QuadraticForm.stdOddZMod2_apply, QuadraticForm.stdPlusZMod2_apply, zmod2_sq_eq_self]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ ↦ ?_)
  dsimp [tailOdd]

private lemma polarBilin_stdPlusZMod2_eq_symplecticFormF2 (m : ℕ)
    (x y : Fin (2 * m) → ZMod 2) :
    (QuadraticForm.stdPlusZMod2 m).polarBilin x y = symplecticFormF2 m x y := by
  rw [polarBilin_apply_apply, QuadraticMap.polar, QuadraticForm.stdPlusZMod2_apply,
    QuadraticForm.stdPlusZMod2_apply, QuadraticForm.stdPlusZMod2_apply, symplecticFormF2_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hbij : (∑ i : Fin (2 * m), x i * y (symplecticPartner i)) =
      ∑ r : Fin m, (x ⟨2 * r.1, by omega⟩ * y ⟨2 * r.1 + 1, by omega⟩ +
        x ⟨2 * r.1 + 1, by omega⟩ * y ⟨2 * r.1, by omega⟩) := by
    let emb : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := fun s ↦ match s with
          | Sum.inl r => ⟨2 * r.1, by omega⟩
          | Sum.inr r => ⟨2 * r.1 + 1, by omega⟩
        invFun := fun i ↦ if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
          else Sum.inr ⟨i.1 / 2, by omega⟩
        left_inv := fun s ↦ by
          rcases s with r | r <;> dsimp <;> split_ifs with h
          · congr 1; ext; dsimp; omega
          · omega
          · omega
          · congr 1; ext; dsimp; omega
        right_inv := fun i ↦ by dsimp; split_ifs <;> (ext; dsimp; omega) }
    rw [← emb.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp0 : symplecticPartner (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1 + 1, by omega⟩ := by
      ext; simp [symplecticPartner_val]
    have hp1 : symplecticPartner (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1, by omega⟩ := by
      ext; simp [symplecticPartner_val]
    simp [emb, hp0, hp1]
  rw [hbij]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.add_apply]; ring

private lemma polarBilin_stdOddZMod2_eq (m : ℕ) (x y : Fin (2 * m + 1) → ZMod 2) :
    (QuadraticForm.stdOddZMod2 m).polarBilin x y =
      symplecticFormF2 m (tailOdd m x) (tailOdd m y) := by
  rw [polarBilin_apply_apply, QuadraticMap.polar, stdOddZMod2_eq_head_add_stdPlus,
    stdOddZMod2_eq_head_add_stdPlus, stdOddZMod2_eq_head_add_stdPlus,
    ← polarBilin_stdPlusZMod2_eq_symplecticFormF2, polarBilin_apply_apply, QuadraticMap.polar,
    tailOdd_add]
  dsimp [headOdd, tailOdd]; ring

/-- In odd dimension `2 * m + 1` over `ZMod 2`, the unique nonzero radical vector
`e_0 = Pi.single 0 1` satisfies `stdOddZMod2 m e_0 = 1`, yet its orthogonal transvection is `1`. -/
theorem orthTransvectionF2_stdOddZMod2_rad_eq_one (m : ℕ) :
    ∃ hv : QuadraticForm.stdOddZMod2 m (Pi.single ⟨0, by omega⟩ 1) = 1,
      orthTransvectionF2 (QuadraticForm.stdOddZMod2 m) (Pi.single ⟨0, by omega⟩ 1) hv = 1 := by
  have ht : tailOdd m (Pi.single ⟨0, by omega⟩ 1) = 0 := by
    ext j
    have hne : (⟨j.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨0, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    exact Pi.single_eq_of_ne (M := fun _ : Fin (2 * m + 1) ↦ ZMod 2) hne (1 : ZMod 2)
  have hv : QuadraticForm.stdOddZMod2 m (Pi.single ⟨0, by omega⟩ 1) = 1 := by
    rw [stdOddZMod2_eq_head_add_stdPlus, ht, map_zero, add_zero]
    simp [headOdd]
  refine ⟨hv, Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
  rw [orthTransvectionF2_apply, polarBilin_stdOddZMod2_eq, ht, map_zero, LinearMap.zero_apply,
    zero_smul, add_zero]
  rfl

/-- The set of genuine (order-`2`, non-identity) orthogonal transvections of
`QuadraticForm.stdOddZMod2 m`, equivalently transvections along non-radical anisotropic vectors. -/
def orthOddTransvectionSetF2 (m : ℕ) :
    Set (orthogonalGroup (QuadraticForm.stdOddZMod2 m)) :=
  {g ∈ orthTransvectionSetF2 (QuadraticForm.stdOddZMod2 m) | g ≠ 1}

/-- Membership characterization for `orthOddTransvectionSetF2`: `g` is an orthogonal transvection
along an anisotropic vector `v` outside `ker (stdOddZMod2 m).polarBilin`. -/
theorem mem_orthOddTransvectionSetF2_iff {m : ℕ}
    (g : orthogonalGroup (QuadraticForm.stdOddZMod2 m)) :
    g ∈ orthOddTransvectionSetF2 m ↔
      ∃ (v : Fin (2 * m + 1) → ZMod 2) (hv : QuadraticForm.stdOddZMod2 m v = 1),
        v ∉ (QuadraticForm.stdOddZMod2 m).polarBilin.ker ∧
          g = orthTransvectionF2 (QuadraticForm.stdOddZMod2 m) v hv := by
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hne1⟩
    refine ⟨v, hv, fun hker ↦ hne1 (Subtype.ext (LinearEquiv.ext fun x ↦ ?_)), rfl⟩
    rw [orthTransvectionF2_apply, LinearMap.congr_fun (LinearMap.mem_ker.mp hker) x,
      LinearMap.zero_apply, zero_smul, add_zero]; rfl
  · rintro ⟨v, hv, hnotker, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, fun h1 ↦ hnotker (LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦ ?_))⟩
    have hx := DFunLike.congr_fun (congrArg Subtype.val h1) x
    rw [orthTransvectionF2_apply] at hx
    change x + (QuadraticForm.stdOddZMod2 m).polarBilin v x • v = x at hx
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv; exact zero_ne_one hv
    exact (smul_eq_zero.mp (add_eq_left.mp hx)).resolve_right hv0

private lemma orth_odd_fix_rad {m : ℕ} (g : orthogonalGroup (QuadraticForm.stdOddZMod2 m)) :
    (g : (Fin (2 * m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m + 1) → ZMod 2)) (mkOdd m 1 0) =
      mkOdd m 1 0 := by
  let coeG := (g : (Fin (2 * m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m + 1) → ZMod 2))
  have htail : tailOdd m (coeG (mkOdd m 1 0)) = 0 := by
    refine (nondegenerate_symplecticFormF2 m).1 _ fun w ↦ ?_
    obtain ⟨y, hy⟩ : ∃ y, tailOdd m (coeG y) = w :=
      ⟨coeG.symm (mkOdd m 0 w), by simp⟩
    rw [← hy, ← polarBilin_stdOddZMod2_eq, orth_polar_eq, polarBilin_stdOddZMod2_eq,
      tailOdd_mkOdd, map_zero, LinearMap.zero_apply]
  have hQ : QuadraticForm.stdOddZMod2 m (coeG (mkOdd m 1 0)) = 1 :=
    (orth_quad_eq g (mkOdd m 1 0)).trans (by rw [stdOddZMod2_eq_head_add_stdPlus]; simp)
  rw [stdOddZMod2_eq_head_add_stdPlus, htail, map_zero, add_zero] at hQ
  rw [← mkOdd_head_tail m (coeG (mkOdd m 1 0)), hQ, htail]

private lemma tailOdd_orth_apply {m : ℕ} (g : orthogonalGroup (QuadraticForm.stdOddZMod2 m))
    (x : Fin (2 * m + 1) → ZMod 2) :
    tailOdd m ((g : (Fin (2 * m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m + 1) → ZMod 2)) x) =
      tailOdd m ((g : (Fin (2 * m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m + 1) → ZMod 2))
        (mkOdd m 0 (tailOdd m x))) := by
  conv_lhs => rw [mkOdd_decomp m x]
  rw [map_add, map_smul, orth_odd_fix_rad g, tailOdd_add, tailOdd_smul, tailOdd_mkOdd,
    smul_zero, zero_add]

/-- Linear equivalence on `Fin (2 * m) → ZMod 2` induced modulo the polar radical by
`g : orthogonalGroup (stdOddZMod2 m)`. -/
noncomputable def orthOddToSympLinearEquiv {m : ℕ}
    (g : orthogonalGroup (QuadraticForm.stdOddZMod2 m)) :
    (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) where
  toFun w := tailOdd m (g.1 (mkOdd m 0 w))
  invFun w := tailOdd m ((g⁻¹ : orthogonalGroup (QuadraticForm.stdOddZMod2 m)).1 (mkOdd m 0 w))
  map_add' u v := by rw [mkOdd_zero_add, map_add, tailOdd_add]
  map_smul' c u := by rw [mkOdd_zero_smul, map_smul, tailOdd_smul, RingHom.id_apply]
  left_inv w := by
    dsimp only
    have hinv : (g⁻¹ : orthogonalGroup (QuadraticForm.stdOddZMod2 m)).1 (g.1 (mkOdd m 0 w)) =
        mkOdd m 0 w :=
      congrArg (fun f : orthogonalGroup (QuadraticForm.stdOddZMod2 m) ↦ f.1 (mkOdd m 0 w))
        (inv_mul_cancel g)
    rw [← tailOdd_orth_apply g⁻¹, hinv, tailOdd_mkOdd]
  right_inv w := by
    dsimp only
    have hinv : g.1 ((g⁻¹ : orthogonalGroup (QuadraticForm.stdOddZMod2 m)).1 (mkOdd m 0 w)) =
        mkOdd m 0 w :=
      congrArg (fun f : orthogonalGroup (QuadraticForm.stdOddZMod2 m) ↦ f.1 (mkOdd m 0 w))
        (mul_inv_cancel g)
    rw [← tailOdd_orth_apply g, hinv, tailOdd_mkOdd]

lemma orthOddToSymp_mem {m : ℕ} (g : orthogonalGroup (QuadraticForm.stdOddZMod2 m)) :
    orthOddToSympLinearEquiv g ∈ (symplecticFormF2 m).isometryGroup := by
  rw [LinearMap.BilinForm.mem_isometryGroup_iff]
  intro u v
  change symplecticFormF2 m (tailOdd m (g.1 (mkOdd m 0 u)))
    (tailOdd m (g.1 (mkOdd m 0 v))) = symplecticFormF2 m u v
  rw [← polarBilin_stdOddZMod2_eq, orth_polar_eq, polarBilin_stdOddZMod2_eq,
    tailOdd_mkOdd, tailOdd_mkOdd]

/-- Action of `h : (symplecticFormF2 m).isometryGroup` lifted to `Fin (2 * m + 1) → ZMod 2`
preserving `QuadraticForm.stdOddZMod2 m`. -/
noncomputable def sympToOrthOddFun {m : ℕ}
    (h : (symplecticFormF2 m).isometryGroup) (x : Fin (2 * m + 1) → ZMod 2) :
    Fin (2 * m + 1) → ZMod 2 :=
  mkOdd m (headOdd m x + QuadraticForm.stdPlusZMod2 m (tailOdd m x) +
    QuadraticForm.stdPlusZMod2 m (h.1 (tailOdd m x)))
    (h.1 (tailOdd m x))

lemma sympToOrthOddFun_add {m : ℕ} (h : (symplecticFormF2 m).isometryGroup)
    (x y : Fin (2 * m + 1) → ZMod 2) :
    sympToOrthOddFun h (x + y) = sympToOrthOddFun h x + sympToOrthOddFun h y := by
  have hiso : symplecticFormF2 m (h.1 (tailOdd m x))
      (h.1 (tailOdd m y)) = symplecticFormF2 m (tailOdd m x) (tailOdd m y) :=
    (LinearMap.BilinForm.mem_isometryGroup_iff.mp h.2) _ _
  have hquad : QuadraticForm.stdPlusZMod2 m (tailOdd m x + tailOdd m y) +
      QuadraticForm.stdPlusZMod2 m (h.1 (tailOdd m x) + h.1 (tailOdd m y)) =
      QuadraticForm.stdPlusZMod2 m (tailOdd m x) + QuadraticForm.stdPlusZMod2 m (tailOdd m y) +
      QuadraticForm.stdPlusZMod2 m (h.1 (tailOdd m x)) +
      QuadraticForm.stdPlusZMod2 m (h.1 (tailOdd m y)) := by
    rw [QuadraticMap.map_add (QuadraticForm.stdPlusZMod2 m),
      QuadraticMap.map_add (QuadraticForm.stdPlusZMod2 m), ← polarBilin_apply_apply,
      ← polarBilin_apply_apply, polarBilin_stdPlusZMod2_eq_symplecticFormF2,
      polarBilin_stdPlusZMod2_eq_symplecticFormF2, hiso]
    have hcancel (a b c d p : ZMod 2) : (a + b + p) + (c + d + p) = a + b + c + d := by
      have hp : p + p = 0 := CharTwo.add_self_eq_zero p
      linear_combination hp
    exact hcancel _ _ _ _ _
  ext i; dsimp [sympToOrthOddFun, mkOdd]
  split_ifs with hi
  · change (headOdd m x + headOdd m y) + QuadraticForm.stdPlusZMod2 m (tailOdd m x + tailOdd m y) +
      QuadraticForm.stdPlusZMod2 m (h.1 (tailOdd m x + tailOdd m y)) = _
    rw [map_add h.1]; linear_combination hquad
  · change (h.1 (tailOdd m x + tailOdd m y)) _ = _
    rw [map_add h.1]; rfl

lemma sympToOrthOddFun_smul {m : ℕ} (h : (symplecticFormF2 m).isometryGroup)
    (c : ZMod 2) (x : Fin (2 * m + 1) → ZMod 2) :
    sympToOrthOddFun h (c • x) = c • sympToOrthOddFun h x := by
  rcases zmod2_cases c with rfl | rfl
  · simp only [zero_smul]
    have ht0 : tailOdd m 0 = 0 := rfl
    have hh0 : headOdd m 0 = 0 := rfl
    dsimp only [sympToOrthOddFun]
    rw [ht0, hh0, map_zero, map_zero, map_zero, add_zero, add_zero]
    ext i; dsimp [mkOdd]; split_ifs <;> rfl
  · simp only [one_smul]

private lemma sympToOrthOddFun_comp {m : ℕ} (h₁ h₂ : (symplecticFormF2 m).isometryGroup)
    (x : Fin (2 * m + 1) → ZMod 2) :
    sympToOrthOddFun h₁ (sympToOrthOddFun h₂ x) = sympToOrthOddFun (h₁ * h₂) x := by
  ext i; dsimp [sympToOrthOddFun, mkOdd]
  split_ifs with hi
  · simp only [headOdd_mkOdd, tailOdd_mkOdd]
    have hc : ∀ a b c d : ZMod 2, a + b + c + c + d = a + b + d := fun a b c d ↦ by
      rw [add_assoc (a + b) c c, CharTwo.add_self_eq_zero, add_zero]
    exact hc _ _ _ _
  · simp only [tailOdd_mkOdd]; rfl

private lemma sympToOrthOddFun_one {m : ℕ} (x : Fin (2 * m + 1) → ZMod 2) :
    sympToOrthOddFun (1 : (symplecticFormF2 m).isometryGroup) x = x := by
  have h1 : ((1 : (symplecticFormF2 m).isometryGroup).1 (tailOdd m x)) = tailOdd m x := rfl
  dsimp only [sympToOrthOddFun]
  rw [h1, add_assoc, CharTwo.add_self_eq_zero, add_zero, mkOdd_head_tail]

/-- Canonical lift of a symplectic isometry `h ∈ Sp_{2m}(2)` to `O_{2m+1}(2)`. -/
noncomputable def sympToOrthOdd {m : ℕ} (h : (symplecticFormF2 m).isometryGroup) :
    orthogonalGroup (QuadraticForm.stdOddZMod2 m) :=
  ⟨{ toFun := sympToOrthOddFun h
     invFun := sympToOrthOddFun h⁻¹
     map_add' := sympToOrthOddFun_add h
     map_smul' := sympToOrthOddFun_smul h
     left_inv := fun x ↦ by
       rw [sympToOrthOddFun_comp, inv_mul_cancel, sympToOrthOddFun_one]
     right_inv := fun x ↦ by
       rw [sympToOrthOddFun_comp, mul_inv_cancel, sympToOrthOddFun_one] },
   mem_orthogonalGroup_iff.mpr fun x ↦ by
     change QuadraticForm.stdOddZMod2 m (sympToOrthOddFun h x) = QuadraticForm.stdOddZMod2 m x
     rw [stdOddZMod2_eq_head_add_stdPlus, stdOddZMod2_eq_head_add_stdPlus]
     dsimp [sympToOrthOddFun]
     rw [headOdd_mkOdd, tailOdd_mkOdd, add_assoc (_ + _), CharTwo.add_self_eq_zero, add_zero]⟩

/-- **Odd-dimensional orthogonal/symplectic isomorphism (`main.tex:93, 189`)**:
`(O_{2m+1}(2), orthOddTransvectionSetF2 m) ≃ (Sp_{2m}(2), symplecticTransvectionSet _)`. -/
noncomputable def transpositionMulEquiv_orthOddF2_symplecticF2 (m : ℕ) :
    TranspositionMulEquiv (orthogonalGroup (QuadraticForm.stdOddZMod2 m))
      (orthOddTransvectionSetF2 m)
      (symplecticFormF2 m).isometryGroup
      (symplecticTransvectionSet (isAlt_symplecticFormF2 m)) where
  toFun g := ⟨orthOddToSympLinearEquiv g, orthOddToSymp_mem g⟩
  invFun h := sympToOrthOdd h
  left_inv g := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    let h : (symplecticFormF2 m).isometryGroup := ⟨orthOddToSympLinearEquiv g, orthOddToSymp_mem g⟩
    change sympToOrthOddFun h x = (g : _ ≃ₗ[ZMod 2] _) x
    have htail : tailOdd m ((g : _ ≃ₗ[ZMod 2] _) x) = (h : _ ≃ₗ[ZMod 2] _) (tailOdd m x) :=
      tailOdd_orth_apply g x
    have hQ : QuadraticForm.stdOddZMod2 m ((g : _ ≃ₗ[ZMod 2] _) x) =
        QuadraticForm.stdOddZMod2 m x := orth_quad_eq g x
    rw [stdOddZMod2_eq_head_add_stdPlus, stdOddZMod2_eq_head_add_stdPlus, htail] at hQ
    have hhead : headOdd m ((g : _ ≃ₗ[ZMod 2] _) x) =
        headOdd m x + QuadraticForm.stdPlusZMod2 m (tailOdd m x) +
          QuadraticForm.stdPlusZMod2 m ((h : _ ≃ₗ[ZMod 2] _) (tailOdd m x)) := by
      have h1 := congrArg (· + QuadraticForm.stdPlusZMod2 m ((h : _ ≃ₗ[ZMod 2] _) (tailOdd m x))) hQ
      simpa [add_assoc, CharTwo.add_self_eq_zero] using h1
    conv_rhs => rw [← mkOdd_head_tail m ((g : _ ≃ₗ[ZMod 2] _) x)]
    rw [hhead, htail]; rfl
  right_inv h := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    change tailOdd m (sympToOrthOddFun h (mkOdd m 0 w)) = (h : _ ≃ₗ[ZMod 2] _) w
    dsimp only [sympToOrthOddFun]; rw [tailOdd_mkOdd, tailOdd_mkOdd]
  map_mul' g₁ g₂ := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    change tailOdd m (g₁.1 (g₂.1 (mkOdd m 0 w))) =
      tailOdd m (g₁.1 (mkOdd m 0 (tailOdd m (g₂.1 (mkOdd m 0 w)))))
    exact tailOdd_orth_apply g₁ _
  map_set' := by
    ext d₂; constructor
    · rintro ⟨d₁, hd₁, rfl⟩
      rw [mem_orthOddTransvectionSetF2_iff] at hd₁
      obtain ⟨v, hv, hnotker, rfl⟩ := hd₁
      have htv : tailOdd m v ≠ 0 := fun h0 ↦ hnotker (LinearMap.mem_ker.mpr
        (LinearMap.ext fun x ↦ by
          change (QuadraticForm.stdOddZMod2 m).polarBilin v x = 0
          rw [polarBilin_stdOddZMod2_eq, h0, map_zero, LinearMap.zero_apply]))
      refine ⟨tailOdd m v, htv, LinearEquiv.ext fun w ↦ ?_⟩
      change tailOdd m ((orthTransvectionF2 (QuadraticForm.stdOddZMod2 m) v hv :
        _ ≃ₗ[ZMod 2] _) (mkOdd m 0 w)) =
        (isAlt_symplecticFormF2 m).symplecticTransvection (tailOdd m v) 1 w
      rw [orthTransvectionF2_apply, tailOdd_add, tailOdd_mkOdd, tailOdd_smul,
        polarBilin_stdOddZMod2_eq, tailOdd_mkOdd,
        LinearMap.BilinForm.symplecticTransvection_apply, one_mul]
    · rintro ⟨u, hu0, hd₂⟩
      let v : Fin (2 * m + 1) → ZMod 2 := mkOdd m (1 + QuadraticForm.stdPlusZMod2 m u) u
      have hv : QuadraticForm.stdOddZMod2 m v = 1 := by
        rw [stdOddZMod2_eq_head_add_stdPlus]; dsimp [v]
        rw [headOdd_mkOdd, tailOdd_mkOdd, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hnotker : v ∉ (QuadraticForm.stdOddZMod2 m).polarBilin.ker := fun hker ↦ by
        obtain ⟨y, hy⟩ : ∃ y, symplecticFormF2 m u y ≠ 0 := by
          by_contra! hall; exact hu0 ((nondegenerate_symplecticFormF2 m).1 u hall)
        have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) (mkOdd m 0 y)
        rw [polarBilin_stdOddZMod2_eq, show tailOdd m v = u from tailOdd_mkOdd _ _ _,
          tailOdd_mkOdd] at h0
        exact hy h0
      refine ⟨orthTransvectionF2 (QuadraticForm.stdOddZMod2 m) v hv,
        (mem_orthOddTransvectionSetF2_iff _).mpr ⟨v, hv, hnotker, rfl⟩,
        Subtype.ext (LinearEquiv.ext fun w ↦ ?_)⟩
      rw [hd₂]
      change tailOdd m ((orthTransvectionF2 (QuadraticForm.stdOddZMod2 m) v hv :
        _ ≃ₗ[ZMod 2] _) (mkOdd m 0 w)) =
        (isAlt_symplecticFormF2 m).symplecticTransvection u 1 w
      rw [orthTransvectionF2_apply, tailOdd_add, tailOdd_mkOdd, tailOdd_smul,
        polarBilin_stdOddZMod2_eq, show tailOdd m v = u from tailOdd_mkOdd _ _ _, tailOdd_mkOdd,
        LinearMap.BilinForm.symplecticTransvection_apply, one_mul]

/-- For every `1 ≤ m`, `(O_{2m+1}(2), orthOddTransvectionSetF2 m)` is a 3-transposition group. -/
theorem isThreeTranspositionGroup_orthOddF2 {m : ℕ} (hm : 1 ≤ m) :
    IsThreeTranspositionGroup (orthogonalGroup (QuadraticForm.stdOddZMod2 m))
      (orthOddTransvectionSetF2 m) :=
  (transpositionMulEquiv_orthOddF2_symplecticF2 m).isThreeTranspositionGroup_iff.mpr
    (isThreeTranspositionGroup_symplectic (isAlt_symplecticFormF2 m)
      (nondegenerate_symplecticFormF2 m) (by simp; omega))

/-- **Maximal symmetric subgroup bound for $O_{2m+1}(2)$ (`m ≥ 2`, `main.tex:93, 189`)**:
$\varphi(O_{2m+1}(2)) = 2m + 2$. -/
theorem symEmbedBound_orthOddF2 {m : ℕ} (hm : 2 ≤ m) :
    symEmbedBound (orthogonalGroup (QuadraticForm.stdOddZMod2 m))
      (orthOddTransvectionSetF2 m) = 2 * m + 2 :=
  (transpositionMulEquiv_orthOddF2_symplecticF2 m).symEmbedBound_eq.trans
    (symEmbedBound_symplecticF2 hm)

/-- **Maximal symmetric subgroup bound for $O_3(2) \simeq Sp_2(2) \simeq S_3$
(`main.tex:93, 230`)**: $\varphi(O_3(2)) = 3$. -/
theorem symEmbedBound_orthOddF2_three :
    symEmbedBound (orthogonalGroup (QuadraticForm.stdOddZMod2 1))
      (orthOddTransvectionSetF2 1) = 3 :=
  (transpositionMulEquiv_orthOddF2_symplecticF2 1).symEmbedBound_eq.trans
    symEmbedBound_symplecticF2_one

end OddDimensionSymplecticEquiv

section ChainBoundsAndPropositions

private lemma fact_prime_two_chains : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_chains

private theorem linearIndependent_of_isOrthChainF2_prefix {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} {n l : ℕ} (hl : l < n)
    {v : Fin n → V} (hv : IsOrthChainF2 Q v) :
    LinearIndependent (ZMod 2) (fun i : Fin l ↦ v ⟨i.1, by omega⟩) :=
  linearIndependent_of_bilinChain Q.polarBilin (fun k : Fin (l + 1) ↦ v ⟨k.1, by omega⟩)
    (fun i j hij ↦ by
      have := i.2; have := j.2
      exact (hv.2.2 _ _ (fun h ↦ by have hval := congrArg Fin.val h; dsimp at hval; omega)).mpr
        ⟨by simp; omega, by simp; omega⟩)
    (fun i h0 ↦ by
      have := i.2
      have hadj := ((hv.2.2 _ _ (fun h ↦ by
        have hval := congrArg Fin.val h; dsimp at hval; omega)).mp h0).1
      simp at hadj)

private lemma quad_sum_even_indices_of_isOrthChainF2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} {n m : ℕ} (hm : 2 * m ≤ n)
    {v : Fin n → V} (hv : IsOrthChainF2 Q v) (s : Finset (Fin m)) :
    Q (∑ r ∈ s, v ⟨2 * r.1, by omega⟩) = (s.card : ZMod 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, QuadraticMap.map_add Q, hv.1 _, ih, ← polarBilin_apply_apply,
      map_sum (Q.polarBilin (v ⟨2 * a.1, by omega⟩))]
    have horth : (∑ r ∈ s, Q.polarBilin (v ⟨2 * a.1, by omega⟩) (v ⟨2 * r.1, by omega⟩)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_; have := a.2; have := r.2
      have hne : (⟨2 * a.1, by omega⟩ : Fin n) ≠ ⟨2 * r.1, by omega⟩ := fun h ↦ by
        have har : a = r := Fin.ext (by have hval := congrArg Fin.val h; dsimp at hval; omega)
        exact ha (har ▸ hr)
      exact (hv.2.2 _ _ hne).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    rw [horth, add_zero, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

private lemma mem_orthogonal_span_of_forall_range {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) (W : Submodule (ZMod 2) V)
    {ι : Type*} (f : ι → W) (hspan : Submodule.span (ZMod 2) (Set.range f) = ⊤)
    {u : V} (horth : ∀ i, Q.polarBilin (f i).1 u = 0) :
    u ∈ LinearMap.BilinForm.orthogonal Q.polarBilin W := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy
  have hall : ∀ yW : W, yW ∈ Submodule.span (ZMod 2) (Set.range f) →
      Q.polarBilin yW.1 u = 0 := fun yW hy' ↦ by
    induction hy' using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨i, hi⟩; rw [← hi]; exact horth i
    | zero => simp
    | add a b _ _ ha hb =>
      change Q.polarBilin (a.1 + b.1) u = 0
      rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha =>
      change Q.polarBilin (c • a.1) u = 0
      rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero]
  exact hall ⟨y, hy⟩ (by rw [hspan]; trivial)

/-- **Upper bound from Lemma 3 (`small`)**: in an `n`-dimensional quadratic space `(V, Q)` over
`ZMod 2` with nondegenerate polar form, there is no chain of length `n + 2`. -/
theorem no_orthF2Chain_finrank_add_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {n : ℕ} (hdim : Module.finrank (ZMod 2) V = n)
    (c : Fin (n + 2) → orthogonalGroup Q) :
    ¬ IsTranspositionChain (orthTransvectionSetF2 Q) c := by
  intro hc; obtain ⟨v, hv, _⟩ := exists_vectors_of_isTranspositionChain_orthF2 hQ hc
  have hle := (linearIndependent_of_isOrthChainF2_prefix
    (Nat.lt_succ_self (n + 1)) hv).fintype_card_le_finrank
  simp [hdim] at hle

/-- **Upper bound when `4 ∣ n`** (`main.tex:199, 212`): if `Module.finrank (ZMod 2) V = 4 * t`
(`1 ≤ t`), then `(O(Q), orthTransvectionSetF2 Q)` admits no chain of length `4 * t + 1`. -/
theorem no_orthF2Chain_four_dvd_add_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {t : ℕ} (ht : 1 ≤ t)
    (hdim : Module.finrank (ZMod 2) V = 4 * t)
    (c : Fin (4 * t + 1) → orthogonalGroup Q) :
    ¬ IsTranspositionChain (orthTransvectionSetF2 Q) c := by
  intro hc; obtain ⟨v, hv, _⟩ := exists_vectors_of_isTranspositionChain_orthF2 hQ hc
  have hli := linearIndependent_of_isOrthChainF2_prefix (Nat.lt_succ_self (4 * t)) hv
  have : Nonempty (Fin (4 * t)) := ⟨⟨0, by omega⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb_apply : ∀ i : Fin (4 * t), b i = v ⟨i.1, by omega⟩ :=
    fun i ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  let w : V := ∑ r : Fin (2 * t), v ⟨2 * r.1, by omega⟩
  have hBw : ∀ i : Fin (4 * t),
      Q.polarBilin (b i) w = Q.polarBilin (b i) (v (Fin.last (4 * t))) := by
    intro i; rw [hb_apply i]
    have h1 := polarBilin_isOrthChainF2_sum_even (m := 2 * t) (by omega) (by omega) hv
      ⟨i.1, by omega⟩
    have h2 : Q.polarBilin (v ⟨i.1, by omega⟩) (v (Fin.last (4 * t))) =
        if i.1 = 2 * (2 * t) - 1 then 1 else 0 := by
      have hne : (⟨i.1, by omega⟩ : Fin (4 * t + 1)) ≠ Fin.last (4 * t) :=
        fun h ↦ by have := Fin.mk.inj h; omega
      by_cases hi : i.1 = 2 * (2 * t) - 1
      · rw [ite_eq_left hi]
        exact eq_one_of_ne_zero_zmod2 fun h0 ↦ by
          have hadj := ((hv.2.2 _ _ hne).mp h0).1; dsimp [Fin.last] at hadj; omega
      · rw [ite_eq_right hi]
        exact (hv.2.2 _ _ hne).mpr ⟨by dsimp [Fin.last]; omega, by dsimp [Fin.last]; omega⟩
    exact h1.trans h2.symm
  have hw_eq : w = v (Fin.last (4 * t)) := by
    refine eq_of_add_eq_zero_vec_zmod2 (hQ.2 (w + v (Fin.last (4 * t))) fun u ↦ ?_)
    rw [← b.sum_repr u, map_sum, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, hBw i, CharTwo.add_self_eq_zero,
      mul_zero]
  have hQw : Q w = 0 := by
    dsimp only [w]; rw [quad_sum_even_indices_of_isOrthChainF2 (by omega) hv, Finset.card_univ,
      Fintype.card_fin, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  have hQlast := hv.1 (Fin.last (4 * t)); rw [← hw_eq, hQw] at hQlast; exact zero_ne_one hQlast
where
  eq_of_add_eq_zero_vec_zmod2 {u₁ u₂ : V} (h : u₁ + u₂ = 0) : u₁ = u₂ := by
    rw [← add_zero u₁, ← add_self_vec_zmod2' u₂, ← add_assoc, h, zero_add]

/-- **Rigidity of `2m`-chains**: if a `2m`-dimensional polar-nondegenerate quadratic space `(V, Q)`
over `ZMod 2` (`2 ≤ m`) admits a transposition chain of length `2m`, then `Q` is isometric to
`permEvenForm (2 * m + 1)`. -/
theorem equivalent_permEvenForm_of_orthF2Chain_finrank {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 2 ≤ m)
    (hdim : Module.finrank (ZMod 2) V = 2 * m)
    (c : Fin (2 * m) → orthogonalGroup Q)
    (hc : IsTranspositionChain (orthTransvectionSetF2 Q) c) :
    Q.Equivalent (permEvenForm (2 * m + 1)) := by
  obtain ⟨v, hv, _⟩ := exists_vectors_of_isTranspositionChain_orthF2 hQ hc
  have hli_init := linearIndependent_of_isOrthChainF2_prefix (l := 2 * m - 1) (by omega) hv
  have hli_all : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    let z : V := ∑ r : Fin m, v ⟨2 * r.1, by omega⟩
    let lastIdx : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have ha_split : a lastIdx • v lastIdx + ∑ i ∈ Finset.univ.erase lastIdx, a i • v i = 0 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ a i • v i) (Finset.mem_univ lastIdx)).trans ha
    have ha_last : a lastIdx = 0 := by
      have hpair := congrArg (Q.polarBilin · z) ha_split
      rw [map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply] at hpair
      have hsum0 : (Q.polarBilin (∑ i ∈ Finset.univ.erase lastIdx, a i • v i)) z = 0 := by
        rw [map_sum Q.polarBilin, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : i.1 ≠ 2 * m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hz0 := polarBilin_isOrthChainF2_sum_even (by omega) le_rfl hv i
        simp only [hne, ↓reduceIte] at hz0
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hz0, mul_zero]
      have hlast_z := polarBilin_isOrthChainF2_sum_even (by omega) le_rfl hv lastIdx
      simp only [lastIdx, ↓reduceIte] at hlast_z
      rw [hsum0, add_zero, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hlast_z,
        mul_one] at hpair
      exact hpair
    rw [ha_last, zero_smul, zero_add] at ha_split
    have ha_init : (∑ j : Fin (2 * m - 1), a ⟨j.1, by omega⟩ • v ⟨j.1, by omega⟩) = 0 := by
      have hsum_eq : (∑ j : Fin (2 * m - 1), a ⟨j.1, by omega⟩ • v ⟨j.1, by omega⟩) =
          ∑ i ∈ Finset.univ.erase lastIdx, a i • v i :=
        Finset.sum_nbij (fun j : Fin (2 * m - 1) ↦ (⟨j.1, by omega⟩ : Fin (2 * m)))
          (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
            have := Fin.mk.inj h; omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i hi ↦ ⟨⟨i.1, by
            have : i.1 ≠ 2 * m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩,
            Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_eq, ha_split]
    intro i; by_cases hilt : i.1 < 2 * m - 1
    · exact linearIndependent_iff'.mp hli_init Finset.univ (fun j ↦ a ⟨j.1, by omega⟩) ha_init
        ⟨i.1, hilt⟩ (Finset.mem_univ _)
    · rw [show i = lastIdx from Fin.ext (by dsimp [lastIdx]; omega)]; exact ha_last
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  let bv := basisOfLinearIndependentOfCardEqFinrank hli_all (by simp [hdim])
  have hbv : ∀ i : Fin (2 * m), bv i = v i :=
    fun i ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine equivalent_of_basis_eq bv (permSwapBasis m (by omega)) (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [hbv i, permSwapBasis_apply m (by omega) i, hv.1 i]
    exact (permEvenForm_permSwapVec (N := 2 * m + 1) i).symm
  · rw [hbv i, hbv j, permSwapBasis_apply m (by omega) i, permSwapBasis_apply m (by omega) j,
      polarBilin_permSwapVec (N := 2 * m + 1) i j hij]
    split_ifs with hadj
    · exact eq_one_of_ne_zero_zmod2 fun h0 ↦ by have hnot := (hv.2.2 i j hij).mp h0; omega
    · exact (hv.2.2 i j hij).mpr ⟨by omega, by omega⟩

private lemma exists_orthChainF2_of_isometryEquiv {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {Q₁ : QuadraticForm (ZMod 2) V₁} {Q₂ : QuadraticForm (ZMod 2) V₂}
    (heq : Q₁.Equivalent Q₂) {n : ℕ} (hex : ∃ v : Fin n → V₁, IsOrthChainF2 Q₁ v) :
    ∃ w : Fin n → V₂, IsOrthChainF2 Q₂ w := by
  obtain ⟨e⟩ := heq; obtain ⟨v, hv⟩ := hex
  refine ⟨fun i ↦ e (v i), fun i ↦ (e.symm.map_app (e (v i))).symm ▸ (by simpa using hv.1 i),
    fun i j h ↦ hv.2.1 (e.injective h), fun i j hij ↦ ?_⟩
  rw [polarBilin_apply_apply, e.polar_apply, ← polarBilin_apply_apply]; exact hv.2.2 i j hij

private lemma exists_orthChainF2_prod_right {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (Q₁ : QuadraticForm (ZMod 2) V₁) {Q₂ : QuadraticForm (ZMod 2) V₂}
    {n : ℕ} (hex : ∃ v : Fin n → V₂, IsOrthChainF2 Q₂ v) :
    ∃ w : Fin n → V₁ × V₂, IsOrthChainF2 (Q₁.prod Q₂) w := by
  obtain ⟨v, hv⟩ := hex
  refine ⟨fun i ↦ (0, v i), fun i ↦ by simp [hv.1 i],
    fun i j h ↦ hv.2.1 (congrArg Prod.snd h), fun i j hij ↦ ?_⟩
  rw [polarBilin_prod_apply, map_zero, zero_add]; exact hv.2.2 i j hij

private lemma exists_orthChainF2_prod_stdPlusOne_permEvenForm {r : ℕ} (hr : 2 ≤ r)
    (hev : r % 2 = 0) :
    ∃ v : Fin (2 * r + 1) → (Fin 2 → ZMod 2) × permEvenSubspace (2 * r + 1),
      IsOrthChainF2 ((QuadraticForm.stdPlusZMod2 1).prod (permEvenForm (2 * r + 1))) v := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩; clear hev
  let zEven : permEvenSubspace (2 * (2 * t) + 1) :=
    ∑ s : Fin (2 * t), permSwapVec (2 * (2 * t) + 1) ⟨2 * s.1, by omega⟩
  have hzQ : permEvenForm (2 * (2 * t) + 1) zEven = 0 := by
    have h0 := sum_stride2_permSwapVec_Q (r := 2 * t) (d := 0) (by omega) Finset.univ
    simpa [zEven, Nat.cast_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul] using h0
  have hzB := polarBilin_isOrthChainF2_sum_even (by omega) le_rfl
    (isOrthChainF2_permSwapVec (2 * (2 * t) + 1))
  let base : Fin (2 * (2 * t)) → (Fin 2 → ZMod 2) × permEvenSubspace (2 * (2 * t) + 1) :=
    fun i ↦ ((0 : Fin 2 → ZMod 2), permSwapVec (2 * (2 * t) + 1) i)
  refine ⟨Fin.snoc base (![1, 1], zEven), isOrthChainF2_snoc
    ⟨fun i ↦ by simp [base, (isOrthChainF2_permSwapVec (2 * (2 * t) + 1)).1 i],
     fun i j h ↦ (isOrthChainF2_permSwapVec (2 * (2 * t) + 1)).2.1 (congrArg Prod.snd h),
     fun i j hij ↦ by
       rw [polarBilin_prod_apply, map_zero, zero_add]
       exact (isOrthChainF2_permSwapVec (2 * (2 * t) + 1)).2.2 i j hij⟩
    (by
      rw [QuadraticMap.prod_apply]
      change QuadraticForm.stdMinusZMod2 0 ![1, 1] + permEvenForm (2 * (2 * t) + 1) zEven = 1
      rw [hzQ, add_zero]; decide)
    (fun i h ↦ by have h0 := congrFun (congrArg Prod.fst h) 0; simp [base] at h0)
    (fun i ↦ by
      have hilt := i.2
      dsimp only [base, zEven]
      rw [polarBilin_prod_apply, map_zero, LinearMap.zero_apply, zero_add]
      exact (hzB ⟨i.1, hilt⟩).trans (by dsimp only; split_ifs <;> first | omega | rfl))⟩

private lemma equivalent_stdMinusZMod2_of_eq {a b : ℕ} (h : a = b) :
    (QuadraticForm.stdMinusZMod2 a).Equivalent (QuadraticForm.stdMinusZMod2 b) := by
  cases h; exact QuadraticMap.Equivalent.refl _

private lemma equivalent_stdPlusOne_prod_stdMinus {r : ℕ} :
    ((QuadraticForm.stdPlusZMod2 1).prod (QuadraticForm.stdMinusZMod2 r)).Equivalent
      (QuadraticForm.stdMinusZMod2 (r + 1)) :=
  ((equivOfIso (IsometryEquiv.prodComm (QuadraticForm.stdPlusZMod2 1)
      (QuadraticForm.stdMinusZMod2 r))).trans
    equivalent_stdMinus_prod_stdPlus).trans (equivalent_stdMinusZMod2_of_eq (by omega))

private lemma equivalent_stdMinusZero_prod_stdMinus {r : ℕ} :
    ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdMinusZMod2 r)).Equivalent
      (QuadraticForm.stdPlusZMod2 (r + 2)) := by
  have hcomm : (QuadraticForm.stdPlusZMod2 (2 + r)).Equivalent
      (QuadraticForm.stdPlusZMod2 (r + 2)) := by
    rw [Nat.add_comm]
  exact (((QuadraticMap.Equivalent.refl (QuadraticForm.stdMinusZMod2 0)).prod
      ⟨isometryEquivStdMinusProd r⟩).trans
    ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩).trans <|
    (QuadraticForm.equivalent_stdMinusZero_prod_self.prod
      (QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 r))).trans <|
    equivalent_stdPlus_prod_stdPlus.trans hcomm

private lemma equivalent_permEvenForm_odd_plus {m : ℕ} (hm : 1 ≤ m) (hmod : m % 4 = 0 ∨ m % 4 = 3) :
    (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdPlusZMod2 m) := by
  simpa [hmod] using equivalent_permEvenForm_odd m hm

private lemma equivalent_permEvenForm_odd_minus {m : ℕ} (hm : 1 ≤ m)
    (hmod : m % 4 = 1 ∨ m % 4 = 2) :
    (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdMinusZMod2 (m - 1)) := by
  have hnot : ¬(m % 4 = 0 ∨ m % 4 = 3) := by omega
  simpa [hnot] using equivalent_permEvenForm_odd m hm

private lemma exists_orthChainF2_glue_even_permEvenForm {V₁ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] {Q₁ : QuadraticForm (ZMod 2) V₁} {n₁ : ℕ} (_hn₁ : 1 ≤ n₁)
    (c : Fin n₁ → V₁) (hc : IsOrthChainF2 Q₁ c) {r : ℕ} (hr : 1 ≤ r) (hev : r % 2 = 0) :
    ∃ v : Fin (n₁ + 2 * r) → V₁ × permEvenSubspace (2 * r + 1),
      IsOrthChainF2 (Q₁.prod (permEvenForm (2 * r + 1))) v := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩
  have ht : 1 ≤ t := by omega
  let f : Fin (2 * t) → permEvenSubspace (2 * (2 * t) + 1) :=
    fun a ↦ permSwapVec (2 * (2 * t) + 1) ⟨2 * a.1 + 1, by have := a.2; omega⟩
  let zOdd : permEvenSubspace (2 * (2 * t) + 1) := ∑ s : Fin (2 * t), f s
  have hzQ : permEvenForm (2 * (2 * t) + 1) zOdd = 0 := by
    have h1 := sum_stride2_permSwapVec_Q (r := 2 * t) (d := 1) le_rfl Finset.univ
    simpa [zOdd, f, Nat.cast_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul] using h1
  have hf_bilin : ∀ (j : Fin (2 * (2 * t))) (a : Fin (2 * t)),
      (permEvenForm (2 * (2 * t) + 1)).polarBilin
        (permSwapVec (2 * (2 * t) + 1) j) (f a) =
        if j.1 = 2 * a.1 ∨ j.1 = 2 * a.1 + 2 then 1 else 0 := by
    intro j a; have hjlt := j.2; have halt := a.2; dsimp only [f]
    by_cases heq : j.1 = 2 * a.1 + 1
    · have hj_eq : j = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext heq
      rw [hj_eq, QuadraticForm.isAlt_polarBilin]; split_ifs with h1
      · rcases h1 with h1 | h1 <;> (dsimp only at h1; omega)
      · rfl
    · rw [polarBilin_permSwapVec _ _ (fun h ↦ heq (congrArg Fin.val h))]
      congr 1; apply propext
      constructor
      · rintro (h | h) <;> (dsimp only at h; omega)
      · rintro (h | h)
        · left; dsimp only; omega
        · right; dsimp only; omega
  have hzB : ∀ j : Fin (2 * (2 * t)),
      (permEvenForm (2 * (2 * t) + 1)).polarBilin zOdd (permSwapVec (2 * (2 * t) + 1) j) =
        if j.1 = 0 then 1 else 0 := by
    intro j; have hjlt : j.1 < 2 * (2 * t) := j.2
    rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]; dsimp only [zOdd]
    rw [map_sum ((permEvenForm (2 * (2 * t) + 1)).polarBilin (permSwapVec (2 * (2 * t) + 1) j))]
    simp only [hf_bilin]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]; rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro a _ ha; have halt := a.2; have ha0 : a.1 ≠ 0 := fun h ↦ ha (Fin.ext h)
        exact ite_eq_right (by omega)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hj0, ↓reduceIte]
      by_cases hjev : Even j.1
      · rcases hjev with ⟨s, hs⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin (2 * t))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨fun h ↦ by have := Fin.mk.inj h; omega,
             Finset.mem_univ (⟨s, by omega⟩ : Fin (2 * t))⟩)]
        have hrem : (∑ a ∈
            (Finset.univ.erase (⟨s - 1, by omega⟩ : Fin (2 * t))).erase
              (⟨s, by omega⟩ : Fin (2 * t)),
            (if j.1 = 2 * a.1 ∨ j.1 = 2 * a.1 + 2 then (1 : ZMod 2) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_; have halt := a.2
          have hr1 : a.1 ≠ s := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have hr0 : a.1 ≠ s - 1 :=
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
          split_ifs with h1
          · rcases h1 with h1 | h1 <;> omega
          · rfl
        rw [hrem, add_zero]
        have hterm1 : (if j.1 = 2 * (⟨s - 1, by omega⟩ : Fin (2 * t)).1 ∨
            j.1 = 2 * (⟨s - 1, by omega⟩ : Fin (2 * t)).1 + 2 then (1 : ZMod 2) else 0) = 1 := by
          exact ite_eq_left (Or.inr (by dsimp only; omega))
        have hterm2 : (if j.1 = 2 * (⟨s, by omega⟩ : Fin (2 * t)).1 ∨
            j.1 = 2 * (⟨s, by omega⟩ : Fin (2 * t)).1 + 2 then (1 : ZMod 2) else 0) = 1 := by
          exact ite_eq_left (Or.inl (by dsimp only; omega))
        rw [hterm1, hterm2]; exact CharTwo.add_self_eq_zero _
      · rw [Nat.not_even_iff_odd] at hjev; rcases hjev with ⟨s, hs⟩
        refine Finset.sum_eq_zero fun a _ ↦ ?_; have halt := a.2
        split_ifs with h1
        · rcases h1 with h1 | h1 <;> omega
        · rfl
  let v : Fin (n₁ + 2 * (2 * t)) → V₁ × permEvenSubspace (2 * (2 * t) + 1) := fun i ↦
    if hi : i.1 < n₁ then (c ⟨i.1, hi⟩, if i.1 + 1 = n₁ then zOdd else 0)
    else (0, permSwapVec (2 * (2 * t) + 1) ⟨i.1 - n₁, by have := i.2; omega⟩)
  have hbase := isOrthChainF2_permSwapVec (2 * (2 * t) + 1)
  have hc0 : ∀ k : Fin n₁, c k ≠ 0 := fun k h ↦ by
    have := hc.1 k; rw [h, map_zero] at this; exact zero_ne_one this
  refine ⟨v, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [v]; split_ifs with hi hlast <;> simp [hc.1 _, hbase.1 _, hzQ]
  · dsimp only [v] at hij
    by_cases hi : i.1 < n₁ <;> by_cases hj : j.1 < n₁ <;>
      simp only [hi, hj, ↓reduceDIte, Prod.mk.injEq] at hij
    · exact Fin.ext (Fin.mk.inj (hc.2.1 hij.1))
    · exact absurd hij.1 (hc0 _)
    · exact absurd hij.1.symm (hc0 _)
    · have := Fin.mk.inj (hbase.2.1 hij.2); exact Fin.ext (by omega)
  · dsimp only [v]; have hilt := i.2; have hjlt := j.2
    by_cases hi : i.1 < n₁ <;> by_cases hj : j.1 < n₁
    · simp only [hi, hj, ↓reduceDIte, polarBilin_prod_apply]
      have h2 : (permEvenForm (2 * (2 * t) + 1)).polarBilin
          (if i.1 + 1 = n₁ then zOdd else 0) (if j.1 + 1 = n₁ then zOdd else 0) = 0 := by
        by_cases hi1 : i.1 + 1 = n₁ <;> by_cases hj1 : j.1 + 1 = n₁
        · exact absurd (Fin.ext (by omega)) hij
        · simp [hi1, hj1]
        · simp [hi1, hj1]
        · simp [hi1, hj1]
      rw [h2, add_zero]; exact hc.2.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
    · simp only [hi, hj, ↓reduceDIte, polarBilin_prod_apply, map_zero, zero_add]
      split_ifs with hlast
      · rw [hzB]; dsimp only; split_ifs with hj0
        · exact ⟨fun h ↦ absurd h one_ne_zero, fun ⟨h1, _⟩ ↦ absurd (by omega) h1⟩
        · exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ rfl⟩
      · exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ by simp⟩
    · simp only [hi, hj, ↓reduceDIte, polarBilin_prod_apply, map_zero, LinearMap.zero_apply,
        zero_add]
      split_ifs with hlast
      · rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply, hzB]
        dsimp only; split_ifs with hi0
        · exact ⟨fun h ↦ absurd h one_ne_zero, fun ⟨_, h2⟩ ↦ absurd (by omega) h2⟩
        · exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ rfl⟩
      · exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ map_zero _⟩
    · simp only [hi, hj, ↓reduceDIte, polarBilin_prod_apply, map_zero, zero_add]
      rw [hbase.2.2 _ _ (fun h ↦ hij (Fin.ext (by have := Fin.mk.inj h; omega)))]
      dsimp only; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

private lemma exists_transpositionChain_of_orthChainF2_reindex {n m : ℕ}
    {Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)} (hQ : Q.polarBilin.Nondegenerate)
    {l : ℕ} (hl : l = m) (v : Fin l → Fin n → ZMod 2) (hv : IsOrthChainF2 Q v) :
    ∃ c : Fin m → orthogonalGroup Q, IsTranspositionChain (orthTransvectionSetF2 Q) c := by
  let v' : Fin m → Fin n → ZMod 2 := fun i ↦ v ⟨i.1, by omega⟩
  have hv' : IsOrthChainF2 Q v' :=
    ⟨fun i ↦ hv.1 _, fun i j hij ↦ Fin.ext (Fin.mk.inj (hv.2.1 hij)),
     fun i j hij ↦ hv.2.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))⟩
  exact ⟨fun i ↦ orthTransvectionF2 Q (v' i) (hv'.1 i),
    (isTranspositionChain_orthF2_iff hQ v' hv'.1).mpr hv'⟩

private theorem no_orthF2Chain_of_finrank_four_mul {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 2 ≤ m) (hmod : m % 2 = 0)
    (hdim : Module.finrank (ZMod 2) V = 2 * m)
    (c : Fin (2 * m + 1) → orthogonalGroup Q) :
    ¬ IsTranspositionChain (orthTransvectionSetF2 Q) c := by
  intro hc; obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
  have ht : 1 ≤ t := by omega
  refine no_orthF2Chain_four_dvd_add_one hQ ht (hdim.trans (by omega))
    (fun i ↦ c ⟨i.1, by omega⟩) ⟨fun i ↦ hc.1 _, fun i j hij ↦ ?_, fun i j hij ↦ hc.2.2 _ _ ?_⟩
  · have := Fin.mk.inj (hc.2.1 hij); exact Fin.ext (by omega)
  · intro h; apply hij; exact Fin.ext (by have := Fin.mk.inj h; omega)

private theorem no_orthF2Chain_of_not_equiv_permEven_prod_stdPlusOne {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 4 ≤ m) (hmev : m % 2 = 0)
    (hdim : Module.finrank (ZMod 2) V = 2 * m)
    (hnot : ¬ Q.Equivalent ((permEvenForm (2 * (m - 1) + 1)).prod (QuadraticForm.stdPlusZMod2 1)))
    (c : Fin (2 * m) → orthogonalGroup Q) :
    ¬ IsTranspositionChain (orthTransvectionSetF2 Q) c := by
  intro hc; obtain ⟨v, hv, _⟩ := exists_vectors_of_isTranspositionChain_orthF2 hQ hc
  let W : Submodule (ZMod 2) V :=
    Submodule.span (ZMod 2) (Set.range (fun i : Fin (2 * m - 2) ↦ v ⟨i.1, by omega⟩))
  let vW : Fin (2 * (m - 1)) → W :=
    fun i ↦ ⟨v ⟨i.1, by omega⟩, Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩⟩
  have hvW : IsOrthChainF2 (Q.restrict W) vW :=
    ⟨fun i ↦ hv.1 _, fun i j hij ↦ Fin.ext (Fin.mk.inj (hv.2.1 (congrArg Subtype.val hij))),
     fun i j hij ↦ hv.2.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))⟩
  have hliW : LinearIndependent (ZMod 2) vW := by
    have hli0 := linearIndependent_of_isOrthChainF2_prefix (l := 2 * (m - 1)) (by omega) hv
    exact hli0.of_comp W.subtype
  have hspanW : Submodule.span (ZMod 2) (Set.range vW) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    congr 1; ext x; exact ⟨fun ⟨i, h⟩ ↦ ⟨⟨i.1, by omega⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨⟨i.1, by omega⟩, h⟩⟩
  obtain ⟨bW, hbW⟩ : ∃ bW : Module.Basis (Fin (2 * (m - 1))) (ZMod 2) W, ∀ i, bW i = vW i :=
    ⟨Module.Basis.mk hliW hspanW.ge, fun i ↦ Module.Basis.mk_apply _ _ i⟩
  have hfinW : Module.finrank (ZMod 2) W = 2 * (m - 1) := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have heqW : (Q.restrict W).Equivalent (permEvenForm (2 * (m - 1) + 1)) := by
    refine equivalent_of_basis_eq bW (permSwapBasis (m - 1) (by omega))
      (fun i ↦ by
        rw [hbW i, hvW.1 i, permSwapBasis_apply (m - 1) (by omega) i]
        exact (permEvenForm_permSwapVec (N := 2 * (m - 1) + 1) i).symm)
      (fun i j hij ↦ ?_)
    rw [hbW i, hbW j, permSwapBasis_apply (m - 1) (by omega) i,
      permSwapBasis_apply (m - 1) (by omega) j,
      polarBilin_permSwapVec (N := 2 * (m - 1) + 1) i j hij]
    split_ifs with hadj
    · exact eq_one_of_ne_zero_zmod2 fun h0 ↦ by have hnot := (hvW.2.2 i j hij).mp h0; omega
    · exact (hvW.2.2 i j hij).mpr ⟨by omega, by omega⟩
  have hndW : (Q.restrict W).polarBilin.Nondegenerate := by
    obtain ⟨e⟩ := heqW
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (QuadraticForm.isAlt_polarBilin (Q.restrict W)).isRefl).mpr fun x hx ↦ e.injective ?_
    rw [map_zero]; refine (polarBilin_permEvenForm_nondegenerate (m - 1)).1 (e x) fun y ↦ ?_
    obtain ⟨y', rfl⟩ := e.surjective y
    have hxy := hx y'
    have hmap : ∀ z, (permEvenForm (2 * (m - 1) + 1)) (e z) = (Q.restrict W) z :=
      fun z ↦ e.map_app z
    simp only [polarBilin_apply_apply, QuadraticMap.polar] at hxy ⊢
    rw [show e x + e.toLinearEquiv y' = e (x + y') from (map_add e x y').symm,
      show e.toLinearEquiv y' = e y' from rfl, hmap, hmap, hmap, hxy]
  let Wperp : Submodule (ZMod 2) V := LinearMap.BilinForm.orthogonal Q.polarBilin W
  have hdisj : Disjoint W Wperp := by
    have hnd_restr : (LinearMap.BilinForm.restrict Q.polarBilin W).Nondegenerate := by
      rwa [show LinearMap.BilinForm.restrict Q.polarBilin W = (Q.restrict W).polarBilin from
        LinearMap.BilinForm.ext fun _ _ ↦ rfl]
    exact LinearMap.BilinForm.disjoint_orthogonal_of_restrict_nondegenerate hnd_restr
  have hle_fin : Module.finrank (ZMod 2) V ≤
      Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) Wperp :=
    LinearMap.BilinForm.finrank_le_finrank_add_finrank_orthogonal Q.polarBilin W
  have htop_sup : W ⊔ Wperp = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    have hle_top := Submodule.finrank_le (W ⊔ Wperp); omega
  have hcompl : IsCompl W Wperp := ⟨hdisj, codisjoint_iff.mpr htop_sup⟩
  have hfinWperp : Module.finrank (ZMod 2) Wperp = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
    rw [htop_sup, finrank_top, hdisj.eq_bot, finrank_bot, add_zero, hfinW, hdim] at hsup; omega
  have heq_prod : Q.Equivalent ((Q.restrict W).prod (Q.restrict Wperp)) := by
    refine ⟨{ toLinearEquiv := (Submodule.prodEquivOfIsCompl W Wperp hcompl).symm, map_app' := ?_ }⟩
    intro x; obtain ⟨⟨u, z⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl W Wperp hcompl).surjective x
    have hinv : (Submodule.prodEquivOfIsCompl W Wperp hcompl).symm
        ((Submodule.prodEquivOfIsCompl W Wperp hcompl) (u, z)) = (u, z) :=
      (Submodule.prodEquivOfIsCompl W Wperp hcompl).symm_apply_apply (u, z)
    change ((Q.restrict W).prod (Q.restrict Wperp))
        ((Submodule.prodEquivOfIsCompl W Wperp hcompl).symm
          ((Submodule.prodEquivOfIsCompl W Wperp hcompl) (u, z))) =
      Q (u.1 + z.1)
    rw [hinv]; change Q u.1 + Q z.1 = Q (u.1 + z.1)
    rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, z.2 u.1 u.2, add_zero]
  let u₀ : W := ∑ r : Fin (m - 1), vW ⟨2 * r.1, by omega⟩
  have hBu₀ := polarBilin_isOrthChainF2_sum_even (by omega) le_rfl hvW
  have hQu₀ : (Q.restrict W) u₀ = 1 := by
    dsimp only [u₀]; rw [quad_sum_even_indices_of_isOrthChainF2 (by omega) hvW, Finset.card_univ,
      Fintype.card_fin]
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
    rw [show m - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add, Nat.cast_one]
  let zVec : V := v ⟨2 * m - 2, by omega⟩ + u₀.1
  have hzMem : zVec ∈ Wperp := mem_orthogonal_span_of_forall_range Q W vW hspanW fun i ↦ by
    change Q.polarBilin (v ⟨i.1, by omega⟩) (v ⟨2 * m - 2, by omega⟩ + u₀.1) = 0
    rw [map_add]
    have h1 : Q.polarBilin (v ⟨i.1, by omega⟩) (v ⟨2 * m - 2, by omega⟩) =
        if i.1 = 2 * (m - 1) - 1 then 1 else 0 := by
      have hne : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 2, by omega⟩ := fun h ↦ by
        have := Fin.mk.inj h; omega
      by_cases hi_last : i.1 = 2 * (m - 1) - 1
      · simp only [hi_last, ↓reduceIte]
        exact eq_one_of_ne_zero_zmod2 fun h0 ↦ by
          have hadj := ((hv.2.2 _ _ hne).mp (by simpa [hi_last] using h0)).1
          dsimp at hadj; omega
      · simp only [hi_last, ↓reduceIte]
        exact (hv.2.2 _ _ hne).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have h2 : Q.polarBilin (v ⟨i.1, by omega⟩) u₀.1 = (Q.restrict W).polarBilin (vW i) u₀ := rfl
    rw [h1, h2, hBu₀, CharTwo.add_self_eq_zero]
  let wVec : V := v ⟨2 * m - 1, by omega⟩
  have hwMem : wVec ∈ Wperp := mem_orthogonal_span_of_forall_range Q W vW hspanW fun i ↦
    (hv.2.2 _ _ (fun h ↦ by have := Fin.mk.inj h; omega)).mpr
      ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hQz_vec : Q zVec = 0 := by
    change Q (v ⟨2 * m - 2, by omega⟩ + u₀.1) = 0
    rw [QuadraticMap.map_add Q, hv.1 _, show Q u₀.1 = 1 from hQu₀, ← polarBilin_apply_apply]
    have hBu₀' : Q.polarBilin (v ⟨2 * m - 2, by omega⟩) u₀.1 = 0 := by
      have hz0 := hzMem u₀.1 u₀.2
      rw [map_add, QuadraticForm.isAlt_polarBilin, add_zero] at hz0
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]; exact hz0
    rw [hBu₀']; exact CharTwo.add_self_eq_zero _
  have hQw_vec : Q wVec = 1 := hv.1 _
  have hBzw_vec : Q.polarBilin zVec wVec = 1 := by
    change Q.polarBilin (v ⟨2 * m - 2, by omega⟩ + u₀.1) wVec = 1
    rw [map_add, LinearMap.add_apply, hwMem u₀.1 u₀.2, add_zero]
    exact eq_one_of_ne_zero_zmod2 fun h0 ↦ by
      have hadj := ((hv.2.2 _ _ (fun h ↦ by have := Fin.mk.inj h; omega)).mp h0).1
      dsimp at hadj; omega
  let zP : Wperp := ⟨zVec, hzMem⟩; let wP : Wperp := ⟨wVec, hwMem⟩
  have hBzw : (Q.restrict Wperp).polarBilin zP wP = 1 := hBzw_vec
  have hli_zw : LinearIndependent (ZMod 2) ![zP, wP] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by
      have h0 := congrArg ((Q.restrict Wperp).polarBilin · wP) ha
      rw [Fin.sum_univ_two, map_add, LinearMap.add_apply, LinearMap.map_smul,
        LinearMap.smul_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hBzw, QuadraticForm.isAlt_polarBilin, mul_one, mul_zero, add_zero,
        map_zero, LinearMap.zero_apply] at h0
      exact h0
    have ha1 : a 1 = 0 := by
      have h1 := congrArg ((Q.restrict Wperp).polarBilin zP ·) ha
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, QuadraticForm.isAlt_polarBilin, hBzw, mul_zero, mul_one,
        zero_add, map_zero] at h1
      exact h1
    intro i; fin_cases i <;> assumption
  have : Nonempty (Fin 2) := ⟨0⟩
  let bP0 := basisOfLinearIndependentOfCardEqFinrank hli_zw (by simp [hfinWperp])
  obtain ⟨bP, hbP0, hbP1⟩ : ∃ bP : Module.Basis (Fin 2) (ZMod 2) Wperp, bP 0 = zP ∧ bP 1 = wP :=
    ⟨bP0, (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) 0).trans rfl,
      (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) 1).trans rfl⟩
  have hrepr_comb : ∀ c₀ c₁ : ZMod 2,
      bP.repr (c₀ • zP + c₁ • wP) 0 = c₀ ∧ bP.repr (c₀ • zP + c₁ • wP) 1 = c₁ := by
    intro c₀ c₁
    rw [map_add, map_smul, map_smul, ← hbP0, ← hbP1, Module.Basis.repr_self,
      Module.Basis.repr_self]
    simp [Finsupp.single_eq_of_ne]
  have heqWperp : (Q.restrict Wperp).Equivalent (QuadraticForm.stdPlusZMod2 1) := by
    refine ⟨{ toLinearEquiv :=
                { toFun := fun x i ↦
                    if i.1 = 0 then bP.repr x 0 + bP.repr x 1 else bP.repr x 1
                  invFun := fun y ↦
                    (y ⟨0, by decide⟩ + y ⟨1, by decide⟩) • zP + y ⟨1, by decide⟩ • wP
                  left_inv := fun x ↦ by
                    dsimp only
                    rw [ite_eq_left rfl, ite_eq_right (by decide)]
                    have hc : bP.repr x 0 + bP.repr x 1 + bP.repr x 1 = bP.repr x 0 := by
                      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                    rw [hc, ← hbP0, ← hbP1]
                    conv_rhs => rw [← bP.sum_repr x, Fin.sum_univ_two]
                  right_inv := fun y ↦ by
                    ext ⟨i, hi⟩; dsimp only
                    rcases hrepr_comb (y ⟨0, by decide⟩ + y ⟨1, by decide⟩)
                      (y ⟨1, by decide⟩) with ⟨h0, h1⟩
                    rw [h0, h1]
                    by_cases hi0 : i = 0
                    · subst hi0; rw [ite_eq_left rfl, add_assoc, CharTwo.add_self_eq_zero, add_zero]
                    · have hi1 : i = 1 := by omega
                      subst hi1; rfl
                  map_add' := fun _ _ ↦ by
                    ext i; dsimp only [Pi.add_apply]
                    by_cases hi0 : i.1 = 0
                    · simp only [hi0, ↓reduceIte, map_add, Finsupp.add_apply]; ring
                    · simp only [hi0, ↓reduceIte, map_add, Finsupp.add_apply]
                  map_smul' := fun _ _ ↦ by
                    ext i; dsimp only [Pi.smul_apply, RingHom.id_apply]
                    by_cases hi0 : i.1 = 0
                    · simp only [hi0, ↓reduceIte, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring
                    · simp only [hi0, ↓reduceIte, map_smul, Finsupp.smul_apply, smul_eq_mul] }
              map_app' := fun x ↦ ?_ }⟩
    have hquad_comb : ∀ (c₀ c₁ : ZMod 2), Q (c₀ • zVec + c₁ • wVec) = c₀ * c₁ + c₁ * c₁ := by
      intro c₀ c₁
      rcases zmod2_cases c₀ with rfl | rfl <;> rcases zmod2_cases c₁ with rfl | rfl
      · simp
      · simp [hQw_vec]
      · simp [hQz_vec]
      · rw [one_smul, one_smul, QuadraticMap.map_add Q, hQz_vec, hQw_vec,
          ← polarBilin_apply_apply, hBzw_vec]; decide
    have hx_val : x.1 = bP.repr x 0 • zVec + bP.repr x 1 • wVec := by
      conv_lhs => rw [← bP.sum_repr x]
      rw [Fin.sum_univ_two, hbP0, hbP1, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
    change QuadraticForm.stdPlusZMod2 1
        (fun i : Fin (2 * 1) ↦ if i.1 = 0 then bP.repr x 0 + bP.repr x 1 else bP.repr x 1) =
      Q x.1
    rw [hx_val, hquad_comb, QuadraticForm.stdPlusZMod2_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, zero_add, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by decide]
    ring
  exact hnot (heq_prod.trans (heqW.prod heqWperp))

/-- **Proposition 6** (`arXiv:2203.10801`, lines 190–220): for every `3 ≤ k` (`n = 2 * k ≥ 6`),
the maximal symmetric subgroup bound $\varphi(O_{2k}^+(2))$ equals `2 * k + 1` when
`2 * k ≡ 0 [MOD 8]`, `2 * k + 2` when `2 * k ≡ 6 [MOD 8]`, and `2 * k` when
`2 * k ≡ 2, 4 [MOD 8]`. -/
theorem symEmbedBound_orthPlusF2 {k : ℕ} (hk : 3 ≤ k) :
    symEmbedBound (orthogonalGroup (QuadraticForm.stdPlusZMod2 k))
      (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 k)) =
      if (2 * k) % 8 = 0 then 2 * k + 1 else if (2 * k) % 8 = 6 then 2 * k + 2 else 2 * k := by
  let Q := QuadraticForm.stdPlusZMod2 k
  have hQ := QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate k
  have hG := isThreeTranspositionGroup_orthPlusF2 hk
  have hm4 : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases hk4 : k % 4
  · simp only [show (2 * k) % 8 = 0 by omega, ↓reduceIte]
    refine symEmbedBound_eq_of_chain_bounds hG ?_
      (no_orthF2Chain_of_finrank_four_mul (m := k) hQ (by omega) (by omega) (by simp))
    obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv
      (equivalent_permEvenForm_odd_plus (by omega) (Or.inl hk4))
      ⟨permSwapVec (2 * k + 1), isOrthChainF2_permSwapVec (2 * k + 1)⟩
    exact exists_transpositionChain_of_orthChainF2_reindex hQ rfl v hv
  · simp only [show (2 * k) % 8 ≠ 0 by omega, show (2 * k) % 8 ≠ 6 by omega, ↓reduceIte]
    suffices hval : symEmbedBound (orthogonalGroup (QuadraticForm.stdPlusZMod2 k))
        (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 k)) = 2 * k - 1 + 1 by omega
    refine symEmbedBound_eq_of_chain_bounds hG ?_ ?_
    · have heq_prod :
          ((QuadraticForm.stdPlusZMod2 1).prod (permEvenForm (2 * (k - 1) + 1))).Equivalent Q :=
        ((QuadraticMap.Equivalent.refl _).prod
          (equivalent_permEvenForm_odd_plus (by omega) (Or.inl (by omega)))).trans
          ((equivOfIso (isometryEquivStdPlusSucc (k - 1)).symm).trans
            (by rw [show k - 1 + 1 = k by omega]; exact QuadraticMap.Equivalent.refl Q))
      obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv heq_prod
        (exists_orthChainF2_prod_stdPlusOne_permEvenForm (by omega) (by omega))
      exact exists_transpositionChain_of_orthChainF2_reindex hQ (by omega) v hv
    · rw [show 2 * k - 1 + 1 = 2 * k by omega]; intro c hc
      have heq1 := equivalent_permEvenForm_of_orthF2Chain_finrank hQ (by omega) (by simp) c hc
      have heq2 := equivalent_permEvenForm_odd_minus (by omega) (Or.inl hk4)
      have hne := QuadraticForm.not_equivalent_stdPlusZMod2_stdMinusZMod2 (k - 1)
      rw [show k - 1 + 1 = k by omega] at hne; exact hne (heq1.trans heq2)
  · simp only [show (2 * k) % 8 ≠ 0 by omega, show (2 * k) % 8 ≠ 6 by omega, ↓reduceIte]
    suffices hval : symEmbedBound (orthogonalGroup (QuadraticForm.stdPlusZMod2 k))
        (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 k)) = 2 * k - 1 + 1 by omega
    refine symEmbedBound_eq_of_chain_bounds hG ?_ ?_
    · have heq_prod :
          ((QuadraticForm.stdMinusZMod2 0).prod (permEvenForm (2 * (k - 1) + 1))).Equivalent Q :=
        ((QuadraticMap.Equivalent.refl _).prod
          (equivalent_permEvenForm_odd_minus (by omega) (Or.inl (by omega)))).trans
          (equivalent_stdMinusZero_prod_stdMinus.trans (by rw [show k - 1 - 1 + 2 = k by omega]))
      obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv heq_prod
        (exists_orthChainF2_prod_right _
          (exists_orthChainF2_permEvenForm_odd_add_one (by omega) (by omega)))
      exact exists_transpositionChain_of_orthChainF2_reindex hQ (by omega) v hv
    · rw [show 2 * k - 1 + 1 = 2 * k by omega]
      refine no_orthF2Chain_of_not_equiv_permEven_prod_stdPlusOne hQ (by omega) (by omega)
        (by simp) fun heq ↦ ?_
      have heq2 : ((permEvenForm (2 * (k - 1) + 1)).prod (QuadraticForm.stdPlusZMod2 1)).Equivalent
          (QuadraticForm.stdMinusZMod2 (k - 1)) :=
        ((equivalent_permEvenForm_odd_minus (by omega) (Or.inl (by omega))).prod
          (QuadraticMap.Equivalent.refl _)).trans
          (equivalent_stdMinus_prod_stdPlus.trans (equivalent_stdMinusZMod2_of_eq (by omega)))
      have heq' : ((permEvenForm (2 * (k - 1) + 1)).prod (QuadraticForm.stdPlusZMod2 1)).Equivalent
          (QuadraticForm.stdPlusZMod2 (k - 1 + 1)) := by
        rw [show k - 1 + 1 = k by omega]; exact heq.symm
      exact QuadraticForm.not_equivalent_stdPlusZMod2_stdMinusZMod2 (k - 1) (heq'.symm.trans heq2)
  · simp only [show (2 * k) % 8 = 6 by omega, ↓reduceIte]
    refine symEmbedBound_eq_of_chain_bounds hG ?_ (no_orthF2Chain_finrank_add_two hQ (by simp))
    obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv
      (equivalent_permEvenForm_odd_plus (by omega) (Or.inr hk4))
      (exists_orthChainF2_permEvenForm_odd_add_one hk (by omega))
    exact exists_transpositionChain_of_orthChainF2_reindex hQ rfl v hv

/-- **Proposition 7** (`arXiv:2203.10801`, lines 221–223): for every `1 ≤ k` (`n = 2 * k + 2 ≥ 4`),
the maximal symmetric subgroup bound $\varphi(O_{2k+2}^-(2))$ equals `2 * k + 3` when
`2 * k + 2 ≡ 4 [MOD 8]`, `2 * k + 4` when `2 * k + 2 ≡ 2 [MOD 8]`, and `2 * k + 2` when
`2 * k + 2 ≡ 0, 6 [MOD 8]`. -/
theorem symEmbedBound_orthMinusF2 {k : ℕ} (hk : 1 ≤ k) :
    symEmbedBound (orthogonalGroup (QuadraticForm.stdMinusZMod2 k))
      (orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 k)) =
      if (2 * k + 2) % 8 = 4 then 2 * k + 3
      else if (2 * k + 2) % 8 = 2 then 2 * k + 4
      else 2 * k + 2 := by
  let Q := QuadraticForm.stdMinusZMod2 k
  have hQ := QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate k
  have hG := isThreeTranspositionGroup_orthMinusF2 k
  have hm4 : (k + 1) % 4 < 4 := Nat.mod_lt (k + 1) (by decide)
  interval_cases hmod : (k + 1) % 4
  · simp only [show (2 * k + 2) % 8 ≠ 4 by omega, show (2 * k + 2) % 8 ≠ 2 by omega, ↓reduceIte]
    suffices hval : symEmbedBound (orthogonalGroup (QuadraticForm.stdMinusZMod2 k))
        (orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 k)) = 2 * k + 1 + 1 by omega
    refine symEmbedBound_eq_of_chain_bounds hG ?_ ?_
    · have heq_prod :
          ((QuadraticForm.stdMinusZMod2 0).prod (permEvenForm (2 * k + 1))).Equivalent Q :=
        ((QuadraticMap.Equivalent.refl _).prod
          (equivalent_permEvenForm_odd_plus (by omega) (Or.inr (by omega)))).trans
          (equivalent_stdMinus_prod_stdPlus.trans (equivalent_stdMinusZMod2_of_eq (by omega)))
      obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv heq_prod
        (exists_orthChainF2_prod_right _
          (exists_orthChainF2_permEvenForm_odd_add_one (by omega) (by omega)))
      exact exists_transpositionChain_of_orthChainF2_reindex hQ rfl v hv
    · refine fun c hc ↦ no_orthF2Chain_of_not_equiv_permEven_prod_stdPlusOne (m := k + 1) hQ
        (by omega) (by omega) (by simp; omega) (fun heq ↦ ?_) (fun i ↦ c ⟨i.1, by omega⟩)
        ⟨fun i ↦ hc.1 _, fun _ _ h ↦ Fin.ext (Fin.mk.inj (hc.2.1 h)),
         fun _ _ h ↦ hc.2.2 _ _ (fun h' ↦ h (Fin.ext (Fin.mk.inj h')))⟩
      rw [show k + 1 - 1 = k by omega] at heq
      have heq2 : ((permEvenForm (2 * k + 1)).prod (QuadraticForm.stdPlusZMod2 1)).Equivalent
          (QuadraticForm.stdPlusZMod2 (k + 1)) :=
        (((equivalent_permEvenForm_odd_plus (by omega) (Or.inr (by omega))).prod
          (QuadraticMap.Equivalent.refl _)).trans
          (equivOfIso (IsometryEquiv.prodComm (QuadraticForm.stdPlusZMod2 k)
            (QuadraticForm.stdPlusZMod2 1)))).trans
          (equivOfIso (isometryEquivStdPlusSucc k).symm)
      exact QuadraticForm.not_equivalent_stdPlusZMod2_stdMinusZMod2 k ((heq.trans heq2).symm)
  · simp only [show (2 * k + 2) % 8 = 2 by omega, ↓reduceIte]
    refine symEmbedBound_eq_of_chain_bounds hG ?_ (no_orthF2Chain_finrank_add_two hQ (by simp))
    obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv
      ((equivalent_permEvenForm_odd_minus (m := k + 1) (by omega) (Or.inl hmod)).trans
        (equivalent_stdMinusZMod2_of_eq (show k + 1 - 1 = k by omega)))
      (exists_orthChainF2_permEvenForm_odd_add_one (by omega) (by omega))
    exact exists_transpositionChain_of_orthChainF2_reindex hQ (by omega) v hv
  · simp only [show (2 * k + 2) % 8 = 4 by omega, ↓reduceIte]
    refine symEmbedBound_eq_of_chain_bounds hG ?_
      (no_orthF2Chain_of_finrank_four_mul (m := k + 1) hQ (by omega) (by omega) (by simp; omega))
    by_cases hm_eq : k = 1
    · obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv
        ((equivalent_permEvenForm_odd_minus (m := 2) (by omega) (Or.inr rfl)).trans
          (equivalent_stdMinusZMod2_of_eq (show 2 - 1 = k by omega)))
        ⟨permSwapVec 5, isOrthChainF2_permSwapVec 5⟩
      exact exists_transpositionChain_of_orthChainF2_reindex hQ (by omega) v hv
    · have heq_prod :
          ((permEvenForm 5).prod (permEvenForm (2 * (k - 1) + 1))).Equivalent Q :=
        ((equivalent_permEvenForm_odd_minus (m := 2) (by omega) (Or.inr rfl)).prod
          (equivalent_permEvenForm_odd_plus (by omega) (Or.inl (by omega)))).trans
          (equivalent_stdMinus_prod_stdPlus.trans
            (equivalent_stdMinusZMod2_of_eq (show 1 + (k - 1) = k by omega)))
      obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv heq_prod
        (exists_orthChainF2_glue_even_permEvenForm (by omega) (permSwapVec 5)
          (isOrthChainF2_permSwapVec 5) (by omega) (by omega))
      exact exists_transpositionChain_of_orthChainF2_reindex hQ (by omega) v hv
  · simp only [show (2 * k + 2) % 8 ≠ 4 by omega, show (2 * k + 2) % 8 ≠ 2 by omega, ↓reduceIte]
    refine symEmbedBound_eq_of_chain_bounds hG ?_ ?_
    · have heq_prod :
          ((QuadraticForm.stdPlusZMod2 1).prod (permEvenForm (2 * k + 1))).Equivalent Q :=
        ((QuadraticMap.Equivalent.refl _).prod
          (equivalent_permEvenForm_odd_minus (by omega) (Or.inr (by omega)))).trans
          (equivalent_stdPlusOne_prod_stdMinus.trans
            (equivalent_stdMinusZMod2_of_eq (show k - 1 + 1 = k by omega)))
      obtain ⟨v, hv⟩ := exists_orthChainF2_of_isometryEquiv heq_prod
        (exists_orthChainF2_prod_stdPlusOne_permEvenForm (by omega) (by omega))
      exact exists_transpositionChain_of_orthChainF2_reindex hQ rfl v hv
    · intro c hc
      let c' : Fin (2 * (k + 1)) → orthogonalGroup Q := fun i ↦ c ⟨i.1, by omega⟩
      have hc' : IsTranspositionChain (orthTransvectionSetF2 Q) c' :=
        ⟨fun i ↦ hc.1 _, fun i j hij ↦ Fin.ext (Fin.mk.inj (hc.2.1 hij)),
         fun i j hij ↦ hc.2.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))⟩
      have heq1 :=
        equivalent_permEvenForm_of_orthF2Chain_finrank hQ (by omega) (by simp; omega) c' hc'
      have heq2 := equivalent_permEvenForm_odd_plus (m := k + 1) (by omega) (Or.inr hmod)
      exact QuadraticForm.not_equivalent_stdPlusZMod2_stdMinusZMod2 k ((heq1.trans heq2).symm)

/-- **Proposition 8 (`O_2^+(2)`)** (`arXiv:2203.10801`, line 236): $\varphi(O_2^+(2)) = 2$. -/
theorem symEmbedBound_orthPlusF2_two :
    symEmbedBound (orthogonalGroup (QuadraticForm.stdPlusZMod2 1))
      (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 1)) = 2 := by
  let Q := QuadraticForm.stdPlusZMod2 1
  have hQ := QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate 1
  refine symEmbedBound_eq_of_chain_bounds isThreeTranspositionGroup_orthPlusF2_two ?_ ?_
  · exact exists_transpositionChain_of_orthChainF2_reindex hQ rfl
      (fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ZMod 2))
      ⟨fun i ↦ by fin_cases i; decide, fun i j _ ↦ Subsingleton.elim i j,
       fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · intro c hc; obtain ⟨v, hv, _⟩ := exists_vectors_of_isTranspositionChain_orthF2 hQ hc
    have h0 := hv.1 0; have h1 := hv.1 1
    have hne : v 0 ≠ v 1 := fun h ↦ absurd (hv.2.1 h) (by decide)
    obtain ⟨a0, b0, hv0⟩ : ∃ a0 b0, v 0 = ![a0, b0] := ⟨_, _, eq_vec2_zmod2 _⟩
    obtain ⟨a1, b1, hv1⟩ : ∃ a1 b1, v 1 = ![a1, b1] := ⟨_, _, eq_vec2_zmod2 _⟩
    rw [hv0] at h0 hne; rw [hv1] at h1 hne
    rcases zmod2_cases a0 with rfl | rfl <;> rcases zmod2_cases b0 with rfl | rfl
    all_goals first | exact absurd h0 (by decide) |
      (rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl <;>
       first | exact absurd h1 (by decide) | exact hne rfl)

/-- **Proposition 8 (`O_4^+(2)`)** (`arXiv:2203.10801`, line 237): $\varphi(O_4^+(2)) = 3$. -/
theorem symEmbedBound_orthPlusF2_four :
    symEmbedBound (orthogonalGroup (QuadraticForm.stdPlusZMod2 2))
      (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 2)) = 3 := by
  let Q := QuadraticForm.stdPlusZMod2 2
  have hQ := QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate 2
  refine symEmbedBound_eq_of_closure_laws
    (fun _ h ↦ by rcases h with ⟨v, hv, rfl⟩; exact orderOf_orthTransvectionF2 hQ v hv)
    (fun g _ hd ↦ conj_mem_orthTransvectionSetF2 Q g hd)
    (fun _ h₁ _ h₂ ↦ by
      rcases h₁ with ⟨v, hv, rfl⟩; rcases h₂ with ⟨u, hu, rfl⟩
      exact orderOf_orthTransvectionF2_mul_pos_and_le_three Q v u hv hu) ?_ ?_
  · exact exists_transpositionChain_of_orthChainF2_reindex hQ rfl
      (![![1, 1, 0, 0], ![1, 0, 1, 1]] : Fin 2 → Fin 4 → ZMod 2)
      ⟨fun i ↦ by fin_cases i <;> decide,
       fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide),
       fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide⟩
  · intro c hc; obtain ⟨v, hv, _⟩ := exists_vectors_of_isTranspositionChain_orthF2 hQ hc
    have hQ0 := hv.1 0; have hQ1 := hv.1 1; have hQ2 := hv.1 2
    have hB01 : Q.polarBilin (v 0) (v 1) = 1 := eq_one_of_ne_zero_zmod2 fun h0 ↦ by
      have := ((hv.2.2 0 1 (by decide)).mp h0).1; simp at this
    have hB12 : Q.polarBilin (v 1) (v 2) = 1 := eq_one_of_ne_zero_zmod2 fun h0 ↦ by
      have := ((hv.2.2 1 2 (by decide)).mp h0).1; simp at this
    have hB02 : Q.polarBilin (v 0) (v 2) = 0 := (hv.2.2 0 2 (by decide)).mpr ⟨by decide, by decide⟩
    have hne02 : v 0 ≠ v 2 := fun h ↦ absurd (hv.2.1 h) (by decide)
    obtain ⟨a0, b0, c0, d0, hv0⟩ : ∃ a0 b0 c0 d0, v 0 = ![a0, b0, c0, d0] :=
      ⟨_, _, _, _, eq_vec4_zmod2 _⟩
    obtain ⟨a1, b1, c1, d1, hv1⟩ : ∃ a1 b1 c1 d1, v 1 = ![a1, b1, c1, d1] :=
      ⟨_, _, _, _, eq_vec4_zmod2 _⟩
    obtain ⟨a2, b2, c2, d2, hv2⟩ : ∃ a2 b2 c2 d2, v 2 = ![a2, b2, c2, d2] :=
      ⟨_, _, _, _, eq_vec4_zmod2 _⟩
    rw [hv0] at hQ0 hB01 hB02 hne02; rw [hv1] at hQ1 hB01 hB12; rw [hv2] at hQ2 hB12 hB02 hne02
    rcases zmod2_cases a0 with rfl | rfl <;> rcases zmod2_cases b0 with rfl | rfl <;>
      rcases zmod2_cases c0 with rfl | rfl <;> rcases zmod2_cases d0 with rfl | rfl
    all_goals first
      | exact absurd hQ0 (by decide)
      | (rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl <;>
         rcases zmod2_cases c1 with rfl | rfl <;> rcases zmod2_cases d1 with rfl | rfl
         all_goals first
           | exact absurd hQ1 (by decide) | exact absurd hB01 (by decide)
           | (rcases zmod2_cases a2 with rfl | rfl <;> rcases zmod2_cases b2 with rfl | rfl <;>
              rcases zmod2_cases c2 with rfl | rfl <;> rcases zmod2_cases d2 with rfl | rfl
              all_goals first
                | exact absurd hQ2 (by decide) | exact absurd hB12 (by decide)
                | exact absurd hB02 (by decide) | exact hne02 rfl))

/-- **Proposition 8 (`O_2^-(2)`)** (`arXiv:2203.10801`, line 238): $\varphi(O_2^-(2)) = 3$. -/
theorem symEmbedBound_orthMinusF2_two :
    symEmbedBound (orthogonalGroup (QuadraticForm.stdMinusZMod2 0))
      (orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 0)) = 3 := by
  let Q := QuadraticForm.stdMinusZMod2 0
  have hQ := QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate 0
  refine symEmbedBound_eq_of_chain_bounds (isThreeTranspositionGroup_orthMinusF2 0) ?_ ?_
  · exact exists_transpositionChain_of_orthChainF2_reindex hQ rfl
      (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ZMod 2)
      ⟨fun i ↦ by fin_cases i <;> decide,
       fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide),
       fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide⟩
  · intro c hc; obtain ⟨v, hv, _⟩ := exists_vectors_of_isTranspositionChain_orthF2 hQ hc
    have hQ0 := hv.1 0; have hQ2 := hv.1 2
    have hB02 : Q.polarBilin (v 0) (v 2) = 0 := (hv.2.2 0 2 (by decide)).mpr ⟨by decide, by decide⟩
    have hne : v 0 ≠ v 2 := fun h ↦ absurd (hv.2.1 h) (by decide)
    obtain ⟨a0, b0, hv0⟩ : ∃ a0 b0, v 0 = ![a0, b0] := ⟨_, _, eq_vec2_zmod2 _⟩
    obtain ⟨a2, b2, hv2⟩ : ∃ a2 b2, v 2 = ![a2, b2] := ⟨_, _, eq_vec2_zmod2 _⟩
    rw [hv0] at hQ0 hB02 hne; rw [hv2] at hQ2 hB02 hne
    rcases zmod2_cases a0 with rfl | rfl <;> rcases zmod2_cases b0 with rfl | rfl
    all_goals first | exact absurd hQ0 (by decide) |
      (rcases zmod2_cases a2 with rfl | rfl <;> rcases zmod2_cases b2 with rfl | rfl <;>
       first | exact absurd hQ2 (by decide) | exact absurd hB02 (by decide) | exact hne rfl)

end ChainBoundsAndPropositions

end Papers.arxiv_2203_10801
