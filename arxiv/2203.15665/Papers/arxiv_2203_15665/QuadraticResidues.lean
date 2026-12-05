module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry D Rosen, Daniel Sarian, Susan
   Elizabeth Slome, "Generating the Group of Nonzero Elements of a Quadratic Extension of
   $\mathbb{F}_{p}$", arXiv:2203.15665, https://arxiv.org/abs/2203.15665. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.QuadraticResidue
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Quadratic Residues and the Norm Map on Quadratic Extensions of $\mathbb{F}_p$

This module formalizes Section 1 and the norm-surjectivity theory of Section 2 of Jerry D Rosen,
Daniel Sarian, and Susan Elizabeth Slome, *"Generating the Group of Nonzero Elements of a Quadratic
Extension of $\mathbb{F}_{p}$"*, `arXiv:2203.15665` (2022), using canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`ZMod.IsQuadResidue`, `ZMod.IsQuadNonresidue`, `ZMod.quadResidues`,
`ZMod.quadNonresidues`, `Subgroup.square`, `QuadraticAlgebra`, and `TauCeti.quadraticNormHom`).

## Main declarations

- `Papers.arxiv_2203_15665.isQuadResidue_intCast_iff_exists_sq`,
  `Papers.arxiv_2203_15665.isQuadNonresidue_intCast_iff_not_isSquare`,
  `Papers.arxiv_2203_15665.coe_mem_square_units_iff`: bridges connecting `ZMod.IsQuadResidue`,
  `ZMod.IsQuadNonresidue`, and `Subgroup.square (ZMod p)ˣ` to congruence modulo $p$.
- `Papers.arxiv_2203_15665.sqToSquare`,
  `Papers.arxiv_2203_15665.unitsQuotSqEquivSquare`,
  `Papers.arxiv_2203_15665.card_square_units`,
  `Papers.arxiv_2203_15665.card_quadResidues_via_hom`,
  `Papers.arxiv_2203_15665.card_quadNonresidues_via_hom`: counting the $(p - 1) / 2$ quadratic
  residues and $(p - 1) / 2$ quadratic nonresidues for an odd prime $p$ via the squaring
  homomorphism $\mathbb{F}_p^\times \to Q(p)$ with kernel $\{\pm 1\}$.
- `Papers.arxiv_2203_15665.legendreSym_eq_ite_isQuadResidue`,
  `Papers.arxiv_2203_15665.legendreSym_mul`,
  `Papers.arxiv_2203_15665.isQuadNonresidue_mul_of_isQuadResidue`,
  `Papers.arxiv_2203_15665.not_isPrimitiveRoot_of_mem_square_units`: piecewise Legendre symbol
  characterization, multiplicativity of the Legendre symbol, product of a residue and nonresidue,
  and non-primitivity of quadratic residues.
- `Papers.arxiv_2203_15665.QuadExt`, `Papers.arxiv_2203_15665.sqrtGen`,
  `Papers.arxiv_2203_15665.isCyclic_quadExt_units`,
  `Papers.arxiv_2203_15665.isQuadraticExtension_quadExt`,
  `Papers.arxiv_2203_15665.toMatrix_leftMul_quadExt`,
  `Papers.arxiv_2203_15665.algebraNorm_quadExt_eq`,
  `Papers.arxiv_2203_15665.coe_quadraticNormHom_apply`: the quadratic extension
  $\mathbb{F}_{p^2} = \mathbb{F}_p(\sqrt{n})$ modeled on
  `QuadraticAlgebra (ZMod p) (n : ZMod p) 0`, its cyclicity and degree-$2$ structure, its
  left-multiplication matrix, field norm $N(a + b\sqrt{n}) = a^2 - n b^2$, and the unit norm
  homomorphism `TauCeti.quadraticNormHom (n : ZMod p)`.
- `Papers.arxiv_2203_15665.quadraticNormHom_surjective`,
  `Papers.arxiv_2203_15665.card_ker_quadraticNormHom`: surjectivity of the norm map $N$ onto
  $\mathbb{F}_p^\times$ and the kernel cardinality $|\mathrm{Ker}\,N| = p + 1$.

## Source correspondence

- Source: Jerry D Rosen, Daniel Sarian, Susan Elizabeth Slome, *Generating the Group of Nonzero
  Elements of a Quadratic Extension of $\mathbb{F}_{p}$*, `arXiv:2203.15665` (`main.tex`).
- Section 1, Finite-field background (lines 115–126):
  `isCyclic_quadExt_units`, `isQuadraticExtension_quadExt`, `natCard_quadExt`,
  `natCard_quadExt_units`.
- Section 1, Definition 1 (lines 127–134): `isQuadResidue_intCast_iff_exists_sq`,
  `isQuadNonresidue_intCast_iff_not_isSquare`, `isQuadNonresidue_intCast_ne_zero_and_ne_one`,
  `coe_mem_square_units_iff`.
- Section 1, Proposition 2 (lines 139–152): `sqToSquare`, `sqToSquare_surjective`,
  `mem_ker_sqToSquare_iff`, `card_ker_sqToSquare`, `unitsQuotSqEquivSquare`,
  `two_mul_card_square_units`, `card_square_units`, `card_quadResidues_via_hom`,
  `card_quadNonresidues_via_hom`, `nonempty_quadNonresidues`.
- Section 1, Definition 3 & Proposition 4 (, lines 153–173):
  `legendreSym_eq_ite_isQuadResidue`, `legendreSym_mul`, `isQuadNonresidue_mul_of_isQuadResidue`,
  `mul_not_mem_square_units_of_mem`, `not_isPrimitiveRoot_of_mem_square_units`.
- Section 1, Field Norm & Example 5 (lines 175–197): `QuadExt`, `sqrtGen`,
  `leftMul_one_quadExt`, `leftMul_sqrtGen_quadExt`, `toMatrix_leftMul_quadExt`,
  `algebraNorm_quadExt_eq`, `coe_quadraticNormHom_apply`.
- Section 2, Proposition 6 (, lines 212–236):
  `exists_nat_pos_not_isSquare_mul`, `exists_sq_sub_not_isSquare`, `quadraticNormHom_surjective`.
- Section 2, Remark 7 (lines 237–239): `card_ker_quadraticNormHom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15665

section QuadraticResidues

/-- An integer $n$ is a unit quadratic residue modulo a prime $p$ iff $p \nmid n$ and
$n \equiv a^2 \pmod p$ for some $a \in \mathbb{Z}$. -/
theorem isQuadResidue_intCast_iff_exists_sq (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : ZMod p).IsQuadResidue ↔
      ¬ ((p : ℤ) ∣ n) ∧ ∃ a : ℤ, (n : ZMod p) = (a : ZMod p) ^ 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.isQuadResidue_iff, isUnit_iff_ne_zero, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd n p]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x.val : ℤ), ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hx, sq]
  · rintro ⟨a, ha⟩
    exact ⟨(a : ZMod p), by rw [ha, sq]⟩

/-- For a prime $p$, `(n : ZMod p).IsQuadNonresidue` is equivalent to `¬ IsSquare (n : ZMod p)`,
since $0 = 0^2$ is a square. -/
theorem isQuadNonresidue_intCast_iff_not_isSquare (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : ZMod p).IsQuadNonresidue ↔ ¬ IsSquare (n : ZMod p) := by
  rw [ZMod.isQuadNonresidue_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [isUnit_iff_ne_zero]
  intro h0
  exact h (h0 ▸ IsSquare.zero)

/-- Every quadratic nonresidue $n$ modulo a prime $p$ satisfies $n \not\equiv 0 \pmod p$ and
$n \not\equiv 1 \pmod p$. -/
theorem isQuadNonresidue_intCast_ne_zero_and_ne_one (p : ℕ) [Fact p.Prime] {n : ℤ}
    (hn : (n : ZMod p).IsQuadNonresidue) :
    (n : ZMod p) ≠ 0 ∧ (n : ZMod p) ≠ 1 := by
  rw [isQuadNonresidue_intCast_iff_not_isSquare] at hn
  exact ⟨fun h0 ↦ hn (h0 ▸ IsSquare.zero), fun h1 ↦ hn (h1 ▸ IsSquare.one)⟩

/-- For a prime $p$, a unit $x \in (\mathrm{ZMod}\,p)^\times$ lies in `Subgroup.square (ZMod p)ˣ`
iff `(x : ZMod p).IsQuadResidue`. -/
theorem coe_mem_square_units_iff (p : ℕ) [Fact p.Prime] (x : (ZMod p)ˣ) :
    x ∈ Subgroup.square (ZMod p)ˣ ↔ (x : ZMod p).IsQuadResidue := by
  rw [Subgroup.mem_square, ZMod.isQuadResidue_iff, and_iff_right x.isUnit]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y : ZMod p), rfl⟩
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ha
      exact x.ne_zero ha
    exact ⟨Units.mk0 a ha0, Units.ext ha⟩

/-- The squaring group homomorphism $f : \mathbb{F}_p^\times \to Q(p)$, $f(x) = x^2$, onto
the subgroup `Subgroup.square (ZMod p)ˣ` of quadratic residues. -/
def sqToSquare (p : ℕ) : (ZMod p)ˣ →* Subgroup.square (ZMod p)ˣ where
  toFun x := ⟨x ^ 2, Subgroup.mem_square.mpr ⟨x, sq x⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_pow]

/-- Evaluation of `sqToSquare p`. -/
@[simp]
theorem coe_sqToSquare_apply (p : ℕ) (x : (ZMod p)ˣ) :
    (sqToSquare p x : (ZMod p)ˣ) = x ^ 2 :=
  rfl

/-- The squaring homomorphism $f : \mathbb{F}_p^\times \to Q(p)$ is surjective. -/
theorem sqToSquare_surjective (p : ℕ) : Function.Surjective (sqToSquare p) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := Subgroup.mem_square.mp hy
  exact ⟨x, Subtype.ext (sq x)⟩

/-- The kernel of $f(x) = x^2$ on $\mathbb{F}_p^\times$ consists of $\{1, -1\}$. -/
theorem mem_ker_sqToSquare_iff (p : ℕ) [Fact p.Prime] (x : (ZMod p)ˣ) :
    x ∈ (sqToSquare p).ker ↔ x = 1 ∨ x = -1 := by
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, coe_sqToSquare_apply, OneMemClass.coe_one,
    Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg, sq_eq_one_iff]

/-- For an odd prime $p$, the kernel of $f(x) = x^2$ on $\mathbb{F}_p^\times$ has
cardinality $2$. -/
theorem card_ker_sqToSquare (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Nat.card (sqToSquare p).ker = 2 := by
  have hne : (1 : (ZMod p)ˣ) ≠ -1 := by
    intro h
    have hval := congrArg Units.val h
    simp only [Units.val_one, Units.val_neg] at hval
    have h2 : (2 : ZMod p) = 0 := by linear_combination hval
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h1 : (1 : (ZMod p)ˣ) ∈ (sqToSquare p).ker := (sqToSquare p).ker.one_mem
  have hm1 : (-1 : (ZMod p)ˣ) ∈ (sqToSquare p).ker :=
    (mem_ker_sqToSquare_iff p (-1)).mpr (Or.inr rfl)
  let e : Bool ≃ (sqToSquare p).ker :=
    { toFun := fun b ↦ if b then ⟨1, h1⟩ else ⟨-1, hm1⟩
      invFun := fun x ↦ decide (x.1 = 1)
      left_inv := fun b ↦ by
        cases b
        · simp [hne.symm]
        · simp
      right_inv := fun x ↦ by
        rcases (mem_ker_sqToSquare_iff p x.1).mp x.2 with hx | hx
        · ext; simp [hx]
        · ext; simp [hx, hne.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- By the First Isomorphism Theorem, $\mathbb{F}_p^\times / \{\pm 1\} \cong Q(p)$. -/
noncomputable def unitsQuotSqEquivSquare (p : ℕ) :
    (ZMod p)ˣ ⧸ (sqToSquare p).ker ≃* Subgroup.square (ZMod p)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective (sqToSquare p) (sqToSquare_surjective p)

/-- For an odd prime $p$, $2 \cdot |Q(p)| = p - 1$. -/
theorem two_mul_card_square_units (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    2 * Nat.card (Subgroup.square (ZMod p)ˣ) = p - 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 := Subgroup.card_mul_index (sqToSquare p).ker
  have hidx : (sqToSquare p).ker.index = Nat.card (Subgroup.square (ZMod p)ˣ) := by
    change Nat.card ((ZMod p)ˣ ⧸ (sqToSquare p).ker) = Nat.card (Subgroup.square (ZMod p)ˣ)
    exact Nat.card_congr (unitsQuotSqEquivSquare p).toEquiv
  rw [card_ker_sqToSquare p hp, hidx, Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    Fintype.card_units (ZMod p), ZMod.card p] at h1
  exact h1

/-- For an odd prime $p$, the subgroup $Q(p)$ of quadratic residues in $\mathbb{F}_p^\times$ has
cardinality $(p - 1) / 2$. -/
theorem card_square_units (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Nat.card (Subgroup.square (ZMod p)ˣ) = (p - 1) / 2 := by
  have h := two_mul_card_square_units p hp
  omega

/-- For an odd prime $p$, `(ZMod.quadResidues p).card = (p - 1) / 2`, proved from the
homomorphism isomorphism $\mathbb{F}_p^\times / \{\pm 1\} \cong Q(p)$. -/
theorem card_quadResidues_via_hom (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (ZMod.quadResidues p).card = (p - 1) / 2 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← card_square_units p hp, Nat.card_eq_fintype_card,
    ← Finset.card_univ (α := Subgroup.square (ZMod p)ˣ)]
  symm
  refine Finset.card_bij (fun x _ ↦ (x.1 : ZMod p)) ?_ ?_ ?_
  · intro x _
    exact ZMod.mem_quadResidues.mpr ((coe_mem_square_units_iff p x.1).mp x.2)
  · intro x _ y _ hxy
    exact Subtype.ext (Units.ext hxy)
  · intro z hz
    rw [ZMod.mem_quadResidues, ZMod.isQuadResidue_iff] at hz
    let u : (ZMod p)ˣ := hz.1.unit
    have hu : u ∈ Subgroup.square (ZMod p)ˣ :=
      (coe_mem_square_units_iff p u).mpr (ZMod.isQuadResidue_iff.mpr hz)
    exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩

/-- For an odd prime $p$, `(ZMod.quadNonresidues p).card = (p - 1) / 2`, deduced from
`(ZMod.quadResidues p).card + (ZMod.quadNonresidues p).card = p - 1`. -/
theorem card_quadNonresidues_via_hom (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (ZMod.quadNonresidues p).card = (p - 1) / 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsum := ZMod.card_quadResidues_add_card_quadNonresidues p
  change (ZMod.quadResidues p).card + (ZMod.quadNonresidues p).card = p.totient at hsum
  rw [card_quadResidues_via_hom p hp, Nat.totient_prime Fact.out] at hsum
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  omega

/-- Every odd prime $p$ admits at least one quadratic nonresidue in $\mathbb{F}_p^\times$. -/
theorem nonempty_quadNonresidues (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (ZMod.quadNonresidues p).Nonempty := by
  rw [← Finset.card_pos, card_quadNonresidues_via_hom p hp]
  omega

/-- Piecewise characterization of the Legendre symbol $\left(\frac{a}{p}\right)$ for $p \nmid a$. -/
theorem legendreSym_eq_ite_isQuadResidue (p : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : ¬ ((p : ℤ) ∣ a)) :
    legendreSym p a =
      @ite ℤ ((a : ZMod p).IsQuadResidue) (Classical.propDecidable _) 1 (-1) := by
  split_ifs with hres
  · exact (ZMod.isQuadResidue_intCast_iff_legendreSym_eq_one a).mp hres
  · rw [← ZMod.isQuadNonresidue_intCast_iff_legendreSym_eq_neg_one]
    have ha0 : (a : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ha
    exact ZMod.isQuadNonresidue_iff.mpr
      ⟨isUnit_iff_ne_zero.mpr ha0, fun hsq ↦ hres (ZMod.isQuadResidue_iff.mpr
        ⟨isUnit_iff_ne_zero.mpr ha0, hsq⟩)⟩

/-- Multiplicativity of the Legendre symbol:
$\left(\frac{ab}{p}\right) = \left(\frac{a}{p}\right)\left(\frac{b}{p}\right)$. -/
theorem legendreSym_mul (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    legendreSym p (a * b) = legendreSym p a * legendreSym p b :=
  legendreSym.mul p a b

/-- The product of a quadratic residue modulo $p$ and a quadratic nonresidue modulo $p$ is a
quadratic nonresidue modulo $p$, via multiplicativity of the Legendre symbol. -/
theorem isQuadNonresidue_mul_of_isQuadResidue (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (ha : (a : ZMod p).IsQuadResidue) (hb : (b : ZMod p).IsQuadNonresidue) :
    ((a * b : ℤ) : ZMod p).IsQuadNonresidue := by
  rw [ZMod.isQuadNonresidue_intCast_iff_legendreSym_eq_neg_one, legendreSym_mul,
    (ZMod.isQuadResidue_intCast_iff_legendreSym_eq_one a).mp ha,
    (ZMod.isQuadNonresidue_intCast_iff_legendreSym_eq_neg_one b).mp hb]
  norm_num

/-- Multiplying a quadratic residue in $\mathbb{F}_p^\times$ by a quadratic nonresidue in
$\mathbb{F}_p^\times$ yields a quadratic nonresidue. -/
theorem mul_not_mem_square_units_of_mem {p : ℕ} {x y : (ZMod p)ˣ}
    (hx : x ∈ Subgroup.square (ZMod p)ˣ) (hy : y ∉ Subgroup.square (ZMod p)ˣ) :
    x * y ∉ Subgroup.square (ZMod p)ˣ := by
  intro hxy
  apply hy
  have hxinv : x⁻¹ ∈ Subgroup.square (ZMod p)ˣ := (Subgroup.square (ZMod p)ˣ).inv_mem hx
  simpa using (Subgroup.square (ZMod p)ˣ).mul_mem hxinv hxy

/-- For an odd prime $p$, no quadratic residue in $\mathbb{F}_p^\times$ is a primitive root
modulo $p$. -/
theorem not_isPrimitiveRoot_of_mem_square_units (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {x : (ZMod p)ˣ} (hx : x ∈ Subgroup.square (ZMod p)ˣ) :
    ¬ IsPrimitiveRoot x (p - 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro hprim
  rw [Subgroup.mem_square] at hx
  rcases hx with ⟨y, rfl⟩
  have hpow : (y * y) ^ ((p - 1) / 2) = 1 := by
    have hdiv : 2 * ((p - 1) / 2) = p - 1 := by
      have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
      omega
    calc
      (y * y) ^ ((p - 1) / 2) = (y ^ 2) ^ ((p - 1) / 2) := by rw [sq]
      _ = y ^ (2 * ((p - 1) / 2)) := by rw [← pow_mul]
      _ = y ^ (p - 1) := by rw [hdiv]
      _ = y ^ Fintype.card (ZMod p)ˣ := by rw [Fintype.card_units (ZMod p), ZMod.card p]
      _ = 1 := pow_card_eq_one
  have hdvd : p - 1 ∣ (p - 1) / 2 := hprim.dvd_of_pow_eq_one _ hpow
  have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
  omega

end QuadraticResidues

section QuadraticExtensionAndNorm

/-- The quadratic extension $\mathbb{F}_{p^2} = \mathbb{F}_p(\sqrt{n})$ modeled canonically as
`QuadraticAlgebra (ZMod p) (n : ZMod p) 0`. -/
abbrev QuadExt (p : ℕ) (n : ℤ) : Type :=
  QuadraticAlgebra (ZMod p) (n : ZMod p) 0

/-- The distinguished generator $\sqrt{n} = \langle 0, 1 \rangle \in \mathbb{F}_p(\sqrt{n})$. -/
def sqrtGen (p : ℕ) (n : ℤ) : QuadExt p n :=
  QuadraticAlgebra.omega

/-- Real part of `sqrtGen p n`. -/
@[simp]
theorem re_sqrtGen (p : ℕ) (n : ℤ) : (sqrtGen p n).re = 0 :=
  rfl

/-- Imaginary part of `sqrtGen p n`. -/
@[simp]
theorem im_sqrtGen (p : ℕ) (n : ℤ) : (sqrtGen p n).im = 1 :=
  rfl

/-- The defining relation $(\sqrt{n})^2 = n$ in $\mathbb{F}_p(\sqrt{n})$. -/
@[simp]
theorem sqrtGen_sq (p : ℕ) (n : ℤ) :
    sqrtGen p n ^ 2 = algebraMap (ZMod p) (QuadExt p n) (n : ZMod p) := by
  ext <;> simp [sqrtGen, sq]

/-- Coordinate decomposition $u = a + b\sqrt{n}$ in $\mathbb{F}_p(\sqrt{n})$. -/
theorem quadExt_eq_add_mul_sqrtGen (p : ℕ) (n : ℤ) (u : QuadExt p n) :
    u = algebraMap (ZMod p) (QuadExt p n) u.re +
      algebraMap (ZMod p) (QuadExt p n) u.im * sqrtGen p n := by
  ext <;> simp [sqrtGen]

/-- The quadratic extension $\mathbb{F}_p(\sqrt{n})$ has $p^2$ elements. -/
theorem natCard_quadExt (p : ℕ) [Fact p.Prime] (n : ℤ) :
    Nat.card (QuadExt p n) = p ^ 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (QuadraticAlgebra.equivProd (n : ZMod p) 0), Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card, sq]

/-- When $n$ is a quadratic nonresidue modulo $p$, the unit group $\mathbb{F}_{p^2}^\times$ has
order $p^2 - 1$. -/
theorem natCard_quadExt_units (p : ℕ) [Fact p.Prime] (n : ℤ)
    [Fact (¬ IsSquare (n : ZMod p))] :
    Nat.card (QuadExt p n)ˣ = p ^ 2 - 1 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (QuadExt p n) :=
    Finite.of_equiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (n : ZMod p) 0).symm
  have : Fintype (QuadExt p n) := Fintype.ofFinite (QuadExt p n)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    natCard_quadExt]

/-- When $n$ is a quadratic nonresidue modulo $p$, $\mathbb{F}_p(\sqrt{n})$ is a finite field
whose multiplicative group $\mathbb{F}_{p^2}^\times$ is cyclic. -/
theorem isCyclic_quadExt_units (p : ℕ) [Fact p.Prime] (n : ℤ)
    [Fact (¬ IsSquare (n : ZMod p))] :
    IsCyclic (QuadExt p n)ˣ := by
  have : Finite (QuadExt p n) :=
    Finite.of_equiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (n : ZMod p) 0).symm
  infer_instance

/-- $\mathbb{F}_p(\sqrt{n})$ is a quadratic extension of $\mathbb{F}_p$ of degree $2$. -/
theorem isQuadraticExtension_quadExt (p : ℕ) [Fact p.Prime] (n : ℤ) :
    Algebra.IsQuadraticExtension (ZMod p) (QuadExt p n) :=
  inferInstance

/-- Left multiplication $T_u$ on $1$ gives $T_u(1) = a + b\sqrt{n}$. -/
theorem leftMul_one_quadExt (p : ℕ) (n : ℤ) (u : QuadExt p n) :
    u * 1 = algebraMap (ZMod p) (QuadExt p n) u.re +
      algebraMap (ZMod p) (QuadExt p n) u.im * sqrtGen p n := by
  rw [mul_one]
  exact quadExt_eq_add_mul_sqrtGen p n u

/-- Left multiplication $T_u$ on $\sqrt{n}$ gives $T_u(\sqrt{n}) = n b + a\sqrt{n}$. -/
theorem leftMul_sqrtGen_quadExt (p : ℕ) (n : ℤ) (u : QuadExt p n) :
    u * sqrtGen p n = algebraMap (ZMod p) (QuadExt p n) ((n : ZMod p) * u.im) +
      algebraMap (ZMod p) (QuadExt p n) u.re * sqrtGen p n := by
  ext <;> simp [sqrtGen]

/-- In the basis $(1, \sqrt{n})$, the matrix of $T_u(x) = u x$ is
$\begin{bmatrix} a & n b \\ b & a \end{bmatrix}$. -/
theorem toMatrix_leftMul_quadExt (p : ℕ) [Fact p.Prime] (n : ℤ) (u : QuadExt p n) :
    LinearMap.toMatrix (QuadraticAlgebra.basis (n : ZMod p) 0)
      (QuadraticAlgebra.basis (n : ZMod p) 0) (Algebra.lmul (ZMod p) (QuadExt p n) u) =
      !![u.re, (n : ZMod p) * u.im; u.im, u.re] := by
  have h := Algebra.leftMulMatrix_quadraticAlgebra u
  simpa [Algebra.leftMulMatrix, Algebra.lmul] using h

/-- The field norm $N_{\mathbb{F}_{p^2}/\mathbb{F}_p}(a + b\sqrt{n}) = \det T_{a + b\sqrt{n}}$
equals $a^2 - n b^2$. -/
theorem algebraNorm_quadExt_eq (p : ℕ) [Fact p.Prime] (n : ℤ) (u : QuadExt p n) :
    Algebra.norm (ZMod p) u = u.re ^ 2 - (n : ZMod p) * u.im ^ 2 := by
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  ring

/-- Explicit formula for `TauCeti.quadraticNormHom (n : ZMod p) u` in $\mathrm{ZMod}\,p$. -/
theorem coe_quadraticNormHom_apply (p : ℕ) (n : ℤ) (u : (QuadExt p n)ˣ) :
    ((TauCeti.quadraticNormHom (n : ZMod p) u : (ZMod p)ˣ) : ZMod p) =
      (u : QuadExt p n).re ^ 2 - (n : ZMod p) * (u : QuadExt p n).im ^ 2 := by
  rw [TauCeti.quadraticNormHom_apply, QuadraticAlgebra.norm_def]
  ring

/-- For an odd prime $p$ and any $w \in \mathbb{F}_p^\times$, there exists a positive integer
$k < p$ such that $w k$ is not a square in $\mathbb{F}_p$. -/
theorem exists_nat_pos_not_isSquare_mul (p : ℕ) [Fact p.Prime] (hp : 2 < p) {w : ZMod p}
    (hw : w ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ ¬ IsSquare (w * (k : ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨y, hy⟩ := nonempty_quadNonresidues p hp
  rw [ZMod.mem_quadNonresidues, ZMod.isQuadNonresidue_iff] at hy
  let x : ZMod p := y * w⁻¹
  have hy0 : y ≠ 0 := hy.1.ne_zero
  have hx0 : x ≠ 0 := mul_ne_zero hy0 (inv_ne_zero hw)
  have hkpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx0 ((ZMod.val_eq_zero x).mp h0)
  refine ⟨x.val, hkpos, ZMod.val_lt x, ?_⟩
  rw [ZMod.natCast_zmod_val]
  have hmul : w * x = y := by
    simp only [x]
    rw [mul_left_comm, mul_inv_cancel₀ hw, mul_one]
  rw [hmul]
  exact hy.2

/-- For an odd prime $p$ and a quadratic nonresidue $n$ modulo $p$, there exists
$c \in \mathbb{F}_p$ such that $c^2 - n$ is not a square in $\mathbb{F}_p$. -/
theorem exists_sq_sub_not_isSquare (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [hn : Fact (¬ IsSquare (n : ZMod p))] :
    ∃ c : ZMod p, ¬ IsSquare (c ^ 2 - (n : ZMod p)) := by
  classical
  have hn0 : (n : ZMod p) ≠ 0 := fun h0 ↦ hn.out (h0 ▸ IsSquare.zero)
  have hw : -(n : ZMod p) ≠ 0 := neg_ne_zero.mpr hn0
  have hex : ∃ k : ℕ, 0 < k ∧ ¬ IsSquare (-(n : ZMod p) * (k : ZMod p)) := by
    obtain ⟨k, hk0, _, hnsq⟩ := exists_nat_pos_not_isSquare_mul p hp hw
    exact ⟨k, hk0, hnsq⟩
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ ¬ IsSquare (-(n : ZMod p) * (k : ZMod p)) := Nat.find_spec hex
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_spec.1) with hk1 | hkgt
  · refine ⟨0, ?_⟩
    have hk_eq : k = 1 := hk1.symm
    have hnsq := hk_spec.2
    rw [hk_eq, Nat.cast_one, mul_one] at hnsq
    simpa [sub_eq_add_neg] using hnsq
  · have hpred_pos : 0 < k - 1 := by omega
    have hpred_lt : k - 1 < k := Nat.sub_lt hk_spec.1 Nat.zero_lt_one
    have hnot : ¬ (0 < k - 1 ∧ ¬ IsSquare (-(n : ZMod p) * ((k - 1 : ℕ) : ZMod p))) :=
      Nat.find_min hex hpred_lt
    push Not at hnot
    obtain ⟨c, hc⟩ := hnot hpred_pos
    refine ⟨c, ?_⟩
    have hk_cast : (k : ZMod p) = ((k - 1 : ℕ) : ZMod p) + 1 := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_spec.1).symm
      conv_lhs => rw [this]
      push_cast
      rfl
    have heq : c ^ 2 - (n : ZMod p) = -(n : ZMod p) * (k : ZMod p) := by
      rw [hk_cast, mul_add, mul_one, sq, ← hc, sub_eq_add_neg]
    rw [heq]
    exact hk_spec.2

/-- The norm homomorphism $N : \mathbb{F}_{p^2}^\times \to \mathbb{F}_p^\times$ is
surjective. -/
theorem quadraticNormHom_surjective (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [hn : Fact (¬ IsSquare (n : ZMod p))] :
    Function.Surjective (TauCeti.quadraticNormHom (n : ZMod p)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro y
  by_cases hy : y ∈ Subgroup.square (ZMod p)ˣ
  · rw [Subgroup.mem_square] at hy
    rcases hy with ⟨a, rfl⟩
    let u : (QuadExt p n)ˣ := Units.map (algebraMap (ZMod p) (QuadExt p n)).toMonoidHom a
    refine ⟨u, Units.ext ?_⟩
    simp [u, sq]
  · obtain ⟨c, hc⟩ := exists_sq_sub_not_isSquare p hp n
    have hd0 : c ^ 2 - (n : ZMod p) ≠ 0 := fun h0 ↦ hc (h0 ▸ IsSquare.zero)
    let dUnit : (ZMod p)ˣ := Units.mk0 (c ^ 2 - (n : ZMod p)) hd0
    have hd_nonres : dUnit ∉ Subgroup.square (ZMod p)ˣ := by
      rw [Subgroup.mem_square]
      rintro ⟨r, hr⟩
      exact hc ⟨(r : ZMod p), by
        change (dUnit : ZMod p) = (r : ZMod p) * (r : ZMod p)
        rw [hr, Units.val_mul]⟩
    let sqFinset : Finset (ZMod p)ˣ := Finset.univ.filter (· ∈ Subgroup.square (ZMod p)ˣ)
    let nsqFinset : Finset (ZMod p)ˣ := Finset.univ.filter (· ∉ Subgroup.square (ZMod p)ˣ)
    have hsub : sqFinset.image (· * dUnit) ⊆ nsqFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, mul_not_mem_square_units_of_mem hx.2 hd_nonres⟩
    have hinj : Set.InjOn (· * dUnit) (sqFinset : Set (ZMod p)ˣ) :=
      fun x₁ _ x₂ _ h ↦ mul_right_cancel h
    have hcard_sq : sqFinset.card = (p - 1) / 2 := by
      rw [← card_square_units p hp, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_nsq : nsqFinset.card = (p - 1) / 2 := by
      have hsum : sqFinset.card + nsqFinset.card = Fintype.card (ZMod p)ˣ := by
        simpa [sqFinset, nsqFinset] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)ˣ))
            (p := (· ∈ Subgroup.square (ZMod p)ˣ))
      rw [Fintype.card_units (ZMod p), ZMod.card p, hcard_sq] at hsum
      have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
      omega
    have hcard_eq : (sqFinset.image (· * dUnit)).card = nsqFinset.card := by
      rw [Finset.card_image_of_injOn hinj, hcard_sq, hcard_nsq]
    have himg : sqFinset.image (· * dUnit) = nsqFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hy_mem : y ∈ sqFinset.image (· * dUnit) := by
      rw [himg, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hy⟩
    rw [Finset.mem_image] at hy_mem
    rcases hy_mem with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Subgroup.mem_square] at hx
    rcases hx.2 with ⟨a, rfl⟩
    let u0 : QuadExt p n := ⟨(a : ZMod p) * c, (a : ZMod p)⟩
    have hu0 : u0 ≠ 0 := by
      intro h0
      have him : u0.im = 0 := congrArg QuadraticAlgebra.im h0
      exact a.ne_zero him
    refine ⟨Units.mk0 u0 hu0, Units.ext ?_⟩
    rw [coe_quadraticNormHom_apply]
    simp only [Units.val_mk0, u0, dUnit, Units.val_mul]
    ring

/-- By the First Isomorphism Theorem, $|\mathrm{Ker}\,N| = p + 1$. -/
theorem card_ker_quadraticNormHom (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [Fact (¬ IsSquare (n : ZMod p))] :
    Nat.card (TauCeti.quadraticNormHom (n : ZMod p)).ker = p + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 := Subgroup.card_mul_index (TauCeti.quadraticNormHom (n : ZMod p)).ker
  have hidx : (TauCeti.quadraticNormHom (n : ZMod p)).ker.index = Nat.card (ZMod p)ˣ := by
    change Nat.card ((QuadExt p n)ˣ ⧸ (TauCeti.quadraticNormHom (n : ZMod p)).ker) =
      Nat.card (ZMod p)ˣ
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (TauCeti.quadraticNormHom (n : ZMod p)) (quadraticNormHom_surjective p hp n)).toEquiv
  rw [hidx, natCard_quadExt_units p n, Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    Fintype.card_units (ZMod p), ZMod.card p] at h1
  have hp1 : 0 < p - 1 := by omega
  have hmul : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    zify [Nat.one_le_of_lt hp, Nat.one_le_pow 2 p (by omega)]
    ring
  rw [← hmul] at h1
  exact Nat.eq_of_mul_eq_mul_right hp1 h1

end QuadraticExtensionAndNorm

end Papers.arxiv_2203_15665
