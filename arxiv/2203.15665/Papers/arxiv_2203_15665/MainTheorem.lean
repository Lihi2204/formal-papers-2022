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

public import Papers.arxiv_2203_15665.QuadraticResidues
public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Generators of the Unit Group of a Quadratic Extension of $\mathbb{F}_p$

This module formalizes the kernel map $f(u) = u^2 / N(u)$, its surjectivity onto
$\mathrm{Ker}\,N$, the gcd lemma $\gcd(p - 1, p + 1) = 2$, and the main generator
characterization theorem of Section 2 of Jerry D Rosen, Daniel Sarian, and Susan Elizabeth Slome,
*"Generating the Group of Nonzero Elements of a Quadratic Extension of $\mathbb{F}_{p}$"*,
`arXiv:2203.15665` (2022), together with non-vacuity and sharpness witnesses on concrete
quadratic extensions $\mathbb{F}_p(\sqrt{n})$ covering both $p \equiv 1 \pmod 4$ and
$p \equiv 3 \pmod 4$.

## Main declarations

- `Papers.arxiv_2203_15665.baseUnitsHom`,
  `Papers.arxiv_2203_15665.quadraticNormHom_smul_base`: embedding of $\mathbb{F}_p^\times$
  into $\mathbb{F}_{p^2}^\times$ and homogeneity $N(c u) = c^2 N(u)$ for
  $c \in \mathbb{F}_p^\times$.
- `Papers.arxiv_2203_15665.sq_div_norm_mem_ker_quadraticNormHom`:
  $u^2 / N(u) \in \mathrm{Ker}\,N$ for every $u \in \mathbb{F}_{p^2}^\times$.
- `Papers.arxiv_2203_15665.homMulInv`: for group homomorphisms $g, h : G \to* H$ into a
  commutative group $H$, $x \mapsto g(x)(h(x))^{-1}$ is a group homomorphism.
- `Papers.arxiv_2203_15665.kernelMap`, `Papers.arxiv_2203_15665.ker_kernelMap`,
  `Papers.arxiv_2203_15665.kernelMap_surjective`: the map $f : \mathbb{F}_{p^2}^\times \to
  \mathrm{Ker}\,N$ given by $f(u) = u^2 / N(u)$, computation of its kernel as
  $\mathbb{F}_p^\times$, and surjectivity of $f$.
- `Papers.arxiv_2203_15665.gcd_pred_succ_eq_two`: $\gcd(p - 1, p + 1) = 2$ for an odd prime
  $p$.
- `Papers.arxiv_2203_15665.isGenerator_quadExt_iff`,
  `Papers.arxiv_2203_15665.isPrimitiveRoot_quadExt_iff`: the main theorem proving that
  $u \in \mathbb{F}_{p^2}^\times$ generates $\mathbb{F}_{p^2}^\times$ iff $N(u)$ generates
  $\mathbb{F}_p^\times$ and $f(u) = u^2 / N(u)$ generates $\mathrm{Ker}\,N$.
- `Papers.arxiv_2203_15665.isGenerator_mod_five_witness`,
  `Papers.arxiv_2203_15665.isGenerator_mod_seven_witness`,
  `Papers.arxiv_2203_15665.nonGenerator_normGen_kerFail_mod_five_example`,
  `Papers.arxiv_2203_15665.nonGenerator_kerGen_normFail_mod_seven_example`: non-vacuity and
  condition-independence witnesses on $\mathbb{F}_5(\sqrt{2})$ ($p \equiv 1 \pmod 4$) and
  $\mathbb{F}_7(\sqrt{-1})$ ($p \equiv 3 \pmod 4$).

## Source correspondence

- Source: Jerry D Rosen, Daniel Sarian, Susan Elizabeth Slome, *Generating the Group of Nonzero
  Elements of a Quadratic Extension of $\mathbb{F}_{p}$*, `arXiv:2203.15665` (`main.tex`).
- Section 2, Lemma 8 (, lines 241–251): `quadraticNormHom_smul_base`,
  `sq_div_norm_mem_ker_quadraticNormHom`.
- Section 2, Lemma 9 (, lines 252–263): `homMulInv`, `homMulInv_apply`.
- Section 2, Proposition 10 (, lines 264–283): `kernelMap`,
  `coe_kernelMap_apply`, `ker_kernelMap`, `card_quot_ker_kernelMap`, `kernelMap_surjective`.
- Section 2, Lemma 11 (, lines 284–291): `gcd_pred_succ_eq_two`.
- Section 2, Theorem 12 (, lines 293–345): `conjHom`,
  `baseUnits_quadraticNormHom_eq_mul_conjHom`, `coe_kernelMap_eq_div_conjHom`,
  `sq_eq_one_quadExt_iff`, `isGenerator_quadExt_iff`, `isPrimitiveRoot_quadExt_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15665

open scoped QuadraticAlgebra

section KernelMap

/-- Homomorphism embedding $\mathbb{F}_p^\times$ into $\mathbb{F}_{p^2}^\times$. -/
def baseUnitsHom (p : ℕ) (n : ℤ) : (ZMod p)ˣ →* (QuadExt p n)ˣ :=
  Units.map (algebraMap (ZMod p) (QuadExt p n)).toMonoidHom

/-- Coercion of `baseUnitsHom p n c` to `QuadExt p n`. -/
@[simp]
theorem coe_baseUnitsHom_apply (p : ℕ) (n : ℤ) (c : (ZMod p)ˣ) :
    ((baseUnitsHom p n c : (QuadExt p n)ˣ) : QuadExt p n) =
      algebraMap (ZMod p) (QuadExt p n) (c : ZMod p) :=
  rfl

/-- `baseUnitsHom p n` is injective. -/
theorem baseUnitsHom_injective (p : ℕ) (n : ℤ) :
    Function.Injective (baseUnitsHom p n) := by
  intro a b hab
  ext
  have hval := congrArg (fun x : (QuadExt p n)ˣ ↦ (x : QuadExt p n)) hab
  exact QuadraticAlgebra.algebraMap_injective hval

/-- Homogeneity of the norm on $\mathbb{F}_{p^2}^\times$: $N(c u) = c^2 N(u)$ for
$c \in \mathbb{F}_p^\times$. -/
theorem quadraticNormHom_smul_base (p : ℕ) (n : ℤ) (c : (ZMod p)ˣ) (u : (QuadExt p n)ˣ) :
    TauCeti.quadraticNormHom (n : ZMod p) (baseUnitsHom p n c * u) =
      c ^ 2 * TauCeti.quadraticNormHom (n : ZMod p) u := by
  rw [map_mul]
  congr 1
  ext
  rw [coe_quadraticNormHom_apply]
  simp [sq]

/-- For every $u \in \mathbb{F}_{p^2}^\times$, $u^2 / N(u) \in \mathrm{Ker}\,N$. -/
theorem sq_div_norm_mem_ker_quadraticNormHom (p : ℕ) (n : ℤ) (u : (QuadExt p n)ˣ) :
    u ^ 2 * (baseUnitsHom p n (TauCeti.quadraticNormHom (n : ZMod p) u))⁻¹ ∈
      (TauCeti.quadraticNormHom (n : ZMod p)).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow]
  have hbase :
      TauCeti.quadraticNormHom (n : ZMod p)
        (baseUnitsHom p n (TauCeti.quadraticNormHom (n : ZMod p) u)) =
      (TauCeti.quadraticNormHom (n : ZMod p) u) ^ 2 := by
    ext
    rw [coe_quadraticNormHom_apply]
    simp [sq]
  rw [hbase, mul_inv_cancel]

/-- For group homomorphisms $g, h : G \to* H$ into a commutative group $H$, the map
$x \mapsto g(x) (h(x))^{-1}$ is a group homomorphism. -/
def homMulInv {G H : Type*} [Group G] [CommGroup H] (g h : G →* H) : G →* H where
  toFun x := g x * (h x)⁻¹
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, mul_inv]
    exact mul_mul_mul_comm (g x) (g y) (h x)⁻¹ (h y)⁻¹

/-- Evaluation of `homMulInv`. -/
@[simp]
theorem homMulInv_apply {G H : Type*} [Group G] [CommGroup H] (g h : G →* H) (x : G) :
    homMulInv g h x = g x * (h x)⁻¹ :=
  rfl

/-- The kernel map $f : \mathbb{F}_{p^2}^\times \to \mathrm{Ker}\,N$ given by
$f(u) = u^2 / N(u)$. -/
noncomputable def kernelMap (p : ℕ) (n : ℤ) :
    (QuadExt p n)ˣ →* (TauCeti.quadraticNormHom (n : ZMod p)).ker where
  toFun u := ⟨u ^ 2 * (baseUnitsHom p n (TauCeti.quadraticNormHom (n : ZMod p) u))⁻¹,
    sq_div_norm_mem_ker_quadraticNormHom p n u⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := by
    ext1
    exact (homMulInv (powMonoidHom 2 : (QuadExt p n)ˣ →* (QuadExt p n)ˣ)
      ((baseUnitsHom p n).comp (TauCeti.quadraticNormHom (n : ZMod p)))).map_mul u v

/-- Evaluation of `kernelMap p n u` as a unit in $\mathbb{F}_{p^2}^\times$. -/
@[simp]
theorem coe_kernelMap_apply (p : ℕ) (n : ℤ) (u : (QuadExt p n)ˣ) :
    (kernelMap p n u : (QuadExt p n)ˣ) =
      u ^ 2 * (baseUnitsHom p n (TauCeti.quadraticNormHom (n : ZMod p) u))⁻¹ :=
  rfl

/-- For an odd prime $p$ and a quadratic nonresidue $n$, the kernel of $f(u) = u^2 / N(u)$ is
precisely the embedded subgroup $\mathbb{F}_p^\times \le \mathbb{F}_{p^2}^\times$. -/
theorem ker_kernelMap (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [hn : Fact (¬ IsSquare (n : ZMod p))] :
    (kernelMap p n).ker = (baseUnitsHom p n).range := by
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hu
    have hu_eq : u ^ 2 = baseUnitsHom p n (TauCeti.quadraticNormHom (n : ZMod p) u) := by
      have h1 : (kernelMap p n u : (QuadExt p n)ˣ) = 1 := congrArg Subtype.val hu
      rw [coe_kernelMap_apply] at h1
      exact mul_inv_eq_one.mp h1
    have hval := congrArg (fun x : (QuadExt p n)ˣ ↦ (x : QuadExt p n)) hu_eq
    have hre := congrArg QuadraticAlgebra.re hval
    have hnorm := coe_quadraticNormHom_apply p n u
    have hre' : (u : QuadExt p n).re ^ 2 + (n : ZMod p) * (u : QuadExt p n).im ^ 2 =
        (u : QuadExt p n).re ^ 2 - (n : ZMod p) * (u : QuadExt p n).im ^ 2 := by
      simpa [coe_baseUnitsHom_apply, hnorm, sq, mul_assoc] using hre
    have htwo_mul : 2 * ((n : ZMod p) * (u : QuadExt p n).im ^ 2) = 0 := by
      linear_combination hre'
    have htwo_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hnim : (n : ZMod p) * (u : QuadExt p n).im ^ 2 = 0 :=
      (mul_eq_zero.mp htwo_mul).resolve_left htwo_ne
    have hn0 : (n : ZMod p) ≠ 0 := fun h0 ↦ hn.out (h0 ▸ IsSquare.zero)
    have him2 : (u : QuadExt p n).im ^ 2 = 0 := (mul_eq_zero.mp hnim).resolve_left hn0
    have him0 : (u : QuadExt p n).im = 0 := sq_eq_zero_iff.mp him2
    have hre0 : (u : QuadExt p n).re ≠ 0 := by
      intro hr0
      apply u.ne_zero
      ext
      · exact hr0
      · exact him0
    refine ⟨Units.mk0 (u : QuadExt p n).re hre0, Units.ext ?_⟩
    ext
    · simp
    · simpa using him0.symm
  · rintro ⟨a, rfl⟩
    ext1
    rw [coe_kernelMap_apply, ← map_pow]
    have hnorm : TauCeti.quadraticNormHom (n : ZMod p) (baseUnitsHom p n a) = a ^ 2 := by
      ext
      rw [coe_quadraticNormHom_apply]
      simp [sq]
    rw [hnorm, mul_inv_cancel]
    rfl

/-- The quotient $\mathbb{F}_{p^2}^\times / \mathrm{Ker}\,f$ has cardinality $p + 1$. -/
theorem card_quot_ker_kernelMap (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [Fact (¬ IsSquare (n : ZMod p))] :
    Nat.card ((QuadExt p n)ˣ ⧸ (kernelMap p n).ker) = p + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 := Subgroup.card_mul_index (kernelMap p n).ker
  have hker_card : Nat.card (kernelMap p n).ker = p - 1 := by
    rw [ker_kernelMap p hp n]
    have e : (ZMod p)ˣ ≃ (baseUnitsHom p n).range :=
      Equiv.ofBijective (baseUnitsHom p n).rangeRestrict
        ⟨fun a b hab ↦ baseUnitsHom_injective p n (congrArg Subtype.val hab),
          (baseUnitsHom p n).rangeRestrict_surjective⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units (ZMod p), ZMod.card p]
  have hidx : (kernelMap p n).ker.index = Nat.card ((QuadExt p n)ˣ ⧸ (kernelMap p n).ker) := rfl
  rw [hker_card, hidx, natCard_quadExt_units p n] at h1
  have hp1 : 0 < p - 1 := by omega
  have hmul : (p - 1) * (p + 1) = p ^ 2 - 1 := by
    zify [Nat.one_le_of_lt hp, Nat.one_le_pow 2 p (by omega)]
    ring
  rw [← hmul] at h1
  exact Nat.eq_of_mul_eq_mul_left hp1 h1

/-- The kernel map $f : \mathbb{F}_{p^2}^\times \to \mathrm{Ker}\,N$ given by
$f(u) = u^2 / N(u)$ is surjective. -/
theorem kernelMap_surjective (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [Fact (¬ IsSquare (n : ZMod p))] :
    Function.Surjective (kernelMap p n) := by
  have hcard_range : Nat.card (kernelMap p n).range =
      Nat.card (TauCeti.quadraticNormHom (n : ZMod p)).ker := by
    have e := QuotientGroup.quotientKerEquivRange (kernelMap p n)
    rw [← Nat.card_congr e.toEquiv, card_quot_ker_kernelMap p hp n,
      card_ker_quadraticNormHom p hp n]
  have : Finite (TauCeti.quadraticNormHom (n : ZMod p)).ker := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have : Finite (QuadExt p n) :=
      Finite.of_equiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (n : ZMod p) 0).symm
    infer_instance
  have htop : (kernelMap p n).range = ⊤ :=
    Subgroup.eq_top_of_card_eq (kernelMap p n).range hcard_range
  intro y
  have hy : y ∈ (kernelMap p n).range := htop ▸ Subgroup.mem_top y
  exact MonoidHom.mem_range.mp hy

end KernelMap

section MainTheorem

/-- If $p$ is an odd prime, then $\gcd(p - 1, p + 1) = 2$. -/
theorem gcd_pred_succ_eq_two (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Nat.gcd (p - 1) (p + 1) = 2 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have h2dvd : 2 ∣ Nat.gcd (p - 1) (p + 1) := Nat.dvd_gcd (by omega) (by omega)
  have hdvd2 : Nat.gcd (p - 1) (p + 1) ∣ 2 := by
    have h1 : Nat.gcd (p - 1) (p + 1) ∣ p - 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (p - 1) (p + 1) ∣ p + 1 := Nat.gcd_dvd_right _ _
    have hsub : Nat.gcd (p - 1) (p + 1) ∣ (p + 1) - (p - 1) := Nat.dvd_sub h2 h1
    have hdiff : (p + 1) - (p - 1) = 2 := by omega
    rwa [hdiff] at hsub
  exact Nat.dvd_antisymm hdvd2 h2dvd

/-- Conjugation automorphism $\hat{u} = a - b\sqrt{n}$ on $\mathbb{F}_{p^2}^\times$. -/
def conjHom (p : ℕ) (n : ℤ) : (QuadExt p n)ˣ →* (QuadExt p n)ˣ :=
  Units.map QuadraticAlgebra.starAlgEquiv.toRingEquiv.toMonoidHom

/-- Evaluation of `conjHom p n u` in $\mathbb{F}_{p^2}$. -/
@[simp]
theorem coe_conjHom_apply (p : ℕ) (n : ℤ) (u : (QuadExt p n)ˣ) :
    ((conjHom p n u : (QuadExt p n)ˣ) : QuadExt p n) = star (u : QuadExt p n) :=
  rfl

/-- $N(u) = u \hat{u}$ inside $\mathbb{F}_{p^2}^\times$. -/
theorem baseUnits_quadraticNormHom_eq_mul_conjHom (p : ℕ) (n : ℤ) (u : (QuadExt p n)ˣ) :
    baseUnitsHom p n (TauCeti.quadraticNormHom (n : ZMod p) u) = u * conjHom p n u := by
  ext1
  rw [coe_baseUnitsHom_apply, TauCeti.quadraticNormHom_apply]
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star (u : QuadExt p n)

/-- $f(u) = u / \hat{u}$ inside $\mathbb{F}_{p^2}^\times$. -/
theorem coe_kernelMap_eq_div_conjHom (p : ℕ) (n : ℤ) (u : (QuadExt p n)ˣ) :
    (kernelMap p n u : (QuadExt p n)ˣ) = u * (conjHom p n u)⁻¹ := by
  rw [coe_kernelMap_apply, baseUnits_quadraticNormHom_eq_mul_conjHom, mul_inv, sq,
    ← mul_assoc (u * u) u⁻¹, mul_inv_cancel_right]

/-- For an odd prime $p$ and quadratic nonresidue $n$, any $v \in \mathbb{F}_{p^2}^\times$ with
$v^2 = 1$ satisfies $v = \pm 1$. -/
theorem sq_eq_one_quadExt_iff (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [hn : Fact (¬ IsSquare (n : ZMod p))] (v : (QuadExt p n)ˣ) :
    v ^ 2 = 1 ↔ v = 1 ∨ v = -1 := by
  constructor
  · intro hv
    have hv' : (v : QuadExt p n) ^ 2 = 1 := congrArg Units.val hv
    have hre : (v : QuadExt p n).re ^ 2 + (n : ZMod p) * (v : QuadExt p n).im ^ 2 = 1 := by
      have h := congrArg QuadraticAlgebra.re hv'
      simpa [sq, mul_assoc] using h
    have him : 2 * (v : QuadExt p n).re * (v : QuadExt p n).im = 0 := by
      have h := congrArg QuadraticAlgebra.im hv'
      have him_eq : (v : QuadExt p n).re * (v : QuadExt p n).im +
          (v : QuadExt p n).im * (v : QuadExt p n).re +
          0 * (v : QuadExt p n).im * (v : QuadExt p n).im = 0 := by
        simpa [sq] using h
      linear_combination him_eq
    have htwo_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have him' : (v : QuadExt p n).re * (v : QuadExt p n).im = 0 := by
      rw [mul_assoc] at him
      exact (mul_eq_zero.mp him).resolve_left htwo_ne
    rcases mul_eq_zero.mp him' with hre0 | him0
    · rw [hre0, zero_pow two_ne_zero, zero_add] at hre
      exfalso
      have hs0 : (v : QuadExt p n).im ≠ 0 := by
        intro hs
        rw [hs, zero_pow two_ne_zero, mul_zero] at hre
        exact zero_ne_one hre
      have hn_sq : IsSquare (n : ZMod p) := by
        refine ⟨((v : QuadExt p n).im)⁻¹, ?_⟩
        rw [← sq]
        field_simp [hs0]
        linear_combination hre
      exact hn.out hn_sq
    · rw [him0, zero_pow two_ne_zero, mul_zero, add_zero] at hre
      rcases sq_eq_one_iff.mp hre with hr1 | hrm1
      · left
        ext1
        ext <;> simp [hr1, him0]
      · right
        ext1
        ext <;> simp [hrm1, him0]
  · rintro (rfl | rfl) <;> simp

/-- **Main Theorem**: Suppose $p$ is an odd prime and $n$ is a quadratic nonresidue modulo $p$.
Then $u \in \mathbb{F}_{p^2}^\times$ generates $\mathbb{F}_{p^2}^\times$ if and only if
$N(u)$ generates $\mathbb{F}_p^\times$ and $f(u) = u^2 / N(u)$ generates $\mathrm{Ker}\,N$. -/
theorem isGenerator_quadExt_iff (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [hn : Fact (¬ IsSquare (n : ZMod p))] (u : (QuadExt p n)ˣ) :
    Subgroup.zpowers u = ⊤ ↔
      Subgroup.zpowers (TauCeti.quadraticNormHom (n : ZMod p) u) = ⊤ ∧
      Subgroup.zpowers (kernelMap p n u) = ⊤ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (QuadExt p n) :=
    Finite.of_equiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (n : ZMod p) 0).symm
  have : Finite (QuadExt p n)ˣ := inferInstance
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  constructor
  · intro hu
    refine ⟨(Subgroup.eq_top_iff' _).mpr fun y ↦ ?_, (Subgroup.eq_top_iff' _).mpr fun y ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := quadraticNormHom_surjective p hp n y
      have hv : v ∈ Subgroup.zpowers u := hu.symm ▸ Subgroup.mem_top v
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      exact (map_zpow (TauCeti.quadraticNormHom (n : ZMod p)) u k).symm
    · obtain ⟨v, rfl⟩ := kernelMap_surjective p hp n y
      have hv : v ∈ Subgroup.zpowers u := hu.symm ▸ Subgroup.mem_top v
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, (map_zpow (kernelMap p n) u k).symm⟩
  · rintro ⟨hnorm_gen, hker_gen⟩
    have hord_norm : orderOf (TauCeti.quadraticNormHom (n : ZMod p) u) = p - 1 := by
      rw [orderOf_eq_card_of_zpowers_eq_top hnorm_gen, Nat.card_eq_fintype_card,
        Fintype.card_units (ZMod p), ZMod.card p]
    have hord_ker : orderOf (kernelMap p n u) = p + 1 := by
      rw [orderOf_eq_card_of_zpowers_eq_top hker_gen, card_ker_quadraticNormHom p hp n]
    have hcard_u : Nat.card (QuadExt p n)ˣ = p ^ 2 - 1 := natCard_quadExt_units p n
    have hord_dvd_total : orderOf u ∣ p ^ 2 - 1 := by
      rw [← hcard_u]
      exact orderOf_dvd_natCard u
    have hord_norm_dvd : p - 1 ∣ orderOf u := by
      rw [← hord_norm, orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one, map_one]
    have hord_ker_dvd : p + 1 ∣ orderOf u := by
      rw [← hord_ker, orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one, map_one]
    have hlcm_dvd : Nat.lcm (p - 1) (p + 1) ∣ orderOf u :=
      Nat.lcm_dvd hord_norm_dvd hord_ker_dvd
    have hlcm_eq : Nat.lcm (p - 1) (p + 1) = (p ^ 2 - 1) / 2 := by
      have hmul_lcm := Nat.gcd_mul_lcm (p - 1) (p + 1)
      rw [gcd_pred_succ_eq_two p hp] at hmul_lcm
      have hsq_sub : (p - 1) * (p + 1) = p ^ 2 - 1 := by
        zify [Nat.one_le_of_lt hp, Nat.one_le_pow 2 p (by omega)]
        ring
      rw [hsq_sub] at hmul_lcm
      omega
    rw [hlcm_eq] at hlcm_dvd
    have hp_sq_ge : 9 ≤ p ^ 2 := by
      have hp3 : 3 ≤ p := hp
      nlinarith
    have hhalf_pos : 0 < (p ^ 2 - 1) / 2 := by omega
    have hord_cases : orderOf u = (p ^ 2 - 1) / 2 ∨ orderOf u = p ^ 2 - 1 := by
      rcases hlcm_dvd with ⟨t, ht⟩
      have ht_pos : 0 < t := by
        rcases eq_or_ne t 0 with rfl | ht0
        · exfalso
          have hpos := orderOf_pos u
          omega
        · exact Nat.pos_of_ne_zero ht0
      have h2dvd_prod : 2 ∣ p ^ 2 - 1 := by
        have hsq_sub : (p - 1) * (p + 1) = p ^ 2 - 1 := by
          zify [Nat.one_le_of_lt hp, Nat.one_le_pow 2 p (by omega)]
          ring
        rw [← hsq_sub]
        exact dvd_mul_of_dvd_left (by omega) _
      have ht_le : t ≤ 2 := by
        have hle := Nat.le_of_dvd (by omega) hord_dvd_total
        rw [ht] at hle
        have hmul2 : ((p ^ 2 - 1) / 2) * 2 = p ^ 2 - 1 := Nat.div_mul_cancel h2dvd_prod
        nlinarith
      interval_cases t
      · left; simpa using ht
      · right; rw [ht]; exact Nat.div_mul_cancel h2dvd_prod
    have hord_eq : orderOf u = p ^ 2 - 1 := by
      rcases hord_cases with hhalf | hfull
      · exfalso
        have h4dvd : 4 ∣ p ^ 2 - 1 := by
          have hsq_sub : (p - 1) * (p + 1) = p ^ 2 - 1 := by
            zify [Nat.one_le_of_lt hp, Nat.one_le_pow 2 p (by omega)]
            ring
          rw [← hsq_sub]
          have h2a : 2 ∣ p - 1 := by omega
          have h2b : 2 ∣ p + 1 := by omega
          rcases h2a with ⟨a, ha⟩
          rcases h2b with ⟨b, hb⟩
          refine ⟨a * b, ?_⟩
          rw [ha, hb]
          ring
        set m := (p ^ 2 - 1) / 4 with hm_def
        have h2m : 2 * m = (p ^ 2 - 1) / 2 := by omega
        let v : (QuadExt p n)ˣ := u ^ m
        have hv_sq : v ^ 2 = 1 := by
          change (u ^ m) ^ 2 = 1
          rw [← pow_mul, mul_comm, h2m, ← hhalf, pow_orderOf_eq_one]
        have hv_pm : v = 1 ∨ v = -1 := (sq_eq_one_quadExt_iff p hp n v).mp hv_sq
        have hconj_v : conjHom p n v = v := by
          rcases hv_pm with hv1 | hvm1
          · rw [hv1, map_one]
          · rw [hvm1]
            ext1; ext <;> simp
        have hconj_pow : conjHom p n u ^ m = u ^ m := by
          simpa [v, map_pow] using hconj_v
        have hnorm_m : TauCeti.quadraticNormHom (n : ZMod p) u ^ m = 1 := by
          apply baseUnitsHom_injective p n
          rw [map_pow, baseUnits_quadraticNormHom_eq_mul_conjHom, mul_pow, hconj_pow, ← pow_two,
            ← pow_mul, mul_comm, h2m, ← hhalf, pow_orderOf_eq_one, map_one]
        have hker_m : kernelMap p n u ^ m = 1 := by
          ext1
          rw [OneMemClass.coe_one, Subgroup.coe_pow, coe_kernelMap_eq_div_conjHom, mul_pow,
            inv_pow, hconj_pow, mul_inv_cancel]
        have hdiv4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hdiv4 with hmod1 | hmod3
        · obtain ⟨q, hq⟩ : ∃ q, p - 1 = 4 * q := ⟨(p - 1) / 4, by omega⟩
          have hm_eq : m = q * (p + 1) := by
            have hsq_sub : (p - 1) * (p + 1) = p ^ 2 - 1 := by
              zify [Nat.one_le_of_lt hp, Nat.one_le_pow 2 p (by omega)]
              ring
            have h4eq : p ^ 2 - 1 = 4 * (q * (p + 1)) := by rw [← hsq_sub, hq]; ring
            omega
          have hsq_norm : TauCeti.quadraticNormHom (n : ZMod p) u ^ (p + 1) =
              TauCeti.quadraticNormHom (n : ZMod p) u ^ 2 := by
            have hpow_p : TauCeti.quadraticNormHom (n : ZMod p) u ^ (p - 1) = 1 := by
              rw [← hord_norm, pow_orderOf_eq_one]
            calc
              TauCeti.quadraticNormHom (n : ZMod p) u ^ (p + 1)
                  = TauCeti.quadraticNormHom (n : ZMod p) u ^ ((p - 1) + 2) := by congr 1; omega
              _ = TauCeti.quadraticNormHom (n : ZMod p) u ^ (p - 1) *
                    TauCeti.quadraticNormHom (n : ZMod p) u ^ 2 := pow_add _ _ _
              _ = TauCeti.quadraticNormHom (n : ZMod p) u ^ 2 := by rw [hpow_p, one_mul]
          have hnorm_half : TauCeti.quadraticNormHom (n : ZMod p) u ^ ((p - 1) / 2) = 1 := by
            have hpow_eq : TauCeti.quadraticNormHom (n : ZMod p) u ^ m =
                TauCeti.quadraticNormHom (n : ZMod p) u ^ ((p - 1) / 2) := by
              rw [hm_eq, mul_comm, pow_mul, hsq_norm, ← pow_mul]
              congr 1
              omega
            rwa [hpow_eq] at hnorm_m
          have hdvd_half : orderOf (TauCeti.quadraticNormHom (n : ZMod p) u) ∣ (p - 1) / 2 :=
            orderOf_dvd_of_pow_eq_one hnorm_half
          rw [hord_norm] at hdvd_half
          have hle_half : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd_half
          omega
        · obtain ⟨q, hq⟩ : ∃ q, p + 1 = 4 * q := ⟨(p + 1) / 4, by omega⟩
          have hm_eq : m = (p - 1) * q := by
            have hsq_sub : (p - 1) * (p + 1) = p ^ 2 - 1 := by
              zify [Nat.one_le_of_lt hp, Nat.one_le_pow 2 p (by omega)]
              ring
            have h4eq : p ^ 2 - 1 = 4 * ((p - 1) * q) := by rw [← hsq_sub, hq]; ring
            omega
          have hsq_ker : kernelMap p n u ^ (p - 1) = (kernelMap p n u)⁻¹ ^ 2 := by
            have hpow_p : kernelMap p n u ^ (p + 1) = 1 := by
              rw [← hord_ker, pow_orderOf_eq_one]
            calc
              kernelMap p n u ^ (p - 1)
                  = kernelMap p n u ^ (p - 1) *
                      (kernelMap p n u ^ 2 * (kernelMap p n u)⁻¹ ^ 2) := by
                      rw [← mul_pow, mul_inv_cancel, one_pow, mul_one]
              _ = (kernelMap p n u ^ (p - 1) * kernelMap p n u ^ 2) *
                    (kernelMap p n u)⁻¹ ^ 2 := by
                    rw [mul_assoc]
              _ = kernelMap p n u ^ ((p - 1) + 2) * (kernelMap p n u)⁻¹ ^ 2 := by
                    rw [← pow_add]
              _ = kernelMap p n u ^ (p + 1) * (kernelMap p n u)⁻¹ ^ 2 := by
                    congr 2; omega
              _ = (kernelMap p n u)⁻¹ ^ 2 := by rw [hpow_p, one_mul]
          have hker_half : kernelMap p n u ^ ((p + 1) / 2) = 1 := by
            have hpow_eq : kernelMap p n u ^ m = (kernelMap p n u)⁻¹ ^ ((p + 1) / 2) := by
              rw [hm_eq, pow_mul, hsq_ker, ← pow_mul]
              congr 1
              omega
            rw [hpow_eq, inv_pow, inv_eq_one] at hker_m
            exact hker_m
          have hdvd_half : orderOf (kernelMap p n u) ∣ (p + 1) / 2 :=
            orderOf_dvd_of_pow_eq_one hker_half
          rw [hord_ker] at hdvd_half
          have hle_half : p + 1 ≤ (p + 1) / 2 := Nat.le_of_dvd (by omega) hdvd_half
          omega
      · exact hfull
    exact Subgroup.eq_top_of_card_eq (Subgroup.zpowers u) (by
      rw [Nat.card_zpowers, hord_eq, hcard_u])

/-- Primitive-root formulation of `isGenerator_quadExt_iff`. -/
theorem isPrimitiveRoot_quadExt_iff (p : ℕ) [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    [Fact (¬ IsSquare (n : ZMod p))] (u : (QuadExt p n)ˣ) :
    IsPrimitiveRoot u (p ^ 2 - 1) ↔
      IsPrimitiveRoot (TauCeti.quadraticNormHom (n : ZMod p) u) (p - 1) ∧
      IsPrimitiveRoot (kernelMap p n u) (p + 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (QuadExt p n) :=
    Finite.of_equiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (n : ZMod p) 0).symm
  have : Finite (QuadExt p n)ˣ := inferInstance
  have : Finite (TauCeti.quadraticNormHom (n : ZMod p)).ker := inferInstance
  have h1 : IsPrimitiveRoot u (p ^ 2 - 1) ↔ Subgroup.zpowers u = ⊤ := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · intro ⟨_, hdvd⟩
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, natCard_quadExt_units p n]
      exact Nat.dvd_antisymm (natCard_quadExt_units p n ▸ orderOf_dvd_natCard u)
        (hdvd (orderOf u) (pow_orderOf_eq_one u))
    · intro hz
      have hord : orderOf u = p ^ 2 - 1 := by
        rw [orderOf_eq_card_of_zpowers_eq_top hz, natCard_quadExt_units p n]
      rw [← hord]
      exact ⟨pow_orderOf_eq_one u, fun l hl ↦ orderOf_dvd_of_pow_eq_one hl⟩
  have h2 : IsPrimitiveRoot (TauCeti.quadraticNormHom (n : ZMod p) u) (p - 1) ↔
      Subgroup.zpowers (TauCeti.quadraticNormHom (n : ZMod p) u) = ⊤ := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · intro ⟨_, hdvd⟩
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, Nat.card_eq_fintype_card, Fintype.card_units (ZMod p), ZMod.card p]
      have hdvd1 : orderOf (TauCeti.quadraticNormHom (n : ZMod p) u) ∣ p - 1 := by
        have hc := orderOf_dvd_natCard (TauCeti.quadraticNormHom (n : ZMod p) u)
        rwa [Nat.card_eq_fintype_card, Fintype.card_units (ZMod p), ZMod.card p] at hc
      exact Nat.dvd_antisymm hdvd1
        (hdvd (orderOf (TauCeti.quadraticNormHom (n : ZMod p) u)) (pow_orderOf_eq_one _))
    · intro hz
      have hord : orderOf (TauCeti.quadraticNormHom (n : ZMod p) u) = p - 1 := by
        rw [orderOf_eq_card_of_zpowers_eq_top hz, Nat.card_eq_fintype_card,
          Fintype.card_units (ZMod p), ZMod.card p]
      rw [← hord]
      exact ⟨pow_orderOf_eq_one _, fun l hl ↦ orderOf_dvd_of_pow_eq_one hl⟩
  have h3 : IsPrimitiveRoot (kernelMap p n u) (p + 1) ↔
      Subgroup.zpowers (kernelMap p n u) = ⊤ := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · intro ⟨_, hdvd⟩
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, card_ker_quadraticNormHom p hp n]
      exact Nat.dvd_antisymm (card_ker_quadraticNormHom p hp n ▸ orderOf_dvd_natCard _)
        (hdvd (orderOf (kernelMap p n u)) (pow_orderOf_eq_one _))
    · intro hz
      have hord : orderOf (kernelMap p n u) = p + 1 := by
        rw [orderOf_eq_card_of_zpowers_eq_top hz, card_ker_quadraticNormHom p hp n]
      rw [← hord]
      exact ⟨pow_orderOf_eq_one _, fun l hl ↦ orderOf_dvd_of_pow_eq_one hl⟩
  rw [h1, h2, h3]
  exact isGenerator_quadExt_iff p hp n u

end MainTheorem

section ConcreteWitnesses

private def genFive : (QuadExt 5 2)ˣ :=
  ⟨⟨1, 2⟩, ⟨2, 1⟩, by ext <;> decide, by ext <;> decide⟩

private def genSeven : (QuadExt 7 (-1))ˣ :=
  ⟨⟨2, 1⟩, ⟨6, 4⟩, by ext <;> decide, by ext <;> decide⟩

private def nonGenKerFailFive : (QuadExt 5 2)ˣ :=
  ⟨⟨0, 2⟩, ⟨0, 4⟩, by ext <;> decide, by ext <;> decide⟩

private def nonGenNormFailSeven : (QuadExt 7 (-1))ˣ :=
  ⟨⟨2, 4⟩, ⟨5, 4⟩, by ext <;> decide, by ext <;> decide⟩

private lemma prime_five : Nat.Prime 5 := by decide

private lemma prime_seven : Nat.Prime 7 := by decide

private lemma not_isSquare_two_zmod_five : ¬ IsSquare ((2 : ℤ) : ZMod 5) := by decide

private lemma not_isSquare_neg_one_zmod_seven : ¬ IsSquare ((-1 : ℤ) : ZMod 7) := by decide

private lemma zmod5_three_inv : (3 : ZMod 5) * 2 = 1 := by decide
private lemma zmod5_two_mul_three : (2 : ZMod 5) * 3 = 1 := by decide
private lemma zmod7_five_inv : (5 : ZMod 7) * 3 = 1 := by decide
private lemma zmod7_three_mul_five : (3 : ZMod 7) * 5 = 1 := by decide
private lemma zmod7_six_sq : (6 : ZMod 7) * 6 = 1 := by decide

private lemma zmod5_unit3_ord :
    orderOf (⟨3, 2, zmod5_three_inv, zmod5_two_mul_three⟩ : (ZMod 5)ˣ) = 4 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  interval_cases m <;> decide

private lemma zmod5_unit2_ord :
    orderOf (⟨2, 3, zmod5_two_mul_three, zmod5_three_inv⟩ : (ZMod 5)ˣ) = 4 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  interval_cases m <;> decide

private lemma zmod7_unit5_ord :
    orderOf (⟨5, 3, zmod7_five_inv, zmod7_three_mul_five⟩ : (ZMod 7)ˣ) = 6 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  interval_cases m <;> decide

private lemma zmod7_unit6_sq :
    (⟨6, 6, zmod7_six_sq, zmod7_six_sq⟩ : (ZMod 7)ˣ) ^ 2 = 1 := by decide

private lemma quadExt52_33_pow6 : (⟨3, 3⟩ : QuadExt 5 2) ^ 6 = 1 := by ext <;> decide

private lemma quadExt52_33_pow_ne {m : ℕ} (hm0 : 0 < m) (hm6 : m < 6) :
    (⟨3, 3⟩ : QuadExt 5 2) ^ m ≠ 1 := by
  interval_cases m <;> decide

private lemma quadExt7n1_25_pow8 : (⟨2, 5⟩ : QuadExt 7 (-1)) ^ 8 = 1 := by ext <;> decide

private lemma quadExt7n1_25_pow_ne {m : ℕ} (hm0 : 0 < m) (hm8 : m < 8) :
    (⟨2, 5⟩ : QuadExt 7 (-1)) ^ m ≠ 1 := by
  interval_cases m <;> decide

private lemma quadExt52_40_pow2 : (⟨4, 0⟩ : QuadExt 5 2) ^ 2 = 1 := by ext <;> decide

private lemma quadExt52_40_ne_one : (⟨4, 0⟩ : QuadExt 5 2) ≠ 1 := by decide

private lemma quadExt7n1_55_pow8 : (⟨5, 5⟩ : QuadExt 7 (-1)) ^ 8 = 1 := by ext <;> decide

private lemma quadExt7n1_55_pow_ne {m : ℕ} (hm0 : 0 < m) (hm8 : m < 8) :
    (⟨5, 5⟩ : QuadExt 7 (-1)) ^ m ≠ 1 := by
  interval_cases m <;> decide

private lemma quadExt7n1_55_ne_one : (⟨5, 5⟩ : QuadExt 7 (-1)) ≠ 1 := by decide

private lemma norm_genFive :
    TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) genFive =
      ⟨3, 2, zmod5_three_inv, zmod5_two_mul_three⟩ := by
  ext
  rw [coe_quadraticNormHom_apply]
  decide

private lemma ker_genFive :
    ((kernelMap 5 2 genFive : (QuadExt 5 2)ˣ) : QuadExt 5 2) = ⟨3, 3⟩ := by
  rw [coe_kernelMap_apply, Units.val_mul, Units.val_pow_eq_pow_val, ← map_inv,
    coe_baseUnitsHom_apply, norm_genFive]
  ext <;> decide

private lemma norm_genSeven :
    TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) genSeven =
      ⟨5, 3, zmod7_five_inv, zmod7_three_mul_five⟩ := by
  ext
  rw [coe_quadraticNormHom_apply]
  decide

private lemma ker_genSeven :
    ((kernelMap 7 (-1) genSeven : (QuadExt 7 (-1))ˣ) : QuadExt 7 (-1)) = ⟨2, 5⟩ := by
  rw [coe_kernelMap_apply, Units.val_mul, Units.val_pow_eq_pow_val, ← map_inv,
    coe_baseUnitsHom_apply, norm_genSeven]
  ext <;> decide

private lemma norm_nonGenKerFailFive :
    TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) nonGenKerFailFive =
      ⟨2, 3, zmod5_two_mul_three, zmod5_three_inv⟩ := by
  ext
  rw [coe_quadraticNormHom_apply]
  decide

private lemma ker_nonGenKerFailFive :
    ((kernelMap 5 2 nonGenKerFailFive : (QuadExt 5 2)ˣ) : QuadExt 5 2) = ⟨4, 0⟩ := by
  rw [coe_kernelMap_apply, Units.val_mul, Units.val_pow_eq_pow_val, ← map_inv,
    coe_baseUnitsHom_apply, norm_nonGenKerFailFive]
  ext <;> decide

private lemma norm_nonGenNormFailSeven :
    TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) nonGenNormFailSeven =
      ⟨6, 6, zmod7_six_sq, zmod7_six_sq⟩ := by
  ext
  rw [coe_quadraticNormHom_apply]
  decide

private lemma ker_nonGenNormFailSeven :
    ((kernelMap 7 (-1) nonGenNormFailSeven : (QuadExt 7 (-1))ˣ) : QuadExt 7 (-1)) = ⟨5, 5⟩ := by
  rw [coe_kernelMap_apply, Units.val_mul, Units.val_pow_eq_pow_val, ← map_inv,
    coe_baseUnitsHom_apply, norm_nonGenNormFailSeven]
  ext <;> decide

private lemma coe_pow_ne_one_of_quadExt_ne {p : ℕ} {n : ℤ}
    (k : (TauCeti.quadraticNormHom (n : ZMod p)).ker) {v : QuadExt p n}
    (hk : ((k : (QuadExt p n)ˣ) : QuadExt p n) = v) {m : ℕ} (hm : v ^ m ≠ 1) :
    k ^ m ≠ 1 := by
  intro h1
  apply hm
  have hval := congrArg (fun x : (TauCeti.quadraticNormHom (n : ZMod p)).ker ↦
    ((x : (QuadExt p n)ˣ) : QuadExt p n)) h1
  simpa [hk] using hval

/-- Intended-domain witness for $p = 5 \equiv 1 \pmod 4$, $n = 2$: $u = 1 + 2\sqrt{2}$ has
$N(u) = 3$ (a primitive root mod $5$) and $f(u) = 3 + 3\sqrt{2}$ generates $\mathrm{Ker}\,N$ of
order $6$, so $u$ generates $\mathbb{F}_{25}^\times$. -/
theorem isGenerator_mod_five_witness :
    ∃ u : (QuadExt 5 2)ˣ,
      Subgroup.zpowers u = ⊤ ∧
      Subgroup.zpowers (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) u) = ⊤ ∧
      Subgroup.zpowers (kernelMap 5 2 u) = ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have : Fact (¬ IsSquare ((2 : ℤ) : ZMod 5)) := ⟨not_isSquare_two_zmod_five⟩
  have : Finite (QuadExt 5 2) :=
    Finite.of_equiv (ZMod 5 × ZMod 5) (QuadraticAlgebra.equivProd (2 : ZMod 5) 0).symm
  have : Finite (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5)).ker := inferInstance
  have hnorm_ord : orderOf (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) genFive) = 4 := by
    rw [norm_genFive]
    exact zmod5_unit3_ord
  have hker_ord : orderOf (kernelMap 5 2 genFive) = 6 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, fun m hm hm0 ↦ ?_⟩
    · ext1; ext1
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, ker_genFive]
      exact quadExt52_33_pow6
    · exact coe_pow_ne_one_of_quadExt_ne _ ker_genFive (quadExt52_33_pow_ne hm0 hm)
  have hnorm_gen : Subgroup.zpowers (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) genFive) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hnorm_ord, Nat.card_eq_fintype_card, Fintype.card_units (ZMod 5),
      ZMod.card 5]
  have hker_gen : Subgroup.zpowers (kernelMap 5 2 genFive) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hker_ord, card_ker_quadraticNormHom 5 (by omega) 2]
  exact ⟨genFive, (isGenerator_quadExt_iff 5 (by omega) 2 genFive).mpr ⟨hnorm_gen, hker_gen⟩,
    hnorm_gen, hker_gen⟩

/-- Intended-domain witness for $p = 7 \equiv 3 \pmod 4$, $n = -1$:
$u = 2 + \sqrt{-1} \in \mathbb{F}_7(\sqrt{-1})^\times$ has $N(u) = 5$ generating
$\mathbb{F}_7^\times$ and $f(u) = 2 + 5\sqrt{-1}$ generating $\mathrm{Ker}\,N$ of order $8$,
so $u$ generates $\mathbb{F}_{49}^\times$. -/
theorem isGenerator_mod_seven_witness :
    ∃ u : (QuadExt 7 (-1))ˣ,
      Subgroup.zpowers u = ⊤ ∧
      Subgroup.zpowers (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) u) = ⊤ ∧
      Subgroup.zpowers (kernelMap 7 (-1) u) = ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨prime_seven⟩
  have : Fact (¬ IsSquare ((-1 : ℤ) : ZMod 7)) := ⟨not_isSquare_neg_one_zmod_seven⟩
  have : Finite (QuadExt 7 (-1)) :=
    Finite.of_equiv (ZMod 7 × ZMod 7) (QuadraticAlgebra.equivProd ((-1 : ℤ) : ZMod 7) 0).symm
  have : Finite (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7)).ker := inferInstance
  have hnorm_ord : orderOf (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) genSeven) = 6 := by
    rw [norm_genSeven]
    exact zmod7_unit5_ord
  have hker_ord : orderOf (kernelMap 7 (-1) genSeven) = 8 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, fun m hm hm0 ↦ ?_⟩
    · ext1; ext1
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, ker_genSeven]
      exact quadExt7n1_25_pow8
    · exact coe_pow_ne_one_of_quadExt_ne _ ker_genSeven (quadExt7n1_25_pow_ne hm0 hm)
  have hnorm_gen :
      Subgroup.zpowers (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) genSeven) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hnorm_ord, Nat.card_eq_fintype_card, Fintype.card_units (ZMod 7),
      ZMod.card 7]
  have hker_gen : Subgroup.zpowers (kernelMap 7 (-1) genSeven) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hker_ord, card_ker_quadraticNormHom 7 (by omega) (-1)]
  exact ⟨genSeven, (isGenerator_quadExt_iff 7 (by omega) (-1) genSeven).mpr ⟨hnorm_gen, hker_gen⟩,
    hnorm_gen, hker_gen⟩

/-- Sharpness witness on $\mathbb{F}_5(\sqrt{2})$: $u = 2\sqrt{2} \notin \mathbb{F}_5^\times$
has $N(u) = 2$ generating $\mathbb{F}_5^\times$, yet $f(u) = -1$ has order $2 \ne 6$, so $f(u)$
does not generate $\mathrm{Ker}\,N$ and $u$ does not generate $\mathbb{F}_{25}^\times$. -/
theorem nonGenerator_normGen_kerFail_mod_five_example :
    ∃ u : (QuadExt 5 2)ˣ, u ∉ (baseUnitsHom 5 2).range ∧
      Subgroup.zpowers (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) u) = ⊤ ∧
      Subgroup.zpowers (kernelMap 5 2 u) ≠ ⊤ ∧
      Subgroup.zpowers u ≠ ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have : Fact (¬ IsSquare ((2 : ℤ) : ZMod 5)) := ⟨not_isSquare_two_zmod_five⟩
  have : Finite (QuadExt 5 2) :=
    Finite.of_equiv (ZMod 5 × ZMod 5) (QuadraticAlgebra.equivProd (2 : ZMod 5) 0).symm
  have : Finite (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5)).ker := inferInstance
  have hnorm_ord :
      orderOf (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) nonGenKerFailFive) = 4 := by
    rw [norm_nonGenKerFailFive]
    exact zmod5_unit2_ord
  have hnorm_gen :
      Subgroup.zpowers (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5) nonGenKerFailFive) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hnorm_ord, Nat.card_eq_fintype_card, Fintype.card_units (ZMod 5),
      ZMod.card 5]
  have hker_pow2 : kernelMap 5 2 nonGenKerFailFive ^ 2 = 1 := by
    ext1; ext1
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, ker_nonGenKerFailFive]
    exact quadExt52_40_pow2
  have hker_ne : Subgroup.zpowers (kernelMap 5 2 nonGenKerFailFive) ≠ ⊤ := by
    intro hgen
    have hord_le : orderOf (kernelMap 5 2 nonGenKerFailFive) ≤ 2 :=
      orderOf_le_of_pow_eq_one (by decide) hker_pow2
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, card_ker_quadraticNormHom 5 (by omega) 2] at hord_le
    omega
  refine ⟨nonGenKerFailFive, ?_, hnorm_gen, hker_ne, ?_⟩
  · intro hmem
    rw [← ker_kernelMap 5 (by omega) 2, MonoidHom.mem_ker] at hmem
    have hv := congrArg (fun x : (TauCeti.quadraticNormHom ((2 : ℤ) : ZMod 5)).ker ↦
      ((x : (QuadExt 5 2)ˣ) : QuadExt 5 2)) hmem
    rw [ker_nonGenKerFailFive] at hv
    exact quadExt52_40_ne_one hv
  · intro hgen
    exact hker_ne ((isGenerator_quadExt_iff 5 (by omega) 2 nonGenKerFailFive).mp hgen).2

/-- Sharpness witness on $\mathbb{F}_7(\sqrt{-1})$: $u = 2 + 4\sqrt{-1} \notin \mathbb{F}_7^\times$
has $f(u) = 5 + 5\sqrt{-1}$ generating $\mathrm{Ker}\,N$ of order $8$, yet $N(u) = -1$ has order
$2 \ne 6$, so $N(u)$ does not generate $\mathbb{F}_7^\times$ and $u$ does not generate
$\mathbb{F}_{49}^\times$. -/
theorem nonGenerator_kerGen_normFail_mod_seven_example :
    ∃ u : (QuadExt 7 (-1))ˣ, u ∉ (baseUnitsHom 7 (-1)).range ∧
      Subgroup.zpowers (kernelMap 7 (-1) u) = ⊤ ∧
      Subgroup.zpowers (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) u) ≠ ⊤ ∧
      Subgroup.zpowers u ≠ ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨prime_seven⟩
  have : Fact (¬ IsSquare ((-1 : ℤ) : ZMod 7)) := ⟨not_isSquare_neg_one_zmod_seven⟩
  have : Finite (QuadExt 7 (-1)) :=
    Finite.of_equiv (ZMod 7 × ZMod 7) (QuadraticAlgebra.equivProd ((-1 : ℤ) : ZMod 7) 0).symm
  have : Finite (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7)).ker := inferInstance
  have hker_ord : orderOf (kernelMap 7 (-1) nonGenNormFailSeven) = 8 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, fun m hm hm0 ↦ ?_⟩
    · ext1; ext1
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, ker_nonGenNormFailSeven]
      exact quadExt7n1_55_pow8
    · exact coe_pow_ne_one_of_quadExt_ne _ ker_nonGenNormFailSeven (quadExt7n1_55_pow_ne hm0 hm)
  have hker_gen : Subgroup.zpowers (kernelMap 7 (-1) nonGenNormFailSeven) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hker_ord, card_ker_quadraticNormHom 7 (by omega) (-1)]
  have hnorm_pow2 : TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) nonGenNormFailSeven ^ 2 = 1 := by
    rw [norm_nonGenNormFailSeven]
    exact zmod7_unit6_sq
  have hnorm_ne :
      Subgroup.zpowers (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) nonGenNormFailSeven) ≠ ⊤ := by
    intro hgen
    have hord_le : orderOf (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7) nonGenNormFailSeven) ≤ 2 :=
      orderOf_le_of_pow_eq_one (by decide) hnorm_pow2
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, Nat.card_eq_fintype_card,
      Fintype.card_units (ZMod 7), ZMod.card 7] at hord_le
    omega
  refine ⟨nonGenNormFailSeven, ?_, hker_gen, hnorm_ne, ?_⟩
  · intro hmem
    rw [← ker_kernelMap 7 (by omega) (-1), MonoidHom.mem_ker] at hmem
    have hv := congrArg (fun x : (TauCeti.quadraticNormHom ((-1 : ℤ) : ZMod 7)).ker ↦
      ((x : (QuadExt 7 (-1))ˣ) : QuadExt 7 (-1))) hmem
    rw [ker_nonGenNormFailSeven] at hv
    exact quadExt7n1_55_ne_one hv
  · intro hgen
    exact hnorm_ne ((isGenerator_quadExt_iff 7 (by omega) (-1) nonGenNormFailSeven).mp hgen).1

end ConcreteWitnesses

end Papers.arxiv_2203_15665
