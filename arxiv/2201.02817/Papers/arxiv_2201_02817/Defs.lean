module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Bovdi, V. P. Shchedryk, "Generating
   solutions of a linear equation and structure of elements of the Zelisko group II",
   arXiv:2201.02817, https://arxiv.org/abs/2201.02817. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.UnimodularRow.AlmostStableRangeExt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.RingTheory.Int.Basic

/-!
# Zelisko Group, Generating Solutions, and Introductory Quotient Theory

This module formalizes the foundational definitions, cited prerequisite theorems, and Example 1
from Section 1 of V. A. Bovdi and V. P. Shchedryk (`arXiv:2201.02817v1`, lines 59–128).

## Main declarations

- `zeliskoGroup`: the Zelisko subgroup $\mathbf{G}_\Phi \le \mathrm{GL}_n(R)$ of invertible
  matrices $H$ admitting $S \in \mathrm{GL}_n(R)$ with $H \Phi = \Phi S$, together with
  `zeliskoGroup_carrier_def` and `mem_zeliskoGroup_iff`.
- `IsGeneratingSolution`: generating solutions of a linear equation $a x = b$ in a commutative
  monoid or ring, together with `isGeneratingSolution_def`, `isGeneratingSolution_iff`, and basic
  divisibility, annihilator, and association API lemmas.
- Quotient theory for Bézout domains $R$ of almost stable range one (stable range $1.5$) modulo a
  nonzero principal ideal $(m)$:
  - `quotient_hasStableRangeOne`, `quotient_associated_iff_dvd_and_dvd`,
  - `exists_eq_gcd_mul_isUnit_quotient` (Eq. (1)),
  - `eq1_isGeneratingSolution`, `exists_isGeneratingSolution`,
    `associated_of_isGeneratingSolution`, `dvd_of_mul_eq_mul_of_isGeneratingSolution`,
  - `annihilator_ideal_of_eq_gcd_mul_isUnit`.
- `example1_rep1`, `example1_annihilator_and_solutions`, `example1_rep2`,
  `example1_quotient_int`: formal verification of Example 1 in $\mathbb{Z}_{36}$ (`ZMod 36` and
  `ℤ ⧸ Ideal.span {(36 : ℤ)}`).

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2201_02817

public section

/-! ### The Zelisko group of a matrix -/

section ZeliskoGroup

/-- The **Zelisko group** $\mathbf{G}_\Phi \le \mathrm{GL}_n(R)$ associated to an $n \times n$
matrix $\Phi$ over a semiring $R$, consisting of all $H \in \mathrm{GL}_n(R)$ for which there
exists $S \in \mathrm{GL}_n(R)$ satisfying $H \Phi = \Phi S$. -/
def zeliskoGroup {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    (Φ : Matrix n n R) : Subgroup (Matrix.GeneralLinearGroup n R) where
  carrier :=
    {H : Matrix.GeneralLinearGroup n R |
      ∃ S : Matrix.GeneralLinearGroup n R,
        (H : Matrix n n R) * Φ = Φ * (S : Matrix n n R)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro H₁ H₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    refine ⟨S₁ * S₂, ?_⟩
    calc
      (↑(H₁ * H₂) : Matrix n n R) * Φ
          = (H₁ : Matrix n n R) * ((H₂ : Matrix n n R) * Φ) := by
            simp [Matrix.mul_assoc]
      _ = (H₁ : Matrix n n R) * (Φ * (S₂ : Matrix n n R)) := by rw [h₂]
      _ = ((H₁ : Matrix n n R) * Φ) * (S₂ : Matrix n n R) := by
            rw [Matrix.mul_assoc]
      _ = (Φ * (S₁ : Matrix n n R)) * (S₂ : Matrix n n R) := by rw [h₁]
      _ = Φ * (↑(S₁ * S₂) : Matrix n n R) := by
            simp [Matrix.mul_assoc]
  inv_mem' := by
    rintro H ⟨S, h⟩
    refine ⟨S⁻¹, ?_⟩
    have h1 : (↑H⁻¹ : Matrix n n R) * (H : Matrix n n R) = 1 := H.inv_mul
    have h2 : (S : Matrix n n R) * (↑S⁻¹ : Matrix n n R) = 1 := S.mul_inv
    calc
      (↑H⁻¹ : Matrix n n R) * Φ
          = (↑H⁻¹ : Matrix n n R) * Φ * ((S : Matrix n n R) * (↑S⁻¹ : Matrix n n R)) := by
            rw [h2, Matrix.mul_one]
      _ = (↑H⁻¹ : Matrix n n R) * (Φ * (S : Matrix n n R)) * (↑S⁻¹ : Matrix n n R) := by
            simp only [Matrix.mul_assoc]
      _ = (↑H⁻¹ : Matrix n n R) * ((H : Matrix n n R) * Φ) * (↑S⁻¹ : Matrix n n R) := by
            rw [← h]
      _ = ((↑H⁻¹ : Matrix n n R) * (H : Matrix n n R)) * Φ * (↑S⁻¹ : Matrix n n R) := by
            simp only [Matrix.mul_assoc]
      _ = Φ * (↑S⁻¹ : Matrix n n R) := by
            rw [h1, Matrix.one_mul]

/-- Explicit carrier description of `zeliskoGroup`. -/
theorem zeliskoGroup_carrier_def {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    (Φ : Matrix n n R) :
    (zeliskoGroup Φ).carrier =
      {H : Matrix.GeneralLinearGroup n R |
        ∃ S : Matrix.GeneralLinearGroup n R,
          (H : Matrix n n R) * Φ = Φ * (S : Matrix n n R)} := by
  rfl

/-- Membership characterization for `zeliskoGroup`. -/
@[simp, grind =]
theorem mem_zeliskoGroup_iff {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    {Φ : Matrix n n R} {H : Matrix.GeneralLinearGroup n R} :
    H ∈ zeliskoGroup Φ ↔
      ∃ S : Matrix.GeneralLinearGroup n R, (H : Matrix n n R) * Φ = Φ * (S : Matrix n n R) := by
  rfl

end ZeliskoGroup

/-! ### Generating solutions of linear equations -/

section GeneratingSolution

/-- An element $x \in S$ is a **generating solution** of the linear equation $a y = b$ in a
commutative monoid $S$ if $a x = b$ and $x \mid y$ for every solution $y$ of $a y = b$. -/
def IsGeneratingSolution {S : Type*} [CommMonoid S] (a b x : S) : Prop :=
  a * x = b ∧ ∀ y : S, a * y = b → x ∣ y

/-- Unapplied unfolding identity for `IsGeneratingSolution`. -/
theorem isGeneratingSolution_def {S : Type*} [CommMonoid S] :
    IsGeneratingSolution (S := S) = fun a b x ↦ a * x = b ∧ ∀ y : S, a * y = b → x ∣ y := by
  rfl

/-- Applied characterization of `IsGeneratingSolution`. -/
@[simp, grind =]
theorem isGeneratingSolution_iff {S : Type*} [CommMonoid S] {a b x : S} :
    IsGeneratingSolution a b x ↔ a * x = b ∧ ∀ y : S, a * y = b → x ∣ y := by
  rfl

/-- A generating solution $x$ of $a y = b$ satisfies $a x = b$. -/
theorem IsGeneratingSolution.mul_eq {S : Type*} [CommMonoid S] {a b x : S}
    (hx : IsGeneratingSolution a b x) : a * x = b :=
  hx.1

/-- A generating solution $x$ of $a y = b$ divides every solution $y$ of $a y = b$. -/
theorem IsGeneratingSolution.dvd_of_eq {S : Type*} [CommMonoid S] {a b x y : S}
    (hx : IsGeneratingSolution a b x) (hy : a * y = b) : x ∣ y :=
  hx.2 y hy

/-- For every element $a$ of a commutative monoid, $1$ is a generating solution of $a y = a$. -/
theorem isGeneratingSolution_self_one {S : Type*} [CommMonoid S] (a : S) :
    IsGeneratingSolution a a 1 :=
  ⟨mul_one a, fun y _ ↦ one_dvd y⟩

/-- Over a commutative ring, any generating solution $x$ of $a y = b$ divides every element $z$ in
the annihilator of $a$. -/
theorem IsGeneratingSolution.dvd_annihilator {S : Type*} [CommRing S] {a b x z : S}
    (hx : IsGeneratingSolution a b x) (hz : a * z = 0) : x ∣ z := by
  have hsum : a * (x + z) = b := by
    rw [mul_add, hx.mul_eq, hz, add_zero]
  exact (dvd_add_right (dvd_refl x)).mp (hx.dvd_of_eq hsum)

/-- Over a commutative ring, $x$ is a generating solution of $a y = b$ if and only if $a x = b$
and $x$ divides every element in the annihilator of $a$. -/
theorem isGeneratingSolution_iff_dvd_annihilator {S : Type*} [CommRing S] {a b x : S} :
    IsGeneratingSolution a b x ↔ a * x = b ∧ ∀ z : S, a * z = 0 → x ∣ z := by
  refine ⟨fun hx ↦ ⟨hx.mul_eq, fun z hz ↦ hx.dvd_annihilator hz⟩, fun ⟨hax, hann⟩ ↦ ⟨hax, ?_⟩⟩
  intro y hy
  have hsub : a * (y - x) = 0 := by
    rw [mul_sub, hy, hax, sub_self]
  have hdvd : x ∣ y - x := hann (y - x) hsub
  simpa only [add_sub_cancel] using dvd_add (dvd_refl x) hdvd

/-- If $x$ is a generating solution of $a y = b$, $a x' = b$, and $x' \mid x$, then $x'$ is also a
generating solution of $a y = b$. -/
theorem IsGeneratingSolution.of_dvd_and_eq {S : Type*} [CommMonoid S] {a b x x' : S}
    (hx : IsGeneratingSolution a b x) (hx'eq : a * x' = b) (hdvd : x' ∣ x) :
    IsGeneratingSolution a b x' :=
  ⟨hx'eq, fun _ hy ↦ dvd_trans hdvd (hx.dvd_of_eq hy)⟩

/-- Any associate $x'$ of a generating solution $x$ in a commutative monoid that also solves
$a x' = b$ is a generating solution of $a y = b$. -/
theorem IsGeneratingSolution.of_associated {S : Type*} [CommMonoid S] {a b x x' : S}
    (hx : IsGeneratingSolution a b x) (hassoc : Associated x x') (hx'eq : a * x' = b) :
    IsGeneratingSolution a b x' :=
  hx.of_dvd_and_eq hx'eq hassoc.symm.dvd

/-- Over a commutative ring, if $g$ is a generating solution of $a y = b$ and $a p = b s$, then
$g \mid p$. -/
theorem dvd_of_mul_eq_mul_of_isGeneratingSolution {S : Type*} [CommRing S] {a b g p s : S}
    (hg : IsGeneratingSolution a b g) (hps : a * p = b * s) : g ∣ p := by
  have hann : a * (p - g * s) = 0 := by
    calc
      a * (p - g * s) = a * p - (a * g) * s := by ring
      _ = b * s - b * s := by rw [hps, hg.mul_eq]
      _ = 0 := sub_self (b * s)
  have hdvd : g ∣ p - g * s := hg.dvd_annihilator hann
  have hgs : g ∣ g * s := dvd_mul_right g s
  simpa only [add_sub_cancel] using dvd_add hgs hdvd

/-- In any commutative ring of Bass stable range one, any two generating solutions of the same
linear equation $a y = b$ are associated. -/
theorem associated_of_isGeneratingSolution_of_hasStableRangeOne {S : Type*} [CommRing S]
    [Ring.HasStableRangeOne S] {a b x₁ x₂ : S}
    (hx₁ : IsGeneratingSolution a b x₁) (hx₂ : IsGeneratingSolution a b x₂) :
    Associated x₁ x₂ :=
  Ring.HasStableRangeOne.associated_of_dvd_of_dvd
    (hx₁.dvd_of_eq hx₂.mul_eq) (hx₂.dvd_of_eq hx₁.mul_eq)

end GeneratingSolution

/-! ### Quotients of Bézout domains of almost stable range one -/

section BezoutQuotient

/-- If $S$ has almost stable range one (stable range $1.5$) and $m \in S$ is nonzero, then the
quotient ring $S / (m)$ has Bass stable range one. -/
theorem quotient_hasStableRangeOne {S : Type*} [CommRing S] [Ring.HasAlmostStableRangeOne S]
    {m : S} (hm0 : m ≠ 0) : Ring.HasStableRangeOne (S ⧸ Ideal.span {m}) :=
  Ring.HasAlmostStableRangeOne.quotient_span hm0

/-- In the quotient $S / (m)$ ($m \neq 0$) of a commutative ring $S$ with almost stable range one,
two residue classes are associated if and only if each divides the other. -/
theorem quotient_associated_iff_dvd_and_dvd {S : Type*} [CommRing S]
    [Ring.HasAlmostStableRangeOne S] {m : S} (hm0 : m ≠ 0)
    {x y : S ⧸ Ideal.span {m}} :
    Associated x y ↔ x ∣ y ∧ y ∣ x := by
  have : Ring.HasStableRangeOne (S ⧸ Ideal.span {m}) := quotient_hasStableRangeOne hm0
  exact Ring.HasStableRangeOne.associated_iff_dvd_and_dvd

/-- Unit-GCD factorization in $R / (m)$ (Eq. (1)): for every $c \in R$ and nonzero $m \in R$,
there exist a greatest common divisor $\mu$ of $c$ and $m$ and a unit $e \in (R / (m))^\times$
such that $\overline{c} = \overline{\mu} \cdot e$. -/
theorem exists_eq_gcd_mul_isUnit_quotient {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) (c : R) :
    ∃ μ : R, ∃ e : (R ⧸ Ideal.span {m})ˣ,
      Ideal.span {μ} = Ideal.span {c, m} ∧ μ ∣ c ∧ μ ∣ m ∧
        Ideal.Quotient.mk (Ideal.span {m}) c =
          Ideal.Quotient.mk (Ideal.span {m}) μ * (e : R ⧸ Ideal.span {m}) := by
  obtain ⟨e₀, he₀, hceq⟩ := IsBezout.exists_isUnit_quotient_gcd_mul hm0 c
  obtain ⟨e, he⟩ := he₀
  refine ⟨IsBezout.gcd c m, e, IsBezout.span_gcd c m, IsBezout.gcd_dvd_left c m,
    IsBezout.gcd_dvd_right c m, ?_⟩
  rw [he, hceq]

/-- Annihilator ideal in $R / (m)$ scaled by any quotient unit: if $(\mu) = (c, m)$ and
$\mu \alpha = m$ in an integral domain $R$ ($m \neq 0$), then for every unit
$e \in (R / (m))^\times$, the annihilator of $\overline{c}$ in $R / (m)$ is generated by
$\overline{\alpha} \cdot e$. -/
theorem annihilator_ideal_of_eq_gcd_mul_isUnit {R : Type*} [CommRing R] [IsDomain R]
    {m : R} (hm0 : m ≠ 0) {c μ α : R}
    (hspan : Ideal.span {μ} = Ideal.span {c, m}) (hα : μ * α = m)
    (e : (R ⧸ Ideal.span {m})ˣ) :
    (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) c} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α * (e : R ⧸ Ideal.span {m})} := by
  rw [IsBezout.annihilator_mk_span_singleton_of_span_eq hm0 hspan hα]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨↑e⁻¹, by rw [mul_assoc, Units.mul_inv, mul_one]⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨↑e, rfl⟩

/-- Divisibility of GCDs from divisibility in the quotient: if $(\mu_1) = (a, m)$,
$(\mu_2) = (b, m)$, and $\overline{a} \mid \overline{b}$ in $R / (m)$, then $\mu_1 \mid \mu_2$ in
$R$. -/
theorem dvd_gcd_of_dvd_quotient {R : Type*} [CommRing R] {m a b μ₁ μ₂ : R}
    (hspan₁ : Ideal.span {μ₁} = Ideal.span {a, m})
    (hspan₂ : Ideal.span {μ₂} = Ideal.span {b, m})
    (hdvd : Ideal.Quotient.mk (Ideal.span {m}) a ∣ Ideal.Quotient.mk (Ideal.span {m}) b) :
    μ₁ ∣ μ₂ := by
  obtain ⟨b', hb'q, hab'⟩ := Ideal.Quotient.exists_dvd_of_dvd_mk (Ideal.span {m}) hdvd
  have hdiff : b - b' ∈ Ideal.span {m} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hb'q, sub_self]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hdiff
  have hμ₁a : μ₁ ∣ a := Ideal.mem_span_singleton.mp
    (hspan₁ ▸ Ideal.subset_span (by simp) : a ∈ Ideal.span {μ₁})
  have hμ₁m : μ₁ ∣ m := Ideal.mem_span_singleton.mp
    (hspan₁ ▸ Ideal.subset_span (by simp) : m ∈ Ideal.span {μ₁})
  have hμ₁b : μ₁ ∣ b := by
    have hb_eq : b = b' + m * k := by rw [← hk]; ring
    rw [hb_eq]
    exact dvd_add (dvd_trans hμ₁a hab') (dvd_mul_of_dvd_left hμ₁m k)
  have hle : Ideal.span {μ₂} ≤ Ideal.span {μ₁} := by
    rw [hspan₂, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton.mpr hμ₁b, Ideal.mem_span_singleton.mpr hμ₁m⟩
  exact Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self μ₂))

/-- Explicit generating solution formula from Eq. (1) decompositions: if $(\mu_1) = (a, m)$,
$(\mu_2) = (b, m)$, $\overline{a} = \overline{\mu_1} e_1$, $\overline{b} = \overline{\mu_2} e_2$
with $e_1, e_2 \in (R / (m))^\times$, and $\mu_2 = \mu_1 d$ in $R$, then
$\overline{d} \cdot e_2 \cdot e_1^{-1}$ is a generating solution of $\overline{a} y = \overline{b}$
in $R / (m)$. -/
theorem eq1_isGeneratingSolution {R : Type*} [CommRing R] [IsDomain R] {m : R} (hm0 : m ≠ 0)
    {a b μ₁ μ₂ d : R} {e₁ e₂ : (R ⧸ Ideal.span {m})ˣ}
    (hspan₁ : Ideal.span {μ₁} = Ideal.span {a, m})
    (hspan₂ : Ideal.span {μ₂} = Ideal.span {b, m})
    (ha : Ideal.Quotient.mk (Ideal.span {m}) a =
      Ideal.Quotient.mk (Ideal.span {m}) μ₁ * (e₁ : R ⧸ Ideal.span {m}))
    (hb : Ideal.Quotient.mk (Ideal.span {m}) b =
      Ideal.Quotient.mk (Ideal.span {m}) μ₂ * (e₂ : R ⧸ Ideal.span {m}))
    (hd : μ₂ = μ₁ * d) :
    IsGeneratingSolution
      (Ideal.Quotient.mk (Ideal.span {m}) a)
      (Ideal.Quotient.mk (Ideal.span {m}) b)
      (Ideal.Quotient.mk (Ideal.span {m}) d *
        (e₂ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m})) := by
  let q := Ideal.Quotient.mk (Ideal.span {m})
  have hμ₁m : μ₁ ∣ m := Ideal.mem_span_singleton.mp
    (hspan₁ ▸ Ideal.subset_span (by simp) : m ∈ Ideal.span {μ₁})
  have hμ₂m : μ₂ ∣ m := Ideal.mem_span_singleton.mp
    (hspan₂ ▸ Ideal.subset_span (by simp) : m ∈ Ideal.span {μ₂})
  obtain ⟨α, hα⟩ := hμ₁m
  have hα' : μ₁ * α = m := hα.symm
  have hμ₁0 : μ₁ ≠ 0 := fun h0 ↦ hm0 (by rw [← hα', h0, zero_mul])
  obtain ⟨β, hβ⟩ := hμ₂m
  have hdα : d ∣ α := ⟨β, mul_left_cancel₀ hμ₁0 (by
    calc
      μ₁ * α = m := hα'
      _ = μ₂ * β := hβ
      _ = μ₁ * (d * β) := by rw [hd, mul_assoc])⟩
  have hann := IsBezout.annihilator_mk_span_singleton_of_span_eq hm0 hspan₁ hα'
  rw [isGeneratingSolution_iff_dvd_annihilator]
  refine ⟨?_, ?_⟩
  · calc
      q a * (q d * (e₂ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m}))
          = q μ₁ * q d * ((e₁ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m})) *
              (e₂ : R ⧸ Ideal.span {m}) := by
            rw [ha]; ring
      _ = q (μ₁ * d) * (e₂ : R ⧸ Ideal.span {m}) := by
            rw [Units.mul_inv, mul_one, map_mul]
      _ = q b := by rw [← hd, hb]
  · intro z hz
    have hzmem : z ∈ (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {q a} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_comm]
      exact hz
    rw [hann, Ideal.mem_span_singleton] at hzmem
    have hqd_z : q d ∣ z := dvd_trans (map_dvd q hdα) hzmem
    rcases hqd_z with ⟨w, rfl⟩
    refine ⟨(e₁ : R ⧸ Ideal.span {m}) * (↑e₂⁻¹ : R ⧸ Ideal.span {m}) * w, ?_⟩
    calc
      q d * w
          = q d * ((e₂ : R ⧸ Ideal.span {m}) * (↑e₂⁻¹ : R ⧸ Ideal.span {m})) *
              ((↑e₁⁻¹ : R ⧸ Ideal.span {m}) * (e₁ : R ⧸ Ideal.span {m})) * w := by
            rw [Units.mul_inv, Units.inv_mul, mul_one, mul_one]
      _ = q d * (e₂ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m}) *
            ((e₁ : R ⧸ Ideal.span {m}) * (↑e₂⁻¹ : R ⧸ Ideal.span {m}) * w) := by
            ring

/-- Existence of a generating solution in $R / (m)$ (`[Bovdi_Shchedryk_II, Theorem 1(i)]`): over a
Bézout domain $R$ of almost stable range one ($m \neq 0$), every solvable linear equation
$a y = b$ in $R / (m)$ admits at least one generating solution. -/
theorem exists_isGeneratingSolution {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0)
    {a b : R ⧸ Ideal.span {m}} (hsol : ∃ y : R ⧸ Ideal.span {m}, a * y = b) :
    ∃ x₀ : R ⧸ Ideal.span {m}, IsGeneratingSolution a b x₀ := by
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨μ₁, e₁, hspan₁, _, _, ha⟩ := exists_eq_gcd_mul_isUnit_quotient hm0 a₀
  obtain ⟨μ₂, e₂, hspan₂, _, _, hb⟩ := exists_eq_gcd_mul_isUnit_quotient hm0 b₀
  have hdvd_q : Ideal.Quotient.mk (Ideal.span {m}) a₀ ∣
      Ideal.Quotient.mk (Ideal.span {m}) b₀ := by
    rcases hsol with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  obtain ⟨d, hd⟩ := dvd_gcd_of_dvd_quotient hspan₁ hspan₂ hdvd_q
  exact ⟨_, eq1_isGeneratingSolution hm0 hspan₁ hspan₂ ha hb hd⟩

/-- Uniqueness up to association (`[Bovdi_Shchedryk_II, Theorem 1(ii)]`): in the quotient $R / (m)$
($m \neq 0$) of a commutative ring $R$ with almost stable range one, any two generating solutions
of $a y = b$ are associated. -/
theorem associated_of_isGeneratingSolution {R : Type*} [CommRing R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0)
    {a b x₁ x₂ : R ⧸ Ideal.span {m}}
    (hx₁ : IsGeneratingSolution a b x₁) (hx₂ : IsGeneratingSolution a b x₂) :
    Associated x₁ x₂ := by
  have : Ring.HasStableRangeOne (R ⧸ Ideal.span {m}) := quotient_hasStableRangeOne hm0
  exact associated_of_isGeneratingSolution_of_hasStableRangeOne hx₁ hx₂

end BezoutQuotient

/-! ### Example 1 in $\mathbb{Z}_{36}$ (`main.tex` lines 106–128) -/

section Example1

/-- First Eq. (1) representation in Example 1 over `ZMod 36`:
$33 = 3 \cdot 11$, $30 = 6 \cdot 5$ with $11, 5 \in (\mathbb{Z}_{36})^\times$, $11^{-1} = 23$, and
generating solution $x_0 = 2 \cdot 5 \cdot 11^{-1} = 14$ of $33 x = 30$. -/
theorem example1_rep1 :
    Nat.gcd 33 36 = 3 ∧
      Nat.gcd 30 36 = 6 ∧
      (33 : ZMod 36) = 3 * 11 ∧
      (30 : ZMod 36) = 6 * 5 ∧
      IsUnit (11 : ZMod 36) ∧
      IsUnit (5 : ZMod 36) ∧
      (11 : ZMod 36)⁻¹ = 23 ∧
      (2 : ZMod 36) * 5 * (11 : ZMod 36)⁻¹ = 14 ∧
      IsGeneratingSolution (33 : ZMod 36) 30 14 := by
  have h11 : (11 : ZMod 36)⁻¹ = 23 := by
    have hmul : (11 : ZMod 36) * 23 = 1 := by decide
    exact ZMod.inv_eq_of_mul_eq_one 36 11 23 hmul
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, h11, ?_, ?_⟩
  · exact isUnit_iff_exists_inv.mpr ⟨23, by decide⟩
  · exact isUnit_iff_exists_inv.mpr ⟨29, by decide⟩
  · rw [h11]; decide
  · rw [isGeneratingSolution_iff]
    refine ⟨by decide, fun y hy ↦ ?_⟩
    have hy_cases : y = 2 ∨ y = 14 ∨ y = 26 := by
      revert y
      decide
    rcases hy_cases with rfl | rfl | rfl
    · exact ⟨13, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨25, by decide⟩

/-- Annihilator of $33$ and full solution set of $33 x = 30$ in `ZMod 36` (Example 1):
$\mathrm{Ann}(33) = \{0, 12, 24\} = \langle 12 \rangle$ and the solutions of $33 x = 30$ are
$14 + \mathrm{Ann}(33) = \{2, 14, 26\}$. -/
theorem example1_annihilator_and_solutions :
    (⊥ : Ideal (ZMod 36)).colon {(33 : ZMod 36)} = Ideal.span {(12 : ZMod 36)} ∧
      (∀ x : ZMod 36, (33 : ZMod 36) * x = 0 ↔ x = 0 ∨ x = 12 ∨ x = 24) ∧
      (∀ x : ZMod 36, (33 : ZMod 36) * x = 30 ↔ x = 2 ∨ x = 14 ∨ x = 26) := by
  have hann_iff : ∀ x : ZMod 36, (33 : ZMod 36) * x = 0 ↔ x = 0 ∨ x = 12 ∨ x = 24 := by
    decide
  refine ⟨?_, hann_iff, by decide⟩
  ext x
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_comm, hann_iff,
    Ideal.mem_span_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · rintro ⟨k, rfl⟩
    revert k
    decide

/-- Second Eq. (1) representation in Example 1 over `ZMod 36`:
$33 = 3 \cdot 35$ and $30 = 6 \cdot 35$ with $35 \in (\mathbb{Z}_{36})^\times$, yielding the
second generating solution $x_0' = 2$, which is associated to $14$ via the unit
$13 \in (\mathbb{Z}_{36})^\times$ ($14 \cdot 13 = 2$). -/
theorem example1_rep2 :
    (33 : ZMod 36) = 3 * 35 ∧
      (30 : ZMod 36) = 6 * 35 ∧
      IsUnit (35 : ZMod 36) ∧
      (2 : ZMod 36) * 35 * (35 : ZMod 36)⁻¹ = 2 ∧
      IsGeneratingSolution (33 : ZMod 36) 30 2 ∧
      Associated (14 : ZMod 36) 2 := by
  have h35 : (35 : ZMod 36)⁻¹ = 35 :=
    ZMod.inv_eq_of_mul_eq_one 36 35 35 (by decide)
  refine ⟨by decide, by decide, isUnit_iff_exists_inv.mpr ⟨35, by decide⟩, ?_, ?_, ?_⟩
  · rw [h35]; decide
  · rw [isGeneratingSolution_iff]
    refine ⟨by decide, fun y hy ↦ ?_⟩
    have hy_cases : y = 2 ∨ y = 14 ∨ y = 26 := by
      revert y
      decide
    rcases hy_cases with rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨13, by decide⟩
  · refine ⟨Units.mkOfMulEqOne (13 : ZMod 36) 25 (by decide), ?_⟩
    decide

/-- Canonical quotient-ring instantiation of Example 1 on `ℤ ⧸ Ideal.span {(36 : ℤ)}` via
`eq1_isGeneratingSolution` and `associated_of_isGeneratingSolution`, demonstrating that the
abstract Bézout-domain theorems specialize directly to $\mathbb{Z} / 36\mathbb{Z}$. -/
theorem example1_quotient_int :
    let q := Ideal.Quotient.mk (Ideal.span {(36 : ℤ)})
    IsGeneratingSolution (q 33) (q 30) (q 14) ∧
      IsGeneratingSolution (q 33) (q 30) (q 2) ∧
      Associated (q 14) (q 2) := by
  intro q
  have hm0 : (36 : ℤ) ≠ 0 := by decide
  have : Ring.HasAlmostStableRangeOne ℤ := Ring.hasAlmostStableRangeOne_int
  have hspan₁ : Ideal.span {(3 : ℤ)} = Ideal.span {(33 : ℤ), 36} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨-1, 1, by ring⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton.mpr ⟨11, by ring⟩,
        Ideal.mem_span_singleton.mpr ⟨12, by ring⟩⟩
  have hspan₂ : Ideal.span {(6 : ℤ)} = Ideal.span {(30 : ℤ), 36} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨-1, 1, by ring⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton.mpr ⟨5, by ring⟩,
        Ideal.mem_span_singleton.mpr ⟨6, by ring⟩⟩
  let e11 : (ℤ ⧸ Ideal.span {(36 : ℤ)})ˣ :=
    Units.mkOfMulEqOne (q 11) (q 23) (by
      rw [← map_mul, ← (map_one q), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr ⟨7, by ring⟩)
  let e5 : (ℤ ⧸ Ideal.span {(36 : ℤ)})ˣ :=
    Units.mkOfMulEqOne (q 5) (q 29) (by
      rw [← map_mul, ← (map_one q), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr ⟨4, by ring⟩)
  let e35 : (ℤ ⧸ Ideal.span {(36 : ℤ)})ˣ :=
    Units.mkOfMulEqOne (q 35) (q 35) (by
      rw [← map_mul, ← (map_one q), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr ⟨34, by ring⟩)
  have hgen14 : IsGeneratingSolution (q 33) (q 30) (q 14) := by
    have h1 := eq1_isGeneratingSolution hm0 hspan₁ hspan₂
      (e₁ := e11) (e₂ := e5) (d := 2)
      (by change q 33 = q 3 * q 11; rw [← map_mul]; rfl)
      (by change q 30 = q 6 * q 5; rw [← map_mul]; rfl)
      (by ring)
    have heq14 : q 2 * (e5 : ℤ ⧸ Ideal.span {(36 : ℤ)}) *
        (↑e11⁻¹ : ℤ ⧸ Ideal.span {(36 : ℤ)}) = q 14 := by
      have he11_inv : (↑e11⁻¹ : ℤ ⧸ Ideal.span {(36 : ℤ)}) = q 23 :=
        (Units.eq_inv_of_mul_eq_one_left (u := e11) (a := q 23) e11.val_inv).symm
      rw [he11_inv]
      change q 2 * q 5 * q 23 = q 14
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr ⟨6, by ring⟩
    rwa [heq14] at h1
  have hgen2 : IsGeneratingSolution (q 33) (q 30) (q 2) := by
    have h2 := eq1_isGeneratingSolution hm0 hspan₁ hspan₂
      (e₁ := e35) (e₂ := e35) (d := 2)
      (by
        change q 33 = q 3 * q 35
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.mem_span_singleton.mpr ⟨-2, by ring⟩)
      (by
        change q 30 = q 6 * q 35
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.mem_span_singleton.mpr ⟨-5, by ring⟩)
      (by ring)
    simpa only [mul_assoc, Units.mul_inv, mul_one] using h2
  exact ⟨hgen14, hgen2, associated_of_isGeneratingSolution hm0 hgen14 hgen2⟩

end Example1

end

end Papers.arxiv_2201_02817
