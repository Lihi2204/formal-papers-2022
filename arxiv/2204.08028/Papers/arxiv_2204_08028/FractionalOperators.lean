module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rohollah Bakhshandeh-Chamazkoti and Mohsen Alipour, "Lie symmetries reduction and spectral methods
on the fractional two-dimensional heat equation", arXiv:2204.08028,
https://arxiv.org/abs/2204.08028. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, corrected where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

/-!
# Space-Time Domains and Anchor-0 Fractional Derivatives for `arXiv:2204.08028`

Formalizes the space-time domains on $\mathbb{R}^3$, natural-ceiling order lemmas, and univariate
left-sided Riemann–Liouville and Caputo fractional derivatives anchored at $0$ for
Bakhshandeh-Chamazkoti and Alipour (`arXiv:2204.08028`, Sections 1 and 5).

## Main declarations

- `Papers.arxiv_2204_08028.posOctant`, `Papers.arxiv_2204_08028.unitCube`,
  `Papers.arxiv_2204_08028.openUnitCube`,
  `Papers.arxiv_2204_08028.openUnitCube_subset_posOctant`,
  `Papers.arxiv_2204_08028.openUnitCube_subset_unitCube`
- `Papers.arxiv_2204_08028.ceil_eq_of_nat`,
  `Papers.arxiv_2204_08028.ceil_eq_floor_add_one_of_lt`,
  `Papers.arxiv_2204_08028.ceil_eq_of_mem_Ioc`
- `Papers.arxiv_2204_08028.rlDeriv0`, `Papers.arxiv_2204_08028.caputoDeriv0`,
  `Papers.arxiv_2204_08028.rlDeriv0_rpow_of_Ioo`,
  `Papers.arxiv_2204_08028.rlDeriv0_rpow_sub_one_eq_zero`,
  `Papers.arxiv_2204_08028.rlDeriv0_const`, `Papers.arxiv_2204_08028.caputoDeriv0_pow`
- `Papers.arxiv_2204_08028.caputoDeriv0_eq_rlDeriv0_sub_sum`,
  `Papers.arxiv_2204_08028.caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero`

## Source correspondence

- Section 1, Eqs. (2)–(3) (`RevisedNew.tex`, lines 83–99): `rlDeriv0`, `caputoDeriv0`, and their
  integer/non-integer reduction, linearity, locality, and power-rule APIs.
- Section 5, Eq. (27) (`RevisedNew.tex`, lines 488–490): `caputoDeriv0_eq_rlDeriv0_sub_sum` and
  `caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero`.

## Formalization notes

- Section 1 (`RevisedNew.tex`, lines 83–97) assigns a duplicate equation label to both the
  Riemann–Liouville (Eq. (2)) and Caputo (Eq. (3)) fractional derivative displays, and states
  $0 < \beta < 1$ after Eq. (1) whereas Section 5 (Example 1, Eq. (38)) applies the same operators
  for $1 < \beta \le 2$. Both operators are defined uniformly for all real orders
  $\alpha \in \mathbb{R}$ via the natural ceiling $\lceil \alpha \rceil_+$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_08028

/-! ### Space-Time Domains on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ -/

/-- The positive space-time octant $\{(t, x, y) \in \mathbb{R}^3 \mid t > 0,\; x > 0,\; y > 0\}$. -/
def posOctant : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}

/-- Definitional unfolding of `posOctant`. -/
lemma posOctant_def : posOctant = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} := rfl

@[simp, grind =] theorem mem_posOctant_iff {p : ℝ × ℝ × ℝ} :
    p ∈ posOctant ↔ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := Iff.rfl

/-- The closed unit space-time cube $[0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCube : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧ p.2.2 ∈ Set.Icc 0 1}

/-- Definitional unfolding of `unitCube`. -/
lemma unitCube_def :
    unitCube = {p : ℝ × ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧ p.2.2 ∈ Set.Icc 0 1} :=
  rfl

@[simp, grind =] theorem mem_unitCube_iff {p : ℝ × ℝ × ℝ} :
    p ∈ unitCube ↔ p.1 ∈ Set.Icc 0 1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧ p.2.2 ∈ Set.Icc 0 1 := Iff.rfl

/-- The open unit space-time cube $(0, 1)^3 \subset \mathbb{R}^3$. -/
def openUnitCube : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo 0 1 ∧ p.2.1 ∈ Set.Ioo 0 1 ∧ p.2.2 ∈ Set.Ioo 0 1}

/-- Definitional unfolding of `openUnitCube`. -/
lemma openUnitCube_def : openUnitCube =
    {p : ℝ × ℝ × ℝ | p.1 ∈ Set.Ioo 0 1 ∧ p.2.1 ∈ Set.Ioo 0 1 ∧ p.2.2 ∈ Set.Ioo 0 1} := rfl

@[simp, grind =] theorem mem_openUnitCube_iff {p : ℝ × ℝ × ℝ} :
    p ∈ openUnitCube ↔ p.1 ∈ Set.Ioo 0 1 ∧ p.2.1 ∈ Set.Ioo 0 1 ∧ p.2.2 ∈ Set.Ioo 0 1 := Iff.rfl

/-- Every point of the open unit cube $(0, 1)^3$ belongs to the positive octant $(0, \infty)^3$. -/
theorem openUnitCube_subset_posOctant : openUnitCube ⊆ posOctant :=
  fun _ hp ↦ ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩

/-- The open unit cube $(0, 1)^3$ is contained in the closed unit cube $[0, 1]^3$. -/
theorem openUnitCube_subset_unitCube : openUnitCube ⊆ unitCube :=
  fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩

/-- The open unit cube $(0, 1)^3$ is nonempty. -/
theorem openUnitCube_nonempty : openUnitCube.Nonempty :=
  ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num [mem_openUnitCube_iff]⟩

/-! ### Natural-Ceiling Order Lemmas -/

/-- When $\alpha = n$ for $n \in \mathbb{N}$, the natural ceiling $\lceil \alpha \rceil_+$ equals
$n$. -/
theorem ceil_eq_of_nat {α : ℝ} {n : ℕ} (h : α = (n : ℝ)) : ⌈α⌉₊ = n := by
  subst h; exact Nat.ceil_natCast n

/-- Whenever $\lfloor \alpha \rfloor_+ < \alpha$, the natural ceiling satisfies
$\lceil \alpha \rceil_+ = \lfloor \alpha \rfloor_+ + 1$. -/
theorem ceil_eq_floor_add_one_of_lt {α : ℝ} (h : (⌊α⌋₊ : ℝ) < α) : ⌈α⌉₊ = ⌊α⌋₊ + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  simpa using ⟨h, (Nat.lt_floor_add_one α).le⟩

/-- Whenever $n - 1 < \alpha \le n$ for $n \in \mathbb{N}$, $\lceil \alpha \rceil_+ = n$. -/
theorem ceil_eq_of_mem_Ioc {n : ℕ} {α : ℝ} (hlo : (n : ℝ) - 1 < α) (hhi : α ≤ (n : ℝ)) :
    ⌈α⌉₊ = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Nat.ceil_eq_zero.mpr (by simpa using hhi)
  · rw [Nat.ceil_eq_iff hn, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
    exact ⟨hlo, hhi⟩

private lemma ceil_bounds_of_pos_of_ne {α : ℝ} (hα : 0 < α) (hne : α ≠ (⌈α⌉₊ : ℝ)) :
    1 ≤ ⌈α⌉₊ ∧ ((⌈α⌉₊ : ℝ) - 1 < α) ∧ α < (⌈α⌉₊ : ℝ) := by
  have hpos : 0 < ⌈α⌉₊ := Nat.ceil_pos.mpr hα
  have hn1 : 1 ≤ ⌈α⌉₊ := Nat.one_le_iff_ne_zero.mpr hpos.ne'
  have hlo : (⌈α⌉₊ : ℝ) - 1 < α := by
    rw [← Nat.cast_one, ← Nat.cast_sub hn1]
    exact ((Nat.ceil_eq_iff hpos.ne').mp rfl).1
  exact ⟨hn1, hlo, (Nat.le_ceil α).lt_of_ne hne⟩

/-! ### Univariate Riemann–Liouville and Caputo Derivatives Anchored at $0$ -/

/-- Left-sided Riemann–Liouville fractional derivative $(D_0^\alpha g)(z)$ of order
$\alpha \in \mathbb{R}$ anchored at $0$: equals $g^{(\lceil \alpha \rceil_+)}(z)$ when
$\alpha = \lceil \alpha \rceil_+$, and `MeasureTheory.riemannLiouvilleDerivOrder ⌈α⌉₊ α 0 g z`
otherwise. -/
noncomputable def rlDeriv0 (α : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ := by
  classical exact
    if α = (⌈α⌉₊ : ℝ) then iteratedDeriv ⌈α⌉₊ g z
    else MeasureTheory.riemannLiouvilleDerivOrder ⌈α⌉₊ α 0 g z

/-- Definitional unfolding of `rlDeriv0`. -/
lemma rlDeriv0_def (α : ℝ) (g : ℝ → ℝ) (z : ℝ) : rlDeriv0 α g z = by
    classical exact
      if α = (⌈α⌉₊ : ℝ) then iteratedDeriv ⌈α⌉₊ g z
      else MeasureTheory.riemannLiouvilleDerivOrder ⌈α⌉₊ α 0 g z := rfl

/-- Left-sided Caputo fractional derivative $({}^C_0 D^\alpha g)(z)$ of order
$\alpha \in \mathbb{R}$ anchored at $0$: equals $g^{(\lceil \alpha \rceil_+)}(z)$ when
$\alpha = \lceil \alpha \rceil_+$, and `MeasureTheory.caputoDerivOrder ⌈α⌉₊ α 0 g z` otherwise. -/
noncomputable def caputoDeriv0 (α : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ := by
  classical exact
    if α = (⌈α⌉₊ : ℝ) then iteratedDeriv ⌈α⌉₊ g z
    else MeasureTheory.caputoDerivOrder ⌈α⌉₊ α 0 g z

/-- Definitional unfolding of `caputoDeriv0`. -/
lemma caputoDeriv0_def (α : ℝ) (g : ℝ → ℝ) (z : ℝ) : caputoDeriv0 α g z = by
    classical exact
      if α = (⌈α⌉₊ : ℝ) then iteratedDeriv ⌈α⌉₊ g z
      else MeasureTheory.caputoDerivOrder ⌈α⌉₊ α 0 g z := rfl

@[simp, grind =] theorem rlDeriv0_nat (n : ℕ) (g : ℝ → ℝ) (z : ℝ) :
    rlDeriv0 (n : ℝ) g z = iteratedDeriv n g z := by rw [rlDeriv0_def]; simp

@[simp, grind =] theorem caputoDeriv0_nat (n : ℕ) (g : ℝ → ℝ) (z : ℝ) :
    caputoDeriv0 (n : ℝ) g z = iteratedDeriv n g z := by rw [caputoDeriv0_def]; simp

@[simp, grind =] theorem rlDeriv0_one (g : ℝ → ℝ) (z : ℝ) : rlDeriv0 1 g z = deriv g z := by
  simpa using rlDeriv0_nat 1 g z

@[simp, grind =] theorem caputoDeriv0_one (g : ℝ → ℝ) (z : ℝ) : caputoDeriv0 1 g z = deriv g z := by
  simpa using caputoDeriv0_nat 1 g z

@[simp, grind =] theorem rlDeriv0_two (g : ℝ → ℝ) (z : ℝ) :
    rlDeriv0 2 g z = iteratedDeriv 2 g z := by simpa using rlDeriv0_nat 2 g z

@[simp, grind =] theorem caputoDeriv0_two (g : ℝ → ℝ) (z : ℝ) :
    caputoDeriv0 2 g z = iteratedDeriv 2 g z := by simpa using caputoDeriv0_nat 2 g z

/-- For non-integer order $n - 1 < \alpha < n$, `rlDeriv0 α` reduces to
`MeasureTheory.riemannLiouvilleDerivOrder n α 0`. -/
theorem rlDeriv0_of_Ioo {n : ℕ} {α : ℝ} (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ))
    (g : ℝ → ℝ) (z : ℝ) : rlDeriv0 α g z = riemannLiouvilleDerivOrder n α 0 g z := by
  have hc : ⌈α⌉₊ = n := ceil_eq_of_mem_Ioc hlo hhi.le
  rw [rlDeriv0_def, ite_eq_right (hc ▸ hhi.ne), hc]

/-- For non-integer order $n - 1 < \alpha < n$, `caputoDeriv0 α` reduces to
`MeasureTheory.caputoDerivOrder n α 0`. -/
theorem caputoDeriv0_of_Ioo {n : ℕ} {α : ℝ} (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ))
    (g : ℝ → ℝ) (z : ℝ) : caputoDeriv0 α g z = caputoDerivOrder n α 0 g z := by
  have hc : ⌈α⌉₊ = n := ceil_eq_of_mem_Ioc hlo hhi.le
  rw [caputoDeriv0_def, ite_eq_right (hc ▸ hhi.ne), hc]

/-- For $0 < \alpha < 1$, `rlDeriv0 α` coincides with `MeasureTheory.riemannLiouvilleDeriv α 0`. -/
theorem rlDeriv0_eq_riemannLiouvilleDeriv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (g : ℝ → ℝ) (z : ℝ) : rlDeriv0 α g z = riemannLiouvilleDeriv α 0 g z := by
  rw [rlDeriv0_of_Ioo (n := 1) (by norm_num; exact hα0) (by norm_num; exact hα1),
    riemannLiouvilleDerivOrder_one]

/-- For $0 < \alpha < 1$, `caputoDeriv0 α` coincides with `MeasureTheory.caputoDeriv α 0`. -/
theorem caputoDeriv0_eq_caputoDeriv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (g : ℝ → ℝ) (z : ℝ) : caputoDeriv0 α g z = caputoDeriv α 0 g z := by
  rw [caputoDeriv0_of_Ioo (n := 1) (by norm_num; exact hα0) (by norm_num; exact hα1),
    caputoDerivOrder_one]

/-- Locality of `rlDeriv0` on $(0, b)$ for $z \in (0, b)$. -/
theorem rlDeriv0_congr {α b z : ℝ} {f g : ℝ → ℝ} (hz : z ∈ Ioo 0 b) (h : EqOn f g (Ioo 0 b)) :
    rlDeriv0 α f z = rlDeriv0 α g z := by
  classical
  rw [rlDeriv0_def, rlDeriv0_def]; split_ifs
  · exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) h).iteratedDeriv_eq ⌈α⌉₊
  · exact riemannLiouvilleDerivOrder_congr hz h

/-- Locality of `caputoDeriv0` on $(0, b)$ for $z \in (0, b)$. -/
theorem caputoDeriv0_congr {α b z : ℝ} {f g : ℝ → ℝ} (hz : z ∈ Ioo 0 b) (h : EqOn f g (Ioo 0 b)) :
    caputoDeriv0 α f z = caputoDeriv0 α g z := by
  classical
  rw [caputoDeriv0_def, caputoDeriv0_def]; split_ifs
  · exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) h).iteratedDeriv_eq ⌈α⌉₊
  · exact caputoDerivOrder_congr (h.mono (Ioo_subset_Ioo_right hz.2.le))

/-! ### Linearity, Power Rules, and Caputo–Riemann–Liouville Conversion -/

@[simp, grind =] theorem rlDeriv0_zero (α z : ℝ) : rlDeriv0 α 0 z = 0 := by
  classical
  rw [rlDeriv0_def]; split_ifs
  · exact iteratedDeriv_const_zero
  · exact riemannLiouvilleDerivOrder_zero_fun ⌈α⌉₊ α 0 z

@[simp, grind =] theorem rlDeriv0_neg (α : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    rlDeriv0 α (-g) z = -rlDeriv0 α g z := by
  classical
  rw [rlDeriv0_def, rlDeriv0_def]; split_ifs
  · exact iteratedDeriv_neg ⌈α⌉₊ g z
  · exact riemannLiouvilleDerivOrder_neg ⌈α⌉₊ α 0 g z

@[simp, grind =] theorem rlDeriv0_const_smul (α c : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    rlDeriv0 α (c • g) z = c * rlDeriv0 α g z := by
  classical
  rw [rlDeriv0_def, rlDeriv0_def]; split_ifs
  · simp [smul_eq_mul, iteratedDeriv_const_smul_field]
  · simp [smul_eq_mul]

/-- Left scalar-factor linearity of `rlDeriv0`. -/
theorem rlDeriv0_const_mul (α c : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    rlDeriv0 α (fun s ↦ c * g s) z = c * rlDeriv0 α g z := rlDeriv0_const_smul α c g z

/-- Right scalar-factor linearity of `rlDeriv0`. -/
theorem rlDeriv0_mul_const (α c : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    rlDeriv0 α (fun s ↦ g s * c) z = rlDeriv0 α g z * c := by
  rw [show (fun s ↦ g s * c) = c • g from funext fun s ↦ mul_comm (g s) c,
    rlDeriv0_const_smul, mul_comm]

@[simp, grind =] theorem caputoDeriv0_zero (α z : ℝ) : caputoDeriv0 α 0 z = 0 := by
  classical
  rw [caputoDeriv0_def]; split_ifs
  · exact iteratedDeriv_const_zero
  · exact caputoDerivOrder_zero ⌈α⌉₊ α 0 z

@[simp, grind =] theorem caputoDeriv0_neg (α : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    caputoDeriv0 α (-g) z = -caputoDeriv0 α g z := by
  classical
  rw [caputoDeriv0_def, caputoDeriv0_def]; split_ifs
  · exact iteratedDeriv_neg ⌈α⌉₊ g z
  · exact caputoDerivOrder_neg ⌈α⌉₊ α 0 g z

@[simp, grind =] theorem caputoDeriv0_const_smul (α c : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    caputoDeriv0 α (c • g) z = c * caputoDeriv0 α g z := by
  classical
  rw [caputoDeriv0_def, caputoDeriv0_def]; split_ifs
  · simp [smul_eq_mul, iteratedDeriv_const_smul_field]
  · simp [smul_eq_mul]

/-- Left scalar-factor linearity of `caputoDeriv0`. -/
theorem caputoDeriv0_const_mul (α c : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    caputoDeriv0 α (fun s ↦ c * g s) z = c * caputoDeriv0 α g z := caputoDeriv0_const_smul α c g z

/-- Right scalar-factor linearity of `caputoDeriv0`. -/
theorem caputoDeriv0_mul_const (α c : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    caputoDeriv0 α (fun s ↦ g s * c) z = caputoDeriv0 α g z * c := by
  rw [show (fun s ↦ g s * c) = c • g from funext fun s ↦ mul_comm (g s) c,
    caputoDeriv0_const_smul, mul_comm]

/-- For every $\alpha > 0$, `caputoDeriv0 α` annihilates constant functions. -/
theorem caputoDeriv0_const {α : ℝ} (hα : 0 < α) (c z : ℝ) :
    caputoDeriv0 α (fun _ ↦ c) z = 0 := by
  classical
  have hn : 1 ≤ ⌈α⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hα).ne'
  rw [caputoDeriv0_def]; split_ifs
  · rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega]
  · exact caputoDerivOrder_const hn α 0 c z

/-- Additivity of `caputoDeriv0` for $\alpha > 0$ on $C^{\lceil \alpha \rceil_+}$ functions. -/
theorem caputoDeriv0_add {α : ℝ} (hα : 0 < α) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ⌈α⌉₊ f) (hg : ContDiff ℝ ⌈α⌉₊ g) (z : ℝ) :
    caputoDeriv0 α (f + g) z = caputoDeriv0 α f z + caputoDeriv0 α g z := by
  classical
  rw [caputoDeriv0_def, caputoDeriv0_def, caputoDeriv0_def]; split_ifs with h
  · exact iteratedDeriv_add hf.contDiffAt hg.contDiffAt
  · obtain ⟨_, _, hlt⟩ := ceil_bounds_of_pos_of_ne hα h
    have hiter : iteratedDeriv ⌈α⌉₊ (f + g) = iteratedDeriv ⌈α⌉₊ f + iteratedDeriv ⌈α⌉₊ g :=
      funext fun _ ↦ iteratedDeriv_add hf.contDiffAt hg.contDiffAt
    rw [caputoDerivOrder_def, caputoDerivOrder_def, caputoDerivOrder_def, hiter]
    exact riemannLiouvilleIntegral_add
      (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
        (hf.continuous_iteratedDeriv ⌈α⌉₊ le_rfl).continuousOn)
      (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
        (hg.continuous_iteratedDeriv ⌈α⌉₊ le_rfl).continuousOn)

/-- Power rule for `rlDeriv0` at non-integer order $n - 1 < \alpha < n$: for $z > 0$,
$\gamma > -1$, and $\gamma + 1 - \alpha \notin -\mathbb{N}$,
$(D_0^\alpha (s \mapsto s^\gamma))(z) =
\frac{\Gamma(\gamma + 1)}{\Gamma(\gamma + 1 - \alpha)} z^{\gamma - \alpha}$. -/
theorem rlDeriv0_rpow_of_Ioo {n : ℕ} {α γ z : ℝ}
    (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ)) (hz : 0 < z) (hγ : -1 < γ)
    (hGamma : ∀ k : ℕ, γ + 1 - α ≠ -(k : ℝ)) :
    rlDeriv0 α (fun s : ℝ ↦ s ^ γ) z =
      Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α) * z ^ (γ - α) := by
  rw [rlDeriv0_of_Ioo hlo hhi]
  simpa only [sub_zero] using riemannLiouvilleDerivOrder_sub_rpow hz hγ hhi hGamma

/-- Singular-kernel annihilation for `rlDeriv0`: for $0 < \alpha < 1$ and $z > 0$,
$(D_0^\alpha (s \mapsto s^{\alpha - 1}))(z) = 0$. -/
theorem rlDeriv0_rpow_sub_one_eq_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    rlDeriv0 α (fun s : ℝ ↦ s ^ (α - 1)) z = 0 := by
  rw [rlDeriv0_eq_riemannLiouvilleDeriv hα0 hα1]
  simpa only [sub_zero] using riemannLiouvilleDeriv_sub_rpow_self hα0 hα1 hz

/-- Evaluation of `rlDeriv0` on a constant function $c$ for $0 < \alpha < 1$ and $z > 0$:
$(D_0^\alpha (s \mapsto c))(z) = c \cdot \frac{z^{-\alpha}}{\Gamma(1 - \alpha)}$. -/
theorem rlDeriv0_const {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (c : ℝ) :
    rlDeriv0 α (fun _ ↦ c) z = c * (z ^ (-α) / Real.Gamma (1 - α)) := by
  rw [rlDeriv0_eq_riemannLiouvilleDeriv hα0 hα1,
    riemannLiouvilleDeriv_eq_caputoDeriv_add (b := z + 1) hα1 contDiffOn_const ⟨hz, by linarith⟩,
    caputoDeriv_const, zero_add, sub_zero, smul_eq_mul, mul_comm]

/-- Specialization of `rlDeriv0_const` to the unit constant $1$: for $0 < \alpha < 1$ and $z > 0$,
$(D_0^\alpha 1)(z) = z^{-\alpha} / \Gamma(1 - \alpha)$. -/
theorem rlDeriv0_const_one {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    rlDeriv0 α (fun _ ↦ 1) z = z ^ (-α) / Real.Gamma (1 - α) := by
  rw [rlDeriv0_const hα0 hα1 hz 1, one_mul]

/-- Monomial annihilation for `caputoDeriv0` below the ceiling order: whenever
$k < \lceil \alpha \rceil_+$, $({}^C_0 D^\alpha (s \mapsto s^k))(z) = 0$. -/
theorem caputoDeriv0_pow_of_lt {α : ℝ} {k : ℕ} (hk : k < ⌈α⌉₊) (z : ℝ) :
    caputoDeriv0 α (fun s : ℝ ↦ s ^ k) z = 0 := by
  classical
  have hiter : iteratedDeriv ⌈α⌉₊ (fun s : ℝ ↦ s ^ k) = 0 := funext fun s ↦ by
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_mul,
      Pi.zero_apply]
  rw [caputoDeriv0_def]; split_ifs
  · rw [hiter, Pi.zero_apply]
  · rw [caputoDerivOrder_def, hiter, riemannLiouvilleIntegral_zero]

/-- Monomial evaluation for `caputoDeriv0` at or above the ceiling order: for $\alpha > 0$,
$z > 0$, and $\lceil \alpha \rceil_+ \le k$,
$({}^C_0 D^\alpha (s \mapsto s^k))(z) = \frac{k!}{\Gamma(k + 1 - \alpha)} z^{k - \alpha}$. -/
theorem caputoDeriv0_pow_of_le {α z : ℝ} {k : ℕ} (hα : 0 < α) (hz : 0 < z) (hk : ⌈α⌉₊ ≤ k) :
    caputoDeriv0 α (fun s : ℝ ↦ s ^ k) z =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * z ^ ((k : ℝ) - α) := by
  classical
  set n : ℕ := ⌈α⌉₊
  have hfact : ((k - n).factorial : ℝ) * (k.descFactorial n : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hkn_ne : ((k - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [caputoDeriv0_def]; split_ifs with h
  · rw [iteratedDeriv_pow, h, Nat.ceil_natCast, ← Nat.cast_sub hk, Real.rpow_natCast,
      show (k : ℝ) + 1 - (n : ℝ) = ((k - n : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hk]; ring,
      Real.Gamma_nat_eq_factorial, ← hfact, mul_div_cancel_left₀ _ hkn_ne]
  · obtain ⟨_, _, hlt⟩ := ceil_bounds_of_pos_of_ne hα h
    have hiter : EqOn (iteratedDeriv n (fun s : ℝ ↦ s ^ k))
        ((k.descFactorial n : ℝ) • fun s : ℝ ↦ (s - 0) ^ ((k - n : ℕ) : ℝ)) (Ioo 0 z) :=
      fun s _ ↦ by simp [iteratedDeriv_pow, Real.rpow_natCast]
    rw [caputoDerivOrder_def, riemannLiouvilleIntegral_congr hiter,
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hlt)
        (by linarith [Nat.cast_nonneg (α := ℝ) (k - n)]) hz,
      sub_zero, Real.Gamma_nat_eq_factorial,
      show (n : ℝ) - α + ((k - n : ℕ) : ℝ) + 1 = (k : ℝ) + 1 - α by rw [Nat.cast_sub hk]; ring,
      show (n : ℝ) - α + ((k - n : ℕ) : ℝ) = (k : ℝ) - α by rw [Nat.cast_sub hk]; ring,
      ← mul_assoc, ← mul_div_assoc, mul_comm (k.descFactorial n : ℝ), hfact]

/-- Unified monomial power rule for `caputoDeriv0` across all positive orders $\alpha > 0$ and
$z > 0$: vanishes for $k < \lceil \alpha \rceil_+$ and equals
$\frac{k!}{\Gamma(k + 1 - \alpha)} z^{k - \alpha}$ for $k \ge \lceil \alpha \rceil_+$. -/
theorem caputoDeriv0_pow {α z : ℝ} (hα : 0 < α) (hz : 0 < z) (k : ℕ) :
    caputoDeriv0 α (fun s : ℝ ↦ s ^ k) z =
      if k < ⌈α⌉₊ then 0
      else (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * z ^ ((k : ℝ) - α) := by
  split_ifs with hk
  · exact caputoDeriv0_pow_of_lt hk z
  · exact caputoDeriv0_pow_of_le hα hz (not_lt.mp hk)

/-- **Caputo–Riemann–Liouville boundary-defect conversion**: for $n \ge 1$, $n - 1 < \alpha < n$,
$z > 0$, and $g \in C^n(\mathbb{R})$,
$$({}^C_0 D^\alpha g)(z) = (D_0^\alpha g)(z) -
\sum_{k = 0}^{n - 1} \frac{z^{k - \alpha}}{\Gamma(k + 1 - \alpha)} g^{(k)}(0).$$ -/
theorem caputoDeriv0_eq_rlDeriv0_sub_sum {n : ℕ} {α z : ℝ} {g : ℝ → ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ))
    (hz : 0 < z) (hg : ContDiff ℝ n g) :
    caputoDeriv0 α g z = rlDeriv0 α g z -
      ∑ k ∈ Finset.range n,
        (z ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) + 1 - α)) * iteratedDeriv k g 0 := by
  rw [caputoDeriv0_of_Ioo hlo hhi, rlDeriv0_of_Ioo hlo hhi,
    riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum hn hlo hhi hz hg]
  simp only [sub_zero, smul_eq_mul, add_sub_cancel_right]

/-- **Homogeneous initial-value coincidence** for `caputoDeriv0` and `rlDeriv0`: for any
$\alpha > 0$ (both integer and fractional), $z > 0$, and
$g \in C^{\lceil \alpha \rceil_+}(\mathbb{R})$, if $g^{(k)}(0) = 0$ for all
$k < \lceil \alpha \rceil_+$, then $({}^C_0 D^\alpha g)(z) = (D_0^\alpha g)(z)$. -/
theorem caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero {α z : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hz : 0 < z) (hg : ContDiff ℝ ⌈α⌉₊ g)
    (hzero : ∀ k < ⌈α⌉₊, iteratedDeriv k g 0 = 0) :
    caputoDeriv0 α g z = rlDeriv0 α g z := by
  classical
  by_cases h : α = (⌈α⌉₊ : ℝ)
  · rw [caputoDeriv0_def, rlDeriv0_def, ite_eq_left h, ite_eq_left h]
  · obtain ⟨hn, hlo, hhi⟩ := ceil_bounds_of_pos_of_ne hα h
    rw [caputoDeriv0_eq_rlDeriv0_sub_sum hn hlo hhi hz hg,
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), mul_zero], sub_zero]

/-- Additivity of `rlDeriv0` for $\alpha > 0$ and $z > 0$ on $C^{\lceil \alpha \rceil_+}$
functions. -/
theorem rlDeriv0_add {α z : ℝ} (hα : 0 < α) (hz : 0 < z) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ⌈α⌉₊ f) (hg : ContDiff ℝ ⌈α⌉₊ g) :
    rlDeriv0 α (f + g) z = rlDeriv0 α f z + rlDeriv0 α g z := by
  classical
  by_cases h : α = (⌈α⌉₊ : ℝ)
  · rw [rlDeriv0_def, rlDeriv0_def, rlDeriv0_def, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    exact iteratedDeriv_add hf.contDiffAt hg.contDiffAt
  · obtain ⟨hn, hlo, hhi⟩ := ceil_bounds_of_pos_of_ne hα h
    have hcap := caputoDeriv0_add hα hf hg z
    rw [caputoDeriv0_of_Ioo hlo hhi, caputoDeriv0_of_Ioo hlo hhi,
      caputoDeriv0_of_Ioo hlo hhi] at hcap
    rw [rlDeriv0_of_Ioo hlo hhi, rlDeriv0_of_Ioo hlo hhi, rlDeriv0_of_Ioo hlo hhi,
      riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum hn hlo hhi hz
        (show ContDiff ℝ ⌈α⌉₊ (f + g) from hf.add hg),
      riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum hn hlo hhi hz hf,
      riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum hn hlo hhi hz hg, hcap]
    have hsum : (∑ k ∈ Finset.range ⌈α⌉₊,
          ((z - 0) ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) + 1 - α)) •
            iteratedDeriv k (f + g) 0) =
        (∑ k ∈ Finset.range ⌈α⌉₊,
          ((z - 0) ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) + 1 - α)) • iteratedDeriv k f 0) +
        (∑ k ∈ Finset.range ⌈α⌉₊,
          ((z - 0) ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) + 1 - α)) • iteratedDeriv k g 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : (k : WithTop ℕ∞) ≤ ⌈α⌉₊ := by exact_mod_cast (Finset.mem_range.mp hk).le
      rw [iteratedDeriv_add (hf.contDiffAt.of_le hle) (hg.contDiffAt.of_le hle), smul_add]
    rw [hsum]; ring

end Papers.arxiv_2204_08028
