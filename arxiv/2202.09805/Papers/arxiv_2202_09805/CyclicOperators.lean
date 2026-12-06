module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v1),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2202_09805.Basic
public import Papers.arxiv_2202_09805.TrajectoriesAndTrees
public import Papers.arxiv_2202_09805.MahlerCoefficients
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Cyclic Difference Operators and Inverse Operators for Torsion Mahler Trees

Formalization of the cyclic difference operator $\mathcal{D}_\gamma^{(m)}$ and its inverse
$\mathcal{L}_\gamma^{(m)}$ acting on $m \times e$ coefficient arrays over $K$, along with
invertibility, absence of non-trivial fixed points, cyclic shift equivariance, and explicit
evaluation for $p = 3$, $m = 1$, $e = 2$, proven under standard Lean axioms.

## Main declarations

* `CyclicCoeffSpace`: the `K`-vector space `Fin m × ZMod e → K` of cyclic coefficient arrays.
* `cycShift`: the `K`-linear cyclic shift operator `(c_{k, ℓ}) ↦ (c_{k, ℓ + j})`.
* `cyclicDiffOp`: the `K`-linear cyclic difference operator $\mathcal{D}_\gamma^{(m)}$ on
  `Fin m × ZMod (cycleLength τ) → K`.
* `cyclicDiffOp_injective`, `cyclicDiffOp_bijective`, and
  `cyclicDiffOp_no_nontrivial_fixed_point`: invertibility of $\mathcal{D}_\gamma^{(m)}$ and
  absence of non-trivial fixed points when `γ ∈ mahlerCycle τ`.
* `cyclicDiffEquiv` and `cyclicInvOp`: the `K`-linear automorphism and inverse operator
  $\mathcal{L}_\gamma^{(m)} = (\mathcal{D}_\gamma^{(m)})^{-1}$.
* `cyclicDiffOp_comp_cycShift` and `cycShift_cyclicInvOp`: equivariance under cyclic shifts of
  the base cycle element `γ ↦ cyclePow γ j`.
* `cyclicInvOp_three_four_one_example`: explicit evaluation of $\mathcal{L}_{\zeta_4}^{(1)}$
  for `p = 3` and a primitive `4`-th root of unity `ζ₄`.

## Source correspondence

* Section 4.2.2 (`arXiv:2202.09805v1`, `sec:torsion-residues`):
  - Lemma `lem:cyclic-coefficients` and Equation `eq:cyclic-coefficients`:
    `cyclicDiffOp`, `cyclicDiffOp_injective`, `cyclicDiffOp_bijective`,
    `cyclicDiffOp_no_nontrivial_fixed_point`.
  - Definition `defn:cyclic-coefficients`: `cyclicDiffEquiv`, `cyclicInvOp`,
    `cyclicDiffOp_cyclicInvOp`, `cyclicInvOp_cyclicDiffOp`, `cyclicInvOp_apply_eq`.
  - Remark `rem:torsion-residue-independent`: `cycShift`, `cyclicDiffOp_comp_cycShift`,
    `cycShift_cyclicInvOp`.
* Section 5 (`arXiv:2202.09805v1`, Example `EG:nonsummable`):
  - Explicit $\mathcal{L}_{\zeta_4}^{(1)}$ computation:
    `cyclicDiffOp_three_four_one_example`, `cyclicInvOp_three_four_one_example`.
-/

public section

namespace Papers.arxiv_2202_09805

section CyclicCoeffSpaceAndShift

/-- The `K`-vector space of `m × e` cyclic coefficient arrays `(c_{k, ℓ})` indexed by
`k : Fin m` (representing pole order `k.1 + 1` for `1 ≤ k.1 + 1 ≤ m`) and `ℓ : ZMod e`. -/
abbrev CyclicCoeffSpace (K : Type*) (m e : ℕ) : Type _ :=
  Fin m × ZMod e → K

variable {K : Type*} [Field K]

/-- The `K`-linear cyclic shift operator `cyc_j` on `Fin m × ZMod e → K` sending
`(c_{k, ℓ})` to `(c_{k, ℓ + j})`. -/
@[expose]
def cycShift {m e : ℕ} (j : ZMod e) :
    (Fin m × ZMod e → K) →ₗ[K] (Fin m × ZMod e → K) where
  toFun c p := c (p.1, p.2 + j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cycShift_def {m e : ℕ} (j : ZMod e) (c : Fin m × ZMod e → K) :
    cycShift (K := K) j c = fun p ↦ c (p.1, p.2 + j) :=
  rfl

@[simp]
lemma cycShift_apply {m e : ℕ} (j : ZMod e) (c : Fin m × ZMod e → K)
    (k : Fin m) (l : ZMod e) :
    cycShift (K := K) j c (k, l) = c (k, l + j) :=
  rfl

@[simp]
lemma cycShift_zero {m e : ℕ} :
    cycShift (K := K) (m := m) (e := e) 0 = LinearMap.id := by
  ext c ⟨k, l⟩
  simp

lemma cycShift_comp_cycShift {m e : ℕ} (j₁ j₂ : ZMod e) :
    (cycShift (K := K) (m := m) j₁).comp (cycShift j₂) = cycShift (j₁ + j₂) := by
  ext c ⟨k, l⟩
  simp [add_assoc]

@[simp]
lemma cycShift_cycShift {m e : ℕ} (j₁ j₂ : ZMod e) (c : Fin m × ZMod e → K) :
    cycShift j₁ (cycShift j₂ c) = cycShift (j₁ + j₂) c :=
  LinearMap.congr_fun (cycShift_comp_cycShift (K := K) j₁ j₂) c

/-- Every cyclic shift `cycShift j` is bijective with inverse `cycShift (-j)`. -/
lemma cycShift_bijective {m e : ℕ} (j : ZMod e) :
    Function.Bijective (cycShift (K := K) (m := m) j) := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun c ↦ ⟨cycShift (-j) c, ?_⟩⟩
  · ext ⟨k, l⟩
    have h1 := congrFun h (k, l - j)
    simpa using h1
  · ext ⟨k, l⟩
    simp

end CyclicCoeffSpaceAndShift

section CyclicDifferenceOperator

variable {K : Type*} [Field K]

/-- If `2 ≤ p` and `γ ∈ mahlerCycle τ`, then `1 ≤ cycleLength τ` and `NeZero (cycleLength τ)`. -/
lemma one_le_and_neZero_cycleLength_of_mem_mahlerCycle {p : ℕ} (hp : 2 ≤ p)
    {hp1 : 1 ≤ p} {τ : MahlerTree K p hp1} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    1 ≤ cycleLength τ ∧ NeZero (cycleLength τ) := by
  obtain ⟨htree, hfin, _⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
  have htor : IsTorsionTree τ := (isTorsionTree_iff_exists τ).mpr ⟨γ, htree, hfin⟩
  have he_pos : 1 ≤ cycleLength τ := one_le_cycleLength_of_isTorsionTree hp htor
  exact ⟨he_pos, ⟨by omega⟩⟩

variable [CharZero K]

/-- The `K`-linear cyclic difference operator $\mathcal{D}_\gamma^{(m)}$ on
`Fin m × ZMod (cycleLength τ) → K`, defined by
$(\mathcal{D}_\gamma^{(m)} c)_{k, \ell} =
  c_{k, \ell} - \sum_{s = k}^m V^s_k(\gamma^{p^\ell}) c_{s, \ell + 1}$. -/
@[expose]
noncomputable def cyclicDiffOp (p : ℕ) (_hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    (γ : Kˣ) (m : ℕ) :
    (Fin m × ZMod (cycleLength τ) → K) →ₗ[K] (Fin m × ZMod (cycleLength τ) → K) where
  toFun c p₀ :=
    c p₀ -
      ∑ s ∈ Finset.filter (fun s : Fin m ↦ p₀.1.1 ≤ s.1) Finset.univ,
        mahlerCoeff p (s.1 + 1) (p₀.1.1 + 1) (cyclePow (τ := τ) γ p₀.2) * c (s, p₀.2 + 1)
  map_add' c₁ c₂ := by
    ext ⟨k, l⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a c := by
    ext ⟨k, l⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring

lemma cyclicDiffOp_def (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    (γ : Kˣ) (m : ℕ) (c : Fin m × ZMod (cycleLength τ) → K) :
    cyclicDiffOp p hp γ m c = fun p₀ ↦
      c p₀ -
        ∑ s ∈ Finset.filter (fun s : Fin m ↦ p₀.1.1 ≤ s.1) Finset.univ,
          mahlerCoeff p (s.1 + 1) (p₀.1.1 + 1) (cyclePow (τ := τ) γ p₀.2) * c (s, p₀.2 + 1) :=
  rfl

@[simp]
lemma cyclicDiffOp_apply (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    (γ : Kˣ) (m : ℕ) (c : Fin m × ZMod (cycleLength τ) → K)
    (k : Fin m) (l : ZMod (cycleLength τ)) :
    cyclicDiffOp p hp γ m c (k, l) =
      c (k, l) -
        ∑ s ∈ Finset.filter (fun s : Fin m ↦ k.1 ≤ s.1) Finset.univ,
          mahlerCoeff p (s.1 + 1) (k.1 + 1) (cyclePow (τ := τ) γ l) * c (s, l + 1) :=
  rfl

/-- At the highest nonvanishing order `r : Fin m`, the upper-triangular sum in
`cyclicDiffOp` collapses to the single diagonal term `s = r`. -/
lemma cyclicDiffOp_apply_top_of_vanish_above (p : ℕ) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} (γ : Kˣ) (m : ℕ)
    {c : Fin m × ZMod (cycleLength τ) → K} {r : Fin m}
    (hvanish : ∀ s : Fin m, r.1 < s.1 → ∀ l : ZMod (cycleLength τ), c (s, l) = 0)
    (l : ZMod (cycleLength τ)) :
    cyclicDiffOp p hp γ m c (r, l) =
      c (r, l) -
        mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l) * c (r, l + 1) := by
  rw [cyclicDiffOp_apply]
  congr 1
  refine Finset.sum_eq_single r ?_ ?_
  · intro s hs hsr
    have hle : r.1 ≤ s.1 := (Finset.mem_filter.mp hs).2
    have hne : r.1 ≠ s.1 := fun heq ↦ hsr (Fin.ext heq.symm)
    rw [hvanish s (by omega) (l + 1), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩) hnot

/-- The product of the diagonal Mahler coefficients `V^{r+1}_{r+1}(γ^{p^ℓ})` around a full
Mahler cycle `ℓ ∈ ZMod (cycleLength τ)` cannot equal `1` when `2 ≤ p` and `γ ∈ mahlerCycle τ`. -/
lemma prod_mahlerCoeff_self_cyclePow_ne_one {p m : ℕ} (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (r : Fin m) :
    let _ : NeZero (cycleLength τ) := (one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ).2
    ∏ l : ZMod (cycleLength τ),
        mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l) ≠ 1 := by
  obtain ⟨he_pos, hne_e⟩ := one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ
  dsimp only
  set e := cycleLength τ
  let P : K := ∏ l : ZMod e, ((cyclePow (τ := τ) γ l : Kˣ) : K)
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l _
    exact (cyclePow (τ := τ) γ l).ne_zero
  have hP_pow : P ^ p = P := by
    have hshift :
        (∏ l : ZMod e, ((cyclePow (τ := τ) γ (l + 1) : Kˣ) : K)) = P :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod e))
        (fun l : ZMod e ↦ ((cyclePow (τ := τ) γ l : Kˣ) : K))
    have hterm :
        ∀ l : ZMod e,
          ((cyclePow (τ := τ) γ (l + 1) : Kˣ) : K) =
            ((cyclePow (τ := τ) γ l : Kˣ) : K) ^ p := by
      intro l
      have hcast1 : (1 : ZMod e) = ((1 : ℕ) : ZMod e) := Nat.cast_one.symm
      have h1 : cyclePow (τ := τ) γ (l + 1) = (cyclePow (τ := τ) γ l) ^ p := by
        rw [← cyclePow_add hγ l 1, hcast1,
          cyclePow_natCast (cyclePow_mem_mahlerCycle hγ l) 1, pow_one]
      rw [h1, Units.val_pow_eq_pow_val]
    calc P ^ p = ∏ l : ZMod e, ((cyclePow (τ := τ) γ l : Kˣ) : K) ^ p :=
          (Finset.prod_pow _ _ _).symm
      _ = ∏ l : ZMod e, ((cyclePow (τ := τ) γ (l + 1) : Kˣ) : K) :=
          Finset.prod_congr rfl fun l _ ↦ (hterm l).symm
      _ = P := hshift
  have hP_zpow :
      (∏ l : ZMod e,
        ((cyclePow (τ := τ) γ l : Kˣ) : K) ^
          (((r.1 + 1 : ℕ) : ℤ) - (p : ℤ) * ((r.1 + 1 : ℕ) : ℤ))) =
      1 := by
    have hprod_zpow :
        (∏ l : ZMod e,
          ((cyclePow (τ := τ) γ l : Kˣ) : K) ^
            (((r.1 + 1 : ℕ) : ℤ) - (p : ℤ) * ((r.1 + 1 : ℕ) : ℤ))) =
        P ^ (((r.1 + 1 : ℕ) : ℤ) - (p : ℤ) * ((r.1 + 1 : ℕ) : ℤ)) :=
      Finset.prod_zpow _ _ _
    have h1_sub_p : P ^ ((1 : ℤ) - (p : ℤ)) = 1 := by
      rw [zpow_sub₀ hP_ne, zpow_one, zpow_natCast, hP_pow, div_self hP_ne]
    have hexp :
        ((r.1 + 1 : ℕ) : ℤ) - (p : ℤ) * ((r.1 + 1 : ℕ) : ℤ) =
          ((1 : ℤ) - (p : ℤ)) * ((r.1 + 1 : ℕ) : ℤ) := by
      ring
    rw [hprod_zpow, hexp, zpow_mul, h1_sub_p, one_zpow]
  have hprod_diag :
      (∏ l : ZMod e, mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l)) =
        ((p : K) ^ (e * (r.1 + 1)))⁻¹ := by
    simp_rw [mahlerCoeff_self (p := p) (m := r.1 + 1) (by omega) (by omega)]
    rw [Finset.prod_mul_distrib, hP_zpow, mul_one, Finset.prod_const, Finset.card_univ,
      ZMod.card, ← inv_pow, ← pow_mul, mul_comm (r.1 + 1) e, inv_pow]
  intro heq
  rw [hprod_diag] at heq
  have hp_pow_eq : (p : K) ^ (e * (r.1 + 1)) = 1 := inv_eq_one.mp heq
  have hnat : p ^ (e * (r.1 + 1)) = 1 := by
    exact_mod_cast hp_pow_eq
  have hexp_pos : 1 ≤ e * (r.1 + 1) := Nat.mul_pos he_pos (by omega)
  have hpow_ge : 2 ≤ p ^ (e * (r.1 + 1)) := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (e * (r.1 + 1)) := Nat.pow_le_pow_right (by omega) hexp_pos
  omega

/-- **Lemma `lem:cyclic-coefficients` (injectivity)**: for `γ ∈ mahlerCycle τ`,
$\mathcal{D}_\gamma^{(m)}$ is injective. -/
theorem cyclicDiffOp_injective (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ) :
    Function.Injective (cyclicDiffOp (K := K) p hp (τ := τ) γ m) := by
  classical
  obtain ⟨_, hne_e⟩ := one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ
  set e := cycleLength τ
  rw [injective_iff_map_eq_zero]
  intro c hc0
  by_contra hc_ne
  have hex : ∃ p₀ : Fin m × ZMod e, c p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc_ne (funext hall)
  rcases hex with ⟨⟨k₀, l₀⟩, hkl₀⟩
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun k : Fin m ↦ ∃ l : ZMod e, c (k, l) ≠ 0)
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ⟨l₀, hkl₀⟩⟩⟩
  let r : Fin m := S.max' hS_ne
  have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨lr, hclr⟩ := (Finset.mem_filter.mp hr_mem).2
  have hvanish : ∀ s : Fin m, r.1 < s.1 → ∀ l : ZMod e, c (s, l) = 0 := by
    intro s hs l
    by_contra hsl
    have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨l, hsl⟩⟩
    have hs_le : s ≤ r := Finset.le_max' S s hs_mem
    exact absurd hs (not_lt_of_ge hs_le)
  have hrec :
      ∀ l : ZMod e,
        c (r, l) =
          mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l) * c (r, l + 1) := by
    intro l
    have h0 : cyclicDiffOp p hp γ m c (r, l) = 0 := congrFun hc0 (r, l)
    rw [cyclicDiffOp_apply_top_of_vanish_above p hp γ m hvanish l, sub_eq_zero] at h0
    exact h0
  have hnonzero_all : ∀ l : ZMod e, c (r, l) ≠ 0 := by
    intro l₁ hl₁
    have hback : ∀ n : ℕ, c (r, l₁ - (n : ZMod e)) = 0 := by
      intro n
      induction n with
      | zero => simpa using hl₁
      | succ n ih =>
        have hstep := hrec (l₁ - ((n + 1 : ℕ) : ZMod e))
        have hplus : l₁ - ((n + 1 : ℕ) : ZMod e) + 1 = l₁ - (n : ZMod e) := by
          push_cast
          ring
        rw [hplus, ih, mul_zero] at hstep
        exact hstep
    have hzero_lr := hback (l₁ - lr).val
    rw [ZMod.natCast_zmod_val, sub_sub_cancel] at hzero_lr
    exact hclr hzero_lr
  have hprod_c_ne : (∏ l : ZMod e, c (r, l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ hnonzero_all l
  have hprod_eq :
      (∏ l : ZMod e, c (r, l)) =
        (∏ l : ZMod e, mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l)) *
          (∏ l : ZMod e, c (r, l)) := by
    calc (∏ l : ZMod e, c (r, l))
        = ∏ l : ZMod e,
            (mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l) * c (r, l + 1)) :=
          Finset.prod_congr rfl fun l _ ↦ hrec l
      _ = (∏ l : ZMod e, mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l)) *
            (∏ l : ZMod e, c (r, l + 1)) :=
          Finset.prod_mul_distrib
      _ = (∏ l : ZMod e, mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l)) *
            (∏ l : ZMod e, c (r, l)) := by
          congr 1
          exact Equiv.prod_comp (Equiv.addRight (1 : ZMod e)) (fun l : ZMod e ↦ c (r, l))
  have hdiag_one :
      (∏ l : ZMod e, mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ l)) = 1 :=
    mul_right_cancel₀ hprod_c_ne (hprod_eq.symm.trans (one_mul _).symm)
  exact prod_mahlerCoeff_self_cyclePow_ne_one hp hγ r hdiag_one

/-- **Lemma `lem:cyclic-coefficients` (bijectivity)**: for `γ ∈ mahlerCycle τ`,
$\mathcal{D}_\gamma^{(m)}$ is a bijective linear endomorphism of
`Fin m × ZMod (cycleLength τ) → K`. -/
theorem cyclicDiffOp_bijective (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ) :
    Function.Bijective (cyclicDiffOp (K := K) p hp (τ := τ) γ m) := by
  obtain ⟨_, hne_e⟩ := one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ
  have hinj := cyclicDiffOp_injective p hp (τ := τ) hγ m
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Lemma `lem:cyclic-coefficients` (no non-trivial fixed points)**: for `γ ∈ mahlerCycle τ`,
if $\mathcal{D}_\gamma^{(m)}(c) = c$, then `c = 0`. -/
theorem cyclicDiffOp_no_nontrivial_fixed_point (p : ℕ) (hp : 2 ≤ p)
    {τ : MahlerTree K p (by omega)} {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ)
    {c : Fin m × ZMod (cycleLength τ) → K}
    (hfix : cyclicDiffOp p hp γ m c = c) :
    c = 0 := by
  classical
  obtain ⟨_, hne_e⟩ := one_le_and_neZero_cycleLength_of_mem_mahlerCycle hp hγ
  by_contra hc_ne
  have hex : ∃ p₀ : Fin m × ZMod (cycleLength τ), c p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc_ne (funext hall)
  rcases hex with ⟨⟨k₀, l₀⟩, hkl₀⟩
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun k : Fin m ↦ ∃ l : ZMod (cycleLength τ), c (k, l) ≠ 0)
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ⟨l₀, hkl₀⟩⟩⟩
  let r : Fin m := S.max' hS_ne
  have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨lr, hclr⟩ := (Finset.mem_filter.mp hr_mem).2
  have hvanish : ∀ s : Fin m, r.1 < s.1 → ∀ l : ZMod (cycleLength τ), c (s, l) = 0 := by
    intro s hs l
    by_contra hsl
    have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨l, hsl⟩⟩
    have hs_le : s ≤ r := Finset.le_max' S s hs_mem
    exact absurd hs (not_lt_of_ge hs_le)
  have htop : cyclicDiffOp p hp γ m c (r, lr - 1) = c (r, lr - 1) :=
    congrFun hfix (r, lr - 1)
  rw [cyclicDiffOp_apply_top_of_vanish_above p hp γ m hvanish (lr - 1), sub_add_cancel,
    sub_eq_self] at htop
  have hdiag_ne :
      mahlerCoeff p (r.1 + 1) (r.1 + 1) (cyclePow (τ := τ) γ (lr - 1)) ≠ 0 := by
    rw [mahlerCoeff_self (p := p) (m := r.1 + 1) (by omega) (by omega)]
    refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))) ?_
    exact zpow_ne_zero _ (cyclePow (τ := τ) γ (lr - 1)).ne_zero
  rcases mul_eq_zero.mp htop with h0 | h0
  · exact hdiag_ne h0
  · exact hclr h0

end CyclicDifferenceOperator

section InverseCyclicOperator

variable {K : Type*} [Field K] [CharZero K]

/-- **Definition `defn:cyclic-coefficients` (linear equivalence)**: the `K`-linear automorphism
$\mathcal{D}_\gamma^{(m)}$ of `Fin m × ZMod (cycleLength τ) → K` for `γ ∈ mahlerCycle τ`. -/
noncomputable def cyclicDiffEquiv (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ) :
    (Fin m × ZMod (cycleLength τ) → K) ≃ₗ[K] (Fin m × ZMod (cycleLength τ) → K) :=
  LinearEquiv.ofBijective (cyclicDiffOp (K := K) p hp (τ := τ) γ m)
    (cyclicDiffOp_bijective p hp hγ m)

/-- **Definition `defn:cyclic-coefficients`**: the inverse cyclic operator
$\mathcal{L}_\gamma^{(m)} := (\mathcal{D}_\gamma^{(m)})^{-1}$. -/
@[expose]
noncomputable def cyclicInvOp (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ) :
    (Fin m × ZMod (cycleLength τ) → K) →ₗ[K] (Fin m × ZMod (cycleLength τ) → K) :=
  (cyclicDiffEquiv (K := K) p hp hγ m).symm.toLinearMap

lemma cyclicInvOp_def (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ) :
    cyclicInvOp (K := K) p hp hγ m = (cyclicDiffEquiv (K := K) p hp hγ m).symm.toLinearMap :=
  rfl

@[simp]
theorem cyclicDiffOp_cyclicInvOp (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ)
    (d : Fin m × ZMod (cycleLength τ) → K) :
    cyclicDiffOp p hp γ m (cyclicInvOp p hp hγ m d) = d :=
  (cyclicDiffEquiv (K := K) p hp hγ m).apply_symm_apply d

@[simp]
theorem cyclicInvOp_cyclicDiffOp (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ)
    (c : Fin m × ZMod (cycleLength τ) → K) :
    cyclicInvOp p hp hγ m (cyclicDiffOp p hp γ m c) = c :=
  (cyclicDiffEquiv (K := K) p hp hγ m).symm_apply_apply c

/-- Defining recurrence satisfied by $c = \mathcal{L}_\gamma^{(m)}(d)$:
$c_{k, \ell} - \sum_{s = k}^m V^s_k(\gamma^{p^\ell}) c_{s, \ell + 1} = d_{k, \ell}$. -/
theorem cyclicInvOp_apply_eq (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ)
    (d : Fin m × ZMod (cycleLength τ) → K)
    (k : Fin m) (l : ZMod (cycleLength τ)) :
    cyclicInvOp p hp hγ m d (k, l) -
      ∑ s ∈ Finset.filter (fun s : Fin m ↦ k.1 ≤ s.1) Finset.univ,
        mahlerCoeff p (s.1 + 1) (k.1 + 1) (cyclePow (τ := τ) γ l) *
          cyclicInvOp p hp hγ m d (s, l + 1) =
      d (k, l) := by
  have h := congrFun (cyclicDiffOp_cyclicInvOp p hp hγ m d) (k, l)
  rw [cyclicDiffOp_apply] at h
  exact h

end InverseCyclicOperator

section CyclicShiftEquivariance

variable {K : Type*} [Field K] [CharZero K]

/-- **Remark `rem:torsion-residue-independent` (forward operator)**: replacing the base cycle
element `γ ∈ mahlerCycle τ` by `γ' := cyclePow τ γ j` intertwines $\mathcal{D}_\gamma^{(m)}$
with the cyclic shift `cycShift j`:
$\mathcal{D}_{\gamma'}^{(m)} \circ \mathrm{cyc}_j =
  \mathrm{cyc}_j \circ \mathcal{D}_\gamma^{(m)}$. -/
theorem cyclicDiffOp_comp_cycShift (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ) (j : ZMod (cycleLength τ))
    (c : Fin m × ZMod (cycleLength τ) → K) :
    cyclicDiffOp p hp (cyclePow (τ := τ) γ j) m (cycShift j c) =
      cycShift j (cyclicDiffOp p hp γ m c) := by
  ext ⟨k, l⟩
  change cyclicDiffOp p hp (cyclePow (τ := τ) γ j) m (cycShift j c) (k, l) =
    cyclicDiffOp p hp γ m c (k, l + j)
  rw [cyclicDiffOp_apply, cyclicDiffOp_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [cycShift_apply]
  have hpow : cyclePow (τ := τ) (cyclePow (τ := τ) γ j) l = cyclePow (τ := τ) γ (l + j) := by
    rw [cyclePow_add hγ j l, add_comm j l]
  have hidx : l + 1 + j = l + j + 1 := add_right_comm l 1 j
  rw [hpow, hidx]

/-- **Remark `rem:torsion-residue-independent` (inverse operator)**: cyclic shifts intertwine
$\mathcal{L}_{\gamma'}^{(m)}$ and $\mathcal{L}_\gamma^{(m)}$ for `γ' = cyclePow τ γ j`, i.e.,
$\mathrm{cyc}_j(\mathcal{L}_\gamma^{(m)}(d)) = \mathcal{L}_{\gamma'}^{(m)}(\mathrm{cyc}_j(d))$. -/
theorem cycShift_cyclicInvOp (p : ℕ) (hp : 2 ≤ p) {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (m : ℕ) (j : ZMod (cycleLength τ))
    (d : Fin m × ZMod (cycleLength τ) → K) :
    cycShift j (cyclicInvOp p hp hγ m d) =
      cyclicInvOp p hp (cyclePow_mem_mahlerCycle hγ j) m (cycShift j d) := by
  apply cyclicDiffOp_injective p hp (τ := τ) (cyclePow_mem_mahlerCycle hγ j) m
  rw [cyclicDiffOp_comp_cycShift p hp hγ m j, cyclicDiffOp_cyclicInvOp,
    cyclicDiffOp_cyclicInvOp]

end CyclicShiftEquivariance

section ExplicitCyclicInverseExample

variable {K : Type*} [Field K]

/-- For `p = 3` and a primitive `4`-th root of unity `ζ₄ : Kˣ`, `ζ₄` lies in the Mahler cycle
of `τ = mahlerTreeOf 3 _ ζ₄`. -/
lemma mem_mahlerCycle_mahlerTreeOf_primitiveRoot_four {ζ₄ : Kˣ} (hζ₄ : IsPrimitiveRoot ζ₄ 4) :
    ζ₄ ∈ mahlerCycle (mahlerTreeOf 3 (by omega) ζ₄) := by
  have hord : orderOf ζ₄ = 4 := hζ₄.eq_orderOf.symm
  have hfin : IsOfFinOrder ζ₄ := hζ₄.isOfFinOrder (by omega)
  have hcop : Nat.Coprime (orderOf ζ₄) 3 := by
    rw [hord]
    decide
  exact mem_mahlerCycle_iff_orderOf.mpr ⟨rfl, hfin, hcop⟩

variable [CharZero K]

/-- **Example `EG:nonsummable` (forward check)**: for `p = 3`, a primitive `4`-th root of unity
`ζ₄ : Kˣ`, and `m = 1`, $\mathcal{D}_{\zeta_4}^{(1)}$ sends $(\zeta_4^3 / 4, \zeta_4 / 4)$ to
$(\zeta_4^3 / 6, \zeta_4 / 6)$. -/
theorem cyclicDiffOp_three_four_one_example {ζ₄ : Kˣ} (hζ₄ : IsPrimitiveRoot ζ₄ 4)
    {c d : Fin 1 × ZMod (cycleLength (mahlerTreeOf 3 (by omega) ζ₄)) → K}
    (hc0 : c (0, 0) = (ζ₄ : K) ^ 3 / 4) (hc1 : c (0, 1) = (ζ₄ : K) / 4)
    (hd0 : d (0, 0) = (ζ₄ : K) ^ 3 / 6) (hd1 : d (0, 1) = (ζ₄ : K) / 6) :
    cyclicDiffOp 3 (by omega) ζ₄ 1 c = d := by
  set τ := mahlerTreeOf 3 (by omega) ζ₄
  have he : cycleLength τ = 2 := cycleLength_mahlerTreeOf_primitiveRoot_four hζ₄
  have hne_e : NeZero (cycleLength τ) := ⟨by omega⟩
  have hζ₄_mem : ζ₄ ∈ mahlerCycle τ := mem_mahlerCycle_mahlerTreeOf_primitiveRoot_four hζ₄
  have hz_pow4 : (ζ₄ : K) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζ₄.pow_eq_one, Units.val_one]
  have hz_ne : (ζ₄ : K) ≠ 0 := ζ₄.ne_zero
  have hfilter :
      Finset.filter (fun s : Fin 1 ↦ (0 : Fin 1).1 ≤ s.1) Finset.univ = {(0 : Fin 1)} := by
    decide
  have h0_add_1 : (0 : ZMod (cycleLength τ)) + 1 = 1 := zero_add 1
  have h1_add_1 : (1 : ZMod (cycleLength τ)) + 1 = 0 := by
    have h2 : ((2 : ℕ) : ZMod (cycleLength τ)) = 0 := by
      rw [← he]
      exact ZMod.natCast_self (cycleLength τ)
    calc (1 : ZMod (cycleLength τ)) + 1 = ((2 : ℕ) : ZMod (cycleLength τ)) := by norm_num
      _ = 0 := h2
  ext ⟨k, l⟩
  cases k using Fin.cases with
  | succ i => exact Fin.elim0 i
  | zero =>
    have hl_lt : l.val < 2 := he ▸ ZMod.val_lt l
    interval_cases hlv : l.val
    · have hl0 : l = 0 := ZMod.val_injective (cycleLength τ) (by simpa using hlv)
      subst hl0
      have hV0 :
          mahlerCoeff 3 ((0 : Fin 1).1 + 1) ((0 : Fin 1).1 + 1) ζ₄ =
            ((3 : K) ^ 1)⁻¹ * ((ζ₄ : K) ^ ((1 : ℤ) - (3 * 1 : ℤ))) :=
        mahlerCoeff_self (p := 3) (m := 1) (by omega) (by omega) ζ₄
      rw [cyclicDiffOp_apply, hfilter, Finset.sum_singleton, h0_add_1, cyclePow_zero,
        hV0, hc0, hc1, hd0]
      norm_num
      have hz_inv2 : ((ζ₄ : K) ^ 2)⁻¹ * (ζ₄ : K) = (ζ₄ : K) ^ 3 := by
        rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 hz_ne)]
        calc (ζ₄ : K) = (ζ₄ : K) * 1 := (mul_one _).symm
          _ = (ζ₄ : K) * (ζ₄ : K) ^ 4 := by rw [hz_pow4]
          _ = (ζ₄ : K) ^ 2 * (ζ₄ : K) ^ 3 := by ring
      calc (ζ₄ : K) ^ 3 / 4 - 1 / 3 * ((ζ₄ : K) ^ 2)⁻¹ * ((ζ₄ : K) / 4)
          = (ζ₄ : K) ^ 3 / 4 - 1 / 3 * (((ζ₄ : K) ^ 2)⁻¹ * (ζ₄ : K)) / 4 := by ring
        _ = (ζ₄ : K) ^ 3 / 4 - 1 / 3 * ((ζ₄ : K) ^ 3) / 4 := by rw [hz_inv2]
        _ = (ζ₄ : K) ^ 3 / 6 := by ring
    · have hfact : Fact (1 < cycleLength τ) := ⟨by omega⟩
      have hl1 : l = 1 :=
        ZMod.val_injective (cycleLength τ) (by rw [hlv, ZMod.val_one (cycleLength τ)])
      subst hl1
      have hcp1 : cyclePow (τ := τ) ζ₄ 1 = ζ₄ ^ 3 := by
        have hcast1 : (1 : ZMod (cycleLength τ)) = ((1 : ℕ) : ZMod (cycleLength τ)) :=
          Nat.cast_one.symm
        rw [hcast1, cyclePow_natCast hζ₄_mem 1, pow_one]
      have hV1 :
          mahlerCoeff 3 ((0 : Fin 1).1 + 1) ((0 : Fin 1).1 + 1) (ζ₄ ^ 3) =
            ((3 : K) ^ 1)⁻¹ * (((ζ₄ ^ 3 : Kˣ) : K) ^ ((1 : ℤ) - (3 * 1 : ℤ))) :=
        mahlerCoeff_self (p := 3) (m := 1) (by omega) (by omega) (ζ₄ ^ 3)
      rw [cyclicDiffOp_apply, hfilter, Finset.sum_singleton, h1_add_1, hcp1,
        hV1, Units.val_pow_eq_pow_val, hc0, hc1, hd1]
      norm_num
      have hz_inv6 : (((ζ₄ : K) ^ 3) ^ 2)⁻¹ * ((ζ₄ : K) ^ 3) = (ζ₄ : K) := by
        rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 (pow_ne_zero 3 hz_ne))]
        calc (ζ₄ : K) ^ 3 = (ζ₄ : K) ^ 3 * 1 := (mul_one _).symm
          _ = (ζ₄ : K) ^ 3 * (ζ₄ : K) ^ 4 := by rw [hz_pow4]
          _ = ((ζ₄ : K) ^ 3) ^ 2 * (ζ₄ : K) := by ring
      calc (ζ₄ : K) / 4 - 1 / 3 * (((ζ₄ : K) ^ 3) ^ 2)⁻¹ * ((ζ₄ : K) ^ 3 / 4)
          = (ζ₄ : K) / 4 - 1 / 3 * ((((ζ₄ : K) ^ 3) ^ 2)⁻¹ * ((ζ₄ : K) ^ 3)) / 4 := by
              ring
        _ = (ζ₄ : K) / 4 - 1 / 3 * (ζ₄ : K) / 4 := by rw [hz_inv6]
        _ = (ζ₄ : K) / 6 := by ring

/-- **Example `EG:nonsummable`**: for `p = 3`, a primitive `4`-th root of unity `ζ₄ : Kˣ`, and
`m = 1`, $\mathcal{L}_{\zeta_4}^{(1)}$ sends $(\zeta_4^3 / 6, \zeta_4 / 6)$ to
$(\zeta_4^3 / 4, \zeta_4 / 4)$. -/
theorem cyclicInvOp_three_four_one_example {ζ₄ : Kˣ} (hζ₄ : IsPrimitiveRoot ζ₄ 4)
    {c d : Fin 1 × ZMod (cycleLength (mahlerTreeOf 3 (by omega) ζ₄)) → K}
    (hc0 : c (0, 0) = (ζ₄ : K) ^ 3 / 4) (hc1 : c (0, 1) = (ζ₄ : K) / 4)
    (hd0 : d (0, 0) = (ζ₄ : K) ^ 3 / 6) (hd1 : d (0, 1) = (ζ₄ : K) / 6) :
    cyclicInvOp 3 (by omega) (mem_mahlerCycle_mahlerTreeOf_primitiveRoot_four hζ₄) 1 d = c := by
  rw [← cyclicDiffOp_three_four_one_example hζ₄ hc0 hc1 hd0 hd1, cyclicInvOp_cyclicDiffOp]

end ExplicitCyclicInverseExample

attribute [nolint defsWithUnderscore]
  CyclicCoeffSpace cycShift cyclicDiffOp cyclicDiffEquiv cyclicInvOp

end Papers.arxiv_2202_09805
