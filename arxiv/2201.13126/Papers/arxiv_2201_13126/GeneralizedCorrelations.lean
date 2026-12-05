module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2201_13126.DrudeWeights

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized Current Correlations and Their Symmetries

Formalizes the four-index generalized current-current correlations $C^{l,m}_{i,j}$, their
hydrodynamic projections onto pseudoenergy fluctuations, full $\mathfrak{S}_4$ index permutation
symmetry, specializations to $(c_2, D, R)$, infinite-capacity limit, and finite-sum reductions in
the single-temperature i.i.d. box-ball system (`arXiv:2201.13126`).

## Main declarations

- `BoxBallSystem.velExt1T`, `BoxBallSystem.genCorrTBA`, `BoxBallSystem.genCorrInfTBA`,
  `BoxBallSystem.genCorrInfInfTBA`, `BoxBallSystem.genCorrExtTBA`: extended-capacity velocity
  $v^{(a)}_k(z)$ ($a \in \mathbb{N}_\infty$) and four-index generalized correlations
  $C^{l,m}_{i,j}(z)$, $C^{l,m}_{\infty,j}(z)$, $C^{l,m}_{\infty,\infty}(z)$, and
  $C^{a_0,a_1}_{a_2,a_3}(z)$.
- `BoxBallSystem.genCorrExtTBA_perm`, `BoxBallSystem.genCorrTBA_perm`: full $\mathfrak{S}_4$
  permutation invariance across finite and infinite indices.
- `BoxBallSystem.genCorrTBA_eq_hydro_proj`, `BoxBallSystem.genCorrInfTBA_eq_hydro_proj`,
  `BoxBallSystem.genCorrInfInfTBA_eq_hydro_proj`, `BoxBallSystem.genCorrInfInfTBA_specializations`:
  hydrodynamic projection formulas and specializations to $(c_2, D, R)$ plus soliton-current
  duality $C^{1,1}_{\infty,\infty} = C^{\infty,\infty}_{1,1}$.
- `BoxBallSystem.tendsto_genCorrTBA_atTop`, `BoxBallSystem.genCorrInfInfTBA_eq_sum_Ico`,
  `BoxBallSystem.genCorrTBA_eq_sum_Ico_add_rat`: infinite-capacity limit
  $\lim_{j \to \infty} C^{l,m}_{i,j} = C^{l,m}_{\infty,i}$, finite-sum interpolation between $c_2$
  and $D$, and exact rational reduction for all finite indices $(l, m, i, j)$.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.4 (, , , lines
  609--819): generalized current correlations, hydrodynamic projection, $\mathfrak{S}_4$ symmetry,
  specializations to $(c_2, D, R)$, and finite-sum formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter Finset
open scoped Topology

private lemma one_add_pos {z : ℝ} (hz0 : 0 ≤ z) : 0 < 1 + z := by linarith
private lemma one_sub_pos {z : ℝ} (hz1 : z < 1) : 0 < 1 - z := by linarith
private lemma one_add_pow_pos {z : ℝ} (hz0 : 0 ≤ z) (n : ℕ) : 0 < 1 + z ^ n := by
  linarith [pow_nonneg hz0 n]

private lemma hasSum_of_eq_of_ge {f g : ℕ → ℝ} {B : ℝ} (hg : HasSum g B) (N : ℕ)
    (heq : ∀ k, N ≤ k → f k = g k) :
    HasSum f ((∑ k ∈ Finset.range N, f k) + (B - ∑ k ∈ Finset.range N, g k)) := by
  have hd : HasSum (fun k ↦ if k < N then f k - g k else 0)
      (∑ k ∈ Finset.range N, (f k - g k)) := by
    rw [show (∑ k ∈ Finset.range N, (f k - g k)) =
        ∑ k ∈ Finset.range N, (if k < N then f k - g k else 0) from
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hnk : ¬ k < N := by simpa [Finset.mem_range] using hk
      simp [hnk]
  have hsum := hg.add hd
  rw [Finset.sum_sub_distrib,
    show B + ((∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range N, g k) =
      (∑ k ∈ Finset.range N, f k) + (B - ∑ k ∈ Finset.range N, g k) by ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  by_cases hk : k < N
  · simp [hk]
  · simp [hk, heq k (Nat.le_of_not_lt hk)]

private lemma sum_range_succ_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ i ∈ Finset.Ico 1 (m + 1), f i := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]

/-! ### 1. Extended Velocities, Generalized Correlations, and `S_4` Symmetry -/

/-- Extended-capacity effective velocity $v^{(a)}_k(z)$ for $a \in \mathbb{N}_\infty$ (`ENat`),
unifying finite capacities $l \in \mathbb{N}$ and infinite capacity $\infty = \top$. -/
noncomputable def velExt1T (a : ℕ∞) (z : ℝ) (k : ℕ) : ℝ :=
  match a with
  | ⊤ => velInf1T z k
  | (l : ℕ) => vel1T l z k

/-- Definitional equality for `BoxBallSystem.velExt1T`. -/
lemma velExt1T_def (a : ℕ∞) (z : ℝ) (k : ℕ) :
    velExt1T a z k = match a with | ⊤ => velInf1T z k | (l : ℕ) => vel1T l z k := by rfl

@[simp, grind =] lemma velExt1T_coe (l : ℕ) (z : ℝ) (k : ℕ) :
    velExt1T (l : ℕ∞) z k = vel1T l z k := by rfl

@[simp, grind =] lemma velExt1T_top (z : ℝ) (k : ℕ) :
    velExt1T ⊤ z k = velInf1T z k := by rfl

/-- Generalized current-current correlation $C^{l,m}_{i,j}(z) =
\sum_{k=1}^\infty \rho_k(z)\sigma_k(z)(\rho_k(z)+\sigma_k(z))
v^{(i)}_k(z) v^{(j)}_k(z) v^{(l)}_k(z) v^{(m)}_k(z)$ for finite indices
$i, j, l, m \in \mathbb{N}$. -/
noncomputable def genCorrTBA (l m i j : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, corrSpeciesWeight z (k + 1) *
    vel1T i z (k + 1) * vel1T j z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1)

/-- Definitional equality for `BoxBallSystem.genCorrTBA`. -/
lemma genCorrTBA_def (l m i j : ℕ) (z : ℝ) :
    genCorrTBA l m i j z = ∑' k : ℕ, corrSpeciesWeight z (k + 1) *
      vel1T i z (k + 1) * vel1T j z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1) := by rfl

/-- Generalized current correlation $C^{l,m}_{\infty, j}(z)$ with one infinite index. -/
noncomputable def genCorrInfTBA (l m j : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, corrSpeciesWeight z (k + 1) *
    velInf1T z (k + 1) * vel1T j z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1)

/-- Definitional equality for `BoxBallSystem.genCorrInfTBA`. -/
lemma genCorrInfTBA_def (l m j : ℕ) (z : ℝ) :
    genCorrInfTBA l m j z = ∑' k : ℕ, corrSpeciesWeight z (k + 1) *
      velInf1T z (k + 1) * vel1T j z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1) := by rfl

/-- Generalized current correlation $C^{l,m}_{\infty, \infty}(z)$ with two infinite indices. -/
noncomputable def genCorrInfInfTBA (l m : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, corrSpeciesWeight z (k + 1) *
    velInf1T z (k + 1) ^ 2 * vel1T l z (k + 1) * vel1T m z (k + 1)

/-- Definitional equality for `BoxBallSystem.genCorrInfInfTBA`. -/
lemma genCorrInfInfTBA_def (l m : ℕ) (z : ℝ) :
    genCorrInfInfTBA l m z = ∑' k : ℕ, corrSpeciesWeight z (k + 1) *
      velInf1T z (k + 1) ^ 2 * vel1T l z (k + 1) * vel1T m z (k + 1) := by rfl

/-- Extended generalized correlation $C^{a_0, a_1}_{a_2, a_3}(z)$ for arbitrary
$a_0, a_1, a_2, a_3 \in \mathbb{N}_\infty$, unifying finite and $\infty$ indices. -/
noncomputable def genCorrExtTBA (a : Fin 4 → ℕ∞) (z : ℝ) : ℝ :=
  ∑' k : ℕ, corrSpeciesWeight z (k + 1) * ∏ r : Fin 4, velExt1T (a r) z (k + 1)

/-- Definitional equality for `BoxBallSystem.genCorrExtTBA`. -/
lemma genCorrExtTBA_def (a : Fin 4 → ℕ∞) (z : ℝ) :
    genCorrExtTBA a z =
      ∑' k : ℕ, corrSpeciesWeight z (k + 1) * ∏ r : Fin 4, velExt1T (a r) z (k + 1) := by rfl

/-- Agreement of `genCorrExtTBA` on finite indices `(l, m, i, j)` with `genCorrTBA l m i j z`. -/
theorem genCorrExtTBA_coe (l m i j : ℕ) (z : ℝ) :
    genCorrExtTBA ![((l : ℕ∞)), (m : ℕ∞), (i : ℕ∞), (j : ℕ∞)] z = genCorrTBA l m i j z := by
  rw [genCorrExtTBA_def, genCorrTBA_def]
  refine tsum_congr fun k ↦ ?_
  rw [Fin.prod_univ_four]
  change corrSpeciesWeight z (k + 1) *
    (vel1T l z (k + 1) * vel1T m z (k + 1) * vel1T i z (k + 1) * vel1T j z (k + 1)) = _
  ring

/-- Agreement of `genCorrExtTBA` with `genCorrInfTBA l m j z`. -/
theorem genCorrExtTBA_inf (l m j : ℕ) (z : ℝ) :
    genCorrExtTBA ![((l : ℕ∞)), (m : ℕ∞), ⊤, (j : ℕ∞)] z = genCorrInfTBA l m j z := by
  rw [genCorrExtTBA_def, genCorrInfTBA_def]
  refine tsum_congr fun k ↦ ?_
  rw [Fin.prod_univ_four]
  change corrSpeciesWeight z (k + 1) *
    (vel1T l z (k + 1) * vel1T m z (k + 1) * velInf1T z (k + 1) * vel1T j z (k + 1)) = _
  ring

/-- Agreement of `genCorrExtTBA` with `genCorrInfInfTBA l m z`. -/
theorem genCorrExtTBA_inf_inf (l m : ℕ) (z : ℝ) :
    genCorrExtTBA ![((l : ℕ∞)), (m : ℕ∞), ⊤, ⊤] z = genCorrInfInfTBA l m z := by
  rw [genCorrExtTBA_def, genCorrInfInfTBA_def]
  refine tsum_congr fun k ↦ ?_
  rw [Fin.prod_univ_four]
  change corrSpeciesWeight z (k + 1) *
    (vel1T l z (k + 1) * vel1T m z (k + 1) * velInf1T z (k + 1) * velInf1T z (k + 1)) = _
  ring

/-- Full $\mathfrak{S}_4$ index permutation invariance of `genCorrExtTBA`:
$C^{a_{\sigma(0)}, a_{\sigma(1)}}_{a_{\sigma(2)}, a_{\sigma(3)}}(z) = C^{a_0, a_1}_{a_2, a_3}(z)$
for all $\sigma \in \mathrm{Perm}(\mathrm{Fin}\ 4)$ and $a : \mathrm{Fin}\ 4 \to
\mathbb{N}_\infty$. -/
theorem genCorrExtTBA_perm (σ : Equiv.Perm (Fin 4)) (a : Fin 4 → ℕ∞) (z : ℝ) :
    genCorrExtTBA (a ∘ σ) z = genCorrExtTBA a z := by
  rw [genCorrExtTBA_def, genCorrExtTBA_def]
  exact tsum_congr fun k ↦ by
    rw [Function.comp_def, Equiv.prod_comp σ fun r ↦ velExt1T (a r) z (k + 1)]

/-- Full $\mathfrak{S}_4$ index permutation invariance of `genCorrTBA` on finite indices. -/
theorem genCorrTBA_perm (σ : Equiv.Perm (Fin 4)) (l m i j : ℕ) (z : ℝ) :
    let a : Fin 4 → ℕ := ![l, m, i, j]
    genCorrTBA (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) z = genCorrTBA l m i j z := by
  intro a
  have h1 : genCorrTBA (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) z =
      genCorrExtTBA ((fun r ↦ (a r : ℕ∞)) ∘ σ) z := by rw [← genCorrExtTBA_coe]; rfl
  rw [h1, genCorrExtTBA_perm, ← genCorrExtTBA_coe]; rfl

/-! ### 2. Hydrodynamic Projections, Specializations, Limits, and Finite Sums -/

/-- Hydrodynamic projection formula for generalized correlations:
$C^{l,m}_{i+1,j+1}(z) = \sum_{k=1}^\infty \frac{\partial \eta^{(l)}_{i+1}}{\partial \bar\epsilon_k}
\frac{\partial \eta^{(m)}_{j+1}}{\partial \bar\epsilon_k} \frac{1 + e^{\bar\epsilon_k}}{\sigma_k}$
for $z \in (0, 1)$. -/
theorem genCorrTBA_eq_hydro_proj (l m i j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    genCorrTBA l m (i + 1) (j + 1) z = ∑' k : ℕ,
      deriv (etaPseudoPerturb1T l i hz k) (pseudoEnergy1T z (k + 1)) *
        deriv (etaPseudoPerturb1T m j hz k) (pseudoEnergy1T z (k + 1)) *
        ((1 + Real.exp (pseudoEnergy1T z (k + 1))) / sigma1T z (k + 1)) := by
  rw [genCorrTBA_def]; refine tsum_congr fun k ↦ ?_
  rw [deriv_etaPseudoPerturb1T, deriv_etaPseudoPerturb1T,
    corrSpeciesWeight_eq_variance_div hz (Nat.succ_pos k)]
  ring

/-- Hydrodynamic projection formula for $C^{l+1,m}_{\infty, j+1}(z)$ for $z \in (0, 1)$. -/
theorem genCorrInfTBA_eq_hydro_proj (l m j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    genCorrInfTBA (l + 1) m (j + 1) z = ∑' k : ℕ,
      deriv (etaInfPseudoPerturb1T l hz k) (pseudoEnergy1T z (k + 1)) *
        deriv (etaPseudoPerturb1T m j hz k) (pseudoEnergy1T z (k + 1)) *
        ((1 + Real.exp (pseudoEnergy1T z (k + 1))) / sigma1T z (k + 1)) := by
  rw [genCorrInfTBA_def]; refine tsum_congr fun k ↦ ?_
  rw [deriv_etaInfPseudoPerturb1T, deriv_etaPseudoPerturb1T,
    corrSpeciesWeight_eq_variance_div hz (Nat.succ_pos k)]
  ring

/-- Hydrodynamic projection formula for $C^{l,m}_{\infty, \infty}(z)$ for $z \in (0, 1)$. -/
theorem genCorrInfInfTBA_eq_hydro_proj (l m : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    genCorrInfInfTBA l m z = ∑' k : ℕ,
      deriv (ballCurrentPseudoPerturb1T l hz k) (pseudoEnergy1T z (k + 1)) *
        deriv (ballCurrentPseudoPerturb1T m hz k) (pseudoEnergy1T z (k + 1)) *
        ((1 + Real.exp (pseudoEnergy1T z (k + 1))) / sigma1T z (k + 1)) := by
  rw [genCorrInfInfTBA_def]; refine tsum_congr fun k ↦ ?_
  rw [deriv_ballCurrentPseudoPerturb1T, deriv_ballCurrentPseudoPerturb1T,
    corrSpeciesWeight_eq_variance_div hz (Nat.succ_pos k)]
  ring

/-- Specializations of $C^{l,m}_{\infty, \infty}$ to $(c_2, D, R)$ and soliton-current duality
$C^{1,1}_{\infty,\infty} = C^{\infty,\infty}_{1,1}$ for $0 \le z < 1$. -/
theorem genCorrInfInfTBA_specializations (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    genCorrInfInfTBA 1 l z = c2TBA l z ∧
      genCorrInfInfTBA l l z = drudeWeight1T l z ∧
      genCorrInfInfTBA 1 1 z = fugacityDensity z * (1 - fugacityDensity z) ∧
      genCorrExtTBA ![1, 1, ⊤, ⊤] z = genCorrExtTBA ![⊤, ⊤, 1, 1] z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genCorrInfInfTBA_def, c2TBA_def]; refine tsum_congr fun k ↦ ?_
    rw [vel1T_one hz1.ne (by linarith) (Nat.succ_pos k), corrSpeciesWeight_def]; ring
  · rw [genCorrInfInfTBA_def, drudeWeight1T_def]; refine tsum_congr fun k ↦ ?_
    rw [corrSpeciesWeight_def]; ring
  · rw [genCorrInfInfTBA_def, ← (tsum_solitonWeightW_eq_density_mul_one_sub hz0 hz1).1]
    refine tsum_congr fun k ↦ ?_
    rw [vel1T_one hz1.ne (by linarith) (Nat.succ_pos k), corrSpeciesWeight_def]; ring
  · have hperm : (![⊤, ⊤, (1 : ℕ∞), 1] : Fin 4 → ℕ∞) =
        (![(1 : ℕ∞), 1, ⊤, ⊤] : Fin 4 → ℕ∞) ∘
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      ext r; fin_cases r <;> rfl
    rw [hperm, genCorrExtTBA_perm]

private lemma summable_corrSpeciesWeight_mul_pow_four {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun k : ℕ ↦ corrSpeciesWeight z (k + 1) * ((k : ℝ) + 1) ^ 4 := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  have hgeom : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 4) * z ^ (k + 1) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 4 hnorm).comp_injective Nat.succ_injective).congr
      fun k ↦ by simp [Nat.cast_add, Nat.cast_one]
  let C : ℝ := 8 / ((1 + z) ^ 3 * (1 - z) ^ 5)
  refine .of_nonneg_of_le (fun k ↦ mul_nonneg (corrSpeciesWeight_nonneg hz0 hz1 (k + 1))
    (by positivity)) (fun k ↦ ?_) (hgeom.mul_left C)
  rw [corrSpeciesWeight_succ_eq hz0 hz1 k]
  have h1mz := one_sub_pos hz1; have h1pz := one_add_pos hz0
  have hz_k2 : z ^ (k + 2) ≤ 1 := pow_le_one₀ hz0 hz1.le
  have hp1 : (1 + z ^ (k + 2)) ^ 3 ≤ 8 :=
    (pow_le_pow_left₀ (one_add_pow_pos hz0 (k + 2)).le
      (show 1 + z ^ (k + 2) ≤ 2 by linarith) 3).trans_eq (by norm_num)
  have hzpow : ∀ n : ℕ, 1 ≤ n → z ^ n ≤ z := fun n hn ↦
    (pow_le_pow_of_le_one hz0 hz1.le hn).trans_eq (pow_one z)
  have hd1 : 1 - z ≤ 1 - z ^ (k + 1) := sub_le_sub_left (hzpow _ (by omega)) 1
  have hd2 : 1 - z ≤ 1 - z ^ (k + 2) := sub_le_sub_left (hzpow _ (by omega)) 1
  have hd3 : 1 - z ≤ 1 - z ^ (k + 3) := sub_le_sub_left (hzpow _ (by omega)) 1
  have hden : (1 + z) ^ 3 * (1 - z) ^ 5 ≤
      (1 + z) ^ 3 * (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2 := by
    have h1 : (1 - z) ^ 2 ≤ (1 - z ^ (k + 1)) ^ 2 := pow_le_pow_left₀ h1mz.le hd1 2
    have h3 : (1 - z) ^ 2 ≤ (1 - z ^ (k + 3)) ^ 2 := pow_le_pow_left₀ h1mz.le hd3 2
    have h12 : (1 - z) ^ 3 ≤ (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) := by
      calc (1 - z) ^ 3 = (1 - z) ^ 2 * (1 - z) := by ring
        _ ≤ (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) :=
          mul_le_mul h1 hd2 h1mz.le (sq_nonneg _)
    have h123 : (1 - z) ^ 5 ≤
        (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2 := by
      calc (1 - z) ^ 5 = (1 - z) ^ 3 * (1 - z) ^ 2 := by ring
        _ ≤ ((1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2))) * (1 - z ^ (k + 3)) ^ 2 :=
          mul_le_mul h12 h3 (by positivity) (mul_nonneg (sq_nonneg _) (h1mz.le.trans hd2))
    calc (1 + z) ^ 3 * (1 - z) ^ 5
        ≤ (1 + z) ^ 3 * ((1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2) :=
          mul_le_mul_of_nonneg_left h123 (by positivity)
      _ = (1 + z) ^ 3 * (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2 := by
          ring
  have hfrac : (1 + z ^ (k + 2)) ^ 3 /
      ((1 + z) ^ 3 * (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2) ≤ C := by
    dsimp only [C]; exact div_le_div₀ (by positivity) hp1 (by positivity) hden
  have h1mz5 : (1 - z) ^ 5 ≤ 1 := pow_le_one₀ h1mz.le (by linarith)
  rw [show z ^ (k + 1) * (1 - z) ^ 5 * (1 + z ^ (k + 2)) ^ 3 /
      ((1 + z) ^ 3 * (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2) *
      ((k : ℝ) + 1) ^ 4 =
      ((1 + z ^ (k + 2)) ^ 3 /
        ((1 + z) ^ 3 * (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2)) *
        ((1 - z) ^ 5 * (((k : ℝ) + 1) ^ 4 * z ^ (k + 1))) by ring]
  calc _ ≤ C * ((1 - z) ^ 5 * (((k : ℝ) + 1) ^ 4 * z ^ (k + 1))) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ ≤ C * (1 * (((k : ℝ) + 1) ^ 4 * z ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1mz5 (by positivity)) (by positivity)
    _ = C * (((k + 1 : ℝ) ^ 4) * z ^ (k + 1)) := by ring

private lemma vel1T_abs_le_linear (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (m : ℕ) :
    |vel1T l z m| ≤ ((1 + z) / (1 - z)) ^ 2 * (m : ℝ) := by
  have h0 : 0 ≤ vel1T l z m := by
    cases l with | zero => simp | succ l =>
      cases m with | zero => simp | succ m => exact (vel1T_pos l.succ_pos hz0 hz1 m.succ_pos).le
  rw [abs_of_nonneg h0, vel1T_def]
  have h1mz := one_sub_pos hz1; have h1pz := one_add_pos hz0
  have hzl : z ^ (l + 1) ≤ z :=
    (pow_succ' z l).symm ▸ mul_le_of_le_one_right hz0 (pow_le_one₀ hz0 hz1.le)
  have hrat : (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) ≤ (1 + z) / (1 - z) :=
    div_le_div₀ h1pz.le (by linarith) h1mz (by linarith)
  have hvi0 : 0 ≤ velInf1T z (min m l) := by
    cases hml : min m l with
    | zero => simp
    | succ n => exact (velInf1T_pos hz0 hz1 n.succ_pos).le
  have hvi : velInf1T z (min m l) ≤ (1 + z) / (1 - z) * (m : ℝ) := by
    rw [velInf1T_def]
    have hcorr : 0 ≤ 2 * z * (1 + z) * (1 - z ^ min m l) /
        ((1 - z) ^ 2 * (1 + z ^ (min m l + 1))) := by
      have : 0 ≤ 1 - z ^ min m l := sub_nonneg.2 (pow_le_one₀ hz0 hz1.le); positivity
    have hmin : ((min m l : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left m l
    nlinarith [div_nonneg h1pz.le h1mz.le]
  exact (mul_le_mul hrat hvi hvi0 (div_nonneg h1pz.le h1mz.le)).trans_eq (by ring)

/-- Infinite-capacity limit $\lim_{j \to \infty} C^{l,m}_{i,j}(z) = C^{l,m}_{\infty, i}(z)$ for
$0 \le z < 1$. -/
theorem tendsto_genCorrTBA_atTop (l m i : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun j : ℕ ↦ genCorrTBA l m i j z) atTop (𝓝 (genCorrInfTBA l m i z)) := by
  let R : ℝ := ((1 + z) / (1 - z)) ^ 2
  have hR0 : 0 ≤ R := sq_nonneg _
  have hbound : ∀ j k : ℕ, ‖corrSpeciesWeight z (k + 1) * vel1T i z (k + 1) *
      vel1T j z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1)‖ ≤
      R ^ 4 * (corrSpeciesWeight z (k + 1) * ((k : ℝ) + 1) ^ 4) := fun j k ↦ by
    have hw0 := corrSpeciesWeight_nonneg hz0 hz1 (k + 1)
    have hvi : |vel1T i z (k + 1)| ≤ R * ((k : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using vel1T_abs_le_linear i hz0 hz1 (k + 1)
    have hvj : |vel1T j z (k + 1)| ≤ R * ((k : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using vel1T_abs_le_linear j hz0 hz1 (k + 1)
    have hvl : |vel1T l z (k + 1)| ≤ R * ((k : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using vel1T_abs_le_linear l hz0 hz1 (k + 1)
    have hvm : |vel1T m z (k + 1)| ≤ R * ((k : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using vel1T_abs_le_linear m hz0 hz1 (k + 1)
    have h12 : |vel1T i z (k + 1)| * |vel1T j z (k + 1)| ≤ R ^ 2 * ((k : ℝ) + 1) ^ 2 :=
      (mul_le_mul hvi hvj (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h34 : |vel1T l z (k + 1)| * |vel1T m z (k + 1)| ≤ R ^ 2 * ((k : ℝ) + 1) ^ 2 :=
      (mul_le_mul hvl hvm (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0]
    have hprod : |vel1T i z (k + 1)| * |vel1T j z (k + 1)| *
        (|vel1T l z (k + 1)| * |vel1T m z (k + 1)|) ≤
        (R ^ 2 * ((k : ℝ) + 1) ^ 2) * (R ^ 2 * ((k : ℝ) + 1) ^ 2) :=
      mul_le_mul h12 h34 (by positivity) (by positivity)
    calc corrSpeciesWeight z (k + 1) * |vel1T i z (k + 1)| * |vel1T j z (k + 1)| *
          |vel1T l z (k + 1)| * |vel1T m z (k + 1)|
        = corrSpeciesWeight z (k + 1) *
            (|vel1T i z (k + 1)| * |vel1T j z (k + 1)| *
              (|vel1T l z (k + 1)| * |vel1T m z (k + 1)|)) := by ring
      _ ≤ corrSpeciesWeight z (k + 1) *
            ((R ^ 2 * ((k : ℝ) + 1) ^ 2) * (R ^ 2 * ((k : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod hw0
      _ = R ^ 4 * (corrSpeciesWeight z (k + 1) * ((k : ℝ) + 1) ^ 4) := by ring
  have hterm : ∀ k : ℕ, Tendsto (fun j : ℕ ↦ corrSpeciesWeight z (k + 1) *
      vel1T i z (k + 1) * vel1T j z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1))
      atTop (𝓝 (corrSpeciesWeight z (k + 1) * velInf1T z (k + 1) *
        vel1T i z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1))) := fun k ↦ by
    have ht := ((tendsto_const_nhds (x := corrSpeciesWeight z (k + 1) * vel1T i z (k + 1)).mul
      (tendsto_vel1T_atTop_left hz0 hz1 (k + 1))).mul
      (tendsto_const_nhds (x := vel1T l z (k + 1)))).mul
      (tendsto_const_nhds (x := vel1T m z (k + 1)))
    convert ht using 2; ring
  exact tendsto_tsum_of_dominated_convergence
    ((summable_corrSpeciesWeight_mul_pow_four hz0 hz1).mul_left (R ^ 4))
    hterm (Eventually.of_forall hbound)

/-- Finite-sum reduction for $C^{m,l}_{\infty,\infty}(z)$:
$C^{m,l}_{\infty,\infty}(z) = \sum_{1 \le k < m} W_k(z) v^{(l)}_k(z)
\bigl(v^{(m)}_k(z) - v^{(m)}_m(z)\bigr) + c_2^{(l)}(z) v^{(m)}_m(z)$ for $l \ge 1$ and
$0 \le z < 1$. -/
theorem genCorrInfInfTBA_eq_sum_Ico {l : ℕ} (hl : 1 ≤ l) (m : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    genCorrInfInfTBA m l z =
      (∑ k ∈ Finset.Ico 1 m, solitonWeightW z k * vel1T l z k * (vel1T m z k - vel1T m z m)) +
        c2TBA l z * vel1T m z m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [genCorrInfInfTBA_def]
  · rw [genCorrInfInfTBA_def, c2TBA_eq_secondCumulantTM hl hz0 hz1]
    have hg := (hasSum_c2TBA hl hz0 hz1).mul_right (vel1T m z m)
    have hs := hasSum_of_eq_of_ge
      (f := fun k ↦ corrSpeciesWeight z (k + 1) * velInf1T z (k + 1) ^ 2 *
        vel1T m z (k + 1) * vel1T l z (k + 1)) hg (m - 1)
      (fun k hmk ↦ by
        rw [vel1T_eq_of_le (by omega : m ≤ k + 1) z, solitonWeightW_def]; ring)
    rw [hs.tsum_eq,
      sum_range_succ_shift (fun k ↦ corrSpeciesWeight z k * velInf1T z k ^ 2 *
        vel1T m z k * vel1T l z k) (m - 1),
      sum_range_succ_shift (fun k ↦ solitonWeightW z k * vel1T l z k * vel1T m z m) (m - 1),
      Nat.sub_add_cancel hm1]
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
    have hsum : ∑ k ∈ Finset.Ico 1 m,
        corrSpeciesWeight z k * velInf1T z k ^ 2 * vel1T m z k * vel1T l z k =
        ∑ k ∈ Finset.Ico 1 m, solitonWeightW z k * vel1T l z k * vel1T m z k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [solitonWeightW_def]; ring
    linarith

/-- Exact finite-sum rational evaluation of $C^{l,m}_{i,j}(z)$ for all finite
$i, j, l, m \in \mathbb{N}$ and $0 \le z < 1$, with $r = \max(\max(i, j), \max(l, m))$:
$C^{l,m}_{i,j}(z) = \sum_{1 \le k < r} \rho_k\sigma_k(\rho_k+\sigma_k)
v^{(i)}_k v^{(j)}_k v^{(l)}_k v^{(m)}_k +
\frac{z^r (1 - z)^4 (1 + z^{2r+1})}{(1 + z)^3 (1 - z^r)^2 (1 - z^{r+1})^2}
v^{(i)}_i v^{(j)}_j v^{(l)}_l v^{(m)}_m$. -/
theorem genCorrTBA_eq_sum_Ico_add_rat (l m i j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    let r := max (max i j) (max l m)
    genCorrTBA l m i j z =
      (∑ k ∈ Finset.Ico 1 r, corrSpeciesWeight z k *
        vel1T i z k * vel1T j z k * vel1T l z k * vel1T m z k) +
      z ^ r * (1 - z) ^ 4 * (1 + z ^ (2 * r + 1)) /
        ((1 + z) ^ 3 * (1 - z ^ r) ^ 2 * (1 - z ^ (r + 1)) ^ 2) *
        (vel1T i z i * vel1T j z j * vel1T l z l * vel1T m z m) := by
  intro r
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have hl0 : l = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hi0 hj0 hl0 hm0
    simp [genCorrTBA_def, hr0]
  · have htail := (hasSum_corrSpeciesWeight_tail hr1 hz0 hz1).mul_right
      (vel1T i z i * vel1T j z j * vel1T l z l * vel1T m z m)
    have h0 := (hasSum_nat_add_iff (f := fun k ↦ corrSpeciesWeight z (k + 1) *
        vel1T i z (k + 1) * vel1T j z (k + 1) * vel1T l z (k + 1) * vel1T m z (k + 1))
      (r - 1)).1 (htail.congr_fun fun n ↦ by
        have hrn : r + n = n + (r - 1) + 1 := by omega
        have hri : i ≤ n + (r - 1) + 1 := by omega
        have hrj : j ≤ n + (r - 1) + 1 := by omega
        have hrl : l ≤ n + (r - 1) + 1 := by omega
        have hrm : m ≤ n + (r - 1) + 1 := by omega
        rw [hrn, vel1T_eq_of_le hri z, vel1T_eq_of_le hrj z,
          vel1T_eq_of_le hrl z, vel1T_eq_of_le hrm z]; ring)
    rw [genCorrTBA_def, h0.tsum_eq,
      sum_range_succ_shift (fun k ↦ corrSpeciesWeight z k *
        vel1T i z k * vel1T j z k * vel1T l z k * vel1T m z k) (r - 1),
      Nat.sub_add_cancel hr1, add_comm]

end BoxBallSystem

end Papers.arxiv_2201_13126
