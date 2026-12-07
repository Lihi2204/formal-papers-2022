module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua
   Geng, Syed A. Jafar, "The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$
   User Interference Networks Is $\Theta(\sqrt{K})$", arXiv:2205.02216 (v2),
   https://arxiv.org/abs/2205.02216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2205_02216.GdofBasic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Key Lemmas on Active Topologies, Power Shifting, and Subset GDoF Bounds

This module formalizes user-permutation invariance of TIN rates and GDoF quantities, two-user
examples distinguishing $\mathcal{A}_2^+$ from $\mathcal{A}_2 \setminus \mathcal{A}_2^+$,
monotonicity of the extremal active GDoF gain, the recursive upper bound on $\mu_K$, upward power
shifting and ordered active optimal allocations, and lifted cross-link bounds $B_{[\beta_1, \dots,
\beta_L]}$ on binary power-control sum GDoF.

## Main declarations

* `Papers.arxiv_2205_02216.permTopology`, `Papers.arxiv_2205_02216.permPowerAlloc`,
  `Papers.arxiv_2205_02216.opcSumGdof_permTopology`,
  `Papers.arxiv_2205_02216.bpcSumGdof_permTopology`: user relabeling and GDoF/rate invariance.
* `Papers.arxiv_2205_02216.activeExampleTopology2`,
  `Papers.arxiv_2205_02216.inactiveExampleTopology2`: two-user examples for $\mathcal{A}_2^+$.
* `Papers.arxiv_2205_02216.extremalActiveGdofGain_mono_succ`,
  `Papers.arxiv_2205_02216.extremalGdofGain_le_max_pred`: monotonicity and $\mu_K$ bound.
* `Papers.arxiv_2205_02216.shiftPowerAlloc`, `Papers.arxiv_2205_02216.lemma_pwr_counterexample`,
  `Papers.arxiv_2205_02216.userGdof_le_shiftPowerAlloc`,
  `Papers.arxiv_2205_02216.userGdof_shiftPowerAlloc_eq_of_opcOptimal`,
  `Papers.arxiv_2205_02216.exists_ordered_opcOptimal_of_mem_activeTopologySet`: power shifting,
  noise-floor counterexample, OPC-optimality invariance, and ordered active optimal allocations.
* `Papers.arxiv_2205_02216.liftedTopology`,
  `Papers.arxiv_2205_02216.bpcSumGdof_ge_single_bound`,
  `Papers.arxiv_2205_02216.bpcSumGdof_ge_subset_bound`: lifted topology and subset BPC bounds.

## Source correspondence

* `arXiv:2205.02216v2`, Section `Key Lemmas`: examples following $\mathcal{A}_K^+$, Lemmas
  `lemma:increase` (`eq:plusplus`), `lemma:mubound` (`eq:mubound`), `lemma:pwr` (`eq:gdofhold`,
  Figure `fig:pwr`), and `lemma:bo` (`eq:boundB`, `eq:boundB-single`, `eq:newAlpha`, `eq:newdb`,
  Figure `fig:newNet`).

## Formalization Notes

* In `arXiv:2205.02216v2`, Lemma `lemma:pwr` (`eq:gdofhold`) claims unconditionally that
  $r'_k = r_k - r_{\max}$ preserves $d_k(\boldsymbol{\alpha}, \boldsymbol{r})$ on $\Omega^K$. For
  $\boldsymbol{r} = (-\infty, \dots, -\infty)$ one has $r_{\max} = -\infty$, and on
  $\boldsymbol{I}_2 \in \mathcal{A}_2^+$ with $\boldsymbol{r} = (-1/2, -1/2)$, $\boldsymbol{r}' =
  (0, 0)$ gives $d_1(\boldsymbol{I}_2, \boldsymbol{r}) = 1/2 \ne 1 = d_1(\boldsymbol{I}_2,
  \boldsymbol{r}')$ (`lemma_pwr_counterexample`) due to the noise floor $0$. Upward shifting gives
  $d_k(\boldsymbol{\alpha}, \boldsymbol{r}) \le d_k(\boldsymbol{\alpha}, \boldsymbol{r}')$
  (`userGdof_le_shiftPowerAlloc`), with equality at OPC optima
  (`userGdof_shiftPowerAlloc_eq_of_opcOptimal`) and interference-limited receivers
  (`userGdof_shiftPowerAlloc_eq_of_interference_pos`).
-/
public section
namespace Papers.arxiv_2205_02216

/-! ### 1. Permutation Invariance and User Relabeling -/

/-- Simultaneous relabeling of rows and columns of a $K$-user topology matrix by `σ`. -/
def permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ := fun i j ↦ α (σ i) (σ j)
theorem permTopology_def {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ) :
    permTopology σ α = fun i j ↦ α (σ i) (σ j) := by rfl
@[simp] theorem permTopology_apply {K : ℕ} (σ : Equiv.Perm (Fin K))
    (α : Matrix (Fin K) (Fin K) ℝ) (i j : Fin K) : permTopology σ α i j = α (σ i) (σ j) := by rfl
/-- Relabeling of a $K$-user power-allocation vector by a user permutation `σ`. -/
def permPowerAlloc {K : ℕ} (σ : Equiv.Perm (Fin K)) (r : Fin K → WithBot ℝ) :
    Fin K → WithBot ℝ := fun i ↦ r (σ i)
theorem permPowerAlloc_def {K : ℕ} (σ : Equiv.Perm (Fin K)) (r : Fin K → WithBot ℝ) :
    permPowerAlloc σ r = fun i ↦ r (σ i) := by rfl
@[simp] theorem permPowerAlloc_apply {K : ℕ} (σ : Equiv.Perm (Fin K)) (r : Fin K → WithBot ℝ)
    (i : Fin K) : permPowerAlloc σ r i = r (σ i) := by rfl
private lemma permPowerAlloc_self_symm {K : ℕ} (σ : Equiv.Perm (Fin K))
    (r : Fin K → WithBot ℝ) : permPowerAlloc σ (permPowerAlloc σ.symm r) = r := by ext; simp
/-- Permuting user indices preserves membership in `PowerAllocSet K`. -/
theorem permPowerAlloc_mem_powerAllocSet_iff {K : ℕ} (σ : Equiv.Perm (Fin K))
    {r : Fin K → WithBot ℝ} : permPowerAlloc σ r ∈ PowerAllocSet K ↔ r ∈ PowerAllocSet K := by
  simp only [mem_powerAllocSet_iff, isPowerAlloc_iff, permPowerAlloc_apply]
  exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩
private lemma permPowerAlloc_mem_binaryPowerAllocSet_iff {K : ℕ} (σ : Equiv.Perm (Fin K))
    {r : Fin K → WithBot ℝ} :
    permPowerAlloc σ r ∈ BinaryPowerAllocSet K ↔ r ∈ BinaryPowerAllocSet K := by
  simp only [mem_binaryPowerAllocSet_iff, isBinaryPowerAlloc_iff, permPowerAlloc_apply]
  exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩
private lemma image_eq_of_permPowerAlloc {K : ℕ} (σ : Equiv.Perm (Fin K))
    {S : Set (Fin K → WithBot ℝ)} (hS : ∀ (τ : Equiv.Perm (Fin K)) {r}, r ∈ S →
      permPowerAlloc τ r ∈ S) (g f : (Fin K → WithBot ℝ) → ℝ)
    (hgf : ∀ r, g (permPowerAlloc σ r) = f r) : g '' S = f '' S := by
  ext y; refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨permPowerAlloc σ.symm r, hS σ.symm hr, ?_⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨permPowerAlloc σ r, hS σ hr, h ▸ hgf r⟩⟩
  rw [← h, ← hgf, permPowerAlloc_self_symm]
private lemma maxInterference_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K))
    (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → WithBot ℝ) (i : Fin K) :
    maxInterference (permTopology σ α) (permPowerAlloc σ r) i = maxInterference α r (σ i) :=
  le_antisymm (maxInterference_le_iff.mpr ⟨maxInterference_nonneg α r (σ i), fun _ hk ↦ by
      simpa using interfererLevel_le_maxInterference α r (σ.injective.ne hk)⟩)
    (maxInterference_le_iff.mpr ⟨maxInterference_nonneg _ _ i, fun k' hk' ↦ by
      have hk : σ.symm k' ≠ i := fun h ↦ hk' (by rw [← h, Equiv.apply_symm_apply])
      simpa using interfererLevel_le_maxInterference (permTopology σ α) (permPowerAlloc σ r) hk⟩)
/-- User `i`'s GDoF under user permutation `σ` equals user `σ i`'s GDoF before relabeling. -/
theorem userGdof_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) :
    userGdof (permTopology σ α) (permPowerAlloc σ r) i = userGdof α r (σ i) := by
  rw [userGdof_def, userGdof_def, permPowerAlloc_apply]
  cases r (σ i) with | bot => rfl | coe _ => simp [maxInterference_permTopology]
/-- Sum GDoF is invariant under simultaneous permutation of topology and power allocation. -/
theorem sumGdof_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) : sumGdof (permTopology σ α) (permPowerAlloc σ r) = sumGdof α r := by
  rw [sumGdof_def, sumGdof_def]; simpa only [userGdof_permTopology] using Equiv.sum_comp σ _
/-- Optimal power-control sum GDoF is invariant under user permutations. -/
theorem opcSumGdof_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ) :
    opcSumGdof (permTopology σ α) = opcSumGdof α := by
  rw [opcSumGdof_def, opcSumGdof_def, image_eq_of_permPowerAlloc σ
    (fun τ _ hr ↦ (permPowerAlloc_mem_powerAllocSet_iff τ).mpr hr) _ _ (sumGdof_permTopology σ α)]
/-- Binary power-control sum GDoF is invariant under user permutations. -/
theorem bpcSumGdof_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ) :
    bpcSumGdof (permTopology σ α) = bpcSumGdof α := by
  rw [bpcSumGdof_def, bpcSumGdof_def, image_eq_of_permPowerAlloc σ (fun τ _ hr ↦
    (permPowerAlloc_mem_binaryPowerAllocSet_iff τ).mpr hr) _ _ (sumGdof_permTopology σ α)]
/-- Permuting user indices preserves `TopologySet K` membership. -/
theorem permTopology_mem_topologySet_iff {K : ℕ} (σ : Equiv.Perm (Fin K))
    {α : Matrix (Fin K) (Fin K) ℝ} : permTopology σ α ∈ TopologySet K ↔ α ∈ TopologySet K := by
  simp only [mem_topologySet_iff, isTopology_iff, permTopology_apply]
  exact ⟨fun h i j ↦ by simpa using h (σ.symm i) (σ.symm j), fun h i j ↦ h (σ i) (σ j)⟩
/-- Permuting user indices preserves `ActiveTopologySet K` membership. -/
theorem permTopology_mem_activeTopologySet_iff {K : ℕ} (σ : Equiv.Perm (Fin K))
    {α : Matrix (Fin K) (Fin K) ℝ} :
    permTopology σ α ∈ ActiveTopologySet K ↔ α ∈ ActiveTopologySet K := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin K)) {β : Matrix (Fin K) (Fin K) ℝ},
      β ∈ ActiveTopologySet K → permTopology τ β ∈ ActiveTopologySet K := fun τ β hβ ↦ by
    rw [mem_activeTopologySet_iff] at hβ ⊢
    refine ⟨mem_topologySet_iff.mp ((permTopology_mem_topologySet_iff τ).mpr
      (mem_topologySet_iff.mpr hβ.1)), fun r hr hopc i ↦ ?_⟩
    have hopc' : opcSumGdof β = sumGdof β (permPowerAlloc τ.symm r) := by
      rw [← opcSumGdof_permTopology τ β, hopc, ← sumGdof_permTopology τ β, permPowerAlloc_self_symm]
    have hpos := hβ.2 _ ((permPowerAlloc_mem_powerAllocSet_iff τ.symm).mpr hr) hopc' (τ i)
    rwa [← userGdof_permTopology τ β, permPowerAlloc_self_symm] at hpos
  exact ⟨fun h ↦ by convert hfwd σ.symm h; ext; simp, hfwd σ⟩
/-- Finite-SNR TIN user rate transforms covariantly under simultaneous user permutation. -/
theorem userRate_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (P : ℝ) (r : Fin K → WithBot ℝ) (i : Fin K) :
    userRate (permTopology σ α) P (permPowerAlloc σ r) i = userRate α P r (σ i) := by
  rw [userRate_def, userRate_def]; simp only [permTopology_apply, permPowerAlloc_apply]
  have hmap : Finset.univ.erase (σ i) = (Finset.univ.erase i).map σ.toEmbedding := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map_equiv]
    exact ⟨fun hx h ↦ hx (by rw [← h, Equiv.apply_symm_apply]),
      fun hx h ↦ hx (by rw [h, Equiv.symm_apply_apply])⟩
  rw [hmap, Finset.sum_map]; rfl
/-- Finite-SNR TIN sum rate is invariant under simultaneous user permutation. -/
theorem sumRate_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (P : ℝ) (r : Fin K → WithBot ℝ) :
    sumRate (permTopology σ α) P (permPowerAlloc σ r) = sumRate α P r := by
  rw [sumRate_def, sumRate_def]; simpa only [userRate_permTopology] using Equiv.sum_comp σ _
/-- Finite-SNR optimal power-control sum rate is invariant under user permutations. -/
theorem opcSumRate_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (P : ℝ) : opcSumRate (permTopology σ α) P = opcSumRate α P := by
  rw [opcSumRate_def, opcSumRate_def, image_eq_of_permPowerAlloc σ
    (fun τ _ hr ↦ (permPowerAlloc_mem_powerAllocSet_iff τ).mpr hr) _ _ (sumRate_permTopology σ α P)]
/-- Finite-SNR binary power-control sum rate is invariant under user permutations. -/
theorem bpcSumRate_permTopology {K : ℕ} (σ : Equiv.Perm (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (P : ℝ) : bpcSumRate (permTopology σ α) P = bpcSumRate α P := by
  rw [bpcSumRate_def, bpcSumRate_def, image_eq_of_permPowerAlloc σ (fun τ _ hr ↦
    (permPowerAlloc_mem_binaryPowerAllocSet_iff τ).mpr hr) _ _ (sumRate_permTopology σ α P)]

/-! ### 2. Illustrative Two-User Topologies -/

private lemma maxInterference_fin2_zero (α : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → WithBot ℝ) :
    maxInterference α r 0 = interfererLevel (α 0 1) (r 1) :=
  le_antisymm (maxInterference_le_iff.mpr ⟨interfererLevel_nonneg _ _, fun k hk ↦ by
    fin_cases k; exacts [absurd rfl hk, le_rfl]⟩)
    (interfererLevel_le_maxInterference α r (by decide : (1 : Fin 2) ≠ 0))
private lemma maxInterference_fin2_one (α : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → WithBot ℝ) :
    maxInterference α r 1 = interfererLevel (α 1 0) (r 0) :=
  le_antisymm (maxInterference_le_iff.mpr ⟨interfererLevel_nonneg _ _, fun k hk ↦ by
    fin_cases k; exacts [le_rfl, absurd rfl hk]⟩)
    (interfererLevel_le_maxInterference α r (by decide : (0 : Fin 2) ≠ 1))
private lemma opcSumGdof_symm_fin2 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    let α : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, c], ![c, 1]]
    IsTopology α ∧ opcSumGdof α = 2 - 2 * c := by
  intro α
  have htop : IsTopology α := isTopology_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [α] <;> linarith
  refine ⟨htop, le_antisymm ((opcSumGdof_le_iff _).mpr fun r hr ↦ ?_) ?_⟩
  · have hrp : IsPowerAlloc r := mem_powerAllocSet_iff.mp hr
    have hrle := isPowerAlloc_iff.mp hrp
    have hd0 : userGdof α r 0 ≤ 1 := by simpa [α] using userGdof_le_diag htop hrp 0
    have hd1 : userGdof α r 1 ≤ 1 := by simpa [α] using userGdof_le_diag htop hrp 1
    rw [sumGdof_def, Fin.sum_univ_two]
    cases hr0 : r 0 with
    | bot => rw [userGdof_bot _ hr0]; linarith
    | coe x =>
      cases hr1 : r 1 with
      | bot => rw [userGdof_bot _ hr1]; linarith
      | coe y =>
        have hx0 : x ≤ 0 := WithBot.coe_le_coe.mp (hr0 ▸ hrle 0)
        have hy0 : y ≤ 0 := WithBot.coe_le_coe.mp (hr1 ▸ hrle 1)
        rw [userGdof_coe _ hr0, userGdof_coe _ hr1, maxInterference_fin2_zero,
          maxInterference_fin2_one, hr0, hr1, interfererLevel_coe, interfererLevel_coe]
        simp only [α, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases max_choice 0 (1 + x - max 0 (c + y)) with hu0 | hu0 <;>
          rcases max_choice 0 (1 + y - max 0 (c + x)) with hu1 | hu1 <;> rw [hu0, hu1] <;>
          linarith [le_max_left 0 (c + x), le_max_left 0 (c + y),
            le_max_right 0 (c + x), le_max_right 0 (c + y)]
  · refine le_trans ?_ (sumGdof_le_opcSumGdof α (binaryPowerAlloc_mem_powerAllocSet Finset.univ))
    have hb0 : binaryPowerAlloc (Finset.univ : Finset (Fin 2)) 0 = (0 : ℝ) := by simp
    have hb1 : binaryPowerAlloc (Finset.univ : Finset (Fin 2)) 1 = (0 : ℝ) := by simp
    rw [sumGdof_def, Fin.sum_univ_two, userGdof_coe _ hb0, userGdof_coe _ hb1,
      maxInterference_fin2_zero, maxInterference_fin2_one, hb0, hb1, interfererLevel_coe,
      interfererLevel_coe]; simp only [α, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, max_eq_right hc0, max_eq_right (by linarith : 0 ≤ 1 - c)]
    linarith
/-- Symmetric two-user topology $[1, 1/4; 1/4, 1]$ illustrating membership in $\mathcal{A}_2^+$. -/
noncomputable def activeExampleTopology2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 4], ![1 / 4, 1]]
theorem activeExampleTopology2_def :
    activeExampleTopology2 = Matrix.of ![![1, 1 / 4], ![1 / 4, 1]] := by rfl
/-- Optimal power-control sum GDoF of $[1, 1/4; 1/4, 1]$ equals `3 / 2`. -/
theorem opcSumGdof_activeExampleTopology2 : opcSumGdof activeExampleTopology2 = 3 / 2 := by
  rw [activeExampleTopology2_def]
  linarith [(opcSumGdof_symm_fin2 (c := 1 / 4) (by norm_num) (by norm_num)).2]
/-- The two-user topology $[1, 1/4; 1/4, 1]$ belongs to `ActiveTopologySet 2`. -/
theorem activeExampleTopology2_mem_activeTopologySet :
    activeExampleTopology2 ∈ ActiveTopologySet 2 := by
  have htop := (opcSumGdof_symm_fin2 (c := 1 / 4) (by norm_num) (by norm_num)).1
  refine mem_activeTopologySet_iff.mpr ⟨htop, fun r hr hopc i ↦ ?_⟩
  have hrp : IsPowerAlloc r := mem_powerAllocSet_iff.mp hr
  rw [opcSumGdof_activeExampleTopology2, sumGdof_def, Fin.sum_univ_two] at hopc
  have hd0 : userGdof activeExampleTopology2 r 0 ≤ 1 := by
    simpa [activeExampleTopology2_def] using userGdof_le_diag htop hrp 0
  have hd1 : userGdof activeExampleTopology2 r 1 ≤ 1 := by
    simpa [activeExampleTopology2_def] using userGdof_le_diag htop hrp 1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
/-- Symmetric two-user topology $[1, 1/2; 1/2, 1]$ in $\mathcal{A}_2 \setminus \mathcal{A}_2^+$. -/
noncomputable def inactiveExampleTopology2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
theorem inactiveExampleTopology2_def :
    inactiveExampleTopology2 = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] := by rfl
/-- Optimal power-control sum GDoF of $[1, 1/2; 1/2, 1]$ equals `1`. -/
theorem opcSumGdof_inactiveExampleTopology2 : opcSumGdof inactiveExampleTopology2 = 1 := by
  rw [inactiveExampleTopology2_def]
  linarith [(opcSumGdof_symm_fin2 (c := 1 / 2) (by norm_num) (by norm_num)).2]
/-- The topology $[1, 1/2; 1/2, 1]$ is outside `ActiveTopologySet 2`, witnessed by `![0, ⊥]`. -/
theorem inactiveExampleTopology2_notMem_activeTopologySet :
    inactiveExampleTopology2 ∉ ActiveTopologySet 2 := fun hmem ↦ by
  have hw : (![0, ⊥] : Fin 2 → WithBot ℝ) ∈ PowerAllocSet 2 :=
    mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ by fin_cases k <;> simp)
  have hu1 : userGdof inactiveExampleTopology2 ![0, ⊥] 1 = 0 := userGdof_bot _ rfl
  have hsum : sumGdof inactiveExampleTopology2 ![0, ⊥] = 1 := by
    rw [sumGdof_def, Fin.sum_univ_two, hu1, add_zero,
      userGdof_coe _ (by simp : (![0, ⊥] : Fin 2 → WithBot ℝ) 0 = (0 : ℝ)),
      maxInterference_fin2_zero, show (![0, ⊥] : Fin 2 → WithBot ℝ) 1 = ⊥ from rfl,
      interfererLevel_bot]; simp [inactiveExampleTopology2_def]
  exact lt_irrefl (0 : ℝ) (hu1 ▸ (mem_activeTopologySet_iff.mp hmem).2 ![0, ⊥] hw
    (by rw [opcSumGdof_inactiveExampleTopology2, hsum]) 1)

/-! ### 3. Monotonicity of Extremal Active GDoF Gain -/
private def submatrixCastSucc {K : ℕ} (α : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) :
    Matrix (Fin K) (Fin K) ℝ := fun i j ↦ α (Fin.castSucc i) (Fin.castSucc j)
private lemma castSucc_mem_powerAllocSet {K : ℕ} {r' : Fin (K + 1) → WithBot ℝ}
    (hr' : r' ∈ PowerAllocSet (K + 1)) : (fun i ↦ r' (Fin.castSucc i)) ∈ PowerAllocSet K :=
  mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun i ↦
    (isPowerAlloc_iff.mp (mem_powerAllocSet_iff.mp hr')) (Fin.castSucc i))
private lemma lastCases_mem_powerAllocSet {K : ℕ} {a : WithBot ℝ} (ha : a ≤ 0)
    {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K) :
    Fin.lastCases a r ∈ PowerAllocSet (K + 1) :=
  mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ Fin.lastCases (by simpa using ha)
    (fun i ↦ by simpa using (isPowerAlloc_iff.mp (mem_powerAllocSet_iff.mp hr)) i) k)
private lemma lastCases_mem_binaryPowerAllocSet {K : ℕ} {a : WithBot ℝ} (ha : a = ⊥ ∨ a = 0)
    {r : Fin K → WithBot ℝ} (hr : r ∈ BinaryPowerAllocSet K) :
    Fin.lastCases a r ∈ BinaryPowerAllocSet (K + 1) :=
  mem_binaryPowerAllocSet_iff.mpr (isBinaryPowerAlloc_iff.mpr fun k ↦ Fin.lastCases
    (by simpa using ha)
    (fun i ↦ by simpa using (isBinaryPowerAlloc_iff.mp (mem_binaryPowerAllocSet_iff.mp hr)) i) k)
private lemma userGdof_castSucc_of_last_zero {K : ℕ} (α : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
    (r' : Fin (K + 1) → WithBot ℝ) (i : Fin K)
    (hlast : interfererLevel (α (Fin.castSucc i) (Fin.last K)) (r' (Fin.last K)) = 0) :
    userGdof α r' (Fin.castSucc i) =
      userGdof (submatrixCastSucc α) (fun j ↦ r' (Fin.castSucc j)) i := by
  have hmax : maxInterference α r' (Fin.castSucc i) =
      maxInterference (submatrixCastSucc α) (fun j ↦ r' (Fin.castSucc j)) i :=
    le_antisymm (maxInterference_le_iff.mpr ⟨maxInterference_nonneg _ _ i, fun k hk ↦ by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · simpa [submatrixCastSucc] using interfererLevel_le_maxInterference (submatrixCastSucc α)
          (fun m ↦ r' (Fin.castSucc m)) (fun h ↦ hk (congrArg Fin.castSucc h))
      · rw [hlast]; exact maxInterference_nonneg _ _ i⟩)
      (maxInterference_le_iff.mpr ⟨maxInterference_nonneg _ _ _, fun j hji ↦ by
        simpa [submatrixCastSucc] using interfererLevel_le_maxInterference α r'
          ((Fin.castSucc_injective K).ne hji)⟩)
  rw [userGdof_def, userGdof_def]
  cases r' (Fin.castSucc i) with | bot => rfl | coe _ => simp [submatrixCastSucc, hmax]
private def adjoinIsolatedUser {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (ε : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Fin.lastCases (Fin.lastCases ε (fun _ ↦ 0)) (fun i ↦ Fin.lastCases 0 (fun j ↦ α i j))
private lemma submatrixCastSucc_adjoinIsolatedUser {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (ε : ℝ) : submatrixCastSucc (adjoinIsolatedUser α ε) = α := by
  ext; simp [adjoinIsolatedUser, submatrixCastSucc]
private lemma interfererLevel_zero_of_le_zero {rk : WithBot ℝ} (hrk : rk ≤ 0) :
    interfererLevel 0 rk = 0 := by
  cases rk with | bot => simp | coe _ => simp [max_eq_left (WithBot.coe_le_coe.mp hrk)]
private lemma sumGdof_adjoinIsolatedUser {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (ε : ℝ)
    {r' : Fin (K + 1) → WithBot ℝ} (hr' : r' ∈ PowerAllocSet (K + 1)) :
    sumGdof (adjoinIsolatedUser α ε) r' = sumGdof α (fun i ↦ r' (Fin.castSucc i)) +
      userGdof (adjoinIsolatedUser α ε) r' (Fin.last K) := by
  have hrp := isPowerAlloc_iff.mp (mem_powerAllocSet_iff.mp hr')
  rw [sumGdof_def, Fin.sum_univ_castSucc, sumGdof_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [userGdof_castSucc_of_last_zero _ r' i (by simp [adjoinIsolatedUser,
    interfererLevel_zero_of_le_zero (hrp (Fin.last K))]), submatrixCastSucc_adjoinIsolatedUser]
private lemma userGdof_adjoinIsolatedUser_last {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {r' : Fin (K + 1) → WithBot ℝ} (hr' : r' ∈ PowerAllocSet (K + 1)) :
    userGdof (adjoinIsolatedUser α ε) r' (Fin.last K) ≤ ε ∧
      (r' (Fin.last K) = 0 → userGdof (adjoinIsolatedUser α ε) r' (Fin.last K) = ε) := by
  have hrp := isPowerAlloc_iff.mp (mem_powerAllocSet_iff.mp hr')
  have hmax_last : maxInterference (adjoinIsolatedUser α ε) r' (Fin.last K) = 0 :=
    le_antisymm (maxInterference_le_iff.mpr ⟨le_rfl, fun k hk ↦ by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · simp [adjoinIsolatedUser, interfererLevel_zero_of_le_zero (hrp (Fin.castSucc j))]
      · exact absurd rfl hk⟩) (maxInterference_nonneg _ _ _)
  refine ⟨?_, fun h0 ↦ ?_⟩
  · cases hrl : r' (Fin.last K) with
    | bot => rw [userGdof_bot _ hrl]; exact hε
    | coe _ =>
      rw [userGdof_coe _ hrl, hmax_last]; simp only [adjoinIsolatedUser, Fin.lastCases_last]
      exact max_le hε (by linarith [WithBot.coe_le_coe.mp (hrl ▸ hrp (Fin.last K))])
  · rw [userGdof_coe _ (h0 : r' (Fin.last K) = ((0 : ℝ) : WithBot ℝ)), hmax_last]
    simp [adjoinIsolatedUser, max_eq_right hε]
private lemma adjoinIsolatedUser_props {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {ε : ℝ} (hε : 0 < ε) :
    adjoinIsolatedUser α ε ∈ ActiveTopologySet (K + 1) ∧
      opcSumGdof (adjoinIsolatedUser α ε) = opcSumGdof α + ε ∧
      bpcSumGdof (adjoinIsolatedUser α ε) = bpcSumGdof α + ε := by
  rw [mem_activeTopologySet_iff] at hα
  have htop' : IsTopology (adjoinIsolatedUser α ε) := isTopology_iff.mpr fun i j ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
      simp [adjoinIsolatedUser, hα.1.nonneg, hε.le]
  have hopc' : opcSumGdof (adjoinIsolatedUser α ε) = opcSumGdof α + ε := by
    apply le_antisymm ((opcSumGdof_le_iff _).mpr fun r' hr' ↦ by
      rw [sumGdof_adjoinIsolatedUser α ε hr']
      exact add_le_add (sumGdof_le_opcSumGdof α (castSucc_mem_powerAllocSet hr'))
        (userGdof_adjoinIsolatedUser_last α hε.le hr').1)
    obtain ⟨r, hr, hreq⟩ := exists_mem_powerAllocSet_sumGdof_eq_opcSumGdof α
    have hr' := lastCases_mem_powerAllocSet (le_rfl : (0 : WithBot ℝ) ≤ 0) hr
    refine le_trans ?_ (sumGdof_le_opcSumGdof _ hr')
    rw [sumGdof_adjoinIsolatedUser α ε hr', show (fun i ↦ Fin.lastCases (0 : WithBot ℝ) r
      (Fin.castSucc i)) = r by ext; simp, hreq,
      (userGdof_adjoinIsolatedUser_last α hε.le hr').2 (by simp)]
  have hbpc' : bpcSumGdof (adjoinIsolatedUser α ε) = bpcSumGdof α + ε := by
    apply le_antisymm ((bpcSumGdof_le_iff _).mpr fun S ↦ by
      have hr' := binaryPowerAlloc_mem_powerAllocSet S
      have hbin : (fun i ↦ binaryPowerAlloc S (Fin.castSucc i)) ∈ BinaryPowerAllocSet K :=
        mem_binaryPowerAllocSet_iff.mpr (isBinaryPowerAlloc_iff.mpr fun i ↦
          (isBinaryPowerAlloc_iff.mp (mem_binaryPowerAllocSet_iff.mp
            (binaryPowerAlloc_mem_binaryPowerAllocSet S))) (Fin.castSucc i))
      rw [sumGdof_adjoinIsolatedUser α ε hr']
      exact add_le_add (sumGdof_le_bpcSumGdof α hbin)
        (userGdof_adjoinIsolatedUser_last α hε.le hr').1)
    obtain ⟨r, hr, hreq⟩ := exists_mem_binaryPowerAllocSet_sumGdof_eq_bpcSumGdof α
    have hr'_bin := lastCases_mem_binaryPowerAllocSet (Or.inr rfl) hr
    have hr'_pow := binaryPowerAllocSet_subset_powerAllocSet (K + 1) hr'_bin
    refine le_trans ?_ (sumGdof_le_bpcSumGdof _ hr'_bin)
    rw [sumGdof_adjoinIsolatedUser α ε hr'_pow, show (fun i ↦ Fin.lastCases (0 : WithBot ℝ) r
      (Fin.castSucc i)) = r by ext; simp, hreq,
      (userGdof_adjoinIsolatedUser_last α hε.le hr'_pow).2 (by simp)]
  refine ⟨mem_activeTopologySet_iff.mpr ⟨htop', fun r' hr' hsum k ↦ ?_⟩, hopc', hbpc'⟩
  have hrc := castSucc_mem_powerAllocSet hr'
  rw [hopc', sumGdof_adjoinIsolatedUser α ε hr'] at hsum
  rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
  · have hrp := isPowerAlloc_iff.mp (mem_powerAllocSet_iff.mp hr')
    rw [userGdof_castSucc_of_last_zero _ r' i (by simp [adjoinIsolatedUser,
      interfererLevel_zero_of_le_zero (hrp (Fin.last K))]), submatrixCastSucc_adjoinIsolatedUser]
    exact hα.2 _ hrc (by linarith [sumGdof_le_opcSumGdof α hrc,
      (userGdof_adjoinIsolatedUser_last α hε.le hr').1]) i
  · linarith [sumGdof_le_opcSumGdof α hrc]
/-- The extremal sum-GDoF gain over $\mathcal{A}_K^+$ is non-decreasing from `K` to `K + 1`. -/
theorem extremalActiveGdofGain_mono_succ {K : ℕ} (hK : 0 < K) :
    extremalActiveGdofGain K ≤ extremalActiveGdofGain (K + 1) := by
  rw [extremalActiveGdofGain_le_iff]; intro α hα
  rw [div_le_iff₀ (bpcSumGdof_pos_of_mem_activeTopologySet hK hα)]; by_contra hgt; push Not at hgt
  let M := extremalActiveGdofGain (K + 1)
  let δ := opcSumGdof α - M * bpcSumGdof α
  have hbound : ∀ ε : ℝ, 0 < ε → δ ≤ (M - 1) * ε := fun ε hε ↦ by
    obtain ⟨hmem, hopc', hbpc'⟩ := adjoinIsolatedUser_props hα hε
    have hle := gdofGain_le_extremalActiveGdofGain hmem
    have hB := bpcSumGdof_pos_of_mem_activeTopologySet hK hα
    rw [hopc', hbpc', div_le_iff₀ (by linarith)] at hle; dsimp [δ]; linarith
  rcases le_or_gt M 1 with hM1 | hM1
  · linarith [hbound 1 zero_lt_one]
  · have h2 := hbound (δ / (2 * (M - 1))) (div_pos (by dsimp [δ]; linarith) (by linarith))
    have hmul : (M - 1) * (δ / (2 * (M - 1))) = δ / 2 := by field_simp [sub_ne_zero.mpr hM1.ne']
    dsimp [δ] at h2 hmul; linarith
/-- Monotonicity of `extremalActiveGdofGain` across `0 < K₁ ≤ K₂`. -/
theorem extremalActiveGdofGain_mono {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (h : K₁ ≤ K₂) :
    extremalActiveGdofGain K₁ ≤ extremalActiveGdofGain K₂ := by
  induction h with
  | refl => exact le_rfl
  | @step _ hm ih => exact ih.trans (extremalActiveGdofGain_mono_succ (hK₁.trans_le hm))

/-! ### 4. Recursive Upper Bound on Extremal GDoF Gain -/
private lemma submatrixCastSucc_bounds {K : ℕ} {α : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ}
    (hα : IsTopology α) {r : Fin (K + 1) → WithBot ℝ} (hr : r ∈ PowerAllocSet (K + 1))
    (hopc : opcSumGdof α = sumGdof α r) (hlast : userGdof α r (Fin.last K) = 0) :
    submatrixCastSucc α ∈ TopologySet K ∧ opcSumGdof (submatrixCastSucc α) = opcSumGdof α ∧
      bpcSumGdof (submatrixCastSucc α) ≤ bpcSumGdof α := by
  let α_sub := submatrixCastSucc α
  have htop_sub : α_sub ∈ TopologySet K := mem_topologySet_iff.mpr (isTopology_iff.mpr
    fun i j ↦ hα.nonneg (Fin.castSucc i) (Fin.castSucc j))
  have hext_bot : ∀ q : Fin K → WithBot ℝ, sumGdof α (Fin.lastCases ⊥ q) = sumGdof α_sub q :=
    fun q ↦ by
      rw [sumGdof_def, Fin.sum_univ_castSucc, sumGdof_def, userGdof_bot α
        (by simp : (Fin.lastCases ⊥ q : Fin (K + 1) → WithBot ℝ) (Fin.last K) = ⊥), add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [userGdof_castSucc_of_last_zero α (Fin.lastCases ⊥ q) i (by simp)]
      simp only [Fin.lastCases_castSucc]; rfl
  have hopc_le : opcSumGdof α_sub ≤ opcSumGdof α := (opcSumGdof_le_iff _).mpr fun q hq ↦
    hext_bot q ▸ sumGdof_le_opcSumGdof α (lastCases_mem_powerAllocSet bot_le hq)
  have hopc_ge : opcSumGdof α ≤ opcSumGdof α_sub := by
    let r_sub : Fin K → WithBot ℝ := fun i ↦ r (Fin.castSucc i)
    have huser_le : ∀ i, userGdof α r (Fin.castSucc i) ≤ userGdof α_sub r_sub i := fun i ↦ by
      have hmax_le : maxInterference α_sub r_sub i ≤ maxInterference α r (Fin.castSucc i) :=
        maxInterference_le_iff.mpr ⟨maxInterference_nonneg _ _ _, fun j hji ↦ by
          simpa [α_sub, submatrixCastSucc, r_sub] using interfererLevel_le_maxInterference α r
            ((Fin.castSucc_injective K).ne hji)⟩
      cases hri : r (Fin.castSucc i) with
      | bot => rw [userGdof_bot α hri, userGdof_bot α_sub (hri : r_sub i = ⊥)]
      | coe x =>
        rw [userGdof_coe α hri, userGdof_coe α_sub (hri : r_sub i = x)]
        exact max_le_max le_rfl (by dsimp [α_sub, submatrixCastSucc]; linarith)
    calc opcSumGdof α = ∑ i : Fin K, userGdof α r (Fin.castSucc i) := by
          rw [hopc, sumGdof_def, Fin.sum_univ_castSucc, hlast, add_zero]
      _ ≤ sumGdof α_sub r_sub := by rw [sumGdof_def]; exact Finset.sum_le_sum fun i _ ↦ huser_le i
      _ ≤ opcSumGdof α_sub := sumGdof_le_opcSumGdof α_sub (castSucc_mem_powerAllocSet hr)
  have hbpc_le : bpcSumGdof α_sub ≤ bpcSumGdof α := (bpcSumGdof_le_iff _).mpr fun S ↦
    hext_bot (binaryPowerAlloc S) ▸ sumGdof_le_bpcSumGdof α
      (lastCases_mem_binaryPowerAllocSet (Or.inl rfl) (binaryPowerAlloc_mem_binaryPowerAllocSet S))
  exact ⟨htop_sub, le_antisymm hopc_le hopc_ge, hbpc_le⟩
/-- Bound on `extremalGdofGain (K + 1)` via `extremalGdofGain K` and `extremalActiveGdofGain`. -/
theorem extremalGdofGain_succ_le_max {K : ℕ} (hK : 0 < K) :
    extremalGdofGain (K + 1) ≤ max (extremalGdofGain K) (extremalActiveGdofGain (K + 1)) := by
  rw [extremalGdofGain_le_iff]; intro α hα
  by_cases hact : α ∈ ActiveTopologySet (K + 1)
  · exact (gdofGain_le_extremalActiveGdofGain hact).trans (le_max_right _ _)
  · rw [mem_activeTopologySet_iff] at hact; push Not at hact
    obtain ⟨r, hr, hopc, p, hp⟩ := hact (mem_topologySet_iff.mp hα)
    let σ : Equiv.Perm (Fin (K + 1)) := Equiv.swap p (Fin.last K)
    let α' := permTopology σ α
    have hα' : IsTopology α' := mem_topologySet_iff.mp ((permTopology_mem_topologySet_iff σ).mpr hα)
    have hopc' : opcSumGdof α' = sumGdof α' (permPowerAlloc σ r) := by
      rw [opcSumGdof_permTopology, sumGdof_permTopology, hopc]
    have hlast : userGdof α' (permPowerAlloc σ r) (Fin.last K) = 0 := by
      rw [userGdof_permTopology]; simp [σ, le_antisymm hp (userGdof_nonneg α r p)]
    obtain ⟨hsub_top, hsub_opc, hsub_bpc⟩ :=
      submatrixCastSucc_bounds hα' ((permPowerAlloc_mem_powerAllocSet_iff σ).mpr hr) hopc' hlast
    refine le_trans ?_ (le_max_left _ _)
    rw [show opcSumGdof α / bpcSumGdof α = opcSumGdof (submatrixCastSucc α') / bpcSumGdof α' by
      rw [hsub_opc, opcSumGdof_permTopology, bpcSumGdof_permTopology]]
    rcases eq_or_lt_of_le (opcSumGdof_nonneg (submatrixCastSucc α')) with ho0 | hopos
    · rw [← ho0, zero_div]; exact zero_le_one.trans (one_le_extremalGdofGain hK)
    · have hb_pos : 0 < bpcSumGdof (submatrixCastSucc α') := pos_of_mul_pos_right
        (hopos.trans_le (opcSumGdof_le_card_mul_bpcSumGdof (mem_topologySet_iff.mp hsub_top)))
        (Nat.cast_nonneg K)
      exact (div_le_div_of_nonneg_left hopos.le hb_pos hsub_bpc).trans
        (gdofGain_le_extremalGdofGain hsub_top)
/-- Recursive upper bound on `extremalGdofGain K` for `2 ≤ K`. -/
theorem extremalGdofGain_le_max_pred {K : ℕ} (hK : 2 ≤ K) :
    extremalGdofGain K ≤ max (extremalGdofGain (K - 1)) (extremalActiveGdofGain K) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 2 := ⟨K - 2, by omega⟩
  exact extremalGdofGain_succ_le_max (Nat.succ_pos m)

/-! ### 5. Power-Allocation Shifting and Canonical Ordered Optimal Allocations -/
/-- Shifts every active (`≠ ⊥`) transmitter's power exponent by `c`, keeping `⊥` fixed. -/
noncomputable def shiftPowerAlloc {K : ℕ} (c : ℝ) (r : Fin K → WithBot ℝ) :
    Fin K → WithBot ℝ := fun k ↦ match r k with | ⊥ => ⊥ | (x : ℝ) => ((x + c : ℝ) : WithBot ℝ)
theorem shiftPowerAlloc_def {K : ℕ} (c : ℝ) (r : Fin K → WithBot ℝ) : shiftPowerAlloc c r =
    fun k ↦ match r k with | ⊥ => ⊥ | (x : ℝ) => ((x + c : ℝ) : WithBot ℝ) := by rfl
@[simp] theorem shiftPowerAlloc_apply {K : ℕ} (c : ℝ) (r : Fin K → WithBot ℝ) (k : Fin K) :
    shiftPowerAlloc c r k =
      match r k with | ⊥ => ⊥ | (x : ℝ) => ((x + c : ℝ) : WithBot ℝ) := by rfl
/-- Counterexample to unconditional `userGdof` invariance under upward power shifting on
`1 ∈ ActiveTopologySet 2` due to the receiver noise floor. -/
theorem lemma_pwr_counterexample :
    let r : Fin 2 → WithBot ℝ := fun _ ↦ ((-1 / 2 : ℝ) : WithBot ℝ)
    let r' : Fin 2 → WithBot ℝ := shiftPowerAlloc (1 / 2) r
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ ActiveTopologySet 2 ∧ r ∈ PowerAllocSet 2 ∧
      (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty r = ((-1 / 2 : ℝ) : WithBot ℝ) ∧
      r' = (fun _ ↦ (0 : WithBot ℝ)) ∧ r' ∈ PowerAllocSet 2 ∧
      userGdof (1 : Matrix (Fin 2) (Fin 2) ℝ) r 0 = 1 / 2 ∧
      userGdof (1 : Matrix (Fin 2) (Fin 2) ℝ) r' 0 = 1 ∧
      userGdof (1 : Matrix (Fin 2) (Fin 2) ℝ) r 0 ≠
        userGdof (1 : Matrix (Fin 2) (Fin 2) ℝ) r' 0 := by
  intro r r'
  have hr : r ∈ PowerAllocSet 2 :=
    mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun _ ↦ WithBot.coe_le_coe.mpr (by norm_num))
  have hr' : r' = fun _ : Fin 2 ↦ (0 : WithBot ℝ) := by
    ext; simp only [r', r, shiftPowerAlloc_apply]; norm_num
  have hd_r : userGdof (1 : Matrix (Fin 2) (Fin 2) ℝ) r 0 = 1 / 2 := by
    rw [userGdof_coe _ (rfl : r 0 = ((-1 / 2 : ℝ) : WithBot ℝ)), maxInterference_fin2_zero]
    simp [r]; norm_num
  have hd_r' : userGdof (1 : Matrix (Fin 2) (Fin 2) ℝ) r' 0 = 1 := by
    rw [userGdof_coe _ (by rw [hr']; simp : r' 0 = ((0 : ℝ) : WithBot ℝ)),
      maxInterference_fin2_zero, show r' 1 = ((0 : ℝ) : WithBot ℝ) by rw [hr']; simp]; simp
  exact ⟨one_mem_activeTopologySet 2, hr, le_antisymm ((Finset.sup'_le_iff _ _).mpr fun _ _ ↦
    le_rfl) (Finset.le_sup' r (Finset.mem_univ 0)), hr',
    by rw [hr', mem_powerAllocSet_iff, isPowerAlloc_iff]; exact fun _ ↦ le_rfl,
    hd_r, hd_r', by rw [hd_r, hd_r']; norm_num⟩
/-- Shifting active transmit powers upward by `0 ≤ c` increases `maxInterference` by at most `c`. -/
theorem maxInterference_shiftPowerAlloc_le {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) {c : ℝ} (hc : 0 ≤ c) (i : Fin K) :
    maxInterference α (shiftPowerAlloc c r) i ≤ maxInterference α r i + c :=
  maxInterference_le_iff.mpr ⟨add_nonneg (maxInterference_nonneg α r i) hc, fun k hk ↦ by
    cases hrk : r k with
    | bot => simp [hrk, add_nonneg (maxInterference_nonneg α r i) hc]
    | coe x =>
      have hle := interfererLevel_le_maxInterference α r hk
      rw [hrk, interfererLevel_coe] at hle
      simp only [shiftPowerAlloc_apply, hrk, interfererLevel_coe]
      exact max_le (add_nonneg (maxInterference_nonneg α r i) hc)
        (by linarith [le_max_right 0 (α i k + x)])⟩
/-- Shifting active transmit powers upward by `0 ≤ c` weakly increases every user's GDoF. -/
theorem userGdof_le_shiftPowerAlloc {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) {c : ℝ} (hc : 0 ≤ c) (k : Fin K) :
    userGdof α r k ≤ userGdof α (shiftPowerAlloc c r) k := by
  cases hrk : r k with
  | bot => rw [userGdof_bot α hrk, userGdof_bot α (by simp [hrk])]
  | coe rk =>
    rw [userGdof_coe α hrk, userGdof_coe α (by simp [hrk] : shiftPowerAlloc c r k = ↑(rk + c))]
    exact max_le_max le_rfl (by linarith [maxInterference_shiftPowerAlloc_le α r hc k])
/-- Shifting active transmit powers upward by `0 ≤ c` weakly increases sum GDoF. -/
theorem sumGdof_le_shiftPowerAlloc {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) {c : ℝ} (hc : 0 ≤ c) :
    sumGdof α r ≤ sumGdof α (shiftPowerAlloc c r) := by
  rw [sumGdof_def, sumGdof_def]
  exact Finset.sum_le_sum fun k _ ↦ userGdof_le_shiftPowerAlloc α r hc k
/-- Shifting active powers upward in `PowerAllocSet K` at an OPC optimum preserves `userGdof`. -/
theorem userGdof_shiftPowerAlloc_eq_of_opcOptimal {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    {r : Fin K → WithBot ℝ} {c : ℝ} (hopc : sumGdof α r = opcSumGdof α) (hc : 0 ≤ c)
    (hr' : shiftPowerAlloc c r ∈ PowerAllocSet K) (k : Fin K) :
    userGdof α (shiftPowerAlloc c r) k = userGdof α r k := by
  have hsum_eq : ∑ i : Fin K, userGdof α r i = ∑ i : Fin K, userGdof α (shiftPowerAlloc c r) i := by
    rw [← sumGdof_def, ← sumGdof_def]
    exact le_antisymm (sumGdof_le_shiftPowerAlloc α r hc) (hopc ▸ sumGdof_le_opcSumGdof α hr')
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ userGdof_le_shiftPowerAlloc α r hc i).mp
    hsum_eq k (Finset.mem_univ k)).symm
/-- Active nonnegative interference `j ≠ k` shifts `maxInterference` by `c` under upward shift. -/
theorem maxInterference_shiftPowerAlloc_eq_of_interference_pos {K : ℕ}
    (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → WithBot ℝ) {c : ℝ} (hc : 0 ≤ c)
    {k j : Fin K} (hjk : j ≠ k) {rj : ℝ} (hrj : r j = rj) (hpos : 0 ≤ α k j + rj) :
    maxInterference α (shiftPowerAlloc c r) k = maxInterference α r k + c := by
  apply le_antisymm (maxInterference_shiftPowerAlloc_le α r hc k)
  have hj_lb : c ≤ maxInterference α (shiftPowerAlloc c r) k := by
    have hlev := interfererLevel_le_maxInterference α (shiftPowerAlloc c r) hjk
    simp only [shiftPowerAlloc_apply, hrj, interfererLevel_coe] at hlev
    linarith [le_max_right 0 (α k j + (rj + c))]
  have hsub : maxInterference α r k ≤ maxInterference α (shiftPowerAlloc c r) k - c :=
    maxInterference_le_iff.mpr ⟨by linarith, fun m hmk ↦ by
      cases hrm : r m with
      | bot => rw [interfererLevel_bot]; linarith
      | coe rm =>
        have hlev := interfererLevel_le_maxInterference α (shiftPowerAlloc c r) hmk
        simp only [shiftPowerAlloc_apply, hrm, interfererLevel_coe] at hlev ⊢
        exact max_le (by linarith) (by linarith [le_max_right 0 (α k m + (rm + c))])⟩
  linarith
/-- If some `j ≠ k` has `0 ≤ α k j + rj`, shifting active powers by `0 ≤ c` preserves `userGdof`. -/
theorem userGdof_shiftPowerAlloc_eq_of_interference_pos {K : ℕ}
    (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → WithBot ℝ) {c : ℝ} (hc : 0 ≤ c)
    {k j : Fin K} (hjk : j ≠ k) {rj : ℝ} (hrj : r j = rj) (hpos : 0 ≤ α k j + rj) :
    userGdof α (shiftPowerAlloc c r) k = userGdof α r k := by
  cases hrk : r k with
  | bot => rw [userGdof_bot α (by simp [hrk]), userGdof_bot α hrk]
  | coe rk =>
    rw [userGdof_coe α (by simp [hrk] : shiftPowerAlloc c r k = ↑(rk + c)), userGdof_coe α hrk,
      maxInterference_shiftPowerAlloc_eq_of_interference_pos α r hc hjk hrj hpos]; ring_nf
private lemma exists_real_of_opcOptimal_active {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α r) :
    ∃ r_real : Fin K → ℝ, r = (fun k ↦ (r_real k : WithBot ℝ)) ∧ ∀ k : Fin K, r_real k ≤ 0 := by
  choose r₁ hr₁ _ using fun k ↦
    exists_coe_of_userGdof_pos ((mem_activeTopologySet_iff.mp hα).2 r hr hopc k)
  exact ⟨r₁, funext hr₁, fun k ↦
    WithBot.coe_le_coe.mp (hr₁ k ▸ (isPowerAlloc_iff.mp (mem_powerAllocSet_iff.mp hr)) k)⟩
/-- Every `α ∈ ActiveTopologySet K` (`0 < K`) admits a user permutation `σ` and an Antitone real
power allocation `r` with `r 0 = 0` attaining `opcSumGdof` with positive GDoF for all users. -/
theorem exists_ordered_opcOptimal_of_mem_activeTopologySet {K : ℕ} (hK : 0 < K)
    {α : Matrix (Fin K) (Fin K) ℝ} (hα : α ∈ ActiveTopologySet K) :
    ∃ (σ : Equiv.Perm (Fin K)) (r : Fin K → ℝ), permTopology σ α ∈ ActiveTopologySet K ∧
      opcSumGdof (permTopology σ α) = opcSumGdof α ∧ bpcSumGdof (permTopology σ α) = bpcSumGdof α ∧
      r ⟨0, hK⟩ = 0 ∧ (∀ k : Fin K, r k ≤ 0) ∧ Antitone r ∧
      opcSumGdof (permTopology σ α) = sumGdof (permTopology σ α) (fun k ↦ (r k : WithBot ℝ)) ∧
      ∀ k : Fin K, 0 < userGdof (permTopology σ α) (fun k ↦ (r k : WithBot ℝ)) k := by
  obtain ⟨r₀, hr₀, hopc₀⟩ := exists_mem_powerAllocSet_sumGdof_eq_opcSumGdof α
  have hact := (mem_activeTopologySet_iff.mp hα).2 r₀ hr₀ hopc₀.symm
  obtain ⟨r₁, hr₁_eq, hr₁_le⟩ := exists_real_of_opcOptimal_active hα hr₀ hopc₀.symm
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let rmax : ℝ := Finset.univ.sup' huniv r₁
  have hrmax_le : rmax ≤ 0 := (Finset.sup'_le_iff huniv r₁).mpr fun k _ ↦ hr₁_le k
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_mem_eq_sup' huniv r₁
  let r₂ : Fin K → ℝ := fun k ↦ r₁ k - rmax
  have hr₂_le : ∀ k : Fin K, r₂ k ≤ 0 := fun k ↦ by
    dsimp [r₂]; linarith [Finset.le_sup' r₁ (Finset.mem_univ k)]
  have hr₂_eq : (fun k ↦ (r₂ k : WithBot ℝ)) = shiftPowerAlloc (-rmax) r₀ := by
    ext k; simp [r₂, hr₁_eq, sub_eq_add_neg]
  have hr₂_user : ∀ k : Fin K, userGdof α (fun j ↦ (r₂ j : WithBot ℝ)) k = userGdof α r₀ k :=
    fun k ↦ hr₂_eq.symm ▸ userGdof_shiftPowerAlloc_eq_of_opcOptimal hopc₀ (by linarith)
      (by rw [← hr₂_eq, mem_powerAllocSet_iff, isPowerAlloc_iff]
          exact fun j ↦ WithBot.coe_le_coe.mpr (hr₂_le j)) k
  have hr₂_opc : opcSumGdof α = sumGdof α (fun j ↦ (r₂ j : WithBot ℝ)) := by
    rw [← hopc₀, sumGdof_def, sumGdof_def]; exact Finset.sum_congr rfl fun k _ ↦ (hr₂_user k).symm
  let σ : Equiv.Perm (Fin K) := Tuple.sort (-r₂); let r : Fin K → ℝ := fun k ↦ r₂ (σ k)
  have hanti : Antitone r := fun _ _ hij ↦ by
    simpa [Function.comp_apply, neg_le_neg_iff] using Tuple.monotone_sort (-r₂) hij
  have hr0 : r ⟨0, hK⟩ = 0 := le_antisymm (hr₂_le _) (by
    have hle := hanti (Fin.le_def.mpr (Nat.zero_le (σ.symm kmax).val) : ⟨0, hK⟩ ≤ σ.symm kmax)
    have : r (σ.symm kmax) = 0 := by dsimp [r, r₂]; rw [Equiv.apply_symm_apply, ← hkmax, sub_self]
    linarith)
  have hr_wb : (fun k ↦ (r k : WithBot ℝ)) = permPowerAlloc σ (fun k ↦ (r₂ k : WithBot ℝ)) := rfl
  exact ⟨σ, r, (permTopology_mem_activeTopologySet_iff σ).mpr hα, opcSumGdof_permTopology σ α,
    bpcSumGdof_permTopology σ α, hr0, fun k ↦ hr₂_le (σ k), hanti,
    by rw [opcSumGdof_permTopology, hr_wb, sumGdof_permTopology, hr₂_opc],
    fun k ↦ by rw [hr_wb, userGdof_permTopology, hr₂_user]; exact hact (σ k)⟩

/-! ### 6. Lifted Cross-Link Topology and Active-Subset BPC Lower Bounds -/
/-- Maximum interference exponent at receiver `i` from interferers in `S.erase i`. -/
noncomputable def maxInterferenceOn {K : ℕ} (S : Finset (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → ℝ) (i : Fin K) : ℝ := (S.erase i).fold max 0 (fun k ↦ max 0 (α i k + r k))
theorem maxInterferenceOn_def {K : ℕ} (S : Finset (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → ℝ) (i : Fin K) :
    maxInterferenceOn S α r i = (S.erase i).fold max 0 (fun k ↦ max 0 (α i k + r k)) := by rfl
private lemma maxInterferenceOn_nonneg {K : ℕ} (S : Finset (Fin K)) (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → ℝ) (i : Fin K) : 0 ≤ maxInterferenceOn S α r i := by
  rw [maxInterferenceOn_def, Finset.le_fold_max]; exact Or.inl le_rfl
private lemma le_maxInterferenceOn {K : ℕ} {S : Finset (Fin K)} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → ℝ) {i k : Fin K} (hkS : k ∈ S) (hki : k ≠ i) :
    max 0 (α i k + r k) ≤ maxInterferenceOn S α r i := by
  rw [maxInterferenceOn_def, Finset.le_fold_max]
  exact Or.inr ⟨k, Finset.mem_erase.mpr ⟨hki, hkS⟩, le_rfl⟩
private lemma maxInterferenceOn_le_maxInterference {K : ℕ} (S : Finset (Fin K))
    (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ) (i : Fin K) :
    maxInterferenceOn S α r i ≤ maxInterference α (fun k ↦ (r k : WithBot ℝ)) i := by
  rw [maxInterferenceOn_def, Finset.fold_max_le]; exact ⟨maxInterference_nonneg _ _ i, fun k hk ↦ by
    simpa using interfererLevel_le_maxInterference α (fun m ↦ (r m : WithBot ℝ))
      (Finset.mem_erase.mp hk).1⟩
/-- Lifted cross-link topology $\boldsymbol{\alpha}'$ raising off-diagonal links in `S × S`. -/
noncomputable def liftedTopology {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    (S : Finset (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  fun i j ↦ if i = j ∨ i ∉ S ∨ j ∉ S then α i j else maxInterferenceOn S α r i - r j
theorem liftedTopology_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    (S : Finset (Fin K)) : liftedTopology α r S =
      fun i j ↦ if i = j ∨ i ∉ S ∨ j ∉ S then α i j else maxInterferenceOn S α r i - r j := by rfl
@[simp] theorem liftedTopology_apply {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    (S : Finset (Fin K)) (i j : Fin K) : liftedTopology α r S i j =
      if i = j ∨ i ∉ S ∨ j ∉ S then α i j else maxInterferenceOn S α r i - r j := by rfl
/-- Every channel strength in `liftedTopology α r S` is at least that in `α`. -/
theorem entry_le_liftedTopology {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    (S : Finset (Fin K)) (i j : Fin K) : α i j ≤ liftedTopology α r S i j := by
  rw [liftedTopology_apply]; split_ifs with h
  · exact le_rfl
  · push Not at h; obtain ⟨hij, _, hjS⟩ := h
    linarith [le_maxInterferenceOn α r hjS hij.symm, le_max_right 0 (α i j + r j)]
/-- `liftedTopology α r S` is a valid network topology whenever `α` is. -/
theorem isTopology_liftedTopology {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} (hα : IsTopology α)
    (r : Fin K → ℝ) (S : Finset (Fin K)) : IsTopology (liftedTopology α r S) :=
  isTopology_iff.mpr fun i j ↦ (hα.nonneg i j).trans (entry_le_liftedTopology α r S i j)
private lemma sumGdof_liftedTopology_le {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    (S : Finset (Fin K)) (q : Fin K → WithBot ℝ) :
    sumGdof (liftedTopology α r S) q ≤ sumGdof α q := by
  rw [sumGdof_def, sumGdof_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmax : maxInterference α q i ≤ maxInterference (liftedTopology α r S) q i :=
    maxInterference_mono fun k _ ↦ by cases q k with
      | bot => simp
      | coe _ =>
        simp only [interfererLevel_coe]
        exact max_le_max le_rfl (by linarith [entry_le_liftedTopology α r S i k])
  cases hqi : q i with
  | bot => rw [userGdof_bot _ hqi, userGdof_bot _ hqi]
  | coe _ =>
    rw [userGdof_coe _ hqi, userGdof_coe _ hqi, show liftedTopology α r S i i = α i i by simp]
    exact max_le_max le_rfl (by linarith)
/-- Lifting cross-links inside `S` cannot increase binary power-control sum GDoF. -/
theorem bpcSumGdof_liftedTopology_le {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    (S : Finset (Fin K)) : bpcSumGdof (liftedTopology α r S) ≤ bpcSumGdof α :=
  (bpcSumGdof_le_iff _).mpr fun T ↦ (sumGdof_liftedTopology_le α r S (binaryPowerAlloc T)).trans
    (sumGdof_binaryPowerAlloc_le_bpcSumGdof α T)
/-- When `r` achieves `opcSumGdof α`, lifting cross-links inside `S` preserves `opcSumGdof`. -/
theorem opcSumGdof_liftedTopology_eq {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) (S : Finset (Fin K)) :
    opcSumGdof (liftedTopology α r S) = opcSumGdof α := by
  apply le_antisymm ((opcSumGdof_le_iff _).mpr fun q hq ↦
    (sumGdof_liftedTopology_le α r S q).trans (sumGdof_le_opcSumGdof α hq))
  have hsum_eq : sumGdof (liftedTopology α r S) (fun k ↦ (r k : WithBot ℝ)) =
      sumGdof α (fun k ↦ (r k : WithBot ℝ)) := by
    rw [sumGdof_def, sumGdof_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmax_eq : maxInterference (liftedTopology α r S) (fun k ↦ (r k : WithBot ℝ)) i =
        maxInterference α (fun k ↦ (r k : WithBot ℝ)) i :=
      le_antisymm (maxInterference_le_iff.mpr ⟨maxInterference_nonneg _ _ i, fun j hji ↦ by
        simp only [interfererLevel_coe, liftedTopology_apply]; split_ifs with h
        · simpa using interfererLevel_le_maxInterference α (fun k ↦ (r k : WithBot ℝ)) hji
        · rw [sub_add_cancel, max_eq_right (maxInterferenceOn_nonneg S α r i)]
          exact maxInterferenceOn_le_maxInterference S α r i⟩)
        (maxInterference_mono fun j _ ↦ by
          simp only [interfererLevel_coe]
          exact max_le_max le_rfl (by linarith [entry_le_liftedTopology α r S i j]))
    rw [userGdof_coe _ (rfl : (fun k ↦ (r k : WithBot ℝ)) i = r i),
      userGdof_coe _ (rfl : (fun k ↦ (r k : WithBot ℝ)) i = r i), hmax_eq]; simp
  exact (hopc.trans hsum_eq.symm) ▸ sumGdof_le_opcSumGdof (liftedTopology α r S) hr
/-- Lower bound on user `i`'s GDoF in `liftedTopology α r S` under `binaryPowerAlloc S`. -/
theorem userGdof_liftedTopology_binaryPowerAlloc_ge {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    {S : Finset (Fin K)} {i : Fin K} (hiS : i ∈ S) (hne : (S.erase i).Nonempty) :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) i - r i + ((S.erase i).image r).min' (hne.image r) ≤
      userGdof (liftedTopology α r S) (binaryPowerAlloc S) i := by
  have hαT : IsTopology α := (mem_activeTopologySet_iff.mp hα).1
  obtain ⟨ri', hri_eq, hd_eq⟩ :=
    exists_coe_of_userGdof_pos ((mem_activeTopologySet_iff.mp hα).2 _ hr hopc i)
  rw [WithBot.coe_injective hri_eq.symm] at hd_eq
  let m := ((S.erase i).image r).min' (hne.image r)
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image r))
  obtain ⟨hj₀i, hj₀S⟩ := Finset.mem_erase.mp hj₀_mem
  have hm_nonneg : 0 ≤ maxInterferenceOn S α r i - m := by
    linarith [le_maxInterferenceOn α r hj₀S hj₀i, le_max_right 0 (α i j₀ + r j₀), hαT.nonneg i j₀]
  have hmax_bin : maxInterference (liftedTopology α r S) (binaryPowerAlloc S) i ≤
      maxInterferenceOn S α r i - m := by
    rw [maxInterference_binaryPowerAlloc_of_isTopology (isTopology_liftedTopology hαT r S) S i,
      Finset.fold_max_le]
    refine ⟨hm_nonneg, fun j hj ↦ ?_⟩
    rw [liftedTopology_apply, ite_eq_right_iff.mpr (by have := Finset.mem_erase.mp hj; tauto)]
    linarith [Finset.min'_le _ (r j) (Finset.mem_image_of_mem r hj)]
  rw [userGdof_binaryPowerAlloc, ite_eq_left_iff.mpr (fun h ↦ absurd hiS h),
    show liftedTopology α r S i i = α i i by simp]
  exact le_trans (by linarith [maxInterferenceOn_le_maxInterference S α r i]) (le_max_right 0 _)
/-- Single-user BPC sum-GDoF lower bound $B_{[b]}$ on an active topology. -/
theorem bpcSumGdof_ge_single_bound {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) (b : Fin K) :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) b - r b ≤ bpcSumGdof α := by
  have hαT : IsTopology α := (mem_activeTopologySet_iff.mp hα).1
  obtain ⟨rb', hrb_eq, hd_eq⟩ :=
    exists_coe_of_userGdof_pos ((mem_activeTopologySet_iff.mp hα).2 _ hr hopc b)
  rw [WithBot.coe_injective hrb_eq.symm] at hd_eq
  exact (by linarith [maxInterference_nonneg α (fun k ↦ (r k : WithBot ℝ)) b] :
    userGdof α (fun k ↦ (r k : WithBot ℝ)) b - r b ≤ α b b).trans (diag_le_bpcSumGdof hαT b)
/-- `WithBot ℝ` wrapper for the single-user BPC sum-GDoF lower bound $B_{[b]}$. -/
theorem bpcSumGdof_ge_single_bound_withBot {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α r) (b : Fin K) {rb : ℝ} (hrb : r b = rb) :
    userGdof α r b - rb ≤ bpcSumGdof α := by
  obtain ⟨r_real, hr_eq, _⟩ := exists_real_of_opcOptimal_active hα hr hopc
  have hrb_eq : rb = r_real b := WithBot.coe_injective (by rw [← hrb, hr_eq])
  rw [hr_eq] at hr hopc ⊢; exact hrb_eq ▸ bpcSumGdof_ge_single_bound hα hr hopc b
/-- Ordered-subset BPC sum-GDoF lower bound $B_{[\beta_1, \dots, \beta_L]}$ for `1 < L`. -/
theorem bpcSumGdof_ge_subset_bound {K L : ℕ} (hL : 1 < L) {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    {β : Fin L → Fin K} (hβ : Function.Injective β) (hanti : Antitone (r ∘ β)) :
    (∑ i ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
        (userGdof α (fun k ↦ (r k : WithBot ℝ)) (β i) + r (β ⟨L - 1, by omega⟩) - r (β i))) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) (β ⟨L - 1, by omega⟩) +
        r (β ⟨L - 2, by omega⟩) - r (β ⟨L - 1, by omega⟩)) ≤ bpcSumGdof α := by
  let last : Fin L := ⟨L - 1, by omega⟩; let penult : Fin L := ⟨L - 2, by omega⟩
  let w : Fin L → Fin L := fun idx ↦ if idx = last then penult else last
  let S : Finset (Fin K) := Finset.univ.image β; let α' := liftedTopology α r S
  have hterm : ∀ idx : Fin L,
      userGdof α (fun k ↦ (r k : WithBot ℝ)) (β idx) + r (β (w idx)) - r (β idx) ≤
        userGdof α' (binaryPowerAlloc S) (β idx) := fun idx ↦ by
    have hw_ne : w idx ≠ idx := by
      dsimp [w, last, penult]; split_ifs with h <;> simp [Fin.ext_iff] at * <;> omega
    have hne : (S.erase (β idx)).Nonempty := ⟨β (w idx),
      Finset.mem_erase.mpr ⟨hβ.ne hw_ne, Finset.mem_image_of_mem β (Finset.mem_univ _)⟩⟩
    have hmin_ge : r (β (w idx)) ≤ ((S.erase (β idx)).image r).min' (hne.image r) :=
      (Finset.le_min'_iff _ _).mpr fun y hy ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨hk_ne, hkS⟩ := Finset.mem_erase.mp hk
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hkS
        have : j.val ≠ idx.val := fun heq ↦ hk_ne (congrArg β (Fin.ext heq))
        exact hanti (Fin.le_def.mpr (by
          dsimp [w, last, penult]; split_ifs with h <;> simp [Fin.ext_iff] at h ⊢ <;> omega))
    linarith [userGdof_liftedTopology_binaryPowerAlloc_ge hα hr hopc
      (Finset.mem_image_of_mem β (Finset.mem_univ idx)) hne]
  have hsum_split : (∑ i ∈ Finset.univ.erase last,
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) (β i) + r (β last) - r (β i))) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) (β last) + r (β penult) - r (β last)) =
      ∑ i : Fin L, (userGdof α (fun k ↦ (r k : WithBot ℝ)) (β i) + r (β (w i)) - r (β i)) := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ last)]
    simp only [w, ↓reduceIte, add_left_inj]
    exact Finset.sum_congr rfl fun idx hidx ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hidx).1)]
  calc _ = ∑ i : Fin L, _ := hsum_split
    _ ≤ ∑ i, userGdof α' (binaryPowerAlloc S) (β i) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ k ∈ S, userGdof α' (binaryPowerAlloc S) k := (Finset.sum_image fun _ _ _ _ h ↦ hβ h).symm
    _ ≤ sumGdof α' (binaryPowerAlloc S) := by
      rw [sumGdof_def]; exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ userGdof_nonneg α' _ k
    _ ≤ bpcSumGdof α :=
      (sumGdof_binaryPowerAlloc_le_bpcSumGdof α' S).trans (bpcSumGdof_liftedTopology_le α r S)
/-- `Fin (M + 2)` form of the ordered-subset BPC lower bound $B_{[\beta_1, \dots, \beta_{M+2}]}$. -/
theorem bpcSumGdof_ge_subset_bound_succ_succ {K M : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ)))
    {β : Fin (M + 2) → Fin K} (hβ : Function.Injective β) (hanti : Antitone (r ∘ β)) :
    (∑ i : Fin (M + 1),
        (userGdof α (fun k ↦ (r k : WithBot ℝ)) (β (Fin.castSucc i)) +
          r (β (Fin.last (M + 1))) - r (β (Fin.castSucc i)))) +
      (userGdof α (fun k ↦ (r k : WithBot ℝ)) (β (Fin.last (M + 1))) +
        r (β (Fin.castSucc (Fin.last M))) - r (β (Fin.last (M + 1)))) ≤ bpcSumGdof α := by
  let g : Fin (M + 2) → ℝ := fun i ↦
    userGdof α (fun k ↦ (r k : WithBot ℝ)) (β i) + r (β (Fin.last (M + 1))) - r (β i)
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin (M + 2))).erase (Fin.last (M + 1)), g i) =
      ∑ i : Fin (M + 1), g (Fin.castSucc i) := add_right_cancel
    ((Finset.sum_erase_add Finset.univ g (Finset.mem_univ _)).trans (Fin.sum_univ_castSucc g))
  have h := bpcSumGdof_ge_subset_bound (L := M + 2) (by omega) hα hr hopc hβ hanti
  change (∑ i ∈ (Finset.univ : Finset (Fin (M + 2))).erase (Fin.last (M + 1)), g i) + _ ≤ _ at h
  rwa [hsum] at h
/-- `WithBot ℝ` wrapper for the ordered-subset BPC sum-GDoF lower bound. -/
theorem bpcSumGdof_ge_subset_bound_withBot {K L : ℕ} (hL : 1 < L)
    {α : Matrix (Fin K) (Fin K) ℝ} (hα : α ∈ ActiveTopologySet K)
    {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α r) {β : Fin L → Fin K} {rb : Fin L → ℝ}
    (hrb : ∀ i : Fin L, r (β i) = rb i) (hβ : Function.Injective β) (hanti : Antitone rb) :
    (∑ i ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
        (userGdof α r (β i) + rb ⟨L - 1, by omega⟩ - rb i)) +
      (userGdof α r (β ⟨L - 1, by omega⟩) +
        rb ⟨L - 2, by omega⟩ - rb ⟨L - 1, by omega⟩) ≤ bpcSumGdof α := by
  obtain ⟨r_real, hr_eq, _⟩ := exists_real_of_opcOptimal_active hα hr hopc
  have hrb_eq : rb = r_real ∘ β :=
    funext fun i ↦ WithBot.coe_injective (by rw [← hrb i, hr_eq]; rfl)
  rw [hr_eq] at hr hopc ⊢; subst hrb_eq; exact bpcSumGdof_ge_subset_bound hL hα hr hopc hβ hanti
end Papers.arxiv_2205_02216
end
