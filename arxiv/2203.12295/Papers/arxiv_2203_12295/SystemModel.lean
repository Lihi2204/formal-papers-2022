module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, and Antti Tölli, "Coded Caching and Spatial Multiplexing
Gain Trade-off in Dynamic MISO Networks", arXiv:2203.12295 (v1),
https://arxiv.org/abs/2203.12295. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Dynamic MISO Coded Caching System Model, Content Placement, and Delivery Partition

This module formalizes Section II (, `SysModel.tex`) of
Milad Abolpour, MohammadJavad Salehi, and Antti Tölli, *"Coded Caching and Spatial Multiplexing
Gain Trade-off in Dynamic MISO Networks"* (`arXiv:2203.12295v1`):

1. **System Model & Cyclic Binary Content Placement (`SysModel.tex` §II.A–B)**:
   the cache ratio $\gamma = \bar{t} / P$ (`cacheRatio`), the $P \times P$ cyclic binary placement
   matrix $\mathbf{V}$ (`placementEntry`, `placementMatrix`) whose first row starts with $\bar{t}$
   ones and whose subsequent rows are right circular shifts (`placementEntry_zero_row`,
   `placementEntry_shift`), the per-profile cached packet set $\mathcal{Z}(q)$ (`cachedPackets`),
   and row/column weight identities (`sum_row_placementMatrix`, `sum_col_placementMatrix`,
   `card_cachedPackets`, `card_cachedPackets_div_eq_cacheRatio`).
2. **User Profile Assignments & Profile Lengths (`SysModel.tex` §II.A–B, Figure 1)**:
   the set of users assigned to each caching profile (`profileUsers`), the profile length
   $\eta_p$ (`profileLength`) satisfying $\sum_{p \in [P]} \eta_p = K$ (`sum_profileLength`), and
   the 9-user sample instant of Figure 1 (, `fig1ProfileAssign`).
3. **Content Delivery User Partition & Virtual Network Parameters (`SysModel.tex` §II.C)**:
   given a unifying profile length $\hat{\eta}$, the partition into coded caching (CC) multicast
   users $K_M = \sum_p \min(\hat{\eta}, \eta_p)$ (`ccProfileUsers`, `ccUsers`), unicast (UC) users
   $K_U = \sum_p \max(\eta_p - \hat{\eta}, 0)$ (`ucProfileUsers`, `ucUsers`), and phantom users
   $\sum_p \max(\hat{\eta} - \eta_p, 0)$ (`phantomProfileUsers`, `phantomUsers`), together with
   the virtual MISO spatial multiplexing gain $\bar{\alpha} = \lceil \alpha / \hat{\eta} \rceil$
   (`virtualMuxGain`), division remainder
   $b = \alpha - \hat{\eta}\lfloor \alpha / \hat{\eta} \rfloor$ (`muxRemainder`), effective
   last-stream elevation count $b_{\mathrm{eff}} = \alpha - \hat{\eta}(\bar{\alpha} - 1)$
   (`lastElevationCount`), and subpacketization parameters $\rho = \hat{\eta}\bar{t} + \alpha$
   (`subpacketsPerPacket`, `totalSubpackets`, `missingSubpacketsPerUser`).
4. **Master Dynamic Network Example (, Figure 2)**:
   verification of Example 1 ($P = 3$, $\bar{t} = 1$, $\alpha = 4$, $\eta = (2, 3, 3)$) for both
   unifying profile lengths $\hat{\eta} = 2$ and $\hat{\eta} = 3$ (`example1Eta`,
   `placementMatrix_three_one`, `cachedPackets_three_one_zero`, `example1_counts_etaHat_two`,
   `example1_counts_etaHat_three`).

## Main declarations

* `Papers.arxiv_2203_12295.cacheRatio`: cache memory ratio $\gamma = \bar{t} / P$.
* `Papers.arxiv_2203_12295.placementEntry`, `Papers.arxiv_2203_12295.placementMatrix`:
  cyclic $P \times P$ binary placement matrix $\mathbf{V}$.
* `Papers.arxiv_2203_12295.cachedPackets`: packet indices cached by users in profile $q$.
* `Papers.arxiv_2203_12295.profileUsers`, `Papers.arxiv_2203_12295.profileLength`:
  users assigned to profile $p$ and profile length $\eta_p$.
* `Papers.arxiv_2203_12295.ccProfileUsers`, `Papers.arxiv_2203_12295.ucProfileUsers`,
  `Papers.arxiv_2203_12295.phantomProfileUsers`, `Papers.arxiv_2203_12295.ccUsers`,
  `Papers.arxiv_2203_12295.ucUsers`, `Papers.arxiv_2203_12295.phantomUsers`:
  per-profile and total user counts for CC delivery, UC delivery, and phantom padding.
* `Papers.arxiv_2203_12295.virtualMuxGain`, `Papers.arxiv_2203_12295.muxRemainder`,
  `Papers.arxiv_2203_12295.lastElevationCount`,
  `Papers.arxiv_2203_12295.subpacketsPerPacket`,
  `Papers.arxiv_2203_12295.totalSubpackets`,
  `Papers.arxiv_2203_12295.missingSubpacketsPerUser`:
  virtual network spatial DoF and elevation subpacketization parameters.
* `Papers.arxiv_2203_12295.fig1ProfileAssign`,
  `Papers.arxiv_2203_12295.example1Eta`: concrete network configurations from Figure 1 and
  Example 1.

## Source correspondence

* Section II (, ,
  `SysModel.tex` lines 1–19): `cacheRatio`, `cacheRatio_pos`, `cacheRatio_lt_one`,
  `mul_cacheRatio`, `sub_mul_cacheRatio`.
* Figure 1 (, `SysModel.tex` lines 12–17): `fig1ProfileAssign`,
  `profileLength_fig1ProfileAssign`.
* Section II.B (`SysModel.tex` lines 35–60): `placementEntry`, `placementMatrix`,
  `placementEntry_zero_row`, `placementEntry_shift`, `cachedPackets`, `sum_row_placementMatrix`,
  `sum_col_placementMatrix`, `card_cachedPackets`, `card_cachedPackets_div_eq_cacheRatio`,
  `profileUsers`, `profileLength`, `sum_profileLength`.
* Section II.C (`SysModel.tex` lines 63–140 & `DoFAnalysis.tex` line 6): `ccProfileUsers`,
  `ucProfileUsers`, `phantomProfileUsers`, `ccUsers`, `ucUsers`, `phantomUsers`,
  `ccUsers_add_ucUsers`, `ccUsers_add_phantomUsers`, `ucUsers_eq_zero_iff`,
  `phantomUsers_eq_zero_iff`, `virtualMuxGain`, `virtualMuxGain_eq_natCeil`, `muxRemainder`,
  `muxRemainder_eq_mod`, `lastElevationCount`, `subpacketsPerPacket`, `totalSubpackets`,
  `missingSubpacketsPerUser`, `etaHat_mul_pred_virtualMuxGain_add_lastElevationCount`,
  `etaHat_mul_add_lastElevationCount_eq_subpacketsPerPacket`.
* Example 1 & Figure 2 (, ,
  , , `SysModel.tex` lines 174–266): `example1Eta`,
  `placementMatrix_three_one`, `cachedPackets_three_one_zero`, `sum_example1Eta`,
  `virtualMuxGain_example1_two`, `virtualMuxGain_example1_three`, `example1_counts_etaHat_two`,
  `example1_counts_etaHat_three`.

## Formalization Notes

* In `SysModel.tex` line 82, during elevation each virtual user is replaced by either $\hat{\eta}$
  users (when $b = \alpha - \hat{\eta}\lfloor \alpha / \hat{\eta} \rfloor = 0$, i.e.,
  $\hat{\eta} \mid \alpha$) or $b$ users (when $b \neq 0$, i.e., $\hat{\eta} \nmid \alpha$). We
  formalize both $b$ (`muxRemainder`) and the unified last-stream count
  $b_{\mathrm{eff}} = \alpha - \hat{\eta}(\bar{\alpha} - 1)$ (`lastElevationCount`), proving that
  $b_{\mathrm{eff}} = b$ when $\hat{\eta} \nmid \alpha$
  (`lastElevationCount_eq_muxRemainder_of_not_dvd`), $b_{\mathrm{eff}} = \hat{\eta}$ when
  $\hat{\eta} \mid \alpha$ (`lastElevationCount_eq_etaHat_of_dvd`), and
  $\hat{\eta}(\bar{t} + \bar{\alpha} - 1) + b_{\mathrm{eff}} = \hat{\eta}\bar{t} + \alpha = \rho$
  unconditionally for all $\alpha, \hat{\eta} > 0$
  (`etaHat_mul_add_lastElevationCount_eq_subpacketsPerPacket`).
-/

@[expose] public section

namespace Papers.arxiv_2203_12295

/-! ### Cache Ratio and Cyclic Binary Placement Matrix (`SysModel.tex` §II.A–B) -/

/-- Cache memory fraction $\gamma = \bar{t} / P$ stored at each user (`SysModel.tex` §II.A). -/
noncomputable def cacheRatio (P tBar : ℕ) : ℝ :=
  (tBar : ℝ) / (P : ℝ)

theorem cacheRatio_def (P tBar : ℕ) :
    cacheRatio P tBar = (tBar : ℝ) / (P : ℝ) := rfl

/-- The cache ratio $\gamma = \bar{t} / P$ is strictly positive when $0 < P$ and $0 < \bar{t}$
(`SysModel.tex` §II.A). -/
theorem cacheRatio_pos {P tBar : ℕ} (hP : 0 < P) (ht : 0 < tBar) :
    0 < cacheRatio P tBar :=
  div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hP)

/-- The cache ratio $\gamma = \bar{t} / P$ is strictly less than $1$ when $0 < P$ and
$\bar{t} < P$ (`SysModel.tex` §II.A). -/
theorem cacheRatio_lt_one {P tBar : ℕ} (hP : 0 < P) (ht : tBar < P) :
    cacheRatio P tBar < 1 :=
  (div_lt_one (Nat.cast_pos.mpr hP)).mpr (Nat.cast_lt.mpr ht)

/-- Multiplying the number of profiles $P > 0$ by the cache ratio $\gamma = \bar{t} / P$ recovers
the integer coded caching gain $\bar{t} = P \gamma$ (`SysModel.tex` §II.B–C). -/
theorem mul_cacheRatio {P : ℕ} (hP : 0 < P) (tBar : ℕ) :
    (P : ℝ) * cacheRatio P tBar = (tBar : ℝ) :=
  mul_div_cancel₀ (tBar : ℝ) (Nat.cast_ne_zero.mpr hP.ne')

/-- For $\bar{t} \le P$ with $0 < P$, the uncached packet count per file satisfies
$P - P \gamma = P - \bar{t}$ (`SysModel.tex` §II.C.2, `DoFAnalysis.tex` eq. ).
-/
theorem sub_mul_cacheRatio {P tBar : ℕ} (hP : 0 < P) (ht : tBar ≤ P) :
    (P : ℝ) - (P : ℝ) * cacheRatio P tBar = ((P - tBar : ℕ) : ℝ) := by
  rw [mul_cacheRatio hP, Nat.cast_sub ht]

/-- Binary entry $\mathbf{V}[p, q] \in \{0, 1\}$ of the $P \times P$ cyclic content placement
matrix (`SysModel.tex` §II.B): row $0$ has ones in the first $\bar{t}$ columns, and row $p$ is
obtained by circularly shifting row $0$ right by $p$ positions. -/
def placementEntry (P tBar : ℕ) (p q : Fin P) : ℕ :=
  if (q.val + P - p.val) % P < tBar then 1 else 0

theorem placementEntry_def (P tBar : ℕ) (p q : Fin P) :
    placementEntry P tBar p q = if (q.val + P - p.val) % P < tBar then 1 else 0 := rfl

/-- The $P \times P$ cyclic binary content placement matrix $\mathbf{V}$ (`SysModel.tex` §II.B). -/
def placementMatrix (P tBar : ℕ) : Matrix (Fin P) (Fin P) ℕ :=
  Matrix.of (placementEntry P tBar)

theorem placementMatrix_def (P tBar : ℕ) :
    placementMatrix P tBar = Matrix.of (placementEntry P tBar) := rfl

@[simp, grind =]
theorem placementMatrix_apply (P tBar : ℕ) (p q : Fin P) :
    placementMatrix P tBar p q = placementEntry P tBar p q := rfl

@[simp, grind =]
theorem placementEntry_eq_one_iff (P tBar : ℕ) (p q : Fin P) :
    placementEntry P tBar p q = 1 ↔ (q.val + P - p.val) % P < tBar := by
  simp [placementEntry]

@[simp, grind =]
theorem placementEntry_eq_zero_iff (P tBar : ℕ) (p q : Fin P) :
    placementEntry P tBar p q = 0 ↔ tBar ≤ (q.val + P - p.val) % P := by
  simp [placementEntry]

/-- Every entry of the binary placement matrix is at most $1$ (`SysModel.tex` §II.B). -/
theorem placementEntry_le_one (P tBar : ℕ) (p q : Fin P) :
    placementEntry P tBar p q ≤ 1 := by
  unfold placementEntry
  split_ifs <;> omega

/-- Every entry of the binary placement matrix belongs to $\{0, 1\}$ (`SysModel.tex` §II.B). -/
theorem placementEntry_eq_zero_or_one (P tBar : ℕ) (p q : Fin P) :
    placementEntry P tBar p q = 0 ∨ placementEntry P tBar p q = 1 := by
  unfold placementEntry
  split_ifs <;> omega

/-- In the first row ($p = 0$) of the placement matrix $\mathbf{V}$, the first $\bar{t}$ entries
are $1$ and the remaining entries are $0$ (`SysModel.tex` §II.B, property (a)). -/
theorem placementEntry_zero_row {P : ℕ} (tBar : ℕ) [NeZero P] (q : Fin P) :
    placementEntry P tBar 0 q = if q.val < tBar then 1 else 0 := by
  unfold placementEntry
  have hmod : (q.val + P - (0 : Fin P).val) % P = q.val := by
    rw [Fin.val_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
  rw [hmod]

private lemma shift_sub_mod_eq {P : ℕ} (p q : Fin P) :
    ((q.val + 1) % P + P - (p.val + 1) % P) % P = (q.val + P - p.val) % P := by
  have hp_lt := p.isLt
  have hq_lt := q.isLt
  by_cases hp : p.val + 1 < P
  · rw [Nat.mod_eq_of_lt hp]
    by_cases hq : q.val + 1 < P
    · rw [Nat.mod_eq_of_lt hq]
      have heq : q.val + 1 + P - (p.val + 1) = q.val + P - p.val := by omega
      rw [heq]
    · have hq_eq : q.val + 1 = P := by omega
      rw [hq_eq, Nat.mod_self, Nat.zero_add]
      have heq : q.val + P - p.val = P - (p.val + 1) + P := by omega
      rw [heq, Nat.add_mod_right]
  · have hp_eq : p.val + 1 = P := by omega
    rw [hp_eq, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
    by_cases hq : q.val + 1 < P
    · have heq : q.val + P - p.val = q.val + 1 := by omega
      rw [heq]
    · have hq_eq : q.val + 1 = P := by omega
      have heq : q.val + P - p.val = P := by omega
      rw [hq_eq, heq]

/-- Each row of the placement matrix $\mathbf{V}$ is obtained from the previous row by a right
circular shift (`SysModel.tex` §II.B, property (b)). -/
theorem placementEntry_shift {P : ℕ} (tBar : ℕ) (hP : 0 < P) (p q : Fin P) :
    placementEntry P tBar ⟨(p.val + 1) % P, Nat.mod_lt _ hP⟩
      ⟨(q.val + 1) % P, Nat.mod_lt _ hP⟩ = placementEntry P tBar p q := by
  simp only [placementEntry, shift_sub_mod_eq]

/-- The set of packet indices $p \in [P]$ cached by any user assigned to profile $q \in [P]$,
defined by $\mathbf{V}[p, q] = 1$ (`SysModel.tex` §II.B). -/
def cachedPackets (P tBar : ℕ) (q : Fin P) : Finset (Fin P) :=
  Finset.univ.filter (fun p ↦ placementMatrix P tBar p q = 1)

theorem cachedPackets_def (P tBar : ℕ) (q : Fin P) :
    cachedPackets P tBar q = Finset.univ.filter (fun p ↦ placementMatrix P tBar p q = 1) := rfl

@[simp, grind =]
theorem mem_cachedPackets_iff (P tBar : ℕ) (p q : Fin P) :
    p ∈ cachedPackets P tBar q ↔ (q.val + P - p.val) % P < tBar := by
  simp [cachedPackets]

private lemma rowShiftEquiv_left_inv {P : ℕ} (p r : Fin P) :
    ((r.val + p.val) % P + P - p.val) % P = r.val := by
  have hp := p.isLt
  have hr := r.isLt
  by_cases h : r.val + p.val < P
  · rw [Nat.mod_eq_of_lt h]
    have heq : r.val + p.val + P - p.val = r.val + P := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hlt : r.val + p.val - P < P := by omega
    have hmod : (r.val + p.val) % P = r.val + p.val - P := by
      have heq : r.val + p.val = (r.val + p.val - P) + P := by omega
      calc
        (r.val + p.val) % P = ((r.val + p.val - P) + P) % P := by rw [← heq]
        _ = r.val + p.val - P := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have heq : r.val + p.val - P + P - p.val = r.val := by omega
    rw [heq, Nat.mod_eq_of_lt hr]

private lemma rowShiftEquiv_right_inv {P : ℕ} (p q : Fin P) :
    ((q.val + P - p.val) % P + p.val) % P = q.val := by
  have hp := p.isLt
  have hq := q.isLt
  rw [Nat.mod_add_mod]
  have heq : q.val + P - p.val + p.val = q.val + P := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

private def rowShiftEquiv {P : ℕ} (p : Fin P) : Fin P ≃ Fin P where
  toFun q := ⟨(q.val + P - p.val) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩
  invFun r := ⟨(r.val + p.val) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩
  left_inv q := Fin.ext (rowShiftEquiv_right_inv p q)
  right_inv r := Fin.ext (rowShiftEquiv_left_inv p r)

private lemma colFlipEquiv_involutive {P : ℕ} (q p : Fin P) :
    (q.val + P - (q.val + P - p.val) % P) % P = p.val := by
  have hp := p.isLt
  have hq := q.isLt
  by_cases h : p.val ≤ q.val
  · have hlt : q.val - p.val < P := by omega
    have hmod : (q.val + P - p.val) % P = q.val - p.val := by
      have heq : q.val + P - p.val = (q.val - p.val) + P := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have heq : q.val + P - (q.val - p.val) = p.val + P := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  · have hlt : q.val + P - p.val < P := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : q.val + P - (q.val + P - p.val) = p.val := by omega
    rw [heq, Nat.mod_eq_of_lt hp]

private def colFlipEquiv {P : ℕ} (q : Fin P) : Fin P ≃ Fin P where
  toFun p := ⟨(q.val + P - p.val) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt q.isLt)⟩
  invFun p := ⟨(q.val + P - p.val) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt q.isLt)⟩
  left_inv p := Fin.ext (colFlipEquiv_involutive q p)
  right_inv p := Fin.ext (colFlipEquiv_involutive q p)

private lemma sum_fin_ite_lt {P tBar : ℕ} (ht : tBar ≤ P) :
    ∑ r : Fin P, (if r.val < tBar then (1 : ℕ) else 0) = tBar := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < tBar then (1 : ℕ) else 0) P]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range P).filter (fun i ↦ i < tBar) = Finset.range tBar := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Every row of the $P \times P$ placement matrix $\mathbf{V}$ sums to $\bar{t}$ when
$\bar{t} \le P$ (`SysModel.tex` §II.B). -/
theorem sum_row_placementMatrix {P tBar : ℕ} (ht : tBar ≤ P) (p : Fin P) :
    ∑ q : Fin P, placementMatrix P tBar p q = tBar := by
  have h : (∑ q : Fin P, placementMatrix P tBar p q) =
      ∑ q : Fin P, (if (rowShiftEquiv p q).val < tBar then (1 : ℕ) else 0) := rfl
  rw [h, Equiv.sum_comp (rowShiftEquiv p) (fun r : Fin P ↦ if r.val < tBar then (1 : ℕ) else 0)]
  exact sum_fin_ite_lt ht

/-- Every column of the $P \times P$ placement matrix $\mathbf{V}$ sums to $\bar{t}$ when
$\bar{t} \le P$ (`SysModel.tex` §II.B). -/
theorem sum_col_placementMatrix {P tBar : ℕ} (ht : tBar ≤ P) (q : Fin P) :
    ∑ p : Fin P, placementMatrix P tBar p q = tBar := by
  have h : (∑ p : Fin P, placementMatrix P tBar p q) =
      ∑ p : Fin P, (if (colFlipEquiv q p).val < tBar then (1 : ℕ) else 0) := rfl
  rw [h, Equiv.sum_comp (colFlipEquiv q) (fun r : Fin P ↦ if r.val < tBar then (1 : ℕ) else 0)]
  exact sum_fin_ite_lt ht

/-- Each caching profile $q \in [P]$ caches exactly $\bar{t}$ packets out of $P$ per file when
$\bar{t} \le P$ (`SysModel.tex` §II.B). -/
theorem card_cachedPackets {P tBar : ℕ} (ht : tBar ≤ P) (q : Fin P) :
    (cachedPackets P tBar q).card = tBar := by
  have hcard : (cachedPackets P tBar q).card = ∑ p : Fin P, placementMatrix P tBar p q := by
    rw [cachedPackets, Finset.card_filter]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    simp [placementEntry]
  rw [hcard, sum_col_placementMatrix ht q]

/-- For every profile $q \in [P]$ and $\bar{t} \le P$, the fraction of packets cached per file
equals the cache ratio $\gamma = \bar{t} / P$ (`SysModel.tex` §II.A–B). -/
theorem card_cachedPackets_div_eq_cacheRatio {P tBar : ℕ} (ht : tBar ≤ P) (q : Fin P) :
    ((cachedPackets P tBar q).card : ℝ) / (P : ℝ) = cacheRatio P tBar := by
  rw [card_cachedPackets ht, cacheRatio]

/-! ### User Profile Assignments and Profile Lengths (`SysModel.tex` §II.A–B, Figure 1) -/

/-- The set of users $k \in [K]$ assigned to caching profile $p \in [P]$ (`SysModel.tex` §II.A–B).
-/
def profileUsers {K P : ℕ} (pAssign : Fin K → Fin P) (p : Fin P) : Finset (Fin K) :=
  Finset.univ.filter (fun k ↦ pAssign k = p)

theorem profileUsers_def {K P : ℕ} (pAssign : Fin K → Fin P) (p : Fin P) :
    profileUsers pAssign p = Finset.univ.filter (fun k ↦ pAssign k = p) := rfl

@[simp, grind =]
theorem mem_profileUsers_iff {K P : ℕ} (pAssign : Fin K → Fin P) (p : Fin P) (k : Fin K) :
    k ∈ profileUsers pAssign p ↔ pAssign k = p := by
  simp [profileUsers]

/-- The length $\eta_p$ of profile $p \in [P]$, i.e., the number of users assigned to profile $p$
(`SysModel.tex` §II.B). -/
def profileLength {K P : ℕ} (pAssign : Fin K → Fin P) (p : Fin P) : ℕ :=
  (profileUsers pAssign p).card

theorem profileLength_def {K P : ℕ} (pAssign : Fin K → Fin P) (p : Fin P) :
    profileLength pAssign p = (profileUsers pAssign p).card := rfl

/-- The sum of all profile lengths equals the total number of users $\sum_{p \in [P]} \eta_p = K$
(`SysModel.tex` §II.B). -/
theorem sum_profileLength {K P : ℕ} (pAssign : Fin K → Fin P) :
    ∑ p : Fin P, profileLength pAssign p = K := by
  simpa [profileLength, profileUsers] using
    (Finset.card_eq_sum_card_fiberwise
      (f := pAssign) (s := (Finset.univ : Finset (Fin K))) (t := (Finset.univ : Finset (Fin P)))
      (fun k _ ↦ Finset.mem_univ (pAssign k))).symm

/-- Sample profile assignment $\mathsf{p} : \mathrm{Fin}\ 9 \to \mathrm{Fin}\ 3$ depicted in
Figure 1 (, `SysModel.tex` §II.A), mapping users $1,\dots,9$ (0-indexed
$0,\dots,8$) to profiles $2, 1, 1, 3, 2, 1, 1, 3, 2$ (0-indexed $1, 0, 0, 2, 1, 0, 0, 2, 1$). -/
def fig1ProfileAssign : Fin 9 → Fin 3 :=
  ![1, 0, 0, 2, 1, 0, 0, 2, 1]

theorem fig1ProfileAssign_def :
    fig1ProfileAssign = ![1, 0, 0, 2, 1, 0, 0, 2, 1] := rfl

/-- Profile lengths for the 9-user sample assignment in Figure 1 (,
`SysModel.tex` §II.A): 4 users in profile 1, 3 users in profile 2, and 2 users in profile 3. -/
theorem profileLength_fig1ProfileAssign :
    profileLength fig1ProfileAssign 0 = 4 ∧
      profileLength fig1ProfileAssign 1 = 3 ∧
      profileLength fig1ProfileAssign 2 = 2 := by
  decide

/-! ### Content Delivery User Partition and Virtual Network Parameters (`SysModel.tex` §II.C) -/

/-- Number of users in profile $p$ served during the coded caching (CC) multicast delivery step,
$\min(\hat{\eta}, \eta_p)$ (`SysModel.tex` §II.C.1, `DoFAnalysis.tex` line 6). -/
def ccProfileUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) : ℕ :=
  min ηHat (η p)

theorem ccProfileUsers_def {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    ccProfileUsers η ηHat p = min ηHat (η p) := rfl

@[simp, grind =]
theorem ccProfileUsers_apply {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    ccProfileUsers η ηHat p = min ηHat (η p) := rfl

/-- Number of users in profile $p$ excluded from CC delivery and served during the unicast (UC)
delivery step, $\max(\eta_p - \hat{\eta}, 0)$ (`SysModel.tex` §II.C.1–2, `DoFAnalysis.tex` line 6).
-/
def ucProfileUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) : ℕ :=
  η p - ηHat

theorem ucProfileUsers_def {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    ucProfileUsers η ηHat p = η p - ηHat := rfl

@[simp, grind =]
theorem ucProfileUsers_apply {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    ucProfileUsers η ηHat p = η p - ηHat := rfl

/-- Number of imaginary phantom users added to profile $p$ during CC delivery when
$\hat{\eta} \ge \eta_p$, given by $\max(\hat{\eta} - \eta_p, 0)$ (`SysModel.tex` §II.C.1). -/
def phantomProfileUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) : ℕ :=
  ηHat - η p

theorem phantomProfileUsers_def {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    phantomProfileUsers η ηHat p = ηHat - η p := rfl

@[simp, grind =]
theorem phantomProfileUsers_apply {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    phantomProfileUsers η ηHat p = ηHat - η p := rfl

/-- Total number of real users $K_M = \sum_{p \in [P]} \min(\hat{\eta}, \eta_p)$ served during the
CC delivery step (`SysModel.tex` §II.C.1, `DoFAnalysis.tex` line 6). -/
def ccUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) : ℕ :=
  ∑ p : Fin P, min ηHat (η p)

theorem ccUsers_def {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) :
    ccUsers η ηHat = ∑ p : Fin P, min ηHat (η p) := rfl

/-- Total number of real users $K_U = \sum_{p \in [P]} \max(\eta_p - \hat{\eta}, 0)$ excluded from
CC delivery and served during the UC delivery step (`SysModel.tex` §II.C.1–2, `DoFAnalysis.tex`
line 6). -/
def ucUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) : ℕ :=
  ∑ p : Fin P, (η p - ηHat)

theorem ucUsers_def {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) :
    ucUsers η ηHat = ∑ p : Fin P, (η p - ηHat) := rfl

/-- Total number of phantom users $\sum_{p \in [P]} \max(\hat{\eta} - \eta_p, 0)$ added across all
profiles during the CC delivery step (`SysModel.tex` §II.C.1). -/
def phantomUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) : ℕ :=
  ∑ p : Fin P, (ηHat - η p)

theorem phantomUsers_def {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) :
    phantomUsers η ηHat = ∑ p : Fin P, (ηHat - η p) := rfl

/-- In $\mathbb{Z}$, the number of UC users in profile $p$ equals $\max(\eta_p - \hat{\eta}, 0)$
(`DoFAnalysis.tex` line 6). -/
theorem ucProfileUsers_cast_int {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    ((ucProfileUsers η ηHat p : ℕ) : ℤ) = max ((η p : ℤ) - (ηHat : ℤ)) 0 := by
  simp only [ucProfileUsers_apply]
  omega

/-- For each profile $p$, the CC users and UC users partition the $\eta_p$ real users assigned to
profile $p$ (`SysModel.tex` §II.C.1). -/
theorem ccProfileUsers_add_ucProfileUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    ccProfileUsers η ηHat p + ucProfileUsers η ηHat p = η p := by
  simp only [ccProfileUsers_apply, ucProfileUsers_apply]
  omega

/-- For each profile $p$, the real CC users together with the added phantom users bring the
effective profile length to the unifying parameter $\hat{\eta}$ (`SysModel.tex` §II.C.1). -/
theorem ccProfileUsers_add_phantomProfileUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) (p : Fin P) :
    ccProfileUsers η ηHat p + phantomProfileUsers η ηHat p = ηHat := by
  simp only [ccProfileUsers_apply, phantomProfileUsers_apply]
  omega

/-- Across all profiles, the CC user count $K_M$ and UC user count $K_U$ sum to the total number of
active users $K = \sum_{p \in [P]} \eta_p$ (`SysModel.tex` §II.C, `DoFAnalysis.tex` line 6). -/
theorem ccUsers_add_ucUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) :
    ccUsers η ηHat + ucUsers η ηHat = ∑ p : Fin P, η p := by
  rw [ccUsers_def, ucUsers_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ ↦ ccProfileUsers_add_ucProfileUsers η ηHat p)

/-- Across all $P$ profiles, the real CC users $K_M$ and the phantom users sum to the uniform
elevated network size $P \hat{\eta}$ (`SysModel.tex` §II.C.1). -/
theorem ccUsers_add_phantomUsers {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) :
    ccUsers η ηHat + phantomUsers η ηHat = P * ηHat := by
  rw [ccUsers_def, phantomUsers_def, ← Finset.sum_add_distrib]
  have h : ∀ p ∈ (Finset.univ : Finset (Fin P)), min ηHat (η p) + (ηHat - η p) = ηHat :=
    fun p _ ↦ ccProfileUsers_add_phantomProfileUsers η ηHat p
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- No users are deferred to the UC step ($K_U = 0$) if and only if every profile length satisfies
$\eta_p \le \hat{\eta}$ (`SysModel.tex` §II.C.1, `DoFAnalysis.tex` eq. ). -/
theorem ucUsers_eq_zero_iff {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) :
    ucUsers η ηHat = 0 ↔ ∀ p : Fin P, η p ≤ ηHat := by
  rw [ucUsers_def, Finset.sum_eq_zero_iff]
  simp [Nat.sub_eq_zero_iff_le]

/-- No phantom users are added if and only if every profile length satisfies
$\hat{\eta} \le \eta_p$ (`SysModel.tex` §II.C.1). -/
theorem phantomUsers_eq_zero_iff {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ) :
    phantomUsers η ηHat = 0 ↔ ∀ p : Fin P, ηHat ≤ η p := by
  rw [phantomUsers_def, Finset.sum_eq_zero_iff]
  simp [Nat.sub_eq_zero_iff_le]

/-- When $K_U = 0$, all real users are served in the CC delivery step:
$K_M = \sum_{p \in [P]} \eta_p$ (`SysModel.tex` §II.C.1, `DoFAnalysis.tex`
eq. ). -/
theorem ccUsers_eq_sum_of_ucUsers_eq_zero {P : ℕ} {η : Fin P → ℕ} {ηHat : ℕ}
    (h : ucUsers η ηHat = 0) : ccUsers η ηHat = ∑ p : Fin P, η p := by
  have hsum := ccUsers_add_ucUsers η ηHat
  omega

/-- Spatial multiplexing gain $\bar{\alpha} = \lceil \alpha / \hat{\eta} \rceil$ of the virtual
MISO network (`SysModel.tex` §II.C.1). -/
def virtualMuxGain (α ηHat : ℕ) : ℕ :=
  (α + ηHat - 1) / ηHat

theorem virtualMuxGain_def (α ηHat : ℕ) :
    virtualMuxGain α ηHat = (α + ηHat - 1) / ηHat := rfl

/-- Remainder $b = \alpha - \hat{\eta} \lfloor \alpha / \hat{\eta} \rfloor$ when dividing the
spatial multiplexing gain $\alpha$ by the unifying profile length $\hat{\eta}$
(`SysModel.tex` §II.C.1). -/
def muxRemainder (α ηHat : ℕ) : ℕ :=
  α - ηHat * (α / ηHat)

theorem muxRemainder_def (α ηHat : ℕ) :
    muxRemainder α ηHat = α - ηHat * (α / ηHat) := rfl

/-- Effective number of users $b_{\mathrm{eff}} = \alpha - \hat{\eta}(\bar{\alpha} - 1)$ replacing
the last virtual user in each elevated transmission vector (`SysModel.tex` §II.C.1,
`DoFAnalysis.tex` eq. ): equal to $b$ when $\hat{\eta} \nmid \alpha$ and
to $\hat{\eta}$ when $\hat{\eta} \mid \alpha$. -/
def lastElevationCount (α ηHat : ℕ) : ℕ :=
  α - ηHat * (virtualMuxGain α ηHat - 1)

theorem lastElevationCount_def (α ηHat : ℕ) :
    lastElevationCount α ηHat = α - ηHat * (virtualMuxGain α ηHat - 1) := rfl

/-- Number of subpackets per packet $\rho = \hat{\eta} \bar{t} + \alpha$ required during elevation
(`SysModel.tex` §II.C.1). -/
def subpacketsPerPacket (tBar α ηHat : ℕ) : ℕ :=
  ηHat * tBar + α

theorem subpacketsPerPacket_def (tBar α ηHat : ℕ) :
    subpacketsPerPacket tBar α ηHat = ηHat * tBar + α := rfl

/-- Total subpacketization per file $P \rho = P (\hat{\eta} \bar{t} + \alpha)$ (`SysModel.tex`
§II.C.1–2). -/
def totalSubpackets (P tBar α ηHat : ℕ) : ℕ :=
  P * subpacketsPerPacket tBar α ηHat

theorem totalSubpackets_def (P tBar α ηHat : ℕ) :
    totalSubpackets P tBar α ηHat = P * subpacketsPerPacket tBar α ηHat := rfl

/-- Number of missing (uncached) subpackets per file $(P - \bar{t}) \rho = P \rho (1 - \gamma)$
that a user must receive to decode its requested file (`SysModel.tex` §II.C.2). -/
def missingSubpacketsPerUser (P tBar α ηHat : ℕ) : ℕ :=
  (P - tBar) * subpacketsPerPacket tBar α ηHat

theorem missingSubpacketsPerUser_def (P tBar α ηHat : ℕ) :
    missingSubpacketsPerUser P tBar α ηHat = (P - tBar) * subpacketsPerPacket tBar α ηHat := rfl

/-- For $\hat{\eta} > 0$, the integer formula `(α + ηHat - 1) / ηHat` coincides with the real
ceiling $\lceil \alpha / \hat{\eta} \rceil$ (`SysModel.tex` §II.C.1). -/
theorem virtualMuxGain_eq_natCeil {α ηHat : ℕ} (hη : 0 < ηHat) :
    virtualMuxGain α ηHat = ⌈(α : ℝ) / (ηHat : ℝ)⌉₊ := by
  rw [virtualMuxGain_def]
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp [Nat.div_eq_of_lt (Nat.sub_lt hη Nat.one_pos)]
  · set q := (α + ηHat - 1) / ηHat
    have hq_pos : 0 < q := Nat.div_pos (by omega) hη
    have hmul_le : q * ηHat ≤ α + ηHat - 1 := Nat.div_mul_le_self (α + ηHat - 1) ηHat
    have hlt_mul : α + ηHat - 1 < ηHat * (q + 1) := Nat.lt_mul_div_succ (α + ηHat - 1) hη
    have hlow_nat : (q - 1) * ηHat < α := by
      have hsub : (q - 1) * ηHat = q * ηHat - ηHat := by
        rw [Nat.sub_mul, one_mul]
      omega
    have hhigh_nat : α ≤ q * ηHat := by
      have hadd : ηHat * (q + 1) = q * ηHat + ηHat := by
        rw [Nat.mul_add, mul_one, Nat.mul_comm]
      omega
    have hη_real : (0 : ℝ) < (ηHat : ℝ) := Nat.cast_pos.mpr hη
    symm
    rw [Nat.ceil_eq_iff hq_pos.ne']
    constructor
    · rw [lt_div_iff₀ hη_real]
      exact_mod_cast hlow_nat
    · rw [div_le_iff₀ hη_real]
      exact_mod_cast hhigh_nat

/-- The spatial multiplexing remainder $b = \alpha - \hat{\eta} \lfloor \alpha / \hat{\eta} \rfloor$
equals $\alpha \bmod \hat{\eta}$ (`SysModel.tex` §II.C.1). -/
theorem muxRemainder_eq_mod (α ηHat : ℕ) :
    muxRemainder α ηHat = α % ηHat := by
  rw [muxRemainder_def]
  have h := Nat.div_add_mod α ηHat
  omega

/-- For $\alpha, \hat{\eta} > 0$, decomposing $\alpha$ across the $\bar{\alpha}$ virtual spatial
streams gives $\hat{\eta}(\bar{\alpha} - 1) + b_{\mathrm{eff}} = \alpha$ (`SysModel.tex` §II.C.1,
`DoFAnalysis.tex` eqs. –). -/
theorem etaHat_mul_pred_virtualMuxGain_add_lastElevationCount {α ηHat : ℕ}
    (hα : 0 < α) (hη : 0 < ηHat) :
    ηHat * (virtualMuxGain α ηHat - 1) + lastElevationCount α ηHat = α := by
  rw [lastElevationCount_def, virtualMuxGain_def]
  have hmul : ηHat * ((α + ηHat - 1) / ηHat) ≤ α + ηHat - 1 :=
    Nat.mul_div_le (α + ηHat - 1) ηHat
  have hpos : 1 ≤ (α + ηHat - 1) / ηHat := Nat.div_pos (by omega) hη
  have hsub : ηHat * ((α + ηHat - 1) / ηHat - 1) =
      ηHat * ((α + ηHat - 1) / ηHat) - ηHat := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- In every round of CC delivery, the $\hat{\eta}$ subpackets delivered in each of the first
$\bar{t} + \bar{\alpha} - 1$ virtual positions together with the $b_{\mathrm{eff}}$ subpackets in
the last position sum to $\rho = \hat{\eta} \bar{t} + \alpha$ (`DoFAnalysis.tex`
eqs. –). -/
theorem etaHat_mul_add_lastElevationCount_eq_subpacketsPerPacket (tBar : ℕ) {α ηHat : ℕ}
    (hα : 0 < α) (hη : 0 < ηHat) :
    ηHat * (tBar + virtualMuxGain α ηHat - 1) + lastElevationCount α ηHat =
      subpacketsPerPacket tBar α ηHat := by
  have hpos : 1 ≤ virtualMuxGain α ηHat := by
    rw [virtualMuxGain_def]
    exact Nat.div_pos (by omega) hη
  have hsplit : tBar + virtualMuxGain α ηHat - 1 = tBar + (virtualMuxGain α ηHat - 1) := by omega
  rw [hsplit, Nat.left_distrib, add_assoc,
    etaHat_mul_pred_virtualMuxGain_add_lastElevationCount hα hη, subpacketsPerPacket_def]

/-- When $\hat{\eta} \nmid \alpha$ (so $b \neq 0$), the number of users replacing the last virtual
user is $b_{\mathrm{eff}} = b = \alpha - \hat{\eta} \lfloor \alpha / \hat{\eta} \rfloor$
(`SysModel.tex` §II.C.1). -/
theorem lastElevationCount_eq_muxRemainder_of_not_dvd {α ηHat : ℕ} (h : ¬ ηHat ∣ α) :
    lastElevationCount α ηHat = muxRemainder α ηHat := by
  rcases Nat.eq_zero_or_pos ηHat with rfl | hη
  · simp [lastElevationCount, virtualMuxGain, muxRemainder]
  · have hmod_pos : 0 < α % ηHat := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
    have hmod_lt : α % ηHat < ηHat := Nat.mod_lt α hη
    have hdiv_mod := Nat.div_add_mod α ηHat
    have hrew : α + ηHat - 1 = (α % ηHat - 1) + ηHat * (α / ηHat + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    have hrem_lt : α % ηHat - 1 < ηHat := by omega
    have hdiv : (α + ηHat - 1) / ηHat = α / ηHat + 1 := by
      rw [hrew, Nat.add_mul_div_left _ _ hη, Nat.div_eq_of_lt hrem_lt, zero_add]
    rw [lastElevationCount_def, virtualMuxGain_def, hdiv, Nat.add_sub_cancel, muxRemainder_def]

/-- When $\hat{\eta} \mid \alpha$ with $\alpha > 0$ (so $b = 0$), the last virtual user is replaced
by $\hat{\eta}$ users (`SysModel.tex` §II.C.1). -/
theorem lastElevationCount_eq_etaHat_of_dvd {α ηHat : ℕ} (hα : 0 < α) (h : ηHat ∣ α) :
    lastElevationCount α ηHat = ηHat := by
  rcases h with ⟨k, rfl⟩
  have hη : 0 < ηHat := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hα)
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hα)
  have hrew : ηHat * k + ηHat - 1 = (ηHat - 1) + ηHat * k := by omega
  have hdiv : (ηHat * k + ηHat - 1) / ηHat = k := by
    rw [hrew, Nat.add_mul_div_left _ _ hη, Nat.div_eq_of_lt (Nat.sub_lt hη Nat.one_pos), zero_add]
  rw [lastElevationCount_def, virtualMuxGain_def, hdiv, Nat.mul_sub_left_distrib, mul_one]
  have hle : ηHat ≤ ηHat * k := Nat.le_mul_of_pos_right ηHat hk
  omega

/-! ### Master Dynamic Network Example (, Figure 2) -/

/-- Profile length vector $\eta = (2, 3, 3)$ for the 8-user, 3-profile network in Example 1
(, `SysModel.tex` §II.C.2, Figure 2
), where users $\{1,2\}$, $\{3,4,5\}$, and $\{6,7,8\}$ are
assigned to profiles $1, 2, 3$ respectively. -/
def example1Eta : Fin 3 → ℕ :=
  ![2, 3, 3]

theorem example1Eta_def :
    example1Eta = ![2, 3, 3] := rfl

/-- In Example 1 (, $P = 3$, $\bar{t} = 1$), the cyclic placement
matrix is the $3 \times 3$ identity matrix $\mathbf{V} = I_3$ (`SysModel.tex` §II.C.2). -/
theorem placementMatrix_three_one :
    placementMatrix 3 1 = 1 := by
  decide

/-- In Example 1 (, $P = 3$, $\bar{t} = 1$), users assigned to the
first profile cache packet $0$ (1-indexed $W_1$): $\mathcal{Z}(1) = \{W_1 \mid W \in \mathcal{F}\}$
(`SysModel.tex` §II.C.2). -/
theorem cachedPackets_three_one_zero :
    cachedPackets 3 1 0 = {0} := by
  decide

/-- In Example 1, the total number of active users across the
three profiles is $2 + 3 + 3 = 8$ (`SysModel.tex` §II.C.2). -/
theorem sum_example1Eta :
    ∑ p : Fin 3, example1Eta p = 8 := by
  decide

/-- In Example 1 with $\alpha = 4$ and $\hat{\eta} = 2$, the
virtual spatial multiplexing gain is $\bar{\alpha} = \lceil 4 / 2 \rceil = 2$ (`SysModel.tex`
§II.C.2). -/
theorem virtualMuxGain_example1_two :
    virtualMuxGain 4 2 = 2 := by
  decide

/-- In Example 1 with $\alpha = 4$ and $\hat{\eta} = 3$, the
virtual spatial multiplexing gain is $\bar{\alpha} = \lceil 4 / 3 \rceil = 2$ (`SysModel.tex`
§II.C.2). -/
theorem virtualMuxGain_example1_three :
    virtualMuxGain 4 3 = 2 := by
  decide

/-- In Example 1 with unifying profile length $\hat{\eta} = 2$
(Figure 2(a) ), $K_M = 6$ users are served in CC delivery, $K_U = 2$ users are
excluded for UC delivery, $0$ phantom users are added, and each excluded user requires
$P (\hat{\eta} \bar{t} + \alpha)(1 - \gamma) = 12$ missing subpackets (`SysModel.tex` §II.C.2). -/
theorem example1_counts_etaHat_two :
    ccUsers example1Eta 2 = 6 ∧
      ucUsers example1Eta 2 = 2 ∧
      phantomUsers example1Eta 2 = 0 ∧
      missingSubpacketsPerUser 3 1 4 2 = 12 := by
  decide

/-- In Example 1 with unifying profile length $\hat{\eta} = 3$
(Figure 2(b) ), all $K_M = 8$ real users are served in CC delivery, $K_U = 0$
users are deferred to UC delivery, and $1$ phantom user $\check{1}$ is added to the first profile
(`SysModel.tex` §II.C.2). -/
theorem example1_counts_etaHat_three :
    ccUsers example1Eta 3 = 8 ∧
      ucUsers example1Eta 3 = 0 ∧
      phantomUsers example1Eta 3 = 1 ∧
      phantomProfileUsers example1Eta 3 0 = 1 ∧
      phantomProfileUsers example1Eta 3 1 = 0 ∧
      phantomProfileUsers example1Eta 3 2 = 0 := by
  decide

end Papers.arxiv_2203_12295
