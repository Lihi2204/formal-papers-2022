module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Callison, Dan E. Browne, "Improved
   maximum-likelihood quantum amplitude estimation", arXiv:2209.03321,
   https://arxiv.org/abs/2209.03321. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03321.PrecisionScaling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth Jittering Heuristic (Algorithm 1) and Weighted Schedule Analysis

Formalizes Section 5 (`main.tex:635-734`, `sec:depthjitter`, Algorithm 1 `alg:depthjitter`,
Eqs. `689-719`) of Callison and Browne, *Improved maximum-likelihood quantum amplitude estimation*
(`arXiv:2209.03321`).

## Main definitions

* `Papers.arxiv_2209_03321.natInterval`: ascending integer range `[lo, lo + 1, ..., hi]`.
* `Papers.arxiv_2209_03321.depthSpread`: logarithmic spread `Round(ln(c · d))` (`main.tex:655`).
* `Papers.arxiv_2209_03321.depthJitter`: exact functional implementation of Algorithm 1
  (`alg:depthjitter`, `main.tex:645-675`), returning the ascending jittered schedule `D'` and
  corresponding shot fractions `F^{(shot)}`.
* `Papers.arxiv_2209_03321.weightedScheduleSum1`, `weightedScheduleSum2`: jittered schedule
  sums `S_{D'}^{(1)'}` and `S_{D'}^{(2)'}` (`main.tex:707, 714`, `eq:SD1jitter`, `eq:SD2jitter`).
* `Papers.arxiv_2209_03321.jitteredRequiredShots`, `ceilShotAlloc`, `actualCalls`: ceiling shot
  allocation `⌈F_j^{(shot)} N'_shot⌉` and resulting oracle call count (`main.tex:718-723`).

## Main results

* `Papers.arxiv_2209_03321.depthJitter_spec`: for every strictly ascending schedule `D` of length
  at least `2` and spread coefficient `c ≥ 1`, `depthJitter D c = (D', F)` satisfies:
  (1) `D'.length = F.length`,
  (2) `D'` is strictly ascending (`Pairwise (· < ·)`),
  (3) every `d' ∈ D'` lies in `[0, max(D)]` with `D'.getLast? = D.getLast?`,
  (4) every fraction satisfies `0 < f ≤ 1` and `F.sum = D.length` (shot-fraction conservation),
  (5) if `D.head? = some 0`, then `D'.head? = some 0` and `F.head? = some 1` (`main.tex:680`).
* `Papers.arxiv_2209_03321.depthJitter_exp16` and `depthJitter_exp50`: exact verification of the
  paper's worked schedules at `d = 16` and `d = 50` with `c = 2` (`main.tex:689-699`).
* `Papers.arxiv_2209_03321.symmetricBlock_weighted_mean_linear`,
  `symmetricBlock_weighted_mean_sq`, and `topBlock_weighted_mean_linear`: exact moment formulas
  explaining why logarithmic jittering preserves the asymptotic scaling (`main.tex:684, 721-723`).
* `Papers.arxiv_2209_03321.ceilShotAlloc_fisherInfo_ge` and
  `tendsto_jittered_actualCalls_ratio`: the ceiling shot allocation achieves at least the target
  Fisher information for every `a ∈ (0, 1)`, and as `ε → 0⁺` the call ratio `N'_calls / N_calls`
  converges to the exact ideal schedule ratio (`main.tex:719-723`).
-/

public section

namespace Papers.arxiv_2209_03321

open Filter Topology Real Finset

/-! ### Algorithm 1: Depth Jittering (`alg:depthjitter`, `main.tex:645-675`) -/

/-- Ascending list `[lo, lo + 1, ..., hi]` for `lo ≤ hi`. -/
def natInterval (lo hi : ℕ) : List ℕ :=
  (List.range (hi - lo + 1)).map (lo + ·)

/-- Logarithmic depth spread `Round(ln(c · d))` (`main.tex:655`). -/
noncomputable def depthSpread (c : ℝ) (d : ℕ) : ℤ :=
  round (Real.log (c * (d : ℝ)))

/-- Uniform shot-fraction block of length `len`, each entry equal to `1 / len`. -/
noncomputable def uniformFractions (len : ℕ) : List ℝ :=
  List.replicate len ((1 : ℝ) / (len : ℝ))

/-- Backwards pass of Algorithm 1 (`main.tex:652-672`) over the reversed schedule `rev = D.reverse`,
prepending ascending blocks onto `(accD, accF)` so `accD.head?` always equals `min(D')`. -/
noncomputable def depthJitterAux (c : ℝ) : List ℕ → List ℕ → List ℝ → List ℕ × List ℝ
  | [], accD, accF => (accD, accF)
  | [d], accD, accF =>
    match accD with
    | [] => ([d], [1])
    | m :: _ =>
      if d = 0 then
        (d :: accD, 1 :: accF)
      else
        let s : ℤ := depthSpread c d
        let lo : ℤ := max 0 ((d : ℤ) - s)
        let hi : ℤ := (d : ℤ) + s
        if hi < (m : ℤ) - 1 then
          let block := natInterval lo.toNat hi.toNat
          (block ++ accD, uniformFractions block.length ++ accF)
        else
          (d :: accD, 1 :: accF)
  | d :: prev :: rest, accD, accF =>
    let s : ℤ := depthSpread c d
    match accD with
    | [] =>
      let lo : ℤ := (d : ℤ) - s
      let hi : ℤ := (d : ℤ)
      if lo > (prev : ℤ) + 1 then
        let block := natInterval lo.toNat hi.toNat
        depthJitterAux c (prev :: rest) block (uniformFractions block.length)
      else
        depthJitterAux c (prev :: rest) [d] [1]
    | m :: _ =>
      let lo : ℤ := (d : ℤ) - s
      let hi : ℤ := (d : ℤ) + s
      if lo > (prev : ℤ) + 1 ∧ hi < (m : ℤ) - 1 then
        let block := natInterval lo.toNat hi.toNat
        depthJitterAux c (prev :: rest) (block ++ accD) (uniformFractions block.length ++ accF)
      else
        depthJitterAux c (prev :: rest) (d :: accD) (1 :: accF)

/-- **Algorithm 1: Depth Jittering** (`main.tex:645-675`, `alg:depthjitter`): given an ascending
Grover-depth schedule `D` (length `≥ 2`) and logarithmic spread coefficient `c`, produces the
ascending jittered schedule `D'` and corresponding shot fractions `F^{(shot)}`. -/
noncomputable def depthJitter (D : List ℕ) (c : ℝ) : List ℕ × List ℝ :=
  depthJitterAux c D.reverse [] []

/-! ### Helper lemmas for `natInterval`, `uniformFractions`, and `depthSpread` -/

private theorem natInterval_length (lo hi : ℕ) : (natInterval lo hi).length = hi - lo + 1 := by
  simp [natInterval]

private theorem natInterval_ne_nil (lo hi : ℕ) : natInterval lo hi ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [natInterval] at this

private theorem natInterval_head? (lo hi : ℕ) : (natInterval lo hi).head? = some lo := by
  unfold natInterval
  rw [show hi - lo + 1 = (hi - lo) + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.head?_cons, add_zero]

private theorem natInterval_getLast? {lo hi : ℕ} (h : lo ≤ hi) :
    (natInterval lo hi).getLast? = some hi := by
  unfold natInterval
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _
    (List.cons_ne_nil _ _)]
  simp only [List.getLast?_singleton, Option.some.injEq]
  omega

private theorem mem_natInterval {lo hi x : ℕ} (h : lo ≤ hi) :
    x ∈ natInterval lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold natInterval
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - lo, by omega, by omega⟩

private theorem natInterval_pairwise_lt (lo hi : ℕ) : (natInterval lo hi).Pairwise (· < ·) := by
  unfold natInterval
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

private theorem uniformFractions_length (len : ℕ) : (uniformFractions len).length = len := by
  simp [uniformFractions]

private theorem uniformFractions_sum {len : ℕ} (hlen : 0 < len) :
    (uniformFractions len).sum = 1 := by
  unfold uniformFractions
  rw [List.sum_replicate, nsmul_eq_mul]
  have hne : (len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen.ne'
  field_simp [hne]

private theorem uniformFractions_mem {len : ℕ} (hlen : 0 < len) {f : ℝ}
    (hf : f ∈ uniformFractions len) : 0 < f ∧ f ≤ 1 := by
  unfold uniformFractions at hf
  rw [List.mem_replicate] at hf
  rw [hf.2]
  have h1 : (1 : ℝ) ≤ (len : ℝ) := by exact_mod_cast hlen
  exact ⟨by positivity, div_le_one_of_le₀ h1 (by positivity)⟩

private theorem depthSpread_nonneg {c : ℝ} (hc : 1 ≤ c) {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ depthSpread c d := by
  unfold depthSpread
  have hprod : 1 ≤ c * (d : ℝ) := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hlog : 0 ≤ Real.log (c * (d : ℝ)) := Real.log_nonneg hprod
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

/-! ### Structural correctness of Algorithm 1 (`main.tex:645-685`) -/

private theorem depthJitterAux_spec {c : ℝ} (hc : 1 ≤ c) :
    ∀ (rev accD : List ℕ) (accF : List ℝ),
      rev ≠ [] →
      rev.Pairwise (· > ·) →
      accD.length = accF.length →
      accD.Pairwise (· < ·) →
      (∀ f ∈ accF, 0 < f ∧ f ≤ 1) →
      (∀ m, accD.head? = some m → ∀ d ∈ rev, d < m) →
      (accD = [] → 2 ≤ rev.length) →
      let res := depthJitterAux c rev accD accF
      res.1.length = res.2.length ∧
      res.1.Pairwise (· < ·) ∧
      (∀ f ∈ res.2, 0 < f ∧ f ≤ 1) ∧
      res.2.sum = accF.sum + (rev.length : ℝ) ∧
      res.1.getLast? = (if accD = [] then rev.head? else accD.getLast?) ∧
      (∀ x ∈ res.1, ∀ M, (if accD = [] then rev.head? else accD.getLast?) = some M → x ≤ M) ∧
      (rev.getLast? = some 0 → res.1.head? = some 0 ∧ res.2.head? = some 1) := by
  intro rev
  induction rev with
  | nil =>
    intro _ _ hne; exact absurd rfl hne
  | cons d tl ih =>
    intro accD accF _ hrev_pw hlen hacc_pw haccF hlt_head hlen2
    cases tl with
    | nil =>
      -- Base case: `rev = [d]`, so `accD` must be nonempty (`m :: accTl`).
      cases accD with
      | nil =>
        have := hlen2 rfl
        simp at this
      | cons m accTl =>
        have hdm : d < m := hlt_head m rfl d (by simp)
        have hacc_ne : m :: accTl ≠ [] := List.cons_ne_nil _ _
        have hacc_mem_le : ∀ x ∈ m :: accTl, ∀ M, (m :: accTl).getLast? = some M → x ≤ M := by
          intro x hx M hM
          have hmem_last : ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ y ∈ L, ∀ N,
              L.getLast? = some N → y ≤ N := by
            intro L hL
            induction L with
            | nil => intro y hy; simp at hy
            | cons a l ihl =>
              intro y hy N hN
              cases l with
              | nil =>
                simp only [List.mem_singleton] at hy
                simp only [List.getLast?_singleton, Option.some.injEq] at hN
                omega
              | cons b l' =>
                rw [List.pairwise_cons] at hL
                rw [List.getLast?_cons_cons] at hN
                rcases List.mem_cons.mp hy with hya | hyl
                · rw [hya]
                  have hbl : b ≤ N := ihl hL.2 b (by simp) N hN
                  have hab : a < b := hL.1 b (by simp)
                  omega
                · exact ihl hL.2 y hyl N hN
          exact hmem_last (m :: accTl) hacc_pw x hx M hM
        have hm_le_last : ∀ M, (m :: accTl).getLast? = some M → m ≤ M :=
          fun M hM => hacc_mem_le m (by simp) M hM
        dsimp only [depthJitterAux]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_cons, hlen]
          · rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hacc_pw⟩
            rcases List.mem_cons.mp hy with rfl | hytl
            · exact hdm
            · exact lt_trans hdm ((List.pairwise_cons.mp hacc_pw).1 y hytl)
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hft
            · exact ⟨by norm_num, le_rfl⟩
            · exact haccF f hft
          · simp only [List.sum_cons, List.length_singleton, Nat.cast_one]
            ring
          · simp only [hacc_ne, ↓reduceIte, List.getLast?_cons_cons]
          · intro x hx M hM
            simp only [hacc_ne, ↓reduceIte] at hM
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact Nat.zero_le M
            · exact hacc_mem_le x hxt M hM
          · intro _
            exact ⟨rfl, rfl⟩
        · simp only [hd0, ↓reduceIte]
          set s : ℤ := depthSpread c d
          set lo : ℤ := max 0 ((d : ℤ) - s)
          set hi : ℤ := (d : ℤ) + s
          have hs0 : 0 ≤ s := depthSpread_nonneg hc (by omega)
          have hlo0 : 0 ≤ lo := le_max_left _ _
          have hlo_le_hi : lo.toNat ≤ hi.toNat := by omega
          by_cases hcond : hi < (m : ℤ) - 1
          · simp only [hcond, ↓reduceIte]
            set block := natInterval lo.toNat hi.toNat
            have hblen : 0 < block.length := by rw [natInterval_length]; omega
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [uniformFractions_length, hlen]
            · rw [List.pairwise_append]
              refine ⟨natInterval_pairwise_lt _ _, hacc_pw, fun x hx y hy => ?_⟩
              have hx_le : x ≤ hi.toNat := ((mem_natInterval hlo_le_hi).mp hx).2
              have hhi_lt_m : hi.toNat < m := by omega
              rcases List.mem_cons.mp hy with rfl | hytl
              · omega
              · have hmy : m < y := (List.pairwise_cons.mp hacc_pw).1 y hytl
                omega
            · intro f hf
              rcases List.mem_append.mp hf with hf1 | hf2
              · exact uniformFractions_mem hblen hf1
              · exact haccF f hf2
            · rw [List.sum_append, uniformFractions_sum hblen]
              simp only [List.length_singleton, Nat.cast_one]
              ring
            · simp only [hacc_ne, ↓reduceIte, List.getLast?_append_of_ne_nil _ hacc_ne]
            · intro x hx M hM
              simp only [hacc_ne, ↓reduceIte] at hM
              rcases List.mem_append.mp hx with hx1 | hx2
              · have hx_le : x ≤ hi.toNat := ((mem_natInterval hlo_le_hi).mp hx1).2
                have hmM : m ≤ M := hm_le_last M hM
                omega
              · exact hacc_mem_le x hx2 M hM
            · intro hzero
              simp only [List.getLast?_singleton, Option.some.injEq] at hzero
              exact absurd hzero hd0
          · simp only [hcond, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_cons, hlen]
            · rw [List.pairwise_cons]
              refine ⟨fun y hy => ?_, hacc_pw⟩
              rcases List.mem_cons.mp hy with rfl | hytl
              · exact hdm
              · exact lt_trans hdm ((List.pairwise_cons.mp hacc_pw).1 y hytl)
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hft
              · exact ⟨by norm_num, le_rfl⟩
              · exact haccF f hft
            · simp only [List.sum_cons, List.length_singleton, Nat.cast_one]
              ring
            · simp only [hacc_ne, ↓reduceIte, List.getLast?_cons_cons]
            · intro x hx M hM
              simp only [hacc_ne, ↓reduceIte] at hM
              rcases List.mem_cons.mp hx with rfl | hxt
              · have hmM : m ≤ M := hm_le_last M hM
                omega
              · exact hacc_mem_le x hxt M hM
            · intro hzero
              simp only [List.getLast?_singleton, Option.some.injEq] at hzero
              exact absurd hzero hd0
    | cons prev rest =>
      -- Recursive step: `rev = d :: prev :: rest` with `d > prev`.
      have hpw_cons := List.pairwise_cons.mp hrev_pw
      have hd_gt_prev : prev < d := hpw_cons.1 prev (by simp)
      have hd_pos : 1 ≤ d := by omega
      set s : ℤ := depthSpread c d
      have hs0 : 0 ≤ s := depthSpread_nonneg hc hd_pos
      have htl_ne : prev :: rest ≠ [] := List.cons_ne_nil _ _
      have htl_pw : (prev :: rest).Pairwise (· > ·) := hpw_cons.2
      have htl_gt_all : ∀ y ∈ prev :: rest, y ≤ prev := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact le_rfl
        · exact ((List.pairwise_cons.mp htl_pw).1 y hyr).le
      have hlast_eq : (d :: prev :: rest).getLast? = (prev :: rest).getLast? := by
        rw [List.getLast?_cons_cons]
      cases accD with
      | nil =>
        -- Top element `d = max(D)`: `accD = []`, `accF = []`.
        have haccF_nil : accF = [] := List.eq_nil_of_length_eq_zero hlen.symm
        subst haccF_nil
        dsimp only [depthJitterAux]
        set lo : ℤ := (d : ℤ) - s
        set hi : ℤ := (d : ℤ)
        by_cases hcond : lo > (prev : ℤ) + 1
        · -- Top element jittered over `[lo, d]`.
          simp only [hcond, ↓reduceIte]
          set block := natInterval lo.toNat hi.toNat
          have hlo_le_hi : lo.toNat ≤ hi.toNat := by omega
          have hblen : 0 < block.length := by rw [natInterval_length]; omega
          have hbl_ne : block ≠ [] := natInterval_ne_nil _ _
          have hrec := ih block (uniformFractions block.length) htl_ne htl_pw
            (uniformFractions_length _).symm (natInterval_pairwise_lt _ _)
            (fun f hf => uniformFractions_mem hblen hf)
            (fun m hm y hy => by
              rw [natInterval_head?] at hm
              have hmlo : m = lo.toNat := Option.some.inj hm.symm
              have hyp : y ≤ prev := htl_gt_all y hy
              omega)
            (fun h => absurd h hbl_ne)
          have hlast_bl : block.getLast? = some d := by
            dsimp only [block]
            exact natInterval_getLast? hlo_le_hi
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hrec.2.2.2.1, uniformFractions_sum hblen]
            simp only [List.sum_nil, List.length_cons, Nat.cast_add, Nat.cast_one]
            ring
          · rw [hrec.2.2.2.2.1]
            simp [hbl_ne, hlast_bl]
          · intro x hx M hM
            simp only [List.head?_cons] at hM
            have hM' : (if block = [] then (prev :: rest).head? else block.getLast?) = some M := by
              simpa [hbl_ne, hlast_bl] using hM
            exact hrec.2.2.2.2.2.1 x hx M hM'
          · intro hzero
            rw [hlast_eq] at hzero
            exact hrec.2.2.2.2.2.2 hzero
        · -- Top element unjittered: `[d]`.
          simp only [hcond, ↓reduceIte]
          have hrec := ih [d] [1] htl_ne htl_pw rfl (List.pairwise_singleton _ _)
            (fun f hf => by
              simp only [List.mem_singleton] at hf; subst hf; exact ⟨by norm_num, le_rfl⟩)
            (fun m hm y hy => by
              simp only [List.head?_cons, Option.some.injEq] at hm; subst hm
              exact lt_of_le_of_lt (htl_gt_all y hy) hd_gt_prev)
            (fun h => absurd h (List.cons_ne_nil _ _))
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hrec.2.2.2.1]
            simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, Nat.cast_add,
              Nat.cast_one]
            ring
          · rw [hrec.2.2.2.2.1]
            simp
          · intro x hx M hM
            simp only [List.head?_cons] at hM
            exact hrec.2.2.2.2.2.1 x hx M (by simpa using hM)
          · intro hzero
            rw [hlast_eq] at hzero
            exact hrec.2.2.2.2.2.2 hzero
      | cons m accTl =>
        -- Interior element `min(D) < d < max(D)`: `accD = m :: accTl`.
        have hdm : d < m := hlt_head m rfl d (by simp)
        have hacc_ne : m :: accTl ≠ [] := List.cons_ne_nil _ _
        dsimp only [depthJitterAux]
        set lo : ℤ := (d : ℤ) - s
        set hi : ℤ := (d : ℤ) + s
        by_cases hcond : lo > (prev : ℤ) + 1 ∧ hi < (m : ℤ) - 1
        · -- Interior element jittered over `[lo, hi]`.
          simp only [hcond, and_self, ↓reduceIte]
          set block := natInterval lo.toNat hi.toNat
          have hlo_le_hi : lo.toNat ≤ hi.toNat := by omega
          have hblen : 0 < block.length := by rw [natInterval_length]; omega
          have hbl_ne : block ≠ [] := natInterval_ne_nil _ _
          have happ_ne : block ++ m :: accTl ≠ [] := List.append_ne_nil_of_right_ne_nil _ hacc_ne
          have happ_pw : (block ++ m :: accTl).Pairwise (· < ·) := by
            rw [List.pairwise_append]
            refine ⟨natInterval_pairwise_lt _ _, hacc_pw, fun x hx y hy => ?_⟩
            have hx_le : x ≤ hi.toNat := ((mem_natInterval hlo_le_hi).mp hx).2
            have hcond2 : hi < (m : ℤ) - 1 := hcond.2
            have hhi_lt_m : hi.toNat < m := by omega
            rcases List.mem_cons.mp hy with rfl | hytl
            · omega
            · exact lt_trans (by omega) ((List.pairwise_cons.mp hacc_pw).1 y hytl)
          have hrec := ih (block ++ m :: accTl) (uniformFractions block.length ++ accF)
            htl_ne htl_pw (by simp [uniformFractions_length, hlen]) happ_pw
            (fun f hf => by
              rcases List.mem_append.mp hf with hf1 | hf2
              · exact uniformFractions_mem hblen hf1
              · exact haccF f hf2)
            (fun m' hm' y hy => by
              rw [List.head?_append_of_ne_nil _ hbl_ne, natInterval_head?] at hm'
              have hmlo : m' = lo.toNat := Option.some.inj hm'.symm
              have hyp : y ≤ prev := htl_gt_all y hy
              have hcond1 : lo > (prev : ℤ) + 1 := hcond.1
              omega)
            (fun h => absurd h happ_ne)
          have hlast_app : (block ++ m :: accTl).getLast? = (m :: accTl).getLast? :=
            List.getLast?_append_of_ne_nil _ hacc_ne
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hrec.2.2.2.1, List.sum_append, uniformFractions_sum hblen]
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            ring
          · rw [hrec.2.2.2.2.1]
            simp [happ_ne, hacc_ne, hlast_app]
          · intro x hx M hM
            simp only [hacc_ne, ↓reduceIte] at hM
            have hM' : (if block ++ m :: accTl = [] then (prev :: rest).head?
                else (block ++ m :: accTl).getLast?) = some M := by
              simpa [happ_ne, hlast_app] using hM
            exact hrec.2.2.2.2.2.1 x hx M hM'
          · intro hzero
            rw [hlast_eq] at hzero
            exact hrec.2.2.2.2.2.2 hzero
        · -- Interior element unjittered: `d :: m :: accTl`.
          simp only [hcond, ↓reduceIte]
          have hcons_ne : d :: m :: accTl ≠ [] := List.cons_ne_nil _ _
          have hcons_pw : (d :: m :: accTl).Pairwise (· < ·) := by
            rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hacc_pw⟩
            rcases List.mem_cons.mp hy with rfl | hytl
            · exact hdm
            · exact lt_trans hdm ((List.pairwise_cons.mp hacc_pw).1 y hytl)
          have hrec := ih (d :: m :: accTl) (1 :: accF) htl_ne htl_pw
            (by simp [hlen]) hcons_pw
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hft
              · exact ⟨by norm_num, le_rfl⟩
              · exact haccF f hft)
            (fun m' hm' y hy => by
              simp only [List.head?_cons, Option.some.injEq] at hm'; subst hm'
              exact lt_of_le_of_lt (htl_gt_all y hy) hd_gt_prev)
            (fun h => absurd h hcons_ne)
          have hlast_cons : (d :: m :: accTl).getLast? = (m :: accTl).getLast? :=
            List.getLast?_cons_cons
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hrec.2.2.2.1, List.sum_cons]
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            ring
          · rw [hrec.2.2.2.2.1]
            simp [hcons_ne, hacc_ne, hlast_cons]
          · intro x hx M hM
            simp only [hacc_ne, ↓reduceIte] at hM
            have hM' : (if d :: m :: accTl = [] then (prev :: rest).head?
                else (d :: m :: accTl).getLast?) = some M := by
              simpa [hcons_ne, hlast_cons] using hM
            exact hrec.2.2.2.2.2.1 x hx M hM'
          · intro hzero
            rw [hlast_eq] at hzero
            exact hrec.2.2.2.2.2.2 hzero

/-- **Full structural correctness of Algorithm 1 (Depth Jittering)** (`main.tex:645-685`):
for every strictly ascending schedule `D` with `2 ≤ D.length` and spread coefficient `c ≥ 1`,
`(D', F) = depthJitter D c` satisfies:
1. `D'.length = F.length`;
2. `D'` is strictly ascending (`D'.Pairwise (· < ·)`, hence no overlapping spreads);
3. every shot fraction satisfies `0 < f ≤ 1` and `F.sum = D.length` (shot-fraction conservation);
4. the maximum depth is preserved (`D'.getLast? = D.getLast?`) and every `d' ∈ D'` satisfies
   `d' ≤ max(D)`;
5. depth `0` is never jittered (`D.head? = some 0 → D'.head? = some 0 ∧ F.head? = some 1`). -/
theorem depthJitter_spec {D : List ℕ} {c : ℝ} (hc : 1 ≤ c)
    (hlen : 2 ≤ D.length) (hsort : D.Pairwise (· < ·)) :
    let res := depthJitter D c
    res.1.length = res.2.length ∧
    res.1.Pairwise (· < ·) ∧
    (∀ f ∈ res.2, 0 < f ∧ f ≤ 1) ∧
    res.2.sum = (D.length : ℝ) ∧
    res.1.getLast? = D.getLast? ∧
    (∀ x ∈ res.1, ∀ M, D.getLast? = some M → x ≤ M) ∧
    (D.head? = some 0 → res.1.head? = some 0 ∧ res.2.head? = some 1) := by
  have hrev_ne : D.reverse ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_reverse, List.length_nil] at this
    omega
  have hrev_pw : D.reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact hsort
  have haux := depthJitterAux_spec hc D.reverse [] [] hrev_ne hrev_pw rfl List.Pairwise.nil
    (fun f hf => by simp at hf) (fun m hm => by simp at hm) (fun _ => by simp; omega)
  have hhead_rev : D.reverse.head? = D.getLast? := List.head?_reverse
  have hlast_rev : D.reverse.getLast? = D.head? := List.getLast?_reverse
  refine ⟨haux.1, haux.2.1, haux.2.2.1, ?_, ?_, ?_, ?_⟩
  · simpa [depthJitter] using haux.2.2.2.1
  · simpa [depthJitter, hhead_rev] using haux.2.2.2.2.1
  · intro x hx M hM
    exact haux.2.2.2.2.2.1 x hx M (by simpa [hhead_rev] using hM)
  · intro hzero
    exact haux.2.2.2.2.2.2 (by simpa [hlast_rev] using hzero)

/-! ### Exact verification of the paper's worked examples (`main.tex:686-699`) -/

private theorem round_log_eq_of_exp_bounds {x : ℝ} {k : ℕ}
    (hx : 0 < x)
    (hlo : ((272 : ℝ) / 100) ^ (2 * k - 1) < x ^ 2)
    (hhi : x ^ 2 < ((271 : ℝ) / 100) ^ (2 * k + 1)) (hk : 1 ≤ k) :
    round (Real.log x) = (k : ℤ) := by
  have he_lo : (271 : ℝ) / 100 < rexp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : rexp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  have h1 : rexp ((2 * k - 1 : ℕ) : ℝ) < x ^ 2 := by
    calc rexp ((2 * k - 1 : ℕ) : ℝ)
        = (rexp 1) ^ (2 * k - 1) := by rw [← Real.exp_nat_mul, mul_one]
      _ < ((272 : ℝ) / 100) ^ (2 * k - 1) :=
          pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by omega)
      _ < x ^ 2 := hlo
  have h2 : x ^ 2 < rexp ((2 * k + 1 : ℕ) : ℝ) := by
    calc x ^ 2
        < ((271 : ℝ) / 100) ^ (2 * k + 1) := hhi
      _ < (rexp 1) ^ (2 * k + 1) :=
          pow_lt_pow_left₀ he_lo (by norm_num) (by omega)
      _ = rexp ((2 * k + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hlog1 : ((2 * k - 1 : ℕ) : ℝ) < 2 * Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
  have hlog2 : 2 * Real.log x < ((2 * k + 1 : ℕ) : ℝ) := by
    have h := Real.log_lt_log (sq_pos_of_pos hx) h2
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
  have hcast1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcast2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hcast1] at hlog1
  rw [hcast2] at hlog2
  rw [round_eq, Int.floor_eq_iff]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Exact verification of the `d = 16`, `c = 2` worked example (`main.tex:689, 696`):
`depthJitter [0, 1, 2, 4, 8, 16] 2` produces depths `[0, 1, 2, 4, 8, 13, 14, 15, 16]`
and shot fractions `[1, 1, 1, 1, 1, 1/4, 1/4, 1/4, 1/4]`. -/
theorem depthJitter_exp16 :
    depthJitter [0, 1, 2, 4, 8, 16] 2 =
      ([0, 1, 2, 4, 8, 13, 14, 15, 16],
        [1, 1, 1, 1, 1, (1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4]) := by
  have hs16 : depthSpread 2 16 = 3 := by
    unfold depthSpread
    have hx : (2 : ℝ) * ((16 : ℕ) : ℝ) = 32 := by norm_num
    rw [hx]
    exact round_log_eq_of_exp_bounds (x := 32) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs8 : depthSpread 2 8 = 3 := by
    unfold depthSpread
    have hx : (2 : ℝ) * ((8 : ℕ) : ℝ) = 16 := by norm_num
    rw [hx]
    exact round_log_eq_of_exp_bounds (x := 16) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs4 : depthSpread 2 4 = 2 := by
    unfold depthSpread
    have hx : (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 := by norm_num
    rw [hx]
    exact round_log_eq_of_exp_bounds (x := 8) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs2 : depthSpread 2 2 = 1 := by
    unfold depthSpread
    have hx : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
    rw [hx]
    exact round_log_eq_of_exp_bounds (x := 4) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs1 : depthSpread 2 1 = 1 := by
    unfold depthSpread
    have hx : (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hx]
    exact round_log_eq_of_exp_bounds (x := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hni : natInterval 13 16 = [13, 14, 15, 16] := by decide
  simp [depthJitter, depthJitterAux, hs16, hs8, hs4, hs2, hs1, hni, uniformFractions]

/-- Exact verification of the `d = 50`, `c = 2` worked example (`main.tex:690, 697-698`):
`D' = [0, 1, 2, 4, 7, 11..17, 22..30, 45..50]`. -/
theorem depthJitter_exp50 :
    (depthJitter [0, 1, 2, 4, 7, 14, 26, 50] 2).1 =
      [0, 1, 2, 4, 7, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30,
        45, 46, 47, 48, 49, 50] := by
  have hs50 : depthSpread 2 50 = 5 := by
    unfold depthSpread
    rw [show (2 : ℝ) * ((50 : ℕ) : ℝ) = 100 by norm_num]
    exact round_log_eq_of_exp_bounds (x := 100) (k := 5) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs26 : depthSpread 2 26 = 4 := by
    unfold depthSpread
    rw [show (2 : ℝ) * ((26 : ℕ) : ℝ) = 52 by norm_num]
    exact round_log_eq_of_exp_bounds (x := 52) (k := 4) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs14 : depthSpread 2 14 = 3 := by
    unfold depthSpread
    rw [show (2 : ℝ) * ((14 : ℕ) : ℝ) = 28 by norm_num]
    exact round_log_eq_of_exp_bounds (x := 28) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs7 : depthSpread 2 7 = 3 := by
    unfold depthSpread
    rw [show (2 : ℝ) * ((7 : ℕ) : ℝ) = 14 by norm_num]
    exact round_log_eq_of_exp_bounds (x := 14) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs4 : depthSpread 2 4 = 2 := by
    unfold depthSpread
    rw [show (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 by norm_num]
    exact round_log_eq_of_exp_bounds (x := 8) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs2 : depthSpread 2 2 = 1 := by
    unfold depthSpread
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]
    exact round_log_eq_of_exp_bounds (x := 4) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hs1 : depthSpread 2 1 = 1 := by
    unfold depthSpread
    rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 by norm_num]
    exact round_log_eq_of_exp_bounds (x := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by omega)
  have hni50 : natInterval 45 50 = [45, 46, 47, 48, 49, 50] := by decide
  have hni26 : natInterval 22 30 = [22, 23, 24, 25, 26, 27, 28, 29, 30] := by decide
  have hni14 : natInterval 11 17 = [11, 12, 13, 14, 15, 16, 17] := by decide
  simp [depthJitter, depthJitterAux, hs50, hs26, hs14, hs7, hs4, hs2, hs1, hni50, hni26, hni14]

/-! ### Weighted schedule sums, exact block moments, and ceiling-shot guarantees
(`main.tex:703-724`) -/

/-- Jittered linear schedule sum `S_{D'}^{(1)'} = ∑_j F_j^{(shot)} (2 d'_j + 1)`
(`main.tex:707`, `eq:SD1jitter`). -/
def weightedScheduleSum1 (D' : List ℕ) (F : List ℝ) : ℝ :=
  (List.zipWith (fun (d : ℕ) (f : ℝ) => f * (2 * (d : ℝ) + 1)) D' F).sum

/-- Jittered quadratic schedule sum `S_{D'}^{(2)'} = √(∑_j F_j^{(shot)} (2 d'_j + 1)²)`
(`main.tex:714`, `eq:SD2jitter`). -/
noncomputable def weightedScheduleSum2 (D' : List ℕ) (F : List ℝ) : ℝ :=
  Real.sqrt (List.zipWith (fun (d : ℕ) (f : ℝ) => f * (2 * (d : ℝ) + 1) ^ 2) D' F).sum

/-- Prescriptive jittered shot parameter `N'_shot = erfinv²(1 - δ) / (2 (S_{D'}^{(2)'})² ε²)`
(`main.tex:718`). -/
noncomputable def jitteredRequiredShots (D' : List ℕ) (F : List ℝ) (ε δ : ℝ) : ℝ :=
  (Real.erfInv (1 - δ)) ^ 2 / (2 * (weightedScheduleSum2 D' F) ^ 2 * ε ^ 2)

/-- Actual per-depth integer shot allocation `⌈F_j^{(shot)} N'_shot⌉` (`main.tex:719`). -/
noncomputable def ceilShotAlloc (F : List ℝ) (N_shot' : ℝ) : List ℕ :=
  F.map fun f => ⌈f * N_shot'⌉₊

/-- Actual total oracle calls `N'_calls = ∑_j ⌈F_j^{(shot)} N'_shot⌉ (2 d'_j + 1)`
(`main.tex:719-723`). -/
noncomputable def actualCalls (D' : List ℕ) (F : List ℝ) (N_shot' : ℝ) : ℝ :=
  (List.zipWith (fun (d : ℕ) (n : ℕ) => (n : ℝ) * (2 * (d : ℝ) + 1)) D'
    (ceilShotAlloc F N_shot')).sum

private theorem zipWith_sum_nonneg {g : ℕ → ℝ → ℝ} (hg : ∀ d f, 0 ≤ f → 0 ≤ g d f) :
    ∀ (L₁ : List ℕ) (L₂ : List ℝ), (∀ f ∈ L₂, 0 ≤ f) → 0 ≤ (List.zipWith g L₁ L₂).sum := by
  intro L₁
  induction L₁ with
  | nil => intro L₂ _; simp
  | cons d ds ih =>
    intro L₂ hL₂
    cases L₂ with
    | nil => simp
    | cons f fs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have h1 : 0 ≤ g d f := hg d f (hL₂ f (by simp))
      have h2 : 0 ≤ (List.zipWith g ds fs).sum := ih fs fun x hx => hL₂ x (by simp [hx])
      linarith

private theorem list_sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Uniform shot fractions `F = [1, ..., 1]` recover `S_D^{(1)}` and `S_D^{(2)}`. -/
theorem weightedScheduleSums_uniform (D : List ℕ) :
    weightedScheduleSum1 D (List.replicate D.length 1) = scheduleSum1 D ∧
      weightedScheduleSum2 D (List.replicate D.length 1) = scheduleSum2 D := by
  have h1 : ∀ L : List ℕ, List.zipWith (fun (d : ℕ) (f : ℝ) => f * (2 * (d : ℝ) + 1))
      L (List.replicate L.length 1) = L.map fun (d : ℕ) => 2 * (d : ℝ) + 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  have h2 : ∀ L : List ℕ, List.zipWith (fun (d : ℕ) (f : ℝ) => f * (2 * (d : ℝ) + 1) ^ 2)
      L (List.replicate L.length 1) = L.map fun (d : ℕ) => (2 * (d : ℝ) + 1) ^ 2 := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  exact ⟨by unfold weightedScheduleSum1; rw [scheduleSum1_eq_sum, h1],
    by unfold weightedScheduleSum2; rw [scheduleSum2_eq_sqrt, h2]⟩

/-- Squared formula for `weightedScheduleSum2` when all shot fractions are nonnegative. -/
theorem weightedScheduleSum2_sq {D' : List ℕ} {F : List ℝ} (hF : ∀ f ∈ F, 0 ≤ f) :
    (weightedScheduleSum2 D' F) ^ 2 =
      (List.zipWith (fun (d : ℕ) (f : ℝ) => f * (2 * (d : ℝ) + 1) ^ 2) D' F).sum := by
  unfold weightedScheduleSum2
  exact Real.sq_sqrt (zipWith_sum_nonneg (fun _ _ hf => by positivity) D' F hF)

/-- Exact linear moment of a symmetric jitter block `[d - s, d + s]`: the uniform average of
`2k + 1` over `k ∈ [d - s, d + s]` equals `2d + 1` identically (`main.tex:684`). -/
theorem symmetricBlock_weighted_mean_linear {d s : ℕ} (hs : s ≤ d) :
    weightedScheduleSum1 (natInterval (d - s) (d + s))
        (uniformFractions (natInterval (d - s) (d + s)).length) =
      2 * (d : ℝ) + 1 := by
  have hlen : (natInterval (d - s) (d + s)).length = 2 * s + 1 := by
    rw [natInterval_length]; omega
  have hsum : ∑ r ∈ Finset.range (2 * s + 1), (2 * (((d - s + r : ℕ) : ℝ)) + 1) =
      ((2 * s + 1 : ℕ) : ℝ) * (2 * (d : ℝ) + 1) := by
    have hcast : ∀ r ∈ Finset.range (2 * s + 1),
        (2 * (((d - s + r : ℕ) : ℝ)) + 1) = (2 * (d : ℝ) + 1) + 2 * ((r : ℝ) - (s : ℝ)) := by
      intro r _
      have hd : ((d - s : ℕ) : ℝ) = (d : ℝ) - (s : ℝ) := Nat.cast_sub hs
      push_cast [hd]
      ring
    rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hzero : ∑ r ∈ Finset.range (2 * s + 1), 2 * ((r : ℝ) - (s : ℝ)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have hsr : ∑ r ∈ Finset.range (2 * s + 1), (r : ℝ) =
          ((2 * s + 1 : ℕ) : ℝ) * (s : ℝ) := by
        have hnat := Finset.sum_range_id (2 * s + 1)
        have h2 : 2 * ∑ r ∈ Finset.range (2 * s + 1), r = (2 * s + 1) * (2 * s) := by
          rw [hnat, show 2 * s + 1 - 1 = 2 * s by omega]
          have hdvd : 2 ∣ (2 * s + 1) * (2 * s) := ⟨(2 * s + 1) * s, by ring⟩
          omega
        have h2R : ((2 * ∑ r ∈ Finset.range (2 * s + 1), r : ℕ) : ℝ) =
            (((2 * s + 1) * (2 * s) : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h2R ⊢
        linarith
      rw [hsr]; ring
    rw [hzero, add_zero]
  have hzip : List.zipWith (fun (k : ℕ) (f : ℝ) => f * (2 * (k : ℝ) + 1))
      (natInterval (d - s) (d + s)) (uniformFractions (2 * s + 1)) =
      (List.range (2 * s + 1)).map fun (r : ℕ) =>
        ((1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) * (2 * (((d - s + r : ℕ) : ℝ)) + 1) := by
    unfold natInterval uniformFractions
    rw [show d + s - (d - s) + 1 = 2 * s + 1 by omega]
    have hgen : ∀ (n : ℕ) (a : ℝ),
        List.zipWith (fun (k : ℕ) (f : ℝ) => f * (2 * (k : ℝ) + 1))
          ((List.range n).map (d - s + ·)) (List.replicate n a) =
        (List.range n).map fun (r : ℕ) => a * (2 * (((d - s + r : ℕ) : ℝ)) + 1) := by
      intro n a
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, List.replicate_succ', List.zipWith_append (by simp)]
        simp [ih]
    exact hgen (2 * s + 1) _
  unfold weightedScheduleSum1
  rw [hlen, hzip, List.sum_map_mul_left, list_sum_map_range, hsum]
  have hne : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Exact quadratic moment of a symmetric jitter block `[d - s, d + s]`: the uniform average of
`(2k + 1)²` equals `(2d + 1)² + 4 s (s + 1) / 3 ≥ (2d + 1)²` (`main.tex:684`). -/
theorem symmetricBlock_weighted_mean_sq {d s : ℕ} (hs : s ≤ d) :
    (weightedScheduleSum2 (natInterval (d - s) (d + s))
        (uniformFractions (natInterval (d - s) (d + s)).length)) ^ 2 =
      (2 * (d : ℝ) + 1) ^ 2 + 4 * (s : ℝ) * ((s : ℝ) + 1) / 3 := by
  have hlen : (natInterval (d - s) (d + s)).length = 2 * s + 1 := by
    rw [natInterval_length]; omega
  rw [weightedScheduleSum2_sq (fun f hf => (uniformFractions_mem (by omega) hf).1.le)]
  have hzip : List.zipWith (fun (k : ℕ) (f : ℝ) => f * (2 * (k : ℝ) + 1) ^ 2)
      (natInterval (d - s) (d + s)) (uniformFractions (2 * s + 1)) =
      (List.range (2 * s + 1)).map fun (r : ℕ) =>
        ((1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) * (2 * (((d - s + r : ℕ) : ℝ)) + 1) ^ 2 := by
    unfold natInterval uniformFractions
    rw [show d + s - (d - s) + 1 = 2 * s + 1 by omega]
    have hgen : ∀ (n : ℕ) (a : ℝ),
        List.zipWith (fun (k : ℕ) (f : ℝ) => f * (2 * (k : ℝ) + 1) ^ 2)
          ((List.range n).map (d - s + ·)) (List.replicate n a) =
        (List.range n).map fun (r : ℕ) => a * (2 * (((d - s + r : ℕ) : ℝ)) + 1) ^ 2 := by
      intro n a
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, List.replicate_succ', List.zipWith_append (by simp)]
        simp [ih]
    exact hgen (2 * s + 1) _
  have hsum : ∑ r ∈ Finset.range (2 * s + 1), (2 * (((d - s + r : ℕ) : ℝ)) + 1) ^ 2 =
      ((2 * s + 1 : ℕ) : ℝ) * ((2 * (d : ℝ) + 1) ^ 2 + 4 * (s : ℝ) * ((s : ℝ) + 1) / 3) := by
    have hshift : ∀ r ∈ Finset.range (2 * s + 1),
        (2 * (((d - s + r : ℕ) : ℝ)) + 1) ^ 2 =
          (2 * (d : ℝ) + 1) ^ 2 + 4 * (2 * (d : ℝ) + 1) * ((r : ℝ) - (s : ℝ)) +
            4 * ((r : ℝ) - (s : ℝ)) ^ 2 := by
      intro r _
      have hd : ((d - s : ℕ) : ℝ) = (d : ℝ) - (s : ℝ) := Nat.cast_sub hs
      push_cast [hd]
      ring
    rw [Finset.sum_congr rfl hshift, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlin : ∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - (s : ℝ)) = 0 := by
      clear hs hshift hzip hlen
      induction s with
      | zero => simp
      | succ s ih =>
        rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hrew : ∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - ((s + 1 : ℕ) : ℝ)) =
            (∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - (s : ℝ))) - ((2 * s + 1 : ℕ) : ℝ) := by
          have : ∀ r ∈ Finset.range (2 * s + 1),
              ((r : ℝ) - ((s + 1 : ℕ) : ℝ)) = ((r : ℝ) - (s : ℝ)) - 1 := fun r _ => by
            push_cast; ring
          rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hrew, ih]
        push_cast; ring
    have hquad : ∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - (s : ℝ)) ^ 2 =
        ((2 * s + 1 : ℕ) : ℝ) * (s : ℝ) * ((s : ℝ) + 1) / 3 := by
      clear hs hshift hzip hlen hlin
      induction s with
      | zero => simp
      | succ s ih =>
        rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hlin_s : ∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - (s : ℝ)) = 0 := by
          clear ih
          induction s with
          | zero => simp
          | succ s ih2 =>
            rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ]
            have : ∀ r ∈ Finset.range (2 * s + 1),
                ((r : ℝ) - ((s + 1 : ℕ) : ℝ)) = ((r : ℝ) - (s : ℝ)) - 1 := fun r _ => by
              push_cast; ring
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, mul_one, ih2]
            push_cast; ring
        have hrew : ∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ 2 =
            (∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - (s : ℝ)) ^ 2) -
              2 * (∑ r ∈ Finset.range (2 * s + 1), ((r : ℝ) - (s : ℝ))) +
              ((2 * s + 1 : ℕ) : ℝ) := by
          have : ∀ r ∈ Finset.range (2 * s + 1),
              ((r : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ 2 =
                ((r : ℝ) - (s : ℝ)) ^ 2 - 2 * ((r : ℝ) - (s : ℝ)) + 1 := fun r _ => by
            push_cast; ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hrew, ih, hlin_s]
        push_cast; ring
    rw [hlin, hquad]
    ring
  rw [hlen, hzip, List.sum_map_mul_left, list_sum_map_range, hsum]
  have hne : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Exact linear moment of a top (one-sided) jitter block `[d - s, d]`: the uniform average of
`2k + 1` equals `2d + 1 - s`. -/
theorem topBlock_weighted_mean_linear {d s : ℕ} (hs : s ≤ d) :
    weightedScheduleSum1 (natInterval (d - s) d)
        (uniformFractions (natInterval (d - s) d).length) =
      2 * (d : ℝ) + 1 - (s : ℝ) := by
  have hlen : (natInterval (d - s) d).length = s + 1 := by
    rw [natInterval_length]; omega
  have hzip : List.zipWith (fun (k : ℕ) (f : ℝ) => f * (2 * (k : ℝ) + 1)) (natInterval (d - s) d)
      (uniformFractions (s + 1)) =
      (List.range (s + 1)).map fun (r : ℕ) =>
        ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) * (2 * (((d - s + r : ℕ) : ℝ)) + 1) := by
    unfold natInterval uniformFractions
    rw [show d - (d - s) + 1 = s + 1 by omega]
    have hgen : ∀ (n : ℕ) (a : ℝ),
        List.zipWith (fun (k : ℕ) (f : ℝ) => f * (2 * (k : ℝ) + 1))
          ((List.range n).map (d - s + ·)) (List.replicate n a) =
        (List.range n).map fun (r : ℕ) => a * (2 * (((d - s + r : ℕ) : ℝ)) + 1) := by
      intro n a
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, List.replicate_succ', List.zipWith_append (by simp)]
        simp [ih]
    exact hgen (s + 1) _
  have hsum : ∑ r ∈ Finset.range (s + 1), (2 * (((d - s + r : ℕ) : ℝ)) + 1) =
      ((s + 1 : ℕ) : ℝ) * (2 * (d : ℝ) + 1 - (s : ℝ)) := by
    have hcast : ∀ r ∈ Finset.range (s + 1),
        (2 * (((d - s + r : ℕ) : ℝ)) + 1) = (2 * (d : ℝ) + 1 - 2 * (s : ℝ)) + 2 * (r : ℝ) := by
      intro r _
      have hd : ((d - s : ℕ) : ℝ) = (d : ℝ) - (s : ℝ) := Nat.cast_sub hs
      push_cast [hd]; ring
    rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hsr : (2 : ℝ) * ∑ r ∈ Finset.range (s + 1), (r : ℝ) = ((s + 1 : ℕ) : ℝ) * (s : ℝ) := by
      have h2 : 2 * ∑ r ∈ Finset.range (s + 1), r = (s + 1) * s := by
        rw [Finset.sum_range_id (s + 1), Nat.add_sub_cancel]
        have hdvd : 2 ∣ (s + 1) * s := by
          rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k + k + 1) * k, by ring⟩
          · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        omega
      have h2R : ((2 * ∑ r ∈ Finset.range (s + 1), r : ℕ) : ℝ) =
          (((s + 1) * s : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2R ⊢
      linarith
    linarith
  unfold weightedScheduleSum1
  rw [hlen, hzip, List.sum_map_mul_left, list_sum_map_range, hsum]
  have hne : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private theorem list_zipWith_ofFn {α β γ : Type*} (f : α → β → γ) :
    ∀ {q : ℕ} (a : Fin q → α) (b : Fin q → β),
      List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun j => f (a j) (b j)
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons,
      list_zipWith_ofFn f]

/-- **Ceiling-shot Fisher information guarantee** (`main.tex:718-719`): allocating
`N_j = ⌈F_j^{(shot)} N'_shot⌉` integer shots at each jittered depth `d'_j` achieves total Fisher
information at least `(N'_shot / (a (1 - a))) (S_{D'}^{(2)'})²`. In particular, choosing
`N'_shot = jitteredRequiredShots D' F ε δ` achieves at least `requiredFisherInfo ε δ` uniformly for
every `a ∈ (0, 1)`. -/
theorem ceilShotAlloc_fisherInfo_ge {q : ℕ} (D' : Fin q → ℕ) (F : Fin q → ℝ)
    {N_shot' a : ℝ} (hF : ∀ j, 0 ≤ F j) (ha0 : 0 < a) (ha1 : a < 1) :
    N_shot' / (a * (1 - a)) * (weightedScheduleSum2 (List.ofFn D') (List.ofFn F)) ^ 2 ≤
      (∑ j : Fin q, ((⌈F j * N_shot'⌉₊ : ℕ) : ℝ) * (2 * (D' j : ℝ) + 1) ^ 2) / (a * (1 - a)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hF_list : ∀ f ∈ List.ofFn F, 0 ≤ f := by
    intro f hf
    rcases List.mem_ofFn.mp hf with ⟨j, rfl⟩
    exact hF j
  rw [weightedScheduleSum2_sq hF_list]
  have hzip_sum : (List.zipWith (fun (d : ℕ) (f : ℝ) => f * (2 * (d : ℝ) + 1) ^ 2)
      (List.ofFn D') (List.ofFn F)).sum =
      ∑ j : Fin q, F j * (2 * (D' j : ℝ) + 1) ^ 2 := by
    rw [list_zipWith_ofFn, List.sum_ofFn]
  rw [hzip_sum, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hceil : F j * N_shot' ≤ (⌈F j * N_shot'⌉₊ : ℝ) := Nat.le_ceil _
  have hsq : 0 ≤ (2 * (D' j : ℝ) + 1) ^ 2 := sq_nonneg _
  calc N_shot' * (F j * (2 * (D' j : ℝ) + 1) ^ 2)
      = (F j * N_shot') * (2 * (D' j : ℝ) + 1) ^ 2 := by ring
    _ ≤ (⌈F j * N_shot'⌉₊ : ℝ) * (2 * (D' j : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hceil hsq

/-- Two-sided bounds on the ceiling-rounded actual oracle calls (`main.tex:719-723`):
`N'_shot S_{D'}^{(1)'} ≤ N'_calls ≤ N'_shot S_{D'}^{(1)'} + S_{D'}^{(1)}`. -/
theorem actualCalls_bounds {D' : List ℕ} {F : List ℝ} {N_shot' : ℝ}
    (hlen : D'.length = F.length) (hF : ∀ f ∈ F, 0 ≤ f) (hN : 0 ≤ N_shot') :
    N_shot' * weightedScheduleSum1 D' F ≤ actualCalls D' F N_shot' ∧
      actualCalls D' F N_shot' ≤ N_shot' * weightedScheduleSum1 D' F + scheduleSum1 D' := by
  induction D' generalizing F with
  | nil =>
    cases F with
    | nil => simp [weightedScheduleSum1, actualCalls, ceilShotAlloc, scheduleSum1_nil]
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases F with
    | nil => simp at hlen
    | cons f fs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hf0 : 0 ≤ f := hF f (by simp)
      have hfs : ∀ g ∈ fs, 0 ≤ g := fun g hg => hF g (by simp [hg])
      have ⟨hlo, hhi⟩ := ih hlen hfs
      have hceil_lo : f * N_shot' ≤ (⌈f * N_shot'⌉₊ : ℝ) := Nat.le_ceil _
      have hceil_hi : (⌈f * N_shot'⌉₊ : ℝ) ≤ f * N_shot' + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hf0 hN)).le
      have h2d : 0 ≤ 2 * (d : ℝ) + 1 := by positivity
      unfold actualCalls ceilShotAlloc weightedScheduleSum1 at hlo hhi ⊢
      rw [scheduleSum1_cons]
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      refine ⟨?_, ?_⟩
      · nlinarith
      · nlinarith

/-- **Small-`ε` asymptotic call-count ratio** (`main.tex:721-723`, Fig. 6): for any fixed
unjittered schedule `D` and jittered schedule `(D', F)` with positive sums and fixed failure
probability `δ ∈ (0, 1)`, as the target precision `ε → 0⁺`, the ceiling rounding overhead vanishes
and the call ratio `N'_calls(ε) / N_calls(ε)` converges to the ideal schedule ratio
`(S_{D'}^{(1)'} / (S_{D'}^{(2)'})²) / (S_D^{(1)} / (S_D^{(2)})²)`. -/
theorem tendsto_jittered_actualCalls_ratio {D D' : List ℕ} {F : List ℝ} {δ : ℝ}
    (hD : D ≠ []) (hD' : D' ≠ []) (hlen : D'.length = F.length)
    (hF : ∀ f ∈ F, 0 < f) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto
      (fun ε : ℝ =>
        actualCalls D' F (jitteredRequiredShots D' F ε δ) / requiredCalls D ε δ)
      (𝓝[>] 0)
      (𝓝 ((weightedScheduleSum1 D' F / (weightedScheduleSum2 D' F) ^ 2) /
        (scheduleSum1 D / (scheduleSum2 D) ^ 2))) := by
  have hF0 : ∀ f ∈ F, 0 ≤ f := fun f hf => (hF f hf).le
  have hS1_pos : 0 < scheduleSum1 D := scheduleSum1_pos hD
  have hS2_pos : 0 < scheduleSum2 D := scheduleSum2_pos hD
  have hW1_pos : 0 < weightedScheduleSum1 D' F := by
    cases D' with
    | nil => exact absurd rfl hD'
    | cons d ds =>
      cases F with
      | nil => simp at hlen
      | cons f fs =>
        unfold weightedScheduleSum1
        simp only [List.zipWith_cons_cons, List.sum_cons]
        have hf : 0 < f := hF f (by simp)
        have htail :
            0 ≤ (List.zipWith (fun (k : ℕ) (g : ℝ) => g * (2 * (k : ℝ) + 1)) ds fs).sum :=
          zipWith_sum_nonneg (fun _ _ hg => by positivity) ds fs fun g hg =>
            (hF g (by simp [hg])).le
        positivity
  have hW2sq_pos : 0 < (weightedScheduleSum2 D' F) ^ 2 := by
    rw [weightedScheduleSum2_sq hF0]
    cases D' with
    | nil => exact absurd rfl hD'
    | cons d ds =>
      cases F with
      | nil => simp at hlen
      | cons f fs =>
        simp only [List.zipWith_cons_cons, List.sum_cons]
        have hf : 0 < f := hF f (by simp)
        have htail :
            0 ≤ (List.zipWith (fun (k : ℕ) (g : ℝ) => g * (2 * (k : ℝ) + 1) ^ 2) ds fs).sum :=
          zipWith_sum_nonneg (fun _ _ hg => by positivity) ds fs fun g hg =>
            (hF g (by simp [hg])).le
        positivity
  have herf : 0 < Real.erfInv (1 - δ) := Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  set R : ℝ := (weightedScheduleSum1 D' F / (weightedScheduleSum2 D' F) ^ 2) /
    (scheduleSum1 D / (scheduleSum2 D) ^ 2)
  set C : ℝ := 2 * scheduleSum1 D' * (scheduleSum2 D) ^ 2 /
    (scheduleSum1 D * (Real.erfInv (1 - δ)) ^ 2)
  have hhi_lim : Tendsto (fun ε : ℝ => R + C * ε ^ 2) (𝓝[>] 0) (𝓝 R) := by
    have h0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (h0.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hN'_nonneg : 0 ≤ jitteredRequiredShots D' F ε δ := by
      unfold jitteredRequiredShots; positivity
    have hcalls_pos : 0 < requiredCalls D ε δ := by
      rw [requiredCalls_eq, requiredShots_eq]; positivity
    have hlo := (actualCalls_bounds hlen hF0 hN'_nonneg).1
    have hratio : jitteredRequiredShots D' F ε δ * weightedScheduleSum1 D' F /
        requiredCalls D ε δ = R := by
      dsimp only [R]
      rw [requiredCalls_eq, requiredShots_eq]
      unfold jitteredRequiredShots
      field_simp [hS1_pos.ne', hS2_pos.ne', hW2sq_pos.ne', herf.ne', hε.ne']
    rw [← hratio]
    exact div_le_div_of_nonneg_right hlo hcalls_pos.le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hN'_nonneg : 0 ≤ jitteredRequiredShots D' F ε δ := by
      unfold jitteredRequiredShots; positivity
    have hcalls_pos : 0 < requiredCalls D ε δ := by
      rw [requiredCalls_eq, requiredShots_eq]; positivity
    have hhi := (actualCalls_bounds hlen hF0 hN'_nonneg).2
    have hratio : (jitteredRequiredShots D' F ε δ * weightedScheduleSum1 D' F +
        scheduleSum1 D') / requiredCalls D ε δ = R + C * ε ^ 2 := by
      dsimp only [R, C]
      rw [requiredCalls_eq, requiredShots_eq]
      unfold jitteredRequiredShots
      field_simp [hS1_pos.ne', hS2_pos.ne', hW2sq_pos.ne', herf.ne', hε.ne']
    rw [← hratio]
    exact div_le_div_of_nonneg_right hhi hcalls_pos.le

end Papers.arxiv_2209_03321
