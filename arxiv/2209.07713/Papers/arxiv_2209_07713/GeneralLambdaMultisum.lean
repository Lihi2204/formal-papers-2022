module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.HypergeometricLemmas
public import Papers.arxiv_2209_07713.StrictPartitionGenFun
import PaperLib.Analysis.QCalculus.AnalyticBailey

/-!
# General $\Lambda^{a,m}$ Generating Function as $q$-Binomial Multisums

This module proves the absolute convergence and $q$-binomial / $q$-Pochhammer multisum
representations of the univariate generating function `univariateGenFun a m q` from Theorem 5.1
and its index-reversed companion in Section 5 of Chern--Li--Stanton--Xue--Yee,
*The Ariki--Koike algebras and Rogers--Ramanujan type partitions* (`arXiv:2209.07713`), over any
complete nontrivially normed field `𝕜` under standard Lean axioms.

## Main declarations

- `summable_norm_rev_shifted_multisum`: absolute summability of the index-reversed $m$-fold
  $q$-binomial multisum with a single $+1$ shift.
- `summable_univariateGenFun`: norm-summability of $\sum_{n \ge 0} |\Lambda^{a,m}(n)| q^n$ for
  $1 \le m$, $a \le m$, and $\lVert q \rVert < 1$.
- `univariateGenFun_eq_multisum`: $m$-fold $q$-binomial multisum formula `\eqref{gen-q-binomial}`.
- `univariateGenFun_eq_reduced_qBinom_multisum`: $(m - 1)$-fold $q$-binomial multisum after
  eliminating $N_1$ via the finite $q$-binomial theorem for $m \ge 2$.
- `univariateGenFun_eq_gen1_pochhammer`: repaired $(m - 1)$-fold $q$-Pochhammer multisum
  `\eqref{gen1}` with numerator $(-q; q)_{N_2 + \delta_{a,1}}$ over valid chains.
- `univariateGenFun_eq_rev_multisum`: index-reversed $m$-fold $q$-binomial multisum under
  $i \mapsto m + 1 - i$.

## Source correspondence

- `main.tex` Section 5 (`lines 1178–1215`): `\label{th:gen-sum}`,
  `\eqref{gen-q-binomial}`, repaired `\eqref{gen1}` (`line 1183`, matching the derivation at
  `line 1204`), and the index-reversed multisum (`lines 1209–1214`).

## Formalization Notes

- See `Papers/arxiv_2209_07713/GeneralArikiMathas.lean` (`gen1_literal_subscript_false`) and
  `README.md#formalization-notes` for the subscript discrepancy in `\eqref{gen1}` at
  `line 1183`.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

section GeneralLambdaMultisum

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have h : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
  rw [Nat.choose_one_right] at h
  omega

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma exists_norm_qBinom_bound {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ B ≥ (1 : ℝ), (∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ B) ∧
      ∀ u v : ℕ, ‖QAnalogue.qBinom q u v‖ ≤ B := by
  have hqq := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B₀ : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hB₀ : ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ B₀ :=
    fun n ↦ QCalculus.norm_inv_qPochhammer_le hq hqq n
  refine ⟨max 1 (max B₀ (Real.exp (‖q‖ / (1 - ‖q‖)) * B₀ ^ 2)), le_max_left _ _,
    fun n ↦ (hB₀ n).trans ((le_max_left _ _).trans (le_max_right _ _)), fun u v ↦ ?_⟩
  by_cases huv : v ≤ u
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq huv, div_eq_mul_inv, mul_inv,
      norm_mul, norm_mul]
    refine (?_ : _ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) * B₀ ^ 2).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [sq]
    exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp q hq u)
      (mul_le_mul (hB₀ v) (hB₀ (u - v)) (norm_nonneg _) ((norm_nonneg _).trans (hB₀ 0)))
      (by positivity) (Real.exp_nonneg _)
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge huv), norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

private lemma summable_pow_mul_choose_two {q : 𝕜} (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun m : ℕ ↦ R ^ m * ‖q‖ ^ m.choose 2 := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm 𝕜
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt R hx
  set z : 𝕜 := x ^ K
  have hz : R ≤ ‖z‖ := by rw [norm_pow]; exact hK.le
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((QCalculus.summable_norm_euler_qPochhammerInf hq z).mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  have hne : ‖TauCeti.qPochhammer q q m‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) m)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc R ^ m * ‖q‖ ^ m.choose 2
      ≤ ‖z‖ ^ m * ‖q‖ ^ m.choose 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hz m) (pow_nonneg (norm_nonneg q) _)
    _ = ‖TauCeti.qPochhammer q q m‖ *
          (‖q‖ ^ m.choose 2 * ‖z‖ ^ m / ‖TauCeti.qPochhammer q q m‖) := by
        field_simp [hne]
    _ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) *
          (‖q‖ ^ m.choose 2 * ‖z‖ ^ m / ‖TauCeti.qPochhammer q q m‖) :=
        mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hq m) (by positivity)

/-- Absolute summability of the $m$-fold $q$-binomial multisum with a single $+1$ shift at
position $c$ and $(q; q)_{N_1}$ in the denominator, for $1 \le m$ and $\lVert q \rVert < 1$. -/
theorem summable_norm_rev_shifted_multisum {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun N : Fin m → ℕ ↦
      ‖q ^ (∑ i : Fin m, (N i + 1).choose 2) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin (m - 1),
          QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = c then 1 else 0)
            (N ⟨j.1 + 1, by omega⟩)‖ := by
  obtain ⟨B, hB1, hBinv, hBbin⟩ := exists_norm_qBinom_bound hq
  let f : (Fin m → ℕ) → ℝ := fun N ↦
    ‖q ^ (∑ i : Fin m, (N i + 1).choose 2) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
      ∏ j : Fin (m - 1),
        QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = c then 1 else 0)
          (N ⟨j.1 + 1, by omega⟩)‖
  let emb : (Σ k : ℕ, Fin (m - 1) → Fin (k + 2)) → (Fin m → ℕ) :=
    fun s i ↦ if hi : i.1 = 0 then s.1 else (s.2 ⟨i.1 - 1, by omega⟩).1
  have hemb_inj : Function.Injective emb := by
    rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h
    obtain rfl : k₁ = k₂ := by simpa [emb] using congr_fun h ⟨0, hm⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun j ↦ Fin.ext
      (by simpa [emb, Nat.add_sub_cancel] using congr_fun h ⟨j.1 + 1, by omega⟩)))
  have hbound_vec : ∀ N : Fin m → ℕ, f N ≠ 0 → ∀ i : Fin m, N i ≤ N ⟨0, hm⟩ + 1 := by
    intro N hne ⟨r, hr⟩
    have hstep : ∀ j : Fin (m - 1),
        N ⟨j.1 + 1, by omega⟩ ≤ N ⟨j.1, by omega⟩ + if j.1 + 1 = c then 1 else 0 := fun j ↦ by
      by_contra! hlt
      apply hne
      dsimp only [f]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (QAnalogue.qBinom_eq_zero_of_lt q hlt),
        mul_zero, norm_zero]
    have haux : ∀ s (hs : s < m),
        N ⟨s, hs⟩ ≤ N ⟨0, hm⟩ + if c ≠ 0 ∧ c ≤ s then 1 else 0 := by
      intro s
      induction s with
      | zero => intro _; simp [show (⟨0, by omega⟩ : Fin m) = ⟨0, hm⟩ from rfl]
      | succ s ih =>
        intro hs
        have h1 := ih (by omega)
        have h2 := hstep ⟨s, by omega⟩
        dsimp only at h2
        split_ifs at h1 h2 ⊢ <;> omega
    exact (haux r hr).trans (by split_ifs <;> omega)
  have hrange : ∀ N ∉ Set.range emb, f N = 0 := fun N hN ↦ by
    by_contra hne
    have hle := hbound_vec N hne
    refine hN ⟨⟨N ⟨0, hm⟩, fun j ↦ ⟨N ⟨j.1 + 1, by omega⟩,
      by have := hle ⟨j.1 + 1, by omega⟩; omega⟩⟩, funext fun i ↦ ?_⟩
    by_cases hi : i.1 = 0
    · simp [emb, show i = ⟨0, hm⟩ from Fin.ext hi]
    · have hi' : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simp [emb, hi, hi']
  rw [← hemb_inj.summable_iff hrange]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_pow_mul_choose_two hq ((2 : ℝ) ^ (m - 1)) (by positivity)).mul_left
      (B ^ m * (2 : ℝ) ^ (m - 1)))
  rw [tsum_fintype]
  have hterm : ∀ r : Fin (m - 1) → Fin (k + 2),
      f (emb ⟨k, r⟩) ≤ B ^ m * ‖q‖ ^ k.choose 2 := fun r ↦ by
    dsimp only [f]
    have h0 : emb ⟨k, r⟩ ⟨0, hm⟩ = k := by simp [emb]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_prod, h0]
    have hk : (k + 1).choose 2 ≤ (emb ⟨k, r⟩ ⟨0, hm⟩ + 1).choose 2 := by rw [h0]
    have hpow : ‖q‖ ^ (∑ i : Fin m, (emb ⟨k, r⟩ i + 1).choose 2) ≤ ‖q‖ ^ k.choose 2 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le <|
        (Nat.choose_mono 2 (Nat.le_succ k)).trans <|
          hk.trans <|
            Finset.single_le_sum (f := fun i : Fin m ↦ (emb ⟨k, r⟩ i + 1).choose 2)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
    have hprod : (∏ j : Fin (m - 1),
        ‖QAnalogue.qBinom q (emb ⟨k, r⟩ ⟨j.1, by omega⟩ + if j.1 + 1 = c then 1 else 0)
          (emb ⟨k, r⟩ ⟨j.1 + 1, by omega⟩)‖) ≤ B ^ (m - 1) := by
      calc (∏ j : Fin (m - 1),
            ‖QAnalogue.qBinom q (emb ⟨k, r⟩ ⟨j.1, by omega⟩ + if j.1 + 1 = c then 1 else 0)
              (emb ⟨k, r⟩ ⟨j.1 + 1, by omega⟩)‖)
          ≤ ∏ _j : Fin (m - 1), B := by gcongr; exact hBbin _ _
        _ = B ^ (m - 1) := by simp
    have hBm : B ^ m = B * B ^ (m - 1) := by
      cases m with | zero => omega | succ m' => simp [pow_succ']
    calc ‖q‖ ^ (∑ i : Fin m, (emb ⟨k, r⟩ i + 1).choose 2) * ‖(TauCeti.qPochhammer q q k)⁻¹‖ *
          (∏ j : Fin (m - 1), _)
        ≤ ‖q‖ ^ k.choose 2 * B * B ^ (m - 1) := by gcongr; exact hBinv k
      _ = B ^ m * ‖q‖ ^ k.choose 2 := by rw [hBm]; ring
  have hcard : ((k + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    exact_mod_cast (by omega : k + 2 ≤ 2 * (k + 1)).trans
      (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self)
  calc (∑ r : Fin (m - 1) → Fin (k + 2), f (emb ⟨k, r⟩))
      ≤ ((k + 2 : ℕ) : ℝ) ^ (m - 1) * (B ^ m * ‖q‖ ^ k.choose 2) :=
        (Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq (by simp [Fintype.card_pi, Fintype.card_fin])
    _ ≤ (2 * (2 : ℝ) ^ k) ^ (m - 1) * (B ^ m * ‖q‖ ^ k.choose 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard (m - 1)) (by positivity)
    _ = B ^ m * (2 : ℝ) ^ (m - 1) * (((2 : ℝ) ^ (m - 1)) ^ k * ‖q‖ ^ k.choose 2) := by
        rw [mul_pow, ← pow_mul, mul_comm k (m - 1), pow_mul]; ring

private def revFinVec (m : ℕ) : (Fin m → ℕ) ≃ (Fin m → ℕ) :=
  Equiv.arrowCongr (Fin.revPerm (n := m)) (Equiv.refl ℕ)

private lemma revFinVec_apply {m : ℕ} (N : Fin m → ℕ) (i : Fin m) :
    revFinVec m N i = N i.rev := rfl

private lemma rev_multisum_term_eq {R : Type*} [Field R] {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m)
    (q : R) (N : Fin m → ℕ) :
    q ^ (∑ i : Fin m, (revFinVec m N i + 1).choose 2) /
        TauCeti.qPochhammer q q (revFinVec m N ⟨m - 1, by omega⟩) *
        (∏ i : Fin (m - 1),
          QAnalogue.qBinom q
            (revFinVec m N ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
            (revFinVec m N ⟨i.1, by omega⟩)) =
      q ^ (∑ i : Fin m, (N i + 1).choose 2) /
        TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin (m - 1),
          QAnalogue.qBinom q
            (N ⟨j.1, by omega⟩ + if j.1 + 1 = m - a then 1 else 0)
            (N ⟨j.1 + 1, by omega⟩) := by
  have hsum : (∑ i : Fin m, (revFinVec m N i + 1).choose 2) =
      ∑ i : Fin m, (N i + 1).choose 2 :=
    Equiv.sum_comp (Fin.revPerm (n := m)) fun i : Fin m ↦ (N i + 1).choose 2
  have hlast : revFinVec m N ⟨m - 1, by omega⟩ = N ⟨0, by omega⟩ :=
    congrArg N (Fin.ext (by simp [Fin.rev]; omega))
  have hprod : (∏ i : Fin (m - 1),
        QAnalogue.qBinom q
          (revFinVec m N ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
          (revFinVec m N ⟨i.1, by omega⟩)) =
      ∏ j : Fin (m - 1),
        QAnalogue.qBinom q
          (N ⟨j.1, by omega⟩ + if j.1 + 1 = m - a then 1 else 0)
          (N ⟨j.1 + 1, by omega⟩) := by
    rw [← Equiv.prod_comp (Fin.revPerm (n := m - 1))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Fin.revPerm_apply, revFinVec_apply]
    have h1 : (⟨(j.rev).1 + 1, by omega⟩ : Fin m).rev = ⟨j.1, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have h2 : (⟨(j.rev).1, by omega⟩ : Fin m).rev = ⟨j.1 + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have hiff : (j.rev).1 + 1 = a ↔ j.1 + 1 = m - a := by
      simp only [Fin.val_rev]; omega
    rw [h1, h2, if_congr hiff rfl rfl]
  rw [hsum, hlast, hprod]

private lemma summable_norm_fwd_shifted_multisum {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun N : Fin m → ℕ ↦
      ‖q ^ (∑ i : Fin m, (N i + 1).choose 2) / TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩) *
        ∏ i : Fin (m - 1),
          QAnalogue.qBinom q
            (N ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
            (N ⟨i.1, by omega⟩)‖ := by
  rw [← (revFinVec m).summable_iff]
  refine (summable_norm_rev_shifted_multisum hm (m - a) hq).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [rev_multisum_term_eq hm ha q N]

private def lambdaFiber (a m : ℕ) (N : Fin m → ℕ) (n : ℕ) : Finset (MultiPartition m) :=
  (lambdaSet a m n).filter fun pi ↦ ∀ i : Fin m, diagLength (pi i) = N i

private lemma hasSum_lambdaFiber {a m : ℕ} (hm : 1 ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) (N : Fin m → ℕ) :
    HasSum (fun n : ℕ ↦ ((lambdaFiber a m N n).card : 𝕜) * q ^ n)
      (q ^ (∑ i : Fin m, (N i + 1).choose 2) /
        TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩) *
        ∏ i : Fin (m - 1),
          QAnalogue.qBinom q
            (N ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
            (N ⟨i.1, by omega⟩)) := by
  let Shead : Finset (Fin (m - 1) → YoungDiagram) :=
    Fintype.piFinset fun i : Fin (m - 1) ↦
      strictBounded (N ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0) (N ⟨i.1, by omega⟩)
  let cLast : ℕ → ℕ := fun k ↦
    ((youngDiagramsOfCard k).filter fun π ↦
      IsStrictDiagram π ∧ diagLength π = N ⟨m - 1, by omega⟩).card
  have hlast_sum : HasSum (fun k : ℕ ↦ (cLast k : 𝕜) * q ^ k)
      (q ^ (N ⟨m - 1, by omega⟩ + 1).choose 2 / TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩)) := by
    rw [← tsum_card_strictDiagrams_eq hq (N ⟨m - 1, by omega⟩)]
    exact (summable_norm_strictDiagrams hq (N ⟨m - 1, by omega⟩)).of_norm.hasSum
  have hshift : ∀ h ∈ Shead,
      HasSum (fun n : ℕ ↦
          (if ∑ i : Fin (m - 1), (h i).card ≤ n then
            (cLast (n - ∑ i : Fin (m - 1), (h i).card) : 𝕜) * q ^ n else 0))
        ((∏ i : Fin (m - 1), q ^ (h i).card) *
          (q ^ (N ⟨m - 1, by omega⟩ + 1).choose 2 /
            TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩))) := by
    intro h _
    set s := ∑ i : Fin (m - 1), (h i).card
    have hmul : HasSum (fun k : ℕ ↦ (cLast k : 𝕜) * q ^ (k + s))
        (q ^ s * (q ^ (N ⟨m - 1, by omega⟩ + 1).choose 2 /
          TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩))) :=
      (hlast_sum.mul_left (q ^ s)).congr_fun fun k ↦ by rw [pow_add]; ring
    have hmul' : HasSum ((fun n ↦ if s ≤ n then (cLast (n - s) : 𝕜) * q ^ n else 0) ∘
          (fun k : ℕ ↦ k + s))
        (q ^ s * (q ^ (N ⟨m - 1, by omega⟩ + 1).choose 2 /
          TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩))) :=
      hmul.congr_fun fun k ↦ by simp
    rw [Finset.prod_pow_eq_pow_sum]
    refine (Function.Injective.hasSum_iff (g := fun k : ℕ ↦ k + s)
      (fun _ _ h ↦ Nat.add_right_cancel h) ?_).mp hmul'
    intro n hn
    have hlt : ¬ s ≤ n := fun hle ↦ hn ⟨n - s, by dsimp; omega⟩
    simp [hlt]
  have htot := hasSum_sum hshift
  have hm1 : (m - 1) + 1 = m := by omega
  have hsz_split : ∀ pi : MultiPartition m,
      MultiPartition.size pi = (∑ i : Fin (m - 1), (pi ⟨i.1, by omega⟩).card) +
        (pi ⟨m - 1, by omega⟩).card := fun pi ↦ by
    rw [MultiPartition.size_def, ← Equiv.sum_comp (finCongr hm1), Fin.sum_univ_castSucc]
    rfl
  have hcard_eq : ∀ n : ℕ, ((lambdaFiber a m N n).card : 𝕜) * q ^ n =
      ∑ h ∈ Shead,
        if ∑ i : Fin (m - 1), (h i).card ≤ n then
          (cLast (n - ∑ i : Fin (m - 1), (h i).card) : 𝕜) * q ^ n else 0 := by
    intro n
    have hnat : (lambdaFiber a m N n).card =
        ∑ h ∈ Shead,
          if ∑ i : Fin (m - 1), (h i).card ≤ n then
            cLast (n - ∑ i : Fin (m - 1), (h i).card) else 0 := by
      let headOf : MultiPartition m → (Fin (m - 1) → YoungDiagram) :=
        fun pi i ↦ pi ⟨i.1, by omega⟩
      have hmaps : ∀ pi ∈ lambdaFiber a m N n, headOf pi ∈ Shead := by
        intro pi hpi
        simp only [lambdaFiber, Finset.mem_filter, mem_lambdaSet,
          isStrictMultiRestricted_arikiShift_iff] at hpi
        rw [Fintype.mem_piFinset]
        intro i
        rw [mem_strictBounded]
        refine ⟨hpi.1.2.1 _, hpi.2 _, ?_⟩
        have hstep := hpi.1.2.2 ⟨i.1, by omega⟩ (by dsimp; omega)
        rwa [hpi.2 ⟨i.1 + 1, by omega⟩] at hstep
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Fintype.mem_piFinset] at hh
      split_ifs with hle
      · refine Finset.card_bij (fun pi _ ↦ pi ⟨m - 1, by omega⟩) ?_ ?_ ?_
        · intro pi hpi
          simp only [Finset.mem_filter, lambdaFiber, mem_lambdaSet,
            isStrictMultiRestricted_arikiShift_iff] at hpi
          rw [Finset.mem_filter, mem_youngDiagramsOfCard]
          have hhead_card : (∑ i : Fin (m - 1), (pi ⟨i.1, by omega⟩).card) =
              ∑ i : Fin (m - 1), (h i).card :=
            Finset.sum_congr rfl fun i _ ↦ congrArg YoungDiagram.card (congr_fun hpi.2 i)
          have hpi_sz : MultiPartition.size pi = n := hpi.1.1.1
          have hsp := hsz_split pi
          rw [hhead_card, hpi_sz] at hsp
          exact ⟨by omega, hpi.1.1.2.1 _, hpi.1.2 _⟩
        · intro pi₁ h₁ pi₂ h₂ heq
          have hh₁ := (Finset.mem_filter.mp h₁).2
          have hh₂ := (Finset.mem_filter.mp h₂).2
          funext i
          by_cases hi : i.1 < m - 1
          · exact congr_fun (hh₁.trans hh₂.symm) ⟨i.1, hi⟩
          · have him : i.1 < m := i.2
            have hlast : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hlast, heq]
        · intro π hπ
          rw [Finset.mem_filter, mem_youngDiagramsOfCard] at hπ
          let pi : MultiPartition m :=
            fun i ↦ if hi : i.1 < m - 1 then h ⟨i.1, hi⟩ else π
          have hlast_pi : pi ⟨m - 1, by omega⟩ = π := by simp [pi]
          refine ⟨pi, ?_, hlast_pi⟩
          rw [Finset.mem_filter]
          refine ⟨?_, funext fun i ↦ by simp [headOf, pi, i.2]⟩
          rw [lambdaFiber, Finset.mem_filter, mem_lambdaSet, isStrictMultiRestricted_arikiShift_iff]
          have hlen : ∀ i : Fin m, diagLength (pi i) = N i := fun i ↦ by
            by_cases hi : i.1 < m - 1
            · simp only [pi, hi, ↓reduceDIte]
              exact (mem_strictBounded.mp (hh ⟨i.1, hi⟩)).2.1
            · have him : i.1 < m := i.2
              simp only [pi, hi, ↓reduceDIte]
              rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
              exact hπ.2.2
          refine ⟨⟨?_, fun i ↦ ?_, fun i hi ↦ ?_⟩, hlen⟩
          · rw [hsz_split]
            have h1 : (∑ i : Fin (m - 1), (pi ⟨i.1, by omega⟩).card) =
                ∑ i : Fin (m - 1), (h i).card :=
              Finset.sum_congr rfl fun i _ ↦ by simp [pi, i.2]
            rw [h1, hlast_pi, hπ.1]
            omega
          · by_cases hi : i.1 < m - 1
            · simp only [pi, hi, ↓reduceDIte]
              exact (mem_strictBounded.mp (hh ⟨i.1, hi⟩)).1
            · simp only [pi, hi, ↓reduceDIte]
              exact hπ.2.1
          · have hi' : i.1 < m - 1 := by omega
            rw [hlen ⟨i.1 + 1, hi⟩]
            simp only [pi, hi', ↓reduceDIte]
            exact (mem_strictBounded.mp (hh ⟨i.1, hi'⟩)).2.2
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro pi hpi
        simp only [Finset.mem_filter, lambdaFiber, mem_lambdaSet] at hpi
        have hhead_card : (∑ i : Fin (m - 1), (pi ⟨i.1, by omega⟩).card) =
            ∑ i : Fin (m - 1), (h i).card :=
          Finset.sum_congr rfl fun i _ ↦ congrArg YoungDiagram.card (congr_fun hpi.2 i)
        have hpi_sz : MultiPartition.size pi = n := hpi.1.1.1
        have hsp := hsz_split pi
        omega
    rw [hnat, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    split_ifs <;> simp
  have hsum_head : (∑ h ∈ Shead,
        (∏ i : Fin (m - 1), q ^ (h i).card) *
          (q ^ (N ⟨m - 1, by omega⟩ + 1).choose 2 /
            TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩))) =
      q ^ (∑ i : Fin m, (N i + 1).choose 2) /
        TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩) *
        ∏ i : Fin (m - 1),
          QAnalogue.qBinom q
            (N ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
            (N ⟨i.1, by omega⟩) := by
    rw [← Finset.sum_mul]
    dsimp only [Shead]
    rw [← Finset.prod_univ_sum _ (fun (_ : Fin (m - 1)) (y : YoungDiagram) ↦ q ^ y.card)]
    simp_rw [sum_strictDiagrams_bounded]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hexp : (∑ i : Fin m, (N i + 1).choose 2) =
        (∑ i : Fin (m - 1), (N ⟨i.1, by omega⟩ + 1).choose 2) +
          (N ⟨m - 1, by omega⟩ + 1).choose 2 := by
      cases m with
      | zero => omega
      | succ m' => exact Fin.sum_univ_castSucc fun i : Fin (m' + 1) ↦ (N i + 1).choose 2
    rw [hexp, pow_add]
    ring
  rw [← hsum_head]
  exact htot.congr_fun fun n ↦ hcard_eq n

omit [CompleteSpace 𝕜] in
private lemma tsum_lambdaFiber_eq_lambdaSet (a m n : ℕ) (q : 𝕜) :
    (∑' N : Fin m → ℕ, ((lambdaFiber a m N n).card : 𝕜) * q ^ n) =
      ((lambdaSet a m n).card : 𝕜) * q ^ n := by
  let S : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)
  rw [tsum_eq_sum (s := S) fun N hN ↦ ?_]
  · rw [← Finset.sum_mul, ← Nat.cast_sum]
    congr 2
    have hmaps : ∀ pi ∈ lambdaSet a m n, (fun i : Fin m ↦ diagLength (pi i)) ∈ S := by
      intro pi hpi
      rw [mem_lambdaSet] at hpi
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have h1 : diagLength (pi i) ≤ (pi i).card := by
        rw [card_eq_sum_rowLen]
        calc diagLength (pi i) = ∑ _j ∈ Finset.range (diagLength (pi i)), 1 := by simp
          _ ≤ ∑ j ∈ Finset.range (diagLength (pi i)), (pi i).rowLen j :=
              Finset.sum_le_sum fun j hj ↦
                lt_diagLength_iff_rowLen_pos.mp (Finset.mem_range.mp hj)
      have h2 : (pi i).card ≤ MultiPartition.size pi := by
        rw [MultiPartition.size_def]
        exact Finset.single_le_sum (f := fun j : Fin m ↦ (pi j).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    congr 1
    ext pi
    simp [lambdaFiber, funext_iff]
  · simp only [S, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hN
    obtain ⟨i, hi⟩ := hN
    have hemp : lambdaFiber a m N n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro pi hpi
      rw [lambdaFiber, Finset.mem_filter, mem_lambdaSet] at hpi
      have h1 : diagLength (pi i) ≤ (pi i).card := by
        rw [card_eq_sum_rowLen]
        calc diagLength (pi i) = ∑ _j ∈ Finset.range (diagLength (pi i)), 1 := by simp
          _ ≤ ∑ j ∈ Finset.range (diagLength (pi i)), (pi i).rowLen j :=
              Finset.sum_le_sum fun j hj ↦
                lt_diagLength_iff_rowLen_pos.mp (Finset.mem_range.mp hj)
      have h2 : (pi i).card ≤ MultiPartition.size pi := by
        rw [MultiPartition.size_def]
        exact Finset.single_le_sum (f := fun j : Fin m ↦ (pi j).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h3 := hpi.2 i
      omega
    simp [hemp]

omit [CompleteSpace 𝕜] in
/-- Norm-summability of the generating series $\sum_{n \ge 0} |\Lambda^{a,m}(n)| q^n$ for
$1 \le m$, $a \le m$, and $\lVert q \rVert < 1$ over any nontrivially normed field `𝕜`. -/
theorem summable_univariateGenFun {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((lambdaSet a m n).card : 𝕜) * q ^ n‖ := by
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq
  have hprod : Summable fun p : (Fin m → ℕ) × ℕ ↦
      ((lambdaFiber a m p.1 p.2).card : ℝ) * ‖q‖ ^ p.2 := by
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun N ↦ (hasSum_lambdaFiber (𝕜 := ℝ) hm hr N).summable, ?_⟩
    have hsum_real := summable_norm_fwd_shifted_multisum (𝕜 := ℝ) hm ha hr
    refine hsum_real.of_norm.congr fun N ↦ ?_
    exact (hasSum_lambdaFiber (𝕜 := ℝ) hm hr N).tsum_eq.symm
  have hsum_n : Summable fun n : ℕ ↦ ∑' N : Fin m → ℕ, ((lambdaFiber a m N n).card : ℝ) * ‖q‖ ^ n :=
    hprod.prod_symm.prod
  have hsum_real : Summable fun n : ℕ ↦ ((lambdaSet a m n).card : ℝ) * ‖q‖ ^ n :=
    hsum_n.congr fun n ↦ tsum_lambdaFiber_eq_lambdaSet a m n ‖q‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_real
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    ((Nat.norm_cast_le _).trans_eq (by rw [norm_one, mul_one]))
    (pow_nonneg (norm_nonneg q) n)

/-- $m$-fold $q$-binomial multisum representation of $\sum_{n \ge 0} |\Lambda^{a,m}(n)| q^n$
for $1 \le m$, $a \le m$, and $\lVert q \rVert < 1$. -/
theorem univariateGenFun_eq_multisum {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    univariateGenFun a m q =
      ∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) /
          TauCeti.qPochhammer q q (N ⟨m - 1, by omega⟩) *
          ∏ i : Fin (m - 1),
            QAnalogue.qBinom q
              (N ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
              (N ⟨i.1, by omega⟩) := by
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq
  have hprod_norm : Summable fun p : (Fin m → ℕ) × ℕ ↦
      ‖((lambdaFiber a m p.1 p.2).card : 𝕜) * q ^ p.2‖ := by
    have hreal : Summable fun p : (Fin m → ℕ) × ℕ ↦
        ((lambdaFiber a m p.1 p.2).card : ℝ) * ‖q‖ ^ p.2 := by
      refine (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
        ⟨fun N ↦ (hasSum_lambdaFiber (𝕜 := ℝ) hm hr N).summable, ?_⟩
      exact (summable_norm_fwd_shifted_multisum (𝕜 := ℝ) hm ha hr).of_norm.congr fun N ↦
        (hasSum_lambdaFiber (𝕜 := ℝ) hm hr N).tsum_eq.symm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hreal
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      ((Nat.norm_cast_le _).trans_eq (by rw [norm_one, mul_one]))
      (pow_nonneg (norm_nonneg q) _)
  rw [univariateGenFun_def]
  calc (∑' n : ℕ, ((lambdaSet a m n).card : 𝕜) * q ^ n)
      = ∑' n : ℕ, ∑' N : Fin m → ℕ, ((lambdaFiber a m N n).card : 𝕜) * q ^ n :=
        tsum_congr fun n ↦ (tsum_lambdaFiber_eq_lambdaSet a m n q).symm
    _ = ∑' N : Fin m → ℕ, ∑' n : ℕ, ((lambdaFiber a m N n).card : 𝕜) * q ^ n :=
        Summable.tsum_comm hprod_norm.of_norm
    _ = _ := tsum_congr fun N ↦ (hasSum_lambdaFiber hm hq N).tsum_eq

omit [CompleteSpace 𝕜] in
private lemma tsum_choose_two_mul_qBinom (q : 𝕜) (K : ℕ) :
    (∑' n : ℕ, q ^ (n + 1).choose 2 * QAnalogue.qBinom q K n) =
      TauCeti.qPochhammer (-q) q K := by
  rw [tsum_eq_sum (s := Finset.range (K + 1)) fun n hn ↦ by
      rw [QAnalogue.qBinom_eq_zero_of_lt q (by simpa [Finset.mem_range] using hn), mul_zero],
    QCalculus.qPochhammer_eq_sum_qBinom (-q) q K]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [choose_two_succ, pow_add, neg_eq_neg_one_mul, mul_pow]
  have hsign : (-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n = 1 := by
    rw [← mul_pow, show (-1 : 𝕜) * -1 = 1 by ring, one_pow]
  calc q ^ n.choose 2 * q ^ n * QAnalogue.qBinom q K n
      = ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) * q ^ n.choose 2 * QAnalogue.qBinom q K n * q ^ n := by
        rw [hsign]; ring
    _ = _ := by ring

/-- Intermediate $(m - 1)$-fold $q$-binomial multisum obtained by eliminating $N_1$ via the
finite $q$-binomial theorem for $m \ge 2$, $a \le m$, and $\lVert q \rVert < 1$. -/
theorem univariateGenFun_eq_reduced_qBinom_multisum {a m : ℕ} (hm : 2 ≤ m) (ha : a ≤ m)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    univariateGenFun a m q =
      ∑' N : Fin (m - 1) → ℕ,
        q ^ (∑ i : Fin (m - 1), (N i + 1).choose 2) *
          TauCeti.qPochhammer (-q) q (N ⟨0, by omega⟩ + if a = 1 then 1 else 0) /
          TauCeti.qPochhammer q q (N ⟨m - 2, by omega⟩) *
          ∏ j : Fin (m - 2),
            QAnalogue.qBinom q
              (N ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0)
              (N ⟨j.1, by omega⟩) := by
  rw [univariateGenFun_eq_multisum (by omega) ha hq]
  let split0 : (Fin (m - 1) → ℕ) × ℕ ≃ (Fin m → ℕ) :=
    { toFun := fun p i ↦ if hi : i.1 = 0 then p.2 else p.1 ⟨i.1 - 1, by omega⟩
      invFun := fun N ↦ (fun j ↦ N ⟨j.1 + 1, by omega⟩, N ⟨0, by omega⟩)
      left_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp) (by simp)
      right_inv := fun N ↦ funext fun i ↦ by
        by_cases hi : i.1 = 0
        · simp [hi, show (⟨0, by omega⟩ : Fin m) = i from Fin.ext hi.symm]
        · have hi' : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          simp [hi, hi'] }
  have hnorm : Summable fun p : (Fin (m - 1) → ℕ) × ℕ ↦
      ‖q ^ (∑ i : Fin m, (split0 p i + 1).choose 2) /
          TauCeti.qPochhammer q q (split0 p ⟨m - 1, by omega⟩) *
          ∏ i : Fin (m - 1),
            QAnalogue.qBinom q
              (split0 p ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
              (split0 p ⟨i.1, by omega⟩)‖ :=
    split0.summable_iff.mpr (summable_norm_fwd_shifted_multisum (by omega) ha hq)
  rw [← split0.tsum_eq,
    Summable.tsum_prod' hnorm.of_norm (fun N ↦ (hnorm.prod_factor N).of_norm)]
  refine tsum_congr fun N ↦ ?_
  have hterm : ∀ n₀ : ℕ,
      q ^ (∑ i : Fin m, (split0 (N, n₀) i + 1).choose 2) /
          TauCeti.qPochhammer q q (split0 (N, n₀) ⟨m - 1, by omega⟩) *
          (∏ i : Fin (m - 1),
            QAnalogue.qBinom q
              (split0 (N, n₀) ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
              (split0 (N, n₀) ⟨i.1, by omega⟩)) =
        (q ^ (∑ i : Fin (m - 1), (N i + 1).choose 2) /
            TauCeti.qPochhammer q q (N ⟨m - 2, by omega⟩) *
            ∏ j : Fin (m - 2),
              QAnalogue.qBinom q
                (N ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0)
                (N ⟨j.1, by omega⟩)) *
          (q ^ (n₀ + 1).choose 2 *
            QAnalogue.qBinom q (N ⟨0, by omega⟩ + if a = 1 then 1 else 0) n₀) := fun n₀ ↦ by
    have hexp : (∑ i : Fin m, (split0 (N, n₀) i + 1).choose 2) =
        (n₀ + 1).choose 2 + ∑ i : Fin (m - 1), (N i + 1).choose 2 := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [Fin.sum_univ_succ]
        exact congrArg₂ (· + ·) (by simp [split0])
          (Finset.sum_congr rfl fun i _ ↦ by simp [split0])
    have hlast : split0 (N, n₀) ⟨m - 1, by omega⟩ = N ⟨m - 2, by omega⟩ := by
      dsimp only [split0]
      rw [Equiv.coe_fn_mk, dite_eq_right (by dsimp; omega)]
      exact congrArg N (Fin.ext (by dsimp; omega))
    have hprod : (∏ i : Fin (m - 1),
          QAnalogue.qBinom q
            (split0 (N, n₀) ⟨i.1 + 1, by omega⟩ + if i.1 + 1 = a then 1 else 0)
            (split0 (N, n₀) ⟨i.1, by omega⟩)) =
        QAnalogue.qBinom q (N ⟨0, by omega⟩ + if a = 1 then 1 else 0) n₀ *
          ∏ j : Fin (m - 2),
            QAnalogue.qBinom q
              (N ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0)
              (N ⟨j.1, by omega⟩) := by
      have hm1 : (m - 2) + 1 = m - 1 := by omega
      rw [← Equiv.prod_comp (finCongr hm1), Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) (by simp [split0, eq_comm]) (Finset.prod_congr rfl fun j _ ↦ ?_)
      simp only [finCongr_apply, Fin.val_succ, Fin.val_cast, split0, Equiv.coe_fn_mk,
        Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [hexp, pow_add, hlast, hprod]
    ring
  simp_rw [hterm, tsum_mul_left, tsum_choose_two_mul_qBinom]
  ring

private lemma qPochhammer_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 :=
  QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) n

/-- Repaired $(m - 1)$-fold $q$-Pochhammer multisum representation over valid chains for
$m \ge 2$, $a \le m$, and $\lVert q \rVert < 1$, with numerator $(-q; q)_{N_2 + \delta_{a,1}}$
and non-singular differences $N_{j+1} + \delta_{j+2, a} - N_j \ge 0$. -/
theorem univariateGenFun_eq_gen1_pochhammer {a m : ℕ} (hm : 2 ≤ m) (ha : a ≤ m)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    univariateGenFun a m q =
      ∑' N : {N : Fin (m - 1) → ℕ //
          ∀ j : Fin (m - 2),
            N ⟨j.1, by omega⟩ ≤ N ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0},
        q ^ (∑ i : Fin (m - 1), (N.1 i + 1).choose 2) *
          TauCeti.qPochhammer (-q) q (N.1 ⟨0, by omega⟩ + if a = 1 then 1 else 0) *
          (if h : 2 ≤ a ∧ a ≤ m - 1 then 1 - q ^ (N.1 ⟨a - 1, by omega⟩ + 1) else 1) /
          (TauCeti.qPochhammer q q (N.1 ⟨0, by omega⟩) *
            ∏ j : Fin (m - 2),
              TauCeti.qPochhammer q q
                (N.1 ⟨j.1 + 1, by omega⟩ + (if j.1 + 2 = a then 1 else 0) -
                  N.1 ⟨j.1, by omega⟩)) := by
  rw [univariateGenFun_eq_reduced_qBinom_multisum hm ha hq]
  let P : (Fin (m - 1) → ℕ) → Prop := fun N ↦
    ∀ j : Fin (m - 2),
      N ⟨j.1, by omega⟩ ≤ N ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0
  rw [(tsum_subtype_eq_of_support_subset (s := {N | P N}) fun N hN ↦ by
    by_contra hP
    simp only [Set.mem_ofPred_eq, P, not_forall, not_le] at hP
    obtain ⟨j, hj⟩ := hP
    exact hN (by
      dsimp only
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (QAnalogue.qBinom_eq_zero_of_lt q hj),
        mul_zero])).symm]
  refine tsum_congr fun N ↦ ?_
  have hterm : ∀ j : Fin (m - 2),
      QAnalogue.qBinom q (N.1 ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0)
        (N.1 ⟨j.1, by omega⟩) =
      TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0) /
        (TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩) *
          TauCeti.qPochhammer q q
            (N.1 ⟨j.1 + 1, by omega⟩ + (if j.1 + 2 = a then 1 else 0) -
              N.1 ⟨j.1, by omega⟩)) := fun j ↦
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (N.2 j)
  have hnum : (∏ j : Fin (m - 2),
        TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0)) =
      (if h : 2 ≤ a ∧ a ≤ m - 1 then 1 - q ^ (N.1 ⟨a - 1, by omega⟩ + 1) else 1) *
        ∏ j : Fin (m - 2), TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩) := by
    by_cases ha_mid : 2 ≤ a ∧ a ≤ m - 1
    · rw [dite_eq_left ha_mid]
      let j₀ : Fin (m - 2) := ⟨a - 2, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin (m - 2) ↦ TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩))
          (Finset.mem_univ j₀)]
      have herase : (∏ j ∈ Finset.univ.erase j₀,
            TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = a then 1 else 0)) =
          ∏ j ∈ Finset.univ.erase j₀, TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hne : j.1 + 2 ≠ a := fun heq ↦
            (Finset.ne_of_mem_erase hj) (Fin.ext (by dsimp [j₀]; omega))
          simp [hne]
      have hj₀ : TauCeti.qPochhammer q q
            (N.1 ⟨j₀.1 + 1, by omega⟩ + if j₀.1 + 2 = a then 1 else 0) =
          (1 - q ^ (N.1 ⟨a - 1, by omega⟩ + 1)) *
            TauCeti.qPochhammer q q (N.1 ⟨j₀.1 + 1, by omega⟩) := by
        have hidx : (⟨j₀.1 + 1, by omega⟩ : Fin (m - 1)) = ⟨a - 1, by omega⟩ :=
          Fin.ext (by dsimp [j₀]; omega)
        simp only [show j₀.1 + 2 = a by dsimp [j₀]; omega, ↓reduceIte, hidx]
        rw [TauCeti.qPochhammer_succ, ← pow_succ', mul_comm]
      rw [herase, hj₀, mul_assoc]
    · rw [dite_eq_right ha_mid, one_mul]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [show j.1 + 2 ≠ a by omega]
  have htel : TauCeti.qPochhammer q q (N.1 ⟨0, by omega⟩) *
        (∏ j : Fin (m - 2), TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩)) =
      TauCeti.qPochhammer q q (N.1 ⟨m - 2, by omega⟩) *
        ∏ j : Fin (m - 2), TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩) := by
    have hm1 : (m - 2) + 1 = m - 1 := by omega
    have hL : TauCeti.qPochhammer q q (N.1 ⟨0, by omega⟩) *
          (∏ j : Fin (m - 2), TauCeti.qPochhammer q q (N.1 ⟨j.1 + 1, by omega⟩)) =
        ∏ i : Fin ((m - 2) + 1), TauCeti.qPochhammer q q (N.1 (finCongr hm1 i)) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hR : (∏ i : Fin ((m - 2) + 1), TauCeti.qPochhammer q q (N.1 (finCongr hm1 i))) =
        (∏ j : Fin (m - 2), TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩)) *
          TauCeti.qPochhammer q q (N.1 ⟨m - 2, by omega⟩) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hL, hR, mul_comm]
  have hne0 : TauCeti.qPochhammer q q (N.1 ⟨0, by omega⟩) ≠ 0 := qPochhammer_self_ne_zero hq _
  have hnelast : TauCeti.qPochhammer q q (N.1 ⟨m - 2, by omega⟩) ≠ 0 :=
    qPochhammer_self_ne_zero hq _
  have hnep1 : (∏ j : Fin (m - 2), TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ qPochhammer_self_ne_zero hq _
  have hnep2 : (∏ j : Fin (m - 2), TauCeti.qPochhammer q q
      (N.1 ⟨j.1 + 1, by omega⟩ + (if j.1 + 2 = a then 1 else 0) - N.1 ⟨j.1, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ qPochhammer_self_ne_zero hq _
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    hnum]
  by_cases ha_mid : 2 ≤ a ∧ a ≤ m - 1
  · simp only [ha_mid, and_self, ↓reduceDIte]
    field_simp [hne0, hnelast, hnep1, hnep2]
    linear_combination
      (q ^ (∑ i : Fin (m - 1), (N.1 i + 1).choose 2) *
        TauCeti.qPochhammer (-q) q (N.1 ⟨0, by omega⟩ + if a = 1 then 1 else 0) *
        (1 - q ^ (N.1 ⟨a - 1, by omega⟩ + 1))) * htel
  · simp only [ha_mid, ↓reduceDIte]
    field_simp [hne0, hnelast, hnep1, hnep2]
    linear_combination
      (q ^ (∑ i : Fin (m - 1), (N.1 i + 1).choose 2) *
        TauCeti.qPochhammer (-q) q (N.1 ⟨0, by omega⟩ + if a = 1 then 1 else 0)) * htel

/-- Index-reversed $m$-fold $q$-binomial multisum representation of
$\sum_{n \ge 0} |\Lambda^{a,m}(n)| q^n$ for $1 \le m$, $a \le m$, and $\lVert q \rVert < 1$,
obtained via $i \mapsto m + 1 - i$. -/
theorem univariateGenFun_eq_rev_multisum {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    univariateGenFun a m q =
      ∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1),
            QAnalogue.qBinom q
              (N ⟨j.1, by omega⟩ + if j.1 + 1 = m - a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩) := by
  rw [univariateGenFun_eq_multisum hm ha hq, ← (revFinVec m).tsum_eq]
  exact tsum_congr fun N ↦ rev_multisum_term_eq hm ha q N

end GeneralLambdaMultisum

end Papers.arxiv_2209_07713
