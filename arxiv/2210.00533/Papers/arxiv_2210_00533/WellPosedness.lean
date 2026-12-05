module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rony Bou Rouphael, Maël Le Treust,
   "Strategic Communication via Cascade Multiple-Description Network", arXiv:2210.00533 (v1),
   https://arxiv.org/abs/2210.00533. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00533.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Well-Posedness, Sound Converse Marginals, Non-Vacuity, and Binary Posteriors

This module establishes the sound structural results of Rony Bou Rouphael and Maël Le Treust,
"Strategic Communication via Cascade Multiple-Description Network" (`arXiv:2210.00533v1`):

1. Boundedness and non-emptiness of decoder best-response sets (Definitions 1–3).
2. The sound marginal and Markov chain properties $U \multimap W_1 \multimap W_2$ of Lemma 1,
   together with the exact expectation identity under the unfactorized converse joint PMF.
3. Unconditional standing-hypothesis non-vacuity witnesses for the Stackelberg game.
4. Exact Bayes' rule identities and independence under $\alpha + \beta = 1$ in Section VII.
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

/-! ## Section II–IV: Boundedness and Non-Emptiness of Best-Response Sets -/

/-- If the single-letter cost `c` is everywhere nonnegative, then `longRunCost` is nonnegative. -/
theorem longRunCost_nonneg_of_nonneg {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c : U → V → ℝ) (hc : ∀ u v, 0 ≤ c u v) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    0 ≤ longRunCost n P_U c σ μ τ := by
  rw [longRunCost_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  refine mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) ?_)
  exact Finset.sum_nonneg fun t _ ↦ hc (u t) (v t)

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)] at hr
  exact hr

/-- If the single-letter cost `c` is bounded above by `M` and `0 < n`, then `longRunCost ≤ M`. -/
theorem longRunCost_le_of_le {U V : Type*} [Fintype U] [Fintype V] {n : ℕ} (hn : 0 < n)
    (P_U : PMF U) (c : U → V → ℝ) {M : ℝ} (hc : ∀ u v, c u v ≤ M) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    longRunCost n P_U c σ μ τ ≤ M := by
  rw [longRunCost_def]
  have havg : ∀ (u : Fin n → U) (v : Fin n → V),
      (1 / (n : ℝ)) * ∑ t : Fin n, c (u t) (v t) ≤ M := by
    intro u v
    rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
    calc
      ∑ t : Fin n, c (u t) (v t) ≤ ∑ _t : Fin n, M :=
        Finset.sum_le_sum fun t _ ↦ hc (u t) (v t)
      _ = (n : ℝ) * M := by simp
  have hsum_one :
      ∑ u : Fin n → U, ∑ v : Fin n → V, (jointSourceActionPMF P_U σ μ τ (u, v)).toReal = 1 := by
    have hprod := Fintype.sum_prod_type
      (fun p : (Fin n → U) × (Fin n → V) ↦ (jointSourceActionPMF P_U σ μ τ p).toReal)
    rw [← hprod]
    exact pmf_sum_toReal_eq_one (jointSourceActionPMF P_U σ μ τ)
  calc
    ∑ u : Fin n → U, ∑ v : Fin n → V,
        (jointSourceActionPMF P_U σ μ τ (u, v)).toReal *
          ((1 / (n : ℝ)) * ∑ t : Fin n, c (u t) (v t))
      ≤ ∑ u : Fin n → U, ∑ v : Fin n → V,
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal * M :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (havg u v) ENNReal.toReal_nonneg
    _ = (∑ u : Fin n → U, ∑ v : Fin n → V,
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal) * M := by
        simp_rw [← Finset.sum_mul]
    _ = M := by rw [hsum_one, one_mul]

private lemma exists_pure_minimizer {A B : Type*} [Fintype B] [Nonempty B]
    (score : A → B → ℝ) :
    ∃ f : A → B, ∀ a (q : PMF B),
      ∑ b : B, ((PMF.pure (f a)) b).toReal * score a b ≤ ∑ b : B, (q b).toReal * score a b := by
  classical
  have hmin : ∀ a : A, ∃ bstar : B, ∀ b : B, score a bstar ≤ score a b := fun a ↦ by
    obtain ⟨bstar, _, hb⟩ := Finset.exists_min_image Finset.univ (score a) Finset.univ_nonempty
    exact ⟨bstar, fun b ↦ hb b (Finset.mem_univ b)⟩
  choose f hf using hmin
  refine ⟨f, fun a q ↦ ?_⟩
  rw [Finset.sum_eq_single (f a) (fun b _ hb ↦ by simp [PMF.pure_apply, hb])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  calc
    score a (f a) = (∑ b : B, (q b).toReal) * score a (f a) := by
      rw [pmf_sum_toReal_eq_one q, one_mul]
    _ = ∑ b : B, (q b).toReal * score a (f a) := Finset.sum_mul ..
    _ ≤ ∑ b : B, (q b).toReal * score a b :=
      Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hf a b) ENNReal.toReal_nonneg

/-- The block decoder best-response set $\mathbb{A}_3(\sigma, \mu)$ is nonempty whenever `V` is
nonempty and `0 < n`. -/
theorem decoderBestResponse_nonempty {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    {n : ℕ} (_hn : 0 < n) (P_U : PMF U) (c₃ : U → V → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂) :
    (decoderBestResponse n P_U c₃ σ μ).Nonempty := by
  classical
  let weight : (Fin n → U) → Fin (msgCard n R₂) → ℝ := fun u m₂ ↦
    ∑ m₁ : Fin (msgCard n R₁), ((∏ t : Fin n, P_U (u t)) * σ u m₁ * μ m₁ m₂).toReal
  let score : Fin (msgCard n R₂) → (Fin n → V) → ℝ := fun m₂ v ↦
    ∑ u : Fin n → U, weight u m₂ * ((1 / (n : ℝ)) * ∑ t : Fin n, c₃ (u t) (v t))
  have hdecomp : ∀ τ : DecoderStrategy V n R₂,
      longRunCost n P_U c₃ σ μ τ =
        ∑ m₂ : Fin (msgCard n R₂), ∑ v : Fin n → V, (τ m₂ v).toReal * score m₂ v := by
    intro τ
    rw [longRunCost_def]
    have hterm : ∀ (u : Fin n → U) (v : Fin n → V),
        (jointSourceActionPMF P_U σ μ τ (u, v)).toReal *
          ((1 / (n : ℝ)) * ∑ t : Fin n, c₃ (u t) (v t)) =
          ∑ m₂ : Fin (msgCard n R₂),
            (τ m₂ v).toReal * (weight u m₂ * ((1 / (n : ℝ)) * ∑ t : Fin n, c₃ (u t) (v t))) := by
      intro u v
      rw [jointSourceActionPMF_apply, Finset.sum_comm]
      have hne : ∀ m₂ ∈ (Finset.univ : Finset (Fin (msgCard n R₂))),
          (∑ m₁ : Fin (msgCard n R₁), (∏ t : Fin n, P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v) ≠
            ∞ := fun m₂ _ ↦
        ENNReal.sum_ne_top.mpr fun m₁ _ ↦
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
            (ENNReal.prod_ne_top fun t _ ↦ P_U.apply_ne_top (u t))
            ((σ u).apply_ne_top m₁)) ((μ m₁).apply_ne_top m₂)) ((τ m₂).apply_ne_top v)
      rw [ENNReal.toReal_sum hne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hmul :
          (∑ m₁ : Fin (msgCard n R₁), (∏ t : Fin n, P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal =
            weight u m₂ * (τ m₂ v).toReal := by
        have hterm1 :
            (∑ m₁ : Fin (msgCard n R₁), ((∏ t : Fin n,
              P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal) =
            ∑ m₁ : Fin (msgCard n R₁),
              ((∏ t : Fin n, P_U (u t)) * σ u m₁ * μ m₁ m₂).toReal * (τ m₂ v).toReal :=
          Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
        have hne : ∀ m₁ ∈ (Finset.univ : Finset (Fin (msgCard n R₁))),
            (∏ t : Fin n, P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v ≠ ∞ := fun m₁ _ ↦
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
            (ENNReal.prod_ne_top fun t _ ↦ P_U.apply_ne_top (u t))
            ((σ u).apply_ne_top m₁)) ((μ m₁).apply_ne_top m₂)) ((τ m₂).apply_ne_top v)
        rw [ENNReal.toReal_sum hne, hterm1, ← Finset.sum_mul]
      rw [hmul]
      ring
    simp_rw [hterm]
    have hswap : ∀ u : Fin n → U,
        (∑ v : Fin n → V, ∑ m₂ : Fin (msgCard n R₂),
          (τ m₂ v).toReal * (weight u m₂ * ((1 / (n : ℝ)) * ∑ t : Fin n, c₃ (u t) (v t)))) =
        ∑ m₂ : Fin (msgCard n R₂), ∑ v : Fin n → V,
          (τ m₂ v).toReal * (weight u m₂ * ((1 / (n : ℝ)) * ∑ t : Fin n, c₃ (u t) (v t))) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [← Finset.mul_sum, score]
  obtain ⟨vstar, hvstar⟩ := exists_pure_minimizer score
  refine ⟨fun m₂ ↦ PMF.pure (vstar m₂), ?_⟩
  rw [mem_decoderBestResponse_iff]
  intro τ'
  rw [hdecomp, hdecomp]
  exact Finset.sum_le_sum fun m₂ _ ↦ hvstar m₂ (τ' m₂)

/-- The single-letter cooperative decoder best-response set $\mathbb{Q}_3^c(\mathcal{Q}_{W_2|U})$
is nonempty whenever `V` is nonempty. -/
theorem cooperativeDecoderBR_nonempty {U W₂ V : Type*} [Fintype U] [Fintype W₂] [Fintype V]
    [Nonempty V] (P_U : PMF U) (c₃ : U → V → ℝ) (Q_W2 : DiscreteChannel U W₂) :
    (cooperativeDecoderBR P_U c₃ Q_W2).Nonempty := by
  classical
  let score : W₂ → V → ℝ := fun w₂ v ↦
    ∑ u : U, (P_U u).toReal * (Q_W2 u w₂).toReal * c₃ u v
  have hdecomp : ∀ Q_V : DiscreteChannel W₂ V,
      twoStepExpectedCost P_U c₃ Q_W2 Q_V =
        ∑ w₂ : W₂, ∑ v : V, (Q_V w₂ v).toReal * score w₂ v := by
    intro Q_V
    rw [twoStepExpectedCost_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [score, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  obtain ⟨vstar, hvstar⟩ := exists_pure_minimizer score
  refine ⟨fun w₂ ↦ PMF.pure (vstar w₂), ?_⟩
  rw [mem_cooperativeDecoderBR_iff]
  intro Q_V'
  rw [hdecomp, hdecomp]
  exact Finset.sum_le_sum fun w₂ _ ↦ hvstar w₂ (Q_V' w₂)

/-- The single-letter unconstrained decoder best-response set
$\mathbb{Q}_3(\mathcal{Q}_{W_1|U}, \mathcal{Q}_{W_2|W_1})$ is nonempty whenever `V` is
nonempty. -/
theorem unconstrainedDecoderBR_nonempty {U W₁ W₂ V : Type*} [Fintype U] [Fintype W₁]
    [Fintype W₂] [Fintype V] [Nonempty V] (P_U : PMF U) (c₃ : U → V → ℝ)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂) :
    (unconstrainedDecoderBR P_U c₃ Q_W1 Q_W2).Nonempty := by
  classical
  let score : W₂ → V → ℝ := fun w₂ v ↦
    ∑ u : U, ∑ w₁ : W₁, (P_U u).toReal * (Q_W1 u w₁).toReal * (Q_W2 w₁ w₂).toReal * c₃ u v
  have hdecomp : ∀ Q_V : DiscreteChannel W₂ V,
      threeStepExpectedCost P_U c₃ Q_W1 Q_W2 Q_V =
        ∑ w₂ : W₂, ∑ v : V, (Q_V w₂ v).toReal * score w₂ v := by
    intro Q_V
    rw [threeStepExpectedCost_def]
    have hstep : ∀ u : U,
        (∑ w₁ : W₁, ∑ w₂ : W₂, ∑ v : V,
          (P_U u).toReal * (Q_W1 u w₁).toReal * (Q_W2 w₁ w₂).toReal * (Q_V w₂ v).toReal *
            c₃ u v) =
        ∑ w₂ : W₂, ∑ v : V, ∑ w₁ : W₁,
          (Q_V w₂ v).toReal *
            ((P_U u).toReal * (Q_W1 u w₁).toReal * (Q_W2 w₁ w₂).toReal * c₃ u v) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w₁ _ ↦ by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [score, Finset.mul_sum]
  obtain ⟨vstar, hvstar⟩ := exists_pure_minimizer score
  refine ⟨fun w₂ ↦ PMF.pure (vstar w₂), ?_⟩
  rw [mem_unconstrainedDecoderBR_iff]
  intro Q_V'
  rw [hdecomp, hdecomp]
  exact Finset.sum_le_sum fun w₂ _ ↦ hvstar w₂ (Q_V' w₂)

/-! ## Section IV.B: Sound Parts of Lemma 1 and Converse Cost Identity -/

private lemma tsum_pi_eval {U : Type*} (P_U : PMF U) {n : ℕ} [NeZero n]
    (t : Fin n) (u₀ : U) :
    (∑' u : Fin n → U,
      @ite ℝ≥0∞ (u₀ = u t) (Classical.propDecidable _) (∏ s : Fin n, P_U (u s)) 0) = P_U u₀ := by
  classical
  have hpi : (PMF.pi (fun _ : Fin n ↦ P_U)).map (fun u ↦ u t) = P_U := by
    have hne : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos n)).symm⟩
    rcases hne with ⟨m, rfl⟩
    ext x
    rw [PMF.map_apply]
    let e := (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ U) t).symm
    let f : U × (Fin m → U) → ℝ≥0∞ := fun q ↦
      if x = q.1 then P_U q.1 * PMF.pi (fun _ : Fin m ↦ P_U) q.2 else 0
    have heq : ∀ u : Fin (m + 1) → U,
        (if x = u t then PMF.pi (fun _ : Fin (m + 1) ↦ P_U) u else 0) = f (e u) := by
      intro u
      have hu : Fin.insertNth (α := fun _ ↦ U) t (e u).1 (e u).2 = u :=
        (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ U) t).apply_symm_apply u
      have hut : u t = (e u).1 := by
        calc
          u t = Fin.insertNth (α := fun _ ↦ U) t (e u).1 (e u).2 t := by rw [hu]
          _ = (e u).1 := Fin.insertNth_apply_same (α := fun _ ↦ U) t (e u).1 (e u).2
      have hus : ∀ j : Fin m, u (t.succAbove j) = (e u).2 j := fun j ↦ by
        calc
          u (t.succAbove j) =
              Fin.insertNth (α := fun _ ↦ U) t (e u).1 (e u).2 (t.succAbove j) := by rw [hu]
          _ = (e u).2 j := Fin.insertNth_apply_succAbove (α := fun _ ↦ U) t (e u).1 (e u).2 j
      rw [hut]
      dsimp only [f]
      split_ifs
      · rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succAbove (fun s ↦ P_U (u s)) t, hut]
        exact congrArg (P_U (e u).1 * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [hus j])
      · rfl
    simp_rw [heq]
    rw [e.tsum_eq, _root_.tsum_prod']
    have hcol : ∀ a : U,
        (∑' g : Fin m → U, f (a, g)) = if x = a then P_U a else 0 := fun a ↦ by
      dsimp only [f]
      split_ifs
      · rw [ENNReal.tsum_mul_left, (PMF.pi (fun _ : Fin m ↦ P_U)).tsum_coe, mul_one]
      · simp
    simp_rw [hcol, eq_comm (a := x)]
    exact tsum_ite_eq x P_U
  have hval := congrFun (congrArg DFunLike.coe hpi) u₀
  rw [PMF.map_apply] at hval
  have hπ : ∀ u : Fin n → U, PMF.pi (fun _ : Fin n ↦ P_U) u = ∏ s : Fin n, P_U (u s) :=
    fun _ ↦ PMF.pi_apply _ _
  rw [← hval]
  refine tsum_congr fun u ↦ ?_
  by_cases hx : u₀ = u t
  · simp [hx, hπ u]
  · simp [hx]

private lemma tsum_jointBlockPMF_snd {U V : Type*} (P_U : PMF U) {n : ℕ} {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂) (τ : DecoderStrategy V n R₂)
    (u : Fin n → U) :
    (∑' rest : Fin (msgCard n R₁) × Fin (msgCard n R₂) × (Fin n → V),
      jointBlockPMF P_U σ μ τ (u, rest)) = ∏ s : Fin n, P_U (u s) := by
  rw [_root_.tsum_prod']
  have h1 : ∀ m₁ : Fin (msgCard n R₁),
      (∑' p : Fin (msgCard n R₂) × (Fin n → V),
        jointBlockPMF P_U σ μ τ (u, m₁, p.1, p.2)) =
      (∏ s : Fin n, P_U (u s)) * σ u m₁ := fun m₁ ↦ by
    rw [_root_.tsum_prod']
    have h2 : ∀ m₂ : Fin (msgCard n R₂),
        (∑' v : Fin n → V, jointBlockPMF P_U σ μ τ (u, m₁, m₂, v)) =
        (∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ := fun m₂ ↦ by
      simp_rw [jointBlockPMF_apply, ENNReal.tsum_mul_left, (τ m₂).tsum_coe, mul_one]
    simp_rw [h2, ENNReal.tsum_mul_left, (μ m₁).tsum_coe, mul_one]
  simp_rw [h1, ENNReal.tsum_mul_left, (σ u).tsum_coe, mul_one]

/-- The first marginal of `converseJointPMF P_U σ μ τ` equals the source distribution `P_U`
(sound marginal claim of Lemma 1, `main.tex:679`). -/
theorem converseJointPMF_map_fst {U V : Type*} (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    (converseJointPMF P_U σ μ τ).map Prod.fst = P_U := by
  classical
  ext u₀
  rw [converseJointPMF_def, PMF.map_bind, PMF.bind_apply, _root_.tsum_prod']
  have hinner : ∀ (u : Fin n → U) (rest : Fin (msgCard n R₁) × Fin (msgCard n R₂) × (Fin n → V)),
      (((PMF.uniformFintype (Fin n)).map fun t ↦ (u t, (rest.1, t), rest.2.1, rest.2.2 t)).map
        Prod.fst) u₀ =
      ∑' t : Fin n, PMF.uniformFintype (Fin n) t * (if u₀ = u t then 1 else 0) := by
    intro u rest
    rw [PMF.map_comp, PMF.map_apply]
    refine tsum_congr fun t ↦ ?_
    simp
  simp_rw [hinner]
  have hrest : ∀ u : Fin n → U,
      (∑' rest : Fin (msgCard n R₁) × Fin (msgCard n R₂) × (Fin n → V),
        jointBlockPMF P_U σ μ τ (u, rest) *
          ∑' t : Fin n, PMF.uniformFintype (Fin n) t * (if u₀ = u t then 1 else 0)) =
      ∑' t : Fin n, PMF.uniformFintype (Fin n) t *
        (if u₀ = u t then ∏ s : Fin n, P_U (u s) else 0) := fun u ↦ by
    rw [ENNReal.tsum_mul_right, tsum_jointBlockPMF_snd, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    split_ifs <;> simp [mul_comm]
  simp_rw [hrest]
  rw [tsum_comm]
  have ht : ∀ t : Fin n,
      (∑' u : Fin n → U, PMF.uniformFintype (Fin n) t *
        (if u₀ = u t then ∏ s : Fin n, P_U (u s) else 0)) =
      PMF.uniformFintype (Fin n) t * P_U u₀ := fun t ↦ by
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact tsum_pi_eval P_U t u₀
  simp_rw [ht, ENNReal.tsum_mul_right, (PMF.uniformFintype (Fin n)).tsum_coe, one_mul]

private lemma converseJointPMF_apply_exact {U V : Type*}
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂)
    (u₀ : U) (m₁ : Fin (msgCard n R₁)) (t : Fin n) (m₂ : Fin (msgCard n R₂)) (v₀ : V) :
    converseJointPMF P_U σ μ τ (u₀, (m₁, t), m₂, v₀) =
      (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ * μ m₁ m₂ *
        (∑' u : Fin n → U,
          @ite ℝ≥0∞ (u₀ = u t) (Classical.propDecidable _) ((∏ s : Fin n, P_U (u s)) * σ u m₁) 0) *
        (∑' v : Fin n → V,
          @ite ℝ≥0∞ (v₀ = v t) (Classical.propDecidable _) (τ m₂ v) 0) := by
  classical
  rw [converseJointPMF_def, PMF.bind_apply, _root_.tsum_prod']
  have h1 : ∀ u : Fin n → U,
      (∑' rest : Fin (msgCard n R₁) × Fin (msgCard n R₂) × (Fin n → V),
        jointBlockPMF P_U σ μ τ (u, rest) *
          ((PMF.uniformFintype (Fin n)).map fun s ↦
            (u s, (rest.1, s), rest.2.1, rest.2.2 s)) (u₀, (m₁, t), m₂, v₀)) =
      (if u₀ = u t then (∏ s : Fin n, P_U (u s)) * σ u m₁ else 0) *
        ((Fintype.card (Fin n) : ℝ≥0∞)⁻¹ * μ m₁ m₂ *
          ∑' v : Fin n → V, if v₀ = v t then τ m₂ v else 0) := by
    intro u
    rw [_root_.tsum_prod', tsum_eq_single m₁]
    · rw [_root_.tsum_prod', tsum_eq_single m₂]
      · have hv : ∀ v : Fin n → V,
            ((PMF.uniformFintype (Fin n)).map fun s ↦ (u s, (m₁, s), m₂, v s))
              (u₀, (m₁, t), m₂, v₀) =
            if u₀ = u t ∧ v₀ = v t then (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ else 0 := fun v ↦ by
          rw [PMF.map_apply, tsum_eq_single t]
          · by_cases huv : u₀ = u t ∧ v₀ = v t
            · simp [huv, PMF.uniformFintype_apply]
            · have hne : (u₀, (m₁, t), m₂, v₀) ≠ (u t, (m₁, t), m₂, v t) := fun h ↦
                huv ⟨congrArg Prod.fst h, congrArg (fun z ↦ z.2.2.2) h⟩
              simp [huv, hne]
          · intro s hs
            have hne : (u₀, (m₁, t), m₂, v₀) ≠ (u s, (m₁, s), m₂, v s) := fun h ↦
              hs (congrArg (fun z ↦ z.2.1.2) h).symm
            simp [hne]
        simp_rw [hv, jointBlockPMF_apply]
        by_cases hu : u₀ = u t
        · simp only [hu, true_and, ite_true]
          have hterm : ∀ v : Fin n → V,
              (∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v *
                (if v₀ = v t then (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ else 0) =
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * ((Fintype.card (Fin n) : ℝ≥0∞)⁻¹ * μ m₁ m₂)) *
                (if v₀ = v t then τ m₂ v else 0) := fun v ↦ by split_ifs <;> ring
          simp_rw [hterm, ENNReal.tsum_mul_left]
          ring
        · simp [hu]
      · intro m₂' hm₂'
        exact tsum_eq_zero_iff.mpr fun v ↦ by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
          · simp
          · intro s
            have hne : (u₀, (m₁, t), m₂, v₀) ≠ (u s, (m₁, s), m₂', v s) := fun h ↦
              hm₂' (congrArg (fun z ↦ z.2.2.1) h).symm
            simp [hne]
    · intro m₁' hm₁'
      exact tsum_eq_zero_iff.mpr fun rest' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
        · simp
        · intro s
          have hne : (u₀, (m₁, t), m₂, v₀) ≠ (u s, (m₁', s), rest'.1, rest'.2 s) := fun h ↦
            hm₁' (congrArg (fun z ↦ z.2.1.1) h).symm
          simp [hne]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_right]
  ring

/-- The Markov chain $U \multimap W_1 \multimap W_2$ holds for `converseJointPMF`
(the sound Markov chain claim of Lemma 1, `main.tex:681`). -/
theorem converseJointPMF_markov_U_W1_W2 {U V : Type*}
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    IsPMFMarkovChain ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.1, x.2.1, x.2.2.1)) := by
  classical
  rw [isPMFMarkovChain_iff]
  rintro u₀ ⟨m₁, t⟩ m₂
  let π := (converseJointPMF P_U σ μ τ).map fun x ↦ (x.1, x.2.1, x.2.2.1)
  let A : ℝ≥0∞ := ∑' u : Fin n → U, if u₀ = u t then (∏ s : Fin n, P_U (u s)) * σ u m₁ else 0
  let B : ℝ≥0∞ := ∑' u : Fin n → U, (∏ s : Fin n, P_U (u s)) * σ u m₁
  let C : ℝ≥0∞ := (Fintype.card (Fin n) : ℝ≥0∞)⁻¹
  have hpi_all : ∀ u' m₂',
      π (u', (m₁, t), m₂') =
        C * μ m₁ m₂' *
          ∑' u : Fin n → U, if u' = u t then (∏ s : Fin n, P_U (u s)) * σ u m₁ else 0 := by
    intro u' m₂'
    rw [PMF.map_apply, _root_.tsum_prod', tsum_eq_single u']
    · rw [_root_.tsum_prod', tsum_eq_single (m₁, t)]
      · rw [_root_.tsum_prod', tsum_eq_single m₂']
        · simp only [ite_true, converseJointPMF_apply_exact, ENNReal.tsum_mul_left]
          have hv : (∑' v₀ : V, ∑' v : Fin n → V, if v₀ = v t then τ m₂' v else 0) = 1 := by
            rw [tsum_comm]
            simp_rw [tsum_ite_eq]
            exact (τ m₂').tsum_coe
          convert mul_one (C * μ m₁ m₂' *
            ∑' u : Fin n → U, if u' = u t then (∏ s : Fin n, P_U (u s)) * σ u m₁ else 0) using 2
        · intro m₂'' hm₂''
          exact tsum_eq_zero_iff.mpr fun v₀ ↦ by
            have hne : (u', (m₁, t), m₂') ≠ (u', (m₁, t), m₂'') := fun h ↦
              hm₂'' (congrArg (fun z ↦ z.2.2) h).symm
            simp [hne]
      · intro w₁' hw₁'
        exact tsum_eq_zero_iff.mpr fun rest ↦ by
          have hne : (u', (m₁, t), m₂') ≠ (u', w₁', rest.1) := fun h ↦
            hw₁' (congrArg (fun z ↦ z.2.1) h).symm
          simp [hne]
    · intro u'' hu''
      exact tsum_eq_zero_iff.mpr fun rest ↦ by
        have hne : (u', (m₁, t), m₂') ≠ (u'', rest.1, rest.2.1) := fun h ↦
          hu'' (congrArg Prod.fst h).symm
        simp [hne]
  have h12 : (π.map fun z ↦ (z.1, z.2.1)) (u₀, (m₁, t)) = C * A := by
    rw [PMF.map_apply, _root_.tsum_prod', tsum_eq_single u₀]
    · rw [_root_.tsum_prod', tsum_eq_single (m₁, t)]
      · simp_rw [ite_true]
        have hterm12 : ∀ m₂' : Fin (msgCard n R₂),
            π (u₀, (m₁, t), m₂') = (C * A) * μ m₁ m₂' := fun m₂' ↦ by
          rw [hpi_all u₀ m₂']
          ring
        simp_rw [hterm12, ENNReal.tsum_mul_left, (μ m₁).tsum_coe, mul_one]
      · intro w₁' hw₁'
        exact tsum_eq_zero_iff.mpr fun m₂' ↦ by
          have hne : (u₀, (m₁, t)) ≠ (u₀, w₁') := fun h ↦ hw₁' (congrArg Prod.snd h).symm
          simp [hne]
    · intro u' hu'
      exact tsum_eq_zero_iff.mpr fun rest ↦ by
        have hne : (u₀, (m₁, t)) ≠ (u', rest.1) := fun h ↦ hu' (congrArg Prod.fst h).symm
        simp [hne]
  have hsumA :
      (∑' u' : U, ∑' u : Fin n → U, if u' = u t then (∏ s : Fin n, P_U (u s)) * σ u m₁ else 0) =
        B := by
    rw [tsum_comm]
    simp_rw [tsum_ite_eq]
    rfl
  have h23 : (π.map fun z ↦ (z.2.1, z.2.2)) ((m₁, t), m₂) = C * μ m₁ m₂ * B := by
    rw [PMF.map_apply, _root_.tsum_prod']
    trans (∑' u' : U, π (u', (m₁, t), m₂))
    · refine tsum_congr fun u' ↦ ?_
      rw [tsum_eq_single ((m₁, t), m₂)]
      · simp
      · intro rest hrest
        split_ifs with heq
        · exact absurd heq.symm hrest
        · rfl
    · simp_rw [hpi_all _ m₂, ENNReal.tsum_mul_left, hsumA]
  have h2 : (π.map fun z ↦ z.2.1) (m₁, t) = C * B := by
    rw [PMF.map_apply, _root_.tsum_prod']
    trans (∑' u' : U, ∑' m₂' : Fin (msgCard n R₂), π (u', (m₁, t), m₂'))
    · refine tsum_congr fun u' ↦ ?_
      rw [_root_.tsum_prod', tsum_eq_single (m₁, t)]
      · simp
      · intro w₁' hw₁'
        refine tsum_eq_zero_iff.mpr fun m₂' ↦ ?_
        split_ifs with heq
        · exact absurd heq.symm hw₁'
        · rfl
    · have hinner2 : ∀ u' : U,
          (∑' m₂' : Fin (msgCard n R₂), π (u', (m₁, t), m₂')) =
          C * (∑' u : Fin n → U, if u' = u t then (∏ s : Fin n, P_U (u s)) * σ u m₁ else 0) :=
        fun u' ↦ by
          simp_rw [hpi_all u', ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, (μ m₁).tsum_coe,
            mul_one]
      simp_rw [hinner2, ENNReal.tsum_mul_left, hsumA]
  change π (u₀, (m₁, t), m₂) * (π.map fun z ↦ z.2.1) (m₁, t) =
    (π.map fun z ↦ (z.1, z.2.1)) (u₀, (m₁, t)) * (π.map fun z ↦ (z.2.1, z.2.2)) ((m₁, t), m₂)
  rw [hpi_all u₀ m₂, h2, h12, h23]
  ring

/-- The long-run cost $c^n(\sigma, \mu, \tau)$ equals the expectation of $c(U, V)$ under the
unfactorized converse joint distribution `converseJointPMF P_U σ μ τ`. -/
theorem longRunCost_eq_converseJointPMF_expectation {U V : Type*} [Fintype U] [Fintype V]
    (P_U : PMF U) (c : U → V → ℝ) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    longRunCost n P_U c σ μ τ =
      ∑ x : U × (Fin (msgCard n R₁) × Fin n) × Fin (msgCard n R₂) × V,
        (converseJointPMF P_U σ μ τ x).toReal * c x.1 x.2.2.2 := by
  classical
  rw [longRunCost_def]
  have hinner : ∀ (u₀ : U) (v₀ : V),
      (∑ w₁ : Fin (msgCard n R₁) × Fin n, ∑ m₂ : Fin (msgCard n R₂),
        (converseJointPMF P_U σ μ τ (u₀, w₁, m₂, v₀)).toReal) =
      ∑ t : Fin n, (1 / (n : ℝ)) *
        ∑ u : Fin n → U, ∑ v : Fin n → V,
          (if u t = u₀ ∧ v t = v₀ then
            (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
          else 0) := by
    intro u₀ v₀
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : ∀ m₁ m₂,
        (converseJointPMF P_U σ μ τ (u₀, (m₁, t), m₂, v₀)).toReal =
          (1 / (n : ℝ)) *
            ∑ u : Fin n → U, ∑ v : Fin n → V,
              (if u t = u₀ ∧ v t = v₀ then
                ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
              else 0) := by
      intro m₁ m₂
      rw [converseJointPMF_apply_exact, tsum_fintype, tsum_fintype]
      have hneU : ∀ u ∈ (Finset.univ : Finset (Fin n → U)),
          (@ite ℝ≥0∞ (u₀ = u t) (Classical.propDecidable _)
            ((∏ s : Fin n, P_U (u s)) * σ u m₁) 0) ≠ ∞ := fun u _ ↦ by
        split_ifs
        · exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun s _ ↦ P_U.apply_ne_top (u s))
            ((σ u).apply_ne_top m₁)
        · exact ENNReal.zero_ne_top
      have hneV : ∀ v ∈ (Finset.univ : Finset (Fin n → V)),
          (@ite ℝ≥0∞ (v₀ = v t) (Classical.propDecidable _) (τ m₂ v) 0) ≠ ∞ := fun v _ ↦ by
        split_ifs
        · exact (τ m₂).apply_ne_top v
        · exact ENNReal.zero_ne_top
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Fintype.card_fin, one_div,
        ENNReal.toReal_sum hneU, ENNReal.toReal_sum hneV]
      by_cases hμ : (μ m₁ m₂).toReal = 0
      · have h0 : ∀ u v, ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal = 0 :=
          fun u v ↦ by simp [ENNReal.toReal_mul, hμ]
        simp [hμ, h0]
      · have hprod :
            (∑ u : Fin n → U,
              (@ite ℝ≥0∞ (u₀ = u t) (Classical.propDecidable _)
                ((∏ s : Fin n, P_U (u s)) * σ u m₁) 0).toReal) *
              (∑ v : Fin n → V,
                (@ite ℝ≥0∞ (v₀ = v t) (Classical.propDecidable _) (τ m₂ v) 0).toReal) =
            ∑ u : Fin n → U, ∑ v : Fin n → V,
              (if u t = u₀ ∧ v t = v₀ then
                ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal /
                  (μ m₁ m₂).toReal
              else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hu : u t = u₀ <;> by_cases hv : v t = v₀
          · have hu' : u₀ = u t := hu.symm
            have hv' : v₀ = v t := hv.symm
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu' h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hv' h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu, hv⟩ h)]
            simp only [ENNReal.toReal_mul]
            field_simp [hμ]
          · have hv' : ¬ v₀ = v t := fun h ↦ hv h.symm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv'), ENNReal.toReal_zero, mul_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hv)]
          · have hu' : ¬ u₀ = u t := fun h ↦ hu h.symm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu'), ENNReal.toReal_zero, zero_mul,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hu)]
          · have hu' : ¬ u₀ = u t := fun h ↦ hu h.symm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu'), ENNReal.toReal_zero, zero_mul,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hu)]
        calc
          (n : ℝ)⁻¹ * (μ m₁ m₂).toReal *
              (∑ u : Fin n → U,
                (@ite ℝ≥0∞ (u₀ = u t) (Classical.propDecidable _)
                  ((∏ s : Fin n, P_U (u s)) * σ u m₁) 0).toReal) *
              (∑ v : Fin n → V,
                (@ite ℝ≥0∞ (v₀ = v t) (Classical.propDecidable _) (τ m₂ v) 0).toReal)
            = (n : ℝ)⁻¹ * ((μ m₁ m₂).toReal *
                ((∑ u : Fin n → U,
                  (@ite ℝ≥0∞ (u₀ = u t) (Classical.propDecidable _)
                    ((∏ s : Fin n, P_U (u s)) * σ u m₁) 0).toReal) *
                (∑ v : Fin n → V,
                  (@ite ℝ≥0∞ (v₀ = v t) (Classical.propDecidable _) (τ m₂ v) 0).toReal))) := by
              ring
          _ = (n : ℝ)⁻¹ * ((μ m₁ m₂).toReal *
                ∑ u : Fin n → U, ∑ v : Fin n → V,
                  (if u t = u₀ ∧ v t = v₀ then
                    ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal /
                      (μ m₁ m₂).toReal
                  else 0)) := by rw [hprod]
          _ = (n : ℝ)⁻¹ * ∑ u : Fin n → U, ∑ v : Fin n → V,
                (if u t = u₀ ∧ v t = v₀ then
                  ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
                else 0) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              split_ifs
              · field_simp [hμ]
              · simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    have hperm :
        (∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
          ∑ u : Fin n → U, ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
            else 0)) =
        ∑ u : Fin n → U, ∑ v : Fin n → V,
          ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
            (if u t = u₀ ∧ v t = v₀ then
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
            else 0) := by
      have hsub1 : ∀ m₁ : Fin (msgCard n R₁),
          (∑ m₂ : Fin (msgCard n R₂), ∑ u : Fin n → U, ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
            else 0)) =
          ∑ u : Fin n → U, ∑ m₂ : Fin (msgCard n R₂), ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
            else 0) := fun _ ↦ Finset.sum_comm
      have hsub2 : ∀ m₁ : Fin (msgCard n R₁), ∀ u : Fin n → U,
          (∑ m₂ : Fin (msgCard n R₂), ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
            else 0)) =
          ∑ v : Fin n → V, ∑ m₂ : Fin (msgCard n R₂),
            (if u t = u₀ ∧ v t = v₀ then
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
            else 0) := fun _ _ ↦ Finset.sum_comm
      calc
        (∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
          ∑ u : Fin n → U, ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
            else 0))
          = ∑ m₁ : Fin (msgCard n R₁), ∑ u : Fin n → U, ∑ m₂ : Fin (msgCard n R₂), ∑ v : Fin n → V,
              (if u t = u₀ ∧ v t = v₀ then
                ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
              else 0) := Finset.sum_congr rfl fun m₁ _ ↦ hsub1 m₁
        _ = ∑ u : Fin n → U, ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂), ∑ v : Fin n → V,
              (if u t = u₀ ∧ v t = v₀ then
                ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
              else 0) := Finset.sum_comm
        _ = ∑ u : Fin n → U, ∑ m₁ : Fin (msgCard n R₁), ∑ v : Fin n → V, ∑ m₂ : Fin (msgCard n R₂),
              (if u t = u₀ ∧ v t = v₀ then
                ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
              else 0) :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ hsub2 m₁ u
        _ = ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
              (if u t = u₀ ∧ v t = v₀ then
                ((∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal
              else 0) := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    rw [hperm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · rw [jointSourceActionPMF_apply]
      have hne1 : ∀ m₁ ∈ (Finset.univ : Finset (Fin (msgCard n R₁))),
          (∑ m₂ : Fin (msgCard n R₂), (∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v) ≠
            ∞ := fun m₁ _ ↦
        ENNReal.sum_ne_top.mpr fun m₂ _ ↦
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
            (ENNReal.prod_ne_top fun s _ ↦ P_U.apply_ne_top (u s))
            ((σ u).apply_ne_top m₁)) ((μ m₁).apply_ne_top m₂)) ((τ m₂).apply_ne_top v)
      rw [ENNReal.toReal_sum hne1]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      have hne2 : ∀ m₂ ∈ (Finset.univ : Finset (Fin (msgCard n R₂))),
          (∏ s : Fin n, P_U (u s)) * σ u m₁ * μ m₁ m₂ * τ m₂ v ≠ ∞ := fun m₂ _ ↦
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.prod_ne_top fun s _ ↦ P_U.apply_ne_top (u s))
          ((σ u).apply_ne_top m₁)) ((μ m₁).apply_ne_top m₂)) ((τ m₂).apply_ne_top v)
      exact (ENNReal.toReal_sum hne2).symm
    · simp
  have hrhs :
      (∑ x : U × (Fin (msgCard n R₁) × Fin n) × Fin (msgCard n R₂) × V,
        (converseJointPMF P_U σ μ τ x).toReal * c x.1 x.2.2.2) =
      ∑ u₀ : U, ∑ v₀ : V,
        (∑ w₁ : Fin (msgCard n R₁) × Fin n, ∑ m₂ : Fin (msgCard n R₂),
          (converseJointPMF P_U σ μ τ (u₀, w₁, m₂, v₀)).toReal) * c u₀ v₀ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∀ w₁,
        (∑ rest : Fin (msgCard n R₂) × V,
          (converseJointPMF P_U σ μ τ (u₀, w₁, rest.1, rest.2)).toReal * c u₀ rest.2) =
        ∑ v₀ : V, ∑ m₂ : Fin (msgCard n R₂),
          (converseJointPMF P_U σ μ τ (u₀, w₁, m₂, v₀)).toReal * c u₀ v₀ := fun w₁ ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    simp_rw [← Finset.sum_mul]
  rw [hrhs]
  simp_rw [hinner]
  have hsplit : ∀ (u : Fin n → U) (v : Fin n → V),
      (jointSourceActionPMF P_U σ μ τ (u, v)).toReal *
        ((1 / (n : ℝ)) * ∑ t : Fin n, c (u t) (v t)) =
      ∑ t : Fin n, (1 / (n : ℝ)) *
        ((jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t)) := fun u v ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hswapU : ∀ v : Fin n → V,
      (∑ u : Fin n → U, ∑ t : Fin n, (1 / (n : ℝ)) *
        ((jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t))) =
      ∑ t : Fin n, ∑ u : Fin n → U, (1 / (n : ℝ)) *
        ((jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t)) := fun v ↦ Finset.sum_comm
  simp_rw [hswapU]
  rw [Finset.sum_comm]
  symm
  have hsum_t :
      (∑ u₀ : U, ∑ v₀ : V,
        (∑ t : Fin n, (1 / (n : ℝ)) *
          ∑ u : Fin n → U, ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
            else 0)) * c u₀ v₀) =
      ∑ t : Fin n, ∑ u₀ : U, ∑ v₀ : V,
        ((1 / (n : ℝ)) *
          ∑ u : Fin n → U, ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
            else 0)) * c u₀ v₀ := by
    have h1 : ∀ u₀ v₀,
        (∑ t : Fin n, (1 / (n : ℝ)) *
          ∑ u : Fin n → U, ∑ v : Fin n → V,
            (if u t = u₀ ∧ v t = v₀ then
              (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
            else 0)) * c u₀ v₀ =
        ∑ t : Fin n,
          ((1 / (n : ℝ)) *
            ∑ u : Fin n → U, ∑ v : Fin n → V,
              (if u t = u₀ ∧ v t = v₀ then
                (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
              else 0)) * c u₀ v₀ := fun u₀ v₀ ↦ Finset.sum_mul ..
    simp_rw [h1]
    have hswapU0 : ∀ u₀ : U,
        (∑ v₀ : V, ∑ t : Fin n,
          ((1 / (n : ℝ)) *
            ∑ u : Fin n → U, ∑ v : Fin n → V,
              (if u t = u₀ ∧ v t = v₀ then
                (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
              else 0)) * c u₀ v₀) =
        ∑ t : Fin n, ∑ v₀ : V,
          ((1 / (n : ℝ)) *
            ∑ u : Fin n → U, ∑ v : Fin n → V,
              (if u t = u₀ ∧ v t = v₀ then
                (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
              else 0)) * c u₀ v₀ := fun _ ↦ Finset.sum_comm
    simp_rw [hswapU0]
    exact Finset.sum_comm
  rw [hsum_t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hterm : ∀ u₀ v₀,
      ((1 / (n : ℝ)) *
        ∑ u : Fin n → U, ∑ v : Fin n → V,
          (if u t = u₀ ∧ v t = v₀ then
            (jointSourceActionPMF P_U σ μ τ (u, v)).toReal
          else 0)) * c u₀ v₀ =
      ∑ v : Fin n → V, ∑ u : Fin n → U, (1 / (n : ℝ)) *
        (if u t = u₀ ∧ v t = v₀ then
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t)
        else 0) := fun u₀ v₀ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with huv
    · rcases huv with ⟨hu, hv⟩
      rw [hu, hv]
      ring
    · simp
  simp_rw [hterm]
  have hswapV : ∀ u₀ : U,
      (∑ v₀ : V, ∑ v : Fin n → V, ∑ u : Fin n → U, (1 / (n : ℝ)) *
        (if u t = u₀ ∧ v t = v₀ then
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t)
        else 0)) =
      ∑ v : Fin n → V, ∑ v₀ : V, ∑ u : Fin n → U, (1 / (n : ℝ)) *
        (if u t = u₀ ∧ v t = v₀ then
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t)
        else 0) := fun _ ↦ Finset.sum_comm
  simp_rw [hswapV]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  have hswapU2 : ∀ v₀ : V,
      (∑ u₀ : U, ∑ u : Fin n → U, (1 / (n : ℝ)) *
        (if u t = u₀ ∧ v t = v₀ then
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t)
        else 0)) =
      ∑ u : Fin n → U, ∑ u₀ : U, (1 / (n : ℝ)) *
        (if u t = u₀ ∧ v t = v₀ then
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal * c (u t) (v t)
        else 0) := fun _ ↦ Finset.sum_comm
  simp_rw [hswapU2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single (v t)]
  · rw [Finset.sum_eq_single (u t)]
    · simp
    · intro u₀ _ hu₀
      simp [hu₀.symm]
    · intro hu
      exact absurd (Finset.mem_univ (u t)) hu
  · intro v₀ _ hv₀
    exact Finset.sum_eq_zero fun u₀ _ ↦ by simp [hv₀.symm]
  · intro hv
    exact absurd (Finset.mem_univ (v t)) hv

/-! ## Standing-Hypothesis Non-Vacuity Witness -/

/-- Concrete non-degenerate binary witness satisfying all standing hypotheses of the paper
(full-support source `P_U`, positive rates `R₁ = R₂ = log₂ |U|`, pairwise distinct cost functions
`c₁, c₂, c₃`, and nonempty relay best-response set $\mathbb{A}_2(\sigma)$). -/
theorem standing_hypotheses_nonvacuity :
    ∃ (P_U : PMF (Fin 2)) (R₁ R₂ : ℝ) (c₁ c₂ c₃ : Fin 2 → Fin 2 → ℝ),
      0 < R₁ ∧ 0 < R₂ ∧
      R₁ = Real.logb 2 (Fintype.card (Fin 2)) ∧
      R₂ = Real.logb 2 (Fintype.card (Fin 2)) ∧
      (∀ u, P_U u ≠ 0) ∧
      c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃ ∧
      ∃ σ : EncoderStrategy (Fin 2) 2 1,
        (relayBestResponse (R₂ := 1) 2 P_U c₂ c₃ σ).Nonempty := by
  let P_U : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  let c₁ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 1
  let c₂ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 2
  let c₃ : Fin 2 → Fin 2 → ℝ := fun _ v ↦ if v = 0 then 0 else 1
  refine ⟨P_U, 1, 1, c₁, c₂, c₃, one_pos, one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, Nat.cast_two, Real.logb_self_eq_one one_lt_two]
  · rw [Fintype.card_fin, Nat.cast_two, Real.logb_self_eq_one one_lt_two]
  · intro u
    simp [P_U, PMF.uniformFintype_apply]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [c₁, c₂] at h01
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [c₂, c₃] at h10
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [c₁, c₃] at h10
  · let σ : EncoderStrategy (Fin 2) 2 1 := fun _ ↦ PMF.pure ⟨0, by norm_num⟩
    let μ₀ : RelayStrategy 2 1 1 := fun _ ↦ PMF.pure ⟨0, by norm_num⟩
    let v₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    let τ₀ : DecoderStrategy (Fin 2) 2 1 := fun _ ↦ PMF.pure v₀
    have hcost3 : ∀ μ τ,
        longRunCost 2 P_U c₃ σ μ τ =
          ∑ m₂ : Fin (msgCard 2 1), ∑ v : Fin 2 → Fin 2,
            (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t)) := by
      intro μ τ
      rw [longRunCost_def]
      simp only [Nat.cast_ofNat]
      have hu : ∀ (u : Fin 2 → Fin 2) (v : Fin 2 → Fin 2),
          (jointSourceActionPMF P_U σ μ τ (u, v)).toReal * ((1 / 2 : ℝ) * ∑ t : Fin 2,
            c₃ (u t) (v t)) =
          (∏ t : Fin 2, (P_U (u t)).toReal) *
            ∑ m₂ : Fin (msgCard 2 1), (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t)) := fun u v ↦ by
        rw [jointSourceActionPMF_apply]
        have hm1 : ∀ m₁ : Fin (msgCard 2 1),
            (∑ m₂ : Fin (msgCard 2 1),
              (∏ t : Fin 2, P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v) =
            if m₁ = ⟨0, by norm_num⟩ then
              (∏ t : Fin 2, P_U (u t)) * ∑ m₂ : Fin (msgCard 2 1), μ ⟨0, by norm_num⟩ m₂ * τ m₂ v
            else 0 := fun m₁ ↦ by
          split_ifs with hm
          · subst hm
            have hσ : σ u ⟨0, by norm_num⟩ = 1 := PMF.pure_apply_self _
            have hterm : ∀ m₂ : Fin (msgCard 2 1),
                (∏ t : Fin 2, P_U (u t)) * σ u ⟨0, by norm_num⟩ * μ ⟨0, by norm_num⟩ m₂ * τ m₂ v =
                (∏ t : Fin 2, P_U (u t)) * (μ ⟨0, by norm_num⟩ m₂ * τ m₂ v) := fun m₂ ↦ by
              rw [hσ, mul_one, mul_assoc]
            simp_rw [hterm, ← Finset.mul_sum]
          · have hσ : σ u m₁ = 0 := PMF.pure_apply_of_ne _ _ hm
            have hterm0 : ∀ m₂ : Fin (msgCard 2 1),
                (∏ t : Fin 2, P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v = 0 := fun m₂ ↦ by
              rw [hσ, mul_zero, zero_mul, zero_mul]
            simp_rw [hterm0, Finset.sum_const_zero]
        simp_rw [hm1]
        rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
        · simp only [ite_true]
          have hne : ∀ m₂ ∈ (Finset.univ : Finset (Fin (msgCard 2 1))),
              μ ⟨0, by norm_num⟩ m₂ * τ m₂ v ≠ ∞ := fun m₂ _ ↦
            ENNReal.mul_ne_top ((μ _).apply_ne_top m₂) ((τ m₂).apply_ne_top v)
          rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_sum hne]
          have hc3 : ∀ t : Fin 2, c₃ (u t) (v t) = c₃ 0 (v t) := fun _ ↦ rfl
          have hsumc : (∑ t : Fin 2, c₃ (u t) (v t)) = ∑ t : Fin 2, c₃ 0 (v t) :=
            Finset.sum_congr rfl fun t _ ↦ hc3 t
          have hmul :
              (∑ m₂ : Fin (msgCard 2 1), (μ ⟨0, by norm_num⟩ m₂ * τ m₂ v).toReal) =
              ∑ m₂ : Fin (msgCard 2 1), (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal :=
            Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
          rw [hsumc, hmul, mul_assoc]
          congr 1
          rw [Finset.sum_mul]
        · intro m₁ _ hm₁
          rw [ite_eq_right_iff.mpr]
          intro heq
          exact absurd heq hm₁
        · intro hm₁
          exact absurd (Finset.mem_univ _) hm₁
      simp_rw [hu]
      rw [Finset.sum_comm]
      have hsumU : (∑ u : Fin 2 → Fin 2, ∏ t : Fin 2, (P_U (u t)).toReal) = 1 := by
        have hpi := (PMF.pi (fun _ : Fin 2 ↦ P_U)).tsum_coe
        rw [tsum_fintype] at hpi
        have hpi_real := congrArg ENNReal.toReal hpi
        rw [ENNReal.toReal_one,
          ENNReal.toReal_sum (fun u _ ↦ (PMF.pi _).apply_ne_top u)] at hpi_real
        simpa [PMF.pi_apply, ENNReal.toReal_prod] using hpi_real
      have hpull : ∀ v : Fin 2 → Fin 2,
          (∑ u : Fin 2 → Fin 2, (∏ t : Fin 2, (P_U (u t)).toReal) *
            ∑ m₂ : Fin (msgCard 2 1), (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t))) =
          ∑ m₂ : Fin (msgCard 2 1), (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
            ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t)) := fun v ↦ by
        rw [← Finset.sum_mul, hsumU, one_mul]
      have hpull_rw :
          (∑ v : Fin 2 → Fin 2, ∑ u : Fin 2 → Fin 2, (∏ t : Fin 2, (P_U (u t)).toReal) *
            ∑ m₂ : Fin (msgCard 2 1), (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t))) =
          ∑ v : Fin 2 → Fin 2, ∑ m₂ : Fin (msgCard 2 1),
            (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t)) :=
        Finset.sum_congr rfl fun v _ ↦ hpull v
      rw [hpull_rw]
      exact Finset.sum_comm
    have hτ₀_br : ∀ μ, τ₀ ∈ decoderBestResponse 2 P_U c₃ σ μ := fun μ ↦ by
      rw [mem_decoderBestResponse_iff]
      intro τ'
      rw [hcost3 μ τ₀, hcost3 μ τ']
      have h0 :
          (∑ m₂ : Fin (msgCard 2 1), ∑ v : Fin 2 → Fin 2,
            (μ ⟨0, by norm_num⟩ m₂).toReal * (τ₀ m₂ v).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t))) = 0 := by
        refine Finset.sum_eq_zero fun m₂ _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v = v₀
        · subst hv
          simp [c₃, v₀]
        · have hτ0 : τ₀ m₂ v = 0 := PMF.pure_apply_of_ne _ _ hv
          simp [hτ0]
      rw [h0]
      refine Finset.sum_nonneg fun m₂ _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
      refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_))
      dsimp [c₃]
      split_ifs <;> norm_num
    have hτ_eq : ∀ (μ : RelayStrategy 2 1 1) (τ : DecoderStrategy (Fin 2) 2 1),
        τ ∈ decoderBestResponse 2 P_U c₃ σ μ →
        ∀ m₂ v, (μ ⟨0, by norm_num⟩ m₂).toReal ≠ 0 → v ≠ v₀ → (τ m₂ v).toReal = 0 := by
      intro μ τ hτ m₂ v hμ hne
      rw [mem_decoderBestResponse_iff] at hτ
      have hle := hτ τ₀
      rw [hcost3 μ τ, hcost3 μ τ₀] at hle
      have h0 :
          (∑ m₂' : Fin (msgCard 2 1), ∑ v' : Fin 2 → Fin 2,
            (μ ⟨0, by norm_num⟩ m₂').toReal * (τ₀ m₂' v').toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v' t))) = 0 := by
        refine Finset.sum_eq_zero fun m₂' _ ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
        by_cases hv : v' = v₀
        · subst hv
          simp [c₃, v₀]
        · have hτ0 : τ₀ m₂' v' = 0 := PMF.pure_apply_of_ne _ _ hv
          simp [hτ0]
      rw [h0] at hle
      have hnonneg : ∀ (m₂' : Fin (msgCard 2 1)) (v' : Fin 2 → Fin 2),
          0 ≤ (μ ⟨0, by norm_num⟩ m₂').toReal * (τ m₂' v').toReal *
            ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v' t)) := fun m₂' v' ↦ by
        refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_))
        dsimp [c₃]
        split_ifs <;> norm_num
      have hterm0 :
          (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
            ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t)) = 0 := by
        have hle_sum :
            (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t)) ≤
            ∑ m₂' : Fin (msgCard 2 1), ∑ v' : Fin 2 → Fin 2,
              (μ ⟨0, by norm_num⟩ m₂').toReal * (τ m₂' v').toReal *
                ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v' t)) := by
          refine Finset.single_le_sum (f := fun m₂' ↦ ∑ v' : Fin 2 → Fin 2,
            (μ ⟨0, by norm_num⟩ m₂').toReal * (τ m₂' v').toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v' t)))
            (fun m₂' _ ↦ Finset.sum_nonneg fun v' _ ↦ hnonneg m₂' v') (Finset.mem_univ m₂) |>.trans'
            (Finset.single_le_sum (f := fun v' ↦
              (μ ⟨0, by norm_num⟩ m₂).toReal * (τ m₂ v').toReal *
                ((1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v' t)))
              (fun v' _ ↦ hnonneg m₂ v') (Finset.mem_univ v))
        linarith [hnonneg m₂ v]
      have hcpos : 0 < (1 / 2 : ℝ) * ∑ t : Fin 2, c₃ 0 (v t) := by
        have hex : ∃ t : Fin 2, v t ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hex with ⟨t₀, ht₀⟩
        have hsum_pos : 0 < ∑ t : Fin 2, c₃ 0 (v t) := by
          calc
            (0 : ℝ) < c₃ 0 (v t₀) := by simp [c₃, ht₀]
            _ ≤ ∑ t : Fin 2, c₃ 0 (v t) :=
              Finset.single_le_sum (f := fun t ↦ c₃ 0 (v t))
                (fun t _ ↦ by dsimp [c₃]; split_ifs <;> norm_num) (Finset.mem_univ t₀)
        positivity
      rcases mul_eq_zero.mp hterm0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with hμ0 | hτ0
        · exact absurd hμ0 hμ
        · exact hτ0
      · exact absurd h2 hcpos.ne'
    have hcost2 : ∀ (μ : RelayStrategy 2 1 1) (τ : DecoderStrategy (Fin 2) 2 1),
        τ ∈ decoderBestResponse 2 P_U c₃ σ μ →
        longRunCost 2 P_U c₂ σ μ τ = longRunCost 2 P_U c₂ σ μ₀ τ₀ := by
      intro μ τ hτ
      have hgen : ∀ (μ' : RelayStrategy 2 1 1) (τ' : DecoderStrategy (Fin 2) 2 1),
          τ' ∈ decoderBestResponse 2 P_U c₃ σ μ' →
          longRunCost 2 P_U c₂ σ μ' τ' =
            ∑ u : Fin 2 → Fin 2, (∏ t : Fin 2, (P_U (u t)).toReal) *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₂ (u t) 0) := by
        intro μ' τ' hτ'
        rw [longRunCost_def]
        simp only [Nat.cast_ofNat]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have htermV : ∀ v : Fin 2 → Fin 2,
            (jointSourceActionPMF P_U σ μ' τ' (u, v)).toReal *
              ((1 / 2 : ℝ) * ∑ t : Fin 2, c₂ (u t) (v t)) =
            if v = v₀ then
              (jointSourceActionPMF P_U σ μ' τ' (u, v₀)).toReal *
                ((1 / 2 : ℝ) * ∑ t : Fin 2, c₂ (u t) 0)
            else 0 := fun v ↦ by
          split_ifs with hv
          · subst hv
            rfl
          · have hj0 : (jointSourceActionPMF P_U σ μ' τ' (u, v)).toReal = 0 := by
              rw [jointSourceActionPMF_apply]
              have hne : ∀ m₁ ∈ (Finset.univ : Finset (Fin (msgCard 2 1))),
                  (∑ m₂ : Fin (msgCard 2 1),
                    (∏ t : Fin 2, P_U (u t)) * σ u m₁ * μ' m₁ m₂ * τ' m₂ v) ≠ ∞ := fun m₁ _ ↦
                ENNReal.sum_ne_top.mpr fun m₂ _ ↦
                  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
                    (ENNReal.prod_ne_top fun t _ ↦ P_U.apply_ne_top (u t))
                    ((σ u).apply_ne_top m₁)) ((μ' m₁).apply_ne_top m₂)) ((τ' m₂).apply_ne_top v)
              rw [ENNReal.toReal_sum hne]
              refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
              have hne2 : ∀ m₂ ∈ (Finset.univ : Finset (Fin (msgCard 2 1))),
                  (∏ t : Fin 2, P_U (u t)) * σ u m₁ * μ' m₁ m₂ * τ' m₂ v ≠ ∞ := fun m₂ _ ↦
                ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
                  (ENNReal.prod_ne_top fun t _ ↦ P_U.apply_ne_top (u t))
                  ((σ u).apply_ne_top m₁)) ((μ' m₁).apply_ne_top m₂)) ((τ' m₂).apply_ne_top v)
              rw [ENNReal.toReal_sum hne2]
              refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
              by_cases hm₁ : m₁ = ⟨0, by norm_num⟩
              · subst hm₁
                by_cases hμ : (μ' ⟨0, by norm_num⟩ m₂).toReal = 0
                · simp only [ENNReal.toReal_mul, hμ, mul_zero, zero_mul]
                · have hτ0 := hτ_eq μ' τ' hτ' m₂ v hμ hv
                  simp only [ENNReal.toReal_mul, hτ0, mul_zero]
              · have hσ : σ u m₁ = 0 := PMF.pure_apply_of_ne _ _ hm₁
                simp [hσ]
            rw [hj0, zero_mul]
        simp_rw [htermV]
        rw [Finset.sum_eq_single v₀]
        · simp only [ite_true]
          congr 1
          rw [jointSourceActionPMF_apply, Finset.sum_eq_single ⟨0, by norm_num⟩]
          · have htermM2 : ∀ m₂ : Fin (msgCard 2 1),
                ((∏ t : Fin 2, P_U (u t)) * σ u ⟨0, by norm_num⟩ * μ' ⟨0, by norm_num⟩ m₂ *
                  τ' m₂ v₀).toReal =
                (∏ t : Fin 2, (P_U (u t)).toReal) * (μ' ⟨0, by norm_num⟩ m₂).toReal := fun m₂ ↦ by
              rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
              simp only [σ, PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
              by_cases hμ : (μ' ⟨0, by norm_num⟩ m₂).toReal = 0
              · rw [hμ, mul_zero, zero_mul]
              · have hτv0 : (τ' m₂ v₀).toReal = 1 := by
                  have hsum1 := pmf_sum_toReal_eq_one (τ' m₂)
                  rw [Finset.sum_eq_single v₀] at hsum1
                  · exact hsum1
                  · intro v _ hv
                    exact hτ_eq μ' τ' hτ' m₂ v hμ hv
                  · intro hv
                    exact absurd (Finset.mem_univ v₀) hv
                rw [hτv0, mul_one]
            have hne2 : ∀ m₂ ∈ (Finset.univ : Finset (Fin (msgCard 2 1))),
                (∏ t : Fin 2, P_U (u t)) * σ u ⟨0, by norm_num⟩ * μ' ⟨0, by norm_num⟩ m₂ *
                  τ' m₂ v₀ ≠ ∞ := fun m₂ _ ↦
              ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
                (ENNReal.prod_ne_top fun t _ ↦ P_U.apply_ne_top (u t))
                ((σ u).apply_ne_top _)) ((μ' _).apply_ne_top m₂)) ((τ' m₂).apply_ne_top v₀)
            rw [ENNReal.toReal_sum hne2]
            simp_rw [htermM2, ← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]
          · intro m₁ _ hm₁
            have hσ : σ u m₁ = 0 := PMF.pure_apply_of_ne _ _ hm₁
            simp [hσ]
          · intro hm₁
            exact absurd (Finset.mem_univ _) hm₁
        · intro v _ hv
          simp [hv]
        · intro hv
          exact absurd (Finset.mem_univ v₀) hv
      rw [hgen μ τ hτ, hgen μ₀ τ₀ (hτ₀_br μ₀)]
    refine ⟨σ, ⟨μ₀, τ₀⟩, ?_⟩
    rw [mem_relayBestResponse_iff]
    refine ⟨hτ₀_br μ₀, fun q hq ↦ ?_⟩
    rw [hcost2 q.1 q.2 hq]

end Papers.arxiv_2210_00533

end
