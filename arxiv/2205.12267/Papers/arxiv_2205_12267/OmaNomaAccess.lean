module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12267.ChannelModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# OMA and Single-Channel NOMA Multiple-Access Schemes

Formalizes Scenarios 1 and 2 from Sections II.C.1, II.C.2, and III.A of `arXiv:2205.12267v1` under
standard Lean axioms: Scenario 1 (`OmaAction`, `card_omaAction`, `omaSnr`, `omaFailProb`,
`psiEntry_le_omaFailProb`, `omaPersistentAction`) and Scenario 2 (`Noma2DiscreteAction`,
`card_noma2DiscreteAction`, `Noma2Action`, `noma2RxPower`, `noma2SameChannel`, `noma2SicOrder`,
`noma2RankSinr`, literal/repaired Eq. (12), telescoping identities, bounds, `noma2SingleAction`).
-/

public section
noncomputable section
namespace Papers.arxiv_2205_12267
variable {N M : ℕ} {G : Type*} {Pmax : ℝ}

/-! ### 1. Best-channel index and Scenario 1 (OMA) -/
section Scenario1

/-- Channel index `m : Fin M` achieving `bestChannelGain gain g`. -/
def bestChannelIdx [NeZero M] (gain : G → ℝ) (g : Fin M → G) : Fin M :=
  Classical.choose (Finset.univ.exists_max_image (fun m ↦ gain (g m)) Finset.univ_nonempty)
/-- The channel selected by `bestChannelIdx` achieves `bestChannelGain`. -/
theorem gain_bestChannelIdx [NeZero M] (gain : G → ℝ) (g : Fin M → G) :
    gain (g (bestChannelIdx gain g)) = bestChannelGain gain g :=
  le_antisymm (le_bestChannelGain gain g _) (by
    rw [bestChannelGain_apply]; exact Finset.sup'_le Finset.univ_nonempty _
      (Classical.choose_spec (Finset.univ.exists_max_image (fun m ↦ gain (g m))
        Finset.univ_nonempty)).2)

private lemma row_mem_eq {d : Fin N → Fin M → Bool}
    (hrow : ∀ n, (Finset.univ.filter fun m ↦ d n m = true).card ≤ 1)
    {n : Fin N} {m₁ m₂ : Fin M} (h₁ : d n m₁ = true) (h₂ : d n m₂ = true) : m₁ = m₂ :=
  Finset.card_le_one.mp (hrow n) m₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
    m₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩)

private lemma sum_row_gain_le_bestChannelGain [NeZero M] {gain : G → ℝ}
    (hgain : ∀ s, 0 ≤ gain s) {d : Fin N → Fin M → Bool}
    (hrow : ∀ n, (Finset.univ.filter fun m ↦ d n m = true).card ≤ 1)
    (g : Fin N → Fin M → G) (n : Fin N) :
    (∑ m : Fin M, if d n m then gain (g n m) else 0) ≤ bestChannelGain gain (g n) := by
  by_cases hne : (Finset.univ.filter fun m ↦ d n m = true).Nonempty
  · obtain ⟨m₀, hm₀⟩ := hne; have hm₀' : d n m₀ = true := (Finset.mem_filter.mp hm₀).2
    rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ ite_eq_right_iff.mpr fun ht ↦
      absurd (row_mem_eq hrow ht hm₀') hm) (absurd (Finset.mem_univ m₀))]
    simpa [hm₀'] using le_bestChannelGain gain (g n) m₀
  · have hz : ∀ m, d n m = false := fun m ↦ Bool.eq_false_iff.mpr fun ht ↦
      hne ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, ht⟩⟩
    simpa [hz] using bestChannelGain_nonneg hgain (g n)

/-- Scenario 1 (OMA) channel assignment matrix $\mathbf{D} \in \{0,1\}^{N \times M}$. -/
@[ext] structure OmaAction (N M : ℕ) where
  /-- Binary assignment indicator `d n m = true` when channel `m` is assigned to sensor `n`. -/
  d : Fin N → Fin M → Bool
  /-- Each sensor uses at most one channel: $\sum_{m=1}^M d_{n,m} \le 1$. -/
  row_le : ∀ n : Fin N, (Finset.univ.filter fun m ↦ d n m = true).card ≤ 1
  /-- Each channel is allocated to exactly one sensor: $\sum_{n=1}^N d_{n,m} = 1$. -/
  col_eq : ∀ m : Fin M, (Finset.univ.filter fun n ↦ d n m = true).card = 1
/-- Decidable equality for `OmaAction`. -/
instance instDecidableEqOmaAction (N M : ℕ) : DecidableEq (OmaAction N M) := fun a b ↦
  decidable_of_iff (a.d = b.d) OmaAction.ext_iff.symm

private def omaColSensor (a : OmaAction N M) (m : Fin M) : Fin N :=
  Classical.choose (Finset.card_eq_one.mp (a.col_eq m))
private lemma omaColSensor_eq_iff (a : OmaAction N M) (n : Fin N) (m : Fin M) :
    omaColSensor a m = n ↔ a.d n m = true := by
  have hs := Classical.choose_spec (Finset.card_eq_one.mp (a.col_eq m))
  change Classical.choose (Finset.card_eq_one.mp (a.col_eq m)) = n ↔ _
  rw [eq_comm, ← Finset.mem_singleton, ← hs, Finset.mem_filter, and_iff_right (Finset.mem_univ n)]

/-- Equivalence between OMA assignments `OmaAction N M` and injective maps `Fin M ↪ Fin N`. -/
def omaActionEquivEmbedding (N M : ℕ) : OmaAction N M ≃ (Fin M ↪ Fin N) where
  toFun a := ⟨omaColSensor a, fun m₁ m₂ hm ↦ row_mem_eq a.row_le
    ((omaColSensor_eq_iff a _ m₁).mp rfl) ((omaColSensor_eq_iff a _ m₂).mp hm.symm)⟩
  invFun ι := ⟨fun n m ↦ decide (ι m = n),
    fun n ↦ Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ ι.injective
      ((of_decide_eq_true (Finset.mem_filter.mp h₁).2).trans
        (of_decide_eq_true (Finset.mem_filter.mp h₂).2).symm),
    fun m ↦ by rw [show (Finset.univ.filter fun n ↦ decide (ι m = n) = true) = {ι m} from
      Finset.ext fun n ↦ by simp [eq_comm], Finset.card_singleton]⟩
  left_inv a := by
    ext n m; change decide (omaColSensor a m = n) = a.d n m
    rw [Bool.eq_iff_iff, decide_eq_true_eq, omaColSensor_eq_iff]
  right_inv ι := by ext m; exact Fin.ext_iff.mp ((omaColSensor_eq_iff _ (ι m) m).mpr (by simp))
/-- Fintype instance for `OmaAction`. -/
instance instFintypeOmaAction (N M : ℕ) : Fintype (OmaAction N M) :=
  Fintype.ofEquiv (Fin M ↪ Fin N) (omaActionEquivEmbedding N M).symm
theorem omaActionEquivEmbedding_d_eq_true_iff (a : OmaAction N M) (n : Fin N) (m : Fin M) :
    a.d n m = true ↔ omaActionEquivEmbedding N M a m = n := (omaColSensor_eq_iff a n m).symm
@[simp] theorem omaActionEquivEmbedding_symm_d (ι : Fin M ↪ Fin N) (n : Fin N) (m : Fin M) :
    ((omaActionEquivEmbedding N M).symm ι).d n m = decide (ι m = n) := by rfl
/-- Cardinality of Scenario 1 discrete action space: $|\mathcal{A}^{(1)}| = N^{\underline{M}}$. -/
theorem card_omaAction (N M : ℕ) : Fintype.card (OmaAction N M) = Nat.descFactorial N M := by
  rw [Fintype.card_congr (omaActionEquivEmbedding N M), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]
/-- Factorial division form $|\mathcal{A}^{(1)}| = N! / (N - M)!$ when $M \le N$. -/
theorem card_omaAction_eq_factorial_div {N M : ℕ} (hMN : M ≤ N) :
    Fintype.card (OmaAction N M) = Nat.factorial N / Nat.factorial (N - M) := by
  rw [card_omaAction, Nat.descFactorial_eq_div hMN]

/-- Scenario 1 (OMA) receiving SNR of sensor `n`. -/
def omaSnr (gain : G → ℝ) (Pmax σSq : ℝ) (g : Fin N → Fin M → G)
    (a : OmaAction N M) (n : Fin N) : ℝ :=
  (∑ m : Fin M, if a.d n m then gain (g n m) else 0) * Pmax / σSq
theorem omaSnr_def (gain : G → ℝ) (Pmax σSq : ℝ) (g : Fin N → Fin M → G) (a : OmaAction N M) :
    omaSnr gain Pmax σSq g a =
      fun n ↦ (∑ m : Fin M, if a.d n m then gain (g n m) else 0) * Pmax / σSq := by rfl
@[simp] theorem omaSnr_apply (gain : G → ℝ) (Pmax σSq : ℝ) (g : Fin N → Fin M → G)
    (a : OmaAction N M) (n : Fin N) : omaSnr gain Pmax σSq g a n =
      (∑ m : Fin M, if a.d n m then gain (g n m) else 0) * Pmax / σSq := by rfl
/-- Scenario 1 (OMA) decoding failure probability $\hat{\varepsilon}_n = \varepsilon(\gamma_n)$. -/
def omaFailProb (gain : G → ℝ) (Pmax σSq b l : ℝ) (g : Fin N → Fin M → G)
    (a : OmaAction N M) (n : Fin N) : ℝ := shortPacketBler b l (omaSnr gain Pmax σSq g a n)
theorem omaFailProb_def (gain : G → ℝ) (Pmax σSq b l : ℝ) (g : Fin N → Fin M → G)
    (a : OmaAction N M) : omaFailProb gain Pmax σSq b l g a =
      fun n ↦ shortPacketBler b l (omaSnr gain Pmax σSq g a n) := by rfl
@[simp] theorem omaFailProb_apply (gain : G → ℝ) (Pmax σSq b l : ℝ) (g : Fin N → Fin M → G)
    (a : OmaAction N M) (n : Fin N) : omaFailProb gain Pmax σSq b l g a n =
      shortPacketBler b l (omaSnr gain Pmax σSq g a n) := by rfl
/-- Scenario 1 SNR is nonnegative under nonnegative gains, power budget, and noise power. -/
theorem omaSnr_nonneg {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s) {Pmax σSq : ℝ}
    (hP : 0 ≤ Pmax) (hσ : 0 ≤ σSq) (g : Fin N → Fin M → G) (a : OmaAction N M) (n : Fin N) :
    0 ≤ omaSnr gain Pmax σSq g a n :=
  div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [hgain]) hP) hσ
/-- Scenario 1 SNR of sensor `n` is bounded above by its best-channel full-power SNR. -/
theorem omaSnr_le_bestChannelGain [NeZero M] {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    {Pmax σSq : ℝ} (hP : 0 ≤ Pmax) (hσ : 0 ≤ σSq) (g : Fin N → Fin M → G)
    (a : OmaAction N M) (n : Fin N) :
    omaSnr gain Pmax σSq g a n ≤ bestChannelGain gain (g n) * Pmax / σSq :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sum_row_gain_le_bestChannelGain hgain a.row_le g n) hP) hσ
/-- Scenario 1 decoding failure probability of sensor `n` is bounded below by `psiEntry`. -/
theorem psiEntry_le_omaFailProb [NeZero M] {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    {Pmax σSq b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hP : 0 ≤ Pmax) (hσ : 0 ≤ σSq)
    (g : Fin N → Fin M → G) (a : OmaAction N M) (n : Fin N) :
    psiEntry gain Pmax σSq b l (g n) ≤ omaFailProb gain Pmax σSq b l g a n := by
  rw [psiEntry_apply, omaFailProb_apply]
  exact antitoneOn_shortPacketBler hb hl (omaSnr_nonneg hgain hP hσ g a n)
    (div_nonneg (mul_nonneg (bestChannelGain_nonneg hgain (g n)) hP) hσ)
    (omaSnr_le_bestChannelGain hgain hP hσ g a n)
/-- Scenario 1 decoding failure probability is strictly positive. -/
theorem omaFailProb_pos (gain : G → ℝ) (Pmax σSq b l : ℝ) (g : Fin N → Fin M → G)
    (a : OmaAction N M) (n : Fin N) :
    0 < omaFailProb gain Pmax σSq b l g a n := shortPacketBler_pos _ _ _
/-- Scenario 1 decoding failure probability is at most `1`. -/
theorem omaFailProb_le_one (gain : G → ℝ) (Pmax σSq b l : ℝ) (g : Fin N → Fin M → G)
    (a : OmaAction N M) (n : Fin N) :
    omaFailProb gain Pmax σSq b l g a n ≤ 1 := shortPacketBler_le_one _ _ _

/-- Persistent OMA action giving `nStar` its best channel when `M ≤ N`. -/
def omaPersistentAction (hMN : M ≤ N) [NeZero M] (gain : G → ℝ)
    (g : Fin N → Fin M → G) (nStar : Fin N) : OmaAction N M :=
  let mStar := bestChannelIdx gain (g nStar)
  let ι₀ : Fin M ↪ Fin N := ⟨Fin.castLE hMN, Fin.castLE_injective hMN⟩
  (omaActionEquivEmbedding N M).symm (ι₀.trans (Equiv.swap (ι₀ mStar) nStar).toEmbedding)
/-- `omaPersistentAction` achieves the best-channel full-power SNR for `nStar`. -/
theorem omaPersistentAction_snr_eq (hMN : M ≤ N) [NeZero M] (gain : G → ℝ) (Pmax σSq : ℝ)
    (g : Fin N → Fin M → G) (nStar : Fin N) :
    omaSnr gain Pmax σSq g (omaPersistentAction hMN gain g nStar) nStar =
      bestChannelGain gain (g nStar) * Pmax / σSq := by
  let mStar := bestChannelIdx gain (g nStar)
  let ι₀ : Fin M ↪ Fin N := ⟨Fin.castLE hMN, Fin.castLE_injective hMN⟩
  let ι := ι₀.trans (Equiv.swap (ι₀ mStar) nStar).toEmbedding
  have hι : ι mStar = nStar := Equiv.swap_apply_left (ι₀ mStar) nStar
  rw [omaSnr_apply, show omaPersistentAction hMN gain g nStar =
    (omaActionEquivEmbedding N M).symm ι from rfl, Finset.sum_eq_single mStar
    (fun m _ hm ↦ by simp [hι ▸ ι.injective.ne hm]) (absurd (Finset.mem_univ mStar))]
  simp only [omaActionEquivEmbedding_symm_d, hι, decide_true, ↓reduceIte]
  rw [gain_bestChannelIdx gain (g nStar)]
/-- `omaPersistentAction` achieves `psiEntry` for `nStar`. -/
theorem omaPersistentAction_failProb_eq (hMN : M ≤ N) [NeZero M] (gain : G → ℝ)
    (Pmax σSq b l : ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    omaFailProb gain Pmax σSq b l g (omaPersistentAction hMN gain g nStar) nStar =
      psiEntry gain Pmax σSq b l (g nStar) := by
  rw [omaFailProb_apply, omaPersistentAction_snr_eq, psiEntry_apply]
end Scenario1

/-! ### 2. Scenario 2 (NOMA Single-Channel) -/
section Scenario2

/-- Scenario 2 discrete channel assignment $\mathbf{D} \in \{0,1\}^{N \times M}$. -/
@[ext] structure Noma2DiscreteAction (N M : ℕ) where
  /-- Binary assignment indicator `d n m = true` when sensor `n` transmits on channel `m`. -/
  d : Fin N → Fin M → Bool
  /-- Each sensor takes at most one channel: $\sum_{m=1}^M d_{n,m} \le 1$. -/
  row_le : ∀ n : Fin N, (Finset.univ.filter fun m ↦ d n m = true).card ≤ 1
/-- Decidable equality for `Noma2DiscreteAction`. -/
instance instDecidableEqNoma2DiscreteAction (N M : ℕ) :
    DecidableEq (Noma2DiscreteAction N M) := fun a b ↦
  decidable_of_iff (a.d = b.d) Noma2DiscreteAction.ext_iff.symm

private def noma2RowChan (a : Noma2DiscreteAction N M) (n : Fin N) : Option (Fin M) :=
  if h : ∃ m : Fin M, a.d n m = true then some (Classical.choose h) else none
private lemma noma2RowChan_eq_some_iff (a : Noma2DiscreteAction N M) (n : Fin N) (m : Fin M) :
    noma2RowChan a n = some m ↔ a.d n m = true := by
  dsimp only [noma2RowChan]; by_cases hex : ∃ m' : Fin M, a.d n m' = true
  · have hm' := Classical.choose_spec hex; simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact ⟨fun h ↦ h ▸ hm', fun h ↦ (row_mem_eq a.row_le h hm').symm⟩
  · push Not at hex; simp [hex]

/-- Equivalence between `Noma2DiscreteAction N M` and `Fin N → Option (Fin M)`. -/
def noma2DiscreteEquiv (N M : ℕ) : Noma2DiscreteAction N M ≃ (Fin N → Option (Fin M)) where
  toFun a n := noma2RowChan a n
  invFun f := ⟨fun n m ↦ decide (f n = some m),
    fun n ↦ Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ Option.some.inj
      ((of_decide_eq_true (Finset.mem_filter.mp h₁).2).symm.trans
        (of_decide_eq_true (Finset.mem_filter.mp h₂).2))⟩
  left_inv a := by
    ext n m; exact Bool.eq_iff_iff.mpr (by simpa using noma2RowChan_eq_some_iff a n m)
  right_inv f := by
    funext n; dsimp only; rcases hn : f n with _ | m₀
    · exact Option.eq_none_iff_forall_ne_some.mpr fun m hm ↦ by
        simpa [hn] using (noma2RowChan_eq_some_iff _ n m).mp hm
    · exact (noma2RowChan_eq_some_iff _ n m₀).mpr (by simp [hn])
/-- Fintype instance for `Noma2DiscreteAction`. -/
instance instFintypeNoma2DiscreteAction (N M : ℕ) : Fintype (Noma2DiscreteAction N M) :=
  Fintype.ofEquiv (Fin N → Option (Fin M)) (noma2DiscreteEquiv N M).symm
@[simp] theorem noma2DiscreteEquiv_eq_some_iff (a : Noma2DiscreteAction N M)
    (n : Fin N) (m : Fin M) : noma2DiscreteEquiv N M a n = some m ↔ a.d n m = true :=
  noma2RowChan_eq_some_iff a n m
theorem noma2DiscreteEquiv_eq_none_iff (a : Noma2DiscreteAction N M) (n : Fin N) :
    noma2DiscreteEquiv N M a n = none ↔ ∀ m : Fin M, a.d n m = false := by
  rw [Option.eq_none_iff_forall_ne_some]; simp [noma2DiscreteEquiv_eq_some_iff]
@[simp] theorem noma2DiscreteEquiv_symm_d (f : Fin N → Option (Fin M)) (n : Fin N) (m : Fin M) :
    ((noma2DiscreteEquiv N M).symm f).d n m = decide (f n = some m) := by rfl
/-- Cardinality of the Scenario 2 discrete action space: $|\mathcal{A}^{(2)}| = (M + 1)^N$. -/
theorem card_noma2DiscreteAction (N M : ℕ) :
    Fintype.card (Noma2DiscreteAction N M) = (M + 1) ^ N := by
  rw [Fintype.card_congr (noma2DiscreteEquiv N M), Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin]

/-- Scenario 2 hybrid resource allocation action $(\mathbf{D}, \mathbf{p}^{\mathrm{tx}})$. -/
@[ext] structure Noma2Action (N M : ℕ) (Pmax : ℝ) where
  /-- Discrete single-channel assignment $\mathbf{D}$. -/
  discrete : Noma2DiscreteAction N M
  /-- Continuous transmit power vector $\mathbf{p}^{\mathrm{tx}} \in [0, P_{\max}]^N$. -/
  power : Fin N → ℝ
  /-- Nonnegativity of each sensor's transmit power. -/
  power_nonneg : ∀ n, 0 ≤ power n
  /-- Upper bound by the transmit power budget $P_{\max}$. -/
  power_le : ∀ n, power n ≤ Pmax

/-- Scenario 2 received signal power $P_n^{\mathrm{rx}} = (\mathbf{d}_n^{\mathrm{T}}\mathbf{g}_n)
P_n^{\mathrm{tx}}$. -/
def noma2RxPower (gain : G → ℝ) (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax)
    (n : Fin N) : ℝ :=
  (∑ m : Fin M, if a.discrete.d n m then gain (g n m) else 0) * a.power n
theorem noma2RxPower_def (gain : G → ℝ) (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax) :
    noma2RxPower gain g a =
      fun n ↦ (∑ m : Fin M, if a.discrete.d n m then gain (g n m) else 0) * a.power n := by rfl
@[simp] theorem noma2RxPower_apply (gain : G → ℝ) (g : Fin N → Fin M → G)
    (a : Noma2Action N M Pmax) (n : Fin N) : noma2RxPower gain g a n =
      (∑ m : Fin M, if a.discrete.d n m then gain (g n m) else 0) * a.power n := by rfl
/-- Scenario 2 received signal power is nonnegative when channel gains are nonnegative. -/
theorem noma2RxPower_nonneg {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax) (n : Fin N) :
    0 ≤ noma2RxPower gain g a n :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [hgain]) (a.power_nonneg n)
/-- Scenario 2 received signal power is bounded above by `bestChannelGain gain (g n) * Pmax`. -/
theorem noma2RxPower_le_bestChannelGain [NeZero M] {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax) (n : Fin N) :
    noma2RxPower gain g a n ≤ bestChannelGain gain (g n) * Pmax :=
  mul_le_mul (sum_row_gain_le_bestChannelGain hgain a.discrete.row_le g n)
    (a.power_le n) (a.power_nonneg n) (bestChannelGain_nonneg hgain (g n))

/-- Same-channel inner product $(\mathbf{d}_{n_1})^{\mathrm{T}} \mathbf{d}_{n_2} \in \{0, 1\}$. -/
def noma2SameChannel (d : Noma2DiscreteAction N M) (n₁ n₂ : Fin N) : ℝ :=
  ∑ m : Fin M, (if d.d n₁ m then (1 : ℝ) else 0) * (if d.d n₂ m then 1 else 0)
theorem noma2SameChannel_def (d : Noma2DiscreteAction N M) : noma2SameChannel d = fun n₁ n₂ ↦
    ∑ m : Fin M, (if d.d n₁ m then (1 : ℝ) else 0) * (if d.d n₂ m then 1 else 0) := by rfl
@[simp] theorem noma2SameChannel_apply (d : Noma2DiscreteAction N M) (n₁ n₂ : Fin N) :
    noma2SameChannel d n₁ n₂ =
      ∑ m : Fin M, (if d.d n₁ m then (1 : ℝ) else 0) * (if d.d n₂ m then 1 else 0) := by rfl
/-- Symmetry of the same-channel indicator. -/
theorem noma2SameChannel_comm (d : Noma2DiscreteAction N M) (n₁ n₂ : Fin N) :
    noma2SameChannel d n₁ n₂ = noma2SameChannel d n₂ n₁ := by
  simp only [noma2SameChannel_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- `noma2SameChannel d n₁ n₂` is `1` if `n₁` and `n₂` share a channel and `0` otherwise. -/
theorem noma2SameChannel_eq_ite (d : Noma2DiscreteAction N M) (n₁ n₂ : Fin N) :
    noma2SameChannel d n₁ n₂ =
      if ∃ m : Fin M, d.d n₁ m = true ∧ d.d n₂ m = true then 1 else 0 := by
  rw [noma2SameChannel_apply]; split_ifs with hex
  · obtain ⟨m₀, hm₁, hm₂⟩ := hex
    rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by
      simp [ite_eq_right_iff.mpr fun ht ↦ absurd (row_mem_eq d.row_le ht hm₁) hm])
      (absurd (Finset.mem_univ m₀))]; simp [hm₁, hm₂]
  · push Not at hex; exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases h₁ : d.d n₁ m = true
      · simp [h₁, Bool.eq_false_iff.mpr (hex m h₁)]
      · simp [Bool.eq_false_of_not_eq_true h₁]
/-- `noma2SameChannel` only takes values `0` or `1`. -/
theorem noma2SameChannel_eq_zero_or_one (d : Noma2DiscreteAction N M) (n₁ n₂ : Fin N) :
    noma2SameChannel d n₁ n₂ = 0 ∨ noma2SameChannel d n₁ n₂ = 1 := by
  rw [noma2SameChannel_eq_ite]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
/-- `noma2SameChannel` is nonnegative. -/
theorem noma2SameChannel_nonneg (d : Noma2DiscreteAction N M) (n₁ n₂ : Fin N) :
    0 ≤ noma2SameChannel d n₁ n₂ :=
  (noma2SameChannel_eq_zero_or_one d n₁ n₂).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one)
/-- `noma2SameChannel` is at most `1`. -/
theorem noma2SameChannel_le_one (d : Noma2DiscreteAction N M) (n₁ n₂ : Fin N) :
    noma2SameChannel d n₁ n₂ ≤ 1 :=
  (noma2SameChannel_eq_zero_or_one d n₁ n₂).elim (fun h ↦ h ▸ zero_le_one) (fun h ↦ h ▸ le_rfl)
/-- Transitivity on a shared channel. -/
theorem noma2SameChannel_trans_eq (d : Noma2DiscreteAction N M) {k j : Fin N}
    (hkj : noma2SameChannel d k j = 1) (i : Fin N) :
    noma2SameChannel d j i = noma2SameChannel d k i := by
  rw [noma2SameChannel_eq_ite] at hkj
  obtain ⟨m, hkm, hjm⟩ : ∃ m : Fin M, d.d k m = true ∧ d.d j m = true :=
    by_contradiction fun h ↦ by simp [h] at hkj
  simp only [noma2SameChannel_eq_ite, show (∃ m', d.d j m' = true ∧ d.d i m' = true) ↔
    (∃ m', d.d k m' = true ∧ d.d i m' = true) from
    ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨m, hkm, row_mem_eq d.row_le h₁ hjm ▸ h₂⟩,
     fun ⟨_, h₁, h₂⟩ ↦ ⟨m, hjm, row_mem_eq d.row_le h₁ hkm ▸ h₂⟩⟩]

/-- Stable descending SIC decoding permutation ordering sensors by decreasing `rx`. -/
def noma2SicOrder (rx : Fin N → ℝ) : Equiv.Perm (Fin N) := Tuple.sortDesc rx
theorem noma2SicOrder_def (rx : Fin N → ℝ) : noma2SicOrder rx = Tuple.sortDesc rx := by rfl
theorem noma2SicOrder_apply (rx : Fin N → ℝ) (k : Fin N) :
    noma2SicOrder rx k = Tuple.sortDesc rx k := by rfl
/-- Received signal power is antitone along `noma2SicOrder`. -/
theorem noma2SicOrder_antitone (rx : Fin N → ℝ) :
    ∀ i j : Fin N, i ≤ j → rx (noma2SicOrder rx j) ≤ rx (noma2SicOrder rx i) :=
  fun _ _ hij ↦ Tuple.antitone_sortDesc rx hij
/-- When `rx` is already antitone, `noma2SicOrder rx` is the identity permutation. -/
theorem noma2SicOrder_eq_refl_of_antitone {rx : Fin N → ℝ} (hrx : Antitone rx) :
    noma2SicOrder rx = Equiv.refl (Fin N) :=
  (Tuple.eq_sortDesc_iff.mpr ⟨by simpa using hrx, fun _ _ hij _ ↦ hij⟩).symm

/-- Scenario 2 SINR at SIC decoding rank `k : Fin N`. -/
def noma2RankSinr (gain : G → ℝ) (σSq : ℝ) (g : Fin N → Fin M → G)
    (a : Noma2Action N M Pmax) (k : Fin N) : ℝ :=
  let rx := noma2RxPower gain g a; let σ := noma2SicOrder rx
  rx (σ k) / ((∑ i : Fin N,
    if k < i then noma2SameChannel a.discrete (σ k) (σ i) * rx (σ i) else 0) + σSq)
theorem noma2RankSinr_def (gain : G → ℝ) (σSq : ℝ) (g : Fin N → Fin M → G)
    (a : Noma2Action N M Pmax) : noma2RankSinr gain σSq g a = fun k ↦
      let rx := noma2RxPower gain g a; let σ := noma2SicOrder rx
      rx (σ k) / ((∑ i : Fin N, if k < i then
        noma2SameChannel a.discrete (σ k) (σ i) * rx (σ i) else 0) + σSq) := by rfl
@[simp] theorem noma2RankSinr_apply (gain : G → ℝ) (σSq : ℝ) (g : Fin N → Fin M → G)
    (a : Noma2Action N M Pmax) (k : Fin N) : noma2RankSinr gain σSq g a k =
      let rx := noma2RxPower gain g a; let σ := noma2SicOrder rx
      rx (σ k) / ((∑ i : Fin N, if k < i then
        noma2SameChannel a.discrete (σ k) (σ i) * rx (σ i) else 0) + σSq) := by rfl
private lemma noma2Interf_nonneg {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax) (k : Fin N) :
    0 ≤ ∑ i : Fin N, if k < i then noma2SameChannel a.discrete
      (noma2SicOrder (noma2RxPower gain g a) k) (noma2SicOrder (noma2RxPower gain g a) i) *
      noma2RxPower gain g a (noma2SicOrder (noma2RxPower gain g a) i) else 0 :=
  Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact mul_nonneg (noma2SameChannel_nonneg _ _ _)
      (noma2RxPower_nonneg hgain g a _); rfl]
/-- Scenario 2 SINR at rank `k` is nonnegative under nonnegative gains and noise power. -/
theorem noma2RankSinr_nonneg {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax) (k : Fin N) :
    0 ≤ noma2RankSinr gain σSq g a k :=
  div_nonneg (noma2RxPower_nonneg hgain g a _) (add_nonneg (noma2Interf_nonneg hgain g a k) hσ)
/-- Scenario 2 SINR at rank `k` is bounded above by the single-user best-channel SNR of `σ k`. -/
theorem noma2RankSinr_le_bestChannelGain [NeZero M] {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    {σSq : ℝ} (hσ : 0 < σSq) (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax) (k : Fin N) :
    noma2RankSinr gain σSq g a k ≤
      bestChannelGain gain (g (noma2SicOrder (noma2RxPower gain g a) k)) * Pmax / σSq :=
  (div_le_div_of_nonneg_left (noma2RxPower_nonneg hgain g a _) hσ
    (le_add_of_nonneg_left (noma2Interf_nonneg hgain g a k))).trans
    (div_le_div_of_nonneg_right (noma2RxPower_le_bestChannelGain hgain g a _) hσ.le)

/-! ### 3. Literal and repaired Scenario 2 decoding failure probability -/

private lemma fin_Iic_zero_eq {k : Fin N} (hk : k.1 = 0) : Finset.Iic k = {k} := by
  ext x; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
private lemma fin_Iio_zero_eq {k : Fin N} (hk : k.1 = 0) : Finset.Iio k = ∅ := by
  ext x; simp [Fin.lt_def, hk]
private lemma sum_Iic_mul_prod_Iio_eq_one_sub_prod (f : Fin N → ℝ) (k : Fin N) :
    ∑ j ∈ Finset.Iic k, f j * ∏ i ∈ Finset.Iio j, (1 - f i) =
      1 - ∏ i ∈ Finset.Iic k, (1 - f i) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = m := ⟨k.1, rfl⟩
  induction m generalizing k with
  | zero => rw [fin_Iic_zero_eq hm, Finset.sum_singleton, fin_Iio_zero_eq hm,
      Finset.prod_empty, Finset.prod_singleton]; ring
  | succ m ih =>
    have hk : k ∉ Finset.Iic (⟨m, by omega⟩ : Fin N) := by simp [Fin.le_def]; omega
    rw [show Finset.Iic k = insert k (Finset.Iic ⟨m, by omega⟩) from Finset.ext fun _ ↦ by
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
      Finset.sum_insert hk, Finset.prod_insert hk, ih ⟨m, by omega⟩ rfl,
      show Finset.Iio k = Finset.Iic (⟨m, by omega⟩ : Fin N) from Finset.ext fun _ ↦ by
        simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]; omega]; ring
private lemma sum_Icc_sameChannel_prod_eq_one_sub_prod (U : Fin N → Fin N → ℝ)
    (hstep : ∀ k j : Fin N, j < k → U k j = 0 ∨ ∀ i < j, U j i = U k i) (k : Fin N)
    (hk : 0 < k.1) : U k ⟨0, k.pos⟩ + ∑ j ∈ Finset.Icc (⟨1, by omega⟩ : Fin N) k,
      U k j * ∏ i ∈ Finset.Iio j, (1 - U j i) = 1 - ∏ j ∈ Finset.Iic k, (1 - U k j) := by
  rw [Finset.sum_congr (g := fun j ↦ U k j * ∏ i ∈ Finset.Iio j, (1 - U k i)) rfl fun j hj ↦
      (eq_or_lt_of_le (Finset.mem_Icc.mp hj).2).elim (fun h ↦ by subst h; rfl) fun hjk ↦
        (hstep k j hjk).elim (fun h0 ↦ by simp [h0]) fun heq ↦ congrArg (U k j * ·)
          (Finset.prod_congr rfl fun i hi ↦ by rw [heq i (Finset.mem_Iio.mp hi)]),
    show U k ⟨0, k.pos⟩ = U k ⟨0, k.pos⟩ * ∏ i ∈ Finset.Iio (⟨0, k.pos⟩ : Fin N), (1 - U k i) by
      rw [fin_Iio_zero_eq rfl, Finset.prod_empty, mul_one],
    ← Finset.sum_insert (f := fun j ↦ U k j * ∏ i ∈ Finset.Iio j, (1 - U k i))
      (by simp only [Finset.mem_Icc, Fin.le_def]; omega),
    ← show Finset.Iic k = insert ⟨0, k.pos⟩ (Finset.Icc ⟨1, by omega⟩ k) from Finset.ext fun _ ↦
      by simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc, Fin.le_def, Fin.ext_iff]
         omega]
  exact sum_Iic_mul_prod_Iio_eq_one_sub_prod _ k
private lemma prod_Iic_one_sub_bounds {f : Fin N → ℝ} {k : Fin N}
    (hf : ∀ i < k, 0 ≤ f i ∧ f i ≤ 1) (hk0 : 0 < f k) (hk1 : f k ≤ 1) :
    0 < 1 - ∏ i ∈ Finset.Iic k, (1 - f i) ∧ 1 - ∏ i ∈ Finset.Iic k, (1 - f i) ≤ 1 ∧
      f k ≤ 1 - ∏ i ∈ Finset.Iic k, (1 - f i) := by
  let P := ∏ i ∈ Finset.Iio k, (1 - f i)
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hf i (Finset.mem_Iio.mp hi)).2
  have hP1 : P ≤ 1 := Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr
    (hf i (Finset.mem_Iio.mp hi)).2) (fun i hi ↦ sub_le_self _ (hf i (Finset.mem_Iio.mp hi)).1)
  rw [show ∏ i ∈ Finset.Iic k, (1 - f i) = (1 - f k) * P by
    rw [show Finset.Iic k = insert k (Finset.Iio k) from Finset.ext fun _ ↦ by
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_lt_or_eq, or_comm],
      Finset.prod_insert Finset.notMem_Iio_self]]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
private def noma2LitAux (ε : Fin N → ℝ) (same : Fin N → Fin N → ℝ) (k : ℕ) (hk : k < N) : ℝ :=
  match k with
  | 0 => ε ⟨0, hk⟩
  | m + 1 =>
    let u (j i : Fin N) : ℝ := if i < j then if _ : i.1 ≤ m then
      same j i * noma2LitAux ε same i.1 i.isLt else 0 else if i = j then ε j else 0
    u ⟨m + 1, hk⟩ ⟨0, by omega⟩ + ∑ j ∈ Finset.Icc (⟨1, by omega⟩ : Fin N) ⟨m + 1, hk⟩,
      u ⟨m + 1, hk⟩ j * ∏ i ∈ Finset.Iio j, (1 - u j i)
termination_by k
decreasing_by exact Nat.lt_succ_of_le ‹i.1 ≤ m›
private def noma2LitCoeffAux (ε : Fin N → ℝ) (same : Fin N → Fin N → ℝ) (k i : Fin N) : ℝ :=
  if i < k then same k i * noma2LitAux ε same i.1 i.isLt else if i = k then ε k else 0
private lemma noma2LitAux_step (ε : Fin N → ℝ) (same : Fin N → Fin N → ℝ) {m : ℕ}
    (hk : m + 1 < N) : let k1 : Fin N := ⟨m + 1, hk⟩
    noma2LitAux ε same (m + 1) hk = noma2LitCoeffAux ε same k1 ⟨0, by omega⟩ +
      ∑ j ∈ Finset.Icc (⟨1, by omega⟩ : Fin N) k1, noma2LitCoeffAux ε same k1 j *
        ∏ i ∈ Finset.Iio j, (1 - noma2LitCoeffAux ε same j i) := by
  intro k1; have hu : ∀ {j i : Fin N}, j ≤ k1 → (if i < j then if _ : i.1 ≤ m then
      same j i * noma2LitAux ε same i.1 i.isLt else 0 else if i = j then ε j else 0) =
      noma2LitCoeffAux ε same j i := fun {j i} hj ↦ by
    dsimp only [noma2LitCoeffAux]; split_ifs with hij hle <;> try rfl
    have : i.1 < j.1 := hij; have : j.1 ≤ m + 1 := hj; omega
  rw [noma2LitAux]; dsimp only; rw [hu le_rfl]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [hu le_rfl, Finset.prod_congr rfl fun i _ ↦ by rw [hu (Finset.mem_Icc.mp hj).2]])
private lemma noma2LitAux_eq_one_sub_prod (ε : Fin N → ℝ) (same : Fin N → Fin N → ℝ)
    (hs01 : ∀ k j, same k j = 0 ∨ same k j = 1)
    (htrans : ∀ k j i, j < k → i < j → same k j = 1 → same j i = same k i) (k : Fin N) :
    noma2LitAux ε same k.1 k.isLt =
      1 - ∏ j ∈ Finset.Iic k, (1 - noma2LitCoeffAux ε same k j) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = m := ⟨k.1, rfl⟩
  rcases m with _ | m
  · have hk0 : k = ⟨0, k.pos⟩ := Fin.ext hm
    rw [hk0, noma2LitAux, ← hk0, fin_Iic_zero_eq hm, Finset.prod_singleton]
    simp [noma2LitCoeffAux, hk0]
  · rw [show k = ⟨m + 1, by omega⟩ from Fin.ext hm, noma2LitAux_step ε same (by omega)]
    exact sum_Icc_sameChannel_prod_eq_one_sub_prod _ (fun a b hab ↦ (hs01 a b).imp
      (fun h0 ↦ by simp [noma2LitCoeffAux, hab, h0])
      (fun h1 i hi ↦ by simp [noma2LitCoeffAux, hi, hi.trans hab, htrans a b i hab hi h1]))
      ⟨m + 1, by omega⟩ (Nat.succ_pos m)
private lemma noma2LitAux_bounds (ε : Fin N → ℝ) (same : Fin N → Fin N → ℝ)
    (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1) (hs01 : ∀ k j, same k j = 0 ∨ same k j = 1)
    (htrans : ∀ k j i, j < k → i < j → same k j = 1 → same j i = same k i) (k : Fin N) :
    0 < noma2LitAux ε same k.1 k.isLt ∧ noma2LitAux ε same k.1 k.isLt ≤ 1 ∧
      ε k ≤ noma2LitAux ε same k.1 k.isLt := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = m := ⟨k.1, rfl⟩
  induction m using Nat.strong_induction_on generalizing k with | ind m ih =>
    rw [noma2LitAux_eq_one_sub_prod ε same hs01 htrans k]
    have hdiag : noma2LitCoeffAux ε same k k = ε k := by simp [noma2LitCoeffAux]
    simpa [hdiag] using prod_Iic_one_sub_bounds (f := noma2LitCoeffAux ε same k) (k := k)
      (fun i hik ↦ (hs01 k i).elim (fun h0 ↦ by simp [noma2LitCoeffAux, hik, h0]) fun h1 ↦ by
        have hi := ih i.1 (hm ▸ hik) i rfl
        simp [noma2LitCoeffAux, hik, h1, hi.1.le, hi.2.1]) (hdiag ▸ hε0 k) (hdiag ▸ hε1 k)

section Noma2ProbDefs
variable (gain : G → ℝ) (σSq b l : ℝ) (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax)

/-- Literal recursive Scenario 2 failure probability $\hat{\varepsilon}_{\sigma(k)}$ at SIC
rank `k`. -/
def noma2FailProbRank (k : Fin N) : ℝ :=
  let σ := noma2SicOrder (noma2RxPower gain g a)
  noma2LitAux (fun i ↦ shortPacketBler b l (noma2RankSinr gain σSq g a i))
    (fun j i ↦ noma2SameChannel a.discrete (σ j) (σ i)) k.1 k.isLt
/-- Literal recursive Scenario 2 transition coefficient $U_{k,i}$ in SIC rank coordinates. -/
def noma2LitCoeff (k i : Fin N) : ℝ :=
  let σ := noma2SicOrder (noma2RxPower gain g a)
  if i < k then noma2SameChannel a.discrete (σ k) (σ i) * noma2FailProbRank gain σSq b l g a i
  else if i = k then shortPacketBler b l (noma2RankSinr gain σSq g a k) else 0
theorem noma2LitCoeff_def : noma2LitCoeff gain σSq b l g a = fun k i ↦
    let σ := noma2SicOrder (noma2RxPower gain g a)
    if i < k then noma2SameChannel a.discrete (σ k) (σ i) * noma2FailProbRank gain σSq b l g a i
    else if i = k then shortPacketBler b l (noma2RankSinr gain σSq g a k) else 0 := by rfl
/-- Base case `k = 0` of `noma2FailProbRank`. -/
theorem noma2FailProbRank_zero (h0 : 0 < N) : noma2FailProbRank gain σSq b l g a ⟨0, h0⟩ =
    shortPacketBler b l (noma2RankSinr gain σSq g a ⟨0, h0⟩) := by
  dsimp only [noma2FailProbRank]; rw [noma2LitAux]
/-- Recursive step `k + 1` of `noma2FailProbRank`. -/
theorem noma2FailProbRank_succ {k : ℕ} (hk : k + 1 < N) :
    noma2FailProbRank gain σSq b l g a ⟨k + 1, hk⟩ =
      noma2LitCoeff gain σSq b l g a ⟨k + 1, hk⟩ ⟨0, by omega⟩ +
        ∑ j ∈ Finset.Icc (⟨1, by omega⟩ : Fin N) ⟨k + 1, hk⟩,
          noma2LitCoeff gain σSq b l g a ⟨k + 1, hk⟩ j *
            ∏ i ∈ Finset.Iio j, (1 - noma2LitCoeff gain σSq b l g a j i) :=
  noma2LitAux_step _ _ hk
/-- Telescoping product identity for `noma2FailProbRank`. -/
theorem noma2FailProbRank_eq_one_sub_prod (k : Fin N) :
    noma2FailProbRank gain σSq b l g a k =
      1 - ∏ j ∈ Finset.Iic k, (1 - noma2LitCoeff gain σSq b l g a k j) :=
  noma2LitAux_eq_one_sub_prod _ _ (fun _ _ ↦ noma2SameChannel_eq_zero_or_one _ _ _)
    (fun _ _ _ _ _ hkj ↦ noma2SameChannel_trans_eq a.discrete hkj _) k

/-- Serial-SIC repaired Scenario 2 coefficient matrix $U'_{k,i}$ in SIC rank coordinates. -/
def noma2RepairedCoeff (k i : Fin N) : ℝ :=
  let σ := noma2SicOrder (noma2RxPower gain g a)
  if i < k then
    noma2SameChannel a.discrete (σ k) (σ i) * shortPacketBler b l (noma2RankSinr gain σSq g a i)
  else if i = k then shortPacketBler b l (noma2RankSinr gain σSq g a k) else 0
theorem noma2RepairedCoeff_def : noma2RepairedCoeff gain σSq b l g a = fun k i ↦
    let σ := noma2SicOrder (noma2RxPower gain g a)
    if i < k then
      noma2SameChannel a.discrete (σ k) (σ i) * shortPacketBler b l (noma2RankSinr gain σSq g a i)
    else if i = k then shortPacketBler b l (noma2RankSinr gain σSq g a k) else 0 := by rfl
/-- Serial-SIC repaired Scenario 2 decoding failure probability at SIC rank `k : Fin N`. -/
def noma2FailProbRepairedRank (k : Fin N) : ℝ :=
  if _ : k.1 = 0 then shortPacketBler b l (noma2RankSinr gain σSq g a k)
  else let U := noma2RepairedCoeff gain σSq b l g a
    U k ⟨0, k.pos⟩ +
      ∑ j ∈ Finset.Icc (⟨1, by omega⟩ : Fin N) k, U k j * ∏ i ∈ Finset.Iio j, (1 - U j i)
/-- Base case `k = 0` of `noma2FailProbRepairedRank`. -/
theorem noma2FailProbRepairedRank_zero (h0 : 0 < N) :
    noma2FailProbRepairedRank gain σSq b l g a ⟨0, h0⟩ = shortPacketBler b l
      (noma2RankSinr gain σSq g a ⟨0, h0⟩) := by simp [noma2FailProbRepairedRank]
/-- Recursive step `k + 1` of `noma2FailProbRepairedRank`. -/
theorem noma2FailProbRepairedRank_succ {k : ℕ} (hk : k + 1 < N) :
    noma2FailProbRepairedRank gain σSq b l g a ⟨k + 1, hk⟩ =
      noma2RepairedCoeff gain σSq b l g a ⟨k + 1, hk⟩ ⟨0, by omega⟩ +
        ∑ j ∈ Finset.Icc (⟨1, by omega⟩ : Fin N) ⟨k + 1, hk⟩,
          noma2RepairedCoeff gain σSq b l g a ⟨k + 1, hk⟩ j *
            ∏ i ∈ Finset.Iio j, (1 - noma2RepairedCoeff gain σSq b l g a j i) := by
  simp [noma2FailProbRepairedRank]

/-- Literal recursive Scenario 2 decoding failure probability of sensor `n : Fin N`. -/
def noma2FailProb (n : Fin N) : ℝ :=
  noma2FailProbRank gain σSq b l g a ((noma2SicOrder (noma2RxPower gain g a)).symm n)
theorem noma2FailProb_def : noma2FailProb gain σSq b l g a = fun n ↦
    noma2FailProbRank gain σSq b l g a ((noma2SicOrder (noma2RxPower gain g a)).symm n) := by rfl
@[simp] theorem noma2FailProb_apply (n : Fin N) : noma2FailProb gain σSq b l g a n =
    noma2FailProbRank gain σSq b l g a ((noma2SicOrder (noma2RxPower gain g a)).symm n) := by rfl
/-- Serial-SIC repaired Scenario 2 decoding failure probability of sensor `n : Fin N`. -/
def noma2FailProbRepaired (n : Fin N) : ℝ :=
  noma2FailProbRepairedRank gain σSq b l g a ((noma2SicOrder (noma2RxPower gain g a)).symm n)
theorem noma2FailProbRepaired_def : noma2FailProbRepaired gain σSq b l g a = fun n ↦
    noma2FailProbRepairedRank gain σSq b l g a
      ((noma2SicOrder (noma2RxPower gain g a)).symm n) := by rfl
@[simp] theorem noma2FailProbRepaired_apply (n : Fin N) :
    noma2FailProbRepaired gain σSq b l g a n = noma2FailProbRepairedRank gain σSq b l g a
      ((noma2SicOrder (noma2RxPower gain g a)).symm n) := by rfl
end Noma2ProbDefs

section Noma2CoeffApply
variable {gain : G → ℝ} {σSq b l : ℝ} {g : Fin N → Fin M → G} {a : Noma2Action N M Pmax}
@[simp] theorem noma2LitCoeff_apply_lt {k i : Fin N} (hik : i < k) :
    noma2LitCoeff gain σSq b l g a k i = noma2SameChannel a.discrete
      (noma2SicOrder (noma2RxPower gain g a) k) (noma2SicOrder (noma2RxPower gain g a) i) *
        noma2FailProbRank gain σSq b l g a i := by simp [noma2LitCoeff_def, hik]
@[simp] theorem noma2LitCoeff_apply_self (k : Fin N) :
    noma2LitCoeff gain σSq b l g a k k =
      shortPacketBler b l (noma2RankSinr gain σSq g a k) := by simp [noma2LitCoeff_def]
@[simp] theorem noma2LitCoeff_apply_gt {k i : Fin N} (hki : k < i) :
    noma2LitCoeff gain σSq b l g a k i = 0 := by simp [noma2LitCoeff_def, hki.not_gt, hki.ne']
@[simp] theorem noma2RepairedCoeff_apply_lt {k i : Fin N} (hik : i < k) :
    noma2RepairedCoeff gain σSq b l g a k i = noma2SameChannel a.discrete
      (noma2SicOrder (noma2RxPower gain g a) k) (noma2SicOrder (noma2RxPower gain g a) i) *
        shortPacketBler b l (noma2RankSinr gain σSq g a i) := by
  simp [noma2RepairedCoeff_def, hik]
@[simp] theorem noma2RepairedCoeff_apply_self (k : Fin N) :
    noma2RepairedCoeff gain σSq b l g a k k =
      shortPacketBler b l (noma2RankSinr gain σSq g a k) := by simp [noma2RepairedCoeff_def]
@[simp] theorem noma2RepairedCoeff_apply_gt {k i : Fin N} (hki : k < i) :
    noma2RepairedCoeff gain σSq b l g a k i = 0 := by
  simp [noma2RepairedCoeff_def, hki.not_gt, hki.ne']
end Noma2CoeffApply

section Noma2FailProbProps
variable (gain : G → ℝ) (σSq b l : ℝ) (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax)

/-- Telescoping product identity for repaired Eq. (12). -/
theorem noma2FailProbRepairedRank_eq_one_sub_prod (k : Fin N) :
    noma2FailProbRepairedRank gain σSq b l g a k =
      1 - ∏ j ∈ Finset.Iic k, (1 - noma2RepairedCoeff gain σSq b l g a k j) := by
  by_cases hk0 : k.1 = 0
  · have hk : k = ⟨0, k.pos⟩ := Fin.ext hk0
    rw [hk, noma2FailProbRepairedRank_zero, ← hk, fin_Iic_zero_eq hk0]
    simp [noma2RepairedCoeff_apply_self]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = m + 1 := ⟨k.1 - 1, by omega⟩
    rw [show k = ⟨m + 1, by omega⟩ from Fin.ext hm, noma2FailProbRepairedRank_succ]
    exact sum_Icc_sameChannel_prod_eq_one_sub_prod _ (fun x j hjx ↦
      (noma2SameChannel_eq_zero_or_one a.discrete _ _).imp
        (fun h0 ↦ by simp only [noma2RepairedCoeff_apply_lt hjx]; rw [h0, zero_mul])
        (fun h1 i hij ↦ by
          simp only [noma2RepairedCoeff_apply_lt hij, noma2RepairedCoeff_apply_lt (hij.trans hjx)]
          rw [noma2SameChannel_trans_eq a.discrete h1])) ⟨m + 1, by omega⟩ (Nat.succ_pos m)
private lemma noma2FailProbRank_bounds (k : Fin N) :
    0 < noma2FailProbRank gain σSq b l g a k ∧ noma2FailProbRank gain σSq b l g a k ≤ 1 ∧
      shortPacketBler b l (noma2RankSinr gain σSq g a k) ≤
        noma2FailProbRank gain σSq b l g a k :=
  noma2LitAux_bounds _ _ (fun _ ↦ shortPacketBler_pos _ _ _)
    (fun _ ↦ shortPacketBler_le_one _ _ _) (fun _ _ ↦ noma2SameChannel_eq_zero_or_one _ _ _)
    (fun _ _ _ _ _ hkj ↦ noma2SameChannel_trans_eq a.discrete hkj _) k
/-- Literal Scenario 2 decoding failure probability is strictly positive. -/
theorem noma2FailProb_pos (n : Fin N) :
    0 < noma2FailProb gain σSq b l g a n := (noma2FailProbRank_bounds gain σSq b l g a _).1
/-- Literal Scenario 2 decoding failure probability is at most `1`. -/
theorem noma2FailProb_le_one (n : Fin N) :
    noma2FailProb gain σSq b l g a n ≤ 1 := (noma2FailProbRank_bounds gain σSq b l g a _).2.1
private lemma noma2FailProbRepairedRank_bounds (k : Fin N) :
    0 < noma2FailProbRepairedRank gain σSq b l g a k ∧
      noma2FailProbRepairedRank gain σSq b l g a k ≤ 1 ∧
      shortPacketBler b l (noma2RankSinr gain σSq g a k) ≤
        noma2FailProbRepairedRank gain σSq b l g a k := by
  rw [noma2FailProbRepairedRank_eq_one_sub_prod]
  simpa [noma2RepairedCoeff_apply_self] using prod_Iic_one_sub_bounds
    (f := noma2RepairedCoeff gain σSq b l g a k) (k := k) (fun i hik ↦ by
      rw [noma2RepairedCoeff_apply_lt hik]
      exact ⟨mul_nonneg (noma2SameChannel_nonneg _ _ _) (shortPacketBler_nonneg _ _ _),
        (mul_le_of_le_one_left (shortPacketBler_nonneg _ _ _)
          (noma2SameChannel_le_one _ _ _)).trans (shortPacketBler_le_one _ _ _)⟩)
    (noma2RepairedCoeff_apply_self k ▸ shortPacketBler_pos _ _ _)
    (noma2RepairedCoeff_apply_self k ▸ shortPacketBler_le_one _ _ _)
/-- Repaired Scenario 2 decoding failure probability is strictly positive. -/
theorem noma2FailProbRepaired_pos (n : Fin N) : 0 < noma2FailProbRepaired gain σSq b l g a n :=
  (noma2FailProbRepairedRank_bounds gain σSq b l g a _).1
/-- Repaired Scenario 2 decoding failure probability is at most `1`. -/
theorem noma2FailProbRepaired_le_one (n : Fin N) : noma2FailProbRepaired gain σSq b l g a n ≤ 1 :=
  (noma2FailProbRepairedRank_bounds gain σSq b l g a _).2.1
end Noma2FailProbProps

private lemma psiEntry_le_shortPacketBler_rankSinr [NeZero M] {gain : G → ℝ}
    (hgain : ∀ s, 0 ≤ gain s) {σSq b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hσ : 0 < σSq)
    (g : Fin N → Fin M → G) (a : Noma2Action N M Pmax) (n : Fin N) :
    psiEntry gain Pmax σSq b l (g n) ≤ shortPacketBler b l (noma2RankSinr gain σSq g a
      ((noma2SicOrder (noma2RxPower gain g a)).symm n)) := by
  let σ := noma2SicOrder (noma2RxPower gain g a); let k := σ.symm n
  rw [psiEntry_apply]; conv_lhs => rw [← σ.apply_symm_apply n]
  exact antitoneOn_shortPacketBler hb hl (noma2RankSinr_nonneg hgain hσ.le g a k)
    (div_nonneg (mul_nonneg (bestChannelGain_nonneg hgain _)
      ((a.power_nonneg (σ k)).trans (a.power_le (σ k)))) hσ.le)
    (noma2RankSinr_le_bestChannelGain hgain hσ g a k)
/-- Literal Scenario 2 decoding failure probability is bounded below by `psiEntry`. -/
theorem psiEntry_le_noma2FailProb [NeZero M] {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    {σSq b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hσ : 0 < σSq) (g : Fin N → Fin M → G)
    (a : Noma2Action N M Pmax) (n : Fin N) :
    psiEntry gain Pmax σSq b l (g n) ≤ noma2FailProb gain σSq b l g a n :=
  (psiEntry_le_shortPacketBler_rankSinr hgain hb hl hσ g a n).trans
    (noma2FailProbRank_bounds gain σSq b l g a _).2.2
/-- Repaired Scenario 2 decoding failure probability is bounded below by `psiEntry`. -/
theorem psiEntry_le_noma2FailProbRepaired [NeZero M] {gain : G → ℝ} (hgain : ∀ s, 0 ≤ gain s)
    {σSq b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hσ : 0 < σSq) (g : Fin N → Fin M → G)
    (a : Noma2Action N M Pmax) (n : Fin N) :
    psiEntry gain Pmax σSq b l (g n) ≤ noma2FailProbRepaired gain σSq b l g a n :=
  (psiEntry_le_shortPacketBler_rankSinr hgain hb hl hσ g a n).trans
    (noma2FailProbRepairedRank_bounds gain σSq b l g a _).2.2

/-- Single-sensor Scenario 2 action scheduling only `nStar` on its best channel at power `Pmax`. -/
def noma2SingleAction [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (g : Fin N → Fin M → G) (nStar : Fin N) : Noma2Action N M Pmax where
  discrete := (noma2DiscreteEquiv N M).symm
    fun n ↦ if n = nStar then some (bestChannelIdx gain (g nStar)) else none
  power := fun n ↦ if n = nStar then Pmax else 0
  power_nonneg := fun n ↦ by split_ifs <;> linarith
  power_le := fun n ↦ by split_ifs <;> linarith
@[simp] theorem noma2SingleAction_power [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (g : Fin N → Fin M → G) (nStar n : Fin N) :
    (noma2SingleAction hP gain g nStar).power n = if n = nStar then Pmax else 0 := by rfl
@[simp] theorem noma2SingleAction_discrete_d [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (g : Fin N → Fin M → G) (nStar n : Fin N) (m : Fin M) :
    (noma2SingleAction hP gain g nStar).discrete.d n m =
      decide (n = nStar ∧ m = bestChannelIdx gain (g nStar)) := by
  change decide ((if n = nStar then some (bestChannelIdx gain (g nStar)) else none) = some m) = _
  split_ifs with h <;> simp [h, eq_comm]
private lemma noma2SingleAction_sameChannel_self [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (g : Fin N → Fin M → G) (nStar j : Fin N) (hj : j ≠ nStar) :
    noma2SameChannel (noma2SingleAction hP gain g nStar).discrete nStar j = 0 := by
  rw [noma2SameChannel_eq_ite]; simp [hj]
private lemma noma2SingleAction_rankSinr_self [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (σSq : ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    let a := noma2SingleAction hP gain g nStar
    noma2RankSinr gain σSq g a ((noma2SicOrder (noma2RxPower gain g a)).symm nStar) =
      bestChannelGain gain (g nStar) * Pmax / σSq := by
  intro a; let σ := noma2SicOrder (noma2RxPower gain g a); let k := σ.symm nStar
  have hσk : σ k = nStar := σ.apply_symm_apply nStar
  rw [noma2RankSinr_apply]; dsimp only
  rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr fun hki ↦ by
    rw [hσk, noma2SingleAction_sameChannel_self hP gain g nStar _
      (hσk ▸ σ.injective.ne hki.ne'), zero_mul]), zero_add, hσk, noma2RxPower_apply,
    Finset.sum_eq_single (bestChannelIdx gain (g nStar)) (fun m _ hm ↦ by simp [a, hm])
      (absurd (Finset.mem_univ _))]
  simp only [a, noma2SingleAction_discrete_d, noma2SingleAction_power, and_self, decide_true,
    ↓reduceIte]; rw [gain_bestChannelIdx gain (g nStar)]
private lemma prod_Iic_one_sub_eq_single {k : Fin N} {U : Fin N → ℝ} (h0 : ∀ j < k, U j = 0) :
    ∏ j ∈ Finset.Iic k, (1 - U j) = 1 - U k := by
  rw [Finset.prod_eq_single k _ (absurd (Finset.mem_Iic.mpr le_rfl))]
  intro j hj hjk; rw [h0 j (lt_of_le_of_ne (Finset.mem_Iic.mp hj) hjk), sub_zero]

/-- Under `noma2SingleAction`, `noma2FailProb` achieves `psiEntry` for `nStar`. -/
theorem noma2FailProb_noma2SingleAction_self [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (σSq b l : ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    noma2FailProb gain σSq b l g (noma2SingleAction hP gain g nStar) nStar =
      psiEntry gain Pmax σSq b l (g nStar) := by
  let a := noma2SingleAction hP gain g nStar; let σ := noma2SicOrder (noma2RxPower gain g a)
  rw [noma2FailProb_apply, noma2FailProbRank_eq_one_sub_prod, prod_Iic_one_sub_eq_single
    fun j hj ↦ by rw [noma2LitCoeff_apply_lt hj, σ.apply_symm_apply,
      noma2SingleAction_sameChannel_self hP gain g nStar _ fun h ↦
        hj.ne (σ.injective (h.trans (σ.apply_symm_apply nStar).symm)), zero_mul],
    noma2LitCoeff_apply_self, noma2SingleAction_rankSinr_self, psiEntry_apply]; ring
/-- Under `noma2SingleAction`, `noma2FailProbRepaired` achieves `psiEntry` for `nStar`. -/
theorem noma2FailProbRepaired_noma2SingleAction_self [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (σSq b l : ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    noma2FailProbRepaired gain σSq b l g (noma2SingleAction hP gain g nStar) nStar =
      psiEntry gain Pmax σSq b l (g nStar) := by
  let a := noma2SingleAction hP gain g nStar; let σ := noma2SicOrder (noma2RxPower gain g a)
  rw [noma2FailProbRepaired_apply, noma2FailProbRepairedRank_eq_one_sub_prod,
    prod_Iic_one_sub_eq_single fun j hj ↦ by rw [noma2RepairedCoeff_apply_lt hj,
      σ.apply_symm_apply, noma2SingleAction_sameChannel_self hP gain g nStar _ fun h ↦
        hj.ne (σ.injective (h.trans (σ.apply_symm_apply nStar).symm)), zero_mul],
    noma2RepairedCoeff_apply_self, noma2SingleAction_rankSinr_self, psiEntry_apply]; ring

end Scenario2
end Papers.arxiv_2205_12267
end
end
