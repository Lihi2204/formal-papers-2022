module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v1),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.SystemModel

/-!
# Canonical Product Probability Space Inhabiting System Model Assumptions

This module constructs an explicit product probability space `CanonicalBackhaulOmega N K`
equipped with `canonicalBackhaulMeasure N K s lamD lamE` and verifies that all distributional and
mutual-independence hypotheses of Section II of `arXiv:2212.13931v1` hold simultaneously.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-- Canonical sample space $( \{0, 1\}^N \times \mathbb{R}^N \times \mathbb{R}^{N \times K} )$
for $N$ transmitters, $K$ colluding eavesdroppers, and Bernoulli backhaul links. -/
abbrev CanonicalBackhaulOmega (N K : ℕ) : Type :=
  (Fin N → Bool) × (Fin N → ℝ) × (Fin N → Fin K → ℝ)

/-- Canonical product probability measure on `CanonicalBackhaulOmega N K` realizing i.i.d.
$\mathrm{Bernoulli}(s)$ backhaul links, i.i.d. $\mathrm{Exp}(\lambda_{\mathrm{D}})$ destination
channel SNRs, and independent $\mathrm{Exp}(\lambda_{\mathrm{E}}^{(k)})$ eavesdropper
channel SNRs. -/
def canonicalBackhaulMeasure (N K : ℕ) (s lamD : ℝ) (lamE : Fin K → ℝ) :
    Measure (CanonicalBackhaulOmega N K) :=
  (Measure.pi fun _ : Fin N ↦ bernoulliBool s).prod
    ((Measure.pi fun _ : Fin N ↦ expMeasure lamD).prod
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun k : Fin K ↦
        expMeasure (lamE k)))

/-- Definitional unfolding lemma for `canonicalBackhaulMeasure`. -/
lemma canonicalBackhaulMeasure_def (N K : ℕ) (s lamD : ℝ) (lamE : Fin K → ℝ) :
    canonicalBackhaulMeasure N K s lamD lamE =
      (Measure.pi fun _ : Fin N ↦ bernoulliBool s).prod
        ((Measure.pi fun _ : Fin N ↦ expMeasure lamD).prod
          (Measure.pi fun _ : Fin N ↦ Measure.pi fun k : Fin K ↦
            expMeasure (lamE k))) :=
  rfl

/-- For valid system parameters ($0 \le s \le 1$, $\lambda_{\mathrm{D}} > 0$, and
$\lambda_{\mathrm{E}}^{(k)} > 0$ for all $k$), `canonicalBackhaulMeasure N K s lamD lamE` is a
probability measure. -/
theorem isProbabilityMeasure_canonicalBackhaulMeasure (N K : ℕ) {s lamD : ℝ}
    {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE : ∀ k, 0 < lamE k) :
    IsProbabilityMeasure (canonicalBackhaulMeasure N K s lamD lamE) := by
  have hB : IsProbabilityMeasure (bernoulliBool s) := isProbabilityMeasure_bernoulliBool hs0 hs1
  have hD : IsProbabilityMeasure (expMeasure lamD) := isProbabilityMeasure_expMeasure hlamD
  have hE : ∀ k, IsProbabilityMeasure (expMeasure (lamE k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  rw [canonicalBackhaulMeasure_def]
  infer_instance

/-- Backhaul link activity indicator $B_n$ on `CanonicalBackhaulOmega N K`. -/
def canonicalBackhaulB (N K : ℕ) (n : Fin N) (ω : CanonicalBackhaulOmega N K) : Bool :=
  ω.1 n

/-- Destination link instantaneous SNR $\Gamma_{\mathrm{SD}}^{(n)}$ on
`CanonicalBackhaulOmega N K`. -/
def canonicalBackhaulSD (N K : ℕ) (n : Fin N) (ω : CanonicalBackhaulOmega N K) : ℝ :=
  ω.2.1 n

/-- Eavesdropper link instantaneous SNR $|h_{\mathrm{SE}}^{(n,k)}|^2$ on
`CanonicalBackhaulOmega N K`. -/
def canonicalBackhaulSELink (N K : ℕ) (n : Fin N) (k : Fin K)
    (ω : CanonicalBackhaulOmega N K) : ℝ :=
  ω.2.2 n k

/-- Colluding MRC eavesdropper SNR $\Gamma_{\mathrm{SE}}^{(n)}$ on
`CanonicalBackhaulOmega N K`. -/
def canonicalBackhaulSE (N K : ℕ) (n : Fin N) (ω : CanonicalBackhaulOmega N K) : ℝ :=
  colludingEavesSNR (canonicalBackhaulSELink N K) n ω

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

private lemma canonicalBackhaulMeasure_map_snd_snd (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    (canonicalBackhaulMeasure N K s lamD lamE).map
      (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.2) =
      Measure.pi fun _ : Fin N ↦ Measure.pi fun k : Fin K ↦ expMeasure (lamE k) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  have hcomp : (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [canonicalBackhaulMeasure_def, hcomp, ← Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- Distributional law of `canonicalBackhaulB N K n` under `canonicalBackhaulMeasure`. -/
theorem hasLaw_canonicalBackhaulB (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k)
    (n : Fin N) :
    HasLaw (canonicalBackhaulB N K n) (bernoulliBool s)
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  rw [canonicalBackhaulMeasure_def]
  exact ((measurePreserving_eval (fun _ : Fin N ↦ bernoulliBool s) n).comp
    (measurePreserving_fst)).hasLaw

/-- Distributional law of `canonicalBackhaulSD N K n` under `canonicalBackhaulMeasure`. -/
theorem hasLaw_canonicalBackhaulSD (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k)
    (n : Fin N) :
    HasLaw (canonicalBackhaulSD N K n) (expMeasure lamD)
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  rw [canonicalBackhaulMeasure_def]
  exact (((measurePreserving_eval (fun _ : Fin N ↦ expMeasure lamD) n).comp
    (measurePreserving_fst)).comp (measurePreserving_snd)).hasLaw

/-- Distributional law of `canonicalBackhaulSELink N K n k` under `canonicalBackhaulMeasure`. -/
theorem hasLaw_canonicalBackhaulSELink (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k)
    (n : Fin N) (k : Fin K) :
    HasLaw (canonicalBackhaulSELink N K n k) (expMeasure (lamE k))
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k' ↦ isProbabilityMeasure_expMeasure (hlamE k')
  rw [canonicalBackhaulMeasure_def]
  exact ((((measurePreserving_eval (fun k' : Fin K ↦ expMeasure (lamE k'))
    k).comp (measurePreserving_eval (fun _ : Fin N ↦
      Measure.pi fun k' : Fin K ↦ expMeasure (lamE k')) n)).comp
    (measurePreserving_snd)).comp (measurePreserving_snd)).hasLaw

/-- Independence of backhaul link indicators `canonicalBackhaulB N K` under
`canonicalBackhaulMeasure`. -/
theorem iIndepFun_canonicalBackhaulB (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    iIndepFun (canonicalBackhaulB N K) (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE
  change iIndepFun (fun n (ω : CanonicalBackhaulOmega N K) ↦ ω.1 n) _
  rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)]
  have hmap : (canonicalBackhaulMeasure N K s lamD lamE).map
      (fun (ω : CanonicalBackhaulOmega N K) n ↦ ω.1 n) =
      Measure.pi fun _ : Fin N ↦ bernoulliBool s := by
    have hfst : (fun (ω : CanonicalBackhaulOmega N K) n ↦ ω.1 n) = Prod.fst := rfl
    rw [canonicalBackhaulMeasure_def, hfst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hmap]
  congr 1
  funext n
  exact (hasLaw_canonicalBackhaulB N K hs0 hs1 hlamD hlamE n).map_eq.symm

/-- Independence of destination SNRs `canonicalBackhaulSD N K` under
`canonicalBackhaulMeasure`. -/
theorem iIndepFun_canonicalBackhaulSD (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    iIndepFun (canonicalBackhaulSD N K) (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE
  change iIndepFun (fun n (ω : CanonicalBackhaulOmega N K) ↦ ω.2.1 n) _
  rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)]
  have hmap : (canonicalBackhaulMeasure N K s lamD lamE).map
      (fun (ω : CanonicalBackhaulOmega N K) n ↦ ω.2.1 n) =
      Measure.pi fun _ : Fin N ↦ expMeasure lamD := by
    have hcomp : (fun (ω : CanonicalBackhaulOmega N K) n ↦ ω.2.1 n) =
        Prod.fst ∘ Prod.snd := rfl
    rw [canonicalBackhaulMeasure_def, hcomp, ← Measure.map_map measurable_fst measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hmap]
  congr 1
  funext n
  exact (hasLaw_canonicalBackhaulSD N K hs0 hs1 hlamD hlamE n).map_eq.symm

/-- Independence of eavesdropper link SNRs `canonicalBackhaulSELink N K n` across colluding
eavesdroppers for a fixed transmitter `n`. -/
theorem iIndepFun_canonicalBackhaulSELink (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) (n : Fin N) :
    iIndepFun (canonicalBackhaulSELink N K n) (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE
  change iIndepFun (fun k (ω : CanonicalBackhaulOmega N K) ↦ ω.2.2 n k) _
  rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)]
  have hmap : (canonicalBackhaulMeasure N K s lamD lamE).map
      (fun (ω : CanonicalBackhaulOmega N K) k ↦ ω.2.2 n k) =
      Measure.pi fun k : Fin K ↦ expMeasure (lamE k) := by
    have hcomp : (fun (ω : CanonicalBackhaulOmega N K) k ↦ ω.2.2 n k) =
        (fun g : Fin N → Fin K → ℝ ↦ g n) ∘ (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.2) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) (by fun_prop),
      canonicalBackhaulMeasure_map_snd_snd N K hs0 hs1 hlamD hlamE,
      (measurePreserving_eval
        (fun _ : Fin N ↦ Measure.pi fun k : Fin K ↦ expMeasure (lamE k)) n).map_eq]
  rw [hmap]
  congr 1
  funext k
  have hk_law := (hasLaw_canonicalBackhaulSELink N K hs0 hs1 hlamD hlamE n k).map_eq
  exact hk_law.symm

/-- Distributional law of `canonicalBackhaulSE N K n` under `canonicalBackhaulMeasure`. -/
theorem hasLaw_canonicalBackhaulSE (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k)
    (n : Fin N) :
    HasLaw (canonicalBackhaulSE N K n) (TauCeti.Probability.hypoexponentialMeasure lamE)
      (canonicalBackhaulMeasure N K s lamD lamE) :=
  hasLaw_colludingEavesSNR n
    (iIndepFun_canonicalBackhaulSELink N K hs0 hs1 hlamD hlamE n)
    (hasLaw_canonicalBackhaulSELink N K hs0 hs1 hlamD hlamE n)

/-- Independence of colluding eavesdropper SNRs `canonicalBackhaulSE N K` across transmitters
under `canonicalBackhaulMeasure`. -/
theorem iIndepFun_canonicalBackhaulSE (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    iIndepFun (canonicalBackhaulSE N K) (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE
  let f : (Fin K → ℝ) → ℝ := fun v ↦ ∑ k, v k
  have hf : Measurable f := Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k
  have hmeas_se : ∀ n, AEMeasurable (fun ω : CanonicalBackhaulOmega N K ↦ f (ω.2.2 n))
      (canonicalBackhaulMeasure N K s lamD lamE) := fun n ↦
    (hf.comp (((measurable_pi_apply n).comp measurable_snd).comp measurable_snd)).aemeasurable
  change iIndepFun (fun n (ω : CanonicalBackhaulOmega N K) ↦ f (ω.2.2 n)) _
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas_se]
  have hm1 : Measurable (fun (g : Fin N → Fin K → ℝ) n ↦ f (g n)) :=
    Measurable.of_eval fun n ↦ hf.comp (measurable_pi_apply n)
  have hmap : (canonicalBackhaulMeasure N K s lamD lamE).map
      (fun (ω : CanonicalBackhaulOmega N K) n ↦ f (ω.2.2 n)) =
      Measure.pi fun _ : Fin N ↦ (Measure.pi fun k : Fin K ↦ expMeasure (lamE k)).map f := by
    have hcomp : (fun (ω : CanonicalBackhaulOmega N K) n ↦ f (ω.2.2 n)) =
        (fun (g : Fin N → Fin K → ℝ) n ↦ f (g n)) ∘
          (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.2) := rfl
    rw [hcomp, ← Measure.map_map hm1 (by fun_prop),
      canonicalBackhaulMeasure_map_snd_snd N K hs0 hs1 hlamD hlamE,
      Measure.pi_map_pi fun _ ↦ hf.aemeasurable]
  rw [hmap]
  congr 1
  funext n
  have hm2 : Measurable (fun g : Fin N → Fin K → ℝ ↦ f (g n)) :=
    hf.comp (measurable_pi_apply n)
  have hn : (canonicalBackhaulMeasure N K s lamD lamE).map
      (fun ω : CanonicalBackhaulOmega N K ↦ f (ω.2.2 n)) =
      (Measure.pi fun k : Fin K ↦ expMeasure (lamE k)).map f := by
    have hcomp : (fun ω : CanonicalBackhaulOmega N K ↦ f (ω.2.2 n)) =
        (fun g : Fin N → Fin K → ℝ ↦ f (g n)) ∘
          (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.2) := rfl
    rw [hcomp, ← Measure.map_map hm2 (by fun_prop),
      canonicalBackhaulMeasure_map_snd_snd N K hs0 hs1 hlamD hlamE]
    change ((Measure.pi fun _ : Fin N ↦
      Measure.pi fun k : Fin K ↦ expMeasure (lamE k))).map (f ∘ fun g ↦ g n) = _
    rw [← Measure.map_map hf (measurable_pi_apply n),
      (measurePreserving_eval
        (fun _ : Fin N ↦ Measure.pi fun k : Fin K ↦ expMeasure (lamE k)) n).map_eq]
  exact hn.symm

/-- Mutual independence of the backhaul vector and the channel-SNR pair on
`CanonicalBackhaulOmega N K`. -/
theorem indepFun_canonicalBackhaul_B_SD_SE (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    IndepFun (fun ω : CanonicalBackhaulOmega N K ↦ ω.1) (fun ω ↦ (ω.2.1, ω.2.2))
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  rw [canonicalBackhaulMeasure_def]
  exact indepFun_prod_fst_snd _ _

/-- Mutual independence of the destination-SNR vector and `(backhaul, eavesdropper)` on
`CanonicalBackhaulOmega N K`. -/
theorem indepFun_canonicalBackhaul_SD_B_SE (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    IndepFun (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.1) (fun ω ↦ (ω.1, ω.2.2))
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k ↦ isProbabilityMeasure_expMeasure (hlamE k)
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE
  rw [canonicalBackhaulMeasure_def]
  let μ1 : Measure (Fin N → Bool) := Measure.pi fun _ ↦ bernoulliBool s
  let μ2 : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ expMeasure lamD
  let μ3 : Measure (Fin N → Fin K → ℝ) :=
    Measure.pi fun _ ↦ Measure.pi fun k ↦ expMeasure (lamE k)
  change IndepFun (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.1) (fun ω ↦ (ω.1, ω.2.2))
    (μ1.prod (μ2.prod μ3))
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  let φ : CanonicalBackhaulOmega N K →
      (Fin N → ℝ) × (Fin N → Bool) × (Fin N → Fin K → ℝ) :=
    fun ω ↦ (ω.2.1, (ω.1, ω.2.2))
  have hφ : Measurable φ :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hfst_eq : (μ1.prod (μ2.prod μ3)).map
      (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.1) = μ2 := by
    have hcomp : (fun ω : CanonicalBackhaulOmega N K ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd_eq : (μ1.prod (μ2.prod μ3)).map
      (fun ω : CanonicalBackhaulOmega N K ↦ (ω.1, ω.2.2)) = μ1.prod μ3 := by
    have hcomp : (fun ω : CanonicalBackhaulOmega N K ↦ (ω.1, ω.2.2)) =
        Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_prod_map μ1 (μ2.prod μ3) measurable_id measurable_snd]
    simp
  rw [hfst_eq, hsnd_eq]
  refine (Measure.prod_eq fun s2 s13 hs2 hs13 ↦ ?_).symm
  rw [Measure.map_apply hφ (hs2.prod hs13)]
  let f : CanonicalBackhaulOmega N K → ENNReal := fun ω ↦
    Set.indicator s2 (fun _ ↦ (1 : ENNReal)) ω.2.1 *
      Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (ω.1, ω.2.2)
  have hf : Measurable f :=
    ((Measurable.indicator measurable_const hs2).comp (measurable_fst.comp measurable_snd)).mul
      ((Measurable.indicator measurable_const hs13).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hind_pre : ((φ ⁻¹' (s2 ×ˢ s13)).indicator (fun _ ↦ (1 : ENNReal))) = f := by
    ext ω
    by_cases h1 : ω.2.1 ∈ s2 <;> by_cases h2 : (ω.1, ω.2.2) ∈ s13 <;>
      simp [f, φ, Set.indicator, h1, h2]
  rw [← setLIntegral_one, ← lintegral_indicator (hφ (hs2.prod hs13)), hind_pre,
    lintegral_prod f hf.aemeasurable]
  have hinner : ∀ x1 : Fin N → Bool,
      ∫⁻ x23 : (Fin N → ℝ) × (Fin N → Fin K → ℝ), f (x1, x23) ∂(μ2.prod μ3) =
        μ2 s2 * ∫⁻ x3 : Fin N → Fin K → ℝ,
          Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (x1, x3) ∂μ3 := by
    intro x1
    rw [lintegral_prod (fun x23 ↦ f (x1, x23))
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    have hinner2 : ∀ x2 : Fin N → ℝ,
        (∫⁻ x3 : Fin N → Fin K → ℝ,
          Set.indicator s2 (fun _ ↦ (1 : ENNReal)) x2 *
            Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (x1, x3) ∂μ3) =
          Set.indicator s2 (fun _ ↦ (1 : ENNReal)) x2 *
            ∫⁻ x3 : Fin N → Fin K → ℝ,
              Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (x1, x3) ∂μ3 := fun x2 ↦
      lintegral_const_mul _
        ((Measurable.indicator measurable_const hs13).comp (measurable_const.prodMk measurable_id))
    simp_rw [f, hinner2]
    rw [lintegral_mul_const _ (Measurable.indicator measurable_const hs2),
      lintegral_indicator hs2, setLIntegral_one]
  simp_rw [hinner]
  rw [lintegral_const_mul _
      (Measurable.lintegral_prod_right' (Measurable.indicator measurable_const hs13)),
    ← lintegral_prod _ (Measurable.indicator measurable_const hs13).aemeasurable,
    lintegral_indicator hs13, setLIntegral_one]

/-- Almost-sure nonnegativity of `canonicalBackhaulSD N K n` under `canonicalBackhaulMeasure`. -/
theorem ae_nonneg_canonicalBackhaulSD (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    ∀ᵐ ω ∂canonicalBackhaulMeasure N K s lamD lamE, ∀ n, 0 ≤ canonicalBackhaulSD N K n ω := by
  rw [ae_all_iff]
  intro n
  exact (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
    (hasLaw_canonicalBackhaulSD N K hs0 hs1 hlamD hlamE n)).mono fun _ h ↦ h.le

/-- Almost-sure nonnegativity of `canonicalBackhaulSELink N K n k` under
`canonicalBackhaulMeasure`. -/
theorem ae_nonneg_canonicalBackhaulSELink (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    ∀ᵐ ω ∂canonicalBackhaulMeasure N K s lamD lamE,
      ∀ n k, 0 ≤ canonicalBackhaulSELink N K n k ω := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro k
  exact (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
    (hasLaw_canonicalBackhaulSELink N K hs0 hs1 hlamD hlamE n k)).mono fun _ h ↦ h.le

/-- Almost-sure nonnegativity of `canonicalBackhaulSE N K n` under `canonicalBackhaulMeasure`. -/
theorem ae_nonneg_canonicalBackhaulSE (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    ∀ᵐ ω ∂canonicalBackhaulMeasure N K s lamD lamE, ∀ n, 0 ≤ canonicalBackhaulSE N K n ω := by
  filter_upwards [ae_nonneg_canonicalBackhaulSELink N K hs0 hs1 hlamD hlamE] with ω hω n
  rw [canonicalBackhaulSE, colludingEavesSNR_apply]
  exact Finset.sum_nonneg fun k _ ↦ hω n k

end Papers.arxiv_2212_13931
