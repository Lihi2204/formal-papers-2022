/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.Algorithm
public import Papers.arxiv_2210_06845.HomoExtNote
public import Papers.arxiv_2210_06845.ReductionCw

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Fine-Grained Complexity Classification of $\textsc{Hom}(H)$ Parameterized by Clique-Width

This module completes the hardness theorems and final classification results of Ganian, Hamm,
Korchemna, Okrasa, and Simonov (`arXiv:2210.06845`, Sections 1, 5, and 6):

* **`thm_q_exists`** (`\label{thm:q-exists}`, `main-homocliquewidth.tex:718-720`): Lampis's SETH
  hardness theorem for $q$-\textsc{CSP}-$B$.
* **`thm_lower_bound_homoext`** (`\label{thm:lower-bound-homoext}`,
  `main-homocliquewidth.tex:590-594`): SETH lower bound
  $\mathcal{O}^*((s(H_i) - \varepsilon)^{\mathrm{cw}})$ for $\textsc{HomExt}(H)$ when $H$ is
  $H_i$-projective.
* **`thm_lower_bound_homo`** (`\label{thm:lower-bound-homo}`,
  `main-homocliquewidth.tex:124-127, 544, 598-608`): SETH lower bound
  $\mathcal{O}^*((s(H_i) - \varepsilon)^{\mathrm{cw}})$ for $\textsc{Hom}(H)$ when $H$ is a
  connected core that is $H_i$-projective.
* **`thm_main`** (`\label{thm:main}`, `main-homocliquewidth.tex:875-884`): matching algorithmic
  upper bound and SETH lower bound for any graph $H'$ with connected non-trivial core $H$.
* **`thm_main_with_conjecture`** (`\label{thm:main-with-conjecture}`,
  `main-homocliquewidth.tex:899-907`): full classification of $\textsc{Hom}(H')$ for all targets
  with connected non-trivial core assuming `PrimeProjectiveConjecture` and `SETH`.
* **`cor_projective_core`** (`main-homocliquewidth.tex:911-918`): unconditional tight upper and
  SETH-tight lower bound $\mathcal{O}^*(s(H)^{\mathrm{cw}})$ whenever the core $H$ of $H'$ is a
  connected non-trivial projective core.
* **`nonvacuity_wheelGraph6_k3`**: joint non-vacuity witness instantiating `cor_projective_core`
  and `thm_main` on the $7$-vertex wheel graph $W_6$ (`wheelGraph6`) with projective core $K_3$
  ($s(K_3) = 6 < 7 \le s(W_6)$).
-/

public section

open Cslib.Complexity Cslib.Logic.PL Function PaperLib PaperLib.Computability
open PaperLib.SimpleGraph Set Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

/-! ### 1. Core Equivalence on Encoded Decision Problems -/

/-- Homomorphic equivalence with a core `H` of `H'` preserves `HomGivenCw`. -/
theorem homGivenCw_eq_of_isCoreSubgraph {V' V : Type} {H' : _root_.SimpleGraph V'}
    {H : _root_.SimpleGraph V} (hCore : IsCoreSubgraph H H') :
    HomGivenCw H' = HomGivenCw H := by
  ext inp
  simp only [mem_homGivenCw_iff]
  exact (nonempty_hom_iff_of_isCoreSubgraph hCore).symm

/-- Homomorphic equivalence with a core `H` of `H'` preserves `HomProblem`. -/
theorem homProblem_eq_of_isCoreSubgraph {V' V : Type} {H' : _root_.SimpleGraph V'}
    {H : _root_.SimpleGraph V} (hCore : IsCoreSubgraph H H') :
    HomProblem H' = HomProblem H := by
  ext G
  simp only [mem_homProblem_iff]
  exact (nonempty_hom_iff_of_isCoreSubgraph hCore).symm

/-! ### 2. Section 5 Hardness Theorems (`thm:q-exists`, `thm:lower-bound-homoext`,
`thm:lower-bound-homo`) -/

/-- **Theorem (`thm:q-exists`, Lampis 2020, `main-homocliquewidth.tex:718-720`)**: for every
integer $B \ge 2$ and every $\varepsilon > 0$, assuming `SETH`, there exists $q \ge 2$ such that
$n$-variable $q$-\textsc{CSP}-$B$ (`QCSPB q B`) cannot be solved in time
$\mathcal{O}^*((B - \varepsilon)^n)$. -/
theorem thm_q_exists (hSETH : SETH) {B : ℕ} (hB : 2 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 2 ≤ q ∧ ¬ DecidableInBaseExpTime (QCSPB q B) encTableCSP CSP.numVars (B - ε) :=
  SETH.exists_not_decidableInBaseExpTime_qcspb hSETH hB hε

/-- **Theorem (`thm:lower-bound-homoext`, `main-homocliquewidth.tex:590-594`)**: let $H$ be a
finite connected graph with factorization $H \simeq \prod_{j=1}^m H_j$ (`F`) that is
$H_i$-projective (`IsFactorProjective F i`). Assuming `SETH`, for every $\varepsilon > 0$,
$\textsc{HomExt}(H)$ (`HomExtProblem H`) cannot be solved in time
$\mathcal{O}^*((s(H_i) - \varepsilon)^{\mathrm{cw}(G')})$. -/
theorem thm_lower_bound_homoext {V : Type} {rV : ℕ} (eV : V ≃ Fin rV)
    {H : _root_.SimpleGraph V} (hconn : H.Connected)
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) (hSETH : SETH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInBaseExpTime (HomExtProblem H) (encHomExtInst V (encOfEquivFin eV))
        homExtCwParam (symmSignatureNumber (F.factor i) - ε) := by
  have : Finite V := Finite.of_equiv _ eV.symm
  let S₀ := mkRedSetup hconn F i hproj 0
  have hB : 2 ≤ symmSignatureNumber (F.factor i) := S₀.hB_eq ▸ S₀.hB
  obtain ⟨q, _, hnot_qcsp⟩ := thm_q_exists hSETH hB hε
  let S := mkRedSetup hconn F i hproj q
  intro hdec
  apply hnot_qcsp
  have hdec' : DecidableInBaseExpTime (HomExtProblem H) (encHomExtInst V (encOfEquivFin eV))
      homExtCwParam (S.B - ε) := by
    rwa [S.hB_eq]
  have hqcsp_dec : DecidableInBaseExpTime (QCSPB q S.B) encTableCSP CSP.numVars (S.B - ε) :=
    hdec'.of_addReduction (S.computableInPolyTime_qcspToHomExt eV)
      (fun φ ↦ ⟨S.claim_equiv_forward, S.claim_equiv_backward⟩)
      S.qcspToHomExt_cwParam_le
  rwa [S.hB_eq] at hqcsp_dec

/-- **Theorem (`thm:lower-bound-homo`, `main-homocliquewidth.tex:124-127, 544, 598-608`)**: let $H$
be a finite connected core with factorization $H \simeq \prod_{j=1}^m H_j$ (`F`) that is
$H_i$-projective (`IsFactorProjective F i`). Assuming `SETH`, for every $\varepsilon > 0$,
$\textsc{Hom}(H)$ (`HomProblem H`) cannot be solved in time
$\mathcal{O}^*((s(H_i) - \varepsilon)^{\mathrm{cw}(G)})$. -/
theorem thm_lower_bound_homo {V : Type} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (hcore : IsHomCore H)
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) (hSETH : SETH) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInBaseExpTime (HomProblem H) encGraph cwParam
        (symmSignatureNumber (F.factor i) - ε) := by
  classical
  obtain ⟨rV, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  let S₀ := mkRedSetup hconn F i hproj 0
  have hB : 2 ≤ symmSignatureNumber (F.factor i) := S₀.hB_eq ▸ S₀.hB
  obtain ⟨q, _, hnot_qcsp⟩ := thm_q_exists hSETH hB hε
  let S := mkRedSetup hconn F i hproj q
  intro hdec
  apply hnot_qcsp
  have hdec' : DecidableInBaseExpTime (HomProblem H) encGraph cwParam (S.B - ε) := by
    rwa [S.hB_eq]
  obtain ⟨hpoly_ext, hequiv_ext⟩ := thm_homoextiffhomo_equiv eV hcore
  let red : CSP (List (List ℕ)) ℕ → Graph := homoExtToHom eV H ∘ S.qcspToHomExt
  have hpoly_red : ComputableInPolyTime red encTableCSP encGraph :=
    hpoly_ext.comp (S.computableInPolyTime_qcspToHomExt eV)
  have hcorr_red : ∀ φ, φ ∈ QCSPB q S.B ↔ red φ ∈ HomProblem H := fun φ ↦
    ⟨fun hφ ↦ (hequiv_ext (S.qcspToHomExt φ)).mp (S.claim_equiv_forward hφ),
     fun hG ↦ S.claim_equiv_backward ((hequiv_ext (S.qcspToHomExt φ)).mpr hG)⟩
  have hcw_red : ∀ φ, cwParam (red φ) ≤ φ.numVars + (S.stride + rV + 3) := fun φ ↦ by
    obtain ⟨hcw_le_lcw, hlcw_le⟩ := thm_homoextiffhomo_lcw eV H (S.qcspToHomExt φ)
    have h1 := S.qcspToHomExt_linearCliqueWidth_le φ
    rw [cwParam_eq_cliqueWidth]
    dsimp only [red, Function.comp_apply]
    omega
  have hqcsp_dec : DecidableInBaseExpTime (QCSPB q S.B) encTableCSP CSP.numVars (S.B - ε) :=
    hdec'.of_addReduction hpoly_red hcorr_red hcw_red
  rwa [S.hB_eq] at hqcsp_dec

/-! ### 3. Section 6 Main Classification Theorems and Corollaries -/

/-- Every factorization of a nonempty loopless graph has at least one factor (`0 < F.m`). -/
theorem factorization_pos_of_connected {V : Type} {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (F : SymmFactorization (ofSimpleGraph H)) : 0 < F.m := by
  by_contra hm0
  have h0 : F.m = 0 := by omega
  obtain ⟨v₀⟩ := hconn.nonempty
  have hloop_pi : (symmPiTensorProd F.factor).Adj (F.iso v₀) (F.iso v₀) :=
    (symmPiTensorProd_adj _ _ _).mpr fun j ↦ Fin.elim0 (h0 ▸ j)
  have hloop_H : H.Adj v₀ v₀ :=
    (ofSimpleGraph_adj H v₀ v₀).mp (F.iso.map_rel_iff.mp hloop_pi)
  exact H.loopless.irrefl v₀ hloop_H

/-- **Theorem (`thm:main`, `main-homocliquewidth.tex:875-884`)**: let $H'$ be a graph with finite
connected core $H$ (`IsCoreSubgraph H H'`), let $H \simeq \prod_{j=1}^m H_j$ (`F`), and let
$i \in [m]$ maximize $s(H_j)$ (`∀ j, s(H_j) ≤ s(H_i)`):
1. Given a clique-width expression of width $k$, $\textsc{Hom}(H')$ (`HomGivenCw H'`) is decidable
   in time $\mathcal{O}^*(s(H_i)^k)$.
2. Assuming `SETH`, if $H$ is $H_i$-projective (`IsFactorProjective F i`), then for every
   $\varepsilon > 0$, $\textsc{Hom}(H')$ (`HomProblem H'`) cannot be decided in time
   $\mathcal{O}^*((s(H_i) - \varepsilon)^{\mathrm{cw}(G)})$. -/
theorem thm_main {V' V : Type} [Finite V] {H' : _root_.SimpleGraph V'}
    {H : _root_.SimpleGraph V} (hCore : IsCoreSubgraph H H') (hconn : H.Connected)
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hmax : ∀ j : Fin F.m, symmSignatureNumber (F.factor j) ≤ symmSignatureNumber (F.factor i)) :
    DecidableInBaseExpTime (HomGivenCw H') encCwInput CwInput.width
      (symmSignatureNumber (F.factor i)) ∧
    (SETH → IsFactorProjective F i → ∀ {ε : ℝ}, 0 < ε →
      ¬ DecidableInBaseExpTime (HomProblem H') encGraph cwParam
          (symmSignatureNumber (F.factor i) - ε)) := by
  refine ⟨?_, fun hSETH hproj _ hε ↦ ?_⟩
  · rw [homGivenCw_eq_of_isCoreSubgraph hCore]
    exact cor_algorithm_factors H F hmax
  · rw [homProblem_eq_of_isCoreSubgraph hCore]
    exact thm_lower_bound_homo hconn hCore.1 F i hproj hSETH hε

/-- **Theorem (`thm:main-with-conjecture`, `main-homocliquewidth.tex:899-907`)**: let $H'$ be a
graph with finite connected non-trivial core $H$, and let $H \simeq \prod_{j=1}^m H_j$ (`F`) be a
prime factorization of $H$ (`IsPrimeFactorization F`), with maximum factor signature number
$B = \max_{j \in [m]} s(H_j)$:
1. Given a clique-width expression of width $k$, $\textsc{Hom}(H')$ (`HomGivenCw H'`) is decidable
   in time $\mathcal{O}^*(B^k)$.
2. Assuming `PrimeProjectiveConjecture` (`con:prime-projective`) and `SETH`, for every
   $\varepsilon > 0$, $\textsc{Hom}(H')$ (`HomProblem H'`) cannot be decided in time
   $\mathcal{O}^*((B - \varepsilon)^{\mathrm{cw}(G)})$. -/
theorem thm_main_with_conjecture {V' V : Type} [Finite V] {H' : _root_.SimpleGraph V'}
    {H : _root_.SimpleGraph V} (hCore : IsCoreSubgraph H H') (hconn : H.Connected)
    (hntriv : ¬ IsTrivialGraph H) (F : SymmFactorization (ofSimpleGraph H))
    (hprime : IsPrimeFactorization F) :
    let B : ℕ := Finset.univ.sup fun j : Fin F.m ↦ symmSignatureNumber (F.factor j)
    DecidableInBaseExpTime (HomGivenCw H') encCwInput CwInput.width B ∧
    (PrimeProjectiveConjecture → SETH → ∀ {ε : ℝ}, 0 < ε →
      ¬ DecidableInBaseExpTime (HomProblem H') encGraph cwParam (B - ε)) := by
  intro B
  have hpos : 0 < F.m := factorization_pos_of_connected hconn F
  have hne : (Finset.univ : Finset (Fin F.m)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin F.m ↦ symmSignatureNumber (F.factor j)) hne
  have hB_eq : symmSignatureNumber (F.factor i) = B :=
    le_antisymm
      (Finset.le_sup (f := fun j : Fin F.m ↦ symmSignatureNumber (F.factor j))
        (Finset.mem_univ i))
      (Finset.sup_le fun j _ ↦ hi_max j (Finset.mem_univ j))
  obtain ⟨hAlg, hLow⟩ := thm_main hCore hconn F i (fun j ↦ hi_max j (Finset.mem_univ j))
  rw [← hB_eq]
  exact ⟨hAlg, fun hConj hSETH _ hε ↦
    hLow hSETH (hConj V H hconn hntriv hCore.1 F hprime i) hε⟩

/-- **Corollary (`main-homocliquewidth.tex:911-918`)**: let $H'$ be a graph with finite connected
non-trivial projective core $H$ (`IsProjectiveGraph H`). Unconditionally of
`PrimeProjectiveConjecture`:
1. Given a clique-width expression of width $k$, $\textsc{Hom}(H')$ (`HomGivenCw H'`) is decidable
   in time $\mathcal{O}^*(s(H)^k)$.
2. Assuming `SETH`, for every $\varepsilon > 0$, $\textsc{Hom}(H')$ (`HomProblem H'`) cannot be
   decided in time $\mathcal{O}^*((s(H) - \varepsilon)^{\mathrm{cw}(G)})$. -/
theorem cor_projective_core {V' V : Type} [Finite V] {H' : _root_.SimpleGraph V'}
    {H : _root_.SimpleGraph V} (hCore : IsCoreSubgraph H H') (hconn : H.Connected)
    (hntriv : ¬ IsTrivialGraph H) (hproj : IsProjectiveGraph H) :
    DecidableInBaseExpTime (HomGivenCw H') encCwInput CwInput.width (signatureNumber H) ∧
    (SETH → ∀ {ε : ℝ}, 0 < ε →
      ¬ DecidableInBaseExpTime (HomProblem H') encGraph cwParam (signatureNumber H - ε)) := by
  refine ⟨?_, fun hSETH _ hε ↦ ?_⟩
  · rw [homGivenCw_eq_of_isCoreSubgraph hCore]
    exact thm_algorithm_main H
  · rw [homProblem_eq_of_isCoreSubgraph hCore]
    have hfp := (IsProjectiveGraph.isFactorProjective hconn hntriv hproj).2
    have hlow := thm_lower_bound_homo hconn hCore.1
      (singletonFactorization (ofSimpleGraph H)) ⟨0, Nat.one_pos⟩ hfp hSETH hε
    rw [← symmSignatureNumber_ofSimpleGraph]
    exact hlow

/-! ### 4. Joint Non-Vacuity Witness on the Wheel Graph $W_6$ (`wheelGraph6`) and Core $K_3$ -/

/-- Joint non-vacuity witness instantiating `cor_projective_core` (and `thm_main`) on the
$7$-vertex wheel graph $W_6$ (`wheelGraph6`, which is not itself a core and satisfies
$s(W_6) \ge 7$) with its connected non-trivial projective core $K_3$ ($s(K_3) = 6$). -/
theorem nonvacuity_wheelGraph6_k3 :
    IsCoreSubgraph (⊤ : _root_.SimpleGraph (Fin 3)) wheelGraph6 ∧
    (⊤ : _root_.SimpleGraph (Fin 3)).Connected ∧
    ¬ IsTrivialGraph (⊤ : _root_.SimpleGraph (Fin 3)) ∧
    IsProjectiveGraph (⊤ : _root_.SimpleGraph (Fin 3)) ∧
    signatureNumber (⊤ : _root_.SimpleGraph (Fin 3)) = 6 ∧
    6 < signatureNumber wheelGraph6 ∧
    DecidableInBaseExpTime (HomGivenCw wheelGraph6) encCwInput CwInput.width 6 ∧
    (SETH → ∀ {ε : ℝ}, 0 < ε →
      ¬ DecidableInBaseExpTime (HomProblem wheelGraph6) encGraph cwParam (6 - ε)) := by
  obtain ⟨hCore, hgap⟩ := fig1_wheelGraph6_core_and_signature_gap
  have hconn : (⊤ : _root_.SimpleGraph (Fin 3)).Connected :=
    { preconnected := fun u v ↦ by
        by_cases h : u = v
        · subst h; exact _root_.SimpleGraph.Reachable.rfl
        · exact _root_.SimpleGraph.Adj.reachable h
      nonempty := ⟨0⟩ }
  have hntriv : ¬ IsTrivialGraph (⊤ : _root_.SimpleGraph (Fin 3)) := by
    rw [isTrivialGraph_iff]
    rintro ⟨col⟩
    have h01 : col 0 ≠ col 1 := col.valid (by decide)
    have h02 : col 0 ≠ col 2 := col.valid (by decide)
    have h12 : col 1 ≠ col 2 := col.valid (by decide)
    generalize col 0 = c0, col 1 = c1, col 2 = c2 at h01 h02 h12
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all
  have hproj : IsProjectiveGraph (⊤ : _root_.SimpleGraph (Fin 3)) :=
    isProjectiveGraph_completeGraph_fin_three
  have hsK3 : signatureNumber (⊤ : _root_.SimpleGraph (Fin 3)) = 6 := by simp
  obtain ⟨hAlg, hLow⟩ := cor_projective_core hCore hconn hntriv hproj
  rw [hsK3] at hgap hAlg hLow
  exact ⟨hCore, hconn, hntriv, hproj, hsK3, hgap,
    by simpa using hAlg, fun hSETH _ hε ↦ by simpa using hLow hSETH hε⟩

end Papers.arxiv_2210_06845
