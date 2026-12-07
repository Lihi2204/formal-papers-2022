module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.CoveringsPacking449States
import Papers.arxiv_2203_02283.CoveringsPacking449Cert00
import Papers.arxiv_2203_02283.CoveringsPacking449Cert01
import Papers.arxiv_2203_02283.CoveringsPacking449Cert02
import Papers.arxiv_2203_02283.CoveringsPacking449Cert03
import Papers.arxiv_2203_02283.CoveringsPacking449Cert04
import Papers.arxiv_2203_02283.CoveringsPacking449Cert05
import Papers.arxiv_2203_02283.CoveringsPacking449Cert06
import Papers.arxiv_2203_02283.CoveringsPacking449Cert07
import Papers.arxiv_2203_02283.CoveringsPacking449Cert08
import Papers.arxiv_2203_02283.CoveringsPacking449Cert09
import Papers.arxiv_2203_02283.CoveringsPacking449Cert10
import Papers.arxiv_2203_02283.CoveringsPacking449Cert11
import Papers.arxiv_2203_02283.CoveringsPacking449Cert12
import Papers.arxiv_2203_02283.CoveringsPacking449Cert13
import Papers.arxiv_2203_02283.CoveringsPacking449Cert14
import Papers.arxiv_2203_02283.CoveringsPacking449Cert15
import Papers.arxiv_2203_02283.CoveringsPacking449Cert16
import Papers.arxiv_2203_02283.CoveringsPacking449Cert17
import Papers.arxiv_2203_02283.CoveringsPacking449Cert18
import Papers.arxiv_2203_02283.CoveringsPacking449Cert19
import Papers.arxiv_2203_02283.CoveringsPacking449Cert20
import Papers.arxiv_2203_02283.CoveringsPacking449Cert21
import Papers.arxiv_2203_02283.CoveringsPacking449Cert22
import Papers.arxiv_2203_02283.CoveringsPacking449Cert23
import Papers.arxiv_2203_02283.CoveringsPacking449Cert24
import Papers.arxiv_2203_02283.CoveringsPacking449Cert25
import Papers.arxiv_2203_02283.CoveringsPacking449Cert26
import Papers.arxiv_2203_02283.CoveringsPacking449Cert27
import Papers.arxiv_2203_02283.CoveringsPacking449Cert28
import Papers.arxiv_2203_02283.CoveringsPacking449Cert29
import Papers.arxiv_2203_02283.CoveringsPacking449Cert30
import Papers.arxiv_2203_02283.CoveringsPacking449Cert31
import Papers.arxiv_2203_02283.CoveringsPacking449Cert32
import Papers.arxiv_2203_02283.CoveringsPacking449Cert33
import Papers.arxiv_2203_02283.CoveringsPacking449Cert34
import Papers.arxiv_2203_02283.CoveringsPacking449Cert35
import Papers.arxiv_2203_02283.CoveringsPacking449Cert36
import Papers.arxiv_2203_02283.CoveringsPacking449Cert37
import Papers.arxiv_2203_02283.CoveringsPacking449Cert38
import Papers.arxiv_2203_02283.CoveringsPacking449Cert39

/-!
# Top-Level Farkas Certificates for `T_{4,4}(9) ≤ 69` (`arXiv:2203.02283`)
-/

public section

namespace Papers.arxiv_2203_02283

private theorem exists_cert_brVar (st : TreeState) (j k : Nat) (hj : j < 126)
    (hl : ∃ ct, checkState (stepVarL st j k) ct = true)
    (hr : ∃ ct, checkState (stepVarR st j k) ct = true) :
    ∃ ct, checkState st ct = true := by
  rcases hl with ⟨cl, hcl⟩; rcases hr with ⟨cr, hcr⟩
  exact ⟨.brVar j k cl cr, checkState_brVar st j k hj cl cr hcl hcr⟩

private theorem exists_cert_brN0 (st : TreeState) (k : Nat)
    (hl : ∃ ct, checkState (stepN0L st k) ct = true)
    (hr : ∃ ct, checkState (stepN0R st k) ct = true) :
    ∃ ct, checkState st ct = true := by
  rcases hl with ⟨cl, hcl⟩; rcases hr with ⟨cr, hcr⟩
  exact ⟨.brN0 k cl cr, checkState_brN0 st k cl cr hcl hcr⟩

private theorem exists_cert_brDeg (st : TreeState) (v k : Nat) (hv : v < 9)
    (hl : ∃ ct, checkState (stepDegL st v k) ct = true)
    (hr : ∃ ct, checkState (stepDegR st v k) ct = true) :
    ∃ ct, checkState st ct = true := by
  rcases hl with ⟨cl, hcl⟩; rcases hr with ⟨cr, hcr⟩
  exact ⟨.brDeg v k cl cr, checkState_brDeg st v k hv cl cr hcl hcr⟩

/-- Verified Farkas certificate for `CASE1`. -/
theorem cert_CASE1 : ∃ ct : CertTree, checkState stInitCASE1 ct = true :=
  certSub_0

/-- Verified Farkas certificate for `CASE2A`. -/
theorem cert_CASE2A : ∃ ct : CertTree, checkState stInitCASE2A ct = true :=
  certSub_1

/-- Verified Farkas certificate for `W5000`. -/
theorem cert_W5000 : ∃ ct : CertTree, checkState stInitW5000 ct = true :=
  certSub_2

/-- Verified Farkas certificate for `W4100`. -/
theorem cert_W4100 : ∃ ct : CertTree, checkState stInitW4100 ct = true :=
  certSub_3

/-- Verified Farkas certificate for `W3200`. -/
theorem cert_W3200 : ∃ ct : CertTree, checkState stInitW3200 ct = true :=
  certSub_4

/-- Verified Farkas certificate for `W3110`. -/
theorem cert_W3110 : ∃ ct : CertTree, checkState stInitW3110 ct = true :=
  certSub_5

/-- Verified Farkas certificate for `W2210`. -/
theorem cert_W2210 : ∃ ct : CertTree, checkState stInitW2210 ct = true :=
  certSub_6

/-- Verified Farkas certificate for `W2111`. -/
theorem cert_W2111 : ∃ ct : CertTree, checkState stInitW2111 ct = true :=
  certSub_7

private theorem topTh_K33_GE40_7 : ∃ ct, checkState (stepVarR (stepVarL (stepDegL (stepVarL
    (stepN0L (stepVarR (stepDegR (stInitK33GE40) 3 38) 78 0) 3) 8 0) 2 38) 83 0) 95 0) ct =
    true :=
  exists_cert_brVar _ 48 0 (by decide) certSub_11 certSub_12
private theorem topTh_K33_GE40_6 : ∃ ct, checkState (stepVarL (stepDegL (stepVarL (stepN0L
    (stepVarR (stepDegR (stInitK33GE40) 3 38) 78 0) 3) 8 0) 2 38) 83 0) ct = true :=
  exists_cert_brVar _ 95 0 (by decide) certSub_10 topTh_K33_GE40_7
private theorem topTh_K33_GE40_9 : ∃ ct, checkState (stepVarL (stepVarR (stepDegL (stepVarL
    (stepN0L (stepVarR (stepDegR (stInitK33GE40) 3 38) 78 0) 3) 8 0) 2 38) 83 0) 114 0) ct =
    true :=
  exists_cert_brVar _ 69 0 (by decide) certSub_13 certSub_14
private theorem topTh_K33_GE40_8 : ∃ ct, checkState (stepVarR (stepDegL (stepVarL (stepN0L
    (stepVarR (stepDegR (stInitK33GE40) 3 38) 78 0) 3) 8 0) 2 38) 83 0) ct = true :=
  exists_cert_brVar _ 114 0 (by decide) topTh_K33_GE40_9 certSub_15
private theorem topTh_K33_GE40_5 : ∃ ct, checkState (stepDegL (stepVarL (stepN0L (stepVarR
    (stepDegR (stInitK33GE40) 3 38) 78 0) 3) 8 0) 2 38) ct = true :=
  exists_cert_brVar _ 83 0 (by decide) topTh_K33_GE40_6 topTh_K33_GE40_8
private theorem topTh_K33_GE40_4 : ∃ ct, checkState (stepVarL (stepN0L (stepVarR (stepDegR
    (stInitK33GE40) 3 38) 78 0) 3) 8 0) ct = true :=
  exists_cert_brDeg _ 2 38 (by decide) topTh_K33_GE40_5 certSub_16
private theorem topTh_K33_GE40_3 : ∃ ct, checkState (stepN0L (stepVarR (stepDegR (stInitK33GE40)
    3 38) 78 0) 3) ct = true :=
  exists_cert_brVar _ 8 0 (by decide) topTh_K33_GE40_4 certSub_17
private theorem topTh_K33_GE40_2 : ∃ ct, checkState (stepVarR (stepDegR (stInitK33GE40) 3 38) 78
    0) ct = true :=
  exists_cert_brN0 _ 3 topTh_K33_GE40_3 certSub_18
private theorem topTh_K33_GE40_1 : ∃ ct, checkState (stepDegR (stInitK33GE40) 3 38) ct = true :=
  exists_cert_brVar _ 78 0 (by decide) certSub_9 topTh_K33_GE40_2
private theorem topTh_K33_GE40_0 : ∃ ct, checkState (stInitK33GE40) ct = true :=
  exists_cert_brDeg _ 3 38 (by decide) certSub_8 topTh_K33_GE40_1
/-- Verified Farkas certificate for `K33_GE40`. -/
theorem cert_K33_GE40 : ∃ ct : CertTree, checkState stInitK33GE40 ct = true :=
  topTh_K33_GE40_0

private theorem topTh_PRISM_GE40_8 : ∃ ct, checkState (stepVarR (stepVarR (stepVarL (stepVarL
    (stepVarL (stepVarL (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 112
    0) 9 0) 55 0) ct = true :=
  exists_cert_brVar _ 100 0 (by decide) certSub_21 certSub_22
private theorem topTh_PRISM_GE40_7 : ∃ ct, checkState (stepVarR (stepVarL (stepVarL (stepVarL
    (stepVarL (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 112 0) 9 0) ct
    = true :=
  exists_cert_brVar _ 55 0 (by decide) certSub_20 topTh_PRISM_GE40_8
private theorem topTh_PRISM_GE40_6 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 112 0) ct = true :=
  exists_cert_brVar _ 9 0 (by decide) certSub_19 topTh_PRISM_GE40_7
private theorem topTh_PRISM_GE40_5 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) ct = true :=
  exists_cert_brVar _ 112 0 (by decide) topTh_PRISM_GE40_6 certSub_23
private theorem topTh_PRISM_GE40_4 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) ct = true :=
  exists_cert_brVar _ 4 0 (by decide) topTh_PRISM_GE40_5 certSub_24
private theorem topTh_PRISM_GE40_13 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stepVarR (stepVarL (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 53
    0) 112 0) 10 0) ct = true :=
  exists_cert_brVar _ 17 0 (by decide) certSub_25 certSub_26
private theorem topTh_PRISM_GE40_12 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarR
    (stepVarL (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 53 0) 112 0)
    ct = true :=
  exists_cert_brVar _ 10 0 (by decide) topTh_PRISM_GE40_13 certSub_27
private theorem topTh_PRISM_GE40_11 : ∃ ct, checkState (stepVarL (stepVarL (stepVarR (stepVarL
    (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 53 0) ct = true :=
  exists_cert_brVar _ 112 0 (by decide) topTh_PRISM_GE40_12 certSub_28
private theorem topTh_PRISM_GE40_15 : ∃ ct, checkState (stepVarL (stepVarR (stepVarL (stepVarR
    (stepVarL (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 53 0) 112 0)
    ct = true :=
  exists_cert_brVar _ 80 0 (by decide) certSub_29 certSub_30
private theorem topTh_PRISM_GE40_14 : ∃ ct, checkState (stepVarR (stepVarL (stepVarR (stepVarL
    (stepVarL (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) 53 0) ct = true :=
  exists_cert_brVar _ 112 0 (by decide) topTh_PRISM_GE40_15 certSub_31
private theorem topTh_PRISM_GE40_10 : ∃ ct, checkState (stepVarL (stepVarR (stepVarL (stepVarL
    (stepVarL (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) 4 0) ct = true :=
  exists_cert_brVar _ 53 0 (by decide) topTh_PRISM_GE40_11 topTh_PRISM_GE40_14
private theorem topTh_PRISM_GE40_9 : ∃ ct, checkState (stepVarR (stepVarL (stepVarL (stepVarL
    (stInitPrismGE40) 87 0) 73 0) 49 0) 20 0) ct = true :=
  exists_cert_brVar _ 4 0 (by decide) topTh_PRISM_GE40_10 certSub_32
private theorem topTh_PRISM_GE40_3 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL
    (stInitPrismGE40) 87 0) 73 0) 49 0) ct = true :=
  exists_cert_brVar _ 20 0 (by decide) topTh_PRISM_GE40_4 topTh_PRISM_GE40_9
private theorem topTh_PRISM_GE40_2 : ∃ ct, checkState (stepVarL (stepVarL (stInitPrismGE40) 87 0)
    73 0) ct = true :=
  exists_cert_brVar _ 49 0 (by decide) topTh_PRISM_GE40_3 certSub_33
private theorem topTh_PRISM_GE40_22 : ∃ ct, checkState (stepVarR (stepVarL (stepVarL (stepVarL
    (stepVarL (stepVarL (stepVarR (stepVarL (stInitPrismGE40) 87 0) 73 0) 4 0) 9 0) 72 0) 31 0)
    111 0) 81 0) ct = true :=
  exists_cert_brVar _ 35 0 (by decide) certSub_35 certSub_36
private theorem topTh_PRISM_GE40_21 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stepVarL (stepVarR (stepVarL (stInitPrismGE40) 87 0) 73 0) 4 0) 9 0) 72 0) 31 0) 111 0) ct
    = true :=
  exists_cert_brVar _ 81 0 (by decide) certSub_34 topTh_PRISM_GE40_22
private theorem topTh_PRISM_GE40_20 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stepVarR (stepVarL (stInitPrismGE40) 87 0) 73 0) 4 0) 9 0) 72 0) 31 0) ct = true :=
  exists_cert_brVar _ 111 0 (by decide) topTh_PRISM_GE40_21 certSub_37
private theorem topTh_PRISM_GE40_19 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarR
    (stepVarL (stInitPrismGE40) 87 0) 73 0) 4 0) 9 0) 72 0) ct = true :=
  exists_cert_brVar _ 31 0 (by decide) topTh_PRISM_GE40_20 certSub_38
private theorem topTh_PRISM_GE40_18 : ∃ ct, checkState (stepVarL (stepVarL (stepVarR (stepVarL
    (stInitPrismGE40) 87 0) 73 0) 4 0) 9 0) ct = true :=
  exists_cert_brVar _ 72 0 (by decide) topTh_PRISM_GE40_19 certSub_39
private theorem topTh_PRISM_GE40_17 : ∃ ct, checkState (stepVarL (stepVarR (stepVarL
    (stInitPrismGE40) 87 0) 73 0) 4 0) ct = true :=
  exists_cert_brVar _ 9 0 (by decide) topTh_PRISM_GE40_18 certSub_40
private theorem topTh_PRISM_GE40_16 : ∃ ct, checkState (stepVarR (stepVarL (stInitPrismGE40) 87
    0) 73 0) ct = true :=
  exists_cert_brVar _ 4 0 (by decide) topTh_PRISM_GE40_17 certSub_41
private theorem topTh_PRISM_GE40_1 :
    ∃ ct, checkState (stepVarL (stInitPrismGE40) 87 0) ct = true :=
  exists_cert_brVar _ 73 0 (by decide) topTh_PRISM_GE40_2 topTh_PRISM_GE40_16
private theorem topTh_PRISM_GE40_0 : ∃ ct, checkState (stInitPrismGE40) ct = true :=
  exists_cert_brVar _ 87 0 (by decide) topTh_PRISM_GE40_1 certSub_42
/-- Verified Farkas certificate for `PRISM_GE40`. -/
theorem cert_PRISM_GE40 : ∃ ct : CertTree, checkState stInitPrismGE40 ct = true :=
  topTh_PRISM_GE40_0

private theorem topTh_K33_EQ39_3 : ∃ ct, checkState (stepVarR (stepVarL (stepVarL (stInitK33EQ39)
    98 0) 125 0) 105 0) ct = true :=
  exists_cert_brVar _ 31 0 (by decide) certSub_44 certSub_45
private theorem topTh_K33_EQ39_2 : ∃ ct, checkState (stepVarL (stepVarL (stInitK33EQ39) 98 0) 125
    0) ct = true :=
  exists_cert_brVar _ 105 0 (by decide) certSub_43 topTh_K33_EQ39_3
private theorem topTh_K33_EQ39_1 : ∃ ct, checkState (stepVarL (stInitK33EQ39) 98 0) ct = true :=
  exists_cert_brVar _ 125 0 (by decide) topTh_K33_EQ39_2 certSub_46
private theorem topTh_K33_EQ39_7 : ∃ ct, checkState (stepVarR (stepVarR (stepVarL (stepVarR
    (stInitK33EQ39) 98 0) 103 0) 109 0) 87 0) ct = true :=
  exists_cert_brVar _ 34 0 (by decide) certSub_49 certSub_50
private theorem topTh_K33_EQ39_6 : ∃ ct, checkState (stepVarR (stepVarL (stepVarR (stInitK33EQ39)
    98 0) 103 0) 109 0) ct = true :=
  exists_cert_brVar _ 87 0 (by decide) certSub_48 topTh_K33_EQ39_7
private theorem topTh_K33_EQ39_5 : ∃ ct, checkState (stepVarL (stepVarR (stInitK33EQ39) 98 0) 103
    0) ct = true :=
  exists_cert_brVar _ 109 0 (by decide) certSub_47 topTh_K33_EQ39_6
private theorem topTh_K33_EQ39_8 : ∃ ct, checkState (stepVarR (stepVarR (stInitK33EQ39) 98 0) 103
    0) ct = true :=
  exists_cert_brVar _ 30 0 (by decide) certSub_51 certSub_52
private theorem topTh_K33_EQ39_4 : ∃ ct, checkState (stepVarR (stInitK33EQ39) 98 0) ct = true :=
  exists_cert_brVar _ 103 0 (by decide) topTh_K33_EQ39_5 topTh_K33_EQ39_8
private theorem topTh_K33_EQ39_0 : ∃ ct, checkState (stInitK33EQ39) ct = true :=
  exists_cert_brVar _ 98 0 (by decide) topTh_K33_EQ39_1 topTh_K33_EQ39_4
/-- Verified Farkas certificate for `K33_EQ39`. -/
theorem cert_K33_EQ39 : ∃ ct : CertTree, checkState stInitK33EQ39 ct = true :=
  topTh_K33_EQ39_0

private theorem topTh_PRISM_EQ39_6 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stepVarL (stepN0L (stInitPrismEQ39) 3) 67 0) 64 0) 111 0) 102 0) 4 0) ct = true :=
  exists_cert_brVar _ 63 0 (by decide) certSub_53 certSub_54
private theorem topTh_PRISM_EQ39_5 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepVarL
    (stepN0L (stInitPrismEQ39) 3) 67 0) 64 0) 111 0) 102 0) ct = true :=
  exists_cert_brVar _ 4 0 (by decide) topTh_PRISM_EQ39_6 certSub_55
private theorem topTh_PRISM_EQ39_4 : ∃ ct, checkState (stepVarL (stepVarL (stepVarL (stepN0L
    (stInitPrismEQ39) 3) 67 0) 64 0) 111 0) ct = true :=
  exists_cert_brVar _ 102 0 (by decide) topTh_PRISM_EQ39_5 certSub_56
private theorem topTh_PRISM_EQ39_3 : ∃ ct, checkState (stepVarL (stepVarL (stepN0L
    (stInitPrismEQ39) 3) 67 0) 64 0) ct = true :=
  exists_cert_brVar _ 111 0 (by decide) topTh_PRISM_EQ39_4 certSub_57
private theorem topTh_PRISM_EQ39_10 : ∃ ct, checkState (stepVarR (stepVarR (stepVarL (stepVarR
    (stepVarL (stepN0L (stInitPrismEQ39) 3) 67 0) 64 0) 54 0) 32 0) 103 0) ct = true :=
  exists_cert_brVar _ 33 0 (by decide) certSub_60 certSub_61
private theorem topTh_PRISM_EQ39_9 : ∃ ct, checkState (stepVarR (stepVarL (stepVarR (stepVarL
    (stepN0L (stInitPrismEQ39) 3) 67 0) 64 0) 54 0) 32 0) ct = true :=
  exists_cert_brVar _ 103 0 (by decide) certSub_59 topTh_PRISM_EQ39_10
private theorem topTh_PRISM_EQ39_8 : ∃ ct, checkState (stepVarL (stepVarR (stepVarL (stepN0L
    (stInitPrismEQ39) 3) 67 0) 64 0) 54 0) ct = true :=
  exists_cert_brVar _ 32 0 (by decide) certSub_58 topTh_PRISM_EQ39_9
private theorem topTh_PRISM_EQ39_7 : ∃ ct, checkState (stepVarR (stepVarL (stepN0L
    (stInitPrismEQ39) 3) 67 0) 64 0) ct = true :=
  exists_cert_brVar _ 54 0 (by decide) topTh_PRISM_EQ39_8 certSub_62
private theorem topTh_PRISM_EQ39_2 : ∃ ct, checkState (stepVarL (stepN0L (stInitPrismEQ39) 3) 67
    0) ct = true :=
  exists_cert_brVar _ 64 0 (by decide) topTh_PRISM_EQ39_3 topTh_PRISM_EQ39_7
private theorem topTh_PRISM_EQ39_14 : ∃ ct, checkState (stepVarL (stepN0L (stepVarL (stepVarR
    (stepN0L (stInitPrismEQ39) 3) 67 0) 52 0) 2) 111 0) ct = true :=
  exists_cert_brVar _ 43 0 (by decide) certSub_63 certSub_64
private theorem topTh_PRISM_EQ39_13 : ∃ ct, checkState (stepN0L (stepVarL (stepVarR (stepN0L
    (stInitPrismEQ39) 3) 67 0) 52 0) 2) ct = true :=
  exists_cert_brVar _ 111 0 (by decide) topTh_PRISM_EQ39_14 certSub_65
private theorem topTh_PRISM_EQ39_17 : ∃ ct, checkState (stepVarL (stepVarR (stepN0R (stepVarL
    (stepVarR (stepN0L (stInitPrismEQ39) 3) 67 0) 52 0) 2) 46 0) 24 0) ct = true :=
  exists_cert_brVar _ 44 0 (by decide) certSub_67 certSub_68
private theorem topTh_PRISM_EQ39_16 : ∃ ct, checkState (stepVarR (stepN0R (stepVarL (stepVarR
    (stepN0L (stInitPrismEQ39) 3) 67 0) 52 0) 2) 46 0) ct = true :=
  exists_cert_brVar _ 24 0 (by decide) topTh_PRISM_EQ39_17 certSub_69
private theorem topTh_PRISM_EQ39_15 : ∃ ct, checkState (stepN0R (stepVarL (stepVarR (stepN0L
    (stInitPrismEQ39) 3) 67 0) 52 0) 2) ct = true :=
  exists_cert_brVar _ 46 0 (by decide) certSub_66 topTh_PRISM_EQ39_16
private theorem topTh_PRISM_EQ39_12 : ∃ ct, checkState (stepVarL (stepVarR (stepN0L
    (stInitPrismEQ39) 3) 67 0) 52 0) ct = true :=
  exists_cert_brN0 _ 2 topTh_PRISM_EQ39_13 topTh_PRISM_EQ39_15
private theorem topTh_PRISM_EQ39_11 : ∃ ct, checkState (stepVarR (stepN0L (stInitPrismEQ39) 3) 67
    0) ct = true :=
  exists_cert_brVar _ 52 0 (by decide) topTh_PRISM_EQ39_12 certSub_70
private theorem topTh_PRISM_EQ39_1 : ∃ ct, checkState (stepN0L (stInitPrismEQ39) 3) ct = true :=
  exists_cert_brVar _ 67 0 (by decide) topTh_PRISM_EQ39_2 topTh_PRISM_EQ39_11
private theorem topTh_PRISM_EQ39_0 : ∃ ct, checkState (stInitPrismEQ39) ct = true :=
  exists_cert_brN0 _ 3 topTh_PRISM_EQ39_1 certSub_71
/-- Verified Farkas certificate for `PRISM_EQ39`. -/
theorem cert_PRISM_EQ39 : ∃ ct : CertTree, checkState stInitPrismEQ39 ct = true :=
  topTh_PRISM_EQ39_0

end Papers.arxiv_2203_02283
