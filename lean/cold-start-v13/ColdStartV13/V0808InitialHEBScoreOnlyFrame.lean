import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientJointFramePrice

/-! Extract the actual score-only K factor, not the K+Q total. This is
the literal first slot of the same native retained/spare observation. -/
namespace ColdStartV13.V0808InitialHEBScoreOnlyFrame
open Real Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitFullArraySpareDerivative ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientNativeSpareLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientActualSlots
open ColdStartV13.VisitCoefficientNativeLawCost ColdStartV13.VisitActualPriceFrame
open ColdStartV13.VisitActualSpareHistoryInterval ColdStartV13.VisitActualSpareInterval
open ColdStartV13.ClockPathSpareRieszBank ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.GaussianHilbertSchmidt ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d
local notation "N" => Fin (Module.finrank ℝ X)
local notation "Op" => X→L[ℝ]X

theorem conditional (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ)
    {b p β : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hβ₀ : 0<β) (hβ : β^2=p/(1+p))
    (B : Y→Op) (A : Y) :
    let J := lift (d:=d) v
    let K := standardizedBayes μ J b
    let r := √(spareVariance (b^2) p)
    let y := fun S=>spareRead b r β (J.adjoint A) S
    (∫⁻ S,ENNReal.ofReal (‖B A (z μ β (y S))‖^2) ∂physicalMomentumLaw (K A) (b^2) p)=
      ∑ i : N, directionalMarkPrice K (b^2) (adjointFrame B i) p A := by
  intro J K r y
  let : IsMarkovKernel K := standardizedBayes_markov μ J (by linarith : b^2<1)
  let ν := K A
  let u := fun i : N=>adjointFrame B i A
  let F := fun (i : N) (s : X)=>ENNReal.ofReal (‖spareCovector ν (b^2) p s (u i)‖^2)
  have hb' : (absoluteGain (b^2) p)^2<1 := sub_pos.mp
    ((show 0<(1:ℝ)/(2*p) by positivity).trans_le (physical_noise_lower (sq_nonneg b) hb hp))
  have hF (i : N) : Measurable (F i) := by
    have hs : ContDiff ℝ 1 (fun s : X => spareCovector ν (b^2) p s (u i)) :=
      ((((ell_contDiff ν hb').fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).div_const _)
    exact (hs.continuous.norm.pow 2).measurable.ennreal_ofReal
  have hz (S : X) : slotVector ν (b^2) p S none=z μ β (y S) := by
    have h := exact_price_vectors μ hp hβ₀ hβ hb (J.adjoint A) S
    have heqν : ν=fixedRetainedPrior (retainedPrior μ b (J.adjoint A)) (b^2) (b • J.adjoint A) :=
      kernel_at μ J (by linarith) A
    rw [heqν]
    exact h.1
  calc
    _ = ∫⁻ S,∑ i,F i S ∂physicalMomentumLaw ν (b^2) p := by
      apply lintegral_congr; intro S
      rw [←hz S]
      change ENNReal.ofReal (‖B A (slotVector ν (b^2) p S none)‖^2)=
        ∑ i : N,ENNReal.ofReal (‖spareCovector ν (b^2) p S (adjointFrame B i A)‖^2)
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      congr 1
      change ‖B A ((toDual ℝ X).symm (scoreForm ν (b^2) p S))‖^2 =
        ∑ i : N,‖spareCovector ν (b^2) p S (adjointFrame B i A)‖^2
      simpa only [scoreForm_apply] using
        (adjoint_frame_parseval B A (scoreForm ν (b^2) p S)).symm
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _=>hF i)]
      simp only [directionalMarkPrice,max_eq_right hp]
      rfl

theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ) (hv : (∑ i,v i^2)=1)
    {b p β : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hβ₀ : 0<β) (hβ : β^2=p/(1+p))
    (B : Y→Op) (hB : @Measurable Y Op inferInstance (borel _) B) :
    let J := lift (d:=d) v
    let K := standardizedBayes μ J b
    let e := coeff v b (√(spareVariance (b^2) p))
    (∫⁻ y,ENNReal.ofReal (‖B (keep y) (z μ β (normalizedRead β e y))‖^2)
      ∂(sourceRetainedJoint μ (axis β e) β).fst)=
    ∫⁻ A,∑ i : N,directionalMarkPrice K (b^2) (adjointFrame B i) p A ∂(sourceRetainedJoint μ J b).fst := by
  intro J K e
  let : MeasurableSpace Op := borel _
  let : BorelSpace Op := ⟨rfl⟩
  let r := √(spareVariance (b^2) p)
  let y := fun A : Y×X=>spareRead b r β (J.adjoint A.1) A.2
  let G := fun A : Y×X=>ENNReal.ofReal (‖B A.1 (z μ β (y A))‖^2)
  have hβ1 : β^2<1 := by rw [hβ]; apply (div_lt_one₀ (by linarith)).mpr; linarith
  have hy : Continuous y := by unfold y spareRead; fun_prop
  have hap : Continuous (fun a : Op×X=>a.1 a.2) := continuous_fst.clm_apply continuous_snd
  have hv' : Measurable (fun a : Y×X=>B a.1 (z μ β (y a))) :=
    hap.measurable.comp ((hB.comp measurable_fst).prodMk (((z_C1 μ hβ1).continuous.comp hy).measurable))
  have hG : Measurable G := (hv'.norm.pow_const 2).ennreal_ofReal
  have h := physical_test μ v hv hb hp hβ₀ hβ G hG
  simp only [G,y,e,exact_read,J] at h ⊢
  apply h.trans
  apply lintegral_congr; intro A
  exact conditional μ v hb hp hβ₀ hβ B A

end
end ColdStartV13.V0808InitialHEBScoreOnlyFrame

#assert_standard_axioms ColdStartV13.V0808InitialHEBScoreOnlyFrame.conditional
#assert_standard_axioms ColdStartV13.V0808InitialHEBScoreOnlyFrame.actual
#print axioms ColdStartV13.V0808InitialHEBScoreOnlyFrame.conditional
#print axioms ColdStartV13.V0808InitialHEBScoreOnlyFrame.actual
