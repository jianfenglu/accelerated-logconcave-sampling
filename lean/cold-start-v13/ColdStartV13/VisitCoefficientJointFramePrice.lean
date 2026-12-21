import ColdStartV13.VisitCoefficientNativeSpareLaw
import ColdStartV13.VisitCoefficientNativeLawCost
/-! Exact joint price of all physical score/Hessian columns of one native
retained-dependent frame at a specified precision. -/
namespace ColdStartV13.VisitCoefficientJointFramePrice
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

def column (μ : Measure X) (β : ℝ) (y : X) : Option N→X
  | none => z μ β y
  | some k => Q μ β y (stdOrthonormalBasis ℝ X k)

theorem column_cont (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1) (k : Option N) :
    Continuous (fun y=>column μ β y k) := by
  cases k with
  | none => exact (z_C1 μ hb).continuous
  | some k => exact (Q_two μ hb).continuous.clm_apply continuous_const

theorem conditional (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ)
    {b p β : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hβ₀ : 0<β) (hβ : β^2=p/(1+p))
    (B : Y→Op) (A : Y) :
    let J := lift (d:=d) v
    let K := standardizedBayes μ J b
    let r := √(spareVariance (b^2) p)
    let y := fun S=>spareRead b r β (J.adjoint A) S
    (∫⁻ S,∑ k : Option N,ENNReal.ofReal (‖B A (column μ β (y S) k)‖^2)
      ∂physicalMomentumLaw (K A) (b^2) p)=
      (∑ i : N, directionalMarkPrice K (b^2) (adjointFrame B i) p A)+
      ∑ i : N, directionalCurvaturePrice K (b^2) (adjointFrame B i) p A := by
  intro J K r y
  let : IsMarkovKernel K := standardizedBayes_markov μ J (by linarith : b^2<1)
  let ν := K A
  let u := fun i : N=>adjointFrame B i A
  let Z₀ := fun (i : N) (s : X)=>ENNReal.ofReal (‖spareCovector ν (b^2) p s (u i)‖^2)
  let Q₀ := fun (i : N) (s : X)=>ENNReal.ofReal (hsSq (normalizedSpareDerivative ν (b^2) p (u i) s))
  have hb' : (absoluteGain (b^2) p)^2<1 := sub_pos.mp
    ((show 0<(1:ℝ)/(2*p) by positivity).trans_le (physical_noise_lower (sq_nonneg b) hb hp))
  have hs (i : N) : ContDiff ℝ 1 (fun s : X => spareCovector ν (b^2) p s (u i)) :=
    ((((ell_contDiff ν hb').fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).div_const _)
  have hZ (i : N) : Measurable (Z₀ i) := ((hs i).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hQ (i : N) : Measurable (Q₀ i) := by
    apply Measurable.ennreal_ofReal
    unfold hsSq normalizedSpareDerivative
    simp only [smul_apply,smul_eq_mul]
    apply Finset.measurable_sum
    intro j _
    exact ((continuous_const.mul (((hs i).continuous_fderiv (by norm_num)).clm_apply
      continuous_const)).norm.pow 2).measurable
  have heq (S : X) (k : Option N) : slotVector ν (b^2) p S k=column μ β (y S) k := by
    have h := exact_price_vectors μ hp hβ₀ hβ hb (J.adjoint A) S
    have heqν : ν=fixedRetainedPrior (retainedPrior μ b (J.adjoint A)) (b^2) (b • J.adjoint A) :=
      kernel_at μ J (by linarith) A
    rw [heqν]
    cases k with
    | none => exact h.1
    | some i => exact h.2 i
  calc
    _ = ∫⁻ S,(∑ i,Z₀ i S)+∑ i,Q₀ i S ∂physicalMomentumLaw ν (b^2) p := by
      apply lintegral_congr
      intro S
      simp_rw [← heq]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun k _=>sq_nonneg _),
        path_frame_slot_parseval ν (sq_nonneg b) hb hp S B A,
        ENNReal.ofReal_add (sum_nonneg (fun _ _=>sq_nonneg _)) (sum_nonneg (fun _ _=>hsSq_nonneg _)),
        ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _=>hsSq_nonneg _)]
    _ = _ := by
      rw [lintegral_add_right _ (Finset.measurable_sum _ (fun i _=>hQ i)),lintegral_finsetSum _ (fun i _=>hZ i),
        lintegral_finsetSum _ (fun i _=>hQ i)]
      simp only [directionalMarkPrice,directionalCurvaturePrice,max_eq_right hp]
      rfl

theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ) (hv : (∑ i,v i^2)=1)
    {b p β : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hβ₀ : 0<β) (hβ : β^2=p/(1+p))
    (B : Y→Op) (hB : @Measurable Y Op inferInstance (borel _) B) :
    let J := lift (d:=d) v
    let K := standardizedBayes μ J b
    let e := coeff v b (√(spareVariance (b^2) p))
    (∫⁻ y,∑ k : Option N,ENNReal.ofReal (‖B (keep y) (column μ β (normalizedRead β e y) k)‖^2)
      ∂(sourceRetainedJoint μ (axis β e) β).fst)=
    ∫⁻ A,((∑ i : N,directionalMarkPrice K (b^2) (adjointFrame B i) p A)+
       ∑ i : N,directionalCurvaturePrice K (b^2) (adjointFrame B i) p A) ∂(sourceRetainedJoint μ J b).fst := by
  intro J K e
  let : MeasurableSpace Op := borel _
  let : BorelSpace Op := ⟨rfl⟩
  let r := √(spareVariance (b^2) p)
  let y := fun A : Y×X=>spareRead b r β (J.adjoint A.1) A.2
  let G := fun A : Y×X=>∑ k : Option N,ENNReal.ofReal (‖B A.1 (column μ β (y A) k)‖^2)
  have hβ1 : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr;linarith
  have hy : Continuous y := by unfold y spareRead;fun_prop
  have hG : Measurable G := by
    apply Finset.measurable_sum
    intro k _
    have hap : Continuous (fun z : Op×X=>z.1 z.2) := continuous_fst.clm_apply continuous_snd
    have hv : Measurable (fun w : Y×X=>B w.1 (column μ β (y w) k)) :=
      hap.measurable.comp ((hB.comp measurable_fst).prodMk ((column_cont μ hβ1 k).comp hy).measurable)
    exact (hv.norm.pow_const 2).ennreal_ofReal
  have h := physical_test μ v hv hb hp hβ₀ hβ G hG
  simp only [G,y,e,exact_read,J] at h ⊢
  apply h.trans
  apply lintegral_congr
  intro A
  exact conditional μ v hb hp hβ₀ hβ B A
end
end ColdStartV13.VisitCoefficientJointFramePrice
#print axioms ColdStartV13.VisitCoefficientJointFramePrice.actual
