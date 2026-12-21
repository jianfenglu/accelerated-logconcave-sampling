import ColdStartV13.VisitMeanForceNativeSmoothPath
import ColdStartV13.VisitMeanForceJointVelocity
import ColdStartV13.VisitMeanForceNativeGrowth
import ColdStartV13.VisitMeanForceAutonomousLift
import ColdStartV13.VisitMeanForceCharacteristicLaw

/-! Actual original full-weight finite-p raw characteristics and the
physical endpoint law. The existence-only growth bound is eliminated
before the pressure estimate; the law needs no transport premise. -/
namespace ColdStartV13.VisitMeanForceNativeTransport
open Set Filter Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientArrayCurvature (read_contraction)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open ColdStartV13.VisitMeanForcePhysicalWeak (actual_gain_bounds)
open ColdStartV13.VisitMeanForceSourceWeak
open ColdStartV13.VisitMeanForceNativeSmoothPath
open ColdStartV13.VisitMeanForceNativeGrowth
open scoped Topology NNReal
noncomputable section
variable {p k d:ℕ}
local notation "X"=>Space d
local notation "Y"=>ArraySpace (Total p k+1) d

theorem actual (hp:1≤p) (ζ:Reduction p k) (μ:Measure X) [IsProbabilityMeasure μ]
    {prec S:ℝ} (hv:10≤prec) (hS:S∈Icc (0:ℝ) (1/16)):
    let β:=gain prec
    let e:=fun s=>full β (retained p k ζ s)
    let b:=fun s=>tangent β (retained p k ζ s) (bare p k ζ)
    let ρ:=fun s=>rawLaw μ β (e s)
    let I:=Ioo (-1/14:ℝ) (1/14)
    ∃ T:ℝ→Y≃Y, (∀y,T 0 y=y) ∧
      (∀t∈Icc 0 S,∀y,HasDerivAt (fun r=>T r y) (velocity μ β (e t) (b t) (T t y)) t) ∧
      ContDiffOn ℝ 1 (fun q:ℝ×Y=>T q.1 q.2) (I×ˢSet.univ) ∧
      (∀t∈Icc 0 S,Measure.map (T t) (ρ 0)=ρ t):=by
  intro β e b ρ I
  obtain ⟨hb,hβ,hh⟩:=actual_gain_bounds hv
  obtain ⟨A,hA,hz⟩:=original_z μ hb hβ
  let M:ℝ≥0:=⟨2*A,by positivity⟩
  let f:=fun q:ℝ×Y=>velocity μ β (weights β ζ q.1) (rates β ζ q.1) q.2
  obtain ⟨hWS,hRS⟩:=coefficient_C1 hp ζ hh
  have hF:ContDiff ℝ 1 f:=velocity_C1 μ hβ _ _ hWS hRS
  have hFG (q:ℝ×Y):‖f q‖≤(M:ℝ)*‖q‖+M:=by
    obtain ⟨hMass,hRate⟩:=bounds hp ζ hh q.1
    let x:=normalizedRead β (weights β ζ q.1) q.2
    have hx:‖x‖≤‖q.2‖:=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (read_contraction hb (weights β ζ q.1) hMass q.2)
    have hs:√(mass (rates β ζ q.1))≤2:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      have hm₀:0≤mass (rates β ζ q.1):=Finset.sum_nonneg fun _ _=>sq_nonneg _
      rw [Real.sq_sqrt hm₀]
      exact hRate.trans_eq (by norm_num)
    have hq:‖q.2‖≤‖q‖:=le_max_right _ _
    change ‖lift (rates β ζ q.1) (z μ β x)‖≤_
    rw [blockNorm]
    calc
      _ ≤ 2*‖z μ β x‖:=mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ 2*(A*(1+‖x‖)):=mul_le_mul_of_nonneg_left (hz x) (by norm_num)
      _ ≤ _:=by
        change _≤(2*A)*‖q‖+2*A
        nlinarith [mul_le_mul_of_nonneg_left (hx.trans hq) hA]
  obtain ⟨T,hT₀,hD,hT,hInv⟩:=VisitMeanForceAutonomousLift.actual f hF M M hFG
  let J:=Icc (-1/13:ℝ) (1/13)
  have hI:IsOpen I:=isOpen_Ioo
  have hI₀:(0:ℝ)∈I:=by norm_num [I]
  have hIT:I⊆Ioo (-1:ℝ) 2:=fun _ ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hJN (t:ℝ) (ht:t∈I):J∈𝓝 t:=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hTN:ContDiffOn ℝ 1 (fun q:ℝ×Y=>T q.1 q.2) (I×ˢSet.univ):=
    hT.mono (prod_mono hIT (subset_refl _))
  have hIN:ContDiffOn ℝ 1 (fun q:ℝ×Y=>(T q.1).symm q.2) (I×ˢSet.univ):=
    hInv.mono (prod_mono hIT (subset_refl _))
  have hX:Icc 0 S⊆I:=fun _ ht=>⟨by linarith [ht.1],by linarith [ht.2,hS.2]⟩
  have hOriginal (t:ℝ) (ht:t∈Icc 0 S):
      weights β ζ t=e t ∧ rates β ζ t=b t:=by
    have hcut:=timeCut_eq t (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2,hS.2]⟩)
    simp only [weights,rates,e,b,hcut,and_self]
  refine ⟨T,hT₀,fun t ht y=>?_,hTN,fun t ht=>?_⟩
  · have hhD:=hD t (hIT (hX ht)) y
    simpa only [f,(hOriginal t ht).1,(hOriginal t ht).2] using hhD
  · have h0:(0:ℝ)∈Icc 0 S:=left_mem_Icc.mpr hS.1
    have hLaw:=VisitMeanForceCharacteristicLaw.actual μ hb hβ (weights β ζ) (rates β ζ)
      J I isCompact_Icc hI isPreconnected_Ioo
      hJN
      (fun u hu=>original_deriv hp ζ hh hu)
      (fun i=>(hRS i).continuous.continuousOn)
      (fun u _=>(bounds hp ζ hh u).1) T hTN hIN
      (fun u hu y=>hD u (hIT hu) y) hI₀ (hX ht)
    have hTe:T 0=Equiv.refl Y:=Equiv.ext hT₀
    simpa only [ρ,hTe,Equiv.refl_symm,Equiv.refl_apply,(hOriginal 0 h0).1,(hOriginal t ht).1]
      using hLaw

end
end ColdStartV13.VisitMeanForceNativeTransport
#print axioms ColdStartV13.VisitMeanForceNativeTransport.actual
