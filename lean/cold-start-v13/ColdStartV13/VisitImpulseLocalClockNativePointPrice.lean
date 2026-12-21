import ColdStartV13.VisitImpulseLocalFibreObservedRemainder
import ColdStartV13.VisitImpulseLocalClockNativeParameters

/-! The exactly rendered Ω signed local integrand has the strict four
conditional energy prices at each physical clock, without changing
the radius, source words or measured tape. -/
namespace ColdStartV13.VisitImpulseLocalClockNativePointPrice
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitImpulseLocalClockNativeParameters ColdStartV13.VisitImpulseLocalClockIntegrandForm
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) {t₀:ℝ} (ht₀:t₀∈Icc (0:ℝ) (1/2))
    (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (x:E)
    (hKL:klDiv (Λ.condKernel x) (stdGaussian E)≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p t:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (ht:t∈Icc (0:ℝ) 1)
    (hΔ:deltaSq C Λ i a ζ s x p t<⊤) :
    let u:C.ClockChoice:=fun _ _=>⟨t,ht⟩
    let μ:=Λ.condKernel x
    rowCost C t₀ u μ x ζ s p (prefixAddr C i a)<⊤ →
    rowCost C t₀ u μ x ζ s p (output C i a)<⊤ →
    ENNReal.ofReal |signed C Λ i a ζ s x p t|≤
      (ENNReal.ofReal C.a*rowCost C t₀ u μ x ζ s p (prefixAddr C i a)+residualSq C Λ i a ζ s x p t)+
      (ENNReal.ofReal C.a*rowCost C t₀ u μ x ζ s p (output C i a)+deltaSq C Λ i a ζ s x p t):=by
  intro u μ hI hO
  have hF:=VisitImpulseLocalFibreObservedRemainder.actual C ht₀ u Λ x hKL i a ζ hs hp hI hO hΔ
  dsimp only at hF
  unfold signed test
  simpa only [u,Subtype.coe_mk,eq_raw C _ _ _ _ _ ht,residualSq,deltaSq] using hF

theorem residual_end (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    let u:C.ClockChoice:=fun _ _=>⟨t,ht⟩
    residualSq C Λ i a ζ s x p t=energy C u i a true .residual Λ ζ 1 s x p:=by
  intro u
  have h:=VisitImpulseLocalRemainderEnergy.residual_eq C u Λ x i a ζ s p
  dsimp only at h
  simpa only [residualSq,VisitImpulseLocalRemainderEnergy.raw,VisitImpulseLocalRemainderReads.marks,u,Subtype.coe_mk] using h

theorem delta_end (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) {p t:ℝ}
    (hp:10≤p) (ht:t∈Icc (0:ℝ) 1):
    let u:C.ClockChoice:=fun _ _=>⟨t,ht⟩
    deltaSq C Λ i a ζ s x p t≤energy C u i a true .vel Λ ζ 1 s x p:=by
  intro u
  have h:=VisitImpulseLocalRemainderEnergy.deltaC_le C u Λ x i a ζ (s:=s) hp
  dsimp only at h
  simpa only [deltaSq,VisitImpulseLocalRemainderReads.port,u,Subtype.coe_mk] using h

end
end ColdStartV13.VisitImpulseLocalClockNativePointPrice
#print axioms ColdStartV13.VisitImpulseLocalClockNativePointPrice.actual

#print axioms ColdStartV13.VisitImpulseLocalClockNativePointPrice.residual_end
#print axioms ColdStartV13.VisitImpulseLocalClockNativePointPrice.delta_end
