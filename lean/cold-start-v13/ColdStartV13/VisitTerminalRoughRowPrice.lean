import ColdStartV13.VisitTerminalNativeTail
import ColdStartV13.VisitTerminalRoughLagPolynomial
import ColdStartV13.VisitTerminalRoughLagAggregate

namespace ColdStartV13.VisitTerminalRoughRowPrice
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitTerminalNativeTail
open ColdStartV13.VisitTerminalCrudeBill (localCap initCap)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitCoefficientLocalBareRetained
open ColdStartV13.VisitCoefficientLocalBarePoint (nativeBare)
open ColdStartV13.VisitCoefficientLocalEndpoint (localN)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt scoreN)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitSparePhysical (precisionGain)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 850000

variable {d:ℕ}
local notation "X" => V (Fin d)

/-- At coefficient endpoint θ=1 the exact local retained column is the
same full column as the compact terminal tape, and each scalar summand
is the true native adjoint residual of the lag mark. -/
theorem local_full_cost (C:Data d) (u:C.ClockChoice) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (a:Choice C) (ζ:Reduction C.p C.H) (s p:ℝ) :
    let β:=precisionGain p
    let e:=full β (retained C.p C.H ζ s)
    (∫⁻ x,∫⁻ y,ENNReal.ofReal (∑i,(residual (Λ.condKernel x) β e
        (nativeBare C u a.root a.address a.output .lag x i)
        (localN C u x a.root a.address a.output .lag i) y)^2)
       ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst)
      =actualLocal C u Λ a ζ s p .lag := by
  intro β e
  have he:localRetained ζ (nodeSlot C a.root a.address) s 1=retained C.p C.H ζ s := by
    funext i
    simp only [localRetained,one_mul,ite_self]
  simp only [actualLocal,VisitCoefficientLocalEndpoint.energy,energyAt,he,β,e]
  rfl

/-- The identical scalar price integrand for the actual initial mark on
the full retained tape, before applying its fresh and coefficient prices. -/
theorem initial_full_cost (C:Data d) (t:ℝ) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ:Reduction C.p C.H) (s p:ℝ) :
    let β:=precisionGain p
    let e:=full β (retained C.p C.H ζ s)
    (∫⁻ x,∫⁻ y,ENNReal.ofReal (∑i,(residual (Λ.condKernel x) β e
        (bareScore C t x i) (scoreN C t x i) y)^2)
       ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst)
      =∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst := rfl

theorem local_price (C:Data d) {t:ℝ}(ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (a:Choice C) (ζ:Reduction C.p C.H)
    {s p:ℝ}(hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hm:p≤endPoint C.L+6)
    (origin:gaussianLocal C u Λ a ζ s p .lag≤1) :
    let K:=(klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
    0≤K→ actualLocal C u Λ a ζ s p .lag≤ENNReal.ofReal (2+4*(C.q⁻¹)^110*K) := by
  intro K hK
  have h:=VisitTerminalGaussianPointwise.local_energy C ht u Λ ν hKL a.root a.address ζ hs hp hm a.output .lag
  have hc:localCap C .lag≤ENNReal.ofReal ((C.q⁻¹)^110):=
    (VisitTerminalRoughLagPolynomial.native C).1
  have hb:2≤C.q⁻¹ := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  exact VisitTerminalRoughLagAggregate.row_cap hb hK h origin hc

theorem initial_price (C:Data d) {t:ℝ}(ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ:Reduction C.p C.H)
    {s p:ℝ}(hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hm:p≤endPoint C.L+6)
    (origin:gaussianInitialScore C t Λ≤1) :
    let K:=(klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
    0≤K→ (∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)≤ENNReal.ofReal (2+4*(C.q⁻¹)^110*K) := by
  intro K hK
  have h:=VisitTerminalGaussianPointwise.initial_score C ht u Λ ν hKL ζ hs hp hm
  have hc:initCap C≤ENNReal.ofReal ((C.q⁻¹)^110):=
    (VisitTerminalRoughLagPolynomial.native C).2
  have hb:2≤C.q⁻¹ := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have sq:s^2≤1:=by nlinarith only [hs.1,hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hs':ENNReal.ofReal (4*s^2)≤4:=by
    rw [show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact VisitTerminalRoughLagAggregate.row_cap hb hK (h.trans
    (add_le_add le_rfl (mul_le_mul_left (mul_le_mul_left hs' _) _))) origin hc
end
end ColdStartV13.VisitTerminalRoughRowPrice

#print axioms ColdStartV13.VisitTerminalRoughRowPrice.local_full_cost
#print axioms ColdStartV13.VisitTerminalRoughRowPrice.initial_full_cost
#print axioms ColdStartV13.VisitTerminalRoughRowPrice.local_price
#print axioms ColdStartV13.VisitTerminalRoughRowPrice.initial_price

