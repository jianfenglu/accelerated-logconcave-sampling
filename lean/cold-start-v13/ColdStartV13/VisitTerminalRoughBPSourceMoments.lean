import ColdStartV13.VisitTerminalRoughBPFisher
import ColdStartV13.VisitStackAuxiliaryBPZEnergy

namespace ColdStartV13.VisitTerminalRoughBPSourceMoments
open Set Real MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead_meas observedMark)
open ColdStartV13.VisitActualPhaseMomentumL2 (continuous_score)
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open scoped ENNReal Gradient ContDiff ProbabilityTheory
noncomputable section
set_option maxHeartbeats 800000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

/-- One selected k simultaneously prices the source spatial and
normalized-momentum fields on the very same original hi observation.
The position Fisher uses the fixed genuine old density P; there is no
post hoc choice of raw source for either projected score. -/
theorem actual (F:Frame rows q L X)(depth:ℕ){ξ:ℝ}(hξ:0<ξ)(hist:ℕ→ℝ×ℝ)(step H nw time:ℕ)
    (hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))(hpaths:Function.Injective paths)
    (ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ₀:∀i,0≤ζ i)(hζ₁:∀i,ζ i≤1)
    {p:ℝ}(hp:10≤p)(P:Joint X→ℝ)(hP:Continuous P)(pP:∀z,0≤P z)
    (J:X→ℝ){B:NNReal}(hJ:LipschitzWith B (gradient J))
    (ν:Measure X)[IsProbabilityMeasure ν]
    {m:ℕ}(e:(paddedRows grid H nw g₁ g₂).length=m)
    (C:State d (m+1)≃State d (m+1))(_hC:Continuous C)(_hI:Continuous C.symm)
    (_hs:∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
    (_ht:∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w) :
    let Λ:=phaseLaw F depth ξ hist (step+1)
    let β:=precisionGain p
    let K:=(klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal
    let η : Fin m→ℝ:=fun i=>reduced (paddedCoeff grid H nw g₁ g₂) ζ (i.cast e.symm)
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let old:=(reindex (congrArg (·+1) e)
      (inputLaw F depth ξ hist step H nw time g₁ g₂ paths ζ)).map C
    let O:=hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    Λ.map (WithLp.toLp 2)=densityLaw volume P →klDiv Λ (ν.prod γ)≠⊤→0≤K→
    ∃k:Joint X→ℝ,ContDiff ℝ 2 k ∧ (∀x,0<k x) ∧
      (momentumObservedLaw Λ β (sqrt (1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k ∧
    let u:=VisitTerminalRoughSelectedFisher.score k J ∘ VisitTerminalRoughBPFisher.decode b C
    let z:=fun w:Block d m=>observedMark k p b C (unpack w)
    MemLp (u ∘ O) 2 (old.prod γ) ∧ rms (old.prod γ) (u ∘ O)≤rms Λ (intrinsic (dens P) J) ∧
    MemLp (z ∘ O) 2 (old.prod γ) ∧ rms (old.prod γ) (z ∘ O)≤3*p*K := by
  subst m
  intro Λ β K η b old O lP hKL hK
  obtain ⟨k,hk,pk,lk,hz⟩:=VisitStackAuxiliaryBPZEnergy.actual (grid:=grid)
    F depth hξ hist step ν hKL hp
  have HZ:=hz H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ C _hC _hI _hs _ht
  obtain ⟨mu,bu⟩:=VisitTerminalRoughBPFisher.actual F depth hξ hist step H nw time hg g₁ g₂
    paths hpaths ζ hζ₀ hζ₁ hp k P hk pk hP pP J hJ rfl C _hC _hI _hs _ht lP lk
  refine ⟨k,hk,pk,lk,mu,bu,?_⟩
  let n:=(paddedRows grid H nw g₁ g₂).length
  let z:=fun w:Block d n=>observedMark k p b C (unpack w)
  have mz:Measurable z:=by
    unfold z observedMark
    exact (toDual ℝ X).symm.continuous.measurable.comp
      ((continuous_score k hk pk p).measurable.comp
        ((rawRead_meas b).comp (_hI.measurable.comp (equiv d n).symm.continuous.measurable)))
  have mO:Measurable O:=(measurable_hi (fun x:State d (n+1)=>x.1) measurable_fst
    (fun x i=>peek i.castSucc x) (Measurable.of_eval fun i=>(peek i.castSucc).continuous.measurable)
    (peek (Fin.last n)) (peek (Fin.last n)).continuous.measurable η).comp
    (measurable_const.prodMk measurable_id)
  have mZ:AEStronglyMeasurable (z ∘ O) (old.prod γ):=(mz.comp mO).aestronglyMeasurable
  have hn:(0:ℝ)≤3*p:=by linarith
  have hZ:(∫⁻ x, ENNReal.ofReal (‖z (O x)‖^2) ∂old.prod γ)≤ENNReal.ofReal (3*p*K):=by
    rw [ENNReal.ofReal_mul hn]
    exact HZ
  have qN:∀ᵐ x ∂old.prod γ,0≤‖z (O x)‖^2:=ae_of_all _ (fun _=>sq_nonneg _)
  have iZ:Integrable (fun x=>‖z (O x)‖^2) (old.prod γ):=
    (lintegral_ofReal_ne_top_iff_integrable (mZ.norm.pow 2) qN).1
      (ne_of_lt (hZ.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨(memLp_two_iff_integrable_sq_norm mZ).2 iZ,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal iZ qN] at hZ
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn hK)).1 hZ
end
end ColdStartV13.VisitTerminalRoughBPSourceMoments
#print axioms ColdStartV13.VisitTerminalRoughBPSourceMoments.actual

