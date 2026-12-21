import ColdStartV13.VisitGaussianOffTreeReferenceLaw
import ColdStartV13.VisitGaussianOffTreeOutputLaw

namespace ColdStartV13.VisitGaussianOffTreeAuxStep
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitController (outputWeight)
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreeCompareNode ColdStartV13.VisitGaussianOffTreeVarianceBlock
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E × E
local notation "γ" => stdGaussian E

set_option maxHeartbeats 300000 in
/-- The native auxiliary induction step, with one independently
partitioned cylinder for each actual child. The induction hypotheses
needed here are only the single child laws at fixed entry: this step
derives their joint conditional law by the literal dependent product
and its order. Each output child is centered by the native solved
force at the actual output label. -/
theorem step (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (A : ℝ→ℝ→E→E→E) (φ : E→E≃E) (Ψ : E→ℝ→Z→Z) (HG : Genuine C r R δ A φ Ψ)
    (x : E) (k : ℕ) {I : Type*} [Fintype I]
    {RefTape : I→Type*} [∀ j,MeasurableSpace (RefTape j)]
    (PR : (j : I)→Measure (RefTape j)) [∀j,IsProbabilityMeasure (PR j)]
    {OutTape : Clock C.p→Type*} [∀ j,MeasurableSpace (OutTape j)]
    (PO : (j : Clock C.p)→Measure (OutTape j)) [∀j,IsProbabilityMeasure (PO j)]
    (BR δref : I→ℝ) (D : ℝ)
    (hD : D^2=(∑ j,(BR j/δref j)^2)/r^2)
    (hRad : 0≤(VisitShift.endpoint R)^2 - ForceTree.noiseVariance (outputWeight C.p) k*D^2)
    (hVar : 0≤ForceTree.noiseVariance (outputWeight C.p) k)
    (ref : (j : I)→RefTape j→E) (href : ∀j,Measurable (ref j))
    (refLaw : ∀j,(PR j).map (ref j) =
      normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/δref j))
    (out : (j : Clock C.p)→Z×OutTape j→E) (hout : ∀j,Measurable (out j))
    (outLaw : ∀z j,(PO j).map (fun a=>out j (z,a)-forceFit C h x z (outIndex j))=
      normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/δ)) :
    let read := fun q : (((j : I)→RefTape j)×E)×E =>
      (VisitGaussianOffTreeReferenceLaw.shift BR r (VisitShift.endpoint R)
        (ForceTree.noiseVariance (outputWeight C.p) k) D
        (fun j=>ref j (q.1.1 j),q.1.2),q.2)
    let μ := ((((Measure.pi PR).prod γ).prod γ).prod (Measure.pi PO))
    let ret := fun p : ((((j : I)→RefTape j)×E)×E) × ((j:Clock C.p)→OutTape j) =>
      run C h Ψ x (read p.1) (fun j=>out j (read p.1,p.2 j))-C.frame.force r x
    μ.map ret = normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) (k+1))/δ) := by
  intro read μ ret
  let μR := ((Measure.pi PR).prod γ).prod γ
  let μO := Measure.pi PO
  let folded := fun p : Z×((j:Clock C.p)→OutTape j) =>
    run C h Ψ x p.1 (fun j=>out j (p.1,p.2 j))-C.frame.force r x
  have hω : 0<VisitShift.endpoint R := by
    unfold VisitShift.endpoint
    apply Real.sqrt_pos.2
    have hR := ratio_pos C h
    have hR1 := h.ratio_hi
    nlinarith [pow_le_pow_left₀ hR.le hR1 2]
  have hl : μR.map read=Measure.prod γ γ :=
    VisitGaussianOffTreeReferenceLaw.fresh_pair PR ref href BR δref (radius_pos C h)
      hω hVar hD hRad refLaw
  have hm : Measurable read := by
    unfold read VisitGaussianOffTreeReferenceLaw.shift
    fun_prop
  have hC : Measurable folded := by
    unfold folded
    apply Measurable.sub _ measurable_const
    apply VisitGaussianOffTreeCompareNode.measurable C h A φ Ψ HG
    · exact measurable_const
    · exact measurable_fst
    · intro j
      exact (hout j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  change (μR.prod μO).map (folded ∘ Prod.map read id) = _
  rw [←Measure.map_map hC (hm.prodMap measurable_id),
    ←Measure.map_prod_map _ _ hm measurable_id,Measure.map_id,hl]
  exact VisitGaussianOffTreeOutputLaw.actual C h A φ Ψ HG x k PO out hout outLaw
end
end ColdStartV13.VisitGaussianOffTreeAuxStep
#print axioms ColdStartV13.VisitGaussianOffTreeAuxStep.step
