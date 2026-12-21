import ColdStartV13.VisitImpulseLocalRawFieldL2

/-! Qualitative signed-Fubini moments on the literal coefficient-one
law: there is no Hessian finiteness hypothesis at this stage. -/
namespace ColdStartV13.VisitImpulseLocalClockFibreMoments
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalRawMoments ColdStartV13.VisitImpulseLocalRawFieldBaseL2
open ColdStartV13.VisitImpulseLocalRawFieldL2 ColdStartV13.VisitImpulseLocalSkewTest
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) (μ:Measure E) [IsProbabilityMeasure μ]
    (hKL:klDiv μ (stdGaussian E)≠⊤) (x:E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p):
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j
    let H:=normalizedRead (d:=d) β e
    let g:=s*reduced C.p C.H ζ j
    let S:=fun y=>g • z μ β (H y)
    let V:=fun y=>velocity C (xₐ y) hr.1 hr.2 (w y)-
      skewScore C hr.1 hr.2 (xₐ y) (w y) (S y)
    MemLp (fun y=>(xₐ y,w y)) 2 law ∧ MemLp S 2 law ∧ MemLp V 2 law :=by
  intro l hr j β e law xₐ w H g S V
  obtain ⟨hb,hβp,hβ⟩:=physical_gain hp
  have hβ2:(1/2:ℝ)≤β^2:=by
    rw [show β^2=p/(1+p) from hβp]
    apply (le_div_iff₀ (by linarith only [hp])).2
    linarith only [hp]
  have he₀:localRetained ζ j s 1=retained C.p C.H ζ s:=by funext k; simp [localRetained]
  have he:mass e=β^2:=by
    change mass (full β (retained C.p C.H ζ s))=_
    rw [←he₀]
    exact (local_path C.p1 ζ j hs (show (1:ℝ)∈Icc 0 1 by norm_num) hβ2).1
  let : IsProbabilityMeasure law:=probability μ β e
  have hρ:MemLp (id:Tape C→Tape C) 2 law:=array_second μ β e hKL
  have hS:MemLp S 2 law:=(score_second μ hb hβ e he hKL).const_smul g
  have hSc:Continuous S:=((VisitCoefficientScoreMotion.z_C2 μ hβ).continuous.comp H.continuous).const_smul g
  have hV:MemLp V 2 law:=corrected_current C hr.1 hr.2 x i.val l j law hρ S hS hSc
  obtain ⟨K,hK⟩:=center_lip C x i.val l
  have hC:MemLp xₐ 2 law:=lip_memLp xₐ hK hρ
  have hW:MemLp w 2 law:=(pairLin (d:=d) j).comp_memLp' hρ
  have hCW:MemLp (fun y:Tape C=>‖xₐ y‖+‖w y‖) 2 law:=hC.norm.add hW.norm
  refine ⟨hCW.mono (hC.aestronglyMeasurable.prodMk hW.aestronglyMeasurable) ?_,hS,hV⟩
  apply ae_of_all
  intro y
  rw [Prod.norm_mk,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end
end ColdStartV13.VisitImpulseLocalClockFibreMoments
#print axioms ColdStartV13.VisitImpulseLocalClockFibreMoments.actual
