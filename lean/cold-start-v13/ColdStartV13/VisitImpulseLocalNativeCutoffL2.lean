import ColdStartV13.VisitImpulseLocalRawFieldL2
import ColdStartV13.VisitImpulseLocalFiniteHessianL2

/-! All component L² conditions for the exact theta=1 native skew cutoff,
from finite conditional Gaussian KL and the finite original prefix
Hessian row. No independent active G is inserted. -/
namespace ColdStartV13.VisitImpulseLocalNativeCutoffL2
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientNativeLawCost
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseLocalSkewTest ColdStartV13.VisitImpulseLocalRawMoments
open ColdStartV13.VisitImpulseLocalRawFieldL2 ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulseLocalInputSquareTransfer ColdStartV13.LocalResidualNodes
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

set_option maxHeartbeats 300000 in
theorem actual (C:Data d) {t₀:ℝ} (ht₀:t₀∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) [IsProbabilityMeasure μ] (hKL:klDiv μ (stdGaussian E)≠⊤)
    (x:E) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hFin:rowCost C t₀ u μ x ζ s p (prefixAddr C i a)<⊤) :
    let l:=List.ofFn a.2
    let _r:=radius C.q i.val l
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (localRetained ζ j s 1)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j
    let H:=normalizedRead (d:=d) β e
    let g:=s*reduced C.p C.H ζ j
    let Zβ:=fun y=>g • z μ β (H y)
    let R:=fun y=>localResidual C.frame hr.1 hr.2 (u i a) (xₐ y,w y)
    let V:=fun y=>velocity C (xₐ y) hr.1 hr.2 (w y)-
      skewScore C hr.1 hr.2 (xₐ y) (w y) (Zβ y)
    let A:=fun y=>g^2 • Q μ β (H y) (V y).2
    MemLp Zβ 2 law ∧ MemLp R 2 law ∧ MemLp V 2 law ∧ MemLp A 2 law ∧
      ∀v:E,MemLp (fun y=>Q μ β (H y) v) 2 law := by
  intro l _r hr j β e law xₐ w H g Zβ R V A
  obtain ⟨hb,hβp,hβ⟩:=physical_gain hp
  have hβ2:(1/2:ℝ)≤β^2:=by
    rw [show β^2=p/(1+p) from hβp]
    apply (le_div_iff₀ (by linarith only [hp])).2
    linarith only [hp]
  have he:mass e=β^2:=(local_path C.p1 ζ j hs (show (1:ℝ)∈Icc 0 1 by norm_num) hβ2).1
  let : IsProbabilityMeasure law:=VisitImpulseLocalRawMoments.probability μ β e
  have hρ:MemLp (id:Tape C→Tape C) 2 law:=array_second μ β e hKL
  have hZ:MemLp Zβ 2 law:=(score_second μ hb hβ e he hKL).const_smul g
  have hZc:Continuous Zβ:=(((VisitCoefficientScoreMotion.z_C2 μ hβ).continuous.comp H.continuous)).const_smul g
  have hR:MemLp R 2 law:=residual C hr.1 hr.2 (u i a) x i.val l j law hρ
  have hV:MemLp V 2 law:=corrected_current C hr.1 hr.2 x i.val l j law hρ Zβ hZ hZc
  have hθ:localRetained ζ j s 1=retained C.p C.H ζ s:=by funext k; simp [localRetained]
  have he':full β (retained C.p C.H ζ s)=e:=congrArg (full β) hθ.symm
  have hQ:=VisitImpulseLocalFiniteHessianL2.columns C ht₀ u μ x i a ζ hs hp hFin
  change ∀v:E,MemLp (fun y=>Q μ β (normalizedRead β (full β (retained C.p C.H ζ s)) y) v) 2
    (sourceRetainedJoint μ (axis β (full β (retained C.p C.H ζ s))) β).fst at hQ
  rw [he'] at hQ
  let W:Tape C→L[ℝ]E:=readBlock (d:=d) (noise j).castSucc
  let Vg:Tape C→E:=fun y=>(1/2:ℝ) • driftV C (xₐ y) hr.1 hr.2 (W y)
  have hA:=VisitImpulseLocalFiniteHessianL2.tested C ht₀ u μ x i a ζ hs hp hFin
  change MemLp (fun y=>g^2 • Q μ β (normalizedRead β (full β (retained C.p C.H ζ s)) y) (Vg y)) 2
    (sourceRetainedJoint μ (axis β (full β (retained C.p C.H ζ s))) β).fst at hA
  rw [he'] at hA
  have hVA(y:Tape C):(V y).2=Vg y:=by
    simp [V,Vg,velocity,skewScore,w,VisitImpulseFullArrayPair.pair,W]
  have hAeq:A=(fun y=>g^2 • Q μ β (H y) (Vg y)):=by
    funext y
    change g^2 • Q μ β (H y) (V y).2=g^2 • Q μ β (H y) (Vg y)
    rw [hVA]
  exact ⟨hZ,hR,hV,hAeq.symm ▸ hA,hQ⟩

end
end ColdStartV13.VisitImpulseLocalNativeCutoffL2
#print axioms ColdStartV13.VisitImpulseLocalNativeCutoffL2.actual
