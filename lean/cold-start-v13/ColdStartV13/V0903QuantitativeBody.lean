import ColdStartV13.V0903QuantitativeArray
import ColdStartV13.V0903ClockTransverseRows
import ColdStartV13.VisitStackAuxiliaryBPUpperZScore
import ColdStartV13.VisitStackAuxiliaryBPOriginalMarks

namespace ColdStartV13.V0903QuantitativeBody
open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitTerminalActualUpperLaw (Block unpack equiv)
open VisitTerminalNativeUpperScores (up)
open V0903ClockTransverseRows (transverse body coord coefficient)
open VisitStackAuxiliaryBPOriginalMarks (unpack_direction)
open VisitStackAuxiliaryBPAmbientScore (rel)
open VisitTerminalUpperPhysicalMarks (z)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain observedColumn spareGain scaledSpare)
open VisitTerminalPaddedFrame (rho)
open VisitSubarrayCoordinates (spareCompletion)
open VisitNativeTraceRead (peek atom)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped RealInnerProductSpace ContDiff
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "B" => Block d n

/-- An arbitrary bodily direction of the true upper E, not merely
the η contraction, is its spare-coordinatized finite-p conditional mark. -/
theorem actual (C:S≃S)(hC:ContDiff ℝ 3 C)(hi:ContDiff ℝ 3 C.symm)
    (hs:∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht:∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w)
    (J:X→ℝ)(hJ:Differentiable ℝ J)(η a:Fin n→ℝ){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)(x:B)(q:X):
    let β:=precisionGain p
    let σ:=spareGain (spareCompletion η) (Fin.last n) β
    let b:=observedColumn (spareCompletion η) (Fin.last n) β
    let g:=obs C (raw k b)
    (rho η*σ)≠0 →
    ⟪V0903QuantitativeArray.E g J k p b C (unpack x),lift (Fin.snoc a 0) q⟫_ℝ=
      transverse (g ∘ unpack) a η (rho η*σ) q x := by
  intro β σ b g hr
  let r:=rho η*σ
  let c:=-coefficient a η/r
  let Q:=g ∘ unpack
  let F:=fderiv ℝ (Real.log ∘ Q) x
  let Z:=observedMark k p b C (unpack x)
  let w:=lift (d:=d) (Fin.snoc a 0) q
  have hβ:β≠0:=(precisionGain_bounds hp).1.ne'
  have hraw:=VisitAmbientGainPDE.raw_jets k hk pk b
  let m:=VisitNativeAncestralDensity.vol d (n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,VisitNativeAncestralDensity.vol];infer_instance
  have dc:=VisitFullArrayChart.positive_C2_density_of_chart m C hC hi _ hraw.1 hraw.2
  have hg : ContDiff ℝ 2 g := dc.2.1
  have pg : ∀z,0<g z := dc.2.2
  have dz: z Q r q x=⟪Z,q⟫_ℝ :=
    VisitStackAuxiliaryBPUpperZScore.actual (stdGaussian X) zero_lt_one η hp k hk pk C hC hi hs ht hr x q
  have hd:= ((hg.log (fun z=>(pg z).ne')).differentiable (by norm_num) (unpack x)).hasFDerivAt.comp x
    (equiv d n).symm.hasFDerivAt
  have hdq : F (body a q,0)=fderiv ℝ (Real.log ∘ g) (unpack x) (0,w) := by
    change fderiv ℝ ((fun y=>Real.log (g y)) ∘ unpack) x _=_
    rw [hd.fderiv]
    change fderiv ℝ (Real.log ∘ g) (unpack x) (unpack ((0,fun j=>a j • q),(0:X)))=_
    have dir:=unpack_direction (0:X) q a 0
    simpa only [zero_smul] using congrArg (fderiv ℝ (Real.log ∘ g) (unpack x)) dir
  have hbank : ⟪(unpack x).2,w⟫_ℝ=coord a q x.1 := by
    rw [VisitStackAuxiliaryBPAmbientScore.array_inner x (Fin.snoc a 0) q,
      Fin.sum_univ_castSucc,Fin.snoc_last,zero_mul,add_zero]
    simp only [Fin.snoc_castSucc,coord]
  have hb (j:Fin n):β*b j.castSucc=η j:=by
    change β*(scaledSpare (spareCompletion η) (Fin.last n) σ j.castSucc/β)=η j
    simp only [scaledSpare,Fin.castSucc_ne_last,↓reduceIte,spareCompletion,Fin.snoc_castSucc]
    field_simp
  have hcol : ⟪lift (fun j=>β*b j) Z,w⟫_ℝ=coefficient a η*⟪Z,q⟫_ℝ := by
    rw [←(lift (d:=d) (Fin.snoc a 0)).adjoint_inner_left]
    have read : (lift (d:=d) (Fin.snoc a 0)).adjoint (lift (fun j=>β*b j) Z)=coefficient a η • Z := by
      ext i
      rw [adjoint_apply_coord,Fin.sum_univ_castSucc,Fin.snoc_last,zero_mul,add_zero]
      simp only [Fin.snoc_castSucc,lift_apply,hb,PiLp.smul_apply,smul_eq_mul,coefficient,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    rw [read,real_inner_smul_left]
  have split:F (body a q,c • q)=F (body a q,(0:X))+c*F (0,q):=by
    rw [show (body a q,c • q)=((body a q,(0:X)):B)+c • (0,q) by simp, map_add,map_smul,smul_eq_mul]
  unfold V0903QuantitativeArray.E
  change ⟪V0903QuantitativeResidual.array (fderiv ℝ (rel g J) (unpack x))-
    lift (fun j=>β*b j) Z,w⟫_ℝ=_
  rw [inner_sub_left,hcol,←dz,V0903QuantitativeResidual.array,toDual_symm_apply]
  change fderiv ℝ (rel g J) (unpack x) (0,w)-coefficient a η*z Q r q x=_
  rw [VisitStackAuxiliaryBPAmbientScore.derivative _ hg pg J hJ,map_zero,add_zero,←hdq,hbank]
  change F (body a q,0)+coord a q x.1-coefficient a η*(r⁻¹*(F (0,q)+⟪x.2,q⟫_ℝ))=
    F (body a q,c • q)+coord a q x.1+⟪x.2,c • q⟫_ℝ
  rw [split,real_inner_smul_right]
  dsimp only [c]
  ring

end
end ColdStartV13.V0903QuantitativeBody
#assert_standard_axioms ColdStartV13.V0903QuantitativeBody.actual
