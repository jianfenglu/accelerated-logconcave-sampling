import ColdStartV13.V0903TimePhysicalRead
import ColdStartV13.V0903ClockRemainderSpare
import ColdStartV13.VisitTerminalProjectionStrict
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903ClockPhysicalReadSame
open Real MeasureTheory ProbabilityTheory
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitTerminalRankLift (gain)
open VisitTerminalFrozenSide (slot side erase)
open VisitTerminalPaddedFrame (act ncol ldir rho sp gs)
open VisitTerminalOriginalRead (bank)
open VisitTerminalNativeProjected (bank_inflate)
open VisitTerminalNativeRows (rows)
open VisitTerminalFreeAxes (inflate)
open VisitTerminalNoisyRow (obs)
open V0903OUFibre (observe)
noncomputable section

/-- At zero physical tilt the PDE reads the raw tape pointwise as the
finite-spare tariff does: the retained normal and both Gaussian inputs
are preserved. This does not use the unrelated master mixed-score proof. -/
theorem actual {d m:ℕ}(η:Fin m→ℝ)(i:Fin m){p:ℝ}(hp:0<p):
    (V0903TimePhysicalKL.fullRead (d:=d) η i (gain p):_→_)=
      V0903ClockRemainderSpare.low (fun y:State d (m+1)=>y.1)
        (fun y j=>peek j.castSucc y) (peek (Fin.last m)) η i p:=by
  funext z
  rw [V0903TimePhysicalKL.fullRead_apply]
  let B:=inflate (rows (fun j:Fin m=>peek j.castSucc z.1.1))
    (sp m) (gs m) (peek (Fin.last m) z.1.1) z.1.2
  have b:bank m d z=B:=bank_inflate z
  have σ:sqrt (1-(gain p)^2)=gain p*sqrt (1/p):=by
    unfold gain
    rw [←sqrt_mul (by positivity : 0≤p/(1+p)),sq_sqrt (by positivity)]
    congr 1
    have np:1+p≠0:=by linarith
    field_simp
    ring
  change ((z.1.1.1,slot (ncol η i) z.1),observe (gain p) (slot (act η) z.1,z.2))=
    ((z.1.1.1,B (ncol η i)),obs B (ldir η) (act η) 0 p ((rho η)⁻¹^2) z.2)
  rw [←erase z.1 z.2 (ncol η i),←erase z.1 z.2 (act η),b]
  simp only [observe,obs,zero_smul,add_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero,smul_add,smul_smul,σ]

/-- The time parametrized old law is the pushforward by the physical
linear receiver on the same three coordinates. -/
theorem moved {d m:ℕ}(μ:ℝ→Measure (State d (m+1)))(η:ℝ→Fin m→ℝ)(i:Fin m)(β s:ℝ):
    let X:=Space d
    let P:=((μ s).prod (stdGaussian X)).prod (stdGaussian X)
    V0903TimePhysicalKL.moved μ η i β s=P.map (V0903TimePhysicalKL.fullRead (η s) i β):=by
  intro X P
  exact congrArg P.map (funext (fun z=>(V0903TimePhysicalKL.fullRead_apply (η s) i β z).symm))

/-- Keeping the physical X clock shears the old retained pair and
changes neither its law nor the final O test by any additional noise. -/
theorem kept {d m:ℕ}(μ:ℝ→Measure (State d (m+1)))(η:ℝ→Fin m→ℝ)(i:Fin m)(β s:ℝ):
    let X:=Space d
    let A:= (V0903TimeTwoNoise.shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    V0903TimePhysicalKL.kept μ η i β s=(V0903TimePhysicalKL.moved μ η i β s).map A:=by
  intro X A
  rw [moved μ η i β s,Measure.map_map A.continuous.measurable
    (V0903TimePhysicalKL.fullRead (η s) i β).continuous.measurable]
  let P:=((μ s).prod (stdGaussian X)).prod (stdGaussian X)
  exact congrArg P.map (funext (fun z=>(V0903TimePhysicalKL.keptRead_apply (η s) i β z).symm))

end
end ColdStartV13.V0903ClockPhysicalReadSame
#assert_standard_axioms ColdStartV13.V0903ClockPhysicalReadSame.actual

#assert_standard_axioms ColdStartV13.V0903ClockPhysicalReadSame.moved
#assert_standard_axioms ColdStartV13.V0903ClockPhysicalReadSame.kept
