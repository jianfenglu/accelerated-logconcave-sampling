import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeChart
import ColdStartV13.VisitHeatJointLogTransport

/-! The literal initial moving reference on the closed half-clock:
heat variance 1-t², original translation by the root tape, and the
standard Gaussian reference on every observed array entry. -/
namespace ColdStartV13.V0808ClosedNativeReference
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.V0808ClosedNativeChart (root)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.HeatEquation (gaussian_density_contDiff_pos)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

def logRef (P : Measure X) (z : ℝ×S) : ℝ :=
  Real.log (ref P (1-z.1^2) (z.1 • (root (n:=n)).adjoint) z.2)

theorem actual (P : Measure X) [IsProbabilityMeasure P] (t : ℝ)
    (ht : t∈Icc (0:ℝ) (1/2)) (y : S) :
    ContDiffAt ℝ 2 (logRef P) (t,y) := by
  let G := fun z : ℝ×S=>(1-z.1^2,z.2.1+z.1 • (root (n:=n)).adjoint z.2.2)
  have hV : ContDiff ℝ 2 (fun z : ℝ×S=>1-z.1^2) := contDiff_const.sub (contDiff_fst.pow 2)
  have hGt : ContDiff ℝ 2 G :=
    hV.prodMk ((contDiff_fst.comp contDiff_snd).add
      (contDiff_fst.smul ((root (d:=d) (n:=n)).adjoint.contDiff.comp (contDiff_snd.comp contDiff_snd))))
  have hT : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hF := (VisitHeatJointLogTransport.log_joint P 2 (G (t,y)) hT).comp (t,y) hGt.contDiffAt
  have hN : ContDiff ℝ 2 (fun z : ℝ×S=>Real.log (stdDensity z.2.2)) :=
    ((stdDensity_contDiff (E:=ArraySpace (n+1) d)).log (fun a=>(stdDensity_pos a).ne')).comp
      (contDiff_snd.comp contDiff_snd)
  let H := fun z : ℝ×S=>logDensity P (G z).1 (G z).2+Real.log (stdDensity z.2.2)
  have hH : ContDiffAt ℝ 2 H (t,y) := hF.add hN.contDiffAt
  apply hH.congr_of_eventuallyEq
  have hOpen : IsOpen {z : ℝ×S|0<1-z.1^2} :=
    isOpen_lt continuous_const (continuous_const.sub (continuous_fst.pow 2))
  filter_upwards [hOpen.mem_nhds hT] with z hz
  have h0 : 0<1-z.1^2 := hz
  unfold H G logRef ref logDensity
  exact Real.log_mul ((gaussian_density_contDiff_pos P h0).2 _).ne' (stdDensity_pos _).ne'

end
end ColdStartV13.V0808ClosedNativeReference

#assert_standard_axioms ColdStartV13.V0808ClosedNativeReference.actual
#print axioms ColdStartV13.V0808ClosedNativeReference.actual
