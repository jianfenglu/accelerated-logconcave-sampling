import ColdStartV13.VisitTerminalComplementLift
import ColdStartV13.VisitTerminalPaddedFrame
import ColdStartV13.ComparisonPhysicalDraws
import ColdStartV13.VisitTerminalWeightedRows
import ColdStartV13.StandardAxiomAudit

/-! Reassemble every simultaneously tested old transverse row before
comparing with the original full upper array. Orthogonality keeps the
constant one and no maximum or independent resampling is involved. -/
namespace ColdStartV13.V0903ClockBodyTensor
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalComplementLift (lift vec lift_inner)
open ColdStartV13.VisitTerminalPaddedFrame (C init ax axread axes)
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (m+1) d
local notation "W" => vec (Option (Fin (m+1))×Fin d)

def pack (F:Fin m→X):W:=∑i,lift (init i) (F i)

theorem read (r:C m)(F:Fin m→X):
    (lift r).adjoint (pack F)=∑i,r (some i.castSucc) • F i:=by
  apply ext_inner_right ℝ
  intro q
  simp only [adjoint_inner_left,pack,sum_inner,lift_inner,init,axread,real_inner_smul_left]

/-- Testing the body-only tensor is precisely the simulated upper-array
direction used by the true conditional transverse score. -/
theorem native_read (r:C m)(z:A):
    (lift r).adjoint (pack fun i=>readBlock i.castSucc z)=
      (ColdStartV13.VisitArrayConditioning.lift (Fin.snoc (fun i:Fin m=>r (some i.castSucc)) 0)).adjoint z:=by
  rw [read]
  apply PiLp.ext
  intro k
  change (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k) (∑i:Fin m,r (some i.castSucc) • readBlock i.castSucc z)=_
  rw [map_sum,ColdStartV13.VisitArrayConditioning.adjoint_apply_coord,Fin.sum_univ_castSucc]
  simp only [map_smul,PiLp.proj_apply,smul_eq_mul,readBlock_apply,Fin.snoc_castSucc,
    Fin.snoc_last,zero_mul,add_zero]

theorem square (F:Fin m→X):‖pack F‖^2=∑i,‖F i‖^2:=by
  rw [←real_inner_self_eq_norm_sq]
  simp only [pack,sum_inner,inner_sum,lift_inner,init,axes,Option.some.injEq,Fin.castSucc_inj,
    ite_mul,one_mul,zero_mul]
  simp

theorem bounded (z:A):‖pack (fun i:Fin m=>readBlock i.castSucc z)‖^2≤‖z‖^2:=by
  rw [square]
  have h:‖z‖^2=∑i:Fin (m+1),‖readBlock i z‖^2:=by
    simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,readBlock_apply]
  rw [h,Fin.sum_univ_castSucc]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem ce {Ω:Type*}[mΩ:MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (s:MeasurableSpace Ω)(F:Fin m→Ω→X)(W':Ω→A)
    (iF:∀i,Integrable (F i) μ)(h:∀i,μ[F i|s]=ᵐ[μ] fun z=>readBlock i.castSucc (W' z)):
    μ[(fun z=>pack fun i=>F i z)|s]=ᵐ[μ] fun z=>pack fun i=>readBlock i.castSucc (W' z):=by
  let b:Fin m→X→L[ℝ]W:=fun i=>lift (init i)
  have hsum:=condExp_finsetSum (m:=s) (μ:=μ) (s:=Finset.univ)
    (f:=fun i=>b i ∘ F i) (fun i _=>(b i).integrable_comp (iF i))
  have laws (i:Fin m):μ[b i ∘ F i|s]=ᵐ[μ] fun z=>b i (readBlock i.castSucc (W' z)):=by
    exact ((b i).comp_condExp_comm (iF i)).symm.trans ((h i).mono (fun z hz=>congrArg (b i) hz))
  filter_upwards [hsum,ae_all_iff.2 laws] with z hz hh
  have e:(fun z=>pack fun i=>F i z)=∑i,b i ∘ F i:=by funext x;simp [pack,b,Finset.sum_apply]
  rw [e] 
  change μ[∑i,b i ∘ F i|s] z=_
  rw [hz]
  simp only [Finset.sum_apply,hh,pack,b]

end
end ColdStartV13.V0903ClockBodyTensor
#assert_standard_axioms ColdStartV13.V0903ClockBodyTensor.ce
