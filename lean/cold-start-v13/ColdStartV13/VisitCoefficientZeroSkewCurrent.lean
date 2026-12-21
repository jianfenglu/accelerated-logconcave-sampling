import ColdStartV13.VisitCoefficientSkewColumns
import ColdStartV13.VisitCoefficientZeroSkewOrbit
import ColdStartV13.VisitCoefficientLocalZeroFibre
namespace ColdStartV13.VisitCoefficientZeroSkewCurrent
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientOrbitMatrix ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientSkewColumns ColdStartV13.VisitCoefficientSkewNativeRead
open ColdStartV13.VisitCoefficientSkewCoordinates ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitShift ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitCoefficientActualAngular
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ClockScheduledPathRenderer
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Z" => V (Bool×Fin d)
local notation "W" => V (Option Bool×Fin d)

def θpack (P : W→W) (b : W) (k : Option Bool×Fin d) (z : Z) := (b+twoBlocks z+P (b+twoBlocks z)) k

theorem current (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (x : E) (k : Option Bool×Fin d) (z : Z) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let P := fittedCorrection term C.frame hr.1 hr.2 0 (u i a)
    let b := includeBlock none (r⁻¹ • x)
    let B := localP (d:=d) (nodeSlot C i a)
    let F := mtx C u i a term .vel
    gauss F B k (b+twoBlocks z) (twoBlocks z)=fderiv ℝ (θpack P b k) z (join (velocity C x hr.1 hr.2 (cut z))) := by
  intro l r hr P b B F
  let δ := (1/2:ℝ)
  let A := fun t=>flow C hr.1 hr.2 t (endpoint (C.q^2))
  let M := matV C x hr.1 hr.2
  let N := fun w=>δ • M w
  let U := fun w=>δ • driftV C x hr.1 hr.2 w
  let v := velocity C x hr.1 hr.2
  have hv := genuine_velocity C hr.1 hr.2 x
  have he (y:E×E) : v y=(N y.1 y.2,U y.1) := rfl
  have hd := ColdStartV13.VisitCoefficientActualAngular.dM N U v hv.1 he
  have hσ (j t:Bool×Fin d) : Differentiable ℝ (skew N j t) := by
    rcases j with ⟨j,h⟩;rcases t with ⟨t,f⟩;cases j <;> cases t <;>
      first | exact differentiable_const _ | exact (hd _ _).comp (projectBlock false).differentiable | exact ((hd _ _).comp (projectBlock false).differentiable).neg
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨ee,hee,hs,_⟩ := (scheduled_local_physical_score hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode term (0:E) (u i a).property 0).1
  have hP : P=⇑ee-id := by funext w;change P w=ee w-w;rw [hee];abel
  have hP' : Differentiable ℝ P := by rw [hP];exact (hs.differentiable (by simp)).sub differentiable_id
  have hθ : ContDiff ℝ 2 (θpack P b k) := by
    let pr : W→L[ℝ]ℝ := EuclideanSpace.proj k
    have hjoin : (θpack P b k)=pr ∘ ⇑ee ∘ fun z:Z=>b+twoBlocks z := funext (fun z=>congrArg (fun j:W=>j k) (hee _).symm)
    rw [hjoin];exact pr.contDiff.comp ((hs.of_le (by norm_num)).comp (contDiff_const.add ((twoBlocks (ι:=Fin d)).contDiff : ContDiff ℝ 2 (⇑(twoBlocks (ι:=Fin d))))))
  have cols (j : Bool×Fin d) (w : Z) :
      δ • nativeSkew A r (b+twoBlocks w) (twoBlocks (basisDir j))=∑ t,skew N t j w • twoBlocks (basisDir t) := by
    change δ • jointSkew (fun w' => mat A (r • projectBlock none (b+twoBlocks w),w')) (b+twoBlocks w) (twoBlocks (basisDir j))=_
    rw [show projectBlock none (b+twoBlocks w)=r⁻¹ • x from base _ _,smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
    exact columns M (r⁻¹ • x) δ j w
  apply through B twoBlocks (local_project _) b F (regular C u i a term .vel) k _ hθ (skew N) hσ
    (fun j t w=>by simpa only [one_mul] using antiskew N 1 j t w) _
    (fun z=>join (v (cut z))) (gaussian_velocity N U v hv.1 he hv.2) z
  intro j w
  exact df_times_columns P hP' (nativeSkew A r) b δ k (skew N) cols j w
end
end ColdStartV13.VisitCoefficientZeroSkewCurrent
#print axioms ColdStartV13.VisitCoefficientZeroSkewCurrent.current

