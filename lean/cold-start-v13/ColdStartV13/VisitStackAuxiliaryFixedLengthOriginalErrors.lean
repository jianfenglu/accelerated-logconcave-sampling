import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitCoefficientOriginalOmegaMeas
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientActiveBudget (physical_gain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained localRetained)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field nativeBare)
open ColdStartV13.VisitCoefficientLocalEndpoint (localN energy)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore bareDelta)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN energyAt)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (wide)
open ColdStartV13.VisitTerminalRoughSourceKernel (source apply_source)
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

def pay {I : Type*} [Fintype I] (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ)
    (B : I→X→(A C)→ℝ) (V : I→X→(A C)→(A C)) (y : X×(A C)) : ℝ≥0∞ :=
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  ENNReal.ofReal (∑ i,(residual (Λ.condKernel y.1) β e (B i y.1) (V i y.1) y.2)^2)

theorem measurable_pay {I : Type*} [Fintype I] (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (B : I→X→(A C)→ℝ) (V : I→X→(A C)→(A C))
    (hB : ∀i,Measurable (Function.uncurry (B i))) (hV : ∀i,Continuous (Function.uncurry (V i))) :
    Measurable (pay C Λ ζ s p B V) := by
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  have hβ : β^2<1 := (physical_gain hp).2.2
  unfold pay
  apply Measurable.ennreal_ofReal
  exact Finset.measurable_sum _ (fun i _=>
    (VisitCoefficientNativeResidualBorel.residual_meas Λ.condKernel (fun _=>β) measurable_const
      (fun _=>hβ) (fun _=>e) (fun _=>measurable_const) id measurable_id
      (B i) (V i) (hB i) (hV i)).pow_const 2)

theorem integral_pay {I : Type*} [Fintype I] (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (B : I→X→(A C)→ℝ) (V : I→X→(A C)→(A C))
    (hB : ∀i,Measurable (Function.uncurry (B i))) (hV : ∀i,Continuous (Function.uncurry (V i))) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    (∫⁻ y,pay C Λ ζ s p B V y ∂wide Λ ζ s p)=
      ∫⁻ x,energyAt (Λ.condKernel x) β e (fun i=>B i x) (fun i=>V i x) ∂Λ.fst := by
  intro β e
  change (∫⁻ y,pay C Λ ζ s p B V y ∂(Λ.fst ⊗ₘ source Λ.condKernel β e))=_
  rw [Measure.lintegral_compProd (measurable_pay C Λ ζ s hp B V hB hV)]
  apply lintegral_congr
  intro x
  rw [apply_source Λ.condKernel β e x]
  rfl

def rootPay (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ) :=
  pay C Λ ζ s p (fun i x=>bareScore C t x i) (fun i x=>scoreN C t x i)

def deltaPay (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ) :=
  pay C Λ ζ s p (fun i x=>bareDelta C t x i) (fun (_ : Fin d) (_ : X) (_ : A C)=>(0 : A C))

def localPay (C : Data d) (H : C.H=h+1) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ) (w : N C.p h) (flag : Bool) (f : Field) :=
  pay C Λ ζ s p (fun i x=>nativeBare C u (root C w) (branch C H w) flag f x i)
    (fun i x=>localN C u x (root C w) (branch C H w) flag f i)

/-- All original E-row tests are on a single physical wide array at
coefficient one. There is no row-dependent marginal selection or redraw. -/
theorem actual (C : Data d) (H : C.H=h+1) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (s : ℝ)
    {p : ℝ} (hp : 10≤p) (flag : N C.p h→Bool) :
    let R := rootPay C t Λ ζ s p
    let D := deltaPay C t Λ ζ s p
    let L := fun w f=>localPay C H u Λ ζ s p w (flag w) f
    let E := fun w f=>∫⁻ x,energy C u (root C w) (branch C H w) (flag w) f Λ ζ 1 s x p ∂Λ.fst
    (∫⁻ y,R y+D y+(∑w,(L w .lag y+L w .vel y+L w .residual y)) ∂wide Λ ζ s p)=
      (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+(∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)+
      (∑w,(E w .lag+E w .vel+E w .residual)) := by
  intro R D L E
  have hI := VisitCoefficientInitialJointBorel.actual C ht
  have hR : Measurable R := measurable_pay C Λ ζ s hp _ _
    (fun i=>(hI.1 i).measurable) hI.2.1
  have hD : Measurable D := measurable_pay C Λ ζ s hp _ _
    (fun i=>(hI.2.2 i).measurable) (fun _=>continuous_const)
  have hL (w : N C.p h) (f : Field) : Measurable (L w f) := by
    have hc (i) := VisitCoefficientLocalJointBorel.actual C u (root C w) (branch C H w) (flag w) f i
    exact measurable_pay C Λ ζ s hp _ _ (fun i=>(hc i).1.measurable) (fun i=>(hc i).2)
  have hRe : (∫⁻ y,R y ∂wide Λ ζ s p)=∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst :=
    integral_pay C Λ ζ s hp _ _ (fun i=>(hI.1 i).measurable) hI.2.1
  have hDe : (∫⁻ y,D y ∂wide Λ ζ s p)=∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst :=
    integral_pay C Λ ζ s hp _ _ (fun i=>(hI.2.2 i).measurable) (fun _=>continuous_const)
  have hLe (w : N C.p h) (f : Field) : (∫⁻ y,L w f y ∂wide Λ ζ s p)=E w f := by
    have hc (i) := VisitCoefficientLocalJointBorel.actual C u (root C w) (branch C H w) (flag w) f i
    let B := fun (i : Option Bool×Fin d) (x : X)=>nativeBare C u (root C w) (branch C H w) (flag w) f x i
    let V := fun (i : Option Bool×Fin d) (x : X)=>localN C u x (root C w) (branch C H w) (flag w) f i
    have h := integral_pay C Λ ζ s hp B V (fun i=>(hc i).1.measurable) (fun i=>(hc i).2)
    have hOne : localRetained ζ (nodeSlot C (root C w) (branch C H w)) s 1=retained C.p C.H ζ s := by
      funext j
      simp only [localRetained,one_mul,ite_self]
    simpa only [E,energy,hOne,L,localPay,B,V] using h
  let RD := fun y : X×(A C)=>R y+D y
  have hRD : Measurable RD := hR.add hD
  change (∫⁻ y,RD y+∑w,(L w .lag y+L w .vel y+L w .residual y) ∂wide Λ ζ s p)=_
  rw [lintegral_add_left hRD]
  have hRDe : (∫⁻ y,RD y ∂wide Λ ζ s p)=
      (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+(∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst) := by
    unfold RD
    rw [lintegral_add_left hR,hRe,hDe]
  rw [hRDe]
  congr 1
  let F := fun (w : N C.p h) (y : X×(A C))=>L w .lag y+L w .vel y+L w .residual y
  have hFm (w : N C.p h) : Measurable (F w) :=
    ((hL w .lag).add (hL w .vel)).add (hL w .residual)
  have hFs : (∫⁻ y,∑ w,F w y ∂wide Λ ζ s p)=∑ w,∫⁻ y,F w y ∂wide Λ ζ s p :=
    lintegral_finsetSum (Finset.univ : Finset (N C.p h)) (f:=F) (fun w _=>hFm w)
  refine hFs.trans (Finset.sum_congr rfl ?_)
  intro w _
  let LV := fun y : X×(A C)=>L w .lag y+L w .vel y
  have hLV : Measurable LV := (hL w .lag).add (hL w .vel)
  change (∫⁻ y,LV y+L w .residual y ∂wide Λ ζ s p)=_
  rw [lintegral_add_left hLV]
  unfold LV
  rw [lintegral_add_left (hL w .lag),hLe,hLe,hLe]

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors.measurable_pay
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors.integral_pay
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors.actual
