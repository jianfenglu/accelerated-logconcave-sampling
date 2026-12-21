import ColdStartV13.VisitGaussianOffTreeAuxReplay
import ColdStartV13.VisitGaussianOffTreeRefSubProduct
import ColdStartV13.VisitGaussianOffTreeAuxRenderer
import ColdStartV13.VisitGaussianOffTreeReferenceIH
import ColdStartV13.VisitGaussianOffTreeOutputIH

namespace ColdStartV13.VisitGaussianOffTreeAuxSuccessor
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeCompareSupport ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeTapePull
open ColdStartV13.VisitGaussianOffTreeSubTape ColdStartV13.VisitGaussianOffTreeAuxAssembly
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeVarianceBlock
open MeasureTheory ProbabilityTheory WithLp Finset
noncomputable section
universe u
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E

attribute [local irreducible] VisitGaussianOffTreeSolve.forceFit VisitGaussianOffTreeSolve.fit

set_option maxHeartbeats 550000 in
/-- Actual auxiliary successor of the same-tape finite comparison
recursion. All Gaussian child statements come from the previous
depth invariant, never from an added independence premise. -/
theorem succ (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (k : ℕ)
    (ih : Invariant.{u} C B k) :
    Invariant.{u} C B (k+1) := by
  classical
  intro H _ b cfg s S hCons task Γ₀ Γ c
  choose RC RF hrCfg hrState hrFamily hrTask hrStored hrMeas hrLaw using
    VisitGaussianOffTreeReferenceIH.actual C B k ih s S hCons
  let nominal := fun i : Clock C.p=>outputCfg cfg (gridRows C.q C.L cfg 0 0) i
  let hv := VisitGaussianOffTreeLive.valid C S.ready
  let R := VisitScales.R C.q (cfg.row.radius*cfg.row.speed)
  let ω := VisitShift.endpoint R
  let x := fun h=>center (s h)
  let sx := fun p : H×Z=>readCorrection (s p.1)+(cfg.row.radius*ω) • p.2.1
  let Q := fun p : H×Z=>forceFit C hv (x p.1) p.2
  let U := fun p : H×Z=>gridRows C.q C.L (s p.1).cfg (fun j=>sx p j) (fun j=>p.2.2 j)
  let child := fun (i : Clock C.p) p=>output (s p.1) (U p) (Q p) i
  have OU (i:Clock C.p) := VisitGaussianOffTreeOutputIH.actual C B k ih s S hCons task i
  let F : RefReader C k cfg H := fun j p =>
    centered C B k (RC j) (RF j p.1) (refRead C k cfg (RC j) j (hrCfg j) p.2)
  let O : OutReader C k cfg H := fun j p =>
    centered C B k (nominal j) (child j p.1) p.2 + Q p.1 (outIndex j)
  have hRef (j : Ref cfg) := VisitGaussianOffTreeRefSubProduct.actual C B k cfg (RC j) j (hrCfg j)
    (RF j) (hrMeas j) (normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/childSpeed cfg j))
    (hrLaw j)
  have hF (j : Ref cfg) : Measurable (F j) := (hRef j).1
  have hQ (i :Clock C.p) : Measurable (fun p:H×Z=>Q p (outIndex i)) :=
    (VisitGaussianOffTreeHistoryOutput.force_continuous C hv (outIndex i)).measurable.comp
      (((center_measurable S).comp measurable_fst).prodMk measurable_snd)
  have hO (i : Clock C.p) : Measurable (O i) := (OU i).2.2.1.add ((hQ i).comp measurable_fst)
  have hFLaw (h:H) (j:Ref cfg) :
      (Measure.pi (fun _:KR C k cfg j=>γ)).map (fun a=>F j (h,a)) =
        normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/childSpeed cfg j) :=
    (hRef j).2 h
  have hOLaw (h:H) (z:Z) (i:Clock C.p) :
      (Measure.pi (fun _:KO C k cfg i=>γ)).map
        (fun a=>O i ((h,z),a)-forceFit C hv (x h) z (outIndex i)) =
        normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/cfg.row.speed) := by
    let μ : Measure (KO C k cfg i→E) := Measure.pi (fun _ : KO C k cfg i=>γ)
    let f : (KO C k cfg i→E)→E := centered C B k (nominal i) (child i (h,z))
    have hRead : (fun a : KO C k cfg i→E=>O i ((h,z),a)-forceFit C hv (x h) z (outIndex i))=f := by
      funext a
      change f a+Q (h,z) (outIndex i)-Q (h,z) (outIndex i)=f a
      exact add_sub_cancel_right _ _
    have hOrig : μ.map f=normal
        (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/cfg.row.speed) :=
      (OU i).2.2.2 (h,z)
    exact (congrArg (fun g : (KO C k cfg i→E)→E=>μ.map g) hRead).trans hOrig
  have hh : ∀ h a,centered C B (k+1) cfg (s h) a =
      rendered C k cfg hv B x F O (h,splitTape C k cfg task a) :=
    VisitGaussianOffTreeAuxReplay.actual C B k s S task RC RF hrCfg hrState hrFamily hrTask hrStored
      (fun i=>(OU i).1) (fun i=>(OU i).2.1)
  exact VisitGaussianOffTreeAuxAssembly.actual C B bank k s S task F O hF hO hFLaw hOLaw hh

/-- Whole auxiliary fiber law at every actual native depth, on the
fixed shared entry history and exact private finite source. -/
theorem all (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (k : ℕ) :
    Invariant.{u} C B k := by
  induction k with
  | zero => exact VisitGaussianOffTreeFiniteReplay.base C B
  | succ k ih => exact succ C B bank k ih
end
end ColdStartV13.VisitGaussianOffTreeAuxSuccessor
#print axioms ColdStartV13.VisitGaussianOffTreeAuxSuccessor.succ
#print axioms ColdStartV13.VisitGaussianOffTreeAuxSuccessor.all
