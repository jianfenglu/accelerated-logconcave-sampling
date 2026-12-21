import ColdStartV13.V0903TimeTwoNoise
import ColdStartV13.VisitLiteralColumnVelocity

namespace ColdStartV13.V0903TimePhysicalKL
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitTerminalPaddedFrame (act ncol)
open VisitTerminalFrozenSide (side slot)
open VisitSubarrayCoordinates (spareCompletion)
open V0903OUFibre (observe)
open V0903TimeTwoNoise (shear)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Tape" => (S×X)×X
local notation "Full" => (X×X)×X
local notation "Bank" => ArraySpace (m+1) d

def activeMap (η : Fin m→ℝ) : S→L[ℝ]X := ((lift (spareCompletion η)).adjoint).comp (snd ℝ X Bank)
def mean (η : Fin m→ℝ) (i : Fin m) : S→L[ℝ]X := η i • activeMap η-peek i.castSucc
def moved (μ : ℝ→Measure S) (η : ℝ→Fin m→ℝ) (i : Fin m) (β t : ℝ) : Measure Full :=
  (((μ t).prod (stdGaussian X)).prod (stdGaussian X)).map (fun w:Tape=>
    (side (ncol (η t) i) w.1,observe β (slot (act (η t)) w.1,w.2)))
def kept (μ : ℝ→Measure S) (η : ℝ→Fin m→ℝ) (i : Fin m) (β t : ℝ) : Measure (X×X) :=
  (((μ t).prod (stdGaussian X)).prod (stdGaussian X)).map (fun w:Tape=>
    (shear (1/2) (side (ncol (η t) i) w.1),observe β (slot (act (η t)) w.1,w.2)))


def fullRead (η : Fin m→ℝ) (i:Fin m) (β:ℝ) : Tape→L[ℝ]Full :=
  let in₁ := (fst ℝ S X).comp (fst ℝ (S×X) X)
  let in₂ := (snd ℝ S X).comp (fst ℝ (S×X) X)
  let in₃ := snd ℝ (S×X) X
  let Y := (fst ℝ X Bank).comp in₁
  let N := (mean η i).comp in₁+η i • in₂
  let O := β • (activeMap η).comp in₁+sqrt (1-β^2) • in₃
  (Y.prod N).prod O

def keptRead (η : Fin m→ℝ) (i:Fin m) (β:ℝ) : Tape→L[ℝ](X×X) :=
  ((shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)).comp (fullRead η i β)

theorem fullRead_apply (η : Fin m→ℝ) (i:Fin m) (β:ℝ) (w:Tape) :
    fullRead η i β w=(side (ncol (η) i) w.1,observe β (slot (act η) w.1,w.2)) := by
  change ((w.1.1.1,η i • (lift (spareCompletion η)).adjoint w.1.1.2-peek i.castSucc w.1.1+η i • w.1.2),
    β • (lift (spareCompletion η)).adjoint w.1.1.2+sqrt (1-β^2) • w.2)=
    ((w.1.1.1,slot (ncol η i) w.1),β • slot (act η) w.1+sqrt (1-β^2) • w.2)
  rw [V0903TimeTwoNoise.normal,V0903TimeTwoNoise.active]

theorem keptRead_apply (η : Fin m→ℝ) (i:Fin m) (β:ℝ) (w:Tape) :
    keptRead η i β w=(shear (1/2) (side (ncol η i) w.1),observe β (slot (act η) w.1,w.2)) := by
  rw [keptRead,comp_apply,fullRead_apply]
  rfl

/-- Literal two-innovation observation before its Haar density is chosen. -/
theorem kept_window (η:Fin m→ℝ)(i:Fin m)(β:ℝ)(w:Tape):
    keptRead (d:=d) η i β w=
      ((fst ℝ X Bank+(1/2:ℝ) • mean (d:=d) η i : S→L[ℝ]X) w.1.1+((1/2:ℝ)*η i) • w.1.2,
       (β • activeMap (d:=d) η : S→L[ℝ]X) w.1.1+sqrt (1-β^2) • w.2) := by
  apply Prod.ext
  · change w.1.1.1+(1/2:ℝ) • (mean η i w.1.1+η i • w.1.2)=
      (w.1.1.1+(1/2:ℝ) • mean η i w.1.1)+((1/2:ℝ)*η i) • w.1.2
    rw [smul_add,smul_smul,add_assoc]
  · rfl

set_option maxHeartbeats 700000 in
theorem reads_smooth (η : ℝ→Fin m→ℝ) (i:Fin m) (β s:ℝ)
    (hη : ContDiffAt ℝ 1 η s) (hc : ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s) :
    ContDiffAt ℝ 1 (fun t=>fullRead (d:=d) (η t) i β) s ∧ ContDiffAt ℝ 1 (fun t=>keptRead (d:=d) (η t) i β) s := by
  let in₁ := (fst ℝ S X).comp (fst ℝ (S×X) X)
  let in₂ := (snd ℝ S X).comp (fst ℝ (S×X) X)
  let in₃ := snd ℝ (S×X) X
  let l := VisitLiteralColumnVelocity.liftColumnCLM (m+1) d
  let R : (X→L[ℝ]Bank)≃ₗᵢ[ℝ](Bank→L[ℝ]X) := adjoint
  have lc : ContDiffAt ℝ 1 (fun t=>lift (d:=d) (spareCompletion (η t))) s := l.contDiff.contDiffAt.comp s hc
  have rc := R.toContinuousLinearEquiv.contDiff.contDiffAt.comp s lc
  have ac : ContDiffAt ℝ 1 (fun t=>activeMap (d:=d) (η t)) s := rc.clm_comp contDiffAt_const
  have ic : ContDiffAt ℝ 1 (fun t=>η t i) s := contDiffAt_pi.1 hη i
  have mc : ContDiffAt ℝ 1 (fun t=>mean (d:=d) (η t) i) s := (ic.smul ac).sub contDiffAt_const
  let p₁ := prodₗᵢ (𝕜:=ℝ) (E:=Tape) (F:=X) (G:=X) ℝ
  let p₂ := prodₗᵢ (𝕜:=ℝ) (E:=Tape) (F:=X×X) (G:=X) ℝ
  let Y := (fst ℝ X Bank).comp in₁
  let N := fun t=>(mean (η t) i).comp in₁+η t i • in₂
  let O := fun t=>β • (activeMap (η t)).comp in₁+sqrt (1-β^2) • in₃
  have nc : ContDiffAt ℝ 1 N s := (mc.clm_comp contDiffAt_const).add (ic.smul contDiffAt_const)
  have oc : ContDiffAt ℝ 1 O s := ((show ContDiffAt ℝ 1 (fun _ : ℝ=>β) s from contDiffAt_const).smul (ac.clm_comp contDiffAt_const)).add contDiffAt_const
  have yc : ContDiffAt ℝ 1 (fun _ : ℝ=>Y) s := contDiffAt_const
  have a := p₁.toContinuousLinearEquiv.contDiff.contDiffAt.comp s (yc.prodMk nc)
  have b := p₂.toContinuousLinearEquiv.contDiff.contDiffAt.comp s (a.prodMk oc)
  exact ⟨b,contDiffAt_const.clm_comp b⟩
end
end ColdStartV13.V0903TimePhysicalKL
#print axioms ColdStartV13.V0903TimePhysicalKL.reads_smooth
