import ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement
import ColdStartV13.VisitGaussianPhysicalLeafPrice
import ColdStartV13.VisitGaussianV0704NativeMomentCover

open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.at_nondec
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open private ColdStartV13.VisitGaussianPhysicalLeafPrice.aNN
  from ColdStartV13.VisitGaussianPhysicalLeafPrice
namespace ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.VisitGaussianV0704Step57WeightedReturns (Rerr bw)
open ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray (scaleAt)
open ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS (Native Δ)
open ColdStartV13.VisitGaussianV0704Step64StoreEnvelope (cmp)
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M)
open ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement (displacement)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.VisitScales ColdStartV13.VisitErrorWeights
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

def grad (C : Data d) : Vec d→Vec d :=
  fun y=>ofLp (gradient (scaledPotential C.U C.a) (toLp 2 y))

theorem grad_lip (C : Data d) :
    LipschitzWith (ColdStartV13.VisitGaussianPhysicalLeafPrice.aNN C)
      (fun y : E=>(toLp 2 (grad C (ofLp y)) : E)) := by
  simpa only [grad,WithLp.toLp_ofLp] using VisitGaussianPhysicalLeafPrice.grad_lip C

def r {C : Data d} {B : ClockBank d} (j : I C B) : ℝ :=
  ((nominal C B).get j).2.2.exec.row.radius

theorem radius (C : Data d) (B : ClockBank d) (j : I C B) :
    0<r j ∧ r j≤1 ∧ r j≤2*scaleAt j := by
  let v:=((nominal C B).get j).2.2.exec
  have H := valid C ((nominal C B).get j).2.2.hExec
  have hPos : 0<r j := radius_pos C H
  refine ⟨hPos,H.radius_hi,?_⟩
  have hδ : 1/2≤v.row.speed := H.speed
  have hR : 0≤v.row.radius := hPos.le
  change v.row.radius≤2*(v.row.radius*v.row.speed)
  calc
    _ = 2*(v.row.radius*(1/2:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ hR) (by norm_num)

set_option maxHeartbeats 430000 in
/-- This is the literal normalized gradient and comparison
posterior evaluated at their own original terminal centers.
It supplies both same-tape weighted maximum inputs hY and hF. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (A : Native C B (grad C) X P t g₁ g₂) (j : I C B) (hj : rank j=0) :
    let Y := rms μ (displacement C B (grad C) X P t g₁ g₂ j)
    Y≤Δ C B (grad C) X P t g₁ g₂ j+(C.q^18)⁻¹*bw j*(C.q^5)⁻¹*M X P ∧
      Rerr C B (grad C) X P t g₁ g₂ j≤C.a*Y+C.a*(C.q^4)⁻¹*r j*M X P ∧
      r j≤2*bw j := by
  intro Y
  let g:=grad C
  let n:=CNoise C P t g₁ g₂
  let z:=CRoot C P t g₁ g₂
  let ex := fun w : Realization d=>(toLp 2 (ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w).2.2.exec.row.center : E)
  let co := fun w=>center (cmp C B g X P t g₁ g₂ j w)
  have hs : bw j=scaleAt j := by
    unfold bw weight
    change outputs C.q (rank j) (scaleAt j)=scaleAt j
    exact congrArg (fun n : ℕ=>outputs C.q n (scaleAt j)) hj
  obtain ⟨hR,hR1,hR2⟩:=radius C B j
  have hD := VisitGaussianV0704Step69TerminalDisplacement.actual C B bank g (grad_lip C) hmode₀ X P t g₁ g₂ A j
  have hM := (VisitGaussianV0704Step68ActualStoreCap.per_row C B bank g (grad_lip C)
    hmode₀ X P t g₁ g₂ j).1
  have hc : MemLp co 2 μ := by
    obtain ⟨k,b,V,mV,_,_,hV⟩:=VisitGaussianV0704NativeMomentCover.indexed C B bank g (grad_lip C) X P t g₁ g₂
      (VisitGaussianV0704NativeMomentCover.noStamp C B g P t g₁ g₂) j
    have e : co=(fun w=>center (V.run w).cmp) := by
      funext w
      exact congrArg (fun u : VisitGaussianV0704Step17FixedTrace.Entry C=>center u.2.2.cmp) (hV w)
    rw [e]
    exact mV.2.center
  have hEx : (fun w=>ex w-co w)=displacement C B g X P t g₁ g₂ j := rfl
  have hF := VisitGaussianPhysicalLeafPrice.rms_leaf μ C hmode₀ hR hR1 ex co hc (hEx.symm ▸ hD.1)
  have hRms : Rerr C B g X P t g₁ g₂ j=
      rms μ (fun w=>gradient (scaledPotential C.U C.a) (ex w)-C.frame.force (r j) (co w)) := by
    unfold Rerr
    congr 1
    funext w
    let v:=ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w
    have hRank : v.1=0 := (rank_actual C B g (n w) X (z w) j).trans hj
    have dh (j' : ℕ) (b' : ℕ) (u : VisitGaussianV0704Step16PairedTree.Paired C b' j')
        (hh : j'=0) (hNo : u.exec.task≠.decode) :
        VisitGaussianV0704Step37NativeReturnRecurrence.difference C B g (n w) ⟨j',b',u⟩=
          (toLp 2 (g u.exec.row.center) : E)-C.frame.force u.cmp.cfg.row.radius (center u.cmp) := by
      subst j'
      exact VisitGaussianV0704Step37NativeReturnRecurrence.terminal C B g (n w) u hNo
    have noDec := ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.at_nondec C B g (n w) X (z w) j
    have H := dh v.1 v.2.1 v.2.2 hRank noDec
    have hr : v.2.2.cmp.cfg.row.radius=r j :=
      congrArg (Label.r ∘ Layout.row) (v.2.2.hLayout.symm.trans (at_label C B g (n w) X (z w) j))
    have hEta (u : VisitGaussianV0704Step17FixedTrace.Entry C) :
        (⟨u.1,u.2.1,u.2.2⟩ : VisitGaussianV0704Step17FixedTrace.Entry C)=u := by
      rcases u with ⟨k,b,u⟩
      rfl
    have hEntry := congrArg (VisitGaussianV0704Step37NativeReturnRecurrence.difference C B g (n w)) (hEta v)
    have hG : (toLp 2 (g v.2.2.exec.row.center) : E)=
        gradient (scaledPotential C.U C.a) (ex w) := WithLp.toLp_ofLp 2 _
    have hC : center v.2.2.cmp=co w := rfl
    change VisitGaussianV0704Step37NativeReturnRecurrence.difference C B g (n w) v=_
    exact (hEntry.symm.trans H).trans
      (congrArg₂ (fun u q : E=>u-q) hG (congrArg₂ C.frame.force hr hC))
  refine ⟨hs.symm ▸ hD.2,?_,hs.symm ▸ hR2⟩
  have hDY : Y=rms μ (fun w=>ex w-co w) := congrArg (rms μ) hEx.symm
  rw [hRms,hDY]
  refine hF.2.trans ?_
  have h := mul_le_mul_of_nonneg_left hM (mul_nonneg C.pars.1.le hR.le)
  linarith only [show C.a*r j*(rms μ co+2*Real.sqrt (d:ℝ))≤C.a*(C.q^4)⁻¹*r j*M X P by
    calc
      _ ≤ C.a*r j*((C.q^4)⁻¹*M X P) := h
      _ = _ := by ring]

end
end ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice
#print axioms ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice.actual
