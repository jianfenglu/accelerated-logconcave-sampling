import ColdStartV13.VisitCoefficientLocalPiolaChart
import ColdStartV13.VisitFreshScheduledLag

namespace ColdStartV13.VisitCoefficientArbitraryPiolaRow
open Set InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitFreshActualPairChart (actual_pair_chart)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitFreshPiola (jac lift jac_eq_fibre)
open ColdStartV13.VisitFreshNativeLag (divCorrection)
open ColdStartV13.VisitFreshPullback (gaussianPairPDF pairForceWeight chartLog)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.GibbsCurvature (scaledPotential gibbs)
open ColdStartV13.ForceMixing (meanForce)
open ColdStartV13.ImplicitRowBlockLift (projectBlock projectBlock_basis)
open ColdStartV13.VisitCoefficientLocalPiolaLift (scaled direction)
open ColdStartV13.VisitCoefficientPairPiola (R tape)
open ColdStartV13.VisitCoefficientZeroAdjoint (phi gauss)
open ColdStartV13.VisitCoefficientLocalZeroFibre (Y0 slots)
open ColdStartV13.VisitCoefficientBlockExtraction (localP)
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.VisitFreshPhysicalTriple (threeBlock)
open ColdStartV13.ClockScheduledRetainedColumn (size)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 950000
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X
local notation "Y" => X×Z
local notation "W" => V (Option Bool×Fin d)

def coord (k : Option Bool×Fin d) (y : Y) : ℝ :=
  match k.1 with
  | none=>y.1 k.2
  | some false=>y.2.1 k.2
  | some true=>y.2.2 k.2

def B (C : Data d) (r g h : ℝ) (θ : X→Z≃ᵐZ) (x : X) (z : Z) (k : Option Bool×Fin d) :=
  let U₀:=scaledPotential C.U C.a
  let μ:=gibbs U₀
  let Q:=meanForce μ U₀ (r*noiseScale g h) (x+r • (g • (θ x z).1+h • (θ x z).2))
  let Q₀:=meanForce μ U₀ r x
  coord k (Q-Q₀,(r⁻¹ • ((θ x z).1-z.1)+g • Q,r⁻¹ • ((θ x z).2-z.2)+h • Q))

def j (C : Data d) (r g h : ℝ) (θ : X→Z≃ᵐZ) (y : Y) :=
  chartLog gaussianPairPDF
    (fun z=>gaussianPairPDF z*pairForceWeight (gibbs (scaledPotential C.U C.a)) y.1 r g h z)
    (θ y.1) (fderiv ℝ (θ y.1)) y.2

theorem bare (C : Data d) {r : ℝ} (hr : 0<r) (g h : ℝ) (θ : X→Z≃ᵐZ)
    (x : X) (z : Z) (k : Option Bool×Fin d) :
    let μ := gibbs (scaledPotential C.U C.a)
    let Q := meanForce μ (scaledPotential C.U C.a) (r*noiseScale g h)
      (x+r • (g • (θ x z).1+h • (θ x z).2))
    let Q₀ := meanForce μ (scaledPotential C.U C.a) r x
    let v := direction r (basisDir k)
    B C r g h θ x z k =
      inner ℝ (Q-Q₀) v.1+inner ℝ ((θ x z).1-z.1+(r*g) • Q) v.2.1+
        inner ℝ ((θ x z).2-z.2+(r*h) • Q) v.2.2 := by
  intro μ Q Q₀ v
  change coord k (Q-Q₀,(r⁻¹ • ((θ x z).1-z.1)+g • Q,r⁻¹ • ((θ x z).2-z.2)+h • Q))=_
  rcases k with ⟨_|b,k⟩
  · simp only [v,direction,R,projectBlock_basis,ContinuousLinearMap.prod_apply,Prod.smul_fst,Prod.smul_snd]
    simp [coord,basisDir,EuclideanSpace.inner_single_right]
  · cases b <;>
    simp only [v,direction,R,projectBlock_basis,ContinuousLinearMap.prod_apply,Prod.smul_fst,Prod.smul_snd] <;>
    simp [coord,basisDir,EuclideanSpace.inner_single_right,real_inner_smul_right] <;> field_simp [hr.ne']

/-- Exact fresh Gaussian adjoint of the arbitrary fitted reference gain.
The map supplied by the actual native weighted geometry is required
literally, including its radius-conjugated position coordinate. -/
theorem row (C : Data d) {r g h : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g^2+h^2<1)
    (u : Times) (θ : X→Z≃ᵐZ) (hθ : ∀ x z,θ x z=z+correction C.frame hr hr1 u x z)
    (P : W→W) (e : W≃ₜW) (he : ∀ w,e w=w+P w) (hd : Differentiable ℝ e) (hd' : Differentiable ℝ e.symm)
    (hchart : ∀ y : Y,e (scaled r y)=scaled r (y.1,θ y.1 y.2))
    (hN : ContDiff ℝ 2 (physicalN none r P)) (j₀ : Fin (size C.p C.H))
    (x : X) (z : Z) (k : Option Bool×Fin d) :
    let v := direction r (basisDir k)
    B C r g h θ x z k-gauss (physicalN none r P) (localP j₀) k (Y0 r x z.1 z.2) (slots z.1 z.2)
      =((fderiv ℝ (j C r g h θ) (x,z)).comp (liftMap (fun y : Y=>θ y.1 y.2) (x,z))) v := by
  intro v
  let ψ := fun y : Y=>θ y.1 y.2
  have h90 : 90≤C.A := by have h:=C.hA;omega
  obtain ⟨θ',hθ',_,hdθ,hjet⟩ := actual_pair_chart h90 C.k16 rfl C.cut C.hk hr hr1
    C.hU C.hsc C.hlip C.x₀ C.hmode u
  have heq : θ'=θ := by funext w;apply MeasurableEquiv.ext;funext a;exact (hθ' w a).trans (hθ w a).symm
  subst θ'
  have hψ : Differentiable ℝ ψ := hdθ.differentiable (by simp)
  have hj (a : Y) : (jac ψ a).det≠0 := by rw [jac_eq_fibre ψ hψ a];exact (hjet a).2.1.ne'
  have hP : Differentiable ℝ P := by
    have hh : P=⇑e-id := by funext w;change P w=e w-w;rw [he];abel
    rw [hh];exact hd.sub differentiable_id
  have etape : tape (physicalN none r P) k r x=fun z'=>(lift ψ (x,z') v).2-v.2 := by
    funext z'
    unfold tape
    rw [show Y0 r x z'.1 z'.2=scaled r (x,z') from by
      simp [Y0,slots,scaled,threeBlock,add_assoc]]
    exact VisitCoefficientLocalPiolaLift.actual P hP e he hd hd' ψ hψ hj hr hchart (x,z') k
  have H := VisitFreshScheduledLag.local_row h90 C.k16 rfl C.cut C.hk hr hr1 C.hsc C.hU C.hlip C.x₀ C.hmode
    u hg θ hθ (x,z) v
  let μ := gibbs (scaledPotential C.U C.a)
  let Q := meanForce μ (scaledPotential C.U C.a) (r*noiseScale g h)
    (x+r • (g • (θ x z).1+h • (θ x z).2))
  let Q₀ := meanForce μ (scaledPotential C.U C.a) r x
  have hb : B C r g h θ x z k =
      inner ℝ (Q-Q₀) v.1+inner ℝ ((θ x z).1-z.1+(r*g) • Q) v.2.1+
        inner ℝ ((θ x z).2-z.2+(r*h) • Q) v.2.2 := bare C hr g h θ x z k
  change ((fderiv ℝ (j C r g h θ) (x,z)).comp (liftMap ψ (x,z))) v=
      inner ℝ (Q-Q₀) v.1+inner ℝ ((θ x z).1-z.1+(r*g) • Q) v.2.1+
        inner ℝ ((θ x z).2-z.2+(r*h) • Q) v.2.2-
        (inner ℝ z.1 ((lift ψ (x,z) v).2.1-v.2.1)+
          inner ℝ z.2 ((lift ψ (x,z) v).2.2-v.2.2)-divCorrection ψ (x,z) v) at H
  rw [H,←hb]
  rw [VisitCoefficientPairPiola.compressed j₀ (physicalN none r P) hN k r x z,etape]
  rfl

end
end ColdStartV13.VisitCoefficientArbitraryPiolaRow
#print axioms ColdStartV13.VisitCoefficientArbitraryPiolaRow.bare
#print axioms ColdStartV13.VisitCoefficientArbitraryPiolaRow.row
