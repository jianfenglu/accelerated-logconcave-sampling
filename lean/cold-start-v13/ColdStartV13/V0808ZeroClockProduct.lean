import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ZeroClockMomentum
import ColdStartV13.V0808ClosedNativeProduct

/-! The literal native C*(0) integrand on the genuine identity slice
is the original compact old (X,Vβ) position–momentum pairing.
No conditional law or normalizing density is reselected. -/
namespace ColdStartV13.V0808ZeroClockProduct
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped BigOperators RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets mid)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808ClosedNativeProduct (output positionDir spareDir)
open ColdStartV13.V0808ZeroClockPosition (compact positionRead)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitInitialPositionCotangent (posScore)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.FisherHeatPointwise (logDensity)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

def momentum (k : Joint X→ℝ) (β : ℝ) (z : X×X) : X :=
  (toDual ℝ X).symm (β⁻¹ • fderiv ℝ (fun w=>mid k (z.1,w)) z.2)

def oldProduct (P : Measure X) (k : Joint X→ℝ) (β : ℝ) (z : X×X) : ℝ :=
  inner ℝ (V0808SharpPositionDensity.position (compact k) (fun x=>-logDensity P 1 x) z)
    (momentum k β z)

private theorem obs_refl (f : S→ℝ) : obs (Equiv.refl S) f=f := by
  funext y
  change |(fderiv ℝ (id : S→S) y).det| * f y = f y
  have hdet : (ContinuousLinearMap.id ℝ S).det=1 := LinearMap.det_id
  rw [fderiv_id,hdet,abs_one,one_mul]

theorem actual (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (e : S≃S) (he : ∀y,e y=slice C 0 y) (y : S) :
    let β := precisionGain p
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
    output P (raw k b) α 0 e (slice C 0 y)=oldProduct P k β (positionRead b y) := by
  intro β b α
  let f := raw k b
  let z := positionRead b y
  let U := V0808SharpPositionDensity.position (compact k) (fun x=>-logDensity P 1 x) z
  let Z := momentum k β z
  let L := fun w : S=>Real.log (f w)-logRef P (0,w)
  have hE : e=Equiv.refl S :=
    Equiv.ext fun w=>(he w).trans (V0808ClosedNativeChart.zero C w)
  rw [hE,V0808ClosedNativeChart.zero C y]
  have hObs : obs (Equiv.refl S) f=f := obs_refl f
  change (∑ i : Fin d,dir (fun w=>Real.log (obs (Equiv.refl S) f w)-logRef P (0,w))
      (positionDir i) y*dir (fun w=>Real.log (obs (Equiv.refl S) f w)-logRef P (0,w))
      (spareDir α i) y)=inner ℝ U Z
  rw [hObs]
  have hRf : DifferentiableAt ℝ (fun w : S=>logRef P (0,w)) y := by
    exact (((V0808ClosedNativeReference.actual P 0 (by norm_num) y).comp y
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by norm_num))
  have hRaw := raw_jets k hk hkP b
  have hLf : DifferentiableAt ℝ (fun w=>Real.log (f w)) y :=
    ((hRaw.1.log (fun w=>(hRaw.2 w).ne')).differentiable (by norm_num)) y
  have hL := (hLf.hasFDerivAt.sub hRf.hasFDerivAt).fderiv
  change fderiv ℝ (fun w : S => Real.log (f w) - logRef P (0,w)) y = _ at hL
  have hPos (i : Fin d) : dir L (positionDir i) y=inner ℝ U (basisDir i) := by
    unfold dir L
    rw [hL,sub_apply]
    change posScore (raw k b) (rdens P root 0) y (basisDir i)=_
    exact V0808ZeroClockPosition.actual P root k hk hkP b y (basisDir i)
  have hα : α*b (Fin.last n)=β⁻¹ := V0808ZeroClockMomentum.factor η hη hp
  have hMom (i : Fin d) : dir L (spareDir α i) y=inner ℝ Z (basisDir i) := by
    have hD := V0808ZeroClockMomentum.direction P k hk hkP b α β hα y (basisDir i)
    change dir (fun w : S => Real.log (raw k b w) - logRef P (0,w))
      (α • ((0:X),lift (VisitSparePhysical.basis (Fin.last n)) (basisDir i))) y = _
    rw [hD]
    change _=inner ℝ ((toDual ℝ X).symm (β⁻¹ • fderiv ℝ (fun w=>mid k (z.1,w)) z.2)) (basisDir i)
    rw [toDual_symm_apply,smul_apply,smul_eq_mul]
    rfl
  calc
    _ = ∑ i : Fin d,inner ℝ U (basisDir i)*inner ℝ Z (basisDir i) :=
      Finset.sum_congr rfl (fun i _=>congrArg₂ (· * ·) (hPos i) (hMom i))
    _ = _ := by
      have hcoord (v : X) (i : Fin d) : inner ℝ v (basisDir i)=v i := by
        simp [basisDir,EuclideanSpace.inner_single_right]
      simp only [hcoord]
      simp only [PiLp.inner_apply,Real.inner_apply,mul_comm]

end
end ColdStartV13.V0808ZeroClockProduct

#assert_standard_axioms ColdStartV13.V0808ZeroClockProduct.actual
#print axioms ColdStartV13.V0808ZeroClockProduct.actual
