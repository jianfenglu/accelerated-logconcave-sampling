import ColdStartV13.VisitGainTimeNormalizedSpare
import ColdStartV13.VisitGainTimeOriginalRootScore
import ColdStartV13.VisitInitialSpareInvariance
import ColdStartV13.VisitMeanForcePressureGeometry

/-! On the original native initial chart e_t, the distinguished
scaled spare derivative of the literal pair score equals the old
normalized mark. The chart leaves precisely that true slot inert. -/
namespace ColdStartV13.VisitGainTimeInitialNativeSpare
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialSpareInvariance
open ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitFiniteSparePair (coeff)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitInitialRawMarkDerivative (rawZ)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "M" => State d (n+1)

theorem actual (C : Data d) (hn : 0<n) {t p : ℝ} (ht : t∈Ioo (0:ℝ) (1/2)) (hp : 10≤p)
    (c ζ : Fin n→ℝ) (hc : ∑i,(c i)^2≤1/128) (hζ : ∀i,0≤ζ i ∧ ζ i≤1)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (e : M≃M) (he : ∀y,e y=chartT C.frame C.p1 (lift (d:=d) (basis (0:Fin (n+1)))) (t,y))
    (y : M) (v : X) :
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let b := observedColumn (spareCompletion (reduced c ζ)) (Fin.last n) (precisionGain p)
    let L := fun x=>Real.log (obs e (raw k b) x/rdens (prior C) R t x)
    dir L (coeff c ζ p • atom (Fin.last n) v) (e y)=inner ℝ (rawZ k p b y) v := by
  intro R b L
  have hA : 90≤C.A := by have := C.hA; omega
  have hu : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hRadius : 0<1-t^2 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  let : IsProbabilityMeasure (prior C) := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hz : (0:Fin (n+1))≠Fin.last n := fun h=>by
    have h' : 0=n := congrArg Fin.val h
    omega
  have hSp (w : X) : R.adjoint (atom (Fin.last n) w).2=0 := by
    ext i
    change (lift (basis (0:Fin (n+1)))).adjoint (atom (Fin.last n) w).2 i=0
    rw [basis_adjoint]
    change basis (Fin.last n) (0:Fin (n+1))*w i=0
    simp [basis,hz]
  have hSpR (w : X) : readBlock (Fin.last n) (R w)=0 := by
    ext i
    change (lift (basis (0:Fin (n+1))) w) (Fin.last n,i)=0
    rw [lift_apply]
    simp [basis,show n≠0 by omega]
  have hshift (z : M) (w : X) : e (z+atom (Fin.last n) w)=e z+atom (Fin.last n) w := by
    rw [he (z+_),he z]
    exact chart_shift C.frame C.p1 R (Fin.last n) hSp t z w
  obtain ⟨D,hD,_,hS,hI⟩ := actual_initial_momentum_diffeomorphism_three
    (depth:=0) hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hu
  have hE : e=rowEquiv R hR D := by
    apply Equiv.ext
    intro w
    rw [he w]
    unfold chartT
    rw [show (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z))=(fun x z=>D x z)
      from funext (fun x=>funext (fun z=>(hD x z).symm))]
    rfl
  have hEf : ContDiff ℝ 3 e := by
    rw [hE]
    exact replaceRow_smooth_three R (fun x=>⇑(D x)) hS
  have hEi : ContDiff ℝ 3 e.symm := by
    rw [hE]
    exact replaceRow_smooth_three R (fun x=>⇑(D x).symm) hI
  have hPeek (z : M) : peek (Fin.last n) (e z)=peek (Fin.last n) z := by
    rw [hE]
    change readBlock (Fin.last n) (z.2+R (D z.1 (R.adjoint z.2)-R.adjoint z.2))=
      readBlock (Fin.last n) z.2
    rw [map_add,hSpR,add_zero]
  have he₀ (w : X) : (t • R.adjoint) (atom (Fin.last n) w).2=0 := by
    rw [smul_apply,hSp,smul_zero]
  exact VisitGainTimeNormalizedSpare.actual (prior C) hRadius (t • R.adjoint) k hk hkP
    c ζ hc hζ hp e hEf hEi he₀ hPeek hshift y v

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialNativeSpare
