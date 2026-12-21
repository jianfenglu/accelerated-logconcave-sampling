import ColdStartV13.VisitGainTimeInitialMixedRead
import ColdStartV13.VisitGainTimeNormalizedSpareJet
import ColdStartV13.VisitGainTimeInitialDirectTransfer
import ColdStartV13.VisitInitialPairScoreRejoin

/-! Exact spare derivative of the actual original root covector.
The chart does not distort the spare line; the only differentiated
term is the physical Q_beta acting through the native inverse root.
This is an identification, not a quantitative mixed estimate. -/
namespace ColdStartV13.VisitGainTimeInitialNativeMixedJet
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForcePressureGeometry (prior prior_probability)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitInitialPureCancellation (I)
open ColdStartV13.VisitFiniteSparePair (coeff)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead)
open ColdStartV13.VisitInitialRawMarkDerivative (rawZ qJoint raw_smooth)
open ColdStartV13.VisitInitialPairScoreRejoin (root_spare_geometry)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches)
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitInitialEntropyScoreSplit
open ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitTestedScorePrice (reference_ratio)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitGainTimeNativeRootCovector (retainedCovector)
open scoped RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

theorem actual (C : Data d) (g₁ g₂ : ℝ) {p t : ℝ} (hp : 10≤p)
    (ht : t∈Ioo (0:ℝ) (1/2))
    (ζ : Fin (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length→ℝ)
    (hζ : ∀ i,0≤ζ i ∧ ζ i≤1) (hζ₀ : ζ ⟨0,by simp [paddedRows]⟩=1)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let c := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
    let b := observedColumn (spareCompletion (reduced c ζ)) (Fin.last n) (precisionGain p)
    let α := coeff c ζ p
    let s := sampleLength (1/16) g₁ g₂
    ∃ θ : X→X≃ᵐX, Matches C t θ ∧
    ∀ e : M≃M, (∀y,e y=chartT C.frame C.p1 R (t,y)) →
      ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm →
      let L := fun a=>Real.log (obs e (raw k b) a/rdens (prior C) R t a)
      ∀ (y : M) (v w : X),
        let J := liftMap (fun a : X×X=>θ a.1 a.2) (y.1,R.adjoint y.2)
        fderiv ℝ (dir L (I R v)) (e y) (α • atom (Fin.last n) w) =
          s*inner ℝ (qJoint k p (rawRead b y) w) (J (0,v)).2 := by
  intro n M R c b α s
  obtain ⟨θ,hθ,hRow⟩ := VisitGainTimeOriginalRootScore.actual (h:=h) C g₁ g₂ hp ht ζ hζ₀ k hk hkP
  refine ⟨θ,hθ,?_⟩
  intro e he hE hEi L y v w J
  have hn : 0<n := by simp [n,paddedRows]
  obtain ⟨hS,_,hShift⟩ := root_spare_geometry C.frame C.p1 hn t e he
  let A := atom (Fin.last n) w
  let W := α • A
  have hStep (r : ℝ) : r • W=atom (Fin.last n) ((r*α) • w) :=
    (smul_smul r α A).trans (map_smul (atom (Fin.last n)) (r*α) w).symm
  have heR (r : ℝ) : e (y+r • W)=e y+r • W := by
    rw [hStep r]
    exact hShift y ((r*α) • w)
  have hy₁ (r : ℝ) : (y+r • W).1=y.1 := by
    rw [hStep r]
    change y.1+(0:X)=y.1
    exact add_zero _
  have hy₂ (r : ℝ) : R.adjoint (y+r • W).2=R.adjoint y.2 := by
    rw [hStep r]
    change R.adjoint (y.2+(atom (Fin.last n) ((r*α) • w)).2)=_
    rw [map_add,hS,add_zero]
  let Z := rawZ k p b
  have hZ : DifferentiableAt ℝ Z y := ((raw_smooth k hk hkP p b).differentiable_one y)
  let : IsProbabilityMeasure (prior C) := prior_probability C
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hU := raw_jets k hk hkP b
  have hObs := positive_C2_density_of_chart (vol d (n+1)) e hE hEi (raw k b) hU.1 hU.2
  have htV : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_pos ht.1 (sub_pos.mpr ht.2)]
  have hRef := reference_ratio (prior C) htV (t • R.adjoint)
  have hLog := VisitGainTimeInitialDirectTransfer.log_ident (prior C) R htV e hE hEi k hk hkP b
  have hL : ContDiff ℝ 2 L := by
    change ContDiff ℝ 2 (fun z=>Real.log (obs e (raw k b) z / rdens (prior C) R t z))
    rw [←hLog]
    exact (hObs.2.1.log (fun z=>(hObs.2.2 z).ne')).sub (hRef.smooth.log (fun z=>(hRef.pos z).ne'))
  have hDir : DifferentiableAt ℝ (dir L (I R v)) (e y) := by
    let D := ContinuousLinearMap.apply ℝ ℝ (I R v)
    change DifferentiableAt ℝ (D ∘ fderiv ℝ L) (e y)
    exact D.differentiable.differentiableAt.comp _ ((hL.fderiv_right (m:=1)
      (by norm_num)).differentiable_one _)
  have hLine (r : ℝ) : fderiv ℝ L (e y+r • W) (0,R v)=
      s*inner ℝ (Z (y+r • W)) v +
        retainedCovector C t θ y.1 (R.adjoint y.2) (Z (y+r • W)) s v := by
    rw [←heR r]
    have hr := hRow e he (y+r • W) v
    change fderiv ℝ L (e (y+r • W)) (0,R v)=
      s*inner ℝ (Z (y+r • W)) v +
        retainedCovector C t θ (y+r • W).1 (R.adjoint (y+r • W).2) (Z (y+r • W)) s v at hr
    rwa [hy₁ r,hy₂ r] at hr
  have hMixed := VisitGainTimeInitialMixedRead.derivative_on_spare C t θ L R e y W
    (R.adjoint y.2) v s Z hZ hDir hLine
  have hc : ∑ i,(c i)^2≤1/128 := paddedCoeff_mass C.p (h+1) (Wn C.p h) C.p1 g₁ g₂
  have hJet := VisitGainTimeNormalizedSpareJet.actual k hk hkP c ζ hc hζ hp y w
  change fderiv ℝ Z y W=qJoint k p (rawRead b y) w at hJet
  rw [hJet] at hMixed
  exact hMixed

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialNativeMixedJet
