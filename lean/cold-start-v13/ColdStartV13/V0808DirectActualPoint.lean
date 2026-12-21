import ColdStartV13.V0808DirectCurvatureYoung
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialPositionChart
import ColdStartV13.V0808OldPositionFisher
import ColdStartV13.VisitInitialPositionCotangent
import ColdStartV13.VisitLiteralTimeVelocity
import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitInitialLagMarkedEnergy
import ColdStartV13.VisitTranslatedReferenceHessian
import ColdStartV13.V0808DirectLiteralHeatForm
import ColdStartV13.VisitInitialPureCancellation
import ColdStartV13.V0808DirectNativeScheduledSpare
import ColdStartV13.V0808DirectScheduledRoot
import ColdStartV13.V0808DirectPhysicalBorel
import ColdStartV13.VisitReducedPaddedRows

/-! Exact fixed-time velocity test for the mixed upper mark on the
original pushed array, reduced to old physical X and root block. -/
namespace ColdStartV13.V0808MixedDeltaPoint
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialPositionCotangent (meanForce_read)
open ColdStartV13.VisitLiteralTimeVelocity (chartT fitted cardPoly)
open ColdStartV13.VisitInitialScheduledForceSmooth (literal_force actual_force_rows)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureFit
open ColdStartV13.VisitInitialOutputMarkedEnergy (B Fout)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitInitialMarkedReadWeights (initialB_time_derivative rate)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.VisitTranslatedReferenceHessian (center)
open ColdStartV13.V0808OldPositionFisher (prior)
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => State d (n+1)

theorem delta_eq (C : Data d) (t : ℝ) (x z : X) :
    mark C.frame t x z .delta=Fout C.frame t x z-fitted C.frame C.p1 t x z := by
  have h (j : Clock C.p) : rate C.p t j= -(cardPoly C.p C.p1 j).eval (2*t) := by
    have hj : j.val<order (gridN C.p)+1 := by rw [order_gridN C.p C.p1];exact j.isLt
    simp only [rate,dite_eq_left hj,cardPoly]
  change deriv (fun u=>B C.frame u x z) t+Fout C.frame t x z=_
  unfold B
  rw [(initialB_time_derivative C.frame x z t).deriv]
  simp only [h,neg_smul,Finset.sum_neg_distrib,fitted]
  abel

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (E : Y≃Y)
    (he : ∀y,E y=chartT C.frame C.p1 (lift (d:=d) (basis (0:Fin (n+1)))) (t,y))
    (y : Y) :
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let y₀ := E.symm y
    let X₀ := center (t • R.adjoint) y
    (-fitted C.frame C.p1 t y₀.1 (R.adjoint y₀.2)-gradient (logDensity (prior C) (1-t^2)) X₀) =
      mark C.frame t y₀.1 (readBlock 0 y₀.2) .delta := by
  intro R y₀ X₀
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨D,hM,hB,_,_,_,_⟩ := V0808InitialPositionChart.actual C ht
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hz : R.adjoint y₀.2=readBlock (0:Fin (n+1)) y₀.2 := by
    ext j
    rw [show R=(lift (d:=d) (basis (0:Fin (n+1)))) from rfl,basis_adjoint]
    rfl
  have hy : E y₀=y := E.apply_symm_apply y
  have hc : X₀=y₀.1+t • B C.frame t y₀.1 (R.adjoint y₀.2) := by
    change y.1+t • R.adjoint y.2=_
    rw [←hy,he y₀]
    change y₀.1+t • R.adjoint (replaceRow R
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y₀).2=_
    rw [read_replaceRow R hR,←hM,hB]
  let G := scaledPotential C.U C.a
  have hforce (r : ℝ) : C.frame.force r=meanForce (prior C) G r := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame ColdStartV13.ComparisonTableBounds.scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hh
    rcases hh with ⟨_,_,_,_,_,_,_⟩
    rfl
  let a₀ : NNReal := C.a.toNNReal
  have ha : (a₀:ℝ)=C.a := Real.coe_toNNReal _ C.pars.1.le
  have hGc : ContDiff ℝ 1 G := C.hU.comp (contDiff_id.const_smul (Real.sqrt _))
  have hL := GainFieldLipschitz.lipschitz_scaled_gradient (C.hU.differentiable one_ne_zero) C.hlip a₀
  rw [ha] at hL
  have hZ := scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hv : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hGrad : gradient (logDensity (prior C) (1-t^2)) X₀ =
      -Fout C.frame t y₀.1 (R.adjoint y₀.2) := by
    apply (toDual ℝ X).injective
    ext u
    rw [toDual_gradient,map_neg]
    change fderiv ℝ (logDensity (prior C) (1-t^2)) X₀ u =
      -inner ℝ (Fout C.frame t y₀.1 (R.adjoint y₀.2)) u
    have hh := meanForce_read G hGc hL hZ R t hv y u
    change -fderiv ℝ (logDensity (prior C) (1-t^2)) X₀ u=
      inner ℝ (meanForce (prior C) G (Real.sqrt (1-t^2)) X₀) u at hh
    rw [hc] at hh ⊢
    unfold Fout
    rw [hforce]
    linarith only [hh]
  rw [hGrad,hz,delta_eq]
  abel

end
end ColdStartV13.V0808MixedDeltaPoint
#assert_standard_axioms ColdStartV13.V0808MixedDeltaPoint.actual
#print axioms ColdStartV13.V0808MixedDeltaPoint.actual
/-! Literal finite orthonormal-basis contraction for the true heat Hessian
at the fitted reference center. The actual direct term is exactly s K_*
plus the single bilinear remainder that is paid jointly on the native tape. -/
namespace ColdStartV13.V0808DirectBasisHeat
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.HeatFlowVelocity (heatPotential heatPotential_eq_smoothed)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.V0808InitialHEBRootStarTable (V)
open ColdStartV13.VisitInitialPureCancellation (Hvec)
open ColdStartV13.VisitTranslatedReferenceHessian (hess)
open ColdStartV13.FisherHeatPointwise (logDensity)
noncomputable section
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]

theorem split_basis (e : OrthonormalBasis J ℝ E) (H : E→L[ℝ]E)
    (hS : H.IsSymmetric) (z Δ h : E) (t s : ℝ) :
    (∑ i,inner ℝ z (e i)*
      (t*inner ℝ (e i) (H Δ)+s*inner ℝ z (H (e i))+inner ℝ h (H (e i))))-
      s*inner ℝ z (H z)=inner ℝ (H z) (t • Δ+h) := by
  have hColumn (i : J) :
      t*inner ℝ (e i) (H Δ)+s*inner ℝ z (H (e i))+inner ℝ h (H (e i))=
        inner ℝ (e i) (H (t • Δ+s • z+h)) := by
    have hz : inner ℝ z (H (e i)) = inner ℝ (e i) (H z) :=
      (hS z (e i)).symm.trans (real_inner_comm _ _)
    have hh : inner ℝ h (H (e i)) = inner ℝ (e i) (H h) :=
      (hS h (e i)).symm.trans (real_inner_comm _ _)
    simp only [hz,hh,map_add,map_smul,inner_add_right,real_inner_smul_right]
  have hΔ : inner ℝ z (H Δ)=inner ℝ (H z) Δ := (hS z Δ).symm
  have hh : inner ℝ z (H h)=inner ℝ (H z) h := (hS z h).symm
  simp only [hColumn]
  rw [e.sum_inner_mul_inner]
  simp only [map_add,map_smul,inner_add_right,real_inner_smul_right,hΔ,hh]
  ring

variable {d : ℕ}
local notation "X" => Space d

theorem literal (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x Z Δ Hlag : X) (s : ℝ) :
    let P := gibbs (scaledPotential C.U C.a)
    let D := fderiv ℝ (fderiv ℝ (V C t)) x
    (∑ i : Fin d,inner ℝ Z (basisDir i)*
      (t*hess P (1-t^2) x (basisDir i) Δ+
       (s*inner ℝ Z (Hvec P (1-t^2) x (basisDir i))+
           inner ℝ Hlag (Hvec P (1-t^2) x (basisDir i)))))-
      s*D Z Z=D Z (t • Δ+Hlag) := by
  intro P D
  let δ := 1-t^2
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hδ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let H := fderiv ℝ (gradient (heatPotential P δ)) x
  have hi (v w : X) : inner ℝ (H v) w=D v w := V0808DirectLiteralHeatForm.actual C ht x v w
  have hV : ContDiff ℝ 2 (V C t) := smoothedPotential_contDiff P (Real.sqrt_pos.mpr hδ)
  have hS : H.IsSymmetric := by
    intro v w
    change inner ℝ (H v) w=inner ℝ v (H w)
    rw [hi,real_inner_comm (H w) v,hi]
    exact hV.contDiffAt.isSymmSndFDerivAt (by norm_num) v w
  have hVV : heatPotential P δ=V C t := heatPotential_eq_smoothed _ hδ
  have hF : fderiv ℝ (heatPotential P δ)= -(fderiv ℝ (logDensity P δ)) :=
    funext (fun w=>fderiv_neg)
  have hB (v w : X) : hess P δ x v w=D v w := by
    change -fderiv ℝ (fderiv ℝ (logDensity P δ)) x v w=fderiv ℝ (fderiv ℝ (V C t)) x v w
    rw [←hVV,hF]
    simp only [fderiv_neg,neg_apply]
  have hVec (v : X) : Hvec P δ x v=H v := by
    apply ext_inner_right ℝ
    intro w
    change inner ℝ ((toDual ℝ X).symm (-(fderiv ℝ (fderiv ℝ (logDensity P δ)) x v))) w=_
    rw [toDual_symm_apply,neg_apply,hi]
    exact hB v w
  have hE (v w : X) : hess P δ x v w=inner ℝ v (H w) :=
    (hB v w).trans ((hi v w).symm.trans (hS v w))
  have h := split_basis (EuclideanSpace.basisFun (Fin d) ℝ) H hS Z Δ Hlag t s
  change (∑ i : Fin d,inner ℝ Z (basisDir i)*(t*hess P δ x (basisDir i) Δ+
      (s*inner ℝ Z (Hvec P δ x (basisDir i))+inner ℝ Hlag (Hvec P δ x (basisDir i)))))-
    s*D Z Z=D Z (t • Δ+Hlag)
  simp only [hVec,hE]
  have hZZ : inner ℝ Z (H Z)=D Z Z := (real_inner_comm _ _).trans (hi Z Z)
  simpa only [EuclideanSpace.basisFun_apply,basisDir,add_assoc,hZZ,hi] using h
end
end ColdStartV13.V0808DirectBasisHeat
#assert_standard_axioms ColdStartV13.V0808DirectBasisHeat.split_basis
#assert_standard_axioms ColdStartV13.V0808DirectBasisHeat.literal
#print axioms ColdStartV13.V0808DirectBasisHeat.literal
/-! The original, actual pointwise direct contribution (purePart minus extra),
with the native quadratic already removed, equals the physical Hessian
remainder priced on the old tape. No equality-of-read or price hypotheses. -/
namespace ColdStartV13.V0808DirectActualPoint
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint observedColumn scaledSpare precisionGain)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitInitialReferencePDE (rdens initVel)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitFullArrayChart (replaceRow read_replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitTranslatedReferenceHessian (center hess)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_initial paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitJointPairAdjoint (purePart)
open ColdStartV13.VisitRelativePairAdjoint (extra)
open ColdStartV13.VisitInitialPureCancellation (I Hvec)
open ColdStartV13.VisitLiteralTimeVelocity (fitted)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808DirectCurvatureYoung (pair)
open ColdStartV13.V0808DirectPhysicalBorel (perturbation)
open ColdStartV13.V0808DirectPhysicalRows (lag)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
theorem actual (C : Data d) {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (H nw : ℕ) (g₁ g₂ : ℝ) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    let c := paddedCoeff C.p H nw g₁ g₂
    let ζ := fun i : Fin n=>if i.val=0 then (1:ℝ) else 0
    let η := reduced c ζ
    let β := precisionGain p
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
    let s := sampleLength (1/16) g₁ g₂
    let R := root (d:=d) (n:=n)
    let P := prior C
    let ρ := 1-t^2
    ∀ (E : State d (n+1)≃State d (n+1)) (_ : ∀y,E y=slice C t y) (y : State d (n+1)),
      let L := fun z=>Real.log (obs E (raw k b) z/rdens P R t z)
      let δ := fun w : State d (n+1)=> -fitted C.frame C.p1 t (E.symm w).1 (R.adjoint (E.symm w).2)
            -gradient (logDensity P ρ) (center (t • R.adjoint) w)
      let Z := momentum k β (rawRead b y)
      let z := readBlock (0:Fin (n+1)) y.2
      let q := (t,((s,y.1),(z,Z)))
      let vel := fun w=>I R (δ w)
      let referenceVel := initVel (logDensity P ρ) R t
      let Q := fun i : Fin d=>((basisDir i,0):State d (n+1))
      let S := fun i : Fin d=>α • atom (Fin.last n) (basisDir i)
      (∑i : Fin d, (purePart L (rdens P R t) vel (Q i) 0 (S i) 0 (E y)
        -extra L referenceVel (Q i) (S i) (E y)))-
        s*pair C t (y.1,(z,Z)) Z=pair C t (y.1,(z,Z)) (perturbation C q) := by
  intro n c ζ η β b α s R P ρ E he y L δ Z z q vel referenceVel Q S
  let : IsProbabilityMeasure P := (V0808OldPositionFisher.reference C).1
  have hn : 0<n := by simp [n,paddedRows]
  have hs : β*b 0=s := by
    let i : Fin n := ⟨0,hn⟩
    have h0 : (0:Fin (n+1))=i.castSucc := Fin.ext rfl
    change precisionGain p*observedColumn (spareCompletion (reduced c ζ)) (Fin.last n) (precisionGain p) 0=s
    rw [h0]
    simp only [observedColumn,scaledSpare,Fin.castSucc_ne_last,ite_false,spareCompletion,Fin.snoc_castSucc]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (precisionGain_bounds hp).1.ne',
      reduced,show ζ i=1 from by simp [ζ,i],one_mul]
    exact paddedCoeff_initial C.p H nw g₁ g₂
  have hζ (i : Fin n) : 0≤ζ i ∧ ζ i≤1 := by unfold ζ;split_ifs <;> norm_num
  have hη : ∑i,(η i)^2≤1/128 :=
    (reduced_mass c ζ (fun i=>(hζ i).1) (fun i=>(hζ i).2)).trans (paddedCoeff_mass C.p H nw C.p1 g₁ g₂)
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hread (v : ArraySpace (n+1) d) : R.adjoint v=readBlock (0:Fin (n+1)) v := by
    ext j;change (lift (basis (0:Fin (n+1)))).adjoint v j=_
    rw [basis_adjoint];rfl
  have hsep : (0:Fin (n+1))≠Fin.last n := by
    intro h
    have hh := congrArg Fin.val h
    change 0=n at hh
    omega
  have hS (v : X) : R.adjoint (atom (Fin.last n) v).2=0 := by
    rw [hread];change peek (0:Fin (n+1)) (atom (Fin.last n) v)=0
    rw [peek_atom,ite_eq_right hsep]
  obtain ⟨D,_,_,_,hB,_,_,_,hE,hEC,hEI⟩ := V0808InitialPositionSelectedChart.actual C ht (0:Fin (n+1)) E he
  let x' := center (t • R.adjoint) (E y)
  have hx : x'=y.1+t • B C.frame t y.1 z := by
    change (E y).1+t • R.adjoint (E y).2=_
    rw [hE y]
    change y.1+t • R.adjoint (replaceRow R (fun x w=>D x w) y).2=_
    rw [read_replaceRow R hR,hB,hread]
  have hρ : 0<ρ := by dsimp [ρ];nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hRaw := raw_jets k hk hkP b
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol;infer_instance
  have ho := positive_C2_density_of_chart (vol d (n+1)) E hEC hEI _ hRaw.1 hRaw.2
  have hq := VisitNativeTranslatedReference.reference_density P hρ (t • R.adjoint)
  have hL : (fun w=>Real.log (obs E (raw k b) w)-logRef P (t,w))=L :=
    funext (fun w=>(Real.log_div (ho.2.2 w).ne' (hq.2.2 w).ne').symm)
  have hSp (v : X) : dir L (α • atom (Fin.last n) v) (E y)=inner ℝ Z v := by
    rw [←hL];exact V0808DirectNativeScheduledSpare.actual C hn ht P k hk hkP η hη hp E he y v
  let h := lag C t y.1 s z Z
  have hZ (v : X) : dir L (I R v) (E y)=s*inner ℝ Z v+inner ℝ h v := by
    have hh := V0808DirectScheduledRoot.actual C ht k hk hkP (precisionGain_bounds hp).1 b
      (0:Fin (n+1)) hs E he y v
    change dir L (I R v) (E y)=s*inner ℝ Z v+inner ℝ (lag C t y.1 s (R.adjoint y.2) Z) v at hh
    rwa [hread] at hh
  have hΔ : δ (E y)=V0808DirectPhysicalBorel.Δ C q := by
    have hh := V0808MixedDeltaPoint.actual C ht E he (E y)
    dsimp only [δ,ρ,P,R,root,q,z,V0808DirectPhysicalBorel.Δ]
    simp only [Equiv.symm_apply_apply]
    dsimp only at hh
    simp only [Equiv.symm_apply_apply] at hh
    exact hh
  have hi (i : Fin d) :
      purePart L (rdens P R t) vel (Q i) 0 (S i) 0 (E y)-extra L referenceVel (Q i) (S i) (E y)=
       inner ℝ Z (basisDir i)*(t*hess P ρ x' (basisDir i) (δ (E y))+
       (s*inner ℝ Z (Hvec P ρ x' (basisDir i))+inner ℝ h (Hvec P ρ x' (basisDir i)))) := by
    have hh := VisitInitialPureCancellation.direct P hρ R hR (Fin.last n) hS L (E y) δ α (basisDir i)
    change _=dir L (α • atom (Fin.last n) (basisDir i)) (E y)*(t*hess P ρ x' (basisDir i) (δ (E y))+
      dir L (I R (Hvec P ρ x' (basisDir i))) (E y)) at hh
    rwa [hSp,hZ] at hh
  simp only [hi]
  unfold pair
  rw [←hx,hΔ]
  exact V0808DirectBasisHeat.literal C ht x' Z (V0808DirectPhysicalBorel.Δ C q) h s
end
end ColdStartV13.V0808DirectActualPoint
#assert_standard_axioms ColdStartV13.V0808DirectActualPoint.actual
#print axioms ColdStartV13.V0808DirectActualPoint.actual
