import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPiolaCore
import ColdStartV13.V0808InitialNativePositionGauge
import ColdStartV13.ClockJacobi
import ColdStartV13.GainFieldLipschitz
import ColdStartV13.V0808DirectPhysicalRows
import ColdStartV13.V0808InitialHEBPositionCotangent
import ColdStartV13.V0808InitialNativePositionSplit
import ColdStartV13.V0808InitialPositionSelectedChart
/-! Genuine vertical gauge on old x/root; no fresh density or terminal chart. -/
namespace ColdStartV13.V0808DirectGaugeVertical
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open scoped Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
open ColdStartV13.V0808DirectPiolaCore (lift jac jac_eq_fibre lift_right divergence_lift)
open ColdStartV13.GibbsCurvature (gibbs gibbs_probability)
open ColdStartV13.ForceMixing (meanForce meanForce_eq_gradient_smoothed)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => (X×X)
local notation "Op" => (X→L[ℝ]X)

/-- Derivative in the literal Eulerian vertical direction with its inverse-root correction. -/
theorem actual {W : X→ℝ} (hW : ContDiff ℝ 1 W)
    {K : NNReal} (hK : LipschitzWith K (gradient W))
    (hZ : Integrable (fun y=>Real.exp (-W y)) (volume : Measure X))
    (ψ : S→X) (hψ : ContDiff ℝ 2 ψ) (hPos : ∀ y,0<(jac ψ y).det)
    {t : ℝ} (ht : 0<1-t^2) (x z v : X) :
    let P := gibbs W
    let b := Real.sqrt (1-t^2)
    let w := fun a=>(lift ψ (x,a) (0,v)).2
    fderiv ℝ (gauge P ψ t) (x,z) (0,w z) =
      inner ℝ (ψ (x,z)-z+t • meanForce P W b (x+t • ψ (x,z))) v -
      inner ℝ z (w z-v) + LinearMap.trace ℝ X (fderiv ℝ (fun a=>w a-v) z).toLinearMap := by
  intro P b w
  let : IsProbabilityMeasure P := gibbs_probability hZ
  let S₀ : S := (x,z)
  let v₀ : S := (0,v)
  let a : S := (0,w z)
  let J := jac ψ
  let dψ := fderiv ℝ ψ S₀
  let U := ((J S₀).toLinearMap.equivOfDetNeZero (hPos S₀).ne').toContinuousLinearEquiv
  let e : Opˣ := ⟨U,U.symm,by apply ContinuousLinearMap.ext; intro u; exact U.apply_symm_apply u,
    by apply ContinuousLinearMap.ext; intro u; exact U.symm_apply_apply u⟩
  have he : (↑e : Op)=J S₀ := rfl
  have hInv : Ring.inverse (J S₀)=(U.symm : Op) := by rw [←he,Ring.inverse_unit]; rfl
  have hψ' : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hDa : dψ a=v := by
    have ha : a=lift ψ S₀ v₀ := Prod.ext rfl rfl
    rw [ha]
    exact lift_right ψ S₀ v₀ (hPos S₀).ne'
  have hJ : Differentiable ℝ J :=
    ((hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one).clm_comp
      (differentiable_const (c:=inr ℝ X X))
  have hb : 0<b := Real.sqrt_pos.mpr ht
  let F := smoothedPotential P b
  let F₀ := smoothedPotential P 1
  let y := x+t • ψ S₀
  let lg := fun q : S=>Real.log (J q).det
  have hF := (smoothedPotential_contDiff P hb).differentiable (by norm_num)
  have hF₀ := (smoothedPotential_contDiff P zero_lt_one).differentiable (by norm_num)
  have hlg : DifferentiableAt ℝ lg S₀ := by
    change DifferentiableAt ℝ (Real.log ∘ (fun A : Op=>A.det) ∘ J) S₀
    exact (Real.differentiableAt_log (hPos S₀).ne').comp S₀
      ((ColdStartV13.ClockJacobi.det_differentiable (E:=X) (J S₀)).comp S₀ (hJ S₀))
  have hga : gauge P ψ t=fun q : S=>(1/2:ℝ)*(‖ψ q‖^2-‖q.2‖^2)+
      F (q.1+t • ψ q)-F₀ q.1-lg q := by
    funext q
    unfold V0808InitialNativePositionGauge.gauge
    simp only [←jac_eq_fibre ψ hψ' q,abs_of_pos (hPos q)]
    rfl
  have hdψ : HasFDerivAt ψ dψ S₀ := (hψ' S₀).hasFDerivAt
  have hx : HasFDerivAt (fun q : S=>q.1) (fst ℝ X X) S₀ := (fst ℝ X X).hasFDerivAt
  have hz : HasFDerivAt (fun q : S=>q.2) (snd ℝ X X) S₀ := (snd ℝ X X).hasFDerivAt
  have hc : HasFDerivAt (fun q : S=>q.1+t • ψ q) (fst ℝ X X+t • dψ) S₀ :=
    hx.add (hdψ.const_smul t)
  have hU := ((((hdψ.norm_sq.sub hz.norm_sq).const_smul (1/2:ℝ)).add
      ((hF y).hasFDerivAt.comp S₀ hc)).sub ((hF₀ x).hasFDerivAt.comp S₀ hx)).sub hlg.hasFDerivAt
  have hh := DFunLike.congr_fun hU.fderiv a
  change fderiv ℝ (fun q : S=>(1/2:ℝ)*(‖ψ q‖^2-‖q.2‖^2)+F (q.1+t • ψ q)-F₀ q.1-lg q) S₀ a=_ at hh
  rw [←hga] at hh
  change fderiv ℝ (gauge P ψ t) S₀ a =
    (1/2:ℝ)*((2:ℕ) • inner ℝ (ψ S₀) (dψ a)-(2:ℕ) • inner ℝ z (w z))+
      fderiv ℝ F y (0+t • dψ a)-fderiv ℝ F₀ x 0-fderiv ℝ lg S₀ a at hh
  simp only [two_smul] at hh
  rw [hDa,zero_add,map_zero,sub_zero,map_smul,smul_eq_mul] at hh
  have hlog := ColdStartV13.ClockJacobi.logDet_fderiv_apply (hJ S₀).hasFDerivAt U
    (show J S₀=(U : Op) from rfl) (hPos S₀) a
  change fderiv ℝ lg S₀ a=LinearMap.trace ℝ X
    (((U.symm : Op).comp (fderiv ℝ J S₀ a)).toLinearMap) at hlog
  rw [←hInv] at hlog
  have hdiv : fderiv ℝ w z=-(Ring.inverse (J S₀)).comp (fderiv ℝ J S₀ a) :=
    divergence_lift ψ hψ (fun q=>(hPos q).ne') S₀ v₀
  have htr : LinearMap.trace ℝ X (fderiv ℝ w z).toLinearMap=-(fderiv ℝ lg S₀ a) := by
    rw [hdiv,hlog]
    exact (LinearMap.trace ℝ X).map_neg _
  have hNew : fderiv ℝ F y v=inner ℝ (meanForce P W b y) v := by
    rw [meanForce_eq_gradient_smoothed hW hK hZ hb y]
    exact inner_gradient_left.symm
  have hminus : fderiv ℝ (fun a=>w a-v) z=fderiv ℝ w z := by
    exact fderiv_sub_const (f:=w) (x:=z) v
  change fderiv ℝ (gauge P ψ t) S₀ a=inner ℝ (ψ S₀-z+t • meanForce P W b y) v-
    inner ℝ z (w z-v)+LinearMap.trace ℝ X (fderiv ℝ (fun a=>w a-v) z).toLinearMap
  rw [hh,hminus,htr,hNew,inner_add_left,inner_sub_left,real_inner_smul_left,inner_sub_right]
  ring
end
end ColdStartV13.V0808DirectGaugeVertical
#assert_standard_axioms ColdStartV13.V0808DirectGaugeVertical.actual
#print axioms ColdStartV13.V0808DirectGaugeVertical.actual

/-! The *true* inverse root column of the original matrix. -/
namespace ColdStartV13.V0808DirectVerticalTape
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.V0808DirectPiolaCore (jac jac_eq_fibre lift)
open ColdStartV13.V0808DirectPiolaMatrix (inverse_effect split tape)
open ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Y" => X×X
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hd : Differentiable ℝ (fun q : Y=>D q.1 q.2))
    (hi : Differentiable ℝ (fun q : Y=>(D q.1).symm q.2)) (hB : ∀x z,D x z=B C.frame t x z)
    (x z : X) (i : Fin d) :
    tape (VisitCoefficientConcreteInitial.matrix C t) (true,i) x z=
      (lift (fun a : Y=>D a.1 a.2) (x,z) (0,basisDir i)).2-basisDir i := by
  let ψ := fun y : Y=>D y.1 y.2
  have hA : 90≤C.A := by have := C.hA; omega
  let P := includeBlock true ∘ VisitInitialPhysicalMarks.read C.frame t false
  obtain ⟨e,he,hde,hdi⟩ := (scheduled_initial_physical_score hA C.k16 rfl C.cut C.hk
    C.hU C.hsc C.hlip C.x₀ C.hmode ht 0).1
  change ∀w,e w=w+P w at he
  have hP : Differentiable ℝ P := by
    have hh : P=⇑e-id := by funext w;change P w=e w-w;rw [he];abel
    rw [hh];exact (hde.differentiable (by simp)).sub differentiable_id
  have hchart (y : Y) : e (twoBlock y)=twoBlock (y.1,ψ y) := by
    rw [he]
    have hh : VisitInitialPhysicalMarks.read C.frame t false (twoBlock y)=ψ y-y.2 := by
      simp only [VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,ψ,hB,B]
    change twoBlock y+includeBlock true (VisitInitialPhysicalMarks.read C.frame t false (twoBlock y))=_
    rw [hh,map_sub]
    change includeBlock false y.1+includeBlock true y.2+(_-_) = includeBlock false y.1+includeBlock true (ψ y)
    abel
  have hj (y : Y) : (jac ψ y).det≠0 := by
    rw [jac_eq_fibre ψ hd y]
    have hι : Differentiable ℝ (fun a : X=>(y.1,a)) :=
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(y.1,a))).differentiable_one
    exact (VisitChartContinuity.det_inverse (C:=D y.1) (hd.comp hι) (hi.comp hι) y.2).1
  have hraw := inverse_effect P hP e he (hde.differentiable (by simp)) (hdi.differentiable (by simp))
    ψ hd hj hchart (x,z) (basisDir (true,i))
  have hφ : (VisitCoefficientConcreteInitial.matrix C t (twoBlock (x,z))).adjoint (basisDir (true,i))=
        E₀ (fderiv ℝ P) (twoBlock (x,z)) (basisDir (true,i)) := by
    simp [VisitCoefficientConcreteInitial.matrix,physicalN,C_one,P]
  have hv : split (basisDir (true,i))=(0,basisDir i) := by
    simp [split,projectBlock_basis]
  simp only [hv] at hraw
  change projectBlock true ((VisitCoefficientConcreteInitial.matrix C t (twoBlock (x,z))).adjoint (basisDir (true,i)))=_
  rw [hφ,hraw,map_sub,twoBlock_snd,projectBlock_basis]
  simp [ψ]
end
end ColdStartV13.V0808DirectVerticalTape
#assert_standard_axioms ColdStartV13.V0808DirectVerticalTape.actual
#print axioms ColdStartV13.V0808DirectVerticalTape.actual

/-! Genuine physical h_Z as the inverse-root gauge derivative, specialized
to the true coordinate bank. No unfitted chart, assumed envelope, or detached
conditional law. -/
namespace ColdStartV13.V0808DirectVerticalQuote
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.ForceMixing (meanForce)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B Fout)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.ImplicitRowBlockLift (includeBlock)
open ColdStartV13.VisitCoefficientBlockExtraction (initialP)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
open ColdStartV13.V0808DirectPiolaCore (jac jac_eq_fibre lift)
open ColdStartV13.V0808DirectPiolaCompression (gauss compressed)
open ColdStartV13.V0808DirectPhysicalRows (gaussian tape lag)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => X×X

theorem lift_eq (ψ : Y→X) (x z v : X) :
    (lift ψ (x,z) (0,v)).2=Ring.inverse (jac ψ (x,z)) v := by
  change Ring.inverse (jac ψ (x,z)) (v-fderiv ℝ ψ (x,z) (0,0))=_
  rw [show ((0,0):Y)=0 from rfl,map_zero,sub_zero]

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hd : ContDiff ℝ 3 (fun q : Y=>D q.1 q.2))
    (hi : Differentiable ℝ (fun q : Y=>(D q.1).symm q.2)) (hB : ∀x z,D x z=B C.frame t x z)
    (θ : X→X≃ᵐX) (hEq : ∀x z,D x z=θ x z) (hdet : ∀x z,0<(fderiv ℝ (θ x) z).det)
    (x z Z : X) (s : ℝ) (v : X) :
    let W := scaledPotential C.U C.a
    let P := gibbs W
    let ψ := fun a : Y=>D a.1 a.2
    let w := (Ring.inverse (jac ψ (x,z))) v
    fderiv ℝ (gauge P ψ t) (x,z) (0,w)+s*inner ℝ Z (w-v)=inner ℝ (lag C t x s z Z) v := by
  intro W P ψ w
  let F := VisitCoefficientConcreteInitial.matrix C t
  let r := Real.sqrt (1-t^2)
  let Q := meanForce P W r (x+t • D x z)
  have hA : 90≤C.A := by have := C.hA;omega
  have hforce (r : ℝ) : C.frame.force r=meanForce P W r := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame ColdStartV13.ComparisonTableBounds.scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hh
    rcases hh with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hQ : Fout C.frame t x z=Q := by simp only [Fout,hforce,←hB,Q,r]
  have hpos (a : Y) : 0<(jac ψ a).det := by
    rw [jac_eq_fibre ψ (hd.differentiable (by norm_num)) a]
    change 0<(fderiv ℝ (fun w=>D a.1 w) a.2).det
    rw [show (fun w=>D a.1 w)=⇑(θ a.1) from funext (hEq a.1)]
    exact hdet a.1 a.2
  have hρ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hW : ContDiff ℝ 1 W := C.hU.comp (contDiff_id.const_smul (Real.sqrt _))
  have hWL := GainFieldLipschitz.lipschitz_scaled_gradient
    (C.hU.differentiable one_ne_zero) C.hlip (NNReal.mk _ C.pars.1.le)
  have hZ := scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  let M := fderiv ℝ (gauge P ψ t) (x,z)
  let K := Ring.inverse (jac ψ (x,z))
  let L : X→L[ℝ]ℝ := (M.comp (inr ℝ X X)).comp K+s • (innerSL ℝ Z).comp (K-ContinuousLinearMap.id ℝ X)
  let L' := innerSL ℝ (lag C t x s z Z)
  have hL (u : X) : L u=M (0,K u)+s*inner ℝ Z (K u-u) := rfl
  have hcoord (u : X) (i : Fin d) : inner ℝ u (basisDir i)=u i := by
    simp [basisDir,EuclideanSpace.inner_single_right]
  have hcol (i : Fin d) : L (basisDir i)=L' (basisDir i) := by
    let u := basisDir i
    let k := (true,i)
    let Wv := fun a : X=>(lift ψ (x,a) (0,u)).2
    have hWv : Wv z=K u := lift_eq ψ x z u
    let T := fun a : X=>V0808DirectPiolaCompression.tape F k x a
    have htape : T=fun a=>Wv a-u := funext (fun a=>V0808DirectVerticalTape.actual C ht D
      (hd.differentiable (by norm_num)) hi hB x a i)
    have hg := V0808DirectGaugeVertical.actual hW hWL hZ ψ (hd.of_le (by norm_num)) hpos hρ x z u
    change M (0,Wv z)=inner ℝ (ψ (x,z)-z+t • Q) u-inner ℝ z (Wv z-u)+
      LinearMap.trace ℝ X (fderiv ℝ (fun a=>Wv a-u) z).toLinearMap at hg
    have hv := compressed C F ((VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)) k x z
    change gauss F (initialP C.p C.H d) k (twoBlock (x,z)) (includeBlock true z)=
      inner ℝ z (T z)-LinearMap.trace ℝ X (fderiv ℝ T z).toLinearMap at hv
    have hbare : mark C.frame t x z .array=ψ (x,z)-z+t • Q := by
      change B C.frame t x z-z+t • Fout C.frame t x z=_
      rw [hQ,←hB]
    rw [hL]
    change M (0,K u)+s*inner ℝ Z (K u-u)=inner ℝ (lag C t x s z Z) (basisDir i)
    rw [hcoord,←hWv,hg]
    change _=(mark C.frame t x z .array) i-gauss F (initialP C.p C.H d) k (twoBlock (x,z))
      (includeBlock true z)+s*inner ℝ Z (T z)
    rw [hbare,hv,htape]
    rw [hcoord (ψ (x,z)-z+t • Q) i]
    ring
  have hex : ∑i : Fin d,v i • basisDir i=v := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,basisDir] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  change M (0,K v)+s*inner ℝ Z (K v-v)=L' v
  rw [←hL v,←hex,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _=>by rw [map_smul,map_smul,hcol])
end
end ColdStartV13.V0808DirectVerticalQuote
#assert_standard_axioms ColdStartV13.V0808DirectVerticalQuote.actual
#print axioms ColdStartV13.V0808DirectVerticalQuote.actual

/-! Actual differential of the inverse fitted root map in the Eulerian
root direction. The source old score is tested in its true root coordinate;
neither the positional derivative nor a spare Gaussian is substituted. -/
namespace ColdStartV13.V0808DirectRootCotangent
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitFullArrayChart (replaceRow rowEquiv)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
private theorem replace_right (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (G : X×X→X) (hG : Differentiable ℝ G) (y : S) (v : X) :
    fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y (0,R v)=
      (0,R (fderiv ℝ G (y.1,R.adjoint y.2) (0,v))) := by
  let Q : S→L[ℝ](X×X) := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let Z := fderiv ℝ G (Q y)
  have h := (((fst ℝ X A).hasFDerivAt).prodMk ((snd ℝ X A).hasFDerivAt.add
    (R.hasFDerivAt.comp y (((hG (Q y)).hasFDerivAt.comp y Q.hasFDerivAt).sub
      (R.adjoint.comp (snd ℝ X A)).hasFDerivAt)))).fderiv
  change fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y =
    (fst ℝ X A).prod (snd ℝ X A+R.comp (Z.comp Q-R.adjoint.comp (snd ℝ X A))) at h
  have hRv : R.adjoint (R v)=v := DFunLike.congr_fun hR v
  rw [h]
  change (0,R v+R (Z (0,R.adjoint (R v))-R.adjoint (R v)))=(0,R (Z (0,v)))
  rw [hRv,map_sub]
  exact Prod.ext rfl (by abel)

theorem inverse (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (E : S≃S) (he : ∀ y,E y=replaceRow R (fun x z=>D x z) y) (y : S) (v : X) :
    let w := fderiv ℝ (fun z : X×X=>(D z.1).symm z.2) (y.1,R.adjoint (E y).2) (0,v)
    fderiv ℝ E.symm (E y) (0,R v)=(0,R w) := by
  intro w
  let g := fun z : X×X=>(D z.1).symm z.2
  have hEq : E=rowEquiv R hR D := Equiv.ext he
  have hInv : ⇑E.symm=replaceRow R (fun x z=>g (x,z)) := by rw [hEq]; rfl
  have hPos : (E y).1=y.1 := by simp only [he y,replaceRow]
  rw [hInv,replace_right R hR g hI,hPos]

theorem actual (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (E : S≃S) (he : ∀ y,E y=replaceRow R (fun x z=>D x z) y)
    (heI : Differentiable ℝ E.symm)
    (L L₀ J : S→ℝ) (hL₀ : Differentiable ℝ L₀) (hJ : Differentiable ℝ J)
    (hPull : L ∘ E=fun y=>L₀ y+J y) (y : S) (v Z : X) (s : ℝ)
    (hRaw : ∀w,fderiv ℝ L₀ y (0,R w)=s*inner ℝ Z w) :
    let w := fderiv ℝ (fun z : X×X=>(D z.1).symm z.2) (y.1,R.adjoint (E y).2) (0,v)
    fderiv ℝ L (E y) (0,R v) =
       s*inner ℝ Z v+(fderiv ℝ J y (0,R w)+s*inner ℝ Z (w-v)) := by
  intro w
  let F := fun z : S=>L₀ z+J z
  have hCompose : L=F ∘ E.symm := by
    funext z
    have h := congrFun hPull (E.symm z)
    change L (E (E.symm z))=F (E.symm z) at h
    rwa [E.apply_symm_apply] at h
  have hF : HasFDerivAt F (fderiv ℝ L₀ y+fderiv ℝ J y) (E.symm (E y)) := by
    rw [E.symm_apply_apply]; exact (hL₀ y).hasFDerivAt.add (hJ y).hasFDerivAt
  have hJet := (hF.comp (E y) (heI (E y)).hasFDerivAt).fderiv
  have hDir : fderiv ℝ E.symm (E y) (0,R v)=(0,R w) := inverse R hR D hI E he y v
  rw [hCompose,hJet]
  change fderiv ℝ L₀ y (fderiv ℝ E.symm (E y) (0,R v))+
    fderiv ℝ J y (fderiv ℝ E.symm (E y) (0,R v))=_
  rw [hDir,hRaw,inner_sub_right]
  ring

end
end ColdStartV13.V0808DirectRootCotangent
#assert_standard_axioms ColdStartV13.V0808DirectRootCotangent.inverse
#assert_standard_axioms ColdStartV13.V0808DirectRootCotangent.actual
#print axioms ColdStartV13.V0808DirectRootCotangent.inverse
#print axioms ColdStartV13.V0808DirectRootCotangent.actual

/-! For every point of the genuine selected chart, identify the distinguished
Eulerian root derivative with the *same* h_Z already priced on the original
positive-length tape. No fit, score-oracle or split hypotheses. -/
namespace ColdStartV13.V0808DirectScheduledRoot
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitNativeTranslatedReference (reference_density)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitFullArrayChart (replaceRow read_replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.V0808DirectPhysicalRows (lag)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    {β : ℝ} (hβ : 0<β) (b : Fin n→ℝ) (j : Fin n) {s : ℝ} (hs : β*b j=s)
    (E : S≃S) :
    let R := lift (d:=d) (basis j)
    let P := gibbs (scaledPotential C.U C.a)
    (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let L := fun y=>Real.log (obs E (raw k b) y/rdens P R t y)
    ∀y v,let z := R.adjoint y.2
         let Z := momentum k β (rawRead b y)
         fderiv ℝ L (E y) (0,R v)=s*inner ℝ Z v+inner ℝ (lag C t y.1 s z Z) v := by
  intro R P he L y v z Z
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  obtain ⟨D,θ,hDθ,_,hB,hdet,hD,hDi,hE,hEC,hEI⟩ := V0808InitialPositionSelectedChart.actual C ht j E he
  have hδ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit j)
  have hRv (v : X) : R.adjoint (R v)=v := DFunLike.congr_fun hR v
  let Q : S→L[ℝ](X×X) := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let G := gauge P (fun w : X×X=>D w.1 w.2) t
  let J := G ∘ Q
  let L₀ := fun y=>Real.log (raw k b y/rdens P R 0 y)
  have hG : ContDiff ℝ 2 G := (V0808InitialNativePositionSplit.actual P hδ k hk hkP hβ b j hs D hD hDi E hEC hEI hE).1
  obtain ⟨hf,hfp⟩ := raw_jets k hk hkP b
  obtain ⟨_,hq,hqp⟩ := reference_density P (show (0:ℝ)<1-0^2 by norm_num) ((0:ℝ) • R.adjoint)
  have hL₀ : Differentiable ℝ L₀ :=
    ((hf.div hq (fun x=>(hqp x).ne')).log (fun x=>(div_pos (hfp x) (hqp x)).ne')).differentiable (by norm_num)
  have hPull : L ∘ E=fun w=>L₀ w+J w := funext (fun w=>
    V0808InitialNativePositionGauge.actual P hδ R hR _ (hD.differentiable (by norm_num))
      E hE (hEC.differentiable (by norm_num)) (hEI.differentiable (by norm_num)) (raw k b) hfp w)
  have hRaw (a : X) : fderiv ℝ L₀ y (0,R a)=s*inner ℝ Z a :=
    V0808InitialNativeVerticalScore.actual P k hk hkP hβ b j hs y a
  have hJ : Differentiable ℝ J := (hG.differentiable (by norm_num)).comp Q.differentiable
  have h := V0808DirectRootCotangent.actual R hR D (hDi.differentiable (by norm_num)) E hE
    (hEI.differentiable (by norm_num)) L L₀ J hL₀ hJ hPull y v Z s hRaw
  have hRead : R.adjoint (E y).2=D y.1 z := by
    rw [hE y];exact read_replaceRow R hR (fun x w=>D x w) y
  dsimp only at h
  rw [hRead] at h
  let w := fderiv ℝ (fun q : X×X=>(D q.1).symm q.2) (y.1,D y.1 z) (0,v)
  let ψ := fun q : X×X=>D q.1 q.2
  let K := Ring.inverse (V0808DirectPiolaCore.jac ψ (y.1,z))
  have hw : w=fderiv ℝ (D y.1).symm (D y.1 z) v := by
    let g := fun q : X×X=>(D q.1).symm q.2
    have hh := (((hDi.differentiable (by norm_num)) (y.1,D y.1 z)).hasFDerivAt.comp
      (D y.1 z) (hasFDerivAt_prodMk_right (𝕜:=ℝ) y.1 (D y.1 z))).fderiv
    change fderiv ℝ (D y.1).symm (D y.1 z)=(fderiv ℝ g (y.1,D y.1 z)).comp (inr ℝ X X) at hh
    exact (DFunLike.congr_fun hh v).symm
  have hd' : Differentiable ℝ (D y.1) := (hD.differentiable (by norm_num)).comp
    ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(y.1,a))).differentiable_one)
  have hi' : Differentiable ℝ (D y.1).symm := (hDi.differentiable (by norm_num)).comp
    ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(y.1,a))).differentiable_one)
  have hi₀ := VisitChartDivergence.pointwise_inverse (D y.1) hd' hi' z
  let Bv := fderiv ℝ (D y.1) z
  let Biv := fderiv ℝ (D y.1).symm (D y.1 z)
  let U : (X→L[ℝ]X)ˣ := ⟨Bv,Biv,hi₀.1,hi₀.2⟩
  have hK : K=Biv := by
    change Ring.inverse (V0808DirectPiolaCore.jac ψ (y.1,z))=Biv
    rw [V0808DirectPiolaCore.jac_eq_fibre ψ (hD.differentiable (by norm_num))]
    exact Ring.inverse_unit U
  have hw' : K v=w := by rw [hK,hw]
  have hJv : fderiv ℝ J y (0,R w)=fderiv ℝ G (y.1,z) (0,w) := by
    have hh := (((hG.differentiable (by norm_num)) (Q y)).hasFDerivAt.comp y Q.hasFDerivAt).fderiv
    change fderiv ℝ J y=(fderiv ℝ G (Q y)).comp Q at hh
    rw [hh]
    change fderiv ℝ G (y.1,z) (0,R.adjoint (R w))=_
    rw [hRv]
  have hh := V0808DirectVerticalQuote.actual C ht D hD (hDi.differentiable (by norm_num)) hB θ hDθ hdet
    y.1 z Z s v
  change fderiv ℝ G (y.1,z) (0,K v)+s*inner ℝ Z (K v-v)=inner ℝ (lag C t y.1 s z Z) v at hh
  rw [hw'] at hh
  change fderiv ℝ L (E y) (0,R v)=s*inner ℝ Z v+
    (fderiv ℝ J y (0,R w)+s*inner ℝ Z (w-v)) at h
  rw [h,hJv,hh]
end
end ColdStartV13.V0808DirectScheduledRoot
#assert_standard_axioms ColdStartV13.V0808DirectScheduledRoot.actual
#print axioms ColdStartV13.V0808DirectScheduledRoot.actual
