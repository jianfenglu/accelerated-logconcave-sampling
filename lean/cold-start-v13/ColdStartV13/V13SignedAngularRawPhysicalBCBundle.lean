import ColdStartV13.V13SignedAngularRawForcePrefixBundle

section
-- Module fragment literal_coefficient
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularTapeRead ColdStartV13.SignedAngularTwoLeg
namespace ColdStartV13.SignedAngularLiteralCoefficient
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

omit [DecidableEq ι] in
theorem change_tangent_scale (r c:ℝ) (B J M V D:P):
    paddedCoefficient r B J M (c • V) D=c • paddedCoefficient r B J M V D:=by
  have hl(U W:P):(c • U)*W=c • (U*W):=by
    apply Prod.ext <;> ext1 u <;> apply ContinuousLinearMap.smul_comp
  have hr(U W:P):U*(c • W)=c • (U*W):=by
    apply Prod.ext <;> ext1 u <;> apply ContinuousLinearMap.comp_smul
  have hsub(U W:P):c • U-c • W=c • (U-W):=by
    apply Prod.ext
    · ext1 u
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change c*(U.1 u v i)-c*(W.1 u v i)=c*(U.1 u v i-W.1 u v i)
      ring
    · ext1 u
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change c*(U.2 u v i)-c*(W.2 u v i)=c*(U.2 u v i-W.2 u v i)
      ring
  have hadd(U W:P):c • U+c • W=c • (U+W):=by
    apply Prod.ext
    · ext1 u
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change c*(U.1 u v i)+c*(W.1 u v i)=c*(U.1 u v i+W.1 u v i)
      ring
    · ext1 u
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change c*(U.2 u v i)+c*(W.2 u v i)=c*(U.2 u v i+W.2 u v i)
      ring
  unfold paddedCoefficient
  simp only [map_smul,hl,hr,hsub,hadd]


end
end ColdStartV13.SignedAngularLiteralCoefficient
#print axioms ColdStartV13.SignedAngularLiteralCoefficient.change_tangent_scale
end

section
-- Module fragment actual_column_identity
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainCenterField ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularFlattenMaterial ColdStartV13.SignedAngularScheduleScale
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularOriginalSkew ColdStartV13.SignedAngularPathRegularity
open ColdStartV13.SignedAngularCenterFactor ColdStartV13.SignedAngularPackedBridge
open ColdStartV13.SignedAngularGainGeometryRead ColdStartV13.SignedAngularAdjointPadding
open ColdStartV13.SignedAngularGainAtoms ColdStartV13.SignedAngularFiberContinuity
open ColdStartV13.SignedAngularLiteralCoefficient ColdStartV13.SignedAngularActualForceJoin
open ColdStartV13.SignedAngularContiguousDonors ColdStartV13.SignedAngularPaddedPrefixTransport
open ColdStartV13.SignedAngularOriginalPrefixFactors
open ColdStartV13.SignedAngularLegView ColdStartV13.SignedAngularTwoLeg
open ColdStartV13.SignedAngularAtomTape ColdStartV13.SignedAngularForwardTape
open ColdStartV13.SignedAngularSkewNorm
namespace ColdStartV13.SignedAngularRawColumnIdentity
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "T"=>E×(E×E)
local notation "D"=>V (ι⊕ι)
local notation "X"=>V (Option Bool×ι)
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path
local notation "QPath"=>C(UnitInterval,E)

omit [DecidableEq ι] in
theorem normalized_tape_scale (ψ ρ:ℝ):
    normalizedTangentTape (ι:=ι) ψ ρ=(ρ^2)⁻¹ • normalizedTangentTape ψ 1:=by
  unfold normalizedTangentTape
  rw [←map_smul]
  congr 1
  ext1 u
  change ((-ψ*vertRamp u)/ρ^2) • (gainV:Op)=
    (ρ^2)⁻¹ • (((-ψ*vertRamp u)/1^2) • (gainV:Op))
  rw [one_pow,div_one,smul_smul,div_eq_mul_inv,mul_comm]

def rawCoefficient (r t ψ ρ:ℝ) (Q:ℝ×X→QPath) (v:ℝ×X):P:=
  paddedCoefficient r (rawForce Q v) (Ring.inverse (directTape r t ψ Q v))
    (onLegs (constPath centerGate)) (normalizedTangentTape ψ ρ) (gainTape t ψ v.1)


omit [DecidableEq ι] in
theorem canonical_gain_tape (t ψ z:ℝ):
    gainTape (ι:=ι) t ψ z =
      (constPath (paddedGain 0 (2*signedAngle ψ z):Op),constPath (paddedGain (2*t) 0:Op)):=by
  apply Prod.ext
  · ext1 w
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    rw [show (constPath (paddedGain 0 (2*signedAngle ψ z):Op)) w=
      paddedGain 0 (2*signedAngle ψ z) from rfl,gain_scale]
    change (2*signedAngle ψ z)*((gainV:Op) v i)=
      0*((gainH:Op) v i)+(2*signedAngle ψ z)*((gainV:Op) v i)
    rw [zero_mul,zero_add]
  · ext1 w
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    rw [show (constPath (paddedGain (2*t) 0:Op)) w=paddedGain (2*t) 0 from rfl,gain_scale]
    change (2*t)*((gainH:Op) v i)=(2*t)*((gainH:Op) v i)+0*((gainV:Op) v i)
    rw [zero_mul,add_zero]

omit [DecidableEq ι] in
theorem scaled_padded_coefficient (r ψ ρ:ℝ) (hρ:ρ≠0) (B J M V:P):
    ρ^2 • paddedCoefficient r B J M (normalizedTangentTape (ι:=ι) ψ ρ) V=
      paddedCoefficient r B J M (normalizedTangentTape ψ 1) V:=by
  rw [normalized_tape_scale (ι:=ι) ψ ρ,change_tangent_scale,smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ hρ),one_smul]

omit [DecidableEq ι] in
theorem padded_congr (r:ℝ) {B J M V g B' J' M' V' g':P}
    (hB:B=B') (hJ:J=J') (hM:M=M') (hV:V=V') (hg:g=g') :
    paddedCoefficient r B J M V g=paddedCoefficient r B' J' M' V' g':=by
  cases hB
  cases hJ
  cases hM
  cases hV
  cases hg
  rfl

omit [DecidableEq ι] in
theorem raw_coefficient_center_only (r t ψ ρ:ℝ) (Q:ℝ×X→QPath) (p:ℝ×X)
    (hQ:DifferentiableAt ℝ Q p) (b:Bool) (u:UnitInterval) (w:X)
    (k:Bool) (i:ι) :
    (readLegOp b u (rawCoefficient r t ψ ρ Q p)) w (some k,i)=0:=by
  obtain ⟨B,Bp,_,hBp,hBraw⟩ := contiguous_force Q p hQ
  have hCenter(s:UnitInterval)(z:X):(Bp s) z (some k,i)=0:=by
    rw [hBp,ContinuousLinearMap.comp_apply,includeBlock_apply,ite_eq_right (Option.some_ne_none k)]
  unfold rawCoefficient paddedCoefficient
  rw [hBraw]
  cases b
  · exact hCenter (firstLeg u) _
  · exact hCenter (secondLeg u) _

set_option maxRecDepth 2500 in
set_option maxHeartbeats 720000 in
/-- At every admissible canonical signed prefix the normalized
expression coefficient is literally the original manuscript BC
operator, after repacking the same Gaussian columns and freezing ρ.
No angular derivative, jet estimate or regularity of a reselected
solution is used as a premise. -/
theorem raw_columns {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (z ρ:ℝ) (hρ:ρ≠0) (hz:t^2+(signedAngle ψ z)^2<1)
    (Y Q:ℝ×X→QPath)
    (hY:∀q:X,Y (z,q)=affine r t (signedAngle ψ z) q+orderedOp r t (signedAngle ψ z) (Q (z,q)))
    (hQ:∀q:X,∀u,Q (z,q) u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ z) u) (Y (z,q) u))
    (hSmooth:ContDiff ℝ 2 (fun q:X=>Q (z,q)))
    (hJoint:∀w:X,ContDiffAt ℝ 1 Q (z,w))
    (x:E) (p:D) (b:Bool) (u:UnitInterval):
    let v:=(z,packL (x,split ι p))
    manuscriptColumn U a r t ψ (fun q:ℝ×T=>Q (q.1,packL q.2)) z x (prefixPoint b u:ℝ) p=
      ρ^2 • ((projectBlock (none:Option Bool)).comp
        ((readLegOp b u (rawCoefficient r t ψ ρ Q v)).comp originalNoisePad)):=by
  intro v
  let θ:=signedAngle ψ z
  let q₀:=fun q:T=>Q (z,packL q)
  let y₀:=fun q:T=>Y (z,packL q)
  let N:D→L[ℝ]X:=originalNoisePad
  let e:E→L[ℝ]X:=includeBlock none
  let R:X→L[ℝ]E:=projectBlock none
  let V:=normalizedTangentPath (ι:=ι) ψ 1
  let g(u:UnitInterval):Gain:=(orderedGain t θ false u,orderedGain t θ true u)
  let O(u:UnitInterval)(w:E×E):=observe r t θ q₀ u (x,w)
  let J(u:UnitInterval):D→L[ℝ]D:=(flatten ι).comp ((fderiv ℝ (O u) (split ι p)).inverse.comp (unflatten ι))
  let H(u:UnitInterval):E→L[ℝ]E:=fderiv ℝ (posteriorForce (scaledPotential U a) (r*radius (g u)))
    (liftedCenter r (g u) (r • x,O u (split ι p)))
  let h(u:UnitInterval):E→L[ℝ]D:=(flatten ι).comp (gainBank (tangent ψ u))
  let d(d:Gain):E→L[ℝ]D:=(flatten ι).comp (gainBank d)
  have hQc:ContDiff ℝ 2 (fun q:X=>Q (z,q)):=hSmooth
  have hQv:ContDiffAt ℝ 1 Q v:=hJoint v.2
  have hFactors(w:UnitInterval):=
    prefix_factors hk ha hr hr1 hz hU hsc hLip m hmode (fun q=>Y (z,q)) (fun q=>Q (z,q)) hQc
      (fun q=>hY (packL q)) (fun q=>hQ (packL q)) x p w
  obtain ⟨A,hA,hAread⟩:=contiguous_inverse r t ψ Q v hQv
    (fun w=>(hFactors w).1)
  obtain ⟨B,Bp,hB,hBp,hBraw⟩:=contiguous_force Q v (hQv.differentiableAt one_ne_zero)
  have hRaw:ρ^2 • rawCoefficient r t ψ ρ Q v=
      paddedCoefficient r (onLegs Bp) (onLegs A) (onLegs (constPath (e.comp e.adjoint)))
        (onLegs V) (constPath ((N.comp (d (0,2*θ))).comp e.adjoint),
          constPath ((N.comp (d (2*t,0))).comp e.adjoint)):=by
    have hM:(onLegs (constPath (centerGate:Op)))=onLegs (constPath (e.comp e.adjoint)):=by
      rw [include_adjoint]
      rfl
    have hD:gainTape (ι:=ι) t ψ z=
        (constPath ((N.comp (d (0,2*θ))).comp e.adjoint),constPath ((N.comp (d (2*t,0))).comp e.adjoint)):=by
      rw [include_adjoint]
      change gainTape (ι:=ι) t ψ z=
        (constPath (originalNoisePad.comp (((flatten ι).comp (gainBank (0,2*θ))).comp (projectBlock none))),
         constPath (originalNoisePad.comp (((flatten ι).comp (gainBank (2*t,0))).comp (projectBlock none))))
      rw [←gain_pad_as_original (ι:=ι) (0,2*θ),←gain_pad_as_original (ι:=ι) (2*t,0)]
      exact canonical_gain_tape (ι:=ι) t ψ z
    have hh:rawCoefficient r t ψ ρ Q v=
        paddedCoefficient r (onLegs Bp) (onLegs A) (onLegs (constPath (e.comp e.adjoint)))
          (normalizedTangentTape ψ ρ)
          (constPath ((N.comp (d (0,2*θ))).comp e.adjoint),
            constPath ((N.comp (d (2*t,0))).comp e.adjoint)):=
      padded_congr r hBraw hAread hM rfl hD
    exact (congrArg (fun U:P=>ρ^2 • U) hh).trans (scaled_padded_coefficient r ψ ρ hρ _ _ _ _)
  have hInt(d₀:Gain)(l s:ℝ):IntervalIntegrable
      (fun q:ℝ=>let w:=projIcc 0 1 zero_le_one q;skewBank (J w) (H w) (h w) (d d₀)) volume l s:=by
    have hQorig:ContDiff ℝ 2 q₀:=hQc.comp (packL:T→L[ℝ]X).contDiff
    have HF:FiberC1 (pathK (scaledPotential U a) r t θ ψ q₀ x d₀):=
      path_skew_C1 hk ha hr hr1 hz hU hsc hLip m hmode y₀ q₀ hQorig
        (fun q=>hY (packL q)) (fun q=>hQ (packL q)) x ψ d₀
    let F:UnitInterval×D→(D→L[ℝ]D):=
      fun q=>pathK (scaledPotential U a) r t θ ψ q₀ x d₀ q.1 q.2
    let P₀:ℝ→UnitInterval×D:=fun q=>(projIcc 0 1 zero_le_one q,p)
    have hF:Continuous F:=HF.value
    have hP:Continuous P₀:=
      (continuous_projIcc:Continuous (projIcc (0:ℝ) 1 zero_le_one)).prodMk continuous_const
    change IntervalIntegrable (F ∘ P₀) volume l s
    exact (hF.comp hP).intervalIntegrable l s
  have he:e.adjoint.comp e=ContinuousLinearMap.id ℝ E:=by
    dsimp only [e]
    rw [include_adjoint]
    apply ContinuousLinearMap.ext
    exact project_includeBlock (none:Option Bool)
  have hV(w:UnitInterval):V w=(N.comp (h w)).comp e.adjoint:=by
    rw [show (e.adjoint:X→L[ℝ]E)=R from include_adjoint _]
    have H₀:=unscaled_tangent (ι:=ι) ψ 1 one_ne_zero w
    rw [one_pow] at H₀
    change (1:ℝ) • V w=(N.comp (h w)).comp R at H₀
    exact (one_smul ℝ (V w)).symm.trans H₀
  have hAN(w:UnitInterval):(A w).comp N=N.comp (J w):=by rw [hA];exact (hFactors w).2.1
  have hBH(w:UnitInterval):(B w).comp ((A w).comp e)=r • H w:=by rw [hB,hA];exact (hFactors w).2.2.1
  have hLift:=padded_prefix r N e A Bp V B J H h (d (0,2*θ)) (d (2*t,0)) he original_pad_adjoint
    hAN hBp hBH hV (hInt (0,2*θ) 0 (1/2)) (hInt (2*t,0) (1/2) 1) b u
  have hRead:(readLegOp b u (ρ^2 • (rawCoefficient r t ψ ρ Q v)))=ρ^2 • readLegOp b u ((rawCoefficient r t ψ ρ Q v)):=by cases b <;> rfl
  have hNormalize:
      ρ^2 • (R.comp ((readLegOp b u ((rawCoefficient r t ψ ρ Q v))).comp N))=
        (e.adjoint.comp (readLegOp b u (ρ^2 • (rawCoefficient r t ψ ρ Q v)))).comp N:=by
    rw [hRead,show e.adjoint=R from include_adjoint _,ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_assoc]
  rw [hNormalize,hRaw,hLift]
  -- The physical center factor and B padding identify both remaining
  -- summands with the manuscript expression, before differentiation.
  let s:=prefixPoint b u
  have hBpOrig:(B s).comp (packL:T→L[ℝ]X)=fderiv ℝ (fun q:T=>q₀ q s) (x,split ι p):=by
    rw [hB];exact (hFactors s).2.2.2
  have hCenter:=center_factor hk ha hr hr1 hz hU hsc hLip m hmode y₀ q₀
    (hQc.comp (packL:T→L[ℝ]X).contDiff) (fun q=>hY (packL q)) (fun q=>hQ (packL q)) x s p (h s)
  have hC₁:(B s).comp (((A s).comp e).comp ((h s).adjoint.comp (J s).adjoint))=
      r • ((H s).comp ((h s).adjoint.comp (J s).adjoint)):=by
    rw [←ContinuousLinearMap.comp_assoc,hBH,ContinuousLinearMap.smul_comp]
  have hp:(projIcc (0:ℝ) 1 zero_le_one (prefixPoint b u:ℝ))=s:=projIcc_of_mem _ s.2
  let B₀:T→L[ℝ]E:=fderiv ℝ (fun q:T=>q₀ q s) (x,split ι p)
  let J₀:T→L[ℝ]T:=(fderiv ℝ (lifted r t θ q₀ s) (x,split ι p)).inverse
  have hLead:B₀.comp (J₀.comp ((ContinuousLinearMap.inl ℝ E (E×E)).comp
      ((h s).adjoint.comp (J s).adjoint)))=
      r • ((H s).comp ((h s).adjoint.comp (J s).adjoint)):=hCenter.1
  unfold manuscriptColumn
  dsimp only
  rw [hp]
  have hBN:(B s).comp N=
      (fderiv ℝ (fun q:T=>q₀ q s) (x,split ι p)).comp
        ((ContinuousLinearMap.inr ℝ E (E×E)).comp (unflatten ι)):=by
    rw [show N=(packL:T→L[ℝ]X).comp ((ContinuousLinearMap.inr ℝ E (E×E)).comp (unflatten ι)) from rfl,
      ←ContinuousLinearMap.comp_assoc,hBpOrig]
  have hK(g₀:Gain)(q:ℝ):
      pathK (scaledPotential U a) r t (signedAngle ψ z) ψ (fun w:T=>Q (z,packL w)) x g₀
        (projIcc 0 1 zero_le_one q) p=
      skewBank (J (projIcc 0 1 zero_le_one q)) (H (projIcc 0 1 zero_le_one q))
        (h (projIcc 0 1 zero_le_one q)) (d g₀):=rfl
  simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul]
  (rw [hC₁,hLead,←ContinuousLinearMap.comp_assoc (B s) N,hBN,
    ←ContinuousLinearMap.comp_assoc (B s) N,hBN];
    simp only [ContinuousLinearMap.comp_assoc,hK];
    rfl)
end
end ColdStartV13.SignedAngularRawColumnIdentity
#print axioms ColdStartV13.SignedAngularRawColumnIdentity.canonical_gain_tape
#print axioms ColdStartV13.SignedAngularRawColumnIdentity.scaled_padded_coefficient
#print axioms ColdStartV13.SignedAngularRawColumnIdentity.raw_coefficient_center_only
#print axioms ColdStartV13.SignedAngularRawColumnIdentity.raw_columns
end
