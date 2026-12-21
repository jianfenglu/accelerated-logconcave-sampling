import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalMixedSplit
import ColdStartV13.V0808GainNormalizedAngularMarks
import ColdStartV13.V0808GainNativeHighCostSplit
import ColdStartV13.V0808StarCompactGainDerivative

/-! Bind both mixed terms to the native erased-array slice *before*
integration. This is a signed equality, including the precise spare
normalization. The two row potentials/marks are not identified by an
estimate or by choosing an independent chart. -/
namespace ColdStartV13.V0808GainPairedSignedTrace
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace Set
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitNativeArrayAffineScore (offset)
open ColdStartV13.VisitNativeArrayBilinear (B G)
open ColdStartV13.VisitActualAngularMixed (Z correction)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitChartDivergence (push)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitAmbientGainPDE (full raw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitJointPairAdjoint (bil)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap fibreMap_derivative fixed_side)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitGeneralSideFrame (Frame)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance spare_variance_bounds)
open ColdStartV13.V0808GainPhysicalMixedSplit (native_point scalar_left scalar_direction)
open ColdStartV13.V0808GainNormalizedAngularMarks (physical hMatrix wMatrix)
open ColdStartV13.V0808GainNativeHighCostSplit (fixedMultiplier)
open scoped RealInnerProductSpace ContDiff BigOperators
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
local notation "Y" => X×X

/-- Same physical spare factor in the directional and scalar reads.
The factor `c` is a fixed geometric normalization, not a derivative. -/
theorem scaled_trace {K : Type*} [Fintype K] [DecidableEq K]
    (f g : S→GaussianSobolev.V K) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (D : Frame (Fin d) K) (v p lam c : ℝ) (j : Fin n) (a : A) (q : Y)
    (hF : f ∘ fibreMap j a=fun z=> (c*lam⁻¹) • ((D.N z.1).adjoint (momScore (D.lo v p) z)))
    (hG : g ∘ fibreMap j a=D.φ p)
    (hDiff : DifferentiableAt ℝ (fun z=> (D.N z.1).adjoint (momScore (D.lo v p) z)) q) :
    (∑ i : Fin d, B f g (fibreMap j a q) (std i,0) (lam⁻¹ • atom j (std i)))=
      lam⁻¹^2*(c*D.pay v p q) := by
  let F := fun z : Y=>(D.N z.1).adjoint (momScore (D.lo v p) z)
  have hD : DifferentiableAt ℝ (D.φ p) q := by
    rw [←hG]
    exact (hg _).comp q (fibreMap_derivative j a q).differentiableAt
  rw [←V0808GainSignedMixedTrace.identity D v p q hDiff hD,←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalar_direction f g,←fixed_side j a q f g hf hg,hF,hG,scalar_left (D.φ p) (c*lam⁻¹) q _ _ hDiff]
  ring

/-- Exact paired native trace, with the original inverse radius on the
second mark and the original physical radius on the second operator.
The optional factor `C₂` allows a single, fixed contraction rescaling
of the second multiplier; no spatial dependence is moved outside. -/
theorem at_side
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (b t : Fin n→ℝ) (hbt : ∑ i,b i*t i=0)
    (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : ContDiff ℝ 2 E.symm)
    (hX : ∀y,(E y).1=y.1) (L : S→ℝ) (hL : ContDiff ℝ 2 L)
    (β lam C₂ : ℝ) (hlam : lam≠0) (z : S→X) (hz : Differentiable ℝ z)
    (hNormalize : Z k b E=fun y=>β • z y)
    (R Ri : A→L[ℝ]A) (hRad : R.adjoint.comp Ri=ContinuousLinearMap.id ℝ A)
    (j : Fin n) (a : A) (v p : ℝ) (D₁ : Frame (Fin d) (Fin d))
    (D₂ : Frame (Fin d) (Fin n×Fin d)) :
    let H := fun y=>G L y-lift b (Z k b E y)
    let W := correction k b t E
    let U₁ := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (H y))
    let U₂ := Ri ∘ H
    Differentiable ℝ H → Differentiable ℝ W →
    (∀q : Y,momScore (D₁.lo v p) q=lam • z (fibreMap j a q)) →
    (∀q : Y,momScore (D₂.lo v p) q=lam • z (fibreMap j a q)) →
    (∀x : X,D₁.N x=ContinuousLinearMap.id ℝ X) →
    (U₁ ∘ fibreMap j a=D₁.φ p) → (U₂ ∘ fibreMap j a=D₂.φ p) →
    (∀q : Y,R (W (fibreMap j a q))=C₂ • ((D₂.N q.1).adjoint (z (fibreMap j a q)))) →
    (∀q : Y,DifferentiableAt ℝ (fun w : Y=>(D₁.N w.1).adjoint (momScore (D₁.lo v p) w)) q) →
    (∀q : Y,DifferentiableAt ℝ (fun w : Y=>(D₂.N w.1).adjoint (momScore (D₂.lo v p) w)) q) →
    let V := push E (full k b t)
    ∀q : Y, (∑i : Fin d, (bil L V (std i,0) (lam⁻¹ • atom j (std i)) (fibreMap j a q)+
          bil L V (lam⁻¹ • atom j (std i)) (std i,0) (fibreMap j a q))) =
      lam⁻¹^2*(D₁.pay v p q+C₂*D₂.pay v p q) := by
  intro H W U₁ U₂ hh hw hm₁ hm₂ hN₁ hφ₁ hφ₂ hN₂ hD₁ hD₂ V q
  have hU₁ : Differentiable ℝ U₁ :=
    (((lift b).adjoint.differentiable.comp hw).add ((lift t).adjoint.differentiable.comp hh)).const_smul β
  have hU₂ : Differentiable ℝ U₂ := Ri.differentiable.comp hh
  have hx₁ : z ∘ fibreMap j a = fun q=>((1:ℝ)*lam⁻¹) •
      ((D₁.N q.1).adjoint (momScore (D₁.lo v p) q)) := by
    funext q
    simp [Function.comp_apply,hN₁ q.1,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply,hm₁ q,smul_smul,inv_mul_cancel₀ hlam]
  have hx₂ : (R ∘ W) ∘ fibreMap j a = fun q=>(C₂*lam⁻¹) •
      ((D₂.N q.1).adjoint (momScore (D₂.lo v p) q)) := by
    funext q
    change R (W (fibreMap j a q))=_
    rw [hN₂ q,hm₂ q,map_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hlam,mul_one]
  have hf (i : Fin d) :=
    native_point k hk hkP b t hbt E hE hI hX L hL β z hz hNormalize R Ri hRad
      (fibreMap j a q) (std i,0) (lam⁻¹ • atom j (std i)) hh hw
  change ∀i : Fin d, bil L V (std i,0) (lam⁻¹ • atom j (std i)) (fibreMap j a q)+
      bil L V (lam⁻¹ • atom j (std i)) (std i,0) (fibreMap j a q)=
    B z U₁ (fibreMap j a q) (std i,0) (lam⁻¹ • atom j (std i))+
    B (R ∘ W) U₂ (fibreMap j a q) (std i,0) (lam⁻¹ • atom j (std i)) at hf
  simp_rw [hf,Finset.sum_add_distrib]
  rw [scaled_trace z U₁ hz hU₁ D₁ v p lam 1 j a q hx₁ hφ₁ (hD₁ q),
    scaled_trace (R ∘ W) U₂ (R.differentiable.comp hw) hU₂ D₂ v p lam C₂ j a q hx₂ hφ₂ (hD₂ q)]
  rw [one_mul,mul_add]

/-- The exact fields to give to the same-side frame: the two projected
marks are affine in the lower normalized score, and the second
operator is precisely the existing held B2 operator, on the same E.
No moment, window, or selected-price estimate is used here. -/
theorem fields (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (R Ri : A→L[ℝ]A) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀x,(E x).1=x.1) (j : Fin n) (hD : ∀u,D (atom j u).2=0)
    (hS : ∀x,peek j (E x)=peek j x) (hShift : ∀x u,E (x+atom j u)=E x+atom j u)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀x,0<k x)
    (b t : Fin n→ℝ) (p : ℝ) (hp : precisionGain p≠0) (a : A) (q : Y) :
    let β := precisionGain p
    let y := fibreMap j a q
    let y₀ : S := (q.1,a)
    let z := observedMark k p b E y
    let η := physical j β b
    let w := physical j β t
    let B₀ := offset P r D E y₀
    let H := fun y=>G (fun x=>Real.log (obs E (raw k b) x/ref P r D x)) y-lift b (Z k b E y)
    let W := correction k b t E
    (β • ((lift b).adjoint (W y)+(lift t).adjoint (H y)) =
        ((lift η).adjoint.comp (wMatrix E w y₀)+(lift w).adjoint.comp (hMatrix E η y₀)) z+
          (lift w).adjoint B₀) ∧
    Ri (H y)=(Ri.comp (hMatrix E η y₀)) z+Ri B₀ ∧
    R (W y)=fixedMultiplier E R a w q.1 z := by
  intro β y y₀ z η w B₀ H W
  obtain ⟨hH,hW,h₁,h₂⟩ :=
    V0808GainNormalizedAngularMarks.actual P hr D Ri E hE hI hX j hD hS hShift k hk hK b t p hp y
  obtain ⟨hHF,hWF,hBF⟩ :=
    V0808GainNormalizedAngularMarks.held P hr D E hE hI j hD hS hShift η w y₀ q.2
  change hMatrix E η y=hMatrix E η y₀ at hHF
  change wMatrix E w y=wMatrix E w y₀ at hWF
  change offset P r D E y=B₀ at hBF
  change β • ((lift b).adjoint (W y)+(lift t).adjoint (H y)) =
    ((lift η).adjoint.comp (wMatrix E w y)+(lift w).adjoint.comp (hMatrix E η y)) z+
      (lift w).adjoint (offset P r D E y) at h₁
  change Ri (H y)=(Ri.comp (hMatrix E η y)) z+Ri (offset P r D E y) at h₂
  change W y=wMatrix E w y z at hW
  rw [hHF,hWF,hBF] at h₁
  rw [hHF,hBF] at h₂
  refine ⟨h₁,h₂,?_⟩
  rw [hW,hWF]
  rfl

theorem spare_inverse_square {c p : ℝ} (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) :
    (Real.sqrt (spareVariance c p))⁻¹^2 ≤ (10/9:ℝ) := by
  have h := (spare_variance_bounds hc hc' hp).1
  have hP : 0<spareVariance c p := by linarith
  rw [inv_pow,Real.sq_sqrt hP.le,inv_le_iff_one_le_mul₀ hP]
  linarith

open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.V0808UniformGainColumn (uniformRetained uniformDirection)
open ColdStartV13.V0808GainNativeTangents (compactPath normalization db)
open ColdStartV13.VisitCoefficientPhysicalPath (tangent)
open ColdStartV13.VisitFiniteSparePair (Xdir Sdir)
open ColdStartV13.V0808StarCompactGainDerivative (signedRate)

/-- The coefficient bound in the general window is the original
physical spare variance; it is independent of the signed price and is
uniform over the true auxiliary interpolation. -/
theorem compact_spare_scale {p h : ℕ} (hg : 1≤p) (ζ : Reduction p (h+1)) {s v θ : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v) (hθ : θ∈Icc (0:ℝ) 1) :
    let b := compactPath (h:=h) v (uniformRetained ζ s) θ
    let j := Fin.last (physicalCount p h+size p h)
    ((precisionGain v)*b j)⁻¹^2≤(10/9:ℝ) := by
  intro b j
  let ζθ := V0808UniformGainColumn.scaledReduction ζ (⟨θ,hθ⟩ : Icc (0:ℝ) 1)
  let w := VisitCoefficientPhysicalPath.retained p (h+1) ζθ s
  let c := VisitCoefficientPhysicalPath.mass w
  have hb : b=VisitStackAuxiliaryFixedLengthColumn.column ζθ s v :=
    (V0808GainNativeTangents.auxiliary hg ζ hs hv (⟨θ,hθ⟩ : Icc (0:ℝ) 1)).2.1
  have hs₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hs₁ : c≤1/128 := (VisitCoefficientPhysicalPath.retained_mass hg ζθ s).trans (by
    have hh := pow_le_pow_left₀ hs.1 hs.2 2
    norm_num at hh ⊢
    linarith)
  have hR := V0808GainB2IntegratedGeometry.compact_spare (h:=h) hg ζθ rfl hs hv
  change precisionGain v*VisitStackAuxiliaryFixedLengthColumn.column ζθ s v j=
    VisitCoefficientPhysicalPath.full (precisionGain v) w (Fin.last _) at hR
  have he : precisionGain v*b j=Real.sqrt (spareVariance c v) := by
    rw [hb,hR,VisitCoefficientPhysicalPath.full,Fin.lastCases_last]
    unfold spareVariance precisionGain
    rw [Real.sq_sqrt (by positivity : 0≤v/(1+v))]
  rw [he]
  exact spare_inverse_square hs₀ hs₁ hv

/-- Specialize the paired trace to the literal full-tree `signedRate`
used by the differentiation theorem. This is at the same θ, s, p,
chart, and physical lower read, not a generic function standing in
for the derivative. -/
theorem compact {p h : ℕ} (hg : 1≤p) (ζ : Reduction p (h+1)) {s v q θ : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q) (hθ : θ∈Icc (0:ℝ) 1)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (P : Measure X) (r : ℝ) (E : State d (M p h)≃State d (M p h))
    (hE : ContDiff ℝ 2 E) (hI : ContDiff ℝ 2 E.symm) (hX : ∀y,(E y).1=y.1)
    (D : ArraySpace (M p h) d→L[ℝ]X)
    (R Ri : ArraySpace (M p h) d→L[ℝ]ArraySpace (M p h) d) (hRad : R.adjoint.comp Ri=ContinuousLinearMap.id ℝ _)
    (a : ArraySpace (M p h) d) (C₂ : ℝ) (D₁ : Frame (Fin d) (Fin d))
    (D₂ : Frame (Fin d) (Fin (M p h)×Fin d)) :
    let N := physicalCount p h+size p h
    let j := Fin.last N
    let A₀ := uniformRetained ζ s
    let β := precisionGain q
    let b := compactPath (h:=h) q A₀ θ
    let t := db q (tangent β (A₀ θ) (uniformDirection ζ s))
    let lam := β*b j
    let z := observedMark k q b E
    let L := fun y=>Real.log (obs E (raw k b) y/ref P r D y)
    let H := fun y=>G L y-lift b (Z k b E y)
    let W := correction k b t E
    let U₁ := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (H y))
    let U₂ := Ri ∘ H
    ContDiff ℝ 2 L → Differentiable ℝ z → Differentiable ℝ H → Differentiable ℝ W →
    (∀w : Y,momScore (D₁.lo v q) w=lam • z (fibreMap j a w)) →
    (∀w : Y,momScore (D₂.lo v q) w=lam • z (fibreMap j a w)) →
    (∀x : X,D₁.N x=ContinuousLinearMap.id ℝ X) →
    (U₁ ∘ fibreMap j a=D₁.φ q) → (U₂ ∘ fibreMap j a=D₂.φ q) →
    (∀w : Y,R (W (fibreMap j a w))=C₂ • ((D₂.N w.1).adjoint (z (fibreMap j a w)))) →
    (∀w : Y,DifferentiableAt ℝ (fun w' : Y=>(D₁.N w'.1).adjoint (momScore (D₁.lo v q) w')) w) →
    (∀w : Y,DifferentiableAt ℝ (fun w' : Y=>(D₂.N w'.1).adjoint (momScore (D₂.lo v q) w')) w) →
    ∀w : Y,signedRate ζ s q θ E k P r D (fibreMap j a w)=
      lam⁻¹^2*(D₁.pay v q w+C₂*D₂.pay v q w) := by
  intro N j A₀ β b t lam z L H W U₁ U₂ hL hz hh hw hm₁ hm₂ hN₁ hφ₁ hφ₂ hN₂ hD₁ hD₂ w
  have hβ : β≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<q) (by linarith : 0<1+q))).ne'
  have hβp : β*(precisionGain q)⁻¹=1 := by
    change β*β⁻¹=1
    exact mul_inv_cancel₀ hβ
  have hNorm : Z k b E=fun y=>β • z y := by
    funext y
    simp only [Z,Function.comp_apply,z,observedMark,VisitActualPhaseMomentumL2.score,
      VisitActualNativeMomentumEnergy.rawRead,VisitGainNativeSpare.momentum,gradient,map_smul,
      smul_smul,hβp,one_smul]
  have ht : ∑ i,b i*t i=0 :=
    V0808AuxUniformNativeGeometry.perpendicular hg ζ hs hq (⟨θ,hθ⟩ : Icc (0:ℝ) 1)
  let α := normalization (h:=h) q A₀ θ
  have hα : α*b j=β⁻¹ := V0808StarCompactGainInputs.spare_product hg ζ hs hq hθ
  have hαlam : α*lam=1 := by
    change α*(β*b j)=1
    rw [show α*(β*b j)=β*(α*b j) by ring,hα,mul_inv_cancel₀ hβ]
  have hlam : lam≠0 := by intro e;rw [e,mul_zero] at hαlam;norm_num at hαlam
  have hαeq : α=lam⁻¹ := calc
    α=α*(lam*lam⁻¹) := by rw [mul_inv_cancel₀ hlam,mul_one]
    _=(α*lam)*lam⁻¹ := by ring
    _=lam⁻¹ := by rw [hαlam,one_mul]
  have he := at_side k hk hkP b t ht E hE hI hX L hL β lam C₂ hlam z hz hNorm R Ri hRad
    j a v q D₁ D₂ hh hw hm₁ hm₂ hN₁ hφ₁ hφ₂ hN₂ hD₁ hD₂ w
  change (∑i : Fin d,(bil L (push E (full k b t)) (Xdir N i) (α • Sdir N i) (fibreMap j a w)+
    bil L (push E (full k b t)) (α • Sdir N i) (Xdir N i) (fibreMap j a w)))=_
  rw [hαeq]
  have hAtom (i : Fin d) : atom j (std i)=Sdir N i := by
    rw [VisitActualMatrixAdjoint.std_eq]
    rfl
  have hDir (i : Fin d) : (std i,(0 : ArraySpace (M p h) d))=Xdir N i := by
    rw [VisitActualMatrixAdjoint.std_eq]
    rfl
  simpa only [hAtom,hDir] using he

end
end ColdStartV13.V0808GainPairedSignedTrace
#assert_standard_axioms ColdStartV13.V0808GainPairedSignedTrace.scaled_trace
#assert_standard_axioms ColdStartV13.V0808GainPairedSignedTrace.at_side
#assert_standard_axioms ColdStartV13.V0808GainPairedSignedTrace.fields
#assert_standard_axioms ColdStartV13.V0808GainPairedSignedTrace.compact_spare_scale
#assert_standard_axioms ColdStartV13.V0808GainPairedSignedTrace.compact
#print axioms ColdStartV13.V0808GainPairedSignedTrace.compact
