import ColdStartV13.V0808MixedHeldOriginalCondExp
import ColdStartV13.V0808InitialHeldScheduledUpper

/-! Identify the exact ambient canonical high-position mark with the
normalized relative mark on the literal observed face, including its
Borel version. -/
namespace ColdStartV13.V0808MixedHeldCanonicalToFace
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal MeasureTheory ProbabilityTheory Gradient
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_apply)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift literal_face face_meas leftInv)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldSideFactor (swapSpare)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U primal)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => X×X
local notation "Y" => State d n

/-- The common heat-reference field in the original position coordinate. -/
def heatRef (P : Measure X) (r t : ℝ) (R : X→L[ℝ]A) (a : A) (x : X) : ℝ :=
  -Real.log (density P r (x+t • R.adjoint a))

/-- Differentiating in x drops the positive slice normalizer. The resulting
mark is globally Borel without any jointly continuous normalization
assumption on the original singular erased-array law. -/
theorem face_mark_continuous (j : Fin n) (f : Y→ℝ) (hf : ContDiff ℝ 1 f)
    (hP : ∀q,0<f q) (hB : ∀a,0<sideMass j f a)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (t : ℝ) (R : X→L[ℝ]A) :
    Continuous (fun q : A×S=>U (normalized j f q.1) (heatRef P r t R q.1) q.2.1 q.2.2) := by
  let H := fun q : A×S=>Real.log (f (restore j q))+heatRef P r t R q.1 q.2.1
  let D : X→L[ℝ](A×S) := (0 : X→L[ℝ]A).prod (inl ℝ X X)
  have hRest : ContDiff ℝ 1 (restore (d:=d) j) := by
    change ContDiff ℝ 1 (fun q : A×S=>(q.2.1,q.1+rootLift j q.2.2))
    exact contDiff_snd.fst.prodMk
      (contDiff_fst.add ((rootLift j).contDiff.comp contDiff_snd.snd))
  obtain ⟨hC,hPos⟩ := gaussian_density_contDiff_pos P hr
  have hArg : ContDiff ℝ 1 (fun q : A×S=>q.2.1+t • R.adjoint q.1) :=
    contDiff_snd.fst.add ((R.adjoint.contDiff.comp contDiff_fst).const_smul t)
  have hHeat : ContDiff ℝ 1 (fun q : A×S=>heatRef P r t R q.1 q.2.1) :=
    (((hC.of_le (by norm_num)).comp hArg).log (fun _=>(hPos _).ne')).neg
  have hH : ContDiff ℝ 1 H :=
    ((hf.comp hRest).log (fun _=>(hP _).ne')).add hHeat
  have hEq (q : A×S) : U (normalized j f q.1) (heatRef P r t R q.1) q.2.1 q.2.2=
      primal ((fderiv ℝ H q).comp D) := by
    let insert : X→A×S := fun x=>(q.1,(x,q.2.2))
    have hIn : HasFDerivAt insert D q.2.1 :=
      (hasFDerivAt_const q.1 q.2.1).prodMk (hasFDerivAt_prodMk_left (𝕜:=ℝ) q.2.1 q.2.2)
    have hHd : HasFDerivAt H (fderiv ℝ H q) (insert q.2.1) := by
      change HasFDerivAt H (fderiv ℝ H q) q
      exact (hH.differentiable_one q).hasFDerivAt
    have hD₁ : HasFDerivAt (H ∘ insert) ((fderiv ℝ H q).comp D) q.2.1 :=
      HasFDerivAt.comp (f:=insert) (f':=D) (g:=H) (g':=fderiv ℝ H q) q.2.1 hHd hIn
    have hDer : fderiv ℝ (fun x : X=>H (q.1,(x,q.2.2))) q.2.1=(fderiv ℝ H q).comp D :=
      hD₁.fderiv
    have hFun : (fun x : X=>Real.log (normalized j f q.1 (x,q.2.2))+heatRef P r t R q.1 x)=
        fun x : X=>H (q.1,(x,q.2.2))-Real.log (sideMass j f q.1) := by
      funext x
      change Real.log (f (restore j (q.1,(x,q.2.2)))/sideMass j f q.1)+_ = _
      rw [Real.log_div (hP _).ne' (hB _).ne']
      dsimp [H]
      ring
    change primal (fderiv ℝ (fun x : X=>Real.log (normalized j f q.1 (x,q.2.2))+
      heatRef P r t R q.1 x) q.2.1)=_
    rw [hFun,fderiv_sub_const,hDer]
  have hD : Continuous (fun q=> (fderiv ℝ H q).comp D) :=
    (hH.fderiv_right (m:=0) (by norm_num)).continuous.clm_comp continuous_const
  rw [show (fun q : A×S=>U (normalized j f q.1) (heatRef P r t R q.1) q.2.1 q.2.2)=
    (fun q=>primal ((fderiv ℝ H q).comp D)) from funext hEq]
  exact (primal (n:=d)).continuous.comp hD

/-- Convert an Integrable proof of the canonical held high score on the
literal pushed Γ to the exact normalized side mark needed by the CE
receiver. The old position reference is unchanged by deleting the spare
and the remaining standard-spare reference factor is x-constant. -/
theorem transport_native_integrable (P : Measure X) [IsProbabilityMeasure P] {r : ℝ}
    (hr : 0<r) (i j : Fin n) (hij : i≠j) (t : ℝ) {β : ℝ} (hβ : β^2<1)
    (Γ₁ Γ : Measure Y) (rf : NativeFactor j β Γ₁ Γ) :
    let R := lift (d:=d) (basis i)
    let f₁ := rf.unitDensity
    let f := rf.fullDensity
    let κ := fun a : A=>Kernel.sectR (swapSpare (unitSpare j f₁)) a
    let J := heatRef P r t R
    let A₀ := fun (a : A) (x : X)=>Real.log (row j a f₁ x/sideMass j f₁ a)+J a x
    let H := fun y : Y=>gradient
      (fun x=>A₀ (face j y).1 x+ell (κ (face j y).1 x) β (readBlock j y.2)) y.1
    Integrable H Γ →
    Integrable (fun q : A×S=>U (normalized j f q.1) (J q.1) q.2.1 q.2.2)
      (Γ.map (face j)) := by
  intro R f₁ f κ J A₀ H hH
  let Mark : A×S→X := fun q=>U (normalized j f q.1) (J q.1) q.2.1 q.2.2
  have hBorel : Continuous Mark := face_mark_continuous j f
    (rf.fullSmooth.of_le (by norm_num)) rf.fullPos rf.sideMassPos P hr t R
  have hNative := V0808InitialHeldScheduledUpper.native_gradient P hr i j hij t hβ Γ₁ Γ rf
  obtain ⟨_,hPos⟩ := gaussian_density_contDiff_pos P hr
  have hEq : H=ᵐ[Γ] Mark ∘ face j := by
    filter_upwards [hNative] with y hy
    let a := (face j y).1
    let o := readBlock j y.2
    have hFace : face j y=(a,(y.1,o)) := by
      rw [show a=y.2-rootLift j o from congrArg Prod.fst (literal_face j y)]
      exact literal_face j y
    have hZero : R.adjoint (rootLift j o)=0 := by
      ext k
      change (lift (basis i)).adjoint (lift (basis j) o) k=0
      rw [basis_adjoint,lift_apply]
      simp [basis,hij]
    have hKeep : R.adjoint a=R.adjoint y.2 := by
      rw [show a=y.2-rootLift j o from congrArg Prod.fst (literal_face j y),map_sub,hZero,sub_zero]
    have hRest (x : X) : restore j (a,(x,o))=(x,y.2) := by
      have hz : face j (x,y.2)=(a,(x,o)) := by
        rw [show a=y.2-rootLift j o from congrArg Prod.fst (literal_face j y)]
        exact literal_face j (x,y.2)
      rw [←hz]
      exact leftInv j (x,y.2)
    have hy' : H y=gradient (fun x=>Real.log ((f (x,y.2)/sideMass j f a)/
        (density P r (x+t • R.adjoint y.2)*stdDensity o))) y.1 := hy
    have hFun : (fun x : X=>Real.log ((f (x,y.2)/sideMass j f a)/
        (density P r (x+t • R.adjoint y.2)*stdDensity o)))=
        fun x : X=>Real.log (normalized j f a (x,o))+J a x-Real.log (stdDensity o) := by
      funext x
      have hF : 0<f (x,y.2)/sideMass j f a := div_pos (rf.fullPos _) (rf.sideMassPos _)
      have hP : 0<density P r (x+t • R.adjoint y.2) := hPos _
      have hO : 0<stdDensity o := stdDensity_pos _
      rw [Real.log_div hF.ne' (mul_pos hP hO).ne',Real.log_mul hP.ne' hO.ne']
      change _=Real.log (f (restore j (a,(x,o)))/sideMass j f a)+
        (-Real.log (density P r (x+t • R.adjoint a)))-Real.log (stdDensity o)
      rw [hRest,hKeep]
      ring
    change H y=Mark (face j y)
    rw [hy',hFun,hFace]
    change primal (fderiv ℝ (fun x=>Real.log (normalized j f a (x,o))+J a x-
      Real.log (stdDensity o)) y.1)=
      primal (fderiv ℝ (fun x=>Real.log (normalized j f a (x,o))+J a x) y.1)
    rw [fderiv_sub_const]
  exact (integrable_map_measure hBorel.aestronglyMeasurable (face_meas j).aemeasurable).2
    (hH.congr hEq)


end
end ColdStartV13.V0808MixedHeldCanonicalToFace
#assert_standard_axioms ColdStartV13.V0808MixedHeldCanonicalToFace.transport_native_integrable
#print axioms ColdStartV13.V0808MixedHeldCanonicalToFace.transport_native_integrable
