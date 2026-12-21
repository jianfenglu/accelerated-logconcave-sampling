import ColdStartV13.VisitPairConvection
import ColdStartV13.VisitInitialEntropyMaterial

/-! Constant-test genuine Haar adjoint for the initial entropy defect.
Instantiates the existing noncompact Eulerian cancellation with the
literal constant one, not a compact cutoff or an extra adjoint premise. -/
namespace ColdStartV13.VisitInitialEntropyIBP
open Set MeasureTheory
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitEulerianFluxCancellation
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitAggregateAdjoint
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.ExponentialSquareMoment
open ColdStartV13.RelativeDeBruijn
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem constant_test (m : Measure E) [m.IsAddHaarMeasure] (p : E→ℝ) (W : E→E)
    (hp : ContDiff ℝ 1 p) (hP : ∀x,0<p x)
    (hS : Jet (fderiv ℝ (Real.log ∘ p))) (hW : Jet W)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p)) :
    let μ := densityLaw m p
    let F := fun x=>div W x+fderiv ℝ (Real.log ∘ p) x (W x)
    Integrable F μ ∧ (∫ x,F x ∂μ)=0 := by
  intro μ F
  let b := Module.finBasis ℝ E
  let φ := fun _ : E=>(1:ℝ)
  have hφ : Jet φ := Jet.of_bounded φ contDiff_const 1 0 (by intro x; simp [φ])
    (by intro x; simp [φ])
  have hC (i : Fin (Module.finrank ℝ E)) : Jet (coord b W i) :=
    Jet.linear_after (b.coord i).toContinuousLinearMap hW
  have h := cancel m p φ W b hp hP hφ.smooth hW.smooth hm
    (fun i=>grows_real (dir_jet _ hS (b i)).val)
    (grows_real hφ.val) (fun i=>hφ.dir_poly (b i))
    (fun i=>grows_real (hC i).val) (fun i=>(hC i).dir_poly (b i))
  have he : conv p φ W=F := by funext x; simp [conv,φ,F]
  rw [he] at h
  exact h

/-- Material derivative integrand after moving the actual observed
divergence to the exact relative score on that same law. -/
theorem tested (m : Measure E) [m.IsAddHaarMeasure] (p q : E→ℝ) (W : E→E)
    (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (hP : ∀x,0<p x) (hQ : ∀x,0<q x)
    (hS : Jet (fderiv ℝ (Real.log ∘ p))) (hR : Jet (fderiv ℝ (Real.log ∘ q))) (hW : Jet W)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p)) :
    let μ := densityLaw m p
    let L := fun x=>Real.log (p x/q x)
    let F := fun x=> -div W x-fderiv ℝ (Real.log ∘ q) x (W x)
    Integrable F μ ∧ Integrable (fun x=>fderiv ℝ L x (W x)) μ ∧
      (∫ x,F x ∂μ)=∫ x,fderiv ℝ L x (W x) ∂μ := by
  intro μ L F
  let G := fun x=>div W x+fderiv ℝ (Real.log ∘ p) x (W x)
  let B := fun x=>fderiv ℝ L x (W x)
  let U := fun x=>fderiv ℝ (Real.log ∘ p) x (W x)
  let V := fun x=>fderiv ℝ (Real.log ∘ q) x (W x)
  have hU : Jet U := hS.apply hW
  have hV : Jet V := hR.apply hW
  have hIi : Integrable (fun x=>U x-V x) μ :=
    (poly_int hm (grows_real hU.val) hU.smooth.continuous).sub
      (poly_int hm (grows_real hV.val) hV.smooth.continuous)
  have hL (x : E) : B x=U x-V x := by
    have h₁ : L=fun y=>Real.log (p y)-Real.log (q y) :=
      funext (fun y=>Real.log_div (hP y).ne' (hQ y).ne')
    rw [show B x = fderiv ℝ L x (W x) from rfl,h₁]
    have hd₁ := ((hp.log (fun y=>(hP y).ne')).differentiable_one x).hasFDerivAt
    have hd₂ := ((hq.log (fun y=>(hQ y).ne')).differentiable_one x).hasFDerivAt
    change fderiv ℝ ((Real.log ∘ p)-(Real.log ∘ q)) x (W x)=U x-V x
    have hd : fderiv ℝ ((Real.log ∘ p)-(Real.log ∘ q)) x=
        fderiv ℝ (Real.log ∘ p) x-fderiv ℝ (Real.log ∘ q) x :=
      (hd₁.sub hd₂).fderiv
    rw [hd,sub_apply]
  have hB : Integrable B μ := hIi.congr (ae_of_all _ (fun x=>(hL x).symm))
  have hG : Integrable G μ ∧ (∫ x,G x ∂μ)=0 := constant_test m p W hp hP hS hW hm
  have he : F=fun x=> -G x+B x := by
    funext x
    rw [hL]
    dsimp only [F,G,U,V]
    ring
  rw [he]
  refine ⟨hG.1.neg.add hB,hB,?_⟩
  change (∫ x,(-G) x+B x ∂μ)=∫ x,B x ∂μ
  calc
    _ = (∫ x,(-G) x ∂μ)+(∫ x,B x ∂μ) := integral_add hG.1.neg hB
    _ = _ := by simp only [Pi.neg_apply,integral_neg,hG.2,neg_zero,zero_add]

#print axioms constant_test
#print axioms tested
end
end ColdStartV13.VisitInitialEntropyIBP
