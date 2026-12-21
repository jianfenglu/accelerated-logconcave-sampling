import ColdStartV13.VisitCoefficientJointFramePrice
import ColdStartV13.ClockScheduledHstarPrice
/-! Reassemble the precise V08.03 bracket price from whole, not already
disintegrated, augmented-array Hessian expectations. -/
namespace ColdStartV13.VisitCoefficientJointHessianPrice
open Real Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitActualPriceFrame
open ColdStartV13.VisitActualSpareHistoryInterval ColdStartV13.VisitActualSpareInterval
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitPositionHessianRoot ColdStartV13.OuterTableColumns
open scoped ENNReal NNReal
noncomputable section
variable {T : Type} [Fintype T] {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d
local notation "N" => Fin (Module.finrank ℝ X)
local notation "Op" => X→L[ℝ]X

def gain (p : ℝ) := √(p/(1+p))
def vector (v : Fin m→ℝ) (b p : ℝ) := coeff v b (√(spareVariance (b^2) p))
def rowPrice (P : Measure X) (v : Fin m→ℝ) (b p : ℝ) (U : X→ℝ) (a : ℝ) (w : T→ℝ)
    (x : X) (A' : Y→T→X) (y : Z) : ℝ≥0∞ :=
  let ξ := fun k=>column P (gain p) (normalizedRead (gain p) (vector v b p) y) k
  ∑ k : Option N, ENNReal.ofReal (smoothHessian (gibbs (scaledPotential U a)) (pathRadius w)
    (pathRead x w A' (keep y)) (ξ k) (ξ k))

set_option maxHeartbeats 1300000 in
theorem bracket (P : Measure X) [IsProbabilityMeasure P] (v : Fin m→ℝ) (hv : (∑ i,v i^2)=1)
    {b : ℝ} (hb : b^2≤1/128) {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (w : T→ℝ) (hw : (∑ i,(w i)^2)<1)
    (x : X) (A' : Y→T→X) (hA : ∀ i,Measurable (fun y=>A' y i)) (L : ℕ) :
    let hW := (path_potential_regular hk ha hw hU hsc hLip x₀ hmode).1
    let G := actualPathBracketPair P (lift v) b hW x A' L
    (∫⁻ p,let t := max 10 p
          ∫⁻ y,rowPrice P v b t U a w x A' y ∂(sourceRetainedJoint P (axis (gain t) (vector v b t)) (gain t)).fst
             ∂bracketMeasure L)=G.2+G.1 := by
  intro hW G
  let K := standardizedBayes P (lift (d:=d) v) b
  let : IsMarkovKernel K := standardizedBayes_markov P _ (by linarith : b^2<1)
  let ρ := (sourceRetainedJoint P (lift (d:=d) v) b).fst
  let B := pathFrame U a w hW x A'
  let : MeasurableSpace Op := borel _
  let : BorelSpace Op := ⟨rfl⟩
  have hB : Measurable B := (path_frame_actual_facts hk ha hw hU hsc hLip x₀ hmode x A' hA).1
  let V := pathPotential U a w
  have hPSD (z v : X) : 0≤fderiv ℝ (fderiv ℝ V) z v v :=
    ((path_potential_regular hk ha hw hU hsc hLip x₀ hmode).2.1 z v).1
  have hBank (A : Y) (Vb : X) :
      smoothHessian (gibbs (scaledPotential U a)) (pathRadius w) (pathRead x w A' A) Vb Vb=‖B A Vb‖^2 := by
    have hh := hessianRoot_inner V hW hPSD (pathRead x w A' A) Vb Vb
    rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at hh
    exact hh.symm
  let D := fun (p : ℝ) (A : Y)=>∑ i : N,directionalMarkPrice K (b^2) (adjointFrame B i) p A
  let H := fun (p : ℝ) (A : Y)=>∑ i : N,directionalCurvaturePrice K (b^2) (adjointFrame B i) p A
  have hD : Measurable (Function.uncurry D) := Finset.measurable_sum _ (fun i _=>
    directionalMarkPrice_measurable K (sq_nonneg b) hb (adjoint_frame_measurable B hB i))
  have hDp (p : ℝ) : Measurable (D p) := by
    let ιp : Y→ℝ×Y := fun A=>(p,A)
    have hi : Measurable ιp := measurable_const.prodMk measurable_id
    change Measurable ((Function.uncurry D) ∘ ιp)
    exact hD.comp hi
  change _=(∫⁻ p,∫⁻ A,D p A ∂ρ ∂bracketMeasure L)+(∫⁻ p,∫⁻ A,H p A ∂ρ ∂bracketMeasure L)
  have hDp' : Measurable (fun p=>∫⁻ A,D p A ∂ρ) := hD.lintegral_prod_right'
  rw [←lintegral_add_left hDp']
  apply lintegral_congr;intro p
  rw [←lintegral_add_left (hDp p)]
  let t := max 10 p
  have ht : 10≤t := le_max_left _ _
  have htp : 0<t/(1+t) := by positivity
  have h := VisitCoefficientJointFramePrice.actual P v hv hb ht (sqrt_pos.mpr htp) (sq_sqrt htp.le) B hB
  change (∫⁻ y,rowPrice P v b t U a w x A' y ∂(sourceRetainedJoint P (axis (gain t) (vector v b t)) (gain t)).fst)=_
  simp only [rowPrice,hBank]
  apply h.trans
  apply lintegral_congr;intro A
  simp only [D,H,directionalMarkPrice,directionalCurvaturePrice,t,← max_assoc,max_self,K]
end
end ColdStartV13.VisitCoefficientJointHessianPrice
#print axioms ColdStartV13.VisitCoefficientJointHessianPrice.bracket
