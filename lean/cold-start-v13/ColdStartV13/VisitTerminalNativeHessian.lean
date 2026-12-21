import ColdStartV13.VisitCoefficientJointHessianPrice
import ColdStartV13.VisitTerminalPath
/-! Actual G=(z,Q) upper-Hessian price on the full moving array:
uniform unweighted p-window at fixed physical path. -/
namespace ColdStartV13.VisitTerminalNativeHessian
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalPath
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

theorem whole_window (P : Measure X) [IsProbabilityMeasure P] (v : Fin m→ℝ) (hv : (∑ i,v i^2)=1)
    {b : ℝ} (hb : b^2≤1/128) {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (w : T→ℝ) (hw : (∑ i,(w i)^2)<1)
    (x : X) (A' : Y→T→X) (hA : ∀ i,Measurable (fun y=>A' y i)) {a₀ : ℝ} (hbase : 10≤a₀)
    (hKL : InformationTheory.klDiv P (stdGaussian X)≠⊤) :
    (∫⁻ p in Icc a₀ (a₀+1),∫⁻ y,rowPrice P v b p U a w x A' y
      ∂(sourceRetainedJoint P (axis (gain p) (vector v b p)) (gain p)).fst) ≤
      ENNReal.ofReal (5*a*(a₀+2)+40*a*(a₀+2)^3)*InformationTheory.klDiv P (stdGaussian X) := by
  let hW := (path_potential_regular hk ha hw hU hsc hLip x₀ hmode).1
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
  have hi := actual_path_terminal P hKL (lift v) (lift_isometry v hv) hb hk ha hbase hU hsc hLip x₀ hmode x w hw A' hA
  change (∫⁻ p in Icc a₀ (a₀+1),(∫⁻ A,D p A ∂ρ)+(∫⁻ A,H p A ∂ρ)) ≤ _ at hi
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hi
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hp
  have ht : 10≤p := hbase.trans hp.1
  have htp : 0<p/(1+p) := by positivity
  rw [←lintegral_add_left (hDp p)]
  have h := VisitCoefficientJointFramePrice.actual P v hv hb ht (sqrt_pos.mpr htp) (sq_sqrt htp.le) B hB
  change (∫⁻ y,rowPrice P v b p U a w x A' y ∂(sourceRetainedJoint P (axis (gain p) (vector v b p)) (gain p)).fst)=_
  simp only [rowPrice,hBank]
  apply h.trans
  apply lintegral_congr;intro A
  simp only [D,H,directionalMarkPrice,directionalCurvaturePrice,max_eq_right ht,K]
end
end ColdStartV13.VisitTerminalNativeHessian
#print axioms ColdStartV13.VisitTerminalNativeHessian.whole_window
