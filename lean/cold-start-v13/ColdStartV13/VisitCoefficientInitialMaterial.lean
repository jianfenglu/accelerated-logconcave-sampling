import ColdStartV13.VisitCoefficientScheduledMaterial
namespace ColdStartV13.VisitCoefficientInitialMaterial
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientMixedCosts
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientPhysicalMatrixPrice
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientNativeSpeeds ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.ComparisonPhysicalDraws
open scoped ContDiff
noncomputable section
variable {d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "W" => V I

theorem read_norm (k : Fin m) : ‖readBlock (d:=d) k‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  exact single_le_sum (s:=univ) (f:=fun i=>∑ n : Fin d,v (i,n)^2)
    (fun i _ => sum_nonneg (fun _ _=>sq_nonneg _)) (mem_univ k)

theorem initial_norm (p H d : ℕ) : ‖initialP p H d‖≤1 :=
  ((includeBlock (ι:=Fin d) true).opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (read_norm _)).trans (include_norm _))

def initialT (p H d : ℕ) (x : Space d) (y : ArraySpace (Total p H+1) d) :=
  includeBlock false x+initialP p H d y

theorem states (p H d : ℕ) (x : Space d) (y : ArraySpace (Total p H+1) d) :
    projectBlock false (initialT p H d x y)=x ∧
    projectBlock true (initialT p H d x y)=readBlock ((0 : Fin (Total p H)).castSucc) y := by
  constructor <;> ext k <;> simp [initialT,initialP]

theorem initial_mark (C : Data d) (x : X) (ζ : Reduction C.p C.H) {s β p : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (μ : Measure X) [IsProbabilityMeasure μ] (hb : 0<β) (hp : 1≤p) (hβ : β^2=p/(1+p)) :
    let e := full β (retained C.p C.H ζ s)
    let h := tangent β (retained C.p C.H ζ s) (bare C.p C.H ζ)
    let T := initialT C.p C.H d x
    let P := initialP C.p C.H d
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let A := includeBlock (ι:=Fin d) true
    ∀ (B : Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ)
      (F : V (Bool×Fin d)→V (Bool×Fin d)→L[ℝ]V (Bool×Fin d))
      (G : ArraySpace (Total C.p C.H+1) d→(Bool×Fin d→ℝ)→ℝ) (c : ℝ),
      (∀ k,ContDiff ℝ 1 (B k)) → ContDiff ℝ 3 F → (∀ y,Tested true F (T y) (G y) c) →
      let Vb := fun y k=>column μ β (normalizedRead β e y) k
      let price := fun y=>(∑ k,(motion μ β e h B k y)^2)+
        4*c^2*(1+p+3)*(2:ℝ)^2*(∑ k,(G y (A (Vb y k)))^2)
      Integrable price law →
      Integrable (fun y=>∑ k,(material μ β e h B T P F k y)^2) law ∧
        (∫ y,∑ k,(material μ β e h B T P F k y)^2 ∂law)≤3*∫ y,price y ∂law := by
  intro e h T P law A B F G c hB hF tests Vb price hi
  have hhβ : 1/2≤β^2 := by rw [hβ];apply (le_div_iff₀ (by linarith)).mpr;linarith
  obtain ⟨he,ho,hsp,hs2,hH,hM⟩ := initial_vectors (d:=d) C.p1 ζ hs hhβ
  have hT : ContDiff ℝ 2 T := contDiff_const.add P.contDiff
  have hd (y : ArraySpace (Total C.p C.H+1) d) : fderiv ℝ T y=P := (P.hasFDerivAt.const_add _).fderiv
  have htest (y : ArraySpace (Total C.p C.H+1) d) := tests y (z μ β (normalizedRead β e y))
    (Q μ β (normalizedRead β e y)) (1+p) 2 1 s (by linarith) (by norm_num) hs2
  apply VisitCoefficientNativeLawCost.actual μ hb (by linarith : 0≤p) hβ (by norm_num : (0:ℝ)<2)
    e h he ho hsp T hT P (initial_norm ..) F hF B hB (fun y k=>by rw [hd]) (fun y v=>by rw [hd]) price hi
  intro y
  rw [hH,hM]
  dsimp only [price]
  apply add_le_add_right
  simpa only [Fintype.sum_option,Vb,column,one_smul] using htest y
end
end ColdStartV13.VisitCoefficientInitialMaterial
#print axioms ColdStartV13.VisitCoefficientInitialMaterial.initial_mark
