import ColdStartV13.VisitCoefficientMarkReadback
import ColdStartV13.VisitCoefficientSupportedInitialMatrix
import ColdStartV13.VisitCoefficientInitialMaterial
import ColdStartV13.VisitCoefficientScoreSmooth
namespace ColdStartV13.VisitCoefficientConcreteInitial
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientMarkScaling ColdStartV13.VisitCoefficientPhysicalMatrixPrice
open ColdStartV13.VisitCoefficientMarkReadback ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficients
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)

def energy (C : Data d) (Z : W) (v : X) :=
  ∑ j∈activeRoots C.p,smoothHessian (gibbs (scaledPotential C.U C.a)) (rootRadius C.p j)
    (C.frame.rootSolve (projectBlock false Z) (projectBlock true Z) j) v v
def baseG (C : Data d) (Z : W) (w : Fin d→ℝ) := energy C Z (WithLp.toLp 2 w)/C.a
def scoreG (C : Data d) (Z : W) (w : Bool×Fin d→ℝ) :=
  Real.sqrt (blockReference (baseG C Z) w)
theorem energy_nonneg (C : Data d) (Z : W) (v : X) : 0≤energy C Z v :=
  sum_nonneg (fun j _=>hessian C (rootRadius_bounds C.p j).1 (rootRadius_bounds C.p j).2 _ _)

theorem homogeneous_base (C : Data d) (Z : W) : homogeneous (baseG C Z) := by
  intro c w
  simp only [baseG,energy,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact heat_hom _ C.a _ _ c w

theorem score_read (C : Data d) (Z : W) (v : X) :
    (scoreG C Z (includeBlock true v))^2=energy C Z v/C.a :=
  plain _ (homogeneous_base C Z) (fun w=>div_nonneg (energy_nonneg C Z (WithLp.toLp 2 w)) C.pars.1.le) _ _

def matrix (C : Data d) (t : ℝ) :=
  physicalN false 1 (includeBlock true ∘ VisitInitialPhysicalMarks.read C.frame t false)

theorem native (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ContDiff ℝ ω (matrix C t) ∧ ∀ Z,Tested true (matrix C t) Z (scoreG C Z) (12*priceC C.q*C.a) := by
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨e,he,hd,hsi⟩ := (scheduled_initial_physical_score hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode ht 0).1
  refine ⟨VisitCoefficientScoreSmooth.physical false 1 _ e he hd hsi,?_⟩
  intro Z
  have h := VisitCoefficientSupportedInitialMatrix.initial_score hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode ht Z
  change Tested _ _ _ (fun w=>scoreG C Z w) _
  unfold scoreG baseG energy matrix
  convert! h using 3

theorem priced (C : Data d) (x : X) (ζ : Reduction C.p C.H) {s β p t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hs : s∈Icc (0:ℝ) (1/16))
    (μ : Measure X) [IsProbabilityMeasure μ] (hb : 0<β) (hp : 1≤p) (hβ : β^2=p/(1+p)) :
    let e := full β (retained C.p C.H ζ s)
    let h := tangent β (retained C.p C.H ζ s) (bare C.p C.H ζ)
    let T := initialT C.p C.H d x
    let P := initialP C.p C.H d
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let c := 12*priceC C.q*C.a
    ∀ (B : Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let price := fun y=>(∑ k,(motion μ β e h B k y)^2)+
        4*c^2*(1+p+3)*(2:ℝ)^2*((∑ k,energy C (T y) (Vb y k))/C.a)
      Integrable price law →
      Integrable (fun y=>∑ k,(material μ β e h B T P (matrix C t) k y)^2) law ∧
        (∫ y,∑ k,(material μ β e h B T P (matrix C t) k y)^2 ∂law)≤3*∫ y,price y ∂law := by
  intro e h T P law Vb c B hB price hi
  obtain ⟨hf,htest⟩ := native C ht
  have hh := initial_mark C x ζ hs μ hb hp hβ B (matrix C t) (fun y=>scoreG C (T y)) c hB (hf.of_le (by simp)) (fun y=>htest (T y))
  simp only [score_read,←sum_div] at hh
  exact hh hi
end
end ColdStartV13.VisitCoefficientConcreteInitial
#print axioms ColdStartV13.VisitCoefficientConcreteInitial.priced
