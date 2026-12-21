import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPositiveCompression
import ColdStartV13.VisitCoefficientInitialEndpoint

/-! At every physical precision, not just zero length, the extra term in
the native Gaussian adjoint is the original normalized momentum multiplied
by the actual length and the fitted root tape. No compact-chart transport,
choice of scalar flow, Fejér approximation, or zero-length smallness is used. -/
namespace ColdStartV13.V0808DirectPhysicalRows
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.ImplicitRowBlockLift (includeBlock projectBlock includeBlock_apply)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore bareDelta which)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT)
open ColdStartV13.VisitCoefficientBlockExtraction (initialP initial_actual)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.VisitCoefficientInitialBareMotion (elem)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientLieDivergence (rowAdjoint)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientActiveBudget (physical_gain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.V0808DirectPositiveCompression (phi gauss)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "U" => V (Bool×Fin d)

private theorem inc_adj : (includeBlock (ι:=Fin d) true).adjoint=projectBlock true := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro u v
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  simp [projectBlock,includeBlock_apply,ite_mul]

def gaussian (C : Data d) (t : ℝ) (x w : X) (k : Bool×Fin d) : ℝ :=
  let T := includeBlock false x+includeBlock true w
  mark C.frame t x w (which k.1) k.2-
    gauss (VisitCoefficientConcreteInitial.matrix C t) (initialP C.p C.H d) k T (includeBlock true w)

def tape (C : Data d) (t : ℝ) (x w : X) (k : Bool×Fin d) : X :=
  projectBlock true (phi (VisitCoefficientConcreteInitial.matrix C t) k (includeBlock false x+includeBlock true w))

def lag (C : Data d) (t : ℝ) (x : X) (s : ℝ) (w Z : X) : X :=
  WithLp.toLp 2 (fun i=>gaussian C t x w (true,i)+s*inner ℝ Z (tape C t x w (true,i)))

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (μ : Measure X)
    [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (y : ArraySpace (Total C.p C.H+1) d) :
    let b := gain p
    let e := full b (retained C.p C.H ζ s)
    let w := zslot C y
    let Z := z μ b (normalizedRead b e y)
    (∀i : Fin d,residual μ b e (bareScore C t x (true,i)) (scoreN C t x (true,i)) y=lag C t x s w Z i) ∧
    (∀i : Fin d,residual μ b e (bareDelta C t x i) (fun _=>0) y=mark C.frame t x w .delta i) := by
  intro b e w Z
  let T := initialT C.p C.H d x
  let P := initialP C.p C.H d
  let F := VisitCoefficientConcreteInitial.matrix C t
  have hd : fderiv ℝ T y=P := (P.hasFDerivAt.const_add _).fderiv
  have hF := (VisitCoefficientConcreteInitial.native C ht).1
  constructor
  · intro i
    let k := (true,i)
    have h := V0808DirectPositiveCompression.actual μ (physical_gain hp).2.2 e
      (bareScore C t x k) T P F k y (P.differentiableAt.const_add _) (hF.of_le (by simp))
      (by rw [hd])
    change residual μ (gain p) e (bareScore C t x k) (VisitCoefficientNativeTwoFields.Nrow T P F k) y=_
    refine h.trans ?_
    change gaussian C t x w k+inner ℝ (P (lift e Z)) (phi F k (T y))=
      gaussian C t x w k+s*inner ℝ Z (tape C t x w k)
    have hP : P (lift e Z)=s • includeBlock true Z := (initial_actual ζ b s Z).1
    rw [hP,real_inner_smul_left,←(includeBlock (ι:=Fin d) true).adjoint_inner_right,inc_adj]
    rfl
  · intro i
    simp [bareDelta,elem,w,VisitCoefficientMaterialAdjoint.residual,
      rowAdjoint,ClockWeightedDivergence.divergence]

end
end ColdStartV13.V0808DirectPhysicalRows

#assert_standard_axioms ColdStartV13.V0808DirectPhysicalRows.actual
#print axioms ColdStartV13.V0808DirectPhysicalRows.actual
