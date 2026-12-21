import ColdStartV13.V13SignedAngularFieldGradBundle

namespace ColdStartV13.SignedAngularPathAlgebra

noncomputable abbrev genericChartRing {D T:Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedRing T] [NormedAlgebra ℝ T] (domain:Set D):
    Ring (↥(ColdStartV13.SignedAngularSmoothTapeRing.field (X:=D) (R:=T) domain)):=
  inferInstance

/-- Use the existing smooth-function subring operations with pinned
ambient norm structures, rather than inferring a second ambient ring. -/
noncomputable instance (priority:=1100) fieldCarrierRing (ι:Type) [Fintype ι]
    (chartDomain:Set (ℝ×Space ι)):Ring (FieldCarrier ι chartDomain):=
  genericChartRing (D:=ℝ×Space ι) (T:=Tape ι) chartDomain

instance (priority:=1100) fieldCarrierCoeFun (ι:Type) [Fintype ι]
    (chartDomain:Set (ℝ×Space ι)):
    CoeFun (FieldCarrier ι chartDomain) (fun _=>(ℝ×Space ι)→Tape ι):=⟨Subtype.val⟩

end ColdStartV13.SignedAngularPathAlgebra

section
-- Module fragment true_operators
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.SignedAngularLocalizedAtoms
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularGradTape
open ColdStartV13.SignedAngularPhysicalGradTape ColdStartV13.SignedAngularTapeRead
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularPhysicalGradRead
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularMatrixBanks
open ColdStartV13.SignedAngularPhysicalExpressionGrade
namespace ColdStartV13.SignedAngularTrueOperators
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "K"=>Option Bool×ι
local notation "N"=>Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

def transposeField {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  : (ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=liftedCLM chartDomain (adjointTape (ι:=K))

def realAdjGrad {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (ρ:ℝ):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
  (transposeField (ι:=ι) (chartDomain:=chartDomain)).comp (((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ).comp (transposeField (ι:=ι) (chartDomain:=chartDomain)))

theorem read_transpose_field {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (z:ℝ) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (b:Bool) (u:UnitInterval):
    viewAt z ((transposeField (ι:=ι) (chartDomain:=chartDomain)) U) b u=tr (viewAt z U b u):=
  read_transpose (ι:=K) (fun w:X=>U (z,w)) b u

theorem read_real_adj_grad {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (ρ z:ℝ) (hz:∀w:X,(z,w)∈chartDomain) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (b:Bool) (u:UnitInterval):
    viewAt z ((realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ U) b u=tr (actualGradDiv ρ (tr (viewAt z U b u))):=by
  simp only [realAdjGrad,AddMonoidHom.comp_apply,read_transpose_field,read_graded_div hS ρ z hz]

omit [DecidableEq ι] in
theorem D_score {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}
    (hS:IsOpen chartDomain) (i:N):
    D (R:=P) hS ((1:ℝ),(0:X)) (score (ι:=ι) (chartDomain:=chartDomain) i)=
    timeConstant (R:=P) (S:=chartDomain) (0:P):=by
  apply Subtype.ext
  funext p
  change (D (R:=P) hS ((1:ℝ),(0:X)) (score (ι:=ι) (chartDomain:=chartDomain) i)).val p=(0:P)
  by_cases hp:p∈chartDomain
  · rw [D_read hS ((1:ℝ),(0:X)) (score (ι:=ι) (chartDomain:=chartDomain) i) hp]
    let L:X→L[ℝ]P:=(EuclideanSpace.proj (twoCoordinates i)).smulRight (1:P)
    let M:ℝ×X→L[ℝ]P:=L.comp (ContinuousLinearMap.snd ℝ ℝ X)
    change fderiv ℝ (fun p=>M p) p ((1:ℝ),(0:X))=0
    rw [M.fderiv]
    change L (0:X)=0
    exact L.map_zero
  · change dirField chartDomain ((1:ℝ),(0:X)) (fun p=>(p.2 (twoCoordinates i)) • (1:P)) p=0
    simp [dirField,hp]

theorem commute_grad {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (ρ:ℝ) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)):
    D (R:=P) hS ((1:ℝ),(0:X)) ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U)=(G (ι:=ι) (chartDomain:=chartDomain)) hS ρ (D (R:=P) hS ((1:ℝ),(0:X)) U):=
  angle_commute (R:=P) hS ((1:ℝ),(0:X)) (scale (ι:=ι) (chartDomain:=chartDomain) ρ)
    (fun i:N=>((0:ℝ),basisDir (twoCoordinates i))) (fun j:K=>((0:ℝ),basisDir j))
    (score (ι:=ι) (chartDomain:=chartDomain)) (Rcol (ι:=ι) (chartDomain:=chartDomain))
    (D_time_constant hS _) (D_score hS) (fun _ _=>D_time_constant hS _) U

theorem commute_adj_grad {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (ρ:ℝ) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)):
    D (R:=P) hS ((1:ℝ),(0:X)) ((realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ U)=(realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ (D (R:=P) hS ((1:ℝ),(0:X)) U):=by
  simp only [realAdjGrad,AddMonoidHom.comp_apply]
  change D (R:=P) hS ((1:ℝ),(0:X)) (liftedCLM chartDomain (adjointTape (ι:=K)) ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ (liftedCLM chartDomain (adjointTape (ι:=K)) U)))=_
  (rw [D_CLM,commute_grad,D_CLM]; rfl)

omit [DecidableEq ι] in
theorem transpose_mul {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (U V:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)):(transposeField (ι:=ι) (chartDomain:=chartDomain)) (U*V)=(transposeField (ι:=ι) (chartDomain:=chartDomain)) V*(transposeField (ι:=ι) (chartDomain:=chartDomain)) U:=by
  apply Subtype.ext
  funext p
  exact adjoint_tape_mul (U p) (V p)

omit [DecidableEq ι] in
theorem transpose_prefix {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (r:ℝ) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)):
    (transposeField (ι:=ι) (chartDomain:=chartDomain)) (liftedCLM (R:=P) chartDomain (prefixTape r) U)=liftedCLM (R:=P) chartDomain (prefixTape r) ((transposeField (ι:=ι) (chartDomain:=chartDomain)) U):=by
  apply Subtype.ext
  funext p
  exact prefix_adjoint r (U p)

def real_readout {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (z:ℝ) (hz:∀w:X,(z,w)∈chartDomain) (r ρ:ℝ):
    Readout (ι:=ι) r ρ (liftedCLM (R:=P) chartDomain (prefixTape r)) ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ) ((realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ):=
  realize hS z hz r ρ _ _ (read_graded_div hS ρ z hz) (read_real_adj_grad hS ρ z hz)

end
end ColdStartV13.SignedAngularTrueOperators
#print axioms ColdStartV13.SignedAngularTrueOperators.commute_grad
#print axioms ColdStartV13.SignedAngularTrueOperators.commute_adj_grad
#print axioms ColdStartV13.SignedAngularTrueOperators.real_readout

end

section
-- Module fragment reflected_source
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularExactTape
open ColdStartV13.SignedAngularBranching (Atom)
namespace ColdStartV13.SignedAngularReflectedSource
noncomputable section
variable {R:Type*} [Ring R]

/-- The reflected source is literally the transpose of the original
three noncommutative products, including the reversed prefix word. -/
theorem reflected (a:Atom→R) (I G H A:R→+R)
    (hm:∀x y,A (x*y)=A y*A x) (hi:∀x,A (I x)=I (A x))
    (hB:A (a .B)=a .Bt) (hJ:A (a .J)=a .Jt) (hJt:A (a .Jt)=a .J)
    (hc:A (a .center)=a .centerT) (hf:A (a .fixed)=a .fixed)
    (hg:∀n,A (a (.gain n))=a (.gainT n)) (hgt:∀n,A (a (.gainT n))=a (.gain n))
    (ht:∀n,A (a (.tangent n))=a (.tangentT n)) (htt:∀n,A (a (.tangentT n))=a (.tangent n)):
    A (value a I G H)=valueAdj a I G H:=by
  simp only [value,valueAdj,source,adjSource,fold,atom,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    map_add,map_zero,hm,hi,hB,hJ,hJt,hc,hf,hg,hgt,ht,htt]
  noncomm_ring

theorem reverse_coefficient_update (a:Atom→R) (D I G H A:R→+R)
    (hH:∀U,H U=A (G (A U))) (hA:∀U,A (A U)=U)
    (hCom:∀U,D (A U)=A (D U))
    (hBt:A (a .B)=a .Bt) (hRef:A (value a I G H)=valueAdj a I G H)
    (hB:D (a .B)=G (value a I G H)):
    D (a .Bt)=H (valueAdj a I G H):=by
  rw [←hBt,hCom,hB,←hRef,hH,hA]

end
end ColdStartV13.SignedAngularReflectedSource
#print axioms ColdStartV13.SignedAngularReflectedSource.reflected
#print axioms ColdStartV13.SignedAngularReflectedSource.reverse_coefficient_update

end

