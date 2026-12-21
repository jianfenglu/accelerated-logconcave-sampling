import ColdStartV13.VisitGaussianClockRMS
import ColdStartV13.VisitRankOneGaussian
import ColdStartV13.V13SignedAngularPointwiseDiv
namespace ColdStartV13.VisitGaussianClockStein
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularProductDiv ColdStartV13.SignedAngularPointwiseDiv
open ColdStartV13.ClockFittedAllSlots
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>E×E
/-- Strong Gaussian adjoint of the actual first skew block follows from
stationarity alone. Evaluating zero joint Gaussian divergence at the
unit spare vector isolates one column; no unbounded test or cutoff. -/
theorem column (M:E→E→L[ℝ]E) (b:E→E) (v:W→W)
    (hv:ContDiff ℝ 1 v) (he:∀z,v z=(M z.1 z.2,b z.1))
    (stat:∀ f:W→ℝ,ContDiff ℝ 1 f→HasCompactSupport f→∫z,fderiv ℝ f z (v z) ∂γ₂ ι=0)
    (w:E) (j:ι):divergence (fun k y=>entry (M y) k j) w= -b w j:=by
  have h:=pointwise_of_compact (ι:=ι) (fun _=>0) v continuous_const hv
    (fun f hf hc=>by simpa only [mul_zero,integral_zero] using (stat f hf hc).symm)
  let g:=basisDir j
  have hh:div v (w,g)=0:=(congrFun h (w,g)).symm
  have h0(k:ι):fderiv ℝ (coord (false,k) ∘ v) (w,g) (ei (false,k))=partialD k (fun y=>entry (M y) k j) w:=by
    let f:=coord (false,k) ∘ v
    have hl:HasFDerivAt (fun y:E=>(y,g)) (ContinuousLinearMap.inl ℝ E E) w:=hasFDerivAt_prodMk_left w g
    have hd:HasFDerivAt (f ∘ (fun y:E=>(y,g))) ((fderiv ℝ f (w,g)).comp (ContinuousLinearMap.inl ℝ E E)) w:=(((coord_contDiff (n:=1) (false,k)).comp hv).differentiable_one (w,g)).hasFDerivAt.comp w hl
    have e:f ∘ (fun w':E=>(w',g))=fun y=>entry (M y) k j:=by funext y;simp [f,he,coord,g,entry]
    change fderiv ℝ f (w,g) (basisDir k,0)=fderiv ℝ (fun y=>entry (M y) k j) w (basisDir k)
    change HasFDerivAt (f ∘ (fun w':E=>(w',g))) _ w at hd
    rw [e] at hd
    rw [hd.fderiv];rfl
  have h1(k:ι):fderiv ℝ (coord (true,k) ∘ v) (w,g) (ei (true,k))=0:=by
    let f:=coord (true,k) ∘ v
    have hd:=(((coord_contDiff (n:=1) (true,k)).comp hv).differentiable_one (w,g)).hasFDerivAt.comp g (hasFDerivAt_prodMk_right w g)
    have e:f ∘ (fun g':E=>(w,g'))=fun _=>b w k:=by funext y;simp [f,he,coord]
    change HasFDerivAt (f ∘ (fun y:E=>(w,y))) _ g at hd
    rw [e] at hd
    have hu:=hd.unique (hasFDerivAt_const (𝕜:=ℝ) (b w k) g)
    exact congrArg (fun L:E→L[ℝ]ℝ=>L (basisDir k)) hu
  unfold div at hh
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hh
  simp only [h0,h1,he,coord,Bool.false_eq_true,ite_false,ite_true,sub_zero] at hh
  have hG: (∑ k,g k*b w k)=b w j:=by simp [g,basisDir,ite_mul]
  rw [hG] at hh
  change (∑ k,(w k*entry (M w) k j-partialD k (fun y=>entry (M y) k j) w))=_
  change b w j+(∑ k,(w k*entry (M w) k j-partialD k (fun y=>entry (M y) k j) w))=0 at hh
  linarith only [hh]
end
end ColdStartV13.VisitGaussianClockStein
#print axioms ColdStartV13.VisitGaussianClockStein.column
namespace ColdStartV13.VisitGaussianClockPacked
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitGaussianClockLie ColdStartV13.VisitGaussianClockPowers ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGaussianClockStein ColdStartV13.SignedAngularProductDiv
open private ColdStartV13.ClockFittedAllSlots.basisDir_sum_local from ColdStartV13.ClockFittedAllSlots
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
def pair (z:W):E×E:=(projectBlock false z,projectBlock true z)
def skew (M:E→E→L[ℝ]E) (i j:Bool×ι) (z:W):ℝ:=
  if i.1 then (if j.1 then 0 else -entry (M (projectBlock false z)) j.2 i.2)
  else if j.1 then entry (M (projectBlock false z)) i.2 j.2 else 0

theorem antiskew (M:E→E→L[ℝ]E) (c:ℝ) (i j:Bool×ι) (z:W):c*skew M i j z= -(c*skew M j i z):=by
  rcases i with ⟨i,k⟩;rcases j with ⟨j,l⟩;cases i <;> cases j <;> simp [skew]

theorem vel_coord (ρ:ℝ) (K:ColdStartV13.VisitGaussianClockPowers.Matrix (Bool×ι)) (z:W) (i:Bool×ι):
    vel ρ K z i=ρ^2*divergence (K i) z:=by
  let p:W→L[ℝ]ℝ:=EuclideanSpace.proj i
  change p (∑ j,(ρ^2*divergence (K j) z) • basisDir j)=_
  rw [map_sum,sum_eq_single i]
  · simp [p,basisDir,EuclideanSpace.single]
  · intro j _ hj;simp [p,basisDir,EuclideanSpace.single,Ne.symm hj]
  · simp

private theorem pull (T:E→ℝ) (hT:Differentiable ℝ T) (w:W) (j:Bool×ι):
    partialD j (fun z=>T (projectBlock false z)) w=
      if j.1 then 0 else partialD j.2 T (projectBlock false w):=by
  have hd:HasFDerivAt (fun z:W=>T (projectBlock false z)) ((fderiv ℝ T (projectBlock false w)).comp (projectBlock false)) w:=
    (hT _).hasFDerivAt.comp w (projectBlock false).hasFDerivAt
  rw [partialD,hd.fderiv,ContinuousLinearMap.comp_apply,projectBlock_basis]
  rcases j with ⟨b,k⟩;cases b <;> simp [partialD]

private theorem entry_apply (M:E→L[ℝ]E) (v:E)(j:ι):
    (∑ k,v k*entry M j k)=(M v) j:=by
  let p:E→L[ℝ]ℝ:=EuclideanSpace.proj j
  have eq: p (M (∑ k,v k • basisDir k)) = p (M v):=congrArg (fun t=>p (M t)) (ColdStartV13.ClockFittedAllSlots.basisDir_sum_local v)
  simp only [map_sum,map_smul,smul_eq_mul] at eq;exact eq

theorem skew_div (M:E→E→L[ℝ]E) (hM:∀ i j,Differentiable ℝ (fun y=>entry (M y) i j))
    (z:W) (i:ι):
    divergence (skew M (false,i)) z=(M (projectBlock false z) (projectBlock true z)) i ∧
    divergence (skew M (true,i)) z= -divergence (fun k y=>entry (M y) k i) (projectBlock false z):=by
  constructor
  · unfold divergence
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have hsp(k:ι):adjoint (true,k) (skew M (false,i) (true,k)) z=
        (projectBlock true z) k*entry (M (projectBlock false z)) i k:=by
      unfold adjoint
      change z (true,k)*_ - partialD (true,k) (fun y=>entry (M (projectBlock false y)) i k) z=_
      rw [pull _ (hM i k)];simp [skew,projectBlock]
    have hze(k:ι):adjoint (false,k) (skew M (false,i) (false,k)) z=0:=by change _*0-partialD _ (fun _=>0) _=0;simp [partialD]
    simp_rw [hsp,hze];simp only [sum_const_zero,add_zero];exact entry_apply _ _ _
  · unfold divergence
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have hsp(k:ι):adjoint (false,k) (skew M (true,i) (false,k)) z=
        -adjoint k (fun y=>entry (M y) k i) (projectBlock false z):=by
      let U:=fun y:W=>entry (M (projectBlock false y)) k i
      have hh:partialD (false,k) (fun y=>-U y) z= -partialD (false,k) U z:=by simp [partialD,fderiv_fun_neg]
      change z (false,k)*(-U z)-partialD (false,k) (fun y=>-U y) z=_
      rw [hh]
      change z (false,k)*(-U z)- -partialD (false,k) (fun y=>entry (M (projectBlock false y)) k i) z=_
      rw [pull _ (hM k i)]
      change z (false,k)*(-U z)- -partialD k (fun y=>entry (M y) k i) (projectBlock false z)= -((projectBlock false z) k*U z-partialD k (fun y=>entry (M y) k i) (projectBlock false z))
      change z (false,k)*(-U z)- -_= -(z (false,k)*U z-_);ring
    have hze(k:ι):adjoint (true,k) (skew M (true,i) (true,k)) z=0:=by change _*0-partialD _ (fun _=>0) _=0;simp [partialD]
    simp_rw [hsp,hze];simp only [sum_neg_distrib,sum_const_zero,zero_add]
end
end ColdStartV13.VisitGaussianClockPacked
#print axioms ColdStartV13.VisitGaussianClockPacked.skew_div
namespace ColdStartV13.VisitGaussianClockPairLaw
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitRankOneGaussian
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "Z"=>V (Bool×ι)

def cut:Z→L[ℝ](E×E):=(projectBlock false).prod (projectBlock true)
def join:(E×E)→L[ℝ]Z:=(includeBlock false).comp (ContinuousLinearMap.fst ℝ E E)+(includeBlock true).comp (ContinuousLinearMap.snd ℝ E E)
omit [DecidableEq ι] in
theorem cut_join (p:E×E):cut (join p)=p:=by
  apply Prod.ext <;> apply PiLp.ext <;> intro i <;> simp [cut,join,projectBlock,includeBlock]
omit [DecidableEq ι] in
theorem join_cut (z:Z):join (cut z)=z:=by
  apply PiLp.ext;intro i;rcases i with ⟨b,j⟩;cases b <;> simp [cut,join,projectBlock,includeBlock]

omit [DecidableEq ι] in
private theorem incl_adj (b:Bool):(includeBlock (ι:=ι) b).adjoint=projectBlock b:=by
  ext1 z;apply ext_inner_left ℝ;intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [projectBlock,includeBlock]
omit [DecidableEq ι] in
private theorem incl_unit (b:Bool):(includeBlock (ι:=ι) b).adjoint.comp (includeBlock b)=ContinuousLinearMap.id ℝ E:=by
  rw [incl_adj];ext x i;simp [includeBlock,projectBlock]
omit [DecidableEq ι] in
private theorem erase (z:Z):projectBlock false (remainder (includeBlock true) z)=projectBlock false z:=by
  apply PiLp.ext;intro i
  change z (false,i)-includeBlock true ((includeBlock true).adjoint z) (false,i)=_
  simp [includeBlock,projectBlock]

omit [DecidableEq ι] in
theorem cut_pres:MeasurePreserving (cut (ι:=ι)) (gaussian (Bool×ι)) ((stdGaussian E).prod (stdGaussian E)):=by
  rw [gaussian_eq_stdGaussian]
  have he(b:Bool):(stdGaussian Z).map (projectBlock b)=stdGaussian E:=by rw [←incl_adj (ι:=ι) b];exact projection_stdGaussian (includeBlock (ι:=ι) b) (incl_unit (ι:=ι) b)
  have hh0:=projection_indep_remainder (includeBlock (ι:=ι) true) (incl_unit (ι:=ι) true)
  have h:=hh0.comp (measurable_id (α:=E)) (projectBlock (ι:=ι) false).continuous.measurable
  have hh:(projectBlock false) ∘ remainder (includeBlock true)=(projectBlock (ι:=ι) false):=funext erase
  simp only [Function.id_comp,incl_adj,hh] at h
  exact ⟨cut.continuous.measurable,(h.symm.map_prod_eq_prod_map_map (projectBlock (ι:=ι) false).continuous.aemeasurable (projectBlock (ι:=ι) true).continuous.aemeasurable).trans (congrArg₂ Measure.prod (he false) (he true))⟩

omit [DecidableEq ι] in
theorem join_pres:MeasurePreserving (join (ι:=ι)) ((stdGaussian E).prod (stdGaussian E)) (gaussian (Bool×ι)):=by
  refine ⟨join.continuous.measurable,?_⟩
  rw [←cut_pres.map_eq,Measure.map_map join.continuous.measurable cut.continuous.measurable]
  simp only [show (join (ι:=ι)) ∘ cut=id from funext join_cut,Measure.map_id]

end
end ColdStartV13.VisitGaussianClockPairLaw
#print axioms ColdStartV13.VisitGaussianClockPairLaw.join_pres
