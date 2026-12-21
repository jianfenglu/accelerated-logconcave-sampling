import ColdStartV13.VisitCoefficientCanonicalAngularPrimitive
/-! Canonical-only realization of the physical Stein calculation and packed signed divergence. Proofs adapted from the project's VisitGaussianClockNative, VisitGaussianClockIdent and VisitGaussianFixedCenter; their legacy aggregate modules do not mix with the canonical source. -/
namespace ColdStartV13.VisitCoefficientActualAngular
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
end ColdStartV13.VisitCoefficientActualAngular
namespace ColdStartV13.VisitCoefficientActualAngular
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularProductDiv
open private ColdStartV13.ClockFittedAllSlots.basisDir_sum_local from ColdStartV13.ClockFittedAllSlots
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
end ColdStartV13.VisitCoefficientActualAngular
namespace ColdStartV13.VisitCoefficientActualAngular
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift ColdStartV13.SignedAngularProductDiv
open ColdStartV13.ClockFittedAllSlots
open private ColdStartV13.ClockFittedAllSlots.basisDir_sum_local from ColdStartV13.ClockFittedAllSlots
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "Z"=>V (Bool×ι)
local notation "J"=>V (Option Bool×ι)
def cut:Z→L[ℝ](E×E):=(projectBlock false).prod (projectBlock true)
def join:(E×E)→L[ℝ]Z:=(includeBlock false).comp (ContinuousLinearMap.fst ℝ E E)+(includeBlock true).comp (ContinuousLinearMap.snd ℝ E E)
omit [DecidableEq ι] in
theorem cut_join (p:E×E):cut (join p)=p:=by
  apply Prod.ext <;> apply PiLp.ext <;> intro i <;> simp [cut,join,projectBlock,includeBlock]
omit [DecidableEq ι] in
theorem join_cut (z:Z):join (cut z)=z:=by
  apply PiLp.ext;intro i;rcases i with ⟨b,j⟩;cases b <;> simp [cut,join,projectBlock,includeBlock]

def twoCoordinates: (Bool×ι)↪(Option Bool×ι):=⟨fun p=>(some p.1,p.2),by intro a b h;exact Prod.ext (Option.some.inj (congrArg (Prod.fst (α:=Option Bool) (β:=ι)) h)) (congrArg (Prod.snd (α:=Option Bool) (β:=ι)) h)⟩
def twoBlocks:W→L[ℝ]J:=(includeBlock (some false)).comp (projectBlock false)+(includeBlock (some true)).comp (projectBlock true)
theorem twoBlocks_basis (p:Bool×ι):twoBlocks (basisDir p)=basisDir (twoCoordinates p):=by
  change twoBlocks (basisDir p)=basisDir (some p.1,p.2)
  apply PiLp.ext;intro j
  rcases p with ⟨b,i⟩;rcases j with ⟨c,k⟩
  cases b <;> cases c with
  | none=>simp [twoBlocks,basisDir,EuclideanSpace.single]
  | some c=>cases c <;> simp [twoBlocks,basisDir,EuclideanSpace.single,Prod.ext_iff]
theorem dM (M:E→E→L[ℝ]E) (b:E→E) (v:(E×E)→E×E) (hv:ContDiff ℝ 1 v)
    (he:∀ z,v z=(M z.1 z.2,b z.1)) (i j:ι):Differentiable ℝ (fun y=>entry (M y) i j):=by
  let f:=coord (false,i) ∘ v ∘ (fun y:E=>(y,basisDir j))
  have hf:ContDiff ℝ 1 f:=(coord_contDiff _).comp (hv.comp (contDiff_id.prodMk contDiff_const))
  have e:f=fun y=>entry (M y) i j:=by funext y;simp [f,he,coord,entry]
  rw [←e];exact hf.differentiable_one

theorem actual_velocity (M:E→E→L[ℝ]E) (b:E→E) (v:E×E→E×E) (hv:ContDiff ℝ 1 v)
    (he:∀z,v z=(M z.1 z.2,b z.1))
    (stat:∀ f:E×E→ℝ,ContDiff ℝ 1 f→HasCompactSupport f→∫z,fderiv ℝ f z (v z) ∂γ₂ ι=0) (z:Z) :
    join (v (cut z))=∑j,divergence (skew M j) z • basisDir j := by
  let u:Z:=WithLp.toLp 2 (fun j=>divergence (skew M j) z)
  have h: (∑ j,divergence (skew M j) z • basisDir j)=u:=ColdStartV13.ClockFittedAllSlots.basisDir_sum_local u
  rw [h,he]
  apply PiLp.ext
  rintro ⟨j,k⟩
  have hh:=skew_div M (dM M b v hv he) z k
  cases j
  · change join _ (false,k)=divergence (skew M (false,k)) z
    rw [hh.1];simp [join,cut,includeBlock]
  · change join _ (true,k)=divergence (skew M (true,k)) z
    rw [hh.2,column M b v hv he stat];simp [join,cut,includeBlock]
end
end ColdStartV13.VisitCoefficientActualAngular
#print axioms ColdStartV13.VisitCoefficientActualAngular.actual_velocity

