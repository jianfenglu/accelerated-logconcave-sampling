import ColdStartV13.V13SignedAngularFieldPreludeBundle

section
-- Module fragment full_coefficient_update
open Set Filter
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.ClockMatrixInverse ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.SignedAngularPhysicalGradRead ColdStartV13.SignedAngularActualCommutator
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul ColdStartV13.GaussianSobolevGrowth.div_smooth from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularFullCoefficientUpdate
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "N"=>Bool×ι
local notation "K"=>Option Bool×ι
local notation "W"=>V N
local notation "X"=>V K

def selectNoise (p:X):W:=WithLp.toLp 2 (fun n:N=>p (twoCoordinates n))

omit [DecidableEq ι] in
theorem pull_of_point (p:X):pull (projectBlock none p) (selectNoise p)=p:=by
  apply PiLp.ext
  intro k
  rcases k with ⟨b,i⟩
  cases b with
  | none=>simp [pull,twoBlocks,includeBlock_apply,projectBlock_apply]
  | some b=>
    change pull (projectBlock none p) (selectNoise p) (twoCoordinates (b,i))=_
    rw [pull_coord]
    rfl

theorem div_from_original_slice (A:Mat K) (hA:Smooth A) (x:E) (z:W) (i:K):
    divergence (zeroCenter (noiseRow A i)) (pull x z)=
      divergence (fun k w=>A i (twoCoordinates k) (pull x w)) z:=
  true_divergence_restriction x z (noiseRow A i) (fun k=>(hA _ _).differentiable (by simp) (pull x z))

/-- The original vector identity ∂zQ=ρ² δ_Z F_* on all physical
two-noise slices gives the full augmented derivative identity for
B=DQ, with no Gaussian law or derivative in the center slot added. -/
theorem update_full_B (ρ:ℝ) (Q:ℝ×X→X) (t:ℝ) (A:Mat K) (hA:Smooth A)
    (hQ:∀p:X,ContDiffAt ℝ 2 Q (t,p))
    (H:∀ (x:E) (z:W) (i:K),deriv (fun t=>Q (t,pull x z) i) t=
      ρ^2*divergence (fun k w=>A i (twoCoordinates k) (pull x w)) z):
    ∀ (p:X) (i j:K),deriv (fun t=>partialD j (fun w=>Q (t,w) i) p) t=
      actualGradDiv ρ A i j p:=by
  intro p i j
  let f:ℝ×X→ℝ:=(EuclideanSpace.proj i) ∘ Q
  have hF:ContDiffAt ℝ 2 f (t,p):=(EuclideanSpace.proj i).contDiff.contDiffAt.comp _ (hQ p)
  have hE:(fun w=>deriv (fun t=>f (t,w)) t)=
      (fun w=>ρ^2*divergence (zeroCenter (noiseRow A i)) w):=by
    funext w
    have L:=H (projectBlock none w) (selectNoise w) i
    rw [←div_from_original_slice A hA] at L
    rw [pull_of_point] at L
    change deriv (fun t=>Q (t,w) i) t=_
    exact L
  change deriv (fun t=>fderiv ℝ (fun w=>f (t,w)) p (basisDir j)) t=_
  rw [←swap_seed f t p (basisDir j) hF,hE]
  have hS(k:K):ContDiff ℝ ∞ (zeroCenter (noiseRow A i) k):=by
    rcases k with ⟨b,d⟩
    cases b <;> first | exact contDiff_const | exact hA _ _
  have hD:ContDiff ℝ ∞ (divergence (zeroCenter (noiseRow A i))):=
    ColdStartV13.GaussianSobolevGrowth.div_smooth _ hS
  have hd:=hD.differentiable (by simp) p
  change partialD j (fun w=>ρ^2*divergence (zeroCenter (noiseRow A i)) w) p=_
  rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul j p hd]
  unfold actualGradDiv
  rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul j p hd]
  ring

end
end ColdStartV13.SignedAngularFullCoefficientUpdate
#print axioms ColdStartV13.SignedAngularFullCoefficientUpdate.update_full_B

end

section
-- Module fragment physical_grad_tape
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ImplicitRowVolterra ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularTwoLeg
open ColdStartV13.SignedAngularAtomicQual ColdStartV13.SignedAngularSpatialRead
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularGradTape
open ColdStartV13.SignedAngularLocalizedAtoms ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.SignedAngularPhysicalGradRead
open private ColdStartV13.GaussianSobolevGrowth.partial_smooth ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularPhysicalGradTape
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "K"=>Option Bool×ι
local notation "N"=>Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

def EAt (b:Bool) (u:UnitInterval):P→L[ℝ]Op:=
  (ContinuousMap.evalCLM ℝ u).comp (if b then ContinuousLinearMap.snd ℝ Path Path else ContinuousLinearMap.fst ℝ Path Path)

def pairedConst (A:Op):P:=(constPath A,constPath A)

def entryA (b:Bool) (u:UnitInterval) (i j:K):P→L[ℝ]ℝ:=
  (entryCLM i j).comp (EAt b u)

omit [DecidableEq ι] in
theorem eval_paired_const (b:Bool) (u:UnitInterval) (A:Op):EAt b u (pairedConst A)=A:=by
  cases b <;> rfl

omit [DecidableEq ι] in
theorem eval_mul (b:Bool) (u:UnitInterval) (A B:P):EAt b u (A*B)=(EAt b u A).comp (EAt b u B):=by
  cases b <;> rfl

def scoreCLM (i:N):ℝ×X→L[ℝ]P :=
  ((EuclideanSpace.proj (twoCoordinates i):X→L[ℝ]ℝ).smulRight (1:P)).comp (ContinuousLinearMap.snd ℝ ℝ X)

def score {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}
    (i:N):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
  ⟨scoreCLM i,by
    change ContDiffOn ℝ ∞ (fun p:ℝ×X=>p.2 (twoCoordinates i) • (1:P)) chartDomain
    have hl:ContDiff ℝ ∞ (fun p:ℝ×X=>p.2 (twoCoordinates i)):=
      ((EuclideanSpace.proj (twoCoordinates i)):X→L[ℝ]ℝ).contDiff.comp contDiff_snd
    have hc:ContDiff ℝ ∞ (fun _ : ℝ×X=>(1:P)):=contDiff_const
    exact (hl.smul hc).contDiffOn⟩

def Rcol {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (i:N) (j:K):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=timeConstant (R:=P) (S:=chartDomain) (pairedConst (ι:=ι) (rankEntry (twoCoordinates i) j))
def scale {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (ρ:ℝ):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=timeConstant (R:=P) (S:=chartDomain) (ρ^2 • (1:P))

def G {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (ρ:ℝ):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
  gradDiv hS (scale ρ) (fun i:N=>((0:ℝ),basisDir (twoCoordinates i))) (fun j:K=>((0:ℝ),basisDir j)) score Rcol

theorem readEntry {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (b:Bool) (u:UnitInterval) (z:ℝ) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (a c:K) (w:X):
    entryA b u a c (U (z,w))=viewAt z U b u a c w:=by
  cases b <;> rfl

def entryEval {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (b:Bool) (u:UnitInterval) (z:ℝ) (w:X) (a c:K):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+ℝ :=
  { toFun:=fun U=>entryA b u a c (U (z,w)),
    map_zero':=by
      change entryA b u a c (0:P)=0
      exact (entryA b u a c).map_zero,
    map_add':=fun U V=>by
      change entryA b u a c (U (z,w)+V (z,w))=_
      exact (entryA b u a c).map_add (U (z,w)) (V (z,w)) }

omit [DecidableEq ι] in
theorem score_eval {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (i:N) (b:Bool) (u:UnitInterval) (z:ℝ) (w:X):
    EAt b u ((score i:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (z,w))=w (twoCoordinates i) • ContinuousLinearMap.id ℝ X:=by
  change EAt b u (w (twoCoordinates i) • (1:P))=_
  rw [(EAt b u).map_smul]
  cases b <;> rfl

omit [DecidableEq ι] in
theorem eval_scale {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (ρ:ℝ) (b:Bool) (u:UnitInterval) (z:ℝ) (w:X):
    EAt b u ((scale ρ:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (z,w))=ρ^2 • ContinuousLinearMap.id ℝ X:=by
  cases b <;> rfl

theorem entry_scale_mul {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}
    (ρ:ℝ) (b:Bool) (u:UnitInterval) (z:ℝ) (w:X) (i j:K)
    (U:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):
    entryEval (chartDomain:=chartDomain) b u z w i j
      (scale (chartDomain:=chartDomain) ρ*U)=
      ρ^2*entryEval (chartDomain:=chartDomain) b u z w i j U:=by
  change entryCLM i j (EAt b u ((scale (chartDomain:=chartDomain) ρ).val (z,w)*U.val (z,w)))=
    ρ^2*entryCLM i j (EAt b u (U.val (z,w)))
  (rw [eval_mul,eval_scale (chartDomain:=chartDomain) ρ b u z w,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.id_comp,(entryCLM i j).map_smul]; rfl)

set_option maxHeartbeats 420000 in
theorem read_graded_div {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (ρ z:ℝ) (hs:∀w:X,(z,w)∈chartDomain) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (b:Bool) (u:UnitInterval):
    viewAt z ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U) b u=actualGradDiv ρ (viewAt z U b u):=by
  classical
  funext a c w
  let L:=entryA b u a c
  let M:=viewAt z U b u
  let PIn:=fun i:N=>((0:ℝ),basisDir (twoCoordinates i))
  let POut:=fun j:K=>((0:ℝ),basisDir j)
  let Q:N→(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=fun i:N=>(score (ι:=ι) (chartDomain:=chartDomain)) i*U-D hS (PIn i) U
  let T:N→K→(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=fun (i:N) (j:K)=>D hS (POut j) (Q i*(Rcol (ι:=ι) (chartDomain:=chartDomain)) i j)
  rw [←readEntry b u z ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U) a c w]
  change (entryEval (ι:=ι) (chartDomain:=chartDomain)) b u z w a c ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U)=_
  have X₀:(G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U=(scale (ι:=ι) (chartDomain:=chartDomain)) ρ*∑i:N,∑j:K,T i j:=
    gradDiv_read hS ((scale (ι:=ι) (chartDomain:=chartDomain)) ρ) PIn POut (score (ι:=ι) (chartDomain:=chartDomain)) (Rcol (ι:=ι) (chartDomain:=chartDomain)) U
  rw [X₀]
  rw [entry_scale_mul (chartDomain:=chartDomain) ρ b u z w a c]
  let ev : (ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+ℝ :=
    entryEval (ι:=ι) (chartDomain:=chartDomain) b u z w a c
  have hInner(i:N):ev (∑j:K,T i j)=∑j:K,ev (T i j):=
    map_sum ev (T i) Finset.univ
  have hOuter:ev (∑i:N,∑j:K,T i j)=∑i:N,ev (∑j:K,T i j):=
    map_sum ev (fun i:N=>∑j:K,T i j) Finset.univ
  change ρ^2*ev (∑i:N,∑j:K,T i j)=_
  rw [hOuter]
  simp_rw [hInner]
  have hQ(i:N)(w:X):
      entryA b u a (twoCoordinates i) (Q i (z,w))=
        w (twoCoordinates i)*M a (twoCoordinates i) w-partialD (twoCoordinates i) (M a (twoCoordinates i)) w:=by
    let L₁:=entryA b u a (twoCoordinates i)
    change L₁ (((score (ι:=ι) (chartDomain:=chartDomain)) i*U-D hS (PIn i) U) (z,w))=_
    rw [show (((score (ι:=ι) (chartDomain:=chartDomain)) i*U-D hS (PIn i) U) (z,w))=((score (ι:=ι) (chartDomain:=chartDomain)) i) (z,w)*U (z,w)-(D hS (PIn i) U) (z,w) from rfl,map_sub]
    have hRead (v:X): L₁ (U (z,v))=M a (twoCoordinates i) v:=
      readEntry b u z U a (twoCoordinates i) v
    have hmul:L₁ (((score (ι:=ι) (chartDomain:=chartDomain)) i) (z,w)*U (z,w))=w (twoCoordinates i)*M a (twoCoordinates i) w:=by
      have hM : L₁ (((score (ι:=ι) (chartDomain:=chartDomain)) i) (z,w)*U (z,w))=w (twoCoordinates i)*L₁ (U (z,w)):=by
        unfold L₁ entryA
        rw [ContinuousLinearMap.comp_apply,eval_mul,score_eval,ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.id_comp,map_smul]
        rfl
      rw [hM,hRead]
    have hE:(fun v:X=>L₁ (U (z,v)))=M a (twoCoordinates i):=funext hRead
    rw [hmul,full_spatial_read (ι:=ι) (R:=P) hS U L₁ z w (hs w) (twoCoordinates i),hE]
  have hRank(i:N)(j:K):
      (fun w=>L ((Q i*(Rcol (ι:=ι) (chartDomain:=chartDomain)) i j) (z,w)))=
        fun w=>if c=j then w (twoCoordinates i)*M a (twoCoordinates i) w-
          partialD (twoCoordinates i) (M a (twoCoordinates i)) w else 0:=by
    funext w
    change L (Q i (z,w)*(Rcol (ι:=ι) (chartDomain:=chartDomain)) i j (z,w))=_
    unfold L entryA
    rw [ContinuousLinearMap.comp_apply,eval_mul]
    change (EAt b u (Q i (z,w))).comp (EAt b u (pairedConst (rankEntry (twoCoordinates i) j))) (basisDir c) a=_
    rw [eval_paired_const,column_product]
    by_cases h:c=j
    · simp only [ite_eq_left h]
      change entryA b u a (twoCoordinates i) (Q i (z,w))=_
      exact hQ i w
    · simp only [ite_eq_right h]
  have ht(i:N)(j:K):(entryEval (ι:=ι) (chartDomain:=chartDomain)) b u z w a c (T i j)=
      if c=j then partialD c (fun w=>w (twoCoordinates i)*M a (twoCoordinates i) w-
        partialD (twoCoordinates i) (M a (twoCoordinates i)) w) w else 0:=by
    let A₀ : ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain :=
      Q i*(Rcol (ι:=ι) (chartDomain:=chartDomain)) i j
    have hf:L ((D (R:=P) hS ((0:ℝ),basisDir j) A₀).val (z,w))=
        partialD j (fun v:X=>L (A₀.val (z,v))) w:=
      full_spatial_read (ι:=ι) (R:=P) hS A₀ L z w (hs w) j
    have hr:(fun v:X=>L (A₀.val (z,v)))=
        fun v=>if c=j then v (twoCoordinates i)*M a (twoCoordinates i) v-
          partialD (twoCoordinates i) (M a (twoCoordinates i)) v else 0:=hRank i j
    change L ((D (R:=P) hS ((0:ℝ),basisDir j) A₀).val (z,w))=_
    rw [hf,hr]
    by_cases h:c=j
    · subst j
      simp only [ite_true]
    · simp [h,partialD]
  change ρ^2*(∑i:N,∑j:K,
      entryEval (ι:=ι) (chartDomain:=chartDomain) b u z w a c (T i j))=_
  simp_rw [ht]
  simp only [Fintype.sum_ite_eq]
  -- The final finite sum is exactly δ on the padded noise field.
  -- Each center summand is zero; distribute the final spatial derivative.
  unfold actualGradDiv
  let F₀:=fun i:N=>fun p:X=>p (twoCoordinates i)*M a (twoCoordinates i) p-
    partialD (twoCoordinates i) (M a (twoCoordinates i)) p
  have hRaw:∀i j:K,ContDiff ℝ ∞ (M i j):=by
    intro i j
    have HF:ContDiff ℝ ∞ (fun w:X=>U (z,w)):=
      contDiff_iff_contDiffAt.mpr fun w=>(smoothAt hS U (hs w)).comp w (contDiffAt_const.prodMk contDiffAt_id)
    have hE:(fun v:X=>entryA b u i j (U (z,v)))=M i j:=
      funext fun v=>readEntry b u z U i j v
    rw [←hE]
    exact (entryA b u i j).contDiff.comp HF
  have hf(i:N):ContDiff ℝ ∞ (F₀ i):=by
    exact ((EuclideanSpace.proj (twoCoordinates i)).contDiff.mul (hRaw a _)).sub
      (ColdStartV13.GaussianSobolevGrowth.partial_smooth (hRaw a _) _)
  have hDiv:divergence (zeroCenter (noiseRow M a))=(fun p=>∑i:N,F₀ i p):=by
    funext p
    simp only [divergence,Fintype.sum_prod_type,Fintype.sum_option]
    have hNone:∑i:ι,adjoint (none,i) (zeroCenter (noiseRow M a) (none,i)) p=0:=by
      simp [adjoint,zeroCenter,partialD]
    (rw [hNone,zero_add]; rfl)
  rw [hDiv]
  have hhSumEq:DifferentiableAt ℝ (fun p:X=>∑i:N,F₀ i p) w:=by
    have hSmooth:ContDiff ℝ ∞ (fun p:X=>∑i:N,F₀ i p):=
      ContDiff.sum (s:=Finset.univ) (fun i _=>hf i)
    exact hSmooth.differentiable (by simp) w
  rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul c w hhSumEq]
  have hsum:partialD c (fun p:X=>∑i:N,F₀ i p) w=∑i:N,partialD c (F₀ i) w:=by
    unfold partialD
    rw [fderiv_fun_sum (u:=Finset.univ) (fun i _=>(hf i).differentiable (by simp) w)]
    let E:(X→L[ℝ]ℝ)→+ℝ:=
      (ContinuousLinearMap.apply ℝ ℝ (basisDir c)).toAddMonoidHom
    change E (∑i:N,fderiv ℝ (F₀ i) w)=∑i:N,E (fderiv ℝ (F₀ i) w)
    exact map_sum E (fun i:N=>fderiv ℝ (F₀ i) w) Finset.univ
  rw [hsum]
  ring

end
end ColdStartV13.SignedAngularPhysicalGradTape
#print axioms ColdStartV13.SignedAngularPhysicalGradTape.readEntry
#print axioms ColdStartV13.SignedAngularPhysicalGradTape.score_eval
#print axioms ColdStartV13.SignedAngularPhysicalGradTape.read_graded_div

end

