import ColdStartV13.V13SignedAngularAdjointRegularity
open Set Filter
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularFiberContinuity
noncomputable section
variable {A X Y Z:Type*} [TopologicalSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A family is C¹ in the noise variable and its first derivative is
continuous jointly with the compact path parameter. -/
structure FiberC1 (F:A→X→Y) : Prop where
  value : Continuous (fun p:A×X=>F p.1 p.2)
  smooth : ∀u,Differentiable ℝ (F u)
  first : Continuous (fun p:A×X=>fderiv ℝ (F p.1) p.2)

theorem FiberC1.comp {F:A→X→Y} {G:A→Y→Z} (hF:FiberC1 F) (hG:FiberC1 G) :
    FiberC1 (fun u x=>G u (F u x)):=by
  have hV:Continuous (fun p:A×X=>(p.1,F p.1 p.2)):=continuous_fst.prodMk hF.value
  refine ⟨hG.value.comp hV,fun u=>(hG.smooth u).comp (hF.smooth u),?_⟩
  have he(p:A×X):fderiv ℝ (fun x=>G p.1 (F p.1 x)) p.2=
      (fderiv ℝ (G p.1) (F p.1 p.2)).comp (fderiv ℝ (F p.1) p.2):=
    ((hG.smooth p.1 (F p.1 p.2)).hasFDerivAt.comp p.2 (hF.smooth p.1 p.2).hasFDerivAt).fderiv
  simp_rw [he]
  exact (hG.first.comp hV).clm_comp hF.first

theorem FiberC1.post {F:A→X→Y} (hF:FiberC1 F) (L:Y→L[ℝ]Z) :
    FiberC1 (fun u x=>L (F u x)):=by
  apply hF.comp (G:=fun _=>L)
  refine ⟨L.continuous.comp continuous_snd,fun _=>L.differentiable,?_⟩
  simp_rw [L.fderiv]
  exact continuous_const

theorem FiberC1.add {F G:A→X→Y} (hF:FiberC1 F) (hG:FiberC1 G) :
    FiberC1 (fun u x=>F u x+G u x):=by
  refine ⟨hF.value.add hG.value,fun u=>(hF.smooth u).add (hG.smooth u),?_⟩
  have he(p:A×X):fderiv ℝ (fun x=>F p.1 x+G p.1 x) p.2=
      fderiv ℝ (F p.1) p.2+fderiv ℝ (G p.1) p.2:=
    ((hF.smooth p.1 p.2).hasFDerivAt.add (hG.smooth p.1 p.2).hasFDerivAt).fderiv
  simp_rw [he]
  exact hF.first.add hG.first

theorem FiberC1.sub {F G:A→X→Y} (hF:FiberC1 F) (hG:FiberC1 G) :
    FiberC1 (fun u x=>F u x-G u x):=by
  simpa only [neg_apply,ContinuousLinearMap.id_apply,sub_eq_add_neg] using
    hF.add (hG.post (-(ContinuousLinearMap.id ℝ Y)))

theorem FiberC1.pathOnly (f:A→Y) (h:Continuous f) : FiberC1 (fun u (_:X)=>f u):=by
  refine ⟨h.comp continuous_fst,fun _=>differentiable_const _,?_⟩
  have he(p:A×X):fderiv ℝ (fun (_:X)=>f p.1) p.2=0:=(hasFDerivAt_const _ _).fderiv
  simp_rw [he]
  exact continuous_const

theorem FiberC1.spatialOnly (f:X→Y) (h:ContDiff ℝ 1 f) : FiberC1 (fun (_:A) x=>f x):=
  ⟨h.continuous.comp continuous_snd,fun _=>h.differentiable one_ne_zero,
    (h.fderiv_right (m:=0) (by norm_num)).continuous.comp continuous_snd⟩

theorem FiberC1.prodMk {F:A→X→Y} {G:A→X→Z} (hF:FiberC1 F) (hG:FiberC1 G) :
    FiberC1 (fun u x=>(F u x,G u x)):=by
  refine ⟨hF.value.prodMk hG.value,fun u=>(hF.smooth u).prodMk (hG.smooth u),?_⟩
  have he(p:A×X):fderiv ℝ (fun x=>(F p.1 x,G p.1 x)) p.2=
      (fderiv ℝ (F p.1) p.2).prod (fderiv ℝ (G p.1) p.2):=
    ((hF.smooth p.1 p.2).hasFDerivAt.prodMk (hG.smooth p.1 p.2).hasFDerivAt).fderiv
  simp_rw [he]
  let P: ((X→L[ℝ]Y)×(X→L[ℝ]Z)) ≃L[ℝ] (X→L[ℝ](Y×Z)):=ContinuousLinearMap.prodL ℝ
  exact P.continuous.comp (hF.first.prodMk hG.first)

theorem FiberC1.continuousFun (F:X→C(UnitInterval,Y)) (hF:ContDiff ℝ 1 F)
    [FiniteDimensional ℝ X] :
    FiberC1 (fun (u:UnitInterval) x=>F x u):=by
  refine ⟨continuous_eval.comp ((hF.continuous.comp continuous_snd).prodMk continuous_fst),
    fun u=>((ContinuousMap.evalCLM ℝ u):C(UnitInterval,Y)→L[ℝ]Y).differentiable.comp
      (hF.differentiable one_ne_zero),?_⟩
  have he(u:UnitInterval)(x:X): fderiv ℝ (fun x=>F x u) x=
      ((ContinuousMap.evalCLM ℝ u):C(UnitInterval,Y)→L[ℝ]Y).comp (fderiv ℝ F x):=
    ((((ContinuousMap.evalCLM ℝ u):C(UnitInterval,Y)→L[ℝ]Y)).hasFDerivAt.comp x
      (hF.differentiable one_ne_zero x).hasFDerivAt).fderiv
  apply continuous_clm_apply.mpr
  intro v
  simp_rw [he]
  exact continuous_eval.comp
    ((((hF.fderiv_right (m:=0) (by norm_num)).continuous.comp continuous_snd).clm_apply continuous_const).prodMk continuous_fst)
theorem FiberC1.postOn {F:A→X→Y} (hF:FiberC1 F) (G:Y→Z) {S:Set Y} (hS:IsOpen S)
    (hG:ContDiffOn ℝ 1 G S) (hMem:∀p:A×X,F p.1 p.2∈S) :
    FiberC1 (fun u x=>G (F u x)):=by
  have hs(p:A×X):DifferentiableAt ℝ G (F p.1 p.2):=
    (hG.contDiffAt (hS.mem_nhds (hMem p))).differentiableAt one_ne_zero
  refine ⟨hG.continuousOn.comp_continuous hF.value hMem,fun u x=>(hs (u,x)).comp x (hF.smooth u x),?_⟩
  have he(p:A×X):fderiv ℝ (fun x=>G (F p.1 x)) p.2=
      (fderiv ℝ G (F p.1 p.2)).comp (fderiv ℝ (F p.1) p.2):=
    ((hs p).hasFDerivAt.comp p.2 (hF.smooth p.1 p.2).hasFDerivAt).fderiv
  simp_rw [he]
  exact (((hG.fderiv_of_isOpen (m:=0) hS (by norm_num)).continuousOn).comp_continuous hF.value hMem).clm_comp hF.first

theorem FiberC1.curryEval {F:X→C(UnitInterval,Y)} (hF:ContDiff ℝ 2 F)
    [FiniteDimensional ℝ X] :
    FiberC1 (fun (u:UnitInterval) x=>fderiv ℝ (fun x=>F x u) x):=by
  let R:=fun (v:X) (x:X)=>fderiv ℝ F x v
  have hR(v:X):ContDiff ℝ 1 (R v):=
    (hF.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have he(u:UnitInterval)(x:X)(v:X): fderiv ℝ (fun x=>F x u) x v=R v x u:=by
    have hd := ((((ContinuousMap.evalCLM ℝ u):C(UnitInterval,Y)→L[ℝ]Y)).hasFDerivAt.comp x
      (hF.differentiable (by norm_num) x).hasFDerivAt).fderiv
    exact congrArg (fun L:X→L[ℝ]Y=>L v) hd
  have hs(u:UnitInterval):ContDiff ℝ 1 (fun x=>fderiv ℝ (fun x=>F x u) x):=by
    have heq:(fun x=>fderiv ℝ (fun x=>F x u) x)=
        (fun x=>((ContinuousMap.evalCLM ℝ u):C(UnitInterval,Y)→L[ℝ]Y).comp (fderiv ℝ F x)):=by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      exact he u x v
    rw [heq]
    exact contDiff_const.clm_comp (hF.fderiv_right (m:=1) (by norm_num))
  refine ⟨?_,fun u=>(hs u).differentiable one_ne_zero,?_⟩
  · apply continuous_clm_apply.mpr
    intro v
    simp_rw [he]
    exact (FiberC1.continuousFun (R v) (hR v)).value
  · apply continuous_clm_apply.mpr
    intro v
    apply continuous_clm_apply.mpr
    intro w
    have he₂(u:UnitInterval)(x:X):
        fderiv ℝ (fun x=>fderiv ℝ (fun x=>F x u) x) x v w=
        fderiv ℝ (fun x=>R w x u) x v :=by
      let L: (X→L[ℝ]Y)→L[ℝ]Y:=ContinuousLinearMap.apply ℝ Y w
      have hhh:= (L.hasFDerivAt.comp x ((hs u).differentiable one_ne_zero x).hasFDerivAt).fderiv
      have heq : (L ∘ fun x=>fderiv ℝ (fun x=>F x u) x) = fun x=>R w x u := funext fun x=>he u x w
      rw [heq] at hhh
      exact (congrArg (fun D:X→L[ℝ]Y=>D v) hhh).symm
    simp_rw [he₂]
    exact ((FiberC1.continuousFun (R w) (hR w)).first).clm_apply continuous_const

theorem FiberC1.clmComp {Z₁:Type*} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    {L:A→X→Z→L[ℝ]Z₁} {M:A→X→Y→L[ℝ]Z} (hL:FiberC1 L) (hM:FiberC1 M) :
    FiberC1 (fun u x=>(L u x).comp (M u x)):=by
  let F: ((Z→L[ℝ]Z₁)×(Y→L[ℝ]Z))→Y→L[ℝ]Z₁:=fun p=>p.1.comp p.2
  have hF:ContDiff ℝ 1 F:=by
    exact contDiff_fst.clm_comp contDiff_snd
  exact (hL.prodMk hM).comp (FiberC1.spatialOnly F hF)

theorem FiberC1.reparam {B:Type*} [TopologicalSpace B]
    {F:A→X→Y} (hF:FiberC1 F) (t:B→A) (ht:Continuous t) :
    FiberC1 (fun u x=>F (t u) x):=
  ⟨hF.value.comp ((ht.comp continuous_fst).prodMk continuous_snd),fun u=>hF.smooth (t u),
   hF.first.comp ((ht.comp continuous_fst).prodMk continuous_snd)⟩

theorem FiberC1.inverse {F:A→X→Y→L[ℝ]Z} [CompleteSpace Y] (hF:FiberC1 F)
    (hi:∀u x,(F u x).IsInvertible) : FiberC1 (fun u x=>(F u x).inverse):=by
  let S: Set (Y→L[ℝ]Z):={L | L.IsInvertible}
  have hS:IsOpen S:=ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hC:ContDiffOn ℝ 1 (fun L:Y→L[ℝ]Z=>L.inverse) S:=
    fun L hL=>(show L.IsInvertible from hL).contDiffAt_map_inverse.contDiffWithinAt
  exact hF.postOn _ hS hC (fun p=>hi p.1 p.2)

end
end ColdStartV13.SignedAngularFiberContinuity
#print axioms ColdStartV13.SignedAngularFiberContinuity.FiberC1.continuousFun

