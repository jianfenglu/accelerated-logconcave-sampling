import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.V13OrderedGainGeometry
import ColdStartV13.ImplicitRowVolterra
import ColdStartV13.V13SignedAngularPackedObservation
import ColdStartV13.V13SignedAngularJointTape
import ColdStartV13.V13SignedAngularOriginalInverseBank

section
-- Module fragment leg_view
open Set MeasureTheory
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularTwoLeg
namespace ColdStartV13.SignedAngularLegView
noncomputable section
variable {R:Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
local notation "Path"=>C(UnitInterval,R)
local notation "P"=>Path×Path

def firstLeg : C(UnitInterval,UnitInterval):=by
  have hp(u:UnitInterval):(u:ℝ)/2∈Icc (0:ℝ) 1:=by
    constructor <;> linarith only [u.2.1,u.2.2]
  exact ⟨fun u=>⟨(u:ℝ)/2,hp u⟩,(continuous_subtype_val.div_const 2).subtype_mk hp⟩

def secondLeg : C(UnitInterval,UnitInterval):=by
  have hp(u:UnitInterval):(1/2:ℝ)+(u:ℝ)/2∈Icc (0:ℝ) 1:=by
    constructor <;> linarith only [u.2.1,u.2.2]
  exact ⟨fun u=>⟨1/2+(u:ℝ)/2,hp u⟩,(continuous_const.add (continuous_subtype_val.div_const 2)).subtype_mk hp⟩

def onLegs:Path→L[ℝ]P:=
  (ContinuousMap.compCLM ℝ R firstLeg).prod (ContinuousMap.compCLM ℝ R secondLeg)

omit [CompleteSpace R] in
theorem first_leg_extend (F:Path) {s:ℝ} (hs:s∈Icc (0:ℝ) 1):
    ImplicitRowVolterra.extend ((onLegs F).1) s=ImplicitRowVolterra.extend F (s/2):=by
  have hs':s/2∈Icc (0:ℝ) 1:=by constructor <;> linarith [hs.1,hs.2]
  simp only [ImplicitRowVolterra.extend,ContinuousMap.coe_IccExtend,Set.IccExtend,Function.comp_apply,
    projIcc_of_mem zero_le_one hs,projIcc_of_mem zero_le_one hs']
  rfl

omit [CompleteSpace R] in
theorem second_leg_extend (F:Path) {s:ℝ} (hs:s∈Icc (0:ℝ) 1):
    ImplicitRowVolterra.extend ((onLegs F).2) s=ImplicitRowVolterra.extend F (1/2+s/2):=by
  have hs':1/2+s/2∈Icc (0:ℝ) 1:=by constructor <;> linarith [hs.1,hs.2]
  simp only [ImplicitRowVolterra.extend,ContinuousMap.coe_IccExtend,Set.IccExtend,Function.comp_apply,
    projIcc_of_mem zero_le_one hs,projIcc_of_mem zero_le_one hs']
  rfl

omit [CompleteSpace R] in
theorem integral_first (F:Path) (u:UnitInterval):
    (1/2:ℝ) • (∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend ((onLegs F).1) s)=
      ∫s in (0:ℝ)..((u:ℝ)/2),ImplicitRowVolterra.extend F s:=by
  have E:(∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend ((onLegs F).1) s)=
      ∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend F (s*(1/2:ℝ)):=by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le u.2.1] at hs
    simpa only [div_eq_mul_inv,one_mul] using first_leg_extend F ⟨hs.1,hs.2.trans u.2.2⟩
  rw [E,intervalIntegral.smul_integral_comp_mul_right]
  norm_num [div_eq_mul_inv]

omit [CompleteSpace R] in
theorem integral_second (F:Path) (u:UnitInterval):
    (1/2:ℝ) • (∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend ((onLegs F).2) s)=
      ∫s in (1/2:ℝ)..(1/2+(u:ℝ)/2),ImplicitRowVolterra.extend F s:=by
  have E:(∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend ((onLegs F).2) s)=
      ∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend F (1/2+(1/2:ℝ)*s):=by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le u.2.1] at hs
    rw [second_leg_extend F ⟨hs.1,hs.2.trans u.2.2⟩]
    congr 1
    ring
  rw [E,intervalIntegral.smul_integral_comp_add_mul]
  congr 1
  · ring
  · ring

end
end ColdStartV13.SignedAngularLegView
#print axioms ColdStartV13.SignedAngularLegView.integral_first
#print axioms ColdStartV13.SignedAngularLegView.integral_second

end

section
-- Module fragment literal_leg_kernel
open Set MeasureTheory
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
namespace ColdStartV13.SignedAngularLiteralLegKernel
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "Path"=>C(UnitInterval,E)

omit [CompleteSpace E] in
/-- The two original gain indicators give actual physical intervals,
including an arbitrary prefix and the zero-length unavailable leg. -/
theorem vertical_kernel (t θ:ℝ) (q:Path) (u:UnitInterval):
    prefixCLM (V13OrderedGainGeometry.slope t θ true) (slope_integrable t θ true) q u=
      (2*θ) • (∫s in (0:ℝ)..(min (u:ℝ) (1/2)),ImplicitRowVolterra.extend q s):=by
  rw [prefixCLM_apply]
  have hE:(fun s:ℝ=>V13OrderedGainGeometry.slope t θ true s • ImplicitRowVolterra.extend q s)=
      (Icc (0:ℝ) (1/2)).indicator (fun s=>(2*θ) • ImplicitRowVolterra.extend q s):=by
    funext s
    change ((Icc (0:ℝ) (1/2)).indicator (fun _=>(2*θ)) s) • ImplicitRowVolterra.extend q s=_
    by_cases hs:s∈Icc (0:ℝ) (1/2)
    · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem hs,zero_smul]
  rw [hE,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have hint:Icc (0:ℝ) (1/2)∩Icc 0 (u:ℝ)=Icc 0 (min (u:ℝ) (1/2)):=by
    ext v
    constructor <;> intro h
    · exact ⟨h.1.1,le_min h.2.2 h.1.2⟩
    · exact ⟨⟨h.1,h.2.trans (min_le_right _ _)⟩,⟨h.1,h.2.trans (min_le_left _ _)⟩⟩
  rw [hint,integral_smul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (le_min u.2.1 (by norm_num))]

omit [CompleteSpace E] in
theorem horizontal_kernel (t θ:ℝ) (q:Path) (u:UnitInterval):
    prefixCLM (V13OrderedGainGeometry.slope t θ false) (slope_integrable t θ false) q u=
      (2*t) • (∫s in (min (u:ℝ) (1/2))..(u:ℝ),ImplicitRowVolterra.extend q s):=by
  rw [prefixCLM_apply]
  have hE:(fun s:ℝ=>V13OrderedGainGeometry.slope t θ false s • ImplicitRowVolterra.extend q s)=
      (Icc (1/2:ℝ) 1).indicator (fun s=>(2*t) • ImplicitRowVolterra.extend q s):=by
    funext s
    change ((Icc (1/2:ℝ) 1).indicator (fun _=>(2*t)) s) • ImplicitRowVolterra.extend q s=_
    by_cases hs:s∈Icc (1/2:ℝ) 1
    · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem hs,zero_smul]
  rw [hE,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  by_cases hu:(1/2:ℝ)≤u
  · have hint:Icc (1/2:ℝ) 1∩Icc 0 (u:ℝ)=Icc (1/2) (u:ℝ):=by
      ext v
      constructor <;> intro h
      · exact ⟨h.1.1,h.2.2⟩
      · exact ⟨⟨h.1,h.2.trans u.2.2⟩,⟨(by norm_num : (0:ℝ)≤1/2).trans h.1,h.2⟩⟩
    rw [hint,min_eq_right hu,integral_smul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hu]
  · have hu':(u:ℝ)<1/2:=lt_of_not_ge hu
    have hEmpty:Icc (1/2:ℝ) 1∩Icc 0 (u:ℝ)=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact (not_le_of_gt hu') (hv.1.1.trans hv.2.2)
    rw [hEmpty,min_eq_left hu'.le]
    simp

end
end ColdStartV13.SignedAngularLiteralLegKernel
#print axioms ColdStartV13.SignedAngularLiteralLegKernel.vertical_kernel
#print axioms ColdStartV13.SignedAngularLiteralLegKernel.horizontal_kernel

end

section
-- Module fragment packed_jac_read
open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularLiteralLegKernel
namespace ColdStartV13.SignedAngularPackedJacRead
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "XPath"=>C(UnitInterval,X)

/-- The canonical augmented Jacobian's literal action is the
identity minus the two integrated real gain-column derivatives.
This is the evaluated form of A=1-I(dot g B) used in the tape. -/
theorem chart_direction (r t θ:ℝ) (Q:X→Path) (s:UnitInterval) (p v:X)
    (hQ:DifferentiableAt ℝ Q p):
    let d:=fderiv ℝ Q p v
    let u:ℝ:=s
    fderiv ℝ (fun w=>packL (lifted r t θ (Q ∘ packL) s (unpackL w))) p v=
      v-r • ((includeBlock (some false)) ((2*t) • (∫z in (min u (1/2))..u,ImplicitRowVolterra.extend d z))+
            (includeBlock (some true)) ((2*θ) • (∫z in (0:ℝ)..(min u (1/2)),ImplicitRowVolterra.extend d z))):=by
  intro d u
  let K:=fun j:Bool=>(ContinuousMap.evalCLM ℝ s:XPath→L[ℝ]X).comp
    ((prefixCLM (V13OrderedGainGeometry.slope t θ j) (slope_integrable t θ j)).comp
      (mapPath (includeBlock (ι:=ι) (some j))))
  have he:(fun w=>packL (lifted r t θ (Q ∘ packL) s (unpackL w)))=
      (fun w:X=>w-r • (K false (Q w)+K true (Q w))) :=
    funext (packed_observation r t θ Q s)
  rw [he]
  have hd:=((hasFDerivAt_id p).sub
    ((((K false).hasFDerivAt.comp p hQ.hasFDerivAt).add
       ((K true).hasFDerivAt.comp p hQ.hasFDerivAt)).const_smul r)).fderiv
  change (fderiv ℝ (id - r • ((K false) ∘ Q+(K true) ∘ Q)) p) v=_
  rw [hd]
  simp only [_root_.sub_apply,ContinuousLinearMap.id_apply,_root_.smul_apply,
    _root_.add_apply,ContinuousLinearMap.comp_apply]
  change v-r • (prefixCLM (V13OrderedGainGeometry.slope t θ false) (slope_integrable t θ false)
      (mapPath (includeBlock (some false)) d) s+
    prefixCLM (V13OrderedGainGeometry.slope t θ true) (slope_integrable t θ true)
      (mapPath (includeBlock (some true)) d) s)=_
  rw [prefix_map,prefix_map,horizontal_kernel,vertical_kernel]

end
end ColdStartV13.SignedAngularPackedJacRead
#print axioms ColdStartV13.SignedAngularPackedJacRead.chart_direction

end

section
-- Module fragment atom_tape
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowKernelBlocks ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowNormalizedBlocks
open ColdStartV13.SignedAngularGainAtoms ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularJointTape ColdStartV13.SignedAngularTwoLeg
open ColdStartV13.SignedAngularLegView
namespace ColdStartV13.SignedAngularAtomTape
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "QPath"=>C(UnitInterval,E)
local notation "MPath"=>C(UnitInterval,Op)
local notation "Tape"=>MPath×MPath

def centerGate : Op :=
  (includeBlock (none:Option Bool)).comp (projectBlock (none:Option Bool))

omit [DecidableEq ι] in
theorem centerGate_norm:‖(centerGate:Op)‖≤1:=by
  let e:E→L[ℝ]X:=includeBlock (none:Option Bool)
  let R:X→L[ℝ]E:=projectBlock (none:Option Bool)
  have he:‖e‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v=>by
    dsimp only [e]
    rw [includeBlock_norm,one_mul])
  exact (ContinuousLinearMap.opNorm_comp_le e R).trans
    (by simpa only [mul_one] using mul_le_mul he (center_proj_norm (ι:=ι)) (norm_nonneg R) zero_le_one)

def gainV : Op:=paddedGain 0 1
def gainH : Op:=paddedGain 1 0

omit [DecidableEq ι] in
theorem gain_scale (s t:ℝ): (paddedGain s t:Op)=s • gainH+t • gainV:=by
  let e₀:E→L[ℝ]X:=includeBlock (some false)
  let e₁:E→L[ℝ]X:=includeBlock (some true)
  let P:X→L[ℝ]E:=projectBlock (none:Option Bool)
  change (s • e₀+t • e₁).comp P=s • (((1:ℝ) • e₀+(0:ℝ) • e₁).comp P)+
    t • (((0:ℝ) • e₀+(1:ℝ) • e₁).comp P)
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro k
  change s*((e₀ (P x)) k)+t*((e₁ (P x)) k)=
    s*(1*((e₀ (P x)) k)+0*((e₁ (P x)) k))+t*(0*((e₀ (P x)) k)+1*((e₁ (P x)) k))
  simp only [one_mul,zero_mul,add_zero,zero_add]

def gainTape (t ψ z:ℝ):Tape :=
  ((2*signedAngle ψ z) • constPath (gainV:Op),(2*t) • constPath (gainH:Op))

def gainTapeDeriv (ψ:ℝ):Tape :=
  ((-2*ψ) • constPath (gainV:Op),0)

omit [DecidableEq ι] in
set_option maxHeartbeats 650000 in
theorem gain_tape_deriv (t ψ z:ℝ):HasDerivAt (gainTape (ι:=ι) t ψ) (gainTapeDeriv ψ) z:=by
  have h0:(0:ℝ)∈V13OrderedGainGeometry.leg true:=by norm_num [V13OrderedGainGeometry.leg]
  have hSlope: (fun q=>V13OrderedGainGeometry.slope t (signedAngle ψ q) true 0)=
      (fun q=>(2:ℝ)*signedAngle ψ q):=by
    funext q
    unfold V13OrderedGainGeometry.slope
    rw [Set.indicator_of_mem h0]
    all_goals rfl
  have hDer:ColdStartV13.SignedAngularSlopeJet.firstSlope ψ true 0 = -2*ψ:=by
    simp [ColdStartV13.SignedAngularSlopeJet.firstSlope,h0]
  have hs:=ColdStartV13.SignedAngularSlopeJet.signed_slope_deriv t ψ z 0 true
  rw [hSlope,hDer] at hs
  let G:MPath:=constPath (gainV:Op)
  let H:MPath:=(2*t) • constPath (gainH:Op)
  change HasDerivAt (fun z=>((2*signedAngle ψ z) • G,H)) ((-2*ψ) • G,0) z
  exact (hs.smul_const G).prodMk (hasDerivAt_const z H)

def rawForce (Q:ℝ×X→QPath) (p:ℝ×X):Tape:=
  onLegs (spatialTape (fun p=>mapPath (includeBlock (none:Option Bool)) (Q p)) p)

omit [DecidableEq ι] in
theorem raw_force_smooth {S:Set (ℝ×X)} (hS:IsOpen S) (Q:ℝ×X→QPath)
    (hQ:ContDiffOn ℝ ∞ Q S):ContDiffOn ℝ ∞ (rawForce Q) S:=by
  intro p hp
  have hQp:=hQ.contDiffAt (hS.mem_nhds hp)
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_infty.mpr
  intro n
  let M:QPath→L[ℝ]C(UnitInterval,X):=mapPath (includeBlock (none:Option Bool))
  have H:ContDiffAt ℝ (n+1:ℕ) (fun q=>M (Q q)) p:=
    M.contDiff.contDiffAt.comp p ((contDiffAt_infty.mp hQp) (n+1))
  exact (onLegs: MPath→L[ℝ]Tape).contDiff.contDiffAt.comp p (spatialTape_contDiffAt _ p n H)

end
end ColdStartV13.SignedAngularAtomTape
#print axioms ColdStartV13.SignedAngularAtomTape.raw_force_smooth

end

section
-- Module fragment forward_tape
open Set MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.SignedAngularGainAtoms ColdStartV13.SignedAngularAtomTape
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularLegView
open ColdStartV13.SignedAngularJointTape ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularPackedTape ColdStartV13.SignedAngularPackedJacRead
namespace ColdStartV13.SignedAngularForwardTape
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>V (Option Bool×ι)
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,E)
local notation "XPath"=>C(UnitInterval,X)
local notation "Tape"=>C(UnitInterval,Op)×C(UnitInterval,Op)

def directTape (r t ψ:ℝ) (Q:ℝ×X→Path) (p:ℝ×X):Tape:=
  onLegs (spatialTape (ΦTape r t ψ Q) p)

omit [DecidableEq ι] in
theorem gain_insert (a b:ℝ) (q:E):
    (paddedGain a b:Op) (includeBlock (none:Option Bool) q)=
      a • includeBlock (some false) q+b • includeBlock (some true) q:=by
  simp [paddedGain]

omit [DecidableEq ι] in
theorem physical_raw_apply (Q:ℝ×X→Path) (p:ℝ×X) (hQ:DifferentiableAt ℝ Q p) (v:X):
    let d:=fderiv ℝ (fun w=>Q (p.1,w)) p.2 v
    (∀u:UnitInterval,(rawForce Q p).1 u v=includeBlock none ((onLegs d).1 u)) ∧
    (∀u:UnitInterval,(rawForce Q p).2 u v=includeBlock none ((onLegs d).2 u)):=by
  intro d
  let L:Path→L[ℝ]XPath:=mapPath (includeBlock (none:Option Bool))
  have hu:DifferentiableAt ℝ (fun q=>L (Q q)) p:=L.differentiableAt.comp p hQ
  have hAt(u:UnitInterval):spatialTape (fun q=>L (Q q)) p u v=includeBlock none (d u):=by
    rw [spatialTape_eq _ p hu]
    let G:Path→L[ℝ]X:=(ContinuousMap.evalCLM ℝ u).comp L
    change fderiv ℝ (G ∘ fun w:X=>Q (p.1,w)) p.2 v=_
    have hQ0:HasFDerivAt (fun w:X=>Q (p.1,w))
        ((fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ ℝ X)) p.2:=
      hQ.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    rw [(G.hasFDerivAt.comp p.2 hQ0).fderiv]
    change includeBlock none (((fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ ℝ X)) v u)=_
    rw [←hQ0.fderiv]
  exact ⟨fun u=>hAt (firstLeg u),fun u=>hAt (secondLeg u)⟩

omit [DecidableEq ι] in
theorem prefix_apply (r:ℝ) (U:Tape) (v:X) (V₁ V₂:XPath)
    (h₁:∀u:UnitInterval,U.1 u v=V₁ u) (h₂:∀u:UnitInterval,U.2 u v=V₂ u) (u:UnitInterval):
    (prefixTape r U).1 u v=(r/2) • (∫ s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend V₁ s) ∧
    (prefixTape r U).2 u v=(r/2) • ((∫ s in (0:ℝ)..1,ImplicitRowVolterra.extend V₁ s)+
      (∫ s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend V₂ s)):=by
  let L:Op→L[ℝ]X:=ContinuousLinearMap.apply ℝ X v
  have e₁:∀w:ℝ,L (ImplicitRowVolterra.extend U.1 w)=ImplicitRowVolterra.extend V₁ w:=by
    intro w
    exact h₁ (projIcc (0:ℝ) 1 zero_le_one w)
  have e₂:∀w:ℝ,L (ImplicitRowVolterra.extend U.2 w)=ImplicitRowVolterra.extend V₂ w:=by
    intro w
    exact h₂ (projIcc (0:ℝ) 1 zero_le_one w)
  have hI (F:C(UnitInterval,Op)) (b:UnitInterval):
      L (∫ t in Icc (0:ℝ) (b:ℝ),ImplicitRowVolterra.extend F t)=∫t in (0:ℝ)..(b:ℝ),L (ImplicitRowVolterra.extend F t):=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le b.2.1]
    exact (L.intervalIntegral_comp_comm
      ((ImplicitRowVolterra.extend F).continuous.intervalIntegrable 0 (b:ℝ))).symm
  constructor
  · change L ((prefixTape r U).1 u)=_
    have H₁:=(congrArg Prod.fst (prefixTape_formula r U u))
    change (prefixTape r U).1 u=(r/2) • (∫ s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend U.1 s) at H₁
    rw [H₁,map_smul,hI]
    simp only [e₁]
  · change L ((prefixTape r U).2 u)=_
    have H₂:=(congrArg Prod.snd (prefixTape_formula r U u))
    change (prefixTape r U).2 u=(r/2) • ((∫ s in Icc (0:ℝ) 1,ImplicitRowVolterra.extend U.1 s)+
      (∫ s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend U.2 s)) at H₂
    have hFull:=hI U.1 fullEnd
    change L (∫ s in Icc (0:ℝ) 1,ImplicitRowVolterra.extend U.1 s)=
      (∫ s in (0:ℝ)..1,L (ImplicitRowVolterra.extend U.1 s)) at hFull
    rw [H₂,map_smul,map_add,hFull,hI U.2 u]
    simp only [e₁,e₂]


omit [DecidableEq ι] in
set_option maxHeartbeats 950000 in
theorem physical_forward (r t ψ:ℝ) (Q:ℝ×X→Path) (p:ℝ×X) (hQ:ContDiffAt ℝ 1 Q p):
    directTape r t ψ Q p=1-prefixTape r (gainTape t ψ p.1*rawForce Q p):=by
  let θ:=signedAngle ψ p.1
  let A:=directTape r t ψ Q p
  let U:=gainTape t ψ p.1*rawForce Q p
  have hd:=hQ.differentiableAt one_ne_zero
  have hΦ:ContDiffAt ℝ 1 (ΦTape r t ψ Q) p:=ΦTape_contDiffAt 1 r t ψ Q p hQ
  have hSliceD:HasFDerivAt (fun w:X=>Q (p.1,w))
      ((fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ ℝ X)) p.2:=
    hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hSlice:=hSliceD.differentiableAt
  have hSlice' (v:X) (s:UnitInterval):
      spatialTape (ΦTape r t ψ Q) p s v=
        v-r • (includeBlock (some false) ((2*t) • (∫z in min (s:ℝ) (1/2)..(s:ℝ),ImplicitRowVolterra.extend (fderiv ℝ (fun w=>Q (p.1,w)) p.2 v) z))+
          includeBlock (some true) ((2*θ) • (∫z in (0:ℝ)..min (s:ℝ) (1/2),ImplicitRowVolterra.extend (fderiv ℝ (fun w=>Q (p.1,w)) p.2 v) z))):=by
    rw [spatialTape_eq _ p (hΦ.differentiableAt one_ne_zero)]
    rw [funext (fun q=>ΦTape_read r t ψ Q (p.1,q) s)]
    exact chart_direction r t θ (fun w=>Q (p.1,w)) s p.2 v hSlice
  have reduction(v:X)(u:UnitInterval):
      let d:=fderiv ℝ (fun w=>Q (p.1,w)) p.2 v
      (prefixTape r U).1 u v = r • includeBlock (some true) ((2*θ) • (∫s in (0:ℝ)..((u:ℝ)/2),ImplicitRowVolterra.extend d s)) ∧
      (prefixTape r U).2 u v = r • (includeBlock (some true) ((2*θ) • (∫s in (0:ℝ)..(1/2),ImplicitRowVolterra.extend d s))+
        includeBlock (some false) ((2*t) • (∫s in (1/2:ℝ)..(1/2+(u:ℝ)/2),ImplicitRowVolterra.extend d s))) :=by
    intro d
    let L₁:E→L[ℝ]X:=(2*θ) • includeBlock (some true)
    let L₂:E→L[ℝ]X:=(2*t) • includeBlock (some false)
    let V₁:=mapPath L₁ ((onLegs d).1)
    let V₂:=mapPath L₂ ((onLegs d).2)
    have hB:=physical_raw_apply Q p hd v
    have H₁(s:UnitInterval):U.1 s v=V₁ s:=by
      change (((2*θ) • (gainV:Op))*((rawForce Q p).1 s)) v=L₁ ((onLegs d).1 s)
      change ((2*θ) • (gainV:Op)) ((rawForce Q p).1 s v)=L₁ ((onLegs d).1 s)
      rw [hB.1 s]
      simp [L₁,gainV,gain_insert,d]
    have H₂(s:UnitInterval):U.2 s v=V₂ s:=by
      change (((2*t) • (gainH:Op))*((rawForce Q p).2 s)) v=L₂ ((onLegs d).2 s)
      change ((2*t) • (gainH:Op)) ((rawForce Q p).2 s v)=L₂ ((onLegs d).2 s)
      rw [hB.2 s]
      simp [L₂,gainH,gain_insert,d]
    have H:=prefix_apply r U v V₁ V₂ H₁ H₂ u
    have he(L:E→L[ℝ]X)(F:Path)(a b:ℝ):
        (∫s in a..b,ImplicitRowVolterra.extend (mapPath L F) s)=L (∫s in a..b,ImplicitRowVolterra.extend F s):=by
      simp only [mapPath_extend]
      exact L.intervalIntegral_comp_comm ((ImplicitRowVolterra.extend F).continuous.intervalIntegrable a b)
    have h1(b:UnitInterval):(r/2) • (∫s in (0:ℝ)..(b:ℝ),ImplicitRowVolterra.extend V₁ s)=
        r • L₁ (∫s in (0:ℝ)..((b:ℝ)/2),ImplicitRowVolterra.extend d s):=by
      rw [←integral_first d b]
      dsimp only [V₁]
      rw [he,map_smul,smul_smul]
      congr 1
      ring
    have h2:(r/2) • (∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend V₂ s)=
        r • L₂ (∫s in (1/2:ℝ)..(1/2+(u:ℝ)/2),ImplicitRowVolterra.extend d s):=by
      rw [←integral_second d u]
      dsimp only [V₂]
      rw [he,map_smul,smul_smul]
      congr 1
      ring
    refine ⟨?_,?_⟩
    · rw [H.1,h1]
      simp [L₁,map_smul]
    · have hFull:=h1 fullEnd
      change (r/2) • (∫s in (0:ℝ)..1,ImplicitRowVolterra.extend V₁ s)=
        r • L₁ (∫s in (0:ℝ)..(1/2),ImplicitRowVolterra.extend d s) at hFull
      rw [H.2,smul_add,hFull,h2,smul_add]
      simp [L₁,L₂,map_smul]
  apply Prod.ext <;> ext1 u <;> apply ContinuousLinearMap.ext <;> intro v
  · change spatialTape (ΦTape r t ψ Q) p (firstLeg u) v=v-(prefixTape r U).1 u v
    rw [hSlice', (reduction v u).1]
    have hu:(u:ℝ)/2≤1/2:=by linarith [u.2.2]
    change _=v-r • includeBlock (some true)
      ((2*θ) • (∫s in (0:ℝ)..((u:ℝ)/2),ImplicitRowVolterra.extend (fderiv ℝ (fun w=>Q (p.1,w)) p.2 v) s))
    have htime:(firstLeg u:ℝ)=(u:ℝ)/2:=rfl
    simp only [htime,min_eq_left hu,intervalIntegral.integral_same,smul_zero,map_zero,zero_add]
  · change spatialTape (ΦTape r t ψ Q) p (secondLeg u) v=v-(prefixTape r U).2 u v
    rw [hSlice',(reduction v u).2]
    have hu:(1/2:ℝ)≤1/2+(u:ℝ)/2:=by linarith [u.2.1]
    have htime:(secondLeg u:ℝ)=1/2+(u:ℝ)/2:=rfl
    rw [htime,min_eq_right hu]
    simp only [add_comm]

end
end ColdStartV13.SignedAngularForwardTape
#print axioms ColdStartV13.SignedAngularForwardTape.physical_raw_apply
#print axioms ColdStartV13.SignedAngularForwardTape.prefix_apply

#print axioms ColdStartV13.SignedAngularForwardTape.physical_forward

end

section
-- Module fragment actual_inverse_unit
open Set Filter
open scoped Topology ContDiff NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularPackedInverse ColdStartV13.SignedAngularPackedTape
open ColdStartV13.SignedAngularForwardTape ColdStartV13.SignedAngularJointTape
open ColdStartV13.SignedAngularLegView ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularPathInverseUnits ColdStartV13.SignedAngularInverseField
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularOriginalInverseBank
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.SignedAngularInversePrice
namespace ColdStartV13.SignedAngularActualInverseUnit
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "Op"=>X→L[ℝ]X
local notation "Tape"=>C(UnitInterval,Op)×C(UnitInterval,Op)

theorem packed_physical_unit {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (u:UnitInterval) (p:X):
    let A:=fderiv ℝ (fun p=>packL (lifted r t θ (Q ∘ packL) u (unpackL p))) p
    A.IsInvertible ∧ ‖A.inverse‖≤4:=by
  intro A
  have hQC:=ColdStartV13.SignedAngularSpatialAnalytic.actual_force_spatial_analytic hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ
  let a₀:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF:ContDiff ℝ 1 F:=by
    let L:E→L[ℝ]E:=Real.sqrt a • ContinuousLinearMap.id ℝ E
    exact hU.comp L.contDiff
  have hGrad:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hU.continuous x₀ hmode)
  have hF₁(s:ℝ)(hs:0<s)(hs₁:s≤1):LipschitzWith a₀ (posteriorForce F s):=by
    have he:meanForce (gibbs F) F s=posteriorForce F s:=
      funext (meanForce_eq_gradient_smoothed hF hGrad hInt hs)
    rw [←he]
    exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode s hs hs₁
  have H:=full_spatial_price (a:=a₀) hr hr1 hd hsmall hF₁ (Y ∘ packL) (Q ∘ packL)
    ((hQC.comp packL.contDiff).differentiable (by simp))
    (fun v=>hY (packL v)) (fun v s=>hQ (packL v) s) u (unpackL p)
  exact packed_inverse_base Q hQC u p H.2.2.1 H.2.2.2

omit [DecidableEq ι] in
theorem direct_tape_unit (r t ψ:ℝ) (Q:ℝ×X→Path) (p:ℝ×X)
    (hQ:ContDiffAt ℝ 1 Q p)
    (H:∀u,(fderiv ℝ (fun w=>packL (lifted r t (signedAngle ψ p.1)
      ((fun q=>Q (p.1,q)) ∘ packL) u (unpackL w))) p.2).IsInvertible):
    IsUnit (directTape r t ψ Q p):=by
  let T:=directTape r t ψ Q p
  have hf:=((ΦTape_contDiffAt 1 r t ψ Q p hQ).differentiableAt one_ne_zero)
  have hI(u:UnitInterval):(spatialTape (ΦTape r t ψ Q) p u).IsInvertible:=by
    rw [spatialTape_eq _ p hf,funext (fun z=>ΦTape_read r t ψ Q (p.1,z) u)]
    exact H u
  let U₁: C(UnitInterval,Op)ˣ:=tapeUnit T.1 (fun u=>hI (firstLeg u))
  let U₂: C(UnitInterval,Op)ˣ:=tapeUnit T.2 (fun u=>hI (secondLeg u))
  let U:Tapeˣ:=
    { val:=(U₁,U₂)
      inv:=(↑U₁⁻¹,↑U₂⁻¹)
      val_inv:=Prod.ext U₁.val_inv U₂.val_inv
      inv_val:=Prod.ext U₁.inv_val U₂.inv_val }
  exact ⟨U,rfl⟩


omit [DecidableEq ι] in
theorem inverse_tape_eval (T:Tape) (h₁:∀u,(T.1 u).IsInvertible) (h₂:∀u,(T.2 u).IsInvertible)
    (u:UnitInterval):
    ((Ring.inverse T).1 u,(Ring.inverse T).2 u)=((T.1 u).inverse,(T.2 u).inverse):=by
  let U₁:C(UnitInterval,Op)ˣ:=tapeUnit T.1 h₁
  let U₂:C(UnitInterval,Op)ˣ:=tapeUnit T.2 h₂
  let U:Tapeˣ:=
    { val:=(U₁,U₂)
      inv:=(↑U₁⁻¹,↑U₂⁻¹)
      val_inv:=Prod.ext U₁.val_inv U₂.val_inv
      inv_val:=Prod.ext U₁.inv_val U₂.inv_val }
  change ((Ring.inverse (U:Tape)).1 u,(Ring.inverse (U:Tape)).2 u)=_
  rw [Ring.inverse_unit]
  rfl

omit [DecidableEq ι] in
theorem direct_inverse_reads (r t ψ:ℝ) (Q:ℝ×X→Path) (p:ℝ×X)
    (hQ:ContDiffAt ℝ 1 Q p)
    (H:∀u,(fderiv ℝ (fun w=>packL (lifted r t (signedAngle ψ p.1)
      ((fun q=>Q (p.1,q)) ∘ packL) u (unpackL w))) p.2).IsInvertible)
    (u:UnitInterval):
    let T:=Ring.inverse (directTape r t ψ Q p)
    let A:=fun s:UnitInterval=>fderiv ℝ (fun w=>packL (lifted r t (signedAngle ψ p.1)
      ((fun q=>Q (p.1,q)) ∘ packL) s (unpackL w))) p.2
    (T.1 u,T.2 u)=((A (firstLeg u)).inverse,(A (secondLeg u)).inverse):=by
  intro T A
  have hF:=((ΦTape_contDiffAt 1 r t ψ Q p hQ).differentiableAt one_ne_zero)
  have hE(s:UnitInterval):spatialTape (ΦTape r t ψ Q) p s=A s:=by
    rw [spatialTape_eq _ p hF,funext (fun w=>ΦTape_read r t ψ Q (p.1,w) s)]
  have H₁(s:UnitInterval):((directTape r t ψ Q p).1 s).IsInvertible:=
    (hE (firstLeg s)).symm ▸ H (firstLeg s)
  have H₂(s:UnitInterval):((directTape r t ψ Q p).2 s).IsInvertible:=
    (hE (secondLeg s)).symm ▸ H (secondLeg s)
  have he:=inverse_tape_eval (directTape r t ψ Q p) H₁ H₂ u
  change _=( (spatialTape (ΦTape r t ψ Q) p (firstLeg u)).inverse,
              (spatialTape (ΦTape r t ψ Q) p (secondLeg u)).inverse) at he
  simpa only [hE] using he

end
end ColdStartV13.SignedAngularActualInverseUnit
#print axioms ColdStartV13.SignedAngularActualInverseUnit.packed_physical_unit
#print axioms ColdStartV13.SignedAngularActualInverseUnit.direct_tape_unit

#print axioms ColdStartV13.SignedAngularActualInverseUnit.direct_inverse_reads

end
