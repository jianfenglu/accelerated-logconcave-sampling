import ColdStartV13.VisitStackAuxiliaryBPOldZScore
import ColdStartV13.VisitTerminalNativeUpperPhysical

namespace ColdStartV13.VisitStackAuxiliaryBPOriginalMarks
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalOriginalPhaseVectors (position position_test momentum momentum_test)
open ColdStartV13.VisitTerminalOriginalMarks (pos raw dirB bx_eq)
open ColdStartV13.VisitTerminalOriginalRead (bank col)
open ColdStartV13.VisitTerminalNativeLikelihood (bc bx)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack equiv)
open ColdStartV13.VisitTerminalPaddedFrame (C act ldir sp gs rho ax axread rho_price)
open ColdStartV13.VisitTerminalUpperPhysicalMarks (residual)
open ColdStartV13.VisitPostChartFourthTransport (absScore)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open scoped RealInnerProductSpace Gradient BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "B" => Block d n

theorem unpack_direction (x q : X) (η : Fin n→ℝ) (s : ℝ) :
    unpack ((x,fun i=>η i • q),s • q)=(x,lift (Fin.snoc η s) q) := by
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    rintro ⟨i,k⟩
    change Fin.snoc (α:=fun _=>X) (fun j=>η j • q) (s • q) i k=(Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) η s i)*q k
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last,PiLp.smul_apply,smul_eq_mul]
    | cast i => simp only [Fin.snoc_castSucc,PiLp.smul_apply,smul_eq_mul]

private theorem direction (r : C n) (q : X) :
    ((bc n d).symm (dirB r q)).1=((0:X),lift (fun j=>r (some j)) q) := by
  rw [bx_eq]
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    rintro ⟨j,k⟩
    change (inner ℝ r (ax (some j)) • q) k=r (some j)*q k
    rw [real_inner_comm,axread]
    rfl

private theorem physical_bank (r : C n) (x : S) :
    bank n d ((x,0),0) r=∑j:Fin (n+1),r (some j) • peek j x := by
  simp only [bank,sum_apply,ContinuousLinearMap.comp_apply]
  change (∑j:Option (Fin (n+1)),inner ℝ (ax j) r • col j ((x,0),0))=_
  rw [Fintype.sum_option]
  have h₀ : col none (((x,0),0):VisitTerminalOriginalRead.Raw n d)=0 := rfl
  have h₁ (j : Fin (n+1)) : col (some j) (((x,0),0):VisitTerminalOriginalRead.Raw n d)=peek j x := rfl
  simp only [axread,h₀,h₁,smul_zero,zero_add]

private theorem transverse_coefficient (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) :
    (fun j=>(act η-ldir η : C n) (some j))=Fin.snoc η (-(∑i,(η i)^2)/rho η) := by
  have hρ := rho_price η hη
  have hρ₂ : (rho η)^2=1-∑i,(η i)^2 := by
    simp only [rho,spareCompletion,Fin.snoc_last]
    rw [Real.sq_sqrt (by linarith)]
  have coeff (j : Fin (n+1)) : (act η-ldir η : C n) (some j)=
      spareCompletion η j-(rho η)⁻¹*sp n (some j)+gs n (some j) := by
    have hAct : act η (some j)=spareCompletion η j := rfl
    simp only [ldir,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hAct]
    ring
  have hGauss (j : Fin (n+1)) : gs n (some j)=0 := by
    simp [gs,ax]
  funext j
  induction j using Fin.lastCases with
  | last =>
    have hSpare : sp n (some (Fin.last n))=1 := by simp [sp,ax]
    rw [coeff,hGauss,hSpare,mul_one,add_zero,Fin.snoc_last]
    change rho η-(rho η)⁻¹=_
    field_simp [hρ.1.ne']
    nlinarith only [hρ₂]
  | cast j =>
    have hSpare : sp n (some j.castSucc)=0 := by
      simp [sp,ax,Fin.castSucc_ne_last j]
    simp only [coeff,hGauss,hSpare,mul_zero,sub_zero,add_zero,spareCompletion,Fin.snoc_castSucc]

/-- Tested old U on the exact physical Haar density. On the observed
side the same formula with the observed density is the retained
log-score test, with precisely the fixed original potential J. -/
theorem position (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀x,0<f x)
    (J : X→ℝ) (x : B) (q : X) :
    inner ℝ (VisitTerminalOriginalPhaseVectors.position f J (unpack x)) q=
      VisitTerminalUpperPhysicalMarks.pos (f ∘ unpack) (fun y=>fderiv ℝ J y q) q x := by
  rw [position_test,VisitTerminalOriginalMarks.pos,bx_eq]
  have hV : ((bx (d:=d) (q,0) : S×X)).1=(q,0) := rfl
  have hS : unpack (((q,0),0):B)=(q,0) := by
    change (equiv d n).symm (((q,0),0):B)=(q,0)
    have ht : (equiv d n) ((q,0):S)=(((q,0),0):B) := by
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · funext i
          exact map_zero (peek i.castSucc)
      · exact map_zero (peek (Fin.last n))
    rw [←ht,ContinuousLinearEquiv.symm_apply_apply]
  rw [hV]
  unfold VisitTerminalUpperPhysicalMarks.pos absScore
  have hD : DifferentiableAt ℝ (Real.log ∘ f) (unpack x) :=
    ((hf.log (fun z=>(hfP z).ne')).differentiable (by norm_num)) _
  have hUnpack : HasFDerivAt ((Real.log ∘ f) ∘ (unpack : B→S))
      ((fderiv ℝ (Real.log ∘ f) (unpack x)).comp (equiv d n).symm.toContinuousLinearMap) x :=
    hD.hasFDerivAt.comp x (equiv d n).symm.hasFDerivAt
  change _=fderiv ℝ ((Real.log ∘ f) ∘ (unpack : B→S)) x (((q,0),0):B)+_
  rw [hUnpack.fderiv]
  change _=fderiv ℝ (Real.log ∘ f) (unpack x) (unpack (((q,0),0):B))+_
  have hJ : inner ℝ (gradient J x.1.1) q=fderiv ℝ J x.1.1 q := toDual_symm_apply
  have hx : (unpack x).1=x.1.1 := rfl
  rw [hS,hx,hJ]

/-- The original transverse direction e−l is the bank derivative minus
the squared coefficient mass times the true normalized spare score.
The missing gs component is precisely at zero on the unaugmented law. -/
theorem transverse (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀x,0<f x)
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) (x : B) (q : X) :
    inner ℝ (momentum f (act η-ldir η) (unpack x)) q=residual (f ∘ unpack) η (rho η) q x := by
  let b := -(∑i,(η i)^2)/rho η
  have he := transverse_coefficient η hη
  have hq : unpack ((0,fun j=>η j • q),b • q) = ((0:X),lift (Fin.snoc η b) q) :=
    unpack_direction 0 q η b
  have hD : DifferentiableAt ℝ (Real.log ∘ f) (unpack x) :=
    ((hf.log (fun z=>(hfP z).ne')).differentiable (by norm_num)) _
  have hUnpack : HasFDerivAt ((Real.log ∘ f) ∘ (unpack : B→S))
      ((fderiv ℝ (Real.log ∘ f) (unpack x)).comp (equiv d n).symm.toContinuousLinearMap) x :=
    hD.hasFDerivAt.comp x (equiv d n).symm.hasFDerivAt
  have hlog :
      fderiv ℝ (Real.log ∘ (f ∘ unpack)) x ((0,fun j=>η j • q),b • q)=
        absScore f (unpack x) ((0:X),lift (Fin.snoc η b) q) := by
    change fderiv ℝ ((Real.log ∘ f) ∘ (unpack : B→S)) x ((0,fun j=>η j • q),b • q)=_
    rw [hUnpack.fderiv]
    change fderiv ℝ (Real.log ∘ f) (unpack x) (unpack ((0,fun j=>η j • q),b • q))=_
    rw [hq,absScore]
  have hp : pack (unpack x)=x := (equiv d n).apply_symm_apply x
  have hs (j : Fin n) : peek j.castSucc (unpack x)=x.1.2 j :=
    congrArg (fun w : B=>w.1.2 j) hp
  have hlast : peek (Fin.last n) (unpack x)=x.2 := congrArg Prod.snd hp
  have hj (j : Fin (n+1)) : (act η-ldir η : C n) (some j)=
      Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) η b j := congrFun he j
  rw [momentum_test,raw,direction,physical_bank,he,←hlog,inner_sum,Fin.sum_univ_castSucc]
  simp only [hj,Fin.snoc_castSucc,Fin.snoc_last,hs,hlast,real_inner_smul_right]
  unfold VisitTerminalUpperPhysicalMarks.residual VisitTerminalUpperPhysicalMarks.bank VisitTerminalUpperPhysicalMarks.z
  simp_rw [real_inner_comm q]
  rw [show ((0,fun j=>η j • q),b • q)=(((0:X),fun j=>η j • q),(0:X))+b • (((0:X),(0:Fin n→X)),q) by simp,
    map_add,map_smul,smul_eq_mul]
  have hzero : (((0:X),(0:Fin n→X)),q)=((0 : X×(Fin n→X)),q) := rfl
  rw [hzero]
  dsimp only [b]
  ring

end
end ColdStartV13.VisitStackAuxiliaryBPOriginalMarks
#print axioms ColdStartV13.VisitStackAuxiliaryBPOriginalMarks.position
#print axioms ColdStartV13.VisitStackAuxiliaryBPOriginalMarks.transverse
