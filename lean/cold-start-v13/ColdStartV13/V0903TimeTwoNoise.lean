import ColdStartV13.VisitTerminalPhysicalDerivative
import ColdStartV13.V0903OUFibre
import ColdStartV13.VisitTerminalBetaAffineGaussianLaw
import ColdStartV13.V0903TimeWindow

namespace ColdStartV13.V0903TimeTwoNoise
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space lift adjoint_apply_coord)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalFrozenSide (side slot erase)
open ColdStartV13.VisitTerminalOriginalRead (bank col read_col)
open ColdStartV13.VisitTerminalPaddedFrame (act ncol init gs axread)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.V0903OUFibre (observe)
open ColdStartV13.V0903TimeWindow (window clockScore)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal MeasureTheory
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "A" => State d (m+1)

def shear (c : ℝ) : (Space d×Space d)→L[ℝ]Space d :=
  (ContinuousLinearMap.fst ℝ _ _)+c • (ContinuousLinearMap.snd ℝ _ _)

/-- The abstract active row on the padded bank is the *same* linear read
of the old array, and never uses G₀. -/
theorem active (η : Fin m→ℝ) (z : VisitTerminalFrozenSide.Z m d) :
    slot (act η) z=(lift (spareCompletion η)).adjoint z.1.2 := by
  rw [←erase z (0:X)]
  have hb : bank m d (z,0) (act η)=∑j, inner ℝ (VisitTerminalPaddedFrame.ax j) (act η) • col j (z,0) := by
    simp only [bank,sum_apply,ContinuousLinearMap.comp_apply]
    rfl
  rw [hb,Fintype.sum_option]
  simp only [axread]
  change (0:ℝ) • z.2+(∑ j,spareCompletion η j • peek j z.1)=_
  rw [zero_smul,zero_add]
  ext k
  rw [adjoint_apply_coord]
  change (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k) (∑j,spareCompletion η j • peek j z.1)=_
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

/-- Pointwise native row before integrating out its own G₀, on the same
physical old state. This is the normalization used by both entropy paths. -/
theorem normal (η : Fin m→ℝ) (i : Fin m) (z : A) (g : X) :
    slot (ncol η i) (z,g)=η i • (lift (spareCompletion η)).adjoint z.2-peek i.castSucc z+η i • g := by
  rw [←erase (z,g) (0:X)]
  change bank _ _ ((z,g),0) (η i • (act η+gs m)-init i)=_
  rw [map_sub,map_smul,map_add,show bank m d ((z,g),0) (gs m)=g from read_col none _,
    show bank m d ((z,g),0) (init i)=peek i.castSucc z from read_col (some i.castSucc) _,
    erase,active,smul_add]
  abel

private theorem windows (n w : X) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    let γ := stdGaussian X
    (γ.prod γ).map (fun z=>(n+sqrt a • z.1,w+sqrt b • z.2)) =
      (densityLaw volume (window a n)).prod (densityLaw volume (window b w)) := by
  intro γ
  have m (k : X) (t : ℝ) : Measurable (fun x : X=>k+sqrt t • x) := by fun_prop
  change (γ.prod γ).map (Prod.map (fun x=>n+sqrt a • x) (fun x=>w+sqrt b • x))=_
  rw [←Measure.map_prod_map γ γ (m _ _) (m _ _)]
  rw [VisitTerminalBetaAffineGaussianLaw.actual n ha,VisitTerminalBetaAffineGaussianLaw.actual w hb]
  rfl

/-- The two independent original Gaussians give a nonsingular two-kernel
density even though the retained axis n changes with time. The covariance
of N is s², not 1; O has variance 1-β². The same old array and the same
Gaussian draws produce both. -/
theorem original (η : Fin m→ℝ) (i : Fin m) {β : ℝ} (hb : β^2<1) (hs : 0<η i)
    (z : A) :
    let γ := stdGaussian X
    let n := ncol η i
    let e := act η
    let v := (lift (spareCompletion η)).adjoint z.2
    let w := β • v
    let a := η i • v-peek i.castSucc z
    let M := (η i)^2
    let N := 1-β^2
    let R := fun g : X×X=>(slot n (z,g.1),observe β (slot e (z,g.1),g.2))
    (γ.prod γ).map R=(densityLaw volume (window M a)).prod (densityLaw volume (window N w)) ∧
    (γ.prod γ).map (fun g=>(shear (1/2) (side n (z,g.1)),(R g).2)) =
      (densityLaw volume (window ((η i/2)^2) (z.1+(1/2:ℝ) • a))).prod (densityLaw volume (window N w)) := by
  intro γ n e v w a M N R
  have hE (g:X) : slot e (z,g)=v := active _ _
  have hN (g:X) : slot n (z,g)=a+η i • g := normal η i z g
  have eq : R=fun g=>(a+sqrt M • g.1,w+sqrt N • g.2) := by
    funext g
    dsimp only [R,observe,M]
    rw [hN,hE,sqrt_sq hs.le]
  constructor
  · rw [eq]; exact windows a w (sq_pos_of_pos hs) (sub_pos.mpr hb)
  
  have h : (fun g : X×X=>(shear (1/2) (side n (z,g.1)),(R g).2))=
      (fun g=>(z.1+(1/2:ℝ) • a+sqrt ((η i/2)^2) • g.1,w+sqrt N • g.2)) := by
    funext g
    apply Prod.ext
    · change z.1+(1/2:ℝ) • slot n (z,g.1)=_
      rw [hN,smul_add,smul_smul,sqrt_sq (div_nonneg hs.le (by norm_num)),
        show (1/2:ℝ)*η i=η i/2 by ring,add_assoc]
    · change (R g).2=w+sqrt N • g.2
      exact congrArg (Prod.snd:X×X→X) (congrFun eq g)
  rw [h]
  exact windows _ _ (sq_pos_of_pos (div_pos hs (by norm_num))) (sub_pos.mpr hb)

/-- Differentiate the exact two-Gaussian old-array integrand for both
terminal laws. The (time-varying) first variance and its determinant term
are retained; the second variance is fixed. Setting c=1, base=0 gives
the N row, setting c=1/2, base=Y gives the true sheared position. -/
theorem clock (η : ℝ→Fin m→ℝ) (i : Fin m) (s β c : ℝ) (base y o : X) (z : A)
    (hη : ∀j,DifferentiableAt ℝ (fun t=>η t j) s) (hm : ∑j,(η s j)^2<1)
    (hb : β^2<1) (hc : 0<c*η s i) :
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    let B := bank m d ((z,0),0)
    let u := fun t=>(c*η t i)^2
    let a := fun t=>base+c • B (n t)
    let w := fun t=>β • B (e t)
    let v := 1-β^2
    let F := fun t=>window (u t) (a t) y*window v (w t) o
    let du := 2*(c*η s i)*(c*deriv (fun t=>η t i) s)
    HasDerivAt F (F s*(clockScore (u s) du (a s) (c • B (deriv n s)) y+
      clockScore v 0 (w s) (β • B (deriv e s)) o)) s := by
  intro e n B u a w v F du
  exact V0903TimeWindow.clock η i s β c base y o (bank m d ((z,0),0)) hη hm hb hc

end
end ColdStartV13.V0903TimeTwoNoise
#print axioms ColdStartV13.V0903TimeTwoNoise.original
