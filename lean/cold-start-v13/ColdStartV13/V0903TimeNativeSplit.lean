import ColdStartV13.V0903TimePositionVelocity
import ColdStartV13.V0903TimeNativeRows
import ColdStartV13.V0903ClockRemainderPacking
import ColdStartV13.V0903ClockOriginalTransverse
import ColdStartV13.V0903ClockRemainderUnitZ

namespace ColdStartV13.V0903TimeNativeSplit
open Real WithLp MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek atom)
open VisitChartContinuity (obs)
open VisitChartDivergence (push)
open VisitAmbientGainPDE (raw full)
open VisitJointPhaseWhite (Joint)
open VisitTerminalPaddedFrame (C act ncol init ldir dirs)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalFrozenSide (slot)
open VisitTerminalRankLift (gain)
open VisitTerminalComplementLift (vec lift)
open V0903ClockRemainderPacking (pad)
open V0903ClockRemainderSpare (read orow nrow yrow)
open V0903TimePhysicalKL (fullRead)
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "B" => ArraySpace (m+1) d
local notation "S" => State d (m+1)
local notation "A" => (S×X)×X
local notation "W" => vec (Option (Fin (m+1))×Fin d)

def coefficient (m:ℕ) : (Fin (m+1)→ℝ)→L[ℝ]C m :=
  (show (Fin (m+1)→ℝ)→ₗ[ℝ]C m from
    { toFun := fun a=>toLp 2 (fun i=>i.elim 0 a)
      map_add' := by intros;ext i;cases i <;> simp
      map_smul' := by intros;ext i;cases i <;> simp }).toContinuousLinearMap

theorem pad_lift (v:Fin (m+1)→ℝ) (z:X) :
    pad (VisitArrayConditioning.lift v z)=lift (coefficient m v) z := by
  ext ⟨i,j⟩
  cases i with
  | none => change 0=0*z j;simp
  | some i => rfl

theorem rsmul (r:C m) (b:ℝ) (Z:W) : read (b • r) Z=b • read r Z := by
  apply ext_inner_left ℝ
  intro q
  change inner ℝ q ((lift (b • r)).adjoint Z)=_
  rw [real_inner_smul_right]
  change inner ℝ q ((lift (b • r)).adjoint Z)=b*inner ℝ q ((lift r).adjoint Z)
  rw [adjoint_inner_right,adjoint_inner_right]
  have h : lift (b • r) q=b • lift r q := by
    ext j;change (b*r j.1)*q j.2=b*(r j.1*q j.2);ring
  rw [h,real_inner_smul_left]

set_option maxHeartbeats 650000 in
/-- Exact signed three-row clock reduction for the same native source and
the same transverse field used by the finite-precision Jensen estimate.
The leading Y velocity is the old O₀ momentum mark, not a new score
model. R¹ is literally the full-array Jacobian remainder. -/
theorem actual (P:Measure X)[IsProbabilityMeasure P] {r:ℝ} (hr:0<r)
    (C₀:S≃S) (cC:ContDiff ℝ 3 C₀) (cI:ContDiff ℝ 3 C₀.symm)
    (sp:∀y,peek (Fin.last m) (C₀ y)=peek (Fin.last m) y)
    (tr:∀y w,C₀ (y+atom (Fin.last m) w)=C₀ y+atom (Fin.last m) w)
    (η:ℝ→Fin m→ℝ) (i:Fin m) (s p:ℝ) (hη:ContDiffAt ℝ 1 η s)
    (hc:ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s) (mass:∑j,(η s j)^2≤1/128)
    (ds:deriv (fun t=>spareCompletion (η t)) s i.castSucc=1)
    (sh:∀x,(C₀ x).1=x.1+(1/2:ℝ) • peek i.castSucc (C₀ x))
    (k:Joint X→ℝ) (ck:ContDiff ℝ 2 k) (pk:∀x,0<k x) (y:S) :
    let c := fun t=>spareCompletion (η t)
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    let f := obs C₀ (raw k (c s))
    let z := momentum f (ldir (η s))
    let V := push C₀ (full k (c s) (deriv c s))
    let R := fun x=>pad ((V x).2-VisitArrayConditioning.lift (deriv c s) (z x))
    let E := fun x=>V0903ClockBodyTensor.pack (fun j=>momentum f (init j) x-inner ℝ (init j) (e s) • z x)
    let β := gain p
    let G := ((yrow (η s) i R E y,nrow (η s) i (deriv n s) R E y),orow (η s) (deriv e s) p R E y)
    fullRead (η s) i β ((V y,0),0)+((0,momentum f (deriv n s) y),momentum f (β • deriv e s) y)=
      (((1/2:ℝ) • momentum f (e s) y,0),0)+G := by
  intro c e n f z V R E β G
  have hraw := VisitAmbientGainPDE.raw_jets k ck pk (c s)
  let M₀ := VisitNativeAncestralDensity.vol d (m+1)
  let : M₀.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have cf := VisitFullArrayChart.positive_C2_density_of_chart M₀ C₀ cC cI _ hraw.1 hraw.2
  have hZ : z=fun y=>VisitGainNativeSpare.momentum k (c s) (C₀.symm y) := V0903ClockRemainderUnitZ.actual P hr (η s) mass k ck pk C₀ cC cI sp tr
  have m₀ : ∑j,(η s j)^2<1 := mass.trans_lt (by norm_num)
  have ep : deriv e s=coefficient m (deriv c s) := ((coefficient m).hasFDerivAt.comp_hasDerivAt s
    (hc.differentiableAt one_ne_zero).hasDerivAt).deriv
  have bE (r:C m) : momentum f r y=inner ℝ r (e s) • z y+read r (E y) := by
    have t := V0903ClockOriginalTransverse.tensor f cf.2.1 cf.2.2 (η s) mass r y
    change read r (E y)=momentum f r y-inner ℝ r (e s) • z y at t
    rw [t];abel
  have bR (r:C m) : slot r (V y,0)=inner ℝ r (deriv e s) • z y+read r (R y) := by
    have h : slot r (V y,0)=read r (pad (V y).2) := (VisitTerminalBetaPaddedFreshRows.actual r (V y,0)).symm
    rw [h]
    dsimp only [R]
    rw [map_sub,map_sub,pad_lift,←ep]
    have h₁ := VisitTerminalBetaFlatWeakFrame.adjoint_lift (J:=Fin d) r (deriv e s) (z y)
    change read r (pad (V y).2)=inner ℝ r (deriv e s) • z y+
      (read r (pad (V y).2)-(lift r).adjoint (lift (deriv e s) (z y)))
    rw [h₁];abel
  have vY := V0903TimePositionVelocity.actual C₀ (cC.differentiable (by norm_num)) i.castSucc sh k (c s) (deriv c s) ds y
  have pos : (V y).1=(1/2:ℝ) • (z y+read (init i) (R y)) := by
    dsimp only at vY
    rw [←congrFun hZ y] at vY
    change (V y).1=(1/2:ℝ) • (z y+peek i.castSucc (0,(V y).2-VisitArrayConditioning.lift (deriv c s) (z y))) at vY
    rw [vY]
    congr 2
    let δ := (V y).2-VisitArrayConditioning.lift (deriv c s) (z y)
    change peek i.castSucc (0,δ)=read (init i) (pad δ)
    rw [V0903ClockRemainderPacking.read_pad]
    have hinit : (fun j : Fin (m+1)=>init i (some j))=VisitSparePhysical.basis i.castSucc := by
      funext j
      change (EuclideanSpace.single (some i.castSucc) (1:ℝ)) (some j)=if j=i.castSucc then 1 else 0
      simp only [PiLp.single_apply,Option.some.injEq]
    rw [hinit]
    apply PiLp.ext
    intro j
    change δ (i.castSucc,j)=(VisitArrayConditioning.lift (VisitSparePhysical.basis i.castSucc)).adjoint δ j
    exact (VisitSparePhysical.basis_adjoint i.castSucc δ j).symm
  have sk := V0903PhysicalTimeFrame.actual_skew η i (fun j=>(contDiffAt_pi.1 hη j).differentiableAt one_ne_zero) m₀
  have skE : inner ℝ (e s) (deriv e s)=0 := sk.2.1
  have skN : inner ℝ (e s) (deriv n s)+inner ℝ (n s) (deriv e s)=0 := sk.2.2
  have eu : inner ℝ (e s) (e s)=1 := (dirs (η s) i mass).1
  rw [V0903TimePhysicalKL.fullRead_apply]
  apply Prod.ext
  · apply Prod.ext
    · change (V y).1+0=(1/2:ℝ) • momentum f (e s) y+yrow (η s) i R E y
      rw [pos,bE,eu,one_smul]
      dsimp only [yrow];simp only [add_zero,smul_add,smul_sub];abel
    · change slot (n s) (V y,0)+momentum f (deriv n s) y=0+nrow (η s) i (deriv n s) R E y
      rw [bR,bE,real_inner_comm (e s) (deriv n s)]
      have e₀ : (inner ℝ (n s) (deriv e s)+inner ℝ (e s) (deriv n s)) • z y=0 := by
        rw [add_comm,skN,zero_smul]
      rw [add_smul] at e₀
      calc
        _=(inner ℝ (n s) (deriv e s) • z y+inner ℝ (e s) (deriv n s) • z y)+
          (read (n s) (R y)+read (deriv n s) (E y)) := by abel
        _=_ := by rw [e₀];rfl
  · change (β • slot (e s) (V y,0)+sqrt (1-β^2) • (0:X))+momentum f (β • deriv e s) y=
      0+orow (η s) (deriv e s) p R E y
    rw [bR,bE,real_inner_smul_left,real_inner_comm (e s) (deriv e s),skE,rsmul]
    dsimp only [orow,β,e];simp only [zero_smul,smul_zero,mul_zero,add_zero,zero_add,smul_add]
end
end ColdStartV13.V0903TimeNativeSplit
#assert_standard_axioms ColdStartV13.V0903TimeNativeSplit.actual
