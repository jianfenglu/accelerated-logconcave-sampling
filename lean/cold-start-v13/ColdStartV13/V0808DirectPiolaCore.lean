import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitChartContinuity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ColdStartV13.VisitCoefficientConcreteInitial
import ColdStartV13.VisitFreshPhysicalSplit
import ColdStartV13.VisitCoefficientFreshRefresh
import ColdStartV13.VisitCoefficientBlockExtraction

/-! Shared, sign-independent physical Piola and Gaussian divergence computations.
Exact thin statements from the candidate for the positional direction, without
either direction-specific row, fit assumptions, or fresh-price graph. -/
namespace ColdStartV13.V0808DirectPiolaCore
open Set MeasureTheory
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "P" => (X×E)
local notation "Op" => (E→L[ℝ]E)

def jac (ψ : P→E) (z : P) : Op := (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ X E)
def lift (ψ : P→E) (z v : P) : P := (v.1, Ring.inverse (jac ψ z) (v.2-fderiv ℝ ψ z (v.1,0)))
omit [FiniteDimensional ℝ E] in
theorem jac_eq_fibre (ψ : P→E) (hψ : Differentiable ℝ ψ) (p : P) :
    jac ψ p=fderiv ℝ (fun a=>ψ (p.1,a)) p.2 := by
  have hi : HasFDerivAt (fun a : E=>(p.1,a)) (ContinuousLinearMap.inr ℝ X E) p.2 :=
    (hasFDerivAt_const (x:=p.2) p.1).prodMk (hasFDerivAt_id _)
  exact ((hψ p).hasFDerivAt.comp p.2 hi).fderiv.symm

private theorem inv_data (A : Op) (h : A.det≠0) :
    IsUnit A ∧ (∀ z,Ring.inverse A (A z)=z) ∧ ∀ z,A (Ring.inverse A z)=z := by
  let B := (A.toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv
  let e : Opˣ := ⟨B,B.symm,by apply ContinuousLinearMap.ext;intro x; exact B.apply_symm_apply x,
    by apply ContinuousLinearMap.ext;intro x; exact B.symm_apply_apply x⟩
  have he : (↑e : Op)=A := rfl
  have hi : Ring.inverse A=(B.symm : Op) := by rw [←he,Ring.inverse_unit];rfl
  exact ⟨⟨e,he⟩,fun z=>by rw [hi];exact B.symm_apply_apply z,fun z=>by rw [hi];exact B.apply_symm_apply z⟩

theorem lift_right (ψ : P→E) (z v : P) (hD : (jac ψ z).det≠0) :
    fderiv ℝ ψ z (lift ψ z v) = v.2 := by
  let k := (lift ψ z v).2
  have hsplit : lift ψ z v=(v.1,0)+(0,k) := by ext <;> simp [lift,k]
  rw [hsplit,map_add]
  change _ + jac ψ z k = _
  dsimp only [k,lift]
  rw [(inv_data (jac ψ z) hD).2.2 (v.2-fderiv ℝ ψ z (v.1,0))]
  abel

/-- Inverse-Jacobian Piola identity on the actual affine product chart.
The trace term in dj equals minus the tape divergence of the inverse
lift of a constant output direction, even for mixed center directions. -/
theorem divergence_lift (ψ : P→E) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ p, (jac ψ p).det≠0) (z v : P) :
    let w := lift ψ z v
    fderiv ℝ (fun a=> (lift ψ (z.1,a) v).2) z.2 =
      -(Ring.inverse (jac ψ z)).comp (fderiv ℝ (jac ψ) z w) := by
  intro w
  let I := ContinuousLinearMap.inr ℝ X E
  let T := fun p : P=>fderiv ℝ ψ p
  let η := fun p : P=>(lift ψ p v).2
  let U := fun p : P=>lift ψ p v
  have hT : Differentiable ℝ T := (hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one
  let B := jac ψ
  let J := fun p=>Ring.inverse (B p)
  have hB : Differentiable ℝ B := hT.clm_comp (differentiable_const (c:=I))
  have hJ : Differentiable ℝ J := by
    intro p
    obtain ⟨e,he⟩ := (inv_data (B p) (hpos p)).1
    have h := hasFDerivAt_ringInverse (𝕜:=ℝ) e
    rw [he] at h
    exact (h.comp p (hB p).hasFDerivAt).differentiableAt
  have hη : Differentiable ℝ η := hJ.clm_apply
    ((differentiable_const (c:=v.2)).sub (hT.clm_apply (differentiable_const (c:=(v.1,(0:E))))))
  have hU : HasFDerivAt U ((0 : P→L[ℝ]X).prod (fderiv ℝ η z)) z :=
    (hasFDerivAt_const (x:=z) v.1).prodMk (hη z).hasFDerivAt
  have he : (fun p=>T p (U p))=(fun _ : P=>v.2) := funext (fun p=>lift_right ψ p v (hpos p))
  have h0 := ((hT z).hasFDerivAt.clm_apply hU).fderiv
  rw [he,(hasFDerivAt_const (x:=z) v.2).fderiv] at h0
  let K := (ContinuousLinearMap.compL ℝ E P E).flip I
  have hd : HasFDerivAt B (K.comp (fderiv ℝ T z)) z := K.hasFDerivAt.comp z (hT z).hasFDerivAt
  have hI : HasFDerivAt (fun a : E=>(z.1,a)) I z.2 := (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id _)
  change fderiv ℝ (η ∘ fun a=>(z.1,a)) z.2 = _
  rw [((hη z).hasFDerivAt.comp z.2 hI).fderiv,hd.fderiv]
  apply ContinuousLinearMap.ext
  intro k
  have h := congrArg (fun C : P→L[ℝ]E => C (I k)) h0
  change (0:E) = T z (0, fderiv ℝ η z (I k)) + fderiv ℝ T z (I k) w at h
  have hsym : fderiv ℝ T z (I k) w=fderiv ℝ T z w (I k) :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  rw [hsym] at h
  have heq : B z (fderiv ℝ η z (I k)) = -(fderiv ℝ T z w (I k)) := by
    change T z (0,_) = _
    rw [←add_eq_zero_iff_eq_neg]
    exact h.symm
  change fderiv ℝ η z (I k) = -(Ring.inverse (B z) (fderiv ℝ T z w (I k)))
  rw [←(inv_data (B z) (hpos z)).2.1 (fderiv ℝ η z (I k)),heq,map_neg]
#print axioms divergence_lift
#print axioms lift_right
end
end ColdStartV13.V0808DirectPiolaCore


#assert_standard_axioms ColdStartV13.V0808DirectPiolaCore.lift_right
#assert_standard_axioms ColdStartV13.V0808DirectPiolaCore.divergence_lift

namespace ColdStartV13.V0808DirectPiolaMatrix
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.V0808DirectPiolaCore
open ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Y" => X×X
def split (a : W) : Y := (projectBlock false a, projectBlock true a)
theorem rejoin (a : W) : twoBlock (split a)=a := by
  ext ⟨b,k⟩
  cases b <;> simp [twoBlock,split]

theorem inverse_effect (P : W→W) (hP : Differentiable ℝ P) (e : W ≃ₜ W)
    (he : ∀ y,e y=y+P y) (hd : Differentiable ℝ e) (hd' : Differentiable ℝ e.symm)
    (ψ : Y→X) (hψ : Differentiable ℝ ψ) (hj : ∀y,(jac ψ y).det≠0)
    (hchart : ∀y,e (twoBlock y)=twoBlock (y.1,ψ y))
    (y : Y) (h : W) :
    let v := split h
    E₀ (fderiv ℝ P) (twoBlock y) h=twoBlock (lift ψ y v)-h := by
  intro v
  let T := twoBlock y
  let D := fderiv ℝ e T
  let J := fderiv ℝ e.symm (e T)
  have h1 : J.comp D=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd' (e T)).hasFDerivAt.comp T (hd T).hasFDerivAt).fderiv
    rw [show (⇑e.symm ∘ ⇑e)=id from funext e.symm_apply_apply, fderiv_id] at hc
    exact hc.symm
  have h2 : D.comp J=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd (e.symm (e T))).hasFDerivAt.comp (e T) (hd' (e T)).hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑e.symm)=id from funext e.apply_symm_apply, fderiv_id, e.symm_apply_apply] at hc
    exact hc.symm
  have hDe : A (fderiv ℝ P) T=D := by
    have hc := ((hasFDerivAt_id T).add (hP T).hasFDerivAt).fderiv
    rw [show (id+P)=(⇑e) from funext (fun y=>(he y).symm)] at hc
    exact hc.symm
  let e' : (W→L[ℝ]W)ˣ := ⟨D,J,h2,h1⟩
  have hi : Ring.inverse D=J := Ring.inverse_unit e'
  let g := fun z : Y=>(z.1,ψ z)
  let G := (ContinuousLinearMap.fst ℝ X X).prod (fderiv ℝ ψ y)
  have hG : HasFDerivAt g G y := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.prodMk (hψ y).hasFDerivAt
  have HH : D.comp twoBlock=twoBlock.comp G := by
    have hH := ((hd T).hasFDerivAt.comp y twoBlock.hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑(twoBlock (ι:=Fin d)))=twoBlock ∘ g from funext hchart,(twoBlock.hasFDerivAt.comp y hG).fderiv] at hH
    exact hH.symm
  have hg : G (lift ψ y v)=v := Prod.ext rfl (lift_right ψ y v (hj y))
  have hraw := congrArg (fun A : Y→L[ℝ]W => A (lift ψ y v)) HH
  simp only [ContinuousLinearMap.comp_apply,hg] at hraw
  have hin := congrArg J hraw
  change J (D (twoBlock (lift ψ y v)))=J (twoBlock v) at hin
  rw [←ContinuousLinearMap.comp_apply,h1,ContinuousLinearMap.id_apply,show twoBlock v=h from rejoin h] at hin
  change (Ring.inverse (A (fderiv ℝ P) T)) h-h=_
  rw [hDe,hi,hin]

/-- Definitionally the manuscript native tape, without importing an unrelated
local-price hierarchy solely for the adjoint's evaluation definition. -/
def tape (F : W→W→L[ℝ]W) (k : Bool×Fin d) (x z : X) : X :=
  projectBlock true ((F (twoBlock (x,z))).adjoint (basisDir k))

end
end ColdStartV13.V0808DirectPiolaMatrix
#assert_standard_axioms ColdStartV13.V0808DirectPiolaMatrix.inverse_effect
#print axioms ColdStartV13.V0808DirectPiolaMatrix.inverse_effect
namespace ColdStartV13.V0808DirectPiolaCompression
open Set Finset MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientFreshRefresh (port port_adj port_iso)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction (initialP)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitInitialOutputMarkedEnergy (Fout B)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.ForceMixing (meanForce)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
noncomputable section
variable {d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
def phi (F : (V I)→(V I)→L[ℝ](V I)) (i : I) : (V I)→(V I) := fun z=>(F z).adjoint (basisDir i)
def gauss (F : (V I)→(V I)→L[ℝ](V I)) (P : (ArraySpace m d)→L[ℝ](V I)) (k : I) (t v : (V I)) :=
  inner ℝ v (phi F k t) - LinearMap.trace ℝ (V I) (((fderiv ℝ (phi F k) t).comp (P.comp P.adjoint)).toLinearMap)

theorem phi_smooth (F : (V I)→(V I)→L[ℝ](V I)) (hF : ContDiff ℝ 2 F) (k : I) : ContDiff ℝ 2 (phi F k) := by
  let J := (ContinuousLinearMap.apply ℝ (V I) (basisDir k)).comp
    (ContinuousLinearMap.adjoint : ((V I)→L[ℝ](V I))≃ₗᵢ[ℝ]((V I)→L[ℝ](V I))).toContinuousLinearEquiv.toContinuousLinearMap
  exact J.contDiff.comp hF

theorem inc_adj {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] (b : B) :
    (includeBlock (ι:=ι) b).adjoint=projectBlock b := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro u v
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  simp [projectBlock,includeBlock_apply,ite_mul]

def tape (F : W→W→L[ℝ]W) (k : Bool×Fin d) (x : X) (z : X) :=
  projectBlock true (phi F k (twoBlock (x,z)))

theorem compressed (C : Data d) (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F) (k : Bool×Fin d) (x z : X) :
    gauss F (initialP C.p C.H d) k (twoBlock (x,z)) (includeBlock true z)=
      inner ℝ z (tape F k x z)-LinearMap.trace ℝ X (fderiv ℝ (tape F k x) z).toLinearMap := by
  let I := includeBlock (ι:=Fin d) true
  let R := projectBlock (ι:=Fin d) true
  let j := (0:Fin (Total C.p C.H)).castSucc
  let A := readBlock (d:=d) j
  have haa : A.comp A.adjoint=ContinuousLinearMap.id ℝ X := by
    change (readBlock j).comp (readBlock (d:=d) j).adjoint=_
    rw [←port_adj,ContinuousLinearMap.adjoint_adjoint,port_iso]
  have hp : (initialP C.p C.H d).comp (initialP C.p C.H d).adjoint=I.comp R := by
    change (I.comp A).comp (I.comp A).adjoint=_
    rw [ContinuousLinearMap.adjoint_comp]
    calc _=I.comp ((A.comp A.adjoint).comp I.adjoint) := rfl
         _=I.comp R := by rw [haa,ContinuousLinearMap.id_comp];rw [show I.adjoint=R from inc_adj true]
  let y := twoBlock (x,z)
  let D := fderiv ℝ (phi F k) y
  have hd : fderiv ℝ (tape F k x) z=R.comp (D.comp I) := by
    have hj := ((phi_smooth F hF k).differentiable (by decide) y).hasFDerivAt
    exact (R.hasFDerivAt.comp z (hj.comp z (I.hasFDerivAt.const_add (includeBlock false x)))).fderiv
  have hi : inner ℝ (I z) (phi F k y)=inner ℝ z (tape F k x z) := by
    rw [←I.adjoint_inner_right,show I.adjoint=R from inc_adj true]
    rfl
  unfold gauss
  rw [hp,hd]
  change inner ℝ (I z) (phi F k y)-LinearMap.trace ℝ W ((D.comp I).toLinearMap.comp R.toLinearMap)=_
  rw [hi,LinearMap.trace_comp_comm']
  rfl

end
end ColdStartV13.V0808DirectPiolaCompression
#assert_standard_axioms ColdStartV13.V0808DirectPiolaCompression.compressed
#print axioms ColdStartV13.V0808DirectPiolaCompression.compressed
