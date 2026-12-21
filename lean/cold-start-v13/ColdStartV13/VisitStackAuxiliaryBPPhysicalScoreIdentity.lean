import ColdStartV13.VisitStackAuxiliaryBPAmbientScore
import ColdStartV13.VisitStackAuxiliaryBPTransverseColumn
import ColdStartV13.VisitStackAuxiliaryBPSelectedSpatial

namespace ColdStartV13.VisitStackAuxiliaryBPPhysicalScoreIdentity
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitTerminalActualUpperLaw (Block unpack)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead)
open ColdStartV13.VisitTerminalRoughSelectedFisher (score)
open ColdStartV13.VisitStackAuxiliaryBPObservedMarks (U F0)
open ColdStartV13.VisitStackAuxiliaryBPTransverseColumn (transverse)
open scoped RealInnerProductSpace ContDiff BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "T" => State d (n+1)
local notation "B" => Block d n

def shearTest (j : Fin (n+1)) (t : ℝ) : T→L[ℝ]T :=
  (ContinuousLinearMap.fst ℝ X A+t • peek j).prod (ContinuousLinearMap.snd ℝ X A)

def posTest : X→L[ℝ]T := ContinuousLinearMap.inl ℝ X A
def arrayTest (W : X→L[ℝ]A) : X→L[ℝ]T := (ContinuousLinearMap.inr ℝ X A).comp W

def vec (K : T→L[ℝ]ℝ) (P : X→L[ℝ]T) : X := (toDual ℝ X).symm (K.comp P)

theorem vec_test (K : T→L[ℝ]ℝ) (P : X→L[ℝ]T) (q : X) :
    inner ℝ (vec K P) q=K (P q) := toDual_symm_apply

/-- Corrected U and F₀ for the true upper packed B_p mark, using the
very same selected k that supplies original Fisher and momentum.
The native preshear book supplies the single covector K; a genuine
orthogonal spare test removes its raw likelihood derivative. -/
theorem actual (η : Fin n→ℝ) (i : Fin n) (r t : ℝ)
    (g : T→ℝ) (hg : ContDiff ℝ 2 g) (hgP : ∀z,0<g z)
    (J₀ J₁ : X→ℝ) (hJ₀ : Differentiable ℝ J₀) (hJ₁ : Differentiable ℝ J₁)
    (b : Fin (n+1)→ℝ) (k : Joint X→ℝ) (hk : ContDiff ℝ 1 k) (hkP : ∀z,0<k z)
    (x y : T) (z : B) (hz : unpack z=y) (K : T→L[ℝ]ℝ) :
    let W := lift (d:=d) (transverse η r)
    let old := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b
    let new := VisitStackAuxiliaryBPAmbientScore.rel g J₁
    let u := score k J₀ (rawRead b x)
    let dlt := vec K posTest
    let h := vec K (arrayTest W)
    DifferentiableAt ℝ old x →
    (lift (d:=d) b).adjoint.comp W=0 →
    (∀v,fderiv ℝ new y (shearTest i.castSucc t v)-fderiv ℝ old x v=K v) →
    U (g ∘ unpack) J₁ z=u+dlt ∧
      F0 (g ∘ unpack) η r z=h-(t*η i) • (u+dlt) := by
  intro W old new u dlt h hOld hOrth hBook
  have hPos (q : X) : shearTest (d:=d) i.castSucc t (q,0)=(q,0) := by
    change (q+t • peek i.castSucc ((0:X),(0:A)),(0:A))=(q,0)
    have h0 : peek i.castSucc ((0:X),(0:A))=0 := map_zero _
    rw [h0,smul_zero,add_zero]
  have hArray (q : X) : shearTest (d:=d) i.castSucc t (0,W q)=((t*η i) • q,W q) := by
    apply Prod.ext
    · change (0:X)+t • readBlock i.castSucc (W q)=(t*η i) • q
      rw [VisitStackAuxiliaryBPTransverseColumn.read,zero_add,smul_smul]
    · rfl
  have hU : U (g ∘ unpack) J₁ z=u+dlt := by
    apply ext_inner_right ℝ
    intro q
    rw [VisitStackAuxiliaryBPAmbientScore.position g hg hgP J₁ hJ₁ z q,hz,inner_add_left,
      vec_test,←VisitStackAuxiliaryBPSelectedSpatial.actual J₀ hJ₀ k hk hkP b x q]
    have hq := hBook (q,0)
    rw [hPos q] at hq
    change fderiv ℝ new y (q,0)=fderiv ℝ old x (q,0)+K (q,0)
    linarith only [hq]
  refine ⟨hU,?_⟩
  rw [←hU]
  apply ext_inner_right ℝ
  intro q
  rw [VisitStackAuxiliaryBPAmbientScore.transverse_test g hg hgP J₁ hJ₁ η r z q,hz,
    inner_sub_left,real_inner_smul_left,vec_test,VisitStackAuxiliaryBPAmbientScore.position g hg hgP J₁ hJ₁ z q,hz]
  have hq := hBook (0,W q)
  rw [hArray q,VisitStackAuxiliaryBPTransverseColumn.raw_zero J₀ b (transverse η r)
    k hk hkP hOrth x.1 q x.2 hOld,sub_zero] at hq
  have hs : ((t*η i) • q,W q)=(t*η i) • ((q,0):T)+(0,W q) := by simp
  rw [hs,map_add,map_smul,smul_eq_mul] at hq
  change fderiv ℝ new y (0,W q)=K (0,W q)-(t*η i)*fderiv ℝ new y (q,0)
  linarith only [hq]

end
end ColdStartV13.VisitStackAuxiliaryBPPhysicalScoreIdentity
#print axioms ColdStartV13.VisitStackAuxiliaryBPPhysicalScoreIdentity.actual
