import ColdStartV13.V13SignedAngularExactTape
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Ring.Units
import ColdStartV13.V13SignedAngularAllJointPaths
import ColdStartV13.V13SignedAngularPackedTape
import ColdStartV13.V13SignedAngularSlopeJet
import ColdStartV13.V13SignedAngularPackedInverse
import ColdStartV13.V13SignedAngularInverseSpatialBank
import ColdStartV13.ImplicitRowNormalizedBlocks
import ColdStartV13.ImplicitRowVolterra
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import ColdStartV13.V13SignedAngularSkewNorm

section
-- module fragment SmoothTapeRing
open Set Filter
open scoped ContDiff Topology
namespace ColdStartV13.SignedAngularSmoothTapeRing
noncomputable section
local instance (p:Prop) : Decidable p := Classical.propDecidable p
variable {X R:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing R] [NormedAlgebra ℝ R]

/-- The joint coefficient algebra is local to the original admissible
parameter region. Values off this region are irrelevant; no fictitious
global analytic continuation of the force is used. -/
def field (S:Set X):Subring (X→R) where
  carrier:=fun f=>ContDiffOn ℝ ∞ f S
  zero_mem':=contDiffOn_const
  one_mem':=contDiffOn_const
  add_mem':=fun {_f _g} hf hg=>hf.add hg
  mul_mem':=fun {_f _g} hf hg=>hf.mul hg
  neg_mem':=fun {_f} hf=>hf.neg

instance fieldCoeFun (S:Set X):CoeFun (field (R:=R) S) (fun _=>X→R):=⟨Subtype.val⟩

theorem smoothAt {S:Set X} (hS:IsOpen S) (f:field (R:=R) S) {x:X} (hx:x∈S):
    ContDiffAt ℝ ∞ (f:X→R) x:=f.property.contDiffAt (hS.mem_nhds hx)

def dirField (S:Set X) (u:X) (f:X→R) (x:X):R:=
  if x∈S then fderiv ℝ f x u else 0

theorem dirField_at {S:Set X} (hS:IsOpen S) (u:X) (f:X→R) {x:X} (hx:x∈S):
    dirField S u f=ᶠ[𝓝 x]fun y=>fderiv ℝ f y u:=
  by
  filter_upwards [hS.mem_nhds hx] with y hy
  exact ite_eq_left hy

theorem dir_mem {S:Set X} (hS:IsOpen S) (u:X) (f:field (R:=R) S):
    ContDiffOn ℝ ∞ (dirField S u f) S:=by
  intro x hx
  have hbase:ContDiffAt ℝ ∞ (fun y=>fderiv ℝ (f:X→R) y u) x:=
    ((smoothAt hS f hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact (hbase.congr_of_eventuallyEq (dirField_at hS u (f:X→R) hx)).contDiffWithinAt

/-- Directional derivative endomorphism on the genuine local
smooth-function algebra. Outside S, take zero so that additivity
and the product rule are global identities of representatives. -/
def D {S:Set X} (hS:IsOpen S) (u:X) : field (R:=R) S→+field (R:=R) S :=
  { toFun:=fun f=>⟨dirField S u f,dir_mem hS u f⟩,
    map_zero':=by
      apply Subtype.ext
      funext x
      simp [dirField],
    map_add':=fun f g=>by
      apply Subtype.ext
      funext x
      by_cases hx:x∈S
      · change dirField S u ((f:X→R)+(g:X→R)) x=dirField S u f x+dirField S u g x
        simp only [dirField,ite_eq_left hx]
        rw [fderiv_add ((smoothAt hS f hx).differentiableAt (by simp))
          ((smoothAt hS g hx).differentiableAt (by simp)),_root_.add_apply]
      · change dirField S u ((f:X→R)+(g:X→R)) x=dirField S u f x+dirField S u g x
        simp [dirField,hx] }

theorem D_read {S:Set X} (hS:IsOpen S) (u:X) (f:field (R:=R) S) {x:X} (hx:x∈S):
    (D hS u f:X→R) x=fderiv ℝ (f:X→R) x u:=by simp [D,dirField,hx]

theorem D_leibniz {S:Set X} (hS:IsOpen S) (u:X) (f g:field (R:=R) S):
    D hS u (f*g)=D hS u f*g+f*D hS u g:=by
  apply Subtype.ext
  funext x
  change dirField S u ((f:X→R)*(g:X→R)) x=
    dirField S u f x*g x+f x*dirField S u g x
  by_cases hx:x∈S
  · simp only [dirField,ite_eq_left hx]
    have hf:HasFDerivAt (f:X→R) (fderiv ℝ (f:X→R) x) x:=((smoothAt hS f hx).differentiableAt (by simp)).hasFDerivAt
    have hg:HasFDerivAt (g:X→R) (fderiv ℝ (g:X→R) x) x:=((smoothAt hS g hx).differentiableAt (by simp)).hasFDerivAt
    have hm: fderiv ℝ ((f:X→R)*(g:X→R)) x (u:X)=
        fderiv ℝ (f:X→R) x u*g x+f x*fderiv ℝ (g:X→R) x u:=by
      rw [(hf.mul' hg).fderiv]
      change f x * fderiv ℝ (g:X→R) x u + fderiv ℝ (f:X→R) x u * g x=_
      exact add_comm _ _
    exact hm
  · simp [dirField,hx]

def liftedCLM (S:Set X) (L:R→L[ℝ]R):field (R:=R) S→+field (R:=R) S :=
  { toFun:=fun f=>⟨L ∘ f,L.contDiff.comp_contDiffOn f.property⟩,
    map_zero':=by apply Subtype.ext; funext x;exact map_zero L,
    map_add':=fun f g=>by apply Subtype.ext;funext x;exact map_add L (f x) (g x) }

theorem D_CLM {S:Set X} (hS:IsOpen S) (u:X) (L:R→L[ℝ]R) (f:field (R:=R) S):
    D hS u (liftedCLM S L f)=liftedCLM S L (D hS u f):=by
  apply Subtype.ext
  funext x
  change dirField S u (L ∘ f) x=L (dirField S u f x)
  by_cases hx:x∈S
  · simp only [dirField,ite_eq_left hx]
    rw [(L.hasFDerivAt.comp x ((smoothAt hS f hx).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  · simp [dirField,hx]

theorem D_commute {S:Set X} (hS:IsOpen S) (u v:X) (f:field (R:=R) S):
    D hS u (D hS v f)=D hS v (D hS u f):=by
  apply Subtype.ext
  funext x
  by_cases hx:x∈S
  · have hF:ContDiffAt ℝ 2 (f:X→R) x:=(smoothAt hS f hx).of_le (by simp)
    have hdf:ContDiffAt ℝ 1 (fderiv ℝ (f:X→R)) x:=hF.fderiv_right (by norm_num)
    have hv: fderiv ℝ (dirField S v f) x=(ContinuousLinearMap.apply ℝ R v).comp (fderiv ℝ (fderiv ℝ (f:X→R)) x):=by
      rw [(dirField_at hS v (f:X→R) hx).fderiv_eq]
      exact ((ContinuousLinearMap.apply ℝ R v).hasFDerivAt.comp x (hdf.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hu: fderiv ℝ (dirField S u f) x=(ContinuousLinearMap.apply ℝ R u).comp (fderiv ℝ (fderiv ℝ (f:X→R)) x):=by
      rw [(dirField_at hS u (f:X→R) hx).fderiv_eq]
      exact ((ContinuousLinearMap.apply ℝ R u).hasFDerivAt.comp x (hdf.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    simp only [D_read hS _ _ hx]
    change fderiv ℝ (dirField S v f) x u=fderiv ℝ (dirField S u f) x v
    rw [hv,hu]
    exact (hF.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq u v
  · change dirField S u _ x = dirField S v _ x
    simp [dirField,hx]

end
end ColdStartV13.SignedAngularSmoothTapeRing
#print axioms ColdStartV13.SignedAngularSmoothTapeRing.D_leibniz
#print axioms ColdStartV13.SignedAngularSmoothTapeRing.D_CLM
#print axioms ColdStartV13.SignedAngularSmoothTapeRing.D_commute

end

section
-- module fragment GradTape
open Finset Set
open ColdStartV13.SignedAngularSmoothTapeRing
namespace ColdStartV13.SignedAngularGradTape
noncomputable section
variable {X R I J:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing R] [NormedAlgebra ℝ R] [Fintype I] [Fintype J]
variable {S:Set X}
local notation "F"=>field (R:=R) S

def rightMul (b:F):F→+F where
  toFun a:=a*b
  map_zero':=zero_mul _
  map_add':=fun x y=>add_mul x y b

def leftMul (a:F):F→+F where
  toFun b:=a*b
  map_zero':=mul_zero _
  map_add':=fun x y=>mul_add a x y

/-- Rank-one column matrices Eᵢⱼ insert exactly one active noise
column into the jth full spatial direction. The score is a fixed
original Gaussian coordinate and the scalar levelling factor ρ²
is frozen before any angular derivative. -/
def gradDiv (hS:IsOpen S) (ρ₂:F) (dIn:I→X) (dOut:J→X)
    (score:I→F) (col:I→J→F):F→+F:=
  (leftMul ρ₂).comp (∑ i:I,∑j:J,
    (D hS (dOut j)).comp ((rightMul (col i j)).comp (leftMul (score i)-D hS (dIn i))))

/-- Opposite orientation for the transpose coefficient; the same
Gaussian contraction label appears on rows, not on the old columns. -/
def gradDivT (hS:IsOpen S) (ρ₂:F) (dIn:I→X) (dOut:J→X)
    (score:I→F) (row:I→J→F):F→+F:=
  (leftMul ρ₂).comp (∑ i:I,∑j:J,
    (D hS (dOut j)).comp ((leftMul (row i j)).comp (leftMul (score i)-D hS (dIn i))))

theorem gradDiv_read (hS:IsOpen S) (ρ₂:F) (dIn:I→X) (dOut:J→X)
    (score:I→F) (col:I→J→F) (X₀:F):
    gradDiv hS ρ₂ dIn dOut score col X₀ =
      ρ₂*∑ i:I,∑ j:J,D hS (dOut j) ((score i*X₀-D hS (dIn i) X₀)*col i j):=by
  simp only [gradDiv,AddMonoidHom.comp_apply,AddMonoidHom.coe_finsetSum,Finset.sum_apply,AddMonoidHom.sub_apply,leftMul,rightMul,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]

theorem gradDivT_read (hS:IsOpen S) (ρ₂:F) (dIn:I→X) (dOut:J→X)
    (score:I→F) (row:I→J→F) (X₀:F):
    gradDivT hS ρ₂ dIn dOut score row X₀ =
      ρ₂*∑ i:I,∑ j:J,D hS (dOut j) (row i j*(score i*X₀-D hS (dIn i) X₀)):=by
  simp only [gradDivT,AddMonoidHom.comp_apply,AddMonoidHom.coe_finsetSum,Finset.sum_apply,AddMonoidHom.sub_apply,leftMul,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]

theorem angle_commute (hS:IsOpen S) (u:X) (ρ₂:F) (dIn:I→X) (dOut:J→X)
    (score:I→F) (col:I→J→F) (hρ:D hS u ρ₂=0)
    (hscore:∀i,D hS u (score i)=0) (hcol:∀i j,D hS u (col i j)=0) (X₀:F):
    D hS u (gradDiv hS ρ₂ dIn dOut score col X₀)=gradDiv hS ρ₂ dIn dOut score col (D hS u X₀):=by
  rw [gradDiv_read,gradDiv_read,D_leibniz hS u,hρ,zero_mul,zero_add]
  simp only [map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [D_commute hS u (dOut j),D_leibniz hS u,hcol,mul_zero,add_zero,map_sub,D_leibniz hS u,hscore,zero_mul,zero_add,
    D_commute hS u (dIn i)]

theorem angle_commuteT (hS:IsOpen S) (u:X) (ρ₂:F) (dIn:I→X) (dOut:J→X)
    (score:I→F) (row:I→J→F) (hρ:D hS u ρ₂=0)
    (hscore:∀i,D hS u (score i)=0) (hrow:∀i j,D hS u (row i j)=0) (X₀:F):
    D hS u (gradDivT hS ρ₂ dIn dOut score row X₀)=gradDivT hS ρ₂ dIn dOut score row (D hS u X₀):=by
  rw [gradDivT_read,gradDivT_read,D_leibniz hS u,hρ,zero_mul,zero_add]
  simp only [map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [D_commute hS u (dOut j),D_leibniz hS u,hrow,zero_mul,zero_add,map_sub,D_leibniz hS u,hscore,zero_mul,zero_add,
    D_commute hS u (dIn i)]
end
end ColdStartV13.SignedAngularGradTape
#print axioms ColdStartV13.SignedAngularGradTape.angle_commute
#print axioms ColdStartV13.SignedAngularGradTape.angle_commuteT

end

section
-- module fragment InverseField
open Set Filter
open scoped Topology ContDiff
open ColdStartV13.SignedAngularSmoothTapeRing
namespace ColdStartV13.SignedAngularInverseField
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {X R:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

def chartUnitOutside (S:Set X) (A:X→R) (x:X):R:=if x∈S then A x else 1

omit [CompleteSpace R] in
theorem chart_smooth {S:Set X} (hS:IsOpen S) {A:X→R} (hA:ContDiffOn ℝ ∞ A S):
    ContDiffOn ℝ ∞ (chartUnitOutside S A) S:=by
  intro x hx
  have e:chartUnitOutside S A=ᶠ[𝓝 x]A:=by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact ite_eq_left hy
  exact ((hA.contDiffAt (hS.mem_nhds hx)).congr_of_eventuallyEq e).contDiffWithinAt

def chart (S:Set X) (hS:IsOpen S) (A:X→R) (hA:ContDiffOn ℝ ∞ A S):field (R:=R) S:=
  ⟨chartUnitOutside S A,chart_smooth hS hA⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem chart_unit (S:Set X) (A:X→R) (h:∀x∈S,IsUnit (A x)) (x:X):
    IsUnit (chartUnitOutside S A x):=by
  by_cases hx:x∈S
  · simpa only [chartUnitOutside,ite_eq_left hx] using h x hx
  · simp [chartUnitOutside,hx]

/-- All finite inverse jets can be treated as a member of the
physical local field algebra. No claim is made about physical
dynamics outside the admissible region; there the chart is only
the identity for purposes of the algebra. -/
def inverse {S:Set X} (hS:IsOpen S) (A:field (R:=R) S) (h:∀x,IsUnit (A x)):
    field (R:=R) S:=
  ⟨fun x=>Ring.inverse (A x),fun x hx=>by
    obtain ⟨u,hu⟩:=h x
    have hInv:ContDiffAt ℝ ∞ (Ring.inverse:R→R) (A x):=by
      rw [←hu]
      exact (analyticAt_inverse (𝕜:=ℝ) u).contDiffAt
    exact (hInv.comp x (smoothAt hS A hx)).contDiffWithinAt⟩

theorem chart_inverse_right {S:Set X} (hS:IsOpen S) (A:field (R:=R) S) (h:∀x,IsUnit (A x)):
    A*inverse hS A h=1:=by
  apply Subtype.ext
  funext x
  obtain ⟨u,hu⟩:=h x
  change A x*Ring.inverse (A x)=1
  rw [←hu,Ring.inverse_unit]
  exact u.val_inv

theorem chart_inverse_left {S:Set X} (hS:IsOpen S) (A:field (R:=R) S) (h:∀x,IsUnit (A x)):
    inverse hS A h*A=1:=by
  apply Subtype.ext
  funext x
  obtain ⟨u,hu⟩:=h x
  change Ring.inverse (A x)*A x=1
  rw [←hu,Ring.inverse_unit]
  exact u.inv_val
end
end ColdStartV13.SignedAngularInverseField
#print axioms ColdStartV13.SignedAngularInverseField.chart_inverse_right
#print axioms ColdStartV13.SignedAngularInverseField.chart_inverse_left

end

section
-- module fragment ActualDomain
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularAllJointPaths ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularPackedTape
open ColdStartV13.GainActualForwardClock ColdStartV13.GainFieldLipschitz
open ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
namespace ColdStartV13.SignedAngularActualDomain
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "D"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)

def region (t ψ:ℝ):Set (ℝ×D):={p|t^2+(signedAngle ψ p.1)^2<1}

theorem region_open (t ψ:ℝ):IsOpen (region (ι:=ι) t ψ):=by
  unfold region
  exact isOpen_lt (by unfold signedAngle;fun_prop) continuous_const

/-- The real target under the original C¹ hypothesis has one actual
posterior path smooth to all finite orders on its admissible signed
strip. The chosen actual chart can be used in the local differential
algebra, without recomputing the Volterra branch for each order. -/
theorem original_domain {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x):
    ∃ Y Q:ℝ×D→Path,
      ContDiffOn ℝ ∞ Y (region t ψ) ∧ ContDiffOn ℝ ∞ Q (region t ψ) ∧
      (∀ p∈region t ψ,
        Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
        ∀ u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u)) ∧
      ContDiffOn ℝ ∞ (ΦTape r t ψ Q) (region t ψ):=by
  let a₀:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF:ContDiff ℝ 1 F:=by
    let L:E→L[ℝ]E:=Real.sqrt a • ContinuousLinearMap.id ℝ E
    exact hU.comp L.contDiff
  have hGrad:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hU.continuous x₀ hmode)
  have hEq {b:ℝ} (hb:0<b) (y:E):meanForce (gibbs F) F b y=posteriorForce F b y:=
    meanForce_eq_gradient_smoothed hF hGrad hInt hb y
  have hG(n:ℕ):ContDiffOn ℝ n (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode n).congr (fun y hy=>(hEq hy.1 y.2).symm)
  have hForce (s:ℝ) (hs:0<s) (hsr:s≤r):LipschitzWith a₀ (posteriorForce F s):=by
    rw [←funext (hEq hs)]
    exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode s hs (hsr.trans hr1)
  obtain ⟨Y,Q,hN,hE⟩:=joint_all_finite (a:=a₀) (t:=t) (ψ:=ψ) hr hr1 hsmall hG hForce
  have hY:ContDiffOn ℝ ∞ Y (region t ψ):=fun p hp=>
    contDiffWithinAt_infty.mpr (fun n=>((hN n p hp).1).contDiffWithinAt)
  have hQ:ContDiffOn ℝ ∞ Q (region t ψ):=fun p hp=>
    contDiffWithinAt_infty.mpr (fun n=>((hN n p hp).2).contDiffWithinAt)
  refine ⟨Y,Q,hY,hQ,hE,?_⟩
  intro p hp
  exact contDiffWithinAt_infty.mpr (fun n=>(ΦTape_contDiffAt n r t ψ Q p (hN n p hp).2).contDiffWithinAt)

end
end ColdStartV13.SignedAngularActualDomain
#print axioms ColdStartV13.SignedAngularActualDomain.original_domain

end

section
-- module fragment GainAtoms
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowNormalizedBlocks
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularPackedInverse
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularSlopeJet ColdStartV13.SignedAngularChart
open ColdStartV13.V13OrderedGainGeometry (vertRamp ramp_bounds)
open ColdStartV13.SignedAngularInverseSpatialBank ColdStartV13.ClockMatrixInverse
open ColdStartV13.VisitGaussianInverseSlots
namespace ColdStartV13.SignedAngularGainAtoms
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "D"=>V (Option Bool×ι)
local notation "R"=>D→L[ℝ]D

/-- The actual gain insertion padded by a zero center output. -/
def paddedGain (a b:ℝ):R:=
  ((a • includeBlock (some false)+b • includeBlock (some true)):E→L[ℝ]D).comp (projectBlock none)

omit [DecidableEq ι] in
/-- A selected real coordinate block inclusion is an isometry. -/
theorem includeBlock_norm {B:Type} [Fintype B] [DecidableEq B] (b:B) (v:E):
    ‖includeBlock b v‖=‖v‖:=by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  calc
    _=∑ q:B,if q=b then ∑ i:ι,(v i)^2 else 0:=by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h:q=b <;> simp [includeBlock_apply,h]
    _=_:=by simp

omit [DecidableEq ι] in
theorem center_proj_norm : ‖(projectBlock (ι:=ι) (none:Option Bool))‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [one_mul]
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp only [projectBlock_apply]
  exact Finset.single_le_sum (fun b (_:b∈Finset.univ)=>Finset.sum_nonneg (fun i _=>sq_nonneg (z (b,i))))
    (Finset.mem_univ (none:Option Bool))

omit [DecidableEq ι] in
theorem padded_gain_norm (a b:ℝ):‖(paddedGain a b:R)‖≤|a|+|b|:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let x:=projectBlock (ι:=ι) (none:Option Bool) z
  have hx:‖x‖≤‖z‖:=
    ((projectBlock (ι:=ι) (none:Option Bool)).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) center_proj_norm)
  change ‖a • includeBlock (some false) x+b • includeBlock (some true) x‖≤_
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,includeBlock_norm,includeBlock_norm,←add_mul]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

def scaledTangent (ψ ρ:ℝ) (u:UnitInterval):R:=
  paddedGain 0 ((tangent ψ u).2/ρ^2)

def signedSlopeAtom (t ψ z s:ℝ) (k:ℕ):R:=
  paddedGain (iteratedDeriv k (fun q=>V13OrderedGainGeometry.slope t (signedAngle ψ q) false s) z)
    (iteratedDeriv k (fun q=>V13OrderedGainGeometry.slope t (signedAngle ψ q) true s) z)

omit [DecidableEq ι] in
theorem slope_atom_norm (t ψ z s:ℝ) (k:ℕ)
    (hd:t^2+(signedAngle ψ z)^2<1) (hψ:|ψ|≤1):
    ‖(signedSlopeAtom t ψ z s k:R)‖≤4:=
  (padded_gain_norm _ _).trans ((add_le_add
    (signed_slope_budget hd hψ s false k) (signed_slope_budget hd hψ s true k)).trans_eq (by norm_num))

omit [DecidableEq ι] in
theorem scaled_tangent_norm {L R₀ t z:ℝ}
    (hL:1≤L) (hR:0<R₀) (hR₁:R₀≤1) (ht:0≤t) (ht₁:t≤Real.sqrt (1-R₀^2))
    (hz:z∈Set.Icc (0:ℝ) 1) (u:UnitInterval) :
    let ψ:=R₀^2/L
    let ρ:=Real.sqrt (1-t^2-(signedAngle ψ z)^2)
    ‖(scaledTangent ψ ρ u:R)‖≤2/L:=by
  intro ψ ρ
  have h:=physical_schedule_scale hL hR hR₁ ht ht₁ hz u
  have hρ:0<ρ^2:=sq_pos_of_pos h.1
  have ht':|(tangent ψ u).2|≤2*ρ^2/L:=
    (le_max_right ‖(tangent ψ u).1‖ ‖(tangent ψ u).2‖).trans h.2.2.1
  unfold scaledTangent
  refine (padded_gain_norm _ _).trans ?_
  rw [abs_zero,zero_add,abs_div,abs_of_pos hρ,div_le_iff₀ hρ]
  convert ht' using 1
  ring

end
end ColdStartV13.SignedAngularGainAtoms
#print axioms ColdStartV13.SignedAngularGainAtoms.slope_atom_norm
#print axioms ColdStartV13.SignedAngularGainAtoms.scaled_tangent_norm

end

section
-- module fragment TwoLeg
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularTwoLeg
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "Path"=>C(UnitInterval,E)
local notation "Tape"=>Path×Path

def fullEnd : UnitInterval:=⟨1,by norm_num⟩

def onePrefix : Path→L[ℝ]Path:=
  prefixCLM (fun _:ℝ=>1) (integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne)

def constPath : E→L[ℝ]Path:=
  { toLinearMap :=
      { toFun:=ContinuousMap.const UnitInterval,
        map_add':=fun _ _=>by ext1; rfl,
        map_smul':=fun _ _=>by ext1; rfl },
    cont:=by
      apply LipschitzWith.continuous (K:=1)
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [dist_eq_norm,NNReal.coe_one,one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _=>le_rfl) }

def endFull : Path→L[ℝ]Path:=
  constPath.comp ((ContinuousMap.evalCLM ℝ fullEnd).comp onePrefix)

/-- Time integration of the actual two consecutive calibrated legs,
in their local unit intervals. The half widths are exact. The second
leg receives the accumulated prefix of the first leg. -/
def prefixTape (r:ℝ) : Tape→L[ℝ]Tape:=
  (r/2) •
    ((onePrefix.comp (ContinuousLinearMap.fst ℝ Path Path)).prod
       ((endFull.comp (ContinuousLinearMap.fst ℝ Path Path))+
        (onePrefix.comp (ContinuousLinearMap.snd ℝ Path Path))))

omit [CompleteSpace E] in
theorem prefixTape_formula (r:ℝ) (F:Tape) (u:UnitInterval):
    ((prefixTape r F).1 u,(prefixTape r F).2 u)=
      ((r/2) • (∫ s in Icc (0:ℝ) (u:ℝ),extend F.1 s),
        (r/2) • ((∫ s in Icc (0:ℝ) 1,extend F.1 s)+(∫ s in Icc (0:ℝ) (u:ℝ),extend F.2 s))) :=by
  change ((r/2) • onePrefix F.1 u,(r/2) • (onePrefix F.1 fullEnd+onePrefix F.2 u))=_
  simp only [onePrefix,prefixCLM_apply,one_smul,fullEnd]

omit [CompleteSpace E] in
theorem onePrefix_norm : ‖(onePrefix:Path→L[ℝ]Path)‖≤1:=by
  have H:=prefixCLM_norm (E:=E) (fun _:ℝ=>1) (integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne)
  change ‖(onePrefix:Path→L[ℝ]Path)‖≤_ at H
  simpa [Real.volume_real_Icc] using H

omit [CompleteSpace E] in
set_option maxHeartbeats 600000 in
theorem prefixTape_bound (r:ℝ) (hr:0≤r) : ‖(prefixTape r:Tape→L[ℝ]Tape)‖≤r:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  have h₀(w:Path):‖onePrefix w‖≤‖w‖:=
    (onePrefix.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) onePrefix_norm)
  have h₁:‖endFull v.1‖≤‖v.1‖:=
    ((ContinuousMap.norm_le _ (norm_nonneg v.1)).mpr
      (fun _=>((onePrefix v.1).norm_coe_le_norm fullEnd).trans (h₀ v.1)))
  have hF:‖v.1‖≤‖v‖:=le_max_left _ _
  have hS:‖v.2‖≤‖v‖:=le_max_right _ _
  change ‖(r/2) • (onePrefix v.1,endFull v.1+onePrefix v.2)‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤r/2)]
  have hh:‖(onePrefix v.1,endFull v.1+onePrefix v.2)‖≤2*‖v‖:=by
    apply max_le
    · exact ((h₀ v.1).trans hF).trans (by linarith [norm_nonneg v])
    · exact (norm_add_le _ _).trans (by linarith [h₁,h₀ v.2])
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)


end
end ColdStartV13.SignedAngularTwoLeg
#print axioms ColdStartV13.SignedAngularTwoLeg.prefixTape_formula
#print axioms ColdStartV13.SignedAngularTwoLeg.prefixTape_bound

end

section
-- module fragment AugmentedCoefficient
open InnerProductSpace
open ColdStartV13.SignedAngularSkewNorm
namespace ColdStartV13.SignedAngularAugmentedCoefficient
noncomputable section
variable {E W X:Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Two original Gaussian columns of the literal canonical augmented
center term, after orthogonal zero-padding. -/
theorem center_read (N:W→L[ℝ]X) (e:E→L[ℝ]X) (J:W→L[ℝ]W) (A:X→L[ℝ]X)
    (h:E→L[ℝ]W) (hA:A.comp N=N.comp J)
    (hN:N.adjoint.comp N=ContinuousLinearMap.id ℝ W):
    ((A.comp e).comp ((N.comp h).adjoint.comp A.adjoint)).comp N=
      (A.comp e).comp (h.adjoint.comp J.adjoint):=by
  have hc:N.adjoint.comp (A.adjoint.comp N)=J.adjoint:=by
    rw [←ContinuousLinearMap.comp_assoc,←ContinuousLinearMap.adjoint_comp,hA,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc,hN,ContinuousLinearMap.comp_id]
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc,hc]

/-- The original per-leg skew row is the literal augmented
matrix word used by the angular product tape, with rH replaced
by B J e₀, and with exactly the same original Gaussian columns. -/
theorem skew_read (N:W→L[ℝ]X) (e:E→L[ℝ]X) (J:W→L[ℝ]W) (A:X→L[ℝ]X)
    (B:X→L[ℝ]E) (H:E→L[ℝ]E) (h d:E→L[ℝ]W) (r:ℝ)
    (hA:A.comp N=N.comp J) (hN:N.adjoint.comp N=ContinuousLinearMap.id ℝ W)
    (hB:B.comp (A.comp e)=r • H):
    let S:=(A.comp (N.comp h)).comp ((B.comp (A.comp e)).comp (A.comp (N.comp d)).adjoint)-
      (A.comp (N.comp d)).comp ((B.comp (A.comp e)).comp (A.comp (N.comp h)).adjoint)
    S.comp N = r • N.comp (skewBank J H h d):=by
  intro S
  have h₁(v:E→L[ℝ]W):A.comp (N.comp v)=N.comp (J.comp v):=by
    rw [←ContinuousLinearMap.comp_assoc,hA,ContinuousLinearMap.comp_assoc]
  have h₂(v:E→L[ℝ]W):((A.comp (N.comp v)).adjoint).comp N=(J.comp v).adjoint:=by
    rw [h₁,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc,hN,ContinuousLinearMap.comp_id]
  have ha(v:E→L[ℝ]W)(w:W):((A.comp (N.comp v)).adjoint) (N w)=((J.comp v).adjoint) w:=
    congrArg (fun L:W→L[ℝ]E=>L w) (h₂ v)
  have hb(u:E):B (A (e u))=r • H u:=congrArg (fun L:E→L[ℝ]E=>L u) hB
  have hh(v:E→L[ℝ]W)(u:E):A (N (v u))=N (J (v u)):=
    congrArg (fun L:E→L[ℝ]X=>L u) (h₁ v)
  apply ContinuousLinearMap.ext
  intro w
  simp only [S,ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.smul_apply,
    ha,hb,hh,map_smul,skewBank,map_sub,smul_sub]
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]
end
end ColdStartV13.SignedAngularAugmentedCoefficient
#print axioms ColdStartV13.SignedAngularAugmentedCoefficient.center_read
#print axioms ColdStartV13.SignedAngularAugmentedCoefficient.skew_read

end

section
-- module fragment LocalizedAtoms
open Set Filter
open scoped ContDiff Topology
open ColdStartV13.SignedAngularSmoothTapeRing
namespace ColdStartV13.SignedAngularLocalizedAtoms
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {X R:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedRing R] [NormedAlgebra ℝ R]
variable {S:Set (ℝ×X)}
local notation "F"=>field (R:=R) S

def zeroOutside (S:Set (ℝ×X)) (V:ℝ×X→R) (p:ℝ×X):R:=if p∈S then V p else 0

omit [NormedSpace ℝ X] [NormedAlgebra ℝ R] in
theorem zero_outside_eventually (hS:IsOpen S) (V:ℝ×X→R) {p:ℝ×X} (hp:p∈S):
    zeroOutside S V=ᶠ[𝓝 p]V:=by
  filter_upwards [hS.mem_nhds hp] with q hq
  exact ite_eq_left hq

def localized (hS:IsOpen S) (V:ℝ×X→R) (hV:ContDiffOn ℝ ∞ V S):F:=
  ⟨zeroOutside S V,fun _p hp=>
    ((hV.contDiffAt (hS.mem_nhds hp)).congr_of_eventuallyEq (zero_outside_eventually hS V hp)).contDiffWithinAt⟩

def timeConstant (c:R):F:=⟨fun _=>c,contDiffOn_const⟩

theorem D_time_constant (hS:IsOpen S) (c:R): D hS (1,0) (timeConstant (S:=S) c)=0:=by
  apply Subtype.ext
  funext p
  by_cases hp:p∈S
  · rw [D_read hS _ _ hp]
    change fderiv ℝ (fun _:ℝ×X=>c) p (1,0)=_
    simp
  · change dirField S (1,0) (fun _:ℝ×X=>c) p=_
    simp [dirField,hp]

/-- Exact ordinary angle derivative of the original localized coefficient.
Off the admissible strip both representatives are set to zero, so the
global expression equality is just a convenient local-algebra identity. -/
theorem D_localized (hS:IsOpen S) (V W:ℝ×X→R)
    (hV:ContDiffOn ℝ ∞ V S) (hW:ContDiffOn ℝ ∞ W S)
    (hD:∀(p:ℝ×X),p∈S→HasDerivAt (fun z=>V (z,p.2)) (W p) p.1):
    D hS (1,0) (localized hS V hV)=localized hS W hW:=by
  apply Subtype.ext
  funext p
  by_cases hp:p∈S
  · rw [D_read hS _ _ hp]
    change fderiv ℝ (zeroOutside S V) p (1,0)=zeroOutside S W p
    rw [(zero_outside_eventually hS V hp).fderiv_eq]
    simp only [zeroOutside,ite_eq_left hp]
    have h:=((hV.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hpD:HasDerivAt (fun z:ℝ=>(z,p.2)) ((1:ℝ),(0:X)) p.1:=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (h.comp_hasDerivAt p.1 hpD).unique (hD p hp)
  · change dirField S (1,0) (zeroOutside S V) p=zeroOutside S W p
    simp [dirField,zeroOutside,hp]

end
end ColdStartV13.SignedAngularLocalizedAtoms
#print axioms ColdStartV13.SignedAngularLocalizedAtoms.D_time_constant
#print axioms ColdStartV13.SignedAngularLocalizedAtoms.D_localized

end

section
-- module fragment IterateRead
open Set Filter
open scoped Topology ContDiff
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularExactTape
namespace ColdStartV13.SignedAngularIterateRead
noncomputable section
variable {X Y R:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedRing R] [NormedAlgebra ℝ R]
variable {S:Set (ℝ×X)}
local notation "F"=>field (R:=R) S

/-- Every differentiated coefficient value in the local Banach tape is
the ordinary signed parameter derivative of its actual finite endpoint
readout. No values outside the original admissible region are used. -/
theorem iterated_read (hS:IsOpen S) (L:R→L[ℝ]Y) (f:F) (k:ℕ)
    (z:ℝ) (x:X) (hz:(z,x)∈S):
    L ((iterate (D hS (1,0)) k f:F) (z,x))=
      iteratedDeriv k (fun t=>L (f (t,x))) z:=by
  induction k generalizing z with
  | zero=>rfl
  | succ k ih=>
    let U:F:=iterate (D hS (1,0)) k f
    have hc:ContinuousAt (fun t:ℝ=>(t,x)) z:=continuousAt_id.prodMk continuousAt_const
    have hE:(fun t=>L (U (t,x)))=ᶠ[𝓝 z]
        (iteratedDeriv k (fun t=>L (f (t,x)))):=
      (hc.eventually (hS.mem_nhds hz)).mono (fun t ht=>ih t ht)
    have hU:=((smoothAt hS U hz).differentiableAt (by simp)).hasFDerivAt
    have hL:HasFDerivAt (fun p:ℝ×X=>L (U p))
        (L.comp (fderiv ℝ (U:ℝ×X→R) (z,x))) (z,x):=
      L.hasFDerivAt.comp (z,x) hU
    have hs:HasDerivAt (fun t:ℝ=>(t,x)) ((1:ℝ),(0:X)) z:=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z x)
    have hD:deriv (fun t=>L (U (t,x))) z=L (fderiv ℝ (U:ℝ×X→R) (z,x) (1,0)):=
      by
        have hComp:HasDerivAt
            ((fun p:ℝ×X=>L (U p)) ∘ (fun t:ℝ=>(t,x)))
            ((L.comp (fderiv ℝ (U:ℝ×X→R) (z,x))) (1,0)) z:=
          hL.comp_hasDerivAt z hs
        exact hComp.deriv
    rw [iteratedDeriv_succ,hE.deriv_eq.symm,hD]
    change L ((D hS (1,0) U:F) (z,x))=_
    rw [D_read hS _ _ hz]
end
end ColdStartV13.SignedAngularIterateRead
#print axioms ColdStartV13.SignedAngularIterateRead.iterated_read

end
