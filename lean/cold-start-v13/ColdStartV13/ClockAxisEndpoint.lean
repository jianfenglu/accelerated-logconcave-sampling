import ColdStartV13.ClockMatrixInverse
import ColdStartV13.ClockEndpointTensor
import ColdStartV13.GainAxisNativeJacobian

/-! All-order native terminal Jacobian readout. The Gaussian
derivative slots stay in the W block; the last input slot is
either the center derivative or the W Jacobian. -/
namespace ColdStartV13.ClockAxisEndpoint
open Finset ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainAxisNativeJacobian ColdStartV13.GainAxisTestedRestriction
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.CumulantMajorant
open ColdStartV13.ClockProductRows ColdStartV13.ClockMatrixInverse
open ColdStartV13.ClockMatrixEndpoint ColdStartV13.ClockEndpointTensor
open scoped ContDiff
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => V (Option Unit×ι)
local notation "W" => V ι

omit [DecidableEq ι] in
private theorem project_other (b d : Option Unit) (h : b≠d) (v : W) :
    projectBlock b (includeBlock d v)=0 := by
  apply PiLp.ext
  intro i
  simp [h]

theorem jet_eq_scaled_fderiv (ρ : ℝ) (n : ℕ) (d : Fin n→ι) (f : W→ℝ)
    (hf : ContDiff ℝ ω f) (x : W) :
    jet ρ d f x=ρ^n*iteratedFDeriv ℝ n f x (fun l=>basisDir (d l)) := by
  induction n generalizing x with
  | zero => simp [jet,scaledDerivatives,iteratedFDeriv_zero_apply]
  | succ n ih =>
    unfold jet
    rw [List.ofFn_succ]
    change ρ*partialD (d 0) (jet ρ (Fin.tail d) f) x = _
    rw [funext (ih (Fin.tail d))]
    have hF : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (m:=1) (by simp)
    let v := fun i : Fin n=>basisDir ((Fin.tail d) i)
    have hv : Differentiable ℝ (fun y=>iteratedFDeriv ℝ n f y v) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>W) ℝ v).contDiff.comp hF).differentiable_one
    rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul (d 0) x (hv x) (ρ^n)]
    unfold partialD
    rw [pow_succ',mul_assoc, (hF.differentiable_one x).iteratedFDeriv_succ_apply_left']
    rfl

def jacMat (G : W→W→W) (q : Option Unit) (x : W) : Mat ι :=
  fun i j w=>nativeJac G q x w (basisDir j) i

def curriedScalar (G : W→W→W) (o : Option Unit) (i : ι) : X→ℝ :=
  fun v => padded G o v (o,i)

private theorem jacMat_read (G : W→W→W) (o q : Option Unit) (x w : W) (i j : ι)
    (hP : ContDiff ℝ ω (padded G o)) :
    jacMat G q x i j w =
      fderiv ℝ (curriedScalar G o i) (includeBlock none x+includeBlock (some ()) w)
        (includeBlock q (basisDir j)) := by
  let f := curriedScalar G o i
  let z : X := includeBlock none x+includeBlock (some ()) w
  let B : W→L[ℝ]X := includeBlock q
  have hf : Differentiable ℝ f :=
    ((EuclideanSpace.proj (o,i) : X→L[ℝ]ℝ).contDiff.comp hP).differentiable (by simp)
  have hInner : HasFDerivAt (fun v : W=>z+B v) B 0 := B.hasFDerivAt.const_add z
  have hD := ((hf (z+B 0)).hasFDerivAt.comp 0 hInner).fderiv
  have he : fderiv ℝ (fun v : W=>f (z+B v)) 0 =
        (fderiv ℝ f z).comp B := by simpa only [map_zero,add_zero,Function.comp_def] using hD
  rw [← show ((fderiv ℝ f z).comp B) (basisDir j) =
      fderiv ℝ f z (B (basisDir j)) from rfl,← he]
  cases q with
  | none =>
    have h (v : W) : f (z+B v)=G (x+v) w i := by simp [f,z,B,curriedScalar,padded,project_other]
    rw [funext h]
    have hD : fderiv ℝ (fun v=>G (x+v) w i) 0 = fderiv ℝ (fun v=>G v w i) x := by
      simpa only [add_zero] using fderiv_comp_add_left (𝕜:=ℝ) (f:=fun v=>G v w i) (x:=0) x
    rw [hD]
    have hder : DifferentiableAt ℝ (fun v=>G v w) x := by
      have he1 : (fun v : W=>projectBlock o (padded G o (includeBlock none v+includeBlock (some ()) w))) =
          fun v=>G v w := by funext v; simp [padded,project_other]
      rw [← he1]
      exact (projectBlock o).differentiableAt.comp x
        ((hP.differentiable (by simp) _).comp x
        ((includeBlock (ι:=ι) none).differentiableAt.add_const _))
    change (fderiv ℝ (fun v=>G v w) x (basisDir j)) i = _
    have hj : HasFDerivAt (fun v=>G v w i)
        ((EuclideanSpace.proj (𝕜:=ℝ) i).comp (fderiv ℝ (fun v=>G v w) x)) x :=
      (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp x hder.hasFDerivAt
    exact (congrArg (fun f : W→L[ℝ]ℝ=>f (basisDir j)) hj.fderiv).symm
  | some q =>
    cases q
    have h (v : W) : f (z+B v)=G x (w+v) i := by simp [f,z,B,curriedScalar,padded,project_other]
    rw [funext h]
    have hD : fderiv ℝ (fun v=>G x (w+v) i) 0 = fderiv ℝ (fun v=>G x v i) w := by
      simpa only [add_zero] using fderiv_comp_add_left (𝕜:=ℝ) (f:=fun v=>G x v i) (x:=0) w
    rw [hD]
    have hder : DifferentiableAt ℝ (G x) w := by
      have he1 : (fun v : W=>projectBlock o (padded G o (includeBlock none x+includeBlock (some ()) v))) =
          G x := by funext v; simp [padded,project_other]
      rw [← he1]
      exact (projectBlock o).differentiableAt.comp w
        ((hP.differentiable (by simp) _).comp w
        ((includeBlock (ι:=ι) (some ())).differentiableAt.const_add _))
    change (fderiv ℝ (G x) w (basisDir j)) i = _
    have hj : HasFDerivAt (fun v=>G x v i)
        ((EuclideanSpace.proj (𝕜:=ℝ) i).comp (fderiv ℝ (G x) w)) w :=
      (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp w hder.hasFDerivAt
    exact (congrArg (fun f : W→L[ℝ]ℝ=>f (basisDir j)) hj.fderiv).symm


private theorem include_basis (b : Option Unit) (i : ι) :
    includeBlock b (basisDir i)=(basisDir (b,i) : X) := by
  apply PiLp.ext
  intro j
  obtain ⟨t,k⟩ := j
  by_cases h : t=b
  · subst t
    simp [basisDir,EuclideanSpace.single,Prod.ext_iff]
  · simp [basisDir,EuclideanSpace.single,Prod.ext_iff,h]

def jacBlocks (o q : Option Unit) (n : ℕ) : PUnit.{1}⊕Fin (n+1)→Option Unit :=
  Sum.elim (fun _=>o) (Fin.snoc (fun _=>some ()) q)

theorem jacMat_smooth (G : W→W→W) (o q : Option Unit) (x : W)
    (hP : ContDiff ℝ ω (padded G o)) : ∀ i j,ContDiff ℝ ω (jacMat G q x i j) := by
  intro i j
  rw [funext (fun w=>jacMat_read G o q x w i j hP)]
  let F := curriedScalar G o i
  have hf : ContDiff ℝ ω F := (EuclideanSpace.proj (o,i) : X→L[ℝ]ℝ).contDiff.comp hP
  change ContDiff ℝ ω (fun w => fderiv ℝ F (includeBlock none x+includeBlock (some ()) w)
    (includeBlock q (basisDir j)))
  exact ((hf.fderiv_right (m:=ω) (by simp)).comp
    (contDiff_const.add (includeBlock (ι:=ι) (some ())).contDiff)).clm_apply contDiff_const

/-- Exact terminal A derivative-coordinate consequence for both
D_W A and D_x A, using the existing source all-tests cap at n+1. -/
theorem jet_native_endpoint (ρ : ℝ) (G : W→W→W) (o q : Option Unit) (x w : W)
    (hP : ContDiff ℝ ω (padded G o)) (n : ℕ) :
    jetMatrix ρ w (jacMat G q x) n =
      fun d i j => ρ^n*endpointTensor
        (restrictSlots
          (coeffTensor (iteratedFDeriv ℝ (n+1) (padded G o)
            (includeBlock none x+includeBlock (some ()) w))) (jacBlocks o q n)) d i j := by
  funext d i j
  let c : X := includeBlock none x
  let N : W→L[ℝ]X := includeBlock (some ())
  let v : X := includeBlock q (basisDir j)
  let z := c+N w
  let F := curriedScalar G o i
  let P := fun y => fderiv ℝ F y v
  have hf : ContDiff ℝ ω F := (EuclideanSpace.proj (o,i) : X→L[ℝ]ℝ).contDiff.comp hP
  have hD : ContDiff ℝ ω (fderiv ℝ F) := hf.fderiv_right (m:=ω) (by simp)
  have hp : ContDiff ℝ ω P := hD.clm_apply contDiff_const
  change jet ρ d (jacMat G q x i j) w = _
  rw [jet_eq_scaled_fderiv _ _ _ _ (jacMat_smooth G o q x hP i j)]
  have hread : jacMat G q x i j = (fun y=>P (c+y)) ∘ N :=
    funext (fun u=>jacMat_read G o q x u i j hP)
  have hShift : ContDiff ℝ ω (fun y=>P (c+y)) := hp.comp
    (show ContDiff ℝ ω (fun y : X=>c+y) from contDiff_const.add contDiff_id)
  rw [hread, N.iteratedFDeriv_comp_right hShift w (by simp : (n:WithTop ℕ∞)≤ω),
    iteratedFDeriv_comp_add_left,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold P
  rw [iteratedFDeriv_clm_apply_const_apply hD (by simp)]
  let t : Fin (n+1)→X := Fin.snoc (fun l=>N (basisDir (d l))) v
  have hS : iteratedFDeriv ℝ (n+1) F z t =
      iteratedFDeriv ℝ n (fderiv ℝ F) z (fun l=> N (basisDir (d l))) v := by
    rw [iteratedFDeriv_succ_apply_right]
    simp only [t,Fin.init_snoc,Fin.snoc_last]
  change ρ^n * iteratedFDeriv ℝ n (fderiv ℝ F) z (fun l=> N (basisDir (d l))) v = _
  rw [← hS]
  have hJF : iteratedFDeriv ℝ (n+1) F z =
      (EuclideanSpace.proj (o,i)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ (n+1) (padded G o) z) :=
    (EuclideanSpace.proj (o,i)).iteratedFDeriv_comp_left hP.contDiffAt (by simp)
  rw [hJF]
  unfold endpointTensor restrictSlots coeffTensor jacBlocks
  congr 1
  change (iteratedFDeriv ℝ (n+1) (padded G o) z t) (o,i) =
    (iteratedFDeriv ℝ (n+1) (padded G o) z (fun l=>basisDir
      (Fin.snoc (α:=fun _=>Option Unit) (fun _=>some ()) q l, Fin.snoc (α:=fun _=>ι) d j l))) (o,i)
  apply congrArg (fun t : Fin (n+1)→X => (iteratedFDeriv ℝ (n+1) (padded G o) z t) (o,i))
  funext l
  induction l using Fin.lastCases with
  | last => simpa only [t,v,Fin.snoc_last] using include_basis q j
  | cast l => simpa only [t,N,Fin.snoc_castSucc,Sum.elim_inr] using include_basis (some ()) (d l)

/-- The native matrix inherits source single-slot testing at every
positive spatial derivative order. -/
theorem native_endpoint_bound {ρ : ℝ} (hρ : 0≤ρ) (G : W→W→W) (o q : Option Unit) (x w : W)
    (hP : ContDiff ℝ ω (padded G o)) (n : ℕ) {c : ℝ} (hc : 0≤c)
    (hK : allTests (restrictSlots (coeffTensor (iteratedFDeriv ℝ (n+1) (padded G o)
          (includeBlock none x+includeBlock (some ()) w))) (jacBlocks o q n))
      (fun _ v=>Real.sqrt (energy v)) c) :
    Both (jetMatrix ρ w (jacMat G q x) n) (ρ^n*c) := by
  rw [jet_native_endpoint ρ G o q x w hP n]
  simpa only [abs_of_nonneg (pow_nonneg hρ n)] using (both_endpoints_of_allTests _ hc hK).smul (ρ^n)

end
end ColdStartV13.ClockAxisEndpoint
#print axioms ColdStartV13.ClockAxisEndpoint.jet_eq_scaled_fderiv
#print axioms ColdStartV13.ClockAxisEndpoint.jacMat_read
#print axioms ColdStartV13.ClockAxisEndpoint.native_endpoint_bound
