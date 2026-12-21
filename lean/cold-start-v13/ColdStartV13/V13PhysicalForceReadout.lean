import ColdStartV13.ImplicitRowBlockForceReadout
import ColdStartV13.ImplicitRowContinuumScale
import ColdStartV13.ImplicitRowPhysicalBlocks
import ColdStartV13.RegSpaceEuclideanCaps

/-!
# Physical positive-width force readout on the actual input block array
-/
namespace ColdStartV13.V13PhysicalForceReadout

open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.RegSpaceEuclideanCaps
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowPhysicalBlocks
open ColdStartV13.ImplicitRowContinuumScale ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowBlockForceReadout
open ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff

noncomputable section

universe u
variable {B ι : Type u} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
  {J : Type*}

set_option maxHeartbeats 1600000 in
/-- Read the actual posterior force at the smooth row having the
checked physical displacement coefficients. The readout has bound
a(16b)^n h^(1−n) on every split and Euclidean test. -/
theorem physical_posterior_force_readout (out : B)
    {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {h b L : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hh : 0<h) (hb : 0<b)
    (hL : 0≤L) (hsmall : (a:ℝ)*L≤1/8)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (r : J→ℝ) (hr : ∀ t,h≤r t) (hr1 : ∀ t,r t≤1)
    (Y : V (B×ι)→J→V ι) (hY : ∀ j,ContDiff ℝ ω (fun y=>Y y j))
    (η : J→B→ℝ) (z : J→V ι)
    (hη : ∀ j,energy (fun q=>η j q/b)≤1)
    (x : V (B×ι))
    (hbud : ∀ k,0<k → ((a:ℝ)*L)*(8*b)^k*h/h^k ∈ budgetSet
      (rowTensor (fun y j=>includeBlock out (Y y j))
        (fun y j=>includeBlock out (affineRead (η j) (z j) y)) x k)
      (fun _ w=>Real.sqrt (energy w))) {n : ℕ} (hn : 0<n) :
    (a:ℝ)*(16*b)^n*h/h^n ∈ budgetSet
      (rowTensor (fun y j=>includeBlock out (posteriorForce (scaledPotential U a) (r j) (Y y j)))
        (fun _ _=>0) x n) (fun _ w=>Real.sqrt (energy w)) := by
  let f := fun j=>posteriorForce (scaledPotential U a) (r j)
  let F := unitForces f h
  let X := fun y j=>h⁻¹ • Y (x+(h/b)•y) j
  let d := fun y j=>affineRead (η j) (z j) y
  let η' := fun j q=>b⁻¹*η j q
  let z' := fun j=>h⁻¹ • d x j
  let Ya := fun y j=>includeBlock out (Y y j)
  let da := fun y j=>includeBlock out (d y j)
  let Q := fun y j=>includeBlock out (f j (Y y j))
  let Ξ := fun _ : V (B×ι)=>fun _ : J=> (0 : V (B×ι))
  have hcomp : ContDiff ℝ ω (fun y : V (B×ι)=>x+(h/b)•y) := by fun_prop
  have hX (j : J) : ContDiff ℝ ω (fun y=>X y j) := ((hY j).comp hcomp).const_smul _
  have hdF : Differentiable ℝ (scaledPotential U a) :=
    hdU.comp (show Differentiable ℝ (fun x : V ι=>Real.sqrt (a:ℝ)•x) by fun_prop)
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hFc : ContDiff ℝ 1 (scaledPotential U a) :=
    contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hZ : Integrable (fun v=>Real.exp (-scaledPotential U a v)) volume :=
    scaled_integrable (show (0:ℝ)<a from ha)
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hFd (j : J) : ContDiff ℝ ω (F j) := by
    have hhj := posteriorForce_contDiff (scaledPotential U a) ha hFc hLF hZ (hh.trans_le (hr j))
    have hs : ContDiff ℝ ω (fun v : V ι=>h • v) := by fun_prop
    exact (hhj.comp hs).const_smul _
  have hF : ∀ j k,0<k →
      allSplits (coeffTensor (jet (F j) (X 0 j) k)) ((a:ℝ)*(2:ℝ)^k) ∧
      allTests (coeffTensor (jet (F j) (X 0 j) k)) (fun _ w=>Real.sqrt (energy w))
        ((a:ℝ)*(2:ℝ)^k) := by
    intro j k hK
    exact normalized_posteriorForce_euclidean_caps hk ha hh (hr j) (hr1 j)
      hsc hdU hLip x₀ hmode (X 0 j) hK
  have hYa (j : J) : ContDiff ℝ ω (fun y=>Ya y j) :=
    (includeBlock (ι:=ι) out).contDiff.comp (hY j)
  have hda (j : J) : ContDiff ℝ ω (fun y=>da y j) :=
    (includeBlock (ι:=ι) out).contDiff.comp ((scalarRead (ι:=ι) (η j)).contDiff.add contDiff_const)
  have hXL (y) (j : J) : includeBlock out (X y j)=unitRows Ya x h b y j := by
    simp [X,unitRows,Ya]
  have hDL (y) (j : J) : includeBlock out (affineRead (η' j) (z' j) y)=
      unitRows da x h b y j := by
    rw [← unit_affineRead (η j) (z j) x hh hb y]
    simp [d,unitRows,da]
  have hUnit (k : ℕ) (hK : 0<k) : ((a:ℝ)*L)*(8:ℝ)^k ∈ budgetSet
      (rowTensor (fun y j=>includeBlock out (X y j))
        (fun y j=>includeBlock out (affineRead (η' j) (z' j) y)) 0 k)
      (fun _ w=>Real.sqrt (energy w)) := by
    rw [show (fun y j=>includeBlock out (X y j))=unitRows Ya x h b from funext (fun y=>funext (hXL y)),
      show (fun y j=>includeBlock out (affineRead (η' j) (z' j) y))=unitRows da x h b from
        funext (fun y=>funext (hDL y))]
    let R := h⁻¹*(h/b)^k
    have hR : 0≤R := by unfold R; positivity
    have he : R * (((a:ℝ)*L)*(8*b)^k*h/h^k) = ((a:ℝ)*L)*(8:ℝ)^k := by
      unfold R
      rw [div_pow,mul_pow]
      field_simp
    have H := hbud k hK
    refine ⟨by positivity,fun j=>?_⟩
    have hs := scaled_controls (H.2 j).1 (H.2 j).2 hR
    rw [← he,continuum_unit_row_tensor_eq Ya da x h b hYa hda k j]
    exact hs
  have hRead := block_force_readout out F X hX hFd η' z'
    (fun j=>by simpa [η',div_eq_mul_inv,mul_comm] using hη j) 0
    (show 0≤(a:ℝ) from a.coe_nonneg) (mul_nonneg a.coe_nonneg hL) hsmall hF hUnit hn
  have hQL (y) (j : J) : includeBlock out (F j (X y j))=unitRows Q x h b y j := by
    simp [F,unitForces,X,unitRows,Q,smul_smul,hh.ne']
  have h0 : unitRows Ξ x h b=Ξ := by funext y j; simp [Ξ,unitRows]
  have hQu : (a:ℝ)*(16:ℝ)^n ∈ budgetSet
      (rowTensor (unitRows Q x h b) (unitRows Ξ x h b) 0 n)
      (fun _ w=>Real.sqrt (energy w)) := by
    rw [h0,← show (fun y j=>includeBlock out (F j (X y j)))=unitRows Q x h b from
      funext (fun y=>funext (hQL y))]
    exact hRead
  have hf (j : J) : ContDiff ℝ ω (f j) := by
    have he : f j = fun v=>h • F j (h⁻¹ • v) := by
      funext v
      simp [F,unitForces,smul_smul,hh.ne']
    rw [he]
    have hs : ContDiff ℝ ω (fun v : V ι=>h⁻¹ • v) := by fun_prop
    exact ((hFd j).comp hs).const_smul _
  have hQ (j : J) : ContDiff ℝ ω (fun y=>Q y j) :=
    (includeBlock (ι:=ι) out).contDiff.comp ((hf j).comp (hY j))
  let R := h*b^n/h^n
  have hR : 0≤R := by unfold R; positivity
  have h1 : R*(h⁻¹*(h/b)^n)=1 := by dsimp [R]; rw [div_pow]; field_simp
  have hC : R*((a:ℝ)*(16:ℝ)^n)=(a:ℝ)*(16*b)^n*h/h^n := by
    dsimp [R]
    rw [mul_pow]
    ring
  refine ⟨by positivity,fun j=>?_⟩
  have hS := scaled_controls (hQu.2 j).1 (hQu.2 j).2 hR
  rw [continuum_unit_row_tensor_eq Q Ξ x h b hQ (fun _=>contDiff_const) n j,hC] at hS
  simpa only [← mul_assoc,h1,one_mul,Q,f,Ξ] using hS

end
end ColdStartV13.V13PhysicalForceReadout
