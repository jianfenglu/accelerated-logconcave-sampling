import ColdStartV13.VisitGaussianPhysicalMultiplier
import ColdStartV13.VisitGaussianOutputPrice
namespace ColdStartV13.VisitGaussianPhysicalOutput
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOperator
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockAxisEndpoint ColdStartV13.VisitGaussianPhysicalMultiplier
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι α β:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β]
local notation "E"=>V ι

private theorem homogeneous (ρ:ℝ) (I:List ι) (f:E→ℝ) (hf:ContDiff ℝ ∞ f):
    scaledDerivatives ρ I f=fun z=>ρ^I.length*scaledDerivatives 1 I f z:=by
  induction I with
  | nil=>simp [scaledDerivatives]
  | cons i I ih=>
    funext z
    change ρ*partialD i (scaledDerivatives ρ I f) z=_;rw [ih]
    rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul i z ((ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth 1 I hf).differentiable (by simp) z)]
    simp [scaledDerivatives,pow_succ'];ring

/-- Finite pointwise bounds of every frozen spatial derivative imply true
polynomial growth of every unscaled scalar derivative, even on unbounded space. -/
theorem good_of_banks {ρ:ℝ} (hρ:0<ρ) (T:α→β→E→ℝ) (hT:∀ i j,ContDiff ℝ ∞ (T i j))
    (cap:ℕ→ℝ) (hCap:∀ n z,KernelBound ρ T n z (cap n)) (i:α) (j:β):Good (T i j):=by
  refine ⟨hT i j,fun I=>?_⟩
  let n:=I.length
  let u:Fin n→ι:=I.get
  let v:α→ℝ:=fun k=>if k=i then 1 else 0
  have hv:(∑ k,(v k)^2)=1:=by simp [v,ite_pow]
  let c:=|cap n|/ρ^n
  refine ⟨c,by dsimp [c];positivity,0,fun z=>?_⟩
  simp only [pow_zero,mul_one];dsimp only [c]
  apply (le_div_iff₀ (pow_pos hρ n)).2
  have h:=hCap n z v
  rw [hv,mul_one] at h
  let D:=fun (w:Fin n→ι) (b:β)=>(∑ k,scaledDerivatives ρ (List.ofFn w) (T k b) z*v k)^2
  have H:D u j≤(cap n)^2:=
    (single_le_sum (f:=D u) (fun b _=>sq_nonneg _) (mem_univ j)).trans
    ((single_le_sum (f:=fun w=>∑ b,D w b) (fun w _=>sum_nonneg (fun b _=>sq_nonneg _)) (mem_univ u)).trans h)
  have eqD:D u j=(scaledDerivatives ρ I (T i j) z)^2:=by simp [D,u,v,mul_ite,List.ofFn_get]
  rw [eqD] at H
  have HH:=((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).1 (by simpa only [sq_abs] using H): |scaledDerivatives ρ I (T i j) z|≤|cap n|)
  rw [homogeneous ρ I (T i j) (hT i j),abs_mul,abs_of_nonneg (pow_nonneg hρ.le _)] at HH
  exact (mul_comm _ _).trans_le HH

theorem physical_axis_good {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (q:Option Unit):
    let G:=fun x w=>S (x,w) s-w
    ∀ i j,Good (jacMat G q x j i):=by
  intro G
  let ρ:=Real.sqrt (1-s^2)/2
  have hR:0<Real.sqrt (1-s^2):=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)])
  have hρ:0<ρ:=by dsimp [ρ];positivity
  let A:=fun i j=>jacMat G q x j i
  obtain ⟨_,_,hP,_⟩:=ColdStartV13.GainAxisPhysicalWeightedWitness.actual_axis_solution_weighted_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS (some ():Option Unit)
  have hAc:∀ i j,ContDiff ℝ ∞ (A i j):=fun i j=>(jacMat_smooth G (some ()) q x hP j i).of_le (by simp)
  let C:=units q r*(16*a*r^2*s)
  have hunit:0<units q r:=by unfold units;split <;> positivity
  have hC:0<C:=by dsimp [C]; positivity
  apply good_of_banks hρ A hAc (fun p=>C*((p+1).factorial:ℝ)*8^p)
  intro n w
  have h:=actual_axis_solution_canonical_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w q n
  exact endpoint_kernel ρ (jacMat G q x) n w (by positivity) h.1

theorem physical_axis_divergence {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (q:Option Unit):
    let ρ:=Real.sqrt (1-s^2)/2
    let G:=fun x w=>S (x,w) s-w
    let C:=units q r*(16*a*r^2*s)
    let Q:E→E:=fun z=>WithLp.toLp 2 (fun b=>ρ*(ρ*divergence (fun k=>jacMat G q x k b) z))
    MemLp Q 2 (gaussian ι) ∧ (∫ z,‖Q z‖^2 ∂gaussian ι)≤4100*(Fintype.card ι:ℝ)*C^2:=by
  intro ρ G C Q
  have hsqrt:0≤1-s^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hs1.le) (by linarith:0≤1+s)]
  have hρ:ρ^2≤1:=by dsimp [ρ];rw [div_pow,Real.sq_sqrt hsqrt];nlinarith only [sq_nonneg s]
  let T:=fun i j=>jacMat G q x j i
  have hT:=physical_axis_good hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x q
  have hOp:=physical_axis hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x q 1 (Λ:=32) (by norm_num) (by norm_num)
  have H:=ColdStartV13.VisitGaussianOutputPrice.output_price hρ (by norm_num:1≤(32:ℝ)) 0 T hT hOp
  exact ⟨H.1,H.2.trans_eq (by ring)⟩

end
end ColdStartV13.VisitGaussianPhysicalOutput
#print axioms ColdStartV13.VisitGaussianPhysicalOutput.good_of_banks
#print axioms ColdStartV13.VisitGaussianPhysicalOutput.physical_axis_good
#print axioms ColdStartV13.VisitGaussianPhysicalOutput.physical_axis_divergence
