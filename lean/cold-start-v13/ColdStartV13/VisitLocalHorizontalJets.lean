import ColdStartV13.VisitLocalScalarNormalization
namespace ColdStartV13.VisitLocalHorizontalJets
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.GainActualForwardClock ColdStartV13.VisitInitialLieForce ColdStartV13.VisitInitialDivergenceTower ColdStartV13.VisitLocalScalarNormalization
open private ColdStartV13.VisitInitialDivergenceTower.domain_open from ColdStartV13.VisitInitialDivergenceTower
open private ColdStartV13.VisitInitialLieForce.raw_smooth ColdStartV13.VisitInitialLieForce.jet_smooth from ColdStartV13.VisitInitialLieForce
open scoped NNReal ContDiff Topology
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "P"=>ℝ×E

def horizontal (f:ℝ→E→E) (X:E) (r θ:ℝ) (p:P):E :=
  f (r*Real.sqrt (1-p.1^2-θ^2)) (X+(r*p.1) • p.2)
def horizontalVel (f:ℝ→E→E) (X:E) (r θ:ℝ) (p:P):P:=(1,(-r) • horizontal f X r θ p)
def hjet (f:ℝ→E→E) (X:E) (r θ:ℝ):ℕ→P→E
 | 0=>horizontal f X r θ
 | n+1=>fun p=>fderiv ℝ (hjet f X r θ n) p (horizontalVel f X r θ p)

omit [Fintype ι] [DecidableEq ι] in
theorem width_change {h t θ:ℝ} (hh:0<h) (hs:h^2+θ^2=1) :
    h*Real.sqrt (1-(t/h)^2)=Real.sqrt (1-t^2-θ^2) := by
  have H:h^2*(1-(t/h)^2)=1-t^2-θ^2:=by field_simp; nlinarith only [hs]
  rw [←H,Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq hh.le]

omit [DecidableEq ι] in
/-- Horizontal time and the frozen vertical gain, with the physical
space normalization left explicit. This identity transports *all*
actual derivative orders; it is separate from a price for them. -/
theorem actual_conjugate {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q,‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) {r h θ:ℝ} (hr:0<r) (hh:0<h) (hθ:h^2+θ^2=1)
    (n:ℕ) (p:P) (ht:(p.1/h)^2<1) :
    let ρ:=r*h
    let F:=scaledPotential U a
    let f:=meanForce (gibbs F) F
    let H:=scaledPotential U ((a:ℝ)*ρ^2)
    let f':=meanForce (gibbs H) H
    let T:=fun p:P=>((2/h)*p.1,p.2)
    hjet f X r θ n p=(((2/h)^n)*ρ⁻¹) • jet f' (ρ⁻¹ • X) n (T p) := by
  intro ρ F f H f' T
  have hρ:0<ρ:=mul_pos hr hh
  let E' := ρ⁻¹ • X
  let D:P→L[ℝ]P:=(((2/h) • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E))
  have hD:T=D:=rfl
  let O:= {u:P|(u.1/h)^2<1}
  have hO:IsOpen O:=isOpen_lt (show Continuous (fun u:P=>(u.1/h)^2) by fun_prop) continuous_const
  have hT (u:P) (hu:u∈O):T u∈domain:=by
    change (((2/h)*u.1)/2)^2<1
    rw [show ((2/h)*u.1)/2=u.1/h from by ring];exact hu
  have hf':ContDiffOn ℝ ∞ (Function.uncurry f') (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk
      (show 0<(a:ℝ)*ρ^2 from mul_pos (show 0<(a:ℝ) from ha) (sq_pos_of_pos hρ)) hU hsc hLip x₀ hmode m)
  have hraw:=ColdStartV13.VisitInitialLieForce.raw_smooth E' hf' (fun u (hu:u∈domain)=>sub_pos.mpr hu)
  have hOP:=ColdStartV13.VisitInitialDivergenceTower.domain_open (ι:=ι)
  have hjet' (m:ℕ) (u:P) (hu:u∈O):DifferentiableAt ℝ (jet f' E' m) (T u) :=
    ((ColdStartV13.VisitInitialLieForce.jet_smooth E' hOP hraw m).contDiffAt (hOP.mem_nhds (hT u hu))).differentiableAt (by simp)
  have scaleT (u:P):((T u).1/2)=u.1/h:=by dsimp [T];ring
  have hraw' (u:P) (hu:u∈O):raw f' E' (T u)=ρ • horizontal f X r θ u:=by
    have hw:0<Real.sqrt (1-(u.1/h)^2):=Real.sqrt_pos.mpr (sub_pos.mpr hu)
    change f' (Real.sqrt (1-((T u).1/2)^2)) (E'+((T u).1/2) • u.2)=_
    rw [scaleT]
    have HE:=force_rescale hk ha hU hsc hLip x₀ hmode hρ hw (E'+(u.1/h) • u.2)
    change f' _ _=ρ • f _ _ at HE
    rw [HE]
    have hw':ρ*Real.sqrt (1-(u.1/h)^2)=r*Real.sqrt (1-u.1^2-θ^2):=by
      dsimp only [ρ];rw [mul_assoc,width_change hh hθ]
    have hx: ρ • (E'+(u.1/h) • u.2)=X+(r*u.1) • u.2 := by
      dsimp only [E'];rw [smul_add,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,smul_smul]
      have he:ρ*(u.1/h)=r*u.1:=by dsimp [ρ];field_simp
      rw [he]
    rw [hw',hx];rfl
  have hV (u:P) (hu:u∈O) : D (horizontalVel f X r θ u)=(2/h) • velocity f' E' (T u):=by
    apply Prod.ext
    · change (2/h)*(1:ℝ)=(2/h)*1;ring
    · change (-r) • horizontal f X r θ u=(2/h) • ((-1/2:ℝ) • raw f' E' (T u))
      rw [hraw' u hu,smul_smul,smul_smul]
      congr 1;dsimp [ρ];field_simp
  have HC (m:ℕ) (u:P) (hu:u∈O):hjet f X r θ m u=((2/h)^m*ρ⁻¹) • jet f' E' m (T u):=by
    induction m generalizing u with
    | zero =>
      change horizontal f X r θ u=((2/h)^0*ρ⁻¹) • raw f' E' (T u)
      rw [hraw' u hu,pow_zero,one_mul,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    | succ m ih =>
      have he:hjet f X r θ m =ᶠ[𝓝 u] fun q=>((2/h)^m*ρ⁻¹) • jet f' E' m (T q):=by
        filter_upwards [hO.mem_nhds hu] with q hq using ih q hq
      have hd:=(((hjet' m u hu).hasFDerivAt.comp u D.hasFDerivAt).const_smul ((2/h)^m*ρ⁻¹)).fderiv
      change fderiv ℝ (hjet f X r θ m) u (horizontalVel f X r θ u)=_
      rw [he.fderiv_eq]
      apply (congrArg (fun L:P→L[ℝ]E=>L (horizontalVel f X r θ u)) hd).trans
      change ((2/h)^m*ρ⁻¹) • (fderiv ℝ (jet f' E' m) (T u) (D (horizontalVel f X r θ u)))=_
      rw [hV u hu,map_smul,smul_smul]
      change (((2/h)^m*ρ⁻¹)*(2/h)) • _= ((2/h)^(m+1)*ρ⁻¹) • _
      congr 1;ring
  exact HC n p ht

end
end ColdStartV13.VisitLocalHorizontalJets
#print axioms ColdStartV13.VisitLocalHorizontalJets.actual_conjugate

