import ColdStartV13.VisitLocalHorizontalJets
import ColdStartV13.VisitInitialSecondJet
namespace ColdStartV13.VisitLocalHorizontalPrice
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.GainActualForwardClock ColdStartV13.VisitInitialLieForce ColdStartV13.VisitInitialDivergenceTower ColdStartV13.VisitLocalScalarNormalization
open ColdStartV13.VisitLocalHorizontalJets ColdStartV13.VisitInitialInteriorSecondPrice ColdStartV13.VisitInitialSecondJet ColdStartV13.QuadratureTensor
open scoped NNReal ContDiff Topology
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "P"=>ℝ×E

/-- Exact rational-in-width bound kept intact near a local mark. -/
def rowCap (a g s:ℝ):ℝ:=
  let c:=fun m:ℕ=>(m.factorial:ℝ)*a*2^m*s/s^m
  let L₀:=s⁻¹^2*(c 2)^2+g^2*(c 3)^2
  let L₁:=2*(s⁻¹^2*(g^2*(c 3)^2)+g^4*(c 4)^2+(2*(1+g^4*(2*a)^2))*(c 2)^2)
  let C:=2*(1/4:ℝ)^2
  let D:=2*(3*g/4)^2
  s⁻¹^2*(C*L₀+D*(c 1)^4)+C*L₁+D*(g^2*(4*(c 1)^2*(c 2)^2))

/-- Every admissible nonzero horizontal gain of the local two-gain
cube: actual second material jet, full current-law L², uniformly over
the starting/conditioned centre, with no dimension loss even as the
smoothing scale r goes to zero. -/
theorem actual_local_row {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q,‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (k:ι) {r h θ t:ℝ} (hr:0<r) (hh:0<h) (hθ:h^2+θ^2=1)
    (ht:(t/h)^2<1) (hnt:t≠0):
    let ρ:=r*h
    let F:=scaledPotential U a
    let f:=meanForce (gibbs F) F
    let g:=t/h
    let s:=Real.sqrt (1-g^2)
    let ν:=(linearObservationJoint (gibbs F) X ρ g s).fst
    let J:=fun z:E=>hjet f X r θ 2 (t,z) k
    let C:=(2/h)^2*ρ⁻¹
    MemLp J 2 ν ∧ (∫ z,(J z)^2 ∂ν)≤C^2*rowCap ((a:ℝ)*ρ^2) g s:=by
  intro ρ F f g s ν J C
  have hρ:0<ρ:=mul_pos hr hh
  let a':ℝ≥0:=⟨(a:ℝ)*ρ^2,by positivity⟩
  have ha':0<a':=show 0<(a:ℝ)*ρ^2 from mul_pos (show 0<(a:ℝ) from ha) (sq_pos_of_pos hρ)
  let H:=scaledPotential U a'
  let f':=meanForce (gibbs H) H
  let u:=(2/h)*t
  have he:u/2=g:=by dsimp [u,g];ring
  have hunn:u≠0:=mul_ne_zero (div_ne_zero (by norm_num) hh.ne') hnt
  let X':=ρ⁻¹ • X
  let R:=fun z:E=>jet f' X' 2 (u,z) k
  have hs:0<s:=Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have hsg:s^2+g^2=1:=by rw [show s^2=1-g^2 from Real.sq_sqrt (sub_nonneg.mpr ht.le)];ring
  have hν:(linearObservationJoint (gibbs H) X' 1 g s).fst=ν:=observation_rescale hk ha hU hsc x₀ hmode X hρ hs hsg
  have H₀:=actual_second_jet_row hk ha' hU hsc hLip x₀ hmode X' k u (he ▸ ht) hunn
  change MemLp R 2 (linearObservationJoint (gibbs H) X' 1 (u/2) (Real.sqrt (1-(u/2)^2))).fst ∧
    (∫ z,(R z)^2 ∂(linearObservationJoint (gibbs H) X' 1 (u/2) (Real.sqrt (1-(u/2)^2))).fst)≤rowCap (a':ℝ) (u/2) (Real.sqrt (1-(u/2)^2)) at H₀
  rw [he] at H₀
  change MemLp R 2 (linearObservationJoint (gibbs H) X' 1 g s).fst ∧
    (∫ z,(R z)^2 ∂(linearObservationJoint (gibbs H) X' 1 g s).fst)≤rowCap (a':ℝ) g s at H₀
  rw [hν] at H₀
  have HJ:J=fun z:E=>C*R z:=funext (fun z=>
    congrArg (fun y:E=>y k) (actual_conjugate hk ha hU hsc hLip x₀ hmode X hr hh hθ 2 (t,z) ht))
  rw [HJ]
  refine ⟨H₀.1.const_mul C,?_⟩
  simp_rw [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left H₀.2 (sq_nonneg _)

/-- Same two-gain horizontal jet at t=0, priced on the actual Gaussian
seed, including a nonzero frozen vertical gain. -/
theorem local_anchor {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q,‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) {r h θ:ℝ} (hr:0<r) (hh:0<h) (hθ:h^2+θ^2=1):
    let ρ:=r*h
    let F:=scaledPotential U a
    let f:=meanForce (gibbs F) F
    let J:=fun z:E=>hjet f X r θ 2 (0,z)
    MemLp J 2 (stdGaussian E) ∧ (∫ z,‖J z‖^2 ∂stdGaussian E)≤((2/h)^2*ρ⁻¹)^2*(8*((a:ℝ)*ρ^2)^2*(Fintype.card ι:ℝ)):=by
  intro ρ F f J
  have hρ:0<ρ:=mul_pos hr hh
  let a':ℝ≥0:=⟨(a:ℝ)*ρ^2,by positivity⟩
  have ha':0<a':=show 0<(a:ℝ)*ρ^2 from mul_pos (show 0<(a:ℝ) from ha) (sq_pos_of_pos hρ)
  let H:=scaledPotential U a'
  let f':=meanForce (gibbs H) H
  let X':=ρ⁻¹ • X
  let R:=fun z:E=>jet f' X' 2 (0,z)
  let C:=(2/h)^2*ρ⁻¹
  have H₀:=actual_zero_second_jet_price hk ha' hU hsc hLip x₀ hmode X'
  have HJ:J=fun z:E=>C • R z:=by
    funext z
    have HJ:=actual_conjugate hk ha hU hsc hLip x₀ hmode X hr hh hθ 2 ((0:ℝ),z) (by norm_num)
    change hjet f X r θ 2 (0,z)=C • jet f' X' 2 ((2/h)*0,z) at HJ
    rw [mul_zero] at HJ;exact HJ
  rw [HJ]
  have hC:MemLp (fun z:E=>C • R z) 2 (stdGaussian E):=H₀.1.const_smul C
  refine ⟨hC,?_⟩
  have he:(∫ z,‖C • R z‖^2 ∂stdGaussian E)=C^2*(∫ z,‖R z‖^2 ∂stdGaussian E):=by
    simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,integral_const_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_left H₀.2 (sq_nonneg C)

end
end ColdStartV13.VisitLocalHorizontalPrice
#print axioms ColdStartV13.VisitLocalHorizontalPrice.actual_local_row
#print axioms ColdStartV13.VisitLocalHorizontalPrice.local_anchor

