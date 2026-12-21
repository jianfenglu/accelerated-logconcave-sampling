import ColdStartV13.VisitFreshLocalLogPrices
namespace ColdStartV13.VisitFreshLocalTaylor
open ColdStartV13.VisitFreshLocalLogPrices ColdStartV13.VisitFreshPullbackRadius ColdStartV13.VisitFreshSameTapeTaylor
open private affine_bound from ColdStartV13.VisitFreshScheduledTaylor
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshActualPairChart
open ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshLocalRows ColdStartV13.GaussianSobolev
open ColdStartV13.VisitFreshPairScore ColdStartV13.VisitFreshPairHessian ColdStartV13.VisitFreshPairEnergy
open ColdStartV13.VisitFreshPairForce ColdStartV13.VisitFreshPairCentering ColdStartV13.VisitFreshPairInverse
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitFreshTapeJets ColdStartV13.GaussianPosterior
open scoped NNReal ContDiff BigOperators
noncomputable section
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace

theorem actual_local_taylor {d B K s : ℕ} {κ r g₁ g₂ : ℝ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times) (hg : g₁^2+g₂^2<1) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let a := Precision.a B K
    let q := Precision.q B K
    let μ := gibbs (scaledPotential U a)
    let C := 14680064*q⁻¹^9*a
    let c₂ := 18*C*r⁻¹
    let c₃ := 162*C*(r⁻¹)^2
    let k := (Module.finrank ℝ (V (Fin d)):ℝ)
    let γ := (stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))
    ∃ θ : V (Fin d)→(V (Fin d) × V (Fin d))≃ᵐ(V (Fin d) × V (Fin d)),
      (∀ x z, θ x z=z+correction F hr hr1 u x z) ∧
      let J := fun z : Triple (Fin d)=>fderiv ℝ (θ z.1) z.2
      let j := fun z : Triple (Fin d)=>chartLog gaussianPairPDF (fun y=>gaussianPairPDF y*pairForceWeight μ z.1 r g₁ g₂ y)
        (θ z.1) (fun a=>J (z.1,a)) z.2
      let _σ := fun x=>((pairObservationJoint μ x r g₁ g₂).fst).map (θ x).symm
      ∀ (T : V (Fin d)→ (V (Fin d)×V (Fin d)) → (V (Fin d)×V (Fin d))) (D η h : ℝ),
        (∀ x,Measurable (T x)) → (∀ x, γ.map (T x)=(pairObservationJoint μ x r g₁ g₂).fst) →
        (∀ x,MemLp (fun z=>T x z-θ x z) 2 γ) → (∀ x,(∫ z, ‖T x z-θ x z‖^2 ∂γ)≤D) →
        0<η → 0<h → h≤1 → ∀ (x : V (Fin d)) (w : Triple (Fin d)), ‖w‖≤1 →
        let m := (∫ z, ‖z‖ ∂γ)+2*(1+D)
        let G := 38*(1+m)+4*k*c₂
        let H := (16*c₂)*(1+m)+(36+2*k*(2*c₃+4*c₂^2))
        let B' := fourthBudget γ G (logBudget γ G (4*D) η)
        h^2*(∫ z, (fderiv ℝ j (x,z) w)^2 ∂γ) ≤
          3*(sqrt B' + sqrt B'*sqrt (exp (‖(h • w.2).1‖^2+‖(h • w.2).2‖^2)) +
             h^4*∫ z, (H*(2+‖z‖))^2 ∂γ) := by
  intro F a q μ C c₂ c₃ k γ
  obtain ⟨θ,he,hp⟩ := actual_local_prices hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u hg
  refine ⟨θ,he,?_⟩
  intro J j σ T D η h hTm hLaw hfit hD hη hh hh1 x w hw m kG kH B'
  obtain ⟨hinv,hdens,hCtwo,hbounds⟩ := hp
  have ha : 0<a := Precision.a_pos (by omega : 1≤K)
  have hq : 0<q := (scheduled_row_inputs hB hK hdy hCut).2.1
  have hk0 : 0≤k := Nat.cast_nonneg _
  have hc₂ : 0≤c₂ := by dsimp [c₂,C];positivity
  have hc₃ : 0≤c₃ := by dsimp [c₃,C];positivity
  have hD0 : 0≤D := (integral_nonneg fun z=>sq_nonneg ‖T x z-θ x z‖).trans (hD x)
  have hm0 : 0≤m := by dsimp [m];positivity
  have hm (y : V (Fin d)) : (∫ z, ‖z‖ ∂σ y) ≤ m := by
    have e := pullback_radius γ (θ y) (hinv y) (T y) (hTm y) (hfit y) (hD y)
    rw [hLaw y] at e
    exact e
  have hj : Differentiable ℝ j := hCtwo.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have hj' : Differentiable ℝ (fderiv ℝ j) := (hCtwo.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hgrad (z : Triple (Fin d)) : ‖fderiv ℝ j z‖≤kG*(1+‖z.2‖) :=
    ((hbounds z).1).trans (affine_bound (by norm_num : (0:ℝ)≤38) hm0 (hm z.1) (norm_nonneg z.2) (by positivity))
  have hhess (z : Triple (Fin d)) : ‖fderiv ℝ (fderiv ℝ j) z‖≤kH*(1+‖z.2‖) := by
    have hc := (hbounds z).2
    have hc' := affine_bound (u:=16*c₂) (v:=36+2*k*(2*c₃+4*c₂^2))
        (by positivity) hm0 (hm z.1) (norm_nonneg z.2) (by positivity)
    linarith only [hc,hc']
  have hg' (y : V (Fin d)) (z : V (Fin d)×V (Fin d)) :
      ‖fderiv ℝ (fun u=>j (y,u)) z‖≤kG*(1+‖z‖) := by
    let I := ContinuousLinearMap.inr ℝ (V (Fin d)) (V (Fin d)×V (Fin d))
    have hI : HasFDerivAt (fun u=>(y,u)) I z := (hasFDerivAt_const (x:=z) y).prodMk (hasFDerivAt_id _)
    have hJ := ((hj (y,z)).hasFDerivAt.comp z hI).fderiv
    change fderiv ℝ (fun u=>j (y,u)) z = _ at hJ
    rw [hJ]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (show ‖I‖≤1 from I.opNorm_le_bound zero_le_one (fun a=>by simp [I,Prod.norm_def])) (norm_nonneg _))).trans
        ((mul_one _).le.trans (hgrad (y,z)))
  have hcost (y : V (Fin d)) : ((2:NNReal):ℝ)^2*(∫ z, ‖T y z-θ y z‖^2 ∂γ)≤4*D := by
    norm_num only [NNReal.coe_ofNat,Nat.reducePow];linarith only [hD y]
  apply pair_same_tape_taylor θ hinv T hTm j hj hj' (by dsimp [kG];positivity) (by dsimp [kH];positivity)
    hη hh hh1 hg' hhess _ hfit hcost x w hw
  intro y
  rw [hLaw y]
  exact hdens y
#print axioms actual_local_taylor
end
end ColdStartV13.VisitFreshLocalTaylor

