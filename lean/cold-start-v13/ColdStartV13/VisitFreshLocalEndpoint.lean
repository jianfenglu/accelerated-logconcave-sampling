import ColdStartV13.VisitFreshObservationMoments
import ColdStartV13.VisitFreshScoreTolerance
import ColdStartV13.VisitFreshOrderedLaw
import ColdStartV13.VisitFreshLocalScore
namespace ColdStartV13.VisitFreshLocalEndpoint
open ColdStartV13.VisitFreshLocalTaylor ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitFreshProductBasis ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshChartControls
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

theorem actual {d B K s : ℕ} {κ r : ℝ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let a := Precision.a B K
    let q := Precision.q B K
    let R := q^2
    let L := (Precision.bits B K s:ℝ)
    let g₁ := time (s*B) R u.2.1
    let g₂ := tilt R L u.2.2
    let gain := VisitShift.endpoint R
    let μ := gibbs (scaledPotential U a)
    let C := 14680064*q⁻¹^9*a
    let c₂ := 18*C*r⁻¹
    let c₃ := 162*C*(r⁻¹)^2
    let k := (Module.finrank ℝ (V (Fin d)):ℝ)
    let γ := (stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))
    let E := V (Fin d)
    ∃ A : ℝ→ℝ→E→E→E, (∀ b y w,A 0 b y w=w) ∧
      (∀ k'∈Ioo (-((gain+1)/2)) ((gain+1)/2), ∀ b, |b|≤(1-gain)/16 →∀ y w,
        HasDerivAt (fun v=>A v b y w) (-r • meanForce μ (scaledPotential U a) (r*sqrt (1-k'^2-b^2)) (y+(r*k') • A k' b y w)) k') ∧
      ∃ φ : E→E≃E, ∃ Ψ : E→ℝ→(E×E)→E×E, (∀ x w,φ x w=A gain 0 x w) ∧
        (∀ x : E, (∀ z, Ψ x 0 z=z) ∧ ∀ t∈Icc (0:ℝ) 1,
          MeasurePreserving (Ψ x t) γ γ ∧
          ∀ z, let y := Ψ x t z
               let M := -((fderiv ℝ (φ x).symm ((φ x) y.1)).comp (fderiv ℝ (fun b=>A gain 0 b y.1) x))
               HasDerivAt (fun v=>Ψ x v z) ((1/2:ℝ) • (M y.2,meanForce μ (scaledPotential U a) r x-
                 GainSkewScalar.axisForce μ (scaledPotential U a) r x gain ((φ x) y.1))) t) ∧
      let T := fun x=>VisitFreshOrderedLaw.pairRead A r x g₁ g₂ ∘ Ψ x u.1
      ∃ θ : V (Fin d)→(V (Fin d) × V (Fin d))≃ᵐ(V (Fin d) × V (Fin d)),
      (∀ x z, θ x z=z+correction F hr hr1 u x z) ∧
      let J := fun z : Triple (Fin d)=>fderiv ℝ (θ z.1) z.2
      let j := fun z : Triple (Fin d)=>chartLog gaussianPairPDF (fun y=>gaussianPairPDF y*pairForceWeight μ z.1 r g₁ g₂ y)
        (θ z.1) (fun a=>J (z.1,a)) z.2
      let _σ := fun x=>((pairObservationJoint μ x r g₁ g₂).fst).map (θ x).symm
      ∀ accuracy : ℝ,0≤accuracy→
      let τ := VisitFreshScoreTolerance.threshold accuracy (2*VisitFreshMomentPrices.price d 2)
        (2*VisitFreshMomentPrices.price d 14) 38 (4*k*c₂) (16*c₂) (36+2*k*(2*c₃+4*c₂^2))
        (3*k) (sqrt (exp 2))
      (∀ x,(∫ z,‖T x z-θ x z‖^2 ∂γ)≤τ⁻¹^322/4) → ∀ x : E,
        (∫ z,‖(fderiv ℝ j (x,z)).comp (liftMap (fun y : Triple (Fin d)=>θ y.1 y.2) (x,z))‖^2 ∂γ) ≤ τ⁻¹ := by
  classical
  intro F a q R L g₁ g₂ gain μ C c₂ c₃ k γ E
  have hq := (scheduled_row_inputs hB hK hdy hCut).2.1
  have ha : 0<a := Precision.a_pos (by omega)
  have hR : 0<R := sq_pos_of_pos hq
  have hR1 : R≤1/2 := F.q_ceil
  have hs : 0<s := by
    by_contra! h
    have he : s=0 := by omega
    simp [he] at hdy
    omega
  have hL : 32≤L := by
    have hsB : 32≤s*B := (by omega : 32≤B) |>.trans (Nat.le_mul_of_pos_left _ hs)
    change (32:ℝ)≤((K^2*(s*B):ℕ):ℝ)
    exact_mod_cast hsB.trans (Nat.le_mul_of_pos_left (s*B) (show 0<K^2 by positivity))
  obtain ⟨A,hA0,_,hDt,hX⟩ := VisitFreshOrderedLaw.actual hk ha hr hr1 hU hsc hLip x₀ hmode hR hR1 hL (s*B) (1/2)
  choose φ hφ hX using hX
  choose Ψ h0 hΨ using hX
  refine ⟨A,hA0,hDt,φ,Ψ,hφ,fun x=>⟨h0 x,fun t ht=>⟨(hΨ x t ht).1,(hΨ x t ht).2.1⟩⟩,?_⟩
  intro T
  have hLaw (x : E) := (hΨ x u.1 u.1.2).2.2 u.2.1 u.2.1.2 u.2.2 u.2.2.2
  have hgain : g₁^2+g₂^2<1 := by
    obtain ⟨hg,hg1,hsq⟩ := GainSkewScalar.local_clock_gain hR hR1
    have ht : g₁∈Icc 0 gain := time_bounds (s*B) R u.2.1.2.1 u.2.1.2.2
    have hss : gain^2=1-R^2 := by apply Real.sq_sqrt; nlinarith [mul_nonneg hR.le (show 0≤1-R by linarith)]
    have hθ0 := tilt_abs (R₀:=R) (show 0<L by linarith) u.2.2.2.1 u.2.2.2.2
    change |g₂|≤R^2/L at hθ0
    have hθ : |g₂|<R := hθ0.trans_lt ((div_lt_iff₀ (by linarith : 0<L)).2 (by
      nlinarith [mul_pos hR (show 0<L-R by linarith)]))
    have e1 := pow_le_pow_left₀ ht.1 ht.2 2
    have e2 : |g₂|^2<R^2 := by nlinarith only [mul_pos (sub_pos.mpr hθ) (add_pos_of_pos_of_nonneg hR (abs_nonneg g₂))]
    rw [sq_abs] at e2
    linarith
  obtain ⟨θ,hθ,hP⟩ := VisitFreshLocalScore.actual_local_score hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u hgain
  refine ⟨θ,hθ,?_⟩
  intro J j σ goal hgoal τ hD x
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  obtain ⟨θ',hθ',hL',_⟩ := VisitFreshActualPairChart.actual_pair_chart hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u
  have hfl (y : E) : LipschitzWith 2 (θ y) := by
    rw [show (⇑(θ y) : E×E→E×E)=⇑(θ' y) from funext (fun z=>(hθ y z).trans (hθ' y z).symm)]
    exact (hL' y).1
  have hmoment (y : E) : MemLp (fun z=>T y z-θ y z) 2 γ :=
    (VisitFreshObservationMoments.pair μ y hr hgain (T y) (hLaw y).1 (hLaw y).2).sub
      (VisitFreshAutomaticRMS.of_lip γ (θ y) (hfl y))
  have hp2 := VisitFreshMomentPrices.pair (E:=E) 2
  have hp14 := VisitFreshMomentPrices.pair (E:=E) 14
  rw [show Module.finrank ℝ E=d from finrank_euclideanSpace_fin] at hp2 hp14
  have hk0 : 0≤k := Nat.cast_nonneg _
  have hc2 : 0≤c₂ := by dsimp [c₂,C];positivity
  have hc3 : 0≤c₃ := by dsimp [c₃,C];positivity
  let D := τ⁻¹^322/4
  apply VisitFreshScoreTolerance.reduce γ goal _ _ 38 (4*k*c₂) (16*c₂) (36+2*k*(2*c₃+4*c₂^2)) (3*k) (sqrt (exp 2)) _ hgoal
    (by norm_num) (by positivity) (by positivity) (by positivity) (sqrt_nonneg _) hp2 hp14
  intro η h hη hh hh1
  exact hP T D η h (fun y=>(hLaw y).1) (fun y=>(hLaw y).2) hmoment hD hη hh hh1 x
#print axioms actual
end
end ColdStartV13.VisitFreshLocalEndpoint
