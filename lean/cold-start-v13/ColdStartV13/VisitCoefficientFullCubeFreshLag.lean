import ColdStartV13.VisitCoefficientFullCubeRMS
import ColdStartV13.VisitCoefficientFullCubeLaw
import ColdStartV13.VisitFreshLocalEndpoint
import ColdStartV13.VisitCoefficientScheduledPortFinish

namespace ColdStartV13.VisitCoefficientFullCubeFreshLag
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.VisitGrid (time tilt)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base list_budget)
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold (τ)
open ColdStartV13.VisitCoefficientFullCubeFeedback (fitted ordered)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitFreshPullback (gaussianPairPDF pairForceWeight chartLog)
open ColdStartV13.GibbsCurvature (scaledPotential gibbs gibbs_integrable_of_mode gibbs_probability scaled_integrable)
open scoped ContDiff NNReal
noncomputable section
private local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E→L[ℝ]F) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E→L[ℝ]F) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 900000

/-- Fresh scalar defect of the exact arbitrary signed
UBox read, not the zero/endpoint Boolean specialization. In this
statement the CLM norm is the unscaled full input covector norm. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (i : Root C.p) (b : Prefix C.p C.H) (u : Times),
      let X := V (Fin d)
      let Z := X×X
      let r := radius C.q i.val (List.ofFn b.2)
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
      let g := time C.p (C.q^2) u.2.1
      let h := tilt (C.q^2) C.L u.2.2
      let μ := gibbs (scaledPotential C.U C.a)
      let Γ := (stdGaussian X).prod (stdGaussian X)
      ∃ θ : X→Z≃ᵐZ,(∀x z,θ x z=fitted C hr.1 hr.2 u x z) ∧
      let j := fun y : X×Z=>chartLog gaussianPairPDF
        (fun z=>gaussianPairPDF z*pairForceWeight μ y.1 r g h z)
        (θ y.1) (fderiv ℝ (θ y.1)) y.2
      ∀ x : X,(∫ z,‖(fderiv ℝ j (x,z)).comp (liftMap (fun y : X×Z=>θ y.1 y.2) (x,z))‖^2 ∂Γ)
        ≤(base C)⁻¹^target := by
  obtain ⟨B,hTol⟩:=VisitCoefficientToleranceDyadic.scheduled target
  obtain ⟨Amin,hRMS⟩:=VisitCoefficientFullCubeRMS.actual B
  refine ⟨Amin,?_⟩
  intro d C hA i b u X Z r hr g h μ Γ
  obtain ⟨A,φ,Ψ,HG,hPair⟩:=hRMS C hA i b
  let T:=fun x=>ordered C r u A (Ψ x) x
  have hLaw (x : X) := VisitCoefficientFullCubeLaw.actual C hr.1 hr.2 A φ Ψ HG u x
  have hg : g^2+h^2<1 := (hLaw (0:X)).1
  have h90 : 90≤C.A := by have h:=C.hA;omega
  obtain ⟨θ,hθ,hscore⟩:=VisitFreshLocalScore.actual_local_score (g₁:=g) (g₂:=h)
    h90 C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode u hg
  have hFit (x : X) (z : Z) : θ x z=fitted C hr.1 hr.2 u x z := hθ x z
  refine ⟨θ,hFit,?_⟩
  intro j x
  let acc:=(base C)^target
  let tol:=τ C r acc
  let β:=tol⁻¹^322/4
  have ha : 0≤acc := by unfold acc base; positivity
  let z₀ : VisitCoefficientToleranceDyadic.Row := ⟨d,C,i,b,acc⟩
  have ht : (base C)⁻¹^B≤β := (hTol z₀ ha le_rfl).2
  have hD (y : X) : (∫ z,‖T y z-θ y z‖^2 ∂Γ)≤β := by
    simp only [hFit]
    exact (hPair y u).trans ht
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨θ',hθ',hLip',_⟩:=VisitFreshActualPairChart.actual_pair_chart h90 C.k16 rfl C.cut
    C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode u
  have hLip (y : X) : LipschitzWith 2 (θ y) := by
    rw [show (⇑(θ y) : Z→Z)=⇑(θ' y) from funext (fun z=>(hθ y z).trans (hθ' y z).symm)]
    exact (hLip' y).1
  have hM (y : X) : MemLp (fun z=>T y z-θ y z) 2 Γ :=
    (VisitFreshObservationMoments.pair μ y hr.1 hg (T y) (hLaw y).2.1 (hLaw y).2.2).sub
      (VisitFreshAutomaticRMS.of_lip Γ (θ y) (hLip y))
  have hp2 := VisitFreshMomentPrices.pair (E:=X) 2
  have hp14 := VisitFreshMomentPrices.pair (E:=X) 14
  rw [show Module.finrank ℝ X=d from finrank_euclideanSpace_fin] at hp2 hp14
  let k := (Module.finrank ℝ X:ℝ)
  let c₂:=18*(14680064*C.q⁻¹^9*C.a)*r⁻¹
  let c₃:=162*(14680064*C.q⁻¹^9*C.a)*(r⁻¹)^2
  have hC : 0≤14680064*C.q⁻¹^9*C.a :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr C.frame.q_pos.le) _)) C.pars.1.le
  have hc₂ : 0≤c₂ := mul_nonneg (mul_nonneg (by norm_num) hC) (inv_nonneg.mpr hr.1.le)
  have hc₃ : 0≤c₃ := mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hlag :
      (∫ z,‖(fderiv ℝ j (x,z)).comp (liftMap (fun y : X×Z=>θ y.1 y.2) (x,z))‖^2 ∂Γ)≤tol⁻¹ := by
    apply VisitFreshScoreTolerance.reduce Γ acc _ _ 38 (4*k*c₂) (16*c₂) (36+2*k*(2*c₃+4*c₂^2))
      (3*k) (Real.sqrt (Real.exp 2)) _ ha (by norm_num) (by positivity) (by positivity) (by positivity)
      (Real.sqrt_nonneg _) hp2 hp14
    intro η t hη ht₀ ht₁
    exact hscore T β η t (fun y=>(hLaw y).2.1) (fun y=>(hLaw y).2.2) hM hD hη ht₀ ht₁ x
  have hAcc : acc≤tol := VisitCoefficientScheduledPortFinish.accuracy C r acc hr.1.le
  have ha' : 0<acc := pow_pos (lt_of_lt_of_le (by norm_num) (list_budget C i b).1) _
  have hinv : tol⁻¹≤acc⁻¹ := (inv_le_inv₀ (ha'.trans_le hAcc) ha').2 hAcc
  exact hlag.trans (hinv.trans_eq (by unfold acc; rw [inv_pow]))

end
end ColdStartV13.VisitCoefficientFullCubeFreshLag
#print axioms ColdStartV13.VisitCoefficientFullCubeFreshLag.actual
