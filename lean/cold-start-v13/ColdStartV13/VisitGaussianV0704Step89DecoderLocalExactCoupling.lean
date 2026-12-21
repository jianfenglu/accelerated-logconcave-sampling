import ColdStartV13.VisitGaussianOffTreePostfit
import ColdStartV13.VisitFreshScalarLaw
import ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath

namespace ColdStartV13.VisitGaussianV0704Step89DecoderLocalExactCoupling
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianObservation ColdStartV13.GainSkewScalar ColdStartV13.VisitShift
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.VisitCoefficients
open ColdStartV13.QuadratureTensor (unit)
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreePostfit
open ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath (fromPrior)
open ColdStartV13.VisitGaussianInitialMismatch (rms)
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod γ γ

private theorem fit_reader (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (x : E) (i : Clock C.p) (z : Z) :
    fit C h x z (outIndex i)=
      x+(r*endpoint R) • obsFit C h x (node ((2^C.p)^2) i) 1 (1/2) false z := by
  have ht := (out_coords C.p1 i R C.L).1
  have hθ := (out_coords C.p1 i R C.L).2
  let u:=node ((2^C.p)^2) i
  have hc (j : Cube C.p) : coefficient C.p r δ R C.L (outIndex i) j=
      (r*endpoint R)*thetaW C.p r δ R C.L u 1 (1/2) j := by
    simp only [coefficient,ht,hθ,mul_zero,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul]
    change _ * thetaW C.p r δ R C.L u (node (2^C.p) (2^C.p)) (node (2^C.p) (2^C.p/2)) j=_
    rw [last_node,mid_node C.p1]
  rw [fit_eq]
  simp only [rhs,ht,hθ,mul_zero,zero_smul,add_zero,obsFit,obsWeight,reduceCtorEq,ite_false,
    hc,mul_smul,smul_add,Finset.smul_sum,u,add_assoc]

private theorem exact_source (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (A : ℝ→ℝ→E→E→E) (φ : E→E≃E) (Ψ : E→ℝ→Z→Z) (H : Genuine C r R δ A φ Ψ)
    (x : E) (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) :
    HasLaw (fun z=>x+(r*endpoint R) • obsSource C r R A (Ψ x) x u 1 (1/2) false z)
      (fromPrior (gibbs (scaledPotential C.U C.a)) x r (endpoint R) R) Γ := by
  let s := endpoint R
  obtain ⟨hs,hs₁,hRad⟩:=local_clock_gain (ratio_pos C h) h.ratio_hi
  change 0<s at hs
  change s<1 at hs₁
  change Real.sqrt (1-s^2)=R at hRad
  let S := fun (y : Z) (v : ℝ)=>A v 0 y.1 y.2
  have hS (y : Z) : S y 0=y.2 ∧ ∀ v∈Set.Icc (0:ℝ) s,
      HasDerivWithinAt (S y) ((-r) • axisForce (gibbs (scaledPotential C.U C.a))
        (scaledPotential C.U C.a) r y.1 v (S y v)) (Icc (0:ℝ) s) v := by
    refine ⟨H.1 _ _ _,?_⟩
    intro v hv
    have hB : v∈Set.Ioo (-((s+1)/2)) ((s+1)/2) :=
      ⟨by linarith [hs,hv.1],by linarith [hs₁,hv.2]⟩
    have h0 : |(0:ℝ)|≤(1-s)/16 := by simp only [abs_zero];linarith
    have D := H.2.1 v hB 0 h0 y.1 y.2
    simpa only [S,axisForce,zero_pow (by decide : 2≠0),sub_zero] using D.hasDerivWithinAt
  obtain ⟨hm,hLaw⟩:=VisitFreshScalarLaw.any_axis C.hk C.pars.1 (radius_pos C h) h.radius_hi
    C.hU C.hsc C.hlip C.x₀ C.hmode hs hs₁ S hS x s (right_mem_Icc.mpr hs.le)
  have hRead : (fun z=>obsSource C r R A (Ψ x) x u 1 (1/2) false z)=
      (fun w=>S (x,w) s) ∘ Prod.fst ∘ Ψ x u := by
    funext z
    simp only [obsSource,reduceCtorEq,ite_false,Function.comp_apply,time_one,tilt,sub_self,mul_zero,
      GainAngleRead.orderedRead,GainAngleRead.shiftedCenter,zero_smul,add_zero,S,s]
  have hsProc := ((H.2.2.2 x).2 u hu).1
  have hY : HasLaw (fun w=>S (x,w) s)
      (linearObservationJoint (gibbs (scaledPotential C.U C.a)) x r s R).fst γ :=
    ⟨hm.aemeasurable,by rwa [hRad] at hLaw⟩
  have hZ := hY.comp ((measurePreserving_fst (μ:=γ) (ν:=γ)).hasLaw.comp hsProc.hasLaw)
  have hAffine : Measurable (shiftedCenter x r s) := by unfold shiftedCenter;fun_prop
  change HasLaw (shiftedCenter x r s ∘
    (fun z=>obsSource C r R A (Ψ x) x u 1 (1/2) false z))
    (fromPrior (gibbs (scaledPotential C.U C.a)) x r s R) Γ
  rw [hRead]
  refine ⟨hAffine.comp_aemeasurable hZ.aemeasurable,?_⟩
  rw [←AEMeasurable.map_map_of_aemeasurable hAffine.aemeasurable hZ.aemeasurable,hZ.map_eq]
  rfl

/-- Exact local decoder path comparison for each fixed entering center
and any original output index, using the named native postfit
theorem and one genuine scalar output read. The true target is the
original posterior centre kernel, not an arbitrary comparison law. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A→∀ {r R δ : ℝ} (h : Valid C r R δ)
      (x : V (Fin d)) (i : Clock C.p),
      ∃ T : (V (Fin d)×V (Fin d))→V (Fin d),
        HasLaw T (fromPrior (gibbs (scaledPotential C.U C.a)) x r (endpoint R) R)
          ((stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))) ∧
        MemLp (fun z=>fit C h x z (outIndex i)-T z) 2 ((stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))) ∧
        rms ((stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d))))
          (fun z=>fit C h x z (outIndex i)-T z)≤(VisitCoefficientPhysicalDyadic.base C)⁻¹^target := by
  obtain ⟨Amin,H⟩:=VisitGaussianOffTreePostfit.actual target
  refine ⟨Amin,?_⟩
  intro n C hA r R δ h x i
  let γn := stdGaussian (V (Fin n))
  let μn := Measure.prod γn γn
  obtain ⟨A,φ,Ψ,Hg,_,Hfit⟩:=H C hA h
  obtain ⟨Y,Q,_,_,_,Hobs,_⟩:=Hfit x
  let u:=node ((2^C.p)^2) i
  have hu : u∈Set.Icc (0:ℝ) 1 := QuadratureError.node_mem_unitInterval _ _
  let T := fun z=>x+(r*endpoint R) • obsSource C r R A (Ψ x) x u 1 (1/2) false z
  have hm := exact_source C h A φ Ψ Hg x u hu
  have hc := Hobs u hu 1 (by norm_num [unit]) (1/2) (by norm_num [unit]) false
  have hp : 0≤r*endpoint R := mul_nonneg (radius_pos C h).le (Real.sqrt_nonneg _)
  have h1 : r*endpoint R≤1 :=
    (mul_le_of_le_one_right (radius_pos C h).le (Real.sqrt_le_one.mpr (by nlinarith))).trans h.radius_hi
  refine ⟨T,hm,?_⟩
  have hEq : (fun z=>fit C h x z (outIndex i)-T z)=
      (r*endpoint R) • (fun z=>obsFit C h x u 1 (1/2) false z-obsSource C r R A (Ψ x) x u 1 (1/2) false z) := by
    funext z
    rw [fit_reader C h x i z]
    simp only [T,Pi.smul_apply,smul_sub,u]
    abel
  let D : (V (Fin n)×V (Fin n))→V (Fin n) := fun z=>obsFit C h x u 1 (1/2) false z-obsSource C r R A (Ψ x) x u 1 (1/2) false z
  have he : (fun z=>fit C h x z (outIndex i)-T z)=(r*endpoint R) • D := hEq
  have mD : MemLp D 2 μn := hc.1
  have kD : VisitRMS.rms μn D≤(VisitCoefficientPhysicalDyadic.base C)⁻¹^target := hc.2
  have hn : 0≤VisitRMS.rms μn D := lpNorm_nonneg
  refine ⟨?_,?_⟩
  · rw [he]
    exact mD.const_smul _
  · change VisitRMS.rms μn (fun z=>fit C h x z (outIndex i)-T z)≤
      (VisitCoefficientPhysicalDyadic.base C)⁻¹^target
    rw [he,VisitRMS.rms_smul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left hn h1).trans kD

end
end ColdStartV13.VisitGaussianV0704Step89DecoderLocalExactCoupling
#print axioms ColdStartV13.VisitGaussianV0704Step89DecoderLocalExactCoupling.actual
