import ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath
import ColdStartV13.VisitFreshScalarLaw
import ColdStartV13.VisitGaussianNativePostfitRoot
import ColdStartV13.VisitCoefficientInitialDyadicFresh
import ColdStartV13.VisitGaussianInitialUnderAngularMoment
import ColdStartV13.VisitCoefficientLocalGPrecision

/-! The existing checkpoint-139 Step90 root coupling proof, using its
direct dependencies. Its comparison frame is definitionally the actual
scheduled frame, so there is no need to import the separate omega-price
analysis solely for that reflexive equality. -/
namespace ColdStartV13.V0704RootExactCoupling
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianObservation ColdStartV13.GainSkewScalar ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitGaussianInitialMismatch (rms readout)
open ColdStartV13.VisitCoefficientInitialDyadicFresh (InitialGenuine from_half_clock force)
open ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath (fromPrior)
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

private theorem sq_rms (μ : Measure E) {f : E→E} (h : MemLp f 2 μ) :
    (∫ z,‖f z‖^2 ∂μ)=(rms μ f)^2 := by
  change _=(lpNorm f 2 μ)^2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [←one_div,←Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)).symm

/-- True root center coupling with the selected single scalar
orbit. The negligible Fejér error is transferred to the original
root table at the decoder's literal root index. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A→
      ∀ (x : V (Fin d)) (i : Clock C.p),
        let t := VisitGaussianInitialScalarReduction.time C.p i
        ∃ T : V (Fin d)→V (Fin d),
          HasLaw T (fromPrior (gibbs (scaledPotential C.U C.a)) x 1 t (Real.sqrt (1-t^2)))
            (stdGaussian (V (Fin d))) ∧
          MemLp (fun z=>C.frame.rootSolve x z i-T z) 2 (stdGaussian (V (Fin d))) ∧
          rms (stdGaussian (V (Fin d))) (fun z=>C.frame.rootSolve x z i-T z)≤
            (Precision.ε₀ C.A C.k)^target := by
  let B:=2*target
  refine ⟨max 6602 (2*(B+3)+1),?_⟩
  intro d C hA x i t
  let γd := stdGaussian (V (Fin d))
  have hHuge := (le_max_left 6602 (2*(B+3)+1)).trans hA
  have hPow := (le_max_right 6602 (2*(B+3)+1)).trans hA
  have Ho (x : V (Fin d)) := VisitGaussianInitialFromMoment.actual (d:=d) (A₀:=C.A) (K:=C.k) (s:=C.s) (B:=B)
    hHuge hPow C.k16 rfl C.cut (VisitCoefficientLocalGPrecision.dimension C)
    C.hk C.hU C.hsc C.hlip C.x₀ C.hmode x
  choose Y Q hY A h0 hAode hFit using Ho
  let S := fun p : V (Fin d)×V (Fin d)=>fun u : ℝ=>A p.1 (2*u) p.2
  have hS : InitialGenuine C S := from_half_clock C A h0 hAode
  have ht : t∈Icc (0:ℝ) (1/2) := by
    have hh := node_mem_unitInterval ((2^C.p)^2) i
    change 0≤node ((2^C.p)^2) i/2 ∧ node ((2^C.p)^2) i/2≤1/2
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hD (p : V (Fin d)×V (Fin d)) : S p 0=p.2 ∧ ∀ u∈Icc (0:ℝ) (1/2),
      HasDerivWithinAt (S p) ((-1:ℝ) • axisForce (gibbs (scaledPotential C.U C.a))
        (scaledPotential C.U C.a) 1 p.1 u (S p u)) (Icc (0:ℝ) (1/2)) u := by
    exact ⟨hS.1 p,fun u hu=>by
      simpa only [force,neg_one_smul] using (hS.2 p u hu).hasDerivWithinAt⟩
  obtain ⟨hMeas,hLaw⟩:=VisitFreshScalarLaw.any_axis C.hk C.pars.1
    (show (0:ℝ)<1 by norm_num) le_rfl C.hU C.hsc C.hlip C.x₀ C.hmode
    (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num) S hD x t ht
  let T := fun z : V (Fin d)=>x+t • S (x,z) t
  have hT : HasLaw T (fromPrior (gibbs (scaledPotential C.U C.a)) x 1 t (Real.sqrt (1-t^2))) γd := by
    have hC : Measurable (shiftedCenter x 1 t) := by unfold shiftedCenter;fun_prop
    have H : T=shiftedCenter x 1 t ∘ fun z=>S (x,z) t := by funext z;simp [T,shiftedCenter]
    rw [H]
    exact ⟨hC.comp_aemeasurable hMeas.aemeasurable,by
      rw [←Measure.map_map hC hMeas,hLaw];rfl⟩
  have hNode := node_mem_unitInterval ((2^C.p)^2) i
  have h90 : 90≤C.A := by omega
  have hfit := hFit x (node ((2^C.p)^2) i) hNode false
  have hFrame : ScheduledComparisonLaw.posteriorFrame h90 C.k16 rfl C.cut C.hk C.hsc
      C.hU C.hlip C.x₀ C.hmode = C.frame := rfl
  rw [hFrame] at hfit
  let e := Precision.ε₀ C.A C.k
  have he : 0≤e := pow_nonneg C.frame.q_pos.le _
  let D := fun z=>readout C.frame t x false z-S (x,z) t
  have hFit' : MemLp D 2 γd ∧ ∫z,‖D z‖^2 ∂γd≤e^B :=
    ⟨hfit.1,hfit.2⟩
  have hD' : rms γd D≤e^target := by
    have H := hFit'.2
    rw [sq_rms γd hFit'.1,show B=target*2 by unfold B;omega,pow_mul] at H
    exact le_of_sq_le_sq H (pow_nonneg he _)
  have hC := (VisitGaussianNativePostfitRoot.node C.frame x (fun u z=>S (x,z) u)
    γd i (e^target) hFit'.1 hD').1
  have hb : rms γd (fun z=>C.frame.rootSolve x z i-T z)≤e^target :=
    hC.2.trans (mul_le_of_le_one_left (pow_nonneg he _) (ht.2.trans (by norm_num)))
  exact ⟨T,hT,hC.1,hb⟩

end
end ColdStartV13.V0704RootExactCoupling
#print axioms ColdStartV13.V0704RootExactCoupling.actual
