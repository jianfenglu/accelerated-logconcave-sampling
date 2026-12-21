import ColdStartV13.VisitGaussianActualPostfitRoot
import ColdStartV13.VisitFreshScalarLaw
import ColdStartV13.VisitMeanForceZeroGainBayes

namespace ColdStartV13.VisitMeanForceZeroGainRootPrice
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitInitialLieForce
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.GainSkewScalar
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

/-- The genuine root fit and the exact posterior center use the same
original Gaussian row, with the checked initial fitting error. The node
is a positive original Fejér time, as on the physical selected support. -/
theorem actual (C : Data d) (i₀ : Root C.p) (a : Prefix C.p C.H) (target : ℕ)
    (hHuge : 6602 ≤ C.A) (hPow : 2*(2*target+3)+1 ≤ C.A)
    (i : Clock C.p) (hi : 0 < VisitGaussianInitialScalarReduction.time C.p i) (x : E) :
    let t := VisitGaussianInitialScalarReduction.time C.p i
    let r := rootRadius C.p i
    let ρ := gibbs (scaledPotential C.U C.a)
    ∃ J : Measure (E×E),
      J.fst=(γ).map (fun z=>C.frame.rootSolve x z i) ∧
      J.snd=HeatEquation.posterior (HeatTail.heatLaw ρ (r^2)) (t^2) x ∧
      (∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂J) ≤ ENNReal.ofReal (((base C)⁻¹^target)^2) := by
  intro t r ρ
  let F := scaledPotential C.U C.a
  let f := meanForce ρ F
  let hFit := fun y:E=>VisitGaussianActualPostfitRoot.actual C i₀ a target hHuge hPow y
  choose A hA₀ hA hClock hPrice using hFit
  let S := fun (p:E×E) (v:ℝ)=>A p.1 (2*v) p.2
  have ht : 0<t := hi
  have ht₂ : t≤1/2 := by
    have h := (node_mem_unitInterval ((2^C.p)^2) i).2
    change node ((2^C.p)^2) i/2≤1/2
    linarith
  have ht₁ : t<1 := lt_of_le_of_lt ht₂ (by norm_num)
  have hs (p:E×E) : S p 0=p.2 ∧
      ∀ v∈Icc (0:ℝ) t, HasDerivWithinAt (S p)
        ((- (1:ℝ)) • axisForce ρ F 1 p.1 v (S p v)) (Icc 0 t) v := by
    refine ⟨by simpa [S] using hA₀ p.1 p.2, ?_⟩
    intro v hv
    have h2 : 2*v∈Icc (0:ℝ) 1 := ⟨by linarith only [hv.1], by linarith only [hv.2,ht₂]⟩
    have hfast : HasDerivAt (fun w:ℝ=>2*w) 2 v := by
      simpa using (hasDerivAt_id v).const_mul (2:ℝ)
    have H := (hA p.1 (2*v) h2 p.2).scomp v hfast
    have he : axisForce ρ F 1 p.1 v (S p v)=raw f p.1 (2*v,S p v) := by
      simp [axisForce,raw,f,show 2*v/2=v by ring]
    change HasDerivAt (S p) ((2:ℝ) • ((-1/2:ℝ) • raw f p.1 (2*v,S p v))) v at H
    rw [he]
    convert H.hasDerivWithinAt using 1
    module
  have hρ : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let _ : IsProbabilityMeasure ρ := hρ
  let P := fun z:E=>C.frame.rootSolve x z i
  let Q := fun z:E=>x+t • S (x,z) t
  obtain ⟨hS,hSLaw⟩ := VisitFreshScalarLaw.any_axis C.hk C.pars.1
    (show 0<(1:ℝ) by norm_num) le_rfl C.hU C.hsc C.hlip C.x₀ C.hmode ht ht₁ S hs x t
      (right_mem_Icc.2 ht.le)
  change (γ).map (fun z=>S (x,z) t)=_ at hSLaw
  have hPM : Measurable P := by
    obtain ⟨_,h⟩ := Frame.physicalCenter_lipschitz (D:=E) C.frame
      (X:=fun _=>x) (Z:=id) (W:=fun _ _=>0) (G:=fun _ _=>0)
      (LipschitzWith.const x) LipschitzWith.id
      (fun _=>⟨0,LipschitzWith.const (0:E)⟩)
      (fun _=>⟨0,LipschitzWith.const (0:E)⟩) i []
    exact h.continuous.measurable
  let shift := GaussianObservation.shiftedCenter x 1 t
  have hm : Measurable shift := by unfold shift GaussianObservation.shiftedCenter; fun_prop
  have hQComp : Q=shift ∘ (fun z=>S (x,z) t) := by
    funext z
    simp [Q,shift,GaussianObservation.shiftedCenter]
  have hQM : Measurable Q := by
    rw [hQComp]
    exact hm.comp hS
  have hr : r=Real.sqrt (1-t^2) := rfl
  have hR : 0<r := (rootRadius_bounds C.p i).1
  have hRs : r^2+t^2=1 := by
    rw [hr,Real.sq_sqrt (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁.le)])]
    ring
  have hQLaw : (γ).map Q=HeatEquation.posterior (HeatTail.heatLaw ρ (r^2)) (t^2) x := by
    rw [hQComp,←Measure.map_map hm hS,hSLaw,←hr]
    simpa only [one_mul] using VisitMeanForceZeroGainBayes.center_marginal ρ x
      (show 0<(1:ℝ) by norm_num) ht hR hRs
  let J := (γ).map (fun z=>(P z,Q z))
  have hJ : Measurable (fun z=>(P z,Q z)) := hPM.prodMk hQM
  refine ⟨J, ?_, ?_, ?_⟩
  · change ((γ).map (fun z=>(P z,Q z))).map Prod.fst=(γ).map P
    exact Measure.map_map measurable_fst hJ
  · change ((γ).map (fun z=>(P z,Q z))).map Prod.snd=_
    exact (Measure.map_map measurable_snd hJ).trans hQLaw
  · let D := fun z:E=>P z-Q z
    obtain ⟨hD,hE⟩ : MemLp D 2 γ ∧ rms γ D≤(base C)⁻¹^target := (hPrice x i).1
    have hI := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
    have ha : 0≤∫ z, ‖D z‖^2 ∂γ := integral_nonneg (fun _=>sq_nonneg _)
    rw [VisitGaussianActualPostfitRoot.rms_square_root D hD] at hE
    have hB := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
    rw [Real.sq_sqrt ha] at hB
    change (∫⁻ z:E×E, ENNReal.ofReal (‖z.1-z.2‖^2) ∂((γ).map (fun z=>(P z,Q z)))) ≤ _
    rw [lintegral_map (by fun_prop) hJ]
    change (∫⁻ z, ENNReal.ofReal (‖D z‖^2) ∂γ) ≤ _
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z=>sq_nonneg ‖D z‖))]
    exact ENNReal.ofReal_le_ofReal hB
end
end ColdStartV13.VisitMeanForceZeroGainRootPrice
#print axioms ColdStartV13.VisitMeanForceZeroGainRootPrice.actual
