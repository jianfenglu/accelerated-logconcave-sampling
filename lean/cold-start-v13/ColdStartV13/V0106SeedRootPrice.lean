import ColdStartV13.V0106SeedRootGeometry
import ColdStartV13.V0106SeedRootScalar
import ColdStartV13.V0106SeedHeatLog
import ColdStartV13.V0106SeedJacobian
import ColdStartV13.InitialBlockJacobian
import ColdStartV13.VisitComplementDensity
import ColdStartV13.FisherHeatPointwise

/-! Explicit dimension-linear price of the actual first-root log bill,
including its post-impulse position and the actual determinant. -/
namespace ColdStartV13.V0106SeedRootPrice
open Set MeasureTheory ProbabilityTheory Real
open ComparisonTableTree InitialBlockCoordinates InitialBlockJacobian VisitComplementDensity
open FisherHeatPointwise HeatEquation GibbsCurvature
open scoped NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℕ} {q L : ℝ}

theorem point (F : Frame p q L E) (hp : 1≤p)
    (hF : ∀ r : ℝ, 0 < r → r ≤ 1 → ContDiff ℝ 1 (F.force r))
    (hpar : (F.lip:ℝ)*F.rootBound≤7/8) (ha : (F.lip:ℝ)≤1/16)
    (horigin : ∀i,‖F.force (rootRadius p i) 0‖≤2*(F.lip:ℝ)*sqrt (Module.finrank ℝ E:ℝ))
    {G : E→ℝ} (hc : Continuous G) (hI : Integrable (fun x=>exp (-G x)) volume)
    (h0 : ∀x,0≤G x) (hU : ∀x,G x≤(F.lip:ℝ)*‖x‖^2/2) (x z:E) :
    let B := initialBlock F (x,z)
    let y := x+(1/2:ℝ) • B
    log (stdDensity z)-log (stdDensity B)-log (fderiv ℝ (fun v=>initialBlock F (x,v)) z).det+
      (logDensity (gibbs G) 1 x-logDensity (gibbs G) (1-(1/2:ℝ)^2) y) ≤
      500*(F.lip:ℝ)*(‖x‖^2+‖z‖^2+(Module.finrank ℝ E:ℝ)) := by
  intro B y
  let d : ℝ := Module.finrank ℝ E
  let a : ℝ := F.lip
  let s := sqrt d
  let C := fun v : E=>rootCorrection F (x,v)
  have hd : 0≤d := by dsimp [d];positivity
  have hs : 0≤s := sqrt_nonneg _
  have hss : s^2=d := sq_sqrt hd
  have ha₀ : 0≤a := F.lip.coe_nonneg
  have hdisp := V0106SeedRootGeometry.displacement F hp hpar hs horigin x z
  have hB : ‖B‖≤‖z‖+‖C z‖ := norm_sub_le _ _
  have hy : ‖y‖≤‖x‖+‖B‖/2 := by
    have hh := norm_add_le x ((1/2:ℝ) • B)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hh
    change ‖x+(1/2:ℝ) • B‖≤_
    linarith
  have hsc := V0106SeedRootScalar.bound (norm_nonneg x) (norm_nonneg z) hs (norm_nonneg (C z))
    (norm_nonneg B) (norm_nonneg y) ha₀ ha hdisp hB hy
  rw [hss] at hsc
  have hlog (v:E) : log (stdDensity v)=log (((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E)-‖v‖^2/2 := by
    unfold stdDensity
    rw [log_mul (by positivity [pi_pos]) (exp_pos _).ne',log_exp]
    ring
  have hLip := rootCorrection_lipschitz F hp
  have hCL : LipschitzWith (F.lip*(1-F.lip*F.rootBound)⁻¹) C := by
    simpa [C,Function.comp_def] using hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  have hC : ContDiff ℝ 1 C := (rootCorrection_contDiff F hF one_ne_zero).comp (contDiff_const.prodMk contDiff_id)
  have hD := ((hC.differentiable one_ne_zero z).hasFDerivAt.le_of_lipschitz hCL)
  have hden : 0<1-(F.lip:ℝ)*F.rootBound := by linarith
  have hii : (1-(F.lip:ℝ)*F.rootBound)⁻¹≤8 := by
    apply (inv_le_comm₀ hden (by norm_num : (0:ℝ)<8)).2
    norm_num
    linarith
  rw [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_sub F.root_contract.le,NNReal.coe_mul,NNReal.coe_one] at hD
  have hDr : ‖fderiv ℝ C z‖≤8*a := by
    have hd' := hD.trans (mul_le_mul_of_nonneg_left hii ha₀)
    simpa only [a,mul_comm (F.lip:ℝ)] using hd'
  have hJ := V0106SeedJacobian.actual (-fderiv ℝ C z)
    (by rw [norm_neg];exact hDr.trans (by change 8*(F.lip:ℝ)≤1/2;linarith))
  rw [norm_neg,←sub_eq_add_neg,←initialBlock_fibre_derivative_eq F hF x z] at hJ
  have hJ' : -log (fderiv ℝ (fun v=>initialBlock F (x,v)) z).det≤16*a*d := by
    have h1 := (neg_le_abs _).trans hJ
    have h2 := mul_le_mul_of_nonneg_left hDr (show 0≤2*d by positivity)
    nlinarith only [h1,h2]
  have hW₁ := (V0106SeedHeatLog.sandwich hc hI ha₀ h0 hU x (by norm_num : (0:ℝ)<1)).2
  have hW₂ := (V0106SeedHeatLog.sandwich hc hI ha₀ h0 hU y (by norm_num : (0:ℝ)<1-(1/2:ℝ)^2)).1
  change log (stdDensity z)-log (stdDensity B)-log _+(log _-log _)≤_
  rw [hlog z,hlog B]
  change -log (partition G)-a*(‖y‖^2+(1-(1/2:ℝ)^2)*d)≤_ at hW₂
  change _≤500*a*(‖x‖^2+‖z‖^2+d)
  nlinarith only [hsc,hJ',hW₁,hW₂,mul_nonneg ha₀ hd]

end
end ColdStartV13.V0106SeedRootPrice
#assert_standard_axioms ColdStartV13.V0106SeedRootPrice.point
