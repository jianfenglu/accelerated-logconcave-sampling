import ColdStartV13.VisitGaussianOffTreeMeasurableEnd
import ColdStartV13.VisitGaussianOffTreeEndG

namespace ColdStartV13.VisitGaussianOffTreeRandomResidual
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ImplicitRowMap ColdStartV13.ComparisonImpulseGrowth ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreeEndG ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitGaussianInitialMismatch (rms)
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "P" => E×Z
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

theorem fitted_continuous (C:Data d) {r R δ:ℝ} (h:Valid C r R δ):
    Continuous (fun p:P=>fitG C h p.1 p.2):=by
  have hR:Continuous (fun p:P=>rhs C r R p.1 p.2):=by
    apply continuous_pi
    intro j
    have hx : Continuous (fun p : P => p.1) := continuous_fst
    have hw : Continuous (fun p : P => p.2.1) := continuous_fst.comp continuous_snd
    have hg : Continuous (fun p : P => p.2.2) := continuous_snd.comp continuous_snd
    exact (hx.add (hw.const_smul (r*tAt C.p R j))).add (hg.const_smul (r*θAt C.p R C.L j))
  have hSolve:=solve_lipschitz _ _ (force_lip C h) (budget C h).1 (contracts C h)
  have hQ(j:Cube C.p):Continuous (fun p:P=>forceFit C h p.1 p.2 j):=
    (force_lip C h j).continuous.comp
      ((continuous_apply j).comp (hSolve.continuous.comp hR))
  exact (continuous_snd.comp continuous_snd).add (continuous_finsetSum _ (fun j _=>
    (hQ j).const_smul (thetaG C.p r δ R C.L 1 (1/2) j)))

private theorem sq_rms {Ω F : Type} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) {f : Ω → F} (hf : MemLp f 2 μ) :
    (∫ z,‖f z‖^2 ∂μ)=(rms μ f)^2 := by
  have hp : (0:ℝ)≤∫ z,‖f z‖^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have hh:=hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hh
  rw [rms,hh,ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),←one_div,←Real.sqrt_eq_rpow,Real.sq_sqrt hp]

set_option maxHeartbeats 650000 in
/-- The exact residual inserted at one true off-tree visit, after
mixing its genuinely random entry history. This pays δ⁻¹ as in
eq. (return); the fixed-center Gaussian fit is not extrapolated
to a different tape. -/
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{dim:ℕ}(C:Data dim),Amin≤C.A→∀{r R δ:ℝ}(h:Valid C r R δ),
      let X:=V (Fin dim)
      let γ:=stdGaussian X
      ∃A φ Ψ,Genuine C r R δ A φ Ψ ∧
        ∀{H:Type*}[MeasurableSpace H](μ:Measure H)[IsProbabilityMeasure μ] (x:H→X),
          Measurable x→
          (∫⁻ p,ENNReal.ofReal (‖δ⁻¹ •
            (fitG C h (x p.1) p.2-(Ψ (x p.1) 1 p.2).2)‖^2) ∂μ.prod (γ.prod γ))≤
            ENNReal.ofReal (((base C)⁻¹^target)^2):=by
  obtain ⟨Amin,U⟩:=VisitGaussianOffTreeEndG.actual (target+1)
  refine ⟨Amin,?_⟩
  intro d C hA r R δ h X γ
  obtain ⟨A,φ,Ψ,HG,HF⟩:=U C hA h
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro H _ μ _ x hx
  let ε:=(base C)⁻¹
  let D:=fun p:X×(X×X)=>fitG C h p.1 p.2-(Ψ p.1 1 p.2).2
  let Z₀:=fun p:H×(X×X)=>δ⁻¹ • D (x p.1,p.2)
  have hδ:0<δ:=(by norm_num:(0:ℝ)<1/2).trans_le h.speed
  have hD:Measurable D:=(fitted_continuous C h).measurable.sub
    (VisitGaussianOffTreeMeasurableEnd.measurable_end C (radius_pos C h) h.radius_hi
      (ratio_pos C h) h.ratio_hi hδ A φ Ψ HG)
  have hZ:Measurable Z₀:=by
    have hdz : Measurable (fun p : H × (X × X) => D (x p.1,p.2)) :=
      hD.comp ((hx.comp measurable_fst).prodMk measurable_snd)
    exact hdz.const_smul δ⁻¹
  have hε₂:ε≤1/2:=by
    have hBig:2≤base C:=(VisitGaussianOffTreeFitScale.budget C h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi).2.2.1
    simpa only [ε,one_div] using (inv_le_inv₀ ((by norm_num:(0:ℝ)<2).trans_le hBig) (by norm_num)).2 hBig
  have hε:0≤ε:=inv_nonneg.mpr (by unfold base;positivity)
  have hδ₂:δ⁻¹≤2:=by
    have hh:δ⁻¹≤((1/2:ℝ))⁻¹:=(inv_le_inv₀ hδ (by norm_num)).2 h.speed
    simpa using hh
  have hcut:δ⁻¹*ε^(target+1)≤ε^target:=by
    rw [pow_succ,←mul_assoc,mul_comm δ⁻¹ (ε^target),mul_assoc]
    have H₀:δ⁻¹*ε≤1:=
      (mul_le_mul hδ₂ hε₂ hε (by norm_num)).trans_eq (by norm_num)
    exact mul_le_of_le_one_right (pow_nonneg hε _) H₀
  have hF(y:H):
      (∫⁻ z,ENNReal.ofReal (‖Z₀ (y,z)‖^2) ∂(γ.prod γ))≤ENNReal.ofReal ((ε^target)^2):=by
    have hm:MemLp (fun z=>D (x y,z)) 2 (γ.prod γ):=(HF (x y)).1
    have hM:MemLp (fun z=>Z₀ (y,z)) 2 (γ.prod γ):=hm.const_smul δ⁻¹
    have hI:Integrable (fun z=>‖Z₀ (y,z)‖^2) (γ.prod γ):=
      (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hR:(∫z,‖D (x y,z)‖^2 ∂(γ.prod γ))≤(ε^(target+1))^2:=by
      rw [sq_rms (γ.prod γ) hm]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (HF (x y)).2 _
    simp only [Z₀,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans
      (by rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) hcut _)
  change (∫⁻ p,ENNReal.ofReal (‖Z₀ p‖^2) ∂μ.prod (γ.prod γ))≤_
  rw [lintegral_prod (fun p=>ENNReal.ofReal (‖Z₀ p‖^2))
    ((hZ.norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  exact (lintegral_mono hF).trans_eq (by simp [ε])
end
end ColdStartV13.VisitGaussianOffTreeRandomResidual
#print axioms ColdStartV13.VisitGaussianOffTreeRandomResidual.actual
