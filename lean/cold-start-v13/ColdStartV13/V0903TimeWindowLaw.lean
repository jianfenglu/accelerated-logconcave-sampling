import ColdStartV13.V0903TimeWindow
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalBetaAffineGaussianLaw

namespace ColdStartV13.V0903TimeWindowLaw
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0903TimeWindow (window)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {S : Type*} [MeasurableSpace S] {d : ℕ}
local notation "X" => Space d

private theorem window_meas (v:ℝ)(a:X):Measurable (window v a) := by
  exact (show Measurable (fun y:X=>(((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X) *
    v^(-(Module.finrank ℝ X:ℝ)/2)*exp (-‖a-y‖^2/(2*v))) from by fun_prop)

private theorem fibre (A:X) (v:ℝ) (hv:0<v) (ψ:X→ℝ≥0∞)(mψ:Measurable ψ) :
    (∫⁻g,ψ (A+sqrt v • g) ∂stdGaussian X)=∫⁻y,ENNReal.ofReal (window v A y)*ψ y ∂(volume:Measure X) := by
  let R:=fun g:X=>A+sqrt v • g
  have mR:Measurable R:=by dsimp [R];fun_prop
  have mW:Measurable (window v A):=window_meas v A
  have h:(stdGaussian X).map R=densityLaw volume (window v A):=VisitTerminalBetaAffineGaussianLaw.actual A hv
  calc
    _ = ∫⁻y,ψ y ∂(stdGaussian X).map R := (lintegral_map mψ mR).symm
    _ = ∫⁻y,ψ y ∂densityLaw volume (window v A) := by rw [h]
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ mW.ennreal_ofReal mψ

private theorem flat {B:Type*}[MeasurableSpace B](m:Measure B)(f:B→ℝ)(mf:Measurable f)
    (H:B×X→ℝ≥0∞)(mH:Measurable H):
    (∫⁻w,H w ∂(densityLaw m f).prod (stdGaussian X))=
      ∫⁻z,ENNReal.ofReal (f z)*(∫⁻g,H (z,g) ∂stdGaussian X) ∂m := by
  calc
    _ = ∫⁻z,∫⁻g,H (z,g) ∂stdGaussian X ∂densityLaw m f := lintegral_prod H mH.aemeasurable
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ mf.ennreal_ofReal (mH.lintegral_prod_right' (ν:=stdGaussian X))

private theorem weighted {B:Type*}[MeasurableSpace B](m:Measure B)(W:B×X→ℝ)(mW:Measurable W)
    (φ:B×X→ℝ≥0∞)(mφ:Measurable φ):
    (∫⁻w,φ w ∂densityLaw (m.prod (volume:Measure X)) W)=
      ∫⁻z,∫⁻o,ENNReal.ofReal (W (z,o))*φ (z,o) ∂(volume:Measure X) ∂m := by
  let G:=fun z:B×X=>ENNReal.ofReal (W z)*φ z
  have mG:Measurable G:=mW.ennreal_ofReal.mul mφ
  calc
    _ = ∫⁻z,G z ∂m.prod (volume:Measure X) := lintegral_withDensity_eq_lintegral_mul _ mW.ennreal_ofReal mφ
    _ = _ := lintegral_prod G mG.aemeasurable

/-- A positive Gaussian coordinate attached to this same old bank has this
joint Haar density before any coordinates are dropped. -/
theorem attach (m : Measure S) (f : S→ℝ) (hf : Measurable f) (hpos : ∀z,0≤f z)
    (A : S→X) (hA : Measurable A) {u : ℝ} (hu : 0<u) :
    let P := (densityLaw m f).prod (stdGaussian X)
    let T := fun w:S×X=>(w.1,A w.1+sqrt u • w.2)
    P.map T=densityLaw (m.prod (volume : Measure X)) (fun w=>f w.1*window u (A w.1) w.2) := by
  intro P T
  let W := fun w:S×X=>window u (A w.1) w.2
  have mw : Measurable W := by dsimp [W,window];fun_prop
  have mT : Measurable T := by dsimp only [T];fun_prop
  apply Measure.ext_of_lintegral _
  intro φ mφ
  let φ' := fun z:S×X=>φ (T z)
  have mφ':Measurable φ':=mφ.comp mT
  have mFW:Measurable (fun z:S×X=>f z.1*W z):=(hf.comp measurable_fst).mul mw
  rw [lintegral_map mφ mT]
  refine (flat m f hf φ' mφ').trans ?_
  refine Eq.trans ?_ (weighted m _ mFW φ mφ).symm
  apply lintegral_congr
  intro z
  let ψ:=fun o:X=>φ (z,o)
  have mψ:Measurable ψ:=mφ.comp (measurable_const.prodMk measurable_id)
  let q:=fun o:X=>ENNReal.ofReal (window u (A z) o)*ψ o
  have mW:Measurable (window u (A z)):=window_meas u (A z)
  have mq:Measurable q:=mW.ennreal_ofReal.mul mψ
  have h:=fibre (A z) u hu ψ mψ
  change ENNReal.ofReal (f z)*(∫⁻g,ψ (A z+sqrt u • g) ∂stdGaussian X)=_
  rw [h]
  refine (lintegral_const_mul (μ:=volume) (ENNReal.ofReal (f z)) mq).symm.trans ?_
  apply lintegral_congr
  intro o
  change ENNReal.ofReal (f z)*(ENNReal.ofReal (window u (A z) o)*ψ o)=
    ENNReal.ofReal (f z*window u (A z) o)*ψ o
  rw [ENNReal.ofReal_mul (hpos z),mul_assoc]

/-- Joint law for both clock windows, keeping the same old coordinates in
both means. Neither conditional column is sampled independently of the bank. -/
theorem both (m : Measure S) [SFinite m] (f : S→ℝ) (hf : Measurable f) (hpos : ∀z,0≤f z)
    (A B : S→X) (hA : Measurable A) (hB : Measurable B) {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    let γ := stdGaussian X
    let P := ((densityLaw m f).prod γ).prod γ
    let T := fun w:(S×X)×X=>((w.1.1,A w.1.1+sqrt u • w.1.2),B w.1.1+sqrt v • w.2)
    let F := fun w:(S×X)×X=>(f w.1.1*window u (A w.1.1) w.1.2)*window v (B w.1.1) w.2
    P.map T=densityLaw ((m.prod (volume : Measure X)).prod (volume : Measure X)) F := by
  intro γ P T F
  let L := fun w:S×X=>(w.1,A w.1+sqrt u • w.2)
  let R := fun w:(S×X)×X=>(w.1,B w.1.1+sqrt v • w.2)
  let q := fun w:S×X=>f w.1*window u (A w.1) w.2
  have mL : Measurable L := by dsimp only [L];fun_prop
  have mR : Measurable R := by dsimp only [R];fun_prop
  have mq : Measurable q := by dsimp [q,window];fun_prop
  have pq (z:S×X) : 0≤q z := mul_nonneg (hpos _) (by dsimp [window];positivity)
  have old := attach m f hf hpos A hA hu
  have new := attach (m.prod (volume : Measure X)) q mq pq (B ∘ Prod.fst) (hB.comp measurable_fst) hv
  change ((densityLaw (m.prod (volume : Measure X)) q).prod γ).map R=_ at new
  rw [←old] at new
  let : SFinite (densityLaw m f) := inferInstanceAs (SFinite (m.withDensity _))
  have hmap := (Measure.map_prod_map ((densityLaw m f).prod γ) γ mL measurable_id).symm
  simp only [Measure.map_id] at hmap
  rw [←hmap,Measure.map_map mR (mL.prodMap measurable_id)] at new
  exact new

end
end ColdStartV13.V0903TimeWindowLaw
#assert_standard_axioms ColdStartV13.V0903TimeWindowLaw.both
