import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGeneralObservedSide

/-! A globally Borel native payoff representative need only agree with
the canonical signed row on its actual full-measure sides and window.
No artificial regularity of impossible retained rows is needed. -/
namespace ColdStartV13.V0808GainNativePayReceiver
open Set Filter MeasureTheory ProbabilityTheory Real
open GaussianSobolev (V)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralGainClock (time)
open VisitRetainedOUProjection (retainedLower)
open VisitMatrixEntropyEndpoints (dimension)
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "S" => V I×V I

theorem actual {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (s : Θ→Frame I K) (high : Kernel Θ S) [IsMarkovKernel high] (hHi : ∀θ,high θ=(s θ).μ)
    {a v σ η C L : ℝ} (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hi : v≤100*L+13)
    (hr : ∀ᵐθ∂P, Regular (s θ) a v σ η)
    (pay : (Θ×ℝ)×S→ℝ) (hpay : Measurable pay)
    (hExact : ∀ᵐ θ ∂P,∀ p∈Icc a (a+1),∀y,pay ((θ,p),y)=(s θ).pay v p y) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let e := fun q : Θ×ℝ => (s q.1).E v q.2
    let fψ := fun q : Θ×S=>‖(s q.1).ψ q.2‖^2
    let gu := fun q : Θ×S=>‖(s q.1).pos v q.2‖^2
    let gw := fun q : Θ×S=>‖(s q.1).weighted v q.2‖^2
    let z4 := fun q : Θ×S=>‖(s q.1).pos v q.2-gradient (s q.1).J q.2.1‖^4
    Measurable (fun q : Θ×ℝ=>time (s q.1).gain v q.2) →
    Integrable fψ (P ⊗ₘ high) → Integrable gu (P ⊗ₘ high) → Integrable gw (P ⊗ₘ high) →
    Integrable z4 (P ⊗ₘ high) → (∫q,z4 q ∂P ⊗ₘ high)≤(2:ℝ)^(L*C) →
    Integrable e (P.prod ζ) ∧ Integrable (fun p=>∫θ,e (θ,p) ∂P) ζ ∧
      (∫p,|∫θ,e (θ,p) ∂P| ∂ζ)≤(4*VisitGeneralMixedNormalize.price C L σ η)*
      √(∫ q,fψ q ∂P ⊗ₘ high)*√((∫q,gu q+gw q ∂P ⊗ₘ high)+(2:ℝ)^(-4*L)) := by
  intro ζ e fψ gu gw z4 ht hF hU hW hZ hMean
  let ζF := fun θ : Θ=>∫q,fψ (θ,q) ∂high θ
  let ζU := fun θ : Θ=>∫q,gu (θ,q) ∂high θ
  let ζW := fun θ : Θ=>∫q,gw (θ,q) ∂high θ
  let Z := fun θ : Θ=>∫q,z4 (θ,q) ∂high θ
  let R := VisitGeneralMixedNormalize.price C L σ η
  let ε := (2:ℝ)^(-4*L)
  let M := (2:ℝ)^(L*C)
  have hM : 0<M := by dsimp [M]; positivity
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hF' : Integrable ζF P := hF.integral_compProd
  have hU' : Integrable ζU P := hU.integral_compProd
  have hW' : Integrable ζW P := hW.integral_compProd
  obtain ⟨θ,hreg⟩ := hr.exists
  have hσ := hreg.chart.rate
  have hη := hreg.chart.positiveNoise
  have hR : 0≤R := by
    unfold R VisitGeneralMixedNormalize.price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    have hL₀ : 0≤L := by linarith
    positivity
  have hloc (θ : Θ) (r : Regular (s θ) a v σ η) (hz : Integrable (fun q=>z4 (θ,q)) (high θ)) :
      Integrable ((s θ).E v) ζ ∧ (∫p,|(s θ).E v p| ∂ζ)≤2*R*√(ζF θ)*√(ζU θ+ζW θ+ε*(1+Z θ/M)) := by
    have hz₀ : 0≤ᵐ[high θ] (fun q=>z4 (θ,q)) := .of_forall fun q=>pow_nonneg (norm_nonneg _) _
    have hzEq : ENNReal.ofReal (Z θ)=(s θ).fourth v := by
      dsimp only [Z,Frame.fourth]
      rw [ofReal_integral_eq_lintegral_ofReal hz hz₀,hHi θ]
    have hzfin : (s θ).fourth v≠⊤ := hzEq ▸ ENNReal.ofReal_ne_top
    have hZ₀ : 0≤Z θ := integral_nonneg_of_ae hz₀
    have hZw : ((s θ).fourth v).toReal=Z θ := by rw [←hzEq,ENNReal.toReal_ofReal hZ₀]
    have h := VisitGeneralObservedSide.fibre (s θ) r ha hv hC hL hd hdl hi hzfin
    dsimp only at h
    rw [hZw] at h
    dsimp only [ζF,ζU,ζW]
    rw [hHi θ]
    exact h
  have z0 (q : Θ×S) : 0≤z4 q := pow_nonneg (norm_nonneg _) _
  have hzF := (Measure.integrable_compProd_iff hZ.aestronglyMeasurable).mp hZ |>.1
  let e₀ := fun q : Θ×ℝ=>∫y,pay (q,y) ∂retainedLower (high q.1) (time (s q.1).gain v q.2)
  have hx : ∀ᵐ θ ∂P,∀p∈Icc a (a+1),e₀ (θ,p)=e (θ,p) := by
    filter_upwards [hExact] with θ hθ
    intro p hp
    unfold e₀ e Frame.E
    rw [hHi θ]
    exact integral_congr_ae (ae_of_all _ (hθ p hp))
  have hp : ∀ᵐ p ∂ζ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hEq : e₀ =ᵐ[P.prod ζ] e := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=P) (ν:=ζ)).ae hx,
      (Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=ζ)).ae hp] with z h₁ h₂
    exact h₁ z.2 h₂
  have hIntEq : (fun p=>∫θ,e₀ (θ,p) ∂P) =ᵐ[ζ] fun p=>∫θ,e (θ,p) ∂P := by
    filter_upwards [hp] with p hp'
    exact integral_congr_ae (hx.mono (fun θ hθ=>hθ p hp'))
  have h := VisitGeneralSidePhysical.actual_side_clock P ζ high (fun q : Θ×ℝ=>time (s q.1).gain v q.2) ht
    ζF (fun θ=>ζU θ+ζW θ) hF' (hU'.add hW')
    (.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _)
    (.of_forall fun _=>add_nonneg (integral_nonneg fun _=>sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _))
    z4 z0 hZ pay hpay (mul_nonneg (by norm_num : (0:ℝ)≤2) hR) hε hM hMean
    (by
      filter_upwards [hr,hzF,hx] with θ r hz hθ
      change Integrable (fun p=>e₀ (θ,p)) ζ ∧
        (∫p,|e₀ (θ,p)| ∂ζ)≤2*R*√(ζF θ)*√((ζU θ+ζW θ)+ε*(1+Z θ/M))
      have hEqθ : (fun p=>e₀ (θ,p)) =ᵐ[ζ] (s θ).E v := hp.mono (fun p hp'=>hθ p hp')
      have hpre := hloc θ r hz
      refine ⟨?_,?_⟩
      · exact hpre.1.congr hEqθ.symm
      · rw [integral_congr_ae (hEqθ.mono (fun _ e=>congrArg abs e))]
        exact hpre.2)
  change Integrable e₀ (P.prod ζ) ∧ Integrable (fun p=>∫θ,e₀ (θ,p) ∂P) ζ ∧ _ at h
  refine ⟨h.1.congr hEq,h.2.1.congr hIntEq,?_⟩
  rw [←integral_congr_ae (hIntEq.mono (fun _ e=>congrArg abs e))]
  refine h.2.2.trans_eq ?_
  rw [show (∫q,gu q+gw q ∂P ⊗ₘ high) = (∫q,gu q ∂P ⊗ₘ high)+(∫q,gw q ∂P ⊗ₘ high) from integral_add hU hW]
  rw [Measure.integral_compProd hF,Measure.integral_compProd hU,Measure.integral_compProd hW,integral_add hU' hW']
  dsimp only [ζF,ζU,ζW,R,ε]; ring

end
end ColdStartV13.V0808GainNativePayReceiver
#assert_standard_axioms ColdStartV13.V0808GainNativePayReceiver.actual
#print axioms ColdStartV13.V0808GainNativePayReceiver.actual
