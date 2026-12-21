import ColdStartV13.VisitTerminalUpperWindowCosts
import ColdStartV13.VisitTerminalOriginalWindowRegular
namespace ColdStartV13.VisitTerminalNativeNUpperMoments
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalCalibratedDirect (lo measurable_lo)
open ColdStartV13.VisitTerminalTrueCurvaturePrice (lower upper marked)
open ColdStartV13.VisitTerminalProjectedLaw (cost)
open ColdStartV13.VisitTerminalRankLift (gain)
open scoped ProbabilityTheory MeasureTheory ENNReal Gradient
noncomputable section
set_option maxHeartbeats 1350000
variable {A I:Type*}[MeasurableSpace A][Fintype I]
local notation "X" => ColdStartV13.GaussianSobolev.V I
local notation "S" => X×X
local notation "Ω" => (A×X)×X
local notation "γ" => stdGaussian X

private theorem pull (μ:Measure Ω)(P:Measure (X×S))(Q:Ω→X×S)(mQ:Measurable Q)(hQ:μ.map Q=P)
    (g:X×S→X)(mg:Measurable g)(u:Ω→X)(n:ℕ)
    (eq:g ∘ Q=ᵐ[μ] u)(iu:Integrable (fun z=>‖u z‖^n) μ):
    Integrable (fun z=>‖g z‖^n) P ∧
      (∫z,‖g z‖^n ∂P)=∫z,‖u z‖^n ∂μ:=by
  have ae:(fun z=>‖g (Q z)‖^n)=ᵐ[μ] (fun z=>‖u z‖^n):=
    eq.mono (fun _ h=>congrArg (fun x:X=>‖x‖^n) h)
  have ms:StronglyMeasurable (fun z=>‖g z‖^n):=(mg.norm.pow_const n).stronglyMeasurable
  rw [←hQ]
  refine ⟨(integrable_map_measure ms.aestronglyMeasurable mQ.aemeasurable).2 (iu.congr ae.symm),?_⟩
  rw [integral_map mQ.aemeasurable ms.aestronglyMeasurable]
  exact integral_congr_ae ae

/-- The actual fixed-N #89 moment fields are evaluated on the original
one-row read, including the exact beta multiplier on the momentum score.
No conditional fourth is a hypothesis: the absolute score bound is paid
once on the true original joint Gaussian tape. -/
theorem actual {m:ℕ}(μ:Measure A)[IsProbabilityMeasure μ](Y:A→X)(mY:Measurable Y)
    (T:A→Fin m→X)(mT:Measurable T)(S₁ U Z F A₀:A→X)
    (mS:Measurable S₁)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ)
    (K:X→X→L[ℝ]X)(mK:StronglyMeasurable K){a:ℝ}(na:0≤a)(bK:∀y,‖K y‖≤sqrt a)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h p C:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hp':h*(p+2)≤3/2)
    (P:Measure X)(high:Kernel X S)[IsMarkovKernel high](D:X→Frame I I):
    let ν:=(μ.prod (γ:Measure X)).prod (γ:Measure X)
    let R:=lo Y T S₁ η i h p
    let Q:=fun z:Ω=>((R z).1.2,((R z).1.1,(R z).2))
    let φ:=fun z:X×S=>(D z.1).ψ z.2
    let u:=fun z:X×S=>(D z.1).pos p z.2
    let w:=fun z:X×S=>(D z.1).weighted p z.2
    let z₀:=fun z:X×S=>u z-gradient (D z.1).J z.2.1
    let F₀:=fun z:Ω=>F z.1.1
    let U₀:=fun z:Ω=>U z.1.1
    let W₀:=fun z:Ω=>marked Y K (fun x=>Z x+(1+h) • F x) z.1.1
    let A₁:=fun z:Ω=>A₀ z.1.1
    let CE:=fun G:Ω→X=>ν[G|MeasurableSpace.comap R inferInstance]
    ν.map Q=P ⊗ₘ high →
    Measurable φ → Measurable u → Measurable w → Measurable z₀ →
    φ ∘ Q=ᵐ[ν] (CE F₀) → u ∘ Q=ᵐ[ν] (CE U₀) →
    w ∘ Q=ᵐ[ν] (fun z=>gain p • (CE W₀) z) → z₀ ∘ Q=ᵐ[ν] (CE A₁) →
    Integrable (fun z=>‖(CE A₁) z‖^4) ν → (∫z,‖(CE A₁) z‖^4 ∂ν)≤C →
    let H:=P ⊗ₘ high
    Integrable (fun z=>‖φ z‖^2) H ∧ Integrable (fun z=>‖u z‖^2) H ∧
    Integrable (fun z=>‖w z‖^2) H ∧ Integrable (fun z=>‖z₀ z‖^4) H ∧
    (∫z,‖z₀ z‖^4 ∂H)≤C ∧
    (∫z,‖φ z‖^2 ∂H)≤upper μ Y T S₁ F η (p+2) ∧
    (∫z,‖u z‖^2+‖w z‖^2 ∂H)≤upper μ Y T S₁ U η (p+2)+
      2*upper μ Y T S₁ (marked Y K Z) η (p+2)+3*a*upper μ Y T S₁ F η (p+2):=by
  intro ν R Q φ u w z₀ F₀ U₀ W₀ A₁ CE hQ mφ mu mw mz eF eU eW eA iA hC H
  have mR:Measurable R:=(measurable_lo Y mY T mT S₁ mS η i h).comp (measurable_const.prodMk measurable_id)
  have mQ:Measurable Q:=
    (((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) :
        Measurable (fun z:S×X=>(z.1.2,(z.1.1,z.2)))).comp mR
  have iW':MemLp (marked Y K (fun x=>Z x+(1+h) • F x)) 2 μ:=
    VisitTerminalThreeMarkBudget.weighted_mem μ Y mY K mK _ bK _ (mZ.add ((measurable_const : Measurable (fun _ : A => (1+h:ℝ))).smul mF))
      (iZ.add (show MemLp (fun z:A=>(1+h) • F z) 2 μ from iF.const_smul (1+h)))
  have cF:MemLp (CE F₀) 2 ν:=OUProjection.memLp_condExp mR.comap_le ((iF.comp_fst γ).comp_fst γ)
  have cU:MemLp (CE U₀) 2 ν:=OUProjection.memLp_condExp mR.comap_le ((iU.comp_fst γ).comp_fst γ)
  have cW:MemLp (CE W₀) 2 ν:=OUProjection.memLp_condExp mR.comap_le ((iW'.comp_fst γ).comp_fst γ)
  obtain ⟨iφ,Eφ⟩:=pull ν H Q mQ hQ φ mφ _ 2 eF (cF.integrable_norm_pow (by norm_num))
  obtain ⟨iu,Eu⟩:=pull ν H Q mQ hQ u mu _ 2 eU (cU.integrable_norm_pow (by norm_num))
  obtain ⟨iw,Ew⟩:=pull ν H Q mQ hQ w mw _ 2 eW
    ((cW.const_smul (gain p)).integrable_norm_pow (by norm_num))
  obtain ⟨iz,Ez⟩:=pull ν H Q mQ hQ z₀ mz _ 4 eA iA
  have hp₀:0<p:=by linarith
  have b₀:0≤gain p:=(VisitTerminalJointFactor.gain_pos hp₀).le
  have b₁:(gain p)^2≤1:=by
    rw [VisitTerminalJointFactor.gain_sq hp₀]
    exact (div_le_one (show 0<1+p by linarith)).2 (by linarith)
  have wt:(∫z,‖w z‖^2 ∂H)≤lower μ Y T S₁ Z F K η i h p:=by
    rw [Ew]
    change (∫z:Ω,‖gain p • (CE W₀) z‖^2 ∂ν)≤∫z:Ω,‖(CE W₀) z‖^2 ∂ν
    exact integral_mono_ae ((cW.const_smul (gain p)).integrable_norm_pow (by norm_num))
      (cW.integrable_norm_pow (by norm_num)) (ae_of_all _ (fun z=>by
        change ‖gain p • (CE W₀) z‖^2≤‖(CE W₀) z‖^2
        rw [norm_smul,Real.norm_of_nonneg b₀,mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) b₁))
  have bs:=VisitTerminalUpperWindowCosts.actual μ Y mY T mT S₁ U Z F mS mU mZ mF iU iZ iF K mK na bK
    η i hη hh hh₁ hp hp'
  refine ⟨iφ,iu,iw,iz,Ez.trans_le hC,?_ ,?_⟩
  · exact Eφ.trans_le bs.1
  · rw [integral_add iu iw,Eu]
    exact (add_le_add le_rfl wt).trans bs.2
end
end ColdStartV13.VisitTerminalNativeNUpperMoments
#print axioms ColdStartV13.VisitTerminalNativeNUpperMoments.actual
