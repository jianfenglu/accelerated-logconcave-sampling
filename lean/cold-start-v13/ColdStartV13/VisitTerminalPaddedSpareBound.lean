import ColdStartV13.VisitTerminalPaddedFrame
import ColdStartV13.VisitTerminalSpareNativeRMS
import ColdStartV13.VisitTerminalFreeAxes
namespace ColdStartV13.VisitTerminalPaddedSpareBound
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFreeAxes
open ColdStartV13.VisitTerminalJointFactor
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitTerminalSpareRotation
open ColdStartV13.VisitTerminalSpareNativeLaw ColdStartV13.VisitTerminalProjectedLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
noncomputable section
variable {A S E V : Type*} [MeasurableSpace A] [MeasurableSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
 [SecondCountableTopology V]
local notation "γ" => stdGaussian E
theorem amplitude {m : ℕ} (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    let b := (rho η)⁻¹
    let sg := spareGain (spareCompletion η) (Fin.last m) (gain p)
    r p b=sg ∧ b*t p=√(1-sg^2) := by
  intro b sg
  let ρ := rho η
  have hρ := (rho_price η hm).1
  have hρ' : 0<ρ := hρ
  have hχ := (dirs η i hm).2.2.2.2.2.2.2
  have hb : b^2<p := by dsimp [b]; linarith
  obtain ⟨⟨hT,hr,_,hR⟩,_⟩ := numeric hb
  have hp₀ : 0<p := by linarith
  have hD : 0<1+p := by linarith
  have ht : (t p)^2=(1+p)⁻¹ := by rw [t,inv_pow,sq_sqrt hD.le]
  have hG := gain_sq hp₀
  have hE : (r p b)^2*ρ^2=(gain p)^2-(1-ρ^2) := by
    rw [mul_pow,ht] at hR
    have hh : b^2*ρ^2=1 := by change ρ⁻¹^2*ρ^2=1; field_simp
    have hgg : (gain p)^2=1-(1+p)⁻¹ := by rw [hG]; field_simp; ring
    rw [hgg]
    linear_combination ρ^2*hR - (1+p)⁻¹*hh
  have hP : 0≤(gain p)^2-(1-ρ^2) := hE ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have heq : r p b=sg := by
    change r p b=√((gain p)^2-(1-ρ^2))/ρ
    apply (eq_div_iff hρ'.ne').2
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).1
    rw [mul_pow,Real.sq_sqrt hP,hE]
  refine ⟨heq,?_⟩
  rw [←heq,show 1-(r p b)^2=(b*t p)^2 by linarith only [hR],sqrt_sq]
  exact mul_nonneg (inv_nonneg.2 hρ.le) hT.le
/-- Full row comparison into the original implemented spare OU gain, with the unchanged A'
and Y retained. No upper-law, independence of input marks and spare, or projection premise. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (Y : A→S) (hY : Measurable Y)
    {m : ℕ} (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) (D : A→(C m→L[ℝ] E)) (hD : Measurable D)
    (hDS : ∀a, D a (sp m)=0) (hDA : ∀a, D a (gs m)=0) (X : A→E) (hX : Measurable X)
    (f : A→V) (hf : Measurable f) (hf₂ : MemLp f 2 μ) {p h : ℝ} (hh : 0≤h) (hh₁ : h≤1/10)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    let l := ldir η
    let e := act η
    let n := ncol η i
    let χ := ((rho η)⁻¹)^2
    let B := fun z:A×E=>inflate (D z.1) (sp m) (gs m) (X z.1) z.2
    let σ := spareGain (spareCompletion η) (Fin.last m) (gain (p+2))
    cost ((μ.prod γ).prod γ) (fun z:(A×E)×E=>((Y z.1.1,B z.1 n),obs (B z.1) l e h p χ z.2))
      (fun z=>f z.1.1) ≤
      cost (μ.prod γ) (fun z:A×E=>((Y z.1,D z.1),σ • X z.1+√(1-σ^2) • z.2)) (fun z=>f z.1) := by
  intro l e n χ B σ
  let b := (rho η)⁻¹
  obtain ⟨he,hl,hle,hn,_,_,hχ₀,hχ⟩ := dirs η i hm
  have hb : b^2<p+2 := by dsimp [b]; linarith
  have hsm (a : C m) : Continuous (fun G:E=>(innerSL ℝ a).smulRight G) :=
    (ContinuousLinearMap.smulRightL ℝ (C m) E (innerSL ℝ a)).continuous
  have hB : Measurable B := by
    exact ((hD.comp measurable_fst).add ((hsm _).measurable.comp (hX.comp measurable_fst))).add
      ((hsm _).measurable.comp measurable_snd)
  have hhi := VisitTerminalFrameRMS.actual (μ.prod γ) (fun z=>Y z.1) (hY.comp measurable_fst)
    l e n hl he hle hn hχ₀ hχ B hB (fun z=>f z.1) (hf.comp measurable_fst)
    (hf₂.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst) hh hh₁ hp hW
  apply hhi.trans
  let read := fun z:(S×(C m→L[ℝ]E))×(E×E)=>(z.1.1,inflate z.1.2 (sp m) (gs m) z.2.1 z.2.2)
  have hread : Measurable read := by
    apply (measurable_fst.comp measurable_fst).prodMk
    exact ((measurable_snd.comp measurable_fst).add
      ((hsm _).measurable.comp (measurable_fst.comp measurable_snd))).add
      ((hsm _).measurable.comp (measurable_snd.comp measurable_snd))
  have hc := VisitTerminalSpareNativeRMS.actual μ (fun a=>(Y a,D a)) X f (hY.prodMk hD) hX hf hf₂ read hread hb
  dsimp only at hc ⊢
  have hA0 := amplitude η i hm (p:=p+2) (by linarith)
  change VisitTerminalSpareRotation.r (p+2) b=σ ∧ b*VisitTerminalSpareRotation.t (p+2)=√(1-σ^2) at hA0
  simp only [read,spareRead,hA0.1,hA0.2] at hc
  have hS : inner ℝ (sp m) (sp m)=1 := by rw [sp,axes]; simp
  have hA : inner ℝ (gs m) (gs m)=1 := by rw [gs,axes]; simp
  have hSA : inner ℝ (sp m) (gs m)=0 := by simp [sp,gs,axes]
  simpa only [B,l,ldir,χ,b,coefficients _ _ _ _ _ _ _ _ hS hA hSA (hDS _) (hDA _)] using hc
end
end ColdStartV13.VisitTerminalPaddedSpareBound
#print axioms ColdStartV13.VisitTerminalPaddedSpareBound.actual
