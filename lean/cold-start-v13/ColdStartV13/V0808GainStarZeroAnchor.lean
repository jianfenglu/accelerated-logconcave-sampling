import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarAnchorIBP
import ColdStartV13.V0808GainStarZeroRootRead
import ColdStartV13.V0808GainNativeHaarOrigin
import ColdStartV13.VisitNativeObservedMoment
import ColdStartV13.VisitTerminalBetaTameLogGradient
import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.VisitActualMatrixAdjoint

/-! Literal θ=0 star-to-half-root pairing.  The tested spatial reference
is the original heat reference in preshear X, and the mark still includes
the original compensated spare. -/
namespace ColdStartV13.V0808GainStarZeroAnchor
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitHardPolynomialInputs (Poly C1Poly c1poly_linear poly_linear)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.V0808GainStarPreshearPayoff (starCoeff pos)
open ColdStartV13.V0808GainStarZeroRootRead (kept zeroScale markFun)
open ColdStartV13.V0808UniformGainColumn (scaledReduction)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianConvolution (smoothedPotential)
open scoped RealInnerProductSpace BigOperators
noncomputable section

variable {d h p : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "K" => (X×X)×X
local notation "root" => slot (p:=p) (h:=h) none
local notation "sp" => Fin.last (physicalCount p h+size p h)
local notation "c" => (1/2:ℝ)

theorem poly_pre {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : F→G} (hf : Poly f) {g : E→F} {L : NNReal} (hL : LipschitzWith L g) :
    Poly (f ∘ g) := by
  obtain ⟨D,hD,n,h⟩ := hf
  have hb := ColdStartV13.VisitActualArrayEnvelope.uniform_linear_growth_of_lipschitz
    (fun _ : Unit=>g) (norm_nonneg (g 0)) (fun _=>hL) (fun _=>le_rfl)
  let B : ℝ := 1+(L:ℝ)+‖g 0‖
  refine ⟨D*B^n,by dsimp [B]; positivity,n,fun x=>?_⟩
  have he : 1+‖g x‖≤B*(1+‖x‖) := by
    dsimp [B]
    nlinarith only [hb () x,norm_nonneg x]
  calc
    ‖(f ∘ g) x‖≤D*(1+‖g x‖)^n := h (g x)
    _≤D*(B*(1+‖x‖))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) hD
    _=_ := by rw [mul_pow,mul_assoc]

theorem fixed_reference (C : Data d) :
    let μ := gibbs (scaledPotential C.U C.a)
    let J := smoothedPotential μ (Real.sqrt (1-c^2))
    (∀ y,Real.exp (-J y)=HeatEquation.density μ (1-c^2) y) ∧
      ContDiff ℝ 2 J ∧ Poly (fderiv ℝ J) := by
  intro μ J
  have hh : 0 < Real.sqrt (1-c^2) := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hJ,hRef,_,hDJ,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual
    C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode hh
    (Real.sqrt_le_one.mpr (by norm_num : 1-c^2≤1))
  refine ⟨fun y=>?_,hJ.of_le (by norm_num),hDJ.2.1⟩
  simpa only [Real.sq_sqrt (by norm_num : 0≤1-c^2)] using hRef y

theorem root_adjoint (C : Data d) (E : State d (M C.p h)≃State d (M C.p h))
    (a : Fin (M C.p h)→ℝ) (hm : RootMaterial C E a c) (z : State d (M C.p h)) :
    (lift a).adjoint z.2=c • peek (slot (p:=C.p) (h:=h) none) z := by
  obtain ⟨_,_,_,_,_,_,_,hCenter,_⟩ := hm
  have hh := (hCenter z).symm
  change z.1+(lift a).adjoint z.2=z.1+c • peek (slot (p:=C.p) (h:=h) none) z at hh
  exact add_left_cancel hh

/-- Exact common kept-reference derivative, without taking the marginal
of the translated reference itself. -/
theorem reference_dir (P : Measure X) (J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hHeat : ∀x,Real.exp (-J x)=HeatEquation.density P (1-c^2) x) :
    let Q := kept (d:=d) root sp
    let R : K→L[ℝ]X := (fst ℝ X X+c • snd ℝ X X).comp (fst ℝ (X×X) X)
    let D := (lift (d:=d) (starCoeff p h)).adjoint
    let r := ref P (1-c^2) D
    Differentiable ℝ r ∧ (∀x,0<r x) ∧
      ∀ v x,dir (Real.log ∘ r) ((v:X),(0:A)) x=-dir J v (R (Q x)) := by
  intro Q R D r
  let B := R.comp Q
  have hR (x : S) : r x=Real.exp (-J (B x))*stdDensity x.2 := by
    change HeatEquation.density P (1-c^2) (x.1+D x.2)*stdDensity x.2=_
    rw [V0808GainStarPreshearPayoff.adjoint,←hHeat]
    rfl
  have hc : ContDiff ℝ 2 r := by
    rw [show r=(fun x=>Real.exp (-J (B x))*stdDensity x.2) from funext hR]
    exact ((hJ.comp B.contDiff).neg.exp).mul (stdDensity_contDiff.comp contDiff_snd)
  refine ⟨hc.differentiable (by norm_num),?_,?_⟩
  · intro x
    rw [hR]
    exact mul_pos (Real.exp_pos _) (stdDensity_pos _)
  · intro v x
    let G := fun y : A=>Real.log (stdDensity y)
    let P₂ := snd ℝ X A
    have he : Real.log ∘ r=-(J ∘ B)+(G ∘ P₂) := by
      funext y
      change Real.log (r y)=-J (B y)+Real.log (stdDensity y.2)
      rw [hR,Real.log_mul (Real.exp_pos _).ne' (stdDensity_pos _).ne',Real.log_exp]
    have hD := ((hJ.differentiable (by norm_num) (B x)).hasFDerivAt.comp x B.hasFDerivAt).neg
    have hG := (((stdDensity_contDiff (E:=A)).log (fun y=>(stdDensity_pos y).ne')).differentiable
      (by norm_num : (2:WithTop ℕ∞)≠0) (P₂ x)).hasFDerivAt.comp x P₂.hasFDerivAt
    rw [dir,he,(hD.add hG).fderiv,add_apply,neg_apply,comp_apply,comp_apply]
    have hb : B (v,0)=v := by
      change v+c • peek root (v,0)=v
      change v+c • ComparisonPhysicalDraws.readBlock root (0:A)=v
      rw [map_zero,smul_zero,add_zero]
    rw [hb]
    change -(fderiv ℝ J (B x)) v + (fderiv ℝ G (P₂ x)) (P₂ (v,(0:A))) =
      -(fderiv ℝ J (B x)) v
    rw [show P₂ (v,(0:A))=0 from rfl,map_zero,add_zero]

theorem sum_pos (L : S→ℝ) (z : S→X) (x : S) :
    ⟪pos L x,z x⟫_ℝ=∑ i : Fin d,dir L ((std (I:=Fin d)) i,(0:A)) x*
      ⟪(std (I:=Fin d)) i,z x⟫_ℝ := by
  rw [← (std (I:=Fin d)).sum_inner_mul_inner (pos L x) (z x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [pos,toDual_symm_apply]
  rfl

/-- Analytic instantiation of the exact finite-dimensional root anchor.
The density ports are the outputs of NativeHaarOrigin.finite, with their
identical original compact column. The kept mark port has its explicit
formula and is not a hypothesis about either signed pairing. -/
theorem actual (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p (h+1))
    {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q) (k : Joint X→ℝ)
    (E₁ E₂ : State d (M C.p h)≃State d (M C.p h)) (c₁ c₂ : Fin (M C.p h)→ℝ)
    (hm₁ : StarMaterial C H E₁ c₁) (hm₂ : RootMaterial C E₂ c₂ c)
    (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (hX₁ : ∀x,(E₁ x).1=x.1) (hX₂ : ∀x,(E₂ x).1=x.1)
    (hSp₁ : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E₁ x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x)
    (hSp₂ : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E₂ x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x)
    (e : X×X≃X×X) (he : ∀ x z,e (x,z)=(x,ColdStartV13.VisitRootMomentumInverse.initialMomentumAt
      C.frame C.p1 ((1,x),z))) :
    let b := column (scaledReduction ζ zeroScale) s q
    let ν₁ := observed Λ (scaledReduction ζ zeroScale) s q rfl E₁
    let ν₂ := observed Λ (scaledReduction ζ zeroScale) s q rfl E₂
    let p₁ := obs E₁ (raw k b)
    let p₂ := obs E₂ (raw k b)
    let m := vol d (M C.p h)
    let μ := gibbs (scaledPotential C.U C.a)
    let r₁ := ref μ (1-c^2) (lift c₁).adjoint
    let r₂ := ref μ (1-c^2) (lift c₂).adjoint
    let L₁ := fun x=>Real.log (p₁ x/r₁ x)
    let L₂ := fun x=>Real.log (p₂ x/r₂ x)
    (ν₁=densityLaw m p₁ ∧ ContDiff ℝ 2 p₁ ∧ TameRatio p₁ 1) →
    (ν₂=densityLaw m p₂ ∧ ContDiff ℝ 2 p₂ ∧ TameRatio p₂ 1) →
    HasMoment ν₁ → HasMoment ν₂ → C1Poly (markFun b k e) →
      (∫ x,⟪pos L₁ x,Z k b E₁ x⟫_ℝ ∂ν₁)=∫ x,⟪pos L₂ x,Z k b E₂ x⟫_ℝ ∂ν₂ := by
  intro b ν₁ ν₂ p₁ p₂ m μ r₁ r₂ L₁ L₂ h₁ h₂ hM₁ hM₂ hMark
  let T := State d (M C.p h)
  let a := slot (p:=C.p) (h:=h) none
  let u := Fin.last (physicalCount C.p h+size C.p h)
  let Q := kept (d:=d) a u
  let R₀ : K→L[ℝ]X := (fst ℝ X X+c • snd ℝ X X).comp (fst ℝ (X×X) X)
  let J := smoothedPotential μ (Real.sqrt (1-c^2))
  let r := ref μ (1-c^2) (lift (starCoeff C.p h)).adjoint
  let v (i : Fin d) : T := ((std (I:=Fin d)) i,0)
  let N (i : Fin d) : K→ℝ := fun z=>⟪(std (I:=Fin d)) i,markFun b k e z⟫_ℝ
  let R (i : Fin d) : K→ℝ := fun z=>-dir J ((std (I:=Fin d)) i) (R₀ z)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  obtain ⟨hLaw₁,hp₁,hT₁⟩ := h₁
  obtain ⟨hLaw₂,hp₂,hT₂⟩ := h₂
  have hM₁' : HasMoment (densityLaw m p₁) := hLaw₁ ▸ hM₁
  have hM₂' : HasMoment (densityLaw m p₂) := hLaw₂ ▸ hM₂
  let : IsFiniteMeasure (densityLaw m p₁) := VisitNativeObservedMoment.finite_of_moment hM₁'
  let : IsFiniteMeasure (densityLaw m p₂) := VisitNativeObservedMoment.finite_of_moment hM₂'
  have hKept := V0808GainStarZeroRootRead.actual_observed_kept C H Λ ζ s q E₁ E₂ c₁ c₂
    hm₁ hm₂ hE₁ hE₂ hX₁ hX₂ hSp₁ hSp₂
  change ν₁.map Q=ν₂.map Q at hKept
  rw [hLaw₁,hLaw₂] at hKept
  have hSupp : ∀ j,j≠a→j≠u→b j=0 := V0808GainStarZeroRootRead.actual_off C.p1 ζ hs hq
  have hz₁ (x : T) : Z k b E₁ x=markFun b k e (Q x) :=
    V0808GainStarZeroRootRead.mark b hSupp k e E₁
      (fun y=>by
        rw [he]
        exact Prod.ext (hX₁ y) (V0808GainStarNoDirect.root_read C H E₁ c₁ hm₁ y)) hSp₁ x
  have hz₂ (x : T) : Z k b E₂ x=markFun b k e (Q x) :=
    V0808GainStarZeroRootRead.mark b hSupp k e E₂
      (fun y=>by
        rw [he]
        exact Prod.ext (hX₂ y) (V0808GainStarZeroRootRead.root_read C E₂ c₂ hm₂ y)) hSp₂ x
  have hr₁ : r₁=r := by
    obtain ⟨_,_,hc,_,_,_⟩ := hm₁
    change c₁=starCoeff C.p h at hc
    simp only [r₁,r,hc]
  have hr₂ : r₂=r := by
    funext x
    change HeatEquation.density μ (1-c^2) (x.1+(lift c₂).adjoint x.2)*stdDensity x.2=
      HeatEquation.density μ (1-c^2) (x.1+(lift (starCoeff C.p h)).adjoint x.2)*stdDensity x.2
    rw [root_adjoint C E₂ c₂ hm₂,V0808GainStarPreshearPayoff.adjoint]
  obtain ⟨hHeat,hJ,hJP⟩ := fixed_reference C
  obtain ⟨hr,hrp,hR⟩ := reference_dir (p:=C.p) (h:=h) μ J hJ hHeat
  have hNP (i : Fin d) : C1Poly (N i) := c1poly_linear (innerSL ℝ ((std (I:=Fin d)) i)) hMark
  have hR' (i : Fin d) : Continuous (R i) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((std (I:=Fin d)) i)).continuous.comp
      ((hJ.fderiv_right (m:=1) (by norm_num)).continuous)).comp R₀.continuous).neg
  have hRP (i : Fin d) : VisitNativePairAdjoints.Poly (R i ∘ Q) := by
    let D := -(ContinuousLinearMap.apply ℝ ℝ ((std (I:=Fin d)) i))
    exact poly_pre (poly_linear D hJP) (R₀.comp Q).lipschitzWith
  have hDP (i : Fin d) : VisitNativePairAdjoints.Poly ((dir (N i) (Q (v i))) ∘ Q) :=
    poly_pre (poly_linear (ContinuousLinearMap.apply ℝ ℝ (Q (v i))) (hNP i).2.2) Q.lipschitzWith
  obtain ⟨hpp₁,_,D₁,hD₁,hg₁⟩ := VisitTerminalBetaTameLogGradient.actual p₁ hT₁
  obtain ⟨hpp₂,_,D₂,hD₂,hg₂⟩ := VisitTerminalBetaTameLogGradient.actual p₂ hT₂
  have hLog (f : T→ℝ) (D : ℝ) (hD : 0≤D)
      (hg : ∀ x,‖fderiv ℝ (Real.log ∘ f) x‖≤D*(1+‖x‖)) (i : Fin d) :
      VisitNativePairAdjoints.Poly (dir (Real.log ∘ f) (v i)) := by
    apply poly_linear (ContinuousLinearMap.apply ℝ ℝ (v i))
    exact ⟨D,hD,1,fun x=>by simpa only [pow_one] using hg x⟩
  have hPair := V0808GainStarAnchorIBP.paired m p₁ p₂ r v Q N R hp₁ hpp₁ hp₂ hpp₂ hr hrp
    (fun i=>(hNP i).1) hR' (fun i x=>hR _ x) hM₁' hM₂' hKept
    (hLog p₁ D₁ hD₁ hg₁) (hLog p₂ D₂ hD₂ hg₂)
    (fun i=>poly_pre (hNP i).2.1 Q.lipschitzWith) hDP hRP
  rw [hLaw₁,hLaw₂]
  have hL₁ : L₁=fun x=>Real.log (p₁ x/r x) := by simp only [L₁,hr₁]
  have hL₂ : L₂=fun x=>Real.log (p₂ x/r x) := by simp only [L₂,hr₂]
  simp_rw [hL₁,hL₂,sum_pos,hz₁,hz₂]
  exact hPair

end
end ColdStartV13.V0808GainStarZeroAnchor
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchor.actual
#print axioms ColdStartV13.V0808GainStarZeroAnchor.actual
