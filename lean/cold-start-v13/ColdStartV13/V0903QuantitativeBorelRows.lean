import ColdStartV13.V0903QuantitativeBorelSource
import ColdStartV13.V0903QuantitativeSignedRead
import ColdStartV13.VisitTerminalActualPrecisionPrice
import ColdStartV13.V0903TimeBorelPhysical

/-! High, diagonal and zero signed means have Borel representatives jointly
in length and bracket precision, on the same probability kernel of old
physical arrays. No measurable selection of conditional density versions. -/
namespace ColdStartV13.V0903QuantitativeBorelRows
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitTerminalPaddedFrame (C act ldir ncol rho gs sp init)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalRankLift (gain)
open VisitTerminalCalibratedDirect (hi lo)
open VisitTerminalOriginalPhaseVectors (momentum position)
open V0903QuantitativeSignedRead (signed)
open scoped ProbabilityTheory
noncomputable section
variable {P:Type*}[MeasurableSpace P] {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "γ" => stdGaussian X

theorem frames (η:ℝ→Fin m→ℝ)(cη:Continuous η)(s:P→ℝ)(ms:Measurable s)(i:Fin m):
    Measurable (fun t=>act (η (s t))) ∧ Measurable (fun t=>ldir (η (s t))) ∧
    Measurable (fun t=>rho (η (s t))) ∧ Measurable (fun t=>ncol (η (s t)) i):=by
  let c:=fun t:P=>spareCompletion (η (s t))
  have mc:Measurable c:=(V0903TimeBorelPhysical.coeff η cη).measurable.comp ms
  have ma:Measurable (fun t:P=>act (η (s t))):=by
    apply (PiLp.continuous_toLp 2 (fun _ : Option (Fin (m+1))=>ℝ)).measurable.comp
    apply Measurable.of_eval
    rintro (_|j)
    · exact measurable_const
    · exact (continuous_apply j).measurable.comp mc
  have mr:Measurable (fun t:P=>rho (η (s t))):=(continuous_apply (Fin.last m)).measurable.comp mc
  exact ⟨ma,(mr.inv.smul measurable_const).sub measurable_const,mr,
    (((continuous_apply i).comp cη).measurable.comp ms).smul (ma.add measurable_const) |>.sub measurable_const⟩

theorem actual (μ:Kernel P S)[IsMarkovKernel μ](η:ℝ→Fin m→ℝ)(cη:Continuous η)(i:Fin m)
    (s p h:P→ℝ)(ms:Measurable s)(mp:Measurable p)(mh:Measurable h)
    (f:P→S→ℝ)(mf:Measurable f.uncurry)(df:∀t,Differentiable ℝ (Real.log ∘ f t))
    (J:X→ℝ)(mJ:Measurable (gradient J))
    (iu:∀t,MemLp (position (f t) J) 2 (μ t))(im:∀t r,MemLp (momentum (f t) r) 2 (μ t)):
    let y:=fun z:S=>z.1
    let body:=fun z:S=>fun j:Fin m=>peek j.castSucc z
    let x:=peek (d:=d) (Fin.last m)
    let e:=fun t=>act (η (s t))
    let l:=fun t=>ldir (η (s t))
    let U:=fun t=>position (f t) J
    let Z:=fun t=>momentum (f t) (l t)
    let F:=fun t=>momentum (f t) (e t-l t)
    Measurable (fun t=>signed ((μ t).prod γ) (hi y body x (η (s t)) (p t))
      (U t ∘ Prod.fst) (Z t ∘ Prod.fst)) ∧
    Measurable (fun t=>signed (((μ t).prod γ).prod γ) (lo y body x (η (s t)) i (h t) (p t))
      (fun v=>U t v.1.1) (fun v=>Z t v.1.1+(1+h t) • F t v.1.1)):=by
  intro y body x e l U Z F
  obtain ⟨me,ml,mρ,mn⟩:=frames η cη s ms i
  let γk:=Kernel.const P (stdGaussian X)
  let B:=Kernel.prod μ γk
  let Q:=Kernel.prod B γk
  have Bq(t:P):B t=(μ t).prod γ:=Kernel.prod_apply _ _ _
  have Qq(t:P):Q t=((μ t).prod γ).prod γ:=by rw [show Q t=(B t).prod γ from Kernel.prod_apply _ _ _,Bq]
  have mβ:Measurable (fun t=>gain (p t)):=Real.continuous_sqrt.measurable.comp (mp.div (measurable_const.add mp))
  have mσ:Measurable (fun t=>VisitSparePhysical.spareGain (spareCompletion (η (s t))) (Fin.last m) (gain (p t))):=
    (Real.continuous_sqrt.measurable.comp ((mβ.pow_const 2).sub (measurable_const.sub (mρ.pow_const 2)))).div mρ
  have my:Measurable y:=measurable_fst
  have mz:Measurable body:=Measurable.of_eval (fun j:Fin m=>(peek j.castSucc).continuous.measurable)
  have mx:Measurable x:=x.continuous.measurable
  let H:=fun w:P×(S×X)=>hi y body x (η (s w.1)) (p w.1) w.2
  have mH:Measurable H:=by
    let R:=(fun w:P×(S×X) => w.2.1)
    have mR:Measurable R:=measurable_fst.comp measurable_snd
    have mπ : Measurable (Prod.fst : P×(S×X)→P) := measurable_fst
    have g := mσ.comp mπ
    exact ((my.comp mR).prodMk (mz.comp mR)).prodMk
      ((g.smul (mx.comp mR)).add ((Real.continuous_sqrt.measurable.comp
        (measurable_const.sub (g.pow_const 2))).smul (measurable_snd.comp measurable_snd)))
  let L:=fun w:P×((S×X)×X)=>lo y body x (η (s w.1)) i (h w.1) (p w.1) w.2
  have mL:Measurable L:=by
    let a : P×((S×X)×X) → S := fun w=>w.2.1.1
    have ma : Measurable a:=measurable_fst.comp (measurable_fst.comp measurable_snd)
    have mb : Measurable (fun w:P×((S×X)×X)=>w.2.1.2) := measurable_snd.comp (measurable_fst.comp measurable_snd)
    have mg : Measurable (fun w:P×((S×X)×X)=>w.2.2) := measurable_snd.comp measurable_snd
    have mπ : Measurable (Prod.fst : P×((S×X)×X)→P) := measurable_fst
    have mB (r:P→C m)(mr:Measurable r) : Measurable (fun w:P×((S×X)×X)=>
        VisitTerminalFreeAxes.inflate (VisitTerminalNativeRows.rows (body (a w)))
          (sp m) (gs m) (x (a w)) (w.2.1.2) (r w.1)):=by
      have rv:=mr.comp mπ
      simp only [VisitTerminalFreeAxes.inflate_apply,VisitTerminalNativeRows.evaluate]
      apply Measurable.add (Measurable.add _ _) _
      · exact Finset.measurable_sum _ (fun j _=>
          (((PiLp.continuous_apply (p:=2) _ _).measurable.comp rv).smul
            ((measurable_pi_apply j).comp (mz.comp ma))))
      · have csp : Continuous (fun v : C m=>inner ℝ (sp m) v) :=
          continuous_const.inner continuous_id
        exact (csp.measurable.comp rv).smul (mx.comp ma)
      · have cgs : Continuous (fun v : C m=>inner ℝ (gs m) v) :=
          continuous_const.inner continuous_id
        exact (cgs.measurable.comp rv).smul mb
    have mCross : Measurable (fun t=>e t+h t • (e t-l t)) := me.add (mh.smul (me.sub ml))
    have mone : Measurable (fun _ : P=>(1:ℝ)) := measurable_const
    have mcoef : Measurable (fun t : P=>√(1/p t-(rho (η (s t)))⁻¹^2*(h t)^2)) :=
      Real.continuous_sqrt.measurable.comp
        ((mone.div mp).sub ((mρ.inv.pow_const 2).mul (mh.pow_const 2)))
    exact ((my.comp ma).prodMk (mB (fun t=>ncol (η (s t)) i) mn)).prodMk
      ((mβ.comp mπ).smul ((mB (fun t=>e t+h t • (e t-l t)) mCross).add ((mcoef.comp mπ).smul mg)))
  obtain ⟨mZ,mU⟩:=V0903QuantitativeBorelSource.actual f mf df l ml J mJ
  have mF:Measurable (fun w:P×S=>F w.1 w.2):=(V0903QuantitativeBorelSource.actual f mf df
    (fun t=>e t-l t) (me.sub ml) J mJ).1
  let t₁:P×(S×X)→P×S:=fun w=>(w.1,w.2.1)
  let t₂:P×((S×X)×X)→P×S:=fun w=>(w.1,w.2.1.1)
  have mt₁:Measurable t₁:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have mt₂:Measurable t₂:=measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have A:=V0903QuantitativeSignedRead.varying B H mH _ _ (mU.comp mt₁) (mZ.comp mt₁)
    (fun t=>by rw [Bq];exact ((iu t).comp_fst γ).integrable (by norm_num))
    (fun t=>by rw [Bq];exact ((im t (l t)).comp_fst γ).integrable (by norm_num))
  have D:=V0903QuantitativeSignedRead.varying Q L mL _ _ (mU.comp mt₂)
    ((mZ.comp mt₂).add (((measurable_const.add mh).comp measurable_fst).smul (mF.comp mt₂)))
    (fun t=>by rw [Qq];exact (((iu t).comp_fst γ).comp_fst γ).integrable (by norm_num))
    (fun t=>by rw [Qq];exact ((((im t (l t)).add ((im t (e t-l t)).const_smul (1+h t))).comp_fst γ).comp_fst γ).integrable (by norm_num))
  change Measurable (fun t=>signed (B t) (hi y body x (η (s t)) (p t))
    (fun v=>U t v.1) (fun v=>Z t v.1)) at A
  change Measurable (fun t=>signed (Q t) (lo y body x (η (s t)) i (h t) (p t))
    (fun v=>U t v.1.1) (fun v=>Z t v.1.1+(1+h t) • F t v.1.1)) at D
  simp_rw [Bq] at A
  simp_rw [Qq] at D
  exact ⟨A,D⟩
end
end ColdStartV13.V0903QuantitativeBorelRows
#assert_standard_axioms ColdStartV13.V0903QuantitativeBorelRows.actual
