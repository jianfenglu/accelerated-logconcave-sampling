import Mathlib.Probability.Kernel.Disintegration.Unique
import ColdStartV13.VisitTerminalActualScalarFlux
import ColdStartV13.VisitTerminalNativeRows
namespace ColdStartV13.VisitTerminalCalibratedDirect
open Real MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFreeAxes
open ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical ColdStartV13.VisitTerminalProjectedLaw
open ColdStartV13.VisitTerminalNativeRows ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalCappedBracket
open private weight_integrable from ColdStartV13.VisitPrecisionAverage
noncomputable section
set_option maxHeartbeats 900000
variable {A S E:Type*} [MeasurableSpace A] [mS:MeasurableSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "γ" => stdGaussian E
def impulsePair (μ:Measure A)(T:A→S)(U F:A→E):=|∫z,inner ℝ (μ[U|mS.comap T] z) (μ[F|mS.comap T] z) ∂μ|
omit [MeasurableSpace E] [BorelSpace E] in
theorem paired (μ:Measure A)[IsProbabilityMeasure μ](T:A→S)(hT:Measurable T)(U F:A→E)(iU:MemLp U 2 μ)(iF:MemLp F 2 μ):
    impulsePair μ T U F≤cost μ T U+cost μ T F:=by
  let u:=μ[U|mS.comap T]
  let f:=μ[F|mS.comap T]
  have hU:MemLp u 2 μ:=OUProjection.memLp_condExp hT.comap_le iU
  have hF:MemLp f 2 μ:=OUProjection.memLp_condExp hT.comap_le iF
  have h₁:=hU.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have h₂:=hF.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hi:Integrable (fun z=>‖u z‖^2+‖f z‖^2) μ:=h₁.add h₂
  have hinner(z:A):|inner ℝ (u z) (f z)|≤‖u z‖^2+‖f z‖^2:=(abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u z‖-‖f z‖),sq_nonneg ‖u z‖,sq_nonneg ‖f z‖])
  have mg:AEStronglyMeasurable (fun z=>inner ℝ (u z) (f z)) μ:=hU.aestronglyMeasurable.inner hF.aestronglyMeasurable
  have hg:Integrable (fun z=>inner ℝ (u z) (f z)) μ:=hi.mono' mg (ae_of_all _ hinner)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hg.abs hi (ae_of_all _ hinner)).trans_eq (integral_add h₁ h₂))

def lo {m:ℕ}(Y:A→S)(T:A→Fin m→E)(X:A→E)(η:Fin m→ℝ)(i:Fin m)(h p:ℝ)(z:(A×E)×E):=
  let B:=inflate (rows (T z.1.1)) (sp m) (gs m) (X z.1.1) z.1.2
  ((Y z.1.1,B (ncol η i)),obs B (ldir η) (act η) h p ((rho η)⁻¹^2) z.2)
def hi {m:ℕ}(Y:A→S)(T:A→Fin m→E)(X:A→E)(η:Fin m→ℝ)(v:ℝ)(z:A×E):=
  let σ:=spareGain (spareCompletion η) (Fin.last m) (gain v)
  ((Y z.1,T z.1),σ • X z.1+√(1-σ^2) • z.2)
def rate {m:ℕ}(μ:Measure A)(Y:A→S)(T:A→Fin m→E)(X U F:A→E)(η:Fin m→ℝ)(i:Fin m)(h p:ℝ):=
  impulsePair ((μ.prod γ).prod γ) (lo Y T X η i h p) (fun z=>U z.1.1) (fun z=>F z.1.1)
def energy {m:ℕ}(μ:Measure A)(Y:A→S)(T:A→Fin m→E)(X U F:A→E)(η:Fin m→ℝ)(v:ℝ):=
  cost (μ.prod γ) (hi Y T X η v) (fun z=>U z.1)+cost (μ.prod γ) (hi Y T X η v) (fun z=>F z.1)

theorem measurable_lo {m:ℕ}(Y:A→S)(mY:Measurable Y)(T:A→Fin m→E)(mT:Measurable T)(X:A→E)(mX:Measurable X)
    (η:Fin m→ℝ)(i:Fin m)(h:ℝ):Measurable (fun z:ℝ×((A×E)×E)=>lo Y T X η i h z.1 z.2):=by
  simp only [lo,obs,inflate_apply,evaluate,gain]
  fun_prop

theorem measurable_hi {m:ℕ}(Y:A→S)(mY:Measurable Y)(T:A→Fin m→E)(mT:Measurable T)(X:A→E)(mX:Measurable X)
    (η:Fin m→ℝ):Measurable (fun z:ℝ×(A×E)=>hi Y T X η z.1 z.2):=by
  simp only [hi,spareGain,gain]
  fun_prop

theorem one_row {m:ℕ}(μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (T:A→Fin m→E)(mT:Measurable T)(X U F:A→E)(mX:Measurable X)(mU:Measurable U)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iF:MemLp F 2 μ)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h p:ℝ}(hh:0≤h)(h₁:h≤1/10)(hp:10≤p)(hW:h*(p+2)≤3/2):
    rate μ Y T X U F η i h p≤energy μ Y T X U F η (p+2):=by
  let ν:=(μ.prod γ).prod γ
  let Q:=lo Y T X η i h p
  have mQ:Measurable Q:=(measurable_lo Y mY T mT X mX η i h).comp (measurable_const.prodMk measurable_id)
  have hu:MemLp (fun z:(A×E)×E=>U z.1.1) 2 ν:=(iU.comp_fst γ).comp_fst γ
  have hf:MemLp (fun z:(A×E)×E=>F z.1.1) 2 ν:=(iF.comp_fst γ).comp_fst γ
  exact (paired ν Q mQ _ _ hu hf).trans (add_le_add
    (VisitTerminalNativeRows.actual μ Y mY η i hη T mT X mX U mU iU hh h₁ hp hW)
    (VisitTerminalNativeRows.actual μ Y mY η i hη T mT X mX F mF iF hh h₁ hp hW))

/-- Live precision strip. Applies to the literal cost functions above with only
the manuscript's actual upper crude tail and ordinary scalar measurability.
The p+2 truncation is only on the upper majorant; retained live upper windows
and their endpoint contribution are fully paid. -/
theorem shifted (Q G:ℝ→ℝ)(mQ:Measurable Q)(mG:Measurable G)(nQ:∀p,0≤Q p)(nG:∀p,0≤G p)
    {h L S:ℝ}(hL:1≤L)(hS:0≤S)(hh:0<h)(h₁:h≤1/10)
    (hG:∀p∈Icc 10 (endPoint L+2),G p≤(2:ℝ)^(20*L)*S)
    (hshift:∀p,10≤p→h*(p+2)≤3/2→Q p≤G (p+2)):
    average L (cut h Q) ≤exp 2*(average L G + (2:ℝ)^(-4*L)*S):=by
  let P:=endPoint L
  let B:=(2:ℝ)^(20*L)*S
  let G':=(Icc (10:ℝ) (P+2)).indicator G
  let Q':=(Icc (10:ℝ) P).indicator (cut h Q)
  have hP:10≤P:=by dsimp [P,endPoint];linarith
  have hB:0≤B:=by dsimp [B];positivity
  have g(x:ℝ):0≤G' x:=by dsimp [G'];exact indicator_nonneg (fun z _=>nG z) _
  have bg(x:ℝ):G' x≤B:=by by_cases hx:x∈Icc 10 (P+2);simpa [G',hx] using hG x hx;simp [G',hx,hB]
  have mq':Measurable Q':=(cut_meas h mQ).indicator measurableSet_Icc
  have mg':Measurable G':=mG.indicator measurableSet_Icc
  have eq(p:ℝ)(hp:p∈Icc 10 P):Q' p=cut h Q p:=indicator_of_mem hp _
  have cmp(p:ℝ):Q' p≤G' (p+2):=by
    by_cases H:p∈Icc 10 P
    · rw [eq p H];unfold cut
      split
      · rename_i hl
        have hc:h*p≤1:=by simpa only [mul_comm] using (le_div_iff₀ hh).1 hl
        have hV:h*(p+2)≤3/2:=by nlinarith only [hc,h₁]
        have hz:p+2∈Icc 10 (P+2):=⟨by linarith [H.1],by linarith [H.2]⟩
        simpa [G',hz] using hshift p H.1 hV
      · exact g _
    · simpa [Q',H] using g (p+2)
  have q(x:ℝ):0≤Q' x:=by
    by_cases H:x∈Icc 10 P
    · rw [eq x H];unfold cut;split <;>simp_all
    · simp [Q',H]
  have bq(x:ℝ):Q' x≤B:=(cmp x).trans (bg _)
  have htrans:=precision_translate_bound G' mg' hL (by norm_num : (0:ℝ)≤2) g bg
  have hTail:=VisitMixedBracketTail.shifted_loss hL hS (le_refl B)
  have hm:average L Q'≤average L (fun p=>G' (p+2)):=by
    apply div_le_div_of_nonneg_right _ (normalization_pos hL).le
    apply intervalIntegral.integral_mono_on hP (weight_integrable Q' mq' hP q bq)
      (weight_integrable _ (mg'.comp (measurable_id.add_const 2)) hP (fun x=>g _) (fun x=>bg _))
    exact fun x _=>mul_le_mul_of_nonneg_left (cmp x) (exp_pos _).le
  have h₀:average L Q'=average L (cut h Q):=by
    unfold VisitPrecisionAverage.average;congr 1;apply intervalIntegral.integral_congr
    rw [uIcc_of_le hP];exact fun p hp=>congrArg (exp (-p)*·) (eq p hp)
  have hG':average L G'=average L G:=by
    unfold VisitPrecisionAverage.average;congr 1;apply intervalIntegral.integral_congr
    rw [uIcc_of_le hP]
    intro p hp
    have hz:p∈Icc 10 (P+2):=⟨hp.1,by linarith [hp.2]⟩
    exact congrArg (exp (-p)*·) (indicator_of_mem hz G)
  rw [←h₀];refine (hm.trans htrans).trans ?_
  rw [hG'];nlinarith only [mul_le_mul_of_nonneg_left hTail (exp_pos 2).le]

/-- Native calibrated direct term, one noisy row. These are precisely its original
raw marks and actual upper spare, not an arithmetical hypothesis on the lower rate. -/
theorem native {m:ℕ}(μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (T:A→Fin m→E)(mT:Measurable T)(X U F:A→E)(mX:Measurable X)(mU:Measurable U)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iF:MemLp F 2 μ)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h L S₀:ℝ}(hL:1≤L)(hS:0≤S₀)(hh:0<h)(h₁:h≤1/10):
    let Q:=rate μ Y T X U F η i h
    let K:=energy μ Y T X U F η
    Measurable Q→Measurable K→
    (∀v∈Icc (10:ℝ) (endPoint L+2),K v≤(2:ℝ)^(20*L)*S₀)→
    average L (cut h Q)≤exp 2*(average L K+(2:ℝ)^(-4*L)*S₀):=by
  intro Q K mQ mK hb
  have nK(v:ℝ):0≤K v:=add_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (integral_nonneg (fun _=>sq_nonneg _))
  apply shifted Q K mQ mK (fun _=>abs_nonneg _) nK hL hS hh h₁ hb
  exact fun _ hp hw=>one_row μ Y mY T mT X U F mX mU mF iU iF η i hη hh.le h₁ hp hw
end
end ColdStartV13.VisitTerminalCalibratedDirect
#print axioms ColdStartV13.VisitTerminalCalibratedDirect.native

namespace ColdStartV13.VisitTerminalPricedMeasurable
open Real MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped ProbabilityTheory
open ColdStartV13.VisitTerminalProjectedLaw ColdStartV13.VisitTerminalCalibratedDirect
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalCappedBracket
noncomputable section
set_option maxHeartbeats 900000
variable {P A S E:Type*} [MeasurableSpace P] [MeasurableSpace A] [mS:MeasurableSpace S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A jointly measurable representative of each original conditional projection.
No joint-in-precision choice, pathwise null-set intersection, or measurability of
the pointwise conditional operator is assumed. -/
theorem jointly [CountableOrCountablyGenerated P S] (μ:Measure A)[IsProbabilityMeasure μ]
    (T:P×A→S)(mT:Measurable T)(F:A→E)(mF:Measurable F)(iF:Integrable F μ):
    ∃ H:P×S→E,Measurable H ∧ ∀p,μ[F|mS.comap (fun a=>T (p,a))]=ᵐ[μ] (fun a=>H (p,T (p,a))):=by
  let src:Kernel P (P×A):=Kernel.id ×ₖ Kernel.const P μ
  let g:=fun z:P×A=>(T z,F z.2)
  have mg:Measurable g:=mT.prodMk (mF.comp measurable_snd)
  let κ:Kernel P (S×E):=src.map g
  have he(p:P):κ p=μ.map (fun a=>(T (p,a),F a)):=by
    have hs:src p=μ.map (Prod.mk p):=by
      ext1 s ms
      change (Kernel.id ×ₖ Kernel.const P μ) p s = _
      rw [Kernel.id_prod_apply' _ _ ms,Kernel.const_apply,Measure.map_apply measurable_prodMk_left ms]
    change (src.map g) p = _
    rw [Kernel.map_apply _ mg,hs,Measure.map_map mg measurable_prodMk_left]; rfl
  let H:=fun z:P×S=>∫v,v ∂Kernel.condKernel κ z
  have mH:StronglyMeasurable H:=stronglyMeasurable_id.integral_kernel
  refine ⟨H,mH.measurable,fun p=>?_⟩
  have mp:Measurable (fun a=>T (p,a)):=mT.comp measurable_prodMk_left
  have hm:Kernel.fst κ p=μ.map (fun a=>T (p,a)):=by
    rw [Kernel.fst_apply,he]
    exact Measure.fst_map_prodMk mp mF
  have hK:=Kernel.condKernel_apply_eq_condKernel κ p
  rw [hm] at hK
  have hk:=ae_of_ae_map mp.aemeasurable hK
  have Kcon(u v:Measure (S×E))[IsFiniteMeasure u][IsFiniteMeasure v](h:u=v):u.condKernel=v.condKernel:=by subst v;rfl
  have ec:(κ p).condKernel=condDistrib F (fun a=>T (p,a)) μ:=by rw [condDistrib];exact Kcon _ _ (he p)
  filter_upwards [condExp_ae_eq_integral_condDistrib' mp iF,hk] with a ha hb
  rw [ha,←ec];change _=∫y,y ∂Kernel.condKernel κ (p,T (p,a))
  rw [hb]

theorem pair [CountableOrCountablyGenerated P S] (μ:Measure A)[IsProbabilityMeasure μ]
    (T:P×A→S)(mT:Measurable T)(U F:A→E)(mU:Measurable U)(mF:Measurable F)(iU:Integrable U μ)(iF:Integrable F μ):
    Measurable (fun p=>impulsePair μ (fun a=>T (p,a)) U F):=by
  obtain ⟨u,mu,hu⟩:=jointly μ T mT U mU iU
  obtain ⟨f,mf,hf⟩:=jointly μ T mT F mF iF
  let g:=fun z:P×A=>inner ℝ (u (z.1,T z)) (f (z.1,T z))
  have mg:Measurable g:=(show Continuous (fun z:E×E=>inner ℝ z.1 z.2) from continuous_fst.inner continuous_snd).measurable.comp
    ((mu.comp (measurable_fst.prodMk mT)).prodMk (mf.comp (measurable_fst.prodMk mT)))
  have e(p:P):impulsePair μ (fun a=>T (p,a)) U F=|∫a,g (p,a) ∂μ|:=by
    unfold impulsePair;congr 1;apply integral_congr_ae
    filter_upwards [hu p,hf p] with a ha hb
    dsimp only [g];rw [ha,hb]
  simp only [e]
  exact continuous_abs.measurable.comp (mg.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

theorem squared [CountableOrCountablyGenerated P S] (μ:Measure A)[IsProbabilityMeasure μ]
    (T:P×A→S)(mT:Measurable T)(F:A→E)(mF:Measurable F)(iF:Integrable F μ):
    Measurable (fun p=>cost μ (fun a=>T (p,a)) F):=by
  obtain ⟨f,mf,hf⟩:=jointly μ T mT F mF iF
  let g:=fun z:P×A=>‖f (z.1,T z)‖^2
  have mg:Measurable g:=(mf.comp (measurable_fst.prodMk mT)).norm.pow_const 2
  have e(p:P):cost μ (fun a=>T (p,a)) F=∫a,g (p,a) ∂μ:=by
    unfold cost;apply integral_congr_ae;exact (hf p).mono (fun _ ha=>congrArg (fun v:E=>‖v‖^2) ha)
  simp only [e]
  exact mg.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem contraction (μ:Measure A)[IsProbabilityMeasure μ](T:A→S)(mT:Measurable T)(F:A→E)(iF:MemLp F 2 μ):
    cost μ T F≤∫a,‖F a‖^2 ∂μ:=by
  have H:=OUProjection.integral_sq_norm_sub_condExp mT.comap_le iF
  unfold cost
  exact sub_nonneg.mp (H ▸ integral_nonneg (fun _=>sq_nonneg _))

local notation "γ" => stdGaussian E
/-- Actual direct term, with all precision measurability and all p+2 tail bounds
discharged from the original second moments. -/
theorem native [MeasurableSpace.CountablyGenerated S] {m:ℕ}(μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (T:A→Fin m→E)(mT:Measurable T)(X U F:A→E)(mX:Measurable X)(mU:Measurable U)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iF:MemLp F 2 μ)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h L S₀:ℝ}(hL:1≤L)(hS:0≤S₀)(hh:0<h)(h₁:h≤1/10)
    (hR:(∫a,‖U a‖^2 ∂μ)+(∫a,‖F a‖^2 ∂μ)≤(2:ℝ)^(20*L)*S₀):
    VisitPrecisionAverage.average L (cut h (rate μ Y T X U F η i h))≤exp 2*(VisitPrecisionAverage.average L (energy μ Y T X U F η)+(2:ℝ)^(-4*L)*S₀):=by
  let μ':=μ.prod γ
  let u:=fun z:A×E=>U z.1
  let f:=fun z:A×E=>F z.1
  have m₁:=measurable_lo Y mY T mT X mX η i h
  have m₂:=measurable_hi Y mY T mT X mX η
  have mu:Measurable u:=mU.comp measurable_fst
  have mf:Measurable f:=mF.comp measurable_fst
  have hu:MemLp u 2 μ':=iU.comp_fst γ
  have hf:MemLp f 2 μ':=iF.comp_fst γ
  apply VisitTerminalCalibratedDirect.native μ Y mY T mT X U F mX mU mF iU iF η i hη hL hS hh h₁
  · exact pair (μ'.prod γ) _ m₁ _ _ (mu.comp measurable_fst) (mf.comp measurable_fst)
        ((hu.comp_fst γ).integrable (by norm_num)) ((hf.comp_fst γ).integrable (by norm_num))
  · exact (squared μ' _ m₂ u mu (hu.integrable (by norm_num))).add (squared μ' _ m₂ f mf (hf.integrable (by norm_num)))
  · intro v _
    have mV:Measurable (hi Y T X η v):=m₂.comp measurable_prodMk_left
    apply (add_le_add (contraction μ' _ mV u hu) (contraction μ' _ mV f hf)).trans
    have int(G:A→E):(∫z:A×E,‖G z.1‖^2 ∂μ.prod γ)=∫a,‖G a‖^2 ∂μ :=
      (integral_fun_fst (μ := μ) (ν := γ) (fun a => ‖G a‖^2)).trans (by simp)
    change (∫z:A×E,‖U z.1‖^2 ∂μ.prod γ)+(∫z:A×E,‖F z.1‖^2 ∂μ.prod γ)≤_
    rw [int,int];exact hR
end
end ColdStartV13.VisitTerminalPricedMeasurable
#print axioms ColdStartV13.VisitTerminalPricedMeasurable.native
