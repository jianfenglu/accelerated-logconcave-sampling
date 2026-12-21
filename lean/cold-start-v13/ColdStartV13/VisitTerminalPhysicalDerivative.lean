import ColdStartV13.VisitTerminalBayesAudit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import ColdStartV13.VisitTerminalProjectionStrict
namespace ColdStartV13.VisitTerminalProjectedContinuity
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalRankLift ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitTerminalWeakMarks
noncomputable section
set_option maxHeartbeats 750000
abbrev S (d:ℕ) := Space d×(Space d×Space d)
def incl (d:ℕ) : Space d→L[ℝ]S d :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)
theorem bounded {d:ℕ} (φ:S d→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ) :
    ∃K:ℝ,∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K := by
  obtain ⟨A,hA⟩:=hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨B,hB⟩:=(hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by norm_num))
  exact ⟨max A B,fun x=>⟨(hA x).trans (le_max_left ..),(hB x).trans (le_max_right ..)⟩⟩
/-- For *all* compactly supported C² tests on all three observed rows, the actual h
derivative is given by the projected impulse mark, not just the raw read velocity. -/
theorem weak {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hm:HasMoment μ)
    (f:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) f) (hf:ContDiff ℝ 2 f) (hpos:∀z,0<f z)
    (h4:fourth μ f≠⊤) (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128)
    {p h:ℝ} (hh:0≤h) (hh₁:h≤1/10) (hp:10≤p) (hW:h*(p+2)≤3/2)
    (φ:S d→ℝ) (hφ:ContDiff ℝ 2 φ) (hc:HasCompactSupport φ) :
    let law:=tapeLaw μ
    let l:=ldir η
    let e:=act η
    let χ:=(rho η)⁻¹^2
    let T:=fun s=>read (S:=Space d) (E:=Space d) (ncol η i) (path l e χ p s)
    let B:=EuclideanSpace.basisFun (Fin d) ℝ
    HasDerivAt (fun t=>∫x,φ (T t x) ∂law)
      (∑j,∫x, fderiv ℝ φ (T h x) (incl d (B j))*
        law[fun z=>gain p*source (oldDen f) z (B j) (e-l) | (inferInstance:MeasurableSpace (S d)).comap (T h)] x ∂law) h := by
  intro law l e χ T B
  let V:=line (S:=Space d) (E:=Space d) (speed l e χ p h)
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have hN:=VisitTerminalJointFactor.usable hχ hχ' hh hh₁ hp hW
  have hφ₁:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
  obtain ⟨K,hK⟩:=bounded φ hφ₁ hc
  have ht:=VisitTerminalTrueContinuity.weak law (moment μ hm) l e (ncol η i) hN φ hφ₁ K hK
  let F:=fun (j:Fin d) (s:S d)=>fderiv ℝ φ s (incl d (B j))
  have hF (j:Fin d):ContDiff ℝ 1 (F j):=(hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hB (j:Fin d):∃K',∀x,‖F j x‖≤K' ∧ ‖fderiv ℝ (F j) x‖≤K':=
    bounded _ (hF j) (hc.fderiv_apply ℝ _)
  have hI (j:Fin d):Integrable (fun x=>F j (T h x)*inner ℝ (B j) (V x)) law := by
    obtain ⟨K',hK'⟩:=hB j
    have hlinear:Integrable (fun x=>inner ℝ (B j) (V x)) law :=
      ((innerSL ℝ (B j)).comp V).integrable_comp (first (moment μ hm))
    exact hlinear.bdd_mul ((hF j).continuous.comp (T h).continuous).aestronglyMeasurable
      (ae_of_all _ (fun x=>(hK' _).1))
  apply ht.congr_deriv
  change (∫x,(fderiv ℝ φ (T h x)).comp (incl d) (V x) ∂law)=_
  calc
    _ = ∫x,∑j,F j (T h x)*inner ℝ (B j) (V x) ∂law := by
      apply integral_congr_ae (ae_of_all _ (fun x=>?_))
      conv_lhs => rw [← B.sum_repr (V x)]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,OrthonormalBasis.repr_apply_apply,smul_eq_mul,mul_comm]
      rfl
    _ = ∑j,∫x,F j (T h x)*inner ℝ (B j) (V x) ∂law := integral_finsetSum _ (fun j _=>hI j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨K',hK'⟩:=hB j
      exact (VisitTerminalWeakMarks.actual μ hm f hμ hf hpos h4 η i hη hh hh₁ hp hW (B j) (fun _=>0)
        (integrable_zero _ _ _) (F j) (hF j) K' hK').2.2
end
end ColdStartV13.VisitTerminalProjectedContinuity
#print axioms ColdStartV13.VisitTerminalProjectedContinuity.weak
namespace ColdStartV13.VisitTerminalPairIntegration
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The derivative of the unnormalized likelihood evaluated at the *same* fresh row.
In particular there are no inverse observation densities in this bound. -/
theorem fresh (R:E×E) (G:E) {b χ p h:ℝ} (hv:0<var b χ p h) :
    let v:=var b χ p h
    let o:=VisitTerminalMarkedBayes.center b h R+Real.sqrt v • G
    score b χ p h R o=
      inner ℝ G (b • R.2)/Real.sqrt v+‖G‖^2*dvar b χ h/(2*v) := by
  intro v o
  have he:residual b h R o= - (Real.sqrt v • G) := by dsimp [VisitTerminalRowLikelihood.residual,o,VisitTerminalMarkedBayes.center];abel
  have h2 : Real.sqrt v^2=v := Real.sq_sqrt hv.le
  have hnon : Real.sqrt v≠0 := (Real.sqrt_pos.2 hv).ne'
  unfold score
  rw [he,inner_neg_left,neg_neg,real_inner_smul_left,norm_neg,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt v*inner ℝ G (b • R.2)/v + (Real.sqrt v*‖G‖)^2*dvar b χ h/(2*v^2)=_
  rw [mul_pow,h2]
  have hlin: Real.sqrt v*inner ℝ G (b • R.2)/v=inner ℝ G (b • R.2)/Real.sqrt v := by
    apply (div_eq_div_iff hv.ne' hnon).2
    calc _ = (Real.sqrt v)^2*inner ℝ G (b • R.2) := by ring
         _ = _ := by rw [h2];ring
  rw [hlin];field_simp [hv.ne']

/-- Integrate the verified pointwise pairing derivatives by Fubini over h, requiring
only integrability on the *product*, not one dominating function of observations. -/
theorem integrated (m:Measure A) [SFinite m] (P D:ℝ→A→ℝ) {a b:ℝ}
    (hA:Integrable (P a) m) (hB:Integrable (P b) m)
    (hD:Integrable (Function.uncurry D) ((volume.restrict (uIoc a b)).prod m))
    (hd:∀ᵐ x ∂m,∀t∈uIcc a b,HasDerivAt (fun s=>P s x) (D t x) t) :
    (∫x,P b x ∂m)-(∫x,P a x ∂m)=∫t in a..b,∫x,D t x ∂m := by
  rw [intervalIntegral_integral_swap hD,←integral_sub hB hA]
  apply integral_congr_ae
  filter_upwards [hd,hD.prod_left_ae] with x hx hIx
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hx (intervalIntegrable_iff.mpr hIx)).symm
/-- Uniform joint-L¹ bound for the two conditional configurations that arise after expanding
the derivative of the normalized weighted score pairing. Numerical exponents avoid requiring
four or more moments of the score of the varying row. -/
theorem moment (μ:Measure A) (M:MeasurableSpace A) (U Z Q:A→ℝ) :
    let P:=fun F:A→ℝ=>μ[F | M]
    let A4:=eLpNorm U 4 μ
    let B4:=eLpNorm Z 4 μ
    let C2:=eLpNorm Q 2 μ
    eLpNorm (fun a=>P (fun x=>U x*Q x) a*P Z a) 1 μ≤A4*C2*B4 ∧
    eLpNorm (fun a=>(P U a*P Z a)*P Q a) 1 μ≤(A4*B4)*C2 := by
  intro P A4 B4 C2
  let q:ℝ≥0∞:=4/3
  have hq0:(4/3:ℝ≥0∞)≠0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩
  have hqinv:(4/3:ℝ≥0∞)⁻¹≠⊤:=ENNReal.inv_ne_top.mpr hq0
  let : ENNReal.HolderTriple 4 2 q := ⟨by dsimp [q];apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;rw [ENNReal.toReal_add (by finiteness) (by finiteness)];norm_num⟩
  let : ENNReal.HolderTriple q 4 1 := ⟨by dsimp [q];apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;rw [ENNReal.toReal_add (by finiteness) (by finiteness)];norm_num⟩
  let : ENNReal.HolderTriple 4 4 2 := ⟨by apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;rw [ENNReal.toReal_add (by finiteness) (by finiteness)];norm_num⟩
  let : ENNReal.HolderTriple 2 2 1 := ⟨by apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;rw [ENNReal.toReal_add (by finiteness) (by finiteness)];norm_num⟩
  have hq:1≤q:=by dsimp [q];apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp;norm_num
  have H (X Y:A→ℝ) (s t u:ℝ≥0∞) [ENNReal.HolderTriple s t u] (hu:0<u) :
      eLpNorm (fun x=>X x*Y x) u μ≤eLpNorm X s μ*eLpNorm Y t μ:=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ:=X) (f:=Y) hu
  constructor
  · exact (H _ _ q 4 1 (by norm_num)).trans (mul_le_mul'
      ((eLpNorm_condExp_le_eLpNorm (fun x=>U x*Q x) hq).trans (H U Q 4 2 q (by positivity)))
      (eLpNorm_condExp_le_eLpNorm Z (by norm_num : (1:ℝ≥0∞)≤4)))
  · exact (H _ _ 2 2 1 (by norm_num)).trans (mul_le_mul'
      ((H _ _ 4 4 2 (by norm_num)).trans (mul_le_mul' (eLpNorm_condExp_le_eLpNorm U (by norm_num))
        (eLpNorm_condExp_le_eLpNorm Z (by norm_num))))
      (eLpNorm_condExp_le_eLpNorm Q (by norm_num)))
end
end ColdStartV13.VisitTerminalPairIntegration
#print axioms ColdStartV13.VisitTerminalPairIntegration.fresh
#print axioms ColdStartV13.VisitTerminalPairIntegration.integrated
#print axioms ColdStartV13.VisitTerminalPairIntegration.moment
namespace ColdStartV13.VisitTerminalSideBayes
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped ProbabilityTheory MeasureTheory
noncomputable section
variable {Θ A L E:Type*} [mΘ:MeasurableSpace Θ] [mA:MeasurableSpace A] [mL:MeasurableSpace L]
set_option maxHeartbeats 800000
/-- Assemble fibrewise posterior means into the true conditional expectation jointly in
side and observation. The sole integrability assumption concerns the *raw* mark. -/
theorem assemble (π₀:Measure Θ) [IsProbabilityMeasure π₀] (κ:Kernel Θ A) [IsMarkovKernel κ]
    (F:Θ×A→ℝ) (HF:Integrable F (π₀ ⊗ₘ κ))
    (O:Θ×A→L) (hO:Measurable O) (P:Θ×L→ℝ) (hP:Measurable P)
    (hp:∀ᵐ θ ∂π₀,(κ θ)[fun a=>F (θ,a) | mL.comap (fun a=>O (θ,a))] =ᵐ[κ θ] fun a=>P (θ,O (θ,a))) :
    let law:=π₀ ⊗ₘ κ
    let T:=fun z:Θ×A=>(z.1,O z)
    law[F | (inferInstance:MeasurableSpace (Θ×L)).comap T] =ᵐ[law] fun z=>P (T z) := by
  intro law T
  have ht:Measurable T:=measurable_fst.prodMk hO
  let V:=fun z:Θ×A=>P (T z)
  have hV:Measurable V:=hP.comp ht
  have hF:=((Measure.integrable_compProd_iff HF.aestronglyMeasurable).1 HF)
  have hVInt:Integrable V law := by
    apply (Measure.integrable_compProd_iff hV.aestronglyMeasurable).2
    refine ⟨hp.mono (fun θ h=>integrable_condExp.congr h),?_⟩
    apply hF.2.mono' (hV.stronglyMeasurable.norm.integral_kernel_prod_right'.aestronglyMeasurable)
    filter_upwards [hp] with θ h
    rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
    exact (integral_congr_ae (h.fun_comp norm)).symm.le.trans (integral_norm_condExp_le _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ht.comap_le HF (fun _ _ _=>hVInt.integrableOn) ?_
    ((hP.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable)
  intro s hs _
  obtain ⟨s₀,hs₀,rfl⟩:=hs
  have hG:=ht hs₀
  rw [←integral_indicator hG,←integral_indicator hG,Measure.integral_compProd (hVInt.indicator hG),
    Measure.integral_compProd (HF.indicator hG)]
  apply integral_congr_ae
  filter_upwards [hp,hF.1] with θ H hI
  let Tθ:=fun a:A=>(θ,O (θ,a))
  let G:=Tθ ⁻¹' s₀
  have hθ:Measurable (fun a:A=>O (θ,a)):=hO.comp (measurable_const.prodMk measurable_id)
  have hG':MeasurableSet[mL.comap (fun a=>O (θ,a))] G:=
    ((measurable_const.prodMk (Measurable.of_comap_le le_rfl)) hs₀)
  have hGm:=hθ.comap_le _ hG'
  change (∫a,G.indicator (fun a=>P (Tθ a)) a ∂κ θ)=∫a,G.indicator (fun a=>F (θ,a)) a ∂κ θ
  rw [integral_indicator hGm,integral_indicator hGm]
  exact (setIntegral_congr_ae hGm (H.mono fun a ha _=>ha.symm)).trans
    (setIntegral_condExp hθ.comap_le hI hG')
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
theorem measurable_post (κ:Kernel Θ A) [IsMarkovKernel κ] (R:A→E×E) (hR:Measurable R)
    (F:A→ℝ) (hF:Measurable F) (b χ p:ℝ):
    Measurable (fun x:(Θ×ℝ)×E=>post (κ x.1.1) R b χ p x.1.2 x.2 F) := by
  let K : Kernel ((Θ×ℝ)×E) A:=κ.comap (fun x:(Θ×ℝ)×E=>x.1.1) (by fun_prop)
  have H (G:A→ℝ)(hG:Measurable G):
      Measurable (fun x:(Θ×ℝ)×E=>num (κ x.1.1) R b χ p x.1.2 x.2 G) := by
    let u:=fun z:((Θ×ℝ)×E)×A=>w b χ p z.1.1.2 (R z.2) z.1.2*G z.2
    have hu:Measurable u:=by dsimp [u,w,var,VisitTerminalRowLikelihood.residual];fun_prop
    have hi:=hu.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
    exact hi.measurable
  exact (H F hF).div (H _ measurable_const)

/-- Fixed physical side, arbitrary correlated latent array; the mark need not be a
function of W or D. The side law and its fixed latent fibres do not change with h. -/
theorem native (π₀:Measure Θ) [IsProbabilityMeasure π₀] (κ:Kernel Θ A) [IsMarkovKernel κ]
    (R:A→E×E) (hR:Measurable R) (F:A→ℝ) (hF:Measurable F)
    {b χ p h:ℝ} (hv:0<var b χ p h) :
    let K:=κ ×ₖ Kernel.const Θ (stdGaussian E)
    let law:=π₀ ⊗ₘ K
    let O:=fun z:Θ×(A×E)=>VisitTerminalMarkedBayes.center b h (R z.2.1)+Real.sqrt (var b χ p h) • z.2.2
    let T:=fun z:Θ×(A×E)=>(z.1,O z)
    Integrable (fun z:Θ×(A×E)=>F z.2.1) law →
      law[fun z=>F z.2.1 | (inferInstance:MeasurableSpace (Θ×E)).comap T] =ᵐ[law]
        fun z=>post (κ z.1) R b χ p h (O z) F := by
  intro K law O T hI
  let P:=fun z:Θ×E=>post (κ z.1) R b χ p h z.2 F
  have hP:Measurable P:=(measurable_post κ R hR F hF b χ p).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  apply assemble π₀ K (fun z=>F z.2.1) hI O hO P hP
  have hFi:=(Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI
  filter_upwards [hFi.1] with θ hθ
  have hK:K θ=(κ θ).prod (stdGaussian E):=by dsimp only [K];rw [Kernel.prod_apply,Kernel.const_apply]
  rw [hK] at hθ ⊢
  have hi:Integrable F (κ θ):= (measurePreserving_fst.integrable_comp hF.aestronglyMeasurable).1 hθ
  exact reweight (κ θ) R hR hv F hF hi
end
end ColdStartV13.VisitTerminalSideBayes
#print axioms ColdStartV13.VisitTerminalSideBayes.assemble
#print axioms ColdStartV13.VisitTerminalSideBayes.measurable_post

#print axioms ColdStartV13.VisitTerminalSideBayes.native
namespace ColdStartV13.VisitTerminalFrozenSide
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalOriginalRead ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
noncomputable section
abbrev Z(m d:ℕ):=State d (m+1)×Space d
def pad(m d:ℕ):Z m d→L[ℝ]Raw m d:=ContinuousLinearMap.inl ℝ _ _
def slot {m d:ℕ} (a:C m):Z m d→L[ℝ]Space d:=((ContinuousLinearMap.apply ℝ _ a).comp (bank m d)).comp (pad m d)
def side {m d:ℕ} (n:C m):Z m d→L[ℝ](Space d×Space d):=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod (slot n)
def pair {m d:ℕ} (e l:C m):Z m d→L[ℝ](Space d×Space d):=(slot e).prod (slot (e-l))
theorem erase {m d:ℕ} (z:Z m d) (g:Space d) (u:C m): bank m d (z,g) u=slot u z := by
  change bank m d (z,g) u=bank m d (z,0) u
  simp only [bank,sum_apply,ContinuousLinearMap.comp_apply]
  change (∑i:Option (Fin (m+1)),inner ℝ (ax i) u • col i (z,g))=∑i:Option (Fin (m+1)),inner ℝ (ax i) u • col i (z,0)
  apply Finset.sum_congr rfl
  intro j _;cases j <;> rfl
/-- θ=(Y,N), (W,D), and the native signed marks all use the old physical tape and G₀,
while only the observation O_h uses G. The side is independent of h and p. -/
theorem readout {m d:ℕ} (e l n:C m) (χ p h:ℝ) (z:Z m d) (g:Space d) :
    let b:=gain p
    let v:=var b χ p h
    let side₀:=side n z
    let O:=VisitTerminalMarkedBayes.center b h (pair e l z)+Real.sqrt v • g
    read n (path l e χ p h) (pack m d (z,g))=(side₀.1,(side₀.2,O)) := by
  intro b v side₀ O
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · change bank m d (z,g) n+(0:ℝ) • g=slot n z
    rw [zero_smul,add_zero,erase]
  · have hv:Real.sqrt v=b*Real.sqrt (1/p-χ*h^2):=by
      dsimp [v,var]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show 0≤b from Real.sqrt_nonneg _)]
    change bank m d (z,g) (b • (e+h • (e-l)))+(b*Real.sqrt (1/p-χ*h^2)) • g=O
    rw [map_smul,map_add,map_smul,erase,erase]
    dsimp [O,VisitTerminalMarkedBayes.center,pair]
    rw [hv]
end
end ColdStartV13.VisitTerminalFrozenSide
#print axioms ColdStartV13.VisitTerminalFrozenSide.readout
namespace ColdStartV13.VisitTerminalRowMarkMoments
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalOriginalMarks ColdStartV13.VisitTerminalGaussianScore ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitTerminalNativeProjected ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.PolynomialMoment ColdStartV13.ExponentialSquareMoment
open scoped ENNReal
noncomputable section
variable {A Θ D:Type*} [MeasurableSpace A] [mΘ:MeasurableSpace Θ]
theorem four {V:Type*} [NormedAddCommGroup V] {μ:Measure A} {f:A→V} (hm:AEStronglyMeasurable f μ)
    (h4:Integrable (fun x=>‖f x‖^4) μ):MemLp f 4 μ := by
  apply (integrable_norm_rpow_iff hm (by norm_num : (4:ℝ≥0∞)≠0) (by norm_num)).1
  simpa only [show (4:ℝ≥0∞).toReal=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h4
theorem idFour {V:Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {μ:Measure V}
    [SecondCountableTopology V] (hm:HasMoment μ):MemLp (id:V→V) 4 μ := by
  apply four measurable_id.aestronglyMeasurable
  apply (integrable_one_add_norm_pow hm 4).mono' (measurable_id.norm.pow_const 4).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (id x)) 4)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simp) 4)
theorem gradient {m d:ℕ} (μ:Measure (Z m d)) (f:Z m d→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) :
    MemLp (absScore f) 4 μ := by
  have hD:Continuous (absScore f) := (hf.log (fun x=>(hp x).ne')).continuous_fderiv (by norm_num)
  exact four hD.aestronglyMeasurable ((lintegral_ofReal_ne_top_iff_integrable (hD.norm.pow 4).aestronglyMeasurable
    (ae_of_all μ (fun x=>pow_nonneg (norm_nonneg (absScore f x)) 4))).1 h4)
theorem rawFour {m d:ℕ} (μ:Measure (Z m d)) (hm:HasMoment μ) (f:Z m d→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (r:C m) (q:Space d) :
    MemLp (raw f r q) 4 μ := ((gradient μ f hf hp h4).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ ((bc m d).symm (dirB r q)).1)).add ((idFour hm).continuousLinearMap_comp (oldRead r q))
theorem posFour {m d:ℕ} (μ:Measure (Z m d)) [IsProbabilityMeasure μ] (hm:HasMoment μ) (f:Z m d→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (q:Space d) (J:Space d→ℝ)
    {K:NNReal} (hJ:LipschitzWith K J) : MemLp (pos f q J) 4 μ := by
  have hJ0:LipschitzWith K (fun x=>J x-J 0):=by intro x y;simpa only [edist_sub_right] using (hJ x y)
  have hT:MemLp (fun z:Z m d=>J z.1-J 0) 4 μ :=
    hJ0.comp_memLp (by simp) ((idFour hm).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ _ _))
  have hJ':MemLp (fun z:Z m d=>J z.1) 4 μ:=(hT.add (memLp_const (J 0))).ae_eq (ae_of_all _ (fun z=>by simp))
  exact ((gradient μ f hf hp h4).continuousLinearMap_comp
     (ContinuousLinearMap.apply ℝ ℝ ((bc m d).symm (q,0)).1)).add hJ'
theorem weighted {V X:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] [NormedAddCommGroup X] [NormedSpace ℝ X] [SecondCountableTopology X]
    (R:V→L[ℝ]X) {μ:Measure V} [IsProbabilityMeasure μ] (hm:HasMoment μ) {F:V→ℝ} (hF:MemLp F 2 μ) :
    Integrable (fun z=>(1+‖R z‖)^2*|F z|) μ := by
  have hR:MemLp (fun z:V=>(1+‖R z‖)^2) 2 μ := by
    apply memLp_two_of_growth hm (R.continuous.norm.const_add 1 |>.pow 2).aestronglyMeasurable (C:=(1+‖R‖)^2) 2
    refine ae_of_all _ (fun z=>?_);change ‖(1+‖R z‖)^2‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [R.le_opNorm z,norm_nonneg R,norm_nonneg z]
  exact (hR.mul (by simpa only [Real.norm_eq_abs] using hF.norm : MemLp (fun x=>|F x|) 2 μ)).integrable (le_refl 1)
theorem fibres [Nonempty A] [StandardBorelSpace A] (μ:Measure A) [IsProbabilityMeasure μ] (S:A→Θ) (hS:Measurable S)
    (f:A→ℝ) (hf:Measurable f) (hI:Integrable f μ) :
    ∀ᵐ θ ∂μ.map S,Integrable f (condDistrib id S μ θ) := by
  let J:=fun z:Θ×A=>f z.2
  have hJm:Measurable J:=hf.comp measurable_snd
  have hmap:Integrable J (μ.map (fun a=>(S a,id a))) :=
    (integrable_map_measure hJm.aestronglyMeasurable (hS.prodMk measurable_id).aemeasurable).2 hI
  exact ((hJm.aestronglyMeasurable.ae_integrable_condDistrib_map_iff hS.aemeasurable measurable_id.aemeasurable).2 hmap).1
end
end ColdStartV13.VisitTerminalRowMarkMoments
#print axioms ColdStartV13.VisitTerminalRowMarkMoments.rawFour
#print axioms ColdStartV13.VisitTerminalRowMarkMoments.posFour
#print axioms ColdStartV13.VisitTerminalRowMarkMoments.weighted
namespace ColdStartV13.VisitTerminalTrueSidePosterior
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped ProbabilityTheory MeasureTheory
noncomputable section
variable {A B Θ E:Type*} [mA:MeasurableSpace A] [mB:MeasurableSpace B] [mΘ:MeasurableSpace Θ]
set_option maxHeartbeats 600000
theorem back (μ:Measure A) [IsProbabilityMeasure μ] (ν:Measure B) [IsProbabilityMeasure ν]
    (f:A→B) (h:MeasurePreserving f μ ν) (T:B→Θ) (hT:Measurable T) (F:B→ℝ) (hF:Measurable F) (hI:Integrable F ν) :
    μ[F ∘ f | mΘ.comap (T ∘ f)]=ᵐ[μ] fun a=>ν[F | mΘ.comap T] (f a) := by
  have h0:=condExp_ae_eq_integral_condDistrib' (hT.comp h.measurable) (h.integrable_comp_of_integrable hI)
  have h1:=h.quasiMeasurePreserving.ae_eq_comp (condExp_ae_eq_integral_condDistrib' hT hI)
  have hk:=condDistrib_map (ν:=μ) (f:=f) (X:=T) (Y:=F) hT.aemeasurable hF.aemeasurable h.measurable.aemeasurable
  have he:condDistrib F T (μ.map f)=condDistrib F T ν:=by
    have ec (a b:Measure B) [IsFiniteMeasure a] [IsFiniteMeasure b] (e:a=b):condDistrib F T a=condDistrib F T b:=by subst b;rfl
    exact ec _ _ h.map_eq
  rw [he] at hk
  filter_upwards [h0,h1,ae_of_ae_map (hT.comp h.measurable).aemeasurable hk] with a ha hb hc
  dsimp only [Function.comp_apply] at hb hc ha
  rw [ha,hb,←hc]
variable [Nonempty A] [StandardBorelSpace A]
theorem split [MeasurableSpace E] (μ:Measure A) [IsProbabilityMeasure μ] (S:A→Θ) (hS:Measurable S)
    (γ:Measure E) [IsProbabilityMeasure γ] :
    let κ:=condDistrib id S μ
    MeasurePreserving (fun z:A×E=>(S z.1,z)) (μ.prod γ) ((μ.map S) ⊗ₘ (κ ×ₖ Kernel.const Θ γ)) := by
  intro κ
  let : IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  let T:=fun a:A=>(S a,a)
  have hT:Measurable T:=hS.prodMk measurable_id
  have hκ:(μ.map S) ⊗ₘ κ=μ.map T:=compProd_map_condDistrib hS.aemeasurable aemeasurable_id
  have hk: (κ ⊗ₖ Kernel.const (Θ×A) γ)=κ ×ₖ Kernel.const Θ γ := by
    ext θ t ht
    rw [Kernel.compProd_apply ht,Kernel.prod_apply,Kernel.const_apply,Measure.prod_apply ht]
    simp only [Kernel.const_apply]
  have hmid:=Measure.map_prod_map μ γ hT (measurable_id:Measurable (id:E→E))
  rw [Measure.map_id] at hmid
  refine ⟨((hS.comp measurable_fst).prodMk measurable_id),?_⟩
  calc
    _ = ((μ.map T).prod γ).map (MeasurableEquiv.prodAssoc:((Θ×A)×E)≃ᵐ(Θ×(A×E))) := by
      rw [hmid,Measure.map_map (by fun_prop) (hT.prodMap measurable_id)];rfl
    _ = _ := by rw [←hκ,←Measure.compProd_const,Measure.compProd_assoc',hk]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
/-- No disintegrated-law assumption: raw prior is the arbitrary entering array, together
with the genuinely independent last Gaussian. The old side S is observed exactly. -/
theorem original (μ:Measure A) [IsProbabilityMeasure μ] (S:A→Θ) (hS:Measurable S)
    (R:A→E×E) (hR:Measurable R) (F:A→ℝ) (hF:Measurable F) (hI:Integrable F μ)
    {b χ p h:ℝ} (hv:0<var b χ p h) :
    let raw:=μ.prod (stdGaussian E)
    let κ:=condDistrib id S μ
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let Q:=fun z:A×E=>(S z.1,O z)
    raw[fun z=>F z.1 | (inferInstance:MeasurableSpace (Θ×E)).comap Q]=ᵐ[raw]
       fun z=>post (κ (S z.1)) R b χ p h (O z) F := by
  intro raw κ O Q
  let : IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  let k:=κ ×ₖ Kernel.const Θ (stdGaussian E)
  let ν:=(μ.map S) ⊗ₘ k
  let f:=fun z:A×E=>(S z.1,z)
  let T:=fun z:Θ×(A×E)=>(z.1,O z.2)
  let Z:=fun z:Θ×(A×E)=>F z.2.1
  let : IsProbabilityMeasure (μ.map S):=(Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν:=inferInstanceAs (IsProbabilityMeasure ((μ.map S) ⊗ₘ k))
  have h:=split μ S hS (stdGaussian E)
  have hz:Measurable Z:=hF.comp (measurable_fst.comp measurable_snd)
  have hZI:Integrable Z ν := (h.integrable_comp hz.aestronglyMeasurable).1 (hI.comp_fst _)
  have ht:Measurable T:=by dsimp [T,O,VisitTerminalMarkedBayes.center];fun_prop
  have hbase:=VisitTerminalSideBayes.native (μ.map S) κ R hR F hF hv hZI
  exact (back raw ν f h T ht Z hz hZI).trans (h.quasiMeasurePreserving.ae_eq_comp hbase)
end
end ColdStartV13.VisitTerminalTrueSidePosterior
#print axioms ColdStartV13.VisitTerminalTrueSidePosterior.original
