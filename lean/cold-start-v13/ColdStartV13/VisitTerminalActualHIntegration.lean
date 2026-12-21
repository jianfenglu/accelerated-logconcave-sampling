import ColdStartV13.VisitTerminalBayesAudit
import ColdStartV13.Reuse.Samplinglib.GaussianAugmentation
import ColdStartV13.Reuse.Samplinglib.RadonNikodym
import ColdStartV13.VisitTerminalPhysicalDerivative
namespace ColdStartV13.VisitTerminalFullMarkedKernel
open MeasureTheory ProbabilityTheory
open ColdStartV13.Reuse.Samplinglib.RadonNikodym ColdStartV13.VisitTerminalPairedRow
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 1100000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
/-- A raw array indexed by arbitrary labels is not its noiseless momentum coordinate. 
The actual joint law retains *the entire array*, hence subsequently permits O-dependent raw marks. -/
theorem joint (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) :
    let v:=var b χ p h
    let X:=fun a=>VisitTerminalMarkedBayes.center b h (R a)
    let O:=fun z:A×E=>X z.1+Real.sqrt v • z.2
    (μ.prod (stdGaussian E)).map (fun z=>(O z,z.1))=
      ((volume:Measure E).prod μ).withDensity
        (fun z:E×A=>ENNReal.ofReal (HeatEquation.prefactor E v*w b χ p h (R z.2) z.1)) := by
  intro v X O
  have hX:Measurable X:=by dsimp [X,VisitTerminalMarkedBayes.center];fun_prop
  let S:A×E≃ᵐA×E:=
    { toFun:= fun z=>(z.1,X z.1+z.2)
      invFun:=fun z=>(z.1,z.2-X z.1)
      left_inv:=fun z=>by ext <;> simp
      right_inv:=fun z=>by ext <;> simp
      measurable_toFun:=measurable_fst.prodMk ((hX.comp measurable_fst).add measurable_snd)
      measurable_invFun:=measurable_fst.prodMk (measurable_snd.sub (hX.comp measurable_fst)) }
  let σ:=fun g:E=>Real.sqrt v • g
  let q:=fun g:E=>ENNReal.ofReal (HeatEquation.prefactor E v*Real.exp (-‖g‖^2/(2*v)))
  have hq:Measurable q:=by dsimp [q];fun_prop
  have hσ:(stdGaussian E).map σ=(volume:Measure E).withDensity q :=
    ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity.map_sqrt_smul_stdGaussian_eq_withDensity v hv
  have hQ:Measure.map (Prod.map id σ) (μ.prod (stdGaussian E))=μ.prod ((volume:Measure E).withDensity q):= by
    rw [←Measure.map_prod_map μ (stdGaussian E) measurable_id (by dsimp [σ];fun_prop),hσ,Measure.map_id]
  have hS:(μ.prod (volume:Measure E)).map S=μ.prod volume:=
    ((MeasurePreserving.id μ).skew_product ((hX.comp measurable_fst).add measurable_snd)
       (ae_of_all μ (fun a=>map_add_left_eq_self (volume:Measure E) (X a)))).map_eq
  let C:A×E≃ᵐE×A:=MeasurableEquiv.prodComm
  have hJ:(μ.prod (stdGaussian E)).map (fun z=>(O z,z.1))=
      (((μ.prod (stdGaussian E)).map (Prod.map id σ)).map S).map C := by
    rw [Measure.map_map C.measurable S.measurable,Measure.map_map (C.measurable.comp S.measurable) (measurable_id.prodMap (by dsimp [σ];fun_prop))]
    rfl
  rw [hJ,hQ,prod_withDensity_right hq,measurableEquiv_map_withDensity S _ (f:=fun t:A×E=>q t.2)
    (hq.comp measurable_snd),hS,measurableEquiv_map_withDensity C _ (by fun_prop)]
  change ((μ.prod (volume:Measure E)).map Prod.swap).withDensity _=_
  rw [Measure.prod_swap]
  congr 1;funext z
  change ENNReal.ofReal (HeatEquation.prefactor E v*Real.exp (-‖z.1-X z.2‖^2/(2*v)))=
    ENNReal.ofReal (HeatEquation.prefactor E v*Real.exp (-‖X z.2-z.1‖^2/(2*v)))
  rw [norm_sub_rev (z.1) (X z.2)]
def pi (μ:Measure A) (R:A→E×E) (b χ p h:ℝ) (o:E) (a:A):ℝ≥0∞:=
  ENNReal.ofReal (w b χ p h (R a) o /num μ R b χ p h o (fun _=>1))
def K (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (b χ p h:ℝ):Kernel E A:=
  (Kernel.const E μ).withDensity (pi μ R b χ p h)
theorem pm (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R) (b χ p h:ℝ):
    Measurable (Function.uncurry (pi μ R b χ p h)) := by
  have hw:Measurable (fun z:E×A=>w b χ p h (R z.2) z.1):=by dsimp [w,VisitTerminalRowLikelihood.residual];fun_prop
  have hn:Measurable (fun o:E=>num μ R b χ p h o (fun _=>1)) :=by
    unfold num; simp only [mul_one];exact hw.stronglyMeasurable.integral_prod_right'.measurable
  exact (hw.div (hn.comp measurable_fst)).ennreal_ofReal
theorem distr (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h) (o:E):
    IsProbabilityMeasure (K μ R b χ p h o) := by
  have hw:Measurable (fun a=>w b χ p h (R a) o):=by unfold w VisitTerminalRowLikelihood.residual;fun_prop
  have hi:Integrable (fun a=>w b χ p h (R a) o) μ :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ (fun a=>by rw [Real.norm_of_nonneg (pos _ _ _ _ _ _).le];exact le_one hv _ _))
  rw [K,Kernel.withDensity_apply _ (pm μ R hR _ _ _ _),Kernel.const_apply]
  have he: μ.withDensity (pi μ R b χ p h o)=μ.tilted (fun a=> -‖VisitTerminalRowLikelihood.residual b h (R a) o‖^2/(2*var b χ p h)) := by
    unfold Measure.tilted;congr 1;funext a;unfold pi num w;simp only [mul_one]
  rw [he]
  exact isProbabilityMeasure_tilted hi
/-- The entire latent-array posterior is the conditional distribution even if the
entering prior is singular and the marked numerator depends on both a and o. -/
theorem posterior [Nonempty A] [StandardBorelSpace A] (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E)
    (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h):
    let X:=fun a=>VisitTerminalMarkedBayes.center b h (R a)
    let O:=fun z:A×E=>X z.1+Real.sqrt (var b χ p h) • z.2
    let law:=μ.prod (stdGaussian E)
    condDistrib Prod.fst O law =ᵐ[law.map O] K μ R b χ p h := by
  intro X O law
  let k:=K μ R b χ p h
  let : IsMarkovKernel k:=⟨distr μ R hR hv⟩
  have hD:=VisitTerminalPairedRow.marginal (μ:=μ) R hR hv
  have hM:Measurable (fun o:E=>dens μ R b χ p h o) := by
    have hw:Measurable (fun z:E×A=>w b χ p h (R z.2) z.1):=by unfold w VisitTerminalRowLikelihood.residual;fun_prop
    unfold dens num;simp only [mul_one];exact hw.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by dsimp [O,X,VisitTerminalMarkedBayes.center];fun_prop) measurable_fst
  rw [joint μ R hR hv,hD]
  change _=volume.withDensity _ ⊗ₘ (Kernel.const E μ).withDensity _
  let : IsMarkovKernel ((Kernel.const E μ).withDensity (pi μ R b χ p h)) := inferInstanceAs (IsMarkovKernel k)
  rw [Measure.withDensity_compProd_withDensity (κ:=Kernel.const E μ) (g:=pi μ R b χ p h) hM.ennreal_ofReal (pm μ R hR b χ p h),Measure.compProd_const]
  congr 1;funext z
  have hN:=denom (μ:=μ) R hR hv z.1
  have hP:0<HeatEquation.prefactor E (var b χ p h):=by unfold HeatEquation.prefactor;positivity
  change _=ENNReal.ofReal (dens μ R b χ p h z.1)*pi μ R b χ p h z.1 z.2
  unfold dens pi
  rw [←ENNReal.ofReal_mul (mul_nonneg hP.le hN.le)]
  congr 1;field_simp [hN.ne']

theorem actual_post [Nonempty A] [StandardBorelSpace A] (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E)
    (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h) (F:E×A→ℝ) (hF:Measurable F) :
    let X:=fun a=>VisitTerminalMarkedBayes.center b h (R a)
    let O:=fun z:A×E=>X z.1+Real.sqrt (var b χ p h) • z.2
    let law:=μ.prod (stdGaussian E)
    Integrable (fun z:A×E=>F (O z,z.1)) law →
      law[fun z=>F (O z,z.1) | (inferInstance:MeasurableSpace E).comap O] =ᵐ[law]
        fun z=> post μ R b χ p h (O z) (fun a=>F (O z,a)) := by
  intro X O law HI
  have hO:Measurable O:=by dsimp [O,X,VisitTerminalMarkedBayes.center];fun_prop
  have hI:Integrable F (law.map (fun z=>(O z,z.1))) :=
    (integrable_map_measure hF.aestronglyMeasurable (hO.prodMk measurable_fst).aemeasurable).2 HI
  have hh:=condExp_prod_ae_eq_integral_condDistrib' hO measurable_fst.aemeasurable hI
  have ht:=ae_of_ae_map hO.aemeasurable (posterior μ R hR hv)
  refine hh.trans (ht.mono (fun z hz=>?_))
  change (∫a,F (O z,a) ∂condDistrib Prod.fst O law (O z))=_
  rw [hz,K,Kernel.withDensity_apply _ (pm μ R hR _ _ _ _),Kernel.const_apply]
  have hw:Measurable (fun a=>w b χ p h (R a) (O z)):=by unfold w VisitTerminalRowLikelihood.residual;fun_prop
  let D:=num μ R b χ p h (O z) (fun _=>1)
  let k:=fun a=>w b χ p h (R a) (O z)/D
  have hk:Measurable k:=hw.div_const _
  have hk0:∀a,0≤k a:= fun a=>div_nonneg (pos _ _ _ _ _ _).le (denom R hR hv _).le
  change (∫a,F (O z,a) ∂μ.withDensity (fun a=>ENNReal.ofReal (k a)))=_
  rw [integral_withDensity_eq_integral_toReal_smul (hk.ennreal_ofReal) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  change _=(∫a,w b χ p h (R a) (O z)*F (O z,a) ∂μ)/D
  rw [←integral_div]
  exact integral_congr_ae (ae_of_all _ (fun a=>by dsimp only;rw [ENNReal.toReal_ofReal (hk0 a),smul_eq_mul];dsimp [k];ring))
end
end ColdStartV13.VisitTerminalFullMarkedKernel
#print axioms ColdStartV13.VisitTerminalFullMarkedKernel.posterior

#print axioms ColdStartV13.VisitTerminalFullMarkedKernel.actual_post
namespace ColdStartV13.VisitTerminalPairVariation
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalPairedRow ColdStartV13.VisitTerminalRowLikelihood
noncomputable section
set_option maxHeartbeats 1100000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
/-- The derivative is expressed entirely in posterior means (no quotients of small
observation densities) times the physical marginal. Q is the unnormalized Gaussian
log-likelihood derivative and c the derivative of its log prefactor. -/
def price (μ:Measure A) (R:A→E×E) (b χ p h:ℝ) (o:E) (U Z F:A→ℝ) :=
  let P:=post μ R b χ p h o
  let Q:=fun a=>score b χ p h (R a) o
  let c:=-(Module.finrank ℝ E:ℝ)*dvar b χ h/(2*var b χ p h)
  let u:=P U
  let z:=P Z+(1+h)*P F
  (c-P Q)*(u*z)+P (fun a=>U a*Q a)*z+
    u*(P (fun a=>Z a*Q a)+(1+h)*P (fun a=>F a*Q a)+P F)
theorem actual {μ:Measure A} [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (o:E) (U Z F:A→ℝ) (hmU:Measurable U) (hmZ:Measurable Z) (hmF:Measurable F)
    (h0:Integrable (fun z:A=>(1+‖R z‖)^2) μ)
    (hU:Integrable (fun z=>(1+‖R z‖)^2*|U z|) μ)
    (hZ:Integrable (fun z=>(1+‖R z‖)^2*|Z z|) μ)
    (hF:Integrable (fun z=>(1+‖R z‖)^2*|F z|) μ) :
    HasDerivAt (fun t=>weightedPair μ R b χ p t o U Z F)
       (dens μ R b χ p h o*price μ R b χ p h o U Z F) h := by
  let N:=num μ R b χ p h o (fun _=>1)
  let P:=post μ R b χ p h o
  let Q:=fun a=>score b χ p h (R a) o
  have hN:N≠0 := (denom R hR hv o).ne'
  have hd (G:A→ℝ):dnum μ R b χ p h o G/N=P (fun a=>G a*Q a):=by
    unfold dnum P post
    congr 1
    apply integral_congr_ae (ae_of_all _ (fun a=>?_))
    unfold point Q;ring
  have h1:dnum μ R b χ p h o (fun _=>1)/N=P Q:=by simpa only [one_mul] using hd (fun _=>1)
  have hmul:dnum μ R b χ p h o (fun _=>1)=N*P Q:=by
    exact ((div_eq_iff hN).1 h1).trans (mul_comm _ _)
  have hp (G:A→ℝ): dpost μ R b χ p h o G=P (fun a=>G a*Q a)-P G*P Q := by
    change dnum μ R b χ p h o G/N-P G*(dnum μ R b χ p h o (fun _=>1)/N)=_
    rw [hd,h1]
  apply (VisitTerminalPairedRow.actual R hR hv o U Z F hmU hmZ hmF h0 hU hZ hF).congr_deriv
  rw [hmul,hp,hp,hp]
  unfold price dens
  change _=(_*N)*(_)
  dsimp only [P,Q]
  ring
end
end ColdStartV13.VisitTerminalPairVariation
#print axioms ColdStartV13.VisitTerminalPairVariation.actual
namespace ColdStartV13.VisitTerminalGaussianHPrice
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalPairIntegration ColdStartV13.VisitTerminalRowMarkMoments
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1100000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A single, integrable raw polynomial prices d_h log k_h in L² uniformly on the entire
finite h-window. Much weaker than differentiating against a common envelope in o. -/
theorem window {b χ p h v₀ C:ℝ} (hv₀:0<v₀) (hv:v₀≤var b χ p h) (hC:|dvar b χ h|≤ C)
    (R:E×E) (g:E):
    let v:=var b χ p h
    let o:=VisitTerminalMarkedBayes.center b h R+Real.sqrt v • g
    let K:=|b|/Real.sqrt v₀+C/(2*v₀)
    |score b χ p h R o|≤ K*(‖g‖+‖R‖)^2 := by
  intro v o K
  have hvp:0<v:=hv₀.trans_le hv
  have hS:Real.sqrt v₀≤Real.sqrt v := Real.sqrt_le_sqrt hv
  let m:=‖g‖+‖R‖
  have hg:‖g‖≤m:=by dsimp [m];linarith [norm_nonneg R]
  have hr:‖R.2‖≤m:=(norm_snd_le R).trans (by dsimp [m];linarith [norm_nonneg g])
  have hA:|inner ℝ g (b • R.2)|≤|b| * m^2:=by
    have ha:=abs_real_inner_le_norm g (b • R.2)
    rw [norm_smul,Real.norm_eq_abs] at ha
    exact ha.trans ((mul_le_mul hg (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) (by positivity)
      (by dsimp [m];positivity)).trans_eq (by ring))
  change |score b χ p h R (VisitTerminalMarkedBayes.center b h R+Real.sqrt v • g)|≤_
  rw [fresh R g hvp]
  have hC₀:0≤C:=(abs_nonneg _).trans hC
  have a₁: |inner ℝ g (b • R.2)/Real.sqrt v|≤ |b| * m^2/Real.sqrt v₀ := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) hA (Real.sqrt_pos.2 hv₀) hS
  have a₂: |‖g‖^2*dvar b χ h/(2*v)|≤m^2*C/(2*v₀) := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (mul_pos (by norm_num) hvp)]
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) hC₀)
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg 2) hC (abs_nonneg _) (sq_nonneg _))
      (mul_pos (by norm_num) hv₀) (mul_le_mul_of_nonneg_left hv (by norm_num))
  exact (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans_eq (by dsimp [K,m];ring))
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
theorem physical (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R) (h4:MemLp R 4 μ)
    (b χ p v₀ C:ℝ) (hv₀:0<v₀) (_hC:0≤C) :
    let law:=μ.prod (stdGaussian E)
    ∃ D:ℝ≥0∞,D<⊤ ∧ ∀h, v₀≤var b χ p h → |dvar b χ h|≤C →
      let Q:=fun z:A×E=>score b χ p h (R z.1) (VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2)
      MemLp Q 2 law ∧ eLpNorm Q 2 law≤D := by
  intro law
  let K:=|b|/Real.sqrt v₀+C/(2*v₀)
  let pay:=fun z:A×E=>K*(‖z.2‖+‖R z.1‖)^2
  have hG:MemLp (fun z:A×E=>‖z.2‖) 4 law := ((IsGaussian.memLp_id (stdGaussian E) 4 (by norm_num)).comp_snd μ).norm
  have hR':MemLp (fun z:A×E=>‖R z.1‖) 4 law := (h4.comp_fst _).norm
  have ht:=hG.add hR'
  let : ENNReal.HolderTriple 4 4 2 := ⟨by apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;rw [ENNReal.toReal_add (by finiteness) (by finiteness)];norm_num⟩
  have hPay:MemLp pay 2 law := by simpa only [pay,pow_two,Pi.mul_apply,Pi.add_apply] using ((ht.mul (r:=2) ht).const_mul K)
  refine ⟨_,hPay.eLpNorm_lt_top,?_⟩
  intro h hv hD Q
  have hM:Measurable Q:=by dsimp [Q,score,VisitTerminalRowLikelihood.residual,VisitTerminalMarkedBayes.center];fun_prop
  have he(z:A×E):‖Q z‖≤pay z:=window hv₀ hv hD (R z.1) z.2
  have H:=eLpNorm_mono_real (μ:=law) (p:=2) hM.aestronglyMeasurable he
  exact ⟨H.trans_lt hPay.eLpNorm_lt_top,H⟩
/-- For every physical terminal precision p≥10, the required constants span [0,1/p]. -/
theorem physical_window {p χ b:ℝ} (hp:10≤p) (hb:0<b) (hχ:0≤χ) (hχ₁:χ≤128/127):
    0<b^2/(2*p) ∧ ∀h∈Set.Icc 0 (1/p),b^2/(2*p)≤var b χ p h ∧ |dvar b χ h|≤2*b^2*χ/p := by
  have hp0:0<p:=by linarith
  refine ⟨by positivity,?_⟩
  intro h hh
  have hh0:=hh.1
  have hh₁:=hh.2
  have h1:h*p≤1 := (le_div_iff₀ hp0).1 hh₁
  have hh10:h≤1/10 := hh₁.trans (by exact one_div_le_one_div_of_le (by norm_num) hp)
  constructor
  · have hv:χ*h^2*p≤1/2:=calc
      _ = (χ*h)*(h*p):=by ring
      _ ≤ ((128/127:ℝ)*(1/10))*1:=mul_le_mul (mul_le_mul hχ₁ hh10 hh0 (by norm_num)) h1 (by positivity) (by positivity)
      _ ≤ _:=by norm_num
    unfold var
    have h':1/(2*p)≤1/p-χ*h^2 := by field_simp [hp0.ne'];nlinarith
    calc _ = b^2*(1/(2*p)):=by ring
         _ ≤ _:=mul_le_mul_of_nonneg_left h' (sq_nonneg _)
  · unfold dvar
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg b) hχ) hh0])]
    apply (le_div_iff₀ hp0).2
    calc
      _ = (2*b^2*χ)*(h*p):=by ring
      _ ≤ (2*b^2*χ)*1:=mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _:=by ring
end
end ColdStartV13.VisitTerminalGaussianHPrice
#print axioms ColdStartV13.VisitTerminalGaussianHPrice.physical_window
#print axioms ColdStartV13.VisitTerminalGaussianHPrice.physical
namespace ColdStartV13.VisitTerminalHUniform
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
set_option maxHeartbeats 1100000
structure Info (A:Type*) where
  obs:MeasurableSpace A
variable {A:Type*} [MeasurableSpace A]
def bil (μ:Measure A) (M:Info A) (Q U V:A→ℝ) (c:ℝ) :=
 let P:=fun G:A→ℝ=>μ[G | M.obs]
 fun x=> c*(P U x*P V x)+ P (fun a=>U a*Q a) x*P V x+
    P (fun a=>V a*Q a) x*P U x-(P U x*P V x)*P Q x
def pay (μ:Measure A) (U V:A→ℝ) (k q:ℝ≥0∞) :=
  let u₂:=eLpNorm U 2 μ
  let v₂:=eLpNorm V 2 μ
  let u₄:=eLpNorm U 4 μ
  let v₄:=eLpNorm V 4 μ
  k*(u₂*v₂)+u₄*q*v₄+v₄*q*u₄+(u₄*v₄)*q
theorem product (μ:Measure A) (M:Info A) (U V:A→ℝ) :
    eLpNorm (fun a=>μ[U | M.obs] a*μ[V | M.obs] a) 1 μ≤eLpNorm U 2 μ*eLpNorm V 2 μ := by
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p:=2) (q:=2) (φ:=μ[U | M.obs]) (f:=μ[V | M.obs]) (by norm_num : (0:ℝ≥0∞)<1)).trans
    (mul_le_mul' (eLpNorm_condExp_le_eLpNorm U (by norm_num)) (eLpNorm_condExp_le_eLpNorm V (by norm_num)))
/-- Four-term physical weighted derivative L¹ estimate. Uniform over *all*
changing observation σ-algebras; only the Gaussian row score requires a uniform price. -/
theorem bil_bound (μ:Measure A) (M:Info A) (Q U V:A→ℝ) {c:ℝ} {k q:ℝ≥0∞}
    (hc:‖c‖ₑ≤k) (hQ:eLpNorm Q 2 μ≤q) : eLpNorm (bil μ M Q U V c) 1 μ≤pay μ U V k q := by
  let P:=fun G:A→ℝ=>μ[G | M.obs]
  let R₀:=fun a=>P U a*P V a
  let R₁:=fun a=>P (fun x=>U x*Q x) a*P V a
  let R₂:=fun a=>P (fun x=>V x*Q x) a*P U a
  let R₃:=fun a=>(P U a*P V a)*P Q a
  have h₀:eLpNorm (c • R₀) 1 μ≤k*(eLpNorm U 2 μ*eLpNorm V 2 μ):=
    eLpNorm_const_smul_le.trans (mul_le_mul' hc (product μ M U V))
  have hu:=VisitTerminalPairIntegration.moment μ M.obs U V Q
  have hv:=VisitTerminalPairIntegration.moment μ M.obs V U Q
  have h₁:eLpNorm R₁ 1 μ≤eLpNorm U 4 μ*q*eLpNorm V 4 μ:=hu.1.trans (by gcongr)
  have h₂:eLpNorm R₂ 1 μ≤eLpNorm V 4 μ*q*eLpNorm U 4 μ:=hv.1.trans (by gcongr)
  have h₃:eLpNorm R₃ 1 μ≤(eLpNorm U 4 μ*eLpNorm V 4 μ)*q:=hu.2.trans (by gcongr)
  change eLpNorm (c • R₀+R₁+R₂-R₃) 1 μ≤_
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans (add_le_add
    ((eLpNorm_add_le le_rfl).trans (add_le_add h₀ h₁)) h₂)) h₃)
def price (μ:Measure A) (M:Info A) (U Z F Q:A→ℝ) (c t:ℝ) :=
  bil μ M Q U Z c+(1+t) • bil μ M Q U F c+(fun a=>μ[U | M.obs] a*μ[F | M.obs] a)
theorem uniform (μ:Measure A) (M:Info A) (U Z F Q:A→ℝ) {c t:ℝ} {k q e:ℝ≥0∞}
    (hc:‖c‖ₑ≤k) (hQ:eLpNorm Q 2 μ≤q) (ht:‖1+t‖ₑ≤e) :
    eLpNorm (price μ M U Z F Q c t) 1 μ≤pay μ U Z k q+e*pay μ U F k q+eLpNorm U 2 μ*eLpNorm F 2 μ :=
  (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans
    (add_le_add (bil_bound μ M Q U Z hc hQ) (eLpNorm_const_smul_le.trans (mul_le_mul' ht (bil_bound μ M Q U F hc hQ))))) (product μ M U F))
end
end ColdStartV13.VisitTerminalHUniform
#print axioms ColdStartV13.VisitTerminalHUniform.uniform
namespace ColdStartV13.VisitTerminalPairCarrier
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalPairedRow ColdStartV13.VisitTerminalRowLikelihood
open ColdStartV13.VisitTerminalMarkedBayes ColdStartV13.VisitTerminalSideBayes
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
set_option maxHeartbeats 1100000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
/-- The integrated canonical product is exactly the pairing of the three true lower 
conditional marks; not a weighted quotient that merely looks like one. -/
theorem physical (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (U Z F:A→ℝ) (hu:Measurable U) (hz:Measurable Z) (hf:Measurable F)
    (hU:Integrable U μ) (hZ:Integrable Z μ) (hF:Integrable F μ) :
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let law:=μ.prod (stdGaussian E)
    let P:=fun G:A→ℝ=>law[fun a=>G a.1 | (inferInstance:MeasurableSpace E).comap O]
    (∫x,P U x*(P Z x+(1+h)*P F x) ∂law)=∫o,weightedPair μ R b χ p h o U Z F := by
  intro O law P
  let G:=fun o:E=>post μ R b χ p h o U*(post μ R b χ p h o Z+(1+h)*post μ R b χ p h o F)
  have mpost(X:A→ℝ)(mX:Measurable X):Measurable (fun o:E=>post μ R b χ p h o X):=by
    have H (V:A→ℝ)(hV:Measurable V):Measurable (fun o:E=>num μ R b χ p h o V):=by
      let W:=fun z:E×A=>w b χ p h (R z.2) z.1*V z.2
      have hW:Measurable W:=by dsimp [W,w,VisitTerminalRowLikelihood.residual];fun_prop
      exact hW.stronglyMeasurable.integral_prod_right'.measurable
    exact (H X mX).div (H _ measurable_const)
  have hmG:Measurable G:=(mpost U hu).mul ((mpost Z hz).add ((mpost F hf).const_mul _))
  have hmO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  have hD:=marginal (μ:=μ) R hR hv
  have hI:(∫x,P U x*(P Z x+(1+h)*P F x) ∂law)=∫x,G (O x) ∂law := by
    apply integral_congr_ae
    filter_upwards [reweight μ R hR hv U hu hU,reweight μ R hR hv Z hz hZ,reweight μ R hR hv F hf hF] with x a₁ a₂ a₃
    change P U x=post μ R b χ p h (O x) U at a₁
    change P Z x=post μ R b χ p h (O x) Z at a₂
    change P F x=post μ R b χ p h (O x) F at a₃
    rw [a₁,a₂,a₃]
  have hw:Measurable (fun z:E×A=>w b χ p h (R z.2) z.1):=by unfold w VisitTerminalRowLikelihood.residual;fun_prop
  have hd:Measurable (dens μ R b χ p h):=by unfold dens num;simp only [mul_one];exact hw.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hpos(o:E):0≤dens μ R b χ p h o := mul_nonneg (by unfold HeatEquation.prefactor;positivity) (denom R hR hv o).le
  rw [hI,←integral_map hmO.aemeasurable hmG.aestronglyMeasurable,hD,integral_withDensity_eq_integral_toReal_smul
    hd.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (ae_of_all _ (fun o=>by dsimp only;rw [ENNReal.toReal_ofReal (hpos o),smul_eq_mul];rfl))
end
end ColdStartV13.VisitTerminalPairCarrier
#print axioms ColdStartV13.VisitTerminalPairCarrier.physical
namespace ColdStartV13.VisitTerminalPairedFTC
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalPairedRow ColdStartV13.VisitTerminalRowLikelihood
open ColdStartV13.VisitTerminalMarkedBayes ColdStartV13.VisitTerminalSideBayes
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
set_option maxHeartbeats 1100000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
def C (μ:Measure A) (R:A→E×E) (b χ p h:ℝ) (U Z F:A→ℝ) :=
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let law:=μ.prod (stdGaussian E)
    let P:=fun G:A→ℝ=>law[fun a=>G a.1 | (inferInstance:MeasurableSpace E).comap O]
    (∫x,P U x*(P Z x+(1+h)*P F x) ∂law)
theorem endpoint (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (U Z F:A→ℝ) (hu:Measurable U) (hz:Measurable Z) (hf:Measurable F)
    (hU:MemLp U 2 μ) (hZ:MemLp Z 2 μ) (hF:MemLp F 2 μ) :
    Integrable (fun o=>weightedPair μ R b χ p h o U Z F) := by
  let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
  let law:=μ.prod (stdGaussian E)
  let G:=fun o:E=>post μ R b χ p h o U*(post μ R b χ p h o Z+(1+h)*post μ R b χ p h o F)
  have hmO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  have Hp(X:A→ℝ)(hX:Measurable X):Measurable (fun o:E=>post μ R b χ p h o X):=by
    have H (V:A→ℝ)(hV:Measurable V):Measurable (fun o:E=>num μ R b χ p h o V):=by
      let W:=fun z:E×A=>w b χ p h (R z.2) z.1*V z.2
      have hW:Measurable W:=by dsimp [W,w,VisitTerminalRowLikelihood.residual];fun_prop
      exact hW.stronglyMeasurable.integral_prod_right'.measurable
    exact (H X hX).div (H _ measurable_const)
  have mg:Measurable G:=(Hp U hu).mul ((Hp Z hz).add ((Hp F hf).const_mul _))
  have L(X:A→ℝ)(hX:Measurable X)(H:MemLp X 2 μ):MemLp (fun z=>post μ R b χ p h (O z) X) 2 law :=
    ((H.comp_fst (stdGaussian E)).condExp (m:=(inferInstance:MeasurableSpace E).comap O) (by norm_num)).ae_eq
      (reweight μ R hR hv X hX (H.integrable (by norm_num)))
  have hgi:Integrable G (law.map O) := (integrable_map_measure mg.aestronglyMeasurable hmO.aemeasurable).2
    (memLp_one_iff_integrable.mp ((L U hu hU).mul ((L Z hz hZ).add ((L F hf hF).const_mul _))))
  rw [marginal R hR hv] at hgi
  have hw:Measurable (fun z:E×A=>w b χ p h (R z.2) z.1):=by unfold w VisitTerminalRowLikelihood.residual;fun_prop
  have hd:Measurable (dens μ R b χ p h):=by unfold dens num;simp only [mul_one];exact hw.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hpos(o:E):0≤dens μ R b χ p h o := mul_nonneg (by unfold HeatEquation.prefactor;positivity) (denom R hR hv o).le
  have hh:=(integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal (ae_of_all volume (fun _=>ENNReal.ofReal_lt_top))).1 hgi
  simpa only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul,weightedPair,G] using hh
/-- Integrated derivative of the actual scalar pairing, valid without an inverse-density
envelope in o. The joint absolute integral supplied below comes from a raw 4,4,2
moment estimate on the Gaussian likelihood score, not a differentiated-pair hypothesis. -/
theorem actual (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p a c:ℝ} (hv:∀t∈uIcc a c,0<var b χ p t)
    (U Z F:A→ℝ) (hu:Measurable U) (hz:Measurable Z) (hf:Measurable F)
    (hU:MemLp U 2 μ) (hZ:MemLp Z 2 μ) (hF:MemLp F 2 μ)
    (h0:Integrable (fun z:A=>(1+‖R z‖)^2) μ)
    (iU:Integrable (fun z=>(1+‖R z‖)^2*|U z|) μ)
    (iZ:Integrable (fun z=>(1+‖R z‖)^2*|Z z|) μ)
    (iF:Integrable (fun z=>(1+‖R z‖)^2*|F z|) μ) :
    let dC:=fun t o=>dens μ R b χ p t o*VisitTerminalPairVariation.price μ R b χ p t o U Z F
    Integrable (Function.uncurry dC) ((volume.restrict (uIoc a c)).prod (volume:Measure E)) →
    C μ R b χ p c U Z F-C μ R b χ p a U Z F=∫t in a..c,∫o,dC t o := by
  intro dC hI
  have hP(t:ℝ)(ht:t∈uIcc a c):C μ R b χ p t U Z F=∫o,weightedPair μ R b χ p t o U Z F:=
    VisitTerminalPairCarrier.physical μ R hR (hv t ht) U Z F hu hz hf (hU.integrable (by norm_num))
       (hZ.integrable (by norm_num)) (hF.integrable (by norm_num))
  rw [hP c right_mem_uIcc,hP a left_mem_uIcc]
  exact VisitTerminalPairIntegration.integrated volume (fun t o=>weightedPair μ R b χ p t o U Z F) dC
    (endpoint μ R hR (hv a left_mem_uIcc) U Z F hu hz hf hU hZ hF)
    (endpoint μ R hR (hv c right_mem_uIcc) U Z F hu hz hf hU hZ hF) hI
    (ae_of_all _ (fun o t ht=>VisitTerminalPairVariation.actual R hR (hv t ht) o U Z F hu hz hf h0 iU iZ iF))
end
end ColdStartV13.VisitTerminalPairedFTC
#print axioms ColdStartV13.VisitTerminalPairedFTC.actual
namespace ColdStartV13.VisitTerminalDerivativeCarrier
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalPairedRow
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1100000
variable {A E:Type*} [MeasurableSpace A] [Nonempty A] [StandardBorelSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
omit [Nonempty A] [StandardBorelSpace A] in
theorem measurable_price (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    (b χ p:ℝ) (U Z F:A→ℝ) (hu:Measurable U) (hz:Measurable Z) (hf:Measurable F) :
    Measurable (fun z:ℝ×E=>dens μ R b χ p z.1 z.2) ∧
    Measurable (fun z:ℝ×E=>VisitTerminalPairVariation.price μ R b χ p z.1 z.2 U Z F) := by
  let Q:=fun z:(ℝ×E)×A=>score b χ p z.1.1 (R z.2) z.1.2
  let W:=fun z:(ℝ×E)×A=>w b χ p z.1.1 (R z.2) z.1.2
  have hQ:Measurable Q:=by dsimp [Q,score,var,dvar,VisitTerminalRowLikelihood.residual];fun_prop
  have hW:Measurable W:=by dsimp [W,w,var,VisitTerminalRowLikelihood.residual];fun_prop
  let N:=fun z:ℝ×E=>num μ R b χ p z.1 z.2 (fun _=>1)
  have hN:Measurable N:=by dsimp [N,num];simp only [mul_one];exact hW.stronglyMeasurable.integral_prod_right'.measurable
  have P(G:(ℝ×E)×A→ℝ)(hG:Measurable G):Measurable (fun z:ℝ×E=>post μ R b χ p z.1 z.2 (fun a=>G (z,a))):=
     ((hW.mul hG).stronglyMeasurable.integral_prod_right'.measurable).div hN
  have hPJ (J:A→ℝ)(hJ:Measurable J): Measurable (fun z:ℝ×E=>post μ R b χ p z.1 z.2 J):=P _ (hJ.comp measurable_snd)
  have hPJQ(J:A→ℝ)(hJ:Measurable J):Measurable (fun z:ℝ×E=>post μ R b χ p z.1 z.2 (fun a=>J a*score b χ p z.1 (R a) z.2)):=
    P _ ((hJ.comp measurable_snd).mul hQ)
  have hPQ:=P Q hQ
  constructor
  · unfold dens
    exact Measurable.mul (by unfold HeatEquation.prefactor var;fun_prop) hN
  · dsimp only [VisitTerminalPairVariation.price]
    dsimp [Q] at hPQ
    have hu':=hPJ U hu
    have hz':=hPJ Z hz
    have hf':=hPJ F hf
    have hu'':=hPJQ U hu
    have hz'':=hPJQ Z hz
    have hf'':=hPJQ F hf
    have md:Measurable (fun z:ℝ×E=>dvar b χ z.1):=by unfold dvar;fun_prop
    have mv:Measurable (fun z:ℝ×E=>var b χ p z.1):=by unfold var;fun_prop
    fun_prop (disch := assumption)
theorem source (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (U Z F:A→ℝ) (hu:Measurable U) (hz:Measurable Z) (hf:Measurable F)
    (hU:MemLp U 2 μ) (hZ:MemLp Z 2 μ) (hF:MemLp F 2 μ) :
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let law:=μ.prod (stdGaussian E)
    let Q:=fun z:A×E=>score b χ p h (R z.1) (O z)
    let M:VisitTerminalHUniform.Info (A×E):=⟨(inferInstance:MeasurableSpace E).comap O⟩
    let c:=-(Module.finrank ℝ E:ℝ)*dvar b χ h/(2*var b χ p h)
    MemLp Q 2 law →
    (fun z=>VisitTerminalPairVariation.price μ R b χ p h (O z) U Z F) =ᵐ[law]
      VisitTerminalHUniform.price law M (U ∘ Prod.fst) (Z ∘ Prod.fst) (F ∘ Prod.fst) Q c h := by
  intro O law Q M c hQ
  let raw:=fun J:A→ℝ=>J ∘ (Prod.fst:A×E→A)
  let P:=fun G:A×E→ℝ=>law[G | M.obs]
  have hO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  have hS:Measurable (fun z:E×A=>score b χ p h (R z.2) z.1):=by unfold score VisitTerminalRowLikelihood.residual;fun_prop
  have h1 (J:A→ℝ)(mJ:Measurable J)(hJ:MemLp J 2 μ):
      P (raw J) =ᵐ[law] fun x=>post μ R b χ p h (O x) J :=
    VisitTerminalMarkedBayes.reweight μ R hR hv J mJ (hJ.integrable (by norm_num))
  have h2 (J:A→ℝ)(mJ:Measurable J)(hJ:MemLp J 2 μ):
      P (fun x=>raw J x*Q x) =ᵐ[law] fun x=>post μ R b χ p h (O x) (fun a=>J a*score b χ p h (R a) (O x)) :=
    VisitTerminalFullMarkedKernel.actual_post μ R hR hv (fun z:E×A=>J z.2*score b χ p h (R z.2) z.1)
      ((mJ.comp measurable_snd).mul hS) (memLp_one_iff_integrable.mp ((hJ.comp_fst _).mul hQ))
  have hq:P Q =ᵐ[law] fun x=>post μ R b χ p h (O x) (fun a=>score b χ p h (R a) (O x)):=
    VisitTerminalFullMarkedKernel.actual_post μ R hR hv _ hS (hQ.integrable (by norm_num))
  filter_upwards [h1 U hu hU,h1 Z hz hZ,h1 F hf hF,h2 U hu hU,h2 Z hz hZ,h2 F hf hF,hq]
    with x u₁ z₁ f₁ u₂ z₂ f₂ q₁
  dsimp only [VisitTerminalPairVariation.price,VisitTerminalHUniform.price,VisitTerminalHUniform.bil,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  dsimp only [P,raw] at u₁ z₁ f₁ u₂ z₂ f₂ q₁
  rw [u₁,z₁,f₁,u₂,z₂,f₂,q₁]; dsimp [c];ring
end
end ColdStartV13.VisitTerminalDerivativeCarrier
#print axioms ColdStartV13.VisitTerminalDerivativeCarrier.source
namespace ColdStartV13.VisitTerminalIntegratedOriginal
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalPairedRow
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1100000
variable {A E:Type*} [MeasurableSpace A] [Nonempty A] [StandardBorelSpace A]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
omit [Nonempty A] [StandardBorelSpace A] in
theorem lower_lone (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (G:E→ℝ) (hG:Measurable G) :
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    (∫⁻o,‖dens μ R b χ p h o*G o‖ₑ) = eLpNorm (G ∘ O) 1 (μ.prod (stdGaussian E)) := by
  intro O
  have hmO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  have hw:Measurable (fun z:E×A=>w b χ p h (R z.2) z.1):=by unfold w VisitTerminalRowLikelihood.residual;fun_prop
  have hd:Measurable (dens μ R b χ p h):=by unfold dens num;simp only [mul_one];exact hw.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hpos(o:E):0≤dens μ R b χ p h o := mul_nonneg (by unfold HeatEquation.prefactor;positivity) (denom R hR hv o).le
  rw [eLpNorm_one_eq_lintegral_enorm (hG.comp hmO).aestronglyMeasurable]
  simp only [Function.comp_apply]
  rw [←lintegral_map hG.enorm hmO,
    marginal R hR hv,lintegral_withDensity_eq_lintegral_mul volume hd.ennreal_ofReal hG.enorm]
  apply lintegral_congr (fun o=>?_)
  simp only [Pi.mul_apply,←ofReal_norm,norm_mul,Real.norm_of_nonneg (hpos o),ENNReal.ofReal_mul (hpos o)]
omit [Nonempty A] [StandardBorelSpace A] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem square_price (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:MemLp R 4 μ):
    MemLp (fun a=>(1+‖R a‖)^2) 2 μ := by
  have h':=(memLp_const (μ:=μ) (p:=4) (1:ℝ)).add hR.norm
  let : ENNReal.HolderTriple 4 4 2 := ⟨by apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;rw [ENNReal.toReal_add (by finiteness) (by finiteness)];norm_num⟩
  apply (h'.mul (r:=2) h').ae_eq
  exact ae_of_all μ (fun a=>by change (1+‖R a‖)*(1+‖R a‖)=(1+‖R a‖)^2;ring)
theorem actual (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R) (r4:MemLp R 4 μ)
    {b χ p:ℝ} (hp:10≤p) (hb:0<b) (hχ:0≤χ) (hχ₁:χ≤128/127) (U Z F:A→ℝ)
    (hu:Measurable U) (hz:Measurable Z) (hf:Measurable F) (hU:MemLp U 4 μ) (hZ:MemLp Z 4 μ) (hF:MemLp F 4 μ) :
    let D:=fun t o=>dens μ R b χ p t o*VisitTerminalPairVariation.price μ R b χ p t o U Z F
    Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 (1/p))).prod (volume:Measure E)) ∧
    VisitTerminalPairedFTC.C μ R b χ p (1/p) U Z F-VisitTerminalPairedFTC.C μ R b χ p 0 U Z F=
      ∫t in (0:ℝ)..(1/p),∫o,D t o := by
  intro D
  let v₀:=b^2/(2*p)
  let c₀:=2*b^2*χ/p
  let law:=μ.prod (stdGaussian E)
  let X:=fun J:A→ℝ=>J ∘ (Prod.fst:A×E→A)
  let k:=ENNReal.ofReal ((Module.finrank ℝ E:ℝ)*c₀/(2*v₀))
  have hp0:0<p:=by linarith
  have hwindow:=VisitTerminalGaussianHPrice.physical_window hp hb hχ hχ₁
  have hv₀:0<v₀:=hwindow.1
  have hc₀:0≤c₀:=by dsimp [c₀];positivity
  obtain ⟨q,hq,hQ⟩:=VisitTerminalGaussianHPrice.physical μ R hR r4 b χ p v₀ c₀ hv₀ hc₀
  let pay:=VisitTerminalHUniform.pay law (X U) (X Z) k q+(2:ℝ≥0∞)*VisitTerminalHUniform.pay law (X U) (X F) k q+
    eLpNorm (X U) 2 law*eLpNorm (X F) 2 law
  have fi(J:A→ℝ)(hJ:MemLp J 4 μ):eLpNorm (X J) 4 law≠⊤ ∧ eLpNorm (X J) 2 law≠⊤:=
    ⟨(hJ.comp_fst _).eLpNorm_lt_top.ne,((hJ.comp_fst _).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).eLpNorm_lt_top.ne⟩
  obtain ⟨hu4,hu2⟩:=fi U hU
  obtain ⟨hz4,hz2⟩:=fi Z hZ
  obtain ⟨hf4,hf2⟩:=fi F hF
  have hpay:pay≠⊤:=by dsimp [pay,VisitTerminalHUniform.pay,k];finiteness
  have hmd:=VisitTerminalDerivativeCarrier.measurable_price μ R hR b χ p U Z F hu hz hf
  have hd:Measurable (Function.uncurry D):=hmd.1.mul hmd.2
  have hi:Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 (1/p))).prod (volume:Measure E)):=by
    refine ⟨hd.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ hd.enorm.aemeasurable]
    have hL:∀ᵐ t ∂(volume.restrict (Ioc 0 (1/p))), (∫⁻o,‖D t o‖ₑ)≤pay := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht':t∈Icc 0 (1/p):=⟨ht.1.le,ht.2⟩
      obtain ⟨hv,hc⟩:=hwindow.2 t ht'
      have hvt:=hv₀.trans_le hv
      obtain ⟨hm,hs⟩:=hQ t hv hc
      let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b t (R z.1)+Real.sqrt (var b χ p t) • z.2
      let M:VisitTerminalHUniform.Info (A×E):=⟨(inferInstance:MeasurableSpace E).comap O⟩
      let Q:=fun z:A×E=>score b χ p t (R z.1) (O z)
      let c:=-(Module.finrank ℝ E:ℝ)*dvar b χ t/(2*var b χ p t)
      have he:=VisitTerminalDerivativeCarrier.source μ R hR hvt U Z F hu hz hf (hU.mono_exponent (by norm_num))
        (hZ.mono_exponent (by norm_num)) (hF.mono_exponent (by norm_num)) hm
      have hpr:Measurable (fun o:E=>VisitTerminalPairVariation.price μ R b χ p t o U Z F):=hmd.2.comp (measurable_const.prodMk measurable_id)
      rw [show (∫⁻o,‖D t o‖ₑ)=_ from lower_lone μ R hR hvt _ hpr]
      refine (eLpNorm_congr_ae (p:=1) he).le.trans ?_
      apply VisitTerminalHUniform.uniform law M (X U) (X Z) (X F) Q (c:=c) (t:=t) (k:=k) (q:=q) (e:=2)
      · rw [←ofReal_norm,Real.norm_eq_abs]
        apply ENNReal.ofReal_le_ofReal
        dsimp [c,k];rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (mul_pos (by norm_num) hvt)]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity) (by gcongr)
      · exact hs
      · rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.1])]
        exact (ENNReal.ofReal_le_ofReal (show 1+t≤2 by linarith [ht.2,one_div_le_one_div_of_le (by norm_num:0<(1:ℝ)) (by linarith:1≤p)])).trans_eq (by norm_num)
    calc _ ≤ ∫⁻ _:ℝ,pay ∂volume.restrict (Ioc 0 (1/p)):=lintegral_mono_ae hL
         _ < ⊤:=by rw [lintegral_const];finiteness
  refine ⟨hi,?_⟩
  have hh:0≤1/p:=by positivity
  have hv (t:ℝ)(ht:t∈uIcc 0 (1/p)):0<var b χ p t := hv₀.trans_le (hwindow.2 t (by rwa [uIcc_of_le hh] at ht)).1
  have htop:=square_price μ R r4
  have hiM(J:A→ℝ)(hJ:MemLp J 4 μ):Integrable (fun z=>(1+‖R z‖)^2*|J z|) μ:=
    memLp_one_iff_integrable.mp (htop.mul (by simpa only [Real.norm_eq_abs] using (hJ.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).norm))
  exact VisitTerminalPairedFTC.actual μ R hR hv U Z F hu hz hf (hU.mono_exponent (by norm_num))
    (hZ.mono_exponent (by norm_num)) (hF.mono_exponent (by norm_num)) (htop.integrable (by norm_num))
    (hiM U hU) (hiM Z hZ) (hiM F hF) (by simpa only [uIoc_of_le hh] using hi)
end
end ColdStartV13.VisitTerminalIntegratedOriginal
#print axioms ColdStartV13.VisitTerminalIntegratedOriginal.actual
