import ColdStartV13.V0808GainNativeProjection
import ColdStartV13.VisitTerminalBorelJets

/-! The high mark, observed state, and side kernel do not change with the
lower precision. The clamp is only an off-window Borel extension. -/
namespace ColdStartV13.V0808GainNativeWindowProjection
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace InformationTheory
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitMomentumClock ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.V0808GainCompactDisintegration
open ColdStartV13.V0808GainCompactCanonicalMark (filled filled_cont)
open ColdStartV13.V0808GainCompactSideMark (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitSparePrecisionSpeed (spareLogGain spareVariance)
open ColdStartV13.VisitTerminalBorelJets (jet)
open ColdStartV13.V0808GainCompactSideCE.Core (kernel_ouMark_measurable retained_physical_ou_condExp)
open ColdStartV13.V0808GainCompactSideCE (compProd_section)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1400000
variable {d : ℕ}
local notation "X" => Space d

private theorem mark_borel {n : ℕ} (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hd : ∀p,10≤p→ContDiff ℝ 2 (k p)) (hp : ∀p,10≤p→∀x,0<k p x)
    (b : ℝ→Fin n→ℝ) (hb : ∀i,Measurable (fun p=>b p i))
    (E : State d n≃State d n) (hE : Continuous E.symm) :
    Measurable (fun q : ℝ×State d n=>observedMark (k (max 10 q.1)) (max 10 q.1) (b (max 10 q.1)) E q.2) := by
  let clip (p : ℝ) := max 10 p
  have mc : Measurable clip := measurable_const.max measurable_id
  let f := fun q : ℝ×X=>fun y : X=>mid (k (clip q.1)) (q.2,y)
  have mf : Measurable f.uncurry := (hk.comp ((mc.comp measurable_fst.fst).prodMk
    ((WithLp.measurable_toLp 2 _).comp (measurable_fst.snd.prodMk measurable_snd)))).log
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have df (q : ℝ×X) : Differentiable ℝ (f q) := by
    have h : ContDiff ℝ 2 (mid (k (clip q.1))) :=
      (((hd _ (le_max_left _ _)).log (fun x=>(hp _ (le_max_left _ _) x).ne')).comp L.contDiff)
    exact (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  let C := fun q : ℝ×State d n => E.symm q.2
  have mC : Measurable C := hE.measurable.comp measurable_snd
  let Z := fun q : ℝ×State d n=>(lift (b (clip q.1))).adjoint (C q).2
  have zm (i : Fin d) : Measurable (fun q=>Z q i) := by
    simp only [Z,adjoint_apply_coord]
    exact Finset.measurable_sum _ (fun j _=>((hb j).comp (mc.comp measurable_fst)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n×Fin d=>ℝ) (j,i)).measurable.comp mC.snd))
  have mZ : Measurable Z := by
    have he : Z=fun q=>WithLp.toLp 2 (fun i : Fin d=>Z q i) := by funext q; rfl
    rw [he]; exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval zm)
  let Q := fun q : ℝ×State d n=>((q.1,(C q).1),Z q)
  have mQ : Measurable Q := (measurable_fst.prodMk mC.fst).prodMk mZ
  let B := stdOrthonormalBasis ℝ X
  let H := fun q : ℝ×State d n=>observedMark (k (clip q.1)) (clip q.1) (b (clip q.1)) E q.2
  have hr (q) : H q = ∑i,(precisionGain (clip q.1))⁻¹ •
      ((fderiv ℝ (f (Q q).1) (Q q).2 (B i)) • B i) := by
    rw [←B.sum_repr' (H q)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm,←toDual_apply_apply]
    change ((toDual ℝ X) ((toDual ℝ X).symm _) (B i)) • B i=_
    rw [LinearIsometryEquiv.apply_symm_apply,smul_smul]
    rfl
  change Measurable (fun q=>H q)
  simp_rw [hr]
  have mb : Measurable precisionGain := by unfold precisionGain; fun_prop
  exact Finset.measurable_sum _ (fun i _=>((mb.comp (mc.comp measurable_fst)).inv.smul
    (((jet f mf df (B i)).comp mQ).smul measurable_const)))

private theorem fill_borel {n : ℕ} (j : Fin n)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry) (hd : ∀p,10≤p→ContDiff ℝ 2 (k p))
    (hp : ∀p,10≤p→∀x,0<k p x) (b : ℝ→Fin n→ℝ) (hb : ∀i,Measurable (fun p=>b p i))
    (E : State d n≃State d n) (hE : Continuous E.symm) :
    Measurable (fun q : ℝ×(ArraySpace n d×(X×X))=>observedMark (k (max 10 q.1)) (max 10 q.1)
      (b (max 10 q.1)) E (filled j ((q.2.2.1,q.2.1),q.2.2.2))) := by
  let B : ArraySpace n d×(X×X)→State d n := fun a=>filled j ((a.2.1,a.1),a.2.2)
  have mB : Measurable B := (filled_cont j).measurable.comp
    ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)
  let Q : ℝ×(ArraySpace n d×(X×X))→ℝ×State d n := fun x=>(x.1,B x.2)
  have mQ : Measurable Q := measurable_fst.prodMk (mB.comp measurable_snd)
  let g := fun q : ℝ×State d n=>observedMark (k (max 10 q.1)) (max 10 q.1) (b (max 10 q.1)) E q.2
  have mg : Measurable g := mark_borel k hk hd hp b hb E hE
  exact mg.comp mQ

private theorem column_borel {grid h : ℕ} (ζ : Reduction grid (h+1)) (s : ℝ) (i) :
    Measurable (fun p=>column ζ s p i) := by
  unfold column observedColumn scaledSpare spareGain precisionGain
  split_ifs <;> fun_prop

private theorem mark_smooth {n : ℕ} (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x)
    (p : ℝ) (b : Fin n→ℝ) (E : State d n≃State d n) (hi : ContDiff ℝ 3 E.symm) :
    ContDiff ℝ 1 (observedMark k p b E) := by
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hF : ContDiff ℝ 2 (mid k) := ((hk.log (fun x=>(hpos x).ne')).comp T.contDiff)
  let D := (ContinuousLinearMap.compL ℝ X (X×X) ℝ).flip (ContinuousLinearMap.inr ℝ X X)
  have he (a : X×X) : fderiv ℝ (fun y=>mid k (a.1,y)) a.2=D (fderiv ℝ (mid k) a) := by
    exact ((hF.differentiable (by norm_num) a).hasFDerivAt.comp a.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) a.1 a.2)).fderiv
  have hscore : ContDiff ℝ 1 (score k p) := by
    have h : score k p=fun z=>(precisionGain p)⁻¹ • D (fderiv ℝ (mid k) z) := by
      funext z; rw [score,he]
    rw [h]
    exact (D.contDiff.comp (hF.fderiv_right (m:=1) (by norm_num))).const_smul _
  exact (toDual ℝ X).symm.contDiff.comp (hscore.comp ((contDiff_fst.prodMk
    ((lift b).adjoint.contDiff.comp contDiff_snd)).comp (hi.of_le (by norm_num))))

private theorem swap_kernel {A W T : Type*} [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] (ν : Measure A) [SFinite ν] (K : Kernel A W) [IsMarkovKernel K]
    (g : (T×A)×W→ℝ≥0∞) (hg : Measurable g)
    (h : ∀ᵐ p ∂μ,∀ᵐ a ∂ν,∀ᵐ w ∂K a,g ((p,a),w)=0) :
    ∀ᵐ a ∂ν,∀ᵐ p ∂μ,∀ᵐ w ∂K a,g ((p,a),w)=0 := by
  let V := fun q : T×A=>∫⁻w,g (q,w) ∂K q.2
  let η : Kernel (T×A) W := K.comap Prod.snd measurable_snd
  have hm : Measurable V := by
    simpa only [V,η,Kernel.comap_apply] using hg.lintegral_kernel_prod_right' (κ:=η)
  have he (p a) : (V (p,a)=0) ↔ ∀ᵐ w ∂K a,g ((p,a),w)=0 :=
    lintegral_eq_zero_iff (hg.comp (measurable_const.prodMk measurable_id))
  have h' : ∀ᵐ p ∂μ,∀ᵐ a ∂ν,V (p,a)=0 := h.mono fun p hp=>hp.mono fun a ha=>(he p a).2 ha
  have m0 : MeasurableSet {q : T×A | V (q.1,q.2)=0} := measurableSet_eq_fun hm measurable_const
  have e : ∀ᵐ a ∂ν,∀ᵐ p ∂μ,V (p,a)=0 := (Measure.ae_ae_comm m0).1 h'
  exact e.mono fun a ha=>ha.mono fun p hp=>(he p a).1 hp

private theorem extprod {A : Type*} [MeasurableSpace A]
    (R : Kernel A X) [IsMarkovKernel R] (K : Kernel (A×X) X) [IsMarkovKernel K] (b : A) :
    (R ⊗ₖ K.prod (Kernel.const (A×X) (stdGaussian X))) b=
      R b ⊗ₘ (K.comap (Prod.mk b) measurable_prodMk_left).prod (Kernel.const X (stdGaussian X)) := by
  rw [compProd_section]
  apply congrArg (fun k : Kernel X (X×X)=>R b ⊗ₘ k)
  ext x B hB
  simp only [Kernel.comap_apply,Kernel.prod_apply,Kernel.const_apply]

private theorem common_ce {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (R : Kernel A X) [IsMarkovKernel R]
    (K : Kernel (A×X) X) [IsMarkovKernel K] (H : A×(X×X)→X) (hH : Measurable H)
    (L : ℝ→A×(X×X)→X) (hL : Measurable L.uncurry)
    (t : ℝ→ℝ) (ht : Measurable t) (a : ℝ) (hPos : ∀p∈Icc a (a+1),0<t p)
    (h : ∀p∈Icc a (a+1),∀ᵐ b ∂ν,
      let ψ := fun w : X×X=>H (b,w)
      let κ := K.comap (Prod.mk b) measurable_prodMk_left
      let μ := R b ⊗ₘ κ.prod (Kernel.const X (stdGaussian X))
      let Y := fun w : X×(X×X)=>(w.1,observedPair (t p) w.2)
      MemLp ψ 2 ((R ⊗ₖ K) b) ∧
      μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y]
        =ᵐ[μ] fun w=>L p (b,Y w)) :
    ∀ᵐ b ∂ν,
      let ψ := fun w : X×X=>H (b,w)
      let κ := K.comap (Prod.mk b) measurable_prodMk_left
      let μ := R b ⊗ₘ κ.prod (Kernel.const X (stdGaussian X))
      MemLp ψ 2 (R b ⊗ₘ κ) ∧
      ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)),
        let Y := fun w : X×(X×X)=>(w.1,observedPair (t p) w.2)
        μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y]
          =ᵐ[μ] fun w=>L p (b,Y w) := by
  let J := K.prod (Kernel.const (A×X) (stdGaussian X))
  let U := R ⊗ₖ J
  let S (b : A) := K.comap (Prod.mk b) measurable_prodMk_left
  let UU (b : A) := R b ⊗ₘ (S b).prod (Kernel.const X (stdGaussian X))
  have ueq (b : A) : U b=UU b := extprod R K b
  let Y := fun p (w : X×(X×X))=>(w.1,observedPair (t p) w.2)
  let HH := fun z : (A×X)×X=>H (z.1.1,(z.1.2,z.2))
  have mHH : Measurable HH := hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let Z := fun q : (ℝ×A)×(X×(X×X))=>Y q.1.1 q.2
  have mz : Measurable Z := by
    have mt := ht.comp (measurable_fst.comp (measurable_fst : Measurable (Prod.fst : (ℝ×A)×(X×(X×X))→ℝ×A)))
    unfold Z Y observedPair OUIntegratedMark.clock
    fun_prop
  let eval := fun z : (ℝ×(A×X))×X=>ouMark (K z.1.2) (fun y=>HH (z.1.2,y)) z.1.1 z.2
  have meval : Measurable eval := kernel_ouMark_measurable K HH mHH.stronglyMeasurable
  let I : (ℝ×A)×(X×(X×X))→(ℝ×(A×X))×X := fun q=>((t q.1.1,(q.1.2,q.2.1)),(Z q).2)
  have mI : Measurable I := (((ht.comp measurable_fst.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.fst)).prodMk mz.snd)
  let G := fun (p : ℝ) (b : A) (w : X×(X×X))=>eval (I ((p,b),w))
  have mG : Measurable (fun q : (ℝ×A)×(X×(X×X))=>G q.1.1 q.1.2 q.2) := meval.comp mI
  let iL := fun q : (ℝ×A)×(X×(X×X))=>(q.1.1,(q.1.2,Z q))
  have miL : Measurable iL := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk mz)
  let D := fun q : (ℝ×A)×(X×(X×X))=> ENNReal.ofReal ‖eval (I q)-L.uncurry (iL q)‖
  have mD : Measurable D := ((meval.comp mI).sub (hL.comp miL)).norm.ennreal_ofReal
  have dz (p : ℝ) (b : A) (w : X×(X×X)) : D ((p,b),w)=0 ↔ G p b w=L p (b,Y p w) := by
    change ENNReal.ofReal ‖G p b w-L p (b,Y p w)‖=0 ↔ _
    rw [ENNReal.ofReal_eq_zero,norm_le_zero_iff,sub_eq_zero]
  let T := (volume : Measure ℝ).restrict (Icc a (a+1))
  have hw : ∀ᵐ p ∂T, p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have can (p : ℝ) (hp : p∈Icc a (a+1)) (b : A)
      (hI : MemLp (fun z : X×X=>H (b,z)) 2 ((R ⊗ₖ K) b)) :
      (UU b)[fun w : X×(X×X)=>H (b,(w.1,w.2.1)) |
        (inferInstance : MeasurableSpace (X×X)).comap (Y p)] =ᵐ[UU b] G p b := by
    have hi : Integrable (fun z : X×X=>H (b,z)) (R b ⊗ₘ S b) := by
      rw [←compProd_section R K b]
      exact hI.integrable (by norm_num)
    exact retained_physical_ou_condExp (R b) (S b) (hPos p hp)
      (hH.stronglyMeasurable.comp_measurable (measurable_const.prodMk measurable_id)) hi
  have hd : ∀ᵐ p ∂T,∀ᵐ b ∂ν,∀ᵐ w ∂U b,D ((p,b),w)=0 := by
    filter_upwards [hw] with p hp
    filter_upwards [h p hp] with b hb
    rw [ueq b]
    exact ((can p hp b hb.1).symm.trans hb.2).mono (fun w he=>(dz p b w).2 he)
  have sw := swap_kernel T ν U D mD hd
  filter_upwards [sw,h a ⟨le_rfl,by linarith⟩] with b hb hI
  have hi := hI.1
  refine ⟨?_,?_⟩
  · rw [←compProd_section R K b]; exact hi
  · filter_upwards [hw,hb] with p hp H₀
    rw [ueq b] at H₀
    exact (can p hp b hi).trans (H₀.mono (fun w hw=>(dz p b w).1 hw))

private theorem from_fixed {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (R : Kernel A X) [IsMarkovKernel R]
    (κ : Kernel (A×X) X) [IsMarkovKernel κ] (z : ℝ→(X×A)×X→X) (t : ℝ→ℝ) (u v : ℝ)
    (hu : 10≤u) (mt : Measurable t) (tpos : ∀p∈Icc u (u+1),0<t p)
    (mH : Measurable (fun a : A×(X×X)=>z v ((a.2.1,a.1),a.2.2)))
    (mL : Measurable (fun q : ℝ×(A×(X×X))=>z (max 10 q.1) ((q.2.2.1,q.2.1),q.2.2.2)))
    (slice : ∀p∈Icc u (u+1),∀ᵐ a ∂ρ,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun w : X×X=>z p ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let μ := R a ⊗ₘ Kₐ.prod (Kernel.const X (stdGaussian X))
      let Y := fun w : X×(X×X)=>(w.1,observedPair (t p) w.2)
      MemLp ψ 2 ((R ⊗ₖ κ) a) ∧
        μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y] =ᵐ[μ] φ ∘ Y) :
    ∀ᵐ a ∂ρ,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun p (w : X×X)=>z (max 10 p) ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let μ := R a ⊗ₘ Kₐ.prod (Kernel.const X (stdGaussian X))
      MemLp ψ 2 (R a ⊗ₘ Kₐ) ∧
      ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc u (u+1)),
        let Y := fun w : X×(X×X)=>(w.1,observedPair (t p) w.2)
        μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y] =ᵐ[μ] φ p ∘ Y := by
  let H₀ := fun a : A×(X×X)=>z v ((a.2.1,a.1),a.2.2)
  let L₀ := fun p (a : A×(X×X))=>z (max 10 p) ((a.2.1,a.1),a.2.2)
  apply common_ce ρ R κ H₀ mH L₀ mL t mt u tpos
  intro p hp
  have hL : L₀ p=(fun a : A×(X×X)=>z p ((a.2.1,a.1),a.2.2)) := by
    dsimp only [L₀]; rw [max_eq_right (hu.trans hp.1)]
  rw [hL]
  exact slice p hp

private theorem section_jets (g : ℝ→X×X→X) (mg : Measurable g.uncurry)
    (h : ∀p x,Differentiable ℝ (fun y=>g p (x,y))) :
    Measurable (fun s : ℝ×(X×X)=>∑i : Fin d,‖fderiv ℝ (fun y=>g s.1 (s.2.1,y)) s.2.2 (GaussianSobolev.basisDir i)‖^2) := by
  let f := fun (q : ℝ×X) (y : X)=>g q.1 (q.2,y)
  have mf : Measurable f.uncurry := mg.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact Finset.measurable_sum _ (fun i _=>(((jet f mf (fun q=>h q.1 q.2) (GaussianSobolev.basisDir i)).comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)).norm.pow_const 2))

private theorem localize {A : Type*} [MeasurableSpace A]
    (H : A×(X×X)→X) (mH : Measurable H)
    (L : ℝ→A×(X×X)→X) (mL : Measurable L.uncurry)
    (h : ∀a p x,Differentiable ℝ (fun y=>L p (a,(x,y)))) (a : A) :
    let ψ := fun w : X×X=>H (a,w)
    let φ := fun p (w : X×X)=>L p (a,w)
    StronglyMeasurable ψ ∧ Measurable φ.uncurry ∧
      Measurable (fun s : ℝ×(X×X)=>∑i : Fin d,
         ‖fderiv ℝ (fun y=>φ s.1 (s.2.1,y)) s.2.2 (GaussianSobolev.basisDir i)‖^2) ∧
      ∀p x,Continuous (fun y=>φ p (x,y)) := by
  intro ψ φ
  let Q : ℝ×(X×X)→ℝ×(A×(X×X)) := fun z=>(z.1,(a,z.2))
  have mQ : Measurable Q := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have mφ : Measurable φ.uncurry := mL.comp mQ
  exact ⟨mH.stronglyMeasurable.comp_measurable (measurable_const.prodMk measurable_id),mφ,
    section_jets φ mφ (h a),fun p x=>(h a p x).continuous⟩

private theorem fill_smooth {n : ℕ} (j : Fin n) (k : Joint X→ℝ)
    (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x) (p : ℝ) (b : Fin n→ℝ) (E : State d n≃State d n)
    (hi : ContDiff ℝ 3 E.symm) (a : ArraySpace n d) (x : X) :
    Differentiable ℝ (fun y=>observedMark k p b E (filled j ((x,a),y))) := by
  let T := fun y : X=>filled j ((x,a),y)
  have hc : ContDiff ℝ 1 T := contDiff_const.add (atom j).contDiff
  exact ((mark_smooth k hk hkP p b E hi).comp hc).differentiable_one

set_option profiler true in
private theorem chart_window {n : ℕ} (j : Fin n)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (kd : ∀p,10≤p→ContDiff ℝ 2 (k p))
    (kp : ∀p,10≤p→∀x,0<k p x) (b : ℝ→Fin n→ℝ) (mb : ∀i,Measurable (fun p=>b p i))
    (E : State d n≃State d n) (hi : ContDiff ℝ 3 E.symm)
    (ρ : Measure (ArraySpace n d)) [IsProbabilityMeasure ρ]
    (R : Kernel (ArraySpace n d) X) [IsMarkovKernel R]
    (κ : Kernel (ArraySpace n d×X) X) [IsMarkovKernel κ]
    (t : ℝ→ℝ) (u v : ℝ) (hu : 10≤u) (hv : 10≤v) (mt : Measurable t)
    (tpos : ∀p∈Icc u (u+1),0<t p) :
    let z := fun l=>observedMark (k l) l (b l) E ∘ filled j
    (∀p∈Icc u (u+1),∀ᵐ a ∂ρ,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun w : X×X=>z p ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let μ := R a ⊗ₘ Kₐ.prod (Kernel.const X (stdGaussian X))
      let Y := fun w : X×(X×X)=>(w.1,observedPair (t p) w.2)
      MemLp ψ 2 ((R ⊗ₖ κ) a) ∧
        μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y] =ᵐ[μ] φ ∘ Y) →
    ∀ᵐ a ∂ρ,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun p (w : X×X)=>z (max 10 p) ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let μ := R a ⊗ₘ Kₐ.prod (Kernel.const X (stdGaussian X))
      let T := (volume : Measure ℝ).restrict (Icc u (u+1))
      StronglyMeasurable ψ ∧ MemLp ψ 2 (R a ⊗ₘ Kₐ) ∧
        Measurable (Function.uncurry φ) ∧
        Measurable (fun s : ℝ×(X×X)=> ∑i : Fin d,
          ‖fderiv ℝ (fun y=>φ s.1 (s.2.1,y)) s.2.2 (GaussianSobolev.basisDir i)‖^2) ∧
        (∀p∈Icc u (u+1),∀x : X,Continuous (fun y=>φ p (x,y))) ∧
        ∀ᵐ p ∂T,
          let Y := fun w : X×(X×X)=>(w.1,observedPair (t p) w.2)
          μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y]
            =ᵐ[μ] φ p ∘ Y := by
  intro z hslice
  let B := fun a : ArraySpace n d×(X×X)=>filled j ((a.2.1,a.1),a.2.2)
  have mB : Measurable B := (filled_cont j).measurable.comp
    ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)
  let H₀ := fun a : ArraySpace n d×(X×X)=>z v ((a.2.1,a.1),a.2.2)
  let L₀ := fun p (a : ArraySpace n d×(X×X))=>z (max 10 p) ((a.2.1,a.1),a.2.2)
  have mH : Measurable H₀ :=
    (VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark v (b v) E hi.continuous
      (k v) (kd v hv) (kp v hv)).measurable.comp mB
  have mL : Measurable L₀.uncurry := fill_borel j k mk kd kp b mb E hi.continuous
  have dL (a : ArraySpace n d) (p : ℝ) (x : X) : Differentiable ℝ (fun y=>L₀ p (a,(x,y))) :=
    fill_smooth j (k (max 10 p)) (kd _ (le_max_left _ _)) (kp _ (le_max_left _ _))
      (max 10 p) (b (max 10 p)) E hi a x
  have regs := localize H₀ mH L₀ mL dL
  have proj := from_fixed ρ R κ z t u v hu mt tpos mH mL hslice
  apply proj.mono
  intro a ha
  have reg := regs a
  exact ⟨reg.1,ha.1,reg.2.1,reg.2.2.1,fun p _ x=>reg.2.2.2 p x,ha.2⟩

variable {grid H h m rows : ℕ} {q L : ℝ}
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

set_option maxHeartbeats 1600000 in
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (r : Slots (n+1) m) (hr : r.rows.Nodup) (hof : (Fin.last n)∉r.rows)
    (e : Tape X m≃Tape X m) (he : ContDiff ℝ 3 e) (hi' : ContDiff ℝ 3 e.symm)
    {u v : ℝ} (hu : 10≤u) (huv : u+1<v) :
    let Λ := phaseLaw F depth ξ history (step+1)
    let θ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw F depth ξ history step) (baseLaw rows (depth+1) d) θ
      (frozenImpulse F depth (history step).1 (history step).2)
    let k := V0808CanonicalOldLikelihood.canonical P θ ξ
    let E := chart r hr e
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E (VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi').1.continuous ρ (stdGaussian A)
    let K := sourceSpareKernel M.condKernel (fun _=>c) m v
    let z := fun b=>observedMark (k b) b (column (hH ▸ ζ : Reduction grid (h+1)) s b) E ∘ filled (Fin.last n)

    letI : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
      ((contraction η).continuous.measurable.comp (VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi').2.continuous.measurable) v
    let R := retainedSwap M.fst
    letI := retainedSwap_prob M.fst
    let κ := sideSpareKernel K
    letI := sideSpareKernel_markov K

    ∀ᵐ a ∂R.fst,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun p (w : X×X)=>z (max 10 p) ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let μ := R.condKernel a ⊗ₘ Kₐ.prod (Kernel.const X (stdGaussian X))
      let T := (volume : Measure ℝ).restrict (Icc u (u+1))
      StronglyMeasurable ψ ∧ MemLp ψ 2 (R.condKernel a ⊗ₘ Kₐ) ∧
        Measurable (Function.uncurry φ) ∧
        Measurable (fun s : ℝ×(X×X)=> ∑i : Fin d,
          ‖fderiv ℝ (fun y=>φ s.1 (s.2.1,y)) s.2.2 (GaussianSobolev.basisDir i)‖^2) ∧
        (∀p∈Icc u (u+1),∀x : X,Continuous (fun y=>φ p (x,y))) ∧
        ∀ᵐ p ∂T,
          let Y := fun w : X×(X×X)=>(w.1,observedPair (ouPrecisionClock c v p) w.2)
          μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y]
            =ᵐ[μ] φ p ∘ Y := by
  intro Λ θ P k E
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
  let : IsProbabilityMeasure (heatLaw μ 1) := isProbabilityMeasure_heatLaw μ 1
  intro η c m ρ M
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hJ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi'
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hJ.1.continuous ρ (stdGaussian A)
  intro K z
  let : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
    ((contraction η).continuous.measurable.comp hJ.2.continuous.measurable) v
  intro R κ
  let : IsProbabilityMeasure R := retainedSwap_prob M.fst
  let : IsMarkovKernel κ := sideSpareKernel_markov K
  let b := column (hH ▸ ζ : Reduction grid (h+1)) s
  have hk := V0808CanonicalOldLikelihood.actual F depth hξ history step
  have hη : VisitCoefficientPhysicalPath.mass η≤1/128 := by
    change VisitCoefficientPhysicalPath.mass (physicalCoeffs _ s)≤1/128
    rw [VisitStackAuxiliaryColumnIdentity.physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass hg _ s).trans
      (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let t := ouPrecisionClock c v
  have mt : Measurable t := by unfold t ouPrecisionClock spareLogGain spareVariance; fun_prop
  have tpos (p : ℝ) (h : p∈Icc u (u+1)) : 0<t p := clock_image_positive hc₀ hη (hu.trans h.1)
    le_rfl (h.2.trans_lt huv) ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have kd : ∀p,10≤p→ContDiff ℝ 2 (k p) := fun p hp=>(hk.2 p hp).1
  have kp : ∀p,10≤p→∀y,0<k p y := fun p hp=>(hk.2 p hp).2.1
  have mk : Measurable k.uncurry := hk.1
  have mb : ∀i,Measurable (fun p=>b p i) := column_borel _ s
  have hv₀ : 10≤v := by linarith
  have hKL : klDiv Λ ((heatLaw μ 1).prod (stdGaussian X))≠⊤ :=
    V0808GainOldEntropy.actual F depth hξ history step μ
  obtain ⟨hsp,ht⟩ := V0808GainNativeSpareShift.chart_spare r hr e (Fin.last n) hof
  apply chart_window (Fin.last n) k mk kd kp b mb E hJ.2 R.fst R.condKernel κ t u v hu hv₀ mt tpos
  intro p hp
  exact V0808GainCompactProjectedSource.actual Λ (heatLaw μ 1) hKL hg ζ hH hs E
    hJ.1.continuous hJ.2.continuous hsp ht (hu.trans hp.1) (hp.2.trans_lt huv) k kd kp
    (fun j hj=>(hk.2 j hj).2.2)

end
end ColdStartV13.V0808GainNativeWindowProjection
#assert_standard_axioms ColdStartV13.V0808GainNativeWindowProjection.actual
#print axioms ColdStartV13.V0808GainNativeWindowProjection.actual
